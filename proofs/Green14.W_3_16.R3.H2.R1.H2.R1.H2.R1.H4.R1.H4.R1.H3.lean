import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Proof of Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H4.R1.H4.R1.H3
-- Credit: @GusEllerm

/-
Branching certificates for `Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H4.R1.H4.R1.H3` (single unequal reflection pair at `p ∈ [107, 115]`).
Lane-parallel bitmask unit-propagation engine with mirror folding adapted from merged
`Green14.W_3_16.R3.H2.R1.H2.R1.H1` by @bigdegenenergy / Michael Siebert.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3

def F0 (P0 : Nat) : Nat :=
  match P0 with
  | 106 => 0x3ffffffffffffffffffffffffff7fffffbffffffffffffffffffffffffff
  | 107 => 0x3ffffffffffffffffffffffffffbfffff7ffffffffffffffffffffffffff
  | 108 => 0x3ffffffffffffffffffffffffffdffffefffffffffffffffffffffffffff
  | 109 => 0x3ffffffffffffffffffffffffffeffffdfffffffffffffffffffffffffff
  | 110 => 0x3fffffffffffffffffffffffffff7fffbfffffffffffffffffffffffffff
  | 111 => 0x3fffffffffffffffffffffffffffbfff7fffffffffffffffffffffffffff
  | 112 => 0x3fffffffffffffffffffffffffffdffeffffffffffffffffffffffffffff
  | 113 => 0x3fffffffffffffffffffffffffffeffdffffffffffffffffffffffffffff
  | 114 => 0x3ffffffffffffffffffffffffffff7fbffffffffffffffffffffffffffff
  | _ => 0

def Sym (P0 N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ ∀ x, x < 238 → x ≠ P0 → x ≠ 237 - P0 → c x = c (237 - x)

private lemma F0_lt {P0 : Nat} (hP : P0 < 119) : F0 P0 < 2 ^ 560 := by
  have hall : ∀ p : Fin 119, F0 p.val < 2 ^ 240 := by decide +kernel
  exact lt_trans (hall ⟨P0, hP⟩) (Nat.pow_lt_pow_right (by decide) (by decide))

private lemma F0_ok {P0 x : Nat} (hP : P0 < 119) (hx : x < 238) (h : (F0 P0).testBit x = true) :
    x ≠ P0 ∧ x ≠ 237 - P0 := by
  have hall : ∀ p : Fin 119, ∀ y : Fin 238, (F0 p.val).testBit y.val = true → y.val ≠ p.val ∧ y.val ≠ 237 - p.val := by
    decide +kernel
  exact hall ⟨P0, hP⟩ ⟨x, hx⟩ h

def Goal (P0 N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym P0 N c
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (560 * 2 ^ (n + 1)) = 2 ^ (560 * 2 ^ n) * 2 ^ (560 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 560 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 560 n = 560 * 2 ^ n := by
  change 560 <<< n = 560 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 560) : tiles n m < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (560 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 560 * (2 ^ n * 2) = 560 * 2 ^ n + 560 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 560) (hj : j < 2 ^ n) (hx : x < 560) :
    Bit (tiles n m) (560 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 560 * j + x < 560 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 560 * 2 ^ n ≤ 560 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (560 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 560 * j + x - 560 * 2 ^ n = 560 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (560 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 560 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 279) : low N < 2 ^ 560 := by
  change (1 <<< N) - 1 < 2 ^ 560
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 279 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 279 < 2 ^ 560 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 279) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 279) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (560 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 560 * j + x - k = 560 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (560 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) {P0 : Nat} (hn : ¬ Goal P0 N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn; left
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 279) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) {P0 : Nat} (hn : ¬ Goal P0 N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (15 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 279) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 281) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma need_one {N c j d s} (hs : Need N c j d 1 s) : Fact N c true j s := by
  intro x hx h
  obtain ⟨_, t, ht, hct⟩ := hs x hx h
  have ht0 : t = 0 := by omega
  simpa [ht0] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) {P0 : Nat} (hn : ¬ Goal P0 N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M (8 * d) b8)) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M (4 * d) b4)) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M (2 * d) b2)) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h16 : Need N c j d 16 st16 := st15_need hN hj hn hd hd'
  have hm16 : Masked N g st16 := masked_shR1 hN
  have h8 : Need N c j d 8 st8 := need_or
    (need_left hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h16 hr8)
    (need_right hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hm16 h16 hr8)
  have hm8 : Masked N g st8 := masked_or (masked_and_left hm16) (masked_shL1 hN)
  have h4 : Need N c j d 4 st4 := need_or
    (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
    (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4)
  have hm4 : Masked N g st4 := masked_or (masked_and_left hm8) (masked_shL1 hN)
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact force2_ok hN hj (by omega) hm2 hmb h2 fb
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let r := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u m8
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 256 ∧ k ≤ 128 ∧ ∀ y, y < 256 → p.testBit y = true →
    y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 256)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp560 : p < 2 ^ 560 := lt_trans hlt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hsmall : ∀ y, Bit p y → y < 256 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 560 * j + x - k = 560 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp560 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) by omega] at ht
        have hpx := (tile_bit g hp560 (by omega) (by omega)).mp ht
        have := hsmall _ hpx
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp560 hj (by omega)).mp ht
    rw [(hq x hx hpx).1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 256 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
    (swp (tiles g pat2) 2
    (swp (tiles g pat4) 4
    (swp (tiles g pat8) 8
    (swp (tiles g pat16) 16
    (swp (tiles g pat32) 32
    (swp (tiles g pat64) 64
    (swp (tiles g pat128) 128
    m))))))))
lemma xor_all : ∀ x, x < 256 → (((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128 = 255 - x := by
  decide +kernel
lemma xor256 {x k : Nat} (hx : x < 256) (hk : k < 256) : x ^^^ k < 256 :=
  Nat.xor_lt_two_pow (n := 8) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 256) (h : AtBit j (rev g m) x) :
    AtBit j m (255 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor256 hx (by decide : 1 < 256)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor256 b0 (by decide : 2 < 256)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor256 b1 (by decide : 4 < 256)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor256 b2 (by decide : 8 < 256)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor256 b3 (by decide : 16 < 256)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor256 b4 (by decide : 32 < 256)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor256 b5 (by decide : 64 < 256)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor256 b6 (by decide : 128 < 256)
  rwa [xor_all x hx] at h7
/-- Add the mirror images of all marked cells except the single unequal pair (P0, 237 - P0). -/
def foldM (P0 g _M m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) (tiles g (F0 P0)))
lemma foldM_fact {P0 N g j m : Nat} {c : Nat → Bool} {v : Bool} (hP : P0 < 119) (hj : j < 2 ^ g)
    (hs : Sym P0 N c) (hf : Fact N c v j m) : Fact N c v j (foldM P0 g (tiles g (low N)) m) := by
  obtain ⟨rfl, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    have hFx : Bit (F0 P0) x := (tile_bit g (F0_lt hP) hj (by omega)).mp hF
    obtain ⟨hne1, hne2⟩ := F0_ok hP hx hFx
    rw [hs x hx hne1 hne2]
    exact hc
def step (P0 g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let r0 := Nat.land (foldM P0 g M s.1) M
  let b := Nat.land (foldM P0 g M (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (P0 g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance P0 g M n (step P0 g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {P0 N g j : Nat} (hP : P0 < 119) (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal P0 N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step P0 g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym P0 N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let r0 := Nat.land (foldM P0 g M s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hP hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM P0 g M (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hP hj hsym <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {P0 N g j : Nat} (hP : P0 < 119) (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal P0 N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance P0 g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hP hN hj hn k (step P0 g (tiles g (low N)) s) (step_sound hP hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (560 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 279) < 2 ^ (560 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (560 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (560 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 279)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 279)) (560 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 279) + tiles n (Nat.shiftLeft 1 279) * 2 ^ (560 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 279)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (560 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (560 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (560 * 2 ^ n)) * 2 ^ (560 * 2 ^ n) := by
  set S := 560 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 279) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 560) (hx : x < 2 ^ (560 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 279) := by
      have : 1 ≤ Nat.shiftLeft 1 279 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 279)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 560 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hle : S ≤ 560 * j + y := by omega
      have hle2 : S ≤ 560 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + y - S = 560 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + z - S = 560 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 279 < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 560 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 279, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 279 →
    (Bit (Nat.sub (Nat.shiftLeft h 279) h) (560 * j + x) ↔ Bit h (560 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 279) 1 = low 279 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 560 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (560 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (560 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 560 * 2 ^ n - 560 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 279 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 279 ≤ tiles n 1 * 2 ^ 279 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 279) h =
        Nat.sub (Nat.shiftLeft h1 279) h1 + Nat.sub (Nat.shiftLeft h2 279) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 279 = Nat.shiftLeft h1 279 + Nat.shiftLeft h2 279 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
            ← shl_eq h1 279, ← shl_eq h2 279]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 279) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 560 * j + x < S := by omega
      have h0ltS : 560 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (560 * j) ↔ Bit h1 (560 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hleS : S ≤ 560 * j + x := by omega
      have h0leS : S ≤ 560 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 279) h2) (560 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 560 * j + x - S = 560 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (560 * j) ↔ Bit h2 (560 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (560 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 560 * j - S = 560 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 279) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (560 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (560 * j)
  · have hf_y : Bit full2 (560 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (560 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (560 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + y) = true from hmy, show full2.testBit (560 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (560 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + z) = true from hmz, show full2.testBit (560 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 512, ¬ Bit m2 (560 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 9 m2 (560 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 560 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 279) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (560 * 2 ^ g)) (h2lt : s.2 < 2 ^ (560 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 560 * 2 ^ g
  have hoff : Nat.shiftLeft 560 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 560 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 560 * k := Nat.mul_le_mul_left 560 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 560 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 560 * k + x - off = 560 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)
structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 560 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def reject3 (P0 N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance P0 g M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance P0 (Nat.add g 1) M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance P0 (Nat.add g 2) M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance P0 (Nat.add g 3) M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 560 z.size))
    let off0 := Nat.shiftLeft 560 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 560 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 560 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
def ClosedState (P0 N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal P0 N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {P0 N : Nat} (hP : P0 < 119) (hN : N ≤ 279) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 P0 N g r0 r1 r2 r3 height code s = true) :
    ClosedState P0 N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance P0 g M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hP hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance P0 (g + 1) (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hP hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance P0 (g + 2) (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hP hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance P0 (g + 3) (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hP hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (560 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 560 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 560 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 560 (g + 2)))
  have ha0 : Bit active0 (560 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (560 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (560 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (560 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (560 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (560 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 560 := lt_of_lt_of_le (by simpa using hx512 : x < 512) (by decide)
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
lemma branch {P0 N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState P0 N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState P0 N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState P0 N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))





namespace Case106
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 106 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 106 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 106 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 106 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 106 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_106_0 : ClosedState 106 238 (0x400400000000000000000000000000, 0x8000040aa044000000000000000000000) :=
(br 84
(k 6 19 0x1c60a62344486f11624c608e31ce3146f966172518d10a11823444586f112244364a514638cb70c91465885b88911a3047393e1724d8e9)
(k 8 23 0xbf1ce304588608e929c688e3192394304728e91923646f8e320c0be5f8c111a3447286b18a1ec7190e0d12fc608a3106244738cd22c3a46c851972234688e325c304688c90ea3146f8d91c65786489711a38c628d11ce3a4ab0db1461f42bc850df2ac39c668e913236c871b24782c4d910a234738ab0db30436ca718a3247186c8c118a324af27c36c718e51be3345f8891722c44f8e91b239ca50608e91b24f8e31be3145f8db12e15e438ab0334c115e364452844e88b06c99a3145f94a2344c8e72cc324608ab166344364178971a2448950e52843246c9221b2284648f21ce3248d0d91b6344a50b311a23c3a8c927c3246c95e38c2bcc52dc364718df0e21f44087711a28c4f8649720a1132344bf1c62cc890e52c46d86c94a14228c728af2dc739260b717e2e4468973646f80b25b87b1262e4469b237ca10b711e2e44b8a31d2588a51ce36c9b))

set_option maxHeartbeats 8000000 in
private theorem closed_106_1 : ClosedState 106 238 (0x400400000000000000000000000000, 0x80000402a044000000000000000000000) :=
(br 103
(k 5 15 0x1561c44688111e2a4304558b72843d8364a121c628a710638c748e7)
closed_106_0)

set_option maxHeartbeats 8000000 in
private theorem closed_106_2 : ClosedState 106 238 (0x400400000000000000000000000000, 0x80000402a040000000000000000000000) :=
(br 86
(k 5 17 0x26c5c8cf1621e4488e9364728a312e172458e71a238c628db)
closed_106_1)

set_option maxHeartbeats 8000000 in
private theorem closed_106_3 : ClosedState 106 238 (0x400400000000000000000000000000, 0x80000402a000000000000000000000000) :=
(br 90
(k 5 17 0x679b23046f8e312232433ca710e2c4324ab0931b223caf0e32842249d0e32b4748db)
closed_106_2)

set_option maxHeartbeats 8000000 in
private theorem closed_106_4 : ClosedState 106 238 (0x400400000000000000000000000000, 0x800004028000000000000000000000000) :=
(br 97
(k 6 20 0xb50b5224334951922dc324af14e1c61a44a8770de1f44d8b314e428458b50561645b8b30f216c9d1461723248d15619a5282bccd10a38c5a88913e2e44d86f14624ca915a33c688e9)
closed_106_3)

set_option maxHeartbeats 8000000 in
private theorem closed_106_5 : ClosedState 106 238 (0x400400000000000000000000000000, 0x800000028000000000000000000000000) :=
(br 110
(k 4 13 0xb715e26c2b88110a2e4468b518a2a42c8d1)
closed_106_4)

set_option maxHeartbeats 8000000 in
private theorem closed_106_6 : ClosedState 106 238 (0x400400000000000000000000000000, 0x800000020000000000000000000000000) :=
(br 99
(k 7 29 0x15624c398710961ec338690ba1ac6f8cf1062cc748d919a30c30c6c91a1d25a8618d123c4d85f94a0af3046c96e1a2304970344a31ca608590de20c5a8cd1d2364528cf244186668cf12226c518dd182344a915a16a334b1)
closed_106_5)

set_option maxHeartbeats 8000000 in
private theorem closed_106_7 : ClosedState 106 238 (0x400400000000000000000000000000, 0x800000000000000000000000000000000) :=
(br 101
(k 7 20 0xd10d12943d8558cf2442e43c8d112e3e86c8ad274364950b91a228c2d46b0b91f48d05791a2fc5a8cf20414a2b45a9ca508b109112e1e4468b90b91ec4086894226c5a8b12241a2728c71622e4931660b915a2c4599b24f8c518636c718e7)
closed_106_6)

set_option maxHeartbeats 8000000 in
private theorem closed_106_8 : ClosedState 106 238 (0x200400000000000000000000000000, 0x8004001430c2d00000000000000000000) :=
(br 79
(k 6 15 0xde37c6484503c99639c648df1ae3e88909b2b41be338af31c7084e8d922c37c5d8dd23c2f45d8c72a40952f4648df124b3)
(k 8 27 0xbd0d315c748d718e3749b05e93632c6b8ad0e6374a30e715a4987b0dd1ce478d90cb1ce2ec6c85698a0ea4787b0e24b8629c217a24c3986f1ba314518610be3846f88f0f63246c83144d8cb2f4971f431c518df1ce36439c6f8751961ec970de1b232c7395e35c8d0708cb2f4748d71b239c2bc738df1765887b1924a82ecad0961ec3b8df15e1ba5185d92a1bc6b85d8c72c4708d92643145887f0e214c498dd17a32c3e86f13212a314ad1c223c698d927431437cbd13639c6486e8e119232c771a61a63246595e23c6c90e0c51ba578991c22c44787d0b1194314711ae39c146628931924a85e8d71a64e8cb1b2428638d30ea3643f85d12a1963649710e314498e11be35ca90748d719617a2644687f254498648fa2a4708925985886f95235c2cc950fe28c46839c6e9624086993218e7487713a15231c748e113a568d92242c43d86b9522044188f11a3846f8991ba18a638628c72bc8b))

set_option maxHeartbeats 8000000 in
private theorem closed_106_9 : ClosedState 106 238 (0x200400000000000000000000000000, 0x8004001430c2c00000000000000000000) :=
(br 80
(k 5 17 0x6b8e91c228c3d8e70d718e6288d11e1be35c9113a18a3a4af063962428588df27c3146395217a598d9)
closed_106_8)

set_option maxHeartbeats 8000000 in
private theorem closed_106_10 : ClosedState 106 238 (0x200400000000000000000000000000, 0x8004001430c2800000000000000000000) :=
(br 82
(k 4 8 0xc539c598c71c225c748dd)
closed_106_9)

set_option maxHeartbeats 8000000 in
private theorem closed_106_11 : ClosedState 106 238 (0x200400000000000000000000000000, 0x800400143042800000000000000000000) :=
(br 91
(k 7 24 0x34ad0f61943586918e34c6e8e10e11ae49835c0d22c1e4648d926c35c7093e1c4152658e112622c3849f0c526c348712243146b91a15a2ec6c89f1961c4970c52cc2bc4e85d10e2cc6c8d7284324628b315e04c298d325415e2243688d3146e9460911462ecc51ba528e7)
closed_106_10)

set_option maxHeartbeats 8000000 in
private theorem closed_106_12 : ClosedState 106 238 (0x200400000000000000000000000000, 0x800400141042800000000000000000000) :=
(br 97
(k 4 11 0x628628c72b4518a91d23645d8d30dd29437499)
closed_106_11)

set_option maxHeartbeats 8000000 in
private theorem closed_106_13 : ClosedState 106 238 (0x200400000000000000000000000000, 0x800400101042800000000000000000000) :=
(br 102
(k 6 16 0xb71c230c5e830ccb27c478a11923a4428d70c312e3245d8d710e3a4b31621662b4588d71864485b94a1662c4a3)
closed_106_12)

set_option maxHeartbeats 8000000 in
private theorem closed_106_14 : ClosedState 106 238 (0x200400000000000000000000000000, 0x800400101042000000000000000000000) :=
(br 83
(k 7 18 0x1ce34c708a311618a4d8cb0e71be34c639621ba2f432caf10623c6f90e0d31962ec4924417a6e8e91a639c930c717a314a90708b3314549861ce448628d30b23844893a09d39c6199a1963844e8e719a1645d86698619a598df1d24f8668dd152314b7)
closed_106_13)

set_option maxHeartbeats 8000000 in
private theorem closed_106_15 : ClosedState 106 238 (0x200400000000000000000000000000, 0x800400101040000000000000000000000) :=
(br 85
(k 6 20 0x5e8a718e2142f44b8b718e4685e9ce1ce35ca90c918e448738a724439c6b9361123244989d12a2ec6695a1ae2ec6691e19a4c8668c91524f85e8cd28c6f8e106290a6184a8bd1be39caf0d718a31ca1)
closed_106_14)

set_option maxHeartbeats 8000000 in
private theorem closed_106_16 : ClosedState 106 238 (0x200400000000000000000000000000, 0x800400101000000000000000000000000) :=
(br 90
(k 6 15 0x74893186224648d719c32c618e91ae2cc528931c23348b13236435c648bd1b229c9d0d72ac116638d919a24cad)
closed_106_15)

set_option maxHeartbeats 8000000 in
private theorem closed_106_17 : ClosedState 106 238 (0x200400000000000000000000000000, 0x800400100000000000000000000000000) :=
(br 96
(k 6 15 0x1ba5e88310a16e4d8ab18618a374618b329c0ea2c4dd1ce324599260b135c558cd19230c5393e0ee2dc558c31062044f8c91665786e8b114e5a86e942192528df)
closed_106_16)

set_option maxHeartbeats 8000000 in
private theorem closed_106_18 : ClosedState 106 238 (0x200400000000000000000000000000, 0x800400000000000000000000000000000) :=
(br 104
(k 7 29 0xbd0ea1f45989d09a1ec2f88106116629c850a72344788315215e31c538a924c618dd0bb186374638f2284608498c90be20c4288f17629c6194617a2643a8e718220c6e8c925415e2485f0f223c4189d14230c3a8dd21c2cc618c72942bc638a518a21c4781b0a528c3e8a911a2acad0c114e374638df22c2cc538a30d62146096a14e2345a8a91163041f8751ba37c8905a8ce22ce9)
closed_106_17)

set_option maxHeartbeats 8000000 in
private theorem closed_106_19 : ClosedState 106 238 (0x80400000000000000000000000000, 0x800600110000000000000000000000000) :=
(br 96
(k 6 15 0x2fc2e45f8a718a374bb0831122fc6b89d1c2518539a61ba34c8709916228c708bf1ba18c448c51f43845f86e92a27c3c8af24c314ab14a156508df)
(k 8 35 0x1725d85c8fe4c8dd1c2172384a310e2ac4f8628e11ba36c9714e1be25c6288f0e22ac4389f1ba3848519609f12e32cb91ba28c748e118a4681465c97a1ac3987d1ba2fc2e8691962344288714e2ac748e119e4886f86988f17e1a4468db0de2444b8e12e4658a71ba4a829cd309b1be25c5397a1f44389f1c2374658bf18a408234679a62f4358ab1d23846e8cb18a4488b12605998a2f4df2c41c26f8d32746b817c3c97a26c458971263a4538cb2b42e4588ab15a1ac6b8cb0cb14e4a8791120b12f48f0cb0fe1e47488f11212c438a727ccd0a713a1843d8629be2b46e8bf1ae5084789917a3146f8659761964286592a2cc3348b0cb18a558658bb2c4156668c510e4f8a11c23746b9520bf18a6f8d30df2a4568a12942cc388a711621c2e8ad19a1a637c66932244334a30d618a478ab17e35c3a4b114a374af04b97a29c668a30ca1cc6b88113e2bc5d8711622cc4988b17e2845289b1c2374b7))

set_option maxHeartbeats 8000000 in
private theorem closed_106_20 : ClosedState 106 238 (0x80400000000000000000000000000, 0x800600100000000000000000000000000) :=
(br 100
(k 4 9 0x668599a61ec4c8db1263146e8bf)
closed_106_19)

set_option maxHeartbeats 8000000 in
private theorem closed_106_21 : ClosedState 106 238 (0x80400000000000000000000000000, 0x800600000000000000000000000000000) :=
(br 104
(k 4 11 0x3a9262ac5e8a30bf2943e84993a214628d7)
closed_106_20)

set_option maxHeartbeats 8000000 in
private theorem closed_106_22 : ClosedState 106 238 (0x400000000000000000000000000, 0x80068413c09dd00000000000000000000) :=
(br 89
(k 7 19 0x36c718750d22e4748d705c9be558d319a1b2304708bd1be2e46d92e1be3045c9361063a46691a17e24c6088b1c615c6b92a1be3646987497e4c8718e91362344386f95617a4b8e11ae19e24c6d96a1b25f8254e13049f0bd1c238c6685e9b635ca30e31d23343a4950951724b8668b927c3a4930fa20cbb0709be36c748cd17634c9d)
(k 8 19 0x1ae34c3b87118223c6f8e11b617a618bf0e919a6785e8c1116224728d91c230c2f460863132384bf0df1861865d87519a1ca37c6197a5c9460e92fc718e10708c32fc6788d0f638cb91ae1ca3a45c8911b25d8df26c30c748d70cf1d25d88717e1d238c708b91b21c66088728c3945c8490ba304328910e638c6f936126384438c10ae1cc668e325c6d96a16a37c36cbf07197a3645f8731066186b89b1865d8d327430c5d8394bf1ae1dc6d89b2d44a8e306b9ca1ae5a88d1be33c5d8992e42fc728650ce33c518678e12d45d97a0bd35c36cbf1762e46f9821762346f8c31b638ccd27c1ca3346f8db2e40e33345d8db1c2338d32f4394890e327438c6d96a12620c3b8e11b64c86d93e1c2334749861be3949b09317a21c6685e93e1f46189d1325f8728e333c2fc4b87716a26c3a8c310e2f4698df304ab))

set_option maxHeartbeats 8000000 in
private theorem closed_106_23 : ClosedState 106 238 (0x400000000000000000000000000, 0x80068413409dd00000000000000000000) :=
(br 99
(k 5 12 0xe51863a46c86b8bf27c3a4b505a9d236c5e89923c3949b0d9182488cf0d9182598e1)
closed_106_22)

set_option maxHeartbeats 8000000 in
private theorem closed_106_24 : ClosedState 106 238 (0x400000000000000000000000000, 0x80068413409dc00000000000000000000) :=
(br 80
(k 7 17 0x6f8cd2d46d86b8cd1d228c3d8d911e26cb90df1c635c4b87293638438c9f0db20cbd05c9be364428e90e93343847493a598748a310a1ca5c85d0be1ca4a88f13a2446c8db2fc394718d91162fc6f9820c33a4608d912e37c7098e1ca3a43b89b1821d25c8bd1c66786f8b317e30c30ca30ea224438729821824e87098e0b937c6d8e12f4ab)
closed_106_23)

set_option maxHeartbeats 8000000 in
private theorem closed_106_25 : ClosedState 106 238 (0x400000000000000000000000000, 0x80068413409d800000000000000000000) :=
(br 82
(k 7 15 0xdb1761c637c698e92e41b66f8e910e5983f89b18237c708e327c498c30e91ca5f85f98e0e91c2304850e924c478951462d47287497e1d2384870669d237c7093e6784f8c30e533c3346f8db0d213c308e32cc36cbf0e11c637cab0e131ca1)
closed_106_24)

set_option maxHeartbeats 8000000 in
private theorem closed_106_26 : ClosedState 106 238 (0x400000000000000000000000000, 0x80068413409d000000000000000000000) :=
(br 83
(k 6 16 0x9f1661c2748e31b61b6334b91821b63a4bd0e11a62945d8b918236c7198613e20c4d8650cd17a438c30e62544c8c11c61d2304669421d25f8749462d4cf)
closed_106_25)

set_option maxHeartbeats 8000000 in
private theorem closed_106_27 : ClosedState 106 238 (0x400000000000000000000000000, 0x80068413409c000000000000000000000) :=
(br 84
(k 8 24 0xe933c708930931ca38cb906c9723347194a19a458970df26c19e5c8bd13620c4c9560e1136678d31ca38c950b91d234c4b8cd30c2f44c8719862ac4293e1d239433cb50e127c3987f0d625c418cd0cd1c25e86f8e52aca10e919e19a5c86b04e20c348631322f434cc313627c4a8df0fe394a70cf12e29c5089f0ae21c618df304182718d31d24e8538950e620c3f8c114a37c4e976132384c707199a1ac518a50b223c4c87094e2ec6989d18e598d7)
closed_106_26)

set_option maxHeartbeats 8000000 in
private theorem closed_106_28 : ClosedState 106 238 (0x400000000000000000000000000, 0x800684134098000000000000000000000) :=
(br 86
(k 7 23 0x33c8f06999e35c930cd20c3782d4cf12a20c3790e22c7086992e1c218c378cd28c4d81ca5c8bb0ea498bd2ac34c6694e1a64e85a8708e21845587510622c538cd12e2749f0cd1063842686f17a234699660e934c668d92fc334c30e531c29c3887311a27c4d8e316630c669b60c72cc2f8970c235c4585e8e128c6189d1b61c230c6d99a18e3646d97e1ca31cab28424c5f8c310226c63831cd91264f8668c318e2fc4994238ca5)
closed_106_27)

set_option maxHeartbeats 8000000 in
private theorem closed_106_29 : ClosedState 106 238 (0x400000000000000000000000000, 0x800684134090000000000000000000000) :=
(br 87
(k 8 25 0xbd0d616635c3784f24c172678df1ae4d82e4cf22c4b8668e529c35c5c8b30ea23c699321d235c4d8710d638c38ca71165682f4cf1322b4498971be1c42890e19e488748bd19a1ac3b87195a26c4b96a1ae3344c8b928c17a748b90ea22c4a8911be5f8c10d711a28c0c27492a22c488cf0719725a86b8e926c4c84597e304ab0e30ce1945988d17e17e6f8ad19a6185489711e1ca5a87195a2fc6089b12237c6b838c2f97230c609565082d4669d235c33c91136304c70e30cf2f42645e89b2b438c6b9521d26186f96617238cbb18e3049f05e8bb17e26c719d237c6993a186528d9)
closed_106_28)

set_option maxHeartbeats 8000000 in
private theorem closed_106 : ClosedState 106 238 (0x400000000000000000000000000, 0x800000000000000000000000000000000) :=
(br 118
closed_106_7
(br 117
closed_106_18
(br 115
closed_106_21
(br 110
(k 7 27 0x38c6f828ce317a304688cb18e36cb50e3186304488e11b653834ce11c620c384c70c725c688a72dc106698b50b2244388a113622c688cf1be2746289518235ca90df19e38c6b9720a318e6f8e3324172284719be2d4658db1c24f830ca312a264488a119233c688db2941c2698c72b40cb38cd31be1a64d89914229c4584c8b517a4b8c118e5782043b8b91a26f8e12c45f8e9)
(br 104
(k 8 26 0x5e8bf1b6314718cf28c4386f96a0499ca5d8b518a17633ca31b632cb10e11962fc2ec658e12c46d8e32742446d88f19e38c5c94e0718ce0ea4e8a710623c5d8b919e6f9560cb394ad0cf1762d46d8bf1ae0df24cab0932b437cb122c192314df1ca2b47488719e19e5a8d717e50838c93176164458cf0cf17a518511962544789910e12a38cab0649be4e8678df13a35c718ab2842f45c8a70f63245a97e0c928cc52bc16a7296e2cc6182ece51ae0bb1a4b10f61543e88b1562fc628b316e33c618cb1c26387286596a22c4c8930e52b45c8729621661843d8911062ac659421925789518a30c5b8bf1b638ca509314232c6489d15a31419e6f8cb2bc528729721725b8b318631c6b95217230c6d8d70c328439495152274394a50832bc628ab17e37cc1)
(br 101
(k 8 30 0x718e51b608d0f238c0d2b43d838cb70b21c4338c71ca35c629520c5384718e528c3949b0e50b70ea31c2a9221725180b0e52a4709560d9384718d730c3646290e04b9ca668e113630c6993a0e511a35c4e96e22c3b8b918631c930e515635c628bd2541c66c88717a31c498d727c0cd2f41f4ab12a728c716e22c618e1172314a10699c2598548b31b63144f8d732438c364698cd25c728c90719b24f87293a31c384a116624ca505b8db394628e119a1ca334a10c91c65487097a27c6189529c1c63245589514625c328c71ae728d92bc1522441786489e1046c8af0e22b43b88b0ca35c6d8a5394b50a516a1c4638bd1522e44f891126274598d72ec16e0741b8a30e63242886f1561ac4589519a20c578c73944389f14a2ec5c8c31b65f86c85489b0de2943687717635ce518629c5e8c51c6678b1)
(br 100
(k 8 26 0xe913a38cc31b616a498af0e224438ca50729c63a43e8bf2ac30c3186b1b637c5f8a51222ac8f0db1ae4c8618e91c64d8d30728c71b6498af0e52c46f94e1d226c558a71b6294498d718638cb90e31ca2244c86b1862bc638a31823648d0e91ca2344d8d91c635c950db1c635c38ca316a2e41ca429562bc5893e1d236c31ca70f61c6394ab15e1c636cb90499ca5f86b8db1c64f8488d91be31c5794a17e35c4d8e92c4a10668b517626c588db3a4b30c31762bc4f8570b635c448bf0d634c518d91c629c598e931423c38cc513224c468b118234c578c719a2d4598d72a40c316a638cd3a4718d917e56815a6c8d30e2304418a313e2e4618d738cb7)
(br 98
(k 8 29 0x5985e8c31c2518618e11ae4c87510e3041c25f8d72543a4709360e931c8d05f2045c8a50811725d8e30bd1c23042f85e8c328c528409b62e4970db1022f45c8e917638c6b91e17a1c234c8d10a1d25c8bb2442fc708719462cc438d71be0e1364a51723049f06c9c6384b70e117e35ccf0e913e1d44d8bf16e23c528cf182558718d71c218e33c5b8db1ae4889d12e0bf3649f10e5686b8d92bc2f437c6c93a2445688d0e227c6388919e30438ca51562dc5f8db15e50810e294d33a47094e04d9866f8bb19e2ac698e918e0e317cd90d92843a4910e32b4538d72a434c5f8630d62cc4d88118e2a4438578db3a4458a713e3045b8e119e35cb1)
(br 91
(k 8 31 0x1a633c4384d0e62044b88d1763941b22ec308810ee2744b88d034ad0e23043a8c711636c384568d916a274408bb1b64d8384ad2c4364a50e115a2245489d1b62c44087b0fe2949519a17a2ec6d8b11023045294e1c61d46d86d982274468c719a59817a728e336c7089119e5c85e89710229c558a317226c24c6c8bd0f633455873106274539ca2946d97e1b26186c8ad12a234668a30e32e45e8728db2fc384b327c38cd70e10e533c598384e52543946c9721ca53870956294384b11ae50834ce31b235caf)
(br 88
(k 8 25 0x16a2f46c86b91e21c7086b8b51b2384cf0cf17634cab1be1ae1b234ce917637c7d0709ca3646987492e1ca35cc113e17a6f86b9524a8214cf1562a44b8b50e623c3787d10228c4f8c70bd37c8919a17a37c37c7495625c398c71ae334b30548b53a4708cd1be2ec5794a17a3643b8a30e12243d8b317623c4187119a35c17e33c6f90a2f4990bb1b24986b92e1d24f835ce52bc3949b0e1294b90e90de1e4608e536c384384d71361ca318970d92fc438749661ca4a8728d91c23349d0679d2364af0e52ac6f84c9b61d23647094a5085f8b91421ca384c70e12444b86d96a1c24d8731463343348b1022a4578c10d333ca70e91a631c728710d325434c930e525c3846993a17e4587493e28c6d86c9361ca3348708b136384a509b1b23a4458bf18e274a10cd29cad)
closed_106_29))))))))))
end Case106
namespace Case107
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 107 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 107 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 107 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 107 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 107 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_107_0 : ClosedState 107 238 (0x400800000000000000000000000000, 0x400002040128000000000000000000000) :=
(br 81
(k 6 21 0x659621ca2046395a37c374bb1ce33c39c6e8cf1ca384a90bb1864889b14e1c22a48b0ad254418419560ab34c618cf2d416a698e90f61cc4a8911ce384678e51ba4f865932156628b7)
(k 8 28 0x15a1f43389314e234d31d2384728d116e1a62dc619520e62ac830b71ca4d8698b718a3948f19e186384248751ca344678b70df1362dc7b0d329c738b10b11562dc990df1a64690a156394a114a1626585886f94a2642a48f1a228437ca71923f83d8d11c21b4728628a92046786294e1ca5591603b18a558618cf152324748730de1d44091e2b43486185b18a1a46790614430c558cf22c2ac9b0479a62f4a708928433ca51c25a85087f12a264588910f6344738d30b11423146895618634ca71ba5d8648dd1d22a43f88311e294508a719e394468e116a2c433cbb1a24b86f8e507091e3c88710224430ca112e176538bd0c92ac4186f91219e5a8b111a2643f8a51ce3a46e8d32741522545e8ab0f626c47873186698e5122374528df1a2384c7))

set_option maxHeartbeats 8000000 in
private theorem closed_107_1 : ClosedState 107 238 (0x400800000000000000000000000000, 0x400002040120000000000000000000000) :=
(br 87
(k 6 17 0x658d31d21a63946f8e713e3147096a244344c70d12f437c4689f18e1a43e87f1162f45a8e72944e8708d129c344970df32437c6489714e2a45a86513a3a4a1)
closed_107_0)

set_option maxHeartbeats 8000000 in
private theorem closed_107_2 : ClosedState 107 238 (0x400800000000000000000000000000, 0x400002040100000000000000000000000) :=
(br 89
(k 6 20 0xa11ce24c2e86b17629c6e8c706995a394a906995a2f4729361423f82a4d3186448cf0d332437c638cb1ca4b8568df1ca4f86495e196518e9)
closed_107_1)

set_option maxHeartbeats 8000000 in
private theorem closed_107_3 : ClosedState 107 238 (0x400800000000000000000000000000, 0x400002040000000000000000000000000) :=
(br 92
(k 5 19 0x3845687f1122543b88d16a284558b315e264658e91ba33c628c9)
closed_107_2)

set_option maxHeartbeats 8000000 in
private theorem closed_107_4 : ClosedState 107 238 (0x400800000000000000000000000000, 0x400000040000000000000000000000000) :=
(br 109
(k 0 0 0x0)
closed_107_3)

set_option maxHeartbeats 8000000 in
private theorem closed_107_5 : ClosedState 107 238 (0x400800000000000000000000000000, 0x400000000000000000000000000000000) :=
(br 102
(k 5 11 0x28c4688717218a6d8c71a22dc37c698c91725981e4b71be528e5)
closed_107_4)

set_option maxHeartbeats 8000000 in
private theorem closed_107_6 : ClosedState 107 238 (0x200800000000000000000000000000, 0x400400208106888000000000000000000) :=
(br 73
(k 6 16 0x748cf1b21667386599a1926287b0cd1923146790623c3346294238c38c5d8d528c3245994a1b2354af0cd11e2846c8e91c62bc648c52c432c85)
(k 8 29 0x8b1ce354364738d50d91ce5487519e37c9d19a3140ac9b0c91be354628fa1d233c6d91a0d92fc65867182334628c91be3546d8e70d24785b8e70e73346f8d50de36c990b31962246f8c51d233c790c51b63d86a8e91921ce4e8548f219a3546d8e723c3d8df18a438628db19e418598d91b633c39cbf1be314950db1b219e4687905f96a4a88f10e1663e8df18a354a30d916637ca51c61b61dc328cd09a0d4248c90b23a44d8790f626439c6c8cd1921325b90e1f44a8df1c61b6448a31aa32c850e91ce38c6d8d515233c9107397e1843a88d0d52dc478910d92942dc851061ec6f8e318a1b23146a8e328c5a8cb2841aa628b31b62fc36cc91363647195e0bf19e5489119a32433cb50c21ce2cc528b526c2cc8d0bf2642fc7b18a2bc7182d4cf18a2bca30cb16639c5f9425882544d9ce2dc6c8c50b12243989119e1aa548cd0811322c4598cf17e38c9d0b11ce5087394a36cbb))

set_option maxHeartbeats 8000000 in
private theorem closed_107_7 : ClosedState 107 238 (0x200800000000000000000000000000, 0x400400208106880000000000000000000) :=
(br 75
(k 6 14 0x264508db1ce1fc66836cb51b23244d88d28c3c8d506a8cd2cc930db152364a50cd16a2fc4c9621b2354af0751aa254378cd0fa1fcbb)
closed_107_6)

set_option maxHeartbeats 8000000 in
private theorem closed_107_8 : ClosedState 107 238 (0x200800000000000000000000000000, 0x400400208106080000000000000000000) :=
(br 83
(k 6 25 0xcf18a39c33cb10fe1d23d87d136274488749121b25282a4cf1b22746290e0c52dc658e924c24473946334334b30e9182418990cd25c3a4658d9166578e30d92ec6d8df)
closed_107_7)

set_option maxHeartbeats 8000000 in
private theorem closed_107_9 : ClosedState 107 238 (0x200800000000000000000000000000, 0x400400208106000000000000000000000) :=
(br 79
(k 6 15 0x3247186789d12a38c64962244324589463640fa248e71be5986a8df2dc3646d8cf2d439c6d87b14625c318650fa2c4748c91c65f8658a916e3a4588d917e2d4a10b51661fc488e31b637ca7)
closed_107_8)

set_option maxHeartbeats 8000000 in
private theorem closed_107_10 : ClosedState 107 238 (0x200800000000000000000000000000, 0x400400208104000000000000000000000) :=
(br 85
(k 6 17 0x648e90e91aa4e87b19e38c2dc6789d15e3347387b3143a46d8911ce13c428391c64385f8df19e2ec8916a1b633c7191a1c64b8628a91aa3a46d8e326c3246689b0d21cc5a8e711a38cb30d51d237c718cf27c314a7)
closed_107_9)

set_option maxHeartbeats 8000000 in
private theorem closed_107_11 : ClosedState 107 238 (0x200800000000000000000000000000, 0x400400208100000000000000000000000) :=
(br 86
(k 6 19 0xd524c38ca113232c738b50b717e2d4629521762a44b8df15639c719361c6428548e324438caf02dca93545f8df16a4a8c11d218a5887191a1be32c5893e0e33145888f12e264608e91ce2eca5)
closed_107_10)

set_option maxHeartbeats 8000000 in
private theorem closed_107_12 : ClosedState 107 238 (0x200800000000000000000000000000, 0x400400208000000000000000000000000) :=
(br 92
(k 6 19 0x3989315e678c51b218a5886791228c5d8a702c44933c9715636c4c8cd1c61b22ec4c84716a324718a7294334ad)
closed_107_11)

set_option maxHeartbeats 8000000 in
private theorem closed_107_13 : ClosedState 107 238 (0x200800000000000000000000000000, 0x400400200000000000000000000000000) :=
(br 99
(k 6 20 0xad172314718c916a25c2bc508c522c3249514e16229c5c8c524c3546492236c36ca50c916a598588c521c15a6a8db26c3245a8a718a36cab0d51625d8a9)
closed_107_12)

set_option maxHeartbeats 8000000 in
private theorem closed_107_14 : ClosedState 107 238 (0x200800000000000000000000000000, 0x400400000000000000000000000000000) :=
(br 105
(k 4 8 0xcb31c5f8c51c62645b8e7)
closed_107_13)

set_option maxHeartbeats 8000000 in
private theorem closed_107_15 : ClosedState 107 238 (0x80800000000000000000000000000, 0x400702000000000000000000000000000) :=
(br 90
(k 6 16 0x608af0bb2dc5f840932196548a51461324b83445e9121ec4b8a526c5686993a1a64f8669420cb1a22ecd32cc32cc5)
(k 8 27 0x990f2558cb176668c115a2946e81b4ab1963047090219a4582accd1163445e8dd17e1f432c5f91e2b4619520bb1a21ec2e8ad1ba384c12542ec6e8b11c230ca10891860cb186608cd2a41866094220c408e119e2dc4994e182334688b7102264588609522b4618cb1ba428378a50c129c4088f16e1e4498dd05899a558cf2441c2314bb1863745485b895214528628c320c4087094e2fc6793a19a2ac658cf0cd2c41766692629c6892e1963445b8bd14e2748d1c60bd2a43e87f0e625432c890cb182408710932643448507715223c4c92226c344870ad234719a60a90f2264cb17e14a688a113a2f44b8458a90f20ec498970f62ac408991c632cd313633c6e93e1522fc618e117626c678e31aa518608830f62ac5b8d30c10f6274699321a6468a50d32b41c2608cd22c5f86993e28c7195e0d134cb3))

set_option maxHeartbeats 8000000 in
private theorem closed_107_16 : ClosedState 107 238 (0x80800000000000000000000000000, 0x400700000000000000000000000000000) :=
(br 109
(k 0 0 0x0)
closed_107_15)

set_option maxHeartbeats 8000000 in
private theorem closed_107_17 : ClosedState 107 238 (0x800000000000000000000000000, 0x4007820a00eae80000000000000000000) :=
(br 65
(k 6 15 0xd518e186314e31c20df384718d517e1c6384a911e2743d8cd1ba5d84e8548bf1927188118225c668d31ba5e87085f932274628d917a324b90d5186384a1)
(k 8 21 0x6a926204718d919a1c65e8dd0e11a23546386e9221ba4b88b0c724c2fc6891a23c728e30971a234c468bf0de619521c60d530c6c85d12e2046697a304708609763746993a1ba344478394d5224628e32c40bb186708b10fa17c2046e97e2246690a1be1d4668c524c37c628c10e21ec4d8d12f4314709c65682c4d306e9622a4718708e32b421c9d2fc3547098a31c1be5f8dd2f4950e30e31be5e8711b21c6364b10be2547086f8c715a2fc688d91c2618729821c26e94206a9ca3346c8e31a6498c70c11263548d0e31aa4886e8a923c3841f8d11b24b8728d312e3646397a1c2374498d90e61ec2c87719a2fc698e317a4e86c8a91c24a86a88f314394394668d32ec394950bf0ee6093218223c6e9425c8708891220c4408c51a62e43c8c11623741a6718c51ba3848f17a1be38c284c70f23848b19a17e688718751c22e4668a90df2f43c9260bd1a26f8e325cc9))

set_option maxHeartbeats 8000000 in
private theorem closed_107_18 : ClosedState 107 238 (0x800000000000000000000000000, 0x4007820a00eae00000000000000000000) :=
(br 79
(k 7 16 0xe11ca364324628a91322746c8c31c6344bf0c11921fc3947b1ba508718e11a26f8208611a21ec38cc713216c608e10649be374609423547295a0e52b46c8c11a25e8364bf1a22243f8a10f63546e8c72c4304478990d9284394ad162324b9)
closed_107_17)

set_option maxHeartbeats 8000000 in
private theorem closed_107_19 : ClosedState 107 238 (0x800000000000000000000000000, 0x4007820a00eac00000000000000000000) :=
(br 81
(k 7 20 0xe11ca498dd2fc384728870d234c4c8a930c3843186195234c4687097e25c30c5f8e52844d95a1c634c638e13142fc4b86d1521fc3b8991061a44088718a34cc107097e184718950f63042fc6098a1ca374608e12b49f0e1186374b107296227c4a8c918220430ca10e5264488c52e43845f89907098e4e85d0ca1c2628c11b22546e9761c6668d5)
closed_107_18)

set_option maxHeartbeats 8000000 in
private theorem closed_107_20 : ClosedState 107 238 (0x800000000000000000000000000, 0x4007820a00ea800000000000000000000) :=
(br 82
(k 6 15 0xbf136374488e537c3945f95a1ca608728d91ba4e8b90df264708708638bf3243247095a3045c8b1093334a305f9ca38cc30c31b2374bb)
closed_107_19)

set_option maxHeartbeats 8000000 in
private theorem closed_107_21 : ClosedState 107 238 (0x800000000000000000000000000, 0x4007820a00ea000000000000000000000) :=
(br 83
(k 6 13 0x384374c30c3284608719721c26286e8e32c437c6c89d18621c44895182314c90d30e524c508831522245c8bb182314d10628c72b438c6c9be224608629921c6588b927c394bd)
closed_107_20)

set_option maxHeartbeats 8000000 in
private theorem closed_107_22 : ClosedState 107 238 (0x800000000000000000000000000, 0x4007820a00e8000000000000000000000) :=
(br 85
(k 8 28 0x1a24a8872243a8ad1c65f8cd0d10f21c4b90669aa4888d0d129438c0f26f8e324c46877264334388a91c220c5c9421aa5186f8e5152244518970e2174468a51a2618394c317e2043b8cd14a4e8718c32c4648728b1192384c70c31be6e825417863176294224a11062a4618970ba1cc639be374bd18a1c6314638e534c152618b11222b43c88105f9be688cd1c631438cd317a4d831c648cd24c5088917a0d32b4b918a53838c648d30c22246a89508229c5890a17e17c4085d0c72b43b87b11a2646e8b118a324a117a2e49f)
closed_107_21)

set_option maxHeartbeats 8000000 in
private theorem closed_107_23 : ClosedState 107 238 (0x800000000000000000000000000, 0x4007820a00e0000000000000000000000) :=
(br 87
(k 8 31 0x1be354728cd0d52e42fc668b11ca1ca5c8c72ac37c8d13a06897a19c278770f6274208510fa1d44789b11a6f912314708394d524437c5e89b0fa344970c71be314698d10c53846695a0d12f43a8e10e30e2384ab1221c23d88d18a1fc3e8c719a458728e118a37c5d8b10fa334a106a9a20d537cbf0fa1e43b8b111a2f44e8911a62e43f8cd264314688e316253837ce31c22ec4e87f19a2c4a50df3042e4628d528c3444c8b11a6384608c51be4f8508d11aa648d9)
closed_107_22)

set_option maxHeartbeats 8000000 in
private theorem closed_107_24 : ClosedState 107 238 (0x800000000000000000000000000, 0x4007820a00c0000000000000000000000) :=
(br 89
(k 7 27 0x182344bd18e34c6c8810e32c4354870df1a6364688e52641aa548690f63442fca111a224148c715a2745884b8650f6284588d10e64c8911826185e89110e31c698a11b24186a9721be6e86a94617e17e5e86b1062a4618618f22745d8dd0e52c4518b929437c7194e1b220c4888917231c6a92a0e52b4448931aa0a130cdf0df294354a30df29c9f0e31a6374638a919a1c6508990a120c3747294a1e45389117217a3949f1a2558c9)
closed_107_23)

set_option maxHeartbeats 8000000 in
private theorem closed_107 : ClosedState 107 238 (0x800000000000000000000000000, 0x400000000000000000000000000000000) :=
(br 118
closed_107_5
(br 117
closed_107_14
(br 116
(k 8 29 0x17e39c6986d1962942fc698f617e4486c9721b23045f89d1a62d48305b9b234c8704e8e73645a9661b239c5a8d325c34c2dcb50c11665082ccd917e32ca51723749f05b9b23445289d0d31ec39c6e9821b2599160e73646986196a17e4b88b0d3196418698cb2545c91e16a39c4287b1122745c8c11ba4886992635416e6e8b517e34c738d528c3742dc739b21f430cd30d32d43745a9221122045b88f1222d43d8871323749f0dd16a32ca105a9b2374b30d32e4374a329c5581bcbf17a6d8c90d30ce30407524cd316a3546191a2fc3246993a1aa2749f09d1aa2fc6495610e34c619161726c98e10a284458931a218e538639923745e8a52b43542e89b17e1bc4c8c91b6304738639662b434c890db22c31c589521a64b86d89929c418598c924c2cc608db1964f85f8c91aa5587396e2f46c95e15230ce30d11862344589b12a274408b914e324cf)
(br 115
closed_107_16
(br 109
(k 8 24 0x2fc6389711e2445d8d118a2943149912a33c718d51361824e86088f18a3844b8c914a2e45f8c3176254a10c919a2843389d0e5234488e30e12e45f8bd14a2ec628992ac38c728c10a1196548810e61ca374970e51764c8910e52ac6789b12a274528c92cc39463850972274648cb1c229432c6e9521965588d1a24f82ec619ca38c408e118a1ba314ab0c51763049d0cb1824f8709722cc668d528c1ca658618e11c65189110a2e4598ab13e1964d8951a2294678c929c334394709962645d8bf17a344608c92bc334b7)
(br 103
(k 8 27 0x384728728d90922ec578b916e4a85d8e50fa3748918a3341ba428af1b24e86c87d1923345c8d11ba4b8608dd1ca1f43f8b51a2528728d114a3144e9060cb394418bb1622e4628d11aa374c30658970b61e4a913a2bc688a516a304668c522c3545488b1a22ac528af15a3145b91a1ca3644e8b715e314668a51922b49308511a3444187b156224384bf1261a2354af15a3145b8cd26c0ab1b2658b11a2729660dd166294658ab09a2743d88112e2bc6a8b1394a30c10d23645b8a90dd23c2c4890e12945c87291a2b4598608cb1622e46a986097394a30e1324394d121c22c618770b21ec5889d1aa3643046a8b315a728b918a4f8364e129c5e8e3)
(br 101
(k 8 25 0x2bc6a8c717a15e1c4518a910631ca519a14e4c86f91a26c2cc5e8fe2d47285e8c925c2f4628d51062642f8971522b43f8a315e38437cc928437c708bb0ee26c5e87912e2b4508b31ca354870c907a25c3c8cd16a2a45d8c71a63948f06f8bb18e528a312e1dc598ad1ca1c26a81cc479be649261c22a4478a311a264578b519a354728c52ac2246e8ad10e11237c6e8c5156468550df1ba518729321b24b8a514e1be3246e92623c508e11aa618364c51ba25c548478dd3243246e8ad24c4d8709861521542e89513630c6094e2cc384ab1aa2f49f16e1b25c8b1)
(br 91
(k 8 24 0x38c37c718d52a42ec628d11b238ca70df22c364669321be374ad06f992374374a91623041be7197e3545d8cd1a64e8688a71321f45d8c11aa2e4668d31ba5e83346e9be4683046f90a2f46c96a1be1c66282e85b0f23647b1021942a4bf0d33743747095a1b2374b11722f46a93e1a61c26f8b517a3545d92a1822c4408951a21cc6c86c97e2f45a8cd26c1b2718b519a3747094a1be294318750ca1f44e88d18a2e44c8cd1923546c95e1ba244588cd0c31822e47098a1be468304c51ba2e45f93e1be34c950d929438caf0d31b25a86e8e326c37471976354a30708a537c6e9421a6374708c90d322c4887191a26438cb90e6134384af1361ba4e8b50bb28c628d519a55838cd90df14e5e8991422743642a8cd17e1d4930df1a6558488a31823343c9361c6344ad0b91462045f8c11a24f8c912a354b3)
(br 90
(k 7 20 0x6a8c51a25787286f15e2cc5d9423641ca508af0de2a46c93215e1ca37ca10d92e4598d127c15e6f8c11a63648508515e2a4598c71a2364970df254648648d12f43842f49f1362345c8c529c2bc4d89913a29c598bd192314699561aa304628c318e5886c8a70ab37c4488b1362cc698b11aa5185d8d91862cc4c8b915628c4688b294324cd)
closed_107_24)))))))))
end Case107
namespace Case108
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 108 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 108 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 108 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 108 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 108 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_108_0 : ClosedState 108 238 (0x401000000000000000000000000000, 0x200080140a81502000000000000000000) :=
(br 90
(k 7 21 0xe90e64487708a1a45c88d12a3245682ac4929c354749461563944a8690c63245e83511e28c5686f1ba29c9b0b91463546e90219e3249704c9a6182578a30c21a64089727c58826c678a70e22ac248810d62c4d3196428e1)
(k 8 23 0x1723743245c92a1f42546e8b91dc6a81d2658e11a65791a166374638d511a384658c120c2e4709121ca2e4448c71962541984a8e52746e83249d1723b84a9321ba33c698e512a469560cf2e45e8dd1a631c648559664b846817cc12ac4b8df1a63243a4bd0fa3841f4749664d86e8950fe1723749d10237c4688912e18e2f4ab1d233c6a9460e91ba31c5e8b319e2e4708a31ca2494e0cf28c4b8791d234c6a8c904929c33c648971aa598df0e1192304658df1aa4d8648e1264ad0cf14e1244e8df18e37434c558c726c29c3392e1663e8a31c232c6a90a19e3246e89b10a1bc658df10617233c791d23544b8598e91ca37cab1a6192304538df12e2e46a95a458384ad14620c728af0e121c4d8e909513233cab19637c6a91e1aa1bc7489711e394678e11ba34c25c7297a19642832cd31ca3046f95a1a6538699664f8458490d21a6418971aa3244e8e51c2374b1))

set_option maxHeartbeats 8000000 in
private theorem closed_108_1 : ClosedState 108 238 (0x401000000000000000000000000000, 0x200080140281502000000000000000000) :=
(br 95
(k 5 11 0x588d313221c4d8791aa32419637cb913a324ab0a31964f8b3)
closed_108_0)

set_option maxHeartbeats 8000000 in
private theorem closed_108_2 : ClosedState 108 238 (0x401000000000000000000000000000, 0x200080140281500000000000000000000) :=
(br 73
(k 6 13 0x33c3a4b90b91ec3a49f0cf2b42b4749163946a8df1c215e3944e8510e229c4586b1c22c45599215a3a4418df13a384b3)
closed_108_1)

set_option maxHeartbeats 8000000 in
private theorem closed_108_3 : ClosedState 108 238 (0x401000000000000000000000000000, 0x200080140281400000000000000000000) :=
(br 80
(k 7 25 0x182182698790c637c748990970d4538931ca09915e608b92ac34c6787619e324dd0d31921724987d0763748d0b31bc33c468d506a99234c6e95e25c830d319e4486e8b906a20c74863116204368791561bc498e51be4d88f1c212e24c6a8e51be568b10af1aa1644b86f102254728b11c25a8648e51722acbf)
closed_108_2)

set_option maxHeartbeats 8000000 in
private theorem closed_108_4 : ClosedState 108 238 (0x401000000000000000000000000000, 0x200080140281000000000000000000000) :=
(br 82
(k 6 18 0x3e88d1361ba26c890de3846f8d518e39434c7492a10e2ac728e92e42e45e8410d61bc6e8e10d32bc3048316a3949f0e91aa374708e51be5686f89716a374639621724986a8b92842e46f8e51d2384b3)
closed_108_3)

set_option maxHeartbeats 8000000 in
private theorem closed_108_5 : ClosedState 108 238 (0x401000000000000000000000000000, 0x200080140280000000000000000000000) :=
(br 84
(k 6 22 0x2ccad1aa37c358e91ba1c251870912192384830e11922b46f8dd24c28c5e8e91c237c9b0c9214478568d51be1c47493a1922b48b13e1c2528b116a1725f833cb311a3947082f11223c6e8e916a2fca1)
closed_108_4)

set_option maxHeartbeats 8000000 in
private theorem closed_108_6 : ClosedState 108 238 (0x401000000000000000000000000000, 0x200080140200000000000000000000000) :=
(br 91
(k 5 15 0xab1260df324890c91e4638af11e32c4c86496215e2ac6789917e3943c88f162508a513e1ca538e9)
closed_108_5)

set_option maxHeartbeats 8000000 in
private theorem closed_108_7 : ClosedState 108 238 (0x401000000000000000000000000000, 0x200080140000000000000000000000000) :=
(br 93
(k 5 17 0x368b315e324708ab0e929c3d89504b87b166304d3196568a317e2dc5483a89733c638dd)
closed_108_6)

set_option maxHeartbeats 8000000 in
private theorem closed_108_8 : ClosedState 108 238 (0x401000000000000000000000000000, 0x200080100000000000000000000000000) :=
(br 102
(k 7 21 0x2ec6485f8b92243885d8c92542bc5d8c926452827c598b714a7489923c2bc528b511e2fc5d84f112324378df1261e4a10a11d21043888d11e27c528b51764282ccc91725386497a2c41e4910e917223c538bf1262dc388911624e8e1)
closed_108_7)

set_option maxHeartbeats 8000000 in
private theorem closed_108_9 : ClosedState 108 238 (0x401000000000000000000000000000, 0x200080000000000000000000000000000) :=
(br 104
(k 7 23 0x1563749911623c374930ab1ba2b866912214334770ab2942144589303a3745f94219622c6e92a19a4e85f8c71ba548e50cb2e42e4668e911e2ac6e90e1821cc498e92342e45889b1ca2345485590e2dc4288f1d25186e95a14a1d44289515a1843b8cd1d23943e8a317227446922156374bd)
closed_108_8)

set_option maxHeartbeats 8000000 in
private theorem closed_108_10 : ClosedState 108 238 (0x101000000000000000000000000000, 0x200480049326902000000000000000000) :=
(br 81
(k 5 15 0x2f4314a510e2444686b0ee2c45a89d1ba18a578d70db18a4f8d5)
(k 8 22 0x394658d51d634c628d10af1aa3746b8d32742d46285898634c6885e8c30f217c699361866a92a1623147588f0f235c5b8d11dc2f42a8711ca344628d316e1dc6a90617a394658771d63442f4b72242f43a8eb1aa34c34c950ee3446293211e2bc4b8dd1ae548579b60dd2a44e88f12e17c354629321ba3d85b8af1fc17a578f235c35cd11a61ca354b122c3946585e8eb1ae5a8d11b61ca35c6993a22c3b8dd0af1ba274728d32c423ca92341ba658d31a223c6b86b9622346d8d524423c2f8e50e51dc4b8628f21ca3147f0c31ae4a8d50e518a698374452c42a4588450d10b42c8730f234c4c8d51125a8628d51a6468db29417a6b8d511a22c548e518a36c6590a1962dc32cc50b718a4189b06295e35c6e91a2146984d87b1d634cb50b712e3546996218a2c45b8d7196528db27c186728a90a92346d8344b71aa528850cb22c30c9f1ae37487))

set_option maxHeartbeats 8000000 in
private theorem closed_108_11 : ClosedState 108 238 (0x101000000000000000000000000000, 0x200480049324902000000000000000000) :=
(br 85
(k 6 22 0xac2f8628f21043285e9121144587f10e274428910cb27c418b70bd16e4d8d316226430c628b71a623c2f88312a36c5e8992942f4d1)
closed_108_10)

set_option maxHeartbeats 8000000 in
private theorem closed_108_12 : ClosedState 108 238 (0x101000000000000000000000000000, 0x200480049224902000000000000000000) :=
(br 92
(k 4 14 0x35c2f4628dd3ac428b512a25c438811aa34c548e5)
closed_108_11)

set_option maxHeartbeats 8000000 in
private theorem closed_108_13 : ClosedState 108 238 (0x101000000000000000000000000000, 0x200480049224900000000000000000000) :=
(br 73
(k 3 5 0xd71a22dc728db)
closed_108_12)

set_option maxHeartbeats 8000000 in
private theorem closed_108_14 : ClosedState 108 238 (0x101000000000000000000000000000, 0x200480049224100000000000000000000) :=
(br 83
(k 7 20 0x4889f10a2246b8d30d31ca2f4a512e1ba2446d8951323ac5e9561ec17a468a51ae27c488d310a3948b0d320c3ac930bd2dc4389b0cb14a36c6e8eb2d42d44b89313220c6e8d72a41ae758d310225c549721863945b86910235ca3)
closed_108_13)

set_option maxHeartbeats 8000000 in
private theorem closed_108_15 : ClosedState 108 238 (0x101000000000000000000000000000, 0x200480049024100000000000000000000) :=
(br 93
(k 6 17 0x36c6986a93222c54877196196528751562e415226c528b90ee6a8cb2541726a8db2140ee21c4f8af14a2e44b9aa2dc6d92628c688dd)
closed_108_14)

set_option maxHeartbeats 8000000 in
private theorem closed_108_16 : ClosedState 108 238 (0x101000000000000000000000000000, 0x200480048024100000000000000000000) :=
(br 96
(k 5 17 0x871461d4d71ba2544989111a3146d84f8d729427c4d9620bd35c6993a1f4688e5)
closed_108_15)

set_option maxHeartbeats 8000000 in
private theorem closed_108_17 : ClosedState 108 238 (0x101000000000000000000000000000, 0x200480048024000000000000000000000) :=
(br 80
(k 6 18 0x1ba2e45b89d1aa27c698db05b9a21f44686510222c758b91761ac4a8db1ba354a50689ae34c5c8d51ba588e5)
closed_108_16)

set_option maxHeartbeats 8000000 in
private theorem closed_108_18 : ClosedState 108 238 (0x101000000000000000000000000000, 0x200480048020000000000000000000000) :=
(br 86
(k 6 26 0x1a636c4786995e1dc528c51262445c8730f63045585a87b1321cc6094e1aa448698c527c3145e90a2c434c9d0bb16a548a110e374728d1)
closed_108_17)

set_option maxHeartbeats 8000000 in
private theorem closed_108_19 : ClosedState 108 238 (0x101000000000000000000000000000, 0x200480048000000000000000000000000) :=
(br 89
(k 6 22 0x1ae314eb0ea21c428e517218a4f86112e14e27c5c86892e304b502d4d71a24e94618a4a8bb05296a22c628b93543545d89514e2046291e16e3944f93611629c408911ca35c6095e1ae508628d12b4354c3)
closed_108_18)

set_option maxHeartbeats 8000000 in
private theorem closed_108_20 : ClosedState 108 238 (0x101000000000000000000000000000, 0x200480040000000000000000000000000) :=
(br 99
(k 6 17 0x1b630c9510a32c628b90c51a64f8ab0cb0de28c618a71aa11e2bca905f2e48d0af1863046a91216632c8706a8b134c488af2b4354628a712e2b4318b310e2a49908d12623c3f8d50d621c4c8479a61bc448ad2845d8b7)
closed_108_19)

set_option maxHeartbeats 8000000 in
private theorem closed_108_21 : ClosedState 108 238 (0x101000000000000000000000000000, 0x200480000000000000000000000000000) :=
(br 102
(k 7 21 0x2d4438b70cb27c418930ad18a4c8850638f2488dd0b30ae21c5c8204cb1325b8712742ac568991ba3545a8bb2942cc5d88f2842946a95205798a658eb1aa274378a51421ec5488516a24c438dd234234758d510a1aa398dd16a3148905b9022644488f13a1d43988311a2a49b0bb06a114548550ea2144a8d51d62e4bd0670f22a45e8cb1362ecd1)
closed_108_20)

set_option maxHeartbeats 8000000 in
private theorem closed_108_22 : ClosedState 108 238 (0x41000000000000000000000000000, 0x2005801001b4000000000000000000000) :=
(br 85
(k 7 19 0x38c374a50f636c708618db26c39897044996578418e323c1b660926136374539221b61dc338450c226c618851c2374870cb2a40ea30ccb254324468af1b638c528c110e374709461c64f86d8c519e508618c51b633c5084d10e3848b)
(k 8 26 0x1aa2740d25c3680c932c6a81a579221963544e92a19c2d46d8bd18a4c87301b8c932c6a95215e35c5f8cf23c608dd0c919e3743f87b1ae38c6d8e11321ba314af0dd1c635c708db18a5488f0c31b65e8d528c324618cb11e264278324af1fc1c86d19e3546d8e11ae25c8b0c11c62546e89d1223846d8c315235c930c116a2a4408db0da1cc4c8d51c61824984511e1b63c8bf1ba4d87087119e35c6e86b8dd3044a87902d136374b50b51c235c8f0d72a4870c91362fc204c30f232c678c121438c608d512619e438791363846d9060a335c6d8e30e32fc30cc51ba4f8718890db2744d8811ae12e204478d71c6658629322446e86e8c33044f94e18a36c4d86d96a3846b86297e18236c6793e50836c9f11a374648c31960db304578c32541b6608c9284a5))

set_option maxHeartbeats 8000000 in
private theorem closed_108_23 : ClosedState 108 238 (0x41000000000000000000000000000, 0x2005801001b0000000000000000000000) :=
(br 86
(k 5 17 0x21ccb19e0dc2688f18a578538872ac458a117a28c428658bd294708dd)
closed_108_22)

set_option maxHeartbeats 8000000 in
private theorem closed_108_24 : ClosedState 108 238 (0x41000000000000000000000000000, 0x2005801001a0000000000000000000000) :=
(br 88
(k 5 17 0x6e8d719e608508770c61fc478ab1162743489b28c428d517a294568e1)
closed_108_23)

set_option maxHeartbeats 8000000 in
private theorem closed_108_25 : ClosedState 108 238 (0x41000000000000000000000000000, 0x200580100180000000000000000000000) :=
(br 89
(k 6 20 0x19e658c111e2c430c851061f44c8bd15a15a4b85f8d727416a324cb15a2c4324851821c44c92a27c2c44a8ad13e5186188713e2b4a509526c718e1)
closed_108_24)

set_option maxHeartbeats 8000000 in
private theorem closed_108_26 : ClosedState 108 238 (0x41000000000000000000000000000, 0x200580100100000000000000000000000) :=
(br 91
(k 6 17 0x16a264cb10a304538b11b62843546d8a11821d4478b126c458930af28c2bc5486917a2b47190e2cc33c629561b6304c3)
closed_108_25)

set_option maxHeartbeats 8000000 in
private theorem closed_108_27 : ClosedState 108 238 (0x41000000000000000000000000000, 0x200580100000000000000000000000000) :=
(br 92
(k 7 21 0x35c70828c4520c35c708bd1fc2d89f0e121c3c85f8d72842f4dd0bd0d63045f8dd26c5583896a0fe2ac5e8dd1aa528b30c317a2dc3b89f0da2445a8a91ba2fc9d0bd16e3549709b1822a45a8671aa4a86b8dd1563545b9262b42dcb1)
closed_108_26)

set_option maxHeartbeats 8000000 in
private theorem closed_108_28 : ClosedState 108 238 (0x41000000000000000000000000000, 0x200580000000000000000000000000000) :=
(br 104
(k 6 19 0xcb1861863c8cf13a19430c9507919e4886b9261ec4c8ad18a28c2c4678a318a2648d0d722c22c518cf16a254628ad15224c4e86b284448dd)
closed_108_27)

set_option maxHeartbeats 8000000 in
private theorem closed_108_29 : ClosedState 108 238 (0x1000004000000000000000000000, 0x2005c4301550c00000000000000000000) :=
(br 93
(k 5 18 0xdb1c616e478bf0de21c3348b06117e468708bf1d65487190a24c334ab1422cc4a8709361aa518c7)
(k 8 24 0x6d8758e11c6648990db2dc38c2c8f61b638c399220c92bc5f84c99a1923346d96e5483245f9c61c44b90e0c92bc278990862445b8719521ec668e1284354718548cd2dc50862897122334508d52fc930e1196324b304b9b61962cc508cd152324e117e2dc6a99e17e2cc718a912233c708cb2141bc5b8850d21c6164379261ec438b31c233c8f0719aa384628850eb2fc4381ec43897034cb0cb2cc9f0bf0c21bc6f85908e1ac3489719e384324709421be59838ccd1c233c8f0c527c2cc87196244ab0e30ee33c4b8ab1aa6385785d1221bc1784315216c3d83ac0d32c3248718e1aa678ab234152668679961564887b0cb2142986f1be38c3346a9922cc6392a04b9926d89f16638c3346d96e0e11c6669562343247198e09d18e21c3f86d12a25c0d32c9b08d11e2ac638a91361162a43187b12621c6d9423ac428bf1661f44f89719e354a3))

set_option maxHeartbeats 8000000 in
private theorem closed_108_30 : ClosedState 108 238 (0x1000004000000000000000000000, 0x2005c4301150c00000000000000000000) :=
(br 94
(k 7 21 0xc712e354318638bf2a41c8b70e11d6438df0df1c22246d84b9522dc8b0da0be31c5b89723c3847589718e1745b92217e3246f9321c63ac628e12ac3546392a18e3244584d16e2ac9b0549c63ac9f0eb0ce2a45f84710e27c5d8971aa51855899192598cf)
closed_108_29)

set_option maxHeartbeats 8000000 in
private theorem closed_108_31 : ClosedState 108 238 (0x1000004000000000000000000000, 0x2005c4301150800000000000000000000) :=
(br 82
(k 7 20 0x1c631c1c2354db26c3846f8c52f431cab0e1112284558c72ec384718910861bc3f8eb2143844d8450ce18c4387f0922f4758851562ec4b8d528c1c2718bb192598758e30e32ac378a10862ccb70c732c384718690f232c9f)
closed_108_30)

set_option maxHeartbeats 8000000 in
private theorem closed_108_32 : ClosedState 108 238 (0x1000004000000000000000000000, 0x2005c4301150000000000000000000000) :=
(br 83
(k 7 23 0x334578531221c238c990c91ac1924a84521c38c6f8870aa2444483f0c65488518e0e3324bf0248cb3845f99e1c64687097a1c238c9f0e323c1c6649261c632c4f88711a2bca50e32dc6282ace11c65d8384c91b625c468bf19e2f4a3)
closed_108_31)

set_option maxHeartbeats 8000000 in
private theorem closed_108_33 : ClosedState 108 238 (0x1000000000000000000000000000, 0x2005c43013d6500000000000000000000) :=
(br 89
(k 7 18 0x334648758d517e628cf1ae1aa37c678c32f47182f4668c91266a8cb1ae33c6387b1864a83acaf1be20c354cd10a25c5f8709521dc6786f94e35c9d0708d5314679461d63146f87b19e4c89b0758df354718c510617c3488119618a5386294633c4c87597e35c9f)
(k 8 25 0x4b8cf1860db3ac668e107598a448c70e135c398708c920c6781ac5f98a36c228cf1ae4b8e30cf18636c950db264af06292e1dc4c8891222345e8cd1c618a758850e31d6478e10c920c4386a99e196264638cd19e5f8d72a40c52bc6b8e137c6a8e324c38c708d50cb1d62fca91ae1aa5e8c326c1c23acaf11e2fc2bc668e317e628628fe18a4a8d70758e3354bd27c1c232c468590e20d4448eb10a23c6398a26c4c8db1c61c25483146399227c618eb2fc67821ce318633c6d97a0d72a45f8bd25c6a9460328cf18e6d8e30e6244709921fc478cd10a3ac35cbd0cb11a38c6697e1c21e44b86d10a2fc718eb24c3246d8bd30c1c6668bd27c0991b63244b93a204e11d61e44f8bf314a7))

set_option maxHeartbeats 8000000 in
private theorem closed_108_34 : ClosedState 108 238 (0x1000000000000000000000000000, 0x2005c4301356500000000000000000000) :=
(br 91
(k 7 22 0x719d637c6b8c90ae2f4678cb0eb30c19a354eb2cc1d6628e317a36c6695e0e33245e8db19a35ca910631c0eb314c90e620c4887195e2a4324b318e33c5e92e16638c6a88906b8af3ac6f98a20c478bf0fa1d635ca924c38c628df06a93a314b31ae2f49f04e8913144f8590b61d43e8cf1b62a4274458c715e33c6d97a25c6a9461d6334498cb2643541aa7191223c3e8bf11636c4f8991ae2f4354a31864d8648db0658d7132669d638ca7)
closed_108_33)

set_option maxHeartbeats 8000000 in
private theorem closed_108_35 : ClosedState 108 238 (0x1000000000000000000000000000, 0x2005c4301156500000000000000000000) :=
(br 93
(k 7 17 0x23c4c8b310a36c538758db2a432438c9908225c3a8d50d72a43e88b2dc3ac6a9361d638c3acb70e12a46d86694e2146786a97e1325993e06a98a758e130c3849309f18a35c354658d719e334648a93ac6192a06292e758c314e1bc3487d1c22244989b1ae2fc6a9460e12a4c7)
closed_108_34)

set_option maxHeartbeats 8000000 in
private theorem closed_108_36 : ClosedState 108 238 (0x1000000000000000000000000000, 0x2005c4301156400000000000000000000) :=
(br 80
(k 7 25 0x18635c18a6f8d510e38caf0578df08e184478db314718a910e2144b87d1aa5187098e1aa3247f1321aa5f86b8e31c21c26287f0eb1c64a93e1b619a708731c618a6389f17e30ca70638e3354708d71925986a8b312e31c4e99e1d620c4d8a70fa5b836cc519e334bb)
closed_108_35)

set_option maxHeartbeats 8000000 in
private theorem closed_108_37 : ClosedState 108 238 (0x1000000000000000000000000000, 0x2005c4301156000000000000000000000) :=
(br 82
(k 7 25 0x6a9d638c1d65792e37cc507195e498db0758950822a4708771c623c4b98a36c438d528c24c6d89712a3547098e26c428518df2f43ac718758e33146f9660e119a2f4df1963147594e0df3144787098e36c5389b10a1c6598bd27c3346b88f0be20c5486696628c4d8d513e1f463838cc525c36ca71965b818a6a8cd1b6758e10d51b6518c706698a6588b2ec1b6759860db314438e318e1d42bcc90fa214324b30cd26c618bb0eb2dca1)
closed_108_36)

set_option maxHeartbeats 8000000 in
private theorem closed_108_38 : ClosedState 108 238 (0x1000000000000000000000000000, 0x2005c4301154000000000000000000000) :=
(br 85
(k 7 20 0x2cc4886d132668971c61c23ac1a84d136224478e32a437ca10e131c3843a8a10f6244578b31d64a8759862340cb334e11c62dca500e26f9c65f89b0e129c37cb312a25c468eb2f43ac6d98a1b63ac38cbd12a25c3d8c31be31c678e128c18a334538a519e5b8628a528c638951865d8718eb17a3149f)
closed_108_37)

set_option maxHeartbeats 8000000 in
private theorem closed_108 : ClosedState 108 238 (0x1000000000000000000000000000, 0x200000000000000000000000000000000) :=
(br 115
(k 0 0 0x0)
(br 118
closed_108_9
(br 116
closed_108_21
(br 114
closed_108_28
(br 110
(k 8 32 0x1c61be24c47956234758718730de30c7593e26c3ac718fa34c408758e3344508d70df1c6284a706f8c92bc324ab0a228418a6586b11629c9f1ae2044d8851a230c7594a0c937ca9038cdf0e61c47586722c3287b1a21be3ac9b095244548cd17e196418a715625c196538970a214c990ab17e3ac2889714a4f8324df284498d719e58830cdf2e45e87189d1262844c8d714a06f98638c65916264508610ca35c679623ac37c758e318e538bf0bf18e548548d718e5c81fce311a2c45f8a711e30c678c72f42fc618b90f61bc548eb1624f8618c925ca30519be18e468cd17e2bc31c5e94e17a4486f8c727c758344eb1be38c990d124c0c937c758e319c324af1264d86f8e319228c5c8a712e4e8718bd17e31c7595213629c6891e1623ac718d12846995a14a1f45c8a317e30c32c5196227c5e8a919e5a8c1)
(br 105
(k 7 24 0xbd0db18a488c71a233c3448f10e3045a86d9320af38c7091216e4586d91a0c1132194708c717e314e31b6498578c51ae3845e8c71863446d92a08738c598b11862f46d9361c232c678db27c2dc618cf1b6314a70609c6384a10c110a1fc538b51a22bc2c4b71962645989f0b5142708c32940c51b44f88d38cab0b117633c608851922d433ca714a568b9)
(br 104
(k 8 27 0x19a5585e8992443d88f1ae31c4289b0de32c6285e88518a718c31763ac18a758c118e38c558cb28c3ac608cb1ae38c8d0db15e1f45c8c31d6498264ab11a35c6d8e30fe2ec264eb18e30c9507512a1325589318a1dc408851c62cc618eb2742745c8cf11e1dc428c519a2dc6b8eb2a438c258610ee28c5c84a8db1327588f1822a4468cf1665685e8950fa314758a917632c6b8db2d43ac7186d96a1b63e8ad1561b6498cb11a2e46b8c72941c6558c31762a43acb319e18e2646795a2d435ca516e5083346389911a3389515e2dc458850b70fa2f45089915a19c4588d19637c559c62cc5c8bb18633cb1)
(br 96
(k 7 20 0xb52bc9538c7087091e19236cb719e2fc1aa718e119e4e82d4e127c16a7095613e36c558b7186528678e31b6254648b117a31c31c9b13e2ec36ca510e568b903c8b50c616c3d8d51c6708bf11e2ac6d98a06f1b62fc168931662644787113a2ec3d8c538ca104f98a33c4a88310a18633c910bb22c30c9d0d62244d8c91726b85f8b716a538df)
(br 92
(k 8 28 0x1d63546b8e10659d6384668d52bc5986a8b31ae3149f07095e0f421ca919e1c43a8570ee2146b87596e1d6384c31664e8678bd18a354428b716631c4892e0831b67086319a3ac6b87596e1d64f8c710e508708510b62f43849d0b71b62cca112e354a307596e1d64f8709421ae2cc408df28ca70d518e3346b83accb1c2578759061ae1387592e1dc2f46a9461be538758d527c30c8116e58833ccb1aa5d8758cd0c229c5b8a11662049b0e116e35c7586f8b71865e87096632c2c4458a31362a46d93a0c52dc6f94e1c23aca110e27ca508317a3344f8751b63ac3acb70ee31437ca10659be588758e128c384a517655835cb710221c468b317631c6a9260cf2bc5b8df19a1c2538758e114e4d8a30ee0af3846d9763543ac9f1261aa528c72b40cb274eb102294548b317626c428d51b65a830c2288919a19c6397a354bf)
(br 90
(k 7 19 0x1f45e8a71aa0598e30349d3ac5786a9c21c62cc658cf2ac428274eb15e2945589927c38c3acb711a2cc4c89f15e2145f8cb31428c6587f1622144d8af1864a83549d0f22bc5b8d70fe38c28c5b98a1d64f8a70e32944289b28438c6a8bf0498c5034b70de21c3189f14e1c64a8709422146795a2ec548db)
(br 88
(k 7 18 0x19e24c6a9d631c6f8e316e1c635c970b72641c4638b71ae38c7085999e4f830cdf0e128c19e599aa2943ac718e127c5b9420c3384658c90d53ac5b93618e37c38ca116e33ca70cb0cf324498c71aa5f8758e30eb2fc3accb11a28c384a719e31cad0679d630c6f87095a38c6b97a0c3384718bf12e324ab)
(br 86
closed_108_32
closed_108_38))))))))))))
end Case108
namespace Case109
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 109 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 109 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 109 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 109 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 109 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_109_0 : ClosedState 109 238 (0x402000000000000000000000000000, 0x100000000000000000000000000000000) :=
(br 105
(k 7 25 0xb30f6142428598921943a84d94624c578df0e92043e8950b51e42a46093e30c588508790e62f4498df0452cc6191213e1424287b1461d44089b1522bc5992e1d22d45894e0e924c578c117a2cc508df2ac142608df15e254254a91562ec4b87914e3a48f1ce0b30ac3c88f0f62244985090e3a43a4812641ec4b8a911e3348b)
(k 8 29 0x6f8cb0c32445c83346727c3547f0853443d8c10b519a458668cb1be4b85c8c12a425c3486d12a1ec548b913e35c528d11824386f8cb152304688d723c1be658d716e4e837ccb10a354549460c3284518cb172314438910a12944a89f1c235cb30cd0cd1ae518891661aa3346b93a2fc689021be18a54837ccb1862cc870cd22c37ca31ae344930df2642d4e30a533c748668b518633c334678ad0fa19c548b11262d46f94a1ae33c810cd15a3446b92e1ae4e86b9661664f8bf1d238cbb14e1aa3a45d8cf0df2945f87490e28c4f88f13619e5c8e31c235cab0cd1822845c86690e1a24b8810bb2343446b93e38c2dcc319637c37c6696a1be5f86f95619a344930df1d24d82e46899a38c618df1d2518a72bc09b2dc6b8951262e4688c3334678ad1d25e8e7))

set_option maxHeartbeats 8000000 in
private theorem closed_109_1 : ClosedState 109 238 (0x202000000000000000000000000000, 0x1004000430b0300000000000000000000) :=
(br 86
(k 6 18 0xbb1d22344b87d16a2143448f0bd2a431c91136364738930bf2742f4648e911a2e44e8bb2ac156648a51262ec6e8a9224324468bf1d23649f)
(k 8 22 0xb51361be5386f9521be39c558d726418e748df254364688cf17a488748d72743244e87b13235c6c8b92bc33c3e89910e2a43b8d718e3c8738b9152274bb0b519e2545e8c90a71725782d4e91a22449b1ae468748748df29c4887391a2bc6c8d11765282f4e93742ec2f87511a34c688cf1b21ce558dd23c344698dd17a1fc478529762bc678d724c3245a8748d721c5f8dd0d724c31c5f94a192578bb1a24b837c748d724c3b8d91a60e92d45d8970ee34c6491a2546e87495e4f85c8c90a92fc6b86d12a34c17e748df1a23b8688b92bc4786892e1d24f8679260cf3a4bd1ba2d48506f8e922c3389b07e1ec1be2293a1be3445a90a1d2344738a71ae4c8d30e717a4386489d1b2478678bd2443c86b8bd24c37c648d11b25282d4e91be39c6892e2ec6e9060c918e748649be09f3a46f8b52142fc6e91e0c71d4458d729437c1f83a93a23c528991b25786b8dd2ec81))

set_option maxHeartbeats 8000000 in
private theorem closed_109_2 : ClosedState 109 238 (0x202000000000000000000000000000, 0x1004000430a0300000000000000000000) :=
(br 88
(k 6 16 0x1ce3745c8fe1be3d8850df27c39cb50e91a6114378dd25c2947393620c0be7492629c3a46791e1ce3749906311a26cad)
closed_109_1)

set_option maxHeartbeats 8000000 in
private theorem closed_109_3 : ClosedState 109 238 (0x202000000000000000000000000000, 0x1004000420a0300000000000000000000) :=
(br 96
(k 5 12 0x2f433c6895e2945c86791e20c2d4d70af1924f8678c924c588df)
closed_109_2)

set_option maxHeartbeats 8000000 in
private theorem closed_109_4 : ClosedState 109 238 (0x202000000000000000000000000000, 0x1004000420a0200000000000000000000) :=
(br 80
(k 5 16 0x2a46e8931122ec6b86b93e17e5a82d4cf1ba35c850bf2944b8e715a1b233caf0dd1ce588df)
closed_109_3)

set_option maxHeartbeats 8000000 in
private theorem closed_109_5 : ClosedState 109 238 (0x202000000000000000000000000000, 0x1004000420a0000000000000000000000) :=
(br 81
(k 6 26 0x39c539a23a4378d9156284bd08220c478bb0f23744b8891be1ba364b50e71ba2eca51ae0d92f4528b51ae5c8688bd1ba6089f0dd2b433cb1)
closed_109_4)

set_option maxHeartbeats 8000000 in
private theorem closed_109_6 : ClosedState 109 238 (0x202000000000000000000000000000, 0x100400042080000000000000000000000) :=
(br 89
(k 6 20 0x1ba608e91ae16a4489d1221f45482fc9512e588990d71923c8748992bc478bb14e39c27c5a8c112a35c748b128c528df)
closed_109_5)

set_option maxHeartbeats 8000000 in
private theorem closed_109_7 : ClosedState 109 238 (0x202000000000000000000000000000, 0x100400042000000000000000000000000) :=
(br 91
(k 6 19 0x33c5d86b9521ae2f88d0bf2545c87b05a899146364cf2144b8e718e34c35c5c851102214558d318e39c8f08f17631c6c93e1ae274348d31ce538638cf26c598ad)
closed_109_6)

set_option maxHeartbeats 8000000 in
private theorem closed_109_8 : ClosedState 109 238 (0x202000000000000000000000000000, 0x100400040000000000000000000000000) :=
(br 97
(k 6 16 0xdd17e688d31b22dc638df1ce1ce5c8568bf1b22c42b88716a31c6f92227c3746891a0d12b4608df20c31c7394e1be39cb3)
closed_109_7)

set_option maxHeartbeats 8000000 in
private theorem closed_109_9 : ClosedState 109 238 (0x202000000000000000000000000000, 0x100400000000000000000000000000000) :=
(br 102
(k 5 14 0x1762b45c8d91a21824385692e2546787f0ad1665b86b8c91a24d84689b15a558bd)
closed_109_8)

set_option maxHeartbeats 8000000 in
private theorem closed_109_10 : ClosedState 109 238 (0x102000000000000000000000000000, 0x100604000224480000000000000000000) :=
(br 96
(k 6 16 0x2d41bcaf0ba25c438698bf24c2bcc90f218e224418bd1a63e8448b508220c2e87312225c498e322c35ca91722ac628d9)
(k 8 26 0x8334c6589b0da2fc31cd519e2f4718e119235c1bc468650fe2dc718e10e635c5e96a19235c5b8bd16a33c3d8e325432c5b88d156384718bf1a64e838cb517a364af0c71b219e698e117e1c2578cb21431c6c8ab11e2bc698b717e33c7092e1562dc658e119e2f45785790a324718d72043145f8e11a62bc5e86291618e38ca7099136314850d92340f6638b525418e3d89724c6b9521b231c354871a61923486c9322541b232cb52343247b0c91dc5e85b90213a2f45b8d320c2f4851c22fc678d72242142742887b102214708ab17e5786385f24c2fc709521324b83e8c51c22a48f17a38cb105c8b131c578a91b21522bc8f12e18e364698e112e23ca70bf152558628c71c238c951ae1b234c6b91233c9106999e1cc4789d17e2a4488931c2324658bd1aa35c7194211a27435c811121ae314ab12e1b45e8cf162354a3))

set_option maxHeartbeats 8000000 in
private theorem closed_109_11 : ClosedState 109 238 (0x102000000000000000000000000000, 0x100604000224400000000000000000000) :=
(br 79
(k 6 19 0x1fc5887107224c678851361ae578970d92845f8e11a61722846c96a1ae2d45c8d528c31c5f8d72dc2d4698e11b2538e3)
closed_109_10)

set_option maxHeartbeats 8000000 in
private theorem closed_109_12 : ClosedState 109 238 (0x102000000000000000000000000000, 0x100604000224000000000000000000000) :=
(br 82
(k 4 6 0x17e3141dc4f9b2354708e3)
closed_109_11)

set_option maxHeartbeats 8000000 in
private theorem closed_109_13 : ClosedState 109 238 (0x102000000000000000000000000000, 0x100604000220000000000000000000000) :=
(br 86
(k 4 11 0x19e10a2bc5f8c918a638bd1362a46c8e1)
closed_109_12)

set_option maxHeartbeats 8000000 in
private theorem closed_109_14 : ClosedState 109 238 (0x102000000000000000000000000000, 0x100604000200000000000000000000000) :=
(br 89
(k 1 1 0xc5)
closed_109_13)

set_option maxHeartbeats 8000000 in
private theorem closed_109_15 : ClosedState 109 238 (0x102000000000000000000000000000, 0x100604000000000000000000000000000) :=
(br 93
(k 5 16 0x274578c115a2a438c5c93217e34c8114217e498b319e1822fc5494a14e5185a8e32dc5e8c9)
closed_109_14)

set_option maxHeartbeats 8000000 in
private theorem closed_109_16 : ClosedState 109 238 (0x102000000000000000000000000000, 0x100600000000000000000000000000000) :=
(br 110
(k 4 10 0x1bcbf16a22c4489d1463246b8bd)
closed_109_15)

set_option maxHeartbeats 8000000 in
private theorem closed_109_17 : ClosedState 109 238 (0xa000000000000000000000000000, 0x100700000220000000000000000000000) :=
(br 87
(k 6 21 0x688991ca39c568588e519627c5a8d31ce4d84d8d124c26c9507099e538679162fc3443d82f08e194538631322344a8b516e34c7393a09d32ca10e515a0e42d86914234c618e728c324618e71ca478a50e717e558d9)
(k 8 26 0x18631c4c85b10a1f4668951ce3841a2628c70e72544e8689321f4728e12c43845a86511a394738d312e3546193e22c6c85a88b11220c6c8e71aa5186599e1a223c3689d14621c6c8e71ca33c33c6896a5384d88b0721bc6386318a264364650cf24c518910e12045888d1122fc728e718656834c851b22fc728e70d10ee39c6c91210233c8d0e127c4e8a72dc39c618d51923644586195a1c25b84b8d529ca109311227c478d50d929c324850c91c4488b11021c24e8709322d4314a117e3947394a17e23c3485f0ca24c4689913e2b444857122394518274c9284738c309b1220ec2b8850fa21c468991122b4478e11924087096e2d42fca508f334a906593621c4f8991162842dc5a8e529c488e70cd23c698d50cb1aa274698e51c2588738d52fcab))

set_option maxHeartbeats 8000000 in
private theorem closed_109_18 : ClosedState 109 238 (0xa000000000000000000000000000, 0x100700000200000000000000000000000) :=
(br 89
(k 7 20 0x3346289d0e726c384931aa33c1965889d16a4486590a16232c7092e1c25684d85713a2247096e1a63845687396e214359020f23946186b13a23c4d8970c32b4668b72a439c728d519e518548e12942d4548890ba28c368a51ca33c990cd1aa30c334a914a2dca10e71ca33ca70e710229c5187314234caf)
closed_109_17)

set_option maxHeartbeats 8000000 in
private theorem closed_109_19 : ClosedState 109 238 (0xa000000000000000000000000000, 0x100700000000000000000000000000000) :=
(br 93
(k 5 12 0x588e717e2945586895a1ce5487295e11e4f8578e7152538578b52cc324a1)
closed_109_18)

set_option maxHeartbeats 8000000 in
private theorem closed_109_20 : ClosedState 109 238 (0x2000080000000000000000000000, 0x100708281a00000000000000000000000) :=
(br 80
(k 5 18 0x26c5186b1562544188d13e2c4578a914e2b470885394738d7)
(k 8 29 0x5a8e71ca3345e8d118a1ca38c739721a47093618e334a508f17a384668d716a32c3790a0d518e2d4e51c62943a8d721c3445e8e11ae19a2f48f0d230c3a86894a21c6c95e1ca4685e8fe15e3346187517a20c6387f0c72d46b92a15e2343f8bd1ce3446c8cb1ae23c990b50ea1fc4686c95a264458c712a3545e8e72ac23c3e88d0c70e630cad09917a32c851c23348909910a294338c71ce254708708d92b43946c95e3346892e09b1ce7289519a35c39c6b9721b2394628cd1725693a1ce38c688d90d12f438c9d1ae3346a9461360543f8c70ca1cc2f89711a1b2578751a21ce528c30d12d44a8a31c235c9f0709ca38c6a8e717230c2e46a8e328c4a8d71a2538728619c61c23344e89711e30cad0b91c24f85792a28c3647094e3446b95219a38432c850c331c3947f0e51c24c8728c717232caf0d125c4f8719461c25487193a58838c708bd394b3))

set_option maxHeartbeats 8000000 in
private theorem closed_109_21 : ClosedState 109 238 (0x2000000000000000000000000000, 0x100708281aba180000000000000000000) :=
(br 92
(k 6 22 0x728e716a164318611c61bc6886b11a4d83e8cd0ea3444695a1ce478e11ae1ce35c9d03796a2743387388f1c226cad11a344990d51ce35ca50e31ce3946b9520d917a728e71a23346a9461b239ca7)
(k 8 22 0x1ae1c631c628dd0659ca22c338830da35c648cd1ba3449705e8d11b2324cb1c635c9d0274cb1c6728c71b24c8e112a5a8394c513234439cb51060e72646c8d119a5e8e31aa518688e31ba31470835ca310e5a86b8c71ba428bd2941ce31cc50c5274394d50d91c22144d8d513a35c7397a294648648d912a314708d72d46894e0719ca344668bd1c222463838ce5244cb0bd11e334528e318e3747094635ca90e7132354628dd06386b1ba24c728911522046681a658d11c21ca244718471ba384324990ea18e4786392a2146894e0c739c32cdd0e618e4089111e2a4708cd22406f0d62646286510226c6e81a658e1234354a30e11ba29c518630ea3344787298a3446a9860719ce638c50c528c4b8e1294196384e512a344648d92f4ad))

set_option maxHeartbeats 8000000 in
private theorem closed_109_22 : ClosedState 109 238 (0x2000000000000000000000000000, 0x100708281aba100000000000000000000) :=
(br 79
(k 6 12 0xe530c468e71c23245a8658d91ce38c6a9461922d4394c30c32941d45a9465686c88d19239c5a8a50d92b439c6b9521ce5197234438ccd)
closed_109_21)

set_option maxHeartbeats 8000000 in
private theorem closed_109_23 : ClosedState 109 238 (0x2000000000000000000000000000, 0x100708281aba000000000000000000000) :=
(br 80
(k 6 23 0x12220c548cd1462643789718a728e10f2658e30e31ce5c88f1923641c6728d91922e4a70668f239c719860d91926a8cb27c354a509717a324478d914a1dcad)
closed_109_22)

set_option maxHeartbeats 8000000 in
private theorem closed_109_24 : ClosedState 109 238 (0x2000000000000000000000000000, 0x100708281ab8000000000000000000000) :=
(br 85
(k 7 17 0xe51c6204cb12a1962b48f1aa0e51ae658d514a23c384ad17a448e704688119a38ccb1b223c5e8951ae48819a6a8ad18a728d91ce2f4a10e31aa39c6b9321ca3644a861116384668e31aa5182f46c8e1192658738dd1c238ca30cb28438c871ae548728e1152224348ad0ee28c4a8731162645e8a71b25c8708e71ae2d46a8e319228432c648b52b4364b90e33349f)
closed_109_23)

set_option maxHeartbeats 8000000 in
private theorem closed_109_25 : ClosedState 109 238 (0x2000000000000000000000000000, 0x100708281ab0000000000000000000000) :=
(br 87
(k 7 16 0x7087d1ba38c658708d119a2f4810e31ce344668a912a438668bd234374738e30e71c65488d1a26186e8e10e332c384c327c384688cd11a2743849f152528c90728e332c6892e1c62e44a8bd19239cab0729962b44589513229c528c3192508d9)
closed_109_24)

set_option maxHeartbeats 8000000 in
private theorem closed_109_26 : ClosedState 109 238 (0x2000000000000000000000000000, 0x100708281aa0000000000000000000000) :=
(br 88
(k 7 14 0x1ca39c38c6196a19a6483145a9ce384c70e319642838ccb2a457831ce71ca38c31cad0cb2e47093a19638c6a9461c639431ca313a2a4578e1294324718c318e354688af25c38c658a714a23c6487295e50839cc719a38c9f)
closed_109_25)

set_option maxHeartbeats 8000000 in
private theorem closed_109_27 : ClosedState 109 238 (0x2000000000000000000000000000, 0x100708281a80000000000000000000000) :=
(br 89
(k 7 21 0xd504c996354b51c207396a334cb2442d43188f1c219a488e31a22f46295a1964282f46a88f1622e44f996294708d7274394738551022543948f10a26c538c513a2c46e8ad1c234497030c668ab32ce51ba3444389b14a384718d72a417a728cd1c63546294628439419a568cb1a254832ce52444c8b914e2746b89517a19a2f4a30e31a23247094a284af)
closed_109_26)

set_option maxHeartbeats 8000000 in
private theorem closed_109_28 : ClosedState 109 238 (0x2000000000000000000000000000, 0x100708281a00000000000000000000000) :=
(br 91
closed_109_20
closed_109_27)

set_option maxHeartbeats 8000000 in
private theorem closed_109 : ClosedState 109 238 (0x2000000000000000000000000000, 0x100000000000000000000000000000000) :=
(br 118
closed_109_0
(br 117
closed_109_9
(br 116
closed_109_16
(br 111
closed_109_19
(br 105
(k 7 22 0x5b8d51360d526c5b91224c354911760d92dca107396e4f83545d89f39c6794e2a439c688c925c1a229c5e8911522d4e71761fc578bf19a33c6e9661aa2ec5982ece72e45393212a2343288f1062844d88914e25c5b8384a931c2f43f97233c6a9460a313e2ec539ce55851962304628e5)
(br 103
(k 7 26 0x6e8e51022d4588c90d9192304950e51ae2cc649261ca528d10e123c3645f8c91a23748d0e115e364478709262d4598bf28433435ce517e2dc688dd2241625b8cb15a2fc448d71a24d8468d10e22c45b872936314364850e52cc5a8a51824c86c8bf16a35c688a519a3048b0c11562fc598b11963246893e0b318235c6c9ca518a70e514229c3946c95e304870bf10e28c4b8a109e1dc38899196344e30d91ba384c706e8d7394bb0659b25c8bd)
(br 96
(k 8 29 0x1862ec2c8b50ba1b45e8891962cc6e88b06b8dd394719461ca38c6a87d0d621459872976314394b71b24c87191e2741ca618d716e2142846e9662f49505b8d539471832ce516e3144e8dd2d46892e16a37438c468f21ac3748713a254518711160c3394bd1763646888f0e317a668c524c3944a8710e328c628d51b2638234e31ae2f4478a10ee2e44e8bb18a528334e518e314688d71ba54818e618a53947195a0b515a364658c738caf17e0c30fa2a4e33241aa2ec569ca4f8374e52ac38c6186192a2bc5b8a513e31cb1)
(br 95
(k 7 22 0x5898e36439ca70639ce38c9d15e25c528738e31122546e8c912223c628971622946195a1ce5486a88f126344588dd2ec38c738738ad14a4889b15e2a4588dd12a558738c716a30c3644894e25c588a90e72ac648bb1123449f0739b250839cd92dc598e1)
(br 93
(k 7 28 0xd71c61bc990d52e41c64c90217a428890c30d52e44091a1ca3648f0e61862d4718d91aa518718e70c62345b8810d22241b24c8fe4b8cd13a1ce35c5c89d19a5287195a0e731c669221861a43984f1722f43f88b15a1ca5289119a5087392618e2742988111e244528b71ae548618cd1c6588c906a97218639ca714a2c44b8a11922444993e19a364af0cd2cc688dd)
closed_109_28)))))))))
end Case109
namespace Case110
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 110 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 110 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 110 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 110 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 110 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_110_0 : ClosedState 110 238 (0x404000000000000000000000000000, 0x80020204048400000000000000000000) :=
(br 80
(k 6 23 0x39cc12ec6789d0e71a24b88116621c2ec679162444a8770f229c3644a88716639cab16224c364b91aa2f46b8e1)
(k 8 31 0x2ec608770e635c568cf26c4e86c8e9162304a70648d719e4d8e9186488738f21b22c4358cf1922747f0e915a3545f8b71a24b86b8bb12225c678d10d63547b0c720c3045c8bf15a354679461b239c6b95218e3446a8c10c132426c6f0f625c2dc6a95235c8b1c20e73646386d0ad27435ca91aa384930890ee1fc5187b12e33c6b83d8d108e39cad1c218e608568490ea28c911aa4285c8b713a0c1364a70a71463d8d10e7192344ad0a3244588d71c23548706c97e3246a8c116e1b2568850e6384738d726418239cb116e28c6b87518e1b24e84e90a1b235c7392218e2fc738d7264364b92ac3643486f162224748cf1ae384498c32f412431c6c89b1d43046a83d0d526c428a919e458c31ae38431c6c8cf2ec81070982364738d517230c6b91e1b23a4738990d928c4588f0d72a45f8871aa384950568bb1ce6c93e0e131c608bd18627cb3))

set_option maxHeartbeats 8000000 in
private theorem closed_110_1 : ClosedState 110 238 (0x404000000000000000000000000000, 0x80020204048000000000000000000000) :=
(br 82
(k 2 3 0x1d239cd9)
closed_110_0)

set_option maxHeartbeats 8000000 in
private theorem closed_110_2 : ClosedState 110 238 (0x404000000000000000000000000000, 0x80020204040000000000000000000000) :=
(br 87
(k 5 13 0xd518e20c478951862ec5e85b8a31662e4e117e2944f8d9)
closed_110_1)

set_option maxHeartbeats 8000000 in
private theorem closed_110_3 : ClosedState 110 238 (0x404000000000000000000000000000, 0x80020204000000000000000000000000) :=
(br 90
(k 5 14 0x1b231c4d8748c321433c971761864086c93e1b2548b114a2ac738e1)
closed_110_2)

set_option maxHeartbeats 8000000 in
private theorem closed_110_4 : ClosedState 110 238 (0x404000000000000000000000000000, 0x80020200000000000000000000000000) :=
(br 98
(k 2 3 0xb3384c1)
closed_110_3)

set_option maxHeartbeats 8000000 in
private theorem closed_110_5 : ClosedState 110 238 (0x404000000000000000000000000000, 0x80000200000000000000000000000000) :=
(br 113
(k 0 0 0x0)
closed_110_4)

set_option maxHeartbeats 8000000 in
private theorem closed_110_6 : ClosedState 110 238 (0x404000000000000000000000000000, 0x80000000000000000000000000000000) :=
(br 105
(k 7 18 0x35c598bd0c530430c558d728c578e30ad18a15e3a8bf1c61e4378d717a4c8518fa1562bc2b4c30fa35c7191e0c32b45e8ab18a4982fc4d95a528608991c624c5289521c458568c117a2a4428b518a2ac1784111a1dc7189515e508cf)
closed_110_5)

set_option maxHeartbeats 8000000 in
private theorem closed_110_7 : ClosedState 110 238 (0x204000000000000000000000000000, 0x80400000883000000000000000000000) :=
(br 99
(k 5 17 0xcb27c618d10d12444d87d14e2646289510e36c36c619762cc5c8e1)
(k 8 34 0x2ec688618b118a38437c9329c1962ec3487d0ba1c4488e117a4a8771a218c32cad13229437cb5142438850ad16217a5387b16a214509060c33a4659b21be354a30c33346d8688528851323445a90214e2ec7f0ee2b4608a31b63848f09310a28c568d916a2846d81e4d51d21fcbd1c234497024cb132c618971063a4708bd11e3646d8cd22c1b6538ad1be3144488f1863841e46d8ad1c22244e8df1dc17a2492e1b6508629061aa658588bd1b6458d92bc37c6585e89d1dc6886d91e19a4586d96a3843a4608cd12e2742e8712545086d87711e344870bd2bc1d2618bd1b64286f9321b62f4659461be529661aa32c5687110222c4c8c111e224618d11b66984487119622c3d8a31822b46c8d11b64d86a8df15a1ec588b513622c688569b638422c4d8b31b6384af1b234c1c43f8b11162443487310a2d46c8d12f43547487310622c4789b112334688c31b65393e1a23845e8cd1a63a4b9))

set_option maxHeartbeats 8000000 in
private theorem closed_110_8 : ClosedState 110 238 (0x204000000000000000000000000000, 0x80400000882000000000000000000000) :=
(br 84
(k 5 16 0x628a10a2304748db1c20e118a6a8e90fe36c538491825e85e8b32645a86a9161b62eca50db1be588d9)
closed_110_7)

set_option maxHeartbeats 8000000 in
private theorem closed_110_9 : ClosedState 110 238 (0x204000000000000000000000000000, 0x80400000880000000000000000000000) :=
(br 85
(k 5 14 0x638df0db26c608254d118a2743e8c318e2e46d94e1d236c9915e132518e1)
closed_110_8)

set_option maxHeartbeats 8000000 in
private theorem closed_110_10 : ClosedState 110 238 (0x204000000000000000000000000000, 0x80400000800000000000000000000000) :=
(br 91
(k 7 26 0x1aa4e84f91e1cc2d8709423a45c8658a12342b4708c718a18e5090218a4285d8c725c3549b1be29431cb50c715a3a45d90e0b927c8b1a630412e30c608a53344f8e12cc2cc99146172384448751822d4438659162cc518991d22946f94e18a55829c5d869354608b31723a4a9)
closed_110_9)

set_option maxHeartbeats 8000000 in
private theorem closed_110_11 : ClosedState 110 238 (0x204000000000000000000000000000, 0x80400000000000000000000000000000) :=
(br 95
(k 6 24 0x6d8bd27c7487492e1ec5d8a91a2304598618b31622a4990b114e14c598a9176334950e91863e8748db2142b46195e19a3a46d8c717a2bc3e8bb152344910ad1865585a91e14e3347494626c2bc6894a14e5b8d3)
closed_110_10)

set_option maxHeartbeats 8000000 in
private theorem closed_110_12 : ClosedState 110 238 (0x104000000000000000000000000000, 0x80600402044880000000000000000000) :=
(br 80
(k 5 16 0xe51b2334658b31762dc2dc8f0cd12a23c6c95e2447086c8e52945e8db04d9ae2bcc10e516e35ca9)
(k 8 28 0x19a628e116e33c658669320cc6485e92e0ca4a80bc608d217c3a8c92743247089517a24c608bf12e36c7707298a324679360c9394658e12c42547088116e2c4264598e125c2bc6493a36c5e90619a1fc438e112e1dc334950f236c5d8f635c2ecd90bb17a1d43b8e518a32c6c8d709912e588b7224394608d7196364558e10f63348b0c111619c3787b12a35c438cb1b233c3349d09913a428728d92ac6d8e123425c378cf16626c468d90e51b23849d09d20c2746691635c6d91e19e2ec5e8af0d72cc5b8bf07d3347094608519e264cd1b23941663b8fe166394648e119e3648d0cd22c2ec9512e35c22c558bb17e3845b9461ec3645d8bd1c24986c96236ca50af126204608bd18a36c5d8ab13216e708528e12543946293620c3946790a19e3848d1b235ca908b1522042a869156304628d91ae1b2468628cf26c364b10d71ec394991c25c8658c515e234558668bb2fc35cb91ca33c91))

set_option maxHeartbeats 8000000 in
private theorem closed_110_13 : ClosedState 110 238 (0x104000000000000000000000000000, 0x80600402044080000000000000000000) :=
(br 83
(k 5 18 0x35c5f8e50d726c364830fe2bc35c7b1221ca4c85d92a1b22ecab12e1ae5987294a33c6d8e1)
closed_110_12)

set_option maxHeartbeats 8000000 in
private theorem closed_110_14 : ClosedState 110 238 (0x104000000000000000000000000000, 0x80600402044000000000000000000000) :=
(br 79
(k 6 22 0x4c8d91761965387309921c418658cd22c4d8c50d917a32c850bb172364910b91b22ec9d0911763f8970cb2ac6b8b10cd1762fca304c99a2c45e8d92bc6d8e1)
closed_110_13)

set_option maxHeartbeats 8000000 in
private theorem closed_110_15 : ClosedState 110 238 (0x104000000000000000000000000000, 0x80600402040000000000000000000000) :=
(br 86
(k 5 18 0x608cd3844c86690619a4889d10a182334a90bb2846489b1ae1ae468b11ca364384b9)
closed_110_14)

set_option maxHeartbeats 8000000 in
private theorem closed_110_16 : ClosedState 110 238 (0x104000000000000000000000000000, 0x80600402000000000000000000000000) :=
(br 90
(k 5 17 0xd919a25c4f8a30c529c3346596613225c4787d082274588e51c2528b915217632c851222b4608db)
closed_110_15)

set_option maxHeartbeats 8000000 in
private theorem closed_110_17 : ClosedState 110 238 (0x104000000000000000000000000000, 0x80600400000000000000000000000000) :=
(br 97
(k 5 16 0x2c45e897364648bb05e8c13645d94e12e40835c2b89716a6c93e2cc5688317e2645b8cf)
closed_110_16)

set_option maxHeartbeats 8000000 in
private theorem closed_110_18 : ClosedState 110 238 (0x104000000000000000000000000000, 0x80600000000000000000000000000000) :=
(br 106
(k 0 0 0x0)
closed_110_17)

set_option maxHeartbeats 8000000 in
private theorem closed_110_19 : ClosedState 110 238 (0x4000000000000000000000000000, 0x807104055d9000000000000000000000) :=
(br 83
(k 6 17 0x394a51ce14a36cbb0e52ac418910e51b619a5988312635c9f13233c448364cb30c394c70d11c639c728689761f46793619a1b65d8830bb2743989b13e35c6187298e568718cf1861863e8791162cc6d9461ce394bf)
(k 8 17 0x668d932c1926f8d71b23347189d1ce36c4b9761ce31c5d86188f13a37c6b9921ce38ccd0cd17637c6193e19a438db1a6518738728931b6344bf0e72ec6f94a1ae1ca31c3993221c698728e72944d8d91c61ce23c719920c938c738c31a65f95a1863243246c9161ca5f87193239c244738a515a34c618e319e2ec649a21b230c3948f0ea1ca5f88b176234688e727cab0728d32b4658df0e51be34c990718d32b46f8cb0952ec9f07395a32c5587712a37c6993a0cd176568df0d134c6594a0729ce33c6b99236c6694659832c7199239c6d8648d91c632c698d11765683246895a1be35c9f13234c6586d8e71a632ca32ac32c6399e1962ac4a88b11e39c3947397633ca50cd2cca1))

set_option maxHeartbeats 8000000 in
private theorem closed_110_20 : ClosedState 110 238 (0x4000000000000000000000000000, 0x807104055d8000000000000000000000) :=
(br 84
(k 6 14 0x1be0c9394738e31a2598739760df3246c8d327c448688911b226c718d31765681f44d9ca39c6d8d12fc39cc70689ce33c7189b18e538d7)
closed_110_19)

set_option maxHeartbeats 8000000 in
private theorem closed_110_21 : ClosedState 110 238 (0x4000000000000000000000000000, 0x807104055d0000000000000000000000) :=
(br 87
(k 6 21 0xdb264618df3244486f88919e4b89d1221be418334638771062fc5384b0d6244ad1be2eca90739924d8ab0cd17637c6193e1ca5085d99638c698d9)
closed_110_20)

set_option maxHeartbeats 8000000 in
private theorem closed_110_22 : ClosedState 110 238 (0x4000000000000000000000000000, 0x807104055c0000000000000000000000) :=
(br 88
(k 8 26 0x1ca37c9d12a1b4b30e51ae0ea6c87b1b61b49b0e519e488728728cf0e21549d0ca36c6b8e70df2ec394649225586b86d17636c688cf25c32c6489720c1be648d110638c598a519e1dc6689121c192344df19620c3687d19e2ac66916186344659260c937c658790d11b2528930d13341926f88d1a2568d7284394618728e71c6668cf0cb1c633c468b30a21b43a8d71b62aca10e31f43448329c32465826cd11ce3344b8e337c679121ce32c678c30e51c6669320d7192728cb19a38c3646f8cd294324ab18651838c599be26c33464871136508ab0cd22c37c991061ce6c8910cd1c61be528651022244a8db122538d70e328c9f0739be176334a30c91564f8d72a432c718d92bc394bf)
closed_110_21)

set_option maxHeartbeats 8000000 in
private theorem closed_110_23 : ClosedState 110 238 (0x4000000000000000000000000000, 0x80710405580000000000000000000000) :=
(br 90
(k 7 21 0x1961a2334718bf294394738d321c39caf0cb29c4d84387194a2045d8b311634c9d0cb1c6418718d913a254538830f234ca312e2b439c5486f1be2cc4188b1ca34c9906713a1c4728cf15e2645488b14634cab0df1ca1dc668831b21ca2bc9b0cb29c17cab1522fc38c5f93225c5196230c28c6c8d31864f82fc408a939c618cf1a6638db)
closed_110_22)

set_option maxHeartbeats 8000000 in
private theorem closed_110_24 : ClosedState 110 238 (0x4000000000000000000000000000, 0x80710405500000000000000000000000) :=
(br 91
(k 8 30 0xe7324498688c30f218c3a88717e32c698711121c65d8598da31c344972b437c458bb03631c3a8e527c1c6649361ca4e8d70c31a622c4d8cb1ae3246393216638c3949d0d721c6789b093136418728cd22c38c890669663446792e0c319c990df1764f8bf2c43443a88719e132658c32d4334658e316a2ec478c30669625989d13235ca70e514e22c638bf1ae5482ecd10fa33c5f8e51522746b871192558668d729439c718cf16224c698e50728e25f87394e192559461923444487713a2cc176688c927c528a91a61e44986f94e33c478cb1ae50838ce719e32caf)
closed_110_23)

set_option maxHeartbeats 8000000 in
private theorem closed_110_25 : ClosedState 110 238 (0x4000000000000000000000000000, 0x80710405400000000000000000000000) :=
(br 92
(k 8 22 0x718bf11e2dc4987d14626c698c71b21be31c699861be2dc438ad0a61fc4d8d90e730c3e8d318e468738c30d127c698a32cc38c618bf1161862fc850e334c39cb51461ce30cb315e4c837c728bf214738cd1762bc4d8739461ca599921b230c5d8bf0e51ce4c8931461b21ec5d8d12b4214738d11c66494a0bf38c6c8e519228c5795608737c328e51362fc5b8930df2942dc4989b1764e86f8bb30c38c7d0e7176598a30c30fe22c518bf264394649560e73247195e588729ae1be1bc538a91b235c35cb70e52642cc5d93e2ac39ca51262bc5a8e31a622ca10bb1b2334598ab18634ccf)
closed_110_24)

set_option maxHeartbeats 8000000 in
private theorem closed_110 : ClosedState 110 238 (0x4000000000000000000000000000, 0x80000000000000000000000000000000) :=
(br 118
closed_110_6
(br 117
closed_110_11
(br 116
closed_110_18
(br 112
(k 8 29 0xcd1965689f1160d3294338691063243349906e1b44988b13e15a4b89b1425b815a25c5b85727c378db1026997a15a6a8698bb0cd2dc6b9520bb1c66694e0e31b6669620bd1a21046d88712a699661a62cc5b8e31aa5185e8c51c636c2b4628b325c10e6593a16e498598791961ec4991e19a538629060db34c910b71b62745995226c15a6993e15a2cc718698b31c65289d284458b10d312626c4593216e38ca32bc38c6a8911663444f85d9462bc17a5d90e2c44e87198a2544c8db2d4558b91ce1a632c254a311a334598598d725c2dc9b0cd2b42f47389d12a2cc8f0b718a32c7395e1ae5c8569562d4c1)
(br 106
(k 7 23 0x7385b8c126c37c990c11924a8d11b60c11be738e318636ca70e714e22c4b8b70ee344678c31b6528608df18a1dc6b8b70fe32c6993a18230c5f8a712e1cc3d8b714a2644e8cb18a2f46495e04a976324688db39c678cb1062fc629620b90de16c5887b10e25c4188914e39c6b89337c9f0c918a26c448e30649be4f8738e32e438c8d17a33c2bcd316e35ca915a17638c5b89717e2b45e8c119636cb50689be2b45e88319e32c6d942176324c7)
(br 98
(k 8 25 0x1a639437c9b0b91bc5f8718df23c38c9712621c6c86f8cb16e3946c93216e32c4a8990ca2ccab0e53046d87185791e3642bc6c8ab19e4b8750df26c394990cb254598db3243045b8831321bc658c7172364394c916630c8d0bb126394678db244394578d92f41be648db1262e4638bb1662f4719520e32ec2485f0e21a4448911ca2e45586195e1ec5e8a918e2d45f8b727c37c6387296e196578a90d92ac608cd1b61ca5e9420e332c578a91562f44987197227c32c718b9156509620bd1b67294e1422cc3c8971263646985b8a938c538bf1b6528658b71862ec698990ee31cd7)
(br 96
(k 8 25 0x192728e70568d739c728728d91b64c9621ce3943e8658d731c4b8cd0d71221bc4b8cd18e1ac991662fca305e9ce39417c3a8cd28c5986197625c39c619221fc458d118e2fca70498a30e2738e50e529c3086f166324618992ac14e2ece72bc176738930e52143b8bd15e31c344ab1ae5489b0d714621c5587d1921ce5886687910e1f45594e30c3b8c71362245796e0cb14e21c5687714631ce7274192548c70d62443a87d1a212e31c6897a18e4c8931361b6558728d9132334a70649ce35cb715e2cc6594217e2c44c8590f228c4587b12e2dc638b318636cb50e70e71ae5b89b1561ca35c99142234458af2e4698df)
(br 94
(k 8 24 0x1a63945d8d70ee184618d12b41ca568cb2cc18634c6895a32ca505d8d12b4970ad1964f87187d12a33c364a519636c568c316a34ca30638b519c364649162cc699561ce394b70e51ae4983446995a2cc394b706d8b339c718b51a651869956508518c30f231c4589316a33c5b8cb1a25382fc6b881394738739221ce508ab19e38cb90648c728c38cb70da2244b84895a1bc678a716a20439cbb0e528431cdb0bb1b6528738db16e558931ae34ca90e318634c6c95e0e51763446195a1ca36ca315232cb1)
closed_110_25))))))))
end Case110
namespace Case111
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 111 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 111 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 111 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 111 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 111 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_111_0 : ClosedState 111 238 (0x408000000000000000000000000000, 0x40101008286aa4000000000000000000) :=
(br 69
(k 6 16 0x4b86994224c5985f9321d46b8394a11322e4af0729423146b94a20c142398cb1723c8c10a536c2946285f1b6304418991ae2cc910b9182196508c91b63f8cd)
(k 8 25 0x658db0db1821f42d89917a2e47291e3342846b8cd2cc19236caf0de3345a8630e235c5e8cb21432c5c8d32941dca90af2fc30c628c916a2bc6d8509662945f87299649836caf0a124c394cb1ae19c698578b2468698e51aa30c648478ea1ae2cc628661ac388db0c3334334a91821962cc6b91a2e43245c97e3d8648649262943545099a19636cbf0d5192548d725c17e698491aa2a4608bd16a2e4728d70e51822d45c9961a62945c8f230c648fe38c30c3247116a32c718618c51e43e8af132304196599b64186182d95e1d436c658c5182324470cb20c2a8bd1322e4668d30db2fc2847f0bf17234c8d0a1172354970b938c2fc3887718a1942a89d0863945e8cb17238c7b1ae438548b90bd14a35c6186d8c30143e9663244e832cdb0de418e30d713a34c870f22645a8d524421c6487d1721ec668911821c64b8991aa394b1))

set_option maxHeartbeats 8000000 in
private theorem closed_111_1 : ClosedState 111 238 (0x408000000000000000000000000000, 0x40100008286aa4000000000000000000) :=
(br 108
(k 3 7 0x1665c8a117a1d4418c9)
closed_111_0)

set_option maxHeartbeats 8000000 in
private theorem closed_111_2 : ClosedState 111 238 (0x408000000000000000000000000000, 0x40100008286aa0000000000000000000) :=
(br 74
(k 5 21 0xaf19a1c4408d318a2c43d8a5152186428911ca32c36c6596a22432c7f0cb20c20c578cb2f46b8d9)
closed_111_1)

set_option maxHeartbeats 8000000 in
private theorem closed_111_3 : ClosedState 111 238 (0x408000000000000000000000000000, 0x40100008286a80000000000000000000) :=
(br 77
(k 6 15 0x18638c36cd512a32c7289110225c6c86a8d71b63245f9521962d46a8bf1b2394b108917e32c5a8951b65784b8d71ca364b30d514a1bcc1)
closed_111_2)

set_option maxHeartbeats 8000000 in
private theorem closed_111_4 : ClosedState 111 238 (0x408000000000000000000000000000, 0x40100008286a00000000000000000000) :=
(br 79
(k 5 17 0x628b31321746b8e512a2e43c8c310e32471838cc31ae54838cd312e324b10db2d41e4af)
closed_111_3)

set_option maxHeartbeats 8000000 in
private theorem closed_111_5 : ClosedState 111 238 (0x408000000000000000000000000000, 0x40100008286800000000000000000000) :=
(br 81
(k 5 11 0x32c578c31721725a8e30cd19638cbd0db1ca2e49d0db18a2e4728e32c46c8d5)
closed_111_4)

set_option maxHeartbeats 8000000 in
private theorem closed_111_6 : ClosedState 111 238 (0x408000000000000000000000000000, 0x40100008284800000000000000000000) :=
(br 85
(k 7 26 0xd50cb0e630c6a8e31462e45e90e2cc34c7291e17a4b8608db2bc3946a90a18236c69916095172658d515e4f82846d35c354658951ae36cb50d517228c3c8850ea39438cb511623c2c4c31fc16a6587294236c304af1ae4d8224e51aa38c388971662e46b8db2941c6658af0c11ca4d8b317a35c830a51121d43f897166194508b117a6c8698d91463946d9261a62c45c8930e620c488d91ae4c83647297236c7186c962264bf)
closed_111_5)

set_option maxHeartbeats 8000000 in
private theorem closed_111_7 : ClosedState 111 238 (0x408000000000000000000000000000, 0x40100008284000000000000000000000) :=
(br 83
(k 6 17 0x1c624c4f8d91062fc2e4608d32ac3246b8cd03a14c3b8691aa20c911b61423245c8d91b6588334b928c4d86692a1ae5e8b5)
closed_111_6)

set_option maxHeartbeats 8000000 in
private theorem closed_111_8 : ClosedState 111 238 (0x408000000000000000000000000000, 0x40100008280000000000000000000000) :=
(br 86
(k 6 28 0x498648b134c3b88d1ae36c35c698db274728c30379a6394609020dc30c910b317e4c8498c32a43c8b50891822cc468e51b2324618fe16636c6193e20c30c8706d926364a30499a636c6b8c326c3649514e2e45e8e3)
closed_111_7)

set_option maxHeartbeats 8000000 in
private theorem closed_111_9 : ClosedState 111 238 (0x408000000000000000000000000000, 0x40100008200000000000000000000000) :=
(br 91
(k 6 19 0x2fc588a51826c8358b31221d4368a9186428bd0bf1862a49315e35c35ca10a119a2cc6b8db29c4a86d956314718e5)
closed_111_8)

set_option maxHeartbeats 8000000 in
private theorem closed_111_10 : ClosedState 111 238 (0x408000000000000000000000000000, 0x40100008000000000000000000000000) :=
(br 93
(k 7 29 0x126648c51ae50899106114298bf0d317e394a50e21b6428a90db23435c4c8bf1923f89b18638c394b50598d3284548c111a36c5f86706e1342d8690ea26c4187f16a30c7195a1c6394b1035ca11ec618e316a2b4950350d226c578c316a4f86b8e32dc36c718d716e174358950c527c588c31022640f8851522d4649221a636ca714618236c6b8a516a394ab)
closed_111_9)

set_option maxHeartbeats 8000000 in
private theorem closed_111_11 : ClosedState 111 238 (0x408000000000000000000000000000, 0x40100000000000000000000000000000) :=
(br 99
(k 5 15 0x1c65c88510624c6a85898615a4586193611632c588c113a2d44990e2ac364608b12dc364618b12545d8d7)
closed_111_10)

set_option maxHeartbeats 8000000 in
private theorem closed_111_12 : ClosedState 111 238 (0x28000000000000000000000000000, 0x40500008840000000000000000000000) :=
(br 86
(k 6 23 0x1ca2445d8dd1b22ac4c8578fa0e65285c8bb1fc14a578b11722ec8b1821823646e9261a2304a71061ae3049d0bb1824d85c93e1822ec6e94217635ca30d72a41765e8d9182598cf)
(k 8 29 0x619aa3744589713e34c658e51a2578990539aa374a112236433c4c9561a2354a30ab12e27c25c5314e2844886791a28c6c8dd2a432c891d635c3046a8d71b25986e8b30dd2a43446094e27c6b8d91d65b820c4689f1566a8d71321ca508a3166224378cb1d6374bb0931b235c4888316e2ec0dd394a91b2344850d1182468374a9132448658bb284758fe0af30c3085108e1fc478bb11a344758cf10e2dc5486188d1522dc678eb0fe418d919628c2dc688a315e364658b31d6558729425e84a8618910be1ec448871462a4599ba34c608eb1ca5885784b90a3445b8910e5224438428fe2f43748d0728d50aca114e1ba548224af1861843b8bd20c15e2dc688564f8284d517a4a8688a718234c9d1963acb90cb1822dc578b1112104374518b70b62c44484b05c8cb1ba158c63e84f8ea172354b30cb16e2e4ab1261724c85c89f166182578b11b2508d708912a2bc388b91423046597a3aca5))

set_option maxHeartbeats 8000000 in
private theorem closed_111_13 : ClosedState 111 238 (0x28000000000000000000000000000, 0x40500008800000000000000000000000) :=
(br 90
(k 7 26 0x3746083b8b32442bc3a85b1122e43b8bd20c17a558fe2143988d14e33c7586095a1865086e8cf2a430c3f88f0d617c468dd15a1aa538a91123ac9b0d516e374bb06790616c6e891102394288a10fa1ba3448f0dd1ec4685790a2b45389b0d1224548bb1724a86e8791521cc4688512a33c758ad2640893446e95e26c758bb1aa518578a1122374a50af11e29c6083d11228c2f89110a15c548bb17a2344c8a51d6394b1)
closed_111_12)

set_option maxHeartbeats 8000000 in
private theorem closed_111_14 : ClosedState 111 238 (0x28000000000000000000000000000, 0x40500008000000000000000000000000) :=
(br 95
(k 6 16 0x1825b9b234c5c8e51d632c5d86c95605395a6c8eb1622e4698c121c3045987915a364288ab14e4982acd91d63045c93217a32c2f4950f621c5b89313216c6b8eb30c1125e8eb1ca304698650fa35c8f0bd1623acb5)
closed_111_13)

set_option maxHeartbeats 8000000 in
private theorem closed_111_15 : ClosedState 111 238 (0x28000000000000000000000000000, 0x40500000000000000000000000000000) :=
(br 99
(k 6 21 0x2ec688cf05e95a4386b0de3646b8c316e1ec35c9312e1b24d81d64c95a2d4890ad1ae4e8618bb172344a11961ae2f43d8b91962dca50b927c364a3)
closed_111_14)

set_option maxHeartbeats 8000000 in
private theorem closed_111_16 : ClosedState 111 238 (0x8002000000000000000000000000, 0x40521848400000000000000000000000) :=
(br 85
(k 5 14 0xe71ba27c5c9962ec698d50d51ba1e4b30599ba588738e52b432c738990a22a46a9362fc354a1)
(k 8 24 0xc91aa4986e93e1923f87b1460eb3146d9520c924c911721d613e6e85315a42824c579ba394698cf1724e8950ad1923948d0b91d62a46d8cf12a4b8b70ad172374e70db1aa3acbf0679ba39c5b8a91b60be234971922fc6a93613a19e518790b22fc6d833ce517e39ca90a92342747292e1522fc738b92543ac6d95e0eb22c9f32c28c39c7598a34c608bf1b62bc3ac850579d65d82e4dd19e3046d8c527c27cc923c3746d8e71522445d86d8c525439c9b17e1ce2a49d1322b45c89710e21412e4599234cb106e932304728cf0d52a42646a90a13a6586e8cf1b64086e84f0ea354758bf2343145f8db0e61d4218cf23c3946d88119e3f833ce51d6488548d50de194428dd25c33c468c11aa3749b0728ea4f86e8c11ca5b8729721b63045689112e2e4428bf2c4b30d31822e45d8b70e726c3788d1522446589f0e72cc1826d95a324a1))

set_option maxHeartbeats 8000000 in
private theorem closed_111_17 : ClosedState 111 238 (0x8002000000000000000000000000, 0x40521848000000000000000000000000) :=
(br 94
(k 5 17 0x6083d8cb0c61a4378751762d4568b3182728ab1422bc588d5)
closed_111_16)

set_option maxHeartbeats 8000000 in
private theorem closed_111_18 : ClosedState 111 238 (0x8000020000000000000000000000, 0x4052184ac80000000000000000000000) :=
(br 86
(k 6 12 0x39cb10fe374468930dd2643946d99e1ca264588c51ba4f836ce118a374a50c11422243c85114a1bc4f8990ea2d4ab)
(k 8 26 0x9f1ca2ec1242f8e52343a8710729724285a8b9224384db1061b61544188914a374990d50d63745c95207b04e738e50d633c910678d63846e8a50aa2ec930d51d62946d8d331436c628d511234c9d06796a1b6578a50ba1942d88914618a398bb17223433ca70db214698dd20416a6583c8dd24c428e51123f82bcd51b634c4c8e5122204538b91ba6087086b1ce3146a8eb0cb1fc609161b63ac3acc51ba1d4728e10891fc3ac910db2d436c678dd2a4374c126c32c5487d1021b4358710fe224338eb14a3543ac6e98a1965c87290a022304991a618a3745c8d327c34c6a94e5883949f0b224c758c50c5172428394e71c2488628eb1fc548810c51aa518dd0d51b64d88b0db1a63946e8c12c4970e71b6354384698dd1964f86a9621aa36ca52841b6304cb19e1ce3046795226c4b8991d63746a8658dd19e4f8b10c1162698b90e522c39ca10db294ab))

set_option maxHeartbeats 8000000 in
private theorem closed_111_19 : ClosedState 111 238 (0x8000000000000000000000000000, 0x4052184adf6000000000000000000000) :=
(br 84
(k 7 20 0x1d6384bb0d6244728db13e19e4e8971021d62544e8971b63949b1ba1ba4186089b13a204678851ba5384088f0be33c7089b1d63443941f85111223c4d8eb10220c2f8792744687092a658324a718a1dc678dd0e526c688679c222419e5391a18a39c6e93e1c26595e1ca3ac708dd1aa39c374bb28433c6e8671b6214488e51c21b63946e9360ee314738dd27c3944d88f12e314cb2942eca3)
(k 8 25 0x39c708d11023247583046789922c198750f62144a8d51223ac9f1b637434c658758e713634c688db25419e608670863944a87d11e11c5d8cb0e634c6d9020eb3244a8dd19623c698e7224468e10d10e73043449f19225c6e8d32640ea2544f8dd196758971ce234708d31b64e95e1a61a23546d95e39c37473976384a10dd0f6274314930d22844788d1b638473821c508e71c2374e52ec3f89112e34c6a9460c91b60f43e8dd1a66281aa758e71a66288d132394708db2bc0cf254629ce384648db1ba5d88507509222c518c918a274428971223749f0e50811a65d8a30f612c628791ba1ca5787291a25ccb03147336c488c90de1f44a8531aa214498eb1ba1b6578cb1c25094a1961e43e8731ba1a44186594a34c738e10e513a1a4578831323ac6889f19e324c10c91b62442bc991c21c236ca5102374bb0e71b61ba5d83c93e24c709421ce374758d528ca7))

set_option maxHeartbeats 8000000 in
private theorem closed_111_20 : ClosedState 111 238 (0x8000000000000000000000000000, 0x4052184ade6000000000000000000000) :=
(br 88
(k 8 23 0x314344708d5192304628db26c374758e125410e738e11a23243ac9b0eb1ce408dd2a415223ccb1c2324688db18a3947f0d109b3748d0758d512a3844683339c254dd0da204548e524439c6e8cb0c61966287f2943445d8770fe234488a51964283acaf1ca39c68873976254709421ce304478771163949d0e534c19636c6a9ce314688dd0eb192508d327c32c3946895e1ca314478d12844e86b1c234c408d528c1965488b0e20f44888d0c63946a8d31b6324394d10d119234c9f0d3284354a31c25384d8791421b66883313a374538a31a6314990c50fe2444489910a27c438d314634497)
closed_111_19)

set_option maxHeartbeats 8000000 in
private theorem closed_111_21 : ClosedState 111 238 (0x8000000000000000000000000000, 0x4052184ada6000000000000000000000) :=
(br 90
(k 6 27 0x314548811ba1cce71a2324358eb0cb1d66786f0e23543546e97620c4c85d8731a220c7592a1ce4f8758e728c5086e8eb192354a510a38432c33ca51921a2588851c253833c688810e620ccb1263046a8e71c2578db)
closed_111_20)

set_option maxHeartbeats 8000000 in
private theorem closed_111_22 : ClosedState 111 238 (0x8000000000000000000000000000, 0x4052184aca6000000000000000000000) :=
(br 92
(k 8 24 0x758e71aa3447286a8c51822347391e57839cbb1a63946e8354129761f4478870ce1b4608dd1a65786796a0e72ecc5264196384cf1aa30472833c9916a394689761ec438d318a25c4892a18a344648910fe1c44c8738a225c468dd1a6588758e712e384338b11ca34c9d0eb1aa3747393e1c232c5a88d1ba3043ac6593e354a10e517627c39c7293a3443146896a2546a946176324658e10ce176588b513a1e46e85d9461ce4f8648e1394a50d31ce10e6786893e324a70739761aa33cc10f21ce5789d0d527c3846794e1ac6e8a3122394a9)
closed_111_21)

set_option maxHeartbeats 8000000 in
private theorem closed_111_23 : ClosedState 111 238 (0x8000000000000000000000000000, 0x4052184aca4000000000000000000000) :=
(br 85
(k 8 25 0x6d9ce33c7089532c384758db26c42836ccb0f21d4870c125c3043e8630d23ac6a95e37432c488dd27c124328890be36c6a93a19e27cd10d134c16a37468996354a30db0e12bc518570c11cc4b89d1a234c990609362746e8738e50721442a8230da214488631c23f86093225c698d10cb28c3d96215e34c15e759a228c428811823946d8e11ba5d86086e9a221c5189d1a636c8b0e71aa1ca354738bb1a2609421ce2047089512e18439cb10be22c6886593a36c2d4cf0e51a2698990d128420c4c976538678dd14e2843289f16234c6a8e51965c8678db1362a4448951462bc6e873889146374699961965c86d8bb284a5)
closed_111_22)

set_option maxHeartbeats 8000000 in
private theorem closed_111 : ClosedState 111 238 (0x8000000000000000000000000000, 0x40000000000000000000000000000000) :=
(br 116
(k 0 0 0x0)
(br 118
closed_111_11
(br 113
closed_111_15
(br 108
(k 6 26 0x4f98e35c658c518212a618851a20c132c4c8cf0e21fc378a31162a4619562e429cb10559965283249b1465682485f11615c2b4870fe25c3a86b10a23c2cc7b10623432ccd1aa26c508a316235ce116e2f45f8e7)
(br 107
(k 8 22 0x30c508dd1921d63946e8d528c3844e8dd192344638bf18a3ac4a95a1863446489915a384518bf10a254b50930c11865087290a1ec758d51061aa3844e8d112a324b51963149f0b518632c30c5d9421ca698d12ac394508e115a0d52ec5a8c11924c8728c527c344568c918a498a311a1d64e87d1a65782d45f89113a2bce52f414c6486591623c4b88110631c3ac930eb1ca4d8b515619632463946374468558dd27424c658c718a4f94a196304528991422bc498d117a1d6384c7146324a705e89330c6a88111232c508eb1a614232c5e8e52ac394910eb132284448729561cc488a315e2949f0e51ba3045e94e5986486293e2145285d8d31163f87592a234418758dd24c558b31863445e8bf2dc31ccd)
(br 102
(k 8 25 0x1ce384688c51ba2dc568b10639ce384678d125c36c518c31aa2a4688cf2441aa7389115a30c6d93e1962444b90a0b1152314e71c2344639321c22c4548971824d8658a90c11222e4678a939c5a8dd146196638d129c6482c4698d539c648db1c219628c698c71c22a4648d129ca10c519e374508db1c20a1304568dd25c5b84c8ad29c1ce3398e27c1b67099249830c6988312a2d45c86119e738cb1a25e86d8690d61843d86994e1ce4f8991921b6608b907f25c6e832ce72a41321cc5c8c339c709620e119cc70c71463043f8811a62a49b0b117228c638db3148f0dd1c21ec6d8c11aa1824b8738e617a428c90d52d45c87393e1ce6186d8e114634c5e9261723446d96e0cb1c23398e26c8d0c91363546d8509c21922c46a89713e39c850e11ce34c8f0932f489062996324214508931822f46587b11a2a4518911aa2c4558b5384a50a71aa1ec558ad1a25f8508b514634c5c8cf15231cb3)
(br 99
(k 8 24 0x1922645590a24c3d87d18a354192498853ac7383b8c918a354689620c31122dc758c51762d43187739c6a97a1ce5f813a30456936264dd1ce1f4588bf1aa4685a8c10d2112264b117a32439c970bd30c4e91e16a304314b113a2344b8bd0eb2546487395a2ac4f8b72941d6428bd2e413a18c5f883136738db13e25c6e8ab1a22e45e8a532c324739460d51a223c628a53ac5a8c106911e26ce716e2741022dc4a8c139cc30e728c5c83049b146649421322e41d44f8b11720d65d8ab09e36c5f8b53ac608ad1925385089713618c3a8ab1062643d8c315a2045b8dd0e728c608cf172598e1)
(br 97
closed_111_17
(br 95
(k 8 30 0x1626d8871cc36c830951a236cbb122224548c91ca1ce394588a70f2344b906d90613c388910c6224248c90a222c3b8b91ca172428688b92c4394648c12a49d0659a22e454873106354728e72f436cd305e9c23ac728d125c39c4a86897a2d4699320c132c6d87f1122c45c8bb1322f46994a1ce3946486d93a25c5288917a344c508918a1a236c4e8d3112314af1221a236cb50b532c1b67394a1b6294970c11ca344a70d112a314bd24c3ac3e87513a14a7388918a354a30d317a394628729263246896e18213c428631962942242886510e20c319522dc538eb1a21d65e83445d9c25c86a8e50ca0c42a85b10a1e4758d117a458354428bb3846d9621ca2c4394a916e4e8739321aa274a32ac1926d8a70c61f44887f1622645e8c51722ec528931462ac6995a0f61f41c85d146274468ad0e72dc758a51621a65e89905a9c239c5689924c16e36ce11d64b86a89d10a2c45e956394b3)
(br 94
(k 8 27 0xe5176324438cb1a233c394658728c11aa488354b318c348eb19221c688cf25c2c4688e51963f8678bb1964285d8e50c61ca33cb326439c388690e621c5d8c1196384830cf0e11425d86310623c2a82b0fe314698991a2498698990cf24c5d8d12543ac394e710e1d6678931621ca5d8951a2354a3039ca3166758e10da3544c8b90e120c6486788324ca70728e134c5d8a7172324688eb19e5682e4688a311a264314c91622b4598bb1c2758709ca23c2b4d32bc3ac7388f1ca19e6087094e19234c7297232c34c578c51964a86587f0a22645c893166314759421d62e4598e51965194a1ce29c578a50e52e42ec7595a1ce5187589117228c5685710e23c6a942548478bb1c239c39c679660d2384a70e728c41832ceb1c24a88515e5a85d8730c11ce7087910e274518e518a3446796e1a235444893166274428284599ce698354e723c3ac6892e1aa5187094a2e43acaf15232cab)
(br 91
(k 8 21 0x6d8d314219e1a2558dd0e61b4738eb0d119e608678e11b6548689721ba2345c8811c236ca129c3acc902bccf1b6568a30fa17c408c11ce374688e525c394738d31b64e86d873146224468d11ba324374689521c24186895a2e49f0e51ce3846e86e9821ba5487392e324b106895e184234770d124c324a713e2c43c8b50c927433cad1b61b65086895639c9b0e11d61cc3c8a317225c2e49f1423743049b0eb0d21e46d8631ba5386d96a19e4e8a92941ca408d116236c3aca513e628678eb1821d66286793639433c7092639cb3)
(br 89
closed_111_18
(br 86
(k 7 24 0x33c264398b50de2443045c86f122418db12a274759c21b62ec3c94e19e39ca31ba1c22644383b0722242d8971462145c95615639c8b0e1172344728dd34c096254cf0de3ac738b51ba2ac6d9360e533c7588b0f22e46e8d312628c5593e1c207d3ac851163746999219234c728bb28419e608eb07711218c418eb1ce22c538d32bc3787397219e5186d92637436cc90c10c21bc5389b1161e4498b91ba4f94a1ce588758e51621fc4389f1a62ecc5)
closed_111_23)))))))))))))
end Case111
namespace Case112
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 112 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 112 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 112 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 112 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 112 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_112_0 : ClosedState 112 238 (0x410000000000000000000000000000, 0x20004001050000000000000000000000) :=
(br 84
(k 5 20 0x2e45f88d1021d24e89110a2cc6c8c719e0cf364c909519e2b4990b3192418a50c92ec3a4bd0a327c5b8d7)
(k 8 27 0x18e2e4508c30b92ac19a5b8e929c2844c8ab18e2e4678c51ec3a46b8cf1764d8db0cb1b62e4728b718a26c3a45c94229c6195e0af334648bb19636c678c520c394668b718a1ec678c921c2bc5d8ab17235c678e523432c5d8e91a24b823c6d8a13a46589519e2e46b8e514e4e85f8b91ca2ac3c8cb1b619a2e4af11a1ca334468cb21c2e47b08d26c5389710635c5b8c528c394648bb142314b30748bf186668ab176314598b91ca3247f0cb1563944d8c919a6c85b8e917631c5785794615e4e8668c92044385793232c6c8cf2443644b8831661ca508c519236c5f8e92b43a4344af0f21d22bc8309d254558c71b22b42dc911965e8324e51b24f8668d918e2ac3786d8f21b25087d11a27c6b8e515a16e4d86d9661fc3646590a24c748cf0cd18a33c728991ae2acbb0e9176394678d7274a5))

set_option maxHeartbeats 8000000 in
private theorem closed_112_1 : ClosedState 112 238 (0x410000000000000000000000000000, 0x20004001040000000000000000000000) :=
(br 88
(k 6 26 0x13623c1f85b0f2334689462dc2dc8b0639ae334468431b21ec5f90a254508558b929c2ec7f0d92b430c830d1224488c50b72945489f09d36c5e8e9)
closed_112_0)

set_option maxHeartbeats 8000000 in
private theorem closed_112_2 : ClosedState 112 238 (0x410000000000000000000000000000, 0x20000001040000000000000000000000) :=
(br 110
(k 1 1 0xd1)
closed_112_1)

set_option maxHeartbeats 8000000 in
private theorem closed_112_3 : ClosedState 112 238 (0x410000000000000000000000000000, 0x20000001000000000000000000000000) :=
(br 90
(k 5 15 0xdd214548ad13e2fc728729262f4558a514230c6c8db)
closed_112_2)

set_option maxHeartbeats 8000000 in
private theorem closed_112_4 : ClosedState 112 238 (0x410000000000000000000000000000, 0x20000000000000000000000000000000) :=
(br 96
(k 7 28 0xcf0ee2f4588d91ca31c9b0dd2b41d8911061d42dc9f0dd166468970851fc518c51961b25782ec9b18a28c3788f0bb3247299a1963a46c94a18e33c648cd16e28ca90e5192364658cf14a2a4990911923349d0ad19e3a4b90559ba31cb5)
closed_112_3)

set_option maxHeartbeats 8000000 in
private theorem closed_112_5 : ClosedState 112 238 (0x210000000000000000000000000000, 0x20400010843080000000000000000000) :=
(br 89
(k 6 16 0x5b8a31b230c4b88d1122ec638af1be32c38c5b87f112234638dd0dd20c5892a1463745894212a2c45d8dd274314c1)
(k 8 27 0x608d519a3642e4628c319e3647194e1dc6f8608d919a2946a8dd23c29c578bd1ba30c29c771722ec6f9261aa29c5c8b11be38c608fe0bb29c3f8930d50cc2c84f0ba37c5e8dd18e2bc718c11a64086088f0da1dc3187114a2e429c638f214a408d917633c6585c8dd2646f9060bd29c6e8a515e1ec32c6a89e1f45888f0fe2644d8c70c520c698df19e38c870c50cd2043d8170421742c8bd0c61b45c89b1121fc6e8d318e15e438df1c64b8578c310223c5c8d31be3747195a19633c588d51a61be32c6a94e24c314c70ce0df2c46c8671322b48719a4586589914e2b419a3c8af2044985691638c608df1725b8698c519e3046f88311a26410a5396218a3f8ad12212618c698991c6304528ad2dc374c709314a25c5b8ad1c65c92a18a36437467875126364a511238c6686c8e32b46f8d30c718a38cbd1625081c65b98a374374950e3284468b9186364408df196354a3))

set_option maxHeartbeats 8000000 in
private theorem closed_112_6 : ClosedState 112 238 (0x210000000000000000000000000000, 0x20400010843000000000000000000000) :=
(br 79
(k 6 26 0x6a96624c6c94e26c638631a637c37cb10dd1ec31c6983d12e1a4338d922c2546f8c71a63648d11e11a1c48315e2046184986b1be364578c3162508cf1c612a5b8698b116e30cad0b71a637c679821be354a3)
closed_112_5)

set_option maxHeartbeats 8000000 in
private theorem closed_112_7 : ClosedState 112 238 (0x210000000000000000000000000000, 0x20400010842000000000000000000000) :=
(br 84
(k 6 15 0x678cb0df19e49833cb11064589717a19633c3e8e327c14e6a8c119e2cc718871765b84f88312a1d43f87d0ee2144e8d919e38ca10e31062f4b90dd16e38cad)
closed_112_6)

set_option maxHeartbeats 8000000 in
private theorem closed_112_8 : ClosedState 112 238 (0x210000000000000000000000000000, 0x20400010840000000000000000000000) :=
(br 85
(k 6 22 0x1061f44489314e2743488118237c5e8d51663741666a8cf2546386e90e1ba5486c8c118638c6793e28c28c6f88713a578bb)
closed_112_7)

set_option maxHeartbeats 8000000 in
private theorem closed_112_9 : ClosedState 112 238 (0x210000000000000000000000000000, 0x20400010800000000000000000000000) :=
(br 90
(k 6 17 0x17a2cc4f8c70e3254538870598e319c910e32c43548d0ad2646c82c4d518a38c9d0b718e52815a6a916548538c72e42ccdf)
closed_112_8)

set_option maxHeartbeats 8000000 in
private theorem closed_112_10 : ClosedState 112 238 (0x210000000000000000000000000000, 0x20400010000000000000000000000000) :=
(br 95
(k 6 21 0x428cb17a2842c4508b719e3348b1121c6568718e219e31c7187111234c6f8ad25c32c588b527c38cc10c317a4084a8ad1c637c7f0b119e478669560bd38c6f96616230caf1761c65189b)
closed_112_9)

set_option maxHeartbeats 8000000 in
private theorem closed_112_11 : ClosedState 112 238 (0x210000000000000000000000000000, 0x20400000000000000000000000000000) :=
(br 100
(k 5 16 0x31c4f83a8b732c2fc95136334528811062d4558a3166314698d9)
closed_112_10)

set_option maxHeartbeats 8000000 in
private theorem closed_112_12 : ClosedState 112 238 (0x50000000000000000000000000000, 0x20600040881100000000000000000000) :=
(br 87
(k 6 19 0xe71b62f46185890e0c32b4910db20435c6190a1864186b91a26c36c9f0fe31c6285c8d711a3146194617a2eca50c7186558d9)
(k 8 24 0xad1be17a39c9f0d71b22946390e1b2478528ad13e3d8528c30f636c850ad1861ec6d8970f223c488b51b231c2b49f20c6a86b8870b920c4f88f122344738db1be4d8618c711a18e418e7102314648ad1be36c7f0688b939c6c8db1ae23435c4689b214408738d1182314648fe0d711a2485f1be1ec648c521c344628d71b61e43047f1024186891e1b239c6f92e1ce4f835c492b46a9460d128c6086895a1ec4489112a2f45a8c51be36c6a8d92c42ec738c90ad27c3d8324b928c588568fe1ae5a91605a8925687f0c12342b4950c125c518568d922c6f9660df2cc358990e72ec4488f0e63546b84e9721ce35c7f0b51664386a8d7172458344c31ce3045c946182354598e72c41ae518c11aa37c851b61725e9261b635c6189910a31c3245994618a4d8e70c52c42f4588891ae498d529c36473831c8b2543e8c30e72cc36c739261b653836c492746486c93e0b91b631c4926cab))

set_option maxHeartbeats 8000000 in
private theorem closed_112_13 : ClosedState 112 238 (0x50000000000000000000000000000, 0x20600040081100000000000000000000) :=
(br 95
(k 6 22 0x26cb91ce3048503a9be3c88d0d50e616c3d8d717a26c7d16a0b937c738c711e1fc2d8c90e21e43a8b316a4a8c50559be1fc2f84112a1c46a8c52242d45790225c16a6093e29c3246a8b118a488c3)
closed_112_12)

set_option maxHeartbeats 8000000 in
private theorem closed_112_14 : ClosedState 112 238 (0x50000000000000000000000000000, 0x20600040081000000000000000000000) :=
(br 80
(k 6 18 0x18e3245f8d506f97231c6495619237c6d9261721b4499061b236c6291225c2fc9f0bf16235c6294e17e4884d9a21aa18c4687b12e27c588d11b6528588b91b6364628bf2bc36cb517a1aa2f4ad)
closed_112_13)

set_option maxHeartbeats 8000000 in
private theorem closed_112_15 : ClosedState 112 238 (0x50000000000000000000000000000, 0x20600040080000000000000000000000) :=
(br 84
(k 5 16 0x5e8d10d12bc508a70d116626c588c128c4085f93e36c6c85f9161824c8324df27439cad0509566a8d7)
closed_112_14)

set_option maxHeartbeats 8000000 in
private theorem closed_112_16 : ClosedState 112 238 (0x50000000000000000000000000000, 0x20600040000000000000000000000000) :=
(br 91
(k 6 21 0x1365e8e718e20c2cc911762c420c5e90a1663f88f0bd21c538931aa1aa36cab0c51aa568638c32bc2f45f8d528420c3186d14e23c5d8e7264354a9)
closed_112_15)

set_option maxHeartbeats 8000000 in
private theorem closed_112_17 : ClosedState 112 238 (0x50000000000000000000000000000, 0x20600000000000000000000000000000) :=
(br 102
(k 4 14 0x304c517a284688ad106204538ab11e24c648d5)
closed_112_16)

set_option maxHeartbeats 8000000 in
private theorem closed_112_18 : ClosedState 112 238 (0x10000000000000000000000000000, 0x20641057640000000000000000000000) :=
(br 92
(k 6 17 0x6b86e91a1ba35c7d0dd2845f86d9361d2538284e31a24b821c518ad17e354d11ce1a228cb113a29c598598e72845b8c71d26f893)
(k 8 25 0x27c6d8cb1ce1ce3f8cf1c635c2546b8db0e934c6f8e32fc19e2fc749a62044d8db1ae39c6f96e06e98e548bf13e32c478d71aa5183a4738df1c66a8db0db3746b94e0ce22c4c8a71aa28c4d8d719e36c06b0fe5f89b10228c418cf344749be38cab0e319e1e44388b11e39c748748cb2145f8698ea234af08917e33c718d50688db11a254dd1aa698931be23c488e92cc06d94e318431ce234298771ae26c508d1374718d51d213639c4a8871ae5487496633c18e688e937c6993a0df18e5b88d1ae1be3a46e95628431c6e94e24c34c738df2bc1aa698df1223a4b329437c748bf0df17e518e32b40d1284d30e71d233c6b8fe24433c6b8d327431c37cd10de35c6791a11e2dc850699aa1f4488e916e2fc8b0d311a26c6889120c7185f8df0f633c6d8e313635ca906b9a649839cdf12638c6d89d1ae33cab15e18e3a45b8d71aa5186994e374b1))

set_option maxHeartbeats 8000000 in
private theorem closed_112_19 : ClosedState 112 238 (0x10000000000000000000000000000, 0x20641057600000000000000000000000) :=
(br 90
(k 8 26 0xa10aa458d71a21ba3448f0bf1ae3549f0b72043a47194a0ea2fc6b8d12bc1c62945498e3f8df0a51321d42f8dd0da35c6a94618e2946886895e37c6b9060fa37c6a8b71522fc4189921c1a2588611c62bc3a88323417e698df1521a62fca106f9a2419260dd34c344c70d1204438df2540e322cc725c1a65086a92618e528a30d525c578df1ae2fca70e32b431c348dd1161c4318a30f62645686a94229c6b8d327431c718d514e20c4986e8e929434c952cc1a26f8c70c72644a8931ae5c85c89314e1266a8b71c6558db)
closed_112_18)

set_option maxHeartbeats 8000000 in
private theorem closed_112_20 : ClosedState 112 238 (0x10000000000000000000000000000, 0x20641057400000000000000000000000) :=
(br 93
(k 6 20 0xdf39c3b8d312238c7487495a15a33c6b93a2041c6638ad1a24b8749261be2045696a0d12d42588111a33c7193e1d2528748d3196538738e915a25c3a4af14a2745386893e204468e32ac5b8344c71be518dd)
closed_112_19)

set_option maxHeartbeats 8000000 in
private theorem closed_112_21 : ClosedState 112 238 (0x10000000000000000000000000000, 0x20641057000000000000000000000000) :=
(br 94
(k 8 28 0xa11661be2841b84f1661d47391621c0ab1666f91634c6d9621b62486995a1be37431c4a8b323c438738d31ec31cb90df124568711cc32c6d8d12141a26f8db18e18e5892238c31c458b71a636cb50699be36c7192615a24c2cc568c737c558b51ce344970c71a61cc4b86f10224c5c8bf1be32c6d9521b634c9b0cb15626c698db27422c4b8ad0a61cc548ab16e2cc4986b16239c7193e13e25c5a8df0fa20c1886d10e39c5c8e30e331c37c9d0df196548db29416632cdf16a2b44489b15236ca703a8831666f86d96e1a236ca50db1c65689f14e578578a715a2cc698cb1ba5d8e9)
closed_112_20)

set_option maxHeartbeats 8000000 in
private theorem closed_112_22 : ClosedState 112 238 (0x10000000000000000000000000000, 0x20641056000000000000000000000000) :=
(br 96
(k 8 24 0x950e728c34c6b9061467488d08b10618e5c8d72642346e92e1c63a438ce72444d8428e722426c6b8a31a64e86e9762cc3743745496e1d239c7d1761ba598b524c38c468d72bc3746989b1d25e838cb71ce28c4e88d1262e48f05e96e2e47388f15e35c5d8e929431c6a88313618c4e8b317225c5a8b70dd28c5288f0f22ecab0e70fa22c5a8ab1c65681e4a918e1944588f07a0dc6b84c9ba2bc699960cb17e24c558bd1aa254e71d22ec6985891e2b49f0b115a678df)
closed_112_21)

set_option maxHeartbeats 8000000 in
private theorem closed_112_23 : ClosedState 112 238 (0x10000000000000000000000000000, 0x20641054000000000000000000000000) :=
(br 97
(k 8 28 0x3540ce638d321431c6997a1ce35c6a9821823a87395a1aa3446993a1a63044e87511e18e428bb2043a4448d314e2e45682b9021823a8fe1d239c2c8d30ee1d25e8d125c1d41d8810d61f41ce748fe3444c85b0d320c568b905b12e718ab2543a46a8d715a2e4a104e8d531cb30609ce35c6a8ad2dc2f4678d724419e354c11a6498bf04989714e2dc5f8a138c4e8ad19e34c6895e1aa2bc0b731ce31322b45d8b317a354e91562fc6b96a0e91aa35cc70fe244498bf15a3445d91a0ad17a304689d224c4a8b319e35c9f1b60b53a46b8d51b6518cb)
closed_112_22)

set_option maxHeartbeats 8000000 in
private theorem closed_112 : ClosedState 112 238 (0x10000000000000000000000000000, 0x20000000000000000000000000000000) :=
(br 118
closed_112_4
(br 117
closed_112_11
(br 114
closed_112_17
(br 108
(k 7 25 0x698cb2b4608c50c531c314830e31b63049f19e35c5d8648971a635c718bb0d727c33c9d17a314a70bb24c19a21c469b633c4989f1062ec5e8d514a25c718d72a438cb30639be3542949f0fa26c4784f95a2cc698cf28438c6d8971aa518334ad19631c498a30cb19e6f8c113e2ec719561c65887196a08d15a678bd0a717a6d8d71622d45d8c11265c8658cd17a618e7)
(br 102
(k 8 30 0x6f8e92dc33cbf19218e3246a94607f1b6658852ac3446792e30419631c689d25d86d8e917634c608d52f42ec5e8991823546e91e17a1d46a8c918e374608bb2343a46f8db17a3246785589519e5f9261a237436cad0cb15a3446e95233c6993a0c73a46d85f9521d2418cf0e919e5686d8e928c294d12bc16e254548d30f61b4689d2244528c719e36c568748d12bc9b03c8670ae3542c89514a1dc358c111a1ec699d23743f87d0e924417a7493a18e2fc6e95236c3a4d10db1d221c6e8a91aa569120e91b6354a90cf18e4d8d10d52ac3446394a14a2546a89d10625c6397a1a61fc448c71a23a4af0e918e36cb52843245f89713a2bc558bb1aa538294639be374678b718229c33cad11e3545d9621b6344578890db1622bc930cb28c508b50c72fc538bb3142b4628d118e618e3)
(br 100
(k 8 25 0x32c15a6f91626c4a87916e2cc6e8e906d1a233c5f8bd39c1664489919e608698df16e3749f0c71823a4658b31a65281367398e37c4f8dd11e21c658d717e34c6792216616c4a89110e20c37c60936214738bf11634c6b9520b717e6f8e924c32c458bd11e17c488731d21be5284d8cf1ba5c8638cb19e5086f95a35c6993a15a1ec5c88f1ae1be4986b8e72844a8e90c72dc428739662fc6994615a2f4638bf17215231c5e8b936c448b31ce3a4a70e918228c498b917e32c688d72ac18e688b9196294408639d2374bb04298e2745d8d330c3a4538770f62a44a8ad15627c598b718634c6b8db1ce5a8c5)
(br 98
(k 7 31 0x15e7388d0fe20c21863166174588cf1a23546b8dd16e2e438c9b0e72943a4950d11724b8748dd264214578831ce1ce4b82fce324c4c89d1ae32c35c6593e1363a4a519e6081824f87f07e14c418851722fc5989b15e2f4e716e3446e9760e917233c6b98e53833c6b982568638e914e2b45c8cb1aa518518d11ce508718971061e44e8951ae28c498a70c72c439c6b8bb26435c6e972284b509912a1743e87f1022dc2d8a512e3a4678b117e6d8c3)
closed_112_23)))))))
end Case112
namespace Case113
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 113 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 113 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 113 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 113 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 113 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_113_0 : ClosedState 113 238 (0x420000000000000000000000000000, 0x10000008429400000000000000000000) :=
(br 92
(k 5 14 0x22c5f8df1863245a8738cd1923f8ab18a24c39c6d9420559966f8cd192344970cd1be4e8dd)
(k 8 24 0xd30c30cd1ec4f86694e28c4e89517e34c6e9621fc2ac374b119629c6a8cf16e36c9904c8952c45b8e70ea33c6e8d51b6324870d31be254558cb1ba468658ab066932518669621aa4e8c30559626f85f8cb14e469021aa28c5b8df0d215629c5f8dd1864086f99636c890b70e72c4398d50df19a4c8698c90e615c358d513232c8512e16229c5b8bf186324890cd234678dd1b63e8d109d12e324678a716e0b139c678c912e2dc870cd1e43344e9060a334cb511a19e3247f1b637c6a8d13043745a8831b6304668d10df2dc618518d31b62ac6891233c910b717619e4b8d51be23c4488d1262ac6e86096a36c9b0d512620c3f88d132374558bf1962c462837cd321c374649360c934c4b8fa36c7381b4658991763144689b34c678df1aa2d46d9820873046e8d516a30c37cab19e488d128416a36c6498237cad))

set_option maxHeartbeats 8000000 in
private theorem closed_113_1 : ClosedState 113 238 (0x420000000000000000000000000000, 0x10000008429000000000000000000000) :=
(br 82
(k 6 27 0x1163e887106314358751aa3446d8bf19a19a4986d8bf1be3c8608df26450889156156488608ab17e2e4588431a24b85c8c11fc5b8698cb19a4285c8d12746e8c30bf1b634cb5)
closed_113_0)

set_option maxHeartbeats 8000000 in
private theorem closed_113_2 : ClosedState 113 238 (0x420000000000000000000000000000, 0x10000008428000000000000000000000) :=
(br 84
(k 6 21 0x6787391e1f4568db19a0c528c5693e1b63f8739062344b8698cf2745b88914a37c37cc31aa26c34c5d88910a1cc4889516a37c6a8c31b6234a10c111625cb9)
closed_113_1)

set_option maxHeartbeats 8000000 in
private theorem closed_113_3 : ClosedState 113 238 (0x420000000000000000000000000000, 0x10000008420000000000000000000000) :=
(br 87
(k 7 19 0xc30db2744886194220c4b8658df172438dd1a618232c6f8bb1a639c8d08d186274478d51362fc7f0c1196354668bf1be5282e4df1a6374ab0a1156688658d1186334890df24c37cb70d30d32045d8ab1ce2dc6f93e1a6344558cb1221b44d89517e2dc4f8d51ba37ca3)
closed_113_2)

set_option maxHeartbeats 8000000 in
private theorem closed_113_4 : ClosedState 113 238 (0x420000000000000000000000000000, 0x10000008400000000000000000000000) :=
(br 89
(k 6 18 0x9f34c668910ce2dc6d8c31ce354354738d31ba578738af1861bc8905c8d52bc4788b0de39c5b8dd25c37c9304512e21c4489513239c698dd19e1822bc5c8d31fc4994213e244568db294558bf)
closed_113_3)

set_option maxHeartbeats 8000000 in
private theorem closed_113_5 : ClosedState 113 238 (0x420000000000000000000000000000, 0x10000008000000000000000000000000) :=
(br 94
(k 5 14 0x608ad1962e437ca10cd1f416a6f9562cc5b8e719e374628c9)
closed_113_4)

set_option maxHeartbeats 8000000 in
private theorem closed_113_6 : ClosedState 113 238 (0x420000000000000000000000000000, 0x10000000000000000000000000000000) :=
(br 99
(k 6 14 0x1ce34c608cf16e196568598cf19a4882a45e9ce2fc6694613a24c698cf16a4b8518cb21439c4c8cd19e30c699161525d8698c115a538d1)
closed_113_5)

set_option maxHeartbeats 8000000 in
private theorem closed_113_7 : ClosedState 113 238 (0x220000000000000000000000000000, 0x1040000222a000000000000000000000) :=
(br 83
(k 6 20 0x2dc6084710219a4588f06599e3e8df16a31c3845b8d72a42dc9b0fe23437c8314a2745c8658cd1362346f8c71724f8d1)
(k 8 25 0x5c8cb1b22b4304c51a231c162498a517e408388a51a62e4688c519a31c709120c724c6792203849533c638d724ca10c71f434c6390a2342e4708d71a24c8658df19e4d832c6c8cd2f4448c518234c688c91c233c7f01fc991a65f8c719226c628c11be196428771c23446782fc6797a35c588851b25090e18a35c448811b23245f86b95a1be5a86f9620331a6678cd2142fc448d31a23142d48310a3643b8d7284709460a31ae2d4cf1b2314668c90c72b46891e17e2e43188719a1463c8df0df2c4628d125c33c5889516a22c6489714a2e4708d91ae54835c851b232c364548711a6304638e117e3d8658cf182384648fe18a3246985691a204708cb23c2946b89519e314608df21c3146793619e19e4a87f17232c6387918234c6f92617e33c6392e0cf3146c9465b8588d919a2f44689b1c23442fc688df1c25685e8c91fc2b46f8d92842f4568d71c25487096e18e35c4e86119a3446f8b12e49f))

set_option maxHeartbeats 8000000 in
private theorem closed_113_8 : ClosedState 113 238 (0x220000000000000000000000000000, 0x10400002228000000000000000000000) :=
(br 85
(k 6 19 0x648a311e3845f8cd13218a3446f8bf1ae5686290a34c344870fa19e4886b8cd2343249f0d11921dc428b519a3846297a18a5485f8d91c2508b9)
closed_113_7)

set_option maxHeartbeats 8000000 in
private theorem closed_113_9 : ClosedState 113 238 (0x220000000000000000000000000000, 0x10400002220000000000000000000000) :=
(br 87
(k 6 21 0x32c7088d0e12742f47095a1c24487d0cf17a3f8a115619e32c7094617a3848717e15633c658e118e4588f1ae13e2fc678e118234c6b9621c2344a50499622e4688e129c2dc5f8cb1a24b8d9)
closed_113_8)

set_option maxHeartbeats 8000000 in
private theorem closed_113_10 : ClosedState 113 238 (0x220000000000000000000000000000, 0x10400002200000000000000000000000) :=
(br 89
(k 5 13 0x688bf17a2bc548a71be35c314b10bf1ae2c4950df27c668c1)
closed_113_9)

set_option maxHeartbeats 8000000 in
private theorem closed_113_11 : ClosedState 113 238 (0x220000000000000000000000000000, 0x10400002000000000000000000000000) :=
(br 93
(k 6 20 0x2b44a8b10bf1e4378a91722344f8a71923344e8bd0bd37c37c6c95e0d93146692e1ae2f44f8bf1b250870966192384c7)
closed_113_10)

set_option maxHeartbeats 8000000 in
private theorem closed_113_12 : ClosedState 113 238 (0x220000000000000000000000000000, 0x10400000000000000000000000000000) :=
(br 97
(k 5 18 0x628751822e45d8d119a24c538af13a19a588628cf1be4085a8c519a4586693e2a4528cb)
closed_113_11)

set_option maxHeartbeats 8000000 in
private theorem closed_113_13 : ClosedState 113 238 (0x28000000000000000000000000000, 0x10700008000000000000000000000000) :=
(br 95
(k 6 15 0xb91a63645b8b505c97a394b10a516e1945688b1ae558618931a61f48f0c31722ac3a86f12a28c3e88d14a34c990558992f4658af0cb2c43e8d321c5d8a7)
(k 8 24 0x30c50832cc32a44c88d1b21963345186b9561961dc4a8990e619c728a3284bd0c319a34c728cf0c32a437481112598668d512a20c4c8e517a35c4e94a132364668439561b22549f0af0fa13ca71a61a24b8688bd19a34c4e8d928c548518a115e2344285712a34c6189d2040fa6e88f24419c3b89719a34c4588512a448284cb294598e52c42cc678d31ba2944d86894e2543449f16230c7296e1aa334688cb0cd1ca4b87b16e0ab22c6995e1cc334728dd15e438688cb15e4684c8b71864a8729060d10ac9f0dd19a32ca909912e2443588d0961ec2f48b106104438cb13e3f83942b28432ca505e98634c9d0669a23544f94e5c82bcd11522f43986e9462c44489d14220c528b90588be458e51ae5685b8cf17a17a6888d12a26c5282f4d128c2f4288d524c19e598ad1ba4c86a8e51ba294a11625a8618d71121944689912222c4d85c90e1aa3f86b90629c35c5e95627c518ad16e374bb))

set_option maxHeartbeats 8000000 in
private theorem closed_113_14 : ClosedState 113 238 (0x28000000000000000000000000000, 0x10700000000000000000000000000000) :=
(br 99
(k 5 14 0xc31723389d0d122c3449f146284448a714a2fc658bb)
closed_113_13)

set_option maxHeartbeats 8000000 in
private theorem closed_113_15 : ClosedState 113 238 (0x28000000000000000000000000000, 0x10600000000000000000000000000000) :=
(br 116
(k 0 0 0x0)
closed_113_14)

set_option maxHeartbeats 8000000 in
private theorem closed_113_16 : ClosedState 113 238 (0x20020000000000000000000000000, 0x10608380008200000000000000000000) :=
(br 80
(k 5 17 0x4b8db1aa1b4569ca31c4789f09b11a5d86d8d52a42fc6d8d529c5584d98a2c4618dd)
(k 8 25 0x19230c338db1ba2c4389223342446691a0e53645e8731ba3349b0e516e4c82fcd91622dc648bd1d24f8c50e50c21e4748d518a30c669161ca364328d50d92442b48318636c5f87316e1dc1ba6c9123247f1ce2e439c5c8cd1ba5d8528bd1921b64f86496e22416e558c91aa2248d12a2b4738b9176548244ab1ba1cc4a8729921ba5e87d0e51fc458a916216e374891ce162498c30f6478618e50c51b2234ab0e515236cb70a91fc3145b93218a4f85b8c514a4985297e39c5c8748e516e39cbb25c3546e85289911a2fc6e95624c738cd0398a5364b10c91ce478c3064899176728e71aa334970cd12e30c4f8d52a4a70e70c21d4528729261642b4c50c52c4278c307395221c498971764789b1b21b65f86d8fe11621c5d8a51ca26c6c8bf29c5e9821d236c3a8610ba1fc728d91822fc2dc7295a19a5486c8db0ea1fc568931224f8a514e2f4c7))

set_option maxHeartbeats 8000000 in
private theorem closed_113_17 : ClosedState 113 238 (0x20020000000000000000000000000, 0x10608380008000000000000000000000) :=
(br 81
(k 6 19 0x738db10e254498c51b23745e8738fa2fc3246d8fe2043745689514a21c3e8c917a3149f0e51b63743e8bd19a39cab0db1ba508568590fa3344a8a9102264a70bd18a588d5)
closed_113_16)

set_option maxHeartbeats 8000000 in
private theorem closed_113_18 : ClosedState 113 238 (0x20020000000000000000000000000, 0x10608380000000000000000000000000) :=
(br 87
(k 5 18 0xe51aa2ec3a86694e19a4d86a91a224354a90e52dc2dc6d95a31c3a49f14a1d2354970ad3045c8d9)
closed_113_17)

set_option maxHeartbeats 8000000 in
private theorem closed_113_19 : ClosedState 113 238 (0x20000000000000000000000000000, 0x106083a9868b00000000000000000000) :=
(br 88
(k 6 11 0x3942b4bb186186408c50e92a42b4748a91321f46e90e1b23946d8c51865b86e8c518639c6692e19a39c9f0e519a30ca5)
(k 8 21 0x39c6288d0c512a20c40873192234729361aa25c4a85d1b63946493e2441d239cc31762344f8e11ae548dd04b8db0da1ec4382f1ce324850fa3846e9720db2745c86b952224488950971ba4c88d1d239c7096e0d712e22435c910c22e44c8e10e51f46e8b72146c8e72ac1ae5589f0d71fc3a48310e22c6e8729861cc1d22a4bb1ce478728dd1ce384b708d1ae3645c8ab1922dc9b0d70fe3645b8e70e62e4708750e12ac6193a1c2394458dd1864886c8e11162e45b92a0bb2744487d0f21ec6a8950cd1bc358b90cd30c2e4911ba4c97a0b7394408dd1c23146c8728d92ac2ace71b64986284289330c5e8354c31724f8314d92dc7394a1b236c3f8dd0d92dc4186c99220435cc50db07618c3a8811163146687913a324748729ae4286d8b91161fc5e9260d739436ca90a93346487f10e4f85b94a39cad))

set_option maxHeartbeats 8000000 in
private theorem closed_113_20 : ClosedState 113 238 (0x20000000000000000000000000000, 0x106083a9848b00000000000000000000) :=
(br 89
(k 6 21 0xd71ba0853a4318d71aa374348bd16230c26c479121864881ca499d22e48d0db1ba4a99a16e394d90468f20cd24ce50e626c4a8d918a4b8e10d71b65482b4d711a384628dd19a5d8e7)
closed_113_19)

set_option maxHeartbeats 8000000 in
private theorem closed_113_21 : ClosedState 113 238 (0x20000000000000000000000000000, 0x106083a9808b00000000000000000000) :=
(br 90
(k 6 20 0x668d923c314e50b3244398739721dc3e82cce71ca408831ba19a384c306e8e723c3b92a1861fc6e8e72743646e8e719a314970619ca3647396e16e3647394a0d92dc618cd156588db)
closed_113_20)

set_option maxHeartbeats 8000000 in
private theorem closed_113_22 : ClosedState 113 238 (0x20000000000000000000000000000, 0x106083a9008b00000000000000000000) :=
(br 95
(k 7 20 0xb71d215a3a4669223846d8bb0bb2543345d8b30e11e45e86c9221fc3e8b71864c8394b70fa2e44589525c1d272883112334618990e52e44b8729621445685e8d92ac458db1764e8314e90e93945b88119236ca506c96e2b45c8a51b65a8e7)
closed_113_21)

set_option maxHeartbeats 8000000 in
private theorem closed_113_23 : ClosedState 113 238 (0x20000000000000000000000000000, 0x106083a9008a00000000000000000000) :=
(br 80
(k 5 16 0xdb3545f8d917a324629ca1d21ae4d8971225d8e10d72a436cb5166374738c3)
closed_113_22)

set_option maxHeartbeats 8000000 in
private theorem closed_113_24 : ClosedState 113 238 (0x20000000000000000000000000000, 0x106083a9008800000000000000000000) :=
(br 81
(k 7 20 0x1ecd907093a25c3c8e52ec498dd0e71ae6488b0dd19a2643787d1165881766c9ae3a47289b31435c728a50b62a44d8791063743e87f19239cad0b71c2314748e71ba598558ad1161ce598850f23746d96a0ab334728dd1622cc6c97a1ca3a4708394931b2238708fe2f43647d0e12cc6e8648dd122384b709525c394a516a2647397e1ca3a4548b5176264384ab0fa176588bd10e2cc6d8dd1ce508d5)
closed_113_23)

set_option maxHeartbeats 8000000 in
private theorem closed_113_25 : ClosedState 113 238 (0x20000000000000000000000000000, 0x106083a9008000000000000000000000) :=
(br 83
(k 7 21 0xd92b4394c90c91cc4a8a50fa1b21dc7093a374618e70d50fa1e43b89f1ba39ccd08512639c648dd1b24b8738cd12e3746a8d72a45c8668a91023846c8d71ce598728d928439c3389514222c4b8dd1b62e4619621b22cc528a11622e46e8cd1b65a8384ad1d225c648b70db2d45c86c93a22c7397e1923a4598410fa39c39ccd1ba19a3747097e354a3)
closed_113_24)

set_option maxHeartbeats 8000000 in
private theorem closed_113_26 : ClosedState 113 238 (0x20000000000000000000000000000, 0x106083a9000000000000000000000000) :=
(br 87
(k 8 26 0xe91b639c6b8b72547082a4cd1ca4188d0cd1263745e8c30ea4783746b99a4e82dce51ce24c5e8dd1c25c86b89d17225c2e48d0ea3e82e46b8e11b66686b8e9394438911fc3843348f0ee40830ce916e448668b91aa1ae548dd26c1b6728cd1361f41b6384cd2743349f2b436c548451121f46e8669861224f8669022f4738e12cc3946a8ab1361cc3a89d17239c6d96a0e9334728b116a25c2c87d12a2446e8b91ce36cbf0d516e528374498db11a568810cd3545c89d0db2d43349b14a2c4a70748d5394a104d89f16629c4499a3945b8bd0bd2c4488a11aa518d9)
closed_113_25)

set_option maxHeartbeats 8000000 in
private theorem closed_113 : ClosedState 113 238 (0x20000000000000000000000000000, 0x10000000000000000000000000000000) :=
(br 118
closed_113_6
(br 117
closed_113_12
(br 111
closed_113_15
(br 105
(k 8 32 0xe705990e39c648b902a0ac3687d18a4a86a8e119231c628dd25c658d10649ce3846a94e0c1196234e71c25486e8870ee12c2c87f0da3343e8a90d529c628c71964c8d70608c939c6a8dd1c25b8638c90d22e4418e716a1ce538708dd25c5b94a16a2dc548d7172314648609ce1b21fc6b8c51664484b8d116e35c6491e32c850e71aa3844a87d0da3746886e94a4886b8dd17239c658c70b71ce3043a8d51ba26c8f19a314930669ce374498b70fe344628d528c3146886e9b22ec5c8c91aa5586b8dd0e11a25b89b1963546c95e16e28c538ab18e304738c933c0b539c6e8b318a518b91562ec578cb2841ba658708d719239c6e8d12dc1a25b8cb1b2578344b72cc344629461ae3446495633c9f0b719a264608d70c1364558c918a2e4659621c21ba498810c51624f86c922254518a114e2bc638a51725f8e5)
(br 104
(k 6 21 0xdb19616c3b8bd15635c3346b8a5116274518a11b66c8c518e3a4678e119219e31cb50cd18e53814a6d99a31c6c95e0659b6668c72e433c668e918a2f4658d918e608d5)
(br 103
(k 8 26 0x5b89514e1dc628b11862f46a8b50c116a30c598db1c22c4354a71ba6686d8b714e1dc5087491a2f4628e131c2646d8e118218239c8711a1d231c738e1284648fe1b63747086396e19a304a70b316a4486394219a5890a0c72b4538bf17a2346485f8c32245a8dd16e19a5893a0b51323046d99a23c39cc70ad17a4386396e2cc2dcb118a354a30b51aa36c6e8cd22c3a44386d9623741e4608b10aa314a30692dc970e1186354668bd18a2cc468c91ba2d4a90e735c384438a30aa1f4378bd0e123431c668fe1d45a87485a8e1334539021d235c708ee18e5b870986374448668e12742347089b17a2cc6e8b70ea35c619520c1334749620e93343e8691ba1d4468b725c3a46e8e1284af0db09b16236ccd1422fc6b8e11524f839c548db0ee2bc6a99a558cb)
(br 101
closed_113_18
(br 99
(k 8 24 0x192738bb1b236c324b719a1262f46487d0c92dc9d0e717a3243a4b91761925b93e1ae2dc628bf1b6334a30648d92b45d8b7112234728b9126314609361d23045b8a318a364970b71b64c8628728db3046686d8629363344895a26425cb7294106568c116e25c468b91d226439ca51ae548728d70d72742f4930e927c35ca5132334c30738871063046b8de314314bd0c92e43e87487d1b24f8990c11262e4c30e5294a10d71d22fc24c458d72345c86d936364af03348d1ae2bce91822b46c8a51462ec4c8b70cd1b24b873942598608498c913a25c328530822243a8571762dc509d220c6189915236cb509917e2d44689b15e0e53a4448db1b2498cd0b91b6334c30e513a30c428b5132364a11661b22cc6b94a15a3346c93e538e1)
(br 96
(k 8 23 0x1763a44388d1b228c6d8748e119a2647397e1ce214408c317a3948f05d8970bb22c1688112a1945289d1b2708e50a313a7498a3541b630c931b217e4a8b717a1ca3848f0bd2444c8669461d23946d96a19a409661c21cc4588113a1a46c8b51d23244b9361863544689b17a23c528c916e36ca90e51b618c3887f13a2a45e89b1ce5686d86692a2144781c4db2b436cb30569c25e8708b32a43f86d9462dc3845b9363546c95e1ce30c4e8910e61f4748db0da1d24588714a13a5b85b91a26c2dc4e8c51ce4986d97e1b65687389316e354af2e41b65f8bb1322f46a8c30d92bc394a918a39ca104a88517e2940882313a1dc4083514224c5d9ce3544585491e2d44d8b31723a4a7)
closed_113_26)))))))))
end Case113
namespace Case114
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 114 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 114 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 114 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 114 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 114 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_114_0 : ClosedState 114 238 (0x140000000000000000000000000000, 0x8200000555500000000000000000000) :=
(br 96
(k 4 9 0x688bb156374538d91c631433c9f)
(k 8 23 0x5999a324cb04b8992dc689261264386691634c3346e93638c6c8d50bf1ba628478bf1963343d8b71861926286293638c6c95e15e18a1a48d12e354718649223746c86c8dd1aa324718d32745d88b0c51b2354892ac2bc6e8cf1763542ac890b3244314c31a21763749b0c7274334bf1b232c6990a18a3445989316e264618d320c18631c5f83717626c6a8991c657831cc51c633c6a8c923438c678bb1aa2646990a3446e8d92042dc688d315630c6c86c98a17e33c8513238c638d50c51ba2cc7187b196364af09d166418669163247f0c912e38c31c718c32dc698639561e41c6558c31323248506398a38c6e8c92344982dcc519a458d50c92ec0c72acc51ba3346a912364688fa1c63544d8991763646e86c96e1c625c6e8fe1ba598d11261c66193e0e3214498d10c9234324891023643449b0c520c3148b15e1a2598d528c3245d8d30af19230c3d98a25c448dd17e2cca7))

set_option maxHeartbeats 8000000 in
private theorem closed_114_1 : ClosedState 114 238 (0x140000000000000000000000000000, 0x8200000555400000000000000000000) :=
(br 80
(k 5 15 0x18e608c91a227c438d513220c4583f86499e1b45f8bb1c6578a71b2374374b7)
closed_114_0)

set_option maxHeartbeats 8000000 in
private theorem closed_114_2 : ClosedState 114 238 (0x140000000000000000000000000000, 0x8200000555000000000000000000000) :=
(br 82
(k 6 14 0x2cc2fca71a230c32c7b0c317e354648fe17e4086192a1a2364538fa264186428cb2ec186428d90c32cc3d8e327c19e428d93042ec648a71aa374a1)
closed_114_1)

set_option maxHeartbeats 8000000 in
private theorem closed_114_3 : ClosedState 114 238 (0x140000000000000000000000000000, 0x8200000554000000000000000000000) :=
(br 84
(k 6 15 0x5f8d914e37432c8d0c51ba5785f8cf0a6478870cd18a196558a31824086e89315e2343b8d91a234c990cf0f6374628d11a62649d1c60cb33c4e86b11612c558991b238c338871ba528d5)
closed_114_2)

set_option maxHeartbeats 8000000 in
private theorem closed_114_4 : ClosedState 114 238 (0x140000000000000000000000000000, 0x8200000550000000000000000000000) :=
(br 86
(k 6 13 0x30caf0cf186428d31b20f2294558cd2cc2ac718d324c34c970cf0f6304719521a64e86a8e314a2746c86b2845d8dd)
closed_114_3)

set_option maxHeartbeats 8000000 in
private theorem closed_114_5 : ClosedState 114 238 (0x140000000000000000000000000000, 0x8200000540000000000000000000000) :=
(br 88
(k 7 20 0xd918e34c1a64a8dd1fc6086995620c324638d315628c810931563746c91a18a3746992219e5489d0cf15e2746c90a15e4486e89b1a22cc991c61a6374ad09b10a154324af0f63746c8b70d318e448ad1c65086e8891423047194a18a294bf)
closed_114_4)

set_option maxHeartbeats 8000000 in
private theorem closed_114_6 : ClosedState 114 238 (0x140000000000000000000000000000, 0x8200000500000000000000000000000) :=
(br 90
(k 7 19 0x23ccb11a38cb71121c66286a8e329c21cb30cb1921ec3e8990ca2dc628d92bc23c658b312629c688d515a3247f0629c63445987f1b221c568991a6274830d31aa4f8dd0a7186608658e31aa5082cc6887f19225c5d8d51c65389918230c6e94a1a6588658b71c630ca9)
closed_114_5)

set_option maxHeartbeats 8000000 in
private theorem closed_114_7 : ClosedState 114 238 (0x140000000000000000000000000000, 0x8200000400000000000000000000000) :=
(br 92
(k 6 22 0x3749b18e2fc718c117617e38cab0bf1c6274831aa23c374628d91aa4f82dccd18e5986c92e1aa3e8c904b9aa2dc6e8b310a23c638cd22c31c418b113a374628851663249908b1325286996a16e2fca90479a62a4ad)
closed_114_6)

set_option maxHeartbeats 8000000 in
private theorem closed_114_8 : ClosedState 114 238 (0x140000000000000000000000000000, 0x8200000000000000000000000000000) :=
(br 94
(k 7 24 0x374718bf136334658538af18a14c3484d1764786e8c51763986e8bf19a4f8d90bf30c1cc6c89f1aa3746691215e2ec3c8c91b23d8578cd1361a45f88f0cb224648dd25c38c5f89b1b230c6a9461aa1ac428a30f22ec628c31b23246e9021b23545186b0f638c5d8c92742743c8850ee204628d51c6324b906697e29c5b8dd192508648cd0cd2845c8d91ba52871982186568b1)
closed_114_7)

set_option maxHeartbeats 8000000 in
private theorem closed_114_9 : ClosedState 114 238 (0x60000000000000000000000000000, 0x830000e000000000000000000000000) :=
(br 79
(k 6 18 0xa31be36c6a84b9721664388b0bd294568374911be36c548d92bc4086990617a508ab0bd1ba5d86e94e1ba2945c97e11634cc9)
(k 8 28 0xd703895e34c5586c9221dc3187512e2544c8478a7224428db1ae6a8c10579aa264558b117634c6b9420549962d4d514e26c5187516234c598db1ae528df0b71062ac489ba16e2ac588751b62944384a8a516a3049710615e448d70ab1ae568931ba5c85b86a90e36c6f8dd1ae16e3746f8ad2e4364659161ae32c6c95e3f8538b70db2d45688b0b7244558df1ba2bc598d70af2e42dc6f8ad1222bc6b8cb2142e46987514635c599123e86e8a91b22dc0b935c6e95e498790932d43d85b8fe15e3e89b0b916a26ca50b128c6086a8dd2846597a0dd2443186b1820bd2dc8d0dd1d4658d70dd2544187b14616e32c3d8fa17a374890dd1461f44b8951e43047f14a1722bc518510ea35c811761ae364ab0cb1825086c8d31be5397e16e35c6d86f94229c2fc8110628c448ab0d717e3f8ad0bf1f44286b8932e436ca50b72a46e8d327429c6a86b142174698a911e17c468850ab1522848717a374c9))

set_option maxHeartbeats 8000000 in
private theorem closed_114_10 : ClosedState 114 238 (0x60000000000000000000000000000, 0x830000c000000000000000000000000) :=
(br 97
(k 6 24 0xbf05b96a2549111632c5487f10e19c6b8830fa27c6d86094a1824288910216e25c4a87d0f21ec4088914a4e8c914e2ac37caf)
closed_114_9)

set_option maxHeartbeats 8000000 in
private theorem closed_114_11 : ClosedState 114 238 (0x60000000000000000000000000000, 0x8300008000000000000000000000000) :=
(br 98
(k 6 17 0x5b8bd0d22fc2e4c10a113a4184190a1ba3247f0c31a62745e87f1ba4d88b0b71562146c83d08a2ec2b8c928c588428c10a12c4618bd0fe28c4587721c32c608b51b22c4518bf23c548364b71462ac648871424f8ad)
closed_114_10)

set_option maxHeartbeats 8000000 in
private theorem closed_114_12 : ClosedState 114 238 (0x60000000000000000000000000000, 0x8300000000000000000000000000000) :=
(br 99
(k 6 20 0xbf1925e89d13234c5384f8c32942841486513a1fc4d88b14e214418c31f46d8d70d717220cad15e2dc1925e89914a2b45b8af1ae4685c89d1ae2b45b85c8d71f44489917e488b3)
closed_114_11)

set_option maxHeartbeats 8000000 in
private theorem closed_114_13 : ClosedState 114 238 (0x44000000000000000000000000000, 0x8320000400000000000000000000000) :=
(br 91
(k 7 24 0xcd0c61ec6f8cf1a63442e49b10e17e33c850d60b124c790bf2043345888126433c8f0cf18e34c9d18a156304699421325384988b0e61ec3887d1722ac6088114e2fc5095209b344608ab2d429c3889d1462a4638bf1023149f04c9a2284588e715629c3d8b5102568af)
(k 8 25 0xb10c126c2c46790e22c6486091e0b135c698cf25c1ce608df0df2e4ab0931be2e43049b0d2274698710cd2146486b8cf18e4c88b0db19a3248f10e25437c972cc0fa2e4598c915239cc12fc18a324df27c27c6b8b307d1ae388e713624c6d8738bf1ae26c3e98219233c6d90e0c917c970d71925585c8db1563249d0c115635c6d9421b63046b8b32c4a30649be264448910f62046c8d31661664f8db0cf1a6438e717e3346894a1622343049111220431ca109a39c39c6d9522746886090e334598304e71b64788b13e2946f94e1ae34c408ab1423646d837cc118e39c6891a166344638e71b64c8688d915636ca50cd18e5395a0b122c3e8629be19236c548451121a4738b126437c9711e16636ca5122334568a717e364af0df18221c588671222a44087914220c3649911234c39cad11636cb5))

set_option maxHeartbeats 8000000 in
private theorem closed_114_14 : ClosedState 114 238 (0x44000000000000000000000000000, 0x8320000000000000000000000000000) :=
(br 94
(k 7 23 0xe728c638fe324448d917e2dc3246c8db1d436c638d71722fc3c8b324c34c6b8c71263245993e18235c6394e192364598b717e578458db1123246c90e1ce29c648d917e35ca50c125c36c810ad18248829c7386b1721d4a313e35c649421b228cb10d91b65a8c5)
closed_114_13)

set_option maxHeartbeats 8000000 in
private theorem closed_114_15 : ClosedState 114 238 (0x40040000000000000000000000000, 0x8324010100000000000000000000000) :=
(br 89
(k 6 16 0x1960d71a66d86519e5486b8ed3045386d8a919633c6b8fa22436c6993e1263b4950a91ae5683f8d70ca23c0485311a26c5e8ed12a2fc970ed1b6578d1)
(k 8 24 0x4089913a1fc6a8d319e1da3446289b19e304a90c1284638d709b16e2a47396210e354708a10ee35cad0e71ae1824d8b70db27439c588d723433c910e7254638e1186558768a90fe17c428d318236c678d70e71ae284b10659ce35cad24c2345b8ad19e314588991c23b4384508b11da4d8c31a24b85488711a3846a87395a2c46b8688c325c4986594234c5583b4991866394e18e30c4a8c51c235430c971a21da35c738c11a2539121da3843d8cf1ce26c6b8618cb26436c709261aa5385691219630c708991a24b95e08912a2b4e118a35c35cc115229c7385b8a715e35ccb0a7196698628a91a61ec708971aa35c5395647869860936274538af0831a6558769862a46594a16e354658d71121c234ca109b1866084d8cb25c36ca50c32bcbd07b18a30c34ced11e31c558cb19e35cbf0b718224c304699da31c678d51b62b49f))

set_option maxHeartbeats 8000000 in
private theorem closed_114_16 : ClosedState 114 238 (0x40040000000000000000000000000, 0x8324010000000000000000000000000) :=
(br 92
(k 6 17 0xbd1621e46b9b639c418d10b726c508c117e3b44b8930d31da24c3288318e3446b9661423043788316635cab)
closed_114_15)

set_option maxHeartbeats 8000000 in
private theorem closed_114_17 : ClosedState 114 238 (0x40040000000000000000000000000, 0x8324000000000000000000000000000) :=
(br 100
(k 3 7 0x1ce3b4c11aa2ac528cf)
closed_114_16)

set_option maxHeartbeats 8000000 in
private theorem closed_114_18 : ClosedState 114 238 (0x40010000000000000000000000000, 0x8324048400000000000000000000000) :=
(br 92
(k 6 13 0x3846991e2ac6a8ed0518c51aa2ac5d8565786a9261ce4f86f8a318627c7397e1be27ca507527437c4f8bb1ce34ca1)
(k 8 24 0x768508b520c6c8cb0e71da2848705f0da2546c8e7112304428e11aa1da33cbb17e4986f86f8d52a45a8689761c221c618bf274628d329c32c6f8e70c1284438bb12a14e3b4b51a24b8608bf1aa2a41ce2f84929c354608bb2849f0c519e2ec3b87b12a384608870e720c33c60952214204498750ee2544287b1a633c5d93a0be4f8d528c3546f8738d11aa5387397e1765094a0e62042e8e70ea264688c310a2545a82d11a15c518688bf124548a522c29c2a46999625c19e2497e15228c5d98a1ce1ce538591022a4529164782fcc110e354698354ed1c25389718a17e33ccb116558688851aa2644387511a29c4782b0bb16c248a916a30c1866f8d5156768a51ce17e3146a9461863146888f32c6c95e1da304528d919e39c4986f8d51262946c8bf19e39ca10d319e4e9621821ce3b49517e069996738ed25c4f8738951c21d4328a70da25c5d8c128c32c679562c4b3))

set_option maxHeartbeats 8000000 in
private theorem closed_114_19 : ClosedState 114 238 (0x40010000000000000000000000000, 0x8324048000000000000000000000000) :=
(br 94
(k 6 18 0x17634c5286f9162445487110a2d44f8699722fc5986f89713a2e4930a112617c288a51822cc5d8d328c19452996172578d9)
closed_114_18)

set_option maxHeartbeats 8000000 in
private theorem closed_114_20 : ClosedState 114 238 (0x40010000000000000000000000000, 0x8324040000000000000000000000000) :=
(br 99
(k 3 5 0x608d11662fce7)
closed_114_19)

set_option maxHeartbeats 8000000 in
private theorem closed_114_21 : ClosedState 114 238 (0x40004000000000000000000000000, 0x8324058000000000000000000000000) :=
(br 92
(k 5 11 0x5785e9be2446c8d313623c6d8618d91be5b8ab0db1a625c4a8811563b4b1)
(k 8 30 0x1ce2ec6f84c88711a30c1f8631be1865e87f1da1b236c5087f10637c769023449708706e1c23e8910d214c6f837c99122364689862f45b87087717a3f93a0f217c6f86b086214258b50de244318870f61fc688ed2242f4619a61a6678708b716a1fc6f8cf1b660839c810fe2345086917a264678c11a64d86c8e71761865383297a26c384a11a61da6793e1b61b64c87d0ee1c4448d11da12e6c88b1c23043846093e518608a30b72744588313633c768bb0ca34c6f97e0d139c5f8b717636c518ed23c19633cc31822ec5086f97e23c384448cf2d46992a0cb39c4489f1a23045f8a313614e2fcc319e19e30c950658d930c5f89b1a233c6d93a34ca90df0df2043888519633c4d86594e2f4298a311e19634467952364af0ed0fa1d46186c94e27c5186592a1b64e8b71362fc1a66d8d91da508af0db2a4ab0df1021ec608b51061a65488917e3b4458699561a223c608b71be5186f95e384b1))

set_option maxHeartbeats 8000000 in
private theorem closed_114_22 : ClosedState 114 238 (0x40000800000000000000000000000, 0x832405c008800000000000000000000) :=
(br 94
(k 6 20 0x35c6a9721b21dc398590362d41d88b24435ca90f62242dc6a93e2847385c9c208f3846b8b91121d45987914649825c509aa37c4288f0f6224548b32c4528cb)
(k 8 25 0x3b46b8b71c22ec5a8951ce2cc3d88d04d9b22ec9d0d91ce478364b913a1ec598e711a558cf09b186234559961ae384598b512e2ac3d88319637c7398218219c5186b17625c3988b13a1ae5c86c8c11c25587098634c9f07093e30c6588d1562dc2dc9d0b71fc739021da2ec6f8cf0e12544088d13a2cc2e4b50b930c659121b222c708d319e17233c9b0ed204558cb11e3041962dcd92743849f1ae39ca906a9b2304658ab12a37c738a919e48822c698cf3647085b9521aa558a30ee1da6588d1ce1ce608bb0ed1c2448d70d71ce3849f2842e44789d09634c468c30e72d44b86a93e24433c699422cc6b94a0e11da498d90ed19e5b8830b719e4286c8ed2745486792237c37c678d72ac408a50df0ee204488a513a1d46b8d32e4354698851161ec558771122945d8cf284b1))

set_option maxHeartbeats 8000000 in
private theorem closed_114_23 : ClosedState 114 238 (0x40000800000000000000000000000, 0x832405c008000000000000000000000) :=
(br 83
(k 5 14 0x1b237c6a8911a639c224a90cb1a65086c9620cb3646f9563043646a8c11a64f86a8e12ec39ca5)
closed_114_22)

set_option maxHeartbeats 8000000 in
private theorem closed_114_24 : ClosedState 114 238 (0x40000800000000000000000000000, 0x832405c000000000000000000000000) :=
(br 87
(k 5 13 0x3b4b914e2545288112230c658659521be35c5e9621c2508d9)
closed_114_23)

set_option maxHeartbeats 8000000 in
private theorem closed_114_25 : ClosedState 114 238 (0x40000400000000000000000000000, 0x832405c808080000000000000000000) :=
(br 92
(k 7 20 0x2c4e71c20be598710e7244768850ea3646b8d50d31c22cc618ed26c34c428870f22446f8e12dc45825ca30e22041f8651122b4398c31662dc4288b1ae3b4990d713228c6a8fa1aa34c930d51c21e43b87d04e1bc4886b14a21c458931da35ca1)
(k 8 20 0xdb1ce3845889b1b21b639c708df16a5386b8d91964b8d50891667686b8b31c223c538db0fe1c236cc30698c317c9706d8926087524c3b46a8a70c11fc4b8698ce39c3a8fa0329da39cb316236c36ca71aa1aa36c9312e00d17ccb2b41c2568c116a26c4887912621c6f8cb1da5b8658d70e116e29cad09d1dc428698cb1aa35c7d0d51ae4b84b8e124c3a86d8b513a6186a9365d835c6188d1261dc6c95a26c384699662d436ca70971321c40a86516a2cc5d8df23c35c598fe2c4659160d532c348731ce384304db0cb2b436cd30630e61c46f9321ce3844d9161c25386d8e71ae588608d710232c3087916a2744b89b2eca10db19634c4b8bb0d32b4598b10df1b65082cc089b632c6993a2146c8d528c3846f8e71361d439cbb06995a4b8738e129c518db0769a636c608d7284a5))

set_option maxHeartbeats 8000000 in
private theorem closed_114_26 : ClosedState 114 238 (0x40000400000000000000000000000, 0x832405c808000000000000000000000) :=
(br 79
(k 5 12 0x739c235cc10d32dc6a82485f16e1e43588b1aa35cad0d72e434ca30d31aa35ca1)
closed_114_25)

set_option maxHeartbeats 8000000 in
private theorem closed_114_27 : ClosedState 114 238 (0x40000400000000000000000000000, 0x832405c800000000000000000000000) :=
(br 87
(k 4 12 0x708d7172166294db11e1f43f89b16e28c6a8d9)
closed_114_26)

set_option maxHeartbeats 8000000 in
private theorem closed_114_28 : ClosedState 114 238 (0x40000100000000000000000000000, 0x832405cc00000000000000000000000) :=
(br 80
(k 5 14 0xdb0de21c35cb10c11b25589313a2dc6f8e71a61be39c9f0d716226c738d329435cbb)
(k 8 21 0xd51b66c8608df10236c2ec831861fc569ce17628c6c8db1aa1b236c830fe39c608558d51523a8b32141da6c86a90a2d4739221aa1ac5a8870d72b4354910d727c478c11ce2cc35c8310a1aa5d9260de1644288f14a20c488db13e37c498708d70ca3645186b8d914624c851222f8751a64e839c358812ec4e8771b630c36c911da1ce518d306d8c31a2738c10e222c528ed2cc13a6b8df16622c338c10fe429321463045d8d51a61b221c598c31c26d8ab13a4d86a8df13e2b4518830d12043f8384d71be2045990a39c3b4870fa36c39c6a8d72a43546d956364af0a30ee3647682546c9ae34c930d322c598698fe1be1dc4a85b16634c991361d4738db0d11362ec6d8e7204418768e71b64886f8d31b236cab0d51c215c4389b0b6244418d91ce36caf2c41be7388b1aa24c5788706d15e4c8d90d11b6364ad0b31f437c6a93e1aa5486f956274b7))

set_option maxHeartbeats 8000000 in
private theorem closed_114_29 : ClosedState 114 238 (0x40000010000000000000000000000, 0x832405cd00000000000000000000000) :=
(br 87
(k 5 17 0x2d4d11c22ac738cf11216e33ca91021ce4187f0d11ae5285d8cf284354a70cf28c6d8d9)
(k 8 28 0x35c9d1da16e468688b70ea478911821763d87719e19e35ca91be36c344679ce0d73045b8df1da19e698fe1ce2dc6d8bb2041a66888112233c738771b641824cbb0da1ec7387382320c3b8db2141ae2ec60926204468df05f1dc2c8cf1ce438678e71b637c35cbb2942ec5b8e111e21c428911be1dc468cf1b61a6528708fe20424c679061ae608e72b42b4738cf0e120c5487b1b630435c7f10a1ae438a51be59835c5992639c39ccf0df1a62d4568738ba2944b8db2ec409121663441a2698df1761dc438932b43f8811121aa388b51ce1ce679160be224678d10ed34c35ca91b62dc1da6991637c6a9460b334c738c10d135c3446d96a1ce36c6094a538608db1be39c39c6b99e19e4e8708e71da5d8698ed28cab0d707a19c398df176176418850e12b44586b9461ae4386b85f2346985d91233c6d8688db39c2ec5a8d129434c338d912e1cc3a86d1b639c6b94e2aca1))

set_option maxHeartbeats 8000000 in
private theorem closed_114_30 : ClosedState 114 238 (0x40000000000000000000000000000, 0x832405cf9ab00000000000000000000) :=
(br 79
(k 6 12 0x1c2568df14a1a62b4384651161a4688cf1b65a86d8991120931cca90ea344768df30437c34c3c8b51ae568850d91c2528d12cc304e7)
(k 8 26 0x18633c3a87b1b235c33c768931aa39c6892e18637c2c8d30ba1dc708d120c39c6893636c39c39c679821b23b46987f0f62647398636c6f94a1aa3b46c86f8e730c608e11b62746b9520be1da35c931be38419e224ed1c2618810e139c24cc11b60cf132304689da36c738e11aa4185a8e71c236c8f0971965295a0ed1be39cc319e36c6590a0ea39c19e3b4d71ce1746f8f61ae37c739061be39c7d0e71da3446b87124c39c8f0e70e72d42d8711a623c6f8ee1a23b44791a38438437cc31ae1ac790d31a24b8db0ed3041966b88f1c237c3d8db1a63f8688d706c95a344679961c234c8f18236c870e71c234c6d8c125437c688e71b633c9b0d31be39c8507699637c37c6c95a1c24a8db294b306789932c6f8658971a21ac6c86d11223cad1b63846a83b4931862246d96a1b633c708d139c8b))

set_option maxHeartbeats 8000000 in
private theorem closed_114_31 : ClosedState 114 238 (0x40000000000000000000000000000, 0x832405cf9a900000000000000000000) :=
(br 81
(k 6 19 0x35c7386b8344ed1c2568a512e36c6f8e730c478738739521644d8df1ae2743b86794a2544c8970ea1e46d9661a21ae2946c98639c9f0254569ae2f8751da608d5)
closed_114_30)

set_option maxHeartbeats 8000000 in
private theorem closed_114_32 : ClosedState 114 238 (0x40000000000000000000000000000, 0x832405cf9a100000000000000000000) :=
(br 83
(k 6 12 0x1ce32c32c618ed3444f87094a1da4d8d50c315a1a27389b0fa25c598df1da354c10ad1aa344528498d91a24f8a913636cb5)
closed_114_31)

set_option maxHeartbeats 8000000 in
private theorem closed_114_33 : ClosedState 114 238 (0x40000000000000000000000000000, 0x832405cf98100000000000000000000) :=
(br 85
(k 7 17 0x364ed1ce384608738e11823b8810c136c37c698e61ce3f84a9aa2486d8b30ee29c6186d8d5186608811ce3a8568df1aa36c7091615a3843b4738cf1b6608d527c182738d51862746c86c99e27c6b9521821825488b1a6354a3)
closed_114_32)

set_option maxHeartbeats 8000000 in
private theorem closed_114_34 : ClosedState 114 238 (0x40000000000000000000000000000, 0x832405cf18100000000000000000000) :=
(br 91
(k 7 20 0x768e11be075364b50d60c13b48d1ce33c6d83545a8933646d8e71c21c25388f1da30cad0c31ce304418750f2174708db0e122c6590a1a237c558cb12233c7692a1ce36c6a8e114e1cc810d51b23b4618730e1204608ab2a419c6087f0de2143988d1a229c658ed19e4c86d8ed18637c698e72742543286b1b637c1ce608b33444089d0e12b4384699523549f0df12a1b22a49f07634c6789d156354a3)
closed_114_33)

set_option maxHeartbeats 8000000 in
private theorem closed_114_35 : ClosedState 114 238 (0x40000000000000000000000000000, 0x832405cd18100000000000000000000) :=
(br 93
(k 8 22 0xcb1a6354d10d31c25b86a8e12b415a6b8d516e2d47b0cb29c37c7687095a29c3d8b71f40e12b44e9a234c87068926618709ce36c1c2498cb1ce60830c3d89b3b4458df1aa33c598cb1b639c8507090a1ae4989916e37c658db0ca1d4738d528c34c708b708530c3a8b51b64083a86f14629c738b5186204658db22434c3449916625c448e719e1ce6092a0cb2b43b8738c3304518db1aa1aa4a94a0e12d4428810e73045186894e16a30ca51b63549f02488b11a2dc4f8e7384678d31b6354ab)
closed_114_34)

set_option maxHeartbeats 8000000 in
private theorem closed_114_36 : ClosedState 114 238 (0x40000000000000000000000000000, 0x832405cd18000000000000000000000) :=
(br 80
(k 8 24 0xcf3b46b8e10de1dc698679321da3c8df0d526cb510a2346d816a6a8d119e4d88512a2346f8d31c2264b71ce0e12dc6a946067936768d71b637c739821b21b4448730fa32c35ca90ee34c354331ce2343548b1b6538678768d926c338df1a62b43b88111628c6b8e71c25586d8d31be1ae5483d1ce1aa36c6994e3446786a8db1ae568890d319e458ab27c1826b8df1a60c11a276996196304cf12a1b25586f9b61a67094a0cf3b4518d71be0df1ae768b512a2243194a2ac4f8810d736cbb)
closed_114_35)

set_option maxHeartbeats 8000000 in
private theorem closed_114_37 : ClosedState 114 238 (0x40000000000000000000000000000, 0x832405cd10000000000000000000000) :=
(br 87
(k 7 23 0x37c186688931ce568cb0ad0721a43e8851761cc32ca521c3b46b8a50de2342c8752546785a8cb3543445a8709061d4468cf0d139c810568560e71ae688e12144383d0e63f86b8e71c25486f8bb0da1ec428951ce35c678b51223549f0e71be33c7096e0cf166688d51524d84188112a1cc3a86f11a2a4708b715a27c5d8cf2843b44a8a116e35c678d528c33c5d8a12ac6d8d9)
closed_114_36)

set_option maxHeartbeats 8000000 in
private theorem closed_114 : ClosedState 114 238 (0x40000000000000000000000000000, 0x8000000000000000000000000000000) :=
(br 117
(k 0 0 0x0)
(br 116
closed_114_8
(br 113
closed_114_12
(br 110
closed_114_14
(br 102
closed_114_17
(br 100
closed_114_20
(br 99
(k 8 27 0xd31ce26c31875176354d119e15e39cb10b112a2f47392632c28c5b88f1262c46d89b3042f46182b4ed1a2698bb1aa2bc891320d5182768e723430c7389311e2245b8b113233c910ad19e204588af1ce41835cd51821f46789b18639c4a9560e71a66d8b111a244578d13140de688db12633c448d515634c628bd1324f86885b8c11467389928418230c689da2944f8cb08914a6d8c517a284a70658c13b42c4699ce5983046d88335c698c517a284b90b11a63b4448b918a5f8e1)
(br 98
closed_114_21
(br 95
closed_114_24
(br 94
closed_114_27
(br 92
closed_114_28
(br 88
closed_114_29
closed_114_37))))))))))))
end Case114

private lemma single_fact {f : ℕ → Bool} {v : Bool} {q : ℕ} (hq : f q = v) :
    Fact 238 f v 0 (Nat.shiftLeft 1 q) := by
  intro x _ h
  have h' : Bit (Nat.shiftLeft 1 q) x := by simpa [AtBit] using h
  obtain ⟨hle, hb1⟩ := bit_up.mp h'
  have : x - q = 0 := by
    cases hd : x - q with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  rw [show x = q by omega]
  exact hq

private lemma solve_one (P0 : Nat) (hP : P0 < 119)
    (hcl : ClosedState P0 238 (Nat.shiftLeft 1 P0, Nat.shiftLeft 1 (237 - P0)))
    (r : ℕ → Prop) (hrp : ¬ r (P0 + 1))
    (h3 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 →
      ∃ i < 3, ¬ r (min (a + i * d) (239 - (a + i * d))))
    (h16 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 →
      (∃ i < 16, r (min (a + i * d) (239 - (a + i * d)))) ∨
        ((∃ i < 16, a + i * d = P0 + 1) ∧ (∃ i < 16, a + i * d = 239 - (P0 + 1))))
    (hx : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 →
      (∃ i < 3, a + i * d = P0 + 1) →
      ∃ i < 3, a + i * d ≠ P0 + 1 ∧ ¬ r (min (a + i * d) (239 - (a + i * d)))) : False := by
  classical
  let c : ℕ → Bool := fun x =>
    if x = P0 then true
    else decide (r (min (x + 1) (238 - x)))
  have hcP : c P0 = true := by simp [c]
  have hcM : c (237 - P0) = false := by
    have hne : 237 - P0 ≠ P0 := by omega
    have hmin : min (237 - P0 + 1) (238 - (237 - P0)) = P0 + 1 := by omega
    simp [c, hne, hmin, hrp]
  have hsym : Sym P0 238 c := by
    refine ⟨rfl, fun x hxlt hne1 hne2 => ?_⟩
    have h2 : 237 - x ≠ P0 := by omega
    have hmin : min (x + 1) (238 - x) = min (237 - x + 1) (238 - (237 - x)) := by omega
    simp [c, hne1, h2, hmin]
  have hn : ¬ Goal P0 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        by_cases hhit : ∃ i < 3, (a + 1) + i * d = P0 + 1
        · obtain ⟨i, hi, hne, hnr⟩ := hx (a + 1) d (by omega) hd (by omega) hhit
          have hci := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
          have hneP : a + i * d ≠ P0 := by omega
          have hmin : min (a + i * d + 1) (238 - (a + i * d)) = min (a + 1 + i * d) (239 - (a + 1 + i * d)) := by omega
          simp only [c, hneP, if_false, hmin, decide_eq_true_eq] at hci
          exact hnr hci
        · obtain ⟨i, hi, hnr⟩ := h3 (a + 1) d (by omega) hd (by omega)
          have hci := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
          have hneP : a + i * d ≠ P0 := by
            intro heq; exact hhit ⟨i, hi, by omega⟩
          have hmin : min (a + i * d + 1) (238 - (a + i * d)) = min (a + 1 + i * d) (239 - (a + 1 + i * d)) := by omega
          simp only [c, hneP, if_false, hmin, decide_eq_true_eq] at hci
          exact hnr hci
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        rcases h16 (a + 1) d (by omega) hd (by omega) with ⟨i, hi, hri⟩ | ⟨⟨i, hi, hip⟩, _⟩
        · have hci := hap ⟨i, by omega⟩ (by change i ≤ 15; omega)
          by_cases hP' : a + i * d = P0
          · simp [c, hP'] at hci
          · have hmin : min (a + i * d + 1) (238 - (a + i * d)) = min (a + 1 + i * d) (239 - (a + 1 + i * d)) := by omega
            simp only [c, hP', if_false, hmin, decide_eq_false_iff_not] at hci
            exact hci hri
        · have hci := hap ⟨i, by omega⟩ (by change i ≤ 15; omega)
          have hP' : a + i * d = P0 := by omega
          simp [c, hP'] at hci
    · exact hns hsym
  exact hcl c hn (single_fact hcP) (single_fact hcM)

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro p hlo hhi r hrp h3 h16 hx
  have hp : p = 107 ∨ p = 108 ∨ p = 109 ∨ p = 110 ∨ p = 111 ∨ p = 112 ∨ p = 113 ∨ p = 114 ∨ p = 115 := by omega
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact solve_one 106 (by decide) (by simpa [Nat.shiftLeft_eq] using Case106.closed_106) r hrp h3 h16 hx
  · exact solve_one 107 (by decide) (by simpa [Nat.shiftLeft_eq] using Case107.closed_107) r hrp h3 h16 hx
  · exact solve_one 108 (by decide) (by simpa [Nat.shiftLeft_eq] using Case108.closed_108) r hrp h3 h16 hx
  · exact solve_one 109 (by decide) (by simpa [Nat.shiftLeft_eq] using Case109.closed_109) r hrp h3 h16 hx
  · exact solve_one 110 (by decide) (by simpa [Nat.shiftLeft_eq] using Case110.closed_110) r hrp h3 h16 hx
  · exact solve_one 111 (by decide) (by simpa [Nat.shiftLeft_eq] using Case111.closed_111) r hrp h3 h16 hx
  · exact solve_one 112 (by decide) (by simpa [Nat.shiftLeft_eq] using Case112.closed_112) r hrp h3 h16 hx
  · exact solve_one 113 (by decide) (by simpa [Nat.shiftLeft_eq] using Case113.closed_113) r hrp h3 h16 hx
  · exact solve_one 114 (by decide) (by simpa [Nat.shiftLeft_eq] using Case114.closed_114) r hrp h3 h16 hx

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3.result
