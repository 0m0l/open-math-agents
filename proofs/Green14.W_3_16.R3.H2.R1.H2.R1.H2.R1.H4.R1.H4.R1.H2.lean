import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Proof of Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H4.R1.H4.R1.H2
-- Credit: @GusEllerm

/-
Branching certificates for `Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H4.R1.H4.R1.H2` (single unequal reflection pair at `p ∈ [99, 106]`).
Lane-parallel bitmask unit-propagation engine with mirror folding adapted from merged
`Green14.W_3_16.R3.H2.R1.H2.R1.H1` by @bigdegenenergy / Michael Siebert.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2

def F0 (P0 : Nat) : Nat :=
  match P0 with
  | 98 => 0x3ffffffffffffffffffffffff7fffffffffbffffffffffffffffffffffff
  | 99 => 0x3ffffffffffffffffffffffffbfffffffff7ffffffffffffffffffffffff
  | 100 => 0x3ffffffffffffffffffffffffdffffffffefffffffffffffffffffffffff
  | 101 => 0x3ffffffffffffffffffffffffeffffffffdfffffffffffffffffffffffff
  | 102 => 0x3fffffffffffffffffffffffff7fffffffbfffffffffffffffffffffffff
  | 103 => 0x3fffffffffffffffffffffffffbfffffff7fffffffffffffffffffffffff
  | 104 => 0x3fffffffffffffffffffffffffdffffffeffffffffffffffffffffffffff
  | 105 => 0x3fffffffffffffffffffffffffeffffffdffffffffffffffffffffffffff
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





namespace Case98
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 98 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 98 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 98 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 98 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 98 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_98_0 : ClosedState 98 238 (0x400004000000000000000000000000, 0x800000d0140200000000000000000000000) :=
(br 87
(k 6 17 0x1be32c608b90f21a62f4648510c22dc3c92e1922e43c956156408408d324c34c8d0ab1821e4549421a63744f8b91be324498811161fc4b8a12d437c609462fc34ca7)
(k 8 27 0xc91661a6548e30e613c3088119e354658b90d7172458749562dc172659820c934c5c8cf0db1c6374698df304548d716e508458cf1822843b8db11e32c5b8e31aa5686f8b706e942608f20dd2cc3f8890f21845e8699622ac608b70c12b4508db1964282b4588d7152698b90d33246a8790df16e508dd19e48838c5b8dd304498df1aa1b43585b8f21b63f8a91622ac37c8103c8b134c5497a19e2dc559920cb3046f8ad1922a4b30e319e2c4649724b86986992e2145b8ab19e3041ae6995a38c6a946067926698df1221fc6e87493e10e2e4748e328c214498e31721d4418c92ac33c971b65a8598a91ba1cc678c91160b137c5492e27c718698db2d44a814a569a6508b7146204558d52fc36c4f8e916620c658e31622b43c8a30cb2d42243e8831461d2498ad13e1624b84989729428c911922cc6b9a6468678608c912e2b42689317e33c348951ae2ccd31b62f4a7))

set_option maxHeartbeats 8000000 in
private theorem closed_98_1 : ClosedState 98 238 (0x400004000000000000000000000000, 0x800000c0140200000000000000000000000) :=
(br 112
(k 4 8 0xcb13e2cc5b8a30cf2645a8b1)
closed_98_0)

set_option maxHeartbeats 8000000 in
private theorem closed_98_2 : ClosedState 98 238 (0x400004000000000000000000000000, 0x80000040140200000000000000000000000) :=
(br 115
(k 4 10 0x2b4588911122e4288b50e6658a7)
closed_98_1)

set_option maxHeartbeats 8000000 in
private theorem closed_98_3 : ClosedState 98 238 (0x400004000000000000000000000000, 0x80000040140000000000000000000000000) :=
(br 93
(k 6 20 0x698c10b6214578e116e24c1dc599be2ac738b50ab32437c5a8bf1ce4f86491e19234c6b9522543046f9461ce718dd)
closed_98_2)

set_option maxHeartbeats 8000000 in
private theorem closed_98_4 : ClosedState 98 238 (0x400004000000000000000000000000, 0x80000040100000000000000000000000000) :=
(br 102
(k 7 19 0x6091a1d2304a51be1b62dc950c12643a45b8bf1761f43589527c36c608d32a45a8578b51763048f0db2e41664292211e294268a90661dc5f8e116a37c9705c9463846996212e2bc5c8bf1c2508608d31422ec2cc9f0f22d45f8e129c738e3)
closed_98_3)

set_option maxHeartbeats 8000000 in
private theorem closed_98_5 : ClosedState 98 238 (0x400004000000000000000000000000, 0x80000040000000000000000000000000000) :=
(br 104
(k 5 14 0x15e2ec7383a45d98255839cc123c19a5788511e518609522b4588d512638c5e8c9)
closed_98_4)

set_option maxHeartbeats 8000000 in
private theorem closed_98_6 : ClosedState 98 238 (0x400004000000000000000000000000, 0x80000000000000000000000000000000000) :=
(br 114
(k 5 19 0x4b8bd1be3243248f1121e4324951522c45c85c9461925387f17e1a23244091a2ac668cf)
closed_98_5)

set_option maxHeartbeats 8000000 in
private theorem closed_98_7 : ClosedState 98 238 (0x200004000000000000000000000000, 0x80000400281411b00000000000000000000) :=
(br 74
(k 5 10 0x1b225c6e8b50c71ba468e10579aa364638dd2cc384cd0c715e688e3)
(k 8 27 0x1661dc6f8790ca344708c910e0b33647394a0b337c748b71c24983a4d91a23a86a8df1761d45b8e91ba35c6c8e12bc1a25984f0d62ec6a85f0ea1762ccaf1ae0d52cc5d8d72dc6491e0d52cc5b8690fe0dc344a50d12bc3547d0c23846b8dd26c2dc6c87f0ca24c6f8e919a1923345b91e21c6b8e72b4192354b30ea2b4368b71c24287b08519239c4484296e1b23f8751c2166364af0d12b46b91a1c23746b8ad1d2638294b7136384638d11862cce30e915e384718d91ba35c639061d23546b8ad1c631c38c6c91a0b3324619061d4708cd22c17631cad1ba324598cd0fe38c6892e1d2354688af08523c738668e31ae4686b90626c324b318e374ab0d118e3a4348dd1b21864e8649561ba31c830e91862dc8d0b31d23343a8649561dc6e88d26c6b8708e31ec1be598c72442cc718e11ba4296a17617637c7194a334488b50c726c3245d92e1c65586395e39cb9))

set_option maxHeartbeats 8000000 in
private theorem closed_98_8 : ClosedState 98 238 (0x200004000000000000000000000000, 0x80000400281411a00000000000000000000) :=
(br 80
(k 6 24 0x1aa39c458af0ea0ec4087387329434897126374418c30ee3847185b8c725438c8510e1aa39c718bb3442e46e8d91c6558384ad33438cb5)
closed_98_7)

set_option maxHeartbeats 8000000 in
private theorem closed_98_9 : ClosedState 98 238 (0x200004000000000000000000000000, 0x80000400281411800000000000000000000) :=
(br 81
(k 5 13 0x7f11a5b89b10a3a46f8d115e15e5585b9661c6668d5)
closed_98_8)

set_option maxHeartbeats 8000000 in
private theorem closed_98_10 : ClosedState 98 238 (0x200004000000000000000000000000, 0x80000400281011800000000000000000000) :=
(br 94
(k 6 20 0x374971be3443a4398831921bc708df2543446f8971aa5186c8f622c39c6f94a2e42e45d98e1aa374638e11b24886a8e91c24d8688e91ba384639260af1be2f88b1ce2ec9d0dd1aa508e3)
closed_98_9)

set_option maxHeartbeats 8000000 in
private theorem closed_98_11 : ClosedState 98 238 (0x200004000000000000000000000000, 0x80000400281011000000000000000000000) :=
(br 83
(k 6 22 0x4689d0f60bd3a47905f21c3e8a50ea1c23646e92a1aa4b86e91e24c3547495622c5c86a93628c668528d9172354b70e916e5a87498e0d92dcd7)
closed_98_10)

set_option maxHeartbeats 8000000 in
private theorem closed_98_12 : ClosedState 98 238 (0x200004000000000000000000000000, 0x80000400281010000000000000000000000) :=
(br 84
(k 5 19 0xbe5989b07925c5588b16a254748dd1722843546f97a2b43a4a712231c718d7)
closed_98_11)

set_option maxHeartbeats 8000000 in
private theorem closed_98_13 : ClosedState 98 238 (0x200004000000000000000000000000, 0x80000400281000000000000000000000000) :=
(br 88
(k 7 21 0x6484495e20c6e8b90d51d4538c31c21ba254538831363d85e88700e1743386d0fa24c6390a1be3543f89318e20c9711a0d522c3387510230c4389323c354598bd28c31c6e8c92d46b86f8d51c2374619420e931c6b8c32b4668e3)
closed_98_12)

set_option maxHeartbeats 8000000 in
private theorem closed_98_14 : ClosedState 98 238 (0x200004000000000000000000000000, 0x80000400280000000000000000000000000) :=
(br 96
(k 5 19 0x2cc748ad11e2d439c830f61fc708dd0cd1dc6b8b70b319a1aa428830f61dc6892a2e42cc6b9522846f8e3)
closed_98_13)

set_option maxHeartbeats 8000000 in
private theorem closed_98_15 : ClosedState 98 238 (0x200004000000000000000000000000, 0x80000400200000000000000000000000000) :=
(br 103
(k 7 22 0x9310a3845785c93629c14e608f21822bc4d8a71c23d85b92e39c418df0df294304a118e30c15e609621ce20c6f91e34424c578cd10a1ac3c8831621340c8a11a21ae478a70af26c5287518637ca30d72a437c4d8a71a22c4bd)
closed_98_14)

set_option maxHeartbeats 8000000 in
private theorem closed_98_16 : ClosedState 98 238 (0x200004000000000000000000000000, 0x80000400000000000000000000000000000) :=
(br 105
(k 7 20 0xc917a344638e91aa37433c5e9061ba354870e31ae4986a92e1d2374688e32941f45e8dd19e548748d522c324588e31ba5986a88710a1dc558b30f225c328d119e5386a8a719e35c749221aa618648b11262a44288918230cad0b11c631ca1)
closed_98_15)

set_option maxHeartbeats 8000000 in
private theorem closed_98_17 : ClosedState 98 238 (0x100004000000000000000000000000, 0x80000600201008000000000000000000000) :=
(br 86
(k 5 12 0x17a394618e117e15626ccd12616a2fc668c324438c6a8db1ca364708b52742d4668c32a4648d1)
(k 8 28 0x4288f16226c5986c96a0e53647b1260b530c598e327c17a6c8b5192264a70e51262c45c8b332c1c41084d0b63243946c91e21c30c610c92ac3d8930f229c5991617a1c4498871662c4648fe0ab3944f86c96e214718d11664e8db0558cb30c5c8511321bc4188913e12c3586196636c3288d126344a506496e24c4789f16a2e46d8b30b329ca30c30f6224498b1166294518db2445f8d51ce13a1544985c93219c1965889d13e2645b8b92446d8e51b22fc6a8ab0bf28c2ac950bf1725398e3840e532c6c96e2143a8650f221c388e716a25425831c5991a558d10b72645f8598bf1323f8388951b21dc488570ca2d47385a93e498688b51661fc5f89326c26c5f94604696e374478ce2743c8871462fc498990ea1c4a51c238ccd0e31ce2d4588871a2354618728cd1fc5186192219a4983398e17239ca709b14a2f4718d51b23449d1b63743946d8cd2fca9))

set_option maxHeartbeats 8000000 in
private theorem closed_98_18 : ClosedState 98 238 (0x100004000000000000000000000000, 0x80000600201000000000000000000000000) :=
(br 87
(k 7 25 0x6586591e1921787719a2ac618648fe2fc20c618cb1924089b1ba2743c8e109b1ca30c7093e0cb2d46e8e1192598668b506a1443d85f1561b4458c924c5e8558690e61bc3f85f13618c41891126374618a30f2274598bd2541ba728c71c2538708c31925684e8e71262c44586d1ba30c5e95217e6a8d9)
closed_98_17)

set_option maxHeartbeats 8000000 in
private theorem closed_98_19 : ClosedState 98 238 (0x100004000000000000000000000000, 0x80000600200000000000000000000000000) :=
(br 96
(k 7 21 0x578668e71c631c39cb51724986e8bf166558891ca1c62fca9066966394719361ce3849d0c71ca5186d8b91461dc668dd1ca488638e11ca4a8d10c716a1b43b8e510e334458668c724c488a31724f8d90b316a1d4688a911628c4d8951ce538668e31c236ca5)
closed_98_18)

set_option maxHeartbeats 8000000 in
private theorem closed_98_20 : ClosedState 98 238 (0x100004000000000000000000000000, 0x80000600000000000000000000000000000) :=
(br 105
(k 6 23 0x2d46a94e19444883152344618c11621823445895a244658a50db18e5f86a8bf26c3b82b4c717e36c4a8fe3342943a87f0a626c438c3196224558cd0ee4f8588cb17e1dc548cd1b2578e5)
closed_98_19)

set_option maxHeartbeats 8000000 in
private theorem closed_98_21 : ClosedState 98 238 (0x80004000000000000000000000000, 0x80000700040000000000000000000000000) :=
(br 96
(k 7 19 0xe316232c578e113e3546b86594e14e6885f87d0ea344538831522b4930cb1c23443849f1ae354a50d711238c659761ca1ec294bb1a2488708b11ae3442ecab0cb27c2ec890e32d4990e31ae2fc2fc6b976244538d12742bc6a8a72e43445c86d13a1ec728d7176508df)
(k 8 27 0x678ad17e26c658db0c319e3246587d17e728728bd0fe3545682b46d9be5986f8e52fc1b6568fa4e86785c8f62044b84f0e522c588710e51dc3f8a117e3846d96a38c224478cb16225c3d8bf122234508cf0c62cc7098e0db37c728619121962fc5993a28432cb91c617a6395216a22c298bf17a38c638e11861723f85c8b317e2f47092213a30c5e88b2a4509760c7176658b111e2b44c8e319e2fc6d8b9192384930e51be18e3947087f2ec37c9311a1be598b517e4f8618e3162354648e12946883246d8911362c45089f17e2ec708d1394a70a90db2d4538a5142264718bf1862f4688bb1aa5586a8df0fe192618bb0bb1522c46893e1a2528ab1c2578d7))

set_option maxHeartbeats 8000000 in
private theorem closed_98_22 : ClosedState 98 238 (0x80004000000000000000000000000, 0x80000700000000000000000000000000000) :=
(br 102
(k 6 25 0x5489b1a221c5c89116a1ac344991421362d4338af10a1cc9f13a31c2c8478d22242a44f86913a19c3785d1322b44492635c6f8cf0fe30c29c6397609d1ca29c58996468e3)
closed_98_21)

set_option maxHeartbeats 8000000 in
private theorem closed_98_23 : ClosedState 98 238 (0x40004000000000000000000000000, 0x80000780100015000000000000000000000) :=
(br 83
(k 6 17 0xb719621c4886315e32432ca11ba186284648dd2641c21ec6d86d1964e8430fa5183749931c36c8f0db1ba558658b71ba2accd1821923749f)
(k 8 26 0xb51b64b832c970ee4e81e46497232c8504b9723f832cc32242f47b0e321c2e46c8750ee2643f8df1b64a8e10db16e1ec3b87f1b2384a10648b532c6c8db1423848d037cb532c3c8db0b72f4428891c2488dd0cb12a1f436cb50fe37c6e9360a11c25b8df2fc32c6e8db1721b63f8891be6086e8790c63644888313622c328891b61b65c91e1922f4708384b72fc37ca11824f8328830de2ec6f85f8bd0e24b8e319217e38c648c32743243388308a172348430da1f47190e17e1f42189516e468618db1b22ec719961c61ec890db23c32c6d9821be304618e127ca30bf17a1c4374a11221ba468cb1c26386e8c916a30c4599e1ba2fc4188f0b52344d86519e36c1e46c9821824489f0c128c38c64972192458658bf192508c72ac1be5a8770d22545c87b18e1c44f8dd16e1724d85b8fe1ba2fc8f11a2f42ac678bd172518e11b25786189111e17c608c713227c5c8891ba38ccd))

set_option maxHeartbeats 8000000 in
private theorem closed_98_24 : ClosedState 98 238 (0x40004000000000000000000000000, 0x80000780100014000000000000000000000) :=
(br 84
(k 6 18 0x1962f4c31b63745f8659120fe2e46e8db274324cf13e13e364718bf2840c30accb2ac6688704513e23c4d8bd1ba3645c95e07b32ca70c91c621c6d8648e31965589f17229ca30db19a2e4538df13e38cc1)
closed_98_23)

set_option maxHeartbeats 8000000 in
private theorem closed_98_25 : ClosedState 98 238 (0x40004000000000000000000000000, 0x80000780100010000000000000000000000) :=
(br 86
(k 6 19 0x18631c274349062341ec639321e46c8618cd1b231c890db19a1e4970fe37c6782747b11233ca90e13044789f0af18e33c47946186558e3)
closed_98_24)

set_option maxHeartbeats 8000000 in
private theorem closed_98_26 : ClosedState 98 238 (0x40004000000000000000000000000, 0x80000780100000000000000000000000000) :=
(br 88
(k 5 16 0x16e3044288b1c22241c25b9721c23344b88f1164c8708db2d4548bd1be1c2518e30df3242acad)
closed_98_25)

set_option maxHeartbeats 8000000 in
private theorem closed_98_27 : ClosedState 98 238 (0x40004000000000000000000000000, 0x80000780000000000000000000000000000) :=
(br 104
(k 6 18 0x2dc608cd16a30c9b1923843846193a224438a906799226c638e115a2dc6087728c2dc6194e23c6c830c9b1c21dc568b511e364648a723423c5a8cd18e384b1)
closed_98_26)

set_option maxHeartbeats 8000000 in
private theorem closed_98_28 : ClosedState 98 238 (0x20004000000000000000000000000, 0x800007c0002000000000000000000000000) :=
(br 92
(k 5 20 0x22c438610d224c418ab0d62547088516e3046486393a37435c6e9522d45e8b1)
(k 8 29 0x2ec6986989e17c3e8ab0699764f8698cb2141566c8d32743846e8c925c34c6a9460bb1c2374d91a63247f11e1b24982acd91a6284288e12fc0c92dc5d8e11ba6c90233c1ae2fcbd1a2384c70cb1aa1b22646a95633c2fcc722c196374648d312a1ac708d53645f85e8bf31c4083640d284a505f97626c6586c8d5196458830bb1b2478c9079176354a31261b231c9d10a33cad0bf1c21a65189f1761b24a88f15625c428dd2cc14a5f86d0261fc258c713632c4187d0a218c4382f10a2cc5d8d50ea1941c25f95a10e478d106397e26c3a8831761cc568d5284c105d85617c448a10f228c228ad0a61ba4c87d0fe31c6086e92e19234c870cf254374b30751061fc598c118e528d72a433c6b8d110a2b46e8bd2c434c1c25f8d31764c87f0ea25c5188b15a23c1825b8dd1a631c688fa26c374ab0d311e648708dd28434cb10dd2a4b5))

set_option maxHeartbeats 8000000 in
private theorem closed_98_29 : ClosedState 98 238 (0x20004000000000000000000000000, 0x800007c0000000000000000000000000000) :=
(br 97
(k 0 0 0x0)
closed_98_28)

set_option maxHeartbeats 8000000 in
private theorem closed_98_30 : ClosedState 98 238 (0x4000000000000000000000000, 0x800007e0141056000000000000000000000) :=
(br 84
(k 5 17 0x3e8bd14a2cc6a8dd0832e46786e92a28c1ba2487527c4386c8d51ba27ca10c92fc3546e92235cdf)
(k 8 28 0x1be3640d716e5e8730de1ac4c8d51ba36cdf1c22ec9d0e11ba1d43c8910488c937c5d9724b82ecdf26c1721925e8690d61dc4289b1b62ec6e9be384a10e10df19236cb911e374384b70931722dc708dd2f41ec2e8790be20c228690ee26c6a8b71b64588718652819c3b8331aa1bc4786b0a50910ec308730e21ec6a93a1d44289937c4d86e9764f86c94e05e93a36c5d86d94a1ecdf1c25f8648d717e1ac4f87b0862243a86b8bf2942f4990821fc508791b61863e8971362ec14a6c9c2354a306585d8fa24c618bf0f2374df1b25783546d8bf13635c3745e8d5284df1c263813215c3386530c658d51ba36cdf0e11ba5d89b02446b37c5e84e9761ba2543686b1223546194a26c5f8c927c1aa6f8d92bc364328c91aa518a710e2343747098e59830c5e8650ee224458d513e16c3d8c71b66f8e133c0af2f4648bb1b63744d8598dd1b64c86d92a24c3744a8d515e1f45f94a27c374a137cd3))

set_option maxHeartbeats 8000000 in
private theorem closed_98_31 : ClosedState 98 238 (0x4000000000000000000000000, 0x800007e0141052000000000000000000000) :=
(br 86
(k 5 17 0x17e1f44388913e648c7122284698c316635c2cc6c87110e2846197a0cf36c4f8a926c34cbb0658bb364e1)
closed_98_30)

set_option maxHeartbeats 8000000 in
private theorem closed_98_32 : ClosedState 98 238 (0x4000000000000000000000000, 0x800007e0141042000000000000000000000) :=
(br 88
(k 6 16 0x36c5099237432c6993e23c518659661ba548648b71865f8c70bf19621c338af18e1aa518a92f4374374b318e36c9915a6f8e1)
closed_98_31)

set_option maxHeartbeats 8000000 in
private theorem closed_98_33 : ClosedState 98 238 (0x4000000000000000000000000, 0x800007e0140042000000000000000000000) :=
(br 96
(k 6 16 0x1ae678b31763742c46b8b916632c4c92a36432c5f8711662ec9f0d528c32c6793a20c33c4d8931aa5284b8590da1fc4287509a28c588a51063645d95a708df)
closed_98_32)

set_option maxHeartbeats 8000000 in
private theorem closed_98_34 : ClosedState 98 238 (0x4000000000000000000000000, 0x800007e0100042000000000000000000000) :=
(br 102
(k 7 21 0x13a708d31ae37435c6e8bf1a630ca509331c17e30ca513a2ec950708bf24c438dd1765086d82b4618b733ce110232c5d8d726c384698cf1ae51830c2b4db0e221c5d8dd3846f92e0a315a32c6c8a516e2ec6e9c25386f9520d9384af05b885086154448d91a62fc6e9be5982cc548bf1ae6f91e0cf2145787093232c31c4088712e224318c32846986591e35cb11720599ba1943e895132224638a915a2dc5c8cf37c9f06e8bf3848d)
closed_98_33)

set_option maxHeartbeats 8000000 in
private theorem closed_98_35 : ClosedState 98 238 (0x4000000000000000000000000, 0x800007e0100002000000000000000000000) :=
(br 90
(k 6 22 0x19628433ccd15a1d4448bf1ae2dc5d9be182334e10599c2518a70cd22c3348d05d8c3384d90df2a43846088f11a24c4b88b19e35cb10549be36459897324698db)
closed_98_34)

set_option maxHeartbeats 8000000 in
private theorem closed_98_36 : ClosedState 98 238 (0x4000000000000000000000000, 0x800007e0000002000000000000000000000) :=
(br 104
(k 7 21 0x6a8bf18e204668ad1ae0f631c679361aa33c990d517e31c9505f1aa4e86d8bf18e4985197a0921d45a8d723c3246b8cd1b22ec4c88f18e354a10a311e1ec428bd0922fc6a8c71b6588678a310e2445488f13a4f8d30cd384538c1)
closed_98_35)

set_option maxHeartbeats 8000000 in
private theorem closed_98_37 : ClosedState 98 238 (0x4000000000000000000000000, 0x800007e0000000000000000000000000000) :=
(br 85
(k 0 0 0x0)
closed_98_36)

set_option maxHeartbeats 8000000 in
private theorem closed_98_38 : ClosedState 98 238 (0x4000000000000000000000000, 0x800007c0000000000000000000000000000) :=
(br 113
closed_98_29
closed_98_37)

set_option maxHeartbeats 8000000 in
private theorem closed_98 : ClosedState 98 238 (0x4000000000000000000000000, 0x80000000000000000000000000000000000) :=
(br 118
closed_98_6
(br 117
closed_98_16
(br 116
closed_98_20
(br 115
closed_98_22
(br 114
closed_98_27
closed_98_38)))))
end Case98
namespace Case99
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 99 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 99 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 99 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 99 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 99 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_99_0 : ClosedState 99 238 (0x400008000000000000000000000000, 0x40000010800540000000000000000000000) :=
(br 88
(k 6 20 0x688e718237c8f0e72b44188911a2444a8669aa32c4c8e91ca0d932c738d118637cab0871d23446c97e15a2545f84394a394d30c319a264a7)
(k 8 27 0x9b10a0bf19638c7391a17e4388b16e354ad1be0dd1662acc11d234c9d18615a2ac5f8699d21ec348609461b439cb30e626c718c3224156608bb1be3a46c8731aa408e50c11c632c6a8891ca2fc739a21862ec728810da3546f91e1ca38c930d10d2354448931b237c38c7387f1ca3444795a2dc3647196630c67832c792eca50519b2304374ab19e2dc2fca51be2ec478e52643543044b8e73645d8e906a982418689323946e87298633c910d90f22dc468671ca32c478991ce34c394688c30fa2dc678df29434cbf254364428910cf1a65587b1aa37c3649b1ca3441ca4298623c4994e0e31ce20c3d0dd14e224418e31964887f10a2cc264689ca3a44e8d31b25783648116e1c46884b17623c538931361a24b85d8d1294488e71ca30c7199a1c633c6986994a1825786689119e38cc31a21a239c6e8d51d234c6792615e2cc669361a239c6e9761462341d8970b2224748d30d626c738a52fca9))

set_option maxHeartbeats 8000000 in
private theorem closed_99_1 : ClosedState 99 238 (0x400008000000000000000000000000, 0x40000010800500000000000000000000000) :=
(br 90
(k 7 22 0x3a43787f18238c6f8d519a19a578718e930c488618bf21c112748c31c637c388bb17e304830749962fc9709313234c4195617639c698bf19a21c9b0c11866e8558711c637c668dd29c32c6a8bb1863a47195a182678748bb1be30c6e8990992fc5386190223c2f8cd19e4a8162069a6354678dd19a244a9)
closed_99_0)

set_option maxHeartbeats 8000000 in
private theorem closed_99_2 : ClosedState 99 238 (0x400008000000000000000000000000, 0x40000010800400000000000000000000000) :=
(br 92
(k 7 22 0x4e8d90aa1e4668c10e62bc164669361f43a4b31ba19a3046e8669462b4598df264728344a31d22cc3b86c92e2345a87113638c6592623c38c5f9520ad32c688b31ca528658d90f21f4548e911e2d44889d1464a8c309b33c1be5f8a3186344538911ca334b1)
closed_99_1)

set_option maxHeartbeats 8000000 in
private theorem closed_99_3 : ClosedState 99 238 (0x400008000000000000000000000000, 0x40000010800000000000000000000000000) :=
(br 94
(k 7 23 0x1a609b3046c946334718c30d3186374ad0c32144a85193237c12a264579a637c6c8f60c134c718df1b23f84a8d32745c8698a515212c1a60a4c11b23e8890b21fc4e88117237c668b525c34ccb0811363344c8dd0f6498658d32c432c698b10fa24cab0c319e3045589b1ba538e5)
closed_99_2)

set_option maxHeartbeats 8000000 in
private theorem closed_99_4 : ClosedState 99 238 (0x400008000000000000000000000000, 0x40000010000000000000000000000000000) :=
(br 107
(k 6 19 0x3945a8bb1221f4428558b925c5388b0cb1d24989b1a21962e44b8b50da3a46989b23c2b45c86310222c4d8b312a244749461d2344af1063346f8dd)
closed_99_3)

set_option maxHeartbeats 8000000 in
private theorem closed_99_5 : ClosedState 99 238 (0x200008000000000000000000000000, 0x400004100820aa800000000000000000000) :=
(br 82
(k 6 18 0x1a25f8b91ae1ac498b50bf1b65e85e8db20435ca106897e35c9518a15a37cb11523544885e8c91aa25c6d97614239c8d)
(k 8 22 0x39c658930e71be36c748691ba408e30bf1d23746a8cb1a24287d1ae13e24c228611d236c6e8cb1524886a98a1ba1a64f8850ee18a4984f8bf1962ec970c5204738db19237cbd0d70bd27c688dd2e42a47386f1a235c648d31d23149516a1ba13e1e4408972f4324871ae1965a836cad1123d87d05c93e498d51d231432c498db2548b0d718a2fc718e70cb1ba21c2a49f0df2544087d16a18a458bf2f435c749725085e832c9f17e25cdf0e717e5482492635c4885e8d51ae24c7d18a1d22b46b8c51ec3a4738ad18a478698c510623c6d97218a35c34c7d1ce3a4a116a0d327c34c8711e1145c8930bf1ec3787d1aa2d4748c522cb10739761f427cb911e1bc354a10cb2a45a8851ba35c39cc509f17639c911d21ae3146996246837c6e97a2e4648db0db2042fc850b91f4548e91aa17a38c658db12e5d86a9221aa1bc2d4cb11a2e46d96234499))

set_option maxHeartbeats 8000000 in
private theorem closed_99_6 : ClosedState 99 238 (0x200008000000000000000000000000, 0x400004100820aa000000000000000000000) :=
(br 83
(k 6 13 0x1aa35c32c5a93e1f4498e30d52642ec6581d1a63447191e1aa2d4910d117e36ca50bf1b637c5c8992c42fc528df17236cbd0d11ba35cc5)
closed_99_5)

set_option maxHeartbeats 8000000 in
private theorem closed_99_7 : ClosedState 99 238 (0x200008000000000000000000000000, 0x400004100820a2000000000000000000000) :=
(br 87
(k 6 19 0x38c5e8569a63a4628749121d24a86a94e1aa314b10d532c27c3e87f1d21ec3b85d12a23c448b11ce32438c5e8a734c8d0e9192224588d51a24c83446295a354a509f1a238c5c8e91ba5088b)
closed_99_6)

set_option maxHeartbeats 8000000 in
private theorem closed_99_8 : ClosedState 99 238 (0x200008000000000000000000000000, 0x40000410082082000000000000000000000) :=
(br 89
(k 7 25 0xb13145a8870fe1a4408d3192126478d117e0bf1923c8672145d8314649ce3a48d0bf1ae21c548fa16a314910d12647185f8d710e528314d51a637c6b8e31a25387388513221c5287d1a63145f92a17e35c4988b1a632c4a8e31ce578628e31222fc6b8871a24d8dd)
closed_99_7)

set_option maxHeartbeats 8000000 in
private theorem closed_99_9 : ClosedState 99 238 (0x200008000000000000000000000000, 0x40000410082080000000000000000000000) :=
(br 85
(k 7 14 0x6a8e90e91ba324bf0d11ec17e11c5e8ce1e4910bd1aa2a43f8891b63249f0c913235c698d516a344ad0ad1321243c8bf1ba39c6b9761aa35c378851ce3745a98a0d529c3a87f1223744c8a91762247391a18a3445f8d71aa508748db19224c448e7132374af)
closed_99_8)

set_option maxHeartbeats 8000000 in
private theorem closed_99_10 : ClosedState 99 238 (0x200008000000000000000000000000, 0x40000410082000000000000000000000000) :=
(br 91
(k 6 15 0xb517236c7485798a18a2945a8db21c2ec629221924a8738e91962e46a926284354ab1ba1262d4748dd1b6548658c91ba4c8338df1ba3a4b3)
closed_99_9)

set_option maxHeartbeats 8000000 in
private theorem closed_99_11 : ClosedState 99 238 (0x200008000000000000000000000000, 0x40000410080000000000000000000000000) :=
(br 97
(k 5 14 0x1aa344748dd16615a578db0509be5886e92217238c6894a1ba4682ecd529c344538dd2ac36ce7)
closed_99_10)

set_option maxHeartbeats 8000000 in
private theorem closed_99_12 : ClosedState 99 238 (0x200008000000000000000000000000, 0x40000410000000000000000000000000000) :=
(br 103
(k 6 16 0x29c6289f16a6f84289f15e748588c50fe294548bb2543a44a85710a1ec2c4a7152344528b515e38c9913618a3a47196e13236cab)
closed_99_11)

set_option maxHeartbeats 8000000 in
private theorem closed_99_13 : ClosedState 99 238 (0x100008000000000000000000000000, 0x400006100122c0000000000000000000000) :=
(br 85
(k 7 21 0x334588d30fa24c6a8851ca1d4196628a912611c3b8c11a63548d1220e52fc2c87712239c658a91fc6c832cc50fa3946a8db1a64f8d70d51ae4b8468d312a36cad0d722c314328911062fc5688d12a4c8488991ce35cb30488f23542687116635ca7)
(k 8 21 0x39cbf16236c6a8728e711e354d31ae13e364608e31ca33c17c679622e48d0d319a3546788d1c62e46c8d72a433c548d91ce35c850d91b633c6a8d716238c72926106354398699261ac728c11b238c6b9421b233439c8d12638c728d732c39c6b8d30be33c2fc728d5284354770bf1ec34c8f0c5244658d90d30ee21c728d92b42fc6b9523f8738d319623c6a8e50c51ce35caf0c122434cad19a458122628d5334728c11ae364739661ce314678e519a0cd18a378530c2598588d71ce6592a1ce1ae39cb11262144586999e38c448d509d3345992e19a33c428698cf2e44085c8d30da16c2f8811b2508e30e315e5f8568db1a63146a8cf2a433c4192a17e599320d32fc6d8cb11e1c44b8b31c63646b8b90992b4608354d333c2b46792a1961e4678a110a354728bf27ca7))

set_option maxHeartbeats 8000000 in
private theorem closed_99_14 : ClosedState 99 238 (0x100008000000000000000000000000, 0x400006100022c0000000000000000000000) :=
(br 100
(k 4 12 0xaf19e728971ce3344c8d515635c588db)
closed_99_13)

set_option maxHeartbeats 8000000 in
private theorem closed_99_15 : ClosedState 99 238 (0x100008000000000000000000000000, 0x40000610002280000000000000000000000) :=
(br 90
(k 6 20 0x38c648830950c23040a88524c5087d0ea2e4698658d329c38c971ae19a6a8628cd1aa4f8628e326427c6288f0d3284428591ce3244b9621aa35c6687f12e548db)
closed_99_14)

set_option maxHeartbeats 8000000 in
private theorem closed_99_16 : ClosedState 99 238 (0x100008000000000000000000000000, 0x40000610002200000000000000000000000) :=
(br 91
(k 7 28 0x394cd11a33c358d30fe2c41ca669022a4264d90e51d43343f8570f213c3a8710a61ac698e716619a488810be3249507399633c718c91a64e8728e71c63e8890cf25c34c728d928c6d82cc518b9234418e3314394578e71923348b0cd15e0fc1e87f0a611a168751ce3243185f13238c6d96a13a394718a30fa2444583f0fe25c698e71622d432ca11b64f8488d3106364328891ce324ab)
closed_99_15)

set_option maxHeartbeats 8000000 in
private theorem closed_99_17 : ClosedState 99 238 (0x100008000000000000000000000000, 0x40000610002000000000000000000000000) :=
(br 93
(k 6 22 0x33c478d50ee36c6c8e319211e32cb70e719a4984c9023942cc738e3192508738fe1aa1fcbf0cd16a2dc6d8fa13a19c728b91b21f49514617e2e46494e17e39ca90a71b2324ab0b919e2a45a8a11c6394ad)
closed_99_16)

set_option maxHeartbeats 8000000 in
private theorem closed_99_18 : ClosedState 99 238 (0x100008000000000000000000000000, 0x40000610000000000000000000000000000) :=
(br 97
(k 7 19 0xa91c62cc6b8c90e51925386c8cf1ca3247391a1b22b4678e31621a4738d32841fc588a915a33c910b31922146c92a1ae2c4408e71aa5186797619e3545d8b31c63248f0e31762ac408b311e3246a92e1aa33c5d87d1222c44b8a91c64c8254af12e35cb50508972d47296e15a33c728e31462d49f)
closed_99_17)

set_option maxHeartbeats 8000000 in
private theorem closed_99_19 : ClosedState 99 238 (0x80008000000000000000000000000, 0x40000710004a21000000000000000000000) :=
(br 88
(k 5 12 0x6f9862bc678d111a2446686f8e516a304448db1a2558418c119236c9f0c124c27c688df19a36ccb)
(k 8 27 0x3247186989b1b638cbd0cd19636cb50dd13636c688fa066936448950c11f43386910625c688c323c6787187b1ba304658e51b613c4b8308db23cad0db0db1025e89707195a3d89f19e1cc30c7d19a18634c9d1a21c6324698cd1a25b9461ca0d65a87d19e36c6590a37c0cf34cbd0de1ac718c10cd1f419e38cd31d42f8608fe214688b50c1254398e50e52dc34c728cf1c64f8dd1be5082f4d30d128c4e8db1ca16a6587292a19238cc30c918636c9319e1ca32c3889b16e33cad1be0d11826988516a19c6f8e5284a50db1ca30432c5292617a518830cb1824f8cd1be18228c6f8cd1ca5088519e558618dd0c92dc3c87295a25c7185588f2d43d86190a37c6591a1c6304508c90c919a394b70db25c2dc930e31f4324d10cb16e3346895619638c8d19e488648c311a29436c6489b11a478e3182374af))

set_option maxHeartbeats 8000000 in
private theorem closed_99_20 : ClosedState 99 238 (0x80008000000000000000000000000, 0x40000710000a21000000000000000000000) :=
(br 98
(k 5 15 0x5893e2743449b12e23c678bd122284718b514a0c12c44d89114a164418db1be38c6792619638c8d)
closed_99_19)

set_option maxHeartbeats 8000000 in
private theorem closed_99_21 : ClosedState 99 238 (0x80008000000000000000000000000, 0x40000710000a20000000000000000000000) :=
(br 84
(k 6 21 0x36ccb1821bc688930cb2c4488dd19212e344398cd1922443f91e21438c6294a0e3304af0cb23432c32cc10be374648db25434c5793a28434cad0c91a624c558db162334c306d11a2b45e8db1ba334a3)
closed_99_20)

set_option maxHeartbeats 8000000 in
private theorem closed_99_22 : ClosedState 99 238 (0x80008000000000000000000000000, 0x40000710000a00000000000000000000000) :=
(br 89
(k 6 18 0x728d1126204618a905b8d1394910689ca34c9d12e1521d41988b12e2dc6e89d0d2244a30e526c508df0a912625c4d8a10c20ec3e85d13a2046f96a1123942f88312a0b43989d126374678c32bc718344911c637cc5)
closed_99_21)

set_option maxHeartbeats 8000000 in
private theorem closed_99_23 : ClosedState 99 238 (0x80008000000000000000000000000, 0x40000710000800000000000000000000000) :=
(br 93
(k 5 10 0xb7196718b10cf1ca38c5b94219a32c950cf1c636c910cb2a437c678b11ca598dd)
closed_99_22)

set_option maxHeartbeats 8000000 in
private theorem closed_99_24 : ClosedState 99 238 (0x80008000000000000000000000000, 0x40000710000000000000000000000000000) :=
(br 95
(k 6 21 0xe30c62844588d0cb1cc32c9510a374728c90ab192418b30c91c6374a317a11a1e45487f17a3248f0d11924d85d8cb12a2f4398e31924f832cb51463943446292221c4d8ab0c1324598bb24c6d8df)
closed_99_23)

set_option maxHeartbeats 8000000 in
private theorem closed_99_25 : ClosedState 99 238 (0x40008000000000000000000000000, 0x40000790002000000000000000000000000) :=
(br 89
(k 5 11 0x3445689317e3043245d8b92646586888515a28c4a8cb2dc33c6b889162324ab0d11ba538e3)
(k 8 29 0x5186b8f2194378cb1a23543988f0bb1b64f85b8bb1b64c8e30cd0d61b46a8dd1ae27c409061ba4485e8770de1cc6a8ad1a232c7f06b90a2f46a8cb18a3348b0d729c22c2e47f13e344334b718229c6a92617a374568a70dd3042dc56996488488a71322246e8c517a204af032c9b172264458bb0ee5e8d50de1764f8ad14e2bc448cd1a23741821e43a9362f43e891176274328ad196354b7284284718c518235c6e8b90fe5f838c5e89b32c608499ae1dc28c6095a2ec32cbf1ba468264db16e284468cb17e4a8458438c10c25688f17e27c3f8719361f44e8b91a21a26a8951b65283b8bd1762546b8a70d12944888d1822fcb10a71a22e4388e31822646e9921b63142ec608cd26c344418fa1ac6a8ad0bb1364e86494a1924688f33c2dc518770c516e36caf05895e3f88b13e2ec6e8d70db1aa2dc9b0911423046e8d7162538608cb1123545194a324ab))

set_option maxHeartbeats 8000000 in
private theorem closed_99_26 : ClosedState 99 238 (0x40008000000000000000000000000, 0x40000790000000000000000000000000000) :=
(br 97
(k 6 16 0x608ad0e32442e81f4c115a204358ab29c85064982498af0770f6204448db15a1ac538af1362ac679461725e86b8bd19a468568d111a2ccb7)
closed_99_25)

set_option maxHeartbeats 8000000 in
private theorem closed_99_27 : ClosedState 99 238 (0x8000000000000000000000000, 0x400007d02820fa000000000000000000000) :=
(br 69
(k 7 23 0x3245e8571ae1ae2f4a10db14a2e45e9021b62ec8705d97a27c6b91a0cb2743c88914e36ca30f61762143b8610d629c4c8bf0fe21c3287b24c3e82e4df0628bf2e46b8bd2ec4486d88120c648648c11be4786b94e09913a5c8a50f21f43b8510d21cc3888914e26c6d8c91ae4b9c63740dd324df1c635c2e4730d21b45087194623c3e89514a688314509be6a8cd)
(k 8 22 0x5c8df2fc5487313636c6b9c63446e8718274e32fc38c5f94e1c62fc408c52b437c658d11b66b93e02f93a264568a70e22046c9723346b8bb0bf12226c3e88f13228ce31b6374bd06e8891021f45f93e2541726f89f1ba5e820c408d138c6e8cb0ee28c488cd2b44e9420d11766f9aa1962844b89d0c527c3d87f1721425d825c5f8811b62447913a1be538a938ca502fc4d8b93146d8a717a718df304142374df1c635c688718a91a2528284df1c64f81b6568bd1766f93214238c6b8bd29c1a22ecdf1c65c85d8690d620c4287113e38c548b924c37cc106c8c138c910db17638c8f12a64817e5e9be1be2ec37cb91121f45488138c2fc6e8cb0ee28c1ba3394223c6b95a1ba6082fc6c8c11ae7198a0c10c12042288514e1be4e8911527187711e254518bb29438c38cc115224c538a51721c629c358b92b44a9923548d))

set_option maxHeartbeats 8000000 in
private theorem closed_99_28 : ClosedState 99 238 (0x8000000000000000000000000, 0x400007d02820ba000000000000000000000) :=
(br 90
(k 5 12 0xdf1c621c4a8cb0e32f41c66f94a17638c4589510e2f4c91521963747199a13a6b8db)
closed_99_27)

set_option maxHeartbeats 8000000 in
private theorem closed_99_29 : ClosedState 99 238 (0x8000000000000000000000000, 0x400007d02820b8000000000000000000000) :=
(br 85
(k 6 22 0x688971061f4750d23745a89d1aa0b53446c8ad224428688db2644088b0cd28c5284997635c5e85e88913627c4c8dd0fa2146a8d9284df)
closed_99_28)

set_option maxHeartbeats 8000000 in
private theorem closed_99_30 : ClosedState 99 238 (0x8000000000000000000000000, 0x400007d0282038000000000000000000000) :=
(br 91
(k 6 18 0x2e46885c8df1a2718dd05c9c6548344df2ac1b6718df30437c718b90fa2a4930b90910e621c568d10d63042a897172718991566483145e8b937ca10d118a294364649c6234558cd1ba518344c51b64a8d5)
closed_99_29)

set_option maxHeartbeats 8000000 in
private theorem closed_99_31 : ClosedState 99 238 (0x8000000000000000000000000, 0x400007d0282030000000000000000000000) :=
(br 87
(k 4 10 0x2fc468931ae2e44f8db17a364e3)
closed_99_30)

set_option maxHeartbeats 8000000 in
private theorem closed_99_32 : ClosedState 99 238 (0x8000000000000000000000000, 0x400007d0280030000000000000000000000) :=
(br 97
(k 7 23 0x6f85d0dd1b65a8cd0e31ba5e835ce32442e4478770ce1ba5b8bb1921ec668d51a24c86e8d11aa1ba3445d9262f44393a0d719227c3e8b51aa1acdf1123446c8b719a508374df2541763646d9be518a50609c6548ad0568c91aa3745a8b713a334df234538ab036cc138caf)
closed_99_31)

set_option maxHeartbeats 8000000 in
private theorem closed_99_33 : ClosedState 99 238 (0x8000000000000000000000000, 0x400007d0280010000000000000000000000) :=
(br 89
(k 6 19 0xd91822645f88f18a17e30c6b92e1a2518a70b92ece313a374658ab0e30d63043a891152284688c315632cb70bb35464895)
closed_99_32)

set_option maxHeartbeats 8000000 in
private theorem closed_99_34 : ClosedState 99 238 (0x8000000000000000000000000, 0x400007d0200010000000000000000000000) :=
(br 103
(k 7 23 0xe30f624c418c30df1c66681926f926214578d51ba2e45e936284284628d10cd26c37c6c97a192468c11ac30c578b91a22cc16e6f9360e32b4c121c21c6f8c51723546c91e2543146087515a2e46892e0cd37c6e88d10a254548d904d8af38cc1186354a30df1c66d836c688b710a354df2ac2e46e9761be38c6d8af1821c6518d11563542e46e9762846691618a2e45d8d11c63049f0c91722cca5)
closed_99_33)

set_option maxHeartbeats 8000000 in
private theorem closed_99_35 : ClosedState 99 238 (0x8000000000000000000000000, 0x400007d0000010000000000000000000000) :=
(br 105
(k 5 14 0xf22bc338cb1663646286597e0a11725f93216e324a30294cb1322fcc516e3246793e17e33c5a91635ce3)
closed_99_34)

set_option maxHeartbeats 8000000 in
private theorem closed_99_36 : ClosedState 99 238 (0x8000000000000000000000000, 0x400007d0000000000000000000000000000) :=
(br 88
(k 7 19 0xcd16615c5e87b12a142538a30cd2644b825ccd2ac196508971561ac6d93e11615c5f8d93243343b86b11e25c2a8430a63242847d21c2ec648a31663648d0db2d432c518d51b6294298ab1662d49d0db18a2ccb705e8ad1762542f97236cc3)
closed_99_35)

set_option maxHeartbeats 8000000 in
private theorem closed_99 : ClosedState 99 238 (0x8000000000000000000000000, 0x40000000000000000000000000000000000) :=
(br 112
(k 0 0 0x0)
(br 118
closed_99_4
(br 117
closed_99_12
(br 116
closed_99_18
(br 115
closed_99_24
(br 114
closed_99_26
closed_99_36))))))
end Case99
namespace Case100
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 100 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 100 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 100 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 100 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 100 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_100_0 : ClosedState 100 238 (0x400010000000000000000000000000, 0x20000008a02154000000000000000000000) :=
(br 79
(k 5 9 0xcd0e7304394870c125c3346891617a558608b32bc6e8e3)
(k 8 25 0x508cf2cc6e8b718a1e433c7d0bb1ba418418bb2fc16e508d91dc738e305d96e354718e70e73047494e0cd3046c86686f0fe3746a966204718cf0c12ec3c85d97e19a304a71ce3449b0b71aa20c408c51a22ec3c8e71c614233cc117a1aa4d9520dd1c26c87718a38c738e521c234678e117a344354689523a42fc66976314718e724c3a45486c96619a364a10f61b2418930cd29c3b8e30dd2ec628e505096e5f8d125c3343f8871ca2f46c8931aa3446e8831c61423445d97e4e8364b70ee17e3d8a712e24c748e71c6314688cd1ca458608dd1d23143747d0e11e43046e8750a63a4628e522c3749d1262f43845f90e3541ec448dd19e3549109125c33c9b1a238cab05e98213a2cc608a71421e4cd10e354738e30c114219c4987915639c718d526c39ca918a3748f02045d8c13a45499a394738d117e0a71761dc4b87d334728d12843448b02dce9152284cd1a24d86895608a1e4399ba364af))

set_option maxHeartbeats 8000000 in
private theorem closed_100_1 : ClosedState 100 238 (0x400010000000000000000000000000, 0x20000008a02054000000000000000000000) :=
(br 92
(k 4 9 0x4987912226cd51d2374718cf)
closed_100_0)

set_option maxHeartbeats 8000000 in
private theorem closed_100_2 : ClosedState 100 238 (0x400010000000000000000000000000, 0x20000008a00054000000000000000000000) :=
(br 97
(k 5 16 0x2bcd50af2a4258651363844789f0fe2ec7385f1c6668e5)
closed_100_1)

set_option maxHeartbeats 8000000 in
private theorem closed_100_3 : ClosedState 100 238 (0x400010000000000000000000000000, 0x20000000a00054000000000000000000000) :=
(br 111
(k 5 17 0x5087513e26c478cd0aa194418b70be618991763145e8e9)
closed_100_2)

set_option maxHeartbeats 8000000 in
private theorem closed_100_4 : ClosedState 100 238 (0x400010000000000000000000000000, 0x20000000a00050000000000000000000000) :=
(br 86
(k 5 17 0xbf3646f89714e314670df22c3c8b90811161ec708b91061cc4b8791ba4e8708df3047486791e39c718d1)
closed_100_3)

set_option maxHeartbeats 8000000 in
private theorem closed_100_5 : ClosedState 100 238 (0x400010000000000000000000000000, 0x20000000a00040000000000000000000000) :=
(br 88
(k 6 21 0xb73646186f8cd22c3649712a2b47289f1723445488706f9863649d0b712e3447284910e3745c8e728430c8f18a2ac718618d917e26c608ab12a38c688dd1ca5d8e9)
closed_100_4)

set_option maxHeartbeats 8000000 in
private theorem closed_100_6 : ClosedState 100 238 (0x400010000000000000000000000000, 0x20000000a00000000000000000000000000) :=
(br 90
(k 6 18 0xe11d230c6a8ab1c63042ec6f96224430c850c322c37c6193e176334970e917638c608ab1b24d85d8e319e5486797a39c2ac748cd186364af)
closed_100_5)

set_option maxHeartbeats 8000000 in
private theorem closed_100_7 : ClosedState 100 238 (0x400010000000000000000000000000, 0x20000000800000000000000000000000000) :=
(br 105
(k 7 23 0xc5234538cf04d8b33046290e097304a90df27c3c8b50df1424282f4678bb0ea2d4c11be4781587918a4c82ecc12ac4589508d13e1242d8791021cc1f82f4970ce5086091e194538c511626425cb310a2546f95a0d93046f962156618e5)
closed_100_6)

set_option maxHeartbeats 8000000 in
private theorem closed_100_8 : ClosedState 100 238 (0x400010000000000000000000000000, 0x20000000000000000000000000000000000) :=
(br 107
(k 5 21 0x1420ab30c851021e4498890e625c5e8559322bc5c8cd0cd2cc4a8dd19e344708e9)
closed_100_7)

set_option maxHeartbeats 8000000 in
private theorem closed_100_9 : ClosedState 100 238 (0x200010000000000000000000000000, 0x20000410041a82080000000000000000000) :=
(br 89
(k 6 19 0x1d239c6d15e264688db1ae18e35ca50af2446c8cb16a1b63148f0d51f43a43887d13225c548b51962246891a1d232c498670d51f44886c94a36c950c51623646a94614632cbd)
(k 8 27 0x10e578930d71d236c6892e17215e34cbd0de4d85e8d31aa35c7b1b207495e39cbd1ae3646a8fa2d4126638d92c42b44b8c51ae1a2579120c72b43447494a35c32824ca519c24c7310e1ae3e835ce92d435c7b16239c39cd31b2458588c509710a34c2886306a36c2395e1dc24c6f8e918a5e85e8b11ae3e8d916a4086d8df1d2354628d916a3448d0459ce21c5a8d11b624c748d91aa4a835c3b8a511a2246c8d5162578d327471808739c6f916364b11c62f4cb0af1ae3646585797a38c3444d98e2549106995a1ce5285686a1cc2585f0de2447482b4b90ba2447495e1d23d87d10e2246a8d71b208b31c6d96a2742f4951964c83446f88512a2d46c8cb2f47186f8b935c344991022347485e8e91ce364af0d9102588d528c1aa39c7498e2d4628a306295e39c5887b13a34c8b19638c8f06a8cb0fe37c6d8d111a3645a8ea124458e318a35ca9))

set_option maxHeartbeats 8000000 in
private theorem closed_100_10 : ClosedState 100 238 (0x200010000000000000000000000000, 0x20000410041a02080000000000000000000) :=
(br 91
(k 6 20 0x628e313623c568d31d231c5a8df0e318a468748ad204136628ad17231c8b0d91c6518658e325c4c83f8ad18e4a8e70d52cc244568d316635ca9)
closed_100_9)

set_option maxHeartbeats 8000000 in
private theorem closed_100_11 : ClosedState 100 238 (0x200010000000000000000000000000, 0x20000410041802080000000000000000000) :=
(br 93
(k 5 20 0x15e23c4c89d0af24c448b91b62943146d90e1723d8b115232c274951b225c718364c51be5b8c7)
closed_100_10)

set_option maxHeartbeats 8000000 in
private theorem closed_100_12 : ClosedState 100 238 (0x200010000000000000000000000000, 0x20000410041802000000000000000000000) :=
(br 79
(k 6 20 0x1ce35cb906b99631c4788b1c639c4d9621962b46895e244344a31761be4386396e18e2c46f8bb35432c6b8ad1a2548689661ae20c518b31723446d96a097116658a91a639c5788318e2d4bd)
closed_100_11)

set_option maxHeartbeats 8000000 in
private theorem closed_100_13 : ClosedState 100 238 (0x200010000000000000000000000000, 0x20000410041800000000000000000000000) :=
(br 85
(k 7 19 0xbd0c535c18a6b93a1c6368629aa1aa31c890d31b22f4638e91b64d86b8f61f46886295e1c6214388a91a63644a87d1362f4910d11ae4c8578b71a238cb90db1722a44c8b71c631cbb0d715a1cc4c8e91a2354a30d515e2645c8d31b64786a8d716a36c9f0d31a231c4c8db1b22f4b3)
closed_100_12)

set_option maxHeartbeats 8000000 in
private theorem closed_100_14 : ClosedState 100 238 (0x200010000000000000000000000000, 0x20000410041000000000000000000000000) :=
(br 95
(k 6 21 0x950ca2a4658e31761563e85e8cb1c64e8850e635c21c6d9621a24d86893e1be488568db1a2528b306c97a2ac428d728c1ae4e8ad156244298b32dc146688c739c36c8f)
closed_100_13)

set_option maxHeartbeats 8000000 in
private theorem closed_100_15 : ClosedState 100 238 (0x200010000000000000000000000000, 0x20000410040000000000000000000000000) :=
(br 96
(k 6 24 0x388db152114298890fa1ae4586a9261e439c498f61aa39ca31361ae5288d1d219626c6a95e19639cbf0cb1ce28c4088d1362cc6991e1b62f47393238c35c7196e1b6558df)
closed_100_14)

set_option maxHeartbeats 8000000 in
private theorem closed_100_16 : ClosedState 100 238 (0x200010000000000000000000000000, 0x20000410000000000000000000000000000) :=
(br 102
(k 6 20 0x15a36c4d8e91761561ec388b51364886914a264468a31722545f8bd0b31762f4970b917e4f84d8b52c4718e7)
closed_100_15)

set_option maxHeartbeats 8000000 in
private theorem closed_100_17 : ClosedState 100 238 (0x200010000000000000000000000000, 0x20000400000000000000000000000000000) :=
(br 112
(k 5 17 0x2b44e88f11216e4f8710bf2545a8a3166234528b91063146c8d3)
closed_100_16)

set_option maxHeartbeats 8000000 in
private theorem closed_100_18 : ClosedState 100 238 (0x100010000000000000000000000000, 0x20000600000000000000000000000000000) :=
(br 102
(k 7 23 0x3e8e11ba3045c87b1ca33c5985d8e12dc304728cf0fa1e4578e724c2dc970e1264224284810ce21417a449320e43a8351c21764a8930f22e46087b11a16e19cb326c31c598e52ac166678c71c25683087112231c708bb2d433c388ab1c2528e3)
(k 8 32 0x1944a99638cb50ae3144087319e2c4518dd1422e46a9ca16e33c2d86f1ce2d4c70b518e2845c8d71ce1f4678dd264186374639ca1cc738d716a2e41b46b9261f46590a0b31c6314e518e1ce4187294211a31ca70c72dc4485091e35c5c8dd0619ca3e9160cf394638369161e44287d0c31ae378dd14a344971b606f1b63445b87d1865a8a114a33c5c8dd2ec3945c8b50de264408891b63545d8b718a4e8354628b91ba728c71ae344ab0d71aa18a3748f0fa186354830d5164538638c524c31cb70e51dc4089713233c354618d714e2cca10b52741ca5889d132558db17657812e658dd394bd0458730ea25c1c89517233c5386b13a2ac6b8b51b66395a26c7085e8e71ca38c2d4619460c331c6b8dd17a4a8728e31ce488a10c315e4685790224c25cdb0fa33c394718c314219e488e729c394678931b6234518e729430c539761ba30c5a93619e26c6e8b11764e85e86b14a26c53956384c1))

set_option maxHeartbeats 8000000 in
private theorem closed_100_19 : ClosedState 100 238 (0x80010000000000000000000000000, 0x20000700440000000000000000000000000) :=
(br 96
(k 8 24 0x638c30e523c6e8951020a938c8b0d31861f8631c21525e8458dd1960a4728c30f618c5f8e128c2940d87b0e21e4358e517e2f44594e17a28c398791ca374970c70e62a4268e51ba1acb104f1022fc6e8e518e2f47085f9464882fc3e996384728458ad254588c70a7244930a31a65a86e87d0e622c2c84716a2545f8e12dc12a3746199631c4187d17a3848915e08f394708b715e3745e8d317e4c8658728bd29c5a8b115e4f83e86d14e18c29ca307217c5b8950e627c3588b1322246e8e51522fca1)
(k 8 22 0x34c438bf0fa2647195a172658c50e51ba36c428c71023447192e15a53834cad196394689163841ca344b90e61ca38468942172448c305c8c3394990e318e2b4448c30e623c5c8e129434c598b927ca30204a315a5987f19623c4b8e30e52f43844798e17e2646593e30c6281fc5f94632c618c5294a90519720a3344b30d129c3e86598a2244d85498e1662e45f94233c9105c88f17e33c639ca49809222c368d111a294cb394698e318e16434cad1c236cb50638db2b43445f94615a6785690622c4b8698d116a4d8698e529c2b4a913e578659620b331c698699222844c8719461c65c85895e374618a717e384b7))

set_option maxHeartbeats 8000000 in
private theorem closed_100_20 : ClosedState 100 238 (0x80010000000000000000000000000, 0x20000700400000000000000000000000000) :=
(br 102
(k 5 16 0x17a5c8c114e30c2f4a916217a2c48d1221dc304448c3162508dd18e214728e3)
closed_100_19)

set_option maxHeartbeats 8000000 in
private theorem closed_100_21 : ClosedState 100 238 (0x80010000000000000000000000000, 0x20000700000000000000000000000000000) :=
(br 106
(k 4 11 0x1b6244528ad15e2dc658c1152698cd)
closed_100_20)

set_option maxHeartbeats 8000000 in
private theorem closed_100_22 : ClosedState 100 238 (0x40010000000000000000000000000, 0x20000780040500000000000000000000000) :=
(br 89
(k 6 16 0x4487932c608e117623c5f85f90a3743845f885176374950951ba1b45388918232ca306e98232c67956182588658d11ba4b8304e11ba33c9f)
(k 8 24 0x1ec609c232c718d50a31a2374a50891021ec5d8a914a194608e30688bf2148330c488708dd1424386586b0e21dc438910fa224508e31aa1e4679260c332c6c8dd0bf2844089318a17e284628e328c38c6e976344970a11be0bf17cc310e374718cf1aa10a2846f8cf1765293e0cb10261889182284718d51be34417e618e11aa21c6894a18237c9f29c254708a10e6134408cf03e8561e46299637430c70982354304718dd1aa4f8910c51ba304970cf1c64986a8910f21cc4b83510224c2a8bb18a384a72ac274538e118a37c688608d11c64887119e1aa384678d129433c4385f0de2ec538d125c314678c32a433c7093227c32c952d438c2fc9f16a294508629563748b0850fe2941c6158792ac418931c219653865916478488850d52645489f0bf24c4586a956156354a311e3646e95e1822d4628df1aa3443746893a1c64985f8cf12621c719421c65396216230c6886891633c6e86e932384c7))

set_option maxHeartbeats 8000000 in
private theorem closed_100_23 : ClosedState 100 238 (0x40010000000000000000000000000, 0x20000780040400000000000000000000000) :=
(br 92
(k 6 16 0xdf1ba344374c70dd264224718dd2741e49510e2cc2cc559224286a89f16a07c3c8b111e2ac438b324c4b87188f31427c4c8971562d4598c52bc31c458931c22fc4f89113a25ca1)
closed_100_22)

set_option maxHeartbeats 8000000 in
private theorem closed_100_24 : ClosedState 100 238 (0x40010000000000000000000000000, 0x20000780040000000000000000000000000) :=
(br 94
(k 5 12 0xe3176304598cb1c215e4987b16a1522646093e17e374438a31262ec5286313e508284a316638cb9)
closed_100_23)

set_option maxHeartbeats 8000000 in
private theorem closed_100_25 : ClosedState 100 238 (0x40010000000000000000000000000, 0x20000780000000000000000000000000000) :=
(br 102
(k 3 5 0x678c33046a8e3)
closed_100_24)

set_option maxHeartbeats 8000000 in
private theorem closed_100_26 : ClosedState 100 238 (0x10000000000000000000000000, 0x200007e010417c000000000000000000000) :=
(br 91
(k 6 15 0x892ec678709ba0df3846e97e0dd384ab0bf284698d70e11be1cc5187f0c1284698d727c37c4c87311a274618c129c6583d8c317e25c6388913633cd906199a2f4658d71a64a8d5)
(k 8 23 0x3843846c8dd2fc66837c669b63548f0e124c1be548bd26c136708dd2ec0a53046f9c23746b8bd27c30421ca917a24c384a10e135c3749f1aa5185d85f88914a35c678bb3846094e1c2374374708951022fc3749f0e22246a9460a3384a7152294c304e87f1122445185519e2f4df25c30c6e8618dd27429c8d06f9c2498951361be4f86f9421b229c4d8990f224c5e8cf2443644a8a10df1944f8a50ea2f4a306f9c215c4d87712a364618d72a414e708dd2ec4b8d532c19a33c508a718635c519c225c6a9a61ba1c2374bf1221be1a43a91e0df2f45d99624c3c8a90df27c0df2f45d9c21b46094e29417e6c8cb0f21ac3b88312a1cc478910e229c3a8db35c2946b87094e1c44188f1022244f9461be6187098e1c2698cd22c1822145488317a2ec4f88711628c6b8dd384ab))

set_option maxHeartbeats 8000000 in
private theorem closed_100_27 : ClosedState 100 238 (0x10000000000000000000000000, 0x200007e0104178000000000000000000000) :=
(br 86
(k 8 24 0xcf182364e11be13a418a30a31b24a8c705e8d93843c8a519a31c8b0669c225c6b8c129c3345586f0f627c2c8cf17a1e49b06e8bf11636cd917a1fc6b9321be1be708bf0df2f4384a328414e708dd13e19c438bf0cf1b65088306d97e2f43a90a22c19e7092a19e5188f1ae31ca906c8a73846b8c734c37c33c6d97a19c3b86c873106374bf1320ae21c6088f0e620c6995231c5391a17a2241c2678bf1ae6f87911a274638ab1ba5b8708cd17e2344c82f12a2dc528d30ea22c548a730c1a61fc508db17a22c4e88711a30c518bf1ba7099617a498d5)
closed_100_26)

set_option maxHeartbeats 8000000 in
private theorem closed_100_28 : ClosedState 100 238 (0x10000000000000000000000000, 0x200007e0104158000000000000000000000) :=
(br 89
(k 5 20 0x12a26c6d99e2f44889f0da17a478c10e622c448bf1761821d42a88b196468a3186374e1)
closed_100_27)

set_option maxHeartbeats 8000000 in
private theorem closed_100_29 : ClosedState 100 238 (0x10000000000000000000000000, 0x200007e0104150000000000000000000000) :=
(br 87
(k 3 5 0x6e8cb1b6364df)
closed_100_28)

set_option maxHeartbeats 8000000 in
private theorem closed_100_30 : ClosedState 100 238 (0x10000000000000000000000000, 0x200007e0104050000000000000000000000) :=
(br 92
(k 6 15 0x1be7086f8e128c488ab1661c25d8384df32c384c31aa25417622cdf18e254384a315630c6b94a176698678ad19a4b893)
closed_100_29)

set_option maxHeartbeats 8000000 in
private theorem closed_100_31 : ClosedState 100 238 (0x10000000000000000000000000, 0x200007e0104040000000000000000000000) :=
(br 88
(k 6 21 0xa522c4b8b7374668c71b63545d8870d52243646a9362fc4786a8d314a25c2f89b1122dc478cd2443746593e1b65385f8dd2a430c6e8d92b4df)
closed_100_30)

set_option maxHeartbeats 8000000 in
private theorem closed_100_32 : ClosedState 100 238 (0x10000000000000000000000000, 0x200007e0100040000000000000000000000) :=
(br 98
(k 7 24 0x6d8cb37c708bb274384a10d923417a2fcdf23c364274df0ae11c4689517236c9306d9be4d82ecdf1c235c5f84d9161c4438c329467820c6b8b737c9f0709b2538294d90c31722245286d13e26c3c8bb37c678d528c17a364df2bc0659864386b1b236c36cbf0fe28cdf25c5982bc528bd17e35c678dd37ca90a31862044b89f11233c7088f1aa56825c4787f17e36c3c85c9462446a9be5886188313635c6d8d519e698ab)
closed_100_31)

set_option maxHeartbeats 8000000 in
private theorem closed_100_33 : ClosedState 100 238 (0x10000000000000000000000000, 0x200007e0000040000000000000000000000) :=
(br 104
(k 7 23 0x1cc6a8b918633c1ae6f8e127c6383846b90a32c990df19e3546b9123141aa6f8c724c4a8a11560dd17e6f83846731c558a126c1626f87098e1be5c87f17e34c9d05d9be31c408b91a635c618b71562cc6792218a384428cb12a2a4598ab19e354a314a14632c5d85f9c226c528ab19e374bd05d8b918e374df16e0b737ca31561be31cad1662a4588a51864585e8bf1ae354354bb19633c6d95e17e20c128450e635c638d50ea2644f8b114234ca7)
closed_100_32)

set_option maxHeartbeats 8000000 in
private theorem closed_100_34 : ClosedState 100 238 (0x10000000000000000000000000, 0x200007e0000000000000000000000000000) :=
(br 90
(k 6 19 0x30c638ad13629c3189f14619e5b87b19a1aa30c4088f2a45286b97a26432c629621a25d8698c316e2ec498871663646686b8d3166538b918a708db)
closed_100_33)

set_option maxHeartbeats 8000000 in
private theorem closed_100 : ClosedState 100 238 (0x10000000000000000000000000, 0x20000000000000000000000000000000000) :=
(br 118
closed_100_8
(br 117
closed_100_17
(br 116
closed_100_18
(br 115
closed_100_21
(br 114
closed_100_25
(br 113
(k 8 31 0xb10f21ec3587519634c4a8d53646d8cf11e1ae5486b94e0c5364548ab0ea29c6b92e27c364658bf1124686c9260b7364364a913e29c6d89326c3643649708a37434ccb10a36c538bf29419619c4a89310e2a45687b10236c6b9b21966988f13629c8b0b710222c1186b1422fc6b8cf2442dc629a22e42e45586c98a36c368bf13a28442891162374bb18616e16e568d30b72342c87517636c548cf11e6386a8699222e45288b18631c31cad19e36cb50638b70f66c87713e2ec364638d70fa214910c723c4a88d136284498cf0b72d42dcb91a232cbd05b97e2d4358751262946a85f8d3254458588b523c5d8a91b612a32c538b519e4b85b89315a33c9b03647d10e5b8cf24433cbd0cf17e29c5684d0c62145d8d91aa36c5494216a294538a11aa11c658bb30cc1)
closed_100_34))))))
end Case100
namespace Case101
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 101 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 101 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 101 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 101 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 101 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_101_0 : ClosedState 101 238 (0x400020000000000000000000000000, 0x100000104060a8185400000000000000000) :=
(br 93
(k 6 15 0x3a4a51ce2c46b8e30ad16a364678c11d24c88f0d318e33c749261a64e8738ad1ae518698d91d223c4e8fa3946f8d1)
(k 8 22 0x1a637c688c71b2214748e517e0d72ac748931ce2fc408df1b65a8e30c71122fc738bd1be3046d9720b523c678d11b220c6386c8d1224728d717e1b237c6397251836cc11ca35c5c8df1d23645f8fa1463445f8bd0b235c3d8b91b6394990d916a39c6d8c111e2f417a518db2e43d8d32741b234c728ea35c748771a21ce33c689061a22e4639121a6344bf08317e7184e8e91a63947b2940c724cd3182364478558e71fc39c608d92d4338df1b61be3046c8e31a236ca30e716a4e8608631d235c6990e1ce36c689060db0ca39c5f26c37c6c8b513634c7197e13a3d8638d711e26ca52c41b2678e917225c308699021f46d8df05c96a498678db1cc31ca50e72c42c47b0e935c729161b21b2528e50a235c39cb11c61465f87292619e418518932241c63940d264364698991ca31cb50d918e34c9d1a236cad))

set_option maxHeartbeats 8000000 in
private theorem closed_101_1 : ClosedState 101 238 (0x400020000000000000000000000000, 0x100000104060a8185000000000000000000) :=
(br 70
(k 6 15 0x344608688db21c31c7f1b215a418438c72c41f8d70e51ce38c688c11b65586b9461722ac738d71f42d4728db1ce35c990e72ec364e9)
closed_101_0)

set_option maxHeartbeats 8000000 in
private theorem closed_101_2 : ClosedState 101 238 (0x400020000000000000000000000000, 0x100000104020a8185000000000000000000) :=
(br 98
(k 5 18 0x18238ca30d32ac0c222cd31724c8698df182448a515a2f43d8810b51724b8558b5214468e70d72ec678e5)
closed_101_1)

set_option maxHeartbeats 8000000 in
private theorem closed_101_3 : ClosedState 101 238 (0x400020000000000000000000000000, 0x100000104020a8184000000000000000000) :=
(br 72
(k 5 15 0x5598e36c458830ab34c6f86f8c72f4728638db2d42aca51d21a6628628df1d25d8cf)
closed_101_2)

set_option maxHeartbeats 8000000 in
private theorem closed_101_4 : ClosedState 101 238 (0x400020000000000000000000000000, 0x100000004020a8184000000000000000000) :=
(br 112
(k 5 16 0xcf11e5d8790f621c448e917224c5e8d11562fc6b8db)
closed_101_3)

set_option maxHeartbeats 8000000 in
private theorem closed_101_5 : ClosedState 101 238 (0x400020000000000000000000000000, 0x100000004020a8180000000000000000000) :=
(br 74
(k 6 18 0x6f9721ac688e70e63946782496a2ec4586c8cf28c3446c95a1ce2ec4c8b5102224528731362b4428e519e5f8e11c61be35c5a97a1be2ecc5)
closed_101_4)

set_option maxHeartbeats 8000000 in
private theorem closed_101_6 : ClosedState 101 238 (0x400020000000000000000000000000, 0x100000004020a8100000000000000000000) :=
(br 79
(k 6 16 0x670b922c498e90ab34c7082e4d92fc738738e118a5d85c8830d626c4788710a3846b8bf19e528678e117626c33c5c94a37c7398234418a698e11b224c468d11c635c6d95a08f182244628a534cbd)
closed_101_5)

set_option maxHeartbeats 8000000 in
private theorem closed_101_7 : ClosedState 101 238 (0x400020000000000000000000000000, 0x100000004020a8000000000000000000000) :=
(br 80
(k 7 22 0x35c748b519e18a728db0650ea37c6d9821a62ec679221be5c85d92a1a64e8428c51ca2546b89d2ac2ac528d71d238c6286b1ca448628db10a22c5d8d72c42ec3d8b113a3a48d0970cf1fc448931322745a88b0f2204318b110e3944686f1ae36cad05a9a63946d97e1ca688e1)
closed_101_6)

set_option maxHeartbeats 8000000 in
private theorem closed_101_8 : ClosedState 101 238 (0x400020000000000000000000000000, 0x100000004020a0000000000000000000000) :=
(br 87
(k 6 25 0x1be344638608a3112194418450b219c8d0df20437c6890e1be4b8910d11ec458639321be2d4a51d2384728749761d2698608df1ca6286988d1162646b8e91c62e46d8951be4f8d9)
closed_101_7)

set_option maxHeartbeats 8000000 in
private theorem closed_101_9 : ClosedState 101 238 (0x400020000000000000000000000000, 0x10000000402080000000000000000000000) :=
(br 89
(k 7 23 0x97176214738c705234c608e517a1822b8d70708d239c7d0d71ce2e46393217a3146b8e725421c738db1ae568328d71ca39c638c51d2384890e71c235c9f04098a2e46f8e51d22544e8db13235c6c95e1b22b4348b913e2f46f8cf1ae394a50609c23946b8df2343845c9261b62b45289312a234748cf1ae384a1)
closed_101_8)

set_option maxHeartbeats 8000000 in
private theorem closed_101_10 : ClosedState 101 238 (0x400020000000000000000000000000, 0x10000000402000000000000000000000000) :=
(br 91
(k 6 19 0x1b2394738bb0e31a24b84a8e715a448638f21ca4689d0d11ca5f8a10a117e4986c9621d2458b313e35c6d8e1)
closed_101_9)

set_option maxHeartbeats 8000000 in
private theorem closed_101_11 : ClosedState 101 238 (0x400020000000000000000000000000, 0x10000000400000000000000000000000000) :=
(br 97
(k 5 20 0xab1422444e83b13e19c4988316626c578db1ae2d4df1ca384738e9)
closed_101_10)

set_option maxHeartbeats 8000000 in
private theorem closed_101_12 : ClosedState 101 238 (0x400020000000000000000000000000, 0x10000000000000000000000000000000000) :=
(br 106
(k 5 14 0x16a2e4d91a224c31cb105c97e33c8b16604597e2dc599b24f8c518636c718e7)
closed_101_11)

set_option maxHeartbeats 8000000 in
private theorem closed_101_13 : ClosedState 101 238 (0x200020000000000000000000000000, 0x10000400083540300000000000000000000) :=
(br 86
(k 7 20 0x3643849500d2641c65b9221746b8811ba31c7382fc7096e31c739521c63648d0bb25c35c638dd1ce4d87f0e11c641838c3881a214468971521fc418c71363346b93e34c2ec638d317e38c6e87f2c417635c5881a214718dd1a633493)
(k 8 22 0x26c6c8c91c24e8e91be35c6e8d306993e1d46c8748fe1b437c6a8d31d24487b14e374b10598a73546f8b11b23746b91a13a2c43c87115e1dc6a8b311a3a46b9161d229cc7029c492ec1922ccd51ae2bcb71163a4708bf1be3743a4c72542fc4f84b09b1ec3c87110e1146b8df1a6384830dd1a639c39c6e96231c990649ce1ac7486a8c717e4a87d0e917e448698d91d2458e11be18e34c478c91be4f89b1ae5482cca91923645f86c95e18e364b70c92ec9709d14e132364950da1e441829c4a87f2dcb312e1aa1544b8a70521ec3a4bf0ca39c4193e1b227c489361d427c6e962668e305d9aa37c6e8c70c72a43e8811ae1c2174638dd22427cd307f0f6214748dd18e34cb106a96e34c6b8c70d52c46f8e922c2a4588b30fa37ca70a910a4b8748951c21665386f12e1d46b99a38c93))

set_option maxHeartbeats 8000000 in
private theorem closed_101_14 : ClosedState 101 238 (0x200020000000000000000000000000, 0x10000400083440300000000000000000000) :=
(br 92
(k 6 15 0x1923a4668d916235c35c748e31bc31cd312e19234c718df1f43a4669161be3347391e16e34c548e318e498e10d715e384648e719a27499)
closed_101_13)

set_option maxHeartbeats 8000000 in
private theorem closed_101_15 : ClosedState 101 238 (0x200020000000000000000000000000, 0x10000400083040300000000000000000000) :=
(br 94
(k 7 22 0x27c3f95a1ec378b91c63246f86f92a33474834c9f0fe3a46e97e1ba3a4708cd19237c549161c224c588df21c3845d8e919a37c970c917e3a4669361761e46f9021ba2fc990e92743746a89f1523a4a704a8cd1626a8c91ba34cb3)
closed_101_14)

set_option maxHeartbeats 8000000 in
private theorem closed_101_16 : ClosedState 101 238 (0x200020000000000000000000000000, 0x10000400083040200000000000000000000) :=
(br 80
(k 6 19 0x1ae18e34c7f1061ae458719320bd31c6e91a384408748d72cc35cbb0dd2244e8588af35434c6f8d72a43747089d1a65b82444b81a2146b87d15e3844e8bb0fe38cad0bb13a3747099a19a384bf)
closed_101_15)

set_option maxHeartbeats 8000000 in
private theorem closed_101_17 : ClosedState 101 238 (0x200020000000000000000000000000, 0x10000400083040000000000000000000000) :=
(br 81
(k 6 19 0x1ba5e8c91ae1ba5888f0d72845788111a2fc1c65e8d70d72c4418af0ea2fc3b8811c23649f1361ba2fc3746b8e127cad1ce1ae37c738bd2e42f4718e71c2668d5)
closed_101_16)

set_option maxHeartbeats 8000000 in
private theorem closed_101_18 : ClosedState 101 238 (0x200020000000000000000000000000, 0x10000400083000000000000000000000000) :=
(br 90
(k 7 22 0x1b213a4587391a1163649712218e4c8cd0a72cc648a917a17a264548770d625c468b71d23346c8d71924a817cb71ce334598bd1be408588e918e37c6b9061923545b89d0c923c419261d2374648d51ae4284589d19235cad0599aa3a4668bf1ae508498e728c324b9)
closed_101_17)

set_option maxHeartbeats 8000000 in
private theorem closed_101_19 : ClosedState 101 238 (0x200020000000000000000000000000, 0x10000400082000000000000000000000000) :=
(br 96
(k 6 19 0x166334708410ee15c6b8e305f96238c5e94e1a62f4568e324c4d8648dd1c22cc8909b14e1bc4989519a3845e8b303a9a6384a311e4f8374b31ae4686b96a1c65c86b94215a578df)
closed_101_18)

set_option maxHeartbeats 8000000 in
private theorem closed_101_20 : ClosedState 101 238 (0x200020000000000000000000000000, 0x10000400080000000000000000000000000) :=
(br 97
(k 7 21 0xdd2c4448e119a3543b85b8d510e6c85987717e3a4a70d925c384a114619a2cc5a8df244374318d510e1943f83299a15c238df1c23a4508c127c354458730c22243f8970a21dc438a30ba2c4738df16a4983849f2b41666a8df1ce3a4a90df1b25c8e3)
closed_101_19)

set_option maxHeartbeats 8000000 in
private theorem closed_101_21 : ClosedState 101 238 (0x200020000000000000000000000000, 0x10000400000000000000000000000000000) :=
(br 103
(k 8 19 0xbd0df1c623c5d9523646b85f8bb1724d85e8c11c635c6f8e11b25385c8df1023841525f94e1ec5d93a39c2a46b8e710a1365396213a1c25388311e1c421c9b17625c7385d8952e4990e90be29c2a8810ae1ec458e31c23646f95e1361c4128bb12e19c6c88b15e27c3f88f1be39ca31860971a44383911e29c6c89d0952645485497a24c618df1725a87089d1261b44288f15e38c4c887162304618b51461525d9420548d2264bf1ae2e445893099284578e11c626cb7)
closed_101_20)

set_option maxHeartbeats 8000000 in
private theorem closed_101_22 : ClosedState 101 238 (0x40020000000000000000000000000, 0x10000600808624700000000000000000000) :=
(br 76
(k 5 14 0x33cc31ce234668b71b225c2dc6d96a22c578628cd1a23046494e15e448e3)
(k 8 24 0x4e8c50b2304679861bc3a8d111a36c6a8e71920e91c64d8910fe1823148d12e1d24e83b1b635412a158793242fcdf2ac3343a49b0a21ec358db1aa38c38c6a92a39c6882acbf1aa344a92dc32439c7492e1ac408d51a220c6d96a0df1b62d4608e72ac398cf05a9365b8d51a243826c718bf1ce5587b1be13633c7195221c4e86c8e92d46885f8df13a6491e0c92ac33cb50f62746f8c312e3546d8d11c61aa38cb724c1ce2acc517e3243a4971be354718cd06d93a354719521922a4930e91b65a8718c53042046a9a219a304408b50f637c6889d23ca708f12e2d46d8e319e35430cc91a2364af06f8e717e558739521f46a8db03287313a648a91aa1d4478b518239c6d94e18236c548e70ab254931a21be364688e32bc890679523544a87496a1aa38c7f0b523c3a46c94e1aa448df0df17e2d47399219e354719263348b))

set_option maxHeartbeats 8000000 in
private theorem closed_101_23 : ClosedState 101 238 (0x40020000000000000000000000000, 0x10000600808624600000000000000000000) :=
(br 80
(k 6 16 0x688590fe2346a8951be38c6482d49b1924c8890e31b6314a70c93043a46a97e334324608db16e192578951be314ab)
closed_101_22)

set_option maxHeartbeats 8000000 in
private theorem closed_101_24 : ClosedState 101 238 (0x40020000000000000000000000000, 0x10000600808624200000000000000000000) :=
(br 82
(k 7 27 0xcf1be418d10fa17e6a8710e92d430c7b0e91a230c970d51b23445a8df1ce4d8870e91a226c438e70c32a44887b11e1ac1f8d51b237c9d02297e23c6f8e71a244830c608b533c990bf15611c3187903a204288350ea21c3e88f13a37c738619822d439c9b1aa3444c94e0a70ac8b0a71a233caf0d11d2668648cf1d22d4688cd11637ca1)
closed_101_23)

set_option maxHeartbeats 8000000 in
private theorem closed_101_25 : ClosedState 101 238 (0x40020000000000000000000000000, 0x10000600808624000000000000000000000) :=
(br 81
(k 7 18 0x4a8851021a2448e31b619230c358d11c65487d0c319e4586887711217c4a8d90fa38c9918a20c21c4687d1be3443188b1b6508688db1ce4e86188d11e36c739561c61f46f86497e5285588d17e2943a8590ca26c6d8e31b2578d5)
closed_101_24)

set_option maxHeartbeats 8000000 in
private theorem closed_101_26 : ClosedState 101 238 (0x40020000000000000000000000000, 0x10000600808620000000000000000000000) :=
(br 86
(k 6 17 0x38c38cab12a1b23089d0e324c6887719e39c61838c0d26417c7191219a364618e322c2d44c8cd28430c739461ce38ca5)
closed_101_25)

set_option maxHeartbeats 8000000 in
private theorem closed_101_27 : ClosedState 101 238 (0x40020000000000000000000000000, 0x10000600808600000000000000000000000) :=
(br 89
(k 8 25 0xcd19e39c5a8651a219a478710ea324344618711b2324678e61923645b8a703e3e833cb510a3448718219a304688c911e4b8df0748b71926889119a2ac608df23437c608db1864486c8d11822343887b112568648e70ae29c478970fa16c6d8c11b219236c7496a192448ad26430c5387511a2242084d1be2b4669160cf22c318ab1d21f43f88d13a1d45b8cd112304950cf1a220c6c8cd1be36c3a95e0cf1062ac468920cf0ac8b19a19e4a8ad0ea1f46f94a19233ca3)
closed_101_26)

set_option maxHeartbeats 8000000 in
private theorem closed_101_28 : ClosedState 101 238 (0x40020000000000000000000000000, 0x10000600808400000000000000000000000) :=
(br 93
(k 7 23 0x648d10fa14c294690b216a3c86892e2047186891a1bc4183a4c9224294c10d128c2d4418890ae1c4318811be2347194216a5685787d31426c5a8830c61a4468ad18a38c9908f1422fc4488315a3046f8cf24c3a4718d51a25b8e7)
closed_101_27)

set_option maxHeartbeats 8000000 in
private theorem closed_101_29 : ClosedState 101 238 (0x40020000000000000000000000000, 0x10000600808000000000000000000000000) :=
(br 94
(k 6 17 0x618e91c60de438c519219236c7d0b7244354718bf0e330c5a9361864b84e8910de25c3588911e2d4649321aa5d8c10c11c62fc3a8c90c62743e8d528c38c6f887294598ad)
closed_101_28)

set_option maxHeartbeats 8000000 in
private theorem closed_101_30 : ClosedState 101 238 (0x40020000000000000000000000000, 0x10000600800000000000000000000000000) :=
(br 99
(k 6 12 0xdb1ce34439cad07199a4c8688d51765085f8e73042f46a8db28c3a4950a117e39c688d5176528748c518239c5b8a12ac39cb3)
closed_101_29)

set_option maxHeartbeats 8000000 in
private theorem closed_101_31 : ClosedState 101 238 (0x40020000000000000000000000000, 0x10000600000000000000000000000000000) :=
(br 107
(k 6 22 0x4c88113629c4286f0cf294578cd15a14a2bc56946182294568610f64383987b16a1243e88514a2046c8a315e448c71763541826d87b15a31c518d52842845d9262ac284558d52542bc5a8bb156478df)
closed_101_30)

set_option maxHeartbeats 8000000 in
private theorem closed_101_32 : ClosedState 101 238 (0x20020000000000000000000000000, 0x10000640000000000000000000000000000) :=
(br 99
(k 7 19 0x1be5c8d31ce30434ca90e728c6d84c84f8db2e41084b06e14c388a91ce3145b95a17e37c6c8d309127c27c5f8911b2468b71522f4a51a20bd304338df08634c268730d3314688ad10628c548bb1d2508528ad29c34c5f8d91d236caf)
(k 8 30 0xd106f8c31466e8931b62dcb10dd1aa458cf0df1b22dc9506e96e3245f85f95615e2fca71361ec4988b18637ca51ce0b1186134528bf39c6789b1b23446d8df3041be5f8d113e1b2578ab1b639c6a8b72343041a66e8e72fc3d8b111630c679321ba324608bf0fe20c6d8cf1aa508558c111e2243f89b14230c678db1be5484687f13639c5488b1062443784d1b618222c3889f1aa2a4d92b42941f86711618c498bf0fa1444a88d0ea26c688b70c327c6a85f95e1aa508698df2a4568db1925c8358d502e1bc3d899136174508b902e4711922f82b0f62849711e13456817cab142438b112a2046e8b70dd24c468c118633c7398a1ce34c39c5c93e2542e4af1622fc2e45f95a2842fc7394623c6f8dd2ec1422a4518d119e294df1362b4648bb13e3746a8b718a5e8e9))

set_option maxHeartbeats 8000000 in
private theorem closed_101_33 : ClosedState 101 238 (0x8020000000000000000000000000, 0x10000660002800000000000000000000000) :=
(br 94
(k 7 24 0x6b8c90ae384a11a2274438b919e0d71ec6892e20c638708d11722746486b92e4486892a1c2334ab0c91723f83147b04e2043f8cd12a21c558cf2442ccb50d11562e44e8bb0ea33c59946192344558e119a538708b31ae468628891ae5483345c9a22ccb1)
(k 8 28 0x314314598cf364738d30c71664487f11a28418e528ab254708d106d1b233cc9025c6293a1e4288850ae1dc519922cc384a511a2246886792220c4a8e71563346b9520509b6314c91c22cc6b8a50752042846d8a51c2518830c522c344678791ae4f8628c91a2448628d313e35c9b0d11c22cc418d72a42a4ab11a2546c95e05926c3e8c51b634c34cb30b32243248f0c91b6344a3023c673446d8851ce558c70d31a2314639421a62ac638e721c1cc33891102294428e716631c8d0ab1b639c598d318e4e84d8d318a3744588d156364af0629922ac738cd2a4314952c414e2246487d11e2a43587710a24c4188d344738a118a2cc6b8db2d412a28ce11ce34c638cd18a2c422c468e119e648698cf166204468c71b2528b51420be19c488cd13e2c4ab2e413627c598c710639c8518a0fc678d714a0b9384810d1234214528e119e4887392a19231c528d7284344a70e719e2c4b5146374bb))

set_option maxHeartbeats 8000000 in
private theorem closed_101_34 : ClosedState 101 238 (0x8020000000000000000000000000, 0x10000660002000000000000000000000000) :=
(br 95
(k 7 18 0x1522d4b91ce36c3a8d90e631c39c9b14e17a324348e71b64e86482d10626c1f84d17a28c698cd0fa344970b91162ec3189d16a20c5e8731464484189b0f62c45d8e715e4a8688c71b615c6989b11e334739261ce2ec5894a09d14e688b915e384488db14a39cab)
closed_101_33)

set_option maxHeartbeats 8000000 in
private theorem closed_101_35 : ClosedState 101 238 (0x8020000000000000000000000000, 0x10000660000000000000000000000000000) :=
(br 97
(k 7 23 0x418bd10a10c5f8e70aa374458204a924c438731ae33c2d4468cf28c28c548cf26c2e4518a925c3242189b1022c44b8e70971ce5f85f9460ec6784590624c19c738c52a42fc732741143c843076144738cf1061ac6686795224c9505f19a39c678a31ae5586e8d71562cc4a8cf1b64f84d85c9521bc1022f88e2c4668db0bd2d4598ab0c51724f9421b2324af)
closed_101_34)

set_option maxHeartbeats 8000000 in
private theorem closed_101_36 : ClosedState 101 238 (0x220000000000000000000000000, 0x10000668000800200000000000000000000) :=
(br 80
(k 5 18 0x5787f10a2c43849f0e131c384b710e17a488b30e919a5385a8ad17a5485e8a50ba4b8b91922ac608c5)
(k 8 25 0x6485d87d0dd2bc558b90b32b43685698e3349905b9c23a4668e70b71ce5d8b918231ca50d93541d239c6691e1fc648af15a1b43a4569321d26387d29c1aa5c87395a1d2578a71921ce608a50e11b46892e0e72244c8e916a1f4428c91a22943a48f1822ac668738d515e31c4c8cd0a61b46094e35ca90529d262853847952264408a51660e71b24295a2e423c6b8ad31c3f8dd19a458738b315e1b42cca90c917c3a4738b315e5a86c9561ce174458b91b2568c50e73046e92214a3545685691615a344a71ba35c39c6e98e314930408d73a4738c714a324608dd26c18a374991c218a374374b715e528294e91ce1947094e2041ae739821ce648324e12b439c648bb18a364b30d114e2cc628dd33435c568dd1925593e0d71262dc3e8810fe2e4529d258815a304891021443d8850ba324498d10b712e478499162a4398cd384bd))

set_option maxHeartbeats 8000000 in
private theorem closed_101_37 : ClosedState 101 238 (0x220000000000000000000000000, 0x10000668000800000000000000000000000) :=
(br 81
(k 5 20 0x738e11a22144b87d0e72b4488b90dd2946489b0669ce5a8a10689ce558af1622f4628d5)
closed_101_36)

set_option maxHeartbeats 8000000 in
private theorem closed_101_38 : ClosedState 101 238 (0x220000000000000000000000000, 0x10000668000000000000000000000000000) :=
(br 95
(k 5 17 0x334930fe2ec5384f8d1152384398570be0e43f8a70ee31ce916a3546c8dd)
closed_101_37)

set_option maxHeartbeats 8000000 in
private theorem closed_101_39 : ClosedState 101 238 (0x20000000000000000000000000, 0x10000668209208000000000000000000000) :=
(br 81
(k 5 17 0xe71322e45a89b14a25c6b8a933412e709420d9384738d116a5386c9660b91667098a3545e8b1)
(k 8 27 0x1d233c6b86d8cf2642cc7492a3743146b8c91b626430c598db2743f8791123745a94e1d23846a91a1d23846783c94e1bc468a912a3749f05b89f10a2543e88710625c5484b16623c4e8b53a47094a0528dd314e91c22d4ab0e91ae1ae3a4971122444f87095613e5297205c89d2d46e9d24d8ad05b8b513a23ce92c4689b21562cc6e81e46296e374910e915636c7093a35c106344e91ae5285b8b50ea1cc6c8d51ce4a86b8b71ba30c709321861bc598db1ae294930e91ce2c45289d1521d25987b23c12a708689ce1f45a8a51ae2cca70549c239c3e8a51d22cc5a8d11ae4b8374378478dd13a5b87b0fa39c4c9d2254568d518636c9f02d462966264739d235c6d9720e12dc618a71622444c89f16635cbd0b71862344785d0ae25c498c516a19c30cb114e1563a8bd15235c528db26ccd0748a71322c46b99a5081a2254418b919c20c5c8911424e84f8a926c5a99a364bf))

set_option maxHeartbeats 8000000 in
private theorem closed_101_40 : ClosedState 101 238 (0x20000000000000000000000000, 0x10000668209200000000000000000000000) :=
(br 87
(k 5 18 0x30c5f9c23a44a8dd0e9314528b313e0c5384a314e2c45c8d51ae668d9)
closed_101_39)

set_option maxHeartbeats 8000000 in
private theorem closed_101_41 : ClosedState 101 238 (0x20000000000000000000000000, 0x10000668209000000000000000000000000) :=
(br 93
(k 7 20 0x26c598d11723246a8cf3641d239c418b71a23549d334364648d11aa51839ce11d22f43847394a20439c971462d4468d11aa538668d91ce5f8b102dc4a9d23145c8b11a2354cd1b2578668d917228c4e8d117a568dd0e711e2e4568bd1ba6b814a2d4cd3a4a1)
closed_101_40)

set_option maxHeartbeats 8000000 in
private theorem closed_101_42 : ClosedState 101 238 (0x20000000000000000000000000, 0x10000668208000000000000000000000000) :=
(br 96
(k 7 25 0x738739621ba578738e1166364910e723c6686e8e731430c438c91b24e8738d91223349f0619ce5386b8c50a71867392e0922346687711e1f44e8619ce52830ce71ae5486e8b30e113e618a710e15a30cc924c314708dd166364ab0628af384668ab166364b90334e12ec538871062bc448a513a374588d92fc35c528c50ca30c4f8ad33c1463344185112a29432885172739a20d139cb517a26c508db)
closed_101_41)

set_option maxHeartbeats 8000000 in
private theorem closed_101_43 : ClosedState 101 238 (0x20000000000000000000000000, 0x10000668200000000000000000000000000) :=
(br 99
(k 8 29 0x3445f86e9221ba4e8db07b0e72c4348ad18a344598b52a436c511ae29c19a2fce71b229c2c4d715a3746091a0d93a49906296221c3686b15e2d46b8a71a21ec4c91e0ce2742883389d2345f8dd1820bf39cd114e1d26b9260bf3a4738d11261ba468a915e35c5693e1d239c3a48f0e62fc448d11b24b8344e728c13a254488a912625c2749f3a4b909d18a364688d71ba5d89b04c8bf14e2c4e92840c113a688b51222c45d8c539ca50d913225c3d8ab1a22cc36c9d18a2542886b11a2943649f1361a2498a11ba2ecb70e91ce2fc378ad0e72cc5d8a109923c5187495e254528b70151822d45d9622e4669162f46a8e1)
closed_101_42)

set_option maxHeartbeats 8000000 in
private theorem closed_101_44 : ClosedState 101 238 (0x20000000000000000000000000, 0x10000668000000000000000000000000000) :=
(br 105
closed_101_38
closed_101_43)

set_option maxHeartbeats 8000000 in
private theorem closed_101 : ClosedState 101 238 (0x20000000000000000000000000, 0x10000000000000000000000000000000000) :=
(br 118
closed_101_12
(br 117
closed_101_21
(br 114
closed_101_31
(br 113
closed_101_32
(br 111
closed_101_35
closed_101_44)))))
end Case101
namespace Case102
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 102 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 102 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 102 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 102 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 102 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_102_0 : ClosedState 102 238 (0x400040000000000000000000000000, 0x8000020005200000000000000000000000) :=
(br 89
(k 7 20 0x1ca648d90c917e26ca91be2e46d8d70db25c26c5c91a0ce14c478631461b24f88712a10c458851b6408364c918e30c6b9221723a46c8db2743a46c94a16e37c618db2f437cd304512625c6b8db1be30c398a510634c5e94219224c4a8b71222344f88914631c5e8c31ca34ca7)
(k 8 26 0x6b8e517a4986b9361fc418a11c239c2dc748a10ea2e46a8e11b2578394b71be364738e91aa428638d71a22145e8830b926c3e8e71c22bc6a94e1c2364738d72d43643f8851ca37c508c90c929c31cb51c24a85a8a91c23243a4a110a1aa364990e1254354b713a15e418508b91d2384932fc1922247095e24c738bd1be2c41526a8df2845a8639221be4d83d89d1aa28431c890e226c2d47523cc304c8871222a43e86f186234d11be2c44787517a20c748e116a35c4b8d528c2245089519230c3d8871d2394588bf34c2dc6f88112e3446a8b936c0b937cc912225c748d51b236c39cb71a23946185c8e71863446a94e1aa3a46897e4f86f8d51b22d43449f12615e508e917e1ca36cc30e91be2bc588c334ca5))

set_option maxHeartbeats 8000000 in
private theorem closed_102_1 : ClosedState 102 238 (0x400040000000000000000000000000, 0x8000020005000000000000000000000000) :=
(br 93
(k 6 20 0xc71ce30c6d8d71a21cc4891619230c3d8c712639c6b8831b61449d05f1ce1b4990a11a2364af0e11925f831ce91b64086c89911a2fc578e725423c4b8d127c6987487b0ee1c44f8c717e254618db1c2528b3)
closed_102_0)

set_option maxHeartbeats 8000000 in
private theorem closed_102_2 : ClosedState 102 238 (0x400040000000000000000000000000, 0x8000020004000000000000000000000000) :=
(br 96
(k 7 29 0xbb0de2dc2a83b1222a45189f1a64d89d08e1d4528d11ce264588871b61ce28c3c89b0bd15e7088123c728699663543446a8c90c91aa578790e723c4c85d8db294729421a60f24f87713221c728b31aa538688e714e5c8df)
closed_102_1)

set_option maxHeartbeats 8000000 in
private theorem closed_102_3 : ClosedState 102 238 (0x400040000000000000000000000000, 0x8000020000000000000000000000000000) :=
(br 98
(k 6 18 0x1c2204608d70519c2344af1ce2ec37c5d93e13e6981624989f176304d31c23446d8d715e528b70971762dc5788910a1a44f89914a39c7491e172224528d325423c5c94e0af34c5c8e91b6598e5)
closed_102_2)

set_option maxHeartbeats 8000000 in
private theorem closed_102_4 : ClosedState 102 238 (0x200040000000000000000000000000, 0x8000420104500800000000000000000000) :=
(br 89
(k 6 21 0x5f8d50d530c4b8b109d18620c3687910225c5891617e5282dcd51ae4485b92228c374950871b63046b8fa3245d820c9d1922ec3e8971162c4488d72343644996a1d22d46d8b10fa27c9b0bf1ae36cab)
(k 8 32 0xcb2742ac748d70ad1aa35c99176384d91ce33c5a8659860bf1aa1bc178c910215c358e119e35c418790da6c8e722c33c7d0bb1ae39c6a8cb28422ca30e119630c930cf16e2d45f92a374384c11b60d72d46d8c915a1fc5d92e19e364618ad146254648d51ba2fc2dc7b1760e2384618dd274a50324b71862ecd90db146428d70d91f435c930d71462ec748851ba508618a11d23846787d1ae3c8e70d91b65a85d92e354890b712e35c558b50bb1f42ec950f21ae448e90dd304648e723414a36cb71ae2d43e8ab1ce33c3a4c126c1ba11c4386512a4e8a11061961d4408e92b4558618fa39c608971462d4678931b616a4d86d9924f822ce70d6284518c117636c428a510e384678d71aa1ce3744f8d52d435c5a8d52246486b8d9176224528a30921b45a8c91b63849b0d723433c738d726422c618db25cb1))

set_option maxHeartbeats 8000000 in
private theorem closed_102_5 : ClosedState 102 238 (0x200040000000000000000000000000, 0x8000420104100800000000000000000000) :=
(br 94
(k 6 21 0x8b3a4cf1563546c8b31962fc3c8658bf19e488e10b317e438970bb13a09c468c112e354659321aa384a10cb1d217e4a88d1021dc738bb12e3247f0871ce33cb106593e1dc438791562cc648e124c528db)
closed_102_4)

set_option maxHeartbeats 8000000 in
private theorem closed_102_6 : ClosedState 102 238 (0x200040000000000000000000000000, 0x8000420104100000000000000000000000) :=
(br 83
(k 7 18 0x2646c879106374608c30c12cc678678c10e230c6e94a0dd304930d51c235c6c8cf186588558e10e620c4c8d91ce33cbd0459aa3846b8cf1ba4b85b8a5106234608d726c32c4a8b31ba2dc4289117630c708d528c2f429893166244418cf1b25a82dc6099e384658dd04499e528bb0cb1ba4f87095630cbf)
closed_102_5)

set_option maxHeartbeats 8000000 in
private theorem closed_102_7 : ClosedState 102 238 (0x200040000000000000000000000000, 0x8000420104000000000000000000000000) :=
(br 92
(k 6 21 0x738cf17a19e2f48b11e1bc3e88d0bd2ac5d8c10b71924a85b9460cf39c5b9321ce5382c4cf15a448588bb14e2dc4492e19e5a8739420fa6b8dd)
closed_102_6)

set_option maxHeartbeats 8000000 in
private theorem closed_102_8 : ClosedState 102 238 (0x200040000000000000000000000000, 0x8000420100000000000000000000000000) :=
(br 98
(k 7 23 0x1b25b8b51c229c608b91161d44d8469ae2ac738cf06b926214a30449b224c2587504221c608570ca26c708c31761c4678a329411228c529ae3846195a1c23745c8c31665883b8cf16223c738dd25c14a2c4d719e3844b86b10e374a108d1b237495)
closed_102_7)

set_option maxHeartbeats 8000000 in
private theorem closed_102_9 : ClosedState 102 238 (0x200040000000000000000000000000, 0x8000420000000000000000000000000000) :=
(br 104
(k 6 24 0x5e9d22ac4a86318628c4486b17617c418dd1b22d4bf0fa23420c6d8dd27c568b91ce31417a608a310a1bc628b30d62245a8a5186374a7)
closed_102_8)

set_option maxHeartbeats 8000000 in
private theorem closed_102_10 : ClosedState 102 238 (0x100040000000000000000000000000, 0x8000620091420600000000000000000000) :=
(br 80
(k 5 16 0x31c6a8e70fe18e5f8658bf244448851c23445686896a1a62d4378af0ee23c3f8cb27c6c85789f1ce5d8dd)
(k 8 28 0x1ce34cab0d322c72996374708658c51fc4383b8651a2354738d31c2418638e11ce34c8f06e8d132cbf0e518e1ca488d90dd1b2418690a91ec5f9261ce34c5f8931ba3943d8d11c25681c4c70fe17c6a8e70d218c354810a21aa4a86e8e12643846e8f60a932c7d15a18e418d30610c64982b42b22c6c95e17e32c688e116e24c0fe6a8cb25415622c738bf3546c89d2bc6e9760bf2ec6c8831ba34c728d11964286589516e2a4708af10a3746892e0c52fc4b8511ce1a639c4b95e1ca5b8bb1b21ce569361aa15e5f8850e118a3548d0d91524d9120628e732c6a9722fc438dd1ca1763b8728d91764985b9061ec3f86293618e2446a87f1ce2ecab0c51b2354af1a617e3543f87b136568729a24f8478e11ba2b4438d50de1964c84c8af0a62b46e8e11ec4d8639061aa1fc97087136384698ea1c23549109b2242bc6989b16e19c2a8530d21d43f8d510a3846c91a18a26c6c93e344b5))

set_option maxHeartbeats 8000000 in
private theorem closed_102_11 : ClosedState 102 238 (0x100040000000000000000000000000, 0x8000620091400600000000000000000000) :=
(br 89
(k 6 20 0x9f12632cb518a1444b89d122394408bf1a21a2558950e51722bc5a8d50b52548d0689ca31c4a86f2dc3649b0d522424c4088913a2445f8dd136344a1)
closed_102_10)

set_option maxHeartbeats 8000000 in
private theorem closed_102_12 : ClosedState 102 238 (0x100040000000000000000000000000, 0x8000620011400600000000000000000000) :=
(br 103
(k 6 18 0xe50fa31c458b304395a1940787b0fa18c458771662fc7293617e4b86989b22426c5d8b912e31c5992a2dc2fc6e89716e31ca9)
closed_102_11)

set_option maxHeartbeats 8000000 in
private theorem closed_102_13 : ClosedState 102 238 (0x100040000000000000000000000000, 0x8000620011400400000000000000000000) :=
(br 81
(k 5 13 0x39c5c8639262d45789f1663746782fc679a631ca90e12ac4b8d5)
closed_102_12)

set_option maxHeartbeats 8000000 in
private theorem closed_102_14 : ClosedState 102 238 (0x100040000000000000000000000000, 0x8000620011400000000000000000000000) :=
(br 82
(k 7 24 0xd115617c3f86c8dd2741148f1c234c3946e8d21ec18a658b71a64686992a1b2448d50e52cc32c851461b23845f8dd2ec17e4299e1a63746c92616e2ec6a88d18a3649f0bb166384688c52b432c4988712a1ac418d51663646e87111e384a108309228c338971c22a4698931a2374b5)
closed_102_13)

set_option maxHeartbeats 8000000 in
private theorem closed_102_15 : ClosedState 102 238 (0x100040000000000000000000000000, 0x8000620011000000000000000000000000) :=
(br 94
(k 6 17 0x32c708d51063445a88f0e515e468679522ac6c8729721a22d4658b91c2364950e51c24986a8cf284354a30d11b22ac548bf1ca384a5)
closed_102_14)

set_option maxHeartbeats 8000000 in
private theorem closed_102_16 : ClosedState 102 238 (0x100040000000000000000000000000, 0x8000620010000000000000000000000000) :=
(br 96
(k 6 17 0x850bf1c2498a30e12bc458dd1661ca558708af1a64682fc932842fc598cf2446886883912e2ec5c8cf1161bc5793e18a3445082d102384a508d1062ac4f8e51a25e8e7)
closed_102_15)

set_option maxHeartbeats 8000000 in
private theorem closed_102_17 : ClosedState 102 238 (0x100040000000000000000000000000, 0x8000620000000000000000000000000000) :=
(br 100
(k 6 21 0x12a2e42986d31c728750f63045d8e11ba16e598cf1aa19e24c3d8e7176384990c10c215e264498710ea5e86710a234598e726c2dc7089b2ac384ad0bb0da1f4428e717a0ea24c970bb28c3885d92a166488e12d433ca5)
closed_102_16)

set_option maxHeartbeats 8000000 in
private theorem closed_102_18 : ClosedState 102 238 (0x80040000000000000000000000000, 0x8000720018040000000000000000000000) :=
(br 98
(k 6 16 0xb10b130c508af1ae22424cc10de162388cf0b11fc68830ce519e3446b8992ac32c6f87f19e4f8bb0728b932c8d)
(k 8 30 0xd116216e538d504694e698d717a16229c238791be3546b8bd1a61a65491616e35c588c12b434ca110e1ca21c608d713237c7b05c99621c508dd1aa35c5e91e1a632c4785e9321ac43889142234338609ca618698731be1ac5c88913a2b46b8d51ba518688d30d6254568850d329c344d708f11a729561862f45387312a1b43d8851ae2e4cf04786d1ba548670fa29c3986592e22c3586596e1744681523a9a65c8811620e534c8910e1ca488728b12ac374a319e37c6b9260a32f4538659ca35c6f9360b732c478608dd1725386f9621f45e8e50d326c37ca11aa33c20c4089912a1ac6a8b11be394679561a61ac3b83d0e637c678d51ba5193e1863046b861916182408d50c11ca558304d11a63549f1ba19e5186191a5786b8d31322c46785b9361ae29c7d0d52bc468cb1262e432c398610d22444489313633c2646988d2e4950d50d52e4558a30b21a45893e17223458942374bb))

set_option maxHeartbeats 8000000 in
private theorem closed_102_19 : ClosedState 102 238 (0x80040000000000000000000000000, 0x8000720010040000000000000000000000) :=
(br 99
(k 5 13 0x14233c6f8bb18a24c284689221ec568af11e17a548dd)
closed_102_18)

set_option maxHeartbeats 8000000 in
private theorem closed_102_20 : ClosedState 102 238 (0x80040000000000000000000000000, 0x8000720010000000000000000000000000) :=
(br 90
(k 6 19 0x1a22ec678a1136374478679622b4638970cb1ae31c699521122ec6385323437c4793e1a26285589b11e19c4f8b118e33c930bd19e2eca30cb2e43445c89913e1944087b1ba31caf)
closed_102_19)

set_option maxHeartbeats 8000000 in
private theorem closed_102_21 : ClosedState 102 238 (0x80040000000000000000000000000, 0x8000720000000000000000000000000000) :=
(br 100
(k 7 22 0x5c94630c608a909519e1ac5087717227c2888d0e62dc5e94e3743c8458a92c419e29cad12e2e45b8b516227c5086726c31c609222147281ca1d4a73045b8c710219c4d8b512e1ec518cf07d2b433cb90811822444d932498d5)
closed_102_20)

set_option maxHeartbeats 8000000 in
private theorem closed_102_22 : ClosedState 102 238 (0x40040000000000000000000000000, 0x80007a0010500000000000000000000000) :=
(br 79
(k 5 10 0x36cc11a230c5b8930d529c3446194a186578528dd19e2fcb3)
(k 8 21 0x8b1c215a3446e8e12dc3846887b1162147f0b715631c578391c2468318e116e4a8588d11c24e8588d11c22dc2f87f18e4d85b98a16e1ac3a87d12a3146e89d0a6354678e126432c6d8c50d518a5586d9421964d87719e3046b9521962bc3a87f18a18a558578d125c678678db294c30c30d732c3b8d506b8d532c971622842c46a95e384384b71161aa38460952374a70709422a44a85695e448628c11521524e8a50e1196508c71121c2578dd1ae5f8658a50792ac384870e12b42645b8e117e608628d71aa304a91121c2538dd23c32c618b70be33c5f88f14e14e428ad0709822b48915e21c6b8b118e1626e9261ba1ae498ab0b11fc1345595233c2dc6b86199645832cc31ba2dc5385d1b635c9d0cb16236c678dd29430c638791222c4558d7182468bf0d714e234588d114a4486d8cb23c2ac6e8bf18218c468c72541fc448c311a22c5f8d125c304688c318e2543a8a511e4d8678db2bcb3))

set_option maxHeartbeats 8000000 in
private theorem closed_102_23 : ClosedState 102 238 (0x40040000000000000000000000000, 0x80007a0010400000000000000000000000) :=
(br 92
(k 5 10 0xdb1ae2fc26c7918a374354638bf1b635c5995e1ae498990bf12626ca1)
closed_102_22)

set_option maxHeartbeats 8000000 in
private theorem closed_102_24 : ClosedState 102 238 (0x40040000000000000000000000000, 0x80007a0010000000000000000000000000) :=
(br 94
(k 6 15 0x16e32c5f86d1622e436cb314e1aa4486586f08622c2a49b08e244578c730c3546b8b11724b86b8b9264274448d514e31c708bf1725082fcc31b65289f)
closed_102_23)

set_option maxHeartbeats 8000000 in
private theorem closed_102_25 : ClosedState 102 238 (0x40040000000000000000000000000, 0x80007a0000000000000000000000000000) :=
(br 100
(k 4 8 0xa913237467982354458b9)
closed_102_24)

set_option maxHeartbeats 8000000 in
private theorem closed_102_26 : ClosedState 102 238 (0x40000000000000000000000000, 0x80007e4105100080000000000000000000) :=
(br 112
(k 8 25 0x5f8cf0cb17e2f46d8c316a17c6992a0512b43c87b16a1aa5e85f95218633c830ea5385f8710d220c5b8d3196354618b526416e6a8db19e488658bd1b236c6192617e17e548830c317e34c5a94e2f4a102f4df2845b86a87b29c364ad17e4786f8db099152458c30fe1e4970bf06a20c6188f1b22f45b9360df3646d8b716a1d40db19cdf24c3f8cf15234ca50df142264364ad10225c5f86f891092294398d92a48907910e26c528c90ea244378c316a2646d91a0db1966c8d327429c4b8d513a5181b66795a32c5f834c5f95a2945e9522342b45a8c317e5083c8bf26c518d92bc30c4d88d1b6194354698c315e508cf09b2742a46d94a186569620d92b4648b50bd29433c510be2ac4e86192e24c15e6790232c4686797e28cbb)
(k 7 19 0x294618cf0fa2343546b99236c6586490221c2f42c8a314e21c6a8cf1b648835cc91aa4b86c8db2541b25f8c919e35c990d71b630c36cb316a1866594214234c598bf18635cad0c319229c558b50db244284a51362dc36c970c92b44c8872c42f4638d516636c5b8cf0bf1ae2d4ad12a15a5891219233c598db1aa35ca9))

set_option maxHeartbeats 8000000 in
private theorem closed_102_27 : ClosedState 102 238 (0x40000000000000000000000000, 0x80007e0105100080000000000000000000) :=
(br 110
(k 7 20 0x7088f1261be384a30d91ae2dc698c32943849d0df1c234c5792a2cc37c3646794a50833ce11be35ca90618b510e2dcdf1c235cb10649be3845192e0c737c708d30648b137cb706c9be6191a03e9622b45a8891262a4679be3849106f9623845a8a311214c568971662744681666f8e132c44897294384870fe23c32cb7186538bf)
closed_102_26)

set_option maxHeartbeats 8000000 in
private theorem closed_102_28 : ClosedState 102 238 (0x40000000000000000000000000, 0x80007e0105100000000000000000000000) :=
(br 79
(k 5 13 0x36c374ad0d31b63645b94a1ba36cb30c31664b8598d91ba588a30598c3374cb0b515a32cab0dd2a4df)
closed_102_27)

set_option maxHeartbeats 8000000 in
private theorem closed_102_29 : ClosedState 102 238 (0x40000000000000000000000000, 0x80007e0105000000000000000000000000) :=
(br 92
(k 7 26 0xbd142558d91a61e4d518e1ac378871ba2dc2f46589718e5f85f8dd1964188908733c648328c70da2243e8d528c374648ab19e4c82acd51ba21c638b714632c6493e18e33cb50a318e16c1b8b711a34c5a8a10f61ac478cb254324ad0cb2a4df)
closed_102_28)

set_option maxHeartbeats 8000000 in
private theorem closed_102_30 : ClosedState 102 238 (0x40000000000000000000000000, 0x80007e0104000000000000000000000000) :=
(br 96
(k 6 18 0x5495a28c498d311a2f45b8dd19619e204498b71ba2f46592e17e33c5b92230c32c6e8bd254162254cf15e32ca51aa708df)
closed_102_29)

set_option maxHeartbeats 8000000 in
private theorem closed_102_31 : ClosedState 102 238 (0x40000000000000000000000000, 0x80007e0100000000000000000000000000) :=
(br 98
(k 8 29 0x1c23640db37cb324c6b89d1a60df1c2498b71662fc6988b15a30ca50e11962cc6b8d326c37c5f8d318232c30c750c62745d8b3254364618619220ec4d8d713a14c6986f98232c3187d15a1c2638bb26418636c3b8ad3846f8618dd1be4c8a50f231c384619964b8708b516633c6b8d31125181964e8dd19e7094e1be54824c518cb19e30c6c9c25786f8384931a6528950e130c6c8a717e2eca106e8b512a21c4c8bf18e35c448a937c8f0df2e414a2d44c8ad1462dc5c83310e2a4679be4f85a8cf14626c498a715231c4b89f15e1c231c658810c6374a10df2645c85c9a61962d48f1ae588284588a510e28c3f8950da1e45a8c31b236c6e9c2468ab)
closed_102_30)

set_option maxHeartbeats 8000000 in
private theorem closed_102_32 : ClosedState 102 238 (0x40000000000000000000000000, 0x80007e0000000000000000000000000000) :=
(br 104
(k 8 26 0x30ccb10a3643d8b91762bc5b8db25432c6c8ad0ee214238c51b62a47093616226c628b5156468558c5172214618bb15e2dc99031ccb0ee6f93e05a956708b71765189d06d8dd37c7092206d95e7094a05a88d32c428b91326f94e0e211c298771962345a86f9c22645389f2f4608428bd13e2942f45b96231417e6f8e11764c89d18228c538af22418e2d4548650da2143d8571123144a88d0ee6f8e10ab1fc418a717a2fc32caf17630ca108918e6b8b3)
closed_102_31)

set_option maxHeartbeats 8000000 in
private theorem closed_102 : ClosedState 102 238 (0x40000000000000000000000000, 0x8000000000000000000000000000000000) :=
(br 113
(k 0 0 0x0)
(br 118
closed_102_3
(br 117
closed_102_9
(br 116
closed_102_17
(br 115
closed_102_21
(br 114
closed_102_25
closed_102_32))))))
end Case102
namespace Case103
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 103 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 103 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 103 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 103 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 103 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_103_0 : ClosedState 103 238 (0x400080000000000000000000000000, 0x4000002005540880000000000000000000) :=
(br 82
(k 5 17 0x618ab17635c12623c5f9a6394438992b4738d518e2dc1ca568ab16e31c970c32746e86a8e51ae548e1)
(k 8 25 0x738e317e32c728c92b4324718bf25470830c5f95a324748c71a639c9d1ba136244418c91d239c708c31a6374719421ba38c638f21b230c508930ea1b4738791c63746a902166394638e71aa254708cb2143646e8c71c218c4087910634c3a8e31ce4585086c8e10f61e4ad1ce38c34c61902324728dd23c3546e8bf1b22ec2588b1361e46488f0e51d22ec648d91ba498e12a4284548c91163a4718c71ba384b71ae0c33946c8b71c63a44d8d31ce448658e71c22ec638e91921cc4288f1c63741921cc489b23a4718c71c2374b70648e12b4738dd2342dc890a120434c6c8730c216c5f88b10226c708551ae5492e0dd24c6c8bf1161ac4389b1ae32c718831661ba364b71ce354a306c8bf16630ca10e51aa4986a9161e4408d71921b24786592e1b2518e71a638cab02fc5096e354d91d21c25d8810c923c16e6c99607b1226c8c72b4448244d91aa518e31ca39c99))

set_option maxHeartbeats 8000000 in
private theorem closed_103_1 : ClosedState 103 238 (0x400080000000000000000000000000, 0x4000002005500880000000000000000000) :=
(br 90
(k 7 20 0xde31c6a8e518638c1bc3f8e72846e8910ad196244638d91321bc6e9061c62646e8bf1a6458364cb18631c6990e17e2ec6c8dd1c622ca90ad1aa468658c31ba38c950d917632c6e94618638c699561ba31c548e325c6b8c9)
closed_103_0)

set_option maxHeartbeats 8000000 in
private theorem closed_103_2 : ClosedState 103 238 (0x400080000000000000000000000000, 0x4000002001500880000000000000000000) :=
(br 98
(k 3 7 0x12228c718ab1ba698e5)
closed_103_1)

set_option maxHeartbeats 8000000 in
private theorem closed_103_3 : ClosedState 103 238 (0x400080000000000000000000000000, 0x4000002001500800000000000000000000) :=
(br 79
(k 5 14 0x1aa3147289917e384748e71761ca528c91c619235c5d8bf2a430c648911a62b4b5)
closed_103_2)

set_option maxHeartbeats 8000000 in
private theorem closed_103_4 : ClosedState 103 238 (0x400080000000000000000000000000, 0x4000002001500000000000000000000000) :=
(br 83
(k 5 13 0x5b8a310a30c204ad1aa15a2446a96a26c2d49f1ce314708d7)
closed_103_3)

set_option maxHeartbeats 8000000 in
private theorem closed_103_5 : ClosedState 103 238 (0x400080000000000000000000000000, 0x4000002001400000000000000000000000) :=
(br 92
(k 5 20 0x752fc4a8b51c224c6e89116629cd918e18e56832cd925c4d8c918a35c738e9)
closed_103_4)

set_option maxHeartbeats 8000000 in
private theorem closed_103_6 : ClosedState 103 238 (0x400080000000000000000000000000, 0x4000002001000000000000000000000000) :=
(br 94
(k 5 23 0x1922a44789f14e30c388699361e43e8851262945c8c51c656839cd31b22d4629462dc3646993a32c6b8e9)
closed_103_5)

set_option maxHeartbeats 8000000 in
private theorem closed_103_7 : ClosedState 103 238 (0x400080000000000000000000000000, 0x4000002000000000000000000000000000) :=
(br 96
(k 7 22 0x6f1d21b4208b91b23546486a956156628728cb23c3245e8d529c34c638ab1ec2ac749161723946493203b0da314d327c27c2886d1aa3944d8e928c142314d31c6324a90bd1561ac5a8a711e28c890ad384324718c51b222c528a32dc3241d8991ca3646589f15628cbb)
closed_103_6)

set_option maxHeartbeats 8000000 in
private theorem closed_103_8 : ClosedState 103 238 (0x400080000000000000000000000000, 0x4000000000000000000000000000000000) :=
(br 109
(k 6 26 0x30434c4990a1a63c860912182314970da18a1a44486d0b615c2f91a2043d8990ab2443a8608fe28c1566091627c438cb0a52e471895136384538d7)
closed_103_7)

set_option maxHeartbeats 8000000 in
private theorem closed_103_9 : ClosedState 103 238 (0x200080000000000000000000000000, 0x400040020c083000000000000000000000) :=
(br 90
(k 6 15 0x17e37c4e86192235c538418d91864f8608df14638c950e724c12a5f8e72845c86b8e333430c468b91c637c990df1ae528db)
(k 8 25 0x37cbd0d22c470837c752746b8cd1d20f22bc32cb90e62746f8e126c0e25e8d91ce1dc5889b0af36c6f93209b17e2ecbd13a1be4f86f8fa364739a20af2f4588e138c27c5f8611a237c39cbb15e25c718fe0669d239c9b12a3643e89f05e996538e31be344709020d13a46f8b91b24486c89f13a13a27c738e21b4448e104e8bd12a659620db2f4b90d13a46b8cd22c2c45e8af0fe38c658e11720bd3a4318b912a3347093e37cc10bf1c637c738bb0ee3447498617a1b42bcc10f638c3047d0fe22438c5392a25c588bb1863647091a1ce2fc39c730fe1a2578e31962541a25e93e3a43a4b11ae14e6685e87d19638c5f89f1a260866986518344bf1ce1be39c871461865386f8cb21437cc123c25c668e31ce35c35cb917630c478e11b237c930d91462e4388bd11a39c39cd10bd3045794210a39c39ca31863345d82287917225c318bb1365e87392a1ae2e4618e724c39ca10d717630caf1c237ca5))

set_option maxHeartbeats 8000000 in
private theorem closed_103_10 : ClosedState 103 238 (0x200080000000000000000000000000, 0x400040020c082000000000000000000000) :=
(br 84
(k 5 19 0x1be2f44088f1c61be4f8b11122ec708b911a2944989516a284488d7)
closed_103_9)

set_option maxHeartbeats 8000000 in
private theorem closed_103_11 : ClosedState 103 238 (0x200080000000000000000000000000, 0x400040020c080000000000000000000000) :=
(br 85
(k 5 19 0x19a4c89f15e2244e8e31c21c6428771821be5386f92a23423c7196a1ce38c931521be4d8d7)
closed_103_10)

set_option maxHeartbeats 8000000 in
private theorem closed_103_12 : ClosedState 103 238 (0x200080000000000000000000000000, 0x400040020c000000000000000000000000) :=
(br 91
(k 6 28 0xe91ae1c45c8e31823346d8990cd2041c64e8fe1ac36cab0e3224458658db0d61fc458ab0ba2e4950e3182334448db1ec224348e31824989b17619a4b8e115e10a2bca50db1c6468708d92843645f8e91c6518df)
closed_103_11)

set_option maxHeartbeats 8000000 in
private theorem closed_103_13 : ClosedState 103 238 (0x200080000000000000000000000000, 0x4000400208000000000000000000000000) :=
(br 98
(k 6 19 0x16e1643686514e2d45c8558b914a29c7199a30c738831be3442dc6f86f8f22345c8e1244588384528a10ea244b715e2ac538831be4a85884d11e30c6885894e25c4d86894a37ca30b11ae548518d11c629cbd)
closed_103_12)

set_option maxHeartbeats 8000000 in
private theorem closed_103_14 : ClosedState 103 238 (0x200080000000000000000000000000, 0x4000400200000000000000000000000000) :=
(br 99
(k 4 11 0x2dc6d8b91563141726f8b7254344bb1623a4548e1)
closed_103_13)

set_option maxHeartbeats 8000000 in
private theorem closed_103_15 : ClosedState 103 238 (0x200080000000000000000000000000, 0x4000400000000000000000000000000000) :=
(br 105
(k 5 16 0x17a36c6088111221c3889f18e23c748b71c238c558e7)
closed_103_14)

set_option maxHeartbeats 8000000 in
private theorem closed_103_16 : ClosedState 103 238 (0x100080000000000000000000000000, 0x4000620801001800000000000000000000) :=
(br 104
(k 4 8 0xc90da2146a88f1622dce5)
(k 8 24 0x1ca1fc5f8668bd0bb24c5c8668e5254b703c99a166728dd1aa4d83949d2c41764d8910c61c4588bd196428668e51ba1fc528bf0bb1365b88f1624b8294e51f46d8729a60bb1663545f99a34c3e8668d325c6e8b11ca448698850dd13a438e70e52c434c7292e1ca498728fa1623d8bd19a4583349b17e34c6d8bd0fa1662f48b0e52c46a9460c926c4185d0d22443e8b10c92244387296e19a5186a8cd22c2cc6a8dd16e498588dd1964b8d31b604a9766697a5782dc699622e4648cd0cd1922ec588d50fe1ec990c916e4b8649b6638728af1ce254458d51721ce354324b31a6162478131720b1324578b9254c717a4682ec810ba34c588c71261262045d9421625288d17a18e5c8b319636c9f09516636c26c990d31765083c93e1a64e85d8d318e1aa508db12e1ecaf112394648698991ca4688717a5685d8b116616c4d87d0de27c5f8971223946587294a1aa5188d17a374c3))

set_option maxHeartbeats 8000000 in
private theorem closed_103_17 : ClosedState 103 238 (0x100080000000000000000000000000, 0x4000620801001000000000000000000000) :=
(br 83
(k 5 16 0xc315a1ec6d89711611c388b90d534c5b8a51a22f4658dd)
closed_103_16)

set_option maxHeartbeats 8000000 in
private theorem closed_103_18 : ClosedState 103 238 (0x100080000000000000000000000000, 0x4000620801000000000000000000000000) :=
(br 84
(k 7 22 0x196224588910961c46a8d10ac2fc6e8af1963c84b8cd17e3749b0af21c1ba3b8bd1aa4688f0619ca334950bd19a374618d52843745e8cd1aa518658b71ba498a70d31ca3345f8d12b43345b8bf14a25c5e8771ba32cb90509aa334c7)
closed_103_17)

set_option maxHeartbeats 8000000 in
private theorem closed_103_19 : ClosedState 103 238 (0x100080000000000000000000000000, 0x4000600801000000000000000000000000) :=
(br 113
(k 2 3 0x29c548c3)
closed_103_18)

set_option maxHeartbeats 8000000 in
private theorem closed_103_20 : ClosedState 103 238 (0x100080000000000000000000000000, 0x4000600800000000000000000000000000) :=
(br 96
(k 6 19 0x5e95e324728c31a63445f87296219a438728c32542f4318b10ee36ca50bb1a6204718bd152498718c931c214508bd2742fc618af1ca31c668db27c3348b06495a294688bd29c31cb9)
closed_103_19)

set_option maxHeartbeats 8000000 in
private theorem closed_103_21 : ClosedState 103 238 (0x100080000000000000000000000000, 0x4000600000000000000000000000000000) :=
(br 107
(k 4 11 0x388950de2945189d1b61462745291629c5c8c9)
closed_103_20)

set_option maxHeartbeats 8000000 in
private theorem closed_103_22 : ClosedState 103 238 (0x80080000000000000000000000000, 0x4000700000a00000000000000000000000) :=
(br 92
(k 5 17 0x81244b319232c708971861fc588598e1162578ad0df2545086996a19a4f8d1)
(k 8 31 0x708e31961c23347193a3941c6354cd1ca5886a8cd1a638c870d31c6468394b11a638c7091e19a38c6993e1be334698e311e21c34c9f0cd2747291215a32c4d89513e1cc5388919a20426caf1c2648729a209b13e334629ca37c184558b330c30c7095e1ca2cc6596238c990e51a20cc498710fe1ca4c8970d329c5588b1be30c6685993e38c6b8d528c324708d11aa2c4658558d322c2ac7092a1be34c7293e18a3846887f2743443f8931122744f89b1aa518c31ae52838c7d0e215c3686b1121c64a85106495a468850e3196408658fe22c6889d0d11c64b8b10de0cb394638d11622246990e35c6687195e059996728cd1562c47193227c334658d128c35ca509d18a6f96a14e2c46186992e22c4e8699461a64f8649c635c38c6496a16a37c4594a344bd04e8cd1a65e8628511121ac428791c62442f95a2645a85694a394688698e52ac2d42f8992cc2f46891629c4a89f1aa384a1))

set_option maxHeartbeats 8000000 in
private theorem closed_103_23 : ClosedState 103 238 (0x80080000000000000000000000000, 0x4000700000800000000000000000000000) :=
(br 93
(k 6 17 0x13a3345c86692a1c2468e50e51863343388712227470932172224698e127c3d82c4cb1ae3346996a1aa37c6189d18e5e89715628c264a1)
closed_103_22)

set_option maxHeartbeats 8000000 in
private theorem closed_103_24 : ClosedState 103 238 (0x80080000000000000000000000000, 0x4000700000000000000000000000000000) :=
(br 95
(k 2 2 0x32ce5)
closed_103_23)

set_option maxHeartbeats 8000000 in
private theorem closed_103_25 : ClosedState 103 238 (0x40080000000000000000000000000, 0x400078004a000080000000000000000000) :=
(br 98
(k 6 21 0x2442e8970f23045f84c8df12e4d84186b0de0cc1e8490b219c3f89716a3248d13a196548d111228c568688b12bc2ac8b)
(k 8 25 0x1aa488dd1ae0d532c6b8fa2346d86e9321dc688344cb1ae24c4a8d91b6374af0ab16e364ad0b713232c6e90a15a3746b9461ae2ec344af0d728c649621ae2c4578ab15a1f46a9121ba324578324cb1fc4286e94635c2b46e96236c870b10c91c435c8d1be2dc559661663646e8ab0dd2c46d9161a232c558578cb254344891aa12e2acad08b1a25894a122196498730ea2345188111e14c2f8d510e304528688dd2bc2d4ad1121ba588d72a42dc4c8db1ba0d12bcb11261ae598a907516e304ab26c32c6e8659561ba5986e9462b4344a90d12946b93a16e2ec6d86d9361bc2dc6d90e2242bc650b71b64986d88315e3449113a3642bc6c8b1176558dd1921a23546e94a0af32c6c8c11ba324a92843043e8cb1920f217c6088916235ca906a96e2a46488d1ba4886e94a1822c49b0b72743746492e0d913632cd51523243687711a2ec588a5284bf))

set_option maxHeartbeats 8000000 in
private theorem closed_103_26 : ClosedState 103 238 (0x40080000000000000000000000000, 0x400078000a000080000000000000000000) :=
(br 102
(k 4 11 0xb71823145f8a911228436c6b9263544c8c9)
closed_103_25)

set_option maxHeartbeats 8000000 in
private theorem closed_103_27 : ClosedState 103 238 (0x40080000000000000000000000000, 0x400078000a000000000000000000000000) :=
(br 79
(k 5 11 0x458af1323246f8c51a21be344a51421be344bb0d119236cb5)
closed_103_26)

set_option maxHeartbeats 8000000 in
private theorem closed_103_28 : ClosedState 103 238 (0x40080000000000000000000000000, 0x4000780008000000000000000000000000) :=
(br 97
(k 7 25 0x24c298870aa1ac3b89515a27c2d4df15e334628598bf1ae4e8668c525c68815a48996418750bf2342b4548ab20412e2bccb1a2224608df19a4c8628d10be264418bf11625c6693619635c6086f0d226c3a88112e2b46289911a344a30cb15e27c358391322b44a88919a528bb)
closed_103_27)

set_option maxHeartbeats 8000000 in
private theorem closed_103_29 : ClosedState 103 238 (0x40080000000000000000000000000, 0x4000780000000000000000000000000000) :=
(br 99
(k 6 14 0x6086490e1ba518930830ee26c609422ec3748d1aa15e28c5995a0dd28c5b8ad18a4e8648d51b65286a8c927c478c3)
closed_103_28)

set_option maxHeartbeats 8000000 in
private theorem closed_103_30 : ClosedState 103 238 (0x80000000000000000000000000, 0x40007c0822a306a0000000000000000000) :=
(br 67
(k 6 17 0x20c708bd0db0ee24c699722a43846d82f0ca22469881126114a705e9be31c338d3152478c114218e34c6f86995229c458991c2718638a116a568304e31c22d4508d915a6a836cdf1b231c508a913a384d1)
(k 8 22 0xc51b638c3846d8df1825586281c2628dd24cb70e32bc9706696e3546f8af2640e1314b718e1b6608c9254122718c11921c437c6e92a18a374971b65a8649b21b21924a86d8c51261dc6a9321c24b9720b91563343d89516a34c6e8e337c2444a9aa1b236cb718a1c66094e0d92d4608718e131c38cc507187d172384933248f0b71aa0c938cc119a0db38cb528438c3a8d91721c234c3c88111638ca70e30f24785b9421c6628719821c237c498c5324a906d8c51a66482bccd0ab3243d87f122304628d338424c578e138c18e718e123c36438c930e12bc990931a6548719aa1c62d4498c11521ec699425683246e9c629c4b8d31721c66287195a2846d97a0db2bc3a88f1723646e8e10d918a304469561562d4639161b61c6578c11123145594e0c738c709422a4d10649c6384324708b918a6f831ce31a229c478a11725a831cc91be384c10e322c668324e31162e46697a1922ac5b9b234c9d))

set_option maxHeartbeats 8000000 in
private theorem closed_103_31 : ClosedState 103 238 (0x80000000000000000000000000, 0x40007c0822a30680000000000000000000) :=
(br 77
(k 7 21 0x1be3443842d8971063746d96e0e31b6384df0e11b66395e0d12bc3f88f0fa3744e9160c91c263942182438b90df1ba344558851c23145c88929c15e7184b8c71561fc2f8e312a6f87d0df3044786f8c121c5c95a0af18a7089d1822e47199a0c1234278810da3844287d19a1d44187910e1be538ad1162e4d307195e2242c8e11421bc384ad10e1c2698628dd29c458b90e1344a90c71c22dc384c11726a83245b8af38cbd)
closed_103_30)

set_option maxHeartbeats 8000000 in
private theorem closed_103_32 : ClosedState 103 238 (0x80000000000000000000000000, 0x40007c0822a10680000000000000000000) :=
(br 89
(k 7 17 0x1c23241c2244df224384af10e3447187087d1c6344648dd36c10a5b8390ab12c648db1b21c6478718d5192498872b41c66f8dd1923446c8db2f438c95034cad384718d516a2f4668d92843746d8af1a22dc648d92640dd1dc639be2dc3246d8950f62144388f16e568bd0dd3446a9361c234c9d)
closed_103_31)

set_option maxHeartbeats 8000000 in
private theorem closed_103_33 : ClosedState 103 238 (0x80000000000000000000000000, 0x40007c0822a00680000000000000000000) :=
(br 88
(k 6 17 0x1c238c6e8d92dc3649516a16e3f86e90e1c22d46c91e1c6374a912e32438cad0e31c234c448ab0e32b45385790221c6a8d930416e709361c63749d)
closed_103_32)

set_option maxHeartbeats 8000000 in
private theorem closed_103_34 : ClosedState 103 238 (0x80000000000000000000000000, 0x40007c0822a00600000000000000000000) :=
(br 79
(k 7 24 0x708c10f234cad11e2ac3a88110a22c6687098a0e32b4609421c2314a706f9c2314538a110a224a906995a3044e8a92c438cd50e136436c4389511e20c2e88d1aa1f46489915618a324a70d319a508b11b2274b30324ad38cbd0df11621c2f8711022146d8b11662f4609a20b3354649721a236cb5)
closed_103_33)

set_option maxHeartbeats 8000000 in
private theorem closed_103_35 : ClosedState 103 238 (0x80000000000000000000000000, 0x40007c0822a00400000000000000000000) :=
(br 81
(k 7 24 0x6987f1421b65a8698bd0ea234538af314374628531321b4498a11122545a88116664836cdf0c934c348314e331c3e91e0df2dc348bd0fe2d46688125c58829cdd11226c4a8b305e9c65089318a548648629c65683144c89712216a34c9d16222c578db38cc10b50314af17a648b51c66f8a916236cd11b20b1374508c50c523c38cad0e33446088d2ac314598629c62d4608bd1b24f8d5)
closed_103_34)

set_option maxHeartbeats 8000000 in
private theorem closed_103_36 : ClosedState 103 238 (0x80000000000000000000000000, 0x40007c0822a00000000000000000000000) :=
(br 82
(k 7 25 0x599a636c166428931423545387095625c3a86f132668709821c2638384db17225c6e8c51a62ccc90d30df1b65987f18e324af0709be34c9d0e10c937c4589517231ca90e12c419236cdf2d46886a86d9c22e49f0548c9136354df28c37cbd0af10a2344a85b1562e42844b89910a18c55895172304629c221c5e8d118e354ad)
closed_103_35)

set_option maxHeartbeats 8000000 in
private theorem closed_103_37 : ClosedState 103 238 (0x80000000000000000000000000, 0x40007c0822800000000000000000000000) :=
(br 93
(k 6 21 0x598d51721924783548d1a64f86a95617a5a8950568df1a25789309a16e4285693223c37cab12e1e44589f13a3346c9c2284518dd)
closed_103_36)

set_option maxHeartbeats 8000000 in
private theorem closed_103_38 : ClosedState 103 238 (0x80000000000000000000000000, 0x40007c0822000000000000000000000000) :=
(br 95
(k 7 28 0x1c238c38cad1722c46d8568530b21f42685f1621bc2dc5892a2e4538d53044c8498db1c64f8384d30ea2246a8b11323148f0e119a354a10e332419a194478b911a1a4368db3849b0e11aa598ab0e12a4688bb0698c938ca30d3274528d9)
closed_103_37)

set_option maxHeartbeats 8000000 in
private theorem closed_103 : ClosedState 103 238 (0x80000000000000000000000000, 0x4000000000000000000000000000000000) :=
(br 118
closed_103_8
(br 117
closed_103_15
(br 116
closed_103_21
(br 115
closed_103_24
(br 114
closed_103_29
(br 107
(k 5 19 0x364538b10f630c5f89b15e1b22c45f8a51924f86c91a22c2e4c51aa344558db1ba708e3)
(br 101
(k 8 25 0x3644d8df0e31be4a86f98a1be344568c10df31438c9f17e354a30718e1314568d90f2344970d90e2254618688c337437cc518228c3f8ad1622fc9d0df1b238438c7092a1c22ac4a8fa264364ad0d928c5f9520db1926f96a18a364558d10bf18a708b11362d46a9720971462d4688a70e638cdf1b6374bd09d0df344328b10df2f4364608d113a1c45894e2d413a6f8e331413e324df1b25491e17a2d45382f8a70fa2546d8e11563743c8e337c5c8d524c18a3845389f17a6f8ad17e30c588d11aa5286c8b90d230c6889d13e21c6d86c95e2b44a8a91463544c8b12cc5b86f8830ae17c368c112e12a378c50f23842f46094e1dc38ca90dd2bc2fc6d8bd2e4588d514a2dc3744e8a91462c4b316a458314e32843445b8d51b2374bb)
(br 97
(k 8 25 0x1be31c4c8a91121be354dd1822ec6c8e10d5176374709722c431c708cd1a62e4a10b51ba20c4c89f1562843b8871b2224588e12cc0932645e9be35454869916284558b11c6628709a214225c418b90dd2ec588d113a2f49b06e97a1ba498711121dc6986e9363044f8ab0c72846c8d11662c413e6f98a3848f0274638bb2e46e9be3846291a1c238c588d10e321c5c87513a2a46289b0e327c6988d17a53829c628cd3845888f18e3446a95a1c65f8354569be518a5)
closed_103_38))))))))
end Case103
namespace Case104
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 104 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 104 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 104 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 104 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 104 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_104_0 : ClosedState 104 238 (0x400100000000000000000000000000, 0x2000001000000000000000000000000000) :=
(br 96
(k 7 21 0x5b8d51c619a41839ca329c39c5191e1723348b0e5294354ab0489ce36c7f09719a17c5593a196508264cd1565d8518b91564685d9520b7334658ab26c25c528470fe2442c8bb16e314538731362ac7293e19a5e8dd09b1ba568e9)
(k 8 30 0xe532c6d85b8d518a39caf07299636c8f0e519a3c8709521b641872926196354479861c232c850e519a264588e122c3546d8cd1fc32c9f0e519a31c2a8851523849b0729863344b89f0e11ec4485c97e39c334728db2643946695217e418b718a354a30619ca39c5f8b9234748638951d230c468cb2ec648334a30b722419a51972354748bb244196728bf1ce3342e46687711a39c5f87b106354a311236c0e1334a3196354af1d21963a4bb0c3176488c9274334728bb18636c7494e06a8a32c44c8e131cab032c6495e35c5b9ca334748bb0cd0e6244448e115e4e86694e1c23a45d95223c558e728424c5c88111626c3c8638fe27c428910619ca31ca30619ca31ca90659ca31c9d0659ca508c91b63a4ad05b8e91866697a1c26e8e3))

set_option maxHeartbeats 8000000 in
private theorem closed_104_1 : ClosedState 104 238 (0x400100000000000000000000000000, 0x2000000000000000000000000000000000) :=
(br 108
(k 7 21 0x3745f8b70e63a4728cb19a142374a50c72042fc6e91a27422c4997212617e4189913a2943f88f1ca448374bb1964a8a30b11721dc4c89d14a18e4a8a3176558748c70fa1a4568dd11e284358950f618e32c990fe23431c5c95628c870a11ca254518e912e2345c92219a5e8e7)
closed_104_0)

set_option maxHeartbeats 8000000 in
private theorem closed_104_2 : ClosedState 104 238 (0x200100000000000000000000000000, 0x200040041830d000000000000000000000) :=
(br 79
(k 6 25 0x1821544e86f07a1243c8631864287d12e34c17e678d32f44887f0538d32f47b0cd19e2fc891261822d4498db28c17a6092a0b53a4609423746f8e3)
(k 8 23 0x7517a34c6e93a22c3a46291e0bf3043a8cf11623c3e93205e9662f9361ce2fc3283a45f22c4d8dd0cd264478db29c3744286319a364698c51ec0c533c738c31a636ca71e471833c5f9d24382fc539d2488698110be1942289109b19a4c8738cd1dc428c30c321c334618db29c3c8e304b97a294618d91d23346098a5184c86791a29c5e87493a34c488dd10e38c31473946558458c11b62446c8e92d42fc6d8e91ba6f8538850f616a438df1ba17e528e318a19e314910e72cc364ab0c534c890e91462141488f0ca34c608c51c61341a62f4a325c39c6788b12e528dd0b31ce2fc408dd2d46f9420db304488df0c11be5e8608830621b42e8dd1ec2cc7f0dd166508699163a46c8c324c37c3746d8c529c488b510e1b63b853932364748748df1ce264419561422d4518ab13a20c448e72fc95))

set_option maxHeartbeats 8000000 in
private theorem closed_104_3 : ClosedState 104 238 (0x200100000000000000000000000000, 0x200040041830c000000000000000000000) :=
(br 84
(k 5 13 0x6087f12239c698931423145985991a1ce36ca70629d2304c307398237c9f)
closed_104_2)

set_option maxHeartbeats 8000000 in
private theorem closed_104_4 : ClosedState 104 238 (0x200100000000000000000000000000, 0x200040041820c000000000000000000000) :=
(br 92
(k 5 12 0x1ce608df1562f44b86f8cd1c64c8a50ab25413e609260a736c4f8df186518d9)
closed_104_3)

set_option maxHeartbeats 8000000 in
private theorem closed_104_5 : ClosedState 104 238 (0x200100000000000000000000000000, 0x2000400418208000000000000000000000) :=
(br 86
(k 6 17 0x1be3143f8950ba274458e919a38c23c7193e18a3a46e9420e31be5e90e30c1fc6c8871c6528a90619ba37c99)
closed_104_4)

set_option maxHeartbeats 8000000 in
private theorem closed_104_6 : ClosedState 104 238 (0x200100000000000000000000000000, 0x2000400418200000000000000000000000) :=
(br 87
(k 6 24 0x1c6172314a313e2242548b0e32ac418e70b91ec5f8871860b937c9d1660953047f0c523c3149105e8c1124458b31862fc990e318a5285c9a61b634c5c8990ba1fc418e32b4508d9)
closed_104_5)

set_option maxHeartbeats 8000000 in
private theorem closed_104_7 : ClosedState 104 238 (0x200100000000000000000000000000, 0x2000400418000000000000000000000000) :=
(br 93
(k 5 16 0x1e45785f0d23a4538a917e334334538c527436c5f93e17a4a8418990d237ca11261b6598dd)
closed_104_6)

set_option maxHeartbeats 8000000 in
private theorem closed_104_8 : ClosedState 104 238 (0x200100000000000000000000000000, 0x2000400410000000000000000000000000) :=
(br 99
(k 4 10 0x6e8a7176264618b912a2fc598e7)
closed_104_7)

set_option maxHeartbeats 8000000 in
private theorem closed_104_9 : ClosedState 104 238 (0x200100000000000000000000000000, 0x2000400400000000000000000000000000) :=
(br 100
(k 6 22 0x18e1a625c6393e20c3d84b16a24c4a88d0ca1dc36c25c7b0da1bc639be0df3145c8bb15e5186394a2fc2fca91ce2cc1ce6d89d176254638bf1564c8e9)
closed_104_8)

set_option maxHeartbeats 8000000 in
private theorem closed_104_10 : ClosedState 104 238 (0x200100000000000000000000000000, 0x2000400000000000000000000000000000) :=
(br 106
(k 7 24 0x1922343a85d0e92743a4a90e924c7385e8c71ce3c8dd0c51d22ac4185d1523249118213a1bc428770d6204418431321e4738c10832bc2f4579223746492a15e30c598e928424c738af166284198bd1be13a5387f0b30ee4c8598fa374870c31523044e8c729415e628bb0e21fc5e8dd1062a47486e92e24c2a48712a294ad0a710e2cc7491615a324598499d22146096a1d22044988b12e2543a8df1ba29c3248d0f230489)
closed_104_9)

set_option maxHeartbeats 8000000 in
private theorem closed_104_11 : ClosedState 104 238 (0x100100000000000000000000000000, 0x2000620001004800000000000000000000) :=
(br 79
(k 6 18 0x5b88d0c61cc698e702fc5f16e668d33144589311e384334bd19e1ca2cc658bd116384a507294a21c2f88511e30c598e1284314b11ae1ae34cb5)
(k 8 30 0x3a99635c618d31b21f4970cb19a39c6a8bd1c2528c50ee0e52946a8d72644686a92619a394628d51ae548498d5284314548571863546b90e16e2d45493619617a2c46996e264078830de1dc648a918a19a528e51aa4486a8e516e16e35c890ae3844d8cd22c1ca658d31ec2dc6b87b1621ae34c8b1ca3846a8699861866291e1ca3346993a14a384738bd0e7204668a10e72243d89d1aa5185b8e71a61a6628629521b2418890bd19a204a316222c1b25b8e72647089d19230c6a8d72ac3243948d0ae2846b86b8cd2d44e8a318a23c618d51c239cb30bd16e224708b318a18a698931ae3547397e0b7364728c511232435c6f0b720425c5991e27434c739461f435ca90c5166618598d72646a8698c91aa35cab0a92fc9105a8d53946c8cd13a2a4354ab12234c708bf2ec0a932c508890d61bc3c8851762dc478d5394cf))

set_option maxHeartbeats 8000000 in
private theorem closed_104_12 : ClosedState 104 238 (0x100100000000000000000000000000, 0x2000620001004000000000000000000000) :=
(br 83
(k 5 15 0x728cb0d31125a89704696a3146a91e1a61e86a8c317e508e70d312e2fca90e522c354a31ae3245e8cf)
closed_104_11)

set_option maxHeartbeats 8000000 in
private theorem closed_104_13 : ClosedState 104 238 (0x100100000000000000000000000000, 0x2000620001000000000000000000000000) :=
(br 86
(k 6 19 0xcd0a12646c8931562044d87b18a34c468d70e52c4354628d7294394cf0d318a26c6b8b512e1ec558b11c24f8bd09318a26c3d8bd19e538c9)
closed_104_12)

set_option maxHeartbeats 8000000 in
private theorem closed_104_14 : ClosedState 104 238 (0x100100000000000000000000000000, 0x2000620000000000000000000000000000) :=
(br 96
(k 6 21 0x13e3644b9ae20c4e8e519a34c628bb0d70e734c3c89507f28433c7b11628c448911062ec628e529c35c3e8e514220c6c8bb13a3146693614e35ca905394239cbf05f88111a698d924c2fc6c9561ca364b3)
closed_104_13)

set_option maxHeartbeats 8000000 in
private theorem closed_104_15 : ClosedState 104 238 (0x100100000000000000000000000000, 0x2000600000000000000000000000000000) :=
(br 113
(k 1 1 0xc5)
closed_104_14)

set_option maxHeartbeats 8000000 in
private theorem closed_104_16 : ClosedState 104 238 (0x40100000000000000000000000000, 0x2000780044000880000000000000000000) :=
(br 97
(k 7 19 0x33c3046b8cf2a44388b0de31c5d8b7172384384468bb1821fc1c83d19e2642688b18e5684b88d11631c648cf2042dc638c91762a4950cb16633c5489b0ae364408710de196468910ea4e85c8ad13a33c1184e8ca31c648a91162dca30b319222c518370cb20c4089517211a568679221964e94a15a24c5d8b7146134638d912a384af)
(k 8 25 0x17631c648cb19e0af2e43546795a2c46c8b50fe1d4970cf1b232c8f0e12546e81765c9aa2b45a8df18e3246c8dd1964986c8cb0d61ec6a8e12740cf32caf1ae384384b51ba364a106a8af16a33c3d9761fc508cb1b2374870cb1ae33c35cad1023748d0df19e488709361322d44d8d91ae384a506488f12626ccb1ba22c588b91c235ca90c90aa14c5d86e9321b43a8891263646b8b113a25c4d8e11725982b46c8b533c418b31262e46e8d530428456825ccf294548598fa254498b91c23046a94616a2544c8a90d92b4458c7162304488b91ba0cf374b314637cb7))

set_option maxHeartbeats 8000000 in
private theorem closed_104_17 : ClosedState 104 238 (0x40100000000000000000000000000, 0x2000780044000800000000000000000000) :=
(br 79
(k 4 11 0x2e4c3126384648709422ec6e860966172518b7)
closed_104_16)

set_option maxHeartbeats 8000000 in
private theorem closed_104_18 : ClosedState 104 238 (0x40100000000000000000000000000, 0x2000780044000000000000000000000000) :=
(br 83
(k 5 17 0x15a3041e8af102134c31aa2245082ccc31425286590e2dc6e84e8b71ba4d86b8c927c30cbb)
closed_104_17)

set_option maxHeartbeats 8000000 in
private theorem closed_104_19 : ClosedState 104 238 (0x40100000000000000000000000000, 0x2000780040000000000000000000000000) :=
(br 98
(k 6 18 0x19e37c568648d22dc638c10709421dc3485d18e2546087126433c70912176304708ea2a44785b8c118e538b11b2186384438b119229c4789716a3648d)
closed_104_18)

set_option maxHeartbeats 8000000 in
private theorem closed_104_20 : ClosedState 104 238 (0x40100000000000000000000000000, 0x2000780000000000000000000000000000) :=
(br 102
(k 5 24 0x4c89d14a26c29c8d0ce1bccb16e1d4638910ee1f43d8871122846b8b11c227c5c8dd)
closed_104_19)

set_option maxHeartbeats 8000000 in
private theorem closed_104_21 : ClosedState 104 238 (0x100000000000000000000000000, 0x20007c1045061700000000000000000000) :=
(br 77
(k 5 14 0x1c20cf196648e11622fc07933cad1622fc6595e23c558e337c15a6f8dd2ec6b8bd)
(k 8 21 0xe319236c498d719605e9be2dc648830ca32cb10ee23c6e9a60df2c43c87718625c5b8db1ba5d86e8891022fc4787118636c196588db37c6786d8dd2ec9f0cb16236c6b8d31c6374a70708e317220c2e4bb16e12a538dd19e264df0df1ba6985e8bb17e4f95610a2f4498dd0a734c2e46d8dd2ec1766f90e23c1ae708871864585c9c6354ad0bd16e32410a374e31b6698bb1860b91a636cdf2fc7086e8ab0d62dc718d52b41726a85f1ba538cf2441722c44a89114e20c6a8931b61922e4bf0cb1c255824cc92b4df1a64e838cbd16e3542e4830e12ec6187f0b71aa5882e4df33c1ae6f9320bd1726f8d327434c428bb27c38c3287f13230c5d8e113a5586a99605c9a66f8b719e32c890e317a5385d8cb1b60b937ce10fa5f82b4539b62e46984b93e264448bf11620c5e8b71262ec6b8d5324af035c4f8a738c6a8dd21437469926192374698d52244a8ab0b932c5f8b115e384c7))

set_option maxHeartbeats 8000000 in
private theorem closed_104_22 : ClosedState 104 238 (0x100000000000000000000000000, 0x20007c1045021700000000000000000000) :=
(br 90
(k 7 18 0xe11c634c5390a1722b4538831a64988719e1c2578428bb19e2bc4386b11635cb70e11ba5886f8d31ae5e8374df32c1a66e8d70de24c658c91c62dc578709724a832cdf1a6374bf08517a2dc5d89317e2e46793e1723746586e96221c5f8bd1ae4d8db)
closed_104_21)

set_option maxHeartbeats 8000000 in
private theorem closed_104_23 : ClosedState 104 238 (0x100000000000000000000000000, 0x20007c1045001700000000000000000000) :=
(br 89
(k 6 15 0xe10c92d438c5e8932b46b8db1761c2488990719a64f8384c726c5f89d05a9a638c538bf13235c648d52bc38cc3)
closed_104_22)

set_option maxHeartbeats 8000000 in
private theorem closed_104_24 : ClosedState 104 238 (0x100000000000000000000000000, 0x20007c1045001600000000000000000000) :=
(br 80
(k 7 22 0x1c21ae26435c5890e24c6488d1362443b8850dd0ea15c4894e0c93746b8e31c24f8b70e31ba5686a95e6f8bb0e11c632c5b86e9661c2638af0b721c538c334c374718911a60fc2b88b106384598591761ba4d8ad15e2dc6b86f0d71664f8cf2d434cbf)
closed_104_23)

set_option maxHeartbeats 8000000 in
private theorem closed_104_25 : ClosedState 104 238 (0x100000000000000000000000000, 0x20007c1045001400000000000000000000) :=
(br 81
(k 6 18 0x708db16a192578a71320bd14e699660e337ccf0bd27c5d87098e22405e916648e11766f8db2e4384648bd1222844c8bb18e2346795617a5b8c302bcbd18e2d4709be5f8d5)
closed_104_24)

set_option maxHeartbeats 8000000 in
private theorem closed_104_26 : ClosedState 104 238 (0x100000000000000000000000000, 0x20007c1045001000000000000000000000) :=
(br 82
(k 6 19 0x5b8b33747088318629c649a633c6a838cb719e32c6b96a0e134cbd02b4d33846a95e1a64e86a9462645f8db)
closed_104_25)

set_option maxHeartbeats 8000000 in
private theorem closed_104_27 : ClosedState 104 238 (0x100000000000000000000000000, 0x20007c1045000000000000000000000000) :=
(br 84
(k 7 28 0x2fc658b30d32ac37c9b0e62e436c398b927c538c70658ce1e42f8890ea26c5c89f14e22c5f8a333c2fc870658770520fc4688910a15c5c85f12a6f8c716629c4388b1a62fc9d0cb16e22c4989913e1f4678384679be34c9d16621c6395a09d19613233cc916e6f8c71a6254af11e1763845588b16e2cc659aa1ba37c5188b17615c4786e8772ac5b8cf14e1aa578708b514e33c9f10e2fca10e1294618d7)
closed_104_26)

set_option maxHeartbeats 8000000 in
private theorem closed_104_28 : ClosedState 104 238 (0x100000000000000000000000000, 0x20007c1044000000000000000000000000) :=
(br 96
(k 6 17 0x14e6a8db16e32c638cf0cf2b42d46791e19e2b49b0d515a31c358cf284354528db28c2b4b30cb1aa294618752f430c3c88d1421d463932718df)
closed_104_27)

set_option maxHeartbeats 8000000 in
private theorem closed_104_29 : ClosedState 104 238 (0x100000000000000000000000000, 0x20007c1040000000000000000000000000) :=
(br 98
(k 7 31 0x36c54936224368bf1461c4488650fa1d4c910e2543b87b1aa2ec4789917a35c28c5d9422c44f8d318e0c724c3888911e2cc4b8a31622143e87713227c2dc5590e15a324558990b62dc6b8770fa1bca505b92e27c6b92a16a3246993a30c6a8bd38c538e1)
closed_104_28)

set_option maxHeartbeats 8000000 in
private theorem closed_104_30 : ClosedState 104 238 (0x100000000000000000000000000, 0x20007c1000000000000000000000000000) :=
(br 102
(k 7 25 0xc53846f87d18e2546989f0559c21945b8bb28c5f8548e11764d86f87715e2dc5d9320fe2ec618dd2841a67094a05499628c628ab10e30c698bb1ba7093a0cb37ca71821be196588a714a1be5086f9522d45591a0c1214384a114e31c37cb51522ac5b9222e43844e87d1362ec528af1b63044f8b71325e84289918a2dc5c8d30e12f41c26f8b72c45a8a514629c579122cc6b8e3)
closed_104_29)

set_option maxHeartbeats 8000000 in
private theorem closed_104_31 : ClosedState 104 238 (0x100000000000000000000000000, 0x20007c0000000000000000000000000000) :=
(br 108
(k 7 27 0xbf19a5b89d1a61c6568718568b926c4b8570ce33c468469061c64582447523c448719320bd37c7193a55832c5f8b737c7187d1ae33c5c8c72c4334698c706f9ba558d71724a825ce32d42dc568b50fa2e46d92605b9a622c4689313a3045a8db38ca50568b538cb30d70d31562d4569c6628608df15621c568b51662dc5f8cf28432c6d86389738c679460db1ba33c518ad1ae2dcdf2a45d8c3)
closed_104_30)

set_option maxHeartbeats 8000000 in
private theorem closed_104 : ClosedState 104 238 (0x100000000000000000000000000, 0x2000000000000000000000000000000000) :=
(br 118
closed_104_1
(br 117
closed_104_10
(br 116
closed_104_15
(br 115
(k 8 30 0x27c3789b14a23c4a86d1061ec678bf1ca2645c85992e13227c648bf16231ca90548b53948d1b6384cb0e518e2d418e588e5254368698b92243247f15e162528649222646d8bf1ae5b84e8a517e1f45a87f19e0658927293227c4689716e0921fc5f95236ca30e50c92a42dc9114a2744a8af1ba2fc678d729c1462cc4f8c912e35cd32f434c728c717a1722a4639622446b99a05a9a6394b70b51c2518419162743247095235c6694216e2844786712e1ec488a90d32944189915e28c678bf1c2558c505f8a31ca4f82fccb146174930fa37429c668b52ac4589105f8ea508698a90be2dc488bf15628c5788b172528990a716a1f45187114222c6993a19a5e8d718a608d5)
(br 114
closed_104_20
closed_104_31)))))
end Case104
namespace Case105
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 105 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 105 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 105 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 105 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 105 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_105_0 : ClosedState 105 238 (0x400200000000000000000000000000, 0x100004102881440a000000000000000000) :=
(br 94
(k 6 14 0x668cf1922ac3c8d71ba3146f8c30c32a41ba608c91f43046d8951ce35c9b0c11be2545a8791523146e8990ce33ca1)
(k 8 26 0x304e71d23142bc438b508e1bc6f8e324467839c718565386d8e9204314648b325435c648cf1c62cc6f95615e35c418b519e29c9f0c11922ec324ab0be1c43385586113a4389f0de35c678fa1e42bc6b8e319e4485d8cf0738565389f0c92ac448d71d21825a87923c16a324af1ce3049b02b08a3a42f85989d21c2bc7d071856538738a7204448cf0718db0ac2f8451d233c7391e26c1ce609561762bcc50f21d236cb528419a6f8e930c3043b8738aa29c192598d63a45586d8951d2324a10c527c3145a8ab1c6448558e91bc6b8648e31be4e86099e18a17c338e71821c43489b1ae33c7d0e91b6274678f20db3042bc7d0d2274678b50f235c8f0df1d26190a3741925086290a1ec4f8db1ce3746691619a35c4c8c51c6374678c10e710a2bc6195651816a678db284738b30b319e4288911a244314679462bc3a4c30e719a36c468831862bc6e93e35ca9))

set_option maxHeartbeats 8000000 in
private theorem closed_105_1 : ClosedState 105 238 (0x400200000000000000000000000000, 0x1000041028814408000000000000000000) :=
(br 73
(k 5 12 0x1c633c36c6297635c618dd0679d228c7388913a35c628dd186548bd)
closed_105_0)

set_option maxHeartbeats 8000000 in
private theorem closed_105_2 : ClosedState 105 238 (0x400200000000000000000000000000, 0x1000041028814400000000000000000000) :=
(br 75
(k 6 18 0xa133c73992608df1b615e628dd0b31ba36c9f0f224c2bc5989319e1e4871162a46b8e90ab1ce36c748df1ae314a3)
closed_105_1)

set_option maxHeartbeats 8000000 in
private theorem closed_105_3 : ClosedState 105 238 (0x400200000000000000000000000000, 0x1000040028814400000000000000000000) :=
(br 108
(k 3 7 0x19e2ecc11d22246e8e7)
closed_105_2)

set_option maxHeartbeats 8000000 in
private theorem closed_105_4 : ClosedState 105 238 (0x400200000000000000000000000000, 0x1000040028814000000000000000000000) :=
(br 82
(k 6 22 0xa116638c358791562d45e8609b214c7487499e1b233c7d0e923c3a48906798237c9b0679d2364598df1c64f8719521d22cc5e92a39c618dd)
closed_105_3)

set_option maxHeartbeats 8000000 in
private theorem closed_105_5 : ClosedState 105 238 (0x400200000000000000000000000000, 0x1000040028810000000000000000000000) :=
(br 86
(k 7 22 0x35c5d8cf0df1ba35c9b1021823647494a1be4f86b8c913e3e8c30df1d2418598c322437c6b8c324c2846e8c918635c8f1ce19e30c5d8dd1ae548678c31ce2cc9d0d71922444f89b1ba304b50e91ae18635c931ce2d48b0dd17a3a46f8d72543245285b11a1543c8a913a1f4448bd1222d4738dd26435c6f946176264518df1ce30ca7)
closed_105_4)

set_option maxHeartbeats 8000000 in
private theorem closed_105_6 : ClosedState 105 238 (0x400200000000000000000000000000, 0x1000040028800000000000000000000000) :=
(br 88
(k 6 22 0x3a48918a3040be519221fc718c910e274418950cd18a21c5a8d727c324628c31b65386f8c126c5d8748cd22c10e558d725c14e30c4a8c537c749421d235cad0c3294304d9)
closed_105_5)

set_option maxHeartbeats 8000000 in
private theorem closed_105_7 : ClosedState 105 238 (0x400200000000000000000000000000, 0x1000040028000000000000000000000000) :=
(br 95
(k 6 22 0x38c5089510a26c618718f60bb142748b11c62bc4089d10a26c6194a33c1b67495227c274529323745a8d90d91be3a45489916a1044087b1ba5686f9661d233c4d8b315e2b4a3)
closed_105_6)

set_option maxHeartbeats 8000000 in
private theorem closed_105_8 : ClosedState 105 238 (0x400200000000000000000000000000, 0x1000040020000000000000000000000000) :=
(br 99
(k 6 21 0x1d2364528e311239c0ba3a84911e1943985b16a30c748bf2b43646197a1821dc7184917e24c578c31d25187492a0d9374719322ac3646094e1d2458d70619ae294b1)
closed_105_7)

set_option maxHeartbeats 8000000 in
private theorem closed_105_9 : ClosedState 105 238 (0x400200000000000000000000000000, 0x1000040000000000000000000000000000) :=
(br 101
(k 7 26 0xe71ae2ec338bd0ea1ce2ac6b8731be31c228e31762f44e91e1ae2ec4e8df1ce4985e8f61fc3645e92e1ae1d44b8df0fa2ec608bd1ce4d84b8d91ce458738c51be364588588b52ac4d8bd244314718651be2c43a8bd1ae4f8498df03e8aa558c713a1fc314971362f4a30d716a24c5888317a314ad0d71ce5986c95e15a5f86f89913a2fc578e90bb2d43d8bd15a2cca1)
closed_105_8)

set_option maxHeartbeats 8000000 in
private theorem closed_105_10 : ClosedState 105 238 (0x100200000000000000000000000000, 0x10004400c0300500000000000000000000) :=
(br 91
(k 5 15 0x478a712230c6b96a12e39c348451122649d1460fa5584e8c723435c5a89d18e4a8db17e1ae758e1)
(k 8 23 0xd70c52c4268631ce06f1d4a91a230c2ac3e8c31ce35c4c8db1b22a4af0c518e1d46a9261aa36c618e726c0c51bc8712e2ac3c8cb1ce2441823a95236c254c71a2538e10990ea16c4e87b12e3046c8d10d92ac29c8512618a4d8638c513630cb11c25684c8c31361b24a89312219c354871ce2a4688a71c236cb50738d72d45386295a34439cc30fe1aa384b10619aa35c688b12ac8b0d912639c548990ea21417c7f05698e458d11b618e2bc7394e14e3546d90e1ae4d8e12343646086b8c52c43149b1261d44682bc499ae20cad0d91a224c4c84d0f232c738910fa3aca71c20a735c7389b1c230cb51b64f8708d70c527c688628d127436c628d12343146a93632c4c8a92fc1b2344b513a16c4d8eb1963845783846a96a438930ee0ad31c688a71023ac8d0c31aa2bc9515215a32cab0a936c5f91e18e36c628d10c129c4786b96a384314bf186354a3))

set_option maxHeartbeats 8000000 in
private theorem closed_105_11 : ClosedState 105 238 (0x100200000000000000000000000000, 0x10004400c0200500000000000000000000) :=
(br 92
(k 6 16 0x1362544789713a3ac738cb0e721c6b8990d72ac36c638cb12e3548b09d17e354a30d715a2fcb10d71b239cb7)
closed_105_10)

set_option maxHeartbeats 8000000 in
private theorem closed_105_12 : ClosedState 105 238 (0x100200000000000000000000000000, 0x10004400c0200400000000000000000000) :=
(br 80
(k 5 16 0x9511a39c39ca718627c4c87f0e73044d8af1c23ac5f8638e72b42dcdb)
closed_105_11)

set_option maxHeartbeats 8000000 in
private theorem closed_105_13 : ClosedState 105 238 (0x100200000000000000000000000000, 0x10004400c0200000000000000000000000) :=
(br 82
(k 6 20 0x1425f88d17224c738cb0a72d432c8913a17e548e1030c0d23c4e87d172234358bf08e39c758951c25b85a8d9092194408150fa25c4489313a2b4588c51c22fc6593e17e3846a9461961ce6c8ad182204ab)
closed_105_12)

set_option maxHeartbeats 8000000 in
private theorem closed_105_14 : ClosedState 105 238 (0x100200000000000000000000000000, 0x10004400c0000000000000000000000000) :=
(br 93
(k 7 18 0x2fc3f89915217e174471c22dc2dc738658bf2a44f8c11c2528891861ce3a8d10d913a27c4c86f1c236c6896a17e2746d8af1ce5082a4d51c23046895a0ad15e1fcd516a2dc608d12541fc5c8d911e2bc498ad09e184548811422fc6189f1c23049b)
closed_105_13)

set_option maxHeartbeats 8000000 in
private theorem closed_105_15 : ClosedState 105 238 (0x100200000000000000000000000000, 0x1000440080000000000000000000000000) :=
(br 102
(k 7 18 0x3444386d12a19c5787f10a3142bc9306297e4685d8c52ac3445d8c51aa528629461762744a8e714a1b48f09d1765b8688a515a1ec4c8670ea1b43c8851823546291211a1143a8a30522d45b8990fe1b42dc448930fe2ec5a88f29432c629562b49f)
closed_105_14)

set_option maxHeartbeats 8000000 in
private theorem closed_105_16 : ClosedState 105 238 (0x100200000000000000000000000000, 0x1000440000000000000000000000000000) :=
(br 103
(k 7 23 0x6109e1dc9b17e1744e86914a14a5087590615a354418c312e39c8f0bf28c4f88b18e18e3ac6187714239ca70bb15a1a44287710625c538a31d6304890c717e3043049b0e629428c6390e1423487f13e18e568891aa39c8d08514e2844e86518e27c758972bc26c4b8a50d62a46a8bf1862b4354890bf136469621261a45788319a2ecb70b116e29cdb)
closed_105_15)

set_option maxHeartbeats 8000000 in
private theorem closed_105_17 : ClosedState 105 238 (0x80200000000000000000000000000, 0x100054008a004500000000000000000000) :=
(br 90
(k 6 19 0x558a917226432c810cb1ec4986b93a16e3e8c107b17a3044e8d728c428468a9182334870bb27c4d86895e36c648e3)
(k 8 26 0x1c64e8718eb1b62646590a0ee3ac658991b64886d8831ae4083ac479a238c38caf29c3c835c659a236c890e32346a8df0e31923543ac668c91c62bca70f237c95021cc119238c4089729c3383a88d1aa38ca30c91963e86590a1261f4591b61c64c8648d51263446d922254578d72a415e3a8b71be20c4c89d1121d6468448a711a3c82dcd11522646f8cb1122746d9221964086f89d0d23d8688cb21c2bc4e92a38c6b9660cb2dc4387d15e2646d8b30f23242dc6684d0461f41c87919236c5994e38c6f93e1521ae4489f1322cc6f8e31b655835c4c8b9254718cb06f972598538b9196304378e31ae36c3e95227cbb0d10d13ac5d86490a38c6b8df19a458688b31d63343ac668c11aa518448b312a1ac5d8d72ac166688c91ae4f8df2f43344f8df1c632c38cbb1ae0519b6758bb2f42f46d8b32ac9b))

set_option maxHeartbeats 8000000 in
private theorem closed_105_18 : ClosedState 105 238 (0x80200000000000000000000000000, 0x100054000a004500000000000000000000) :=
(br 103
(k 4 9 0xb319227c3e8e316a2ac458eb)
closed_105_17)

set_option maxHeartbeats 8000000 in
private theorem closed_105_19 : ClosedState 105 238 (0x80200000000000000000000000000, 0x100054000a004400000000000000000000) :=
(br 80
(k 6 18 0x5b857132324608ab05e9a24489d19a19236c5994e1663248b1be0eb36c668c92e437cbb0c926c36cb51c61d6324cf)
closed_105_18)

set_option maxHeartbeats 8000000 in
private theorem closed_105_20 : ClosedState 105 238 (0x80200000000000000000000000000, 0x100054000a004000000000000000000000) :=
(br 82
(k 6 18 0x1963045b8c93444c89b0f233c6a8bb0c9254324718cf27c16e688c92846f86f8c92f417c4689d15e2ec6a85792a2f4759520ea2ecb9)
closed_105_19)

set_option maxHeartbeats 8000000 in
private theorem closed_105_21 : ClosedState 105 238 (0x80200000000000000000000000000, 0x100054000a000000000000000000000000) :=
(br 86
(k 6 19 0xcf15235c6086086311e2744485d16e234488d71aa5386794a2ac458538c91ae6586489b16e35c5e96619e508df)
closed_105_20)

set_option maxHeartbeats 8000000 in
private theorem closed_105_22 : ClosedState 105 238 (0x80200000000000000000000000000, 0x1000540008000000000000000000000000) :=
(br 97
(k 5 15 0xdb05c9be5e8c11ae2dc37c8b19a3242f44d8b915a204538c91b64a8850cd1b635ca914a19a558af)
closed_105_21)

set_option maxHeartbeats 8000000 in
private theorem closed_105_23 : ClosedState 105 238 (0x80200000000000000000000000000, 0x1000540000000000000000000000000000) :=
(br 99
(k 7 19 0x718b51921921543f91e20c2a45b8af28c558659161923449713630c5e8db0a51a22d43987d1262bc558eb1364a8758ab1a2186528719462044589b16a5086499e1460c21f49b0c92541f47591e25c1d65e9162a45786f13a32c324b52b4324438cb0d22845589d19e19e4d8831c63acb307196e1565687b1162044e8a310e24c8d)
closed_105_22)

set_option maxHeartbeats 8000000 in
private theorem closed_105_24 : ClosedState 105 238 (0x8200000000000000000000000000, 0x10005c0002006100000000000000000000) :=
(br 79
(k 6 18 0x628a511616e314a311a324668db0c91c23c8990e118a5986293618a6786890e23c2944a8c51ba5d85b8db1c23447196219232c6b8e319e344a7)
(k 8 23 0x6b8891c25e8d51c636c6789b1761c2428628cd1c6598dd0d11921926d85b11a2cc408cb1121924386d8e128c6a8e3176374af0b31c62fc668bd1ba4c8658af1c62cc678bb01b0aa1fc448bd2643c8dd19a09d2f4688871ba354a32e4264448910fe204368cd10e38c354b90bd2ec6e92a12619e5185311a25c4c87d15e2ec408dd1c62fc4a86488d11e19c44881176354678b31ba5c94a0c91aa5789310a1c6668a519e1a233cb907099e36cb3196538598cd10e384688e305997236c8d0e61c6388bb0db1c238c990d10ea36c6a93a26c344629121661c4448b910e17a518e31a24b8314b9166234448cd1c2204a50688db2bc488e11162f45292a58819a384a7192428bd1ba1c63749d0a3224324688dd1c24b8688a71b62c4668e12542c47194a1c236caf0af2ec1ba688e124cb7))

set_option maxHeartbeats 8000000 in
private theorem closed_105_25 : ClosedState 105 238 (0x8200000000000000000000000000, 0x10005c0002006000000000000000000000) :=
(br 80
(k 6 22 0x1c22bc3289918a1e4224708db28c4a89f19a1ec718dd06293e1ec6e8e3294478910dd1c65c8930c5172374bb07b172374719661a236cb70a519a28c15c628da2544e8b10933844c8b91662dcbd)
closed_105_24)

set_option maxHeartbeats 8000000 in
private theorem closed_105_26 : ClosedState 105 238 (0x8200000000000000000000000000, 0x10005c0002004000000000000000000000) :=
(br 85
(k 7 22 0x33c688678811a235c388c21a22dc8b0cb19e428950cf1a24b8af0689222ec4a8b714a33c6a91219a354870cb1ae4e85e89516e2e4669420d52e4668a11c632cb11b61ae354498cb0e31aa5889d19e36ca70cd1222845e8d7196374b30668b33546d8d71ba4c8658d526c1ba658b310a11c6b8450ca254578891161c44c8bb1b633c9f)
closed_105_25)

set_option maxHeartbeats 8000000 in
private theorem closed_105_27 : ClosedState 105 238 (0x8200000000000000000000000000, 0x10005c0002000000000000000000000000) :=
(br 86
(k 6 19 0x2cc419c2314648791723442cc628b719e4e8648c526433c629123741a25e8af1ae374a30bd2ac2ac6e93615e2c4558dd1a24f8648b11a22cccd0dd24c344238ab166374a1)
closed_105_26)

set_option maxHeartbeats 8000000 in
private theorem closed_105_28 : ClosedState 105 238 (0x8200000000000000000000000000, 0x10005c0000000000000000000000000000) :=
(br 97
(k 7 26 0xbf1aa20c5697a0bf1723548b0fe2443d87510626c5690a35c2c44d8911021bc1a8d50d21d4418650e235c970bf0b21d44189b1762b4951b624c5b8cd0b91ae36c8f0ad2bc2ec5b87512626c6d89519a2b4a10d52ac6e8334991924f8cf)
closed_105_27)

set_option maxHeartbeats 8000000 in
private theorem closed_105_29 : ClosedState 105 238 (0x200000000000000000000000000, 0x10005ca0d6242980000000000000000000) :=
(br 88
(k 6 14 0x384931661b2354b906b9c6354b70eb1c6448718b70d22446092e04992a758e31021c45c90e344354639460d938c6587597e5286a8e319624c6b8d12a42dc6587094a18e518bd1aa1d64c86892e364af05c9d63649b)
(k 8 24 0x2746a9c6374758c70bd254b710205b9ae374e317a254408d51b25c8d109909d1ae6e85e88f0e21cc338990ea1ec438c71c6364950b72442dc89172344b306096620c6b87597a1f49b0658893043c8851a21d6478b90eb2f46a9461ba1b231c758951465b86e8eb2cc31c4d889106364bd0eb17a2442f4b31aa5f94a10a24c658658d528c28cbd0dd2445f85b9a235ca90eb18e1d60ec2d85f0de204478d72243ac8316612e19c4088f1662444a8bf1ae344a90eb18e2fcc106b97a354598d116e46816e658d73ac930a90f62f45c8931ae2cc990bf16631c6094a0d73ac708b31164d8708d118e35c6a9465680ad344eb1ba5e8759aa17a5483acd51c24687d0eb1c232c990eb0d52e43e899106374428e109135c5e85e946344b70951322cc6a88d152438384d11ba2cc468d51321ba4a8708d125c3846895203f946264eb1c25e94a364af))

set_option maxHeartbeats 8000000 in
private theorem closed_105_30 : ClosedState 105 238 (0x200000000000000000000000000, 0x10005ca0d6202980000000000000000000) :=
(br 90
(k 6 21 0x910dd2fc638870e32e43043d8b3172364950639c64d82dcd10d11ba5f87510e2e45e8d528c31c5f9522b40e12dc5188310a17c2b86511211c1e8671322443a9c6354639621a26b8cb)
closed_105_29)

set_option maxHeartbeats 8000000 in
private theorem closed_105_31 : ClosedState 105 238 (0x200000000000000000000000000, 0x10005ca0d2202980000000000000000000) :=
(br 98
(k 7 18 0x38c4e8c11b231c5f8354eb2f4688d706a8931821d42e8391727588317e32c68962028cc138c6e92632c488b306a9d6578659723645e94a1d62a44e8bd1b21645f8911ae45810e5f8d71721d44a89b1622a46e8cb0de354e32640a93546b9d6568b5)
closed_105_30)

set_option maxHeartbeats 8000000 in
private theorem closed_105_32 : ClosedState 105 238 (0x200000000000000000000000000, 0x10005ca0c2202980000000000000000000) :=
(br 100
(k 7 20 0xe22b44689517a344708759660d13ac4289116a3647191617a32c6a9463142146c89d196314708b521c18e758b5162314598871aa5c8344c72943ac6c93210e4d8718d713a1444888d1722944d8c51021d6518771661ae588c11a24b8354b71ae31c5e8e123c0810de1dc639a23544c89b11a32c438b73acaf)
closed_105_31)

set_option maxHeartbeats 8000000 in
private theorem closed_105_33 : ClosedState 105 238 (0x200000000000000000000000000, 0x10005ca0c2202900000000000000000000) :=
(br 79
(k 8 22 0x4c8638d717e5487f0659d619609c2988f1462fca913235cbd13609d17e35c689d60cb3ac70897146184338bf1ae548990e126cad06b9d63844c87597a26c3b96216e3846387597a264c90bd13217a5188d1021c22f4318812b4384d10cb1a235ca90eb3241ba384c721caf0bf18e1cc1f87f0da2545686895e2f46494a1c61ae324689d6264b30b717a16e2fc588870e2344eb14a31cc102a4cb10a324499c66282dc658c718a718e115a20417e7196221c38cb30e1294609b20d9384b5)
closed_105_32)

set_option maxHeartbeats 8000000 in
private theorem closed_105_34 : ClosedState 105 238 (0x200000000000000000000000000, 0x10005ca0c2202800000000000000000000) :=
(br 80
(k 7 20 0x6e88b1223845f831c689ba5683847198e2fc438cb2d41963645a8dd38c7598a1961125689b0fe2fc468d918a254af0dd1c22445688d28c1c22d44593e254438a31822fca913a13a2a45a8870e131c3b8a317e1fc608951b2344b70708d13ac478c10e12d43ac9d1463142dc2b8810c5064298771162745f8b512223c608a32a44d97a0cb3ac3b8e11b22544d8b72c43ac718b10dd1d6528b517e2546c9721c62dcc9)
closed_105_33)

set_option maxHeartbeats 8000000 in
private theorem closed_105_35 : ClosedState 105 238 (0x200000000000000000000000000, 0x10005ca0c2202000000000000000000000) :=
(br 83
(k 7 23 0x16a192354b90639aa2646c8791c2498cb0eb3142d42c89d0f220c488cb18a5286297e0c12d46b8eb3441723244e8e110e7188b18a508708d513a09c298550d61fc468b31b23ac6b86a9720fa498708d528c35438cbf0ce2c4348990f21d4598c92541b2718eb294688a12dc1c61943e8891a26b8e117e1dc648cb1421c65283642f9ae598b518a4f86a8d717e25cad)
closed_105_34)

set_option maxHeartbeats 8000000 in
private theorem closed_105_36 : ClosedState 105 238 (0x200000000000000000000000000, 0x10005ca0c2200000000000000000000000) :=
(br 85
(k 7 21 0x1ae2f438c8b16a0eb35c5e8cb1ba628438eb3541ae7592a06290a2bc5e8d13ac5a8cb3241a2324629c6528758dd1ae314579320c91ae758dd2cc1ae7598e0d11ba2dc479d6568324eb3041966487918e3745687590e1c66b89526c192314e33643ac718c51361d6568c928435c6c9621d638c38cb51ae1c63243e96e1c63248f1421745694e196314638759461d657835c6e9c63aca91822d49f)
closed_105_35)

set_option maxHeartbeats 8000000 in
private theorem closed_105 : ClosedState 105 238 (0x200000000000000000000000000, 0x1000000000000000000000000000000000) :=
(br 114
(k 0 0 0x0)
(br 118
closed_105_9
(br 116
closed_105_16
(br 115
closed_105_23
(br 111
closed_105_28
(br 109
(k 7 22 0x6c8d11ba5f8bd15e1825888119209d3acb912226c6a82f4b70eb2e44589b2841c26e8cf16e11a21c329422245889718e18631c588bd26c5c8d528c1a22fceb1c20bd2dc851161d46485f8bd2845c8a31222044d95208712e31c5b9d63849905e9d638457881136264304870f22245c8c919e3546696616e31c4c8c3166344648d529c16e304eb2ac5d8c5)
(br 103
(k 8 26 0x1c61525f8d904e9062a46196216e354498a119a4586c8dd1d64686b0b115e3ac508c31ba38c9b0708dd2dc6092e09b354790eb31c364718a10f21c4358811361c65886e98e0e32fcc11863ac5c90e16e304a50eb1c6274468750e31d62fcb714231c3c8d929c15e7196a16e3545a8c71122a4608bd23c2dc668c31121c45285e8e32c44682d4e330438c8715231c3ac8f0dd09a2243f88d1824b8a706e9c62f4af102354a30d51623646695606738c7086a95e364468b917a59818271942364598a517a2bc5c8c53240eb2fcc11c63145993e1822dc6e9760a51b44085918618c4789f1aa364648c10d925c4e88517e1b25385b8a72a4ad)
(br 102
(k 5 22 0x1dc658a50ea21c4c87d162354498b70bf2a4648a70d125424c5d8bd1a24488d0bf26c2fca11ba708e3)
(br 97
(k 7 18 0x3ac6885e9461d6588950e117a1d6588759325687589313a3546b8d92fc1ae709360639267594a0dd3acc505f9d6364a705f9d6548ab0d51ba0bd2b4990dd244438b117e1d6538c51561c23449712a2a46c95e1c22fc4c87594e2ac568bd1361d6548b51761d6578a518a4f85a8bd1822e4628d92841ecc9)
(br 93
(k 6 18 0xb527c4c87105e95a3449714a15e2fc6b9261825b8324c514e21c598910c62bc314bf1122c46b86b96e3844f85b8c916a3644f956718dd)
closed_105_36))))))))))
end Case105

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro p hlo hhi r hrp h3 h16 hx
  have hp : p = 99 ∨ p = 100 ∨ p = 101 ∨ p = 102 ∨ p = 103 ∨ p = 104 ∨ p = 105 ∨ p = 106 := by omega
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact solve_one 98 (by decide) (by simpa [Nat.shiftLeft_eq] using Case98.closed_98) r hrp h3 h16 hx
  · exact solve_one 99 (by decide) (by simpa [Nat.shiftLeft_eq] using Case99.closed_99) r hrp h3 h16 hx
  · exact solve_one 100 (by decide) (by simpa [Nat.shiftLeft_eq] using Case100.closed_100) r hrp h3 h16 hx
  · exact solve_one 101 (by decide) (by simpa [Nat.shiftLeft_eq] using Case101.closed_101) r hrp h3 h16 hx
  · exact solve_one 102 (by decide) (by simpa [Nat.shiftLeft_eq] using Case102.closed_102) r hrp h3 h16 hx
  · exact solve_one 103 (by decide) (by simpa [Nat.shiftLeft_eq] using Case103.closed_103) r hrp h3 h16 hx
  · exact solve_one 104 (by decide) (by simpa [Nat.shiftLeft_eq] using Case104.closed_104) r hrp h3 h16 hx
  · exact solve_one 105 (by decide) (by simpa [Nat.shiftLeft_eq] using Case105.closed_105) r hrp h3 h16 hx

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2.result
