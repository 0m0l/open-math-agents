import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Proof of Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2
-- Credit: @GusEllerm

/-
Branching certificate for Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2 (single unequal reflection pair at p ∈ [14, 16]).
Lane-parallel bitmask unit-propagation engine with mirror folding adapted from merged
Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2

def F0 (P0 : Nat) : Nat :=
  match P0 with
  | 13 => 0x3ffeffffffffffffffffffffffffffffffffffffffffffffffffffffdfff
  | 14 => 0x3fff7fffffffffffffffffffffffffffffffffffffffffffffffffffbfff
  | 15 => 0x3fffbfffffffffffffffffffffffffffffffffffffffffffffffffff7fff
  | _ => 0

def Sym (P0 N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ ∀ x, x < 238 → x ≠ P0 → x ≠ 237 - P0 → c x = c (237 - x)

private lemma F0_lt {P0 : Nat} (hP : P0 < 119) : F0 P0 < 2 ^ 560 := by
  have h240 : F0 P0 < 2 ^ 240 := by
    unfold F0
    split <;> norm_num
  exact lt_trans h240 (Nat.pow_lt_pow_right (by decide) (by decide))

private lemma F0_ok {P0 x : Nat} (hP : P0 < 119) (hx : x < 238) (h : (F0 P0).testBit x = true) :
    x ≠ P0 ∧ x ≠ 237 - P0 := by
  unfold F0 at h
  split at h
  · have hall : ∀ y : Fin 238, (0x3ffeffffffffffffffffffffffffffffffffffffffffffffffffffffdfff : Nat).testBit y.val = true → y.val ≠ 13 ∧ y.val ≠ 224 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · have hall : ∀ y : Fin 238, (0x3fff7fffffffffffffffffffffffffffffffffffffffffffffffffffbfff : Nat).testBit y.val = true → y.val ≠ 14 ∧ y.val ≠ 223 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · have hall : ∀ y : Fin 238, (0x3fffbfffffffffffffffffffffffffffffffffffffffffffffffffff7fff : Nat).testBit y.val = true → y.val ≠ 15 ∧ y.val ≠ 222 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · simp at h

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




namespace Case13
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 13 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 13 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 13 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 13 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 13 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_13_0 : ClosedState 13 238 (0x440000000000000000000000002000, 0x100000000000000000000000000000000000000000000000000000000) :=
(br 72
(k 5 14 0x12e3444c8a716e274528c71822ac6c8af0830ca3044b8d90618f2558c7132658cf)
(k 8 29 0xab1023047087b17632c2ac871060cf24c5e8cb23c33c9b14e1726285c8a734432cc30e11865b84e85597226c6b8df1aa3145e9462cc2f4678930d519e4d85c91e1063845c9663146b9521723447085c9522dc468bb16630caf05f16e30c30c810f22d424cb92b4364708ab0ee2bc384bf16a172384c5176324950c912618e5c8b719e4c8548c518e2c45d85c8ab12a2b4679b232c4c8d71a23248b0871561e4588b91b22fc33c5c9662f46194a1a230c498ab19e1aa2ac7097212633c5b932324344518b916e578a70d912e2e4538c71aa568659820cf3645789d132344609521822e4c51f4384608bf1663242bcc31ae314cd0d517e3344d8870418f621caf1723647086c8e11a25b8578bf1266585c98a0df16e578d717e5482fccb1b2324cf15a07912e5d8d930426c7097a508598811be2645b8d719a30c6486197a2bc364a50c13146886f8d718633ca90932fc9f))
set_option maxHeartbeats 8000000 in
private theorem closed_13_1 : ClosedState 13 238 (0x401000000000000000000000002000, 0x1000000000000000000000000000d0040040000000000000000000000) :=
(br 73
(k 6 17 0x6331c13a5c8a70e631cbf0be2cc33c6e8b914631c8716e37c31c5f9361d2698588749725585989b18e374bb0b916637ca50ab19e29c3a88915a2cc1f4569162ecc9)
(k 8 25 0x2e44929c518df1aa1ba2e4678d510e2b4698a72fc056518ad0f234c5391610e1bc6387b1022443a8831463a4688dd25c25c5f86f14e1ec688dd2c40ea31c5f8d52e46983548b2c46e8df26c37c5c8771ba33c5f84a9a60e23742a8c71822541c90e172254588df26c2c4972ac2b45389b0fa2c41a8dd1aa25c4a93e19e3544c8dd12220c688a718237c748952842b46f8b90df28c4d8e92f417a304748770e92344d8b92ac2e4970e92c43044b93e2846e94a17220c508cf0a6354518bf0bf2b4288568fa3a434c558df18e14ca50d326c4f9660a31362c4678971be3389d11627c598d50bf284749520e909b2444c89d0f6558710fa2c42cc7494233c5385d15a14e344bf14627c5496e0b729c3e8d51122b46e8951be2fc2246e9361a62fc6e91615222c538bf1365985f8dd0ea2cc4d8952acc909f16e30425c3287711a528d11921ec638ab19e374bb))
set_option maxHeartbeats 8000000 in
private theorem closed_13_2 : ClosedState 13 238 (0x401000000000000000000000002000, 0x1000000000000000000000000000d0000040000000000000000000000) :=
(br 102
(k 5 10 0x16e3245f87f0bf16e2949314216e538b30bf1664f8bb)
closed_13_1)
set_option maxHeartbeats 8000000 in
private theorem closed_13_3 : ClosedState 13 238 (0x401000000000000000000000002000, 0x1000000000000000000000000000d0000000000000000000000000000) :=
(br 90
(k 6 15 0x5895629c648e90e924c274609461463a49b0a71d226c5293e33433c6e976176374448c12b41aa3a49d25c2ec6e8811364a8a9)
closed_13_2)
set_option maxHeartbeats 8000000 in
private theorem closed_13_4 : ClosedState 13 238 (0x401000000000000000000000002000, 0x100000000000000000000000000050000000000000000000000000000) :=
(br 115
(k 0 0 0x0)
closed_13_3)
set_option maxHeartbeats 8000000 in
private theorem closed_13_5 : ClosedState 13 238 (0x400000000008000000000000002000, 0x100000000000000000000000000051100000000000000000000000000) :=
(br 95
(k 6 19 0x31c6f92632c4086594222437cb90d32bc4d83a4d31be2c45c9522d426ccd0e9172518628b538c334678db18a2d4718b12ec2c4dd0a918a374638bb11a38c6989f2cc37cb7)
(k 8 24 0xcf1b61b65587393e28c548dd0b90c128c4089314a2ac448d51ba2c4c703c98a0db194438dd304468304870f22aca518e2042b43a89110236c5386d284304478692a4589a61962b4308a11222746d8a335c1d44189f1462946d8d318a2a434cad1ae6f82acc107192227c7917235c5a8db2bc0792b45186b34c2b4679961a66285c94a27c6b82a4d3172498569ba1be588a706b912374628a317255815c549a628c559821565a86095e5e8608d518e37c7199a15e1524689b1ba1ce2bc6e93e2746b8b909315e2842683513628c6f8e33343544f89319635cad0ad19635c2a8611be2ac498c50da2e47397a5982c4c71a62b46a8db0d72a4244771822f4668698cd1aa578304cd18e2b4b31ba7486f8cd16631c5e89319e1225585e94609b334e91ce32cb70718e713e608b71961b627c3c8b134c498e91361ce518608b12ac6b8cf0588cf34c6b95a2d46384f966374bb))
set_option maxHeartbeats 8000000 in
private theorem closed_13_6 : ClosedState 13 238 (0x400000000008000000000000002000, 0x100000000000000000000000000051000000000000000000000000000) :=
(br 104
(k 0 0 0x0)
closed_13_5)
set_option maxHeartbeats 8000000 in
private theorem closed_13_7 : ClosedState 13 238 (0x400000000002000000000000002000, 0x100000000000000000000000000051000000088000000000000000000) :=
(br 110
(k 4 10 0x1465c8a9136204558518ab15e1fc369a6354748e7)
(k 8 25 0x6388d0fa30c6d8e332c18e6f8b1354678a30df1c62c4598cb2b435c5f9720e331c6f8739a616234cc30df1c61125f9061c626c5c95a0ad34c638d51562c43c8df29c6d96a0c334c598b91b62c47199a1be2d47388b0cd1664d8cf0b931c588408550ea39c638b134c34cdb1ae5486a8b91522cc5f8d31ae3346d95e1a637c6d8ad0f631c558af16614235c4e8a51b61e4c319a5d86687b11e1e436c599be1b634ca91761be5798a14e0da2686f0a121c3347d0d52e47386f8d51521bc738f61c4588d71162b44c8b309d2fc628bb15633c7199218e3243245999a0aa334a91aa5b8628791761ae548a30bf2e46a8638d51b65a8c90bf17634c34c5d8f62843144794a2cccd0b71aa2d4458ab176314288d71b6579d219e11e0bc6f8cf34c224678f21543344d8871ae36ca517219e2e4c70a338c21c6d95e1b63a45c8b11c6558578b91ae628b30791566486f8cd2dcbd))
set_option maxHeartbeats 8000000 in
private theorem closed_13_8 : ClosedState 13 238 (0x400000000000000000000000002000, 0x10000000000000000000000000015180000a68a414000000000000000) :=
(br 105
(k 7 17 0x6e8cf1662244c86192a2d41825990e1762a45a8950679422d4c323c10e598c31ba33c8b0a112a2d4628ad19e30c264891b6538478b310e2a42a87316a2546e8a726c122314c11be718b117e1822d45386b12a26c458b117e638568b518e224628bd13623ccb)
(k 8 21 0x274569ce3445e8a132c6782d4a73245d8689aa36c6e9820b91522d48714e30c30c688b923c678d51ba13230c3588f1ba132608d519e1322e4b114e458588992ecc70c3176244688991c666865821c58986508bd18e264628db0cb0c3284378991b64e8890750de314638831b63344c8a923c5385099218e5d9be0d1192738bd073982508df1b633437cbf0a107319a23c9d1ba618cb0dd33cb70478c90aa2445f88937c0b538c911a23745c8a917e354c70db18631c688bb17238ccd19e4d82e4628df3042848b15a30c37c9b1c62fc19a5093a374678c71ce1ce4a873976182659660658ce22c4e8b917a3545898e15a1843b8c518e2e4448cf30432c5f8bd106172488c905898638c8b1762cc4486496e314df0274a11ce618b91662dc608771a21825d8e33347b))
set_option maxHeartbeats 8000000 in
private theorem closed_13_9 : ClosedState 13 238 (0x400000000000000000000000002000, 0x10000000000000000000000000005180000a68a414000000000000000) :=
(br 116
(k 5 9 0x2d4c70b93042f46399a36c2ecbf05394232c2a45a91e334d30679a616e668d51664d8dd)
closed_13_8)
set_option maxHeartbeats 8000000 in
private theorem closed_13_10 : ClosedState 13 238 (0x400000000000000000000000002000, 0x10000000000000000000000000005180000268a414000000000000000) :=
(br 87
(k 7 18 0x344d51be0c337c668dd284608910d51be3047b0df1a24d86e8669423144489d1c62fc4a8df1ce5986f8c12ec698cb0c7122254658d31ba14e608619527484887b19226c598d317237cbd06898e122314c117a37c39c9d09d334b70cb1be30c5b8e31822f4db)
closed_13_9)
set_option maxHeartbeats 8000000 in
private theorem closed_13_11 : ClosedState 13 238 (0x400000000000000000000000002000, 0x10000000000000000000000000005180000268a410000000000000000) :=
(br 62
(k 7 19 0x192344748db05b98626c688b91823a47199a09b1a27398e18219a3244d96e1867495e16e1947389b15a3444a87508f2c4618c71ba5d81ba334c1284578e71765982645898e5f8588b717e2ec6e8d51926287399e0a1304cb06f1d236c628af0be1ce5d8dd0b131c4d84399618e2b4cf0a92fcd3)
closed_13_10)
set_option maxHeartbeats 8000000 in
private theorem closed_13_12 : ClosedState 13 238 (0x400000000000000000000000002000, 0x10000000000000000000000000005180000068a410000000000000000) :=
(br 85
(k 7 22 0x488dd16632c4c88f1be3546d8b930439c6d8b70db37c638f21ce458e30608df32c9d07498230c6d8e317237c6a86f93a57830cb110e2545c89908318e30c791c61c6738db2d41f44498a1d26487189111631c748951b60db17cbd18a2cc648c30c92bc6e9a61ce3146e8b50ee2c45f8c72ec32ccf)
closed_13_11)
set_option maxHeartbeats 8000000 in
private theorem closed_13_13 : ClosedState 13 238 (0x400000000000000000000000002000, 0x10000000000000000000000000005180000068a400000000000000000) :=
(br 64
(k 7 20 0x548c7122264568b10ce26c6897a0549be6184d9a6344a106f8d32ac508c30c31aa5a89d07516a3548b32c196698c73a41ba698c72fc32c5f8ab3141363145c8cb1566f8c7122344608d30c91aa748688e92f4af0ad1be3a45f96616634c508771922d46a8c51c6668458c51aa24434c9d19a2e46885c8cd1a2578e336c1d2698951b622ccf)
closed_13_12)
set_option maxHeartbeats 8000000 in
private theorem closed_13_14 : ClosedState 13 238 (0x400000000000000000000000002000, 0x10000000000000000000000000005100000068a400000000000000000) :=
(br 107
(k 7 23 0xbd166334629a619c618669361a6588a11723a465834cab0ab20c4d8c32d42e4668c91d22cc6e8fe1be3346993a0df2f46588f136274c709d18e32c698ab1ba2ccbb0cd36c31cd10e91a6314638b91962ec6d8e70911d23145e89d0ea36c258b92acaf0b5122204688dd18e2ac62868869142578db19a458cf)
closed_13_13)
set_option maxHeartbeats 8000000 in
private theorem closed_13_15 : ClosedState 13 238 (0x400000000000000000000000002000, 0x10000000000000000000000000005100000068a000000000000000000) :=
(br 70
(k 7 18 0x738e313616c4c829c5b8b319a508cb37c37cbb0398d51666f8c91a22ec7f0b93045581866489537c668618e316632cd51ce1c65b8ab1825782b4cb0ad19a738af1563542e4c131c26c5f89514e2ac6886696e0b73346095232c618db3a414e668ab1722fc578c91aa62830cbb18a6782ec438b313629ca10a718a578e70e731c304ab34c30c3f8ab1b63a45c8c715e31437ccb19e344d7)
closed_13_14)
set_option maxHeartbeats 8000000 in
private theorem closed_13_16 : ClosedState 13 238 (0x400000000000000000000000002000, 0x10000000000000000000000000005100000028a000000000000000000) :=
(br 82
(k 8 22 0x1562cc3d8cb2bc3348b0cd24415e669861362ac658bd1863c8b90344cd2bc6f8b92746e8618fe0bf1ae658af11a244718bd31c284284458cd37c32cc72c438ce705788f22437c8d0a626c638bf1c618a2fc638892c4558c31ce374d30bd08f34c6b8db1ba74834cb11861cc668c71663a4558991ba5d839c509162c4668718e7122234628ab196578559a61fc3344c8e719634cbb18e2e4748df3041d2608b91aa3745e8c733c39c32c5c9561cc698e30b926c6e8c31aa1ba588718b11365f86f97633434c5d9d236cb5)
closed_13_15)
set_option maxHeartbeats 8000000 in
private theorem closed_13_17 : ClosedState 13 238 (0x180000000000000000000000002000, 0x100000000000000000000000000410000000180008000000000000000) :=
(br 82
(k 5 12 0xb917a35c1b4d519e19e344850bb2742ecb51c62c4628c9)
(k 8 32 0x34ccb2ac6a8a317e38c618bd182174648354619521f46490615234c669161c6344608c51924882f86d0f61a4458831c6304518bf1ae3546492619630c648bd1824a8658a317e5d834c5d8c12a4b90639a622c618c10c13345e8d125c2f4cf0cd19624c4587d1863245f8ab1a238c629361aa344698c1274344648b917a38c5d89d2dc38c628c712e1923d8a90bb2f42f4d713a5a863966030c67116468c516a11223c7d0a633c4e98e35c719620c323c23489106254698d719e08318a638d719e38cb10b118a6a86b89527438cbb0c916238c9b0d719e2c497166182314bf2bc1926386d0ea24c6a8d712e334698cf1622cc2cc638d72d419a249362e435c719522fc5e95a19a34c254a90cf1dc6b85b9a2354598bf1622b4719321921921bcc70ea2ec4e88d13226c6a8cd1ae3446985899e0c915e2d4c72cc324588c30ea1bc468d71a65686097e32c8506a8c134c7185e9763242ecb9166314a7))
set_option maxHeartbeats 8000000 in
private theorem closed_13_18 : ClosedState 13 238 (0x180000000000000000000000002000, 0x100000000000000000000000000410000000180000000000000000000) :=
(br 63
(k 6 16 0x1820d3176528ad1524587716e3341364c8d717a3445b88f17e308688cf2742dccb1621961b4428bf1822b44a98e19a628c9)
closed_13_17)
set_option maxHeartbeats 8000000 in
private theorem closed_13_19 : ClosedState 13 238 (0x180000000000000000000000002000, 0x100000000000000000000000000410000000080000000000000000000) :=
(br 80
(k 6 16 0xc919a1c65d85d8cd22c5f85e9ae3542ec9d0ea116344d30d51865486995a1522543e8d30fe17c5d8bf31c2345d96618e5b8214c30fe2b4b1)
closed_13_18)
set_option maxHeartbeats 8000000 in
private theorem closed_13_20 : ClosedState 13 238 (0x180000000000000000000000002000, 0x100000000000000000000000000410000000000000000000000000000) :=
(br 79
(k 6 20 0x6f14a1ac2947f12e2744986896e35c578e318e2c434c638d12d432c4e8a50c22d4c517e0bf3445a8c518e24c668d33042f43f87d11a3546294e1a6176538390de35c5b88f1c631c588d519a508b3)
closed_13_19)
set_option maxHeartbeats 8000000 in
private theorem closed_13_21 : ClosedState 13 238 (0x100000000080000000000000002000, 0x1000000000000000000000000004b000c000000000000000000000000) :=
(br 96
(k 6 17 0x3f8bd35c6f1a62c40a86505f12e15c578652041c89307f17624c588650d622c6c8a117a528771ca083294408571d62bcc302f9ae2ec6186194234c6786995a2cc294bf29c3445e8711d629c498d31b62c4b5)
(k 8 20 0xdd2ec578a10cd1ba32c4b96635c5887597e1ae2fc4e8b311a678418cb17e3746b8970bb19635c7f0dd1ae578419b25e8334cf17e5683f8d71961943a897132244418cf17661832ccd1d62b432c8517a35cd10bf12e2ac618af1261c415c6b9061bc658bb1b6364d304793a2ec3a8930dd2c45f8db0eb19a598a10bf1361443691a1ba5e8d12dc1265f86897a364598d71aa5186b8689d604f1a46e9762fc6987d15a1d66a8cf16653833c328cb2c44489305f93a1fc4489319e668d71ba08b2dc588a10921cc468d319a6c83c8d91ba1ec619661ba5d8db0d92f4334d52942dc3f8d110217e538478972f42eca50bf28c6c8679861ba30c4d9662ac2f4af0d517a29c6e95a3ace50dd0dd30c3e8a50f6244578b11a614a23cd70d9176354a30c33ac6882f89914a134418e51ba35c688c32cc6d8344b318634c6d8d72b4344758b31b63745b8d529cb5))
set_option maxHeartbeats 8000000 in
private theorem closed_13_22 : ClosedState 13 238 (0x100000000080000000000000002000, 0x1000000000000000000000000004b0004000000000000000000000000) :=
(br 99
(k 6 18 0xcb0c61141c8db1021ac32c7f0bf19624c8d0b52dc2dcc30cd12632c618d916234c5b94217e32cbb0d91aa3ac488bb16a538a30758fe30c5b9ca1ae29c5889d3042c44c8cd1d636ccf)
closed_13_21)
set_option maxHeartbeats 8000000 in
private theorem closed_13_23 : ClosedState 13 238 (0x100000000080000000000000002000, 0x1000000000000000000000000004b0000000000000000000000000000) :=
(br 98
(k 6 19 0x214658d914e2f44587f02748132c6a95e2b4334364af17e26cb30d924c2cc6e96e15e32c308d931c5883a9a60450de17c5f8d1126668830cb34ca50d515e2f4598c316e5185888f13a31cb50bf1662bc638a716a2c4c1)
closed_13_22)
set_option maxHeartbeats 8000000 in
private theorem closed_13_24 : ClosedState 13 238 (0x100000000100000000000000002000, 0x1000000000000000000000000004b0000000080000000000000000000) :=
(br 86
(k 6 16 0xd119a3b881132324478750eb15e6a84088d0761bc67833c0d2642687517663834cc71d6354b11b2374354bd0c7162344579ae1262ece5)
(k 8 23 0xd50fe2144e8c91ca1d6394648dd32c3246d93609533c7287514a374bb0db1d6354a30a51aa1525e8528d519a3447b1261a2518992fc19636ca91462f44d8bb1a22946e8991925b8d70e51d61cc498db1ae2dcb10dd0813944a88f0dd1925b8bf1ae0c9394758d72c43345f9aa5786e8b70cd28c2b8d506693a5f82b8dd12a578d72cc3944e88d1522c46d8bb1aa3346e9b219e394648d71a21ca35cbd08b0fe3446b94a6083446a8dd3942fc59893304234d919e5383e8b10b11ca5b8851aa22c1ae5889117e1bc648fe1722c4598bf26412a354c917e2e46b94e12229c4c8e532c5d8678d52a42a46a84b0d61bc2b83f19e668334673642fc6b982638678bf18e2545784091e2a44d8cb14616e688cd0bf3046d8e534c106458a716e1cc698d10c72145f8af0eb244518cb19235c6c8638bf1ae5486397619e35cc10bb2f4c3))
set_option maxHeartbeats 8000000 in
private theorem closed_13_25 : ClosedState 13 238 (0x100000000000000000000000002000, 0x1000000000000000000000000004b0b80000f80d02000000000000000) :=
(br 88
(k 7 17 0xc717e628c31b216a364758bf1862645e8c506396a1d45e8c522c4999612e22c418b51961dc6c85f93a30c9b0db19631cb90eb1ca31cc909b18631c6495a0fe314638c915a12e4d8bf0bf30cb30c713a2cc3649717e18e6284e8811b225caf19236cb7)
(k 8 21 0x12a4b97636c6e8bd0971b63745586d98a3349b0dd1ca354811063242ec1324b8510da3245d88117a2a4759ca2e42f4dd18a65832c7f1d61524b8bb0dd26c648d530c1724c8d516a24c628cb31c0eb2ac6d93a25c658668ee2f404e668ad1aa3745e93218a6182f4e505f3ac6189919a3145d9361362f466897172264932fc3744e8951223ac2f45d84c8bd15c7708b0f21f45a89d12a3ac3acbb1b61d6628dd26c31c6685e9366483ac450fa17c6e8c512618a4897e18e374c32dc1b63549b0c9314314eb0dd1b63e8374bd1923345a8c52b43ac314b7182334810c920c6386a8e5192244c309d1b63545e8970a918a4d8c32fc394758c717e17e408db32c6c95e1561ba4b84d8fe304408db192172334d50773142e4c70668569924988118a274658771b6578658992dc3647298609d2bc728c12fcb3))
set_option maxHeartbeats 8000000 in
private theorem closed_13_26 : ClosedState 13 238 (0x100000000000000000000000002000, 0x1000000000000000000000000004b0b80000f80502000000000000000) :=
(br 71
(k 7 17 0x6589b2f44e8668e516a648648dd16e2d4930488ce01a5b98a1963248109516a2f4549aa2b46d8578db1761aa549d616e2e43487708625c568bd15632cb10314492b44a89d16e2c43945796a32cb30a90691366289113a36c1022440d2dc3e84e8cd3ac5897e19616a3ac3e8d51522e44b8ad2c4354c50af19a324810b91623acb30b10fa5f98e18e3545d8dd0ea2f4c3)
closed_13_25)
set_option maxHeartbeats 8000000 in
private theorem closed_13_27 : ClosedState 13 238 (0x100000000000000000000000002000, 0x1000000000000000000000000004b0b80000f80500000000000000000) :=
(br 61
(k 7 20 0x37423cc317217230c478b51aa6384d88f19631c6a8fe1961a43b89912a2744d8ab1b218e32c9717a758478590e61fc3b89b1262f4758d92bc09b1d44e88109a1fc6c89932c6a8eb334568638bd304394758bd324192498d915e2b4254bd07f1522d4cb1ba5d83b89d0c522c186728c71fc348728c73346a8204931aa30c4e95e16a264bb2cc2bc568cd1aa11e3f862936264314930eb2f4264bb07f2ccbf)
closed_13_26)
set_option maxHeartbeats 8000000 in
private theorem closed_13_28 : ClosedState 13 238 (0x100000000000000000000000002000, 0x1000000000000000000000000004b0b00000f80500000000000000000) :=
(br 103
(k 7 19 0x2cc5c93219a3744b8cb1922fc3e8bd1b64d81a46a8dd26c6495e1ca304b10af16231c609d6038936354611723045d8eb18e23c658bf09a0925895218e15c4d8db12a2cc5896e1962a42e88f0993242bcb117219a2c4eb18217626c608b12fc9d0eb1ca1d6588c71662146a8830eb1aa578c119a458728b117a3545d8c11ba3acc3)
closed_13_27)
set_option maxHeartbeats 8000000 in
private theorem closed_13_29 : ClosedState 13 238 (0x100000000000000000000000002000, 0x1000000000000000000000000004b0a00000f80500000000000000000) :=
(br 104
(k 5 13 0x9b19e428d916a3ac4782d4e532c5e8ab19a0912ac5a8c918633cb704e9962f4bf)
closed_13_28)
set_option maxHeartbeats 8000000 in
private theorem closed_13_30 : ClosedState 13 238 (0x100000000000000000000000002000, 0x1000000000000000000000000004b0800000f80500000000000000000) :=
(br 105
(k 7 22 0xb925cd90811b617c4c8750da498a912a1b22a48319626c5a8cd0b118a2d4638950b115a4b95e19a5b84d89717e2a4668b733c6885d8db1a22e4658b71222d44a91e0ad0de33c3487f11e6a8c71962dc628cd22c1525f86295e2ac5a8cd0f215a25ccf09512e3f8d91a2428e5)
closed_13_29)
set_option maxHeartbeats 8000000 in
private theorem closed_13_31 : ClosedState 13 238 (0x100000000000000000000000002000, 0x1000000000000000000000000004b0800000f80400000000000000000) :=
(br 68
(k 7 18 0x1b62ec658d304c8d50fa2745890a3645d8cb31c3146e89d152254408cb16a31c30cd31b2578638d313a36c6a8bd1ba4785d8d90b52f46e8eb33426c578cd1b6598d106695e1aa4e8d10cd2cc32c559763046d97e15e2ec598c91621ec6885f06a1e4228c315a1d64a8d50d534ccf)
closed_13_30)
set_option maxHeartbeats 8000000 in
private theorem closed_13_32 : ClosedState 13 238 (0x100000000000000000000000002000, 0x1000000000000000000000000004b0000000f80400000000000000000) :=
(br 107
(k 7 20 0xb519cb7264598c118e2fc0be338c11a63445992e0d125c5f895214344618d317a364890eb1a6558428bd166568758d31b24d86c88515625c5a8c118e34c6d93a1b633c6e8d51a2324608678dd2cc558d318e17a569161362646c88b16e32c5e8dd24c2ac4e88b16e344344ad16a33c910c71a62242c4930b11aa1c4648fe22c6d82c4b53045e8d917e13a5986795a578448b912a34c5a8ad1ba3448f)
closed_13_31)
set_option maxHeartbeats 8000000 in
private theorem closed_13_33 : ClosedState 13 238 (0xa0000000000000000000000002000, 0x100000000000000000000000000504000000000000000000000000000) :=
(br 69
(k 6 18 0x19230c324cb0358c53046590a1822bc5f89121c5e82fcc118e3d85e8c318e478d30c116a24c5288707a154a30b127c17a608d316a254439522ac598d70bf146244578608c916a638ab1ae568db)
(k 8 31 0x17e16c278cb15a2ecc118e2cc15a608c71ec2dc4c8db1965182d48f1322545d9521862546d95e1b61d4970c733c6b8324c72342dc278cb15228c568af12e31c6d8d71f42444a8990ea2ec4b8b31722bc4685192633c6b9a60bd31c32c549a62c4709121321943a8d30d3234578b119e0c93047d1ae384870648af1862d4708b123c448cf11a18e568b319635c6d90a2ac11e18c438550ca174c117218e5e8bf15a1bc4682dc4a8b13047d05b8af1522ec51877304e119e19e2345d8af34c558d720c2e4518ad1622147094e0713046988d15e2ac5a8e11722c46d8d729431c34c270a230c4b8711762bc5586994a29c568d71b63849b06098e2ec4b85d9522943a8c91562c46b98a19218a608991a633c3e88d0c72fc598a50c129c0fa324c72b4588d71b6384a105498e34c53869132284578b11c24f8254708913045b8af0c52144d8cf0e128c304a114e2c4548db1ae34c9d))
set_option maxHeartbeats 8000000 in
private theorem closed_13_34 : ClosedState 13 238 (0xa0000000000000000000000002000, 0x100000000000000000000000000500000000000000000000000000000) :=
(br 110
(k 0 0 0x0)
closed_13_33)
set_option maxHeartbeats 8000000 in
private theorem closed_13_35 : ClosedState 13 238 (0x80000000100000000000000002000, 0x100000000000000000000000000530800000000000000000000000000) :=
(br 95
(k 5 12 0x2b0eb2dc4c8c50eb146608c70c12a46a86097606e31c758a90a64f8639661d631cad)
(k 8 25 0xdb11229c29c6f8bb1065c85e9821be3048b01e47f1726983f0d6304618892946a86f9ba1b6648538bb0e23246986113625c6a8b93340b936c6f97a294294a71062744588d19a324e506d9be2dc6a8dd192588294db1862c45b8c119a354eb0dd1aa334648d3182394ad03344798626c890fa1bc6f8b713a1be2dcb10fe1d41065e8cd1ba5d8518c1192394d31d60c32f4648c11ca5298e0e212e2b4d311a2ec7286f0bd13213c448771ca2c4c912a29c4e8a5172354cf06d9be0b712e5e88d19e2b4d31ba19e64834cad16e374c70bb1aa7596614e324678c71621d65989b0e516626c528951225b9a21be2b46a89d19a3ac6788d1121c44187594a29c5d8c71823446498a08918a1b65d8dd18e5e86f8dd1a2598629923946a9521be36c344638c11d6324b709b18e3346e88d2ec192608d51be0e4388db0462dca70d514e37c758db2c4344c519e17a324688dd2cc9f))
set_option maxHeartbeats 8000000 in
private theorem closed_13_36 : ClosedState 13 238 (0x80000000100000000000000002000, 0x100000000000000000000000000530000000000000000000000000000) :=
(br 107
(k 5 13 0xdb0db1d6448d11161763744789d12e36c830bb28c618b30eb27c19c4e96218a2f4ad)
closed_13_35)
set_option maxHeartbeats 8000000 in
private theorem closed_13_37 : ClosedState 13 238 (0x80000000000000000000000002000, 0x100000000000000000000000000530e000aad04524000000000000000) :=
(br 104
(k 5 10 0x3f8db10e17228ccb182196274398a31363145e93e0e52e45489f19a0f25e8478bf1d6609320c732cb1)
(k 8 20 0x2a43a8b91b62ec4b82e8db0ea6285c8db0ea4380e4298bb10e658629721ac6e9621b631c628bb2f41963c8870ea2743582e46588b18e3c91e6182d4638db18a2a4cb0638df28cbd07911631c6086130cad0b910e3ac1d6658bb1ba5882b4db2f4638668b91ca31cc326c30c374bd030cb928c6f89713a2ecdb15216a3342c45d8c32a46d8b91ba6583345498632cad26436c4c86392615236c6391631436c638731ba28c9b0ad334394638cd30cc90c11961925186495a26c2e46e92630c36c5c8658df21c6193a13a4c97e099176668639363945e8dd1921926d8388bb1161ac9d02c4a932c5e8c931432c6e8db192264bf27c0de3746d8c52fc36cc90dd30c30cb10a30db2fc6087f1222c44b86d936394ad196428394bf18e0bf18a498bb0c6264438c31ba2b4cb0bf1325c8658751722e86397a0c3394358bd3247b06687713e4c8c50bb17e5c8659621465685a86318a2c44d8c7324cf))
set_option maxHeartbeats 8000000 in
private theorem closed_13_38 : ClosedState 13 238 (0x80000000000000000000000002000, 0x100000000000000000000000000530e0002ad04524000000000000000) :=
(br 91
(k 6 15 0xc117e2ec759320db3943b87b1be30475972176588cb18e19a3046e84e8991724d8bb18e618488bd16a264c90751ba3045f8659322e4930b11ca3ac6d8bf17a32cad)
closed_13_37)
set_option maxHeartbeats 8000000 in
private theorem closed_13_39 : ClosedState 13 238 (0x80000000000000000000000002000, 0x100000000000000000000000000530e0002ad04520000000000000000) :=
(br 62
(k 7 18 0x2d4518d10ea2b4628db0eb2a421c7b32c19a3accb1765882a43d87111e26c6d8991a2658a316a4f86d8c51ba6184998e13224c7286593e30cbf09f0e63444d8cd16a2b4628db3243044f8b118e36c6496e0bf2d4568c90ba31c6184d8c32c4cf)
closed_13_38)
set_option maxHeartbeats 8000000 in
private theorem closed_13_40 : ClosedState 13 238 (0x80000000000000000000000002000, 0x100000000000000000000000000530e0000ad04520000000000000000) :=
(br 89
(k 7 21 0x5d8db2643787b19e348658eb1b63746b12619e26c458c7126588c90cb2743ac5d8c91a26284e8791924f84c8a91263242d43e8d61326d82a48b314270dd18e33c3e85f93a36cc30cb0589521e4c50e530c6e8c71a24b81ece50c31d6324791a21d4bd0c71521ec648548e522c6586d9462fc37cbd2b418e30ce517e2f46f8c91d65b8344a3162274498bb18617632c970df2a4b9)
closed_13_39)
set_option maxHeartbeats 8000000 in
private theorem closed_13_41 : ClosedState 13 238 (0x80000000000000000000000002000, 0x100000000000000000000000000530e0000ad04500000000000000000) :=
(br 65
(k 7 17 0xb91520c7304ad13e26c518cf0bb0cd136374e519e27c990c719e3942649313e1366197e04e8be5c8ad1ba22cb3031cc132c668638b31ca568669721ca6e87293618e26c5993e588394b11be28c5f8930c23045c86d0e21325d96e0b31627289d07a314608728c12dc1626589b1fc458bf3441862b4628cb3946f8c717e344db0b31621525d8c11b631c6e97a1ca14c348ad182132618728a918e498b913636cc9)
closed_13_40)
set_option maxHeartbeats 8000000 in
private theorem closed_13_42 : ClosedState 13 238 (0x80000000000000000000000002000, 0x100000000000000000000000000530c0000ad04500000000000000000) :=
(br 105
(k 7 21 0x7f2643c88719a2d44b8c915213e2d4549a21f427ccb0b71925685a87d31c11e31ccb1724985c99e13227c688c919e36c830518ad2f43e88519a1d44f8b512632c6393619a1d45e97610a2b4348eb15217a4c85e976598e5)
closed_13_41)
set_option maxHeartbeats 8000000 in
private theorem closed_13_43 : ClosedState 13 238 (0x80000000000000000000000002000, 0x100000000000000000000000000530c00002d04500000000000000000) :=
(br 87
(k 6 14 0x15a2d44989119e27c548c51863047286885f1763ac37c9b0b71be5c8cf2c42e40a236cad172648eb1a2598758c1176344344831661b6344b915230cbf)
closed_13_42)
set_option maxHeartbeats 8000000 in
private theorem closed_13_44 : ClosedState 13 238 (0x80000000000000000000000002000, 0x100000000000000000000000000530c00002d04400000000000000000) :=
(br 68
(k 7 21 0xcd0ee2a46e8d108718e116568b91ba18a3743e88f13a2e45d08b13621c750d23442b45132c26c658c50da28c32cd132432c6f8bb36c182658db19228c32c609a22746e87587d13a1d46e95e4f8588cd1be2ec568b526431c334c91762745489b0eb1526589930c27c4c8db34c2b431cb50eb0ee31c548833144e8d110e27c578b90ad34c5d96618a37c698b91922d4598cd1a227c4d97a176344758b115a166618d30ad2f4cf)
closed_13_43)
set_option maxHeartbeats 8000000 in
private theorem closed_13_45 : ClosedState 13 238 (0x80000000000000000000000002000, 0x100000000000000000000000000530c00000d04400000000000000000) :=
(br 85
(k 8 22 0x3146d8638830b21ec3e89107230ca91a618a4f8638751b644818a4995a1cc6e85489113e36c6e9961ba6182a49311e164578e51ba36c4f8629164186f8cd1ca1dc2c8c326c30ccf1765886286e8cb2a4498ad1865f8eb0ad18a23c6f86197e2d46989b19a5e832c6e9621965482d4cb1dc448bf0da2b47585d1b62ec990c518e374314b10b52246789917e1624f8d31d61625e96617e31c32c7516226426ccd1462bc6282c4cd18a374831d66883a8eb16636c2444c9962fcb7)
closed_13_44)
set_option maxHeartbeats 8000000 in
private theorem closed_13_46 : ClosedState 13 238 (0x40000000000000000000000002000, 0x10000000000000000000000000079110000cf8001c000000000000000) :=
(br 89
(k 7 22 0x9b19e2645c88d1c635c6192608d334bd09337c17a6e8cd11a2c4718c32142f4348cd1ae4585b8df1322e46b8c30d24e83046d9262f4b505c9262145e8dd2ec2145e8c32fc0c32dc6f8c124c2e46197a2ec5a92e17e17e4289717235c3492a1ba30c678b10b21724a98e0b5186609920b711e33c6b9522d419a548f62f42f46692e2ec6488718e37ccb)
(k 8 19 0x37c5b8db2e44a8a91361c60d524cb912a324ab05c9262ac3b8db19a2f4c30c923438c618bb0852ac4a89d1921863248d3143242dcdd08f0ee324ab1aa3348b05c97a1864989525c18649830c5c926192429c609b214c509319a36cdd20c38c2dc5c89511a324ab0649262149d0852a44d8498c911a2746086f1c6374629761364b82744589b37c4286f9566197e0bd2446487188d17e0c530c6d8c92746a95230436c5b93219231436ca91820f2324290cd17e618df2accb0df16e2344d84d9522646a85599621c26c6089930ccf0b917e32c6083489917238cb135c38c2c49b1721be314950b92fc678658bf19e2e471952067922304cb172438dd0658f633c3b85497e2e433c5f92e304c30c310e1c46e8b12f42645c9ae36cb5))
set_option maxHeartbeats 8000000 in
private theorem closed_13_47 : ClosedState 13 238 (0x40000000000000000000000002000, 0x10000000000000000000000000079110000cf8000c000000000000000) :=
(br 64
(k 6 15 0x6e89d12a3546b8991363248517a19a37c4389519e1be33cab12e35c2dc990ab3047199613610a32cab2fc2d44d86596e17c608a90cb1563285491a36c5c85a8bf2f41526599e6184e8b10852acc7)
closed_13_46)
set_option maxHeartbeats 8000000 in
private theorem closed_13_48 : ClosedState 13 238 (0x40000000000000000000000002000, 0x100000000000000000000000000791100004f8000c000000000000000) :=
(br 87
(k 7 19 0x2fc478971227186e8c92ac6388d0639c63345896e3146b8558d718a324b50d712231c6e8c525437cdb0b916e2546e9760db156548c910e2d441996196254b30db1962cc2cc6488d2a46b99e1522ac418cd0f631c678b30c2324c3)
closed_13_47)
set_option maxHeartbeats 8000000 in
private theorem closed_13_49 : ClosedState 13 238 (0x40000000000000000000000002000, 0x100000000000000000000000000791100000f8000c000000000000000) :=
(br 86
(k 7 15 0x6e8d70d71b64b86d8bb2bc36ccf0c116a33c5488316e36c5796611a2dc6a8cf2ac182468b9132374c70b511a35c6a8db1c608d2446b9562f4cb0cb1661b6548c113238ccd0cf0c11b65986d97a19e31c991ae1321e4cd0932e42e4bb156618618ab16a25c668bb16238cc5)
closed_13_48)
set_option maxHeartbeats 8000000 in
private theorem closed_13_50 : ClosedState 13 238 (0x40000000000000000000000002000, 0x100000000000000000000000000791100000f80008000000000000000) :=
(br 62
(k 8 18 0x608cf1022bc33c57952658438cd1361ec498b7186598b90ab0c12cc628b91ba64836c6689732c6e8b91d41823144d9962cc67865992468598db0cf30c568bb0619265c93210e324458cb156182598ad0b526c3248d0cb1821c43d8dd1b64b861932274e305b85710225c71996196428628ab166608bb1725f85686f10a2ac6085999e234628469c62fcc70c9172264678669161922747196a26c6386497e6a81724988519a32c9910224436cb51ba33cd7)
closed_13_49)
set_option maxHeartbeats 8000000 in
private theorem closed_13_51 : ClosedState 13 238 (0x40000000000000000000000002000, 0x100000000000000000000000000791100000f80000000000000000000) :=
(br 63
(k 7 19 0x2cc5b87513226c6a8b911a172619261ba3044c89b1aa30c8506d9862d4bd05c96e3546097e16636c4e88115623c4d8d51623145f85f97a6384c8bd04619c2742ac6695236cc307d2fc6083a8bd17e22c9b18e21ccb0831aa2ac5f8bd18a3745c8b508d1ba6d8b12bc2cc678cb0db1725a8b115e6b817e618db2a44c8b11ba1b62c4ab1aa08b1665e9721722c4871ae6f8c9)
closed_13_50)
set_option maxHeartbeats 8000000 in
private theorem closed_13_52 : ClosedState 13 238 (0x40000000000000000000000002000, 0x100000000000000000000000000790100000f80000000000000000000) :=
(br 108
(k 7 20 0x354418c91ae4e8951c637438c5e8b318635c4a8dd26c2d4598e31ae2f46e90e1922544c8d7136354718b11ba458db0618d71322f46d8dd17c3c92e1363745885f8e61aa4386e92e30c6d8d724c30c6b89d0c332c2dc8712a33c6d92218633c5e8b123436c418b109717a36cd51663046e8d72e41862d46d996304678b90e317e5b88b2ac2d45c8b11322f4598cf11a374ad0bf19636c5e86592222c2b48d172324c5)
closed_13_51)
set_option maxHeartbeats 8000000 in
private theorem closed_13_53 : ClosedState 13 238 (0x40000000000000000000000002000, 0x100000000000000000000000000790100000780000000000000000000) :=
(br 83
(k 7 17 0x6587199a27438cc717a1b638cb50e32ec32c718d71ba608c50c52fc2ec6595e1ba21c4e8710d62d46285f17a1ba4d8991ae36cd90d71c6264608d90e32d4579661b22f4668731023142449d0cb1824b8609562fc5d8af1c6618618b311a314478991aa37c588c717a1c4c9)
closed_13_52)
set_option maxHeartbeats 8000000 in
private theorem closed_13_54 : ClosedState 13 238 (0x40000000000000000000000002000, 0x100000000000000000000000000790100000380000000000000000000) :=
(br 82
(k 7 18 0x17e35ccf0a736c1925589b1b635c3989918e3e8659661b635c4c89b1665d87b0db1ae2cc4c8c91aa4a8dd0cb0cb19a36cc10af254c317209b1726186f10e1c46d8dd2f42ac6189d16a25c4c8d51b61b65387f17a1aa5c8b3162374d9)
closed_13_53)
set_option maxHeartbeats 8000000 in
private theorem closed_13_55 : ClosedState 13 238 (0x20000000000000000000000002000, 0x1000000000000000000000000005c2020006f80c24000000000000000) :=
(br 112
(k 6 12 0xcf0ea1125884c97616e354d704b9262bc5e8751125f84d8d719e374688892441d65b8d51b22bc8709d1762f45a8af1a2374850b71721ec4b8750bd21c488d71b254834c6297e1d46a8cf1ae2e481)
(k 8 21 0x2e43596e2043d8244d3182354930b912a1ba5b89715e6182243895e264548b71363ac5c97a0df1d6618a90df2f45c8ea1aa374c90b917a1e44b8c90b71122f4649aa17a4285b9ba43812a5c8eb16a24c3d9be34c6c8dd05a9b216a2546e9262f4b7176324bf0d519221c2e45f8871ba5b8bd09726cc507b1be0bd2e4990bd2ec4388518a638498609921d634c648892fc304af1366782f4288d52bc4e8c519e1ec16e4893209917a488c926c3a87589b0ea439a217a2dc4e8650d513a4d8910c53ac438d30b90b72742e4bf26437c5f98633c3646892e324d705e9aa37c2f46c8d11d66b8b719e2fc3c86f8dd2ec314c12cc364164328d710e33c5e8752fc4485f8c119e34c4b8bb1ae598758d31161ae4b8752e42dcc50b7344b1))
set_option maxHeartbeats 8000000 in
private theorem closed_13_56 : ClosedState 13 238 (0x20000000000000000000000002000, 0x1000000000000000000000000005c2020006f80c04000000000000000) :=
(br 65
(k 7 19 0x1823642e4618c51ba5b86c8c51bc2dc4983d05a0fc629a60bd354648b918a1b26e90e18a18a2d4c11862f4bf0891ba26c458971222045b8d31b216e5f85e88916a2fc6c92615e34c6e8931363648737c17a314c10ea18a428890bd37cc70df16e1be408d50b717a4d8c933c19e5786793621c588c3344172344af17e25c4e8cf192314d702c4b71aa69857982364e1)
closed_13_55)
set_option maxHeartbeats 8000000 in
private theorem closed_13_57 : ClosedState 13 238 (0x20000000000000000000000002000, 0x1000000000000000000000000005c2020002f80c04000000000000000) :=
(br 86
(k 7 21 0x891bc1e46e8810dd2e4548e10c73446b90e15231c6b8d12cc17a5f8b71ae3d85b88116a344709060912fc6c8d11762cc638364bf0d135c3c9322d44091615e2d4374b71062042d4c70b735c9b1820bd37c758d91824986b8bf126304448b53241ba5e8650d92dc428d70ea5885b8bf1ae6286389b1be678d5)
closed_13_56)
set_option maxHeartbeats 8000000 in
private theorem closed_13_58 : ClosedState 13 238 (0x20000000000000000000000002000, 0x1000000000000000000000000005c2020000f80c04000000000000000) :=
(br 85
(k 7 21 0x164258c91a61be5a86f9ba0b937c6a9161be2d46a8c918a1be6c92616a1e46e8d51a6314648b910e4d86a8d91ba3146892e1be354328c512e2dc6b8b90df26ca90d516e3149d0df1ae3144b8b93ac172214548bb2dc6a8ee0dd37c75881192618648ad1626782e46b9be2dc6a87919e1b25686c9764c86f8d91d634c4b8d716a5986c9c20ea30c6e8b915e2ec3b8b718a18a2249d19e384bf)
closed_13_57)
set_option maxHeartbeats 8000000 in
private theorem closed_13_59 : ClosedState 13 238 (0x20000000000000000000000002000, 0x1000000000000000000000000005c2020000f80c00000000000000000) :=
(br 62
(k 7 18 0x33cc12bc4c8ad18a1dc6c83b8af1b22e4628dd15a21c34c990d926cb70d92cc2dc558990ea33c970578830de33c4d8e118a5b8d515a2ccd70cf30c182578b31863645a8c512e758314d915e3745a8c316e2e416e6c8af34c678e10f65f86189913a2fc6c8c51ae384c7)
closed_13_58)
set_option maxHeartbeats 8000000 in
private theorem closed_13_60 : ClosedState 13 238 (0x20000000000000000000000002000, 0x1000000000000000000000000005c2020000780c00000000000000000) :=
(br 83
(k 7 21 0xbf3046f8831ae678b91123842ecd50df1c22c46b8b921c16a6f8eb19e34cd10d317e384758b91aa2ec2c4b513a5b8344df3742e46a88717e374689560b52dc4a8e1112374d90578cf1ae6f8709b215e22cbf182354ad0eb17635c6c86c96a1be699361d61e46b8dd30c2b4708cf31c1ae6c8d30c122c5d84e8cf1764d8d118e30cc9)
closed_13_59)
set_option maxHeartbeats 8000000 in
private theorem closed_13_61 : ClosedState 13 238 (0x20000000000000000000000002000, 0x1000000000000000000000000005c2020000380c00000000000000000) :=
(br 82
(k 7 19 0xb23643789707a3742246e9221ec4c8750c737c15e1bc6896e24c5c8df0c121c6190613a37cd505c8e11225b8df1866b8688dd16e2e45a85b89320c4d8c318e5e825c830ea35cc50c11aa34c6e8d73241e4628b91a62d43646e92230c649560639262bc5a98237c758c31ba2dc648bd1562ccbf)
closed_13_60)
set_option maxHeartbeats 8000000 in
private theorem closed_13_62 : ClosedState 13 238 (0x20000000000000000000000002000, 0x1000000000000000000000000005c2020000180c00000000000000000) :=
(br 81
(k 8 22 0x35cb71920c92dc870eb33c364758b71ae1564e84a99233c6997e1b24b84e8d91ae34c274679922bca718e0af33c698910fa21c528990af1be2446787d192559a217e70821c6785517e35cc90d719e558dd08618e3c8af1c25682fca51b231c688cf15a35cb30bf0bf2d46788714e31c19e5f8d31c23249d0e12b44b8b3304126678750ca1dc438d70d30ca4e8c70b20d91c47097e17e33cb30cf30433c6b95a628314eb1b22444389b13231c2b4df1a22dc6097a18e3846b85e95a2d45f8628d70c22fcd90973046e8df2ec324438c70d917a5b86e8890fa31467956384608d31ae548d5)
closed_13_61)
set_option maxHeartbeats 8000000 in
private theorem closed_13_63 : ClosedState 13 238 (0x10000000000000000000000002000, 0x1000000000000000000000000005e2906018020020000000000000000) :=
(br 95
(k 6 14 0x6a89f1d633416e608ad19218c24c6499a34ccf0b712a1cc658eb1565485b8ad14e324758a92f437cb90338d329c5c87f1525a84f8b519a29c6f8752ec304698bb0ea33cb3)
(k 8 21 0x4f8334cb3046a9520c133c268c91ba3346f8eb2b42b4870c123c3746f8ad1aa3aca30cd2941cc258df13e194438dd29c33c4f8951aa374758678dd1aa2547595a23c3746a87310a25c668eb29cab0cf0dd1823c8c90ea13e4b86a94e1aa154758dd12e438558d937c37ca30679a63046e95a5986a8c91be1aa374d30fe3345496a1960ee1346499e1a63543b8df19a3246794e1aa27ca30932ac608678df14a324758931821844b8a32ccb70c916a374518970ea2dc6a8ad0599be3aca72e42cc328498cb37c3e87510a2d4668668cb2b437c568cd29c6e8678390c2374b72ec1a64f8871761562ecad0d515a37c5d83b8ab10e37c890f65986a8df12a4780be4b8cb14a699ba1ba5b8cd0651aa21c558b712a1562dc479ba1dc599260df19c698374529a637c4986b192448cd28437c3a8c916e32c6688909f1ba1a47597628419cad29c19c3a8b71262cc6e8c92e4bd))
set_option maxHeartbeats 8000000 in
private theorem closed_13_64 : ClosedState 13 238 (0x10000000000000000000000002000, 0x1000000000000000000000000005e2904018020020000000000000000) :=
(br 97
(k 6 14 0xbf0d51826785a8ee2b433c338c90b21dc4f8d315a5085a8750921ec608c915a2fcb316e19e5d85399a06c9aa32c6092e15a428608e62445a8478b510e2cc931762e4bd)
closed_13_63)
set_option maxHeartbeats 8000000 in
private theorem closed_13_65 : ClosedState 13 238 (0x10000000000000000000000002000, 0x1000000000000000000000000005e2104018020020000000000000000) :=
(br 107
(k 6 12 0x2b44e8d90971b22745c94e28c27ca10b719e52828cd910a2b45b96a2fc2dc3e8911322e45a8d313a37c6e97609f37cab)
closed_13_64)
set_option maxHeartbeats 8000000 in
private theorem closed_13_66 : ClosedState 13 238 (0x10000000000000000000000002000, 0x1000000000000000000000000005e2104018000020000000000000000) :=
(br 77
(k 6 17 0x699766f86989f2b44a85697a3543544e86792a2a4558a117a09534cad1925985084f9a62acbf0bf17621ca30d50d32b45185d30c2f45f9721422cc5e8cf2dc3645d8cf35c34cdd)
closed_13_65)
set_option maxHeartbeats 8000000 in
private theorem closed_13_67 : ClosedState 13 238 (0x10000000000000000000000002000, 0x1000000000000000000000000005e2104018000000000000000000000) :=
(br 65
(k 8 22 0x15624c488a319a658a111e1a637c970df30412e28cdf2e437cb70d916e304698fe0df25c5595a35c2dc5c8668b71fc4285b92e32c6b99e0b937c698ad19a1b23b8450b215a5e8a329c2b4658b91ae19a6c8b70d72a4228590ad12e24c468c111e32cbd2ec2f42d88512a1843f8931ae2dc608bb075334c3034ccf354608b714632c5483c88d0a327c5e9be0cf34c6f95a14e5d85c8b71263046f8a314e2ec971865986b8c10be37c3647f11e2544986c97230c5e86f9665a82f4598cf34c538d71462d4dd)
closed_13_66)
set_option maxHeartbeats 8000000 in
private theorem closed_13_68 : ClosedState 13 238 (0x10000000000000000000000002000, 0x1000000000000000000000000005e2100018000000000000000000000) :=
(br 98
(k 7 17 0x1ae29c418c90a72443c88517a24c33c5c8bd1b22cc649d61d65d835c618cf1223395a12a25c4686b94a2b46a84e96627ca317e13a374678d70bf1960ca5d8cf27c32c5d8b7294518eb15a354c104d946284468cf0f218244849879204618d933414624cc11d61824b8a71ba2cc5d8790d717630c9d0c32e4b5)
closed_13_67)
set_option maxHeartbeats 8000000 in
private theorem closed_13_69 : ClosedState 13 238 (0x10000000000000000000000002000, 0x1000000000000000000000000005e0100018000000000000000000000) :=
(br 109
(k 6 17 0xaa568669b227c19cdf1ba274698a50529be598228651ba32cab0d32f42144a8871662f4a906f9421a64289917a2a4628cb2dc5c837c671a62cc5c8c519e5f8d7)
closed_13_68)
set_option maxHeartbeats 8000000 in
private theorem closed_13_70 : ClosedState 13 238 (0x10000000000000000000000002000, 0x1000000000000000000000000005e0000018000000000000000000000) :=
(br 104
(k 6 18 0x37c6695a1ba27c6b8d52a42a49506690a4d86992215a34c6b9421be3345497e2e4354a3156294374428b91b630c4d8ab14a354668bf2f4598428b91aa3745289d1b65a8c5)
closed_13_69)
set_option maxHeartbeats 8000000 in
private theorem closed_13_71 : ClosedState 13 238 (0x10000000000000000000000002000, 0x1000000000000000000000000005e0000008000000000000000000000) :=
(br 88
(k 7 21 0x33c6f8d315a2ac4e89311e3342ec678d91aa1d43f8df1863b8498b31862b45c8dd19e4386087f0ea5f86886790e12c498db1b242834c6f1262e4688dd35c34c6d86d9be1863ac679b21a65994e0db0fe1d44f8dd17a30c7913a34c29c6190a2fc688eb1ae50836c5c9be3546094a0364d51f49f17a30c418630da17a688dd1b65a82cc9310a36c508df1725b8668bf12227c5e8d11ae3ac598a13141dc5d87510a37c5a8bf0bb1aa5b8d11ae36ca9)
closed_13_70)
set_option maxHeartbeats 8000000 in
private theorem closed_13_72 : ClosedState 13 238 (0x200000000000000000000000002000, 0x1000000000000000000000000005f02abc18000000000000000000000) :=
(br 61
(k 6 19 0x1ba2ac2e44c8d935c6685591e1ba5686a8d732405e18c569ae23414c5b0da3544b88f14a1923148b19a374354a92dc2b46e8d127c3546e8c514a5a81b26b8d52dc6e8cd1a227ca7)
(k 8 19 0x6d86a8df2cc10a6a8df2ac3646d8458db2cc166314d91fc4a86b952374b702a46493a35c5590a4786a87f14a23c6d8dd19a1aa1946e84d99a5b92616e2cc6e8db1ae3346892e0dd1261944a8d52dc6f8db1a2538354d91263741ba35c93274bb0c512a14a3b8d11562d44d8689920c53244789b14e2d4668d11b6458dd1aa518598bb1521ba28c4c8df1b6364b72840dd2d4d50a91be2446d8d90e25b84e97616e36c5999211651837c853442cca127c37c234598d90ae36cb70930cd2cc348d926c1922846f8dd2cc9f0628c92cc458991422446f91e0d92dc338db25c354a30234c52dc4c8df1b6538d106296e28c6d8df2ac344538ab13e2846d8dd2ec324688ab18a16636c9b0dd2eca91e40345586a8971462a49b11a37c36c6f9921a24786488111e3443e89119a6285b8c935c0b7364499aa3446d8cd1be3746b9765682b4d90519ae37c6e8cd1b2508c90d71b22b4648cd24cb9))
set_option maxHeartbeats 8000000 in
private theorem closed_13_73 : ClosedState 13 238 (0x200000000000000000000000002000, 0x1000000000000000000000000005f02ab818000000000000000000000) :=
(br 94
(k 7 18 0xb31b63443546e9561aa4d85595a1be2645686f1b6374bb06c88d2ac598348992ec7f0df1365283589b244668c90629b237c348991ba1ba598cd1a24b837cc51b629c4d83c9aa1aa3d8cd1924986c86e9aa192568cd27c37c668d513e3746d9421ba29c668db1925c86f8bb1ba36ca9)
closed_13_72)
set_option maxHeartbeats 8000000 in
private theorem closed_13_74 : ClosedState 13 238 (0x200000000000000000000000002000, 0x1000000000000000000000000005f02ab810000000000000000000000) :=
(br 87
(k 7 17 0x36c4989513e18a35c498951426a82345598a2844f8d522c314dd04f85d08e1f4558771aa649a20b72b44f89514206b324499aa40837c6a8773146d8d11ba1aa5b94a1aa24c468ad12236c3148b0de3743549b0df0f626c688932e43746892e1a237ca52f42f46b8dd18a354a70df18a234448dd0d527c6b8628d51921f4a3142598d9)
closed_13_73)
set_option maxHeartbeats 8000000 in
private theorem closed_13_75 : ClosedState 13 238 (0x200000000000000000000000002000, 0x1000000000000000000000000005f02aa810000000000000000000000) :=
(br 96
(k 7 16 0x1ba0d721413a314d72846e96e0d5284a3192192354930cd1a23746d9561b635c4488b15219a508ab1a24f86684993e2945c8d71a25386a8d118a2dc5c8629561ae528a713e57816a3449f2cc398991b61666e8a31922a4bd0ab10e2d4628cd1ae568df)
closed_13_74)
set_option maxHeartbeats 8000000 in
private theorem closed_13_76 : ClosedState 13 238 (0x200000000000000000000000002000, 0x1000000000000000000000000005f02aa800000000000000000000000) :=
(br 88
(k 6 17 0x6a8a519235cb30f61ba37ca709323c2cc6b92e26435c648a916a3645e8dd1be4f85e8cd14e6d86b8c52b436c4f8df192374bb0df1aa2f4458dd18a5086288919235c6c95e15a25c668bb1ae364b9)
closed_13_75)
set_option maxHeartbeats 8000000 in
private theorem closed_13_77 : ClosedState 13 238 (0x200000000000000000000000002000, 0x1000000000000000000000000005f02aa000000000000000000000000) :=
(br 95
(k 7 19 0x16a2246e9b2344364db06b15a1f44a8cd1921d46893e0db374648570fe35c668df2ac304364599b61522dcc90851ae5586899a4e8364ab1462d44f8b703e2a49117604e8ad2dcd90fa264668d1284214344a129414c324b31162b4318a31ba1be4d8d92bc182264dd1a228ca70af19227c6b8d90d92b4508a52c40d91243a88b3441cc5992a1bc3d8cd0a71b25589f16228437cad19236cbd)
closed_13_76)
set_option maxHeartbeats 8000000 in
private theorem closed_13_78 : ClosedState 13 238 (0x200000000000000000000000002000, 0x1000000000000000000000000005f02a8000000000000000000000000) :=
(br 97
(k 8 21 0x588df1aa3346d86d8a519a5f8628be26421449879132274668d523c3346289314a10c3b8d528436c628d519a5685f8c51b6334348a51aa5982dc6a9023343a8db0b7244348ad27c3544f8df14a2b4c10cd18a3544e8d9166468374a50ea214578c515a3544389f3441ba334b707928c3d8498d123c578b11823541aa2dc4888f2746d8d11821a49f29c1a2578d91122b4288990db2844983b8db142528b11ba5d86a8970ee2cc6d8df16a3142684b12618a589521aa134448df17629c668d92ac1be264771a22b41acb11b62a4b9)
closed_13_77)
set_option maxHeartbeats 8000000 in
private theorem closed_13_79 : ClosedState 13 238 (0x200000000000000000000000002000, 0x1000000000000000000000000005f02a0000000000000000000000000) :=
(br 99
(k 7 18 0x3446188f1aa2c46b8ce4285c8dd17e35ca10dd1722d49303f9321d4588d50e624c37cb90df284bd0589be354568b71a26285c86f8b924c618d729c0c919c8517a1aa499562a41ba354c306a32430c9f11a35c2b45b8dd2e45f8892bc19235c8b0852bc548951ba59835ca10a5172498bd1a2374bb)
closed_13_78)
set_option maxHeartbeats 8000000 in
private theorem closed_13_80 : ClosedState 13 238 (0x8000000000000000000000002000, 0x1000000000000000000000000007f000abe0000000000000000000000) :=
(br 88
(k 7 19 0x1aa344628dd26c36c528dd0d122c4695e0d118a658cd1ec18a3749b1fc32c1a65095e16c6689121c1a2578cb19a4786892e0d1374478628ae2746a8509b61963444e8db1aa5789706294a6993e0dd32cd90d50d123c4b8dd19a3643446d8d31aa4f94e19a34c990871223346c8d51ba548688cb1322a4538631221ec6c8d52f437413221c9b3444788910a3546d8688bd0a621c488d31b6539561a22ac458d317a314ad)
(k 8 18 0xd319e1a63289b0d313633c22c489924f8678ee3541aa698f620434c6c8c90ca1dc408d5284284648971aa6d8658d50dd18a33c6a8cd3246b9520970d21b4a30e635444866855122354a112a2646b82546b8cd32c4b8cf0d228c4c8d90ee5297a1ae25c4a8a51321dc6a8d929c087364498a319e25c6993a2a4448248751524a8a51ae1121fc668670e628c418931aa1c4548a71b25e8992ac34c25cbd18a344224548d913221c4b84391a2f46899e10235c5e84b1063746d9565685e86789b1021dc4699229c6a829c5e8d33246b88f10e2546a9a20c51ae23c6a8dd10e29cc914a234a10d30a222c4d8791423446a8cf27c344508dd2b43746a8bd1265482943988113633c688a915a649b61a232c6e956364af))
set_option maxHeartbeats 8000000 in
private theorem closed_13_81 : ClosedState 13 238 (0x8000000000000000000000002000, 0x1000000000000000000000000007f0008be0000000000000000000000) :=
(br 97
(k 6 16 0x910c512e35ca913236c1a64b8d528c3989f19e0c91aa35ca91a64e84e8cf37414234cc51ba3646d95e19e568658d72ac1ba6285f13a21c468d312e214508ab15a36cb1)
closed_13_80)
set_option maxHeartbeats 8000000 in
private theorem closed_13_82 : ClosedState 13 238 (0x8000000000000000000000002000, 0x1000000000000000000000000007f0000be0000000000000000000000) :=
(br 99
(k 7 17 0x2f4a51863241865e8a50de27ca11321326e836c2492615c318bd0f61424f8cd19e3746594e34419e1cc9514621c408db1aa33432ca51862f46b95609f1561b24c88d0ee2f4670cd17a3148b0bd18a4183388b14635ca72b432c6c8ab13230cb1)
closed_13_81)
set_option maxHeartbeats 8000000 in
private theorem closed_13_83 : ClosedState 13 238 (0x8000000000000000000000002000, 0x1000000000000000000000000007f0000bc0000000000000000000000) :=
(br 89
(k 7 17 0x408971b235c354a11ba19614a2b8630963645e8d32c43544b88d1ae3743086b8d52841a6508cf29c9f0b11ba2743a8811066185e8cf0dd1022c4c326414a668c519e2044186692e1aa498cb186264578a736c1ba30cb114a1e46c8cd19e20c6d86c8cd27cab0a11ba2c4498db0db0f2628a31b2568578ad1b63746786a99a35ca9)
closed_13_82)
set_option maxHeartbeats 8000000 in
private theorem closed_13_84 : ClosedState 13 238 (0x8000000000000000000000002000, 0x1000000000000000000000000007f0000b80000000000000000000000) :=
(br 90
(k 7 18 0xbd0d12142645e8d524c2f4448c919e13633c790aa28c2f4558cf24c4a99606a8dd146548f2598c704d89217c3a8630ee27c6a8c713235c5993a1963245e8c71aa164498a30f62cca70cf1ba2cc4c94a0f626c538bd1960ab124d11ba2ccaf0890c51ba3c863192154578731aa1962bc6a93629c4f8c70c91864e89914a588db)
closed_13_83)
set_option maxHeartbeats 8000000 in
private theorem closed_13_85 : ClosedState 13 238 (0x8000000000000000000000002000, 0x1000000000000000000000000007f0000b00000000000000000000000) :=
(br 91
(k 7 23 0x6687b1ae33c6c8648d71ba498a311a25433c911a618e3742d8bd12630c488d32844b8679b618e33c618dd12e34c6d88d274274488d31b236c4b93e1b22f4688dd19a33c6d8d329c18a408d71422f4308cf1a6374b309b0a136c678bd1a6374a50cf1861ec528dd1b65a86d8d117a35ca906c9a233c528b31b628c5a8dd0d12a4ab0850b32846c8d1085142344db0c51a2578599a61a63244589b1b21b49f0db1925386d96a2a4b1)
closed_13_84)
set_option maxHeartbeats 8000000 in
private theorem closed_13_86 : ClosedState 13 238 (0x8000000000000000000000002000, 0x1000000000000000000000000007f0000a00000000000000000000000) :=
(br 92
(k 8 28 0x4b8d11ba0c91a22048b19a31c448dd28c6a82c46498a1946688f0da2343b86494637428cc71b2354a10c911a364688638d12c46993a17a19c6888d1aa4a84599e0cf1a2324638d52f45089d0c31a65893206791631ccb1b225c6e83546e9165183146c99625cb12941aa418b111a274678cd0d525c274c31ba1aa30ca11325985e8970ca1b4598c311a37434c6c8b32846782cca11b24e83394a254b70cd19e11a6c8671ba264588b30b3354698588c9294a70668672f4678d50d110e588b31ba0d920ca50bd1aa538678dd2dc4c9560c51aa30c338cf1e44e8910cb15666952196154598d90d528c3445896e2a434c688cb2542f46a8cf1ba19c6c9565785e8d90bd2ac2aca30bd30c224678d92bc5495a0c919e658558d52bc5689914e294b5)
closed_13_85)
set_option maxHeartbeats 8000000 in
private theorem closed_13 : ClosedState 13 238 (0x2000, 0x100000000000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
closed_13_0
(br 112
(k 7 21 0x748a718620415a658b33641d2668d92bc3645b8ab28c1d2668d92d4244598cf0cd136528a91622b4bb0d90e9334488c3156324678a91762d45886694e4e82dc3e89d1922c46188714e2d42c4bb1466691e1762f45c8b1152274478b31462ac27c748bb0f217c5592e33412e28cc52bc364748b929418c518a91665b8c909f2d4c10568cb364668bf0ee2dc4a84e95217e5a8c10c128c2eca517236c990a3162244648ad0be6e8d7)
(br 108
closed_13_4
(br 75
closed_13_6
(br 79
(k 8 25 0x2b4669a637c22c368b719c5289518a19a58871112344162498e71961be618ab1e46e8528b315a30c6e8731923447f0cb2441926f8cd0c9162698dd2ec38c628911322ac6883c9762dc368c31ba354a30df17638c6e8b71aa30c6b8bf2a424c6a8690db294b50bb09333417c4d8d71ec558d50e61aa3f8b51461dc6e8b33a42a4588dd186244388ab0489a6334a31a2324658e32f418a39c5e8e934ccf0cb0aa0d43441e8bb16232ce705f31446832cd30d339c3c94a17a39c6d96a2b42f47399219e36c468c92a4146668c92dc6f8d50cb2ccc10cd0e62dc718dd1523246a86598237c2dc6a9d20d1334558dd1a65e8688c90e6294d70e91aa36c6096a19a34c658df17638c6d8c12ccaf)
(br 73
closed_13_7
(br 81
(k 8 28 0x1a62643c88911a26c388d71b633c5c9ce15a2546d8cf1be65836c5c9163b81727390e234af06e89b196304d30ea2e46f8db2d434c2e47506633c31c8116a0db124990d32cc658c12f437c6986e96a1b65e837cb915a3d8cf07718e1ac3e88d12a35ca930c0ac2289111a3043787b18e2742e4af0db2d4244c33341ba4c8831662045685a8dd2f42f4608f62bc1ba2f4148961ba3d90e36ce30c705799a438ad17a1ce2f47b1522046188d12a6881bc4187f0ee21c659a223c3a8d71ba30c6f8d30c12d46d86f8db1ae5c82e4752f46785e8cb1a2719560cd2bc334bd1663446e9d21c63043a8db1be0c73446d99a2cc6b8244cd3a4548cf0dd30cb70608dd39c38c3788d32c749760e7264618a90fa34c6e8e91662ec34ccf0d32b47185c9562dcbf0cb15e23c15e698d1176558b719e1725e8439c6628d5)
closed_13_16)))))))
(br 116
(br 112
(k 7 22 0x17a1bc17c8d1c60c52bc739222542d45988111a1f43b8ab12a2f4930bd25c38ca30933742fcb90e7274528c90a31362242dcbd13a3447199a0af2f44f87d1922dc4889d16a24c6e8b30b32945c8a70c32b4bb08114a29c5b8951363546d9a617632c5b8a51ba24c4e8b112a2d4558b91ce1dc6d8e326412e1d4bf15e2143389d12a354738e309d15a5d8668d51fc6e87196e1a6588698e72d4a9)
(br 115
closed_13_20
(br 113
(k 8 32 0x17a5a8db23c388a91720d51b65792e1ec30c6489d22c4c85c88b234394790bd2fc428d705a95e2fc6b8b92cc394638b51920bd2bc8b1321ec5c8bb17e2cc6b95a0c9394ab0b51ca11a6386396e35c930618db31c8906f1522f46a8c919e35c618638bb2cc3e94218e2b45f8d712e18c5c8569821b65a8b729c17a3045989717e728b71ae36ca50c11ca31c6d8d515235c394a5166518304a71462a4588ab17e1aa6187293215e5b8a5166186678d70d736c8104583912e2bc5d9ca31ccb0e518e2345893e18e16a23cc313e2546a8318a316a538cb1b612a294b70e218e2d4a90a92b46b8cf17a4182dc5a8c911e728c70ce3044f8bf1462b46a8a53141aa32c618bd1321e43888d1562744f8628c3204518a71422cce526c33cd1)
(br 79
closed_13_23
(br 80
closed_13_24
(br 81
(k 8 22 0xfa2043088b1522345a8d918a3743442b8dd1ca1b23ac6e9360ae344c90bd2345489d2dc364468dd29c2944686e94e224db0771263143149b0f61044489d16a364668832bc3046e88d12a11e528db1022dcb30dd16624c608cd2fc394668c113a2243346495e0cd2bc529661a2418304eb29c24cbf0bf2a4cf0bd12e3743446494e0f2578cf0a73642bc6e96e2fcc309719e17e4985a95e394d30af1361a44689d0da1dc6d8b90eb116274451262ac698bf0d92ccd70c115235c5f89d19a192678618c1172728b70b91ae5985998a638d5)
(br 82
(k 8 24 0xe506e8be1ca20c648911d63f88f19e35cc31260688cf3947590a24c6c8cb2cc19e374e51d62245997e0eb2146c8930d125c659621ca1c432c9d2e4374758728650f6374b3126354394c32d430c3e89d1d62c43647596a2acb705c8d91ae324eb36c33c4b8451261ec6188f17e2dc658618d93942dcab2f409d354378bd19e4b8db1b22fc648ab06a94e33c648bf1fc2f4679862dc6e97616e32c5a88f1022fc29c5a8b717e5d84599e394d30d111a20c758c91a61b22345e9ae1865a8db13a2c434c688db2fcc10598cb122538b71a23542cc649d61aa344d317e0fe6098a1ba224558b516623c6c819e3b88a5b8e50bd16a224378b71b2688658531262246c91a0ea224d31821b224c448d3196126478c1314cd)
(br 83
(k 8 23 0x57869196354712f40f25e8d31aa36cb50eb1ba11a408ad136084318578633543d98a1ae3ac2d43f88d1322298e18a34c578d917a61836caf0d232c3ac5a98a2f48f0498af1162acc732415a6387b13226c1ecaf17a25c3888f1aa2d46e8eb3940951326a9d635c6e87596a3946c9661a6394658db16a32434c730a22bc3885a9221aa31c6c9d60e64d8b31ba5d835ceb0fa1b4648ad1a63545a8b318a15a3244787731c5d97217a23c598950eb2e4698c31763745a8c92dc1a6568c50c61c45c8dd1ca2f47597e0be1a45588b17a35c35c5e8d930c31c568c3166649820bd3ac6a8ad0b934c2f48f1920d32244587718e608cb16e2fc34c638eb30c598dd33c0ab2f4eb1ca2344888306919220c489161966986a95a17a608cf0912fcd1)
(br 70
(k 8 21 0xeb1a630422c2f86b88b3ac698d513a5784585f13a1f4588d31563f835cd317a498698af23c0951a66a95e628698d70ea5f835ceb17233cb306b8b133c5f8b3132314688bd2dc09a5786b92625424cb910a2444c8b70611a61ac6a88b1826798e16222c3089106395e2dc358bd1b61b4598953ac688cf1826486488f19e2dc5e86297e2cc3549b1a23ace5023c599021e4448b12bc5488b1221522c4c70bd3042bc488c51aa23cc916e35cc30489ca3ac6b8728d722c628378bf1ae2ac6286b926394c71b66586387292636c759b208f15e5587b1123ac1962acc51ca344b30af27417a558eb13a10232c1b86f0ee344b315e5b85997216e274c90bf2642ccd50d10f63044988f0da2245c8d52a42045487717e354448c90f61aa3e8990c92443098e364cd)
closed_13_32)))))))))
(br 115
(br 113
closed_13_34
(br 112
(k 8 27 0x5f8df17632c6b82545f8d13946b0cb1ae3a8d50d11aa37cb10bb1522c49104f98237c658d10d113e558d51fc6e8354df1ca538728688fe1ac2ec7516229c5e8b9294156728bb1be32c3a87d10623c4d8a51aa2c4354b30e529c6e8d724c166729921ca37c6e8d72843942a8971662bc588d51ae374870c112e124648b917a344598d53141aa2144a84d13e6f99e1be2d4578b10df12a598d50cf2846b84f89530437c728bb15e35ca91ba4e86f8cf0b31724e8648d512e294628b924c32c368cf14a2f4bb1561be588598791462e4368a92bc6b91a095172314578be1d415a6f89213a1fc438b113e2bc568d72a41961d4df2cc37cbd142374538c91a244815a608bb11a2fce517a1e42e4971622cc4e85995e1822e4a311e314658cf1ae284c3)
(br 80
closed_13_36
(br 107
(k 7 22 0x3347581102c4c11aa23c6d8dd19611c558be1d6229120eb22c669460c53ac588911a2468b70bb1b63ac4a8cb15628c4f9321562645195a02f9822bcd113a28c658cf18a2f46e8db20c1b6254eb122264528b11ba4982f4ab1822b45189710e2343048f089264344538891822641825e8b52ec950a70ea2d49f1d624cd30a315a374344b5162598678b31b6314c3)
(br 74
(k 8 25 0x2fc6f8eb0ab36c3ac750e50c624c4e8911d62fcb707d16e2ac4584b13e106608b513608c3b8e51ba5d8c70a90ea3742ec7593227c20c6e89315a264ab16e354cb06d9aa2245f85b9a231c8d027cc115a658609762dc5f94e1b61a6264419a21cc3444c8791d632cc11be374264e529417e4986b15a1d46989b0c131c5b834c3e9822dc2394e6487287299231c4e8638af1b64486a9760d3354eb0b515a374649962dc324a72cc2bc2bcd112e2fc6589d0d324c6f8648db39432c5f8df16a3942647b11a294bb1665c83ac6a8db34c3c8bf156374398df0d516a37c8918e20c2b45b8550f22245a99208934c759821d6538488eb18e374bb07317625c5a96609b0f61cc6f88f12e2ccd31d65c97a14a29c3a8851762ac4b8af11a2cc728b713a37c5f8a90bb1ca36c548b32e41824587b0c12a42089b3242a4558991920b41c89b1ba224539966185a86589d14a758d50bd1365c88b19231ccf)
(br 82
(k 8 21 0x758d316a2e46486898217e1f8698d6192234688cf17622c758b5394304458bb0c1394a70cf1ca196538b91261ac758d12c41a2608df0c12d43585d9ca1925f93e1aa3043445d8cf1ca538bf0a627caf0c915e2ec588d10d10a2324c131c28c3a8b1172264b70bf19231c368b91ca1aa358d136c192728df0fe2e4689ba0d33445d87517e1826386893636c6e8489ca5583aca316e1b65c8758db2fc4f8d11763042245c8c929c6e86f8db18e2fc6e9565e8324a316e3046986097a16e458c71ba32cc30c30df176458db17a3444f8c71561be344c11aa1823ac6d8bd2e4c5)
(br 83
(k 8 26 0x19a5d8c1156354628668c11ca3ac6d8cb18a5883c8bb20c3ac3e88d146274578bb1ba334890cb0c61d44d8df1ba28c348af1123ac6a8db0db314930728df2c4b30b31be374628cd12226c37cb11261d4b90df1ba3446d8d518219a2ec6e8db224bd0eb12636c598304cd1ba37c6a8db1a22ccb10d52f46293e0c121c3d8a31262345589f0fa374628bd1ca5f85888d1961664f8589562fccf0659d6334728c10b91825d8bf30c2cc5e96e1b6334688cb18227c2ecb31ca698448608419565886d98634c5c8cf0d20d3124d50619ca37cbd16e2fcad0569a619a4885e9821660f4578cd1462f43d9ca30cc9)
(br 106
(k 7 24 0x37c7910a1f46e8712c4418891a60bd1764d8cf12e3ac6e932132468d10991a6314448d10fe4e832c8309e1bc32cb113e21c6e9521522644d8db1122c44f88b11a23c6e8cf24c6685d89919e2c44d8698cd25c499721a62e4669920b30c23acd319a2a43348b1b632cad0629662ac698b109d26c678648b12e46686795a3746895e1a2374c10668d31d63242b182374688bd15a5b85c8db192344bf)
(br 70
(k 7 19 0x588a313a36c6182accb1b6548bf1760ba1cc5d8af12e1ac678db3ac3946f8c716e5e832ce50af2c4458930a31cc5f87b03a95a638758db2f42c47596e244394cf32418e548b71621943589d17627c388991d666831c4b893166244ad097176658db19a628758b317e2ec498cb19a19a2f4a905b9d66d8c52e41d6648991522e4448711222ec5589319a36c729a61660b728c4f89d17233469891162358690329ca2e4cb0a91d620cab17e314d1)
closed_13_45)))))))))
(br 114
(br 117
(k 0 0 0x0)
(br 112
(k 8 19 0xdf16a2f46d8608b91322144689d30c30c608bd1be2e430c831a24b86f93610a4786b8c3182498274c318a2e46a8a518251830c810df27437c9711e1446b8cd1aa5382e4c316223c4d8d514a2a46f8951ae5582e4d117a334518c318a364af0c109b2f43545c8971824982f49709e1343e86d10a244a10cd18625caf0c11aa5186a95637cb707b18a30c304628b91aa518af0b926c1dc8f07518a4b8498a117a26c4b8c31aa4f86a94e2ac2dc628ab1525897e12e2bc5589f11a1823e86095a20c4a8a919228c4e8d914a186538d12cc2e4528c108d30c5382495627c5e8618d125c1a22495a1726285695e1825b85589f2fcbb)
(br 104
(k 8 24 0xdd06e9365b8418d71361a45b8c730c1ae31cc31422dc478dd21c30c6792205093630c488772642f88f1ae4f8d50c318e1a46a8911ba64811a428d90ea33c659862846e94a0cb30c6a88b0de37c5b8dd0c726c5d8619465385286486a87d28c398df0d22a44f8bb284478d70a926c5b8d9186186324a72bc08520c53986374374a51361ba4f8af16e324b30cb14e2446b86594a35416633c6495e4585b9361225496a0b72bc6c8519662744d89914a5c8648d71022143d88b10e234478a714a0b72846c8d726c1be508bb11e35c5c89b1b25786c96a1b22bc59952588678a70f61d4588bb11e2d4608c731430c598cb1721d434877162172578d718e1bc5086594a374cd)
(br 79
(k 7 19 0x578d70b7364718c502dca938c569861c630c6f8d729c30c578931422acc70ad14e23c3d8a31262ac62982136334508c118628c30cc518e5e86e85e8b51362a4668dd0ea284b719e35c6a8c70d7304bf0e317a2fc608df08530ca504313a37c4289b16a1d45b8cd17a3742f4e30d9182538a517e2bcb30bf1823544c8b51be29c2fc6389911637ca119e1be38cc50e32f42fcb33242fc38ca118a2ac578b5192374bb)
(br 80
(k 8 21 0x3541c651982274468df06a8c136c6e96e32c0812dc5c8dd26c7198a0cb2dc7198e2b41b65c8d519637c6b86b8f61967185198e304bd0b90b92f43d8ad1aa31c6e99a18e1b65b87b0b925c668c51ba364af0db08217c3488511621c5e8d71c60d52e46295e3346396212638c468579962f46288b1623346c99215e32c3b8ad1aa334608d90d91266499e1be31c4e8cb0fa1c46488d18a1624d8b715a33c36c398b919233caf1ba5d85887b0fe2bc6e8df09b2f42e48b1920ee26c248bd0e631c648dd2ec2346a89b1822ec639961ba678d9294126324d515238c628d708b0de324718c52f4528b108d19a26c5d8a533c28c6587b18a304498b12dcbf07711a24c6d8b118e3646e85897a2fc37c6b8dd17a6086d8c93146684e8c716222c6d9aa2dca7)
(br 81
(k 7 21 0x2ec5c9b633c618cb06b9861ba5c86f166196528993641326c8dd2dc2ac5b8dd38c2e46e8c31ae6082fcd91261324288d29c234348bf1c62dc3749709713631c3c8db2e4bd0d711a33c304c32b42f436c6b97230c6c95e1822e4c50b31322ec638cb11a30c718a7156314314cf324374608ab10e1ba4186e8fa26c3248f0dd37c678db11a26426c608b91b659833cc31366585c8c1314374ad06e99226ce31ae548d5)
closed_13_54))))))
(br 113
(br 109
(k 7 20 0x264658d511e18e364970d529c70863881132354ad0d912a2944e8d527c2b46399e1b215e33c5f8d125c4a88d1c25b8688a51c21c25b8cb192354850d92ac3446a8e128c364638c91c2548528bf2c4598d70c716e2c42e4ad16627c518ab1b25d8dd)
(br 101
(k 8 24 0xa13743e8eb1722b4468d52bc5e8c906f97a2bc5b8cf15a3243ac5b8af2349118a15e3744f87596213c698c51aa458578d51a6314354578cf22c2dc578d5234a906a9a637c488bf19e3ac6892e1a63544d86a91a37c6889518a2a4314971d66c84a8eb0ea33c548771a62dc4b9321be2ac5f895132324508d11a63542fc9729c33c4f8ab1a637c37cd10952645483a8a91ba26cbd0d33146a94612e3246e87914e2ac5f82fcdd1922344b92213e3541e8bf0da364af0af1ba2545f8912dc6882bc559ba324628d91aa518bd1865282bcad08e1dc4b85894a2f46f8c530418a5b89714e34c478a117e3746f86f8d51ba4f8990c515a354a31625d8338d913e2dc688c510630426c699461125785b92216e314688992b4234a71760b917e304ad12637c628a513e14a489160b92f4568bb2a4c7)
(br 71
(k 8 22 0x810fa224509aa3746789915a3ac6885089d1a61dc578bb12637c4c98e0d51924284e8d324c5796a1d60d32145796a1924988115a26427c6b83934434c4e94e1a66e96e15e284bf0509be31c688eb0eb29cc30bf1a6344678c316e3543ac538bf1aa5a9c217e2d4558831261c430c6a8d116a2fcaf19233c1566f86498e458dd1c25e81bc448bb17e6f8ad16e588578b50dd2ec19e5a8bd28c568b71d615a5485a8ad31c224bf2cc18e344b519e2bc2745a8eb1462647710e1bc3d833ca310e2344c8af14e2c463926122344398eb15e264a10c9152284488d11d63845795a2cc5d86484f1a22cc638a12f42f4638c914e33c688bb30c6f9820cf1622b4eb07d31c438758cf30431cd71aa374c5)
(br 70
(k 8 23 0x15e344b916635cdf0af142274429aa1a64986a95a27c37c5984d10a1a6688eb2dc2bc498991a61d65099e1d6344ab1b20d91bc498951061a233c910eb2e45086a9561be5b97a1be1b24c8a106c90e4889f0df27437c9714a2dc598ab19e5f86c8d512e344598df3042fc2d8eb16e1aa6b8698eb2743646092e10e4298a0ce2e4598af1a63ac628b70c516e20c5698233c24c578c10c227c4d89918a2dcbd31c27c5786a8c120c2bc871621aa2e49317a1d65986c95615a5f8d138434c4e8c5087106274538ad0ae6a85e98e0d514e2586f27c2745e89f384354699561822c44d8c51d65b9761be3543046f8b91222ac6988b2bc3546f8bb2842dcbd0cf27c3ac698e131c31cd91ae5486a8c11261c43d8ad1a217a3147587d2dc5886394e10e29c4a8a517a1ec5d8c513a2445b97e1822dccf09f09f1063082915a1144587d2a4c9)
(br 79
(k 8 24 0x9b2944a89d1be37434cd11d65b8a10eb142384bd0a11c22c4cf04b96e1ba6f8e10eb19e35c4c8df1b2519660cf37c518d917a558374df1d62ac7087594610a2dcd92b41a6384a30b11c22f46e96e2b434c8b2fc16e28cd931437c528bd18a61835c7d136284328c31d62f42848317e17a2fc6c8eb16e568e131c2dc6884589b0fa758c50b734c509921be142618c918a384d50699be26c558671421be5286d1ba2745f8c31923542dceb0bf1924585f8c931ca70df1ba3645b8c70eb3243249d1621f41f4648831161a4678df2b4364c51a61a6374488e128c6b9520952f46a8ab0ca34c4e87098a2fc6e8508c531cbb)
(br 80
(k 7 22 0x6b8a512a598a91263846a86f8912e42bc5288330c1aa5784f0de28c4c8df304374c506b9861c4378e11a23144c8951aa2cc5189b1ba5e8428d71aa374c905e8d31a26f9620c918e2f44e89928c6a8c11662c4cf0d30b937c304c70c73643046a992538368df0c72f4578b11ba5d8314c10fa2bc5c8911c22f47587b17635c6c89d0eb1a6678b116630cbf0d916237431ca318221431cc918a2fc7086f8eb10a6b8af19e354ad)
closed_13_62))))))
(br 112
(br 87
(k 8 25 0x13e36c1ba4e8c110233c6d9961d633c5e83b89f30c1ac931066283acbd0ae14c6e8cf0cf1cc3149f11e36cad0cd06d95a37c850ea27c4e8dd1622dc2dcc526c25c418c310236c678dd12623c4e86e8ba15a438698eb1761fca50c526cb30d31062c4488a5186314d10bd1be2dc2f4ad0df18a408d11b65c86288316218a4f86988318a688688cf2cc32c4687711e34c3a9861a630cb70c52e4a105f13a1c45b8a518a19e34c831262e46d9ae07536c344cb0d12cc3445993e24c6b8b90a52dc758758cd1ae628c10db1a2619460df344598c51862b46e8b91b65a8568c518236c758498c12cc2ccbb0b328c3346b95617a5c86f93615a314a12fc2ec6e8cf0aa34c658870bd1be334bf1721be3345f94213a6884e8cf1ba154439660ee2c44f96e35ca90eb1be34c5f8b10dd36c36c5899e33437c9b0db2e433c448b912234c2c95a35c314618cd16a26c6d97a18a274528591662e46e976538d9)
closed_13_71)
(br 117
(br 105
(k 8 27 0x518ab0a11966386a90e1aa4785e92217a32c5087f17223c688db25c2b42ac7f11e284488a318a36c930bd1921d42f4c510e1aa36c5e9264d8324628d51ac3545f0a61aa3247f0952344d88111e32c448c71b6284af01fcbd32c438a312a23c558d111a36c608c927c21c4b8a10bd2bc4f8db2c43145e8dd0d136c374658d52bc3749f2cc1465e86a926166578911423446094a1a236ca708f13e2c4428c113232cd706a8710f2568911462544f88d14a35c598a719236cb70b11b63045689f14e35c5b8dd2fc374638d51623142c45f9162a44f85795636cc30b916e2844787910e2044d89f17e294cf)
(br 103
(k 8 23 0x609ae0c12243b94e16e3d86c8a52344c86297a1b62d44c87923c37c5e93621c548609a20d935c2346887d29c35c9b09323ca30bd19a29436c4b1121ec689421a22d4508d91363345e93e16e2645e8a90cd17a4589f0539822dc7b0a923c0e66086917a4a8a30cd1a25585e9365f86688d1522e46f88f17a344bb0c519a182264a71762e4c30b51ae1ae3645d8b92543c8608d721c4f86b8b913e3e85f8bb13e2e4bd0b91862dca10d712a1bc538c328c4d9960d73143f87b0a52345082e4df182538d11861b635c5094627c658d913a2dc5586b93612a234528bd2ecaf0a716a30c6c8658a722c468658a51ae2e49d13611a2145a9321b24f832cbf18a35ca912e58836c5d9723444f8a918a2c4c7)
(br 101
(k 8 24 0x1ba35c5d8a919235419a2e46b8b51aa6c88d1ba2ecb70d921c172548a71ba49817e2d4d91761146689912e2c46b8dd034ad06e9622dc3c8cd0b12b44c9021aa35c538b51762fc6f8dd2542ec548891b21f42fc448dd2c42dcc90b112229c871ae0b119a25c2281a5693e12a2e4458bf15a3742988114e364af0bb19a2fc5688d1722645b8a92843246a94616e1446a8a109d27c4b87714e0cd27c8f1321322d4a930c1dc408bb162186468d7045962448971522542c46e8d72845189916a1aa2c4318d913230c5a90e16a648378971b2264548951925b9660d72cc5487712a1924f8df3040fe24c608df146438d516a1665386489f1462cc268752545d85d87f14e4b85a89517627c9119a26c5c97a17229c6b82c46f12e2e4930b117a488b705b9164c85a9662a4c7)
closed_13_79)))
(br 111
(br 95
(k 8 27 0x6d86895e25c538d90629122d46a9461b629c9d0519a24a83145e9925284789d1b224c364652443545e8a712a2d4529320a229c2f8530e631c4d8491263545d8db14a334354448af0e62949d0d928c4c8d72ac324354db1b21b25589118a294b10af14e28c4e85e9222645582645d8d52243f8a318e1343189d254274a519a2d4b90b90b92bc194428770d22645c8c5274488cd1ae324a90648b232c6d897122264548548bd2e45585c8a9254c30af10e1ac4c8cd1522445c86494635c618618db2ac1865e8c918a588bb2b42e446895122264668d10db23c529a61621743287115e2245d87b1262b4468bd14a35c5a86c93234c548cd0c31b62a4669565982a4d11a61cc6489d18626c598db0b9166588a51ae314b7)
(br 93
(k 7 22 0xd118e27c6d8628d728435cbd0d72a4284468c30de34c6d95e1a636c6a8c929467831cbd18a36cad0d70da2bc4f89115233ccb0cf2dc5183687b1ae2944f8b70e21a25089118e2b4a702886d1063546197a24c438cf10a2a4578a71462946d9561aa2dc638cb14a30cb10b114a2642bcab186284324a715a28cb90d31722646d8a11ae598528ab10e0b4618d713236c5c8ad18a5a8dd)
closed_13_86))
(k 0 0 0x0)))))))))
end Case13

namespace Case14
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 14 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 14 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 14 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 14 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 14 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_14_0 : ClosedState 14 238 (0x440000000000000000000000004000, 0x80000000000000000000000000000000000300000000000000000000) :=
(br 82
(k 6 18 0x418488c117233c6b9563845e85c8d71322a45e8e118e2b4790608923846b91a17a37c6792e1b25a85c8a930c6686c93e2c45f8bb)
(k 8 26 0xd522c608e107096e5e8bb0df16630c5c8bf2a46585b8b91be21c3d88318a344354af1861c2638cb24415c3988f17e37c618cb17631c790b716632c6c8b91c24e82f4c11aa364578c31961966f8c52242e4d70cb1823644389b18a2ec7096a16e274448c518220c6b8df1b21ae598cb0e116e314bb264334628b917e2d4648df17635cb105c9ae1722ccbf18a1e45a8c91c2364950b91522445b8df166364384971961963c8d518e18e384831821ae2ec6196a314ad0e11822dc24c618d90df184188e11825c82287b1721bc25c378ea2dc458d9244364b1091186324328d71c21cc5993a16a2e4198b126c172578d917e4f8648b9314ab0669a22e46c8b30d91a24f837cb92ac3345c9321b2588c118a3247f0d11922fc4b8951362ec708ad1861965985b9821c2638689ae182588608d912a30c708b12ac25c3c8c93148d0c910e32c4e8ad16a35c618c718a264cf))
set_option maxHeartbeats 8000000 in
private theorem closed_14_1 : ClosedState 14 238 (0x440000000000000000000000004000, 0x80000000000000000000000000000000000100000000000000000000) :=
(br 81
(k 6 19 0x2fc5c86f0f62dc63897136234678870cf30c6b86b8b92b43447088d1b2578234931b2588bd0569262f46c86b88d2c45b8cb1064e8d5)
closed_14_0)
set_option maxHeartbeats 8000000 in
private theorem closed_14_2 : ClosedState 14 238 (0x440000000000000000000000004000, 0x80000000000000000000000000000000000000000000000000000000) :=
(br 80
(k 7 21 0x4d8bb0d217633cc10ab19e24c791a21766486093216a2ac6492a2a45c8cd04d0ae35c548b519a25c5d8b92bc6c8324d509332c3797e172324688bb3147084c891112304398c515237c6c8e12b437c648e110e2646b8ad19a588498bb13a3046c8e129c35cbd)
closed_14_1)
set_option maxHeartbeats 8000000 in
private theorem closed_14_3 : ClosedState 14 238 (0x400000000100000000000000004000, 0x80000000000000000000000000050920008000000000000000000000) :=
(br 98
(k 4 14 0x14a21cd31123545389311e324354bf1562f46f8bb)
(k 8 23 0x9d114b31b633c559aa1361662ac6689d21c36c698e30e61945c87b25c6786797623c19a4c8c911233c5d8dd29c1e46e8c90c20c45c9ce6085d8791c621c698cd15236c599be0871b21bc33899102274b31aa0d9324598d533c718930cf1ba5d8db0c937cad0e319e21c4d8d31ce19e608db2d41b2568cd0d9062224468db2cc558d519e23c738e308d19a354738df11e33cc10bb1be364718db2d45c85c9ba5281e49703d88a2b4b30cf1ce294388730d621c668609661bc5c8b51c64d8930c136c36ca71565e82ecdf1aa2b46e86a96a2f436c6994a5883044e8cf2ec2d46a8db26c2e48f0c1176538538cf3246e83344515a1823246c8fe33cb317a2c4e906a9be334718791a62ac4e8668a71224488d19e1122346796609537cb90cd10634c5d88b2d42ec668910f25282d4d33a4c305c9d21166a8699622ac4a8b318638c364698b312622c4b95a32425c7495239cbf))
set_option maxHeartbeats 8000000 in
private theorem closed_14_4 : ClosedState 14 238 (0x400000000100000000000000004000, 0x80000000000000000000000000050900008000000000000000000000) :=
(br 101
(k 6 18 0x6f90e608c31722c456852916274678e90df2ec15630c589be4a824cdf1a620c678bb2d46d8458ab11e2e4678bb3145f8d5)
closed_14_3)
set_option maxHeartbeats 8000000 in
private theorem closed_14_5 : ClosedState 14 238 (0x400000000100000000000000004000, 0x80000000000000000000000000050800008000000000000000000000) :=
(br 104
(k 4 11 0x668d91ce304224a70cd3146a8dd0bf2a4718c9)
closed_14_4)
set_option maxHeartbeats 8000000 in
private theorem closed_14_6 : ClosedState 14 238 (0x400000000100000000000000004000, 0x80000000000000000000000000050000008000000000000000000000) :=
(br 107
(k 5 16 0xdf15a124558cb0cd1dc448658fe2343086693a11236c6892e2e430c6588117225c4d8db2d46e8e9)
closed_14_5)
set_option maxHeartbeats 8000000 in
private theorem closed_14_7 : ClosedState 14 238 (0x400000000100000000000000004000, 0x80000000000000000000000000050000000000000000000000000000) :=
(br 87
(k 7 18 0xd51962ec32cdb1be1aa3349909512220c5d9561aa618bf1a61be3345d98a056114628b91566486a86d1660ec448a71b6304658c93a42246a8d337432c6f84f0b238c488b91ba34c628a71b65a8608c51aa688324df19a6b8d9)
closed_14_6)
set_option maxHeartbeats 8000000 in
private theorem closed_14_8 : ClosedState 14 238 (0x401000000000000000000000004000, 0x800000000000000000000000000d0100000100000000000000000000) :=
(br 73
(k 6 14 0x4f86a9722b431ca716a33c0fa21c4c8cf0f25f8df19a458ab1d2156274678d512e5b85688f1563346e97612e33c538ad1aa2746688d16a2ecc9)
(k 8 21 0x14a21c6789f0ee1d24a86788b13627c589ba2e426c6a89f0dd0ca33c659325f8608b115a2f43749d12a1c4194b929c18e6e8cb15a2e46f8bf0961cc890589a62e426c4f97e1724a8c71e426cb70bd16e09b12c358772942cc5f93e18e2fc5197233c2e4568d314a33c8b25c136448698c7122528c11ba1b44f87709f2e44a8bf0c72c42c44493a09532c608b719e2fc6e9325584d8770fe2745585189913a1c4609061563044d93e25c4a8a516229c264ad1525a8588ad1a633c358dd0dd26c4586e8cf2ac4a826c5589713a5b8cf1ba2b48916a6484b8b71922fc558cf1ba5d832cad16a274528a90dd2e431c698b51ba408cf0cf2ec32c5d8cf1726085a89518e174698cf0b52645d8bf2ac588639aa1763745f8973248d0b71d20a72dc749221c4588810d62fc1625b8bf27c19c4e89f2cc1664f9722eccd))
set_option maxHeartbeats 8000000 in
private theorem closed_14_9 : ClosedState 14 238 (0x401000000000000000000000004000, 0x800000000000000000000000000d0000000100000000000000000000) :=
(br 104
(k 6 14 0x15a304478a319617e4185291a3a40f25b8c717e2c45c8bb2ac2944a8a917e264468bd10223c6e8ad1464389d)
closed_14_8)
set_option maxHeartbeats 8000000 in
private theorem closed_14_10 : ClosedState 14 238 (0x401000000000000000000000004000, 0x80000000000000000000000000050000000100000000000000000000) :=
(br 115
(k 0 0 0x0)
closed_14_9)
set_option maxHeartbeats 8000000 in
private theorem closed_14_11 : ClosedState 14 238 (0x400000000000000000000000004000, 0x80000000000000000000000000051800036514a00000000000000000) :=
(br 62
(k 7 15 0x1c613629cbd0df1c626cc90af09d0d329ce706997a678df1b6608bf0c319a38c5f9aa12e1b6608d51c66281ce519822dc5f8d517a6581ce5199a31c378c917e688698cb17e31415e4b8d318a6086698e1964e8d11aa30ce90e9136204498c31b62a45f8cb1a20c125cc51be1a2639761d23446d8c31c619a468619920ec5f8cb19e1466086d8cb314b9)
(k 8 24 0x21c6785a9d23545f98e1a218636c8919224429c498c91b64e8c51c66682a45f8b51c6638344e91aa1dc5a8e71b638ccd136314658cf20430c648e31d20db18e33936344358618f632cbd0e715e3446281a4719ce25c344a911a3146a946374748578bd192448718e72d46d8cf0cd0e221c6a8cf16a324738a727c18e33cbd26c2d4448db136659820c107495e648b529c3049b19e1d25f8688c91c6628dd0af17e659761463a43a46798e36c66825c7499a5e84b81119a28c2298a324b90e919e2245b8db0db2e44d82bce918220c3a49d19229c4d8c31c639ccd0739825d82dca33741ce6099631c7905a9ce05a9d2448bf12e38c628dd2bc648408dd1825e8628e318e2fc5d8af1d2659a61222f4248570f21cc26c388a91961cc6d91218a1e46489713629c810d519230cb918e18a5d8658b71122e46d93a3a4df))
set_option maxHeartbeats 8000000 in
private theorem closed_14_12 : ClosedState 14 238 (0x400000000000000000000000004000, 0x80000000000000000000000000051800016514a00000000000000000) :=
(br 89
(k 7 18 0x18a4687d13a2244186f8d527caf0d539c37c628b71c639cbd1ba1c63744e8b930c34ccf0cd1025f8608d516e16e25c3e8813341825e8e71524d857972648182668d51ba2446d95e748698e71822e4468d51d2658468e71ba33cbb)
closed_14_11)
set_option maxHeartbeats 8000000 in
private theorem closed_14_13 : ClosedState 14 238 (0x400000000000000000000000004000, 0x80000000000000000000000000051800006514a00000000000000000) :=
(br 88
(k 6 15 0x32436c408e33346f837ccb1a24e8d509d1ce5c8738cb1be3f8bf1ba08d16a20c9d18229c5f98e1962f46d89b1022fc538c318e6984d8dd1965d86589312226c3d89d1a23545c8c91ba2dce9)
closed_14_12)
set_option maxHeartbeats 8000000 in
private theorem closed_14_14 : ClosedState 14 238 (0x400000000000000000000000004000, 0x80000000000000000000000000051800006514800000000000000000) :=
(br 69
(k 7 15 0x1aa33c6d85c9961d232c418d517e6386d8a7186374bb0678db304c50c12cc3145a88118e374d308317e34c749be17e20c5a8639ce2ec748a91a6374b10e913630c628bf0e72cc4e8b91ba6485d87b15e28c7486b10e688cd)
closed_14_13)
set_option maxHeartbeats 8000000 in
private theorem closed_14_15 : ClosedState 14 238 (0x400000000000000000000000004000, 0x80000000000000000000000000051800002514800000000000000000) :=
(br 86
(k 7 24 0x679963746d86588311a33c32cb51ba25c3e8d51862e42e4bf31c6f85f8dd2ec2ec6f96218e2fc4b8dd1ce33cb7026ce7186638dd1be5e838c678db3046f98a09b37c719920e63745a8a71861e44586792218622c8111a0cf17a4b8b511630c539920c139c5e88b1f4628bb1962fc314b134c34c3989b1b60cc408871c63045d85d0e337434cc917e354b30933a431cd1)
closed_14_14)
set_option maxHeartbeats 8000000 in
private theorem closed_14_16 : ClosedState 14 238 (0x400000000000000000000000004000, 0x80000000000000000000000000051800000514800000000000000000) :=
(br 85
(k 7 21 0x17222c4b89b0b10fa2e46a8971b66f849889136638dd0d51be22c639660791621c4499962cc6e93a0d537c6398618e6786f97e1aa31c5f89f1c6688688dd3a433c6e8db18e3a4718df2dc1d2578cb16a39cc50d516a33cc90b116a274488c30e2374bb0c50cb2d418a6596223464837c5f2f45d8dd0df2bc638609d230cd3)
closed_14_15)
set_option maxHeartbeats 8000000 in
private theorem closed_14_17 : ClosedState 14 238 (0x400000000000000000000000004000, 0x80000000000000000000000000051800000514000000000000000000) :=
(br 71
(k 8 23 0x12e274328710f21accd18620c0cd204af0f2274458a90e26485b828cbd37c6a8e92c437ce3058879334598e339c2e4cf04387528c5888b16626c3d89f0e60aa448cf17237cc10648e91626f85999a19a5b8cf1c66286189d1022244d8cf1d265832cdf2ac1824e8b10e22ac3c87d1d232c6f8c51525d87185c9822dc628e91aa2ecad05589f304638bd1aa3a4d108b1362acdd0324c139c13e6088114618c288cb2f4304dd0bd2ac618e90549361cc6e8790b629c648e912e22c5d8c32b4d3)
closed_14_16)
set_option maxHeartbeats 8000000 in
private theorem closed_14_18 : ClosedState 14 238 (0x400000000000000000000000004000, 0x80000000000000000000000000051000000514000000000000000000) :=
(br 107
(k 7 21 0x6f8af324658d11d234c6286891a0f63a46389b1a22ec738cb2b4324368cb18a1fc5389b11a28c668931a22b46e8c31b644831c791a618e468ad1362243d8668c911a34c9d14e27c6e9621d22b46288118625c638658a713628c4e9623344f8bb1ce36cb502749315e2f4658b531c36ccd1565c8cf)
closed_14_17)
set_option maxHeartbeats 8000000 in
private theorem closed_14_19 : ClosedState 14 238 (0x180000000000000000000000004000, 0x80000000000000000000000000410000000300200000000000000000) :=
(br 83
(k 6 20 0x35c388771721e4408e31860ee1e45c8e3126204970bb14a1dc7f1a227c1c6608d517e2e4688972146786884f19e4886087b1ae33caf196324598c5)
(k 8 28 0x1a626c4795630c648d50d32b431c790c527c3346399e19e5c8bf14a18e4b8d717a38c1724a8bf17a38c6397619a31c3687d18a1fc568d51a235c528d327414a498971562f4688950931845c85d93a27c648d33041c64a8ad18225c6889d0e32644385b91a35c4f85d97a1ae32ca52d413a2d46498e598304c71ae38cb106498e33c6a8bb13e2cc304bf0c931435c6388f2c4af0b311e2fc558ad15e1923f85693a3546884e8af15a264598d12d4334478d5172324c514a2c42fc718c918a608d319e4884c8bf19e1f42bc8d1aa26c254ab0af16a3049f1a218e2ccb114a35c698608c9166314568a511a618cb2142ec3f8651862741562ec4e99638c950a5314578ad1aa3442d4b10871261bc4887199a3446991e12a608d70bb2e4176638d118a5f8668bb2f4a9))
set_option maxHeartbeats 8000000 in
private theorem closed_14_20 : ClosedState 14 238 (0x180000000000000000000000004000, 0x80000000000000000000000000410000000300000000000000000000) :=
(br 69
(k 6 16 0xbb18e3146b8cb0e21a635cb515e33c0fe234678af13a2b4c72c4608699a21825485d97a09331c538d118a648cd)
closed_14_19)
set_option maxHeartbeats 8000000 in
private theorem closed_14_21 : ClosedState 14 238 (0x180000000000000000000000004000, 0x80000000000000000000000000410000000100000000000000000000) :=
(br 81
(k 6 18 0x688bf14a38c2fc528fa34c2f45f8ee2ec17a608bb1925389d13635c6a8698c72dc3045f8e327c3546695e0c926c6b96a17a2ecb9)
closed_14_20)
set_option maxHeartbeats 8000000 in
private theorem closed_14_22 : ClosedState 14 238 (0x180000000000000000000000004000, 0x80000000000000000000000000410000000000000000000000000000) :=
(br 80
(k 6 16 0x14e344d30721a22f4c11222a4718698cf2ec34c5686f0e2354548cd192458408d312a4e8b30c91662b46088117e6385c88714a5a823c5998e588668d316a31c6a8d716638c9f)
closed_14_21)
set_option maxHeartbeats 8000000 in
private theorem closed_14_23 : ClosedState 14 238 (0x100000000800000000000000004000, 0x800000000000000000000000004b0800000208000000000000000000) :=
(br 77
(k 6 19 0x1a65a8c50c621c4c8d119e2b4408dd0cf18a114318712e45f8b70eb0f21a45b8d117e374bb0d317e6085e8dd1a66c85b8cb1d6728c9)
(k 8 22 0x5d90a284d51262cc5b8cb08512632cc517a33c6e83acc50eb2f4688cf0529d65985e9ba4581ba5e8c319e758d31961a621c4087b0f224c5e87d17e32cc52bc2243c88d11e3146e8b7166344618eb3943945e8eb0cb2cc6e87f0dd3140d119ceb1a64a86995e36cb5013e408cb2944898636c698bb0d31765b8e50bb1bc374bd0dd1d65a85a966186509b21a62d42d49308a2546d8bb0ea1ec2d49f1b22cc618cf31c15e698e51b21ec6e8db1262fc34cc70db2d434ccf0d3344ad0c51d62bc5a8d90bf34c244528eb14234cc301d88117e698e51d630c5e93e15a2fc178631866785f98e2ccc10c51ba2cc5e881176354698638bd1ba6c86a96a19e31c6d95a18e5f84f86918a3743d9821b236cb72e4186354e50bd304678db15a18222c3784117636cc716e2e4c9))
set_option maxHeartbeats 8000000 in
private theorem closed_14_24 : ClosedState 14 238 (0x100000000000000000000000004000, 0x800000000000000000000000004b0a0010ca0e896000000000000000) :=
(br 80
(k 6 13 0xdd1b64f8e50c133c1fc6e8b532c354608e52fc17e234cf1aa5483accf17e3346e82918217e4f97a1b23945f9621d62ec6c8851962d45f9861962c45f8c331c26cc9)
(k 8 24 0x3ac6e86d8cb1aa1d6728bb1fc1ba1bc3689932c1d63949d122628d116a05a98a4688916636c689362c4b70b716a3146a99211a2ec4483146e86b13a224b71ca2eca51323245a8196468992dc9b0d1136234488468a5192244e51765582ac3689b32ca91aa6686a8a50e22c472826c629b25b8ab1a21d611226c2b8991665b8b10cd0da528ab1a2658db27c3746a8d119233432ca933c0eb234ab0da33c378bb0cd274274b50eb16a4f8759526383f8c916a2ec1fcab07f1762ac99162196224629521d62d44593e16a6a8c719e618334688bb136658850639561223f8bb1a21964d9522c40be36c853141662c46290a32c990e51d633c6e9861ca6a97e17e27c6d8a9116344618cf16a294588c70c7364649820c11d63341923b936354cf0a51ba30c728d916a4f8db0cb2ac27c548ab1d61e4bf05f9122345a8dd1ca1b24f8c92dcbd))
set_option maxHeartbeats 8000000 in
private theorem closed_14_25 : ClosedState 14 238 (0x100000000000000000000000004000, 0x800000000000000000000000004b0a0010ca0e892000000000000000) :=
(br 62
(k 6 11 0x3544d8eb0c31d62d49f1b61d63946089d1926784d89f18a3045a99a2ec3142c4629521d6488d50d52ec284c12fc26c6686695636c648c317e33cb705d16236c1d8a10e22dcc7)
closed_14_24)
set_option maxHeartbeats 8000000 in
private theorem closed_14_26 : ClosedState 14 238 (0x100000000000000000000000004000, 0x800000000000000000000000004b080010ca0e892000000000000000) :=
(br 105
(k 5 12 0xb70cd26c6286c94a2ac458b50c514a2fc608cf1b63ac5a93e1962d44586331c33c4d8771b6508e5)
closed_14_25)
set_option maxHeartbeats 8000000 in
private theorem closed_14_27 : ClosedState 14 238 (0x100000000000000000000000004000, 0x800000000000000000000000004b080000ca0e892000000000000000) :=
(br 92
(k 7 19 0x1ca324668bd1aa34c6c81761bc4c8a90d23b82d08e1e46499e4d8dd0e518e324468b51b23343796609932c5e8d90d31f4b704c8912dc6a9560d50e226c8b0c20c63547d0de0c7234c50b32d44c8728eb2ac9f06a9ca334638d31325f84d8c717e294c1)
closed_14_26)
set_option maxHeartbeats 8000000 in
private theorem closed_14_28 : ClosedState 14 238 (0x100000000000000000000000004000, 0x800000000000000000000000004b080000ca0a892000000000000000) :=
(br 74
(k 6 17 0x758bb03144e99a2445d8c916a3ac2747f32cb7032cb31b63ac7f3742cc6a8dd30c398c104e99a5e85987f1d634c6d8c90b330cc7)
closed_14_27)
set_option maxHeartbeats 8000000 in
private theorem closed_14_29 : ClosedState 14 238 (0x100000000000000000000000004000, 0x800000000000000000000000004b080000ca0a890000000000000000) :=
(br 61
(k 6 14 0x3c8c932c5e8a11d62ec394698bb0e62a47599e1ca26c598c1374324678c11ba6685096a061284678cb0cb3ac294d31b64f8598db2e419a2a4698b51d61145d8db32cc7)
closed_14_28)
set_option maxHeartbeats 8000000 in
private theorem closed_14_30 : ClosedState 14 238 (0x100000000000000000000000004000, 0x800000000000000000000000004b080000ca0a880000000000000000) :=
(br 64
(k 7 23 0xd506592218c2682d112174bf0890aa1b2224a517236c132224cd2743647d17617e5496e11c2fc5b8cb1662b82fceb1b234c750cb2541fc32c6c93e2a45c8db1aa2fcc50eb1720c5274448db32c508d93743745b85b952314b107593e2544c8a117e2c4558a917634c6a87b30c26c334b718a3646a8dd0f65e8558dd186294588d917a6082dc658fe2cc3a8c30671aa4f85d8f66782846d97e2ec5b8b31561ecc70bd19e31cc9)
closed_14_29)
set_option maxHeartbeats 8000000 in
private theorem closed_14_31 : ClosedState 14 238 (0x100000000000000000000000004000, 0x800000000000000000000000004b080000ca0a800000000000000000) :=
(br 67
(k 8 19 0x19a2cc4486f1423443645085d1a236cb51861662ac2e8b50e22746d93e32c1a6658810c516a4d86c96630cb70670e22dc4c8d30ea1aa5d97e17e3346c8a115230cc70cd0c62dc3f8c311a19a2dca913a166368cb1b631c6899e0a50e22a4558810922644a8d534c31cb5034ccb0acb7166588678db0e22d4638b319a2944a85f942364c10cd1b22ac5f8c11b62c46a9ba16632c618c1136274628a91421ba1bc4d96a27c16a658d92dc2dc63962354e50e51b62ec5a8c309d16a638b70e533cc9)
closed_14_30)
set_option maxHeartbeats 8000000 in
private theorem closed_14_32 : ClosedState 14 238 (0x100000000000000000000000004000, 0x800000000000000000000000004b0800004a0a800000000000000000) :=
(br 87
(k 8 20 0x2546e8e50c32844f834c9d0a22544687d1ca658810c312a6a831c4e86514227c408bb32c678dd112668374e51b633c438d50812dc6386691617633c408c3284c906e8ab32c0cb1242f8ee21c950729965b8811921aa548cd3143546e8db1122743ac9f12a2447284e99a1223546498a59812a638892c46e8c518636c728638cd2cc648d52d40dc248cd1522746a86688913a314618dd2545a97a0b13945d8d319a354354a11b61664c8eb0992f4bf0dd19a31c6d89513e18a548cf17a608d9)
closed_14_31)
set_option maxHeartbeats 8000000 in
private theorem closed_14_33 : ClosedState 14 238 (0x100000000000000000000000004000, 0x800000000000000000000000004b0800000a0a800000000000000000) :=
(br 86
(k 7 21 0xe5152234488dd1863041aa5996a314374619621ba4d8c91a636c758268951b61866498e0bb3546e8891923143143e891204192069321924e8db1a62a46c95e15e2846485518e3945288509b36ccf07b1565c8728d51362e4648dd1b23ac5597a0c7314618679a61b6578bb0cf1f436ca90758ab0349917a2e4bf)
closed_14_32)
set_option maxHeartbeats 8000000 in
private theorem closed_14_34 : ClosedState 14 238 (0x80000000000000000000000004000, 0x80000000000000000000000000530800098e02cb4000000000000000) :=
(br 79
(k 6 16 0x2ccdf0bf1926082fc758dd11c1a8531a6324678c70d612a558b332c304758a919626c458c93543245c8cb0df2ccc5)
(k 8 24 0x1760ea2b4358a11d62ecab02b4d32cc6e83f89b12a3746d9962ac4b93205989b2ecdf19a3ac508a90da374568758cd12e2846d8df13634c9d3541fc638b53440b532c991421363344b8b32e46899e0d336c688cd0cb33c22c4a8db19e639921761762cc398df1ec09e17c3a9b61a65d87319e4889d0eb12e37c5d8c92545a8728bb1e437c678db192458d119a1be638dd0508c737c388b51ba26c598d12ac2ac5d8b92a4bd0728ab18e2ecdb1d61aa5c8264b315626c5c8bb1aa6582b497324c50659522e40f6598ab19a1ac3a9321fc4284c8ab18e1fc9506592a2644b9921be3ac698c918e33c668ab2845d98613a314618e505d9aa374688c325c3d8c90cb31c6f9821aa3447586f0eb1be3946297a3243acc31722d4678638d528415228448956324c10cb1aa2e46d8bd1924d8758cf0df1962acbb17a31433c77264bf))
set_option maxHeartbeats 8000000 in
private theorem closed_14_35 : ClosedState 14 238 (0x80000000000000000000000004000, 0x80000000000000000000000000530800098e02ca4000000000000000) :=
(br 64
(k 7 17 0x3543acc50a918a2d4358752f434c9d1a23742cc5e8c90ea314c704597e2f4618c93041d64e8d31523146d9960c532c318570de19c6a8c912e34c5e8c733409113226c7598a3745c96625c6689517a31c36cab09b1aa32c8b37c34c658eb0d31724f8d119230ccf)
closed_14_34)
set_option maxHeartbeats 8000000 in
private theorem closed_14_36 : ClosedState 14 238 (0x80000000000000000000000004000, 0x80000000000000000000000000530800098e02c84000000000000000) :=
(br 65
(k 8 17 0x5c8598d519a31c698c30cd1b631c6997a4e86d8ab18e3f86985694227c458d515631c2e4b3196678678a11d61b65e8ab19a3586797e17236c32c6d8650e627c6e8b91364c8a11d67285f8eb1023545e8df1a6608558db19e3045c8e514225c2b46f89b1522ac658c1264264758a112e358618ab1fc2ac358e51664f86f8ad0c226c558a918e27c6d97a13237c4d8db2fcc50758cf1a62a4ad182354c90679722a4358a10cd1d633cab0a913a598599a6314d1)
closed_14_35)
set_option maxHeartbeats 8000000 in
private theorem closed_14_37 : ClosedState 14 238 (0x80000000000000000000000004000, 0x80000000000000000000000000530800018e02c84000000000000000) :=
(br 91
(k 6 17 0xdb2f46a8cb0fe3acb906f9b63ac810728ce2143a87f156374659321ca2f46987f18e4884a87f13236c254ab3441964c8d12d43ac5a97e1a22ac6e8b917e3acc104d98e648659761062fc4a8d3102374638bb182324c3)
closed_14_36)
set_option maxHeartbeats 8000000 in
private theorem closed_14_38 : ClosedState 14 238 (0x80000000000000000000000004000, 0x80000000000000000000000000530800018e02c80000000000000000) :=
(br 62
(k 8 22 0x4c84c9b61e4418a115a1b6628c108309b264e50bb2a43145b8e527c2dc608e518a2a4750c513627c5b8eb1aa284b30b72d46387587596613e36cb51a62a432cc12041b6284bb0f231c548c113e2d41dccd0ae18e728758c71066297a1362646f8cb0cb3944f8eb16a2dc5e97e1961843047513a31c408d31b62f46a863966394d10cb0ee394668d117e2dcc907597a2d46385a97e1a25985e8b51664082d4ad1966499e1322a4508cd18218e2a4bd0c13247587297e2ecc3)
closed_14_37)
set_option maxHeartbeats 8000000 in
private theorem closed_14_39 : ClosedState 14 238 (0x80000000000000000000000004000, 0x80000000000000000000000000530800018e02c00000000000000000) :=
(br 67
(k 6 18 0x2fc358771423742644f8771ba6d84c8fa2b44d837cdb20c2645d8b532c196639660472f4658bf166618304c73242845986d93e37c669a615228432cc91367286a8cb1323345f8ad18e37ccf04e996354d1)
closed_14_38)
set_option maxHeartbeats 8000000 in
private theorem closed_14_40 : ClosedState 14 238 (0x80000000000000000000000004000, 0x80000000000000000000000000530800008e02c00000000000000000) :=
(br 88
(k 8 25 0x658bd0c513e26c38895196374df1921aa18c6f8c93041ba31c790d2324cd0df0de1c44a8dd19a344648c139427c658c918e5a8668cb0ab30436c6596a2f4990d11b63943f85998e1aa648b528432c3b8d116a17c648c70609563e8bd08b2746e8df0ab36c4a8e50cb1a2354638872cca90cb1821ac318db1922045a8c70c713e458830fe2b4628910db1be2d4629362643546d942334eb0b30fa26c32c990d61fc2a44c8b3254318c119a36c558a11ba5d8458c71961fc428eb192196548cd1b631437c3b83ac571fc389322ec3ac2ccdf1322ec4e9426181866695a3545d8598c51a2274851960c332ceb16a31ccf0d518218e598c30c120c6496e1362cc6f8cf19a1ca37cb70791d64f83f976354b9)
closed_14_39)
set_option maxHeartbeats 8000000 in
private theorem closed_14_41 : ClosedState 14 238 (0x80000000000000000000000004000, 0x80000000000000000000000000530800000e02c00000000000000000) :=
(br 87
(k 7 17 0xdd182164304832c425c678c11ba11c2b483324344699aa13233c589d61aa5c833c991022541ca6d9522e42046d93a244458d10d13543244c9d631cb302a45c92a33c459aa1aa598dd2ec3543acc91561d45486493e304728489621765c98a0d52546d8c90c9244408b51322e4bf)
closed_14_40)
set_option maxHeartbeats 8000000 in
private theorem closed_14_42 : ClosedState 14 238 (0x50000000000000000000000004000, 0x80000000000000000000000000780000000000000000000000000000) :=
(br 91
(k 6 18 0x1aa097146498632fc618c50bd2e404617c6f8932e4438c3214578a90c5264568a701949326c538ad15e2f45f89f23c1be5e96611e5d819a319362b45f8b31b62bcab)
(k 8 29 0x13e17a224689420b926c448d51a22d4a509f1ae5486d8f618236c6f9061ae458ad1622cc3b85991e32436c8d0d721c35c6a8db28c36c4d8bd1823246f90a13e2cc4b8ad1b635ca70a11ae2d43b89b1b2304648b31b65582944e9ae3246086f8c124c3b8bd09314a274598a717a2b4890d715a1f43b8c92acbb0bd09b1463789705d88b2e46f88d17a116448c914225c284a724c2841245091212635c508c922c3b9560df2aca916a2cc2245e8b50f22cc648a91464f8608d50a109a324931be4897e0b9304172304492b43442b897172518bf0492acc309312225c598b517e2f46d8c30c32640de35c9917a36c499721ae2fca90588bb1ae6f9561a25089f146364af06d89b12a2e45d8bd274578bf0ca304c50a70e6274508d50ab36c4c8a51a22c4cd))
set_option maxHeartbeats 8000000 in
private theorem closed_14_43 : ClosedState 14 238 (0x40000000000000000000000004000, 0x80000000000000000000000000791100015e10e20000000000000000) :=
(br 92
(k 7 18 0x638bf0af0d524c3889d0f231c5996e1c625c6393616e27c719ba1aa6b824c578970e3244448db354b506a8af2ac598bb37c2ac4e8bf0499c6488c71b6618618bf1c61e46e8d72f462836c4d8bf354428bb156374378df18a2f4a10d50af2d4c9)
(k 8 17 0xcb30c38c6d8ab254578dd0658e33046d96a1c66f83c98a12632c9d0c519613e5a8658bf1ba3149506199637c9d32424c5d8608df2ac5a89f19e19e27c6b97e324a10719821be648cd18e1925f82ac4399624c2acbf1b66184d8db31418a6595e33c9106d9be0d70fa4d8c3192314c119619637ce32140df24c6494233c3984d8df2543246f8d718e36c5d93a1b632c3b89719a33c638950c92fc398690e32bc910c919638c388658c91c65a9126a8718c116627c6586193a0b524c4b8bf13e324a11b637463832c6a8bf17636ca113e13e6093613e2bc4d8db1ba6297a10e26c6d8c704d90a17e5a8c512a10a2d49f0e6608cb0cd0b317a6586596a33c629221821d46d9862bcb7))
set_option maxHeartbeats 8000000 in
private theorem closed_14_44 : ClosedState 14 238 (0x40000000000000000000000004000, 0x80000000000000000000000000791100015e00e20000000000000000) :=
(br 76
(k 7 17 0x17a6f86d8931761f4718df30437c9102e46d96635cdf0933044489530c6785e89117626c678b512a5b84d8b50e328426cbb31435c618b317a1bc5b99617a35c5c8e33343743587b18633c508cb19a5782443e9962e46f8c512a1725086f19a374c90971821b42e48516a2441b89d0952ec578c919a33cd5)
closed_14_43)
set_option maxHeartbeats 8000000 in
private theorem closed_14_45 : ClosedState 14 238 (0x40000000000000000000000004000, 0x80000000000000000000000000791100015e00e00000000000000000) :=
(br 65
(k 7 17 0x334628628e32ac6b86383a8e318a608cf28435c718c30ea4e82d8d51ae1fc3b84d8c61b44e8df0f25c82dccb09d16e498b919e28424c509c636cb507919e32c668c311218c6f8c50cb2d4bf0a11b66e8658cd0d5284af06598237c36cb517e33c6e86b97210a33c6e9325986284f8fa25c4e8b91661825a8a1093264c9)
closed_14_44)
set_option maxHeartbeats 8000000 in
private theorem closed_14_46 : ClosedState 14 238 (0x40000000000000000000000004000, 0x80000000000000000000000000791100015e00a00000000000000000) :=
(br 70
(k 7 17 0x6d8d73047186d8e32d4578448bb0ee2cc274c315e25c5f97a1c616e6589717e1dc5e8af31416a2bc5f8770e26586198a38c2bcdb2442ac6b8c331c15e6d8e318a2fc37821c639963144c8bb2f4a109b0de2dc31c439222bc24cb5176264d50d716a31c598d533c3543e8b50cb3144c8970972cc25c598c7254679920933043c8911b62f4448a11921bcdd)
closed_14_45)
set_option maxHeartbeats 8000000 in
private theorem closed_14_47 : ClosedState 14 238 (0x40000000000000000000000004000, 0x80000000000000000000000000790100015e00a00000000000000000) :=
(br 108
(k 7 16 0x2d45e89f17e25c18a304bf1963744c8c92446d8374b510a2344e89117a32c2c8db26c30c32c9d0de24c3989116e1964d89713e5584d8db1061d44e8ab1ba3146b9721ae0d524c6e93e2ac378db18a1ae5c94205c9222145596e1ac3f8b519616e4c89b0cf1ae4e9661822844f8d517235c4c8718d72cc95)
closed_14_46)
set_option maxHeartbeats 8000000 in
private theorem closed_14_48 : ClosedState 14 238 (0x40000000000000000000000004000, 0x80000000000000000000000000790100005e00a00000000000000000) :=
(br 88
(k 6 16 0x6e8bf1665b835c5f8cd1b64993628436c648e31825a836cd51c621c4e8c91ba6f836cbb1c62cc468911ba33c5b8c10c120c669321be1be508dd18231cbd0c11322dc5798a1ba33c3889510a1ba4c87f11a284d9)
closed_14_47)
set_option maxHeartbeats 8000000 in
private theorem closed_14_49 : ClosedState 14 238 (0x40000000000000000000000004000, 0x80000000000000000000000000790100005e00800000000000000000) :=
(br 69
(k 6 15 0x6b8c517a2fc6e82ecd513636c628bd18e374b905c9be5982e4d53643545588318e1fc468b519e364629620dd37cc90449422bc2c8691762cc618cf0cf18a4c8d9192658cd)
closed_14_48)
set_option maxHeartbeats 8000000 in
private theorem closed_14_50 : ClosedState 14 238 (0x40000000000000000000000004000, 0x80000000000000000000000000790100001e00800000000000000000) :=
(br 86
(k 7 19 0x5b85f15e068658d519a6d9222ec6786d8af0ae1cc4b8d52646e8d70af1561f44e8b318e35c6f8991ba7186b88d0fe2ac458df2c416e558af18e15e6d88b18637c5d9720b11b62ec6e91a1fc678cd0db1ba334990e31b65a8df28435c678730f6186498b90d23346e8e316237cc10b916226450897166304678dd36415e3748d19611c638b711625c508551be30c5c97a0b5156658cf19a2c4578d917a38cc5)
closed_14_49)
set_option maxHeartbeats 8000000 in
private theorem closed_14_51 : ClosedState 14 238 (0x40000000000000000000000004000, 0x80000000000000000000000000790100001e00000000000000000000) :=
(br 71
(k 7 21 0x5d8cd2ac598bd0ab1ba2ccc90b90fe26c498b317a2344c8b719a58837cbd13a2c46489938c1565c8910e32c4c50dd17a1c66288b2b4354568c531c2b46e8b935c0ab24c418631761043289f18e2c45996e2f4718c91ae37cc109310e264648dd33c156648b70e3182628d719e2746386297a6585f8b70fe1222ac970dd31435c8b136354d9)
closed_14_50)
set_option maxHeartbeats 8000000 in
private theorem closed_14_52 : ClosedState 14 238 (0x20000008000000000000000004000, 0x800000000000000000000000005c1000000000000000000000000000) :=
(br 85
(k 5 13 0x2ec6b9aa3ac5884e9a21d65e85b9ba0fa234cb0d72e42f4468dd2fc34c6a8dd1725a8db)
(k 8 31 0x35c9510212c2c8670fa31c4e89115a19e438931d6688bf0d311a708699ba0a137c344b70ea31c709721be3ac488b90eb2fc638e11ba1d64697a0bd3ac388d318e2843f88d0eb1be5c8dd0b73849f0df1ba29c4a8b91d627cb304488513a244568a7126688e10a60df1a624c708b7344810fe2fc468b318e18e384bd1725a82c4408a11d66f86e8e11a25b82d4b71fc5398636c33c2d8eb1062fc4a86796219e5b8284b530c598569c212a2dc308eb19e3445997a16e5c8df3042c4688c10b1254488619121dc5b8ad1b619e4f8b911a31ccb08514e284698db0e12344e8c30b71ae254bd1ba5d86888110e30c5d8dd1221726086091a1be2446b9421a635cb313e2d4569aa1c22dc5f8eb0d31762fcb919e36c37cc116a344970c713a18e3c8971a637c678e11ba19e374b10b91b62c47093e1723846e97a35ca9))
set_option maxHeartbeats 8000000 in
private theorem closed_14_53 : ClosedState 14 238 (0x20000008000000000000000004000, 0x800000000000000000000000005c0000000000000000000000000000) :=
(br 108
(k 0 0 0x0)
closed_14_52)
set_option maxHeartbeats 8000000 in
private theorem closed_14_54 : ClosedState 14 238 (0x20000000000000000000000004000, 0x800000000000000000000000005d20a803da80484000000000000000) :=
(br 64
(k 6 15 0x2ec698a51723745a81ae6f8991ba338648b534c4105c9ae2ac13a6b8952dc6484a16e3ac648dd18616e5a8831742549104e8a512a20cb716a244698c306c96e5d8c90b71266e8f20d92dcbf06297e23c4d89d1aa37cc1)
(k 8 20 0x6985a8d11ba6f8a118214a3145e8758d911230c3f89714a1d65c93a09d2dc618da09d1b25b8971cc699ae18a24c5e8758df1ae34c4b96e3742dcc30eb1062592a12e2e46b8bd1aa304698c31ba648558df1d62f45a8b912a28424c648b9304bf0d914237c378950991363144a8ab2f42849d07f1be6085597e374bb04a96e2e43646e97e16e12a5f8d90e62646e89b2f42fc6a99213a3445e8df3041be5e89d1ba5d82e44a9be264254bd0df2ec648c130c9105596e2846f8dd1863ac3ac5089712a20c6e98a09137c6c8b71ba5e8628a12fc284498dd17e2f46199217e37cc123c1d62d4951560eb274c90eb1be3446c8bd12a6b8374b704a8eb2f46e8d137c1ba284832d4648f21be274bb05c8c31d6294b71aa1743c9821a2354608a518a1e45a8c934c85))
set_option maxHeartbeats 8000000 in
private theorem closed_14_55 : ClosedState 14 238 (0x20000000000000000000000004000, 0x800000000000000000000000005d20a801da80484000000000000000) :=
(br 89
(k 6 10 0xbb1ba1aa2dcc50991ae3644294a2e40b92645e976608d10bd16a1742dc5586b2945c8d124426c3987b16a35c508b918637495)
closed_14_54)
set_option maxHeartbeats 8000000 in
private theorem closed_14_56 : ClosedState 14 238 (0x20000000000000000000000004000, 0x800000000000000000000000005d20a001da80484000000000000000) :=
(br 99
(k 4 8 0x2ec4e8648b716a2745d97a0df2946497e13a2fc91)
closed_14_55)
set_option maxHeartbeats 8000000 in
private theorem closed_14_57 : ClosedState 14 238 (0x20000000000000000000000004000, 0x800000000000000000000000005d20a0019a80484000000000000000) :=
(br 86
(k 6 16 0x2fc5e8758a52442fc9516635c6a86c8df1ba354bb0bd1ba344850ab1aa5a86a8bb1ae4e83546713a35c5d9721b22d4418bf14a6283389d102294c70eb17e31c5a9921a237cc1)
closed_14_56)
set_option maxHeartbeats 8000000 in
private theorem closed_14_58 : ClosedState 14 238 (0x20000000000000000000000004000, 0x800000000000000000000000005d20a0019a80480000000000000000) :=
(br 62
(k 7 18 0x1aa35c354b310231c1b25a8d314a35c5989515a37c6396e1d616e1ec5992a3443a8c915a31cb90c112234c304b726437c758c730c2dc638638b718234cd90ee628314648791661dc8514223cab06288116a6c8a11d630c558b918e5f86089116a2ac618d1172354bd)
closed_14_57)
set_option maxHeartbeats 8000000 in
private theorem closed_14_59 : ClosedState 14 238 (0x20000000000000000000000004000, 0x800000000000000000000000005d2080019a80480000000000000000) :=
(br 101
(k 6 17 0xb712630c5c92214a3644d8fa3ac5e86c92a0f2568758df17a398c10b72ec2dc9918a0bd2dc608651422546291e17e24cc7)
closed_14_58)
set_option maxHeartbeats 8000000 in
private theorem closed_14_60 : ClosedState 14 238 (0x20000000000000000000000004000, 0x800000000000000000000000005d2000019a80480000000000000000) :=
(br 103
(k 5 13 0xd71a6374648c716a30c2f45a9821262acbf0eb2646a8638c91ae37cad0bf1a635cb3)
closed_14_59)
set_option maxHeartbeats 8000000 in
private theorem closed_14_61 : ClosedState 14 238 (0x20000000000000000000000004000, 0x800000000000000000000000005d2000018a80480000000000000000) :=
(br 84
(k 6 17 0x1be354698c512e244638dd07918a374b519e2e416e6f85f0ee2cc6288f1ba2649505b97a2d46089918a37c6e8d519e568638cf1a62d46189518a354568971ba648358dd0ea25c648c72941925b8c51ba6c8d7)
closed_14_60)
set_option maxHeartbeats 8000000 in
private theorem closed_14_62 : ClosedState 14 238 (0x20000000000000000000000004000, 0x800000000000000000000000005d2000018280480000000000000000) :=
(br 83
(k 7 14 0x35c9d0b91f46a86b92a18e37c6a94a1ae2ec4a9b20bb1e44a96a18e3045d8b926c1be4a99613a284678971b21aa528c71ae12a479921be364dd0c719637c758cf1b23746197e17224c6388316a1f46088f1ae1b26485f99e354ad)
closed_14_61)
set_option maxHeartbeats 8000000 in
private theorem closed_14_63 : ClosedState 14 238 (0x20000000000000000000000004000, 0x800000000000000000000000005d2000018280400000000000000000) :=
(br 67
(k 8 23 0x528bd0e61843c88512a264488a9063936244318a114a176548c532416e2a4d518e2cc509a617a31419c4887d18a34cc70e617a31cd920c1aa698c918e1425287325c34c2b4639823245d8649b22f4bf0ad0c71a63686c8e61fc31c6990a25c6a9ae1822ec4c8b30ce25c3f8bf18a618698a117e30c6b86a96653812c658bb2f44b85d9aa34cdf09109b196214528a11526c8c912e3546b8c50c91223646f9a61b2354628c91a625cbb2ac37c5e8608d331c4b8699522146b99e0b318e6b8831a62445284488f0fa294628d31ae558d5186688698a51362544b88519e28419c69956156628b317a324dd)
closed_14_62)
set_option maxHeartbeats 8000000 in
private theorem closed_14_64 : ClosedState 14 238 (0x20000000000000000000000004000, 0x800000000000000000000000005d2000018080400000000000000000) :=
(br 81
(k 7 18 0xb70fa2645f98a14216c4986f17e1f4488eb2b46f83c8648d917e608df1a65a8648d917e29c658ad374284658c118e2b42dcc51b2264d10429d60a9304c71b21dc378df16e18a2dcbf1ba17e37c6e96a5e8628d31963243146497e37c3145b97a0d317e628b731c31c3d8872b46882f4b71a25a83b88717a364dd29418e29c6f9362dc17a4d96a2646e86e94a34c9d0758c92dc5d8bf15a31c324a51be6b8d5)
closed_14_63)
set_option maxHeartbeats 8000000 in
private theorem closed_14_65 : ClosedState 14 238 (0x10000000000000000000000004000, 0x800000000000000000000000005e29060087c0400000000000000000) :=
(br 83
(k 6 19 0x588ee6782dcd51d61d44888f12e4a84b8eb2f42446799619e408d903b88117a37c730d326c4388b0f65686799219e1f4758972cc2544b8b32d425c758b32ec3245d8bf0ea2646a86c96a2dcb90599d633cdd)
(k 8 21 0xc10c62245899a354cf1163641825b97a0df2a46c8bd2ac4a8d305d8c92141be3ac669565e85e8cf1d433c5889517a25c9316a5f8678a91822446485e8d92542f4751762d4b30cf1a624433c7911e254558c91662d4dd0df1263644b8bd0ea35437c5d97e3241626f8c11b23244d8b325437cb52e4364588d316e1d41d6588c92fc34c5f89118209b34c95192374b309717a2ac5b8dd2ec1ec6e9520c93640ee4d90a1b2214448972a4cf0d92d4ad0b712a354698588771a62a45d8669565f84b8449563243d8d52b41aa5f8c915a23c6c99e1a613c2a8b70d925c5a8ab2cc6e90e1a62d42d46a8b72b42f43a8d51a65f85e9660df1664492a1be2fc5d8b52e42246a9b2408668d515a15a678dd16e11e3748917e12a2acbd0a9132498c10992eccb))
set_option maxHeartbeats 8000000 in
private theorem closed_14_66 : ClosedState 14 238 (0x10000000000000000000000004000, 0x800000000000000000000000005e2906008780400000000000000000) :=
(br 78
(k 6 17 0x162374cf19a36419e388c912e374ad10219e3744b8c12a44a8bd1aa1262ac678911822b45d8cd1ba354cb05d88112a37cad17a5386f8cf14e2f4b306499e3745e8b316232c4a9721765a8d3)
closed_14_65)
set_option maxHeartbeats 8000000 in
private theorem closed_14_67 : ClosedState 14 238 (0x10000000000000000000000004000, 0x800000000000000000000000005e2904008780400000000000000000) :=
(br 97
(k 7 21 0x659b23ac588b915a34c608538cb15a4285b0ce1dc0ad354cd0ea2ac278510be2c45c8c12545b829c9d2cc5f832ccd17e2dc7905692a2cc5e87597e19c679221663645b96a14e2dc678b916a5d82444192a33c3c8cd10e1d62d4498cf2fc97)
closed_14_66)
set_option maxHeartbeats 8000000 in
private theorem closed_14_68 : ClosedState 14 238 (0x10000000000000000000000004000, 0x800000000000000000000000005e2104008780400000000000000000) :=
(br 107
(k 6 13 0x1726c8d51ba34c6f8608d31be3643649d1aa374810224bb19e4094e20c2ac498d51ba3248b0d912637c568971722ac6a8bf25414e1ec851b230cb5)
closed_14_67)
set_option maxHeartbeats 8000000 in
private theorem closed_14_69 : ClosedState 14 238 (0x10000000000000000000000004000, 0x800000000000000000000000005e0104008780400000000000000000) :=
(br 109
(k 6 14 0x558bd17e2b41be5f8dd2542cc970b31ba2f4a70df2c42cc698bd1621b25389720c25c6e8d314e14e588bd196428428810b625cb70cd30c5c8d7)
closed_14_68)
set_option maxHeartbeats 8000000 in
private theorem closed_14_70 : ClosedState 14 238 (0x10000000000000000000000004000, 0x800000000000000000000000005e0104008380400000000000000000) :=
(br 82
(k 7 19 0x9306994e26c3196e1ec5482dc9b11229c4799e19e324dd1aa19e26c4a8b71ba354b90df19e2dc1b23c912274438c9176374ab06c9be2ac6586d0d919a4886c8cd0da1dcbb19e568364911562e4368c91aa3ac6e8cf0cf2a43746c976274b30d9172374498d52c42c4498951962f43a8d91be6086e85d9721be5996a0bd10242897122274598a91ba2e4649b61b229c6789715a2244289d0f612a588b51ba36cd7)
closed_14_69)
set_option maxHeartbeats 8000000 in
private theorem closed_14_71 : ClosedState 14 238 (0x10000000000000000000000004000, 0x800000000000000000000000005e0104008180400000000000000000) :=
(br 81
(k 6 15 0x648c116e1725d8698d72a429c6e9961be2d45d88f18225c759b219a32c5c8d736c1b45287b10e3046d8cb1ba3345d8d32742dc3789711e3346d8cb30c2ec6188b1525f8d5)
closed_14_70)
set_option maxHeartbeats 8000000 in
private theorem closed_14_72 : ClosedState 14 238 (0x10000000000000000000000004000, 0x800000000000000000000000005e0104008080400000000000000000) :=
(br 80
(k 8 24 0x66813ccd1a623c338eb186678df12e1be2b4588670e622c6e8911d634c4d8db2f433c498db2fc37c758d9186254678dd2cc186588db17e5c8668bd1b634c36cbf2a419e338571a63344e84f1ba23c6d9961be2b4428ab1862cc4a8dd17e6481aa1ec449862fc6799a37c3546f8db12a5886f96636437cb91ba538588b91863245f8a91b2354a30cd1b62446e8d5196324698eb06d9be3546e9661a63accf0791a65894a13a2f46e8b31b61b66f85f9521b65696a1b237c568ab0ee36cd7)
closed_14_71)
set_option maxHeartbeats 8000000 in
private theorem closed_14_73 : ClosedState 14 238 (0x10000000000000000000000004000, 0x800000000000000000000000005e0104008000400000000000000000) :=
(br 79
(k 7 19 0x33cdf1ba34c4a8d512e598d706593a22c588972ac264558951ba3646d8d32d4354bf0cb19235c5f95206a92a0444587b0d225c559d634c4786a9b25e84986717a3543ac6a95236c3546d92e5b86c8bd0bd16a598751262fc2fccf1961aa35ca91be12e2d4ab3042546986996a32432c599821aa32cbd1b6618608c316e1ae548d517e51837cd30df17a658c90da2dc2dc6e95236c2dcd70d333c34c5e8d516a37c388b7304a5)
closed_14_72)
set_option maxHeartbeats 8000000 in
private theorem closed_14_74 : ClosedState 14 238 (0x10000000000000000000000004000, 0x800000000000000000000000005e0104008000000000000000000000) :=
(br 70
(k 7 16 0x3ac618db1b22ec1262e4c10c12b46e99e19e5986786c8991461ec6d92e21c428a10ee69825cc10db1766986d09e28cbf0dd1b630c6585497e364cd097186304368910cf10e6988513a334d50ad13e2cc5d8db19a5a8378ad14a2e45a85a92a19e4086791624c558cb1aa36cd7)
closed_14_73)
set_option maxHeartbeats 8000000 in
private theorem closed_14_75 : ClosedState 14 238 (0x200000000000000000000000004000, 0x800000000000000000000000005f02b9c38000000000000000000000) :=
(br 62
(k 6 13 0x9b1b635c3645086f1262d46689513e6a86b8d52641be2045688b0da36cd718635435cb51a25283149317636ca7)
(k 8 23 0x9b2dc4c8711426b8479ba20c558ad0ad14a22c6e8c30b926430ca109b2ac6f9b635437c6a8ab19a68836cd90ea23c458df10234434466986354a70d71aa29c354b72542dc13a6b9721724786d99a0a71aa6e8b914637c5a8db30c364ab1421be6893e1321bc4d8a71423444a88d16e3741265b88f14e4e9760d724c5c8a31b23742b44e98620c2746b9aa3441b21a435893146374b71a2354a70408891be20c6a8971423742049119c37c6a93a344a50a51aa25c4d8a722c2946a8910d529c428cd1063446e92a1aa1aa508d91a2374ab31406c93a2e4368df1466b8a712a1ec4f889075244b706b936568dd0b730c2dc35cad0c628c8d06d96e37c990a70ea2642e8a30d72246f8930cd18625c6e8a731429c6d9721be35c4c93a5282dcd714a26c4c8a712a3446e9763c83c89112a2845c88d1322d46e86e96e36c3445c93e35ca9))
set_option maxHeartbeats 8000000 in
private theorem closed_14_76 : ClosedState 14 238 (0x200000000000000000000000004000, 0x800000000000000000000000005f02b9c18000000000000000000000) :=
(br 89
(k 6 17 0x448912dc6f8a51b62d48502e96e6c8991a20ca1f4559aa1ba36c6c92a35c1861e44d90a3646f8d70812d4488d127c07f114d51b63446e9421ae374bb)
closed_14_75)
set_option maxHeartbeats 8000000 in
private theorem closed_14_77 : ClosedState 14 238 (0x200000000000000000000000004000, 0x800000000000000000000000005f02b8c18000000000000000000000) :=
(br 96
(k 6 13 0xba1ac5b8b51ba16e4a8d709f36c2ac668db24c13e6b88f1862d45c8d11ba508df0b71b635c5094a1be35cad)
closed_14_76)
set_option maxHeartbeats 8000000 in
private theorem closed_14_78 : ClosedState 14 238 (0x200000000000000000000000004000, 0x800000000000000000000000005f02b8c10000000000000000000000) :=
(br 87
(k 6 14 0x3542845c8df2ec1326a9a21862346b8991122e49d1ba36c1866a8c10ea22c6d8df17235ca70a718a28c5c90627c30c4c88911a2446b86893e598d9)
closed_14_77)
set_option maxHeartbeats 8000000 in
private theorem closed_14_79 : ClosedState 14 238 (0x200000000000000000000000004000, 0x800000000000000000000000005f02b8c00000000000000000000000) :=
(br 88
(k 6 20 0x1262844286f0dd1b62142385f14220c5c95e23c37cd51ae3643546f8b91b64a86693e1862842b8d91ae5986a8df1ba36c619761aa35c508ad19a3646d93211e27c6b95214224c6c8cd18636cb5)
closed_14_78)
set_option maxHeartbeats 8000000 in
private theorem closed_14_80 : ClosedState 14 238 (0x200000000000000000000000004000, 0x800000000000000000000000005f02a8c00000000000000000000000) :=
(br 100
(k 7 23 0x1ae0c515a5b9b22e41ae579b61b43146c8b719a28c5a8b925c364628d52ac0b21944b8ab3146d8990e22d43b88d13a26c6c8cd22c16e428430f6244378b12542dc334558db2e49f0d72a4132578b513e2546d9a20b11b25186c8c525c378d11aa528428d912e10a364b714a314478d10d72bcb30c50ee2cc6c8cd1b61bc5289712a2dcbb)
closed_14_79)
set_option maxHeartbeats 8000000 in
private theorem closed_14_81 : ClosedState 14 238 (0x200000000000000000000000004000, 0x800000000000000000000000005f02a8800000000000000000000000) :=
(br 94
(k 7 25 0x2ec5c8558bb1a24b86f1ba0a31a2628611161d46e8d51222ec6483b95a1764c88d2bc0d117c3a95e4e89b0d11ba5982344c95a0ee518b336c1aa628dd364374b10b31063246f8dd3046686a8dd1662c44187d0d53146d86d93a26c6c86d94a14637cb919a1a211c3c87314a37c6c8cd0de374bb29c304508b112628c344a71522e49f)
closed_14_80)
set_option maxHeartbeats 8000000 in
private theorem closed_14_82 : ClosedState 14 238 (0x200000000000000000000000004000, 0x800000000000000000000000005f02a8000000000000000000000000) :=
(br 95
(k 7 21 0x324db0b71b62d46e9b21b63645488b11e35c5189905a96e4f8951dc3646d8d711237cab06f8b736c528d72b416e6c8db15a344529861fc36c5686d94a508688cd1ae374bb0db1a21f4a70bb0fa37c3788114229c618d11b257837cdb15e27c6b8d91421ae569620358c6374d1156284568b11b627cbd)
closed_14_81)
set_option maxHeartbeats 8000000 in
private theorem closed_14_83 : ClosedState 14 238 (0x200000000000000000000000004000, 0x800000000000000000000000005f02a0000000000000000000000000) :=
(br 99
(k 7 17 0x35467214354648d71724986a8ad0fa22c538db2bc3542e4ad1b65e86a98a0d73545e88f15a224688bf2841266b8c91b61cc18a6f97a528314d515a36c6f8a117a5886a8d71ba314589662a437c6a8dd1562ccc30b91663144a8db2dc2946188d1562dc6d8bd17e374bb)
closed_14_82)
set_option maxHeartbeats 8000000 in
private theorem closed_14_84 : ClosedState 14 238 (0x200000000000000000000000004000, 0x800000000000000000000000005f0280000000000000000000000000) :=
(br 101
(k 8 27 0x4f966354398a30d623c488d91820669ba598d515237c3b9860d62cc609120a71be28c6c8c127c950a31522bc7d1ae12a30cb906b0fa374668bb12a3d83b8951aa35c3a8b917637c9306f8d52c4374891263045c8bb15230ca10a11ae2e4b50cd1861dc5a9321aa2a4468b50d724cc90d715e364ad0d713e2b4548488cd24c5d8890a719a35c5d92a19a6e86a8a9079244648892cc4c85496a5b86189f0de2dc5d8c91be5f83d8a71061f45f8cd1aa2e45685384716226c5493e5e83d86f13e29c4486e8b51125089311e2cc5b85e9762a4c7)
closed_14_83)
set_option maxHeartbeats 8000000 in
private theorem closed_14_85 : ClosedState 14 238 (0x8000000000000000000000004000, 0x800000000000000000000000007f0008fe0000000000000000000000) :=
(br 88
(k 7 18 0x18a6e8cd1a62accb06e90e3546288111e578648c50ee34c6d8ab0c90226a94213e244478ab1964284d8cb11e374950d536415e364dd12a12a1dc6a94236c558571a64e8354d118a34c6d8af13a4c86a8dd15613a6c8a3122334a90c510e2ac4e8850e21f44a8a11b66181b2658d13746486891e3543249b1a636ca70dd12a364538d318a56814c36996214388d912a36c5686d8dd29c22c7d0ad18a508d313a354a5)
(k 8 19 0x19a6584588214633c910f6354408324931b2354db07b13636c6993a0d93743b8d51b6324a10a319633c688d501964e88a2487510e284488d11aa334c91ae548254dd0fe1f46989119e2942b8cd1b635cab06a9a222c38827c6899233c8915625432c559021aa2aca10c91ae374a90689926d835c458dd324991b2578688931162146a8831ae2546e8d929c19e3446d87d19a214c90688db10a224459925786d8d128469826c4089d1b23346999e344a71ae1b2344dd0db1a6284408a314e2546c85b1ae374a50831a235cab2b432c6e89719e36c3e8cd1022544c8d50db1b2578830658648972744c8911b61e4c50ae33c669521aa1ec6594209f274508971aa6b86c95615633c6e8d72b4c3))
set_option maxHeartbeats 8000000 in
private theorem closed_14_86 : ClosedState 14 238 (0x8000000000000000000000004000, 0x800000000000000000000000007f0000fe0000000000000000000000) :=
(br 99
(k 6 13 0x344648c306c95630c6d92a1b232c354ab0ee30c3649b2841b61f4a70b2204398a319e5288908111262826cc91b6334448c519e36436ca70c919e35ca5186568528c3156334b1)
closed_14_85)
set_option maxHeartbeats 8000000 in
private theorem closed_14_87 : ClosedState 14 238 (0x8000000000000000000000004000, 0x800000000000000000000000007f0000fc0000000000000000000000) :=
(br 89
(k 7 18 0x428cb1561943e86d8d511e32c20c911122a4cd04198a33c6a8db085264c306596220c4c9ba0a90de2ac698dd2146c95a15620c6e98e0db1aa668c719630c354a9122364a1061942264699ae1aa194374cb1b628432c4c8c51ba6186e9ae4f8284db1ae1aa4f8dd0ba31c6692e0dd2c46b8d31b233c4c8db29c2846a8d71b6364af)
closed_14_86)
set_option maxHeartbeats 8000000 in
private theorem closed_14_88 : ClosedState 14 238 (0x8000000000000000000000004000, 0x800000000000000000000000007f0000f80000000000000000000000) :=
(br 90
(k 7 19 0x6195633c518751126581d4638891ba6593627c6b8a10d11266a8498a12641362ac4f87d1321443585f18e3c86593a5883449310a33c658a93243245885f1222845994e1ba354648a71ae27c638b11425286884f0c61dc4a89f1ae2cc558589aa0ea6e8598cb0fa50864932578db)
closed_14_87)
set_option maxHeartbeats 8000000 in
private theorem closed_14_89 : ClosedState 14 238 (0x8000000000000000000000004000, 0x800000000000000000000000007f0000f00000000000000000000000) :=
(br 91
(k 7 17 0xdd0c71261dc3144e93e2a41a2498dd18e568c31b2244c90db1862446389d12a2b44d8d92c4364689ae1626982b4d90ee2a4588b519e3746994a19e274348790da334698a51623746d94e1a636c528d92ac364588d31ba2a436c6e98635cb3)
closed_14_88)
set_option maxHeartbeats 8000000 in
private theorem closed_14_90 : ClosedState 14 238 (0x8000000000000000000000004000, 0x800000000000000000000000007f0000e00000000000000000000000) :=
(br 92
(k 8 20 0x3d96e3543142c89d11e588950d915e4f8518c7324354598b130c334cf0d319a28c6485998633c7106e8d52c46489d19e192354a72442c46a8b30212944f8690de162619420a13145983b85f11e334b112a29c67932106364618618b1274508950ce31c669961962644a8d516e6884f89516e30c6e8791b22946582b8d113e25448962558528830821564a881146244598cd2a42946489f15e2642e8951462842d8d118e1a24e85994e5a86189919e2acad)
closed_14_89)
set_option maxHeartbeats 8000000 in
private theorem closed_14_91 : ClosedState 14 238 (0x8000000000000000000000004000, 0x800000000000000000000000007f0000c00000000000000000000000) :=
(br 93
(k 7 22 0x314548890e233c568b71b61aa588a10d31424886f0c51121dc478cf32422c5b8d319e1bc9b0d31aa324a514619e35ccb0d312a2dc528cb15a35ca70d51a21622945387b324508a30579aa558a915a1bcb90d52cc224398b319e1bc558a51725a8dd)
closed_14_90)
set_option maxHeartbeats 8000000 in
private theorem closed_14 : ClosedState 14 238 (0x4000, 0x80000000000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
closed_14_2
(br 112
(k 7 25 0x4997e30c4e8db14a0ab22c528791222a45c89711e18c4f8a71262c45e8cd3641120ca4785914230c6d8831a23145399a364af05f8c33346c8b728c14a668d92d415a6c8cd18a1b22ac678d125c2b4a514e1b2599760c52bc5e8268790c64486b0e220c4c8a31561f45c82bcb7172478cf1b213e6589d0bb12e528628cb2b4648b53041763a4c11161e4488d117e17e548a319e36c364b90d929c5593616e2c46485f16a6e8d7)
(br 80
closed_14_7
(br 108
closed_14_10
(br 76
(k 8 25 0x32c4f96a0925e8b114a23c569a61ae6f8b90df29c2f4698e712223c6e88b1962a4af0df1722346286d15237436c6595a1723748b2cc14a699d20b518a294478b31ba698df0d32bcab0af196294558b31ce5f8568df0df22c3c89d16a2446e8ab1d264839cd31be24c34ce90b518a39cbf09515639cb114629c578579925d8b719e3442ac5d8af0fa3246e8890af19234c588bb23c196738d313e20c6d96a33c2ec3e8c519e36cb70cf1b6344a50b715e36cbd0d329c2d4e31be18a37c5d8af1221f46d8ab16e5981597260815e558b31b6324df1a2374738e93540561e4629a624c528b91223442dc579d20931ec368c12ec2e4bf1aa38ccd)
(br 82
(k 8 24 0xe719e1d46b8d517e2f44b8ab0b917a2744589b16e314548b312e36c4f85c95a244588d737c1963545f98e0e22e4df13e36cb51d20c532c0f227c6391225c5497a39c2244d8e317e5a87498608b32cb134c2c4618db1ae126568568f625c39c950ad1b633c9113a2ac5987496e1a632cc51ba5d83e86911e11c568e317230c6b9a21ce19e5e8c7136097052698b71b64f88d0e311e27c678c71a26584d96a1d25c86597637c32c738c71b638c5c8d11be569820d31d2344bd0e924c5d8c11aa38ccd)
(br 74
(k 8 24 0x1a25b99a37c718738e31a236c438df2b439c6f8e311a34cb106f89b14623c6d9a61c4638b11c6344344698f232cbd0df19a26c718db16632c6386311a19a36c5888d1f437cbf0ea5c8698831be36c689ae1a615e34cbd1662e4689561a628c5485f17238c5f8db2d42bc5f8e716616e668b50df1a62d4ab2ec152244658ab2bc6d8b314e2b45e82445889217c6d8cd2d42d4b93a41a228c6f8a71525785597a32c2acbb08d1565c8e33141a6568e916e2ecc90558912bc628578cd2fc568c9196344d50718710f623cd31522c4648d11aa3a4dd)
closed_14_18)))))))
(br 116
(br 112
(k 7 18 0x2ec6289d12e1ec26c4b87b0d62642c86d12a314891aa374688e33342f44688b0af1764985c9462545989b0bb166334ab13a2946e8c909d15630c588bd16a2949f3042d4578b713e1dc6a86a91636cd30d317632c4d86d8bd1625f8738ee0ce25c738930ee32caf0e72846e8668d32dca9)
(br 115
closed_14_22
(br 113
(k 8 27 0x728c117e23425c9d19e35c2345a89d12e2ec6d8c11866386391217a33c6b8c321429c468630d626c5f8b717a3e83949317626c598d72b41dc598bf1b6264618d519e488639961ca588618cf1b63044b8638d524c5d8b717a1ca5882d4c72746b8cb2bc1bc618bf12e2942a85296e26c6b89921c1963245b9ca5582f4e5182354438c719e25c5a8679362b45c8d72a40db2bca112e2fc31cad14e0bf18c358fa2ac33c9b14a16a618cb19235c7f0bf1262dc4a8539ae264558b119e30c528cb1aa408638a712e2546d8a914a2d4588d71aa5185f8af12218e5487d1862cc12c6594e33c6b91e18e21c478c91562fc3945a8c11363f85b8c72742fca314a354c507b0c718a1ece513636c588cb19e4f8d1)
(br 81
(k 8 23 0x3744d8c11ae29c374a109b2d41b61dc6e94e2944786c92e194bd09314e2f46996e16a34c6e8d92bc284428af0d72d43b8930cf2f4364b71b6588374d911e2ec678d32742ec6e8b714e19e578eb39433c698e517a3045a93e1a636c5e84d8bd1ba5b86d93e1ae36c699625c834c729621ae5486b95e1bc4b8d90953046785c94e638578dd0d722c378cf17a1ae33c5e94e1864b87294a2e44e8bb16e26c2f4eb0a71765a99216216e274c918226c30c5b97a1ca34ca71b631c5498a17a19c698c50cf2dc5a8eb07591a33c5e94e16a34c9f34439434c47102244528430ea17a1bc618913741866e8ee1a234c468c10d22045c93e35c34c728a73146385e95e5f8274b715234c688dd09b33c23c9f18e0ee2f4af17e668d5)
(br 107
(k 8 29 0x2f4539ba6187310224c4c89b1a228427cb31d6324588324a7166374428891621ba36c618bd2843ac9b3045f86089319236c4c8d10da3545f8eb1664b83489717e3acad0671821e4b91560bd0723544f8ad22c588991721f4558c927418222c8d0da2cc558d517e324568b10d517e364588fa274c70c117a1d64b8588e6136428931563544e8b91960de6392a0ce1e45689717e2c46789d09d1b2458d11563748f0b10fa2f46c8cf12623c2f46a8c12543ac458c12143046494e1d6568388d517a3649713a1622f4ab2bc2343d8571aa17a31c9f15e26431c6c8fe17a354638af1f43ac5e8d92243249d07126c18e4f8991aa2246189d17a50829cc72b46d85389f1aa6885296213a3ac638a71922845989917236c952d42d46d8b117a2e46e8951261b22f49d19e2ac6486c95e2fcb70538b91622dcd90ad1b25785f8af15a2c4388b912a2ac850b126c3642b8750ce2dc5590e32cd3)
(br 75
(k 8 26 0x728d904595e2946c8e2244558470fe26c6e83ac5d8a73945689b3241b25d87b12a24c528eb1ba36cb50951d62cc5a99a27c0cd26c3d8ad14a1aa5a8af2ec4f8dd1565e86e85796636cc1026cd5192274669761b2354b313e2f4609722a42f46e8a914a3944c89f16609e18c498b33243344e89f1d6294b91b65b826cbd0751ca648a50a51b618c5495a23c3ac528ad29c304408c919a27cb933c26c3184c9ba3544086799a2cc4f82f44c99a33c7596e2a46d97e1b227c364dd182394394c911e0d50acb506a9b23047297a1925b8bf19e17e549860a719e36c7590a24c5c8cd1662dc478bf1b26382fcd518e1b25c8a90d92bc678678a91162ac5f8c71d6568c11ca698d1)
(br 83
closed_14_23
(br 73
(k 8 17 0x3946c8cd0e519a5e8a51823742bc648b117a758578ad0fa294db0af1b66289f0dd16227c628b51b6658668bb19222c558649721ca658658d52d423cc5182638758cd13621c6a8e518e102648690d6172608af06d9422e4648752b4cf03f9ca3346082443f99a2f4c50d51b6314af06f1aa6397e1361924689113237418e46899394394b10c72d4264589b21ca2d4758dd2a43347588d18a2542f8dd1525c86e97a0da2a4cf03699a33cbf2dc3ac6589f16e2443145d97e324d1)
(br 71
(k 8 27 0x19c5599a079136224cd1561b4c50d919626c7f0fa166458ad0cb2f46a86e97600d2dc458811aa2ec6c8ad18a548334ab0f22b44e8bb1ba2f4408d51b22ccaf0cb2c4688a1054891112354e515e122628750fe2c45d87d1a25f8294568731562346e9b232c3449f0bb2842cc6c95e1aa589d60cb2743acc50ea244308b31621cc6a8bb0cd2fcb90bb1a201a5b8cd1723ac729a616e3543445f8d51627586c95e32c2944687917e2cc578a119c0af314dd1623445f8cb1fc354d30dd2ecc30379aa2ec438cb16e3641b4408d31ca4f8698b130cc70a11962046186906994232c728fe1723c8658b11661e47291615a204589523741aa5098e2f4cf0af1422f44e86a9760eb11a2c45981a5b8c30c316e3ac388b91166386399e32cc9)
closed_14_33)))))))))
(br 115
(br 113
(k 8 23 0x508ce274c709d17a2d4588a118e2b45f8324a112e439820b92dc609a6095162324698bb3045684f13e548358831522c4708c10d325c4389f16635caf063982182698810d313e428a913a2d46b8b11b6384a505f9823245c88d17618e4d89518636ccb1561722fc648c50f62b4368cb0c1196638ab1ae36c930c10fa2745b88512e2bc568b316233c6b8db1c25386489b12a2846088515a1823e89d04d98e5e8438d3294588659522ac21c548b12bc24ce119e36c910bd0c12745686996a2ec5385d8b51a632ca913e2bc6d84e9c235ca30698c531c12c658ad30415a608911a633c6589f1562cc851461922644f88d1222f4568411562cc304a32a41462b4c129c32cb115e35c2bc568a317e30c319c24785b82fcc110623c678c316e638a308334c658b913e0ad31c658b9146548638d31522e4af0b518a5d8658ad29c6b8db1923f8dd)
(br 112
(k 8 32 0x1822ec548d71ba2e43d8791662f4156728bd23c3546b92e17632c598dd2446888d0ab12e2a44688f16a2b4728d11ae32c6e91611a2645b8b912e1ec6e8d5196344850b30ca2343c8599222b45a8d71ba3447293a15a2e44e8dd1622cc6b8d12bc17e4987b1a21624785f88f22c5585a9662bc6e8d727c374688d726c304728b917e1e46a8b33142f45689b1ba35c688e518a0e64f8ab294394c90e518a29437c729221665d8850d525c5c8af15a324a70b915225c4687711e26c6b8d10d127c324571162b43946893a13e578a71ba354a30c11a237c6586b0c119645897146324598bd18a1be538314c11a2578d71ba4182b4e51be35ca10e519228c548bb12e3445f8b30bf1665a86895e0cb1a2248b52ac6b8dd21c14a1dc4b89d10e27c6a88b37ccf09d0ae1743c86b12a2f42e46a8bd37c648d120425c5d8a7166314568304e5102428bf05c9ca518cb11e2ac508b119e35cc3)
(br 81
(k 8 25 0x2b41a6334ad33c5f8c31ca19e3945f94a6485f9321ca29cc11d608317e648991ca30c608dd1d61ca3746f8cd1865397a18e26c698eb2dc1d6729720c92444c8bf14a2345c8b70539d634c6088f2f4d106088f17a688cb08b10a2344c97e1ca23c6f87f2e49f0af1322dc618689721a25e831ccb17a29c568dd3046993a0639061c46f8eb14e5e8e50830da2646686b1ca29c6199237419a324758d32f4728990fe608729721823ac5c97e106689420a51926889b0ee2746f8dd1962e4698689422b4b50d10792e4568308a51d615a31c528b718621c7706a29c6e8991a220cbd0dd1ca508af36c304538db35c0d62446f8991362dcbd14a32c6b86d96a2e42e4bf182374bb0668df1ba2644392620c5f8bd1a617232c6089f394394d10dd1825d8db1ae548d5)
(br 82
(k 8 23 0x4c976374122658db39458865972324688344e51b63245c9520bf156688cb08b2a45d8d50cb2c46f9821962346a8df1362b4558b91ca69836cbf1721dc458ad14223c588a90b91364983c976758698ab12237c5f86f9762a45c97a1be304568e504d95a304589921923049331c19631cbb1a21762a44c926196588b91b63247296a0688bd34c6f8cb1ba3a88116220c5c8771b631cb707f182182638e51921a6428bf1522ac658dd30c354688b10bb186728658df22c6486f98e1ca558648bf1625a99e1d60c4608991860c124c6197618222cc70cb09621c5f8c319236c188d12a46a8648b11b65c98a1be1b43f8c90df2d4344398b510e284c10a919233c5a9a61b67285497a1be2e43f8c93149f0548c7162658a719e2f437ceb1722645d84c9a21fc1ac588bb3046a85a8b937431cb70dd18a32cc31a64e84089513e33c6d8bd1a23745886093a2d4d7)
(br 83
(k 8 25 0x2c46292632c344368cb27c5c83e986126314618711062e46899a36c5982dc6a8b91822f87919622c2dc9f0c12b4d30cb19a27c418931b66f8498b313e2dc6d8c50cb15e3343d897324619ca0c11e4228cd1ca30ca1045895304598810f20cc3887b1060df3046a926244618db17225c6686a98a1823544a8cd1b6689d612e34423ccd1be1662e46f9d62b46d97a1be3344b8629d62dc6a8bd0eb2e46b8c91a64d8334910d3304388c30752e46b8dd0df284bb0c90fa314408d11d615a3146b1862e4394a117a5f85684d99221c4986993e2cc458d119619a3245996235c25cc31422fccf)
(br 107
(k 7 22 0x36c6a86d91a2144b8dd15a2f4698758d31fc678166408db106758d32742f47105a96e354d10759aa2b4a10d31962ec5e87115a1764b86e94260836ceb1a234c34c7f0c10ee1a4598d51963acbb1ba4a8758c10d31fc4189d18a1c46d95e1d62046787593e104388b71a22ac3acb307f1d62eca10ab0f2579620fe33c598db18a6184a88d15a1c4678668bb2c4618dd1a2498458cf12e3446989319a3748f)
(br 73
(k 8 25 0x394588cd0da27c548588dd2accb0438910ba658df31c122658b10f22bc5489919a1b44b98a12e2ac6e8db2ec31c5489f04c90622c388dd0d6558df176608588cb1567582b47587113e314cb1d418e3943a89f1526587b15e1ca2bc99344102264cb182182588d11be31cb70b10ea1961344f87b3045689b1be3ac2bc7589b0ea638638df1d61d4578ad3148f03a8dd1b6658668dd2c4568588ad17636cc51a24682dc659d63044f8db1ba12a6f9aa0950f21cc6e9821c44689b1ca0c71966096a354568db0659225d8df0d12645b97e0cb12e068c10eb3544786592a2fc5b89b08f12a6386399a64823c6689932c264479a218c2c8dd1823541a227c0d324354659761a25f86598a5c821ccb0ca1dc4b8c71d62c44a8dd15e1962c46b19218a468628db12e3ac6387711a3e8750c523c3acb70e51525c8bf176618092568af1562ec6693201a648bf11a1d62d4378bb17e18c47972354cf)
(br 71
(k 8 18 0xe51422fc6987f1d61d62c4508a90b12bc6698e0c7166568d50b32e46698a06d18e2bc5596e16e34c4d8fe688588c91a631c628b90b11ca5e98215617a304e51aa2bc648cd3742e43789b19a2fc3f8d31ca2ac4a8698eb20c638dd37c2c4688bf1ca21c4689917213e31c588871be2e4c11921ac2cc5484b1622344d8c9172628b71ba6585e8c517212c3388712e334648af0bd3045f8d31ba32c12a3245e8af2c4c730c2e42645c9be12c2c4c70df22c2b4970d1394388cb0cb324cf)
(br 70
(k 7 19 0x18e1ca548729423ac3ac5f8ea0c3192638db1d65895a1922c44e8bb2dc16a3ace51921662acb10c93146d88113e0b110e2a45f13e4e8759866581962c8471422f4629d65c82ac5d8b118e658bd1922e4628a133416a5989d0be2e45487b17e36c458eb34418e3ac5c8bb2dc568e534c1ca30c5a8492b4cf04e9d634c6d86d176334d506d9ca22c658c319a354dd)
closed_14_41)))))))))
(br 114
(br 117
(k 0 0 0x0)
(br 112
closed_14_42
(br 104
(k 8 22 0x2c4608b31322b4538df1ba2441aa638cf1b22ec4d8a728435c9f08b18e1cc4c8a91b22cc6e94a13265820cb1196354a30930b629cb70b70ba37433c6e89118224c751aa1aa32c890832a45989f0cb1aa5296a0c10825b8a11b23546585b89b162244b508b1262ccd723435c2c87d1b222c6e8b31360932c46a8af2645a86b93e294519720cb126264348bb2bc33c7d12222c6e8b30b32942446389d14a5386e8cf16631c9f32435c3049f0c11d43249919e2dc31c5994e2bc1924e8c10b2144378609221265c8cf20c2cc6b8cf1b21fc5d8a314e1964e8c923433c5187f0922e4648c70c127ca530c3645088714e2c4578c711e6282dcb3132274658af0f62245c8b118e35c5085894a374cd)
(br 81
(k 8 23 0x5d8c517e1ba64836c6e97638ca505299e18c498db1ae3246e8a73041ba26c6d94a1941946399224cb90639422642885f0f636c2fcdd0db3645287d0dd25c37c628db2e4374c12f425c3587b17617e528cb0cb1ae29c3e8528f21bc5c93a33c14e1f45f0ea2e4c10c931cc30cb08914a254358c51825f8db0cf1b66e86e8db10e468830db1be3744688728430c608a110e314c90dd17a718d72a43742e4bf1c61c62fcc919e31c3d85f8c71c61ecbd06c9ae2fcc118a4f86e8c718a2f4304548cf0de35cc30bd2e4ad0538c71ba648db1723643746c8b91ae30c9908d17e30c6c97a1b64f85e9c65782e4628bd1b66f83f11e07e638ad0db1ba5d8648dd33c6b86b9821be314e30b91ba33c718d715a4e8a50c914a22c4d8bd1726c86e8c51ae549621363742888713a1ec5d8c31b617a36c619721822e46d93e31c5886d95e17236c719525b8d5)
(br 82
(k 8 22 0xcb11e37c4c86f0ab0e221cb50df166354559761aa324bf0c110e364468bf29c35c718b31561fc6f95a1322d44485f94225c304ad1ae6784688b1c626c539b617e6e86789b1b63046c8d509b1821bcbb1ae1b25a9621562cc6d8e33342d4598bb19633c33cb127436c6c833c9b1b66093e19635c608db0a732413e508d717e7198e1c62843b8751162cc6c8db0d71b64f8c70ab32438c6b8db2c46e89d0df2b4b906f95a36c658c906f8e638c638dd1ae2d4319421b626cb913e1965f86d99a5e82e46c8bd3041c45389532c35c3f89717a22c4a8a72645d85c88319a244658990fe568cf30c186658df1ba26c5e8cd0c31ba5f86589911e2243888b11a3345a8dd1920e45899e21c4f8db0cb3046a86a8df1163046d97235ca9)
(br 83
(k 7 17 0x2643c89b1ba3344886e9820cb35436cbd0e637438cc118e334a10c11be3545a8a115a38cb10e310a37c488cb17636cb70b717a25c508db3642f4588631c61aa508df1765f86b8c717a1f4668e30e32fc9f0b717a23c6388b1963644f98a18231c668af07a3644b88f1c617a244578c717e334a10e30fa37c9f1762cc629920ca334488831b638c3788d03e8cd15e598e33243049715a31417c4b87b0e235c3083b1c64e86098e0c11f4719762fcc3)
(br 84
(k 8 29 0x568678b11c6468d909308a274588872ac20c2e8330fa2ac3788d15a3c86c9ba196374bd0598950de24c478db32c6e86e9221c43d88919e2c432c9917a38ccd0791ba0c332cab10e2bc6d8b117a6286e8cf0b323c498951c62343747193a2f4669920c3112658d916e21c568649c636c30c648cf0fa21cb31ba5a8558c90c938c5688b19e3645a8df1626a8718831121ec648d512622c678db27c20c458d505b9aa30c6d8770f25588f0df2ccb90c30c324c5e8cb0fa27c30c2519e1c6438c919a37cc10cb1aa1c4588db1ba2e45986e99e172374c117a19e2cc7199a4d8324ab0ce2f432c6d9361b65c8dd0ee1b64f86d8cb3145686d8e31725782bccb15a374cf0cf1b638cb50d5364a106f8cb30c32cb70cb2f432ccd0b7196678598dd3246286c8b3116588659820ea2c45e9361824f85e8b928437c6596a5f8d7)
closed_14_51)))))))
(br 113
(br 87
closed_14_53
(br 88
(k 8 23 0x27c5686f126284688f20851062245f8cf11a254b7196264d30eb0cf18a658931b216e3644294a2f4c10771a611c758cf2442dc618cf1a64e8539ba0b718621c4f87b1e44e8d10a734cdf0c91a21be5b86f9a61d6678c109f19e628bd28c1323144489d12a2446487b2dc6f85e8df1ba364629463041b25b82907a1ec6f8530cf304a72d41be4286994e32c618eb13e20c498b31c25c86f8d310e32c608b70d728c6485f96a3646e97636c34c478c917e3846e8d90d3244328c516a33cab0c109e2746f8dd17a36c7587599e1d6478c50d31b237c7593e35ca9)
(br 79
(k 7 24 0x8f126688d90fa36c548cb12a3547096e2840d92949d0ce374698a10a111e2746e8d72a4c519e1b22747097a0b71ae698d51b6374c90df1b6314708bd30c1a26f86f9a636c6c8e117a5587087511a2946e8c517a344618db2cc32c5b8d7166344558c31be75835ceb06712a6f8a91b62cc559720bd2dc364cb18a1a6384629462946d8708c531c5c97e1b236c4d88d1d63846a86c8eb2cc6187098e324274b90c72fca7)
(br 109
(k 7 22 0xad304538c718617e30c538d52940bf3046c8a72943787f1a233c9712a35c1fc4c8a11ae33c850c714a264688cf2442dc2dca509e2446b93a38416e6c8c128c558568c91c221c4a88d0fe35ca916618e2dc618a31b25d8dd)
(br 112
(k 7 20 0x34c6b8d90b71b23042fcb32542dc608751662ac3d8d52d46e86087b1e4274378711722346e8bf2ec16e23cbb1ba33c850c119e35c6c95a16a3ac23c3c9822b4830bd19e35ca90d515a374a705b92a2b42b4a71ae5286e8b715a18a2fc930d31b24084b8dd29435ca91a2354a30eb17e17a6087592630c688d919e4885d87912216e2f46a90a28c4b8bf156314618cf1ba34487)
(br 70
(k 7 19 0xbb1b2274d50b90b71a664883314528498a11522d42f92a1261fc6c8f22b4354509660a134c758d929c0d917c569aa18a5b90e0a134c6c8c9374374244a91722d47597a1ba1ba3c8c51826586e89317218c3a83047f12e2ecc51662ac5e86296a5f8418c90b22443a8b906094a5f8b50c124c338bb13a18a1f4758b916a2fcbd31c3242dc6a8b534c5e8568a70f63145a98e3744e8569522cc688eb33c1d65b8ad1aa364d7)
closed_14_64))))))
(br 112
(br 87
(k 8 27 0x32c2046584b976374374a71b610236c9d069912164348c31322345d8cb1b62cccf2b41ba2344e8b3162678bf1b632cb902b4df1a6439a20d137c6595614e2c45e8ab1ba30c4c8db2d416a2b4d119e36cd70d110224c344b318633c468bd27c0972cc6d95a37c6586f94e2e4588bf0db2d46b8d10df27c3acab2843acc50970ee23c588c50cf2e45a86297a36c2f46293e5b84585a9a230c5f8b91d631434c618d718a4f86d96e518628678d725c5b8678b21625a86293e37c6e8bd083186314ad14618a30c4f8b52ccc10dd19e20c4988d11e0cf214a105d90a2dc6e88f1a25685d8811a24b8b517e1a2628a717a18a2f4c133412e2dcad0db196668698672746f8b110e34434c668c10de344bf0c116e20c458db2e41dc6e8cf10e5984b8db1be344a11ae548d9)
(br 104
(k 7 22 0x5591620c4289913617a3245f92635c5084e88519635c8f0bf2443249f37c32c508a91ae698c305e9a65286f8d51ba33c4795a1722fc6a94610a234568b91962f44e8c91ba5d82ac5c9be34c6e8a51b65a8c507b10a2d46289d14a374cd)
(br 98
(k 7 19 0x6b8eb19e19e3acc10f22dc618458c119e488458d92143546b8c11722f4438758792cc9d0eb13e2446092e1d625c678d92b43044589717227435cad166374b505694e6d825cd91d621c5b86c8cb1864f8d528c3ac6b8b51b628c659421962e4648a51262dc2dcbd11a21c6e97604d1762cc3c9825f836cb7146274468871762fc608c313232c2d4508ad1b632c810518ee1e43688129432c3c8a31d624ca70bf12e1e4448214773ac6192a364cd)
closed_14_74)))
(br 117
(br 105
(k 7 22 0x19222c6889f11223c6788117e0bf2f46d94230c2f4678c514223cc107f1122fc9918e1222f4648c735418a5e8c10f6224648d11ba264598c71aa5285c8cf1a23045f85f94a53815231cc51ba5e8d111e1fc23c6187f284254638b910230caf1322fc4495a15a2fc4c8c11aa18a354a70c5132354af2c42e4538c119e2642cca515a324b709f1aa17a568771721ec4c8c916e29ccb05595e2144f8c11962dcd7)
(br 103
(k 8 25 0x2e46f8ab1321ae3345c86093e30ca70bd1822ac6b8f216a1ae608ab21417a6f8ee0c328c6091a18237c4c91e0cd29c3b8971be35c9b09317a28c5a8418cd2143048d31437c4c8d11862d49d0d113e28c6c86b9262ac3b84698a30c890df1461826289d1861b66686f8830ea28c4b89913a3c94a0d116a11c538cd28c6097e0bf28c314c11a216a2387728437c628d72a42fc2d4991b61822644f8bf1524286291e182528a113a2e4b10528d728c6f97617217e5a85885517e30c4c8d90de274a71ae2ec3b9960d113e5e8628c10fa30ca70c514e448538b926435cb114217a114628190ee20c5091a2745d8cb1b25786b8db12e28c4d8330f61a44c8518772341ae26c852943648f0d916a18cbf1522ec578cb2dc1726f8b718a2c4c7)
closed_14_84))
(br 111
(br 95
(k 8 24 0x2bcc92241a2648d32646c8cd14e1324a86a8bb09221c910d1112244bd0db192334628d71222ec698992b41e4338a31ae3344a89917634c5e8cb29412626c638750fa32c0f835344428a51b233432cbd15a0bb17a448c70ea6b9560732bc3b8c717a2b4628cb1b6364648a712218a4d86d9a618a52962156364668d71321965e83c94a28ca90d10de294638bd0368c6538689b214a0c64a8910d3264344a72c42ec2245e9aa32c528370ce15c6687f1b25585e9525c85c8750be324668d518a25c498db30c2945c8c31b617c628c72d436c688528631b6558d718a30cb706296234c6d89114a264548d71121566685b8c5122224bd0db2bc5d86d96a31cb3)
(br 94
(k 8 26 0x1ac4a87b1a234c1ae68881132254388bb186364af0bb1b2354619461a62ec4a8a312e31c618d91a2568698d11462546c96e10618a518c315a192344712e410e324c510a1d45686b12a34430c931121a65b8bb1aa33c9106895a1e44c86c9723545d94e1a22246a8619262ec398910de34c30cb92843446b99a1161921ecb915a1c4538d71761ae498699425282ec308d913a1443a8b71223346a9a219a5c86b95a24c638568731a62e4a114a558618d9156354668cf1763245686b1ae5484a8751ae31c13a20c638d31eca50528f63145189519a488618d72a434c5c8a918e24c2b8c32ac1ae508c713a254488b911e21c6486b956344890d119a5399619e2e46686c9561d4488c517619e30cad0ab1225b8658c31aa509660933444186892228c2b8771862cc6a8498731462cc3d86f14a5086b9522642acbb2d4172334699a21dc638b318615c254cb0791726286a94e2a4b1)
closed_14_91))
(k 0 0 0x0)))))))))
end Case14

namespace Case15
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 15 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 15 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 15 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 15 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 15 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_15_0 : ClosedState 15 238 (0x440000000000000000000000008000, 0x40000000000000000000000000000080001408000000000000000000) :=
(br 72
(k 6 18 0x17a2bc5c8df13a2642cc5794e1dc5082e4451c21cc3c93e2b42dc598ad0b327c638df1ec2bc8316235437c618b718e35c589563142f4618ad15e314cb)
(k 8 25 0x1ae1ae6582e49d12a2dc578a7112618c905b9c212a618d91963d86c8c9186204658c718229c192578b923c6b8538952d43647093a37cab0af0af1ec6397613a3046587917a224708d51b21923043c8d91c21dc6b956508618c717e2046a86a87b2846b86087d12a354619562d46f9361be0d52bc6f9562dc5f87919a30c1864294e2d42e4d71b24f83448f18616e4e83d9762d4508d917e2e4364648b92ac344c704e942264cb24c3143046f8c714635c8919a1ae4c8708fa0ee32c9d17e3645b86a8490f22244c89318a2d46b89d19a384648d92848302d4a11a2658d912a334618558510e25c86c8d127c2e4e10ab196608c51923f8708af1462fc6589d1b213a558b90b927c6f8991765982fce117228c558831423246f8b50c1172344558df26c5d8d72c4344618648d719a4e8c71823544a8608d92ac304c50c32cc8d0d117632c618708b91f42b8b30f624c5b86b93e1c2418b518a354ad))
set_option maxHeartbeats 8000000 in
private theorem closed_15_1 : ClosedState 15 238 (0x440000000000000000000000008000, 0x40000000000000000000000000000000001408000000000000000000) :=
(br 103
(k 4 8 0xfa2b4628c71322d46b8c3)
closed_15_0)
set_option maxHeartbeats 8000000 in
private theorem closed_15_2 : ClosedState 15 238 (0x440000000000000000000000008000, 0x40000000000000000000000000000000000408000000000000000000) :=
(br 84
(k 0 0 0x0)
closed_15_1)
set_option maxHeartbeats 8000000 in
private theorem closed_15_3 : ClosedState 15 238 (0x440000000000000000000000008000, 0x40000000000000000000000000000000000400000000000000000000) :=
(br 75
(k 6 15 0x1c219e3d8ab13e0cb1b2508e12dc5685d98a1ae3e86b8e10e21e4910d9176244c90e1176184488d92bc24c3e8af1be32c6b8ab2cc1262c45f2e42ac3a8c11be6a8d1)
closed_15_2)
set_option maxHeartbeats 8000000 in
private theorem closed_15_4 : ClosedState 15 238 (0x440000000000000000000000008000, 0x40000000000000000000000000000000000000000000000000000000) :=
(br 82
(k 6 16 0x708c111e1e4304830d125c30cad1b2186234b316a37c548619721b230c5993e1725f82687715e1a4598e113e30cbb)
closed_15_3)
set_option maxHeartbeats 8000000 in
private theorem closed_15_5 : ClosedState 15 238 (0x408000000000000000000000008000, 0x40000000000000000000000000150008000000000000000000000000) :=
(br 69
(k 6 17 0xc50f22bc3546294224c288698f6176558588bf25c6c85896e0db0f2628d52946b84c89116225c6c8e32b41e44c8b3156314b909d1422c4578bf1221d46c8568fa3144d8bb172648cd)
(k 8 25 0x9f2c46d8730b123c4984e8931a61924f8f60ee2b4418c51ae3246a922166244568d31622d41d8e30ee16636c8f1ae4d86a88f16636c4894e1b65786d8d509b2b46287d0b317a324911ae29c9706197a3545f8b70e32d46c9562a42cc6d8bf1561cc5a8af1ae2a49906f1061e44986693e1b64689b16a25c6b8d915e2a4a50ab1b226c718ad0ab2c46b8589862a46a94617a1e4718951ae3245385e96e0c3324af1b20d72f46a95618619a538971362dcb10db16e6286d96a2a4a10c51ae3546486d95e28c6c8a70d914228c539262d4314ad0d5166618ab1524084e88d1c62bc6187917e1b22fcab16a1c6568a5152324b90e317e35c6488f16619223c558b11c6698a915e5d82485f1ae36c35c6294238c4e85c8af1b635c970c324c2e44b8d32946c85e8b12d42acbf0d926ccb))
set_option maxHeartbeats 8000000 in
private theorem closed_15_6 : ClosedState 15 238 (0x408000000000000000000000008000, 0x40000000000000000000000000150000000000000000000000000000) :=
(br 99
(k 5 17 0xe217a20c5f8f62ec2c4cb1c6264364810b92944d8d51ae22430c930d92ac2c4b7)
closed_15_5)
set_option maxHeartbeats 8000000 in
private theorem closed_15_7 : ClosedState 15 238 (0x408000000000000000000000008000, 0x40000000000000000000000000050000000000000000000000000000) :=
(br 116
(k 0 0 0x0)
closed_15_6)
set_option maxHeartbeats 8000000 in
private theorem closed_15_8 : ClosedState 15 238 (0x401000000000000000000000008000, 0x400000000000000000000000000d8000000200000000000000000000) :=
(br 94
(k 4 13 0x374c90d219c304ad18e254668b11723a4688a9)
(k 8 26 0xb51762c46688919617e33c6e8fe1ec3a46a90627416a7485a89b2b4930639262c4418d51963446791e0fa196698c71a22c49704c89b13a6696e1a632c19463976254408d11ba5285b8bb1ba6081a65292e1b43d8811aa274688951822c46e86e97e33c33c4a8d11ba418cd22c34c5a85d99a25c2ec398811822d4a51ba4f84d86994a25c1846989708e2344f0ba1ac428d519e37433cb50b71a65889519a1a233c6997e508408d513a2fc678dd0dd19e418608dd22c2fc508b51764984e8ad0e2214408b116a3745d8d325cc90d30d63a44d8cd13a3746383f0d219a2dc9911e1166794e2a41826489919619e3a46e90631c3246e97e1924a89f1622ec4e9560ad3240f6508851564d87119e09319e648fa2044c8e913a3346386694e10634ca515227cb308b0ca1d46e8cd0fa2b4688e90f631c27c7f14a08b32c6392a2741f4288cf18e4b8749261d2538b30b50ea254689562a4b9))
set_option maxHeartbeats 8000000 in
private theorem closed_15_9 : ClosedState 15 238 (0x401000000000000000000000008000, 0x40000000000000000000000000058000000200000000000000000000) :=
(br 115
(k 0 0 0x0)
closed_15_8)
set_option maxHeartbeats 8000000 in
private theorem closed_15_10 : ClosedState 15 238 (0x400000000000000000000000008000, 0x40000000000000000000000000059000035a12800000000000000000) :=
(br 105
(k 7 17 0x1d25d8608cf1ce4d89515e083136608579d222c7b0648db304314e92ac14226c3a88317a1ac6e9823a4970d70e21f46e8951064f827c6d9824482d4c138c2847389517a26c458dd16a30c6687393e2bca50c131c1a4388e310239c608a10e72ec4f9961d232cbf)
(k 8 22 0x5c9b6354748dd18a2ac6785286932c36c890e31aa32c9b04d8b51aa36c2b27c15e4d8a11c616c238d51ce27cc90af0d117a2d4528db26c3782949b1722542bcdb0de3d8e71862443a4608db18639c9f13a3146b8e333432c6a8c10c11aa7482d4b91125f8cd0bd38cc70274e93341c6508e719a324629820c13a4718e70f21a46193637438cc70c118e688d72ec10a224328751ce38c6895e1d2678b914a15626c448e331c628748e33342e46693a32c3244f8c31562946287918e35c6e9763e80162ac718330826486d0b61922947197627cc10e931c618d709b18a35c7489518e3544e87b3345f96e0a50e92bc7183a4af1b64b8b70fa26c344bb0db2d42bc4f8e9324c10c11aa2dc7489f0a11aa254af16a35c7199a2fc678dd0d717a334718668c12dc678dd31c83))
set_option maxHeartbeats 8000000 in
private theorem closed_15_11 : ClosedState 15 238 (0x400000000000000000000000008000, 0x40000000000000000000000000059000015a12800000000000000000) :=
(br 89
(k 7 24 0x36c142608cb34c6787d1ae39c35c738dd11a5d8628a119635c648fe0972844f8db19e35c739361a63045587b22c3743246093e35c6d8e72bc34ca513a1b66a8748db2e413a468cf14a3746a98e1a6274bf1861d2354608c318a14a354af03f88a508c71ae6686696e16e1c4448a11aa3745f9c616e274628971ba33c6b8711961ec618af1c639cbd)
closed_15_10)
set_option maxHeartbeats 8000000 in
private theorem closed_15_12 : ClosedState 15 238 (0x400000000000000000000000008000, 0x40000000000000000000000000059000005a12800000000000000000) :=
(br 88
(k 6 16 0x558e332c74897192698cd0cd2f42ac4b8d519a39c7188b0631ce3f8c913e1ce5d9822e46e8354ab1162ec3a46190634c5c8bf31c18a608a118e3a4b7)
closed_15_11)
set_option maxHeartbeats 8000000 in
private theorem closed_15_13 : ClosedState 15 238 (0x400000000000000000000000008000, 0x40000000000000000000000000059000005a12000000000000000000) :=
(br 71
(k 7 21 0xe91724d8d51422c42286913e12436c7b1ce14236c4a89b08a1fc5e9861d21c48305b8f65d99a1b61b65c8691622ec4185a8e7324c10b11723a45d87499620c6098e0db162608c738c17a2bc4199a25c638cb19e2ec718ab1ce5981ce508b514a608c71c61d2558b3196112174718db12a3249f0c935cd3)
closed_15_12)
set_option maxHeartbeats 8000000 in
private theorem closed_15_14 : ClosedState 15 238 (0x400000000000000000000000008000, 0x40000000000000000000000000059000001a12000000000000000000) :=
(br 86
(k 8 25 0x33c6381963e8b134c971761622ec8f0bb196458748cf1121243c90636c0ba2c4208851d2234d31ce11e448831b66082ec3888114a698cf1b6304748c32cc0be234d31ae23c748db1ce628b70448d7196698db0f230c9f0c134425c418c50fa33c3984b8e73045b8c30f2648698c10b23a4dd0c71923745d9c61ba39c648d713e36c3c9720c31ce374c71a64e8698bb13a324618b90f239cbf1aa116234418971c62ec6d86d9820ea35c9b0db0ee4f8628db3a4b5)
closed_15_13)
set_option maxHeartbeats 8000000 in
private theorem closed_15_15 : ClosedState 15 238 (0x400000000000000000000000008000, 0x40000000000000000000000000059000001a10000000000000000000) :=
(br 73
(k 7 25 0x748cb0c21b45a8678c52243d85a91e0ad3a44486b2942c4bf1b639cd305988118a1e4e9334334c31921a6718196588b513639c478db142699560a511e2846d9a6334748550f214c388c918a38cbd05d8e9334b71723741a63345f8db3a45b95e34413a2fc699622d44d8af0fa2cc448a50e933432c6687b102194578b511e26c688bf2e4678c31ba2dc2c46697a38cc7)
closed_15_14)
set_option maxHeartbeats 8000000 in
private theorem closed_15_16 : ClosedState 15 238 (0x400000000000000000000000008000, 0x40000000000000000000000000059000000a10000000000000000000) :=
(br 84
(k 0 0 0x0)
closed_15_15)
set_option maxHeartbeats 8000000 in
private theorem closed_15_17 : ClosedState 15 238 (0x400000000000000000000000008000, 0x40000000000000000000000000059000000210000000000000000000) :=
(br 83
(k 7 17 0x970f62e4334698b123c558748d517e36c4b96a33c7186a93a2ec34cb3035c59992344cd2dc6e839c718cd1d21ec238739122d4c90a133c33c6b13e1223342d86d13e38c4296e1c634cb13042fc6b8e912a1625a8749723343448f13a1d2304d30e91823546696633c718bb31c31c6685a8c726c5786696636c618b91d2314bd)
closed_15_16)
set_option maxHeartbeats 8000000 in
private theorem closed_15_18 : ClosedState 15 238 (0x400000000000000000000000008000, 0x40000000000000000000000000059000000200000000000000000000) :=
(br 76
(k 8 19 0x2441b88d0e91c65a8dd34c0b31766985617c27ce702f97623ca51ba608d515217e3446e86e92a638698cb0cb3a432cbf14e24c2fc749661a6738db1760222ec639a22a4af0c70dd1d2284af1962fc4e8a92dc18e2bc3788313e3145a9d21d25b8c109f18e6a8a91c66683585a98e39c1266399a19a4a8658d50ce3a4bf0cb2bc6d8159565c85b8d11b6304348e71c62a4678c70cd29c598748db1a65797a196344334699163a44e8314d32ac2ac689762e4598db1ba6b8638348bb1ae2cc3d88d1ba39c3e845922698bd1b62a4ad)
closed_15_17)
set_option maxHeartbeats 8000000 in
private theorem closed_15_19 : ClosedState 15 238 (0x180000000000000000000000008000, 0x40000000000000000000000000410000000600000000000000000000) :=
(br 83
(k 5 19 0x254618930fa2fc3b9823545d8608bb27c678e30c12e41824a88b2bc6585e9922cc628a9)
(k 8 27 0x2dccd1a64d86691e1dc568b118a1a633c5893e2fc618698cd22c4b8e30b11c62b4648cd19e1964b88f18a16a4f8d317e6382b49713e2e430c951a62fcc10c719a1963f8bd06993625c638cb16e38c9506518e3e85e8e3284618bf1825d8658510c2154298d119e35c698b112a2444c8a115a2f4618bf2342dc2d47f11634c688c10d318e4b8458791a6344608e327c2d4bb0e326c568698c733c31cbf1ae4984f8950ea2646a86391a26c508c919e30c568bd0c93046885d97e3d82dc4e8a117e3145a98e598214468bf13e638bb13a2644d87199a07131c66942196698699aa35c34cd121c3246a8d719e18e35cb10f61624d8b30c12ec1624d8b327c324c50c72fcaf0cd12e274628bf1823445885898e136324468c5182254588c717e57869986284334b70c30c22dcb32042bc698c712a186588bf1820e224c6b9161822bc2e8d327c5d85d97a17a5b8b31c6558a9))
set_option maxHeartbeats 8000000 in
private theorem closed_15_20 : ClosedState 15 238 (0x180000000000000000000000008000, 0x40000000000000000000000000410000000200000000000000000000) :=
(br 82
(k 5 14 0x1aa2e4d30398b53445d9821824a8bd1862b430cd71c6324628a9)
closed_15_19)
set_option maxHeartbeats 8000000 in
private theorem closed_15_21 : ClosedState 15 238 (0x180000000000000000000000008000, 0x40000000000000000000000000410000000000000000000000000000) :=
(br 81
(k 6 17 0x17a26c4e8e317e17e6386396e1822f4970e318e5d8478e32ac6b86b8bf27c34cb91aa2a4598668cf1c6354af)
closed_15_20)
set_option maxHeartbeats 8000000 in
private theorem closed_15_22 : ClosedState 15 238 (0x100000000400000000000000008000, 0x400000000000000000000000004b0200005000000000000000000000) :=
(br 98
(k 6 16 0x3741ba354d91223445c8c93ac438a30b71aa4e8cb08f16e21c4c8d13340d6164288b73344386510628c6893e2fc36cc1)
(k 8 21 0x4999e1ca3646696619e374bb08d35c2ec6797e0d919e214b91923945d87597e5381dc6d8d22fc6b87b2f42ec538d51921dc4687b1f43246686c8e5192598dd1ae36cb50b50b91262546e91a1ca3d8990dd1dc5e8bf32c0d92ccb511636c354468dd1b611ca70fa176678d70cd32c5f93e0a11223f8531b223c408cf1ae24c6586589319e35cbf0b314e1cc458eb1aa3344996a16a35c9f1921962fcbd07f07a244648811b2519a2083196348bf1ae17a32c418d911e668dd0eb1b2508b30509b26886896a02d0ba1dc5d9b23346d865142244688dd16a2fc9f2dc1d6728d50f20f2344b71ba14e4a83b1660cb1e47293e33c1aa6c8cf22c3943990a10a25c3f9ae1ca5e86b8d51ba33c344bd28c33c728dd2ec3643f8e52d46498619e2fc3b8bb08b0fe1a433ca112a1dc5d8e51b2538499d632435cbd0fa1b229c4f8771923acc304f8bd1b26b96a36cc1))
set_option maxHeartbeats 8000000 in
private theorem closed_15_23 : ClosedState 15 238 (0x100000000400000000000000008000, 0x400000000000000000000000004b0000005000000000000000000000) :=
(br 105
(k 6 12 0x811826c8678cd17e508618bf2142fc930b719a2fc319a209329c5d84f1b217e23cb727c27c538b91aa3ac438cd31422c6c89f18a658498831aa518e5)
closed_15_22)
set_option maxHeartbeats 8000000 in
private theorem closed_15_24 : ClosedState 15 238 (0x100000000400000000000000008000, 0x400000000000000000000000004b0000001000000000000000000000) :=
(br 86
(k 5 11 0xd50c533436ccf1a2394394679863246e8668dd11a324619660ee354598bf1022e46e8db27c3acd7)
closed_15_23)
set_option maxHeartbeats 8000000 in
private theorem closed_15_25 : ClosedState 15 238 (0x100000000400000000000000008000, 0x400000000000000000000000004b0000000000000000000000000000) :=
(br 84
(k 0 0 0x0)
closed_15_24)
set_option maxHeartbeats 8000000 in
private theorem closed_15_26 : ClosedState 15 238 (0x100000000800000000000000008000, 0x400000000000000000000000004b0010000400000000000000000000) :=
(br 104
(k 6 15 0x6a9ca34c758698eb2342ac6a91e2fc16a7597a1ec34c488c517e608758ab17e4d82f4c11666b8cf06791a214408b31aa518a9)
(k 8 23 0x388b918a204498dd16a32c6d86985e9d62644086c9560413145a98e2cc36c6c8bd2e43645e8911466e91a18a2f4388c104698a598cb1a631c7706c972264508951222d4698d72dc2f45a8dd2ec0cb2bc8d1563745b8eb3942f46288f17221c17a6c8bb196558728b511a5985c98e18e2bc6e9b63d82ac758a312232c3d88711e6286e8cb2f46382f8bd3046b86c8991825985e9421ba5b9860992bc5e88d0af17a478264af21c31c710af214254629222e42f4758b91b65a85a9ca172264b304898e394a13541a65a8db1962dc3ac5a9ba1dc3746998a142618638eb3542d4758dd394314728ab1d630c698bb3049f0b71322346d8b90d72f4394d30e52ec32c5c9ba10a2f46d9aa1322f4c326c31c488c11722f4388cb1421426a8bb2fc17a75822c9b304698c30d33543046994217a5f86093e2dc598cb1ba678a9))
set_option maxHeartbeats 8000000 in
private theorem closed_15_27 : ClosedState 15 238 (0x100000000800000000000000008000, 0x400000000000000000000000004b0000000400000000000000000000) :=
(br 100
(k 5 14 0x971022ac5d8d11aa728578470ae2545a8b931c678c11ae1aa2844a8d730c4d8b7)
closed_15_26)
set_option maxHeartbeats 8000000 in
private theorem closed_15_28 : ClosedState 15 238 (0x100000000000000000000000008000, 0x400000000000000000000000004b02006c9c0d804000000000000000) :=
(br 61
(k 7 15 0xa126c6e86686f2cc628db0e52fc3744d8cf1b236c4c9060c51b64f8bf2e421c468c51aa758728bf32c304458a313a394758d52ac2fc5186f1561962c4608612344587f1d66384388b32433c608e513231c568bf106324c3)
(k 8 22 0xcd1ca1ae3ac648cd2cc19a598ad1023ac6c8db19635c930cd10a1fc6d8cf1964f856832cb91d61fc9931c2646c8cd10650832c9f1b635c63831c85354649560d52cc5c9461d62b4498cb13635c6e97e13a5883ac378ad1924e87319a24c102668cf17e32c5893e3646b86c9561923343b8eb1562fc6a946688758d91562b46b8db19232c3ac648d71aa18c5698e3348b0669661b2558b906399a364930931a24f88b1ca18e2fc3f88b1a2418b105993e20c5887710e394cb0b318e758668eb17e5187599262815a638d118a22c851961666c86e8c715a3acb108d13e508bf0c91ca35462946618468c51623ac498dd19a0fe5f8678933443646b8b928c35c728c719e2fca10cd1ca20c4f8b91d622c378d118e5581ae4f9663741a46b94228c35c459621d6558bf26c35cc90b11562b4758a130cc1))
set_option maxHeartbeats 8000000 in
private theorem closed_15_29 : ClosedState 15 238 (0x100000000000000000000000008000, 0x400000000000000000000000004b02002c9c0d804000000000000000) :=
(br 94
(k 5 11 0x24c418a105f93a22c9b0bf1a21dc6a99a17e354628e528c6c8ab1ae0d726c518ab1ca608518bf19e394c3)
closed_15_28)
set_option maxHeartbeats 8000000 in
private theorem closed_15_30 : ClosedState 15 238 (0x100000000000000000000000008000, 0x400000000000000000000000004b02000c9c0d804000000000000000) :=
(br 93
(k 6 15 0xcb1262fc6e8cd17a1ca344459421922f47b0fe31c608810d51b20cb274cd1423945e86a9564c85f86f1ba22c5589d2b42f4c3)
closed_15_29)
set_option maxHeartbeats 8000000 in
private theorem closed_15_31 : ClosedState 15 238 (0x100000000000000000000000008000, 0x400000000000000000000000004b02000c9c0d800000000000000000) :=
(br 62
(k 6 15 0x6e8b91262c47599e314284608ad31c648d90ee1622b44c88b136344648bd35c1aa35ca30dd2ac568991361464089f0a1182394830e5324c309f1922f46e8c72ec3946b8b11d62eccb)
closed_15_30)
set_option maxHeartbeats 8000000 in
private theorem closed_15_32 : ClosedState 15 238 (0x100000000000000000000000008000, 0x400000000000000000000000004b00000c9c0d800000000000000000) :=
(br 105
(k 6 20 0x568cf24c668db1aa2641ae498628762642e8d909a1dc378711b64f8c30bf1ae2c46687b26c1ae498850cd2e46a94619e508498850fa26c6c8d119a1ae4f9561b21dc5087d2ec658e5)
closed_15_31)
set_option maxHeartbeats 8000000 in
private theorem closed_15_33 : ClosedState 15 238 (0x100000000000000000000000008000, 0x400000000000000000000000004b0000049c0d800000000000000000) :=
(br 91
(k 7 24 0x19ccd07f1021c4598ab2742fc2b8751b635c6e8cf1064d8334628b31fc418871b626c770628b33349303ac4d99a35cd919619a498db18a4f8314eb19a4583346734435c678cd0d23145f8d128c274728d913624c6b88319e5e826ccd1ae20c3f8a30d922c2f4ab19e3e8364d719e32c6888b18a2fcb10758d9274364598bf1d6519421363ac628d11626482f4410ee1fc3289f1b21a43e8e51a22ac6e97619a2cc658c513e2847598e34c284c3)
closed_15_32)
set_option maxHeartbeats 8000000 in
private theorem closed_15_34 : ClosedState 15 238 (0x100000000000000000000000008000, 0x400000000000000000000000004b0000009c0d800000000000000000) :=
(br 90
(k 7 18 0x17a3243644f8e518a2b4c304f9b23244696617a3149906189f1a26b8bd1ca374a10d92e44986e8c31d622c6b8d118a24c598b932c27c628e534c28465827cd71863f8d309f142358ad1261646498e36c1f46e8bd1a21ba4d8c918a20c638d32dc2dc648d31aa2f46399a19631c2887b06f2cc5e8dd192142618ad1b6334bb)
closed_15_33)
set_option maxHeartbeats 8000000 in
private theorem closed_15_35 : ClosedState 15 238 (0x100000000000000000000000008000, 0x400000000000000000000000004b0000009c0d000000000000000000) :=
(br 71
(k 7 20 0x2d49f13a0cd364d51620ee5c85a8cd13a5d85a8eb31c5086687d1ca2d4629920c516a394648ce6586a97a09b0da3ac5c8450d23442e4bd034b70569b22c4648a31a22ec5e8d50d522c5b9561722ec758b736c18a2cc9d1462ec5c8c72fc2ec5187f1aa31c3ac7d17e2dc26c8b17a678508b51a232c5b8cd1ca698508d10d1364458c906781a5b8cb02d1aa2c46496a6b86a8ad17a35c5a8cb18a102418b717e324c3)
closed_15_34)
set_option maxHeartbeats 8000000 in
private theorem closed_15_36 : ClosedState 15 238 (0x100000000000000000000000008000, 0x400000000000000000000000004b0000009c0c000000000000000000) :=
(br 72
(k 7 20 0xcd18a23c1ca344931425b82dc598e53247598e35431c6a9561aa31c7287289d314bf0e51d63545f9621922e4156638b3162758d135c2fc6b9ba18e1fc5f88f1ba354ad0c517e6d85f8b91ba22c388d11ae1bc6487d3041b65f89f1ae2c45b8e534c2fc698811322dc648dd1aa5d81a23146e892428a130c2fc274c70da1f42cce504699a34cc5186284648db1ba658cf)
closed_15_35)
set_option maxHeartbeats 8000000 in
private theorem closed_15_37 : ClosedState 15 238 (0x88000000000000000000000008000, 0x40000000000000000000000000530000801c00000000000000000000) :=
(br 66
(k 6 16 0x6d98a33455895136394394c316e31c678b51ba1a630c568e516e21cb90db12a31c618cd1ca33c5a8ab136478cb)
(k 8 26 0x30c204728bd0a63745d8c30e631cb30f62543346d89927c176394b311a2544f8dd19a4984889312a2f4b70db0c72cc5e8cd186478598531023744388f172244678cd3542644f9a616a19a588c704492a5e85e8b52ec6e8b72ac204388c312a0e52cc911b62ac34c5c9aa1b63547589523c30c408870e21dc5c8d513e2ac478e50c7314b11ba0bd1725996e4b8728c30c32c46d8bb16e578598c31561ba4b8598eb1b630c8d0ab21c498af16a5685a8e51862cc638db0ea2646a8d319e16a5685899a4d85e8ad0cd1324d85c91e36c6a9460db2c4698d519a26c4f8c70c71b65585e9462dc1a65e9761b65a8e51ba1b62ecc528418a32c3c96221c4d8d513e2ec488710658910ea26c6a962408d312633c2ec5e8d31aa2cc508812246d8a30c73741622f8d519e2cc498811b6374ab0cf1862ec6e8db2bc2f4b706289716e2acb11b634c4d95a3348b))
set_option maxHeartbeats 8000000 in
private theorem closed_15_38 : ClosedState 15 238 (0x88000000000000000000000008000, 0x40000000000000000000000000530000001c00000000000000000000) :=
(br 95
(k 4 8 0x758db18e2ac728d519618632cb9)
closed_15_37)
set_option maxHeartbeats 8000000 in
private theorem closed_15_39 : ClosedState 15 238 (0x80000000000000000000000008000, 0x40000000000000000000000000538280089c06a02000000000000000) :=
(br 92
(k 6 17 0x186104408d128c568711623145f9ca3346a8669760519362ecdb18632ceb07913a2c4688b31ca28c5f8658d6196628db12e2d49f0d113e394c1)
(k 8 20 0x2d4cb0b32f4448c918a284589ca33417a6686d9ca558558b51ca4f85e8344649662b4559ca5186d89b0c61a226c4f8db32c1f4558bd1b65198e07110236cab0d51562046b8cd1a24d85e8ad1925184e9961622d49f0d719636c6892e0cb19cc73ac26431c9b0ee36c508648dd19a35c5e9461ca398729561ca4b8659d6618264ab16a3246b8ad1620c62b4388c525c6886a8d71921c43a9461a235c6487116a3ac9f30436c688d519613a518758c52642649b0eb30cbf0b10891326086b88712225c6d8e515a6585589f1b632ceb06d97a2b46089f1aa35ca30e51823746b8eb1b6618304c331c1964c8db0e628c3acc32fc648fe0eb0de394490ea13a6683b8e51f42cc5f1622d42c43c8731fc27c710cb1ca35c638d50964d85194218a5f8dd186186374388c5304bb))
set_option maxHeartbeats 8000000 in
private theorem closed_15_40 : ClosedState 15 238 (0x80000000000000000000000008000, 0x40000000000000000000000000538280009c06a02000000000000000) :=
(br 91
(k 7 20 0x224cb17a36c18cc703e88513e729660db394659720ce6485c8cd0fa1a43a86897a2845f8d71ba324a31aa0e51146398213a2fc668d713236ceb0c71823ac264cb25c1142c86d17a3943f95a0d128c4c8eb11236cab0bd1b635c758d50d7304728dd2ec3946d8bb18e1ca304648fa1921749709d284c3)
closed_15_39)
set_option maxHeartbeats 8000000 in
private theorem closed_15_41 : ClosedState 15 238 (0x80000000000000000000000008000, 0x40000000000000000000000000538280009c06a00000000000000000) :=
(br 61
(k 7 17 0x1ca568ab1423444f86496e0ad186324e51425987297e2e43246d96a19a31c6d8a11ba5d8728c72f46a82fce518e2e4c504e8bb36c4f8cd1923445f8ab0d516e2fc568cd13e3247f18a30c658c73ac18e5f8ad17230c648bb18a334c1)
closed_15_40)
set_option maxHeartbeats 8000000 in
private theorem closed_15_42 : ClosedState 15 238 (0x80000000000000000000000008000, 0x40000000000000000000000000538200009c06a00000000000000000) :=
(br 103
(k 5 10 0x599463546f18614635481038962568518ad0c516a4c89f12e658668bb1665c84d8cd1462fcc9)
closed_15_41)
set_option maxHeartbeats 8000000 in
private theorem closed_15_43 : ClosedState 15 238 (0x80000000000000000000000008000, 0x40000000000000000000000000538200009c06800000000000000000) :=
(br 69
(k 7 19 0x18216a304588c510e658304b117e2ecc30659622fc5a9920c916a374cb2cc2ec488972f4274618b31423247b0db1ba30c658d70eb2ccb70891b61ba304bd16627c4289d28c2fc5e89118a18e314618bf1122746b9d618a30cc10b1196598598c92d435c5e8b32dcad0dd1ae1ae518b30db2dcab0eb11a244508c10c21d42dc6093e1122ccab1622746b9a21622b43f89d18a0c5162759122cc6d8dd354196344eb18e678cd)
closed_15_42)
set_option maxHeartbeats 8000000 in
private theorem closed_15_44 : ClosedState 15 238 (0x80000000000000000000000008000, 0x40000000000000000000000000538000009c06800000000000000000) :=
(br 105
(k 7 19 0xd106b8d52446d8bb2ac668598bd0fe3246a8751ae518648691022cc469420d51925e8cd1424d8688db2142346493e1662f4608c719236c4689f2d42f46a8ab10a3ac5a99e0a32f4668bb11a3445a97217a36c2b85e8cb166204452642245b8d7182324304c703699218c308c7112678b50912cc4c95a13236c40885192618e5)
closed_15_43)
set_option maxHeartbeats 8000000 in
private theorem closed_15_45 : ClosedState 15 238 (0x80000000000000000000000008000, 0x40000000000000000000000000538000009c06000000000000000000) :=
(br 71
(k 8 19 0x5f0d621c648589d627c679aa0cf1926995a1d62843f8d5192224559461921b61646786f2b42f98e15a1b6468b518a324758ab394344758c717a2445885896a32431ce52dc192568758e52dc6a97e13e28c488b11b62e418e2f91a2fc2d4598b919e629961322dc7283e996134588ad18a2e431c648c52fcc10ab1821ec568eb18a1621fccb14631ccd0a30c51b6758d319a6b834c6695a28c3accb1821662f4b90639622cc6d8c53241b63f96e2fcc3)
closed_15_44)
set_option maxHeartbeats 8000000 in
private theorem closed_15_46 : ClosedState 15 238 (0x80000000000000000000000008000, 0x40000000000000000000000000538000001c06000000000000000000) :=
(br 87
(k 8 25 0xcf3246d8dd1ca3341bc3c9720679925185d10e2446d8e52b434c6d868966174990688db26cb704d96e264458be0e53243f8b71323346891e0b726cab0c91a233c599d61921923acad0e236c5c8cd2343346489f3541a26a8688db2dcb10b13041aa2246088b344598cf1b66b8678d71623746a8c11a24b83546b8c111e1ec5c9d615a5989f156628234b918a3741343e8dd26c354cd2ec3ac608731723244c84c976394bf07299234c7589919a304678b11ba2ecc3)
closed_15_45)
set_option maxHeartbeats 8000000 in
private theorem closed_15_47 : ClosedState 15 238 (0x50000000000000000000000008000, 0x40000000000000000000000000780000000100000000000000000000) :=
(br 100
(k 5 11 0xa737c558b318215630c5c97e1263449112a27c628a9)
(k 8 25 0xd117a364668c32bc3c8950df26c1726190e15a37c688db25c6a81bc688df2e409d35c6d972588ad0f625c528c11aa5185a8c327c1b65c8c315e37c30c4f8db2d4182618df2b4589060c11062e4c31be598608db19a15e4186092e2645185798611e4a82c461982334930d527c5a8df2dc35c6a8df0df1b65c86a8db2dc24c6c966558a905996e28c6f8d50c32ac4f8a91ae53830cb90b31ae608cd1a23542c4af0b9106568668a71aa5b86094a2a47f0db0f62ac618ad0c11b635c4919a1aa5b86194e2a48105695e0b91f42e86513e2245a9261825e8a70df1ae304568bd2c45b85c8ad2acbb0b117a2bc4b8c30ee0b93046b8df0f625c619262ac2f4668971864485b8c329c30c668af24412a2d49327c27c558c32cc27c558b52ec5497e15e2742f4578d125c2dc578fe13a2b43d86521c2bc8916216e5386d899182488168910f61bc4e8a727c2e4448c113a4a8608a32fcc5))
set_option maxHeartbeats 8000000 in
private theorem closed_15_48 : ClosedState 15 238 (0x50000000000000000000000008000, 0x40000000000000000000000000780000000000000000000000000000) :=
(br 80
(k 6 16 0xc519a1aa24cbf0d51061f42c86d126264328df1b65b8a50bf1ae27c448d913a37cab0df32425c4989d0e626c668c51b65e8a9)
closed_15_47)
set_option maxHeartbeats 8000000 in
private theorem closed_15_49 : ClosedState 15 238 (0x40000000000000000000000008000, 0x400000000000000000000000007981001b3803800000000000000000) :=
(br 65
(k 6 22 0x9217c3e8cd19e36cc31461966286d8cf186438628c325c30c6d93e31c6a86a95e18221c518af2b436c3d8871821f4568c51862bcbb0c30f621c638a315e1f45a8ad18a27ce317e1962fc6d8c536436cdd0c11aa374c9)
(k 8 21 0x79112364cb1c63744f8db0d51462743e8d90db3046e8cf0db19e659321c63242bc4c8bb16a658dd234374658e30dd2646d98e17632c518db0d9196468c71ba16a38cc12b415a264cb1b60d535cc11ba29464831caf12e35c6e8c916a718fe0cf21c368990f63745a835ccf1ba5d86e95e1c6638608cf1ba4f8db26c16a6489f15a3046c8771323746d98a0a516a658bb07d3043d8810af18e4c8438bb15e3584a91a15e0fa2bc970de2346b87193e3b8658c111a27c409920a532c6c8bb26c10e658af0ca2d4ad30c0a11f45d90e3245a8af12e1423d832c6d86d94a31c5d9423649b0609121f4638771b6196274348db26c578a31b26183748d1461963f86d8d730c6c95a15e31c6d8a11ba6297a1ba26c4a89f18a324364648c517a26cc32fc2845e8a315e3143746b89f15e718c917e10226c5f9861ae30cad1964286188910e3145f8c113e1862fc9b19238ccd))
set_option maxHeartbeats 8000000 in
private theorem closed_15_50 : ClosedState 15 238 (0x40000000000000000000000008000, 0x400000000000000000000000007981000b3803800000000000000000) :=
(br 92
(k 6 14 0x518e335c2bcdb1360992bcbb06b90a618578c125c354bf0579062945f8dd31c30c4b8bf1ba1e43e97a1b62f4c50e3334354c9)
closed_15_49)
set_option maxHeartbeats 8000000 in
private theorem closed_15_51 : ClosedState 15 238 (0x40000000000000000000000008000, 0x40000000000000000000000000798100033803800000000000000000) :=
(br 91
(k 7 15 0xaf172354668dd0b51323346e90618621c264b919a37467936172314258cf0f636c4b8bb1d41ba5c8c51b61ba7186e9021bc850cd1ba5e86c8e315a2544c99609b33c328c71823544f86593a18a398bb17a15e3e8dd2842f460883146204718c519a1026586094230cbf)
closed_15_50)
set_option maxHeartbeats 8000000 in
private theorem closed_15_52 : ClosedState 15 238 (0x40000000000000000000000008000, 0x40000000000000000000000000798100033803000000000000000000) :=
(br 71
(k 6 16 0x14a1fc63828c4d9822bc638bb35c17ccb17a10a28c5e97213e5f86d98a13632c6c85c97e5b8304b713e1b65e8d51126685a8c117e27c629c60de20c4b8cd14a2bc6a8b918e2fcc9)
closed_15_51)
set_option maxHeartbeats 8000000 in
private theorem closed_15_53 : ClosedState 15 238 (0x40000000000000000000000008000, 0x40000000000000000000000000798100013803000000000000000000) :=
(br 89
(k 6 16 0x35c60827cd71ba5a83e8fe31c678c91b618231c679362fc3246791a3342bc428cf17e3645c8c930c2b46087b11236c36c678710fa2b49918e6582645e9ba36c668bf18632cb7)
closed_15_52)
set_option maxHeartbeats 8000000 in
private theorem closed_15_54 : ClosedState 15 238 (0x40000000000000000000000008000, 0x40000000000000000000000000798100003803000000000000000000) :=
(br 88
(k 6 14 0xdb2e46e8952dc6486388d1922bcc50dd1b62f43b8871b23547194235c3646b8db2d435c5d8bd19e16e3546e8b936c608b326c6686a8c519e35cbf)
closed_15_53)
set_option maxHeartbeats 8000000 in
private theorem closed_15_55 : ClosedState 15 238 (0x40000000000000000000000008000, 0x40000000000000000000000000798100003802000000000000000000) :=
(br 72
(k 7 17 0x6a89d17a1e4388cd1ae1821b64c8b30c24d84b8c110631c668871664685c8fa2fc1c65e8af1321e45096e32462821c4b97a19a2348512a2bc3d8b718a3245f98619a25c3886691a31c5086d95e1b6264569c61f46a8b70c115e4d8618af11e2ccc917e658cf)
closed_15_54)
set_option maxHeartbeats 8000000 in
private theorem closed_15_56 : ClosedState 15 238 (0x40000000000000000000000008000, 0x40000000000000000000000000798100003800000000000000000000) :=
(br 73
(k 8 20 0x578cd2644d8c11b22e43e8284c11461c44f8b311a2c46687d1ae6386d8b911a3347185e8a315a234c1136364c30718b13746c8cd060972618a12dc1b230cb72fc30c4d8a118223c5f99e19e1f42888717227c508bf0c32dc5e8b11b65a8518ad0e22344d8b516e3045f8cf1ba5d82d471895142608b917e64817a4d8d7284448508d71c435cad0fa186224478db2d430c318cd0fa11c3f8712cc1823e9761ae26ccf0448be38c509922fc38c568992dccb)
closed_15_55)
set_option maxHeartbeats 8000000 in
private theorem closed_15_57 : ClosedState 15 238 (0x40000000000000000000000008000, 0x40000000000000000000000000798100001800000000000000000000) :=
(br 85
(k 7 20 0x18a1b6578dd1b238c5c8719221825f8d70cb3242445c85d0e323c3a8c11b22046e86e97e1b6364a12dc1965782d0d221c5b8950b22b46e8b913e36c2c4d72d41aa204cb1621846e8d91821ba5b8b90b938c38c5c8db1ae5a86c97e4d86e8c51221644486f0fa3245b98e0db3045f8d919e224718719722c43046596a3246b96611a2dc6e83142b2bc5f9760e332c3e8ad17231c2e4c119e36438c5c8d926cc3)
closed_15_56)
set_option maxHeartbeats 8000000 in
private theorem closed_15_58 : ClosedState 15 238 (0x40000000000000000000000008000, 0x40000000000000000000000000790100001800000000000000000000) :=
(br 111
(k 7 16 0x1b625c488ab1860c336c6b8e32b435c810db1aa24c518ab2846e833c4b87732c4f881186354c90c91aa588568a510e14a508509922c46a97a08f1462ec4f8913244c8a116236c6e98a14238c5e96e1921c4598e309730c5a8831aa2ec30c649020af354598dd2ac5297212a30c598cb1121c44686192626c6a8658c32ac6b85896e294bf)
closed_15_57)
set_option maxHeartbeats 8000000 in
private theorem closed_15_59 : ClosedState 15 238 (0x40000000000000000000000008000, 0x40000000000000000000000000790100000800000000000000000000) :=
(br 84
(k 0 0 0x0)
closed_15_58)
set_option maxHeartbeats 8000000 in
private theorem closed_15_60 : ClosedState 15 238 (0x20000000000000000000000008000, 0x400000000000000000000000005c800000fe00000000000000000000) :=
(br 88
(k 6 23 0xb50f61644b85a992254488e1176224688870e120c678b3172374628c32dc33c6e8c532c6d85b8bb0b624c3146792e3646d8b31222f4c1)
(k 8 24 0x1963542844389b1ba5d86598e18e6181d65f8831763243989117a1bc33c9b0cf30c6d8679aa344a11c2608608c718a1b4678d917e35c2fc608971863849906397a25c6c92634c7582ec4b9823ac6992a05b0de1e44889919e758d512e2ec638d318636c9d1ba5b867833cc11d65e8dd1ae0649824d8791863746396e2747d0d51222846389d1ba2fc6b8758bb12e3844c8c50fa31c698dd2dc678d127c32c2f4b713617a26c870bd1164a8dd1aa0c532cbb1b630432c5b86d1825f8758bb384b90c106392e2746d8cf1ae5b8cb1863742dcd30c719e508698dd27c8506087b0e633c9717234c6886084496e34c5c97e0eb2dc6c8d31720d324c5e97e30c951ba16e3044a8dd26c304a10688e12dc791aa36c364698c51c225c4a88d17236c508dd17e5d96a1aa2ec5b8910b71aa6b8db0e116a1cc6b8eb12230c6d97e37418a4c8d11222e49f0d51b6374a10c733cb3))
set_option maxHeartbeats 8000000 in
private theorem closed_15_61 : ClosedState 15 238 (0x20000000000000000000000008000, 0x400000000000000000000000005c800000be00000000000000000000) :=
(br 86
(k 7 20 0x35c6e8e110a1c25a88305b8933646e8b118a3846b86c93a244bf06c96e2c44689d1223545a8b91ba5d8db06a9762e45a8c91ba36c3f9360bf364b319e0d71923645f8ce0992f4478891b6458b50678b72f4689220c92f46c9361924e98e0eb3643ac930d7214598cf1ba4f82dc5f89f18a31c488dd19e0699619e2f4378d11b62445c8e11662c4384c51763acc1)
closed_15_60)
set_option maxHeartbeats 8000000 in
private theorem closed_15_62 : ClosedState 15 238 (0x20000000000000000000000008000, 0x400000000000000000000000005c8000009e00000000000000000000) :=
(br 85
(k 7 25 0x5a8cf2b43245e8850fe20c3e8dd1c221c478971ae36c4896e2e43646e8cf1b64c85e8d916a1d44b84d11a36c6e97635418a1e44c95a2dc488cf1ba1323149d2fc1b2568d527c618a11960fe1f4468b517633c6e89f162284d3)
closed_15_61)
set_option maxHeartbeats 8000000 in
private theorem closed_15_63 : ClosedState 15 238 (0x20000000000000000000000008000, 0x400000000000000000000000005c8000008e00000000000000000000) :=
(br 84
(k 0 0 0x0)
closed_15_62)
set_option maxHeartbeats 8000000 in
private theorem closed_15_64 : ClosedState 15 238 (0x20000000000000000000000008000, 0x400000000000000000000000005c8000008600000000000000000000) :=
(br 83
(k 6 25 0x11e5a8cf10a174348790fa3846d8992dc6a8a10eb34461819e698792dcb10b71ae5985a8bb2e46e833c6e96e5f8c70c719e658508b91322142d4758bf10e30cb11b21d4638b3176608a9)
closed_15_63)
set_option maxHeartbeats 8000000 in
private theorem closed_15_65 : ClosedState 15 238 (0x20000000000000000000000008000, 0x400000000000000000000000005c8000008200000000000000000000) :=
(br 82
(k 8 25 0x6c95a1ac4889d1122f4628e11ae638db1aa0eb18e3c8c112a35c6d84b93a5b8dd0db2d43ac6386b12a36c5e8d71ba61817a3c96e2b47088d1aa3745a9661b224c4a8b316a2dc6e85b893244d31520d31ba384b71923545c8c31524f85a8c90e21ec758991ba1d46d8c70c9304a70c116a36c648324c131c618bd1d6182628d728416e608eb1ae3246189d11a1d6538284c11726989f1ba16e5a8758b52ccbf0c71b23246a8dd1a616e1e4568b91422449f0d30c61cc468b72fc2fca71862a4cb)
closed_15_64)
set_option maxHeartbeats 8000000 in
private theorem closed_15_66 : ClosedState 15 238 (0x20000000000000000000000008000, 0x400000000000000000000000005c8000008000000000000000000000) :=
(br 81
(k 8 23 0xdd12e2c46b9b20ad3144a9d61561b46d87d1c2244364b113a26c688dd2dc3643143a87d3ac4797a1c225c5b89d13e344658db2940ba628e11222546e86494a698a90d91d61d61b25e9322743ac568c91fc35c4e8ad0fe2446291634c3ace12fc3246788717a19e2f4b705f98a2dc6792e36c2b4e10b72c4549820d91925289d11e1b2568d717a17a508bf152384c70e10c52fc5889f12e33c508d310a35c3ac698d72946d8dd1525984c8a90c92545b89f17a31c6e8384c7274bb0d31c21fc3687d1ba2c4548b30dd2fc688c11d6538d5)
closed_15_65)
set_option maxHeartbeats 8000000 in
private theorem closed_15_67 : ClosedState 15 238 (0x20000000000000000000000008000, 0x400000000000000000000000005c8000000000000000000000000000) :=
(br 87
(k 8 25 0x33c4a88d12e608dd1a60951ba698eb1363043446b94a2f4b71b617211a3ac8719e1ac688d71b634c7098e0db2b45e88d12e2546991e19e374698971a20d33746894a658528c116e31c6d8e11ae1ba5886e8d319e35c6d9665181a25b8cb34c7588d0689d65685699e2cc34c428e131c6d93e16e33c658d12ac196698b111a3046d8c70fe344708d728415a678b91061743a8d10b734c3c8c71b65a8708bd1d61a65c8a515615a2e46d8dd2d4bf05a8bd254598d114221c6d85a98e2244f8bf19e32c708eb1ba618358cf0ea2e42e4d313e35c568791a22d4d50c11962fc3888f18e28c468d7172374708db1aa5382e44f8ab1861e4d51621865e86089a3845f85b8791aa568dd2ec6c8a9)
closed_15_66)
set_option maxHeartbeats 8000000 in
private theorem closed_15_68 : ClosedState 15 238 (0x10000000000000000000000008000, 0x400000000000000000000000005e890001b700040000000000000000) :=
(br 63
(k 6 14 0x19a26c628c31ba1d62b4678d32cc0d5274b30e223ca70568cf32c4996e19e3ac4397212222c4989b13e2cc34ccf172374bb06a8d332c498b92fc3143d8569222ec6e86b13618a4f8d530424c6a8db1ba5a8c9)
(k 8 21 0x678264cb17a5b89305b95a47832c6d8510e2374ad0f218a36cb71862446092e17a1a63acad1b65f85b85b9b63642dc6c98634c2f4bf26c3ac6e8c31a62dc6d8d927c16e5e8930f63146e8cf09519e3145f8bd3ac33cd30eb25c6d833ccb364a70b719e19e5688119627c3ac6098a19e19e5688f1364b8628971a62446c88113227ca70cb12626cbf1ba5d833ceb1b21aa3146192e29c438538dd2ec5f8db2e417a304ad1d6196324608770cf25cbb1b20d933c5b972182364758cf3141d65e8931b2244a70c11b24f85b8cd15a26c648b937483025cc3176334c51723745e8374b729c17a5b8ad2fc6d85b8bf3543145e9825a85e8c11761824485b91e27c5a84f8dd16e568db0b715a6186e93612e2d46c88b0ea304d50d515a374698db27414e6c8c12e415a6c8bb33c1d65e8932fcb3))
set_option maxHeartbeats 8000000 in
private theorem closed_15_69 : ClosedState 15 238 (0x10000000000000000000000008000, 0x400000000000000000000000005e8900019700040000000000000000) :=
(br 85
(k 6 15 0x17a32c6c86494e14e5a8758b530c2dc5a8f20a73ac6c8cb21c2f4bf1b619e3645a86194e15a2dc6d90e3545f99a0cb1aa21c5a94e25c568db1663246e86585333c9d0d91ba3244a8b518636c9f0b914e374bb)
closed_15_68)
set_option maxHeartbeats 8000000 in
private theorem closed_15_70 : ClosedState 15 238 (0x10000000000000000000000008000, 0x400000000000000000000000005e8900018700040000000000000000) :=
(br 84
(k 0 0 0x0)
closed_15_69)
set_option maxHeartbeats 8000000 in
private theorem closed_15_71 : ClosedState 15 238 (0x10000000000000000000000008000, 0x400000000000000000000000005e8900018700000000000000000000) :=
(br 66
(k 6 18 0x538c53343387716a18a5b8c910224456824c6087f0ea3144099a2e44b97e1b216a364a734c6e8628971821aa314538972fc4389d1a61b23344a88f17e194408872b4cf1520b72b4368c91ba2645f8b91526d8cb)
closed_15_70)
set_option maxHeartbeats 8000000 in
private theorem closed_15_72 : ClosedState 15 238 (0x10000000000000000000000008000, 0x400000000000000000000000005e8100018700000000000000000000) :=
(br 107
(k 5 15 0x194448c30ee27c19e3246e85b12a658852b44e8538b726c34cbf0609b22145396a354558db)
closed_15_71)
set_option maxHeartbeats 8000000 in
private theorem closed_15_73 : ClosedState 15 238 (0x10000000000000000000000008000, 0x400000000000000000000000005e8100018300000000000000000000) :=
(br 82
(k 7 15 0xad32c5c87599e1222746796617a3343b8b318a25c7596e0cb33c6687717a19e4b8408bd2dc6e97619a2dc3a8b91aa16e628d93045485c8b31aa5a82dc628dd19e24ccd12e2a4db08f14e214488930fe25c4d8db13a2d4d70659a60cb33c629823546b8db1523649f)
closed_15_72)
set_option maxHeartbeats 8000000 in
private theorem closed_15_74 : ClosedState 15 238 (0x10000000000000000000000008000, 0x400000000000000000000000005e0100018300000000000000000000) :=
(br 111
(k 7 18 0x4a8b31b60d2354598db11227c4c95626c6b8c90b31a62f46b8eb2b45485e8d31921066786489b1664985e92e27c6b8a92dc1522547594e2b4598db2d40cb2f46d89119226c669121ac324a716a2642ac4a8b31b6498d71525f8354950f62f44e8a71921942acad06521c33cb71662fc5a8a92e427c5b8cf0d72944c8ab17217a5a8599d62a4bb)
closed_15_73)
set_option maxHeartbeats 8000000 in
private theorem closed_15_75 : ClosedState 15 238 (0x10000000000000000000000008000, 0x400000000000000000000000005e0100018100000000000000000000) :=
(br 81
(k 6 16 0x1726f8cd1ba3047586b8d92ec5b8bf1a61761ec6c8d729c548698c11d62ec6c88117e6182f86d1d61d630c3c8f6294608ad0d91824b8648c327c5f98a176314698c91823743749d11e29c548b717e598d5)
closed_15_74)
set_option maxHeartbeats 8000000 in
private theorem closed_15_76 : ClosedState 15 238 (0x10000000000000000000000008000, 0x400000000000000000000000005e0100018000000000000000000000) :=
(br 80
(k 7 19 0x668d929c6d8678d510236cbf0a31b2324659563743acb70b71926f837ccb1861fc458911b233c3a8d31922fcb30db0d91a6598cd29434c4a8cd1362ac6e8db16e1d65f837c2b16636c3e8b729c34cc32f4548354a713237c2fcb30fe3745489d1b65a833ceb1b23246d8bf19a12e354a317a32cc50df0c32d4558bf1ba36cd7)
closed_15_75)
set_option maxHeartbeats 8000000 in
private theorem closed_15_77 : ClosedState 15 238 (0x10000000000000000000000008000, 0x400000000000000000000000005e0000018000000000000000000000) :=
(br 104
(k 6 19 0x598bb2742cc9119e1a624c8f1ae2945f8658bf27c37c4289d122508274498bb1126f9562a4618214df26c1726f9321ba668c50cd17e354a3)
closed_15_76)
set_option maxHeartbeats 8000000 in
private theorem closed_15_78 : ClosedState 15 238 (0x10000000000000000000000008000, 0x400000000000000000000000005e0000008000000000000000000000) :=
(br 88
(k 7 20 0x568bd1ae0d71864289317a608c51ba1e4374678a115a23c2f453936344cd15611e1e44187b15630c628dd1b65a833ccd1a64e8608c516a334618cf142374eb0d710a22c3f8678d51d64786b8760d33548317a3344985d14e6c86a8b717e36c6b9721b634c4e8ad11e35c4f8d90d72ac6a9461ae33c5c85714627c5f8bd1ba2d45b8eb2ec0cd2acd51b62144a89f1a213627c5190e10e2ac4d8eb13e538b709d1463ac6c9720d51e4b51766f8a9)
closed_15_77)
set_option maxHeartbeats 8000000 in
private theorem closed_15_79 : ClosedState 15 238 (0x8000000000000000000000008000, 0x400000000000000000000000005f0a42c84000000000000000000000) :=
(br 93
(k 5 15 0x172648db14a344348951622ac324688c531c17232c6299236c5289519e2ac8b1aa374548af)
(k 8 21 0x3246e85f0ee3543d8831d61e46d84b9461d6638648932841b6628c71b226c679661aa36c6c8c911e1b62547594a2843e86c966538324a70cf21c4985389f136214659b62642844c9a23642246a8a51ba32c4a86a9422cc6c98a578a90eb1661a26c831c9d1322cc9b0c712228c478eb166508db1aa2bc5495612e136354409ba2140c64388d0d236c42867192688eb196116214488db0d51ba518971d62aca70dd1aa344d90d91564a8b318e1962bc428a112a25c6386a9463446d98a2a4b104f99237432ca714a1d46a8b309f284314b11b61ba3244489316636c9b09f0d118e588eb1262cc6d956264314418991b64a8a92d43444f82cc6893e418319920c53243c8b118e6585386510a23c628c921c344910678a71a2579d60ca29c438970d22046a9460c5106658d511e28c950cb192204314a30b61744a8eb29417c438951aa5a8528a31aa4c820caf0ce244658a70cb364759562a4b9))
set_option maxHeartbeats 8000000 in
private theorem closed_15_80 : ClosedState 15 238 (0x8000000000000000000000008000, 0x400000000000000000000000005f0a42c04000000000000000000000) :=
(br 91
(k 7 19 0x648d91b61924d8ab085156314d10dd1925c83449b1b25786906490224c3a86d1a21a43446e93636c6c8ee06e8852245c8cf1b26489b156166488db0d22548306c97236c758af1425286c8851422ac6d8a512a3aca704d8c9344628951622946d96a1a2314758a51562544d8cf1ba5d8a9)
closed_15_79)
set_option maxHeartbeats 8000000 in
private theorem closed_15_81 : ClosedState 15 238 (0x8000000000000000000000008000, 0x400000000000000000000000005f0a42804000000000000000000000) :=
(br 94
(k 8 26 0x32c538b314619c6a8c519e14e3544e8cb16633ceb0eb0cb25c870c919619c3a8de0d511a5c8c918a14c4b88520c314731320a21c4688d90d12c44c95e1a244833c519722bc538751aa3649506498a33c298951962246c94a12a2ccb50d10d229c314a51622d46a8b32841ac348d11162bcbb0c910e2d4468a3106196284c51662ec4c8d124c324314528b32843888908b2ec32c9516212a3acb91a2354679221221cc3a8830d231c4a8a11d6354538b30d12e4578d92ac192628cf176344508ab16a5b8a9)
closed_15_80)
set_option maxHeartbeats 8000000 in
private theorem closed_15_82 : ClosedState 15 238 (0x8000000000000000000000008000, 0x400000000000000000000000005f0a40804000000000000000000000) :=
(br 97
(k 8 21 0x359164f8649261d6364870b325c4a8a11b6172254678db1424884e86290a18a4a8b50c91663ac348451b23744a8628ee4b87589718e439621b216636cb119e4d8314cb09d11a374b10658c5274468dd32425c6389d0fa5086e936354a30b1196354678951221aa518832ac36c4a8dd1262cc6a8d919e20caf0b91ba5d820c4890a284678930ab1724a8a3176176234759b61ba579322a40be284c91660c9314911061724f86e8d226c6d8eb12a5b8588831322840b91e45098a2144a89719e488a91aa2ecbd)
closed_15_81)
set_option maxHeartbeats 8000000 in
private theorem closed_15_83 : ClosedState 15 238 (0x8000000000000000000000008000, 0x400000000000000000000000005f0a00804000000000000000000000) :=
(br 102
(k 7 21 0x910862341e4892cc294294cb0e22042949119e264649261323646890621c36c648cf1a24d8314618d52cc5a89919247831cb30cb27c4888708716a4d9621963546897a06c9ba5087d0ea2544389917a3444d8cf1aa324a71460d92c4498a312a30c348a517a1a2538c92dc1964f87312a21c3146a91e3244c8a32e45482f46c9a2254618b31aa17a364658952e4388588c31a2364a10d526430ccf0a112a6d8b71462a4ab)
closed_15_82)
set_option maxHeartbeats 8000000 in
private theorem closed_15_84 : ClosedState 15 238 (0x8000000000000000000000008000, 0x400000000000000000000000005f0a00004000000000000000000000) :=
(br 95
(k 8 20 0x1d62446489918e35466853875166244758d51b26d86d8c70ea2146582e8db1aa2c4870eb1223444c94e5582cc6d8b1164c30c917a2cc3249119a26436cab09d19a658c324c1a2458cd1aa20c478910d92bc18e5e8d528c4c85e98614e334ab2e41d4538a31263346a8991b6132758618ab19a354b92541aa688c30eb1864a8b91b65a8a906a8c3166488870f62bc5a8d91b62c46386d92a2a46698a1b63442444e8b12e42f46892e30c2f4b318a2a47596e0d536c758b716632c4c8a917252818a489162945a8d515e2a4bb)
closed_15_83)
set_option maxHeartbeats 8000000 in
private theorem closed_15_85 : ClosedState 15 238 (0x200000000000000000000000008000, 0x400000000000000000000000005f8083880380000000000000000000) :=
(br 105
(k 6 19 0xe2204488831ba0c72bc5e9aa17a4c8d10d123c6585e8c91ae4d8628911063444788717226ca50cb1a2448344ad196498254d51ae538688dd1ae5986a8b91962f43542f1661aa4385d2c4548db)
(k 8 22 0x4d9266b87f1ba3446d8374bd31c3246b96a0a53446b8bb18e16435cb90fe224418689363646e95e06315a2546e8c72f43144688b0d23744a8a7166578d906e8b31e4558830d21cc448d90c521c3f8d125c17a558dd26c36422c568791b22545d95e374a50d92d4d50559aa15e274bd1660db1a22acad1aa638d70bd1a2374cd03f8971762ac668d72b4b90bd14a2e46d96a4c82ec5a89b1ba6a8ad19224c3546e8db25c354528b11ba6285684c8c9354588d92bc1aa578bd0ad36c2b483126638f606d95a4986d893176204628a70fa192528b32bc36cd905695636c6c9a2478a904186f19a364488ad1361dcdd0419aa224538d919235c488b321c2f4c70599ba3345a8c717a1c4568c924c47835c5e8cd2c464972095354648b314e4b8588bb1922cc6c8a71021924395e18e374539322a4cb))
set_option maxHeartbeats 8000000 in
private theorem closed_15_86 : ClosedState 15 238 (0x200000000000000000000000008000, 0x400000000000000000000000005f8083800380000000000000000000) :=
(br 91
(k 7 23 0x1fc6b8570d72944d86b91e2ac294a70d7136354478b5204d906498a1c4449261b23346b88f14e6586486599a2945a8ad2544c83b8650f632c4d8ad1925c86c88f12a1fc3692e0a7364db0629022544c8b911224c458db1b25786a8c931c334dd05689531c6d9a62a41aa6b88918a324478cb1ba36cb3)
closed_15_85)
set_option maxHeartbeats 8000000 in
private theorem closed_15_87 : ClosedState 15 238 (0x200000000000000000000000008000, 0x400000000000000000000000005f8083000380000000000000000000) :=
(br 95
(k 6 26 0xaf0ee31c870d21d44889d19a26c5597a2246b8b105e9962b4b50588a7176374cb1563347b05e95a528c91b615a32c5a91e2cc1ae3244488109e26c3a8b514e6c8950ad36c368dd2dc5486d8b71ba698d1)
closed_15_86)
set_option maxHeartbeats 8000000 in
private theorem closed_15_88 : ClosedState 15 238 (0x200000000000000000000000008000, 0x400000000000000000000000005f8082000380000000000000000000) :=
(br 96
(k 7 19 0x1625e8b31921a64a8d70f61666d86d86997a26c598831922d4931a21623446d8d72b429c658b323c1b6578cb192264bf0d10d136c5f94a1262ac56883166344c51521263745f96e15e32c498a91a2374539720c924c658bd1b6344cd)
closed_15_87)
set_option maxHeartbeats 8000000 in
private theorem closed_15_89 : ClosedState 15 238 (0x200000000000000000000000008000, 0x400000000000000000000000005f8080000380000000000000000000) :=
(br 97
(k 7 21 0x364628891ba6a836c4c87b18e2243f87d1ba57893162334ad0dd1aa21c4b8af132224488ad32c354628ad1b65a85d8dd19a2646d8cb0db2cc36c6694e25c32c931225b8a90d91965c8578a716e3546698215a21c4c8b115236cd30911663342b49d14e264528d11522acbf)
closed_15_88)
set_option maxHeartbeats 8000000 in
private theorem closed_15_90 : ClosedState 15 238 (0x200000000000000000000000008000, 0x400000000000000000000000005f8000000380000000000000000000) :=
(br 103
(k 7 19 0x23c5396226c1044d8bb1ec1a43f89b2fc2fc5e89917226c9732c2f4498cd1626085f8cd30c1ae6094a22432c24cc10db1762747b1121125889708b30c6890e0e226c608991122e46d8498d71822e49512e294b70609262f4c51520a71862044d8bd1a2608b7196578c70b110e314d3)
closed_15_89)
set_option maxHeartbeats 8000000 in
private theorem closed_15_91 : ClosedState 15 238 (0x200000000000000000000000008000, 0x400000000000000000000000005f8000000180000000000000000000) :=
(br 81
(k 8 26 0x6786b102304418cd3443a8ab12a1826b8608d123c2f4970cd1ae568568951ae25c5297205315a1dcd719a29c344528890c6104cf0d125c33c538cd23cc5069865112628bb1a2648678d70cf22c4d8d115a0f4d90ad0c525c204d719215a3346b9721166c96217a26c4488715a2346485e92e65814a5e8cb33c448d91ae3245686c8d12acbf0c5132304588cd1b608d2bcad17e32c5c98613632c5f8d918629c228b10c31b63c8588cb1b24385f8d929436c6c8ad25c15a5e8bf2acdd06698a3646d81b65e95e528bf0db14a6e8d71965986d8cf0f62244d8c31762fc648d90d7192628b31ba5b8d5)
closed_15_90)
set_option maxHeartbeats 8000000 in
private theorem closed_15_92 : ClosedState 15 238 (0x200000000000000000000000008000, 0x400000000000000000000000005f8000000080000000000000000000) :=
(br 80
(k 7 17 0xbd11e30c5f8b31ba18a6694617a3742f4770619b6528c51a26083a8911561c4408cd12a374d51520bf12e354bd18633c608a932c33c6d8dd09532c6a96205899e2f44c88932c6c86a966374354d11523146d96a0db1865f8c50ee354354b319634c6e8a92dc354354cb0d52c45f86e9762a4c70628c715e234ab17e1f4378d914a1aa5b8348bf11a224328d9274234b11b618a2dc529822d4d7)
closed_15_91)
set_option maxHeartbeats 8000000 in
private theorem closed_15 : ClosedState 15 238 (0x8000, 0x40000000000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
closed_15_4
(br 112
(k 8 24 0x8f1022746c8cb0ab2ec2ec3a8c519232c7f0659b23348b1221764c89717236c2fc5c8db1862acb507499a364af0478ca32c4881f4559922ccb71723143a85e8b918a2ac5b92e1762dc9916a6086c8b304999a244af13a1262cc4d8791b25d8b529426c6588f12a29c4b8d118a2e46c85b966518334658d92247485d8cb15e3b8648731563649b1a21d2344628c914e2ac658d91ec588c30bb2cc3445887915e26ca315a16e6d9061b225c418c510a2545f8a114e30c6d99e1762dc658b318a099112294c11b2578c916a29c2d44a9562c46d8d117e30c9f091162324568b53746b8a9)
(br 111
closed_15_7
(br 81
(k 8 26 0x2cc538991c6668d3039c9134c718e92f4156374bd0e311e20455873132739820dd2f4498bb1ae36cad0ab1ae334478e31761e46098a10a14e36ce71d2234628791762ac568e3106688314b31563445d8c115a35c3c8dd27c3044688313e1dc31cab11e3a43c8e31a61b64a8dd0ab1a22444d8db12a19a7497a1822f46e89f0ea36c668e92dc6b86688d0f222c6b98a578388631362046386399a23c558790cd35c3346d8d32745b8e30791ae4f8bb1ba588668c51762ac5b889136254398cf1ce38c568dd2fc5482cc6d99a374334af0cd27c6b8b10f225c13e6697e19a628ab1525c8334930ee39c6e8589a60dd2c46d8d12f42f4e919e1a25786e93e13a3445d8d71ce5586997e2e45498618231c3048d12a31436835c7d18a6986993a1725e8698d72cc6d86997e18e2546895e30ccb0608ad17a2c4dd0c72ac348588ab12a5c86e93e1ba4b8a91ce6c8d5)
(br 108
closed_15_9
closed_15_18)))))
(br 116
(br 112
(k 7 22 0x28c3a8bb1a238ccd0589ce3142586516618a498ab1922d46189b17a374669820c124c5187513a2144a8a71a239c811b615a334628bb031493304910cd2044f89909926c38ca30b518a39cb114e36caf0ad0ee22c6886d0f62c46a85b8cd2546d9a613e29c4e88b16228c6d86d95e2cc648e31ce508a9)
(br 115
closed_15_21
(br 113
(k 8 25 0x18e2fc678d70e52f42844d8971ae4e87295a06f186728c716e578578971221dc3a8db18e2e4598ad17e6085e893166284398b709b2bc6d96a1ca5884789112e2745c8ad1b63246b8d51964584587f17e3044e98a1961c44a89d0d52842b44a95e33c5e8d720c13a2ccb90e62446a8c317a11624c488b112e36caf13e32c678d721431c7289b12e27c2f44587115a17a4189b13e5789917232c31cb71ae2c47d04d8c31222dc6588d1622cce52ac5485788713e2ac618324e516a508991b633c394558db19e468608cf26c5b86092a32c6b8a917e53829c4b8bf1962441d87513e2cc6a9ca22c4e8d718a2dc6d8a9294394638c517e17a5787294a2cc548d71aa518d1)
(br 82
closed_15_25
(br 83
closed_15_27
(br 84
(k 0 0 0x0)
(br 75
(k 8 21 0x728be1244789f1165c8729762dc6e8698b11ca36c6a89b2fc34c6a88b1ba2c45b8d92bc2bc4d88f13a1ba5d8a317e2dcbd0d91d634c408d506e92a5d89917e27c598b7122394c309d0e21d44f8d507135c364af1322b45c8288611163acb30d92ec6d96a0be1d4458910932d44c8b709f1325c8bb11e1b2598a317e6385a8b71362bc5d87b1ba394214c31b66482f46493630c2b88b1661dc3d86c95e1b26389f0bd2fc6d8d332c34c7285e9623246e86b87910a2b44c8d32bc6184998e678428931ba22c728428c91ba5a8691361f436c6b95e0d72c4408c933c35cb90cf1ba35cbd17e608d1)
(br 74
(k 8 24 0x1ae334728af06988713a014188531ca588ad0d32e4668db1326382bcd50d636c6389314623c2bc8313a2645c98a13664834c6b98e1b46c8b9136274648dd1ca3ac6d96a1b60f235cab1061bc268c913a2e46688f2f4192638af1461bc6e8eb19a2f4728db18a608588a117a3546488f11a28c334638db2bc2c45e8c93046b8328b13accf0268e52bc6c87d0d519a4d8dd18e15e1f48f09b1dc1323e89b2f46485e8dd2d4bb0c519a1d6334c906996236c7596a0fa23cbb19e2f4728274cd1ca2ac2d8b51ae36c9b2dc162338791b22643b89d1ba394142588e519a3646295e2ec314668711321bcab0a60991dc588b511e35c7296e0de35c6e99215e35c5b8bb0a22e49b0eb1ca2eccf0eb1ba35cbd32c3645587917621c4d8e50dd324364cb0d915a3245a8bd23c364509aa176394cf0c92dcc3)
(br 87
(k 8 25 0xe50e51d624c6d87298e6487588718e1c4508dd11636c6784693e65830cb10e532475865871126558509021923d8728cf18e348c120c394678c533430c678cd1a62ac729aa0c92442e86d11a1aa618a10fa334698cb1b64783acc51b631c678628a1334728629aa598608e518632c394a109334c11e588c92dc2c46093e36cb507f07f2c436c9f12633c33c499666b8588e516a22c6d8dd0b51ae5b8759921926a83b99a10235c6a8c12cc9b0dd192102498d30698c70ee629d61824f83d8c133c6b86b93636cad0488dd1aa628c31423046d8b11365f86a8dd1b62b46684d1262fc6b86d9660cd26c5b8c31d62345687d1966793212636c5f88313623c26cd519e1ba2fc9919a2d419a3e8992dc6b97a1423ac3c89100d2b46e8668c9156374bd1825d8d9)
closed_15_36)))))))))
(br 115
(br 113
(k 8 23 0x5a83593621c598c517636c4f87b1962847098e192244458c7196314388850ea0c517a4796216a324388b91c2568649426084787f0ea21c6b8bb1662844f8cf11a6987089516230c4d8db1ae27c6795e0b73046388713a27c628b309b2d431cad1ae2bc658e10910b62bcb11f4558dd1520c31762dc4388b10a608b91622cc558cf1ae36c4e8dd1c22a4a70d311a2f4638ad09b1fc34c469220c531c538c31a6458790b92144e8b50538d31866094227c578dd1c22a46d8d7294142324c117e2dc538699162b45d88913a27c558b31b62bc708a91ae374a3)
(br 112
(k 8 32 0x16e2446b8ad25c588731722fc25c3c86f172598728bf1ae4d86f8d51722fc608b719e3d86286f1221b4598cf1be498264c10f225c6791e17632c628cf1662744d9121be1be4b8d719e438608791be25cab08912a2746a8df16226c9f1a20f22e4498730f62cc5e8df1a25a8658ad0df2dc2c45d9660bb224598be0cb37c9d06298237c9316a3448b03c89337c728c31763143549717235ca706795a1c43c89116a35c6285898218a35c9f1a2578354df1a227c7285a8c12ac394c31ae4084a85917230c08c3d8c513e29c4789b3944e8d119607d304bb19e3547f1521ca37c6a8c118a1ec1ec488971be33c810ad274688a91620c1394548cf2ac19e6f86d09225c549161be5a8cb1ae428728a932417a6f8e513e35c5b8448991725d8af0df24c24cb51525282fc689ca2cc5689d0a513a4f88b15630c6b8d51821722ccbb152518254b11526e82dce51be2a46e8d718633ca1)
(br 82
(k 8 30 0x448cf1466386d1266495a2645f85f8d11dc17e33cad0d119e31ca32f45a8394d119234c31c7295a1a2498698bd1ca4a9821825d82343e8cf12433c8b32c2d4658e537c32cdd0cf112344649aa1d63244d8931a232cb90569363444c88d17e37c6a8bb0bb2e4db0d510e3445f8db1ba3943945f99233c5c86097a5386d8d117e3745c8688890fa3745f94618e5686d95e354b70c716e2fc33c638dd2ec3c8398d33ac1be3447517e1dc6388b30434c688e53242fc5d9b6508538dd0cb2fc2d45d8dd1961f46d96e16e2d4b905391e1dc1a8590d632c648a11be0c924c6d1ca1265d9822bc324d527c1a25c8a716e374344bd0911ba344cb1a6172344eb0c71b634cbb1aa4e833ce510a31c3e88f0c7146648eb0e514e2ecc11421ca36c3c97a3743745c93a618608b51b627c498a31a2374d70c10d1186578db1be116304c713e2f46a8c90c31b63ac64972628a9)
(br 83
(k 8 26 0xd13042c4689961e4518698db354344dd0eb14632c5899a1a2334304d31ae1e4758db2ac19a478ab1d61f46b8a31b65b8c30af1ba59834c950f228c618b31b6374bb0dd11a2046d8d519a30c589420cb2cc3346e9561f4518af16e2ec618eb1b61a236ca13943446d8b71623546097a1aa19a608e50f2628488d11963143d8d51820c1394698fa1622cc4484d1861f48f0e5284668668b11864a86097a17a3445996e64824cc109333435c5b8cb34c728699762cc334699921926293e1761ca598344e519a518c518634c9d0658e52c44e8a312a2ec698af1aa19a6482f8c92f43345e8b130c9b0b30d621c6286898215e5d8dd19a1824f8bd079274b90d51a63342cc43972162578bd37c548688790df2e44e8a31920df1d63c97a176394a118a1d6618a92fc344658d516637c27c668c91265c86598619269869942112344589562fccf)
(br 84
(k 0 0 0x0)
(br 111
closed_15_38
(br 74
(k 7 19 0x2d4354bb0f21562dc5886789f16e2ac6e9322fccb0bf13e3346a85a9622ec5e82c4cb1aa3e85a8b715e4c9d60cd1ba5d8d51d62f4639821623042647715615a5e8608cd23c23c589422fcc30b718e07e1f44591e0b731c750ad33c5e8a11aa648114d51ae2d41361cc5a88b11e2ac4515a0acbd1d627c1125e89b31c31cc3192394d30d717e1d630c4e97a34c648d536c1a66d8eb13a32c32cb10c933c394c30cd1ca34c618eb2ec608698eb2f4b9)
(br 73
(k 8 28 0x1623445f1122ac368728eb1763f88d0de244cb15a3143ac5d99a09d0fe26c7588932cc706399634418e658db176598cd1d63d8334ad0c71361f43687f1d636c628b332c6b91e19a2ec6b9460d118a658af16a4f86599e16a234488ad1ca6982646899623c6b8ad1621a22b4b31465b82c4349a227c3a88111a2cc5686989f166678c52e43ac394cb0b111a3587714623c668c71a62ec3349b1ae6181622f9962045686689f1a2458c707d19a23cb718a1d66d86698664832c6498e3945b8991862ac628ad1ae5f82d4cb1a618e28c3e91e2e4668ad0b515a2445c8af3144f81f4cb2ec7582d4cb19a2bc5b8bb1ca5885b9920fa619821621744c8639021623e88d0ea1ca598599721ca5f8244691662b44c95635cdd)
closed_15_46))))))))
(br 114
(br 117
(k 0 0 0x0)
(br 112
closed_15_48
(br 104
(k 8 31 0x550f26e8ad19a1a46c8cb1021bc578b519e35c37c498d72c432c6b8cf21c6a8498d529c548589461ba31c548bb18216217c3f8731824186b0ee29c6586e8d91265a84d8cb21c196578c71522d47d1ae354669420ea1be588770ba29c668991aa4e8598d519e4885685996e264678df19631c6a91e16a3742ec518d716658891126354658cd23435c37cb1196244668991ba24c6a912162628598bb19e1721666e87d19a33c750cf176348334b719e408d718a28c9f0cb079264408348c119e204911461822043c94e1721bc9b0b918e33c5986f2741662f8cd0ee35c538bb234549861721422445389313a374df1aa092598578b332c284810b918e618a93240ee1d46c8b312241833cc1196468890831ae1bc3d8cb1b25686693e28c33c9d0cb29c6386c9421965a8678c732420c5a8c92e4324d5152374a5)
(br 83
(k 8 23 0x6a8cb13a2c4418d90bd1be1ac2a88316a3642f4d7122438cd0a51be38cdd0bd1ae37c224cb13238c9313606e8de5e8d514a6d8a90c91b2304548891ae36c9f03319a26c468649c62c4608dd07f13e26c6e97e35c284df1b65582fc658e31ae498db1ba1f44d8648e327c32c6b8db162324ab31c2946a87319235c5f87d10e2ac1be5093e26c6e97609932c60871936204334910cb27419636c5f3643046688d10214c3599218225c3e8c928c5f8608890fa38c6c9561b638cbb13e2a4c30cd17a3545d8268e3166364cb1b6182618a92dc374488991b236c618618d91ba1f4ab0b72c4374c10451864f8c719a2a4c5)
closed_15_59))))
(br 113
(br 111
(k 8 23 0x1962cceb1ae23cbd0cf1a219e344bd1b25786c8dd1a24186594e0488a135c6c8d11d628cbd19e1ae4e8cb2ac17a344af136364244ab14e2646b90e2a40c6234358d114633cbd1b2374ad03a9ba2f4488a71b225c13e4a8533ac598429a65886c86895628c3e8cf12e3742f46e93a1ec6985e94a2c44a86894e2a47596e0429a6344b110627c658a515a35434c27ca51322dc950d111a32c5e89914e27c418428b72ac871525c8588691d61ba4a8ad1362945c8d52d42bc6b8991122f4558b71422a4568b51ba5d83b8eb1b215a2bc658bb16211c5390e10e3d85896e17a2dc2dc910bd264358ab2e42447594a1725a8d32fc21c6b8b70ca3ac3e86b8912145a85891e13a4f827c5f97217c6b8b51763ac990dd24c25c3e88f10e1945b89f1aa1e44c92a1962546a94226c3ac4a8bd2bc678a930c284498d10b927c6783649917a284871460b92f4688d92b4364688b92dcc7)
closed_15_67)
(br 112
(br 87
(k 8 24 0x34c344418d737c65867877166182378d10b31fc21c5b91e09937cdb0c11a62cc9b146568eb0eb1a66e8678bb1b6344ab0658eb1a63446b8b72b49f0b7176214c3033cd3374618eb17e5085986092629c5c8b10ee27c2cc4392e1ae3687914221435c6189f2b45f82843b8ad1222cceb17e2143689f0b6518d13141666f89714e22c6e8c31a62dc3f89915a3146d96a1be1ec688770de2ac6d86e8db2b45c82e4df1ba36c870dd1b65b8c505f30c538618dd1a236cb52f418232c699023143d8930eb1a6598758c11be5e8db1a20d737c3f86112218a5d8dd1a64f86d8931825186b8db2d4a50db0b118a304a30c51b6498679321325a82b4db1122fc5891e18a2246794226c36cab18629c304bd3346c8a9)
closed_15_78)
(br 111
(br 105
(k 8 26 0x244bd192568af0e228c668d10d72046d8dd0c51ba4c86891e3542b44689f19a33c408711ae374b30bb19e36c6493604897a334d71ba2cc678d51b6558598c51ba2ac4a94215635c4f8951421dc6d8dd0cd2ccb70408bb2bc488a112619e2ec2e8cd12a5e8b7294192578a51663345b8ab1a2538488c910e33425cad0c528c17a629321a24789516e0cf17ca70cf176529721aa15a2cc2cc628e621c6192e094688cd1460c4308628b3244314618db15a4a86d91a1a22ac628b32843549b0c51a24f8668d10fa2544f94e588618bd0db12a21c568b7186488b91a21b63146189111a26c438b7176344b114e5f86e8cd102284688b11561922eca50d129ccb)
(br 86
(k 8 21 0x3ac5b926214264638a33443ac8d06b9a22246e8c308726c344448cd22c6d85909d33cc9028c9318635cc918e33c6d8b30d20db24c993141d633c2c99216a35c9b186264598dd2bc31c358950e22cc4889919a2acbf0cd1363745586d932254688cf13e2cc3245f9460bf3246e89f1a2469b205910e1f4c915631c3746899a244214c317e0b31864298a3acb108515e33c6c85f95617e30ca32e41ba3ac9315e5d8758d117233c398d90cf19225ca31761a22dc638971ae1d4ab1661a25885c8cf30cbd1520419d62fc4c98a1b633cc90c531c3ac6d9462344a89b0629b666836c4d9924f8b30b317a6c8dd0bb2e4a5)
(br 107
(k 8 22 0x2cc2744593e0c70d20cc4694a2f44c8d124c438344bd13e2949713618a344bf0cb17a2cc32468926364af0bf1123346a89b196264578951b23444391e049912648a110e2cc668dd1aa518388811922bc5a8991d62f4438d129c1062d4408a718e688dd14617a659561b22d45e8c519a2943aca31061b23248b0d926c6e8ab1a22fcb705297a2ac5b8771ba3547585918e2cc458af2ec2f43146a8c916e50824c6e9b24d8628d51ba26c991562ecc306896e1ac4c89b1aa2ac5e8951660c51aa459763742f4648c530c91)
closed_15_84)))
(br 117
(br 79
(k 8 21 0x6e8bf0dd1862e46b8a30952fc4b9961ae2346e95a34c2444a8b9196196364d72dc33c5f8cd186234559420cd0ac498ad0cf19a589822a424c658d30d62245d8db1361f43888d152648608ad1ba6886788d182364688c90d92b46195e17e21c4b8324cd2dc388a31a61462fc388a11a63442a9ba2bcb30930c12cc3d8bf18636c588dd1421ae3246d96e2a4b50ad1961ec284bf0cb2dc5d8cf1562a4c705b9962bc30ca109514230cd907f0fa2344d8710ae3245d9661165883596a29c14e159822a4d5)
closed_15_92)
(k 0 0 0x0)))))))))
end Case15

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro p hlo hhi r hrp h3 h16 hx
  have hp : p = 14 ∨ p = 15 ∨ p = 16 := by omega
  rcases hp with rfl | rfl | rfl
  · exact solve_one 13 (by decide) (by simpa [Nat.shiftLeft_eq] using Case13.closed_13) r hrp h3 h16 hx
  · exact solve_one 14 (by decide) (by simpa [Nat.shiftLeft_eq] using Case14.closed_14) r hrp h3 h16 hx
  · exact solve_one 15 (by decide) (by simpa [Nat.shiftLeft_eq] using Case15.closed_15) r hrp h3 h16 hx

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2.result
