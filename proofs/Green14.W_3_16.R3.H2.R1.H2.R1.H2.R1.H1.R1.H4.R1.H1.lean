import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Proof of Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1
-- Credit: @GusEllerm

/-
Branching certificate for Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1 (single unequal reflection pair at p ∈ [11, 13]).
Lane-parallel bitmask unit-propagation engine with mirror folding adapted from merged
Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1

def F0 (P0 : Nat) : Nat :=
  match P0 with
  | 10 => 0x3ff7fffffffffffffffffffffffffffffffffffffffffffffffffffffbff
  | 11 => 0x3ffbfffffffffffffffffffffffffffffffffffffffffffffffffffff7ff
  | 12 => 0x3ffdffffffffffffffffffffffffffffffffffffffffffffffffffffefff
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
  · have hall : ∀ y : Fin 238, (0x3ff7fffffffffffffffffffffffffffffffffffffffffffffffffffffbff : Nat).testBit y.val = true → y.val ≠ 10 ∧ y.val ≠ 227 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · have hall : ∀ y : Fin 238, (0x3ffbfffffffffffffffffffffffffffffffffffffffffffffffffffff7ff : Nat).testBit y.val = true → y.val ≠ 11 ∧ y.val ≠ 226 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · have hall : ∀ y : Fin 238, (0x3ffdffffffffffffffffffffffffffffffffffffffffffffffffffffefff : Nat).testBit y.val = true → y.val ≠ 12 ∧ y.val ≠ 225 := by decide +kernel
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




namespace Case10
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 10 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 10 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 10 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 10 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 10 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_10_0 : ClosedState 10 238 (0x440000000000000000000000000400, 0x800000000000000000000000000000044400000000000000000000000) :=
(br 68
(k 6 15 0x14a284548b51722446b87095a126618609463442ac6b8971822d45f8d1186658468a916a2cc5f8c31c23246c95e17230c5f8e131c31cb1)
(k 8 21 0x35c6c8bf1c233c5b8a70e12b4384688d906892e2fc7096e1ae5694237c32c508d916e33c6a9321a22dc478d51ae384a90d51a235c344bb0d92546f8ab2c4184428af1362ac5288f1be25c5d8d7196264b30cb1b226c498a918638430cad15e5a8688c31963844c98e0ad18e498af1be1ae4f89b0ea35418e499621aa5586b8b5264528a107536431c4d9665c85c8b31322c4568831a219e3645b8b9284538b50a12a46f98216a29c4e89909913a5c84c8b927c2749712a3442fc5d8e1284589920c11366785f94216a568d116e14a33cc30c329c2d45f8c332c384c70871c25785b87919e24c619564686a8831162b4528d11ae2e45a85b93e1be35cab0b71b2578558a5172618618d11721ccc70c314226c638638d52ac6c8971be2d44c8c132c3246a89b1423445c8d72a491))
set_option maxHeartbeats 8000000 in
private theorem closed_10_1 : ClosedState 10 238 (0x440000000000000000000000000400, 0x800000000000000000000000000000004400000000000000000000000) :=
(br 102
(k 5 11 0x5f8b319235c1944495e1dc4986a8c925424cb90c327c2fca1)
closed_10_0)
set_option maxHeartbeats 8000000 in
private theorem closed_10_2 : ClosedState 10 238 (0x440000000000000000000000000400, 0x800000000000000000000000000000004000000000000000000000000) :=
(br 94
(k 5 15 0x196618d91ae1ec4b84492632430c9f172126384a1146142384598b92b4588c7)
closed_10_1)
set_option maxHeartbeats 8000000 in
private theorem closed_10_3 : ClosedState 10 238 (0x440000000000000000000000000400, 0x800000000000000000000000000000000000000000000000000000000) :=
(br 98
(k 4 12 0x2bc2bc8919237c4587b17e3345c86597a172558cf)
closed_10_2)
set_option maxHeartbeats 8000000 in
private theorem closed_10_4 : ClosedState 10 238 (0x400000010000000000000000000400, 0x8000000000000000000000000000c0810001000000000000000000000) :=
(br 102
(k 5 13 0x2942f860936076314249122d45d8438f617a24c6392e2846a86193a1b65c8e3)
(k 8 27 0x6c89313216c418e916e34414a5f8c31a229c4c98e19414a234418cb1326c8c318e3c8911c61b21dc328e91c636c6a8d118e30cab0bf19630c4886c956264448e32141566c8c310e24c4c8891b63f86a8a511a30c2ac4c8db1d26f8d9274708c51ba1ba38c6f86f986518498e91563146384891a0bf294559420570fe6589314229c4a8c521c31cc30c528c24c4f8a314e264468e318a4489b1b669830c6e95624c5f86b14a1ba508e10ab3141ba509363a42946e93e1aa5386e8e328c6d96a0558a31e4339be3646986998e1a62e43393a1be538db1c23a4bd0ab112284538d31361a41c66f97231c4385c8c728c3644d8b50b23746d9d21aa31cb70d91ba3a4bd1a24b82d4c517a2ac4387d1d205f2443e91210e5389b16e2b4708dd1be6082f8e318e1c66f8cb07e156488e10e1264384b709716a2949f0e128c25c5b982374bb))
set_option maxHeartbeats 8000000 in
private theorem closed_10_5 : ClosedState 10 238 (0x400000010000000000000000000400, 0x8000000000000000000000000000c0810000000000000000000000000) :=
(br 84
(k 5 15 0x18e3444e8e11ba17e30c6d89d1ec3449719a1ba448c51c63043347197a1ba4d8d5)
closed_10_4)
set_option maxHeartbeats 8000000 in
private theorem closed_10_6 : ClosedState 10 238 (0x400000010000000000000000000400, 0x800000000000000000000000000040810000000000000000000000000) :=
(br 115
(k 5 17 0x31c668e3055906264718c53046a89113618e5e832cc719a354608e327438cb50d11c64b8619523745c8db)
closed_10_5)
set_option maxHeartbeats 8000000 in
private theorem closed_10_7 : ClosedState 10 238 (0x400000010000000000000000000400, 0x800000000000000000000000000040800000000000000000000000000) :=
(br 100
(k 6 13 0xe704f9a630c851263641be458d31c65086c95616e3046e8df2ec2ec618df1b21ec6e86b0c12ac6993a2d4688e9)
closed_10_6)
set_option maxHeartbeats 8000000 in
private theorem closed_10_8 : ClosedState 10 238 (0x400000010000000000000000000400, 0x800000000000000000000000000040000000000000000000000000000) :=
(br 107
(k 6 16 0x4898e09934cab0d32741a67492e26c5c8a7142384738cd0930f61b4618e11121724b87f13e2d4a30cb1323444b8ab2ec5b8dd)
closed_10_7)
set_option maxHeartbeats 8000000 in
private theorem closed_10_9 : ClosedState 10 238 (0x400000000000400000000000000400, 0x800000000000000000000000000058120010004000000000000000000) :=
(br 98
(k 6 16 0x284498bf0d3214648498f20358ca698571663245b8dd244738608608a117e29c6d8922645b8e333424c67946122334b51721d2334608e72bc36cd5)
(k 8 22 0xe31322cc5d8a512219e2645988712e6085f8911c65485f8b31c624c5d89132438c679aa2bc6685d897166294668e31aa224608fa0b319e6088513a1ac538294ad1825d833cc92a424c538bb33434c7197e5083046688726c5989314e2ec568a117e5b85b8e31362bc538ad17e6d8698a31c62b46d8bf19e1c4638bb0ad1b65a9ce16638c648a90ad2846a8b705f18e2dc258c908a2b45498239cdd0b70e634c6a86a95e15e334548a3166294c11ba364334488ad17e638698d929c2445289d1823646d96a15e1dc508ad13a24c5a8a719e649d21b22443d8c91ce2cc6d824cb313e29c5f8d91ce6685f8db2a47186c8931ba264718bf31c1c6608d50c61f44c8d92bcb90698b31ba608d518e2bc5f8d916a1aa5c86c8d3182749561aa26c748b512239c6d87114218e5d8b9156374c3))
set_option maxHeartbeats 8000000 in
private theorem closed_10_10 : ClosedState 10 238 (0x400000000000400000000000000400, 0x800000000000000000000000000058020010004000000000000000000) :=
(br 104
(k 5 12 0xc114215c6e8d90c11ba5d8c50bb0d630cab1c63246a8e7)
closed_10_9)
set_option maxHeartbeats 8000000 in
private theorem closed_10_11 : ClosedState 10 238 (0x400000000000400000000000000400, 0x800000000000000000000000000048020010004000000000000000000) :=
(br 112
(k 5 18 0x6c89d12e27c6897626c5f8a31263a46d83a44d9822944e95e2cc6186c9721d2558dd)
closed_10_10)
set_option maxHeartbeats 8000000 in
private theorem closed_10_12 : ClosedState 10 238 (0x400000000000400000000000000400, 0x800000000000000000000000000048000010004000000000000000000) :=
(br 101
(k 6 19 0x2b418e294568f219cd90e31a26086c8e11822bc4493a1a2354639462cc7383e8d11ce5d8a116e3142bc628d13a43a44d96a1226d8c3)
closed_10_11)
set_option maxHeartbeats 8000000 in
private theorem closed_10_13 : ClosedState 10 238 (0x400000000000080000000000000400, 0x800000000000000000000000000048000010014400000000000000000) :=
(br 105
(k 6 17 0x608cd0c21f46c8b313633c738ab0cd18a548db0348a51b633c599823a45f8c315632c3649b2846e8738a71ba27c558c31521bc51922182648d7)
(k 8 25 0xbd13610c679722cc618830b31062945b8cb2442b4e90e92ac32c7497e38433c33ccb14a0cf384ad097152388d111e3a433c930c71e45b85994219631cab0ad16e1c432cab0ce5f8528911562f49f0b714220c74891166538e736419c30c9d0d118e3c8599221a23e8a11ae2e44f8e733430c4789f0f66d86e8e11ce14e2fc598e9172668d92bc2e4578ab0b936c748739b229c678748d91ce5087485514e28c4f93617a2b44d8e93742ac578971ba3a45689b2cc374558b31365b8418a114e26c5b89713a39ccd3041662fc5289f1a239ccd17a32c5698a0b32842b4418cd1662a4398e913e33c4e9b239c3346c95e2446d85289b13e33c578e7304628ab1a2374d50cf1163a45689113a17e33c2389d12e1aa4988b0c129c1b46e8e62ac709b230c5c8c51ae39cc9))
set_option maxHeartbeats 8000000 in
private theorem closed_10_14 : ClosedState 10 238 (0x400000000000000000000000000400, 0x8000000000000000000000000000c80000113d5482000000000000000) :=
(br 109
(k 5 15 0x5e89314e25c3f89b05d8b32945e86f14e2b4628e32147085e8ab17226c6187f14e578bf0bd136698cb)
(k 8 18 0x324d303494a354618d11c6324cd0e31c26385b84d8bb0ca38c598ab3246a82dc679923548914a0b32dc528751c63546899a60816e24c598c32246899a34c718711820ae334698630ea24c558711c238c689925e8748c1093334b90638930d22946e9d2186324558e33541d24d8ab1c21c4b9067992294c10e93142f4678c31562ec609965a8688bf19638c648b511238422cb907494a3241fcbd1126095a0cf19629c2bcab074956448558cf19638cbd15a1362246a96e344c10e11aa314618e31a21c66099a15a15a448748da2f4668c934c126668cf1965c8c71e41ba528d517e384648304c914a2ecb719e15a3845b8cf1ba478528c11c22fc6e8cf22c136568c9112354388e124c1d23248917e558398dd1c21c224cad1762fc324708bd26c3894e0fa2cc2948b1c23543a4639265c86388f1723845d99a1ba2e45f8ad344d9))
set_option maxHeartbeats 8000000 in
private theorem closed_10_15 : ClosedState 10 238 (0x400000000000000000000000000400, 0x8000000000000000000000000000480000113d5482000000000000000) :=
(br 115
(k 5 11 0x19638c649a631c32c578ab16e2ecc10659a66b8b91a2354304718d11762d4cd)
closed_10_14)
set_option maxHeartbeats 8000000 in
private theorem closed_10_16 : ClosedState 10 238 (0x400000000000000000000000000400, 0x8000000000000000000000000000480000103d5482000000000000000) :=
(br 84
(k 7 22 0x3a4649a623c6386e9761d22247096e0c71ba2d49b1162ec498b72b41d22dc852fc1d2698bf10a38c5b8c930c3745f8c91a61d46195e0932b45b8c12cc214498b515e2f4c50bf0c117a38c890fa324628c333431c648cd354304668e11926883445f8710e6384670bb1ba33c5f916334d90c7182354578e31862ccb90af14a354598c317e2ece70af17e2244d8bd1a639c618ad09b0f230c9318a6d8d7)
closed_10_15)
set_option maxHeartbeats 8000000 in
private theorem closed_10_17 : ClosedState 10 238 (0x400000000000000000000000000400, 0x8000000000000000000000000000480000103d4482000000000000000) :=
(br 72
(k 7 18 0x3446d9d21ae2cc7196e39c39c718831b62d4ad0c71b63a4698b33041d2578db1ce2cc719561821c4638e31a2166568c32f4166668bb1a630c7186b0891c6558558e32f46899215a2ac358d71d238cdd0e92e43046e9c20e9294428bd16e6283a48b16625c628bd1362bc5c8b715636c619960e92941646696e18e36cab18a6a8548d10d626c5e82b8d116e1a44d8f22b41e4cd1aa09b14e5b8d31aa374c91c239cd9)
closed_10_16)
set_option maxHeartbeats 8000000 in
private theorem closed_10_18 : ClosedState 10 238 (0x400000000000000000000000000400, 0x8000000000000000000000000000480000103d4480000000000000000) :=
(br 61
(k 7 18 0x7395a35c558831262f4618e31721965f8cf0ad3a41b635cc50e92b45f82d8e7166548499ba38c649a60b7374738d314e22431c5287718a374ad1a20af1a64b9b617a36c698a914a7486d972156679821d26a864836caf2a4698e91a22e4738599221d22cc538d31ce608e33342b4558568691366488312e1d23446e8ad24415a26cc92a431cb919a39cd9)
closed_10_17)
set_option maxHeartbeats 8000000 in
private theorem closed_10_19 : ClosedState 10 238 (0x400000000000000000000000000400, 0x8000000000000000000000000000480000101d4480000000000000000) :=
(br 81
(k 7 20 0x18e39c628cb05a9a631c9319a244608678931ae2ec7189b1ce2b4db1c216a2ec478db19a244658e130c578638cd15e304709720dd19e3e8db0f61a626c668db2a4428568c719638c39cdd244618618f22e4748618db19638cb50b52bc6297a182166668e90d630c498cf17635c334c50c52bc36c748a918a5e8bf2dc39c3d8db1c2314608b717a38cd10bd16a2e44b8691362445b8e71c26c8d5)
closed_10_18)
set_option maxHeartbeats 8000000 in
private theorem closed_10_20 : ClosedState 10 238 (0x400000000000000000000000000400, 0x8000000000000000000000000000480000100d4480000000000000000) :=
(br 80
(k 8 24 0x2144d99e2245a87319669834c9319e1cc4887b1ce6c82fc5d9b2196698c32cc34c6c8b316a7486a94e0cf1d22ecd92dc70826c3d8e92946c8cb0ea2cc4786796a29c738d50db2dcc10bb083304598cb0f638c618e70d62fc6a8e12ac33c19e568db34c358e92f410a354d90cf11e0cc6a8831ce6088b1860cf3044587710a30cd3039cc116e4b97a3a41a4678e31865d83542298222c3b8d32ac5f9921ce244718b515a2dc699ba12e1d26c86f17a5c82b4739b60cf304698f2174358dd1922a45f8b71aa2e47098a1b226c3f8cb14a2fc458a91ba38c618e71aa688d70d51d239c6986a8f21aa364708c31925f83d8b31363a4c11a21b62fcb918a35ccd)
closed_10_19)
set_option maxHeartbeats 8000000 in
private theorem closed_10_21 : ClosedState 10 238 (0x180000000000000000000000000400, 0x800000000000000000000000000400000000000000000000000000000) :=
(br 93
(k 6 21 0xcb27c518a5152196284668a51524589717211225c990e121c264910c718225c7d1263542dc698cf2543846a8e32ac2744997e19e618718e11965385f8e31c2578b3)
(k 8 31 0x678a909b1ae21c468991422944a88b11230c2a44594e27c658d134c1242d8c91a22b4548bf18a334c10d30ce1ac448a72ac2ac5386695a13c6b8bf2442e4608d71a64e8b716217a19a324c11562dc588d125c35c5e8cf1862fca30bd23c3041ec4b9022444d8d70c125435c9d0cf264324a306299a34c6b8c127c558b117e2dcaf0c31462fc548c538c3342bcc50588d62bc6286923465837902162234a908f30c2c4358a1152204608cd24427c608af2ac3044989f0da28c5097e10628c4f89316e33c6688f1f42dc5892e18a17e5487d1463342346295e4e8578a91863242448d2b46998e0912bc3389d2cc16e284c70c90c62a45188d22431c9313234c658d705798e588d10d32745282985f14a24cc10d11ae34c9f0e32e419623cc715e628468932b415e3244998e5996a1622945589f12e2745e8c9186254e1))
set_option maxHeartbeats 8000000 in
private theorem closed_10_22 : ClosedState 10 238 (0x100000010000000000000000000400, 0x800000000000000000000000000480000000000000000000000000000) :=
(br 86
(k 5 13 0x13c9314233c18a384c11a64286993a0a534c4d8c527c3846485f0ee30c8b1c616633ce517a1ca688d9)
(k 8 28 0xd31aa134708871363244b89d1ca1aa5c8dd0d31aa26c2bc6993a3242bc428951ba468b918e678679c618a31c6788d0d32746e8e510e5f85f84489518a1a4d31ba394a50731b63544e8e31723744d93e18a11617c4e8cf12a578a90c724c34cbf3ac0c921cc70d3172354a31d638c498dd1b618e4f87597e384a10cf0e51d63749918a2fc709661d634c298b9132154718b318e324d70d31ca38c4d8e11ae2fc2fc6e98a27c528398dd166294a11925b8608d512e35c4f8dd1d60c712a3947195e2844684218234c9d0b71ae528c91b65a81d4638d712a758c510634c528699561a63ac628d718e15c5496a2cc6d99612231c6b8b70911665f89b0af2d4708e308515e33c4d9461d635c698b517e509861d63944b8bf1c235c6197a1a61f4628d713e2d45e8bf19238cd10a316624c5e89714219634c9f1823945b8a918e234d9))
set_option maxHeartbeats 8000000 in
private theorem closed_10_23 : ClosedState 10 238 (0x100000008000000000000000000400, 0x800000000000000000000000000481a00010000000000000000000000) :=
(br 85
(k 6 17 0x23ce51ba18a648831aa18a3746a97e0bf314cd0d512a3ac6e8c92742dc5488117e5d83349d384334758c91ba224bd1c61c6354238911c24f8639b61ba3146398217622499)
(k 8 23 0x32c6e8cf0cb19e374a90d52444b86e92a19e30c4689110232c5493226ce50649363544a883166144658bb1c666838ccd38433c3344b97638413825ce519a4587b06a99a4e97a0e31aa2646e9ca3344e96a0cf19a4287192e19a2f42b8ad2544384a8790f621c3489129c6e86e9661ba1a47096a608728d519a628678c317632c6e87295a384334c10cd3145a93e0c3132458c11c6334658c50e31964f8cf1c263822cc919a3747089f1c61c65e84d87b12a204e51aa5184b8e11ba6d86e8cb18622c6d89d1761b6224659023042386292a18a2ecad19e17622c6087b15a374648c51aa5e86d8dd18632c9f0dd18a354a30dd1924b9d60e523431c6799a36c708136448cf3346d97a17a33cdd1861863845e8cd13e36cb50e31c25181dccd18e648eb0dd16a254758c917a6296e1b62ec658cd1c6274728d50e519a2746a8e314e3746d8eb2f4bf))
set_option maxHeartbeats 8000000 in
private theorem closed_10_24 : ClosedState 10 238 (0x100000008000000000000000000400, 0x800000000000000000000000000481800010000000000000000000000) :=
(br 105
(k 5 18 0x2544288318a1ec488ab11232c4f8990a726c29cb51b63845b8638db19e51897)
closed_10_23)
set_option maxHeartbeats 8000000 in
private theorem closed_10_25 : ClosedState 10 238 (0x100000008000000000000000000400, 0x800000000000000000000000000481000010000000000000000000000) :=
(br 107
(k 5 12 0x18e36c4a8e30db29c388d30b313a36c991562fc5b8bd)
closed_10_24)
set_option maxHeartbeats 8000000 in
private theorem closed_10_26 : ClosedState 10 238 (0x100000008000000000000000000400, 0x800000000000000000000000000480000010000000000000000000000) :=
(br 108
(k 0 0 0x0)
closed_10_25)
set_option maxHeartbeats 8000000 in
private theorem closed_10_27 : ClosedState 10 238 (0x140000000000000000000000000400, 0x800000000000000000000000000680008018001020000000000000000) :=
(br 73
(k 6 14 0x678a114e2f46a8304dd234688b50b525c7185e8cf324132308a11922f43789f1c66686e8c119a5f85c8c115a38c6a8bb1922a4ab)
(k 8 21 0xe32a438c648c32ac2ec598b518638ca515a1ba304568b529c18633c538b310e3245d9963b8648dd16e334bd0cf3542f45d9720b719e3742aca5172548b314e1b4608bb2fc14a30cbd1b2374598cf0ee5185d8b70bf29c5a8518a722c668d92842ec678e31aa21c528c31a229c314ad1561865a93e17e32c648d118a3745c8bb16a2b46c8b3087192374529564e838c5a8dd2dc678c115218a364bd08d19e618334b717a1ec6189f1825f8b308d16a1bc7194e17e6a9361ba32c678ad0b530c6a8bb14a3242eca70cd13e29c770bb16a5985b9724c8678dd11227c5189d12a16e5e8ab14a3542dc5505e96e33c6a9361363546e96a3045f86494e344970ab17e2a4628990871921bcc31b22f47182945f986284378cd1563749f0bb1a22cc718a129c3443788b1523545f99e17633c7195a32c85))
set_option maxHeartbeats 8000000 in
private theorem closed_10_28 : ClosedState 10 238 (0x140000000000000000000000000400, 0x800000000000000000000000000680008018001000000000000000000) :=
(br 65
(k 5 14 0xb919229c6084289b1823344097e33c4c8d10a72cc6c85f89b18a658538e32d417e428cb19e2d4c3)
closed_10_27)
set_option maxHeartbeats 8000000 in
private theorem closed_10_29 : ClosedState 10 238 (0x140000000000000000000000000400, 0x800000000000000000000000000680008018000000000000000000000) :=
(br 72
(k 6 17 0x658d919a22c548ab11a1562b46c94e1926885a8d917238cb70e327c6a86697e1b22345698616e30cc50a713e38c5f8c516a608dd)
closed_10_28)
set_option maxHeartbeats 8000000 in
private theorem closed_10_30 : ClosedState 10 238 (0x140000000000000000000000000400, 0x800000000000000000000000000680000018000000000000000000000) :=
(br 99
(k 5 9 0x438b90e23245983249129c314658bb14e4c82b48530c0cb234cd172284b7)
closed_10_29)
set_option maxHeartbeats 8000000 in
private theorem closed_10_31 : ClosedState 10 238 (0x140000000000000000000000000400, 0x800000000000000000000000000480000018000000000000000000000) :=
(br 117
(k 0 0 0x0)
closed_10_30)
set_option maxHeartbeats 8000000 in
private theorem closed_10_32 : ClosedState 10 238 (0x100000000000000000000000000400, 0x8000000000000000000000000004c50000183a0682000000000000000) :=
(br 78
(k 6 14 0xc71b63246a8971c21cc688d71a6428638bf1a21cc6288f1a63ac648cf0d318e36c67906658718d11aa2ac5f8b91d63146b97a196314b5)
(k 8 21 0x112334608c916a32c688e31b60cd2f45c8571a21d6154b51c617a38c689265b80d317cd51c62dc7d1a2172384bd29c0ae4b8931c6344698a7172354cf0ab12638c5d8b90851a624ca50529d624cbd14e14e3445e9aa5f85e8b717e34c5a86999e618498bf10a2ecc705f8e11c632ccd0de2d4698eb18e3540de698c717e2d4a717a62818e294691a22ac228d53340f23047088124c428c32fc718a70cd33cb3024cd31823244884996a0e46d8c529c2ac2d8a91865f8eb18e186314688e10de2d4b32b40671c2498890e6244658bb1c6668c70488ad1e4338a73ac3accf0c730c3acd123c19a384618c916a2f46d8ce14e30c6487317a334688e13042d45387318617e31cad19a33cd320c2dc5385a8c316e38c688fa12a478c917e16a3acad14a33c106429822f4d7))
set_option maxHeartbeats 8000000 in
private theorem closed_10_33 : ClosedState 10 238 (0x100000000000000000000000000400, 0x8000000000000000000000000004c40000183a0682000000000000000) :=
(br 108
(k 6 16 0x6b89d19a344618c51aa31c368658d71a23e825c790ce274558a918e3442dcd723c31c328cd24c35c3887d1722d45e8ab1b634c6290616a214628bd18617ca707514a2f4598b51a236c7595a0fa274c1)
closed_10_32)
set_option maxHeartbeats 8000000 in
private theorem closed_10_34 : ClosedState 10 238 (0x100000000000000000000000000400, 0x8000000000000000000000000004c40000183a0680000000000000000) :=
(br 61
(k 7 23 0x1144798e3ac528931c636c698d70c61c636c498d32d45e8c50670f22f4a70d30bd3ac258d72fc56831c931b229c558bd30432c5e89d1b23346a9a21aa334558e31a26485e84e9d6354568c719a24c6999e1222b4608cf17e3245286319a19a6896619e2cc5685397a2fcc3)
closed_10_33)
set_option maxHeartbeats 8000000 in
private theorem closed_10_35 : ClosedState 10 238 (0x100000000000000000000000000400, 0x8000000000000000000000000004c00000183a0680000000000000000) :=
(br 110
(k 6 16 0x5617c498991c235c668b719c35c9d192126214668d909e1cc4b8b517a324708d7304244428bf16e2cc629861ae29c6c95a093204cf)
closed_10_34)
set_option maxHeartbeats 8000000 in
private theorem closed_10_36 : ClosedState 10 238 (0x100000000000000000000000000400, 0x8000000000000000000000000004c00000181a0680000000000000000) :=
(br 81
(k 6 16 0x5f89d17a36c758e30e333c0ee23ca510a2545a9a217a36c5f8cf1c63444496e0cd24c5e8eb166214648db3142fc648e131c6b86b88f1d62746e8d13643746b8c719e17e5e98616e2546687716a3146d8c71ae698d5)
closed_10_35)
set_option maxHeartbeats 8000000 in
private theorem closed_10_37 : ClosedState 10 238 (0x100000000000000000000000000400, 0x8000000000000000000000000004c00000180a0680000000000000000) :=
(br 80
(k 7 22 0xdd0b51ba2e4b70f62042d46e9322745e8d50688b73accf0cb17633c6894a16e35c598d117629c4a88517a6186795a38c15235c5b9d65f8e11920549aa3389d1c22d4658b731c18e548b5196254758d91662ec6887d1922646e8cf33435c6183716a20c6e8a70e6126639821c232c5b8a319a2645d87714e254d3)
closed_10_36)
set_option maxHeartbeats 8000000 in
private theorem closed_10_38 : ClosedState 10 238 (0x100000000000000000000000000400, 0x8000000000000000000000000004c0000018020680000000000000000) :=
(br 79
(k 8 23 0x334a517e3ac6e85b2dc718db19e3546382fc638d72dc3888514e19a528d51e43749d0294bb3346b9a63841d63c8c71a624434ca519e374c304e8e219c238d319a2e47095609d11224467132384508851862dc698a514e35cd10d718e274708671a61c22f46a8d728434ca71ba1763ac639863446d96a19e18c5a8eb13a3643b88f0f6354538ab0b51d6618669a21b2528db1c63845e95a1ae14215c1c881126688c30c331c5e86b8d21a218c368711762fc6394e0a71726b8a517a3ac618db2d4709820cb10616c6e8d9274698298811062ac638653046182f8c328c718b516e384c5)
closed_10_37)
set_option maxHeartbeats 8000000 in
private theorem closed_10_39 : ClosedState 10 238 (0x100000000000000000000000000400, 0x8000000000000000000000000004c0000018020600000000000000000) :=
(br 67
(k 7 18 0x508cf2fc568931b21846b8668c715211c990bf1ba538448cd1ba31c3a8d70549d65f84492a5b85f85f94a1d4658d91ae29c334951b631cd30638a91464985f8b314631c850eb2b4648cb3142cc3885d9522ac5f8a71a610a628d73541a62a4d50a110a3acad0cf2545b8c50eb2fc6598606186f354538bf3ac698a516635c6c8cd08514e35c3393e1aa5185485d0ea2545388f1ae33c6296e1a6364cb3443346a8bf15a314598b9192374e1)
closed_10_38)
set_option maxHeartbeats 8000000 in
private theorem closed_10_40 : ClosedState 10 238 (0x80000010000000000000000000400, 0x800000000000000000000000000500010004000000000000000000000) :=
(br 96
(k 7 19 0x618538c3334708408a90ca35c728c51fc2ec5487f1f41fc7288b1063347097a18a2046685f14e35caf0af14e32c628bd38c334708951261cc388d51ae4f8c70c518e35c6594a1c630c638cd11235c328bb12e5b86b89f0b620c718970d71fc5e8c7274384658ab13e5a84f8931863345e8c515e758df)
(k 8 29 0x1761c43e8dd11632c4a8459561964f8a71363846d8c50c515636c970c30e625c7f37c374538b90d22044189b11224c6199a0c537c911a20432ec678c50a63844d87910236c6886291620c448c32bc718314df39437c628b912638c6194a0628dd37c7312638cb506d8e5132374731c235c6885797219a498e316619a344971865b81fc5d99637c618d11262cc678af1c2394c704a8a71ba6f8cb0df17a384b50cb334688e30df1c2344449aa35ca909d0b326c3f8870732f46386191619a31c6d8c51122bc8d0b325411a598c525c678930cd18633c6b8cb0af254990df1aa314618872844f822ccb1aa21c5e8c511236c638b31ae5484f8971265a86f8a91ae5286f8c318a29c298db2e4eb))
set_option maxHeartbeats 8000000 in
private theorem closed_10_41 : ClosedState 10 238 (0x80000010000000000000000000400, 0x800000000000000000000000000500000004000000000000000000000) :=
(br 100
(k 4 14 0x334418eb1b61c4468c7166344718cf19619e5a8e5)
closed_10_40)
set_option maxHeartbeats 8000000 in
private theorem closed_10_42 : ClosedState 10 238 (0x80000010000000000000000000400, 0x800000000000000000000000000500000000000000000000000000000) :=
(br 86
(k 6 14 0x172334678db1922cc658d51c635c26c6188b1be4e8618cd0b636c5989d122324c70639121e44d8991262e4619d60fe3346f8c51d624c4a89113a38cc1)
closed_10_41)
set_option maxHeartbeats 8000000 in
private theorem closed_10_43 : ClosedState 10 238 (0x80000000000100000000000000400, 0x800000000000000000000000000520800010000200000000000000000) :=
(br 110
(k 5 13 0x8f1ca33419a538c724c394a31361b65485193e0a3304b7083136578518db2d4708d5)
(k 8 24 0x9913a1e42dc9108f2a42dcaf12a16e244548a30d32b44f85d95e23cb90b311a15a2f8658661963a8294478921d4a91221a24c8688af176538a11d67285683f1562dc4d85f0fe23c34cc71ca1a22944d95e36cb501b4b715a1244d9a630c728b90f223c548638e51524889d1a20d32dcb52f427c6884a8d120438834c870fa1525599619634c990ab15230c8f08731c29cbd0a32dc2f4b515e60830c4d89f31c608791a21ca398344eb0e6184368c11ca20c6195e2d4394689221ca27ca717a36cc90d11763943b87514e2342dcbd0e523c26c5e9921422ec5698e17a23ca906996e28c548ad1d62ecb53343043b8cd1361526583ac0d3245e98a0c31422cc3895a19a34c5a8e528c478ab33c1cc2d8598cb2ec2f49d09f11e184790c10721ccaf0fe29c4d8608ad0fe344579220af3046895233ce10eb16627c688c50599d634c9d0d317a2ac398c53043ac488d319a5485b9b6384d5))
set_option maxHeartbeats 8000000 in
private theorem closed_10_44 : ClosedState 10 238 (0x80000000000000000000000000400, 0x800000000000000000000000000534d00010ee4320000000000000000) :=
(br 84
(k 6 12 0xd324c32cdb0648f26285583a96620432c8d1d6728bd0bd18636c4387291a2d4bf0bd19224c698c717e608608ad18637c728bd17e5c86d8c71be2f4bb0e518a1843f8c719a3046985f9722ecaf)
(k 8 19 0xc51a63946d8cf1761922d43d8872cc37c3145d8e51b621cb305997a3345c96e0c9394638eb19a36cb50cb3049705b8df1b6598c124c2446f8d31661b62cc478c52f43ac6d8bd2d4ab05c8931b63345087116a1a4df0e51d63345c8d305f19a5d8c332c5b8598db2ac314558b719237c5d8bd3049906d8d31ca334df0db2dc6186d8e512630cb917e17212e3c88d1a630c759961722fcc12042fc488bb19e36c6286f8c70d63145f8c32f432c638c517e24c6d96a3247f05c8c51026f8b71825785989313233c698cd0678c71d60699618e2d4678cb18624c668a11a6648498e52e431c648b910e30c6f8eb0912ac30c648fe5e83247f18a24c728bd304ad0c915637c618d318233419a3c8af192304c517616e2b4478b3182324628cd2f437cbf0db32c18e334ad1be3ac658bf33c7d))
set_option maxHeartbeats 8000000 in
private theorem closed_10_45 : ClosedState 10 238 (0x80000000000000000000000000400, 0x800000000000000000000000000534d000106e4320000000000000000) :=
(br 83
(k 7 18 0x30ce51263ac698db0d22cc32c6d8e51be23c468bb16615ca908f1be334b90df19631437ce52042dc6f97a1722f4548811d632c6197e0bf102728db1a63345e8b73241225488d11e37c6d8499ca1be5e95a1921c46588f17e284cf0df0cf172568c119a1bcaf)
closed_10_44)
set_option maxHeartbeats 8000000 in
private theorem closed_10_46 : ClosedState 10 238 (0x80000000000000000000000000400, 0x800000000000000000000000000534d000102e4320000000000000000) :=
(br 82
(k 6 18 0x15236c6186f8c71861ec4788717e50831c9311a2f46198a33c358618c70a6568d30c315233c698c532436c438bb1263246997210e2645a8c5186234678bb32c30c468bb0d617c398d3132578568bf1b62e4b7)
closed_10_45)
set_option maxHeartbeats 8000000 in
private theorem closed_10_47 : ClosedState 10 238 (0x80000000000000000000000000400, 0x800000000000000000000000000534d000100e4320000000000000000) :=
(br 81
(k 7 19 0x5e8659ca1ac3f8c919a33c498618cb31c2e4bb0c718634c2e8811762e4668933042f4b70fa1ca2e4498db0fe2346787d17a5285c8931b65a8728c91262ec6786f98e5f833cc911e24c2f4c112219e668cb172394758659b61b65a95a1b631c37ce505a9922ec6599e1925f86d8e52b42f46496e598608b90fe33c6d8728db2ccaf)
closed_10_46)
set_option maxHeartbeats 8000000 in
private theorem closed_10_48 : ClosedState 10 238 (0x80000000000000000000000000400, 0x800000000000000000000000000534d000100e0320000000000000000) :=
(br 74
(k 6 13 0x1726f88f0d330c678a70631662dc5a8eb17229ccb0cb19e34c5395a1961dc758d30cb3943388119e66829ccb0d32b45b8a518664837c7f19219e668599761d65397a0cd192538af14a042548bf1961965d86997a37cc1)
closed_10_47)
set_option maxHeartbeats 8000000 in
private theorem closed_10_49 : ClosedState 10 238 (0x80000000000000000000000000400, 0x800000000000000000000000000534c000100e0320000000000000000) :=
(br 104
(k 7 19 0x508db12a33c648cb0eb19a2dc9909924c17e2cc3592224c1d4952ac17a3343f8cf1824c8570c231c4785e8c9244264931b6518508a3166244498991922bc669521a63ac36c6594624c28c759ca0ab32ccd1522fc6291a08d3345f8db0eb244334758fe324324e516618223ca915e33ca70c116e2e4698a317a26428cc919633c1d8758ee3143ace50c9284a505194a2bc3f8eb142244548990e52346685197a31487)
closed_10_48)
set_option maxHeartbeats 8000000 in
private theorem closed_10_50 : ClosedState 10 238 (0x80000000000000000000000000400, 0x800000000000000000000000000524c000100e0320000000000000000) :=
(br 112
(k 7 16 0x2ec658a11a211e13ca30519ca176608df0ca4986f86f1962f4689522b42eca719e19e2845a8bd1a24b832c3996625c608bd1461825d8d114a488608ad16a2fc678c31666282b4e51be2ac2b45119e1be4b87521c18237ce5176182548d112229c628c91fc34451873186314608689522acaf)
closed_10_49)
set_option maxHeartbeats 8000000 in
private theorem closed_10_51 : ClosedState 10 238 (0x80000000000000000000000000400, 0x8000000000000000000000000005248000100e0320000000000000000) :=
(br 106
(k 7 22 0x488b90b233c66881196698671661e47082ccd30f2204990e116636ca11a21262cc628bb2a42a44388f16e24c5c8e11b62ccad17e11e1e4688db18a2fc6699217236c338910d324c758c91523446294a1522e44087b0fe23c628d10d1324124910b32b45b8bf1565784a8a11022f4308bf1d6324708d104d24cc1)
closed_10_50)
set_option maxHeartbeats 8000000 in
private theorem closed_10_52 : ClosedState 10 238 (0x80000000000000000000000000400, 0x800000000000000000000000000524800010060320000000000000000) :=
(br 79
(k 7 21 0x678df1c22ec3243b88f1c2508648991c26885d8d11a6324a50cd28c3946f8cf17a2ecb90bb0fa2543d8b711a19e5286518e65833c4694616e5e86498e16a5d97e01e9824788110e1ac6787d1ca234508bd0b90f25d8e10cf34ca708f14e32c648bf18e6d84a8b518e2046988d17a1a6264678e132c5f8db2ac2ec708eb1b632c2ecb90b924c478bf14e324d50b919236c728a50fa3447095e0f632416a609262acc5)
closed_10_51)
set_option maxHeartbeats 8000000 in
private theorem closed_10_53 : ClosedState 10 238 (0x40020000000000000000000000400, 0x800000000000000000000000000780148080000000000000000000000) :=
(br 93
(k 4 7 0x4c8b517a29c6286295e18a38c6f)
(k 8 26 0x18238c5e86f106548970da36c2d46086914638c5f9021b63c82f4c319225c5786f2643246191a08a1e42f88d17e25c368c124425c608c917e244950c91861ec67895136438278631161d433ca911a37c37c679922fc5a8db2842f45a85a92223c5f821cbd28430c991b64485f8b501d0a222c469862f438ca10c32246c84690e5285e8cf132364648970e619e1ec5e8c92a44386794a17e2f4528cf28c6d93a0de224488951922bc4384397a2346d9aa1b62f4378871aa2944a85e94237cd70d70d7284608bf0bd17e274378a91c6618648c3314a70c918621c17e2bca916a4483c8c90ea3549513a2340de1598a11a314a104f11e37c608bf0de314718db16a538d72ac1e46b8470912d4354678db20c5086080f0fe2d4ab05081a28c9d0a31b25295a0c92445e86908f2bc6b88711a1923645a93225c30c6b87f15e448a30df17a134438cf294244438ab0ea4a830c5f2b4b3))
set_option maxHeartbeats 8000000 in
private theorem closed_10_54 : ClosedState 10 238 (0x40020000000000000000000000400, 0x800000000000000000000000000780140080000000000000000000000) :=
(br 99
(k 3 6 0x2646a87b17e36c314ab)
closed_10_53)
set_option maxHeartbeats 8000000 in
private theorem closed_10_55 : ClosedState 10 238 (0x40020000000000000000000000400, 0x800000000000000000000000000780140000000000000000000000000) :=
(br 91
(k 5 11 0x5789511a1423143c8b52442d4a91321b226cbf18610e5d8b3)
closed_10_54)
set_option maxHeartbeats 8000000 in
private theorem closed_10_56 : ClosedState 10 238 (0x40000000000000000000000000400, 0x80000000000000000000000000078017e0001c1790000000000000000) :=
(br 81
(k 6 16 0x374c11c22fc378df0e11b635ca910a1c236c378df2e42946b8e117238c6f9621c238c678dd0dd214384a92dc33c5f8e11ba2dcbb0b91362c45d8db0f237cbd0d918233c5e95a0dd2f43d8cf0cf2c45b8e31b2578d5)
(k 8 21 0x951b61ae33c6d93605992a1944b8d91322ec6b92636ce106c8932c416c378832641b6608df254719ba09916638c931b23746f9720e31b635cb916e0b3304718db1b2254dd09b1622ec3a8771063646d88f3848506d9621fc598830b12145f87b1ba33c33c6e87b1aa4c8d92bc35c6e85b97223c608db0db3842ec57906568708db19e35c6a8e31be0d92e46f8b51c2498970bf1ae1d43b8b312e3745a8cf1b6364950d91c25795609b33c23c718df19e608db0af1ba36c6c97235c16e6e8e10f62bc6f8831ae5f95208f2bc6b8e11662fc2cc6d8d71b25c86d87f18238c6b9360792e46e92e5e86d8971ae1ae25c5e88f1be38c6d9ba1825586e8d71b2304ad29c1062fc378e31c2428af0f617236c678c12ac2544c97637423c6e9b216635c57838976374ad0e117626c3d8db2f4a5))
set_option maxHeartbeats 8000000 in
private theorem closed_10_57 : ClosedState 10 238 (0x40000000000000000000000000400, 0x80000000000000000000000000078017e0000c1790000000000000000) :=
(br 80
(k 7 17 0x1be1bc3f86d8c114a3747097a1ba3846d8df1b25b8528971822f45b8dd2ec35c5c87712a0d5384a317a1bc5287b17638cbf0bd17e3846f8d51ae548708d51762fca70df17629c3d8830fe3646e86e9821c2354b72ac0b736c9b16a3746a8ab152364cf0d70ee3546c8c116a33cad)
closed_10_56)
set_option maxHeartbeats 8000000 in
private theorem closed_10_58 : ClosedState 10 238 (0x40000000000000000000000000400, 0x80000000000000000000000000078017e000041790000000000000000) :=
(br 79
(k 7 16 0x5a8db16e28c568e31ba1b628c6e8711c637cb906d9821b65c8ad1ba38ca50b512e284608a51c25e8608d70a2384182499421ec7197e1c62fc6f8d51c236ca70b917e29c5e8b71ba384bb0d51c63746c95e17635c5c87f0b92bc6e8bf2ac2d4cf)
closed_10_57)
set_option maxHeartbeats 8000000 in
private theorem closed_10_59 : ClosedState 10 238 (0x40000000000000000000000000400, 0x80000000000000000000000000078017e000001790000000000000000) :=
(br 78
(k 6 11 0x7092a09b28c6f8d92e436c25cbd1522fc538bb2842fc528db2ac176708470fe2a46f95a374364508d715a2fccf)
closed_10_58)
set_option maxHeartbeats 8000000 in
private theorem closed_10_60 : ClosedState 10 238 (0x40000000000000000000000000400, 0x80000000000000000000000000078017e000001780000000000000000) :=
(br 64
(k 7 14 0xc11ba2dc558214c12a4284428d72c41b65096a1ae2ac5d8b515237cb90bb16a33caf0d72fc19e608d514a28c5b8db0b71b65c85f8b72a4d909b15a1ae588df1aa2bca70a115e37c5b8db1b21565f8d53842dc5f86d9c22b437c70972374bd)
closed_10_59)
set_option maxHeartbeats 8000000 in
private theorem closed_10_61 : ClosedState 10 238 (0x40000000000000000000000000400, 0x80000000000000000000000000078017e000001380000000000000000) :=
(br 70
(k 6 17 0x304e114e2a45d8bd1c636c33caf0e13542cc730bd1c22fc608e32842fc679561aa384598c12b436c709b219e2cc3786795a19e2fca12942dc4c86d99e1bc5385315a37c6c8e30a92fc25c5f97a294dd)
closed_10_60)
set_option maxHeartbeats 8000000 in
private theorem closed_10_62 : ClosedState 10 238 (0x40000000000000000000000000400, 0x80000000000000000000000000078017e000001180000000000000000) :=
(br 69
(k 7 17 0x1c237c468af2fc3889919e3741be5f8cf0e2588e30dd19e5a86e8e12ec374a50df16e1ac3a88112627c15e558b51363845085f9021424f8931522dcd51b25c82e44c8b128c2dc7189914a6c8a11c237c5a8bb1ae5e85b8a91c23645085d9ae37cad)
closed_10_61)
set_option maxHeartbeats 8000000 in
private theorem closed_10_63 : ClosedState 10 238 (0x40000000000000000000000000400, 0x80000000000000000000000000078017e000001080000000000000000) :=
(br 68
(k 7 16 0x14227c378ad1aa2c46d8ab0ab1c636ca706b8bf304568b53742fc5d851962528718bb1ae2ac5a8db2e423c4689d0fe3646d8bd13e29c6a8a10851422a43587f12e2f44f8a70ce5f86b8ab15a2e42b87f1b6589c215a28c708cf1562fc6c95e1b6384468a715221457835c4933cb3)
closed_10_62)
set_option maxHeartbeats 8000000 in
private theorem closed_10_64 : ClosedState 10 238 (0x40000000000000000000000000400, 0x80000000000000000000000000078017e000001000000000000000000) :=
(br 67
(k 6 18 0x1ba2244f8d512e5e8ad19e2c4458df1c22ac2947087119e25c6e9761ba2ac398a91b25b82dc478bb182294db1ba2c42b4d71be5c85c8ad1522ac6a8a71c2364af0234c12dc678af1c23645d86e94e35cb3)
closed_10_63)
set_option maxHeartbeats 8000000 in
private theorem closed_10_65 : ClosedState 10 238 (0x40000000000000000000000000400, 0x80000000000000000000000000078017e000000000000000000000000) :=
(br 72
(k 7 18 0x1ae1ae25c4f97a1b65a8a91662b41722b4468a11b66a8d92ac1ae5684f9aa2ac6e8e11b2578a70d70db2d4388a71563846f98218237c598ab11a13e7086e94e1b238ca11525f829c599c23642f4708b10262a43d8e31665f8ad1562345a89500d1b25786c8ad0e62aca10b937cb7)
closed_10_64)
set_option maxHeartbeats 8000000 in
private theorem closed_10_66 : ClosedState 10 238 (0x200000000000000000000000000400, 0x8000000000000000000000000005c2b18c20001001000000000000000) :=
(br 87
(k 6 18 0x628e30df18a19c4b8cb1ba214b10c319633c870dd27c374bb0e311a28c5b8df18a2e4314bb254374618718c32c44c88118a4e86189f0e327432c951763744c95a0a730cd50c316219c5d86293a33ca50d51c6558d9)
(k 8 21 0x3745a89b01be4599e374b916e35833c508ce30429c5c93a19e408e333438c6c85b9163046e8b928c2d432c6094e14e4089f05a9966f84f8df1964286792e588384b509f14e2844c87f0f6608589ba1626f8608cd1962846f96e1621d45a8cd1c61dc4c89316e28cb92542846e86e98204a9ba658df1865890e07092626c5c99a364618e30e11b225ca31be0c324c6f8a12c41c25b8df21cc506c8e110e2849f12a2c4629aa1263346e8b10b1274338d91aa38c2c4669865285b8cb1be2746c8b916a30c196678df10e314498dd1aa589520e130c32c5086b11a24c5288f1ba6c8618cb2a43346e97216e4a8a316238c3645189316226c7198a37c30c588d51be4c95a07b1aa668c31ba0ce438a90851ba3649f0c51aa1645c893132568e32ac2c43e8a50c3354538dd0ad0ad3543545398a294378dd274bb))
set_option maxHeartbeats 8000000 in
private theorem closed_10_67 : ClosedState 10 238 (0x200000000000000000000000000400, 0x8000000000000000000000000005c2b18820001001000000000000000) :=
(br 94
(k 7 18 0x1462a4718bb32c32c498e10cb21c4b8d51764a8658659463044b93e1aa27c438c128427c6f95a07f28c539ba1be354708d92bc29c6e8d51c23647198a15e38c6f8cf29432c6f899146294568dd1b25c84f89310e33c7199a18a2e46f8e30dd364ab)
closed_10_66)
set_option maxHeartbeats 8000000 in
private theorem closed_10_68 : ClosedState 10 238 (0x200000000000000000000000000400, 0x8000000000000000000000000005c2b18820001000000000000000000) :=
(br 60
(k 8 22 0x37ccf1420708e31be4587728cc50c52a46c838cc511a30c3146f8ea12c4b8671022146c8498cb2a44f9623541b22245498a2c4508b91c633cbb06099e29c5b81d4578a7164c51aa1be5486a8cf2ec354d92541722bc6c89315626c7199e30c6a8658b92c46293a0fa3145589f186304658df1721725895a0cf15e274468d637c4d8530d51dc718671b230438c608df2b438cc3294354578ab0a71c22ac5c92a314364678c5126588628cb21c37c628b912e234338d528c2543189315633c508a72ec3845c8ab2a438c990658fa2e4ad0e130437c6794a5e82ace111a24c4089d1422645889f15a3542dc588a71c2658c30c329432c5597a38ccd)
closed_10_67)
set_option maxHeartbeats 8000000 in
private theorem closed_10_69 : ClosedState 10 238 (0x200000000000000000000000000400, 0x8000000000000000000000000005c2b18800001000000000000000000) :=
(br 89
(k 7 17 0x2ec508cd35411a3c8672dc658df1ba1563846586692a374870a511a224498871ba38c5098626c548658891b22545d8bd12e24c6a83c98a0628f26a8cb21c30c990dd26cb105d19629cc10708f2334658d51ba304a305d98a32c71889186374af)
closed_10_68)
set_option maxHeartbeats 8000000 in
private theorem closed_10_70 : ClosedState 10 238 (0x200000000000000000000000000400, 0x8000000000000000000000000005c2a18800001000000000000000000) :=
(br 104
(k 7 17 0x19a1c62f49f0d626c5785a99e0c51f45c8cd186518498a31364382e4558cd1c65e8772542f46786190e334990dd19e52813a618b517a568530d63746f9aa12630c668871023544c8e30ab1c64a8af29c37c438d50a623c468cd0d22642c8b90de3741e45c8cd29cbb0539761d46e89b14a548608d515638cb3)
closed_10_69)
set_option maxHeartbeats 8000000 in
private theorem closed_10_71 : ClosedState 10 238 (0x200000000000000000000000000400, 0x8000000000000000000000000005c2a18800000000000000000000000) :=
(br 72
(k 8 22 0xd90c31c238ccd14a19a4a8bb1262c430c7193e1966f8588d914a162334950ae1dcdd0b70fa2ec4c8931ba37cd509f17638c6e9421aa2946e8cd13e37c718b3344274618af0f2264598df1260b1166658b736430cd129c354578dd2ac3443b86b1362dc538b312a32c23c718b7334b50dd162274374d119a186538b50b1254b90af08711a688a50d12542ec6a942364354ab1661962ec599be0ab37cb50ab3745c97a0771261ec6a96e1aa3648d0e11aa5183b8a337c1265b8e11ba29c689361862346a8891c2364ad0b71be23c6a94212a588b50b12e43546e97a628a9)
closed_10_70)
set_option maxHeartbeats 8000000 in
private theorem closed_10_72 : ClosedState 10 238 (0x200000000000000000000000000400, 0x8000000000000000000000000005c2a18000000000000000000000000) :=
(br 95
(k 8 23 0xcf2a44f8c31b25a86c8a92443f8a10b738c1ba6c95a0cb33c6c8ad1c62442b46c8fe5e83345a99e29c2988715a37433c5397a1ba5492a1962b4718bd15226c30c7d0ad2d43793a12a6884289d15a32c6889f10e374299820ad2f44289d19630cdf07915a3045b8df1c619e6186193a528364b7182224568e30c11a24e8df0719be364bd2ac18c5187710a2246e89519630437c6e94a27438cab1b2578708bd16a3446e8c12cc1e44e8df10e1ba2d45398629430cad0dd2cc32c6c94258832ccf0e127c37cb114a374bb)
closed_10_71)
set_option maxHeartbeats 8000000 in
private theorem closed_10_73 : ClosedState 10 238 (0x8000000000000000000000110400, 0x8000000000000000000000000007f4000000004000000000000000000) :=
(br 104
(k 6 16 0x2fc4d8cd1a619e3246d06f106214698cd0ec33ca70bf15c5086294635c2a4588cd0d427c4e89919e32cab0b917e6386396a15e2d45f8871ae164348a919236cd5)
(k 8 23 0x1b235c6186d0f6324408a10c516635c6993a234398ab0c51961b6364c90c52c44094a16e35c618a12a43246c88d0e6568558bf142314528538bb27c2cc8d3541f46b8a111a21c4c8c909d28c364c331c1aa6286d0ab18a4e86a8ab18a5085f8db0d910c3f8d72942443b95218a5686a8a114e2b4598db0ea19c2d84898a5886a1aa2945187b18e2ec6d8ab2d434c558bb0d630c2c45f0d5166364a10d917e1acb70b72a4569721922846b87114a34c3185c8d30ca364ab05f0ea314c30ab1425a86996e2ec5697a1b61aa5088d1862e430c990d51022dcb10b71865e8629220ab1fc5189f2d45385a8b92b4354a90973242acbf3343344e88b0d52044687514a32c2e4668d30ec3b8668b929c568bb0a519a648659521665b86587b2f4cf))
set_option maxHeartbeats 8000000 in
private theorem closed_10_74 : ClosedState 10 238 (0x8000000000000000000000110400, 0x8000000000000000000000000007f4000000000000000000000000000) :=
(br 74
(k 6 14 0xab1a223420c4c88d1aa5c84894229c15632c793342f46a94a1963645e86335c344558d7186314bf06717630c5796a18635c4d96e14a33cad)
closed_10_73)
set_option maxHeartbeats 8000000 in
private theorem closed_10_75 : ClosedState 10 238 (0x8000000000000000000000110400, 0x8000000000000000000000000007f0000000000000000000000000000) :=
(br 110
(k 6 17 0x29c4d8cf196334698c918a1565286c9461a6354538ab2e43646795e1aa29c5596a2a42946b89b18e314b70d32b42c4668a719e28cb3)
closed_10_74)
set_option maxHeartbeats 8000000 in
private theorem closed_10_76 : ClosedState 10 238 (0x110400, 0x8000000000000000000000000007f0000000000000000000000000000) :=
(br 111
closed_10_75
(k 0 0 0x0))
set_option maxHeartbeats 8000000 in
private theorem closed_10_77 : ClosedState 10 238 (0x110400, 0x8000000000000000000000000007e0000000000000000000000000000) :=
(br 112
(k 8 25 0x5d87911e1166a86736466833cd91262e44d8b33045e86c84f166354548b519a2f44d8a7146208668bb1ae5584c87110e2944189b11e28caf0c514226c598b92dc3543989115a2545a86a946182668bd15e1765b9860cf3345d86317216e5497e0d91aa2cc628b21cc5d8a70af28c5e85e99a11e3345b8731aa2849115219a5f99612633c33cd90c12ec5e8a50c319e668b93243344989b15628c598b51ae6e82fccd34433c5f8af0da2d46b8dd1661ae29c5f8cd32c24c6e98230c338a30d91963742fc931866a85797a15a5b9a611a2746a8cd1a618a1d44397a10e4a8af1362ac5c88f16a1a62a45c97e3746892e1561466c8671ba1b2578bd17e35c598d30a32a4588698a92dc2746295a6d85a85f12e354234b30b519a588bb0d52fc32c5f8b316a558548d32dc2744d8630ce22cc90b11762742ecb30b329cb90cb14e2ec698b32f4df)
closed_10_76)
set_option maxHeartbeats 8000000 in
private theorem closed_10_78 : ClosedState 10 238 (0x110400, 0x8000000000000000000000000007c0000000000000000000000000000) :=
(br 113
(k 8 22 0x284558b517e0b73646382b4d92943e8b5136628af05f94a264294a11521f42bcb51365e8578c530c4085f8bb18626c3186514225cc10af16e30c608bf1421865a8bd1565c82e4508ab37c6c85392e2d42ac9d1826a82188b18631c508c11461ae30caf08b1722acb534417e6c84598e28c33cc1176648658b71561f4648cf1be17e37cb91762a42fcb50b7304324d534c2844b8a517e14a2ac5f9b219230cc70d534c689261622d4364670d90e61745513a2bc3a8d31521242d84b97e1963544f9461be568c91722f4dd0d90d73243e8cf0c93043643994230c1d45f8af1ae528528d72a4558dd36c1aa6985d8b915a254c10751322f43f8db2a41bc3f85b14e35cd903c895304354d30c514e6c84713c3645b8731b613e6994a16a35c6d8d528c13c508611861cc4d8d31ba2a423cb515e28c5f8d1034e1)
closed_10_77)
set_option maxHeartbeats 8000000 in
private theorem closed_10_79 : ClosedState 10 238 (0x20000000000000000000000010400, 0x8000000000000000000000000007c8000000000000000000000100000) :=
(br 101
(k 6 20 0x2ecc50fa0a518a3740d2dc3745295e1fc3a8bd1820d31f43a92e192478699421b225c4a8c117a5f86e94e18a14c4d8a91a25c8568dd1222fc5e8c52ac2bc568bd17e20c6d98e17e678c3)
(k 8 25 0x1422cc5889513a2f42f46a8a71b6708930d713a29c5e8e126c354831ba1ba26c6a8b717a448ab0e11ae5486a8ad1621cc4d91616e184428ad112284708d524413e2f46e9462b45b8a91aa36ca50ad16e29c5a8a32fcd90e11b61a22cc6196e3144782e88f25c4e8b914216a5686194e0b53846c8db2fcc10950f2264628b71b614e5885b97a2fc518fa17e24c6d89b14230ccf0d715a2f42b46b94236427c5b8970e622c4986b106264911461ae12c398c31422d4a50db10630c6b95e14e5f8e131c09e2fc6b8dd36416a344ad16e638638bf28c2dc3549b14a2445487d14222c6d8c330418a428d92ec2a45a8c11ba0e24889b0fa2e45d97a6482cca316e1f4538c716a16a418d506e9b25d86798216a374911922a4136304cf0fe27ca10cf19235c4f8dd2ac1bc6e97216e2c46386293e324a50bb10626c638cf1ba1a25185b9ae5785b8dd1222046386294a18c6b8e12fcd3))
set_option maxHeartbeats 8000000 in
private theorem closed_10_80 : ClosedState 10 238 (0x20000000000000000000000010400, 0x8000000000000000000000000007c0000000000000000000000100000) :=
(br 111
(k 7 23 0x3744a89f1221e46c8b318632c698488791562ccb10b318650834c488cf354568b11b23449913a1ae284a90d125c528598cf1aa2eca30678ab344548791aa2ecb50831763544a89f15a14a658c32e42ac238d11962d44a824c91186508650e615a2545094a2a45c97a1a22d4618b931c2ac5b8a512617a2ac2197229c6c8d317635cbf)
closed_10_79)
set_option maxHeartbeats 8000000 in
private theorem closed_10_81 : ClosedState 10 238 (0x10000000000000000000000010400, 0x8000000000000000000000000007e8000c00000000000000000100000) :=
(br 92
(k 5 12 0xc10a73642f86f0b32bc3645d95a1ae1bca90d515e29cb516e344648dd)
(k 8 25 0xdb3646e8712946a8cf09f18a25c328db0ae5b86e8b71ae5481dca5146264548a70e6274498628cf27c348cd1ba5d8668dd23c1b64e84f86f1421b4528cd11e26cd916e13e2dc6e9a635c2dc3b8a718a1445284b1ba5d95a09f1322c8528a31042589319a34c3e8891aa1ae2ec6296e3743746b8b72a4314418d31762942287d19a374ad30418a5186e9820653146e9963543145d99e07f364278911522ec428db1ba5691a1763346d8a91a60cf34ca712a35c5086b8cf364b106694a11c3b8871aa2c44f8b70ce22c364970b72ec6e8d72ac1aa3149f0ad122314950bb23c5186c9560a71e46099a36cc30cd3443340ad36c6799a34ca90b71ba608b10c119a33cc506599a34cd10cd1ae34ca3186364af0658d134c4789118a0ad10e67875186314d91761b2304478dd0ce5786c8d329c354a32cc1b22ec9f18618c5586296e18a364ad0589ae4a8d309729c548668d334429cb31ba36cb5))
set_option maxHeartbeats 8000000 in
private theorem closed_10_82 : ClosedState 10 238 (0x10000000000000000000000010400, 0x8000000000000000000000000007e8000800000000000000000100000) :=
(br 94
(k 6 16 0xbb1ba354698698d519a36cb70d31b62ec5b8a11ba5286e89b1a2364970d919a26c6a94e1b65a8539621b621c5b9521b26283c8c113e2845d8b51a6618698db1863143c8609662746c84d952578b9)
closed_10_81)
set_option maxHeartbeats 8000000 in
private theorem closed_10_83 : ClosedState 10 238 (0x10000000000000000000000010400, 0x8000000000000000000000000007e8000000000000000000000100000) :=
(br 95
(k 6 18 0x1222b4688b309e3342b8ab11e1965d86992e36c34c598572bc354a31522e42dc33c570933545688f1720d522c59956608598b918223cb5)
closed_10_82)
set_option maxHeartbeats 8000000 in
private theorem closed_10_84 : ClosedState 10 238 (0x10000000000000000000000010400, 0x8000000000000000000000000007e0000000000000000000000100000) :=
(br 111
(k 7 24 0x13e648d31ae24c518cb0d31a25d85716e16e4388b0b71525385f12e2fc6a8658b712626424cbb17e5586889f17e34c5187317636c5289d14e2345b9621a625c548cb10617c468d90d72945195e14a3442f8db1aa5a83c86d1422dc558730c91b2388ad14a5e86d8b117a14c3a8ad16e2d42d4ab2cc1e45089d14611a598ad19e2dcb9)
closed_10_83)
set_option maxHeartbeats 8000000 in
private theorem closed_10_85 : ClosedState 10 238 (0x8000000000000000000000010400, 0x8000000000000000000000000007f0000740000000000000000100000) :=
(br 89
(k 6 22 0x2a48515a1dc790ce2ac4889d1ae28c30ccf11a13a658d315e374186628d91ae4c8618a313a3744686e932588698d729c19a6e8d7186364518db2842c44d8d719a13635ca118a2bcd5)
(k 8 20 0x2646b89d0ea32c6d8328dd0dd284698db0e633c33c8d0d12546396e18e35c3e8c51aa5183d8710ee254408d909736c34c648cb28432cc70d91a65b94a1ba33c32c518cf1aa374c516e3444883c98619e354cd1ae548638d30d310222c638b70ee2344894a14a508529ae1b22f8dd022c83324628cf1ae34c9d06199e374a92b413a33ccb13224c698db0d729431c4c89319e688d516e5583246c99631c5b8db12a2b4698c30d3186374c50c91a66881e48113a374a90db1864c86e86999630cab0ab1a23246c9aa58821c6687d0ea538d70d91a6588a916e1ec3346a8d7294344588870fa638698db2b46181a4d118631c6d8b12acbf07713a2341ba658d31862fcb10da254314258dd2a44c8ab1b617e1524e8d33442646489d152234d51ae364af))
set_option maxHeartbeats 8000000 in
private theorem closed_10_86 : ClosedState 10 238 (0x8000000000000000000000010400, 0x8000000000000000000000000007f0000700000000000000000100000) :=
(br 90
(k 6 14 0x3c8670c3284588a50cb2ac2c46299231c2ac528b31ba1d4af0751ae2ac3c8c51662849d0d12fc2cc619aa18e274678a11364c8db)
closed_10_85)
set_option maxHeartbeats 8000000 in
private theorem closed_10_87 : ClosedState 10 238 (0x8000000000000000000000010400, 0x8000000000000000000000000007f0000600000000000000000100000) :=
(br 92
(k 6 20 0x2c4548831ba3642749f0c933c538648dd19e528d50c534c5b86a8af1a22d443881122194258bf1422dc6e8a52ac13e314588f234c6798613a30c699321b220c6195a31c30c468cf13a2844c8a3083354b3)
closed_10_86)
set_option maxHeartbeats 8000000 in
private theorem closed_10_88 : ClosedState 10 238 (0x8000000000000000000000010400, 0x8000000000000000000000000007f0000400000000000000000100000) :=
(br 93
(k 5 19 0x3449315e1a24289511a2fc354a916217e648a313e0ad18a49885244538649960be2a4b90d52cc5a8dd)
closed_10_87)
set_option maxHeartbeats 8000000 in
private theorem closed_10_89 : ClosedState 10 238 (0x8000000000000000000000010400, 0x8000000000000000000000000007f0000000000000000000000100000) :=
(br 94
(k 7 23 0x1a21e4498cd05f93a488991621cc3445f9b219a518688c516e6986699e13a2c421ca31a618c4c8b719e364398a72e41e44e8d9126548204a30e633c6c95e12a2e43f8b719e17c6b8d92942fc638d719e6186b8931a61ae6185f82b2e4ab0d11723646185c956156488a10b92c4ad07b16230c428508da314468bf0ab2b4498539322bc519661b2344618ab1726a82ccd31562a4648a52ec17e618d119e3345285f0ce1cc558b7176264b5)
closed_10_88)
set_option maxHeartbeats 8000000 in
private theorem closed_10_90 : ClosedState 10 238 (0x10400, 0x8000000000000000000000000007f0000000000000000000000100000) :=
(br 111
closed_10_89
(k 0 0 0x0))
set_option maxHeartbeats 8000000 in
private theorem closed_10_91 : ClosedState 10 238 (0x10400, 0x8000000000000000000000000007e0000000000000000000000100000) :=
(br 112
closed_10_84
closed_10_90)
set_option maxHeartbeats 8000000 in
private theorem closed_10_92 : ClosedState 10 238 (0x104400, 0x8000000000000000000000000007e0000000000000000000008010000) :=
(br 112
(k 8 22 0x8917223cd719e2341962f8511662242e88d12e628bd06794e569b216e3142b4539122ac5f88f12e28c1e4478da294294cb33413e2fc6798a0650b49512e294238b71262d435c5d8a915a5885896626c25cbd30432c5b8b51b628c2dcc112e19e528678cd21c33cc30cf16625caf34c34c6789717e19e25ccd06719a188a518230c4e8678bf12e368659521a65a8c516e35cd50a716a30c32c6511e26c5686599a0ca2cc6988f2dc2ecb10b312e23cbf0d919a6d86c8599a62fc6d95e14a5485f89316e6a92219614e354a10d529429cad12e35c648a316a2fc33c4e9521b22c45a95e2dc2b44a8bf16e274658a30ca324b908315a32c698b72f42cc679766f8354558cf0a323cdf0a534c6285f99a6885b8a30ad34c458d7093304244bd0db1ae548a716a0ad34c668a912e304af1562e4dd)
(k 8 26 0xd937423c538b32e43c8d70a732c32ca1136196548970fe1622e45386b85c877136458a71142e4ad3241323546e97216c17c971621ae25420881162354a5142162598ad314374648a9162294558599aa5a86c8d71921bc5596e1aa172588b70b7324618b531c354558dd2ec2e46c8c90ae1d4628cb05729c5d86198e18a528578a116a588b715a5e83e89515a324658c316e31430cb51ae1dcbf06e9b232c538d517a0cb3644c9860991e4b1152324cd0b90b927c6487b0752a42e4bb16e3345699e1062445b89b0cb324508d70a13545d8c517a1ae578558832d41d46c8c516a1b46397e18e2e44d883146374cd34417221430879136628628b90de2545b8c32c4114bb0b929c3743c94235c2e46e9a21463446e8cf2b41142b8791562846b8a52f4d30629221a61e4688c52c44c85593a1923146a94218a5f8428d914216ca509930c274a907d19e3244e8a118656832cc917e364af36cdf))
set_option maxHeartbeats 8000000 in
private theorem closed_10_93 : ClosedState 10 238 (0x104400, 0x8000000000000000000000000007e0000000000000000000000010000) :=
(br 27
(k 7 16 0x5b8cf0bf16a688b10ad18e33cc90cf1a24b8538cf166264588971926c89b05c8c923c638bf16a1a24b8912f431ccd0570ea314d305c8be21c488cd1b234cd50d51563646684f0cd2f4378b5162508668b31b2314618bd0c9354d70c517233c5a86d93a10c668679a62c4a5)
closed_10_92)
set_option maxHeartbeats 8000000 in
private theorem closed_10_94 : ClosedState 10 238 (0x104400, 0x8000000000000000000000000007c0000000000000000000000010000) :=
(br 113
(k 8 23 0x15a5b8b30b72544e8971521aa5a85588315a2046598a0d32745a8a512e6486987515a32cb9055972364628c91ba5d826cd91be2e45d97a17a3745a8811962ec648b92fc1a6678c50f2254568a70ad2d46a8bb17219e24cbf17a37cc10df0772ec4f8bf30c19c3a8830cf32420c5287b0be2343e97a2d45c84997e2ec6198e14a3244a87911a1be31c629a62d4254b91862ccd103c89d1322ac3293e11c3b88909d2ec6385d8ad1aa518568c71461e4598a5112188628e618a69863972186324a719e6b8688b91921b24e8a90b917e608c31ba6d86e889166164348810bb1ae2fcb90f22d46c85a89717e608678d711e2f435c9f1866885688d1ba6d95e0b71321cc659b2196698b909917e6f86e8832a434c5488d1b2578bd0b71b22cc398dd2ec628db07b14a609620971aa23c538793642bc5e88f15a33c6a85d97e184c11ba182354d305f0ae2e4398a50fa1b45789d0c4e1)
closed_10_93)
set_option maxHeartbeats 8000000 in
private theorem closed_10_95 : ClosedState 10 238 (0x20000000000000000000000100400, 0x8000000000000000000000000007ce002000000000000000000014000) :=
(br 101
(k 5 16 0x2845d8d30fe12c34c6316e1a25786c91e18e2a4b90c73043046c97e18e5385f86715e5886987f2ac324cf)
(k 8 29 0x1c20ad24c2b8631362fcd919e12633cb50c52a46987b1561ae2d4d509302d9261cc5916623c258a71aa2644682b4e114a4a82f13625c28ca11a618cc106c8e12b46a8b5146304bd09911a2fc698d51562f4bb0bd2e435c708d311a2ac34c6c8c12fc1a628c9317a2a4951721a6234bb2dc34c6a8ad0a312a2b46a8cf2f4608bb18a17a5c90a0628e135c4b8a10a12fc468a71aa2ecd90b734c558b919e4f85188b13a23c4d89919e3845c86b942234558830d31464a89f0c129c6a9a207310a234678ad1761ae4f96e2a417e708a518a2cc568a712e2ec699825882dc6b89519e354548b934c35c5a8e11726385b8bb1aa2946885b12e2c4c117e364af0a319e34c5b8770cf2ac4b88f0c712e23c9b0c512e4586789711e3e86b87d136538b913e18e5f85b9620cf1f45289b17a23c29c2986311e509822ecc9))
set_option maxHeartbeats 8000000 in
private theorem closed_10_96 : ClosedState 10 238 (0x20000000000000000000000100400, 0x8000000000000000000000000007ce000000000000000000000014000) :=
(br 97
(k 5 11 0x18e1bc3a89f1ae384304638b714e27cbb1962ac5f8c5)
closed_10_95)
set_option maxHeartbeats 8000000 in
private theorem closed_10_97 : ClosedState 10 238 (0x20000000000000000000000100400, 0x8000000000000000000000000007cc000000000000000000000014000) :=
(br 109
(k 6 20 0x639b220c3c8d1146304ad0af12e2fca51863543246a8b92142945f8b90d92bc358e12746b86b8cf1722a4a10e1204598354c118e364bb04b982588ab)
closed_10_96)
set_option maxHeartbeats 8000000 in
private theorem closed_10_98 : ClosedState 10 238 (0x20000000000000000000000100400, 0x8000000000000000000000000007c8000000000000000000000014000) :=
(br 110
(k 6 16 0x162658ad14e2f4d91921a65486c8d312a1742f87d21434cb50599a6364648cb0b53846a94609f34c6c95e2e434c658972fc618db)
closed_10_97)
set_option maxHeartbeats 8000000 in
private theorem closed_10_99 : ClosedState 10 238 (0x20000000000000000000000100400, 0x8000000000000000000000000007c0000000000000000000000014000) :=
(br 111
(k 7 18 0x6c8dd1aa578b30cf2b431ca11522ec2ccab0d91565b85d9321aa5a8558b71ba3444f8ad18e5c86b8950ba28c468b515e2b4658d117233cbd09d1362d4558811ba264548b930c364658688cb2ac5d8b51861a24c8a90af2f4b108b1b235c5389711e2545b8d316a2ecbf)
closed_10_98)
set_option maxHeartbeats 8000000 in
private theorem closed_10_100 : ClosedState 10 238 (0x10000000000000000000000100400, 0x8000000000000000000000000007e4005018000000000000000014000) :=
(br 94
(k 5 15 0x3546f8751961a64489d0bf29c438508932a45b8699b617e5c86998619625c5b97609b2a4298d11b62ecad)
(k 8 22 0xcd32c498d70df1963285a89113a2a46b9aa15633465942176298284cb176334528a916a16a698538d335c24c598bb0df19a6789f0b4410a119635c4588f14e0de35cd50cb2345289f16a5682eccf11e2d4558b309d294499920a1196698cd0b32446f8669561423c8559525f85d8b31422944888f0cb13e568c917e1b22845f893334890cb12628c4888f1662845682a4cf1d43345f9122944f96e19a14c3b8a31522345086585d912568d50df2d43545694a19a5b93215a3244989f17e35c5b9360bb16a6f8d31661a65685a8698aa2744a85a26c224599221a621c5a8d7112548a31aa294669a20ca26c698a30c92a45389f0cd1525b8911ae2fc29c678a516e569b6032996284df06515a6c8568891aa2fc3a94e1662ec6b8db2744d97213a36c6886a9b235c5d82b4d534c5f8659222cc13a6a96a1765b85c8d528cc3))
set_option maxHeartbeats 8000000 in
private theorem closed_10_101 : ClosedState 10 238 (0x10000000000000000000000100400, 0x8000000000000000000000000007e4001018000000000000000014000) :=
(br 98
(k 5 8 0x618d51664e86b9161e4d909314225c658a31b2344cd)
closed_10_100)
set_option maxHeartbeats 8000000 in
private theorem closed_10_102 : ClosedState 10 238 (0x10000000000000000000000100400, 0x8000000000000000000000000007e4001010000000000000000014000) :=
(br 87
(k 7 20 0x34c34ccf112568970df1ae528b505a9a6488344df1a66d89913619e5b833cd308337c4d8d72a413a6f9723142b4698b71121a620ccf11e3144d99a13e2dc4d8699b62e46297a0d12cc548b911235c6297e19a2f46d8bf166618d9)
closed_10_101)
set_option maxHeartbeats 8000000 in
private theorem closed_10_103 : ClosedState 10 238 (0x10000000000000000000000100400, 0x8000000000000000000000000007e4000010000000000000000014000) :=
(br 96
(k 7 21 0x19619e27c5f8b22d45989d0cf34c18a6587219417e2243c8a33144e8cd1aa35c910629264d8678c31662d4af06b93e23c679b2136274498d30d73646494a08f33c5989d1b23142fc6791a1b25a86c94a568324318731a6678932a4164328b32ac2bc5f8cf2e432c568ab166364578bb16e5e8df)
closed_10_102)
set_option maxHeartbeats 8000000 in
private theorem closed_10_104 : ClosedState 10 238 (0x10000000000000000000000100400, 0x8000000000000000000000000007e4000000000000000000000014000) :=
(br 88
(k 7 18 0xe6354d306a99e35cd90d517e4885b8bf0fe5486b8bf1761e45988d14a2b4c106a9a635c5d8c32d42946889d2bc2ccc505499e3146c8d13342bcbd04f9aa294568b316e2ecdf0cf1762fc6b87f0cd1766f8bd2ac37c3288d13233c5689d1563145e9b61be364678bf0b72bcb9)
closed_10_103)
set_option maxHeartbeats 8000000 in
private theorem closed_10_105 : ClosedState 10 238 (0x10000000000000000000000100400, 0x8000000000000000000000000007e0000000000000000000000014000) :=
(br 110
(k 6 16 0x678b719228c33c668a312636cd31aa26c36cb50cf19225ca91ae126608294688b334cbd15619e26436891162224458c517a16e54897182578b9)
closed_10_104)
set_option maxHeartbeats 8000000 in
private theorem closed_10_106 : ClosedState 10 238 (0x8000000000000000000000100400, 0x8000000000000000000000000007f2000a0c000000000000000014000) :=
(br 88
(k 7 20 0x558871a65c8771361a6598b712231c3444d8b31ba6684f88718e344468d3172254cb0159422143e8d918e32cc90dd1963244385919a618618cb2a42e4618cb18e37432cb33141666e8c51aa20427cd309f32c1149515252832cab16e27cb50d111a2e46385f0ee314598c316a4c81e44e86b2e43a8cd0fe19c354629222d4234508c334cbd)
(k 8 20 0xee1aa35c4f8953646586c94a0dd1866c88508233440861899166488cb2e42645c8dd19e19a33c658d70c413e20cd91962287f05291626c4e8cd1ae374950cb132354813141aa5c8cb0a62cc208354d92943b87f13631451942062972264790ce2745096a1560d51e44e8c32e421c4b8670ae3546b9221861ac9916a1963146b942294bd0791b22746289b07519a618d72a41d44f88b1ae172538cd0a917227c6294218a2a4668751ae31c6794a2f432c6289f14e5a9920cb1b2374b918e0992accd1421aa488d71361966485c9461465a81d8570ce354508a71322d4648d719e5e8668d9136629a213e35c26ca116a14215c3f89f244558a50792a42cc678c52f435c952dc13e30c3f8cf3144a86297a13e374d10c51922e43b89b166508688c929cd3))
set_option maxHeartbeats 8000000 in
private theorem closed_10_107 : ClosedState 10 238 (0x8000000000000000000000100400, 0x8000000000000000000000000007f2000a08000000000000000014000) :=
(br 86
(k 6 13 0xd7186638cf14a1b22c4b309b1a26e86e8cf34c10c3648b0e62cc488648b334c5194213630ca90d12d414e33c851b25c8bd)
closed_10_106)
set_option maxHeartbeats 8000000 in
private theorem closed_10_108 : ClosedState 10 238 (0x8000000000000000000000100400, 0x8000000000000000000000000007f2000a00000000000000000014000) :=
(br 87
(k 6 17 0x9b0ea22c3544e97230c598990d31721a62e4cb2c434c6796e1aa3745c9520e22c46297a0b11ac3b89d11e17c258790de20c4586513226cd10cb1a66b8d9)
closed_10_107)
set_option maxHeartbeats 8000000 in
private theorem closed_10_109 : ClosedState 10 238 (0x8000000000000000000000100400, 0x8000000000000000000000000007f2000800000000000000000014000) :=
(br 93
(k 5 13 0x32c628d708b31c19e354489161b42f97217a538a10bd14231c3989f0a21b46795619e354589661aa5a8dd)
closed_10_108)
set_option maxHeartbeats 8000000 in
private theorem closed_10_110 : ClosedState 10 238 (0x8000000000000000000000100400, 0x8000000000000000000000000007f2000000000000000000000014000) :=
(br 95
(k 7 18 0x8d2bc698619662443b8cb0c32a4354629622942f44785f19a22c1f8632e41f4a70c30ae294548cd0fe29c6292a0b930c6b8bd2b432c4a87d14a354548b90b92c46b9561665a8548ab12a26c528d7192314b70b10de2acbb)
closed_10_109)
set_option maxHeartbeats 8000000 in
private theorem closed_10_111 : ClosedState 10 238 (0x8000000000000000000000100400, 0x8000000000000000000000000007f0000000000000000000000014000) :=
(br 109
(k 7 15 0x2ec29c8519a2cc0e6428cb18e5886993a264354648d120434c598910de314368d9176508658b30b617c3a8d92bc324628a11b25284e8a30de2046283514a334a90cf0d92946396e0f2264548d90ca2fc364a52ac364628a31362643348111a30c5d8d113a14a2cca114e2a4ad)
closed_10_110)
set_option maxHeartbeats 8000000 in
private theorem closed_10_112 : ClosedState 10 238 (0x100400, 0x8000000000000000000000000007f0000000000000000000000014000) :=
(br 111
closed_10_111
(k 0 0 0x0))
set_option maxHeartbeats 8000000 in
private theorem closed_10_113 : ClosedState 10 238 (0x10000000000000000000000004400, 0x8000000000000000000000000007e0406060000000000000000110000) :=
(br 104
(k 6 18 0x1620791366f8dd1a62044792a33c37c5e8dd17e204750dd1a632c67881112428a10658dd19a2f48715434ca51922e434cd706786510a438d717234caf)
(k 8 24 0x10a254c91ba1ba29c4a8db1b22accd08912a36c3b8dd13e5285193619e35c458df14e1cc5d8ab1ba254b106f96228ca10a51b236c508dd2441dc338951563745b88914221c4b8d72a419a368cf12a20c648a314e34c35c699120ce34c6b94a32c34cb71ba1621dc2d8911ba32c518b736c34c658dd11e35ca10d71ba2dca92b434c4b8a71b21ba5d8df0d910e224538dd15223cad0dd2c44f97a0ab37c1b45599a2044885f14634c36c5092e27cbf0cb13624c6e8bd19a2c43745e96e2ac35c970449ae2dc498bd12e4f8368950f22ac4f8750e21f4bf0dd1522545188317e22cad1be6084f8ab1b22ec5f8bd0db17e6685e8dd1b65686c8bb32c8d08910614e6688d17a1a61bc6e8428a733433cb71162f4ad06e9764786d8972fc2dcc113e1762c44f8db35c6c95e1b23042044a83d13a36cd717e1bc2c45f89d08e2a4679be2f4578518d717e4b86f8931b65b8324df19e2c46d86f16e24c4d94e374b9))
set_option maxHeartbeats 8000000 in
private theorem closed_10_114 : ClosedState 10 238 (0x10000000000000000000000004400, 0x8000000000000000000000000007e0406040000000000000000110000) :=
(br 89
(k 6 12 0x1a62ec4886d12e3643646994e13623c4b8a70ca1b62b44537c32c2c4df28415a408870892f433c8d2bc2845797e0cb34cd1)
closed_10_113)
set_option maxHeartbeats 8000000 in
private theorem closed_10_115 : ClosedState 10 238 (0x10000000000000000000000004400, 0x8000000000000000000000000007e0406000000000000000000110000) :=
(br 90
(k 5 15 0x1823646f8bd1263445386b8d11764e8a11a61a2528548a71b2344b91ba1be598db)
closed_10_114)
set_option maxHeartbeats 8000000 in
private theorem closed_10_116 : ClosedState 10 238 (0x10000000000000000000000004400, 0x8000000000000000000000000007e0006000000000000000000110000) :=
(br 106
(k 6 23 0x498950b219c488830e63646b89f13633cdf15a13a2f46c8df3042fccd11a1726583b8d91963045e8dd14a698678b915a304658d72a4274478971be2fc609660a737c668d91662946e8d32d42d45489316233cb7)
closed_10_115)
set_option maxHeartbeats 8000000 in
private theorem closed_10_117 : ClosedState 10 238 (0x10000000000000000000000004400, 0x8000000000000000000000000007c0006000000000000000000110000) :=
(br 113
(k 5 13 0xaf1622946b8d134c6c8578d11b65a8bd17e1a6374bb17216e2545e8679262944e8d31b2354c1)
closed_10_116)
set_option maxHeartbeats 8000000 in
private theorem closed_10_118 : ClosedState 10 238 (0x10000000000000000000000004400, 0x8000000000000000000000000007c0004000000000000000000110000) :=
(br 97
(k 6 16 0x3546b8608bd27cd915a2fc13c2d86718233c6d99a19a304910d919a354a31a21aa3046b8cf34c2f4568b30ee3046795e1a63045996e15e2f46685694e2dcbb1c60af3041dcd51662e4b5)
closed_10_117)
set_option maxHeartbeats 8000000 in
private theorem closed_10_119 : ClosedState 10 238 (0x10000000000000000000000004400, 0x8000000000000000000000000007c0000000000000000000000110000) :=
(br 98
(k 7 23 0x932fc6b9822e46e85c8a71ba4b8cf0bb1ba33c5c8a327435c6196a32428cdb13e11a36c448b912e2ec669b21ae3746d8cf16e2ec2dccd12e1764c94a10625c4e87713e33c4d8c31ba7182fca3196508bd0cb2cc688668a716e33c6c95a1b26a8408b91062cc4f8d117a364af)
closed_10_118)
set_option maxHeartbeats 8000000 in
private theorem closed_10_120 : ClosedState 10 238 (0x20000000000000000000000004400, 0x8000000000000000000000000007d0006800000000000000002110000) :=
(br 94
(k 6 18 0xd90df1b23744e89f146488c119e1be2446e8d92bc6486c8c91f43644189f26c16e6f9721a21ec4989d1062e45589b35c27c518b50a32dc608dd29435c244ab16628c5a8c91ba5d84d8b715e35c6f8a51722d4c7)
(k 8 24 0x6e8d636c519a233c670a3166698264508cf344790b52541e4538fa1a61e4a504a96e36c508cf1562b46a9ae1b234c8309112e1f44a88d1aa4f86f8cf1a63549d0558d712a688dd1220d134c711660d52d4598791564087511a19e4f8db1b2578568699a22a4678db16a63820c3a8ad2546b89313e374638db1565c8508d51722b4478cf1a629c3545a8a715a23c950c719e3c84a8d10f216c6388f1661d4518831aa578df30431c6b8d516e1824b86990a15a5188f0b7364488698951aa36c488d72a4364ab0d907e3545c8d318e1dc488cf2d435ca51ba648688a115a2546386c91a1a66486798213e2dca50df1a631cb932c1b26f88d10624c558c91ba2742646f96a1923646e94e1ba0fc6c95e1ba548cf0b71463246789d14a2b4d70cf1ae2a46e96612633cc11b65886f8b515a31c448db1420db354ab0de16a37c638d509925c3b87512a2acb90b51be58847992374bb))
set_option maxHeartbeats 8000000 in
private theorem closed_10_121 : ClosedState 10 238 (0x20000000000000000000000004400, 0x8000000000000000000000000007d0006000000000000000002110000) :=
(br 95
(k 6 14 0xdd146568d712a34c588cf095304284648dd29433c498a515a2ec638af1b65a8df05595e24c508d70df32c6e8c92e43646b87d11a31c578550c62d4bd)
closed_10_120)
set_option maxHeartbeats 8000000 in
private theorem closed_10_122 : ClosedState 10 238 (0x20000000000000000000000004400, 0x8000000000000000000000000007d0004000000000000000002110000) :=
(br 97
(k 6 12 0x14a2745e84f11e33c3745c89d16a25432c790b715e589be1923044e8b51b6638578df16a31c338d51ae2e43b8c92a43045c86f1ba2f4bb)
closed_10_121)
set_option maxHeartbeats 8000000 in
private theorem closed_10_123 : ClosedState 10 238 (0x20000000000000000000000004400, 0x8000000000000000000000000007d0000000000000000000002110000) :=
(br 98
(k 7 24 0x354d30590c6204c10a321435c52881132344468850fa13c3b8f20ab3646093a1ae2fc5b89d25435c4d8852b45e84a9661b21dc698cf2d428c4f8bf1ae1822dc5694a2f435c9d31c2ac5a8c91b234c6e8951ae54834c9718e5c8558b7172374bb0698fa2e46b9621a63041ecc7176658c3)
closed_10_122)
set_option maxHeartbeats 8000000 in
private theorem closed_10_124 : ClosedState 10 238 (0x8000000000000000000000004400, 0x8000000000000000000000000007f0000f80000000000000002110000) :=
(br 90
(k 6 15 0xcb14227c4d8a71262946784e8d12c41ba619321a219c6e8c52a4344549aa0f6294538cf18a32cc90dd1322b4418d7156354538b31a2578db)
(k 8 20 0x2544c877102284284c719a36c6a8638688c71b66588f091364678992ac3541e46b88b0823543d8771a61226586c90231c36c698c9284c529437436c36c7b0ae11468992354558671ae1b23546b9861b63146799a548658db1b2538688dd0dd31c6b8c304e9b62146b8dd18e16c458d132433cd30d91a22aca10648d333c36c6c8d32946398a0cf3246d8c32a4ad06d93232c4a8698d712a688688cb156254619020cb3246a8dd2a434c4b8dd1ae2544598a1a635c6e95a364af0538d11b2254629ba1e46384a8c730c488cd0c32ac698508cd10e27c6e86f1563446c9aa1562546d8d318a1dc2f8c32641a236cc91322ac398d90d51bc618c71a64e82ac450811d4669521161f42d8511b23546386f0db192508d3294b10cd0a91b2528751ba35c30c3a8cb1ba1b65294234c4884e8d915634c6384d9aa5886c93214a34c6e8d50a51365886a89b1624c98a1ba314698cf1522646b85b1b25686a8db2bcb3))
set_option maxHeartbeats 8000000 in
private theorem closed_10_125 : ClosedState 10 238 (0x8000000000000000000000004400, 0x8000000000000000000000000007f0000f00000000000000002110000) :=
(br 91
(k 5 9 0xdb16215e34cdd09b33c4b86994a31c55835c9b1ba2ac538a912e244b3)
closed_10_124)
set_option maxHeartbeats 8000000 in
private theorem closed_10_126 : ClosedState 10 238 (0x8000000000000000000000004400, 0x8000000000000000000000000007f0000e00000000000000002110000) :=
(br 92
(k 7 19 0x1161ecc90a330c488b31563540ee4585f166274638a72c42c455897334354348cb0de2ac619421ba354668791561962acb1186196678d114e4f8658d31562cc6c8d50c91a65894a19a548528b319a27c5585d1aa29cb50c51a630c0d8d114e2cc29cb126430c2d87b11e2a4668ab1a22744c8b12542bc698a90b631c6c8a719e344558952dc18c4c8cf156364ad)
closed_10_125)
set_option maxHeartbeats 8000000 in
private theorem closed_10_127 : ClosedState 10 238 (0x8000000000000000000000004400, 0x8000000000000000000000000007f0000c00000000000000002110000) :=
(br 93
(k 6 18 0xd118a31c388b719e36c5686a94a2c43785087711e648698730ee284378a32e431c6b8b929c294629962cc5a8dd)
closed_10_126)
set_option maxHeartbeats 8000000 in
private theorem closed_10_128 : ClosedState 10 238 (0x8000000000000000000000004400, 0x8000000000000000000000000007f0000800000000000000002110000) :=
(br 94
(k 7 23 0x344971961bc418ab1a630c344990831865c8688b93542645c9660b91ec4a8971a217c598d524433c5986f1925d84b8910de32c558bb16634c3986a9725086787309a3646286796622c51853972568628651a62ec678530ab2b4498a11325286a8871921ac2285715a2646b95218633c4999a1aa30c59899152166508bb1261a2538688ea5a8488a91b2194314b914e2ccb70c31963246c98e1863145985c9422d4538cd1962a4b1)
closed_10_127)
set_option maxHeartbeats 8000000 in
private theorem closed_10_129 : ClosedState 10 238 (0x8000000000000000000000004400, 0x8000000000000000000000000007f0000000000000000000002110000) :=
(br 95
(k 6 15 0x354558b3244354598852f43245995a1aa2ac498c30f24a86994a1262b4558b31465d83c8af1565486a8c710e0c44a8d31521dc5989b14a5882f8c714a658598c72d42ec3645895630c1f8a70b12dc668a916a23cb9)
closed_10_128)
set_option maxHeartbeats 8000000 in
private theorem closed_10_130 : ClosedState 10 238 (0x4400, 0x8000000000000000000000000007f0000000000000000000002110000) :=
(br 111
closed_10_129
(k 0 0 0x0))
set_option maxHeartbeats 8000000 in
private theorem closed_10_131 : ClosedState 10 238 (0x20000000000000000000000000500, 0x8000000000000000000000000007c0016400000000000000000114000) :=
(br 93
(k 5 12 0x1b231c408b112a1825b89f0b92ac2acdf0b714e23c5a8d30a22545589f1666a8dd)
(k 8 20 0x2d4df1b2284670cf1e43546d93a0df1ba5b84896a29c6786893e698244a11b212c3c8751b65486f8d91a613c4f95622c2b42b4d50d52dc3c8ab0a712a2945b9a236c6c95e0d137c699061aa1d4488a51b611a244598d51063843a95e23c122578931a22cc5388f2dc2bca91be6082dcb51822346c8a510634c4f8db1c26386f8a91b234c2b4d50ad182344a513e2dc294568d32accb0b71b62bc558d31c233c6e8498af1b236cb50e115a31c3494218e1fc6f94a5f8708af1aa1a23646a96e1c2528578d32ac6d8cf35c28c4e8df1ba1466886c95633c2fc4989114a1cc3b87b19e25c4c96a089106688d92bc364a90d91a6294238a30ee2a4cb04b99e24c5989d1be2b4c10bf36cb106b15a24c5288314e31c34cd70c71d42d46397e1424f8509b615e22c5a95618e2fc6a8ad1a66586f8c71a635c6e9521be2643a88d13a36c6e8d115a32cb10af384b9))
set_option maxHeartbeats 8000000 in
private theorem closed_10_132 : ClosedState 10 238 (0x20000000000000000000000000500, 0x8000000000000000000000000007c0016000000000000000000114000) :=
(br 94
(k 7 16 0x354d919e14a6f89d08e1b237c6a96a1ba384b70569be5585b83447937c6c95e1be364658a30ea2d4679521ba2547096215e2d4708d91ba5d8508cf15e384c70790df2bc2ac4f17626c6389913a2c45f8cf05e1f4d705788b18e6f8d71622a4b9)
closed_10_131)
set_option maxHeartbeats 8000000 in
private theorem closed_10_133 : ClosedState 10 238 (0x20000000000000000000000000500, 0x8000000000000000000000000007c0014000000000000000000114000) :=
(br 97
(k 6 12 0x3745c9be36c36cc70db2d437c5a8c112236caf0d51ae36ca90df13a284688911725885a8dd13e36c5f8d718e354b71c21aa15c5a89f16e374bb)
closed_10_132)
set_option maxHeartbeats 8000000 in
private theorem closed_10_134 : ClosedState 10 238 (0x20000000000000000000000000500, 0x8000000000000000000000000007c0010000000000000000000114000) :=
(br 98
(k 7 27 0x28c6087d1021b24a8991aa26c17e1b8d5294294d305f9b21946889b1a64f8518c10b22045f8c21465087506f13a33c4f92e1363048f0bf13616c4a87912e4685f8cf2d43645989f12e294638ad2dc6e817e6c8b5124ab0dd1ae548698c11521d4568ab1ba6584b89f17e3746b9621a631cb90b91022ac608b71ba5d8c3)
closed_10_133)
set_option maxHeartbeats 8000000 in
private theorem closed_10_135 : ClosedState 10 238 (0x20000000000000000000000000500, 0x8000000000000000000000000007c0000000000000000000000114000) :=
(br 100
(k 6 20 0xcb12628c5b8bd1222945f8d50a118a24c6d8d51ba25cd913e1822445b87315a14c528d731c6186c8a718e27c8b1562e46886c8cf18e2f45186c92a2c46d96a16e36c5c87517a314618ab1ba5d83149f16a354d3)
closed_10_134)
set_option maxHeartbeats 8000000 in
private theorem closed_10_136 : ClosedState 10 238 (0x8000000000000000000000000500, 0x8000000000000000000000000007e0000d80000001000000000114000) :=
(br 105
(k 6 16 0x3146889f14e2ec678489661ba5685d8d118a30c6e9421461d43986f0fa254628e113e2b4688c32c42cc428af16233ca50e11a22c4379961a2334618cf1b6374658659662b4ab)
(k 8 21 0x19a2846e8339662444a89f14619227c6e8db2d436c528dd0931ba4e8cf12a28c6695222c27c508db1ba5d86c8a919a354508db16661827ca51ba2d428c910d91b64a820c9d2a4192459762cc6698a0ce1864e8a71c22ecd70b5176384498a3106314318990911ae3346e952364d105d88b1ba3349318e36436c6b88116a2a4599961b2334c32ac1522ec6d8e119e2ac598b519a428708c919a508398a31162ac468b31a2254d903a8bb1ba35c488ce22ca508b1862ccc52b432c1c2678cb14a3985b0cb0f6374598811d42f88b0c919e5486e9762546b8d50c90f62a44a8d51ae2d4d104c9a232c3a8db1ba5586e9861a217c458b3176254c51b2578338c71c21226a86c8a318e29c6a9a219a5486c8af1aa2cc6e9561562a46c8b332c28c599760af36c6e8a91a21f41eccb13e2ecc90cb1ba6181d4af314b1))
set_option maxHeartbeats 8000000 in
private theorem closed_10_137 : ClosedState 10 238 (0x8000000000000000000000000500, 0x8000000000000000000000000007e0000d00000001000000000114000) :=
(br 91
(k 6 18 0x638b31c21c24f85991a176344910b319e5686e8b31c258833c672d433c6b94a10a284db0931ba36c529561c236c6b8cf2a428c468971ae5786b8b330c334698b12541ae408cf18e2945998a11633c688db0d72a4d9)
closed_10_136)
set_option maxHeartbeats 8000000 in
private theorem closed_10_138 : ClosedState 10 238 (0x8000000000000000000000000500, 0x8000000000000000000000000007e0000c00000001000000000114000) :=
(br 92
(k 7 19 0x57877146244384951620bb214c313e13e3445189d16a31c589962cc1ac368dd1662544889f14e508588a107a1aa2c49109f1964a9b213a5285d8a32a41325788b2ac344538e119e364528ab1665b85d88b14a31c6e8b115630c518950e1364ad19a166374628cf12a3345d8ad1861862eca1196294d3)
closed_10_137)
set_option maxHeartbeats 8000000 in
private theorem closed_10_139 : ClosedState 10 238 (0x8000000000000000000000000500, 0x8000000000000000000000000007e0000800000001000000000114000) :=
(br 94
(k 7 19 0xa30a6194708c31763542e46a8d11764a8618a31c23444a8d52441eca50e114e15c5c8c31aa0ae5294218a34426468892324658a135c2445d8c31ae354ab0a11562cc538e117215e4696e0f614c6198e1921b4638cf1a21465c8ab0cf1c22ac5392a35cad0619a66687086f1662b4618c50cd1c2508a90c332c354bb2c412630c5193a2bcb5)
closed_10_138)
set_option maxHeartbeats 8000000 in
private theorem closed_10_140 : ClosedState 10 238 (0x8000000000000000000000000500, 0x8000000000000000000000000007e0000000000001000000000114000) :=
(br 95
(k 7 19 0x469a22546d87115e0d24e8468c90f62d42f92234c34ca51660db24c658b32ac3246386314634cad0a5156384294558ea334a90d31661d46496215236c478c91aa61861861956186498c91aa2c4599b20d236c1c8a918a3446496e0c918c3b8b118614e558a908b2dc2c49519613a528b519a31cb9)
closed_10_139)
set_option maxHeartbeats 8000000 in
private theorem closed_10_141 : ClosedState 10 238 (0x10000000000000000000000000500, 0x8000000000000000000000000007e8000c60000001000000000114000) :=
(br 88
(k 6 20 0x831261744286d3346988914a2544f84f8931866086e8cf14a5b84f8dd2ec2bca70a318235ca90ad14e3746b9561a66a8b906b892284668a717230cd9)
(k 8 24 0x6789f1b63643346c94a1964488b11e35c25c4f8cf1ae16c3f8a33142946e86d99a27c488a318a5b8364a512e29c4e82b48b14a2744091215a364458d219a3689f1ba5d81ae4d893192678cb10622c518698cf0ca324658891764f86792e23c25ccd0892dc6e9821421762944a8ad1b633c4398a23c6e86e8db3348d05f0921d4364a10c52ec5b86c8c1234668db30c196568c116e1b2334c31ae6a832c4489b15a29cd918223c5b8609aa1bc6e9720d3116678dd12628c5b8970dd3042dc609aa16e25cdb0bb0de374b90b71461fc4b8b92846b9520cb3643f8bb15a2dc6a81b2678cb2b46a8b71822a45d88d334334c31ae374ab0cd34419e3746d9a609d2b44488314e21c4c88d1362eccd0d306732c6b85312e374b71463145c84d8990a32dc658711ba608669561ae314518b919e688698b718a3346d986364af))
set_option maxHeartbeats 8000000 in
private theorem closed_10_142 : ClosedState 10 238 (0x10000000000000000000000000500, 0x8000000000000000000000000007e8000c40000001000000000114000) :=
(br 89
(k 6 16 0x1b232ccf0ea2445189718a1ba34c3b8ad3045388f0568dd34cb70d92ac6184a85d16225c609aa10228c468c118613caf)
closed_10_141)
set_option maxHeartbeats 8000000 in
private theorem closed_10_143 : ClosedState 10 238 (0x10000000000000000000000000500, 0x8000000000000000000000000007e8000c00000001000000000114000) :=
(br 90
(k 5 19 0x2ac6a8b70ee34c548930d53443545b8c12c4528a118a1262ac991721423145c9861865785d8d32cc6e8db)
closed_10_142)
set_option maxHeartbeats 8000000 in
private theorem closed_10_144 : ClosedState 10 238 (0x10000000000000000000000000500, 0x8000000000000000000000000007e8000800000001000000000114000) :=
(br 94
(k 6 18 0x1822ccb71aa21c6c82ecc11aa2ac6e93e29c2cc2889b14e3746892e1b234c9d14219634ccd17211a21c538538872b4a90c11aa34cc30dd1b62cc628d91a226c4e8a7172578578bb2c42ec5b8a71ba36cb5)
closed_10_143)
set_option maxHeartbeats 8000000 in
private theorem closed_10_145 : ClosedState 10 238 (0x10000000000000000000000000500, 0x8000000000000000000000000007e8000000000001000000000114000) :=
(br 95
(k 6 21 0x2f4d318627c688c519e28c478c91660ce448569762ac6d8448ab17628ca904998a33c22881176224598c911a24433c8b0388c91764993e2a4234ab08526c479820ba2a44589b14621c688db14e578698c1176658b9)
closed_10_144)
set_option maxHeartbeats 8000000 in
private theorem closed_10_146 : ClosedState 10 238 (0x500, 0x8000000000000000000000000007e8000000000001000000000114000) :=
(br 112
closed_10_145
(k 0 0 0x0))
set_option maxHeartbeats 8000000 in
private theorem closed_10_147 : ClosedState 10 238 (0x20000000000000000000000000400, 0x8000000000000000000000000007c003f800000000000000000114100) :=
(br 94
(k 7 17 0xd92bc3649513e24c37cb10e11ba5d833cdf1b25a8154d716a1f4679320b53646f9460d716e6c9361c22ec6788927437ca10d90d516a6f8b10d91aa2246895e1f4142244df35c4f835cdf1aa4e9560df35c6e8990ab1c21ec3986b2dc688689461be4a89b06e9b24f86893a284a50df0e12dc5087b14a35c679520d537cb9)
(k 8 21 0x1a26f8d306f8cf2b4528d30df1a62844b9223742943d89912e3646a9461a24a8db2d46b8264d31be1e46c8d50d135c5386792a36cb302cc449a2264468a9067374678d534c6f836c5490a538518671122a46a8b515a36c559b20d70f26886c9aa1cc678d31c23744b8689461be4a9261be3646982146f9ae2b46e9a21a2354a527cb701566f8a52bc6b9a21ae2b46f8b512a1dc4488d12e5b86c9ba33c37c698b519e4c82bcd11c2264398ad1b21b26b94e1a219e7086712e294398d72843646f8cf2cc3646e95236cb10850d72bc3a88303b95e1ec4588325435c4a87b0d620c708a51cc2bc5b8b30e64886b8d512a2345b86b962294418d125c374930d31aa5a89b0d327437ca913e1be508db2e40d7364990ad1c235ca90db2d44e8b112a37c2ac588751323846d9721be4f8a10d51b65986a946374bb))
set_option maxHeartbeats 8000000 in
private theorem closed_10_148 : ClosedState 10 238 (0x20000000000000000000000000400, 0x8000000000000000000000000007c0037800000000000000000114100) :=
(br 99
(k 6 14 0x3389d16a2dc5c8d30d316a1ac5694a172548698a317236c678831b257834c529b24686b85d146194698b922c1b65c97616a35c2d46b8df0fa294a11725e8e1)
closed_10_147)
set_option maxHeartbeats 8000000 in
private theorem closed_10_149 : ClosedState 10 238 (0x20000000000000000000000000400, 0x8000000000000000000000000007c0037000000000000000000114100) :=
(br 95
(k 7 18 0x792dc338dd14e6c8e10e11b633cb50b52c43d8d70ab37c1c2498af25433c6b89528434c4893a0b12bc498b7142384b90d718e18e488a117228c3e8dd0df2d41726f92a0f235c5a96e33c7097a1ba34c6b8811622e437cab1b6284a5)
closed_10_148)
set_option maxHeartbeats 8000000 in
private theorem closed_10_150 : ClosedState 10 238 (0x20000000000000000000000000400, 0x8000000000000000000000000007c0036000000000000000000114100) :=
(br 96
(k 7 22 0x5a8a312a4896e20c638cf0ea11a6d8b915a0b318e274568a524c6c8db2fc354488a50f636c5c86d97e508384cf16e244688a113236c8f0991aa5385c8e10639225b8a50ea36c36c6792e2fc6c95e16e2944d8a31062845c8d31aa5485c8bf16e5d83a88315a31c6784194619e508bb2f41b63e8e11a62ec398a310624c4b87513229c598bd15a588df)
closed_10_149)
set_option maxHeartbeats 8000000 in
private theorem closed_10_151 : ClosedState 10 238 (0x20000000000000000000000000400, 0x8000000000000000000000000007c0034000000000000000000114100) :=
(br 97
(k 7 19 0x1022442c87537c37cd70ce18e6d8244459be31c7914e1be33c6386712236c6b9521b635cb706e9be29c678d72c40fa2cc3a8f217c6a8cf1be36c638dd2bc1726f8d114229c528db17a4f82d46e86713e2e46a9be558578cf38414e6a8e117a35c4485e94217a2d4950d72e42545088313a35cb11b6374bb035cbd37cbf)
closed_10_150)
set_option maxHeartbeats 8000000 in
private theorem closed_10_152 : ClosedState 10 238 (0x20000000000000000000000000400, 0x8000000000000000000000000007c0030000000000000000000114100) :=
(br 98
(k 8 23 0x2fc3846b99e23c35c990d318225c478ea1325986b8fa1c233c8109913a2848d0ad10625c7088f0ea35c5a93635435c5f8c115a2647083a8bf25c3b834c7f1b220c4b942354a50930c116a6c88513631cb705f9b23443286c95a2844b8d3132354428b727c34c6b8b52ac364428a313a2b42688317e35c508d515634cbb08311a344558e10b713e2acbb14228c4285293a33c2849b2f42d4698d72a4364dd0c116e27c6e8bd2e416e708a507d10a698dd172588c3)
closed_10_151)
set_option maxHeartbeats 8000000 in
private theorem closed_10_153 : ClosedState 10 238 (0x20000000000000000000000000400, 0x8000000000000000000000000007c0020000000000000000000114100) :=
(br 100
(k 7 16 0x1b25b8930b712e4d88f13e1aa5288b06e9b234c3688f13e354a30284d119e2d46d95a11e5b98e11a1a64d8b913a1f44f8c711e284a70568b70c614c468a73644f87b11e5f86786394216a2145f91e1d4318348c71a62fca71aa08f24c3e8d91aa2fcb73041ae638dd17e2a4c30b511e31c27c4696e2fc6e9760b73646389313a23c678558611ba4885b94618e2dc3e88b26c33cb508b27c5c85b976344bd)
closed_10_152)
set_option maxHeartbeats 8000000 in
private theorem closed_10_154 : ClosedState 10 238 (0x20000000000000000000000000400, 0x8000000000000000000000000007c0000000000000000000000114100) :=
(br 101
(k 7 21 0x568d11aa6c8d31be2841ba6c8d3142448990d91922dc9517a15e2b46a9461b22ac6d8d32a425c6a8d316e34437c6c95e2a437cbf2943746c8db1a219c558ad0ab29c5089917a1222a49516e33cb118619e36c468a51862f46f9820b114230c4f9be354578c117a2a4569721aa364698c917a374bb0518be114568bd15223c5d8c11ba2dc6798a18225c5c8d317e37c2f4608b91a25283591a2dc6d8bb0d314a2bc6091629cc7)
closed_10_153)
set_option maxHeartbeats 8000000 in
private theorem closed_10_155 : ClosedState 10 238 (0x10000000000000000000000000400, 0x8000000000000000000000000007e0407d00000000000000000114100) :=
(br 91
(k 7 20 0x1a42988f0ab2b46b8d312e3742b4558dd2242b8428dd32433c6b86995a19a6e94a0cf3346f8c914e15c6e9360d32a44894217629c6e93e1b65a8a306f865116244518d22d42985717635c4f89b24c35c6e85699e194548932c43745889b0891b6568c91460ccb3)
(k 8 20 0xcf19628c6b86886788f27c5186b9525d8dd0cf1ba28c658658dd27c6b88f11604b33c658dd2ec33c33ccd10e32c34cbb1ae5285d8cb1ba334374a91164495a085196364698db2b41ae568cb1264485f12e374a70531b61dc6686d88a23444850952112274548db176528d71260cb152678bb1ae648678a51ae324d10df1764f8dd2ac1ae5281947509222c6d95a1a221c34cad20c488a70689be19e698911b635ca902046d99e32cad2346e84e8a91ae4d8374cb0a914e21c418cb132344ad11e26ccd0d319a22c6b946364af05d8873346c89f1a622421cdf0d91b62bc6e95615e3742b8d919e528519ae0ae35ca10df29cb10d91a63744b85684513625cdf06599e18c6e897126324689420df33c6e9560cf284498d91a2254438dd2c41626f895112374a70568db294448678a70ca1a45d83320432c8d0be364688912bcb306b8da37c4985f1421765285d92e15625ca715e34c37cb31ba36cb5))
set_option maxHeartbeats 8000000 in
private theorem closed_10_156 : ClosedState 10 238 (0x10000000000000000000000000400, 0x8000000000000000000000000007e0407c00000000000000000114100) :=
(br 92
(k 6 23 0x1966c84c88d11e274598a319232c2b45192a294df1b635c09d214df1b235caf0df1b236cb10891ae344970cb1b633c469423745b8930d926c2241986f8c91ae5686f96226c3a8dd29c37c6c8a71b6374b5)
closed_10_155)
set_option maxHeartbeats 8000000 in
private theorem closed_10_157 : ClosedState 10 238 (0x10000000000000000000000000400, 0x8000000000000000000000000007e0007c00000000000000000114100) :=
(br 106
(k 6 14 0x698d913e23c4989b1a235c6f8970df1a65a817c6e9a61e45a89713e35cb70df1b232c4789716a2dc6b9720ad0f2248a10962dc5a8df0df2c4b3)
closed_10_156)
set_option maxHeartbeats 8000000 in
private theorem closed_10_158 : ClosedState 10 238 (0x10000000000000000000000000400, 0x8000000000000000000000000007e0007800000000000000000114100) :=
(br 94
(k 7 19 0x6c86d94e294508b31221be4b86f8cb0df3549d0599123646d85314a1946f9a61be34cd1037c9d32c698891b22ac6d8dd2344d8598a71ba5d8448dd16e21c4d8a72a4344438b71aa23c6d8dd0df2a437ca72b42b44b8b71363742b4a11aa4f82246d8d134c6685c91a26c4f8d92bc1a6688a713e2545b8a11ba36cb50599be2bc5c89b1263644f8dd14e36cb1)
closed_10_157)
set_option maxHeartbeats 8000000 in
private theorem closed_10_159 : ClosedState 10 238 (0x10000000000000000000000000400, 0x8000000000000000000000000007e0007000000000000000000114100) :=
(br 95
(k 7 19 0x15a698c90f2678d113e28c24c8909f2ec19e4a8911b62b4448c910227c5d94e0d333c408bb0de36c6f8d71a2548669560a737cb90931a625c3a8ad1922e4548ab0932244f8db2f413637cd30b624c24cbb152244449621422b45483288f11224c689222ec518c92cc3544f8d316636c5c8b12d42246886d97a1bc588449562046986896628caf)
closed_10_158)
set_option maxHeartbeats 8000000 in
private theorem closed_10_160 : ClosedState 10 238 (0x10000000000000000000000000400, 0x8000000000000000000000000007e0006000000000000000000114100) :=
(br 96
(k 7 22 0x2945883b932354468971a613a354294cf0e22245d93e10a5b85b96a24c2dcb91ba16e598598b50cf2c416a4993e2e46597e16e2e46e8d70d72fca905d99e2946489d16620c4f8b51ba558458751722fc214ab14a27c5a8d92b435c468ad16a3745f8b31b25784a85b9362b4478dd1961965599a0ad1b22ac5b8bb27c6a8b116a334374af1365e8df)
closed_10_159)
set_option maxHeartbeats 8000000 in
private theorem closed_10_161 : ClosedState 10 238 (0x10000000000000000000000000400, 0x8000000000000000000000000007e0004000000000000000000114100) :=
(br 97
(k 7 22 0x33c3f8b71ae0d515a32c5b88f1b64a8d133419a659b20db334699222cc2dcc10c116e2fc569720db35c5b8bf1aa518398d71b22e44e899146166488bf2c43346d8d10fe2c43b8b315a2fc8d04e99a3043f8791922c4438771023444f8d717e558668d91022dc4f9760a310e344ad1962dc668bf1663646d95e1b21b2598ab10a34c5c8b117636cb50790e6144448d918234c4f86095e2ec2fc3196a2e4bd)
closed_10_160)
set_option maxHeartbeats 8000000 in
private theorem closed_10_162 : ClosedState 10 238 (0x10000000000000000000000000400, 0x8000000000000000000000000007e0000000000000000000000114100) :=
(br 98
(k 7 22 0x17635c9914e16e4d8608cd1025784d8bf1864885d8a717220c4989916e4b821c6b8dd2ec538af2740ae274c11862e45d9460af11a26c4889d196194588329766093e34419e608cd1462642ec518892dc6b820c499824f89b1a22c4a50a328432c519b60cd1762444e9121965186694a14cad03189316e26c588dd304b30853546483f86088914a3545093e25c668db14e14e30cb30d72e4568c93642fc498bb1662c4688b91ba36c6196a0d5364bd)
closed_10_161)
set_option maxHeartbeats 8000000 in
private theorem closed_10_163 : ClosedState 10 238 (0x8000000000000000000000000400, 0x8000000000000000000000000007f0200fe0000000000000000114100) :=
(br 88
(k 7 20 0x6c8c910e254dd15a36c638324dd1a236c9f0dd18e334a30d125c3644f8870f228c3789118e4e8568db18e618538a10e615c4387d0be14c638db18655831c559a230c6d9320dd14e6488112a34455899186364af050956344648951ba26c6c9aa12e3443d8a318e62832c5588a0f23a8cd2a432c4d8c512a36c36c6295a1b2354648c5284a5)
(k 8 19 0x6b916274408cb12236c3c86f0c7284668d50671161d44e8851021c43e8d7068926508cb1b65386d8d51ba33c6885b1061d43c86a8cf1ba6286d8cf1aa6185092219e354cd1ae5486b8458790d532432c6789527c6686c98e196324a1314a50d51ae13a19a4a8a115235ccb0d730c354a52ac36c6c88d1220db1861f475116374204cd3243746d8c315617c469420cf1321d44085712228c639b6374558d729413231c9b1ae32422ca51b2628274c91b630ca92b413e33c689922540ea22cc91564c8688cb20410233cdb1aa4686d94a0ea35c6e95206899e2746e992568648db30c1923746b8d52a44f8a31a217c4598a364af))
set_option maxHeartbeats 8000000 in
private theorem closed_10_164 : ClosedState 10 238 (0x8000000000000000000000000400, 0x8000000000000000000000000007f0200fc0000000000000000114100) :=
(br 89
(k 7 16 0xcd13a152364a511a28c4b8dd1ae1ae19a618a30ea2341e4cb1ba1b6529421863642b88d1524886d8d926435c6c8d511a4d82ac658a7186374cd12e31c6c8d513258830c678f22744b8dd162354c50850dd2845589319e1ba5489111a2642d8d71b25681d4a91b6364af)
closed_10_163)
set_option maxHeartbeats 8000000 in
private theorem closed_10_165 : ClosedState 10 238 (0x8000000000000000000000000400, 0x8000000000000000000000000007f0200f80000000000000000114100) :=
(br 90
(k 7 15 0x1a24986190a1221d4b30911666581aa33ccd0ce2947909254835cc31a227c6589914a5086589118e2cc4e8a11ae17ca70658933444c8a910a55834467992264568751ba2cc2f95e19e1a26685f14227c4c8d72543742885f1922944f8d118e14627c9d13235432c68956588db)
closed_10_164)
set_option maxHeartbeats 8000000 in
private theorem closed_10_166 : ClosedState 10 238 (0x8000000000000000000000000400, 0x8000000000000000000000000007f0200f00000000000000000114100) :=
(br 91
(k 7 17 0x588c512a30c19a6485b11a344498d73743245185b0fa1bc5a88d186638db0629921a4498a319a344970648db19a4d8931b2678408db1ba538648b11b63346c8c31ae548628568c53645a8a91ba5281e46b9020ec3288d12e2842b8c719e374b30b318e35cab)
closed_10_165)
set_option maxHeartbeats 8000000 in
private theorem closed_10_167 : ClosedState 10 238 (0x8000000000000000000000000400, 0x8000000000000000000000000007f0000f00000000000000000114100) :=
(br 105
(k 6 15 0x1a23744c8911aa29c56822cc513e2dc668c31022b4689620cd3446d8991ba354ab0c51ba5082bcdb156284568b71ae374679660d53145b89319e528558a70ca25c578c914a35ccb)
closed_10_166)
set_option maxHeartbeats 8000000 in
private theorem closed_10_168 : ClosedState 10 238 (0x8000000000000000000000000400, 0x8000000000000000000000000007f0000e00000000000000000114100) :=
(br 92
(k 8 23 0x3441a26493a34c518911b2354668368dd19e3646a8679863449f08b19a374688d50cb12e488629861a232c9f1b25886a88d0d6274698d10d51965892a18634c34c619624c815e6a99e3643c88710212a1acb11ba19a244419325586a8c30d918a4f8c92842c425ccd12230c30c6a942598164689622ac2f8b312a1a24f8cf0b3192668d92dc186648dd106204468c516632c6c8cd31c3246789d1563641dc258971a63645b9620d93745b8d519e4f8558d31462dc952941a6688cf106374558b319a3643649f0c9284374668d92dc6394e0a719e3c89d0262bc489520d51e45789d18a3744f8c914619e6186a9422945496a1461cc5b8d30c633c558c30c320c4c86794a2a4ad)
closed_10_167)
set_option maxHeartbeats 8000000 in
private theorem closed_10_169 : ClosedState 10 238 (0x8000000000000000000000000400, 0x8000000000000000000000000007f0000c00000000000000000114100) :=
(br 93
(k 7 18 0xb735c699a23145286a9520510da17c61926214910c514a23cc90db11e2ac2f86d28433ccb1460c922c5789113e0af3546192a2a4508ab14a28c569721b634c2f8ab1422a4638ad19635c5b94e1aa1425c8c30de1a2558ad2c45986a8cf0de5a8dd)
closed_10_168)
set_option maxHeartbeats 8000000 in
private theorem closed_10 : ClosedState 10 238 (0x400, 0x800000000000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
closed_10_3
(br 88
closed_10_8
(br 111
(k 8 21 0x1b21c44e89515e30c2dca11ae2fc698cb1c61c61643789314228c4c89f1b65a8244599862fc6c8b719a36ca91761a630c718c70f236434c618e328454834ca11222646d93a5686c87b07192a4886b8d91c4498a91a6264122618a916e25c5287312634c4c8b30d6334a114e2b4bd06511e1e46a83b0b31b62b8cb0cb176354a131425c5183c8a527c1644f90e1ec2ac9511a3341aa558cd11a25c910d516625c6694219a1664894e1462ac9909113e3345196a1461dc538b5274284489522b4b90c318a2ec698d90d71a629c5d9422dc568b5172648e9)
(br 74
(k 8 24 0x15e3443549d0d11e45f8a705f9aa508990d12ec2745b89b0f2648e33342b43344d912166324718dd2146d9a62ac36c698911a22ac648890d338c2b8dd1aa628668d314a30c5b85711e2ac4e8a7192344334698a52ec568dd3a41922ac749a66b85b8a518a2fce10618a10a21b47489f192698cd15636cb50569a616e23c738c31a26689d0e90f630c6894616e7086e8ab2d47197a0d516a2fc4d8991d239c7199a5c8cb19e0f217a558d51423244689b152136274cd1a228c334bb0bb29c6e8749a61a62844d8e115632cb50b30e628c5597239cd9)
(br 70
closed_10_12
(br 76
(k 8 23 0xd71ba384b70cf1422d46687b1066086094e36c2b4628db1a21a2608cf13e244bb0dd19e2b4748b51c2638294448d13845e87716e31c5a8db1ae6586e8658bd1ec6b8891420c11a4a70dd16a4f86097614a31c538bb2b46d9a615a33c6588f14e27c5d8a116e36ce305d9a22443d87716a35c7183c8bb1c61823e8a534c639560e931c678cb1ae19635ca31422ac6d8e12e428c6b88f18a2944986596a2446d8628c113e5d8609421a635ca90bb1ae3146d8d12ac24cb715a19a5c8dd19e7385a8cd18219e3d88b13e2b46985b1ce2ec5e8d13242ac648a91b62ec38c6d88928473829c2b18e698448e717631ccb0bb35c37431cd30b6154648c51ce568639d2598648cb1b63845c8cd07f31c5e8659a629c3846d8d32a42a4539d213a3a45589f1962947397617a374548b9182598d92bc334688e715227c6485395e19a5c8324d918e598c51c636cd5)
(br 67
closed_10_13
(br 78
(k 8 23 0x679821ba2d4e90f62e431cbd0f224c1c62f43d8911ba609920d614c3c9b20dd3046c8b318e35ca90638c93a4af0b917a24ccd0749562f46489315e688e70b91a233c6c8b31d23043046897a3845794618e35c6e8e716a6186c8e312239c30cb31d230430cc91ba568458bb1a219a33ce90c32b4538c92fc3343f866952344608d90ab182598e30c72b4739aa1ae3042b87d0de3a45d85d95624c6a8ad14e2fc739b60bd3a4738cf0af1563c8a31822b43645a82d1d25f8559aa1d25d8c31b6658d3)
(br 79
(k 8 23 0x5286119e1963a4890e91ec2f4488b52ac518e31ba1d2568db19269833c688561a2748e10cb10639c688f21a22f45a8e119e518418d336c34c418bd0e62943c8d117236cad0711a223cbb0d11765384b8851c239cc90d11b65b9820e9294478b71ce30c5d8730fa2443a4698f20bb23c399920e6538970748ca0f44798a1d2124d116a1b65c8bf1c66686d86199a2b4658c51ba38cd50cf1961965685a97228c34c5c94e11e5d8dd16e17633cbf0bf2ac2fc5d99a39cd9)
closed_10_20)))))))))
(br 116
(br 115
closed_10_21
(br 88
closed_10_22
(br 87
closed_10_26
(br 114
closed_10_31
(br 70
(k 8 21 0x6899a3ac3acc50be2943acdd0538f2274b31c20851422dceb30c14e2745c9d63347086694a344274b318a658344790ce2f43a8d513e2743546e89d18a3345b88f3acab1b621c0ca204518b712a214528db3accf04f18a28c2dcbd12613a2297e05710e1dc5497e36c2d86d93e2b43988b1d630c1863b8571922545f99e2f45a98238c29c5a84885219c5184583d19a2746b0b71661843d8911d6354538a91542743d8b92041c64595a0ce22cc30852ac17c618a11561dcc117e16e1ac2e49f10e2fc314ab1d6658e131c19c4d8c115a1ac528d51462d46d81e4c319a2ac8f0cb21c17a2d4790ce3744888b15a5386098e344d903545585e538cd10e136678c70c53045b8759a22947086789313621c6d8a718a19e3147b18e18e568e12fcd3)
(br 69
(k 8 21 0x758e30d915a2745586b1921b22ac6497a24c719ae09f1562ecc11b23aca70bb10e29c4d8b91c66a86b8c30d52b4529a60b21ac4987714e2f45a8c91c66285a8b90ea32427cc115a15a7588704e8e2558648ad26438c6b986126284d30d531430ca331c2f44d8a708f13629c6b9d6354698538bd13e304b910638c63826ceb2641a63583b1a25d99e06b9b25e8cf0bd16a628c72dc3ac6c8bb16e35c528c914e34c34c4e8d72d42f4c30a73147186986f1d635cc732c1ae5e8c113629c4e8d516a2e45b86c996324679ba0d534c608c51ba708cd)
(br 77
(k 8 21 0x6e86d96a1d628c4f97a19e23c4f8891263645a99a0d71ba334eb2fc36c6b8dd19e5b82dc5f9262245a8d71ba2743acd519e5982647913a28c6a8db3142cc5e8db13a32c6e84b8b733cc90eb17e33c33c9d0cf2a433c5b86f10e519a23847181e4eb0b917a6c8e118a324a702748117e6784996638c2fcc516a3846b8668c527c124508e113e334418e32f46c9820d11663542d88716e1824f9b238c628c930c35c758cd14e3643046b96638c6195a09f2d4618b917e36c2fc4f98a33c4a8408991c2668629960c527c538d72b4d3)
closed_10_39)))))))
(br 115
(br 88
closed_10_42
(br 107
(k 8 28 0x6a8b716616a698cb0cb14e354810d518a29c558bb15e23c6691238471836cb519a344708c51c64c824ceb1c233c7195a16e2b46a8e31b65e87588914e36c5d8911c238ca10599aa2b4708e31a64e8bf07596e3546d8bf1c632c708c527c384758cb0af2ec5089d14e17629c690d123c5f8698731c22ec5e8d5224569823742745d8cf1c636c6a9460ab2242489b15a2842ecbd0db1764c87593e176518b319e344344d31c24385e8409320e43787d10e1ec478711aa32c708c512633c6889b14e2ac1824a8c513a578b317e36c6e8e320c0bd13a60906344568cf0bb1b65189315638ca5029cc12f4708cf17e28c17a608e12743e8dd15a314c3)
(br 113
(k 8 27 0xce638d314e16a2dca30bd16e2b4a515630c5d8af1960cb1762d4c71a6548db1c20a528c618648b50c62bc5f8e116e32c6191e2ec2dc708ad1522d4578d3254c10c919e29c598af1521bc708bb15636c970d315e2ecb90c1314384508b927c1462fcc115e2b46d89f0c117e1ac4f8e11b65293a182196518cf0952a4568db26434c4c8ab1422b42acb518a1a63c89d15e1a6528638d32a4708db2340c52944c98232434ca711a27c5b8cf1722bc28c698cf12a0d316caf2d4558638b918a598418af0fe194e11b64082e4b70b916e29c478d33044c8479462ac568e11b6498518bf15a32c4c85a902234508398bb0d65e84d8930da1f45f88d19634cc90991a62bc5094a0c931c699522ac0e44e9c236c910bf19617a1a43787b10224c618cf1c2638bb12e29c32c9f0328e131c2a87f196518708cf2bc28c5794a0518fe27457982548d3156458dd)
(br 69
(k 8 23 0xdd14617e708638e117a2945689514e2846f9821962945b8ad17e25c394931362d4c90658a513a418384c7224488c916a24c6f98a0c91262f4c713a37c628a7146758758b511e2946e8830c72f4448c52ac3040da2d4c71ca6488d14a29c384bf1be2ac31ceb12a578538e513a3ac2944689d1c2314cb15e548314cb1be2846389b1ba15e2fc6e88f12a648b730c1c2608608a1314488b517a2fc3c870926142384c70c130c548dd2ec1e4628e1142224cf0c708f17a5b8528bd16e24cc105f9822dc4a87b1065585f88714e324af052982548418bf33c709a20bd344498831962ec4a8a114e2a40ea26cbd1922a4498a72b4678df1ca6982acd11be3ac5d89f18a3743ac339121823aca90bb15233cd30eb1a62dc5f95a6a8cd)
(br 68
closed_10_43
(br 110
(k 8 25 0xd1264668cb0e519a3a8638fa3043946095a354708344cb1662844d8e11aa4e8df0e519a37c5692a1a22cc638e124c32c6d8ad126354708df12a4886d89310627c5a8b31aa37c7090219a24c608e11be354b90e51822b4598af19236c5a97e0fa25c398b316a304418d11c25e8688c11b626436c931c2558728cb1a23346f8b913a3848d0c919a344608770d119a468598db2045e8e11aa1665c8bf2a41b6728df1262745b87095e528658df19a2dc5c8bd13e2b45f86d8b32a42ccaf29c3346f8c719236cc3)
(br 65
(k 8 22 0x358cf34c2746d97224c146508db0df2e4bb0450f224c4d88129c37c65817cdf2e4478a71426186689f2ac37c6986f89712a1425d8a72f417a6f9862acb30df2fc37c6985399a568698698ab196548a31761a65e85285f12e23c4f86997a4a8538bd2b45f8df3040962e46583f8be6f85097662832cad102334518d30d624c5f8bb08f33c4d8db16637cc70ab1821744b89311a36c4d8b30c316625c4d93228c4f8cf1420db264598bf2e43046f8a111a5d8678a117236c5585d9861fc30c9b13e529ca0c2304518cf1aa2ac3886b13611a5d8450cd144528d32bc19e36c33c539420bcd318215c498c5060892284e53242bc6085719e18c3f8a909a1dc3088d18a24c53857956324394b317e3546d9a216637c658c513630c678bd0ab1462a45e8b32ec37c6a94e1ca27c518bb19e0be6f8d12bce1)
(br 77
(k 8 22 0x1e40b328cd13943ac7d12a1b633ca50cb2743f8648a50cb2fc2987d31c6f8528b914228c5989919236cb503942b28c3acd113e1d44b8cf0e5274638c92f41662fcdf19613a31ca51a22f4c50c716a126324b71be66831cc914a33c3ac6399619a4a83396e2e45e95a1be294628ad17a27c5b8c938407f1b65e8b928c31c5995a24c5a86799a32c6f8e534c3ac4f8cf1963242ccd30e625c5c8b73543341d87f1d62445689d1b637c6989f16a15a174478911a22d43a99213a36c728d316a638bf1aa0c22d4638e513e344c50bf18a7095e146274508e112a34c64833ca32f4274cd1662dc284348b319e3947098e6186686f95a314708368951b6578d117a2dc24ce50cd30ca7)
(br 78
(k 8 24 0xc50ea28c508db1a25988713e19628c6d8a12ec28c658db2e436c2f86b18e3846897a18e37c658e50c619e36c689721a25097e17e2cc498d13ac1a25986f97e31c5d87b2bc2cc7289512621c37c6597e2ec638bd2a43ac5487b17636c5e8730df2e4172518330e62ec54996528728e117621c3989f1d62f42cccf1a22e4a705c9ca2bc7585c97e19c508bd0df15e4a85e9462ec32ca518e61831ca3132384318731d62ec6187b14e2f46f98205c8be1e4638c332c60893146668538cb07d132314bb0bb2cc2ccbf0bb166578a535430c30c9912617e384a91b61522fc6d95e3ac32cb90c31c2608cd0e11722446f8db29c24c599aa568d3)
closed_10_52)))))))))
(br 114
(br 117
(k 0 0 0x0)
(br 104
(k 8 26 0x2e417c449c227c678dd13628c20c35c708a318e4989b1be33c6e96209311e4c8b12dc2b46a8cf0ee2448d09b1062b45d8d711218c16e589463547094216227c678dd1362dcb505a936384c504f89d0a21643a8e12e45a8639222346e8c516233cc90b91c21ec488831ae54835cb111e3543d8c50b91065d86313e33c22c4d96a2dc2ecc90e11925495e192284468b51aa3846e94a126224318a91aa324578831ae2eca708d142244418a51ba6086086f18e324708429021721e88d08318a26c5393a33c1324294a19e5798619e2dc35cb1132234528dd0d66c817c248d716a374ad08d1c2324a314e3040fe6e8912dcb30c91422d42dc638a715e2d49b08d1422d46394a6583a88110e2c4598d714a16e3044c8a5162468a109b1062949f1ba384cd)
(br 102
(k 8 26 0x13633c5f8a513a2446a86f1ae37436c7091a29c4c85991227c384448731aa2646e86f2542dc3f8931ba304678d7166264ad03190a2bc348893142644d84d8db3043845f91a1c2538dd28419e2ac5f95e19e498a113635c609520b30ee20c4d9b62544e85315a3046b8a718a1ae26c62942264529961961c218c4d8a92444e8c519e0f2314679321d432c628b323433cbf0750f632c4c88d25411a304cb0ea16c5795617e4f8638db18227ca530c36c618730bf1fc3c85990e25c30c448de1b6528d70b713235c930db1965089f2f414e33cc11aa374c909b1562c42f86b10631c3787517e2f426cb31263746b8991925c8e3)
(br 101
closed_10_55
(br 100
(k 8 25 0x708bb1be2c4b92146c8930499be304a10bf1ec384608df1764f8608bb254304ab19e38c2fc708dd15638c6798a0a127c478770f64c86789918237c708678c11be508932a43845d8c70b921c5087b0df17638c930bb1ba4b82eca31824f97a0c7264708bf2cc17e608df18a5382fc7094637c5487b15638c608a711a1825985f94a618398cf1ba0bf18a5188f14e30cdf12225c548b30b92642ec318cf1864f8d915657837c931b22f42e49f19e2bcb50638af1c6538b51722646f8bb12a364d5)
(br 99
(k 7 16 0x5384d8c50a3304dd19e2c44685b8cf1aa2ec6e8b128438c5e8b12fc182508931761dc478b11b62fc6b9721422346a8cf1b62fca50608ad10e1647190633c5288d17a618354b118236c628b7186558678b11ae2ec538e317e598e1)
(br 98
(k 8 26 0x7189905f986384951be33c6d87091625c36c8f06196e1dc9b0dd1c2468870c316a48836c6190a364b90db19e21c5c8dd11637c719420c337c9d0b91be1943d88911e33c618678db2743845c90e38ca305f8c326c4c86f1062e4458d91c61862e4a312221ca90a91b2578708b91be2bc458708b91be518e32c42fc468b91c21c22fc9d1121c24b8718bf1c250838cb71464f8dd2f426c458e11862745794e18620c378b91be23c28c9d0bd2244a8bf16a2bc508dd2ec10e2e4c10bf2dc538c32ac30c4f8df16e33c3849913a182538ab16238cad)
(br 97
(k 8 22 0xa91721724d8609121362a4871020bd1726f82e4df2fc43865244458598a923438c598e12541522d45c9be4e82f8df0ce33c6d8bf27c1ae6f84f9822542c85f966234850df18227c7084e89f17a5c8548b32546793208535c5e86797e384468678bd0f64e94618228c6d88312a1dc3788d1662fc6794a1be35c36c890fe33c2047093a1ae33ca52b412a6f84295a5586f88912233c5287093228c6c95e07907a2f4c10e12b43788d0c12ac578bf29c11233c4e9261be3846089911a27c850e11c65e87089d11a2f4a312a2bc539761723846089f1322bc5687096a234b7)
closed_10_65))))))))
(br 117
(br 109
(k 8 23 0x1326e9820dd28c5b8c11b25284c9221822645789b16e468598991a61f4468d919e4a82fcc12742fcdf093182264428cf2c40bf304a519a2346987d0cd2146e89f16227430cdf2842dc6e94e1be2c44d8a71263642dcbf2a413633c50946304358cd14e2fcbd0428b311a254490ea334c90b712a264468a717a37cab0df1922143e8cd0c327c518528752bc4a8bd0c90d61f4588bd2342f46f9362a42bc9916e0fa37cab2b4234368650d21f46489d19a254588bd0ad17a528668bd284538a91865c86f84d8a91862c4ad0a71ba5d8b731c2945185314227c398811662fc4c89d1361c4648a718e1f4d7)
(br 107
(k 8 25 0x658d92d45d832cb517638c6c8c91aa4a85a90a1c61c649895112568314568bb204718952c415a3c8671aa2d45d89524419a5b8ad1924c85d8cf2741c6428931b2224678cb0fe2dc9f0b71aa18a5885b93e2d4a10d91261c428c7d0cd2244e8b10e33245a8a112e2fc1b44e9761266781be4598a324568b1254a50298d53145889f1c63246c95e12226428ca51922fc6f8b512a274579660cd2dc588af0fa2244389318a27c4e8df29c19a2ecc51121c44b8991be2d44285b99e18a4e89117e18a5386493e18a5785a8cd2ccab09b10a16c4a8bf19a2dc2544098a3544e8531323243144a8c9132588b30b729c6f9820ad2dc5a8cf0b72142dc5a92213e3789719a2c41c65b8b52ac2dca704a96e6087193216e38ca10d9294b906292638c648629562cc2c45a8c51c6508b91766383046296222c314e31322ac5b8588b918a538c716632cd3)
(br 105
(k 8 22 0x1923546797a1462cc6a8b7192428cb1ba1aa324588cf21c38c4d8b124c38c5b8b31921aa5e92a1c62c4598bd2442546e93e17a33c718c71621822c4c515224431c708dd16e33c7193e508354c513221c448e119e2dc4f8c9196192638e30c52c4af05f0de3744884a8e32bc658cf2e416e6a8c517231c4f94e1aa1fc628c911238c678c713e558314bd18227c7187710e29c639a20ea18c4589f0be2144a8cb1aa384548b71122c43745b926314354ab2b42f4638cb15a344538dd2fc2c43b8a71c2354c3)
(br 100
(k 8 20 0x334b71be2745c8bd0b71b25f8bb0df16e2ec478a51264385f8e316e1be5d84389d11625cbd16a4f81f4cb3543845c8951522ec5e88713a16a4f8d52ac1be4b87d15a3543548708b23c4e84b8b711e558e13142743a8bf19622c448d92bc18a4587b0da2ec5289511a2a45a897126364668e30df2fcb10c50b72543e8631122bc6685e92618a224ab162598448d51322cc5f8ab15221c7098e0bf18e458638921be3a83b97617e558951c616a2ac578bf18e4f824966314d1)
(br 99
(k 7 19 0x2d468887087196374ad18a1325e8ab0ad29438c6a89e0991c62dc628cb112374ad13e578568b71aa314658568e31cc9114e2cc2cc438bd0be29c4f89318633cb115217a27c588a92fc33cb90569aa30c6889916e2f4678e31ba5d8e1)
closed_10_72)))))
(br 16
(br 20
closed_10_78
(br 113
closed_10_80
closed_10_91))
(br 20
(br 14
closed_10_94
(br 113
closed_10_99
(br 112
closed_10_105
closed_10_112)))
(br 14
(br 112
closed_10_119
(br 25
(k 0 0 0x0)
(br 113
closed_10_123
closed_10_130)))
(br 8
(br 113
closed_10_135
(br 60
(k 8 27 0x33c3245297e0ab14e2fc6895a668a10a532c6a86a9861aa3444c87510a29c15cab2c414a5f8d119a32c33ca72f4344498a31863545f8db2d42844c8d310206a99a6d8bf1861d45596229c36c6c9961b2679660db0ea22cc91022c44c86f15630c294618d514e5e8b31b25783a8538cf1561b46a99a2845186a986548364a513e1ac508af15a1dc4889d162324658a312a10223434891162324a70ab2d4618678bd1aa698a90a11225986a84b19634c1f88f0e6669720610ee6a8af0f62d4518d108314a4088f0db15a3249d0d333c1862f87d19e2bc528d517e2a4588752cc324529b21aa2c4578d916633cb90d11866698a1561b227c518b11425c8b30e6294166668d136c2945c92a30c2f4648bf314b70d31b232c5986a8c511e274c30cd2ac344ad0d927c2ac688751923145296e6b8c7)
(br 111
closed_10_140
closed_10_146)))
(br 113
closed_10_154
(br 112
closed_10_162
(br 111
(br 95
(k 8 24 0x3543545783a8971c43b8d32744288d0fa1a24a8db03a9b63143b8d717a30ca90d12dc1b63a8d511a35c28cbd1a65985e8d31163346495a0b3192628ad0fa2545b8d71aa34ca50d90871b634c9d1521dc6187b0d52cc324a52c410e4e89316e1ec688d50c911ca70a511a2f4598458db2b45398e0d919a1f4428ba35c5e8470d92cc618689622a4ab0c902f9b62c46391a1f45e86c9563346182292a294cb0d11aa36c5896a17a3443b8d50ab1a25885e8d51a618c5592a1565482acd91625b8558419b22a46494e33432c5e98e2945a9720d21ac628c7156254324a5196156354b11262cc518ad1ae2d4bb)
(br 94
(k 8 25 0xa31a2334658d30c312e34c518d111e3346a92212234c358d91a2334990c311a25c4c8651aa344698cd0cd2cc30c6a9465c81ec6a9863344c8d30c31265984e8c32e4a10710d72843a8931b22e42442b8a11a635c498d5344ab0a10ea334338911ae5482acd1172116418c31521d46c95e18635c4a8d11462843286f1565d8688d718a172328688d71ec344a132435c498ab0d71921ae324a11ec6794a1b22cc5d8951062ac344cd0c92e4a70950a615c344a711a2843a8b30d1314b70d51862ec528ab0a6324c70d115635c398d90a532416e358cf186324419721762acc70d71a2508418bb15635ca7152568438c30570ce34c428be1ac4b8d51221964a8619661661bc4a9321661c4c50c51862ccad0d129c29c6295e15e30cbb0c52a4b10b11a2354498b319e2641bc498d128435ca90d12bc648b7176294b5)
closed_10_169))
(k 0 0 0x0)))))))))))))
end Case10

namespace Case11
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 11 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 11 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 11 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 11 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 11 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_11_0 : ClosedState 11 238 (0x440000000000000000000000000800, 0x400000000000000000000000000000084040000000000000000000000) :=
(br 93
(k 5 12 0x688ab12a2dc658a10c3294344c106490a24c9f0c32b4344708a5186578b3)
(k 8 31 0x611a24586b17a384428cd0b935c3c8a70c3166448708b32b4324378bd1ae364568e11ec2dc428891c25086f88b14235c708d916e558618b31c2364a506897235c428d517a518648b31c228c6893a1aa37c618d71c2344668b714e4d8648a31c2274528a91b23345b8b32642e46f8c919a354324ab146344970a317a30c6b8ad1be1be558d92041865e8a70ee22c508d915e334364b71aa1422e46a9361421cc6b8a51663645b9564885c89f09b19a3845996e344528ad1be6087098e142344638d717a30c2dc4589b15e14c6c89d2444c8c116618635cad32c3044f86f0f23646f8c91961ae32c6c956156384b70d72b46391e19631c5985c97e172364ab16e1562dc3d8d11b25086195a4a8508c717e384518af1321a25b8519821aa304a90a11a2648658e1146354498c32ac8d0a318e354608a51162fc648d916e3346f86f8bf1ae4d84d8d72acb1))
set_option maxHeartbeats 8000000 in
private theorem closed_11_1 : ClosedState 11 238 (0x440000000000000000000000000800, 0x400000000000000000000000000000084000000000000000000000000) :=
(br 90
(k 4 11 0xc11b232c35cab1921564a8a917a2c4388c3)
closed_11_0)
set_option maxHeartbeats 8000000 in
private theorem closed_11_2 : ClosedState 11 238 (0x440000000000000000000000000800, 0x400000000000000000000000000000004000000000000000000000000) :=
(br 103
(k 4 9 0x6089517e284598509b2264648d7)
closed_11_1)
set_option maxHeartbeats 8000000 in
private theorem closed_11_3 : ClosedState 11 238 (0x440000000000000000000000000800, 0x400000000000000000000000000000000000000000000000000000000) :=
(br 98
(k 5 12 0x5c8a32bc448bf0b92ac2e4608df1a23e8cb15a244668cf)
closed_11_2)
set_option maxHeartbeats 8000000 in
private theorem closed_11_4 : ClosedState 11 238 (0x420000000000000000000000000800, 0x400000000000000000000000000040110000000000000000000000000) :=
(br 99
(k 5 13 0x30425cb916e33c618d316a2fc5d811a32c8719e738bf1122e45d8b717a294ad)
(k 8 22 0x2e4358bf1662f42e4ab13221cdf08d304678608b10d22bc6e9a61be2ac658751b62b4628c10cb18236caf2940b134ca91be2bc5a8bb1b63045f8d518a5186f8d517a39c5c8871b611a6086f8bb2b42ec6e88917e5794207937c698bb16a2bc2ac890d528c5b8b31b61722cc5e8d51be2dcc115a33c9105f9be30456857952374678d32742ec558e718634c6e8698c11565a85a946182578a917236c9b0c51b62ec6186f8a521c30c5c8db26c578a30df1462bc5d8ad0ee354cb19e37428c4985b1962bc6f9a60b937c6997e3f8608b717e2246d8cb1aa37c1be658d52e439c52887172588698cf2a43046e8bf1122e4b325c28c4489f09f176548cb1622dc6d85a8e71a6608c50e71765691e05a94632c739a60c539cc10739965289713630c6f86f9aa0a334c6089b1865486f95a16a5c86f8a519e354739562cc6d86a8b52bc8b))
set_option maxHeartbeats 8000000 in
private theorem closed_11_5 : ClosedState 11 238 (0x420000000000000000000000000800, 0x400000000000000000000000000040100000000000000000000000000) :=
(br 100
(k 5 14 0x608b739c428c31ba22412e21cc12846a8ad1262e45e8bf)
closed_11_4)
set_option maxHeartbeats 8000000 in
private theorem closed_11_6 : ClosedState 11 238 (0x420000000000000000000000000800, 0x400000000000000000000000000040000000000000000000000000000) :=
(br 104
(k 0 0 0x0)
closed_11_5)
set_option maxHeartbeats 8000000 in
private theorem closed_11_7 : ClosedState 11 238 (0x400000000001000000000000000800, 0x4000000000000000000000000000e0080000000000000000000000000) :=
(br 99
(k 5 16 0xcd17a2b45b8991aa25c6c8749821cc458b30d91362545288716635c619561aa2b45e9961965d8e1)
(k 8 25 0xe91ae264538e11862dccd0578b32844f8cb1c22dc2dc6d8fa19a448508cb26c5398237c224658df2ac2345d8651be21c3e8a534c1c4508990ee26c32cc31b65a86585715e1dc34c748af14e2dcc11321ae2dc508e11ec2eca316614a2cc5b912628508b30d315c658698fa30c304db061942748448e91666295a09b1665086f88b1d2658658f2196284970db2d46b82ccdf30c568af2e41be5986692e14434c599462dc7085189f16e37c7084b30434caf02f8a134c608af0fa36cab16a5e837c5b8d328437c850d32bc1d25089b13e30c558d31be3844c8851665d86196a15e5c8668df1c25e84498a6481b63a48134c668df2a4214324df0d2274548cd1d22bc568cb35432c284b31be2dc6a89715a1a63e8cd06a9421f4c91322a45c86989f2f45185b8bd18232c254b313e264ab36428c4d8608b514a2f44c8c334c538d91aa384dd))
set_option maxHeartbeats 8000000 in
private theorem closed_11_8 : ClosedState 11 238 (0x400000000001000000000000000800, 0x4000000000000000000000000000e0000000000000000000000000000) :=
(br 103
(k 0 0 0x0)
closed_11_7)
set_option maxHeartbeats 8000000 in
private theorem closed_11_9 : ClosedState 11 238 (0x400000000000100000000000000800, 0x4000000000000000000000000000e0000000051400000000000000000) :=
(br 107
(k 5 18 0x18a324588a51723343349b14e3447485c8cd28c37c6696619a324a10df2b42f4c30ad374678db)
(k 8 24 0x192618b90d50508f25b8bd0f66c8dd06c96e578588c317263831cd516e2fca90ab1b21422ac548dd2dc588c73041625588f18e19c2c87517a254508cd0ab27c2fc4f9722a4df0c319a2fc558669a235437c6696212e334c128c15e2a45e86b3346c8329823545886c98e30ce9027c2b18e30c5099a37c2fca90d50c227c5b8ab17e31c618a53a45196619a37c5c8b11821ec508ab1ba6286a8dd1b224c5c8c32b4162254638a32ac348650e62945f8e909f1d2578c50df2846199611e17463833082214628c313e15a31c618a53a432c628511362a4638f214a35832c498850ce2b44f8be124b1049254314608a11522545e8c333425c5488f18e374609461863344f8811261620ccad29c2544f8a3156599a60a21944d8c316e3544b8cb1d208a4a826cd32ac3345e8b7186508ad17e2e4688a714a6d85989b186254364a90ea3246d8e90e915a36c5c98212636c558751522dc5f8b925c18a698d928ccf))
set_option maxHeartbeats 8000000 in
private theorem closed_11_10 : ClosedState 11 238 (0x400000000100000000000000000800, 0x4000000000000000000000000000e0000000051500000000000000000) :=
(br 91
(k 5 13 0xea36cc10d51263146f8f229c6e8c31ae1be3646295e3845f8cb)
(k 8 27 0x10a2ec6785c9b22fc08a598931366a86f8db1d22ec708b519a458668d90de37c3545286f14e23c2f8e91c2618bb1e4186668751b62cc2c86d0e91be1d84f17e1865286d9722ec6c95e1d237c6d9a61a636436c5f8b51a61fc4b8d9172668e10f623c210bb17e19a4587495e34c4285c8bf14e36443893354c906a90e13c108668e9294354590a52ec3a8578d91ec25c428d5324c10df1a633c5d8bf0f6354709961820421a41d8b310a25cd310e37c2ec679b21a6618608c31f430c5986f1021ec528e91765f8304d90e634c6f885324364d51c214a3544b8851c226c5f9b61c236c438d532cad06c95e33c698bb19210e3244d982354ab0cd1a624c5d8790d32b4648bf1aa62830cdf19a324578498b326c558e11d26b86f8cd0cd34c558b309732436c648df2b4618b91c23146b97a19a1d2608d91aa6886a8d91a606e2d46c95a35cdd))
set_option maxHeartbeats 8000000 in
private theorem closed_11_11 : ClosedState 11 238 (0x400000000000000000000000000800, 0x4000000000000000000000000000e4800005355503000000000000000) :=
(br 87
(k 6 16 0xe90c31f44d86089b10a3547095619a36cb909b1724f8649a217230c698e932c5f8b71b20ae34c498d51923445f86f8cd1c234c9f31424c708b31a63046c94a093166428a507234c6c8b71863a4bb)
(k 8 22 0xc71c23046d8c919a069304338932f4324708771761d44f8cd17a2fc618db2041a45c8cf0e919e658c30cf186408db2d43045a8a71c22ec5f8cd3142d4668db1822dc2d4668bd25c22c4998e182658618ab1c25d9620e91366c8df1b60cb25c9f0df2dc3a4cf18e18e32c709622ec598c51861863a4598c533419cbf2941166f8c119e19a628588e136c6590a1d236c1b26f8e91b65883a4673346084988516621cc50c11d230c6c97a32c648fe19a31c5587f1823145e8e1176214649a212626c33c5a8db204388bb0d9324628388c918a1f49f18633432c6297a17e2ac4d87f11617e4388f19a0aa2f49f0c11626294a18236c36cbd0cd3146590a18a294b334c36c6086c8df21c668a713e0e92943a8cd1b6304970db1d2408438b51b62ac608cd2c43646699213e2ac588c918632c8518a344d5))
set_option maxHeartbeats 8000000 in
private theorem closed_11_12 : ClosedState 11 238 (0x400000000000000000000000000800, 0x4000000000000000000000000000e4800001355503000000000000000) :=
(br 86
(k 7 18 0x22cbf093324428a51a23845e8a719e1961664b8db14e314c10c91723a44d9be0a522cb71861160f46198e1d224c6c8bf1865d8458e11b62ec6189b0d923c364e92d419e528c71860d92949309726c5383e98a0c32c4850e20ae2145884118a648678932d4d3)
closed_11_11)
set_option maxHeartbeats 8000000 in
private theorem closed_11_13 : ClosedState 11 238 (0x400000000000000000000000000800, 0x4000000000000000000000000000e4800001355502000000000000000) :=
(br 60
(k 8 21 0x37c6a8751c2334748c3022cbf192344d919a30c498972c4334648e914e37cc10e91c22fc6c8cd16230cb50931b225c608e115e5285f8e913630cad0e11566282946688f1822acd91263a4628af2dc2945f8e910229c628ad0529b25a8c32ec12e3542aca50b2344409b230c6f8b10e91625a86c95a15a5d99615a354428bf14a182558c50d91762acb533c15a2fc3894a33c1b2528fa15a478a70b11442c44f8df11e3685892e17e12e5890a1b2648cd18a698c7)
closed_11_12)
set_option maxHeartbeats 8000000 in
private theorem closed_11_14 : ClosedState 11 238 (0x400000000000000000000000000800, 0x4000000000000000000000000000e4800000355502000000000000000) :=
(br 84
(k 7 19 0xc534c6d86d9363a4708b90e60db3046f8c918a3a46995e2fc61822c4d8c110e25cd318a6786f8db1862fc698c52ec30c498b11762fc7098e15e1c43849309b2e41265699e1be6196617626c6f8c711e3a45a8cd17a6c85f8c71c2324d10748af19e4d86b182344458850af18e4b8cd16215a33c6293e6a83248f1aa2b4618cf1c22fc24c6c96631cb7)
closed_11_13)
set_option maxHeartbeats 8000000 in
private theorem closed_11_15 : ClosedState 11 238 (0x400000000000000000000000000800, 0x4000000000000000000000000000e4800000351502000000000000000) :=
(br 74
(k 6 20 0xbf2e4cb17a204df16633c6a8db1d236415a658b3384628618e11b236c364cf2d41e4458b316223c6d8d52a43a4618d118e3845f8b51b66685e8a92dc1862fca516e334bb0e91be2b45e8c517e2cc2b46198e2a4d3)
closed_11_14)
set_option maxHeartbeats 8000000 in
private theorem closed_11_16 : ClosedState 11 238 (0x400000000000000000000000000800, 0x4000000000000000000000000000e4800000351500000000000000000) :=
(br 61
(k 7 15 0x3a45f12e22c598ab19e30c7083388b0e119e6483d36431c6c9763142ec558af05f16e4d8b318a2945c8d10ad36cc105795219c328750e2294428950db1a22e4c10e130c19c5c8c91863799a0bd18a14a4f88710a36c5f0811b24585988f10e648428c9334d3)
closed_11_15)
set_option maxHeartbeats 8000000 in
private theorem closed_11_17 : ClosedState 11 238 (0x400000000000000000000000000800, 0x4000000000000000000000000000e4000000351500000000000000000) :=
(br 107
(k 6 22 0x31c558a711e26c4a8b318a6988b0c90e92f43c8cb25c2c4648fe3441a6254619625d8b91c208b32c5e897136384b50bd14a384af1b60a52dc6f99a0c716a568df1363346d8cb1c2428cf)
closed_11_16)
set_option maxHeartbeats 8000000 in
private theorem closed_11_18 : ClosedState 11 238 (0x400000000000000000000000000800, 0x4000000000000000000000000000e0000000351500000000000000000) :=
(br 110
(k 7 18 0x6c9362c4498498f20c12b4588fe1b25481e4d91822dc688ab1664b83a8c71b22fc3c95e35c304d30ab1d230c6996a1b25286c8609a63245c8c51ae478364a915e3449f0d31a22a4638d5254304248638c317e3045e95a35c8508f192214e1)
closed_11_17)
set_option maxHeartbeats 8000000 in
private theorem closed_11_19 : ClosedState 11 238 (0x400000000000000000000000000800, 0x4000000000000000000000000000e0000000151500000000000000000) :=
(br 81
(k 8 22 0x3143844997219a36c970cb1b634cbd1a230c17a24cd31c26382bccd0c734c7b0658b918a1fcb10ea1ec3b8db1c2344ab0e91a23346d8a90748fa204d30bd31cc1032cb912e6f8811d23443d84b9a61a660837cab1a65785c9ae3849f07918e304bb0b518237c4b9b212e30c708ab1ae2bcb705c93e1946389316e2ac5a8c52fc26c6587b1b62ac6c85a97e1864f8d718a6783649b0f62bc4f8d717e5983e86c92a3843d8850f22a42acbf1ae1b25886c93e6e8d5)
closed_11_18)
set_option maxHeartbeats 8000000 in
private theorem closed_11_20 : ClosedState 11 238 (0x180000000000000000000000000800, 0x400000000000000000000000000400000000024004000000000000000) :=
(br 79
(k 6 20 0x13a1e4518731aa2845c8c511e33ccd0cd3046b8608d125c234678a734c718508c11c2638628e112e38caf0c513a588b3)
(k 8 25 0x991462dccd0c516635c7093a0c53346385f93a35ca91a20de22c4b8bb15630c688cd19235c5e9821c61bc5b8a31c235c688b30d11664e8bd2d431c5e8cf2c40e263865176354668cf1622dc6b95e0c931c378cd12e1aa4e8bd16224c5c8cf2b41d4628930d22445e8b915a2cc558718c916a25c2a95e33c618b717e3446b8e123c3245e8ab1a22dc15e11c5b98e588990c51527185b966162658598cb2ec678d71aa4485688f1a231c2a46a8cf1724688113235cd30d711618c688bf0d134c2fc579762cc6294e1a6304568b91c62c46b8c5192528698cf18e18616c638ab14a24cad0a523c4b82c4c71a233c658d327434c639462f45c8448c71c66686396e0d318a408629821c4458b11563345b95e1a66b84e966162314e120c304488e30ea2fc334bb0bb1a64e86198e2cc31cb70bb19e344a508f1c65a8d71c208b31c4e86d1c22d46695a354a1))
set_option maxHeartbeats 8000000 in
private theorem closed_11_21 : ClosedState 11 238 (0x180000000000000000000000000800, 0x400000000000000000000000000400000000020004000000000000000) :=
(br 74
(k 6 23 0x528791ae32c3689115a2d4344970bb2a42dc6990623c5c86992638c35cc10bb30c30c658b717a2eca716233c5985488d1761ec498ab186204298d319e638e1)
closed_11_20)
set_option maxHeartbeats 8000000 in
private theorem closed_11_22 : ClosedState 11 238 (0x180000000000000000000000000800, 0x400000000000000000000000000400000000000004000000000000000) :=
(br 77
(k 6 24 0x3544c8931125d8a31ae324688b711e20434c9f14e30c628628d516a264498a717627caf0af1a65581a667892568b11662fc708e3)
closed_11_21)
set_option maxHeartbeats 8000000 in
private theorem closed_11_23 : ClosedState 11 238 (0x180000000000000000000000000800, 0x400000000000000000000000000400000000000000000000000000000) :=
(br 62
(k 6 18 0x3345b8c9146062902668d314e23c6b8ab2bc5e8628d1304234538bd1ae548bf16230c2c43b8951261ac5b8cd1a6638688c114a3245e8a915e5a8e1)
closed_11_22)
set_option maxHeartbeats 8000000 in
private theorem closed_11_24 : ClosedState 11 238 (0x100000008000000000000000000800, 0x4000000000000000000000000004a1800002000000000000000000000) :=
(br 84
(k 4 9 0x1ba36c6298231c6982346510e354638c5334728b7)
(k 8 23 0x6986d07d1a630c5a8cb15a314498e131c1ec628710cd2844d8911962744c8e12cc1cc3886a902196508629460564c8dd11e1965989b05f24ce50490be24c509d609b1662d4618ad1426481593216653830c2b3543ac931c23348b0728563244984e93623c708992dc1a66289919a2b4498629aa2844d84c8d509a728628e51865993e1361f4418dd0cd1aa4c89d19232c458c31a61a6438408cb1ca2344c96e1aa334c70d329c7599e055146638771ba08d31c418bf394758cf0e51a6408758d316a4e8678e52642644e9aa1d634c9f2c419e31ceb1962dc708d336c056728eb1263844f89d1a6192678b70e51d6274698d52c4658b5067902394cd25c2dc6987f04c856668e1186244568dd2ec0e2324eb16223c568811123846a89d12e27c678b707f1c25d8cd18614e5a97a18e374628e10e11865a86488117e2346290e19e3289f0c51ba588db17a2ec6683846516a2cc6d8cd25cc1))
set_option maxHeartbeats 8000000 in
private theorem closed_11_25 : ClosedState 11 238 (0x100000008000000000000000000800, 0x4000000000000000000000000004a1800000000000000000000000000) :=
(br 85
(k 6 20 0x648478eb0e21e44084d17e324c51b61626e89f13230434c758971322dc608c91b64d8e10728cb2342e8e11923044c99a19a27c6097a19a394bb0bf132244d5)
closed_11_24)
set_option maxHeartbeats 8000000 in
private theorem closed_11_26 : ClosedState 11 238 (0x100000008000000000000000000800, 0x4000000000000000000000000004a1000000000000000000000000000) :=
(br 107
(k 5 13 0x12627c6488b0c719224cb311236c6783688916233c4d98229c33c538c92b4558bd)
closed_11_25)
set_option maxHeartbeats 8000000 in
private theorem closed_11_27 : ClosedState 11 238 (0x100000008000000000000000000800, 0x4000000000000000000000000004a0000000000000000000000000000) :=
(br 108
(k 0 0 0x0)
closed_11_26)
set_option maxHeartbeats 8000000 in
private theorem closed_11_28 : ClosedState 11 238 (0x100000000000000000000000000800, 0x4000000000000000000000000004b0e00008dc0680000000000000000) :=
(br 104
(k 5 13 0xbf19a2f42dc990fa2ac588608eb19e548728eb24c4a85f8eb23c3946695a11e2dcb5)
(k 8 21 0x5b8991dc1865e8548d91866592e12e1a46c8c524c30c5b91e17a18a30c6e8bd32c4c95636c3146e8b70cb2ac518c91b61ca619060d911e2ec36c4c8da0c63ac7d1ba658c926c25cc10a912e2d46488f1861f4c705e8c119a448c718a2ec2ec990ba18a31c5e9265f8264dd18a31c6684c95630c2243788f1ba2646196e2fcb30c91ca31c31c558db0fa32c8f1662dc3047297e5886c8bd17624c4889706e9662c4629362a4314bf2b4132324b70e51ba5d8268dd13226c3c86317665811e5486d0f224426897394518c11262ecbf0bf1965885f95a0ab334608ad1763245196636c24c5f98e4082f4588eb132244568a930c5a8478992dc24c5897e0bd2d4758911521864d8bf15617a2fc930eb1ba3b8b132c33419a2495a2445a8589965986e97636c1b63743488124c5e8bb1866085f8ad18a30c6c98e3247f0c71863ac186728c71d6548cd17a17a6082dcbd22417e608c71ca324668532b4cf))
set_option maxHeartbeats 8000000 in
private theorem closed_11_29 : ClosedState 11 238 (0x100000000000000000000000000800, 0x4000000000000000000000000004b0c00008dc0680000000000000000) :=
(br 105
(k 5 12 0xc72c44085f91e1a424ccf16e32c6685896a16e4c8e5)
closed_11_28)
set_option maxHeartbeats 8000000 in
private theorem closed_11_30 : ClosedState 11 238 (0x100000000000000000000000000800, 0x4000000000000000000000000004b0800008dc0680000000000000000) :=
(br 106
(k 6 16 0x1862ec5a8dd1b633c588770a916a498bf1322b4394678bf0664d86696617e6885e8bf1222644d8b30ba2b4ab)
closed_11_29)
set_option maxHeartbeats 8000000 in
private theorem closed_11_31 : ClosedState 11 238 (0x100000000000000000000000000800, 0x4000000000000000000000000004b08000085c0680000000000000000) :=
(br 83
(k 7 18 0x374a90ea23c32c698ab1363acc50758d3314728c724c0ea364dd0fe6086588f1ba1a4bd0bd2d41223143e889136338d336c3645e88f2e417a314b72fc0fa30ce518231c5b9920ea3ac4c87b1122cc7288f3442f46c8d312636c5f95a1d6192608d31ba678d5)
closed_11_30)
set_option maxHeartbeats 8000000 in
private theorem closed_11_32 : ClosedState 11 238 (0x100000000000000000000000000800, 0x4000000000000000000000000004b08000081c0680000000000000000) :=
(br 82
(k 7 18 0xd917a3946484b8bf1aa4c85e8d91923e8db0eb1ca678558bb3340ab1663f9ba2fcc51721ca314668bb32c0d91963744b85628c5f8f25b86c88f0cd2fc6585319e3545b9a20ce394b10ad1a223c5f85f97633c668e518a698668d31623241a24997e2e4629820c33946c8eb1262ec698b70e52c46d8499a2304b5)
closed_11_31)
set_option maxHeartbeats 8000000 in
private theorem closed_11_33 : ClosedState 11 238 (0x100000000000000000000000000800, 0x4000000000000000000000000004b08000081c0600000000000000000) :=
(br 67
(k 7 18 0x5f1822e420ccf14e196628658bb182364a505b8a51762acd9334334528b30cd31c538db2d41b23c8671262c4558bf0931b2608db0d925c5186c97233cdd03c91e33c6e992067982498529b2568628cb16211e2fc3f94a29c334b515a33cd10699261a630cd915a314d5)
closed_11_32)
set_option maxHeartbeats 8000000 in
private theorem closed_11_34 : ClosedState 11 238 (0x100000000000000000000000000800, 0x4000000000000000000000000004b08000080c0600000000000000000) :=
(br 80
(k 7 18 0x30c698d119a0f234c6089b1ba678618b723c3ac698cd19e6584988310e1cc5189b1ba4085b8cf0ee36c598c11fc1dc208d111230ca706099e29c6d8b91ba3ac3f8b72f40b33346094a2dc5c8db17a29cbf0dd1822f4528b919a2fc2fc891b23ace50bb19a26c4388f1222dc6199209b10e678bf1a6394618751ba2d4ad0bf12233c568db3543544a8cd16a2b4324679822e42646697e32cc7)
closed_11_33)
set_option maxHeartbeats 8000000 in
private theorem closed_11_35 : ClosedState 11 238 (0x100000000000000000000000000800, 0x4000000000000000000000000004b0800008040600000000000000000) :=
(br 79
(k 8 22 0x1662fc328c63546786c8e519e2f44b8cb30c758618fe0cb3346a8c31d63643e8dd26c3945f88f1361225988114230c4c82ec79294b709117e1044186910e26c758b91aa1f46794e0e230c6a8bd2ac6d85289b15630c6d8970ba29c488991ca6986a8dd2c4186528811b22cc348b114e14e5e8751b6608728c310634c598bf15614a1aca31623543645586510e6098a0658be3345f98a3547286a94230c7598e0fa304628bf14e36c618508bf18a638970c51ca0fc4d8a71b22c4d32b41d43e8bd17e21c628a316e0d3334728c30bf3044394a16630c7595a2c4d1)
closed_11_34)
set_option maxHeartbeats 8000000 in
private theorem closed_11_36 : ClosedState 11 238 (0x100000000000000000000000000800, 0x4000000000000000000000000004b0800008000600000000000000000) :=
(br 78
(k 8 30 0x3644b86d0ae2547289911e5b87b1061ba1ecb31a21a23143a9d628432c598d12d42845a8eb0ae4d8c91aa1b23acdb0b71a22644889516627c758a51b63546e9761121ec3887f12a23c688a116a20c348d91b6354628eb2f409f16e6e996344648bd2c41a22ec409962846d8c509716e3946a8db18a1ccbd0d12c4bf0db0fa2fcc10324e51d6074598dd32c1664d8d11061f4438eb17e508158632f426c68982678588c91d62ec1925099e3545f95a15a2fc608bd06e8565b85f976354a90cb1422dc648710d50fa324b5152638d3)
closed_11_35)
set_option maxHeartbeats 8000000 in
private theorem closed_11_37 : ClosedState 11 238 (0x80000008000000000000000000800, 0x400000000000000000000000000520000000000000000000000000000) :=
(br 105
(k 5 12 0x26c6a8c91ae0db1246694e25c4c8bb05f19a3446d9521be2a4568891a235c6a9661924f85b8ad19e234c7)
(k 8 27 0x3142c489106234538cf14a2ac709be1d637c3249b0a9192598a7354384648628c91ca2043693636c3acd70c918a384b31a24f86a8d10c52943549d1ae1762cc992fc1922fcd11361843a88d1c230c538911b61d61f4709662746f89f1ae354a30629ca2fc678b11b62a45d8971d61b6324688c527cb90479c22946d8c90db3ac4e8d712e0df384cf1aa1b633c729721d64d95a1be354dd0bf0a520c4b88f0d61f4438910ea2c4538d71121aa408a319230c384ad0d12e41ae418891d628c648b11724f8dd1be608384c50ae1cc3586119e192458a31362ac5889d1ba36c688458d117228c6498235cb509911e26c448c1172324394529a235cb705516630c4986d1ca19230cdb1d6314324d10db2d4708314bf1921d4709822c43846893a182548cf0b711a28c6e8e127cc70ab182136408d10c32644f8b90cf15630c5c8c128c344b509b2eccd))
set_option maxHeartbeats 8000000 in
private theorem closed_11_38 : ClosedState 11 238 (0x80000000000800000000000000800, 0x400000000000000000000000000520840008001000000000000000000) :=
(br 98
(k 6 12 0x558eb186186394648649d62cc8b0b31925a8758df2a436c3589331c6886f8c32fc1ca658d114a27c568eb1be2fcc1)
(k 8 24 0xcb1a20a22ac708c91622e4b510a36c5e85b8cb1c2344733942dc4b89f16a324678e534c02b3446496e1ca658729b6458698e51b616a598698e51b65e9461926185989b11a3243e8a31862f41d4689422d4324cf1c2638324d31ba3847287096a2dcad0a31a63745289318e1662e47097a172384b514236cdf0b90da2d42d4931460ea3b89f1163442d4a115616a5986d96e08a1b42c8ab16e2d45c8d3126569d6166254568ab1961622f4df0e1394618658d13aca70709ca37c398d11d622c638db2fc0b51ca2f88b32c5187289a374648df0db1565e8728eb2b432c648ad1122f4c717e548658a515630c568b71a616e34c528c324c32c648fa2f432c4f8b71462846488b31c1d6284a516e29c28cbd34431c648d315a5a8648c31963444a8b53742c45a8ab15a25c618a313e32ce105b8b53946397e37cc1))
set_option maxHeartbeats 8000000 in
private theorem closed_11_39 : ClosedState 11 238 (0x80000000000800000000000000800, 0x400000000000000000000000000520800008001000000000000000000) :=
(br 102
(k 5 11 0x2c45e8c929c2ace50b11be324388b51465486089b14630c891d61322e46f8891d630cc50cb15228cc7)
closed_11_38)
set_option maxHeartbeats 8000000 in
private theorem closed_11_40 : ClosedState 11 238 (0x80000000000800000000000000800, 0x400000000000000000000000000520000008001000000000000000000) :=
(br 107
(k 4 11 0x16a7585a9a61621a46288917e608c3146374668e1)
closed_11_39)
set_option maxHeartbeats 8000000 in
private theorem closed_11_41 : ClosedState 11 238 (0x80000000000000000000000000800, 0x400000000000000000000000000526a0000df81982000000000000000) :=
(br 89
(k 7 15 0x1160d52c45f8e51a24e8409320d52c4648811c23449708b1be1e44089b09d136728ab0d133c324bf214354728b7156344408c90fa5e86489715622c408d110a1acb50d51d62dc618bd25412e6f8e517a24cb90df1ca2fc638cb16a22c7089d0e125cbb)
(k 8 20 0x1560e137c608bb0be1dc6a92a162314728971c22eccb0c51562f4eb0df1d63544b8bd26430c264bd18e304708378cf18e25c6f8d51c26585e8b1314831920d518231cab13a688618c118e18e3ac6a8e118230c378df32c2acd10c91626292619e1825589d09d156348bd0851aa32c81186156758c90ab264bf06f8cd1ca2044b8932c46382c4618e53344b8e11aa31cab0b13ac32c691a22fc648558bb13a31c5f8c51925a9361321d4628678b118a3949b0c52d439430c6f9763145a8c11dc6889305d8c633cbf0cd2f4b90d5186334758708df304648bd0bd19a688728c12e44c86897e5b831ccd1aa2fc628e518238419e668eb0c131c6f962162334628c912e31c7086097e0bf32c9b2d4324618992f43944b87317a31c4c8c92dc7d))
set_option maxHeartbeats 8000000 in
private theorem closed_11_42 : ClosedState 11 238 (0x80000000000000000000000000800, 0x400000000000000000000000000526a0000df81980000000000000000) :=
(br 61
(k 6 13 0x132658b71a2192428ab3942547098e1563144189d0f23245b9d616e2cc5a9761d62344c8cf18e2745a8bb192668628b317e2f4b90951a2274618b919a324c1)
closed_11_41)
set_option maxHeartbeats 8000000 in
private theorem closed_11_43 : ClosedState 11 238 (0x80000000000000000000000000800, 0x400000000000000000000000000526a00009f81980000000000000000) :=
(br 86
(k 6 16 0x9d19a25c2589513624c3946f9c23545a830cc716a32c708c5126648324c506391626c4b9622544989d16e7587597e0ab1dc6686f1ca2fc498c912e37cc10588eb0b64a86d1ca19e498752e42dc558b318633cbd)
closed_11_42)
set_option maxHeartbeats 8000000 in
private theorem closed_11_44 : ClosedState 11 238 (0x80000000000000000000000000800, 0x400000000000000000000000000526a00008f81980000000000000000) :=
(br 84
(k 7 18 0x648c332c558618fa09712a1bccb1a2324b30c11162acc50e51621b4558971c2354df0eb182324628e12fc30c468c90cb24c6a8618e11aa324b312e568598ab0cb2c4398eb1161bc4b8951c23445f96a15a3944b97a0ea1b46889d17a2fc6289331c15611c3e996354588bd1923446f8c533430c598df18a2f46689717e5c826470996304618d51be2f4bb)
closed_11_43)
set_option maxHeartbeats 8000000 in
private theorem closed_11_45 : ClosedState 11 238 (0x80000000000000000000000000800, 0x400000000000000000000000000526800008f81980000000000000000) :=
(br 105
(k 5 14 0x408ab1d6678950ad19e26c688c724c2cc5a8b71261e4678ab12e26c458cb1825d8e5)
closed_11_44)
set_option maxHeartbeats 8000000 in
private theorem closed_11_46 : ClosedState 11 238 (0x80000000000000000000000000800, 0x400000000000000000000000000526800008f01980000000000000000) :=
(br 79
(k 7 18 0xb116e1a4628cf1922f42dcc71c216e728658b118e3245f8c53042c43c8c72ec264628b717624cdf0c70c9314304639a21c4708e517e37c2fc629765486f85892a1c45e8d10d12ac33cbf0c92dc1f49b3ac3946f8d518a344344eb13613232cbb2cc39432ccd18a2ec688658bf3042fc5e9525c8608cf19231c308931a2394d3)
closed_11_45)
set_option maxHeartbeats 8000000 in
private theorem closed_11_47 : ClosedState 11 238 (0x80000000000000000000000000800, 0x400000000000000000000000000524800008f01980000000000000000) :=
(br 109
(k 7 18 0x498728c51d63446393a34c2dc990c70ce17c699361ca30c34c58992344970d51a24f86889513a314314688cb2c432c6389b2b42790a102344498d51a618a6485913e4583246292634c6389712a3444f88b17a5486f8eb1025f8458b712e34c6f8991aa3acab0a913e5c85f8c517225cbb)
closed_11_46)
set_option maxHeartbeats 8000000 in
private theorem closed_11_48 : ClosedState 11 238 (0x80000000000000000000000000800, 0x400000000000000000000000000524800008701980000000000000000) :=
(br 83
(k 7 19 0x354628790cb19e30cb10c30398f230ccb16e3146a8df30412e658e51c237c930cd0e62b46a8e118a2f4679921263944b8df1623346a86a97a30c30cc52a43044089d1aa33c549a21a2324559b6152254398931b6126314668cf18636cb106d9623149b17e2dc5e9d61be3ac32c7918a36c688c90811be15c4595259837c791825c8468c11be2e4378ad1521926784a9661523049f1ca698384658d51d6398db18633425cb90a934c354619362dcbb)
closed_11_47)
set_option maxHeartbeats 8000000 in
private theorem closed_11_49 : ClosedState 11 238 (0x80000000000000000000000000800, 0x400000000000000000000000000524800008301980000000000000000) :=
(br 82
(k 7 18 0x176254df0cb1563845f9ca1be588728bf1724f8b71a216e3545d8cb0f2458708658e11cc3c8c50ca13e2fcb91be30cc10cb16e37c4689b1b63145f8811c2638728c71a226cc908b1aa314638c91261c237cc12b418a6f8d515a2143449d1822fc264b73ac3ac5d8e11a22646486093e2e4bd0cf1922e4688e534c136648990b218e5f8b91b6394b5)
closed_11_48)
set_option maxHeartbeats 8000000 in
private theorem closed_11_50 : ClosedState 11 238 (0x40100000000000000000000000800, 0x400000000000000000000000000780000000000000000000000000000) :=
(br 108
(k 5 16 0x1862e45689d0ee33c4788b16617235c830c32944c8a30b7284628dd)
(k 8 28 0xc120c6b8cd30c508c71c23244594a136354709761c2478931be3741c2618791ba3346f8d712623c6395a18222c4789319a2646e8e119237c5d93e1be33c458ad11e354708d72a420c4d8df19e58833cc316220c3e870952294608a11aa518648df1962ec6086b986354a70e1065992384588d7264324658c70ae384a11121865388f0d514a2c4708c328c30c709261ae3347095219a3849b06799235c6385294226c668e127c30cbb2bc1ba5688f18219e4f8a31763844d8d72cc37411c298c90d61dc418dd16631c990df1c22eca31862b437c638dd23c18e324598dd214a50c318e4a8638dd27c30c638dd26c35ca919a5c8508a71963744d8508b91925285c8b319224caf2d40ea4d81907e164284af0721366786e9521aa5c8c319a2642bc509461065996e1c22043a8b715a30430ca711e1c25886496a0b71864d8a711e2d4588c90fa3848d0cf2a4c5))
set_option maxHeartbeats 8000000 in
private theorem closed_11_51 : ClosedState 11 238 (0x40000000000200000000000000800, 0x4000000000000000000000000007801c0000000000000000000000000) :=
(br 100
(k 6 19 0x2841cccb09215c628314cb38c38c9f1c223c28c578c506a3845086d17623c2845d93e25c71972172528b50cb14617c478bf2cc18627ca331c24cb10e31860b4ab)
(k 8 23 0x6c8398cb1bc6d8a135c30c6b90626c4683187f1be26c4a83f8df1b2568418a127ca511e18638c970628d730cab0618ab214498af1421866c88f17a1b24b9721c637c658489261b46b8a10559be2844997227c4d97e19626c6b832cbd24c3d883186186568db1566386d8af19631c6f85089515635cbf3541aa2f45489f0da29cbf1b63143d88f0bd25c6c8499ae7086189518e29c508d70c31ae418b917e26c2b44694a15e294568bf1566a8508e313624c6a99618a7097606b30c6a84897223c708710e31c25d8619ae2845e86a94a36cb50691363144c8d91861b22a4618c52fc2a46c9561b236c4d89917e1c461972132638628c3156234328c71b2354a306d92e6f96e0c72e4568931762dc2e43888916e2b4d516a0d52bc9b14a364b106f8bd15a2fcc30f6186558b11c20c332c718e12d44d82fcc32dcb3))
set_option maxHeartbeats 8000000 in
private theorem closed_11_52 : ClosedState 11 238 (0x40000000000200000000000000800, 0x400000000000000000000000000780180000000000000000000000000) :=
(br 102
(k 0 0 0x0)
closed_11_51)
set_option maxHeartbeats 8000000 in
private theorem closed_11_53 : ClosedState 11 238 (0x40000000000000000000000000800, 0x4000000000000000000000000007815bc0003c0304000000000000000) :=
(br 82
(k 5 11 0x1362fc5c8b11661666d8dd0c338c850b316a244418ab1ba38c5f8b12bc2e4708cd1ba36cbd)
(k 8 19 0xe123cc11be13638cb7186498478d716611e374972f418635c9317a46825cbd0b90c637c5e8d7186498bb2fc36c4d8469861b6708cd0a91ba2cc3d8cd2fc2f45f8e12ec770b91ba35c6d8bb0f638c24c6d9621ba36c5e9664286188d0db37c6e8bf09335c30c588db1ba719061c23746b86e9b638c810b71be35c35c830df2fc2dc6e9760dd37cb308330caf05c8d71c25d86e8b5186578186249c238c8312e1ba5b830c691c635c5b8bd2cc384598e3186668468971263345b9625683a8dd1822cc7185f8b51b6498718ee17e374af0db11a2bc5b89517e374bb0468c119a2fc8515e6195618223466830cc136c4c8b71c613636cdf0df19a2d4d709715223c6686696e5e8608619722ac668b71c62f4bf0708bd2dc718c31062cc4d8bf1ae578fe1c2204618971be1b46e85b8bd16a59859982182718bb0618c1214498b72ac374718ab2fca7))
set_option maxHeartbeats 8000000 in
private theorem closed_11_54 : ClosedState 11 238 (0x40000000000000000000000000800, 0x4000000000000000000000000007815bc0001c0304000000000000000) :=
(br 81
(k 6 12 0xc116e30c5f8df1c649817cd71ba38c6190a10a5985c8971862fcbd05f9262145e8609865385f8b316e30caf)
closed_11_53)
set_option maxHeartbeats 8000000 in
private theorem closed_11_55 : ClosedState 11 238 (0x40000000000000000000000000800, 0x4000000000000000000000000007815bc0000c0304000000000000000) :=
(br 80
(k 6 17 0x1ba528810f620c3f88d1462bc2ec6088d2ac304b70db29c7085d8e314629c3d8df1c25e8bf06d9826682f4df12e1fc5a8e116e334ad)
closed_11_54)
set_option maxHeartbeats 8000000 in
private theorem closed_11_56 : ClosedState 11 238 (0x40000000000000000000000000800, 0x4000000000000000000000000007815bc000040304000000000000000) :=
(br 79
(k 7 15 0x3046f8e30b319a618e10c31be35c6695a126284b70b91ae334a90dd1423845c8d72bc3845b8711ba23c384b32f41724988517a172579460e3214304a10df2bc599561c618628cb915e2ac6e9761262142dcbd0e12845d85e9525f86b8bb0e12f46085b8c12fca7)
closed_11_55)
set_option maxHeartbeats 8000000 in
private theorem closed_11_57 : ClosedState 11 238 (0x40000000000000000000000000800, 0x4000000000000000000000000007815bc000000304000000000000000) :=
(br 78
(k 6 15 0x1ae6189f1b62ec588b31ba1323846b8bb24c3b86f8b71c61dcbd0dd1c2334a114a1021dc528bd19a2444f8a11765f85b8c312a374a3)
closed_11_56)
set_option maxHeartbeats 8000000 in
private theorem closed_11_58 : ClosedState 11 238 (0x40000000000000000000000000800, 0x4000000000000000000000000007815b8000000304000000000000000) :=
(br 98
(k 7 18 0x384a12dc3f8df0c11c21fc6e8e320c478428bb2fc2dc6093e18227c668c329c1c636c852a4588708b91ba5e84787717a3843f8a71b61c24186092230c8d0588e117a5c88f17e17a3d8c10b92a47194616e28c5d8c32ac2145e8a111e3345588d16238cad05e972204558c3152374af)
closed_11_57)
set_option maxHeartbeats 8000000 in
private theorem closed_11_59 : ClosedState 11 238 (0x40000000000000000000000000800, 0x4000000000000000000000000007815b0000000304000000000000000) :=
(br 99
(k 6 15 0x5f8e31ae2346194611a2fc6e8a70e3314c10e30b928c598391763346189516236cb71c218a30c709561ba29c628e30e3234ad05798a2f4668611ba1c6608ab14a2fc6b87194e384a1)
closed_11_58)
set_option maxHeartbeats 8000000 in
private theorem closed_11_60 : ClosedState 11 238 (0x40000000000000000000000000800, 0x4000000000000000000000000007815b0000000300000000000000000) :=
(br 62
(k 7 18 0x428931022bc508628e131c5f8971ba0a718a5b8cd0e131c3188118637c6d9820c32a417e3749310a608a319a5985b8ab1be186304a712631c384b32b430c31c6e966194628628df3845686d8ee1c25f9720bf3844d8cd1ba36cd70d71be06f9267096637424cb915236cb50a71863845985b8c7032498a10e11342ccc10c318a518608db2d4bd0b91421be558b51c22f4384418b30ae5685f8e1304a5)
closed_11_59)
set_option maxHeartbeats 8000000 in
private theorem closed_11_61 : ClosedState 11 238 (0x40000000000000000000000000800, 0x4000000000000000000000000007815a0000000300000000000000000) :=
(br 100
(k 7 25 0x6f9722744f90a2f4508970f61bc37c638e21061d45089d1f46e85c8dd0e21f43d8c32643745591e1827186e91a0e12843e89917223c5592617e384618ab0df1f45e87193e5382fcdf11a29c618ab2bc284488e114e2bc478bf1ba2ac7198a1ba17a608931c23144c8af1be548628bb1be3046396218228c2c8bb2cc314578991662e4b5)
closed_11_60)
set_option maxHeartbeats 8000000 in
private theorem closed_11_62 : ClosedState 11 238 (0x40000000000000000000000000800, 0x400000000000000000000000000781580000000300000000000000000) :=
(br 101
(k 8 26 0xc31b616e07b274c31222d4a91c616a234718db29c36c6192e1521a43a8c11c64d830c2c8565582c8ab1e42ac36c9b1023345e9421562843145487b2dc5e8fa0bd1b65a8c30b21425585097e498508970f223c36cb516e4c8548750da234508e31261c64c87d1824a8274c31c62ac3e94617a0643c8ab1be23c4989535c2f46689912a2dc718bf31c2ac6389d0ab254498970ab07e314638a92342dca11c62f46b95a152284518b51c62b42d89908f244af0c317a2d43e82d46918e1fc5e95a2bc6b8990c316a35c952cc1325b8bd1822fcbb03b9861563e8990c518657837c9318a2bc4b87b284c905e88d1061acc314226c5a87d1be27430c7187d2b4a5)
closed_11_61)
set_option maxHeartbeats 8000000 in
private theorem closed_11_63 : ClosedState 11 238 (0x20000008000000000000000000800, 0x4000000000000000000000000005c1000000000000000000000000000) :=
(br 84
(k 6 12 0xcf18632c5b9be19e2c46f8bd3043746a8cf1c25386f8c126c3047098e12e374b30dd13e234678b118e698d7)
(k 8 30 0x3ac6189d0c329437c6a8688f21645690620448837cd112235ca111a0bd35c468cf122458e118e0e12b46185694237c6798217a2043a88d1be35c8f0bd1c22943b88f1861aa294709425a813a2d95a1dc31c5e90622435c5691e5b850881166234608df0ee1d437cd516a4d86a8cf13a37c6b8b51a24b8758d114a2d44f8cf1425586f86b90a3046386090e1be508b52e421c6a8b70e230c4489715627c35cb9142274bb0a119e354354a516a6982945e8930e2688d309d204488c71c22dc6089b0e12846b86f912354a30d31be3846b8b70b71ae478c10b72e4b1023c8d14230cc118e6d837ccf1a62444f8c311e224438a515a2c41c2698cf2cc5c8db17a6e81c2569823ac618df1121be2d4528eb1c25e8438c32845585594634c2d4b91ba5f833c5c8d72c4448e115a2746e8bb1b630c2b4d529c089374df1a62fc638eb1a23041a2068c119e354ad0891a211a5088b1be30c55875294cb))
set_option maxHeartbeats 8000000 in
private theorem closed_11_64 : ClosedState 11 238 (0x20000008000000000000000000800, 0x4000000000000000000000000005c0000000000000000000000000000) :=
(br 108
(k 0 0 0x0)
closed_11_63)
set_option maxHeartbeats 8000000 in
private theorem closed_11_65 : ClosedState 11 238 (0x20000000000000000000000000800, 0x4000000000000000000000000005c60b0018060d10000000000000000) :=
(br 104
(k 6 12 0x18e34c6186b92a2642b46f8bd186354870699ae5b8569060c72b4528b71662f47093e1aa2d44a837c932b4a70d50d62847589914e35c6986f93e5584f8bd1c234ca3)
(k 8 21 0x214498d72e45481ae6a9723f86f8eb2f437cd905c90a1ae2ecbd0d51be4995604a9866f96a16a2f4b70459761442d87909f172354ab1662dc5a95a0c33546b8d91562dc5a86c95a5381e4b715634c5a8d50bd1862e49f0b91aa5694a1b234c6a8ab28c2e435ceb0d52d4518a70da3646986995616a30c4f9760b51462ec4f8ce5e86f8bb16a569421aa0c313e458671521e46c9be1423643a94e34c37cb50c312a37c5c8bd2dc569060598ab37c5b8a32f43c85c87f14e2ec758791b25a82f4a32840792dc338a73646b8bb16a384ad0bd294bf0368b92dc508a709a25c5f8ad1be6085186a8bb1721b49f10a3045a8c306b9a63048709f18635ca91d60931323f89513e2f4b7069926176508b51b22f4bf0c11ae3ac5b8852b4c50498a513e2d46c9be0df21c5f9823845485a94e17635c5f8a912217a458a716a568628991be2d45d8ad2dc2dc698e128cc7))
set_option maxHeartbeats 8000000 in
private theorem closed_11_66 : ClosedState 11 238 (0x20000000000000000000000000800, 0x4000000000000000000000000005c60b0018020d10000000000000000) :=
(br 78
(k 7 18 0x16a6f89f14a1fc6898628c628618a312e254d70d513e314bb0bd18a364508c12fc37c284a31a2384c706098627c6c8991a25384f8750f6284688df1822ec638912b4122498d90ee3145386b8c52fc5289717a5b85e8c518e25c708bb1ae548d3)
closed_11_65)
set_option maxHeartbeats 8000000 in
private theorem closed_11_67 : ClosedState 11 238 (0x20000000000000000000000000800, 0x4000000000000000000000000005c60b0018000d10000000000000000) :=
(br 77
(k 7 16 0x13a37c5a86a8d713e2eca10c10b51526f8c730c1aa4986f9b25b827cd518e5c83049306f2842dc3b93a628628b518237c3ac5a98e1c26b8b92b42946b8b71222d44186f8d92b4ab0c716e2e46b88b14a254618c51821be31cb513a28c709a20e1364688df12e34c5c8eb1823545a84c8b92aca7)
closed_11_66)
set_option maxHeartbeats 8000000 in
private theorem closed_11_68 : ClosedState 11 238 (0x20000000000000000000000000800, 0x4000000000000000000000000005c60b0018000510000000000000000) :=
(br 71
(k 7 15 0x17a6381421bc4997a6f9861be608e105b1a62ac7086f1066886f8c116a384a70bd1b231c688992dc2743288713e2f46f85a8a130c558c72fc0bf364a11a22ac5b8eb35c29c6b89b18e2a431cb316e5684c8b70758ce438bd18618e21c6197e304c5)
closed_11_67)
set_option maxHeartbeats 8000000 in
private theorem closed_11_69 : ClosedState 11 238 (0x20000000000000000000000000800, 0x4000000000000000000000000005c60b0018000110000000000000000) :=
(br 70
(k 7 17 0x14234c49875136304478b517a17a3ac4b8e12ec1a23545c92616a5e96e0d31ae5c8b716a3aca70c11d617a5b8b531413e2d4df0b918a2d4ad14e34c608608df1222d4a50bd16a2b4b71c26385c8eb1be3846b8d312a5485e89316a16a34cd10eb11e24c5a98a2dc529560910f62745a97a34c608569c2182508438e10f22d4c51762acbf)
closed_11_68)
set_option maxHeartbeats 8000000 in
private theorem closed_11_70 : ClosedState 11 238 (0x20000000000000000000000000800, 0x4000000000000000000000000005c60b0018000010000000000000000) :=
(br 68
(k 7 17 0xbb1ae0932dc4298a2cc214499721461fc478b716619cd109510635c4e8b709d1be488c33541165589316623c618c711a18e294a110e5e822c4e97a3145187b176284244c712e29c59822cdf1765c8c31d65f82e4df1d63643acc518e23c548b714e27437c63966354ad)
closed_11_69)
set_option maxHeartbeats 8000000 in
private theorem closed_11_71 : ClosedState 11 238 (0x20000000000000000000000000800, 0x4000000000000000000000000005c60a0018000010000000000000000) :=
(br 100
(k 7 19 0x13e628c728c6a83c89d2dc274910b70de6984e8bf1a65d8c304896e5a8568638a316a4e8d323c1d65b8d51a21426991a18e2fc4e89106b8bf3ac6c88f2b4318b518634c8b0a50ea1bc438851ae4b86284f9aa23c5c8ab0b728c27c458d52b49b06c95a27c5f8871ae2743b8a31423546194e11e21c4b8c318e35c5388d0eb0b63146b95a54830cb718e2b45f8a10c325c2dc6a8bf29cc1)
closed_11_70)
set_option maxHeartbeats 8000000 in
private theorem closed_11_72 : ClosedState 11 238 (0x20000000000000000000000000800, 0x4000000000000000000000000005c6020018000010000000000000000) :=
(br 103
(k 7 16 0x1be1e4538c716a2cc37c9916e1d62dc4f8a114e25c598b525437c5389b16e1a4598a917a35c6a9461a228422cbd0bd28c34cb321c34cc105e9d634c468d718a10e3f86b9461824b8c32fc35c7095a0c131c368a31a6314548bd16a35cc9)
closed_11_71)
set_option maxHeartbeats 8000000 in
private theorem closed_11_73 : ClosedState 11 238 (0x20000000000000000000000000800, 0x4000000000000000000000000005c6020018000000000000000000000) :=
(br 64
(k 7 19 0xd714e2ecd90ad16e2646198e186488e10b71c25f84988f0ae1bc4389f16e2a4688d528c5586c8618e131cb50b71aa30c5a8ad17e2aca50a334c2fc6c89517628c28c5396a34cb304710e2dc3689b11a3844785b8a7254628ad056926364bf05d15a599821c21aa6989918a344618d733c2dc5a8c314a2b45d8ab1a62ccdf)
closed_11_72)
set_option maxHeartbeats 8000000 in
private theorem closed_11_74 : ClosedState 11 238 (0x200000000000000000000000000800, 0x4000000000000000000000000005e0ab8888008001000000000000000) :=
(br 76
(k 5 12 0xd122ca31c226c6c8d519a1be354bb06690a364344bd29c3646d8bb2ac3546e89d11e364538ab05f2ecb3)
(k 8 21 0x14a2746291e2c4dd1b222c708870ad18a6a8589be11e2f417a459be20c708d90bd126224418e11b2588d528c304508d91462e45886a99a3445e93e12617a1ba5885513e2e4478e10fa36cdf1223043046a9863346c86a98a538334951061826e8518db37c384459b21aa314608cd1a2274448669862446d8df1b25386c8931b647808a669aa182508db1ba37c9f0d51ba36c5188f1be14e6185e8c119a28cc50c50921a46c8c32143346f91218a5296218237c708d5116244a92cc0c115a5e8e11523144a8b337420c4487f19a2b4489aa1c2304668c31aa2144493e106334468951262246c891172538568b3172374619be14e37cdb2ac1262845e9be3846c86a93e23c2485c94e37413e314619aa2b4448dd274bb0df1aa314708538e11be2a46a86698a36cab0911b63343549f2cc364688dd2ec9b))
set_option maxHeartbeats 8000000 in
private theorem closed_11_75 : ClosedState 11 238 (0x200000000000000000000000000800, 0x4000000000000000000000000005e0ab8888000001000000000000000) :=
(br 75
(k 5 11 0xc31622e42e49f14617a2c45a8dd2cc1be5e8b918628ca71b61b630ccd0dd1aa5d8d1)
closed_11_74)
set_option maxHeartbeats 8000000 in
private theorem closed_11_76 : ClosedState 11 238 (0x200000000000000000000000000800, 0x4000000000000000000000000005e0ab8888000000000000000000000) :=
(br 60
(k 6 16 0x6a8a90dd28c374990c5132488a50a51622a4ad0b918a294588e114e6f84c8e1126364569561aa2ac4a85d0d233437c4f9623745289b13228c37c628dd1c2608458dd2a4b304f9aa374bb)
closed_11_75)
set_option maxHeartbeats 8000000 in
private theorem closed_11_77 : ClosedState 11 238 (0x200000000000000000000000000800, 0x4000000000000000000000000005e0ab8880000000000000000000000) :=
(br 87
(k 7 18 0x30c5d8df1aa18a20c3d8691722645d97a1262144d8a713237cdb12e0be2f4d10df186344344830c535437cdb22c2e46d8bb11226c6893e0d53144f8db0a530c264bb2840790ee294469c2628d11b63741f45c8df18a344bd0dd1a24f868942354a30c10d120c4889f05e89217c348df13e518d51161ba508688d52642ec6892e598628d11aa36c34499136558d9)
closed_11_76)
set_option maxHeartbeats 8000000 in
private theorem closed_11_78 : ClosedState 11 238 (0x200000000000000000000000000800, 0x4000000000000000000000000005e0aa8880000000000000000000000) :=
(br 100
(k 6 21 0x344628b911a2c43448b13226caf15610e0f4bb1221be478d91c23343345c8bd176344970af19a2145e8d11aa4f822c3a88913e2d45d8691c26f8970ce2bc588d919a354a30cd1a227c478db1c2598578d516a37cc1)
closed_11_77)
set_option maxHeartbeats 8000000 in
private theorem closed_11_79 : ClosedState 11 238 (0x200000000000000000000000000800, 0x4000000000000000000000000005e0aa8800000000000000000000000) :=
(br 91
(k 7 18 0x15e0da15a708b91dc648cd0d50d23242b89917226cd90668d911e324c52ec2b4708af11e26c5c92618a6f8dd07095a374a90931b2538284629aa37c6692a1362e41aa4994e284668d927c2e42b48f0be37c4d8a736c3541085718219a29c708dd27c354c31be36c1b43f8311b6528990cd324b3)
closed_11_78)
set_option maxHeartbeats 8000000 in
private theorem closed_11_80 : ClosedState 11 238 (0x200000000000000000000000000800, 0x4000000000000000000000000005e0aa8000000000000000000000000) :=
(br 95
(k 7 25 0x3246d8891662ac619be17a2ac4a8630f63346e8b5186568429822941521b4d92dc3645b8db1861645492210a0da344d923c37c5b8cd15a304648fe1b22dc9b0850d22f4a31c210a26c3e8cd186254688bd1c24f8274bd1b62dc618e12843445e8db0bd2744b8d92bc186518b70df16e5a8c129c17a6f86f8c31c2568c10e117c36caf14a588294db1a2334708ab12a374bb)
closed_11_79)
set_option maxHeartbeats 8000000 in
private theorem closed_11_81 : ClosedState 11 238 (0x200000000000000000000000000800, 0x4000000000000000000000000005e0aa0000000000000000000000000) :=
(br 99
(k 8 28 0xbd0c91fc5a88d1dc2385f0d11ac6188f1363548b0dd1262e44789b2bc2342bc5c93622c3448f0b924c3545e8932ac670374892b44989911e2e4a118a0c32b42644d8ae1ac5088718a4186a8db13223c4d8b90da3249106f9aa26c648b91b63449f06f97a27c528b71a24a8488952cc2544488318636c5c94e1be2f4438c90df27c599622a40ce6f8db0c916245836c7f23c4d8b51ba2a45397e18a2f4648990d62542cc3d09229c688688c91aa558bf1ba5d8e1)
closed_11_80)
set_option maxHeartbeats 8000000 in
private theorem closed_11_82 : ClosedState 11 238 (0x10000000000000000000000000800, 0x4000000000000000000000000007e0445c00000000000000000000000) :=
(br 93
(k 7 25 0x578d9152324498d71961be3646b8659260ad136679525c82b46190a21c6489923c15a678c31963b82e4851521443a8e607f1ae6f8d91862f8b506b99e4089d06f8d31ae678b5192364a506c95a2645c89316a30c6892e1a630c679221721d46c88f1a225c5a9661be51835c688ad37c6c9560df196678ab1864f8698df166538658b50d3152568ab14e5b8dd)
(k 8 21 0x37c37c6d96a36433c6e8b512e2bc4a8d72a434c318730af2a437c871162546c8698c911e25c6c8dd27cad0c9034cad2bc6c8d711e2844a99e374a70d91362344a8ad1ba29cab0679a6364c30df1b229c528d31b633c37cad1ba5886d8951ba0b11b6528d912a284548870f6678d10ad3246186f85512e3446e95659819e1ecaf2743e8b314213a1044c8dd29c27c5992e35c558c30dd1864a8688d90ee1ec4989d0d91a23294a0d91862ac0d2b437c8d0d715a4599615a0df2b45489511667879186244648b507b16a374a715619633c6b87b186498990a71ae36c6194626c194478dd2c436ca52dc15e0c2234268c933c588a31666f8328c31ae24c5186f90e25c3d8ad1362d4d90d70c62cc36cb50ea374a7083156234598930f626c688a316a36c6e8d72a4b9))
set_option maxHeartbeats 8000000 in
private theorem closed_11_83 : ClosedState 11 238 (0x10000000000000000000000000800, 0x4000000000000000000000000007e0405c00000000000000000000000) :=
(br 102
(k 7 18 0x32c3c88313230c1865699e3746c8df0d316a478568b51a24b832c618a12bc4b8751ba37c649461b619636c4091e1b25786d90e1b64b86f99e5586584a8872b4558a31922d46c8df2a432c30cad1462646e8af15237c33cc916a0cf3643c8b50aa37c4b95634ca70df14a1b4698dd19e0dd2746995a588578cb0cb29c6485793637cb70ad1a2374538c30da364bb)
closed_11_82)
set_option maxHeartbeats 8000000 in
private theorem closed_11_84 : ClosedState 11 238 (0x10000000000000000000000000800, 0x4000000000000000000000000007e0005c00000000000000000000000) :=
(br 106
(k 7 16 0xcf16a0cf2b4871ba1a65b8d71a237c37c6c8dd1ae2e4930b726c3345c8df16a2dca50b727c2dc498d72c4274548cf0ad196698b51be2e42a46f8b52c44f8dd29c19c3348b0df25c4f9561be34c5b8cf0cf12e2dc790df28437c9b1862d41862d4d91a6438508df27cb3)
closed_11_83)
set_option maxHeartbeats 8000000 in
private theorem closed_11_85 : ClosedState 11 238 (0x10000000000000000000000000800, 0x4000000000000000000000000007e0005800000000000000000000000) :=
(br 94
(k 7 22 0x6f8c924c618ad1aa2446d8cd0ea19a4386892e0ea2cc488830c2334af06a99a37c348b319234c9d13e1be2b4648cd1b66c8688c313a334658a51563644f8c91ba5d86c8cd1be18632c508930f64b8d51ba5384385d94e1dc36c5d95e37ca90599be27c3e8c31b63345785794e2a46e9621762b4598db19a3745396e0831aa1624a8b71666f8cb0ad2a4648dd14230cb9)
closed_11_84)
set_option maxHeartbeats 8000000 in
private theorem closed_11_86 : ClosedState 11 238 (0x10000000000000000000000000800, 0x4000000000000000000000000007e0005000000000000000000000000) :=
(br 95
(k 7 19 0x11e2ac6d8b91aa32417a6a8971b62e45589f29c2f46d86a8ab11a2443b8c916e36cdf06a9a65a86d8d72bc4b89f1724983c85089f34c6b8931a236ccf0df15a33c548bd0f25981322bc5384b0c65585913636cdf1a61ec678a913e2b42a4b32c423c6b8b50e2204558b112e27c2c43b95a2ccbb)
closed_11_85)
set_option maxHeartbeats 8000000 in
private theorem closed_11_87 : ClosedState 11 238 (0x10000000000000000000000000800, 0x4000000000000000000000000007e0004000000000000000000000000) :=
(br 96
(k 8 24 0x7b18633cad0364af2b4618ee20c35c5289d1fc6a87d1ba1ba2b4458a50ad1526792e1763642946499e2c46e91e19e3646a85d14a32433ca91ba4d8a30dd18633426c658d70f2204468a533c5e92a0ea2f45786594a3544b92617633c648d3186204548dd17a5b832ccf16e20c2dc951461ae6a85917a17a364418c315e5693e17a24c668679623545d8b71ba5585b8dd15a244648d90d527c578bb2cc1f44a8b71ba5a834c4785b192678b315a154668bb0bb25c6b8af0b12d4bf03c8ad0c635ccf0d72ec598dd1b25c8df)
closed_11_86)
set_option maxHeartbeats 8000000 in
private theorem closed_11_88 : ClosedState 11 238 (0x10000000000000000000000000800, 0x4000000000000000000000000007e0000000000000000000000000000) :=
(br 98
(k 7 17 0x30c538b30ee1162749f1722f429c7f15a36c6a9b214a2dc408bb0da3746d8a31b26685c8b715e15e1ec58906244598bf0b117e2346a9460af1465f8b716626c5c8dd19633c930bf1262ccb50b32746c8598831963649f0d92b4c1)
closed_11_87)
set_option maxHeartbeats 8000000 in
private theorem closed_11_89 : ClosedState 11 238 (0x8000000000000000000000000800, 0x4000000000000000000000000007f2a20a0000fc00000000000000000) :=
(br 94
(k 6 14 0x11628c28c4e8c719e2b4438d914a648cd1621a25a86888914a354598cd0ce186569420a73446a86194219a5b8a914a31cab)
(k 8 18 0x2e46789f1aa1aa1922c49f0c931c678cd22c19e314c90da364364b126c528618a51ba0d118a22cc926c5c8d92bc136428d914a13630c6c95e418588c30b118631cdd1023442bc68972334172344c92846a946186334518618cd14a4f86c9360f23348b0d92bc448588c313e334b90dd284b30dd19e2e4528c91a21a24d8619625a8628b51ba0c92bc6c93608b3245893a0c918a588d12e41ba324b11a21d49f03446399216c368d926c4f8c31725086c94a0c519e6c8a12ccb706c9362d45186a9420d53245a8a10da3746c95e15e2d46c966538083144c530c688dd0c31b2344af0c918633c688cd27c1a233c9b29c5c86a8b11ba33c669661ba344b71465486e8588b317229c439b20b93545a889136374618d92bc1aa688c31721ba539420a7344678cd2dc354a30d9294ab))
set_option maxHeartbeats 8000000 in
private theorem closed_11_90 : ClosedState 11 238 (0x8000000000000000000000000800, 0x4000000000000000000000000007f2220a0000fc00000000000000000) :=
(br 107
(k 6 14 0x508419b2204448d11321a24d8284c32cc112689561422dc528b30da2ac9f05091626c358c91022d44f8ab1661b4a306e9b2344a70448d518a688a7166364af)
closed_11_89)
set_option maxHeartbeats 8000000 in
private theorem closed_11_91 : ClosedState 11 238 (0x8000000000000000000000000800, 0x4000000000000000000000000007f2220a00007c00000000000000000) :=
(br 75
(k 6 17 0x1b230c5886197218627c568dd2cc3746b8b92a41aa5c8dd0fa2f44489b0ea2b46b9561ba538558a70c222c618bd102678a30b10c2204508c316628cb70bd14226c648c30b6668d1)
closed_11_90)
set_option maxHeartbeats 8000000 in
private theorem closed_11_92 : ClosedState 11 238 (0x8000000000000000000000000800, 0x4000000000000000000000000007f2220a00003c00000000000000000) :=
(br 74
(k 6 13 0x35cd91423146a86697a1ae2f4558d52942b4688d529c1866c8bd18a5885896e0c33645b8ad14e3346b9520a11565e85588918a6a86a9a21862ac530cf294344619625c8588510be2e4b5)
closed_11_91)
set_option maxHeartbeats 8000000 in
private theorem closed_11_93 : ClosedState 11 238 (0x8000000000000000000000000800, 0x4000000000000000000000000007f2200a00003c00000000000000000) :=
(br 101
(k 8 20 0x1a2314678588c51921f49d18e18a31c6793e12a314668c71b41623e85b0de26c418d92bc1a25792e1922d46388319e25ca50618b11242f8cd2e40d630cc90a527c6b89718e192364af19a458518d10a313a648d71061ba6c8c717225c890d116a31c529420b11d44b82c4752543e881112284528d72ac30c5a8ab12e35c6e8a1112598518cd1ae2cc418c90ea294344890b52c4bd03e8b3374648cf12e35c6686897a2842c4688cf1421f45e8d71665582ccb113a344508c927ca70c510625455889162204598558c31626c8648c51063449d0d129c5e86199a35ca9)
closed_11_92)
set_option maxHeartbeats 8000000 in
private theorem closed_11_94 : ClosedState 11 238 (0x8000000000000000000000000800, 0x4000000000000000000000000007f2000a00003c00000000000000000) :=
(br 105
(k 7 19 0x2e4568c910632c628a508128cbd0c534415635c4497a1dc2c46892e0892e4cb22c2c4354628d11465e92a1a2374558c312a5084a93618a1ba2accb0ee2843146895e1946193e1023746a8ab136678588cf0ee204568bd15e20c4d89f1ae37435c6e93213e2b46e92e284b30cd13635c354ab1962844a8d129c14a254bd0b107a5786494230cb7)
closed_11_93)
set_option maxHeartbeats 8000000 in
private theorem closed_11_95 : ClosedState 11 238 (0x8000000000000000000000000800, 0x4000000000000000000000000007f0000a00003c00000000000000000) :=
(br 109
(k 7 16 0x429662dc448cb1a2051214659622743146a94219625cc90850c519a5084d9b2568678c51aa2cc5094a1b22646388116232cab0ab1b221c5094e02b89216c6988b0e621c4285f0a1294c91b257815a32c9d324688c50be224618b3156334a9)
closed_11_94)
set_option maxHeartbeats 8000000 in
private theorem closed_11_96 : ClosedState 11 238 (0x8000000000000000000000000800, 0x4000000000000000000000000007f0000a00001c00000000000000000) :=
(br 73
(k 8 22 0xcf27445887186648dd0c3192548a30d135c6a84a98e11613636c228ad0ee33cc51aa3746394a1a2354618c50c5224678a51b61924d8dd1b257836cc72ac1ba6186a95625c6b8a118e5982b4679923446e8d91562cc22c9529c19e628d51a236cb50688c73242e86e9ae1ba538b32dc11628cc91062a4558d12f41ae628d1089132284628cf10628cbd1aa29c35cb734c1865e8771ba27c3f84f8c90b21f48b0bd254678690f236c688648d72a42a4688db2d42246d9561ba5982f4a11a26385e8d129ccb)
closed_11_95)
set_option maxHeartbeats 8000000 in
private theorem closed_11_97 : ClosedState 11 238 (0x8000000000000000000000000800, 0x4000000000000000000000000007f0000a00000c00000000000000000) :=
(br 72
(k 7 21 0x6189b12e2b419a3244d9b22244b8ad1865b8d516a2ac5386e9a60d230c5a8d508b3145686a8965e85a8cd05b98634cc514e598598314c31123546686b2f45b84f889324354a716a2b4b904b8dd30c528b51562cc21c25cc32f4324a732c3546e8ab17a2245995219a29c548d31aa6d8cf)
closed_11_96)
set_option maxHeartbeats 8000000 in
private theorem closed_11 : ClosedState 11 238 (0x800, 0x400000000000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
closed_11_3
(br 113
closed_11_6
(br 115
(k 8 23 0x1d8790fa324ad16e32c15a294d319a5a89306589334c669160ad196698cd25c34c9d1a235432c5c8d116e2cc6a94636c34c6689511e0ad34c669163144f8b11a23546b9521a61aa2e447932274558c316e2945a95e11e21c4f8b912e15a13c4b85134c1425389f324548b715e354688cd0668af1a22d4450d11e4548d528cc10ab3743146686693228c498c31b61262644a9622a4678b31ba5d8bf0d31821522545908911e2dc4589b2b42b43d88b1361cc598a924434c5e8c1294344298a91822ac458cd2c42a4bb17e33cc7)
(br 72
closed_11_8
(br 76
(k 8 24 0x5d9be478da1463a4538d91ae2a44e88f1ec6285186b192384688d737437c748bb1a6588748cd1462fc478c5162374314d31b24481b2159d21a65187d1be1b2344af0c51ba5a9561be19a204438dd11e254458ab34c6c86c8c51c25d94a0d91ba5196e1d21a2578b70d328cbd06894637c364699d222c3a4589562ec1ba5196e384c706c94637c3649f0dd314364e90d31be5596619a3143f8931a215e24c5e8c5166184a31ae3743247496a384b9031c448d10ace90d916a3a4bf05e16a5186f0e91646b8d30d31561f45189d1a22e4b10d112a35c589761a22e49f18a1b2598294d318e5e8b732c0ea27c558e11922ec539b2156384c7172314cf0c514a2244f8ab1623445c8d71c26d84588714a29c5782bc932cc4e8db18a192548c70b92c4688cd1ba3a4d5)
(br 70
(k 8 26 0x1b65784298a15e3a44d8ad2844e8d109b2dc5885f8a312e36c6086d8a310e30caf08527c538c516e2a43a4b91ae0c1214b10c31b65a99a0d1304668a30b224cbb1ba1aa093204589d233c6e8710dd1aa2a4a315626c26c749821822c4b7176384c706b87312e26c518af14a2ac56889182384c713e2dc6a8a118a344384bb1b630ccb0429623543a85d95205910e65972172334a11ae3a4df0e908112e124af186142428538bf274588578c32d437c749823846784b8a717e37c708c32ec24c5d86b0fa548c51a2374c90588d719a3146e90a18a2ac6e92618a304438ab2843042d8791be5d8608db1d2294b50b514a37caf0af31c1ae408dd18231c438bb2a41bc4f81b10e2c4358c5324d3)
(br 78
(k 8 23 0xd537c30ce11b63a430c6d8e90ca2dc588c7334162618e115224c538c71e424c538c319a1cc448d11c23a4c907301f24c6586c9a2284668e908b142334b31b65f819a508d1324588ad16e19a6185b1261c2638bf19636cbb074996334618db18e2ec5983b8bb0f21ccbf2941be618b31c232c334db0d12942cc498db2fc17a2cccd3a45d86696e31c6c95e1b237c748c714a30c708bb14e186648508e11b23244995e36cb503487090e1743c8cb12a2ccd917631c618658c32d4304a533c3a4598731022ec6d87b0a61d25886d912384679ae0c331c748d93743346f8bd16a3646387098218e384619ba1ba5986b8c333c344bf1aa518d3)
(br 68
closed_11_9
(br 80
closed_11_10
closed_11_19)))))))))
(br 116
(br 115
closed_11_23
(br 113
(k 8 29 0x3242d4478ea30c5f87115615e1a46d8d51722fc628b710e3844f8ab2342bc638cb1863845189f1e436c638c519628c5a8c31725485787917e0db124ad15621c324c115232c618e129c0cb22c519ca3846a8b516e5287086295a324394579622cc6d8d514a40829ce517a30c6a85c96a294709420cb394608a30c12bc2d4a915630c9b0c115a26c5486f1062fccf033c9b1c25082d47098e578bf0e52949d09d17e2e4394a50e52c46792e16a1fc4b8b314e2fc5e8b1152274438a515636c5b8e119e354990a517e14a394a111e15e2fc4e8db1c2418cb15613a234508c33242d4b91aa1b63546395a0c3394638b52a4679220cb186728c112e182538cf1b6384950294e518e658568d52845e89b0cb2bc6791213a6b8d1)
(br 87
closed_11_27
(br 112
(k 6 16 0x334698b116627c5385a8b71ba29c5889f1663f8698d125c3348b0d32446d86993a1963444f8a51362b41b4bf14e2ac5c8b31ba5d8334971563745e8b913a354a906289514a2d49317a30cc1)
(br 107
(k 8 22 0xd91d62cc468db19c12a2e4d9166234790d91d61b2598db22c36c599221726e8cf0b712a36c678c91662e46a94614633c6888912a17a508dd11a0d90aca709516a2349108d2e4c106c85617c7587d11e24c16a339322dcb10cf1722cc53830ca51723044c8a708e6c8eb1aa3746886c88d1ba354a31624f8458791422dc4f8d516633c364a31ba13e33c7598236c9b02c44d96e1544c9b208d2dc608c92846785b97a4e8ab0bd0da2d4348971d6568508bd12630c6a97e056942364c10ce1c44e85389318646829ca11263245688f196458569562fcc70d116e17c4c82f87f13e6c83887d11a3485a91632cd3)
(br 70
(k 8 23 0x17e26c688b7162294628ab0cf1564586119617e294588bd274e505397a2545b8c514a17a558b115a324eb0cf09b30c5288b1920519426790e31410e6e95617a4f86e8cf14627c3946d1a25f9821d614a2ac5b9ca1ba6085f95a324679220bf0d63446e9ca36c32ceb10e1964895219e19e3044d8ab15a374588c5122324659d65c817e4998a1a42d89916e18a5288f16218a56849952394d30c31522f47289d15a3246d9aa1d60d26587f0fa30c5287310e1ec6a8d31722b4608db2d40cf3244e8e51d62dc698c1284204608ab0712544f9260c933c5a89f0be29c569723142d47289f13a2845599615a314bf31c0e52fca10d117e26c2f8a10f63accb04f8c532cab04e9965482f86313a3047597a3545c82e4cb17e3145187d0f63545598e18e648688c72d4cd)
(br 69
(k 8 22 0x1a60419b23aca516a26c6288f1325b8c90c511e28c508c91d672825c4796e162729560b73446486f13a2b4628c1186598648e51662b4bb02d42b2dc2d4528c3394758324e51d65e8a10529ca5d8b332c3246c8d11363ac4387d1261ca2446895627c3245a89b13e3145986932c568d329c0fc34c6290e1f4728ab0ba30c30c5593e2b42b4a7354324438c50f62b44b89f0d31426a85b9366d81488f15a2444e8c50a112636cb50b52dc18a658b321c618498e5324284658e52ec558c131c0e22c43f8a71862dceb0b114e608b90bb21c3ac4e95226c3c8d318e14a26c548b11d6728508a91ca6a861966678cd)
closed_11_36)))))))
(br 115
(br 113
(k 7 19 0x649962dc4a85c94a2845189d04a8bf2dc518c51b65a85b8791122ec5295e0b932c4a89916a2bc4e95209d11e2943d8b70a62a46d8a112232c5798e568b105b89d1522ec1d85494630c3d98e5e8e10318751c229c9d1962fc2fc870a72b41d4428cb18634c6389723c31c5283b0da2b4bd0479862d46994211e1d4508cb14e34ca30bd0c72b4a90cb0da23c508a910a3843a8b11766282945885690a708c70ea21c5c8a70b10ea5495e608dd)
(br 87
closed_11_37
(br 72
(k 8 25 0xbf0631d623c558bf01f49310e2644799634cb31b65a8538bf126394b90890df36cd501f4469ca2b45189532c3a8bf14e354259521b62e42f86f0db2d45985c8db1565f8699525d836cbf0db2cc2f85992a25c5b8ab17223c3a86b1aa15a2846d8d51be21c728a92242546a9765e85c9ba1ca3ac5e8729021ca4585988f1d63745e9522d46a99209932c758bb05d9425e8a91726687289519a2dc698a31ba3245a8648e519a2b46e97a37cc10b910e2ec3d86f92623c528c91d60991266f8eb2cc1166a8cb11e2b44089d1665387297e1765e85d8cd1aa37c7288117e6098a1161f45b8b51663ac5085a9761ba4983395225c24c468a51022ccc505f8b722c548b5324314c131c32c3246296628c3144b8d529c314ad0e517e5486f976374e10d30c53046e8cd0a113236cbd1666b8cf)
(br 71
closed_11_40
(br 110
(k 8 25 0xc912a19237c6392e354658d10e518e2dc5693a1ca2b4558df2843946f8b127c1a24e8c71e45286894e2fc34437c4b92a1a24e8c914260837c991423542f4c10db192529461662b45f8a11821e4518db2d41a228c558921be2f89f0ab0663e8d52a46b8344a718e3245884c8a327c408a91ca6683945b9821266389f19a26c394528c916e2646b89f28c2b4a91aa37c8906498e27c304a31263445a8d719a2cc6d90e1863346f8ab1523446a8d71822d45f8cb214182728df1862c44f8bd0b32a4668b52e42f4e1)
(br 107
(k 7 18 0xc51622d4598830b11e43549910a0ce22c388ad25c314a113e36ceb0bd13e3ac4b8539062044a84f98a18a2ec790bb12a30c5e9126085e8bf3443445e8bb19e1a4608cb1d66682acd117611a26c559122644f8eb126698678cd12629c5d8b31b6354a3)
(br 68
(k 8 24 0xb70da1e4598851463ac4c89d0569661a2759aa37c3ac689620ea20c518a115a2c4a70cb0b1354568df2a432cc30df0f25d85d861152214518659be0d434cad2e41be6986f887284618618db2b41cc5d8df2cc588d51522e4538d12f42a4538a11561ac3e88709e28c29c6586b13a21c5093e31c27c568c318e2dcb10a914e22c688731aa5e8bb0d52e46f9820eb10627cab1be106598689261a24d822cdf2ec264cb0d51be608b9186628368d10991a2758c10fa1bc5e8b918a354c90c71761b46f8568df18e498a30b1192458ab1661be2ccbd06098e37c6d8b31564f8648c10ba0f468871146538eb39417a6186b1323244f89b16e314638df14618e0d4508c514e5d99a15a3ac4989b14e2c437c791161a64285c9aa1d65586f8b92cc30c759ca19a5186a9a2324cf)
(br 67
(k 8 26 0xc314e144369be18a354428c93ac1be19c8b32c1aa324629d63d8548c51965585e8bf196314730cb25c2a46288317e37c4e8cb1c263832c649d625c4c8e10c537c9f0459d6384b308317e3544f89b1322cc538c928432475893196354a30eb1be384568c91aa67831ceb14632c7094a1c22ac518b30ae2f437c548bd2c43585f8b11926786389d19e5696a0d51be5485916232c358a316614e618990eb1c24b9761261a45084e8c73ac3acb50eb18e2ac258932a4709a215628c2586f102344274a91766685e8c513230c3d87313e2cc648970df2a42f4c70d518a5586a97618e5286f8c316625c649426d82c45e9be334b90c51521966186392618a2fcd50cb25c2a45393e19627ca30a715a314cd0cd1865d8b91be6086d8a70da1aa6789f0d133460836926196304bb0b937cd3)
(br 80
(k 8 24 0x698cf1322ac28c4e9760df274751ca344bd0d116a4d8619c20d12f44d8729023ac618e12dc394638bb2fc18e5d8751d61ac418c31c233ca50669763ac708bf19e4f8728bf0ea2f46797217e31c5c8631863345d8d31be6082ecdf1822fc688cf1c22d46398a1a23043a8bf16e37c708b918a33ca706787517e29c1c8b928c5b86998230c6299218a2fc648cf1a26a8648d317a37c4f8bf05f93a7584a96a16a37cb90df18e5d9661be2cc31c649161843c8b50c517a758648bd3041845e9a6394ad0d51be1be354a509d10a628428972b41aa15946324db)
(br 81
(k 7 23 0x548c908b1ec6782488b1061ac3089f1c2528750c3274344bd0689a637cb50529a230c7096e2ec152658bd1926683e8cd13a1d45e8c316a6085d87913e2143e8930ea7587285f94a274708bb16a4d85f8e110a37c4e8cd1d6344678758c92f4a70df0c234420cbd17e3342ec658df27cb90cb18e2945c89b1566d834c659323846484e8691721ccbd0bd1f43446499e27c2e45e8c92dc204bf0699321e4649d6598d5)
closed_11_49))))))))))
(br 114
(br 117
(k 0 0 0x0)
(br 104
closed_11_50
(br 103
(k 8 25 0x658d50ab304588db05f9822ac4588311236ca5035c559962fcc11624d85189316a20c6c91e1ae2fc5893a186628dd1be09b32c6d8b11b22ec6a87d2643144c8db27c136234629822d46c8db176374374ab14a1821f45293e5083042e97e2646c8b111a2d46e85118623c4f8d51ae5486b8b11b236c628df2b432c588d7136374348299b62042ac348d7112518931862a46c95e0cb1b62bc6913218a2c8d915237c568dd2dc106428af142224618a9132374cd0ad0d72a44289b162334528db093224374588db26420caf0a928c5f8588d919a5b96618a2a45f8cb0a917e3e8710c52643748d0c52844786e8cb1321c4418b51565289f19a16a5999213230c608a511a1c4508d51ba324c7)
(br 69
closed_11_52
(br 68
(k 8 22 0x638a936c6e8e31ae1c65386391a11a29cbb2b4264618a713a1f4a30c32fc2f45c8931ba28c29cbb0c311a638bf3043045d8af18e2fc718991465086086b11e2e44c881176234304a10de3747199218212636ca713218c1ae609522e4b10c70c1324304569862bcab024ce30be2a44a97e3742b4d70bd192508db37c186568df1222c438c6194625438c569563046e98a0972f4378a914629c35cab12a13a3d8e30c912e2744a87b18238cbf0618c129c30c5e952488618df142528488a71c6294ad02709e37c368650fa35c568131665784987b2ec638558e317a30cc532c38c538a917e1b62a4cb0cb2b4142304a717237c5484d0c13246b88d2ac0fe244ab13e5284c8a92c4d50a70751923744c94624c4a8d513e1862fca90c52846d8a509f0d236c718a52ac374ad0528bd1243a8c52e4d9)
(br 108
(k 8 26 0xbf1922f47198235417e618811ba2c4718991aa3245e8b328c6286b8e1166418db0bf1ba172618b31c63f838c3a89528c6a8db25c1b6248e329c30c6d8e10c11725185f97a38c2e46a9523744c86198a29c9f0408c130c5e89716a24c3d8d51b61aa29c598b520c718b10b30c64d8992dc3044e8dd1022644b8d505c89d3544c8c514e5b812627c9b3547197e324a10c30db3043d8e30910fe5b9561b62ac588b31c6374ad05f92220c4b89912a17e6a8e31b62ac2dc558951aa36c6d15a35ccb09b1c2374374bd17e314384ad23c2f41726b8e31b6608dd166264648d51960fe384619562c42aca10e12b4a5)
(br 106
(k 8 22 0x2dc5a8b925c5f8e10ee1ae1d44e8e30d732c3b8db24c2847188d1be32c5f89d20c1c21acb71be2542d45b9c636c2fcb926c182498bf19617e3346f942142234e10b919638c772ac3046d8b72ec3845b98e1b631c5d8bf0f20de184708e31b65c8952941726f83d17a1dc4e88d0fa334638e12641824987717a2d4668df18e2ac6d96216237c5d8cb1b62644d8cd1c65382344a8b113a5b8df14e1c46b9520d724c588bb0db1765c8e10b920c38ca50f216e24ca92b41d45889111a2042aca91961c65089914e0e3034ad14a578508bd1321b65c8a90e329c5f8df1761722a4ab0bb1c6528558e12b42845d8ab1322b4af18e4f8508cd0e238c5a8b91be31c4c8bb11a2a4c9)
closed_11_62)))))))
(br 113
(br 87
closed_11_64
(br 88
(k 8 23 0x709d616c698608cf1962245e89d18a5f8dd034cb518a498cb1763646e8992dc17e5e8d91122dc6e8d11962ec699be1962dc6e8df18a4f84f8b719e374b30eb16a3846e8d30dd37c1a6498d92dca30eb1c2344628c110a1d66f8dd0eb1c24e8cf2b432c608d91ba0da5188b0b7274428b51863ac1d4df2941ba2d4df1b234cab0e10d31c25a8ad0b515a37cc11ba1c26c86e8e128c374b3186538618c513e2f4558df0df2cc384dd0d31c24e95214a234568c519e13234c9d17a30cd70d90cf374558b50dd3243646e96e16e33cc10d72cc6892e0d10e630c758ad37c4986f8d31ae5f86f94a1dc6285d93e3742b4a716e1ae4b8214df176599720b7304db)
(br 109
(k 6 17 0x33c2fcc7075132528a10fe19e428678b72346b86087f132234678d72442846488d0ea264538d11ae4e8e10d9182518ab0ad1ae548b309d15a2843b8b71b25d8dd)
(br 110
(k 7 17 0xdf254b516e2f434cab0ab16e2f48719216a2742f4a50f61c44d8c90bd2dc708d528c18a428d91922dc364bd2a41966f8d929c37c5a8a71963846a95a12a14a27c678bd28c28c970a321c549660aa34c3a8c916a5c86584c8b5244618b91561b229c5b8b528cbf)
(br 101
(k 7 19 0xbb1861722ec4a8c3142234d517e31c22c264499d637c688c318228c5d8a91923545b97a0672f46c88d2ac234608df1921be2646497e1aa2fcab0d116e5e8c329431c2ec5186f1825087715623c4186091a30c5b98a0ea37c688c918a354cf0d918231c7582340d18224c6489514a26c6a91614c324c50c718a548a719e2acad)
closed_11_73)))))
(br 117
(br 107
(k 8 27 0x628d91722dc348f20d91b6518a11222645789714c33c6d8af10415e678458f23348d13617232c4b89b15e4486c8a11362bc6d93a0da2dc208690b218c4d8b91b64982847b0ae3644c8cb0d22d433c8d12e4a8d508d13a364364b719237c6a89b27c3644f8c11721a44c8db29c32c5c89514e1364f8c909b24c628af2c405f21c498fe2646487116e14e1f46d8c927c4d8df16a5986689d1b62e4628df1aa1be4a8a72ec1aa628b919a3244c8db0d21b63346a91a29c4d8b30d527c6f8b52ac136628531722ecad0d91b6254364a10fa37c2ac648db1762c46f8be2b44f8af2fc18a294588ad1723244d8091763385f8a51922b48b13e2bc538db31c2c4558c50932545388b16e2ccd3)
(br 105
(k 8 22 0x354608db0d50ce598990d51e4166384528b9186224dd1aa5186a9221ba25c638db26c1826e91e18e3749f06d88f1c2518d510e30c28c6a9663446389f2bc3846a8db2dc31cbf0c713e36c708b717e5381aa5798a23c4f8b73241a2638971822e4648c50c7142578b713e18a5486491e384324709362fc4495a1822442b43c8c710e4989911228c598a732c17c4587f11a26c658ad0ad18a448658a718e3246d93e0ad35497093294354a30a72e424cc30d52642f4af2c430c5f8708b917e608b70c52accf)
(br 103
(k 8 23 0x254b937c6086894627c17a6f8a31a21c2428c10df1825291a22437c608a31763648f1621820d120c2f946162478cd3141c26f8a31b21dc608cd18a5585e8db18a2c4b50a30fa2d4638b11b230c1f48712a334708ab08d23c334c51821822c47093e538344df182334588bb27437c6089d0c1194304a70df3141a2579461be36cab26c1766f8c11622f42c4c508b2d4a90549821423644286f17a5186094a5f836c709722a4498c51763342d44e9b226414a5f9461b236c4694e5b85c8538df0b92a45184596a4a8298bf1261ec4f8411f4114498791be2a4708bb0e129c2693a0fe25c3a8b50fa2e4991362bc2644a8e11725b81f4a91462e44c8631be5e85c8c309e27c608bd284cb)
(br 101
(k 8 22 0x5a89d1922643e81ac0d2b44a8dd09511e2e4668d52c43344a8b916e0dd12a5b8df1822fc9d0cd17e23c6a9624f85c8df1ba5d8a10c31ba0dd274508ad27c2dc9517237c17e6c9163040d45d8991aa589120ad1824f8b11222e45a92616e3545889318230c1944a8931aa2243e8df27c374bb29c1763645f88f1321ecb708927c3e8c31821bc5c8619be08b1c26a8df17629c608b918623c930d52c414e4596a548588e113a2fc488a111a1ec568c90491924f85d92e126538d515212a3749919a0ce25c499725e83e8b10c60c63849512225c4483f89d19a374a111637c6186a96a2642244c8a11225b8c90b72a4b30bb17230c5688b14e1aa598bf1b25782c45682f1aa1ac508bf0ad164419161622343d8b31ba3546714e26c2c45686117a29c6a93e15a578bb152384c7)
closed_11_81))))
(br 112
closed_11_88
(br 111
(br 95
(k 8 24 0x488510d234c618274490be30c668bd2a46b8d50d115230c658d91b623caf0628bd2bc7307f15230c6c9720bd2546c8971ae314344891aa518698bd1963345c94a0d52745c8850da22417c6192a1fc5489b1b623c1724585f1b23449718a18a529621163444c8831261a23246b93a1924d8288cb28cc706a91633436c95126344a70951aa3645e86c8871ae458cd0d917a1f4c71b61aa2545e8c715230c6c86590a36cb108b19a31ca72ac0c522cc90972f46d8d719a1ae36cab2b430c6d8d12d42c41f8651a218c3647314a26c6d86d9563146b96e0930fe224488d322c5b8588d315e2244897a1b62dc970ab3345186d96a5984288914a1c46d8af0da234588588d723c3546b8a518a4a86a956172548a31661b629459895156488a716a2b4bb)
(br 93
(k 7 21 0x294c91b62a46188f0af1b4638698ab15e6881564590a2bc1564592a294b90c917a30c5584f0648e6688af1725082245e98a254688c732c1a2558c318a186508af1962943549135c518314689a60c335c2786b2842c8a91b62e4ad0ab1a22f4a70511362a46b8cb1b6284b309517a26c658c71562946d8a31862b4599620ab3446b8a51862c46d8a718a31cb70d11962cc5c8c914229c568db18a5a8dd)
(br 70
(k 7 21 0xdd14e1ae334d11a60cd3444e8bd1162544b8cf18631c4896e2942445e88b1a2568318c913e29c29c6789f344638892e430c6b8b92a41442f8a512230c6b8991725a8648cd1a630c6a9b60478a10be1dc5282f36c448a316e30c4f8711aa648bd1ae2e4af0d117a30c5286895a274638dd2c430c2f4c91422244d8dd0439a236c4e895186588b50d116a25c4f9721626386e94a18627caf0bd35ccb)
(br 71
(k 8 20 0x33c648648cd2a44b8628cf1b66183346d9965584484519e2a4324c519a1a43b8d92f436c558a50c33346e82b9522f4b30c313a2f4558d912a25cb10ab1262945e8cf192284b50c311233c628870f233430cc909f0fe508599ba17a548b52e4284618c90c519a21c679722cc5a98e1b62cc308cf0ca1045e86d9625385a8dd0b1132558a717a1322f4b91b6688628931663446e8a10c92944b86895620c2f4c30659926d8d92bc33c4189519227c6d8d114e1b6224af0dd2ccd309f1162044d83e8c530c4a89914e2d4578d3156344d7)
closed_11_97))))
(k 0 0 0x0)))))))))
end Case11

namespace Case12
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 12 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 12 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 12 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 12 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 12 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_12_0 : ClosedState 12 238 (0x440000000000000000000000001000, 0x200000000000000000000000000000004000000200000000000000000) :=
(br 71
(k 5 12 0x498af19237c6c8cf09318e25c5797628c364608cf2ac53826c7516e658d1)
(k 8 23 0x1925d8e11ec1866f8b72bc234548c119a324b30c7192304ab14e0c32145e94615e2f46b8609422c4528a71a23845190e1be2b4384c10c90cc548cd0df1e4378709461a25d8a727c38428cc31662f45393a10a3043c8a10c11be558b715229c5e8cd1f4304568a713e2dcd904518e6a8468810de364508731721823c85e8c128c6b8df0df2a43045c96229c182509aa1723046a9564d86b8b91be324558d914e19a1a44e88d13e1b4648ad1be35cb3176344970b919237c344a917a284708991b23343646896e172578bb0af354344c714e16e2ec6b8df18e559260b92ac708b715e1aa408bb0b71765083e9b20e6548284930f62dc7092e1865286a93e12e588a72fc142528c709326c6c8d116e28c4e86c956067244c30c31ae2acaf17e65832cab0af24c4f8bb0931724d8c30df1763844c889294588d90b918627cbf14e1865496a1563244c89f16e1ec5a88715228c2849b18635ccf))
set_option maxHeartbeats 8000000 in
private theorem closed_12_1 : ClosedState 12 238 (0x440000000000000000000000001000, 0x200000000000000000000000000000004000000000000000000000000) :=
(br 69
(k 6 19 0x2ccd718e568a311e2bc6c85099633c2e4d516e1c22dc688b925c6186a8b718e2ec618cb1c25f86a8b71662ec6195616e26c5d8872c4648cd)
closed_12_0)
set_option maxHeartbeats 8000000 in
private theorem closed_12_2 : ClosedState 12 238 (0x440000000000000000000000001000, 0x200000000000000000000000000000000000000000000000000000000) :=
(br 98
(k 5 14 0x16e28ce116a32c578c917212e2e48b0af1922e4ab14e2a4668cf)
closed_12_1)
set_option maxHeartbeats 8000000 in
private theorem closed_12_3 : ClosedState 12 238 (0x400000000040000000000000001000, 0x2000000000000000000000000000e0200000004000000000000000000) :=
(br 103
(k 5 15 0x6c8c71ba3845686c9661ec6487315628c538c30a11965a8d7)
(k 8 27 0xcb0f22f45887499223c5284b972344668dd0cd1a21a25588f1ba638e10c9172384658911b21b27482ac2b31caf0710fa23c448910e622c3f86718e3846586f9720c737c6696219a5b8a51ba618a70931022c46088b0a61726189708b364708732a43a4304cd12e364708dd15229c5e9661be1b25586c8b90ca25c509961b23346596e19a7486f94a0cb37c6c8b91d2588668d92cc1243a85f0fa2cc4288b152354668af31c5397e0d5126658c91b22ac6e8e112e162324c30790de5f8a72d42ac4b85999a2645f8df1d21be588a736c0ea32cc71c219c374669823646f8b31b61b67482189317a30cb70b91d236cb50cd1863447497e354539461b236c618df0de324364971322a408722c518cb3646f8db2fc7485a98e1b22a43d8911b65b8a70c31be3a448966374ad0b71be30c4586f8cd2845c8a315a31c588559d215630c518db15a5a8a71c2374d7))
set_option maxHeartbeats 8000000 in
private theorem closed_12_4 : ClosedState 12 238 (0x400000000040000000000000001000, 0x2000000000000000000000000000e0000000004000000000000000000) :=
(br 105
(k 0 0 0x0)
closed_12_3)
set_option maxHeartbeats 8000000 in
private theorem closed_12_5 : ClosedState 12 238 (0x400000000000000000000000001000, 0x2000000000000000000000000000e540000dd45404000000000000000) :=
(br 88
(k 7 20 0xe10c50f610a448cb0da35c6883698e518558891ae3049b0559be334b90429be34c448c716a15c6d8c51824086b8b51c236c9f0c11c23348b08f1b62e4708d70da0fe558d10e931c9906f99a2e4688d716a4b823c6b90a32cbb0c31965f82246290a64823c8518a1b4b7)
(k 8 20 0x3346d9a62dc638b91d20be35c5598a33c709120d32f45d8e105f1ae6693206711e2ac9918a2f4d105e9a61bc638cb1a223c678b71563841462dc651662ac34c9b22428c5e8cf1b63445b8b31564c8659726082143986d184688e115622c5d8698df2642f46f8d315633cc132431c478bd19e19a608df21c19a6286597a30c5c8d11921563145c8d13043846b8cd31c3145c8c91366f9020ab1761565188718a27c678db1926985e8c719e3143b8b919636c6f8e13045f96a06b9122046d89b192698448c513660865972192204498991b63a4629be1821926f8c51ae5b832cbd16a22c408bb1b63846898604b90a5b8b917a2fc4c8d30d327c6199a31c79))
set_option maxHeartbeats 8000000 in
private theorem closed_12_6 : ClosedState 12 238 (0x400000000000000000000000001000, 0x2000000000000000000000000000e5400005d45404000000000000000) :=
(br 87
(k 7 16 0x1923844c8c31b61be5e86286110232c708d105e9d2669120ab37c669721d23843b8cd1ae2e45f8690749122e49b1b61266189f2d418c344b91660b53846d9d21566485e8e921cc10d70ea23c698c31c22f44d8cd31c2ac708668c11be32c3a9121d232c9918635cb7)
closed_12_5)
set_option maxHeartbeats 8000000 in
private theorem closed_12_7 : ClosedState 12 238 (0x400000000000000000000000001000, 0x2000000000000000000000000000e5400001d45404000000000000000) :=
(br 86
(k 6 16 0x34c9317a21434ccb1d236c1844c8c912e3a47b0e922c3245e8df17236cc10b33842fc658db1863846b89911e588478971261a63849918636c35cb12ec23c5e8df18635cc70c734431cb7)
closed_12_6)
set_option maxHeartbeats 8000000 in
private theorem closed_12_8 : ClosedState 12 238 (0x400000000000000000000000001000, 0x2000000000000000000000000000e5400001d45400000000000000000) :=
(br 62
(k 7 17 0x2bc6b836cd32f42244c8bb16625ccd0b31ae2f4458d3156648458bb1b6568518cd15e26c1466696e324568df3043346b8668db12e3c8ad0db304b906d8a3304598cb13235c5c99e1a63043245e9562ec4c85d95a2e4e90b9146204558cf1d22ecc305e8ab13621cd319a35c5c8df31c146668bb1362bc6088f0bb2ac658c93443446986595a1cc37cb91921be618b716633cbf0c119a15c6389f11e18e6184389b2ac37c669720c1214c90cb2fcb1)
closed_12_7)
set_option maxHeartbeats 8000000 in
private theorem closed_12_9 : ClosedState 12 238 (0x400000000000000000000000001000, 0x2000000000000000000000000000e5000001d45400000000000000000) :=
(br 106
(k 6 15 0x9f1722cc558db37c638558810f63446d93222c1726f92e16a2e4458971b6608638df2c4568618db162264cd0c115e2b4b7)
closed_12_8)
set_option maxHeartbeats 8000000 in
private theorem closed_12_10 : ClosedState 12 238 (0x400000000000000000000000001000, 0x2000000000000000000000000000e4000001d45400000000000000000) :=
(br 108
(k 7 21 0x3a8a30da1ec8704c95a27c5a9c224c3845a92e1664083a89318e2fcb90e10e6448698b91823e84b8e11761f49b0c12ac1a6568e90bf2e42e49f136304559161c22e44d87d2c41625f96e16a34c678b7112384568e92f43844089b0fa1362b44b9120ce4983e9162c4c905f8ce6685f89b19a1bc608ad17a214d1)
closed_12_9)
set_option maxHeartbeats 8000000 in
private theorem closed_12_11 : ClosedState 12 238 (0x400000000000000000000000001000, 0x2000000000000000000000000000e0000001d45400000000000000000) :=
(br 110
(k 7 22 0xb91363e84d8bf2d4304811aa2cc5e85e8f2102304558691aa4c86c96208a2142c8bd0f22fcaf0d918e34c6b8bf1022c48915a1a62d45f8671aa2b4588d725c16a388b1102354648bd15a4f86c8b318634c6a8ad17a498698d919e19c4288113e2645c8c915a3548f05589b0b21e4589825b8408b1314304d10b716228ce1)
closed_12_10)
set_option maxHeartbeats 8000000 in
private theorem closed_12_12 : ClosedState 12 238 (0x400000000000000000000000001000, 0x2000000000000000000000000000e0000000d45400000000000000000) :=
(br 84
(k 8 20 0x2bc628d53347085106895e648d915a1b26e86f8d92fc2146c8c51aa3a4cf0608e917e1ec8512e1d4304748771262bc66912116568569ba314d30cf09b192428d111e3146e9760e91622b4d31ba2fc6c8bb1c2638668c10be2bc708dd0dd31c6a96e15a354628d315e36c4d8930ad374708890d925c2fc6d8e12dc5c8698af17e324cd2cc34c6f8850e62cc6a8770b33246683996e31c5898606e90a04c639a62ec6a8e1192192334c31be17a6785d98a2e45f8db1b25a8d7)
closed_12_11)
set_option maxHeartbeats 8000000 in
private theorem closed_12_13 : ClosedState 12 238 (0x400000000000000000000000001000, 0x2000000000000000000000000000e0000000545400000000000000000) :=
(br 83
(k 0 0 0x0)
closed_12_12)
set_option maxHeartbeats 8000000 in
private theorem closed_12_14 : ClosedState 12 238 (0x400000000000000000000000001000, 0x2000000000000000000000000000e0000000145400000000000000000) :=
(br 82
(k 8 22 0xd737c458cd1c20da37caf0e119627c5689b1721cc6a89718e3c86698619619a6889f1721e46197e33c1be428cb18e384b10b33a431c6f86f15e3a44b8e119a2c46197637422c6e86b10e3345e8a905d9262b4659d20d63a42391231c32c2589b18e30cb134c1a226c5d92e26432c4c8a91727084389b19a2b4d30873a4579820b713e37c448cb05a3787317210e16e4592e1d221cd31ba6c835ccb1c22ec4d8770e93046f8bf0c32bc3747496236cb5)
closed_12_13)
set_option maxHeartbeats 8000000 in
private theorem closed_12_15 : ClosedState 12 238 (0x180000000000000000000000001000, 0x2000000000000000000000000004000000000e0000000000000000000) :=
(br 80
(k 6 23 0x11a2543d87f0be304688d31861826485d9721a63447194a19e2f46690618e5f8990c72dc38cb51ae384538638c91162d4668a917a5682b48b16a588d5)
(k 8 27 0x1a63045e9560de1fc478399aa38c708bf0bb2f432c1e91a30ca90d11762f4618e318231c708c92546785f85d192344658b912e428d70bd19e38c5f8d118a35c9905d92a32c548bd0e235c688688e312e478c52d4598468b50fe3146a85d1c21bc5d8b708d2544c8d716633c6495e0cf15e2a47098e38c268bd1ae3545c8d12c43044b8911562546a8718d717e34c599262e44c8cf1621c67085597a56838c9512e33c2fcad1922f45b8699320a931c648b71a21c46a8bd13225cb119615e628559c2126599060af18a668d31a231c0e4649622a42bc588c912e5a8638bf15a4982bcc71a63246686512e2ac5e96e1ae658659763e8578bb17a2dc3787d11a0d62a48f19611e2ccb5132344264d308f3346a8699ae1a62b4cf2245382a4678bb34c2ec5f98238c5c8b114e3146494a1921dc708cf1c62f4528830bd19a3e86890a2ec324528cf176448d70e32d4538b3172354a3))
set_option maxHeartbeats 8000000 in
private theorem closed_12_16 : ClosedState 12 238 (0x180000000000000000000000001000, 0x200000000000000000000000000400000000060000000000000000000) :=
(br 79
(k 6 15 0x638931963446b8a51a614a2245e8d70a53444998218e384698d119a508698bb2d419663962079334609721ae0ba588e32bc538b3)
closed_12_15)
set_option maxHeartbeats 8000000 in
private theorem closed_12_17 : ClosedState 12 238 (0x180000000000000000000000001000, 0x200000000000000000000000000400000000020000000000000000000) :=
(br 78
(k 5 20 0x3e9622e4718a31662f4688b50b33145f85f98218e2d46295a38431ca91ae17e528d50c719a578d3)
closed_12_16)
set_option maxHeartbeats 8000000 in
private theorem closed_12_18 : ClosedState 12 238 (0x180000000000000000000000001000, 0x200000000000000000000000000400000000000000000000000000000) :=
(br 77
(k 5 18 0x32c6899a34c33c658690ee25c458bd1aa5d8c318a1762745a8c51925785e8af1a6558a71622cc708e3)
closed_12_17)
set_option maxHeartbeats 8000000 in
private theorem closed_12_19 : ClosedState 12 238 (0x100000008000000000000000001000, 0x2000000000000000000000000004a1801002000000000000000000000) :=
(br 95
(k 5 14 0x1423345686a92224c708db0b11aa4e86d97a1ba354498bd2647586d97629c334b3)
(k 8 24 0x1ca314388912cc2cc618731ba6486488d2246784a8cd0fa3745a9421ba1dc448a113e1f4618cf3ac30c4a8a119a4786289f16631c448551861fc679960b30f66a8cd19219e658679d64c8758cd08732c508b50648566393a0cb18a668254cf196728668c924c478679d64d8e106e8d511e3148b12a1963249b0c72d431c7d0cf2643546793e16a1f49d0c7132274428b51aa2546792218e324c31c25885089b13217c708c91121dc668951d61623346499e18e3ac6e92612a31c9d2dc11633c4a893192758b70da214668b51c230cbd0334292647087d11e32c448c307e284488dd0cf19a3749515a5d823cc718a32c4f8cf0d526c314678d5136588e10d519a24c5d89f15a3849934c1ba758c71c234c648ad36c538284d511223c498db16e3846e86e88919e3546999a1c2418708931b632c9b0b71ba7285b83d19614c3f8e12c4394bd0cb3142c45e98629ca9))
set_option maxHeartbeats 8000000 in
private theorem closed_12_20 : ClosedState 12 238 (0x100000008000000000000000001000, 0x2000000000000000000000000004a1001002000000000000000000000) :=
(br 107
(k 5 13 0x99192142274b50b127c33cb30b122431c5b8cf1aa4a8930cf1a6568db0db2fc538bd)
closed_12_19)
set_option maxHeartbeats 8000000 in
private theorem closed_12_21 : ClosedState 12 238 (0x100000008000000000000000001000, 0x2000000000000000000000000004a1001000000000000000000000000) :=
(br 85
(k 7 19 0x18a6a85d1ba1ca588bd1123242f4b70e532c7085b8bf12a24c638c9334394548b126c2f43288512a3545f8c71222c47093a17e374329b619a384758791b62446e8bf1525d86a8c71522dc4d8cb19a24c478bb1b66984a89b162224648db1ba384459321922f4d7)
closed_12_20)
set_option maxHeartbeats 8000000 in
private theorem closed_12_22 : ClosedState 12 238 (0x100000008000000000000000001000, 0x2000000000000000000000000004a1000000000000000000000000000) :=
(br 96
(k 6 20 0x33c6486790a2545d8931ba36c6687d18a19e1dc758d713e1645d9361924183249b15a27c4986489320cbd0b50fe314e10d71c2548214bd10e334638c52ac5384d8ab1b620c708c917a5885984f0b22c4538c71ae36cbf)
closed_12_21)
set_option maxHeartbeats 8000000 in
private theorem closed_12_23 : ClosedState 12 238 (0x100000008000000000000000001000, 0x2000000000000000000000000004a0000000000000000000000000000) :=
(br 108
(k 0 0 0x0)
closed_12_22)
set_option maxHeartbeats 8000000 in
private theorem closed_12_24 : ClosedState 12 238 (0x100000000000000000000000001000, 0x2000000000000000000000000004e000000dd82444000000000000000) :=
(br 72
(k 6 18 0x2d4b10da2ec4b8bf1c23246e8db18a6583f89711e36c588c71aa6c8638bf16a618264619b26b8c106b9b2688cf)
(k 8 25 0x1d6658d91aa25c5f86a9a23846993a16616e588791b62fc678d51926e831c618dd3649503c89b2cc6a8c71c23444a8cf192668364658d51a631c7093a156388d10ea13a478950e13345f8793140c3374d93043347587597e1cc688790eb32470826c5d99a364398ab18a354658bf2246e8668eb1a223c3acc91ba384950d930c3ac6c8c31c2314b108912a6b85d8a315620c4a8cd1c23443f8790ea6097a1ba11e25c3c97a10e6282b99a1b26a86b8c51ec33c5b8c50d32ec7092a1b26385e97e304b906e86b12e3246a9d62546986598e1d66786799a1b25d8bf06e9b232c5f98a19e2c45d8951ae354d10b10b732c5d85b9922e43acbf09b35c6297a4c81b2448750f623c658dd1aa3144387f1461bc598d10cb31c7093a0bd334638f22ec334688d716228cd30bd1b221c698c518e6086c97236cb5))
set_option maxHeartbeats 8000000 in
private theorem closed_12_25 : ClosedState 12 238 (0x100000000000000000000000001000, 0x2000000000000000000000000004e000000dd82440000000000000000) :=
(br 62
(k 7 18 0xcd1a6254558c91d628c6a833ccb0d5364b90d507599616e6c88a17cb107f18a36c678d91721362ac3b8d528c5884d9ae5e84e8c51921ec588d51a636cb509b19a28c758b518a34cc10d7344334698c11223445c8688d31723ac4c92a19a354a30d32d46e97602c4d928c4d9ba174558eb1aa2ec1e4b516e20c649860c31ae6c98e0d13ac628c117631cbf)
closed_12_24)
set_option maxHeartbeats 8000000 in
private theorem closed_12_26 : ClosedState 12 238 (0x100000000000000000000000001000, 0x2000000000000000000000000004e0000009d82440000000000000000) :=
(br 86
(k 5 11 0xcd16a25c758bb1a23146d8dd36435c678bf1862ecbd)
closed_12_25)
set_option maxHeartbeats 8000000 in
private theorem closed_12_27 : ClosedState 12 238 (0x100000000000000000000000001000, 0x2000000000000000000000000004e0000009d82400000000000000000) :=
(br 66
(k 7 18 0x1aa3745a8c1192224688384688b525c6e9760d525c648e116621cc309734c374db0b91462ac6a8db1a26b86e8d71a236c5d8c52b41462acd71b62cc6296219a34c5e97e0ab35c6c8c517e2cc244d50bf16a4c8c90ad192618e131c334698b117e2643f85f98235c688dd18e678cb)
closed_12_26)
set_option maxHeartbeats 8000000 in
private theorem closed_12_28 : ClosedState 12 238 (0x100000000000000000000000001000, 0x2000000000000000000000000004e0000008d82400000000000000000) :=
(br 84
(k 7 20 0x6984e891172638971c21a63ac438ad18a5f85f9ba17e2d4698911c22546e96e0d117e26c62996364cd06c8e12dc658bf1d6314364758421dc4d8ad0d9196588b51aa2ecbd04e8470da1fc4387d12a758c71a6334568dd33c2fc5e87d15a31c5b9861c2374758470ae314438bf1a2608d7)
closed_12_27)
set_option maxHeartbeats 8000000 in
private theorem closed_12_29 : ClosedState 12 238 (0x100000000000000000000000001000, 0x2000000000000000000000000004e0000008582400000000000000000) :=
(br 83
(k 0 0 0x0)
closed_12_28)
set_option maxHeartbeats 8000000 in
private theorem closed_12_30 : ClosedState 12 238 (0x100000000000000000000000001000, 0x2000000000000000000000000004e0000008182400000000000000000) :=
(br 82
(k 8 25 0x19e3acb716a384548bb3342f47f0890678f2348db0843746d8cb1922d4970cb0da2cc6d8bd2fc3acb90f63540833345a96e2545c8bd11e25c6e9b20eb14632c7716619620c6d8891a4648870f63545f98a29c214658b51b216a5b8d514e254d103f9b232c548bf17a254388d119e1b26a8b50cf2cc2f46e976324539860bf32c6c86c8fe33c518a71d6698428bf17a36c2fcc51ba2e45395a1ba19e598db16e2fc62834c4532c5a8e106e88a2b4708c910e2fcb92c42245f8bd16a2dc6187b1a22c4568a735c3246b8cd1a20ea5a8bf18a29cc1)
closed_12_29)
set_option maxHeartbeats 8000000 in
private theorem closed_12_31 : ClosedState 12 238 (0x100000000000000000000000001000, 0x2000000000000000000000000004e0000008182000000000000000000) :=
(br 70
(k 8 24 0x6186b1d61fc4789d15a2d44c8c50c32946a8d114e6c86782b9822c4628d10d518e6186096a0ae314ad14e0ad31cc92145b86787f10a1dc4d8c51aa2742586f1ae2d435cc119229c5b97a0ab1243a86b11630c5b85b97a29c6b9521ae31c31c6f0dd1d635c3786d1923f8528d72a45e8d114e658638cf1a20541f84f0ce1cc348a317a5f85b8ab0c61ac3d8dd1460c52dcb30ea224688870bd2fc608658b71d62d4448951b2528d506593a6386399217a36431952668558d715a1fc5288f146344538cd17e2dc759a60bd2fc6a8dd16630ce1)
closed_12_30)
set_option maxHeartbeats 8000000 in
private theorem closed_12_32 : ClosedState 12 238 (0x100000000000000000000000001000, 0x2000000000000000000000000004e0000008082000000000000000000) :=
(br 80
(k 8 21 0x1966784689b1c2364b71b61a236c6788b10e334a50a50c62a44a8770be1f46d97608b0ee26c4799e1fc5b97a16a2f4c30db19e6e830c4a87b0fe17c348a333cc10529121d46d87597a274bf08f16a264348c11b2334618bf1c263821cc319e2fc639aa29c304688a51aa30c5f8c71962f4539ae0c131c4d87d1863546e8d716e36c538d1196384c906999e3646889b0c735c61831c9d32c5e84796a12a1b2108891a21ac678638cf28cb70d9374708639aa1aa35c6e8b52943445e8b710e1ecbf0eb36c30cc92c431c5f86f1923646d8e11ba3445a8678a91a2618bb0eb1765e8618c735cad)
closed_12_31)
set_option maxHeartbeats 8000000 in
private theorem closed_12_33 : ClosedState 12 238 (0x80000000000000000000000001000, 0x20000000000000000000000000052000001dfc004c000000000000000) :=
(br 110
(k 5 12 0x5e8951822644b8790992446f8cd0b31b65a8d509b1862ccb9)
(k 8 20 0x3145b8cd0498c72cc4799206a9666489b1c23943ac6389b344668bb2540e62dcbd18a32c37c4d9260ab3943c99a1aa23c4a87934433c628bf324910499563ac378df30418e34c598d51825e85d8cb1a23248d0c71ca3048f19e334254628b71ca32c6d8c719a6f912192254488970ea18a658d518236c2ccbd19e17a334698db1aa6f85b89b12a344648bd3942cce10c118a2ccbf20435c478d116e16e2eccd02f966648668d11ca23cc505b8e5176668df3042ec728db12223c648c11a23146f97a18a2f45999e166324628df0c62f46797e4c86d86d8bd3ac678df0c90de23c6d9ca1ca23c758df13233c9509b12e32c6887b334234599261362643d89319a37c3546f92a30cbb1822fcb908f0c919e4c8344cb12a264ab0ab3145d86288118e34c5586f1a23244a9661963246286916637c9b03140d3949706896e37cbd0df38418a4c8911c2344d71d61ca37c5e9820499be3045f09223c5b97e36cb5))
set_option maxHeartbeats 8000000 in
private theorem closed_12_34 : ClosedState 12 238 (0x80000000000000000000000001000, 0x20000000000000000000000000052000001dfc0048000000000000000) :=
(br 62
(k 7 18 0xd313632c648dd0db2d4478cd06b9a63ac4b85711e1d4618c91ba5e8758991b612e6f8c916a628334cb1aa6883144c8c932c618db17a2ec448d11d6728758ab0ea2f4628c31925f85a8c91663446999e1be6383945f9562545b8c719218620cbd0792ecc1)
closed_12_33)
set_option maxHeartbeats 8000000 in
private theorem closed_12_35 : ClosedState 12 238 (0x80000000000000000000000001000, 0x20000000000000000000000000052000001dfc0040000000000000000) :=
(br 63
(k 6 16 0x2fc638751b60db2fc4d97a3746787598a19e314cd0d312a35c658db1be19a458931d631c6196e18237c4b8cd19e3143c8bf1265c86b8cf1323145e8bf0e62e46d96a32437ce1)
closed_12_34)
set_option maxHeartbeats 8000000 in
private theorem closed_12_36 : ClosedState 12 238 (0x80000000000000000000000001000, 0x20000000000000000000000000052000000dfc0040000000000000000) :=
(br 88
(k 8 22 0x2ec708b71b632cdf06e9162dc6f87f11e2ac658658fa20c4c98204d9b61c4659be35c4598a33c1022dc630bd20c6199a1ba2243046690633c33cb30cf254e50668cb1b64d87f18a23437c6292e18a2348311e1aa3348b0cf254608c33ac1c22ac6d8bb1d61cc6f8b3254628cb0cb18a3ac609226386587f0cb1763e8970cb26c628eb19a36cb508f19a33c5d8c30bb19a33c970e52dc2f46d8fe0df19c7292a5c8668669562cc638951323545c8db34411e4684d18a1f4678dd1aa3345a8e50b7304c9)
closed_12_35)
set_option maxHeartbeats 8000000 in
private theorem closed_12_37 : ClosedState 12 238 (0x80000000000000000000000001000, 0x200000000000000000000000000520000009fc0040000000000000000) :=
(br 86
(k 7 22 0x708c30cb1622f46e8e11867286d8bd17e32ceb0b732436c0ea2ac59916394408690e237c951ba1d64689104488d0fa1a4488924798e0bd0f2394831d632c4889712637c5f8c930430c478eb1922546a99a0992f4608c3192334498e534c3ac698cb1262f46d97211a2cc6988f17e19634c9733c122304c517a34c598cf35c384628eb18e126648d30d31562446596636cb5)
closed_12_36)
set_option maxHeartbeats 8000000 in
private theorem closed_12_38 : ClosedState 12 238 (0x80000000000000000000000001000, 0x200000000000000000000000000520000009fc0000000000000000000) :=
(br 66
(k 7 18 0xb91e4df18e344648910ab1766682c4df2d42dc5889516a2e46e8c91a2608304ab0f62fc648b308d0be25c8b19a2e4ad0c915638431c708bb1ba608cd30c0ad2cc8919a324689a6172304668ad11a22c488891a22cc6485b8df1763149919e10623c708b91a231464895132589ca182176334299321a2418559121cc618d335c2ec7286f07f2e4648588b723c5f8dd0dd192568d11ae6d8cb)
closed_12_37)
set_option maxHeartbeats 8000000 in
private theorem closed_12_39 : ClosedState 12 238 (0x80000000000000000000000001000, 0x200000000000000000000000000520000008fc0000000000000000000) :=
(br 84
(k 8 26 0xad394758e103a9662ac891162d41e49711e1fc354b132c23c458ad1aa1ca599921be2cc7585f05f2ac2ac599261563687f3143ac728c91661dc3f89112a688588c90c51a225cb31566d8728991b6324628dd2fc3ac37cab0e65e81f4cb1ba2545f85f9a217e728d51be60824c65982638304cb1aa2f46d83545f37c6e8b518e5d83544792a2ec5e8c91b6394d306f92a3743f89711e32c568db12239436cbf17a5c84688912a166498659b617e2f4b9176182638d30750fa234c930c1a42886f11e1a64c8b911a17234c751122c4648c30c31fc30cdf1a23546e8bd18e668d7)
closed_12_38)
set_option maxHeartbeats 8000000 in
private theorem closed_12_40 : ClosedState 12 238 (0x80000000000000000000000001000, 0x2000000000000000000000000005200000087c0000000000000000000) :=
(br 83
(k 0 0 0x0)
closed_12_39)
set_option maxHeartbeats 8000000 in
private theorem closed_12_41 : ClosedState 12 238 (0x40000000000400000000000001000, 0x200000000000000000000000000780180000000800000000000000000) :=
(br 98
(k 6 18 0xc117e71877116176384990dd1622fc488870ee384831123243845f87d1622aca30cd1c62accb0e11566185595a29c30c708c92bc2744d8ab18238cb506097e30c658771c229cd9)
(k 8 25 0x2b4558dd11625c2848513a7185f8ab11629c5b8c72c42dc318df1462f4810e31ba528890bf17a35c5886314a20c5d8e30b717e558df3041c65089316e4a838cdd1421ba608631be2ec990a107194225c4494a2ac5f89916e6586e8cb0e3112498b313229c3747d099254c90871ae2f4498c91122544c8b116e2fc5595e17e2b4408ab0c915665864932156588a514e14a608d72a416625c6099613c5f85f02cc9132ca5112254518a718e0cb2cc5289d1461d45399219637caf16e2ecc30578b30ee294379962c4648c717e07d32c6096e264438a71ba38ccd06486113a438c10bb19237c4e8c724c318608a92ac2ac890c12dc539aa1ae1425f8d50d72ac668428ab1463344e8c917e619c20cb1ae3e859162264708708e238c17c7192a18635c6595a15a5b8a70cb1822c45386f2fc1c2498bd2a4b50d71121f44d89717a1bc528a71621863843b83710a2d47198226456856996354d9))
set_option maxHeartbeats 8000000 in
private theorem closed_12_42 : ClosedState 12 238 (0x40000000000000000000000001000, 0x2000000000000000000000000007851b001be00f04000000000000000) :=
(br 89
(k 6 15 0xdb0ea1b46b9260709864985d1b65e88513218237cb90bd1b61ec428830ba1b44c96e06093e35c932541866f8ad16e20c9d0b91ae38ccd0b512a2144e8d72fc2fcc7)
(k 8 18 0xb91826d87098e0e124c5097637c3846d87b0f23046f96e17635c4c8c713e0ee304639365e85b85c8ad27c6389530c0f61dc990df18e1ec9f3140c12849b18a30c4a8b71be0d726c618c71322b45b92209f1762dcd51863146092e7186d8df1c61be5c87098e1c66285c8e32dc17a5c8c50f62b4709864e812a3349317a2e45d9c2314618df0911424e97e1c226c6f87093a27c3346f89f30c2dc4d8c72f4384bf0e117e2842ec9f35435c628b916e7190a0a10ee25c6b8c736c5d85d8690f25e85e9861c230c4e97e09b13e428bd186608618e11722b46b9be13e2746f8c317e2dce32041c62b46d9821bc6a86d8bb37c17a4d8bb0c138cc50d515a30c3d9c24385d8ad0cd0de31c6096e12e2046b98637c2b4e30ad1be6289d17e418176708c30ee2b49306f9c2418e30e32641422ec5692617e418992dc2e46089f18635c9b0d71323044d97a36cb5))
set_option maxHeartbeats 8000000 in
private theorem closed_12_43 : ClosedState 12 238 (0x40000000000000000000000001000, 0x2000000000000000000000000007851b000be00f04000000000000000) :=
(br 88
(k 6 11 0x16e25c668e30df16e5986389d17638c8310e1be2ec6b8c112a4d837c9b18e20c7198a1c22ccbf0d717e20c4d8c51c636cb5)
closed_12_42)
set_option maxHeartbeats 8000000 in
private theorem closed_12_44 : ClosedState 12 238 (0x40000000000000000000000001000, 0x2000000000000000000000000007851b0003e00f04000000000000000) :=
(br 87
(k 6 14 0x36c2e4638d528436cb50db2c4708638e1204384830e133436c709660df2e43d97e0b32b45e8df19a6185e8b118e30cc5)
closed_12_43)
set_option maxHeartbeats 8000000 in
private theorem closed_12_45 : ClosedState 12 238 (0x40000000000000000000000001000, 0x2000000000000000000000000007851b0003e00f00000000000000000) :=
(br 62
(k 7 14 0xb71be6d8c306d8b72646f8c32e435c4d8c31be3a8508af1864085b8830f630c4d9c61722dc3c8e318e30cbd0718f220c5798a0c32e4498b317a36cb50b31422ec284951322b4628718c31b65a85997237cc10e31422e44f8d51762f4bf)
closed_12_44)
set_option maxHeartbeats 8000000 in
private theorem closed_12_46 : ClosedState 12 238 (0x40000000000000000000000001000, 0x2000000000000000000000000007851b0001e00f00000000000000000) :=
(br 85
(k 7 16 0xbb38426c811221be5884d9821c2598284428b32dc5d8df12e1dc6b9721421d45b8b31221f46389d2fc2dc5d8970f22cc4e8bf162718718bb1260b724cb917e14224ce12bc3845b89b1661f44e8e312a2c46d96a17226c668950ee2bc4e89730c2fc7184f15e30cc5)
closed_12_45)
set_option maxHeartbeats 8000000 in
private theorem closed_12_47 : ClosedState 12 238 (0x40000000000000000000000001000, 0x2000000000000000000000000007851a0001e00f00000000000000000) :=
(br 100
(k 6 20 0x1724988110e1ec418970aa2ac3786f8c11423e8b312a354718608d51be5a8598a12bc588c505c9761bc3d89518e2cc99)
closed_12_46)
set_option maxHeartbeats 8000000 in
private theorem closed_12_48 : ClosedState 12 238 (0x40000000000000000000000001000, 0x200000000000000000000000000785180001e00f00000000000000000) :=
(br 101
(k 7 19 0x9b1be1be5587b0bd31ca11763545681d4629222f46d8e30f25b837c5e922618608bd1aa36c6f96a0df16e314a118616e2f4668790ea488e30ab3048105b17621c388df18a36c618d716a578638cd15e2dc7193217a1dc6d8c70cd17a608d7132186578df2cc30c6f99218a1223343c96e2f42d4b30b72642dcc30c318a6493a16e30c718c91822ac2845a93a31cbf)
closed_12_47)
set_option maxHeartbeats 8000000 in
private theorem closed_12_49 : ClosedState 12 238 (0x40000000000000000000000001000, 0x200000000000000000000000000784180001e00f00000000000000000) :=
(br 108
(k 7 21 0x38430c5c8851224e8d70c31ae2647d17a0bd19c730970ee1f4718cb1ae4d86a8cb15a43836c568be1247193e1ae3785b8d71822b44f9421862ccc90c11aa2b43792a1b62b45c87196e1bc6b9261aa304508718d7192498cb2fc38c648c51c230c24cbf2ac32c558d51922dc2dc6b891156324bf166418568e11562fcb1)
closed_12_48)
set_option maxHeartbeats 8000000 in
private theorem closed_12_50 : ClosedState 12 238 (0x40000000000000000000000001000, 0x200000000000000000000000000780180001e00f00000000000000000) :=
(br 110
(k 6 17 0x1926f86f9822b421c36c9f12e3647117e13227c568bd1262cc5f90a18237c7d0bf1b65a8608df26c182498bd1420c72143389d0da2d44b87d1c64d8731062bc2ccb119a37cb7)
closed_12_49)
set_option maxHeartbeats 8000000 in
private theorem closed_12_51 : ClosedState 12 238 (0x40000000000000000000000001000, 0x200000000000000000000000000780180000e00f00000000000000000) :=
(br 84
(k 8 20 0x6e8991aa668d91c615e2cc6c8872e43b8df07095e26c3b8df2f424c558af106334568bd30c38c5e8c31c24f8618b332426c418c91c62acc50ab05595e5089d0c326c4c8559261bc5e8d504513a1e4718c32dc16e618cd0ee2bc649666585585f16e3845c8430c913a598dd0b71c24a8bd13e5f86687b0ee3844189510e38c648d518a588324b313e2dc5f88118a3742cc5b9c62ac588b91b65a8598b717a1bc4d8ab19627c5f85e8dd0de2fc4f8b7124588df10a608d7)
closed_12_50)
set_option maxHeartbeats 8000000 in
private theorem closed_12_52 : ClosedState 12 238 (0x40000000000000000000000001000, 0x200000000000000000000000000780180000600f00000000000000000) :=
(br 83
(k 0 0 0x0)
closed_12_51)
set_option maxHeartbeats 8000000 in
private theorem closed_12_53 : ClosedState 12 238 (0x20000000000000000000000001000, 0x2000000000000000000000000005c60b0018081a44000000000000000) :=
(br 81
(k 6 17 0x3143f8df0bf1662ec6f96a07f24c6c8df16a384a50628b524c6d10e18e688364bf0de37c688c118e21ca10d716a2fc4a8751423845b93a1a231c6f95a1763044d8b51a22dcbd06b95a2745e8d32ac538d5)
(k 8 20 0xb717231c618d50b72744b85c8bd1c225c618d12943545a8c10b734c2f45a9be30c9506c8e20b318e498d93141a637c9325434c639722f47585e9865f82f4c11be1a6294d51864383848d12e2fc314b51861bc5c9760d312e1fc618751be1c43c93616e35c6f86097a30ca505f97a34c6393a0791b2158c11be5a8708d5186274d120c1e413a5b8b31fc698c116a1d4638bb0eb17634c5297e12a37c8702e89b24cb903f8bf24cc32041c23387918212a37cbb1aa35c4e8b51720bd3044e98e5686f8bd0629ae4e8d31b22d435c5c8d52b42f46a8d31be5d87589d1c22e4bf18655837cd90df16e2e4bd0d918e3046289d1be568d72a4538608df16a20c5e8e11aa16a1dc438bd18e61831c4c84b304bf0df1b234c5f956156314618bd18e5d8a70bd15612c698bb14e31c6b95218e3143d8d713a3445a8e11be1be558831521ae5d8d52b4a1))
set_option maxHeartbeats 8000000 in
private theorem closed_12_54 : ClosedState 12 238 (0x20000000000000000000000001000, 0x2000000000000000000000000005c60b0018080a44000000000000000) :=
(br 72
(k 7 16 0x11a2743047118e1be2d43589d146384d106310e2cc5f92a1be1be528d91c25081249d09d3641825f8d71a22d4b30c11321245a8bd16e6395a1ae3ac4b89514226c358ad16a5c8304bd1422e4bb06c96e1d4234bf0d92cc5d8b912e2d4ab0df1ae1ae2f49d18e16e5282f4df2fcc306b9be2ec6c9aa0c337ca9)
closed_12_53)
set_option maxHeartbeats 8000000 in
private theorem closed_12_55 : ClosedState 12 238 (0x20000000000000000000000001000, 0x2000000000000000000000000005c60b0018000a44000000000000000) :=
(br 79
(k 6 12 0x344df06898a2cc6f87597a2eca30d914a35c4e8e13543ac6c8c506e3844c8d31ae31ca914e1d61a46f8a10bf1d66c86b95229cad)
closed_12_54)
set_option maxHeartbeats 8000000 in
private theorem closed_12_56 : ClosedState 12 238 (0x20000000000000000000000001000, 0x2000000000000000000000000005c60b0018000244000000000000000) :=
(br 71
(k 7 14 0xc73646884a9823843444a8329c25b82ac911c23044d84f98e17e5b97a1c211a4f8ab16e5684389513e2fcc509513a2845688713e314d50629d62ac6f8d512e2d4698912a41be5e8bb12e3ac254b518a2dc3acbf156618a7)
closed_12_55)
set_option maxHeartbeats 8000000 in
private theorem closed_12_57 : ClosedState 12 238 (0x20000000000000000000000001000, 0x2000000000000000000000000005c60b0018000044000000000000000) :=
(br 69
(k 6 16 0x1ae6288f0d92a435cad0e110225c9f0d90e1314478c12fc3143b8a911e384698d11aa25cab06a8951ae6c9761aa1dcb914e0bf1ae568a30c623c6097a0c11324981c4ad18228c6b97a17a5d8e131c1aa498bd11e2fcc3)
closed_12_56)
set_option maxHeartbeats 8000000 in
private theorem closed_12_58 : ClosedState 12 238 (0x20000000000000000000000001000, 0x2000000000000000000000000005c60b0018000004000000000000000) :=
(br 66
(k 7 17 0xab18634cd50912dc3c84786d28c1dc6a8d918a21c950d91a64e84e98e176244df0d51a228c6c89118e4f85b8b51be13e508b9294538558c51c229c4f95a1c2234244ab0c71be5a86f94a1be5c89f2f437c458c714a28c708319b227c538bb0831562445c97a1722ec5b8e12b4d7)
closed_12_57)
set_option maxHeartbeats 8000000 in
private theorem closed_12_59 : ClosedState 12 238 (0x20000000000000000000000001000, 0x2000000000000000000000000005c60b0018000000000000000000000) :=
(br 62
(k 7 19 0x60817cd311e26c7598a3546b86c8c510623c6a8c12b46f83544f9b2214469662d40eb27c31883364294a116a5f8408d317e5586283d8730ba31c698d514a26c569b21b231c528d31563b8df2dc538428538ab13e5086b95a2fcb904f8d71be2e4850831a23046b8a714a508b70d71be2749117e6186c8b70de28c344b517e18e18c378c118a7583ac791821bca11562e4bd)
closed_12_58)
set_option maxHeartbeats 8000000 in
private theorem closed_12_60 : ClosedState 12 238 (0x20000000000000000000000001000, 0x2000000000000000000000000005c60a0018000000000000000000000) :=
(br 100
(k 7 23 0x1060ea4e8bb09d24c4589b12a21c31cbd06c8d32dc558eb1163e82f43e96e21c8d1520d32dc6a82d0d51f48f04a96e1b4428d511a16e2ac7d10e48812a23c59152344b71ae4b8628d71a62ec6a93e1ae3444b89f17a34c5d94216e2d46a8bb1a65c8518750fa2a44d89716a34c3d8d529411a6c88f1763acbf14e0be1522ec5186b0f65b86395a17e2b4930c717e5089714e6086081acc72744589714a3146b8a71562a44f8508fa2fcc3)
closed_12_59)
set_option maxHeartbeats 8000000 in
private theorem closed_12_61 : ClosedState 12 238 (0x20000000000000000000000001000, 0x2000000000000000000000000005c6020018000000000000000000000) :=
(br 103
(k 6 14 0x2a4d31ae4286f8b51862a46b97a05a9d626ca31aa5085e98229c2dc17a759323042e8830be29cbf0e11a22fc608a30d32cc3048114e438708d72b416e3049b12a2d42f47d13e2b45f86986f12a438a70e635cc9)
closed_12_60)
set_option maxHeartbeats 8000000 in
private theorem closed_12_62 : ClosedState 12 238 (0x20000000000000000000000001000, 0x2000000000000000000000000005c6000018000000000000000000000) :=
(br 101
(k 7 24 0x6f8d92945d8c903394622c488bb18231c2fc6f8a52e4bd0df33c2ecd506f8d51b24f8cf2a42942f43986d14620c5d8711d61ec6c98e24c648d11aa0a522c3c8a11923446a93e2a46795a12e2fc468c70ad17e528bd1765b8a704b9b2304478c71061822b4548c928428c5d9a633cc50df17a234538d50912a4ab0d518a294c3)
closed_12_61)
set_option maxHeartbeats 8000000 in
private theorem closed_12_63 : ClosedState 12 238 (0x200000000000000000000000101000, 0x2000000000000000000000000005e6300000880000000000000000000) :=
(br 86
(k 6 18 0x1c26c89314a16a3843646512218424c7511225cd508b30c4e86c8af0d511e3286a9226283b89d12a6b8658a30fe1dc6c8bf2f43544b8bb1ae588578bd17e6086b8c916a30c5498e0a33147089512e2c45c8bf18631cdf)
(k 8 22 0x20cb31522ec478c317e32c3245489b18e32c7d0d51be3649516233c5a832c5a8bf2cc588cf176668438ab13631c31c6c92233c3346494a2c45a9ae0e1116354af12636426ccd0af1b2478cf16a62826c4185715624cc50de1ec708b30e11aa618b119e1ae314b50244b73645797e4e835c708bf166324af19618a498c31561625a8df30417e708c516232c3146799a1ae6086297617631c629be5083841a8610fe24c558d93146686a8df254314af18e0c53547d0e12844c8cb17e0df20c438bb33c2ccc12f42dc4b8c911e1f4658bb17a0fe1ec4d85f0de324478a11963846691637c1c2628bd12e33c3d8f21c22cc648bd304618d528c1bc478911962ec4c8cf18e19e3146b96226c23c4d8cb1c25786f86725c2546399212a668678ab2f4b9))
set_option maxHeartbeats 8000000 in
private theorem closed_12_64 : ClosedState 12 238 (0x200000000000000000000000101000, 0x2000000000000000000000000005e4300000880000000000000000000) :=
(br 109
(k 5 10 0x1b22fc3e8c90931921f45998237c5886f8cd2841f4648df0a91764c8a11625682b4af19e2fcbd)
closed_12_63)
set_option maxHeartbeats 8000000 in
private theorem closed_12_65 : ClosedState 12 238 (0x200000000000000000000000101000, 0x2000000000000000000000000005e0300000880000000000000000000) :=
(br 110
(k 7 19 0x528b50cb1c226c6a88928c408358a31b24889d18a18e3c85e8df15631c7092a2a4254608b91b22a45e8972c432ccd095146598548c70c22d47089513a2c4518d91be30cad06195e2ac4b8cd18e26c5985e8c328cdb09917a2c43885116a2dc5988f15614cbf)
closed_12_64)
set_option maxHeartbeats 8000000 in
private theorem closed_12_66 : ClosedState 12 238 (0x200000000000000000000000101000, 0x2000000000000000000000000005e0300000800000000000000000000) :=
(br 79
(k 7 16 0x5f8d910e25c518d713616265825c670ee21c4a8c90de668548db1ae334a104999632447895142274608d719a2ecd50708bb192658af19a26c5c8d917e28c6797a1c230c568c9172244498db2d42a46d8c30bd28c6689b16a2e4dd0c919e3844d8dd186354508db15a35cdf)
closed_12_65)
set_option maxHeartbeats 8000000 in
private theorem closed_12_67 : ClosedState 12 238 (0x200000000000000000000000101000, 0x2000000000000000000000000005e0200000800000000000000000000) :=
(br 104
(k 7 20 0x17e1322942d07e27c408c908f17e1644c8a21be5584c8d91ba27c5f89b2f437ccf0d53042f46a94608e1ac418930ee21c4f8cf0932f433c5f94a5082ecd51462fc608dd2cc2946a8b30832fc2789118e2a46d96a18e3546782f91e2a420ca11b26285d89f0ee33c3586a9662ac6c8bf30c3645e85f2e426c598bb15628ccd)
closed_12_66)
set_option maxHeartbeats 8000000 in
private theorem closed_12_68 : ClosedState 12 238 (0x200000000000000000000000101000, 0x2000000000000000000000000005e0000000800000000000000000000) :=
(br 105
(k 7 24 0x6389b1422dc4a86f15e2fc5c8d713e3846087f0d515a30c6096228c2e4cf1b619e0d5196318531062b46788a15a5286a8e124c6d97a13e2545e8db3241923f8ad12e2945e893186374294438931ba4d88319e6285e8c9146688578bf17a344518db1ba598518d519235cab)
closed_12_67)
set_option maxHeartbeats 8000000 in
private theorem closed_12_69 : ClosedState 12 238 (0x200000000000000000000000101000, 0x2000000000000000000000000005e0000000000000000000000000000) :=
(br 83
(k 0 0 0x0)
closed_12_68)
set_option maxHeartbeats 8000000 in
private theorem closed_12_70 : ClosedState 12 238 (0x10000000000000000000000101000, 0x2000000000000000000000000007e6044000000000000000000000000) :=
(br 100
(k 6 15 0x15a678568cf2745e86b9561ae17a5691223c27c6792a26c5986f8d711e274558bd28437cbf0688bd37cb914e19e2a4608a117a29ca5)
(k 8 22 0x678d137c37cb10df1b22cc35c599826a8498bf0ea27cb50df1a63644b85f8d32d4539421b2116698578871522d4411620cf34cbf0d91a22fcdf0bb19e6b86c98229cad0bf10224c5a835c8b30424c5a96629c950df1a234c4f86f03547520cad1421be2d46c89b1664a85597e1a22ec81126176488698df10e3445d9963045397a1422bc5389b1a22cc5e8931a64e85a85a97e1ec22c5f8cf2b46b86c8ea25433c6b93a17e5086c85319e3445985a0d537c6c8bb2c425c3788f13a2bcbd14e26cb906f8b12a4478911822bc5a8658ab11e5e86992616a5d8990df26cb70b312621c5a8b90cf1723a8658cf28437c2c46c8ea2845c95a15e21cbd0ad30419e588b30ae3545e96e13e32c678d135c5394a1761766f89716e2846984a9a229c6a9460d53645e89f12a2042d46b9260ea488a717e1222fc2f8752bc364cb0bb2dcc3))
set_option maxHeartbeats 8000000 in
private theorem closed_12_71 : ClosedState 12 238 (0x10000000000000000000000101000, 0x2000000000000000000000000007e6040000000000000000000000000) :=
(br 98
(k 6 20 0x27cd906b9021c43c87f16e6086c8b729413c3f89b1aa5186c92a17a2bcb90c12d43649d0bb08a3546b82f1362544988716e4c8a10498b31766097e0631724599e29c588d1)
closed_12_70)
set_option maxHeartbeats 8000000 in
private theorem closed_12_72 : ClosedState 12 238 (0x10000000000000000000000101000, 0x2000000000000000000000000007e6000000000000000000000000000) :=
(br 102
(k 6 15 0x6189517e2f4498698931965089d0a926c24c618d919e26cc51460bf304678af0c2364368ab2ec2fc6f9a2186324298771062a46f8d919e15a6985f8ad0da1dcbb1a2448568bb16e33c294a118a588a7)
closed_12_71)
set_option maxHeartbeats 8000000 in
private theorem closed_12_73 : ClosedState 12 238 (0x10000000000000000000000101000, 0x2000000000000000000000000007e4000000000000000000000000000) :=
(br 109
(k 7 18 0xc315e6689f14e2dc678538b719e628bf1ae12e3445f8388811a215c1706a11c1b23d86f05e344010a92dc2dc2d0831544886c98a29cad0df08a344344af15a29c3d89f19235ca50b715a364538cb2f41cc488d30ba2b45e89d18a29cb1)
closed_12_72)
set_option maxHeartbeats 8000000 in
private theorem closed_12_74 : ClosedState 12 238 (0x10000000000000000000000101000, 0x2000000000000000000000000007e0000000000000000000000000000) :=
(br 110
(k 6 18 0x19a2544c86d95a2c4334a315629c33c5a92226c4482b4d319a2c44995e15a548678ad1622cc2d8b51465b8c91ae17a32c628d7162608b9)
closed_12_73)
set_option maxHeartbeats 8000000 in
private theorem closed_12_75 : ClosedState 12 238 (0x8000000000000000000000101000, 0x2000000000000000000000000007f2200000000000000000000000000) :=
(br 101
(k 6 23 0xb11b228c618590d61fc678b510219a33cb90cf244186628cf1b223c6695219e5584888d112598970cd3445d85a8751ae2946294229c2c4448cf1a2162344a114e35c648bb2f41ec558d114e5f8c7)
(k 8 24 0x19e6886199a28c5585b88915620c6789918e6c83449d16a0d9274910fa33c26c8911a1764c8a311e648578c30e62ac668a31b25c82bcbb0fe3346e873146364ad14e15635c5d8d10b913630caf14e364d50688d719a4d8991223645c8579761b25198a0af31430cdd17234430ccd1461722c4d915a29c9f0579762c4568cf1a218c5c83449117651819cb90d214c418d72ac5397a0b710e35cd11ba31c5a895152162374c50c915a35c9f17233435cd91aa1a22443a8b71ae2ecab0d10ea2ac6a8d71765e8a728412a1d4489861ac678cd05c9866487b13e20c508ad14e3445192e0c51724e87915e2d4538cf2941362346e9621ba2b4991462bc418d70c31562e4d90b91b22ac6b8990d633c910b90be374568cd0d628c9717629cb302d86b1aa588830f632412c2d8c90da1ac3d8a92444a8b91a21a21cc598b10fa30c5486c9725582a4af2ecbf))
set_option maxHeartbeats 8000000 in
private theorem closed_12_76 : ClosedState 12 238 (0x8000000000000000000000101000, 0x2000000000000000000000000007f2000000000000000000000000000) :=
(br 105
(k 7 19 0x18a2ec14a354751723348903a8873546186b0ee334658a513e588628cf1022f45d89b11e3546b9920b12e46b8dd2341624a88d13e324518c5344204648b91762344a88f17a0f25594229c1bc6b89f1863346e8d11722845395a1462c4528cf176254558a11865b8314b11a223cbf)
closed_12_75)
set_option maxHeartbeats 8000000 in
private theorem closed_12_77 : ClosedState 12 238 (0x8000000000000000000000101000, 0x2000000000000000000000000007f0000000000000000000000000000) :=
(br 109
(k 7 29 0xb1204558971462243285f10e668d519e264648c713a3444f8d91760cb18a588bb1b2508364659221ccbf0b317e5281ec439922945f891156334a90cd1922fc2b8a11a22ec4f8a92b453827467887324598a51b2578548a31562fc698a11765b8658af17e3645687b18e354c3)
closed_12_76)
set_option maxHeartbeats 8000000 in
private theorem closed_12_78 : ClosedState 12 238 (0x101000, 0x2000000000000000000000000007f0000000000000000000000000000) :=
(br 111
closed_12_77
(k 0 0 0x0))
set_option maxHeartbeats 8000000 in
private theorem closed_12_79 : ClosedState 12 238 (0x101000, 0x2000000000000000000000000007e0000000000000000000000000000) :=
(br 112
closed_12_74
closed_12_78)
set_option maxHeartbeats 8000000 in
private theorem closed_12_80 : ClosedState 12 238 (0x200000000000000000000000001000, 0x2000000000000000000000000005e0a9c388004003000000000100000) :=
(br 62
(k 7 15 0xb33544c8db0d52b41aa498a1304658a906a8cd12e3f83a8cd24c6c8db1222b4bd0459462b4608cb2fc10e2cc528d5374568bd0c61bc6d85f8dd284b105e8d9152658d10669aa344b30ad1965f85f8b52c46d93e1aa344518ad17e32c3446a93e6f8a7)
(k 8 25 0x2fc5e8ea25c529163342a88f16a3045489d12637c6a8a70bf18232c6a85890e1624b8659be1dc2d46a95229cc30cd186364518374618ea2a4708b32fc539561b22cc6f8d513a13a488cd0cb2c4539121be0d91be384bd2fc448b518217e4e8c30c32c46695a0c3244518c10c114637c5a95a3342ac358c32fc539a21362ac618b117e37c2c4598bd274668498d919a4786c8bd19a5686c8d125c539b61c236c22ca303a97a30c6c8991523846d9561aa3446f9821aa3843788b1863346e9961a21bc658990d11b65e8339223845297e1b629470836c472fc6a9625082ccd50dd1462c45a99a3045e84e85b12e23c668c117a28c6c8b12b416a2c4dd186384598cd17a1964897e19a26cdb0c31b22c46e8db05e8b511cbf12250836cb53445383a849142384448a315a29c6d8d137c9f))
set_option maxHeartbeats 8000000 in
private theorem closed_12_81 : ClosedState 12 238 (0x200000000000000000000000001000, 0x2000000000000000000000000005e0a9c188004003000000000100000) :=
(br 93
(k 4 10 0x27c5089b11a30c658d10df16226c618a5354538dd)
closed_12_80)
set_option maxHeartbeats 8000000 in
private theorem closed_12_82 : ClosedState 12 238 (0x200000000000000000000000001000, 0x2000000000000000000000000005e0a9c188004002000000000100000) :=
(br 60
(k 7 18 0x618df0d66e8619421ba5d86e86e98623c354c124c3546f8c30bb2f4608fa1aa384cd0348cb10e23cc30a51f4508bd2744d82cc5889d1226a87719a2946f8bb2242f46089d19a37cad0709622745d97e0dd284498b314626c4c8df36c30c3b8972ac5386a8dd1be2fc4d8ab13e29cd1)
closed_12_81)
set_option maxHeartbeats 8000000 in
private theorem closed_12_83 : ClosedState 12 238 (0x200000000000000000000000001000, 0x2000000000000000000000000005e0a9c188004000000000000100000) :=
(br 61
(k 5 13 0x1865082ecd50ca37c5a8e132c688db0d11c2568528bb1a236c5a97e1be608a7)
closed_12_82)
set_option maxHeartbeats 8000000 in
private theorem closed_12_84 : ClosedState 12 238 (0x200000000000000000000000001000, 0x2000000000000000000000000005e0a9c180004000000000000100000) :=
(br 87
(k 7 25 0x488353543e8ad12636c2fca53440ba688db2044487711a1b64c8344ad17e458e10bf3746586a8cb1762346086d932244b302f93a2846d8bb1a24f8598dd14a36c3e8ad1322fcbd0d51ba4d82948b1b627c36cbd2c4538d9)
closed_12_83)
set_option maxHeartbeats 8000000 in
private theorem closed_12_85 : ClosedState 12 238 (0x200000000000000000000000001000, 0x2000000000000000000000000005e0a8c180004000000000000100000) :=
(br 100
(k 6 12 0x17e2cc4d8cb1aa0df2b432c7d17a2fc9f1c2196354598cd1b22fc2fc9722432c468b3136354af04b97e2bc4d8a519a4585f8a91b625c579561761121dcaf13e2fcd1)
closed_12_84)
set_option maxHeartbeats 8000000 in
private theorem closed_12_86 : ClosedState 12 238 (0x200000000000000000000000001000, 0x2000000000000000000000000005e0a8c180000000000000000100000) :=
(br 74
(k 7 16 0xcd04699a598324b327c364354b31922646d84693e5e8a10d1152264668dd2ec1a25e8e11923746d88913a5f82ac508931c2354bd0d52ec4f8db1ba6f83544186f2f437cbb1122ac264dd14215a2f4bf1b25783546f97a364374bb0d52bc354c92c42f427c8714a3543546e8db1662644f8890c6234af0ee37cc10d10bf1be344bd0ee25c648cd1b65a8a7)
closed_12_85)
set_option maxHeartbeats 8000000 in
private theorem closed_12_87 : ClosedState 12 238 (0x200000000000000000000000001000, 0x2000000000000000000000000005e0a8c100000000000000000100000) :=
(br 91
(k 7 18 0x1b21ac3c8bb32c08c168471762645588f1c2568264648ab3646f8e12fc1e4518df1c22eca11ba17e37c448e115219638491132354648a32cc608548a516a16c568771be2ec9514e0d92fc568bb13629c668b31be6d84a8db1be3246e88b13a364af)
closed_12_86)
set_option maxHeartbeats 8000000 in
private theorem closed_12_88 : ClosedState 12 238 (0x200000000000000000000000001000, 0x2000000000000000000000000005e0a8c000000000000000000100000) :=
(br 92
(k 6 17 0xdf1462444a8bb13627c6d8cb12e1966686d93211a32c7095e29c13e37ccb1563846e8af1b22946d8a72f42f4558af1c22dcc90af1ba2946f89512e29cb1)
closed_12_87)
set_option maxHeartbeats 8000000 in
private theorem closed_12_89 : ClosedState 12 238 (0x200000000000000000000000001000, 0x2000000000000000000000000005e0a88000000000000000000100000) :=
(br 98
(k 8 26 0xfc6c8ab11e2cc708dd024c790da1fc5588d2dc3746191e2eccd05d94a30c8702c96e3049d0dd11a4181126f9262bc708d11aa364910ab1661aa2c86a976166488d91061ec6f92a1061aa37c558b30b437c590831ec4d92e0f23646e89711e21c458831822ac468cd1765085986514223c4189b1a22ac6a9461aa30c5b85f07b23c408531261c24184088316e3448d0e11b237c6a9225686a8ad1b21aa37c970d528c4586a9560a337c708dd24c2ac6e9421064e89b2f430c558751222b45d95229c15e708df0be2444d88f1ba3345397215e21c4488b11e24c258971b212e23c458b32dc354478b728c3448d0b72545c8e13241c26089d11a29c4b8cd2d411a384af17a28c2f49711e2b437cb919a1be354a116a29cb1)
closed_12_88)
set_option maxHeartbeats 8000000 in
private theorem closed_12_90 : ClosedState 12 238 (0x200000000000000000000000001000, 0x2000000000000000000000000005e0a80000000000000000000100000) :=
(br 99
(k 7 25 0x1ba15a3744186304195a508ab17a26c629aa1ba36c6496e1aa3d83446a8db2bc508568c92f41b6459064c86d8b923c24c4c8b70d22e4cb0688a51922e4628951b62b42b244344bf0a518a3246a9621aa32c6e8bf2cc548b517629c6f8e1)
closed_12_89)
set_option maxHeartbeats 8000000 in
private theorem closed_12_91 : ClosedState 12 238 (0x10000000000000000000000001000, 0x2000000000000000000000000007e0007e00000000000000000100000) :=
(br 92
(k 6 16 0x568cf12a6f8558951021b46a88b1b626cd90d511a23c4d88b19633c35caf1ba50837c951b61be568dd1ae5486c8cb10e344578dd1b65989319229c1a26f8d916636cb5)
(k 8 23 0x4e88b364698dd1ae146344478d933410e294df1a622c468d70a110622c4d86993e1424681d4df1a64e837cad08a2346d8a11ba344a51ae67820ccf1b61b66588711e1a24c99a364af1261ae2b4448668cf23415e668cb1ae508d50cf1ae5489b1ba558558d31464a8a70af1ae354678dd0d110e33c5799a1b635cab06b99e6c834c9b1063746d8d72a4539620d91be34cad0d91be4085686d88b274890d323421c6d8cf29433c910374cb1d4458911e43546e92a1aa518b10d1196558a72cc1be334d11b21a23646b8d52844b86b9561ae5486992a374598a71b65a82a4ad12a2ac3185b11632c6b86f88b15e264698d736c1aa698cd1ba22c6f8a92c43346b8b111e374528d526c19a6d94619635c930932cc5396e0a127c6c88b11e33426c4f88510e2044189515a22c6b95215a28c4288719635cab0d31be3446d96a196598498cb1ae23cb71ba29cc9))
set_option maxHeartbeats 8000000 in
private theorem closed_12_92 : ClosedState 12 238 (0x10000000000000000000000001000, 0x2000000000000000000000000007e0007c00000000000000000100000) :=
(br 93
(k 7 19 0x33c4786b1022cc6b9be32c196678931b2528294df1b2388658a50ea5c82cc7519622c1dc6b9522e434cd92b4518698448972b4478c92dc34cb504c8a311e568cb12e1b46c8d1334538568d91a2334648a90d72c4468a716a558dd)
closed_12_91)
set_option maxHeartbeats 8000000 in
private theorem closed_12_93 : ClosedState 12 238 (0x10000000000000000000000001000, 0x2000000000000000000000000007e0007800000000000000000100000) :=
(br 94
(k 7 20 0x1ba448558cd1a62ccd115e36c2cc5a8751b2274488db0d2374710498a934c6f8cd15e5b8698b31b62dc950890ee25c4e86d889114688d90d12545d94a0cd2dc6a93629c3745586f912324688db1b23545395a15a2545a8d514e2bc9f0d31b62b44f86696a29c6e96219a254488c915a36c1e4498db2dc6a8d113627c34c6d96a1921e45b8db29437cb114e5086d8af1622844989b1ba29cb9)
closed_12_92)
set_option maxHeartbeats 8000000 in
private theorem closed_12_94 : ClosedState 12 238 (0x10000000000000000000000001000, 0x2000000000000000000000000007e0007000000000000000000100000) :=
(br 95
(k 7 19 0x1421b65689117226433c6b8d12a437c6691a19e4a8750d319a4986993e28c1e435c930ce32cbb07b1723544b8db2d453837c8912622c5a8db09734c5397a1be34c6b88b19a24c688b514e15636c6988b16a29cbd2bc2846b8af1522445a8428d716a5d86f96e29cb109312a2a4578688db2d4558a319233cb3)
closed_12_93)
set_option maxHeartbeats 8000000 in
private theorem closed_12_95 : ClosedState 12 238 (0x10000000000000000000000001000, 0x2000000000000000000000000007e0006000000000000000000100000) :=
(br 96
(k 7 21 0x5799e4d8d51963745e8d90cb14a3546c9261aa1966793e19e364448bd12634c9d0dd1965582f46b936364558dd1c4374a30cf0d326c6e8429522f44992a08b2ec5e89f19e1162ec6b9522bc6c8ab2b4374558b70dd254578d52cc2a44488115e27c648cb12615a35c71093254bf0569ae2fc498b717a2ac6e96a1ae2b422cbb0ea24c24ca513a2cc5a8dd1b25c8df)
closed_12_94)
set_option maxHeartbeats 8000000 in
private theorem closed_12_96 : ClosedState 12 238 (0x10000000000000000000000001000, 0x2000000000000000000000000007e0004000000000000000000100000) :=
(br 97
(k 7 23 0xd51ae1dc408d11b617236c5a92a06a99a4e8b9106284488d316a36c398772f42ac518b51b65f86d95a1ae20c498c90d62544d86b9461fc5f8db0d32b46893e1962842044f93a344cf14e04f9aa3a85f0ee33c3f8ad14e2fcb30bd1a217c3d8931b62d45983b99e16633c750cf304538d92bc3345a8bf14615c304d71722cc5396212e2e46a8c1126204538b32dc3046b8668cf1ae568a716e2d4bb)
closed_12_95)
set_option maxHeartbeats 8000000 in
private theorem closed_12_97 : ClosedState 12 238 (0x10000000000000000000000001000, 0x2000000000000000000000000007e0000000000000000000000100000) :=
(br 98
(k 7 22 0x9f1226584687f1422945e8c915a15a6d9b226c5b85e8c316e196196278a31924f8d72ec4381ec3f8a516e2e449982364af0ad33c6e8a70db1261b4568cb13228c618518c114e4a8d933413e204568911866b89714e2dc668b317636cb50af16a20c618b317258827c598b524c678cd044926324599760533046695e354538bd1b65f8d1)
closed_12_96)
set_option maxHeartbeats 8000000 in
private theorem closed_12_98 : ClosedState 12 238 (0x8000000000000000000000001000, 0x2000000000000000000000000007f0022d00001000000000000100000) :=
(br 93
(k 6 20 0xd30579026286b12a35c35ca50d12dc5886886914a254358d728434c8d0578a90952245b9a2558cf0d119e2c4ad0d718a598a314e31c5a8dd)
(k 8 22 0x334931b21a65088118e33c18a35434c9f14a31ca10d118e4284d92a3646e826cd11a636c2f87713a31c992c418e24cd10be1ec528cf1aa3746d96a14a334448688a10fa3546c8cd16a4f8cf2a416a23c419a234c6a8db2ac53820c498cd0e61a251992192334558c52c4324679a61b224c6391a0cf1dc638d30cd20c2d8dd2945395a19234c2ac338570ee21c4a89f1b634cd109513e2a46e8b51aa2aca10b10b113e18c419361943d84b126204c50db2941a62946e8893243b88d2b4538d92bc1a234cc916a354558648ab0ee578a51b229cd70698790de1f42f8730ca20c46899156374851262d433c6695235c35cd90d91b6578a72cc16625c5189515a6684e9ae2345a8dd0d70f62b4c90851b22b44a8d73443444488312a2b44b86b966374930d11ba698688c70b63643787d0d135c5a89515a294698db2842cc6d8d92ac344678ab14235ca914e0d3152648d715637434cb111a2946d8d92bcb7))
set_option maxHeartbeats 8000000 in
private theorem closed_12_99 : ClosedState 12 238 (0x8000000000000000000000001000, 0x2000000000000000000000000007f0020d00001000000000000100000) :=
(br 97
(k 7 20 0x9b13e2d45d8d316225419c4e8b50d9374638a31aa2ec699021c43c8cf0b136c3246d8d713e2ec5a88d1aa31ca10408db1062ec3b86a8a233c5898a35ca90dd0be33c6c88d1b6578588db18a33cad0d72ac274468d51b219a4b8d713e374b3)
closed_12_98)
set_option maxHeartbeats 8000000 in
private theorem closed_12_100 : ClosedState 12 238 (0x8000000000000000000000001000, 0x2000000000000000000000000007f0000d00001000000000000100000) :=
(br 101
(k 7 19 0xd11b234caf09f13a1924388f1a6588d712e0450f223cb10d92bc67893294324498a51b65a86c8931a22d48d0c512630c6d8970c5294a10b110635c18a4f8d10ca25c5a8d72846c8751b6448478a50c325c468791060c5324a119a3443346496a35ca90cf1b21d4448a115236c4b8d72ac364548db19a1b63c8629ba35c698892cc53836c588a5274c70628a53246b8cf16a374bb)
closed_12_99)
set_option maxHeartbeats 8000000 in
private theorem closed_12_101 : ClosedState 12 238 (0x8000000000000000000000001000, 0x2000000000000000000000000007f0000d00000000000000000100000) :=
(br 72
(k 7 18 0x6a8db2d4588a505189b2744b86732435c4f8db12e618418a512e56828c6293a2546188912e2b4468a51625b8a70db186204568d51562dc6b8a7162548498d913a2ac6b8b51522144c9660ab1b64e86714a2c413a2d4c31625986e8d91fc1acc906498a548a732c5d8cf)
closed_12_100)
set_option maxHeartbeats 8000000 in
private theorem closed_12_102 : ClosedState 12 238 (0x8000000000000000000000001000, 0x2000000000000000000000000007f0000c00000000000000000100000) :=
(br 92
(k 8 19 0x628dd1a233c2c4618bb18a4f8284d519e344950a112a2ec6e8d528c176508771a233c9918e1862546784693e2646993a19e2746189713216c6a96618633c6a89510e334598d11ba6c86988118e3545d8950fe3746c8a31665285d8d3132568a70cb186254568911a22ec6e9521962a43185f176284618d91ba112598678d1264568a72ac19e428871422746e8cb0ca2d434cc515217634c950791764f8b315a29c6c95e0dd2c4668c918a33c6886c88112a344669460a32cca515629cb7)
closed_12_101)
set_option maxHeartbeats 8000000 in
private theorem closed_12_103 : ClosedState 12 238 (0x8000000000000000000000001000, 0x2000000000000000000000000007f0000800000000000000000100000) :=
(br 94
(k 8 27 0xd319a2dc678d51ae324498314a312e33c6b922364568830488690fe688531461d4588ad19a1c417cb911e31c254479b220cab0344a3324298ad1aa35c1aa688d72ac34c398b92dca10448a10a23146a9a628c4286d18e33c648871225d81046d08614467835cd31223245c89d2244b8498731221d46b91a344cb0890ee1a45c8698330d22ec3b8b92845694a29c314678a717635c569521121a25585f18e2944a8b10cb2144c828ccb2846a86b9522ec5396a19e3546c8d709d24469840875176354a118e1764a8b919a2b4c30bb11a2ac6a8990e22a4568b90d72941bc6296229c618d92bc35c4b8cd11a26449820cc516e33c428971ae488a50b719e518b515a09934cbb14e2bcb3)
closed_12_102)
set_option maxHeartbeats 8000000 in
private theorem closed_12 : ClosedState 12 238 (0x1000, 0x200000000000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
closed_12_2
(br 113
(k 8 26 0x5f96a304658b31b613a22c6d9722f437c608d31ba2e4b10df16a21431c8f1ba5685e8b926c6a86d8c119e34c6e8b11aa548a708b1621dc5789b1b65285c8b515a2cc6a8274df2ac678dd2441566f8bb1b63043d89914a3745e86a8bd2a42ecb114e33c5f85f95a5086986e96228c348ad17a4f86e8d30ce27c5e8a51aa2b4508db24c17e6f8c11a63742846e92228c1726f8d32ac34c458a5152304b114e36c870b717627c6d8d51be2944e8ab17e1a6304b106a9be5c8a70c12d49702294210e5788512639c31c6f8931aa29cad0bf2dc34c9f0ad1ba5d8738970fe24c578bf13e37c5b8d532c558558bb16e25c738a71ba5891a14a0bf1f427ca906a2ac2c45f94a2cc5a8dd34c6a8b71722f45d98a11e1f4558c310e26c508910a11ce2d45487d23434c9d13e374568a71263545c8bd17e648639a216630c648699521923c8851222745d8771ce2b4518698a32d45b8a717a1a6628cf1a236c95)
(br 115
(k 8 26 0x32c4c8d71a62cc1322f4409a6568358b111e22c4b8c51a65585b8d50be13c3989125434c9d19e09b34c628cd2d46d8668ab18636c6995e0479a6568c11aa3446b95229c34c688db16e5285a8d70da34434cab16e30c5c86995a2cc538d51b65182b4609a62dc6d8d1172354578990d326c34c608d11b6518b30d32ac678a718a32c7b04589b196698951aa36c588d118a136668668d32bc538b327c34c558c314e2c43344c9463446591a1a229c579ba1a6294548a313630c4a8db1ae17c3686992e1cc304ab19e29c598dd2ec36c548ad0d319a448b9136324578b70d32ac538b31a23546e9262fc244344698cb11a374a316a24c5f8cd17630c548b30c30fa3045a8dd17e5682b4c31563446596233cc7)
(br 74
(k 8 25 0x6e8991562f4588748a30bd2b4648a134c17a2bc490be244558c914233c5c8c30c91ae33ca91b65a8578a11562e4648cf1b65f8214308510f61b43f82d16a2a4528dd34cc514e3841ae428af3441d24d87b18a2a4388911423441ec4d8d131c538bf1c236c23cc33342bc5a87f13e2244d85789b2945c8c71462f436cab1ae29c749be0cd23c618a31522c435c9d0ab31c598668df1425e8ad0df2fc678e119229cb70ab16e0a21ecc51be1925486294a1a6598cf18e0b7344698a535c538284df16e23c689621a65a835c5f90a568dd2ec34c678e111626c528b90a31d2598a70e12ac688508ab192374669761422acdf0b91423246e88b1f41662ecad1d237c639526c814a33cc318a2e4a119219e27c4d8c91e41ec8d0cd2fc2cc6c8c915e4e82e4df2ac37c6c9622b45b8a71a2374d5)
(br 78
closed_12_4
(br 72
(k 8 24 0x618b30ee14230c3a8d71d26f8e10e628c458508658db1363a4619be22c398bb1e41663844d8db214658871423443a4a50588bb2145096e37cc10d11d232cd514e0e91b62245b8d5172344c12bc37c748cd15229c628e10e62ec6d96a1d235c448b114a30c438b71a23347098e1d232c638bb1ae1323a4519a230c36c6b96a2cc25cb90cb37c539561b62cc3c8518671666f8730a31b62ccc10c12d46386884318236cab15218e384af2f4116508851663545a87915e15e2846f88b10e27c4098229c5585597a344c905598222c3b8d514e2dc528a112e0bd14e5b9923346f9b2051982344398c315a6389f1523a464828cc1364364a116229c6b8e118a6e8cf)
(br 80
(k 8 24 0x6587b1323a46a8748d506994a25cbf3342fc5d8438bb126698db12e5a8748d319a30c5d8db2bc3346d88b15e25cb91c20db32c708cd15e2fc32c89176628cf0bb0ea25c438619aa24c328579722fc6785d98a384c914e1d23545c8cf11229c6f9b20749866a8db10a33c6c89717e1862fcb51a610a5d86a88f19a25c3687d19e6486a889314a90d90b91aa6f9560c9186314df1b2384538cf1965b812e6d8bb34c4d84b99a1e45786d8cd2a433cb908514a1d4e90d510a3347488b1526487488711e2acd90db2d42344d88932c538df3040a92fc448bb162698791aa21c24c5f87d1b21dc438d522c34c6f98636c364e91c210e3546d8e12d46587488b1b632cc12b4176748cb16e19a3a4c115219a6286c8bb0fe568a7192354d10cd11a2244b8c915e2d45c8e11d26b85a86d9a61ae548cf0cd1be6186996229c5b869956344264548e9304bd0e91b234c568b716235cdd)
(br 70
(k 8 25 0x19e5a8b315a38418e749721a6384384cf1ec26c2b8b33043846e8c11722cc990e11b2264748c12a42cc25c498b30ae1dcad0ad1f4638dd2ec166428b90d236424ca31c22ec6399a344538528b90ee3344c8e11a26b8568d10bf3646e87713621c5386e9765885d8cf1821f4304e11ae2e4688930c12d4ab0cd30c2a46c8ad16230c2cc668d72045c8a718e3a4df0b31262ec2ecbf19a17e2cc4d8fa29c6e8b906f8ce618669d21d2588d13241d4598dd1823443443b9323a4558cf0df35cb70e91be1f45d8c10ee1d2164708b318e4d8a70e12e4384ab0e91726b83049b1ae5b8d92bc374698930ee1ec688609021a221cab0d3156578709ae182334258ad294588669720d3214cf1922dcc50490ea27c4d86f0d91c2448ad0e11b2608990d713226c498fa1b2304ab0c715e2643587f1c2748c50338c1124b11863445b9960f23a4638cd186182648308891b2294548f621c538cb1562dc6e8ad18a344d5)
closed_12_14))))))))
(br 116
(br 115
closed_12_18
(br 113
(k 8 25 0xb73949107918a2ccb50e512e588db0619ca304628bd1063844b8cf2543545e86d18a23c638b519e25c5c95217231c678c917e2ac498c52b41ca2f46a88b15632c7095e15e3845e95a25c6790a18a12223c628e11922b4c715626c4b8cf17a3547f14e0a916a728c516e29ca50bd1563845f87294a2d45385e9622cca30bd19e2143f86795e2fc6a8a515a29c708b128431c628ad12e294518af0fe384538b119e4f8728bf19e36c6385c952172568e11aa2bc5593a08b2bc5c89f13a1ec588638cf244648a50cf15e27ca10cf26c394478b12d431c578cf2dc14a2bce532c53829caf14a2e4a906a9ca558e1234394638cb18a274568bd0fe1ca528bf15633c709320e519e31c3289f142618cb12e23c2b45b99214227c4789b23415e7295619223c4689718a3546d96a0ab394508a916a304b90e52942ac5a9460c518e7286b18233cbf0772c4538fa15a6b8d1)
(br 87
closed_12_23
(br 114
(k 8 27 0xa10b311a3746692614a20c3a89913a32419e5991a19e568a90de24c5890a1aa33c468831f46285d8689662b45a8dd18a4f8689b20b13243e88318a6385987312e3646a8c118e1bc5c8bb0d526c31c7d18a518a709b18e1f4538a918a2ecab05a8c91762844d899152228790b319a498c70c50d22243e89710e3646495629ccb04d8793346c8d116a0cf26ca10cd136374ab17212632c6c8d12cc244638751b23145a8ab20c3645c8c518e5886e8cf172548a72dc2945689b1463146c8d50e62e46e8a113e2c46087714e5e8468679221c45287d17231c6e8c517a19a31c5992617a4f8d50bd25c5d8b114e5f8678950fa2ec5b8ab1522945a85295a0cf2949f17a2fc2fcc514e618eb)
(br 73
(k 8 27 0xce294b31a6314518eb1c225c6d83347f0ae2e44f8971322b46d891152364519ba1c23ac6d8971ba4182e4dd0ae234ab0db1764784787d13e2344c8db12e2842cc6d95a24427cb90b32ac6e9aa1aa34cd10973241764f8a90fe21c5a83c92e36c688c932c11e25cbb18a3745186e9562b46d88d1a2354bd0d31a23245e9ae29c3745c8c91362ec4a8a116a2a41366697a0b91ba668d32342f4599a21d6364d714e5b8628db1761b6698a10fa2644686689628c2ecd11962dc5c8bd14e35cbf08b0d718a2d46984f2344186b8da1f44c89f0cb23c5f8698bf3545d84696e11a23cc914e334c7)
(br 79
(k 8 22 0x1726b8b315a3546d86b8b11ba1944b8bd15a2cc5f8d53ac2e4528dd1c25d836c9d2d40621644d8570be6b8bf1723ac6d86b89b33cc108b1423ac364c115a2d47086e9766185d8bf0c117e618cf1b63846a94617232c5f8d70ad1b23045a91a2ec678388db1963f8a3186384c70bb0bf166468598fe30420c379362d4cd0d90ee2ec5087116a334658418cb11e364a514636c709a629c2141122ccd71c2378710722f45f8588d70e630c678e1112528cb14e688608c311a32c5986c8d12d434c590fe334274dd0cb1a2528658a32e45f8bd14e384c5)
closed_12_32))))))
(br 115
(br 113
(k 8 26 0xdb1ae384628bb0f2182578608b71365a8b10b11961d45b8d71c2568ab09d1c235ca914e18a2744587098e2d4698d72942ac708d728c3044d8bb1b62ac2d4ad14e2c46b9420b932c7093e1a61bc5a8c917e2847089f15a33c6b8db2542d4498c316e1864a8cf08b2b4558af15215a7089f1961863143a8ad2c4538db23c17e6088f0e12544e85f8d329432ca91622d4568cf1b64c8658b91922843a8a913215a5783189716e24c518bb384558cf1ae36c9105b9021e4458cb0e22ec578b91222642e4a914a284538d71623848d06395a28c6d8b916e2c47096607930c5f8cb0b534c6386492227c31cc51322845585a8cf196518304c7196324ad16615e588a71ae36c7d08f16e26c4589d0b71fc3382dcc716a5185b8e1294548cf13e264628ad16235c558b31725e8dd)
(br 87
(k 8 25 0xad13215a598b91521b66f8d5023cb715a2ccc71ca648728df18e3543448b106384b10c91ca234588b90fe384c50df1c236c638d127c18a638d11aa1a2354629022341b63444922c3445c92a1aa4c8bf05312a5986f93e7585f8d50ea2545c86318e2244c8c90eb2c43247093e192548df0d11aa3245f90618e5698209312a27c599d636c5a9ae29c1222fcd51163946d86b9622244d8b91ba1ae6283846a9162645c89f1ba37c5498229cbb0709be3545887588d1c25c8254df274394758b111a4c8c915a1a25a8a718e678394c90c92a47584a96215237cc10e5384384bb14e1be679861a22542545b88d354728689621aa6286a99e17e4c8d70b71ca31c62936136264728e11ae5a8638e11ca6e8db2ac26c688609561562345c8d11ae5489f14e354638bb3340c931c6794a2343189f13635c6a8638d12cc4c8649b605c92a2946b8c25d86b8c919a36c6895229c3346a95630cd3)
(br 78
(k 8 27 0xa51a20728b724468879146658e11b65a86587d1322d4318e12c45c81ca518b31326d8d12f42f45888b0cb2d45c99e18e344a105c8b712231c4199616e518a119e668d70dd0cb3842f8a10fe0be5a87094622c498d719a19e5c95a04b9666f8cd142384728b90509be5e8a51ae618568e11ca35c5e8c3106284244669721722f4db0df2946898a1b62dc598bd0db19a2646b88b2c4628ad14218a33c66986344eb0db1a228c7286899630c394b90eb2b4394a10df31432c6d883166284c72fc1ae5186b8831263aca514213e5c8c316e13235cb10eb1a2384bd1be0be2dc4a88b0ea2e4518a11be35c6297e608a706f97a344658931423743f8ad17e2dc24c5f982334528a73541a23846299627c2ccb912a304344728db0e61fc5c8631662546f97e0cb2cc5f8a50ea1f4458a112a304c30c11be30cb109713e5e86d8dd17a384568c30cb2c4c704c8c332c5e8d51a2668a71ae548d3)
(br 79
(k 8 21 0x930d131c728c5176384c10d31c26f85d89b19a20c678c91a2588528e10d626c31cbb0bb234648638cf192589961be6e80b8bb1361ca144528810fe3786087908e1ac728cf224588c91a23745e97217619e31cd11be3946e8659725182f4628ea17cb305c9762c4668cb0c1294498c91666a8658a914237c20c32c891922a46796223c37c6797234437cc10c917a20c6a88128c5a8b33ac538688b513235420c518bb1aa324c10c71a233ccb0a316a33c5e8d12e4354a114e1a21d4548bb14e7597e1be3546e8e51462ec5085d9721d65f8a736c3446086997a24c3aca10609d6588e10cb31428ca514e374d7)
(br 80
(k 8 27 0x2dc5586f98e24428ccf11e1be618698bb26c728518df11e394638c333418e6f8b719e5884188b0d626c728cf2943944289112e1ec458a319a18e34c678cd30cad1c20a534c3086b0fe2c4728811be3847596a16e3944a86f1322946f9820759026183ac6695a558c11761865298a1460e51b45e8911625b9a20610ee69818e568b734c75122384728c11861ca588c532428c5b8b10b12ac4b8df1c26e8a706697a324588bb1823142f4c314e33cb906187512e314bd1a22546486f976394708a72a43344d8df14e33cd50264e50f25d87f10a22c4b8159460eb2f4ad0ab0fe23c3198a1561b4d30758e51225e8c51862ecb91ba2a4648a71aa6d8518b718231c528c51b63245386d8c919e568c31aa5f82ec3d9320bb184259062d46288d1121a4588d113616e244ab1c22b45f8a314e30cd7)
(br 81
(k 8 21 0x709923ac4c8528b71ca34c659a22ac196448911c22643447594a1fcc10bf1d61d6698df18616e324d12f41ba30cc71be394708911263acad0408c11c23ac3b89b1a2728bd0d12943f9720630ee3acd111224c6399a0b9182294258eb3446483b1262fc2796a29c0c13846589911231ce517a29c6e8eb2ec17a2d4eb1a6394638ab15a1a62d44d8d1324668a71761123245a8bf264cf1ae0eb1a21fcbd0b7264428751222ac5d8cb08114a0564c8cb2e46f85588f1be568a71ae6d86d87518e1f4448e508117a678df17e2ec6e8e10db1d6298678d20d3124b51ae12236c7095a17a374b914e598d5)
(br 82
(k 7 21 0x19e18e5f8df08b2ec7083c8c7192608609721be3ac5d8c73141a66389b18a33c398790c12ec5c8bf2f43145d8638bb2f45f8cb30c11e13c5d9161764886f90a6d85d8c119236c618c71a61862ecbd1c25484c8c31063244688b1a21963446d9522e43445c936384759ca0c719e568df136214658b90c73141d6568df1fc5b8759aa17630ca90cb1be2dc628eb30433ce10e5344b10df37434c34cb70f2394b505d8bf1a2608b116a6b8a7)
closed_12_40)))))))
(br 114
(br 117
(k 0 0 0x0)
(br 104
(k 8 27 0x1922646b9422344386492a5d89114a0cf37c9b13a0ee1ec468a519e3746391e0a115e2d4678b937c5693e0cf37c6b95206a88f1a41f97635c354b913a31c4d8ad1ba4986a8679ae234708354af1c25888f1362e4648dd22c16a3846e95a5982cc5d9922c46785d8ad2846a9461aa24c598b916a37c6e98229c16a4d8bb1c262835ccf14a6c84d88f0e61ac638dd1523542bc4d9261ec458418552cc518b914e5b81a42d8af1762f88b16e1e4248571721cc408c71c228c2349d14a0ee648a730c0a51144986f1862486784f13a28c4d8570c65086196e31c5399616e31c438991ae224628a11622e44f8dd14e384cd)
(br 103
(k 8 25 0xaf2c46c8dd1960f22ec598db2d415e5986f17632c4b8730fa2b46f8d52642ec6d8df2240af36cb11b22b45a8d509b32ca10dd0dd2dc6f88d1662244c93a1ae2d49f04d8b51b65889719613636c3888d284a50b51ae36c5b89b13235455982196234598a132417c468a510e26c508d515a1965a8c11ae54822c5b8dd3645d8cb0e63243046595215228c4588d16a5085a94a5f85589b0be36c458c112e27c32ca317e62862871142182548891923544c99a156234478d51663746498e196304418459020a9164a513628c2acdf18e2ecc3)
(br 71
(k 8 19 0x384d51522342945a89b1be608384bb32436cc505e9b6324dd0df136244628dd0e1234314c92ac37418a5d99220c5a8a51c25786289b3341566f8b51c222c388cd18a37419a708b51be314c11525f8648a90e2264588499062346d8c116a25c374bf0dd15636caf38c384314af0f224c4b8628db2f4164348931aa668384ab0e624c609720932ac4b8b11c65f85c93a1c6234588b51822fca90c11c6314578bd19a6e96e1722fc648e131c2b4498a30be3545a88713636c528e1364538648e31b63345f8a50549b6314ab1b22dccb)
(br 70
closed_12_41
(br 69
(k 7 18 0x6c8e310631c5586b98629430c418991c66286396229cad0b919229c558e10ad06e6b8559865187188118e284708d70c5324598a72fc2b42b4db18a18e314bd12638c25cc309332430c5497e658568d91622fc548a7093162254e10e31b65c8549566a85c8b1152364538b30ad314658c30cb1c22c46297e1c236c638af2f4b705c8bf14e5182cc5e9722c4b71926e8cd)
(br 68
(k 8 24 0x35c638bf0bf15a498418b317621c284930bf1864f8db3842ec2ec8514a27c5689516636c5c9be1ae36c35c518a517e618fa17e2b45c8870599262e4df0c130c6d8618e61823e97a19236c6f0c11b631c6a8c909313e709320db304418d518635ca914e0d72a4438bf19217a618c71aa29ccb0c30ad17e608a10de37c5d89914a2a4648b914e36cb505c8b335c4389f18e1c25e8c916a30c2b46199629caf0bd16636c2cc608831b62ece118e1c22bc6f8d526436cb514e15e2f4a92c417e618af18e2846a8618af2a43787d1722646b8a733417a21c5c97630c588a3182186658658c7162558cd31435430c9f0831c236c8512a2b41d4a30a932c32c990cb31432c568e11b61bc5495629cd90539b637c588b919218236c3e8a728cdd)
(br 81
(k 7 20 0x708bb1ba0dd214a51b23043846e8b927c284ad0d737c0b1284419be6484c89719237cbd0a517a27c6e97e1ba17a4d8df17e3e87184d8a1374284e10df1ba5896e1c21c2568bd0e12745287097e0ea2fcc930c13636cbd10638c708708c32fc30c7093e2b438c5099219238456962628a706d9422946b8bf15a30c598a732c2fc4e8dd1b21c65b87d18e304648cb0568921d4c318a558d5)
(br 82
(k 7 20 0xe30ad1b66f86b8bb384384950e11925986690e1623846d8df1762cc4a9360ad32c4389b13e2f4638b30df304648bf1f41ae2fc708d51c6508db2d45384f8e11962cc6d95210e0de2f49b16a2cc2cc5f9525c85f8830cb25c4a87d19236c3d82f0e3334578ad18e29cc305e8e33046a8b31962b4539b20bd36c378b918612e6593a1be26cdd)
closed_12_52)))))))))
(br 113
(br 87
(k 8 24 0x30c5e88137c0ea1fc3090637c6d8c719e6082d88b0df19e6091a1862b4679c20bd37c488e104f97a568c711e2dc6b9d61be31c6b8e10c718237ceb0d11b63846e93a5c8344df16e23c33c758df3046d9621aa37c6b8b11ba18e5c83b8b919e608db2841ac2c8cf0ea37c638d50d52b4308dd1c20dd37c468911c233cb106798237c6a8ad162384a10951064d8b91b65a83449510e33c6e8e113e2d42dc5c8cf16a588a10df1aa31ca509f1ae2c4a934c16e6a8419861bc698b31c23ac6b87089f2e42dcad1b61ae508dd2ec53836cc10e123c698df1621b65a8c30db1c25c8608db1725086b8db2ec6e8a72fc37c6a86a93e26c4588f0b92a4488c11d61d65686a91a1b66386386b0ea2c43e8bf1ba22c548c31be528bb14e1aa26c4688f2dccb0eb1a62f44685e8ea1ae548dd1722c42e4708dd1a65086a90e1a62f46e9761aa61869996196374bf1b6558d9)
(br 88
(k 8 23 0xd90ad1be508851ae1be5186b8508d915617cbf19e4c837cd91c233cb30bb1ae2b4648bf2e428c679a210e1dc4189f1163447085f89f176478a319e5e86f8d110e33c5988b146384dd0569d62e4c50c91a62644188f12e2ec708a318a33c6e96e0a109d2f45d8dd37c758c91a233c4598606d19e3ac4193a1e44286c8bd264344649463145d8678bf34cb50d31760a137c3e8991a63a8cf0d31b25b8c532c27c6e89111628c4b88310e3ac648c517e35c364d10c91a22fc9d0df1961dc418d72846185b8df2d4a50d919220c3648f0cf32c388dd0dd27c628678dd2f46b95229c19e21c6489d14a22c6190a32c6c84b9462cc568bb1be29c5e9820bf304db)
(br 109
(k 6 15 0xa31c21b25f8a119e32c6b8708b718e324ad08512a3546b9721b2558a709f1c225c4a8a71ae548b30d717e5d8dd)
(br 110
(k 7 21 0x314698b712a2f434c6a89d1921be5b89528c4f85e8a316e528e10b71be25c6c89b1322945e8d1122132558d52d412a698d913e37c5a8ab122548a70648cb3646f8b51c2354ad027c8534c6f8cf2cc37c699721021a66c8b514e5f82d44a9be6182f45f8a714a6c8d112e2745c8a91aa30c8b)
closed_12_62))))
(br 20
(br 117
closed_12_69
closed_12_79)
(br 117
(br 107
(k 8 28 0xc10a511a304b71b62bc3046d9121f4488c91be3541365284d9121f43645b91a3542bc913140833146a89916636caf1b24a8648d50e61843b88b146364388cd16e32c6d9261b633c608cb18a3246f90e0db2dc6f8d516616e2cc9519e3049d0971362cc6d96a0db3045a8d91924f85d8608d92dc4e88b1b6334518d512e27c5a8cb284334648c50c52bc6786287b19e4e86791a1323549b1be2d4ab0cf14a36c6686093a09d1ec678891924a8bb13219e3648d06311a4f97229c32c4f84f9722ec4c8b312a314364af0cf1724e84089f16a508a72c4314648b111a1021c87d0e214a334519162d44f95a04e96e6c86c94237c5d89f0ab1b65797e1aa2c45c8b312a2d4568a519236c6f98e0ad2bc6589316e29cd3)
(br 105
(k 8 23 0x658bf1c234417e5089317252833c6d8d128c6089318e1b64c97a18e32c9b13e17a5786d8bf10e25c3d8af13e31c7d06e8e11a25e8c716e18e5f92a17a33c578c716e2e48d0c735426c4a8d52ac5386187b16e2ac498c11123840f2344bd11e2fc618e127cad07510e2dc708cb12e27c6a99212e31c4a8a519e3046a86495a15a618a72c42f4648d11563545487913222436c9b13e13e36cb10dd1a2528a72cc3044d82f4d525c2843b90e17a2843d86312a2cc3b8d118621c6a9462ac4986a85f11a64820cbd18624c5795a29cc5)
(br 103
(k 7 23 0xa513e19c1622848710226c688a90ee2e45293a1be4a86f91a3342fc588cb1a2294a305d8b92543d8971a226cab0a50bf1066885f8a909e1ec419962545c8971b65a8224479b21b22745c94228c4689b1962ecb714e17232c32c688b527c32c688a526c1a24c97e29cbd0cb1822dc4a8db1be34437c4a90e1c22c44a94a2f4538d92bc1066f8e119a304478b116a0a520c4787b1362dca314e6282545d96e37cc7)
closed_12_90)))
(br 112
closed_12_97
(br 111
(br 95
(k 8 24 0x6895e2c41b6498630d62c46185e8ea2dc9d0c31aa2f466891192344970d916a3145e8e61b62bc2bcb116a1aa6191e1b636448834889274568b70f20c62c46c8b73441a24a8fa3344c8a91ae1526195617a25c6a8ab0b61ec2f4950c912e3549928c1926d8a3294538274d912228c448651522341624897a1b65786d94a2d46685b8d52ac6b85e932598344648d7274c70bd02f962364ab19a3243644b8b51aa518c7132294539720d52546d86b0f63444784c966698588649122642589118a294548b311a28c2bcb918e2d4568a72ec1625c87b1222a46481249d25c4487514a0892f46392615e2e43e8cd186558689b629ccb)
closed_12_103)
(k 0 0 0x0))))))))))
end Case12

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro p hlo hhi r hrp h3 h16 hx
  have hp : p = 11 ∨ p = 12 ∨ p = 13 := by omega
  rcases hp with rfl | rfl | rfl
  · exact solve_one 10 (by decide) (by simpa [Nat.shiftLeft_eq] using Case10.closed_10) r hrp h3 h16 hx
  · exact solve_one 11 (by decide) (by simpa [Nat.shiftLeft_eq] using Case11.closed_11) r hrp h3 h16 hx
  · exact solve_one 12 (by decide) (by simpa [Nat.shiftLeft_eq] using Case12.closed_12) r hrp h3 h16 hx

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1.result
