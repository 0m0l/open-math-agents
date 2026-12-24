import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Proof of Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H1.R1.H2
-- Credit: @GusEllerm

/-
Branching certificate for Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H1.R1.H2 (single unequal reflection pair at p ∈ [4, 6]).
Lane-parallel bitmask unit-propagation engine with mirror folding adapted from merged
Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2

def F0 (P0 : Nat) : Nat :=
  match P0 with
  | 3 => 0x3bfffffffffffffffffffffffffffffffffffffffffffffffffffffffff7
  | 4 => 0x3dffffffffffffffffffffffffffffffffffffffffffffffffffffffffef
  | 5 => 0x3effffffffffffffffffffffffffffffffffffffffffffffffffffffffdf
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
  · have hall : ∀ y : Fin 238, (0x3bfffffffffffffffffffffffffffffffffffffffffffffffffffffffff7 : Nat).testBit y.val = true → y.val ≠ 3 ∧ y.val ≠ 234 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · have hall : ∀ y : Fin 238, (0x3dffffffffffffffffffffffffffffffffffffffffffffffffffffffffef : Nat).testBit y.val = true → y.val ≠ 4 ∧ y.val ≠ 233 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · have hall : ∀ y : Fin 238, (0x3effffffffffffffffffffffffffffffffffffffffffffffffffffffffdf : Nat).testBit y.val = true → y.val ≠ 5 ∧ y.val ≠ 232 := by decide +kernel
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




namespace Case3
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 3 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 3 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 3 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 3 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 3 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_3_0 : ClosedState 3 238 (0x800000020000000000000000000008, 0x40000000000000000000000000000020000a00200000000000000000000) :=
(br 83
(k 6 19 0x43c7ea462ac6184996e3a4818d31ce28434c879031824f846c2b2f434cdb0d321e628cf0d518243c6798e1b2708dd)
(k 8 21 0xcb1172b44488d0619ae4bc6d9171aa48c749be19e44c6a8a527619e55883a466c824445a5e32ce70d3116274838c308b48cc70798b711e348c30912346a8a13341ce34c87b1636c37cc31071866488d1ae31c9d95215234c509ba0d91a636c8710623e2850f0b71e63fc43a261b62f46595a37cc106f8e90ec4984290326e52c9d8c31be34c670df41c37d330d32766d8e717a26641cc10e91be6b9361a643c32473ab61b66f8358cb11e1846d92e1be52c398cb0c2458a11071be4d8bd0e91ba2e4668db3046c95e09b88991f21c67a5e5cc4d9b236c5b8c33ec384618cd0a91823848d05498619ea992f20c8982dc9d13621ca792f25c196a98b713a30c4a881972559ca12f1fe6982bce91aa878658cd2265bc10ebba3e26c5dc4d91f2bd1b19e0ab2468d92f19e2bc6b8c33946c87b88f98240cb70e51d236c578d737c9f))
set_option maxHeartbeats 8000000 in
private theorem closed_3_1 : ClosedState 3 238 (0x800000020000000000000000000008, 0x40000000000000000000000000000020000a00000000000000000000000) :=
(br 81
(k 6 16 0x26c4f88d25e5cc26d3305e9b654c8b8e93346b86b8db1325c8468d717a224a192339c45c5e8db13e39caf10323e3348d94e266304978e93743046b8dd1ce5b8628b916e708d5)
closed_3_0)
set_option maxHeartbeats 8000000 in
private theorem closed_3_2 : ClosedState 3 238 (0x800000020000000000000000000008, 0x40000000000000000000000000000020000800000000000000000000000) :=
(br 93
(k 6 13 0xf328e28435c4b93b4bc35c878750d724c708748e54dc690578cb3144a8cf142468a70cf1424d849869a9e3645791327c738dd)
closed_3_1)
set_option maxHeartbeats 8000000 in
private theorem closed_3_3 : ClosedState 3 238 (0x800000020000000000000000000008, 0x40000000000000000000000000000020000000000000000000000000000) :=
(br 95
(k 6 18 0xa91b63cc3656b1331b24089faa61ce4c8a113b2dc2046d8a12bc2048b8a12661b64494f25c2bc819ca1a67f84093b176648e103895250c6e8d31c254c748af28c37c7087309d40c7b9561ee2ec6c88d1a63fc9f)
closed_3_2)
set_option maxHeartbeats 8000000 in
private theorem closed_3_4 : ClosedState 3 238 (0x800000020000000000000000000008, 0x40000000000000000000000000000000000000000000000000000000000) :=
(br 113
(k 5 10 0xa30d352c34c9f0e71fe27cbb1b611a3fc4285da2e4b93b156236538bf)
closed_3_3)
set_option maxHeartbeats 8000000 in
private theorem closed_3_5 : ClosedState 3 238 (0x800000008000000000000000000008, 0x40000000000000000000000000000000000020080000000000000000000) :=
(br 81
(k 7 18 0x19631c608449a63ec3846d91b33424c46a2e19a384d111739442c3c8d313620c5aa3e0d12ac468fb2a643c9398610f46c488d71a649c618db10f2e4e70e716a58c6f97e1a62f4618f317e6e8d90708d131c3451b0863742246c9565b85e9471fe2fc6d94b1a2718d5)
(k 8 25 0xc516e21c688e132c1e49190b2ac1ca85926072a163ec2b22c32c5e855a163ec9b2761363ec4c88b4cc32c3349b0c72443348127622c559d20d119631c4390611a21c639d2136879821e60c126d0f2163dc39c729161ee4999219224c2267295619a748a98a110e2e4628ab19641d1b10f39c3ccdd1a24b883917107196a18fb0cb3a441c799430f25593b2fc25c5593b17a10b2dc8da1e3cc498bf1ce6d87d93b0e926c3547398218226cd11b6538648cd11a29e52c970862742665b8912943044e94b2ac7f8a12ec48c288cb2763cc5d8db37c6c837cb912247c6887398236c5d8dd38c37c37c7289e1aa638858672447486f97a21e648e71ba1aa374a730c32c11e748c5126448a50e925c3a48195623e6f8e31ba39cd3))
set_option maxHeartbeats 8000000 in
private theorem closed_3_6 : ClosedState 3 238 (0x800000008000000000000000000008, 0x40000000000000000000000000000000000020000000000000000000000) :=
(br 79
(k 6 14 0x1ce3243a4658d125c1022445e94632cb908f92734c7b9563fc71866a0e172314658d106524e4d885a3e8d8688ab12a26c6e8e32ec818df)
closed_3_5)
set_option maxHeartbeats 8000000 in
private theorem closed_3_7 : ClosedState 3 238 (0x800000002000000000000000000008, 0x400000000000000000000000000000800008a8000000000000000000000) :=
(br 106
(k 5 11 0xdf1ca91831ccb52c4c86d895294898899864ec8b8f3)
(k 8 23 0xa98b128e26c37cd711b3523947494b0e528e1ee2b8d70663a49b09b1d23b88b8951ae589960bd3143dc6baa60ae35c628872c4224288571dc4d8648458554ac7e8e51f43145a8f724cd311b1be1b25ec46d451221fccb27c45c8985a8c134ca70cb12237cdb1420db1928d8cb11b26c3046d93e678678db2062a627c3e94b1ae3fcd31bea185c97723e2d46d8cf0b920649c891932fa36c458ee2963847f92319635c7b9625184a8d91131dc5082555f1fe35ca5a560dd2964290327cbb07487491b15c5d8ee0bc34c708912242d46994710652ca987d14e3ecb10d31ae4d98e26e46c21cc712235c384bb1ba44c8b85d94e2844f87d9466882244788715c1761f83cc6f18e23c4385619637d9b0cb1cc512be1ca22c398c720c55c4e8750c720c7f14e33c34c7b8df27c17a3e84116a344a330c34c658698cb10a25c37c8719e488830df1ba2f49f0ff18a5d9131a236ce3))
set_option maxHeartbeats 8000000 in
private theorem closed_3_8 : ClosedState 3 238 (0x800000002000000000000000000008, 0x400000000000000000000000000000000008a8000000000000000000000) :=
(br 115
(k 5 12 0x13e3c8cb2563547f8658ff50c27c5e8c134c6d8608cf1ba5d8458d331c32cc3)
closed_3_7)
set_option maxHeartbeats 8000000 in
private theorem closed_3_9 : ClosedState 3 238 (0x800000002000000000000000000008, 0x400000000000000000000000000000000000a8000000000000000000000) :=
(br 95
(k 6 20 0x37c6590b0e530c3990318e38437c8190e2264d8a51422ce1fc9b9721aa1fc5d99e36c7386f9c63fc40c3693e1723dcab89518a41ca3)
closed_3_8)
set_option maxHeartbeats 8000000 in
private theorem closed_3_10 : ClosedState 3 238 (0x800000000000000000000000000008, 0x40000000000000000000000000000000002aaaa80000000000000000000) :=
(br 109
(k 5 9 0x589824b86f99641c4ec6999e1a637c658b926c718d7)
(k 8 19 0x47ccf18e20633c708e71ae4183a485142364648d11ce458284458e91f6678cd18e39c689260c710643d1b1a23ec6b8b51b22c4738c926c3cc8d8b38d71e62662f4bd87126e678a123c428e50e90bd33c508e726c31c588ad1423f823e2e8e93041c53710226c1e66095222e3cc638872c45092e0a513233d272263145891609719e7492f0971fe33d1724cd30d327622c2b45e88f2662d4a79231a66386992611318e33d1b1aa4b8608d526ce30508b11c623c4d9a631c5c8e91b26f88d8708e74fc15a8d9270c72e42e4fb0a535c8b0c71ca1ca97926284448246438bd1ae639032c41624592f11725e4993b34c0b91269f98e12f16248cc71b238c8b0e1304284d31fc0cf1ae0695a1ee5e8e11ce34c8b83c8f72468d8e32764b88b8589162d45089337c1d2938bd1a246c1e64acd918e918cf2764d83a47da6e39c6b9430cf1ce51d270c71be9193b0438e72d4859231ae4ecb123ccb))
set_option maxHeartbeats 8000000 in
private theorem closed_3_11 : ClosedState 3 238 (0x800000000000000000000000000008, 0x40000000000000000000000000000000000aaaa80000000000000000000) :=
(br 97
(k 7 21 0x4a93316a39435c339362f4738308891a608e668698bd49c978b921647849c739163984291f0df23c22cd708f34c770b121622c37c9b2663f829437d4b2a617c4da3e39c3b90b1ee4182466f92f2f4738e321c16a2c4919361be34c7718e0df1a6978dd1ae458448e31724090b0df394930749161a63dc9b33c4ac4ac832b652c4d9230fe3a443a9e28434c6f9b61ee7086f8f70679ee37c911b638ccb)
closed_3_10)
set_option maxHeartbeats 8000000 in
private theorem closed_3_12 : ClosedState 3 238 (0x800000000000000000000000000008, 0x400000000000000000000000000000000002aaa80000000000000000000) :=
(br 95
(k 8 23 0x5c99616cb592f037c8193a49c6987332c33cc321c1b2658ad15241848c83831c0d4bc4a9963f8748748c720c3f86e8e921cb1041d031a6978cf1fe30c41c6f8992e4549162664ac41d230d33a4679361963cc618831262064cc7f11668821c749be34cdb0cf384508748930db2b41a6798874ac22c5889b48c9d8508db33c3ccff0e53846892e26e3fc37c972b63547090b31417c6684e9162a43549b0df2664386792e1524193b32437c529170df22c33e1e4df21c2d4830529be34c7f15f12354cc70cb25c6d9c60cb31ce7)
closed_3_11)
set_option maxHeartbeats 8000000 in
private theorem closed_3_13 : ClosedState 3 238 (0x800000000000000000000000000008, 0x400000000000000000000000000000000000aaa80000000000000000000) :=
(br 93
(k 8 21 0x16a43c7d87d94317e1c230c8f12a2844d99e0d31c2978a19d29f83dc668c955c5089d8e91dcc105a93634c709960bf1e6678830fa30c508609031c22852f0e951ca50478931a618c6390b4bc658cf35c46c6c9131371923044d9d21c220c3ecbf1ae5687d2564ec8592e12e26643d371ae62830461a5634c304a911b19e4c93b39c3cc6388b0c51a24189b0658922147492e33d4b1ba22e4bc5f85fa6e4ec3354b18635c739b60931b64ec748c74dcdf0db09512e26c4e91b1b63188f132324568ff18a284e3)
closed_3_12)
set_option maxHeartbeats 8000000 in
private theorem closed_3_14 : ClosedState 3 238 (0x800000000000000000000000000008, 0x400000000000000000000000000000000000aaa00000000000000000000) :=
(br 79
(k 7 17 0x26c8ba362241368d8ff12e9988b08f98215d2b0c11061724d8f312722c7099e1a61a6748698f31c47d86c9625f8d10bf22e1f4a386091e3447f9761a654c5e8a91760b534ccf172394c306c98215a698bf12219e5d8c332c4cc32d1b15a19e25c689766d8699c607919a324798c32a65c8d30e3172998918e34bc938bb37c3dc6f85ca4e4acd7)
closed_3_13)
set_option maxHeartbeats 8000000 in
private theorem closed_3_15 : ClosedState 3 238 (0x800000000000000000000000000008, 0x400000000000000000000000000000000000aa800000000000000000000) :=
(br 81
(k 8 21 0x5a87992b1b645d5309797a43c23e69a2e4b8438d713647c8798e3ec3a47d90f1b65c813e699962f434cb5117384c10fb42c0de27c6899625c6fa060b935c709ee35443c6b9272ec244749331a23ec31c3e96723e49d2314729e2d45886999aa990730c18e698db19618e21c66a361a624c5e8d71b6979230b930c838609767385695f23635c32c978d721c7389b0f330c6a88d8db1ce8f99e1a64bc2f4a194f3045882f4d349c7490319e41c7d9ba05698e50c678a91a6738dd0dd1365a8448b51fe5887397636ce307292733c7f8938cf1964f8c31f61a66686f97219e34c918e14bc43cf322e15a718e7216354bf)
closed_3_14)
set_option maxHeartbeats 8000000 in
private theorem closed_3_16 : ClosedState 3 238 (0x220000000000000000000000000008, 0x40000000000000000000000000000800000000800000000000000000000) :=
(br 85
(k 5 14 0x9f0fa37c9393f0b51be3444f95a30c2746b97e2cc9186f95724e3151f0bd2bc27c6b93613f314bb)
(k 8 23 0x2c4df27c1be33c44c6b8ee27c8513f13e8196e11637c6b8d31822d46286092b33c2146c96e51862845d2f0ad254b724e37c22cc719b1f646ccf1a64986489f18e37c678d726c46c569131ae1ae5886489f18e2b4358cf2dc8f0a330a3045492f18e25e5b87732c146678df25e35c63a860c72265e93b1624cc6093718a23c4ac6994335c1fc4783395a25e5296e1624ec6793316e6f90e16a37c658c70d744c958e106725635ccf22435c588c70950ee384b70b11a63845b8a521c47ccf0b719e448a10e11a64f97e14f2dc8b8bd1be2844990b0bd27cb30cb17242c6392f2361a231cbd1f60ad3046b8d318e528bf0bd0d32547d86094a31c870a52365b86f8c12cc35c9b2065782dcc511a1aea38df0d74dc37d2b12b1be5f85c87d12a40caf2164b8658bd15e15a3844ca7e1ae47d0312f23e518c72ec2fc4284b96221c5d9170bf4dcc3))
set_option maxHeartbeats 8000000 in
private theorem closed_3_17 : ClosedState 3 238 (0x220000000000000000000000000008, 0x40000000000000000000000000000800000000000000000000000000000) :=
(br 83
(k 5 10 0x5ba4e35ca30d721c21c9f0b519e37c7d97e32c27c5c8d7186958bb)
closed_3_16)
set_option maxHeartbeats 8000000 in
private theorem closed_3_18 : ClosedState 3 238 (0x200800000000000000000000000008, 0x40000000000000000000000000000820000000000000000000000000000) :=
(br 85
(k 5 10 0x531be5d82787b45c2dccf0df18a64c7498e34c43c938c72cc3545a93624e45ca7)
(k 8 23 0x13f1624f8cb11b1464a8798878a540ca396e19622653c9f0d927639c9557c2fc991be0b751c68c6a8ee20517046ca319623cb52f645c0a3254c19532d4628f61f4cf0bd8cf0fe5c91b28644caf9b615e0532f69f8cf2dc16c738b131416cdf2764982f8bf1be19e628991b6418498bf15e46c4f8b50cb14a33cb118a36c9b06a8e716e26cc51e616e324628a536465845ca38be6786c8cf18a4985b94f26e44cdb22c2dc7392b12636c2d45b91a24e4d89b8b70f324c8b0bf2064fd432cc48c19c8b13226c3f8df25c2bc37c8b1b61062e5170c526cc70264b59824bc638d922c2fcdf1621624d863a2e0c91ec5f8951b626c9796e11650c4f90f2cc870cb1824dc878e910f40c918818a33145885b8e72cc304738cb0c12c45c93e14a638659be19e2bcdb29c31c6295b2ae0f63a4950c521ca78b3112264538959262dc739a60ad22e838b714a36c9189b9b22c457c2f88f17e2b4a318e33cbb))
set_option maxHeartbeats 8000000 in
private theorem closed_3_19 : ClosedState 3 238 (0x200080000000000000000000000008, 0x40000000000000000000000000000820a00000000000000000000000000) :=
(br 101
(k 6 15 0x47c38448c77274998b50771ce48c5d9320563844fa8e17230c8d92623637c5e9361b22e47392e18640c2d54316225c739462842642d4a190e28c588e91ce538588951b22ec6f95e1323ecb7)
(k 8 20 0x6894648c3a49f10e2bc5083a5231a21230aca512b314509060bd46c6f82f94614a748518971626d8c70739463a44395e5385e89f09f48c44854a8e4ec1e66f93f0871d29b86d93e43ca722e3b85c8a13ec14a42817c4f9d2264739332f463817ce90993352318a17220caf04097a304528c528c46c748972c49b04a9061dc588fb15e274bb0951f62844d8a72ac3ecb38e927613e39c3d94e0f32947d93b18a3b95b0c11be21c748db26c930919c2264748a10669723149b08d1463a45494e5b840d2702b47c077304872544e8e70608ab29c47c6f1b64d83a97611b0ad371271322a455c9514a5b87d8d11764dc972765f828c7491a2645a8518e910e5292b14210e28c498e91b25384f8bb10e7d89d8fb2fc2945a8e92dc2fc918b139c8f))
set_option maxHeartbeats 8000000 in
private theorem closed_3_20 : ClosedState 3 238 (0x200020000000000000000000000008, 0x40000000000000000000000000000820a80000020000000000000000000) :=
(br 75
(k 5 12 0x1768f85e91a0b317a4f8bb41c568638bb39c2bc5f8ad2dc3a4a718617a518cd)
(k 8 22 0xfe2a42fcfb0bd15e54c5d8d909f2fc87b0a15e22c998ff186284569aa0fb3545f859a3e1031fc7d9fe3cc3fc838b323e3a48b18633827c5f9b213e264458bf2745d8ee49c2cc2cc4fa562ec2c45d95a0fe4fc5d86497e8f90e029aa64ec618a9166588618831123849d2262f42bcbb37c15322c619330fa5884e88713e44cb309d13241c999767384bc8b1aa2bc818770ad17e4f93306f9624fc83a3e27e41c5497639c7b05a8c32c46f87392720e37cb313f2ec37ca924c1466c84f96224e37c618872cc7386fa662ec8f0a90ee2d4458d917a2bd2306f9160fb0acaf1262ecc702ec811d254c89a7e0d527489a960cd1aa9f91a2d4226598bb18e2d4951524ec39cb925e17653c4a8ad1b25786c97e264b718702cc6743c5d88717e9f89f9321fe2ccbd15216e364b50ff186608999261ba6f8599331ce2a639c3a91640c619622563a4af0e931ca7))
set_option maxHeartbeats 8000000 in
private theorem closed_3_21 : ClosedState 3 238 (0x200020000000000000000000000008, 0x40000000000000000000000000000820a80000000000000000000000000) :=
(br 77
(k 6 14 0x2263545d8e7074a5644c9f0938973a51f0e731c31c738f61d24fc5e8dd21c2749312718e39cb90c720621c4c96e17a6084f8c71be354a9)
closed_3_20)
set_option maxHeartbeats 8000000 in
private theorem closed_3_22 : ClosedState 3 238 (0x200000000000000000000000000008, 0x40000000000000000000000000000820aa8888800000000000000000000) :=
(br 97
(k 7 17 0x2ec4e8b335436ccd10a1ba15a8387f90b1b656cb31c24f87f04989d16236c878b323ca50d91660979bf116528b31e64789f1aa7f8ee45c2eca78991172746d850a566f88b90e22e1fe958e10e92948386899a4b85983388b36c669ce1ce37ca9)
(k 8 19 0x3442f485a2623e3452322c2e4498ad1524f8648df21656c46d4f08f9a21ce4594325637ca30bd19a3fc9b36c27c478df1fe41c7d83a46a8fe44c49c7088340c3546e98a0fe344629728f824cd50c910e5e8df4cc354a187997a3ec628dd2742367f86897a3144b862a0e37c9b11f19a26c6f9b611f42c669431be36ce71425588f8db095256294870748c1146668344c12f49f0cd16a24c89a0e14f1fe2ac958db43c2c4d50db20e6491e20e44c3551f21622e8792e1aa54c558e11fe3a46d9be1a22746ca860921473541a91319c37c1709d6ec5f4c98560df17c3f0db1222345319321444c8f06713aa1822cd120e36ca30c52ace727659844c42c8fb3e51cdf0e935436cad0df11244c1bd031c2628ff11739c354738c510e23c878dd274bb))
set_option maxHeartbeats 8000000 in
private theorem closed_3_23 : ClosedState 3 238 (0x200000000000000000000000000008, 0x40000000000000000000000000000820aa0888800000000000000000000) :=
(br 99
(k 5 17 0x24644c8390b1fe18a2248989320e42c7fb562cc6d8f31f67243f98137c8b)
closed_3_22)
set_option maxHeartbeats 8000000 in
private theorem closed_3_24 : ClosedState 3 238 (0x200000000000000000000000000008, 0x40000000000000000000000000000820aa0888000000000000000000000) :=
(br 83
(k 7 18 0x3a4d118e1033a4708ff17a1224996621c41ccd0b91a22746e9760bd19c4587490e334274639765580dd53c5187d45c668b319c4e8c730c3a44391f19a1f6344749661d26184e8912ec9f06c8b3246338639164fc6f9b62a442c878bd1aa20e6187f8cd2cc518df46c354448c11be48c22cc71b618261a560df14636d2318a20c2e4931121825483145e9aa37c6da5630c3546d8df2cc5d8488bd2ace7)
closed_3_23)
set_option maxHeartbeats 8000000 in
private theorem closed_3_25 : ClosedState 3 238 (0x200000000000000000000000000008, 0x40000000000000000000000000000820aa0880000000000000000000000) :=
(br 87
(k 8 22 0x68a5e618c11be2ec176618c10d124d072860fe36c9b8df1aa3141bce90f31ba41d432f442c2e86a8e91ce5184713e1dc44a261923048f0c512a3547485f1123244793b2c415a3a46d8e70de2be3148588919226461a960dc21856638315131764ac8f87391737c4793b1d20566390622631c858dd0c71fea18978c72ce3143445f1061ad1f48c2644a89109d132798db0df30436ca50d11b65e8a193737435452a2631c509660b344c838898dd31441c619621d2324bd2164849711314329627c9d9aa1130acc70a31e6354648db47cab07498a2c49181764fd0712e74a3e1aa6088f9b637439c5e9a20f32365e8db2ac41cc726c2ec4f8b130647c15a8b91f22c304b31be7d83ed170d54fc21ca511636c4dc5194342c3a46d8991c2374bd0d51d26086d8e72e41f6458df1aa36c61a5606b1621598e53903)
closed_3_24)
set_option maxHeartbeats 8000000 in
private theorem closed_3_26 : ClosedState 3 238 (0x200000000000000000000000000008, 0x40000000000000000000000000000820aa0800000000000000000000000) :=
(br 91
(k 8 22 0x3042b1f61fc3748d8e11aa499132cc1be4598e14a3ecb915a0931f62345196644c5690714a8b829464a2e19a384528e72cc1050708b31d470fb1922cc63a660b343c5189f10e50c748598d54dc478ad1ce2e50303b8891ce5988b9aa23c708a92ac9d89d84586724c8187f0b31862349b9073149709b8ee44c3346e93a5d8738a38a115a6a88d0bb3843547da6e23c6c95e2763a415e5c90310239c9d8e923c182159666d8608e11fe41c1c24287d8c95244598a27c3a4838e73646d84598e1e61646d9032bc3a4528e71ba41c6c8c72ec9b053cc5246384838e743c4085994622c30c468b53a4172358d91d23849f0d92ec6d893a6637ca7)
closed_3_25)
set_option maxHeartbeats 8000000 in
private theorem closed_3_27 : ClosedState 3 238 (0x2000000000000000000000000000028, 0x40000000000000000000000000000a02a88088000000000000000000000) :=
(br 83
(k 6 18 0xd91468b91b1062444b88f95241c1ba30c839a9394bf17239c3646e9131861ce998fb2ec40cb511b2162fc304b538c2342352722e41c738ff2cc1162ec859ca40c7f8c516a2a4598e11ce6593b)
(k 8 18 0x43c939130930e246c419231273649f10f18a6e8879aa16a2e48594f1f63748f10f2164b8e7016a668e51fe2846723c26e7290e1662a4958b91dc4cc970b312e3747392b23e4f99611e41c7f8e50e522e22e4f8bd1ba6584cce538c19c6088b3267395611639419aa98b916623c978b52263fcfb0f71aa1323649d95b2268f8ff1824d8a58fb10e19687a161ba5497602ad6742c498e3334214bb0609a24e8608e62347b8395573266287b90b1621ca628bb4cc21e7d8a92164b819ccd1ee314126668f71e47f94f2362849b2fc39c7187720e45c12e7b97e21c39c5f95a0b310e729071cea7855ce517620e4b8d916a32c9f0d937413e7292f1762d54b06e8b51ce8191e61821e428d929e39c7f96633649c7393318a6187f9760c32a46888322e5e85e88f38c1bca78c31ee3fc1d49b0e51828b97e41ca3))
set_option maxHeartbeats 8000000 in
private theorem closed_3_28 : ClosedState 3 238 (0x2000000000000000000000000000028, 0x40000000000000000000000000000a02a88080000000000000000000000) :=
(br 87
(k 7 18 0xc5166668f71c63641c67b90330c1b26197a1c647c618931b29987b9620913dc6a8b127e45c438e72fc13e2548f8e33347b8d92ac1568b8612064ac7194608d1028b91f095106959033043948b92f2b61ee5891f27e648718618c5196324f71b25387385698623e3044a93629c46c819525d93b)
closed_3_27)
set_option maxHeartbeats 8000000 in
private theorem closed_3_29 : ClosedState 3 238 (0x2000000000000000000000000000028, 0x40000000000000000000000000000a02a88000000000000000000000000) :=
(br 91
(k 7 20 0x8788132c49c87a061b23b84e97a39c56c819361b26188b832d3321e196a59ee40d970cd3841ba2c4f720639c9389398a1ee8592621e6493b08599a3dd470cd1b22f4a78c515252c3648b0dd3dc3dcbf28c4cc8f91720612e4e8e31465786c93310327e4b8b51c63949b8dd2ec40c5e89126e1c6938bb1f639ca70bb09940c728688e311232c5f8dd1ca99843ca91b25184b8bb4fcab)
closed_3_28)
set_option maxHeartbeats 8000000 in
private theorem closed_3_30 : ClosedState 3 238 (0x2000000000000000000000000000028, 0x40000000000000000000000000000a02a80000000000000000000000000) :=
(br 99
(k 8 21 0x1964aca389345c2fc5d9321ca4fccb85a93e1dcb713f1ee4693327612321e4e8e517e234548f627e3dc5094f08d48c738bf1524781bc872662e4c10919ee46cbd9461c64fc498469623142c4a30cb1264c832c0d2a4609032bc3545091308f17213a4191314c18c8ba5e2466091627e0af4fc308a31ce214c50891963553311627e5b9563842b4738f71aa2d442859a9e22449c8f0b525e4f98622630c7d85095b2bc5f893923234385170c3192978cb0fb2aca70668ad2644fcb714e4cc5f8911c230c97)
closed_3_29)
set_option maxHeartbeats 8000000 in
private theorem closed_3_31 : ClosedState 3 238 (0x2000000000000000000000000000028, 0x40000000000000000000000000000a02a00000000000000000000000000) :=
(br 103
(k 7 21 0x3dc668176ad83f28e6685f8bb3dc8585e92e4d88d1860a114a30ce522c1361ed630bf2c62b4f71765486189713e42c2547b0bd2262fc9b0a522d1b09f8a112a35425cbd26c318568cb2a4a795e21e2ec18c3b8de3444596e10a2fc5294e28e214e30af14239ca78c331c31c7397b1ca17a254af0a93344f8d528c26e32d330af1ca1bc349362665b87b91a1422e46583f12e4589f14e38c93)
closed_3_30)
set_option maxHeartbeats 8000000 in
private theorem closed_3_32 : ClosedState 3 238 (0x2000000000000000000000000000028, 0x40000000000000000000000000000a02800000000000000000000000000) :=
(br 105
(k 8 22 0x10b23c2048d99e2c424c5698e3ec24c678b12fc5fc2c4cf11715231cbf20c4ac6290f1f61265f90e0b52c47d93e18e244258ab8b542c30c6793717d21cc11f653833c4987741c708bf13e1ce2fca72ec9d819e7394a20c5c8271265fc4f86a8e7364979161aa2b44f85f98e54c5ca861ce17e4785698e27c46c5899e4b8878e713227c52cb98b553c31d472dc176878bf1422d46299617b18a6684796314e568538cb27c39cc32ac7283050f17e22e46c5f8e52343344691b33c508c30e518a30cab26c5ec4f8c716233c64c9718a18a49ca714f19e4d88b95640caf)
closed_3_31)
set_option maxHeartbeats 8000000 in
private theorem closed_3_33 : ClosedState 3 238 (0x2000000000000000000000000000028, 0x40000000000000000000000000000a02000000000000000000000000000) :=
(br 107
(k 7 21 0x398c327c438b311625c20ca18d107323432c599161864b9b22161ec91953206234d31260d91a29388b28a4fc9191e1a65f88f8a516a34cb713f0ff12e39c41a0624c699360da236244458bd1ce818919a61824b86c96653846d031a6186959462ac236a78ad08f2e25a84692f29c53cc30cb1264598e12a5bc5b84f93a2cc34d4917a23e539032bc25c518bf33c234e3)
closed_3_32)
set_option maxHeartbeats 8000000 in
private theorem closed_3_34 : ClosedState 3 238 (0x80000000000000000000000000028, 0x40000000000000000000000000002a00a82222000000000000000000000) :=
(br 81
(k 7 18 0x9917227ca98d618ed989193632c4b9733944cc394bd22c0cd2d6394a716e204458bd65c7090b0892be2a4c746c3eca190f11a52c609230dd27caf06f8c72a47289197a978669531be93846c4392f1526389915e3847f8b538c18e7b8df1a2354db)
(k 8 19 0x1ca324a70fe2dc478d104494e51c394b705895251c8f32c3447293715a45c5388597e1ca648b724c37c5f8394cb23c3949316e6d8394db21e1335dc4bce51be6591b20c2fc4e85899645ce30630e60a146c9f8db38c548d122609d38c6d8c920c32c5b8db1c64dc9991324c7098e17e4cc1caa987ba6611e419961ca49c5ba2615a2f44491316e6d86591716a3ece305689d1b6719130e61b6418718c924c7d98e45831c649b62663dc5391310e2b46a9963042f45b9c22567190b25c0db31c7b90b1423ecb70ff16a44c9189fa2e6583dccb1c61ee6d91e50c54c648e33343ecdf0df41c9b08b1ee16e858c11f61ca42cab93f18e5f84589718e44ccb0e536c32c919be16e7193e18e45c3550b0d12266d82d4c92f64d883116304304859c20fa21c7094725648c7f8db38c1fe898fb21648c8d8e327caf))
set_option maxHeartbeats 8000000 in
private theorem closed_3_35 : ClosedState 3 238 (0x80000000000000000000000000028, 0x40000000000000000000000000002a00a82220000000000000000000000) :=
(br 85
(k 6 11 0x3dc6f8711c21aa37c5a8d15cc10e688479961966d86597e284a907d99636c1ad0b2e65186f8db1f60df31c958a713665aa619a37c6d88922ea18e3)
closed_3_34)
set_option maxHeartbeats 8000000 in
private theorem closed_3_36 : ClosedState 3 238 (0x80000000000000000000000000028, 0x40000000000000000000000000002a00a82200000000000000000000000) :=
(br 89
(k 7 18 0xe50e51be998648df2444e83fcdf1ca3246892e0db3dca30e51be2e4af0d518a4584c9130d6344bf0df1132b52728e0db3947e8fb10b25c4a91326c7182dd131c653c54889a56384c72760a91a22444c92e44c5a8ff0521fe4a8b395a6588589927636c37ca91c632cab)
closed_3_35)
set_option maxHeartbeats 8000000 in
private theorem closed_3_37 : ClosedState 3 238 (0x80000000000000000000000000028, 0x40000000000000000000000000002a00a82000000000000000000000000) :=
(br 93
(k 8 22 0x4f9171be6086f8bf16647d4314f0f627c3e937286658918bd26e4fcdb0cb1b6384c70bd1b648d4b07d1323846096e11b48ca58cb35454c3e88326e1c291a563744ac4c8a1a4638ccd17319650c7184d966a380691fd7d37c47c7f8fd46c45a664ec3146e8449c236c588a113b1fe998608a12647195605222e7d8990d52c4548598ff36c5b8950bf1c2559260e3196a18c11364ec4885b962256264ab1ba4b86693f16638c30487a8648ca794b1ca37caf)
closed_3_36)
set_option maxHeartbeats 8000000 in
private theorem closed_3_38 : ClosedState 3 238 (0x80000000000000000000000000028, 0x40000000000000000000000000002a00a80000000000000000000000000) :=
(br 97
(k 8 24 0x13f17e2b412442ad21c6878668fe1822dc538992ec2e444a6628611c7d8f72bc394db0b725e638958a937c3946488312b54c398b31f6a385ac730bb1b67284a9f637c970df16e498176c99be1725b85898ea78728db18e4cc6291f4dc9d82dc8d236394648608852248b14712e37cb58a922e4dc1c53f0df2664692307f266a986f93356ccb07f8af46c998bf28612a7d8b59961ca37cb314238cab09193712e72871a1e16e638a19be1be598ab26c21c9787199a19a6385788b37c8f15b0db3742a46d95a2866588f0c926c5f92308f1965588d95e3eca3)
closed_3_37)
set_option maxHeartbeats 8000000 in
private theorem closed_3_39 : ClosedState 3 238 (0x80000000000000000000000000028, 0x40000000000000000000000000002a00a00000000000000000000000000) :=
(br 103
(k 6 18 0x86284311c238c898731a21f638c89936226384719262863ec858e31625589f0a12cc2745a9961be394ad93b22c5f829d130cb50c59889186344a314713632c5f92312e284bb)
closed_3_38)
set_option maxHeartbeats 8000000 in
private theorem closed_3_40 : ClosedState 3 238 (0x80000000000000000000000000028, 0x40000000000000000000000000002a00800000000000000000000000000) :=
(br 105
(k 8 22 0x14612220c891a21d44bc408fe2b6284cf0e31aa2cc23ca929c38c8d9331664382cc9914229c549760b742c678bb0bb2a47195e17628c3392f166558718611662254715b0ea2ec50c6a8bb1125e8b30b351c9b0a706497a51c538a91d444cb32164b83f85f07d2bc2665e8b71662bc8f11a37cdb0c90af4bc4bc89a8e19233c831b6638f707199e2ec4a8658af11a4bca90a959c6a83aa1636c638e524c33c36ca70bd21e4d86d92a4ec5c8f715e172499862b619e36c56a4e44c6f86d8a91124ec4d97a3948b09715656c729271433046d91311b29c9d8cf1c637c9f)
closed_3_39)
set_option maxHeartbeats 8000000 in
private theorem closed_3_41 : ClosedState 3 238 (0x80000000000000000000000000028, 0x40000000000000000000000000002a00000000000000000000000000000) :=
(br 107
(k 6 14 0x17632ccd0bb11632d1b24e1962ac891c60fa264448688ae24c719a612a1246984b14e4dc7195e19e38ca308d97a28c4291719e38cc30859a65986689d18619a448a11c619a264304bd166698a315e418db)
closed_3_40)
set_option maxHeartbeats 8000000 in
private theorem closed_3_42 : ClosedState 3 238 (0x20000000000000000000000000028, 0x40000000000000000000000000002a820aa008880000000000000000000) :=
(br 95
(k 7 14 0x6e85ba7e1b25683dcb71c237c9305b9b246c7e86c976a185e9171822c5370c50b525e3fcd90731224dd1f28c3749591711716e8192e1ca2d47ea8e0b7264518a51fe2543f46c9262064b9664ec4ac4bc7f9b228457c438e11be5e8488952cc8f0df0389be5e8bb1b2284ab)
(k 8 18 0x6b8f715a1aea386b8e12263f8488b12060b10ac8928e41845c44d971fe3ec418952dc45cd726c1ae6986aa4e1a22d4df0b7394379260ff16e5e91b22e394648d512f2266b94605b926234d306ba3e24c649ca17a8d869893136374df21c3446083fce52063ecb705ba4e2a48d9a616e6b91e2062c47b8958e531434cc91a23046b92e1161a6354629461e445ce50d332444c8592e17234c689172266b8394d71f63fc6888b9a61ee8990e25e2f481a565585e86f15a2ac354699be1ba1b247ca31fc394698dd1be478698e521c52c7292e0a32dc34537112254918498b91fcd72cc50823e4492f2562744a96e23e438818bd1f66285b92f1f63787b8df48c45c9f8bd1b2558b308ba063dc972763fcbb))
set_option maxHeartbeats 8000000 in
private theorem closed_3_43 : ClosedState 3 238 (0x20000000000000000000000000028, 0x40000000000000000000000000002a800aa008880000000000000000000) :=
(br 109
(k 5 11 0x2065b8c10912ec7f87f9661b25f8498bf2464ecab07f1262847f90e1ae3944d8d116e4186b8b70da3fca3)
closed_3_42)
set_option maxHeartbeats 8000000 in
private theorem closed_3_44 : ClosedState 3 238 (0x20000000000000000000000000028, 0x40000000000000000000000000002a800aa008800000000000000000000) :=
(br 79
(k 6 18 0xc91032dc3dc8994f1fe384bd06c8812dc45851a2e36ca78fb2fc2fc6e9760912de2ece548c3649191f2ac5890b0bb1726f93b1631ca2443dcbf0df35c5587b9724ecb30df18a1b2958c91ee4ecd3)
closed_3_43)
set_option maxHeartbeats 8000000 in
private theorem closed_3_45 : ClosedState 3 238 (0x20000000000000000000000000028, 0x40000000000000000000000000002a800aa008000000000000000000000) :=
(br 83
(k 6 12 0x1b66a85b9a616a688c10d311e3fc7d8d71826c8838d317214637c4296e384930bb11a48c364b127c3848197e284134728d70d74dc41c4293e374b3)
closed_3_44)
set_option maxHeartbeats 8000000 in
private theorem closed_3_46 : ClosedState 3 238 (0x20000000000000000000000000028, 0x40000000000000000000000000002a800aa000000000000000000000000) :=
(br 87
(k 7 18 0x418fb0db2c46a89b8b71ba6f85b9ee0979ba728df1a2384bd0df15a3047d8db2fc3942dc832762fcd709d9be394488db1c24ccb30bf1b63f83551b073394234df2964fcbb06b9be17e7286d96a2ec3f9561ae1225b96f0fe2f49586f9661be5d93e1763ec36cc11a24b827cb70bb41c6f86aa66699030bd8fd34c6d8d71ca2f4818688db3048386c8b32fca3)
closed_3_45)
set_option maxHeartbeats 8000000 in
private theorem closed_3_47 : ClosedState 3 238 (0x20000000000000000000000000028, 0x40000000000000000000000000002a800a8000000000000000000000000) :=
(br 97
(k 6 15 0x25c3f8b70df35c394a50bf17218241c831071bc528ff0c121d1f1b61be3540acb716a3ecaf0e50b537c3dcaf1b64993b0e51231ca6f86faae1fc6d93e1be2842d4bd0df3746891e14a41c498a10d52bca7)
closed_3_46)
set_option maxHeartbeats 8000000 in
private theorem closed_3_48 : ClosedState 3 238 (0x20000000000000000000000000028, 0x40000000000000000000000000002a800a0000000000000000000000000) :=
(br 99
(k 7 23 0x6b0e63246d8bb13f1823946d87126c3044e89b1ee2ec7b05f97a3ec5090e23e284c30c105ea364e8a915a2848311b29c6b8508d71863ec8f09782546ca194f11e1134bc8b9372f48b11712f2f4818a127c2868f96b2b64ec6c9be17e45c6d8b70bf27c7d9461c23149d8d925c3050b0529b24ecd30972064ecb3044c9d1ee5b87b94637c6c8d324c36c47d1b11e4ec3886d95a42c46c468714dc708d31b22cc4f87291f28caf)
closed_3_47)
set_option maxHeartbeats 8000000 in
private theorem closed_3_49 : ClosedState 3 238 (0x20000000000000000000000000028, 0x40000000000000000000000000002a80080000000000000000000000000) :=
(br 101
(k 8 21 0x3d8d308b2fc3747290e14f18c2dc3e90e41caf0d51ee30647cb718a4185690b0ff21c629460c650c439b61ca2dc6d907132314970bf1621fe5d8bd17217634cb72242dc4c91f18a9982b4b712e3f85f94f15e20c4b98e07d2948591f12b21cdf27625e4ac3946396e45c509260af3942f46e9be618908fd10716e3747d2765386c8629762bc698638d31ba51c5790e29c172af9be30c9d93e12a2f42f4dd14230c8f0d30c53745f8df14e142728bd0db41c40c3197b17e5287295a30cab)
closed_3_48)
set_option maxHeartbeats 8000000 in
private theorem closed_3_50 : ClosedState 3 238 (0x20000000000000000000000000028, 0x40000000000000000000000000002a80000000000000000000000000000) :=
(br 103
(k 6 16 0x37c45c8f92720c34cb114724e34d130df2b41126f8c91a65189d91f2fc276698df25e5986f90725e384899261be4f80f24189f37c6986996225647c8d9461be5695e276324db0a125e20c21d131b6638d7)
closed_3_49)
set_option maxHeartbeats 8000000 in
private theorem closed_3_51 : ClosedState 3 238 (0x8000000000000000000000000028, 0x40000000000000000000000000002aa082a228080000000000000000000) :=
(br 83
(k 7 14 0x1b62dc688ff10220e44c6897217e43c8592310a558498ff21c14642cb915625c25d0f1aa17e9ba3e1721925f9071fe1b26d88f9a24e8a10dd1b236c3745a9a247844cdb10242c528e534c2346a90b13636c44c6a8b528ccf)
(k 8 21 0x40c5f8d11f641c5f21e5182c47284b97a7d8d50bf1aa6885c96a3fcab06a9a2146648c50d522e5e90619a4ac3ecbf2266d86e86b1f61ee5e8bf0d9324b706c9561b23ec7f9261f6a386e90b1aa518878fb25ccf0dd1232fc6786d96e4e837491afa1b6c989196ea785f85f9260c93dc7d94621e0b92f52b1fe5585f8ab36c8714217a23e3444995a2e441c5c97e19e36c7f96e4ac2f46a95617e2ac9590e3949d9a625e36c7084889d2fc2fc978918ab1e4468461a633c6d90e1462e4568971b61263dcbf324508698cf20e7f9161231b62ac4397e16217e5e8b53449d8ff0d1116224498e51b6698688ff28e3946d99e4786d8a31fe40c6993b2162ac708708ab0d31c2498c91b25f88993b21628c4ecd92dc9b))
set_option maxHeartbeats 8000000 in
private theorem closed_3_52 : ClosedState 3 238 (0x8000000000000000000000000028, 0x40000000000000000000000000002aa082a220080000000000000000000) :=
(br 87
(k 7 20 0x5393f44c729b60653447f8db2465589f8a7a6624cfb0b91623ec8b0648ad0c517e3fc67b3e36c7d91620e48c5588f28ebe86d8fb2e62e46489e0fb22da904aafa939460ab17cc98b91462264590618a42c2a51f1062568996e19e41c41d1323e1265fa8616e324679171aa4d85884b1f61b623c4091f18a2788334c6c93b)
closed_3_51)
set_option maxHeartbeats 8000000 in
private theorem closed_3_53 : ClosedState 3 238 (0x8000000000000000000000000028, 0x40000000000000000000000000002aa080a220080000000000000000000) :=
(br 101
(k 7 18 0x8d206294af0f72a6559230cf19236cb50678db17c870328b517c87946126364728cf2542464e8ab17d22472a3e2a63745c86d0ee2a4529031b62552b0678a31264b8b10aa58c99867a0656c24c93956538818b50aa11e48ca3a561f633c7706536c7f09b9922a4918db25647d1710b0fe26e958a71ca698588a523e45c36c678c52065788b8a52e445c7b9a64593b)
closed_3_52)
set_option maxHeartbeats 8000000 in
private theorem closed_3_54 : ClosedState 3 238 (0x8000000000000000000000000028, 0x40000000000000000000000000002aa000a220080000000000000000000) :=
(br 107
(k 6 11 0x2fcc782945196e8184d8a31a66286991639442c55a3e2162ac9d8e11a63dca70d322e44c508d92bc26e628ab28e1fc498a71ca364cb)
closed_3_53)
set_option maxHeartbeats 8000000 in
private theorem closed_3_55 : ClosedState 3 238 (0x8000000000000000000000000028, 0x40000000000000000000000000002aa000a220000000000000000000000) :=
(br 79
(k 6 14 0x5592b0ff12e20c4d88d1f65b8478d51563fcb510f1a644c8394e10740cb91422862ac6c8b91a2384cf02e8352ac4b9771ae324628b932c344198b71162ac44cdb1723643eccb10722e2552b1a6284af)
closed_3_54)
set_option maxHeartbeats 8000000 in
private theorem closed_3_56 : ClosedState 3 238 (0x8000000000000000000000000028, 0x40000000000000000000000000002aa000a200000000000000000000000) :=
(br 89
(k 7 18 0x958db4fc998f717a1c23945e9220ab22c5b84b48c1a648cbb8aa0dc1063c8fe17e36cbb95615681a6e0792ee9b8cb17a0c51e4b143c2dc67a9e152334628d926c32c7d8658fb2ac6da4e1966e87f8fb24e978c988b15240caf0ff25e6b93b)
closed_3_55)
set_option maxHeartbeats 8000000 in
private theorem closed_3_57 : ClosedState 3 238 (0x8000000000000000000000000028, 0x40000000000000000000000000002aa000a000000000000000000000000) :=
(br 93
(k 7 19 0x1ae28c2048f8db2165589190717a3446da860d7102528a324e8b86d8c519e97849a8e4ac294ad85892a65836c958be1ae5ba661121345b8d10ee1aa8b93619645c649072462ac9f1fe0fb1b6ab8cb17a17a558d712327ca707f0d62444d8c9a6e35c3fc6b95a5985b9372861b62cc8b8ce5793b)
closed_3_56)
set_option maxHeartbeats 8000000 in
private theorem closed_3_58 : ClosedState 3 238 (0x8000000000000000000000000028, 0x40000000000000000000000000002aa0008000000000000000000000000) :=
(br 97
(k 7 18 0x36c2ec418b556c28e5889b11a41ca19fe2fc97847c628871225193329e1222ec6ea8627d2307b89f44c3749916217a45c4f8e52e469a7e17e3dca39031323fc4d95612f1ba27c6d8f750ca594f17a40c0d6a58ab2e445cb12cc9d8314ff05e8e258c41a7e48c5588b8db2063fc8132c45c6e8599324bc5c8ad92e34ccf04984b50c5b8bb1a6324658ab1426b841d233062544d90f1b632c9d8d71ba12636c5896628e32c4f8d71461dcd915b33c8f)
closed_3_57)
set_option maxHeartbeats 8000000 in
private theorem closed_3_59 : ClosedState 3 238 (0x8000000000000000000000000028, 0x40000000000000000000000000002aa0000000000000000000000000000) :=
(br 99
(k 7 16 0x2143b8a123e4ac918e10dd30c678b715b1725393a0c3136374bd9324ac7087f8fb2243845da460ff5ecbf93b2a620424d770e210221a2609344ca18ab1763ecd1b5645830d1f1b63848190f23c11248d3f11620c8199624e26c7d8a11ae30cb3)
closed_3_58)
set_option maxHeartbeats 8000000 in
private theorem closed_3_60 : ClosedState 3 238 (0x40000000000000000000000000028, 0x40000000000000000000000000002aa8022080000000000000000000000) :=
(br 85
(k 6 14 0x11b3644986e91733c3ec5a9ae284438918c522c898334e10b91424d8d90c14cc458c52fc1f6ab8932765d8899531163147098e09b41caf0cf1b60bf64c458db3ec304588d51723ec6d8d72a4a3)
(k 8 18 0x29c43c9307f982344709360b1304978a52cc4585989f20c41c47c528b92b4224a722e46c4cc4d8a71c22f4b313e6d81aa428a113e68844c8523e27ce11161c2a18708ff2342f47f91345c1ae42c7fa363549b05a89b11a8392f1c24982168392f0343995e5d84986a91b48c9d9170609c235c5e88b1232d4628ff27c41c6084f8a948c7f91e5f82764989941c45cad0e11668d98e18236c97943152284628d118e26e4788b099aae24ca193b1b64d8b30a510b3542cc64932578dd16b19236c20cd124e45c9f33c14a6d8e10d71fe5887089b1fe2c5231921ae2b45289b33c48c648cf45c838898cf42c3246e9230c93146893e22e1f4469371124cc9189b18222e53c4d9b25f82e46492b21653c7098e18e6b8bf0d1192678d92bc3244b8bf2f4a3))
set_option maxHeartbeats 8000000 in
private theorem closed_3_61 : ClosedState 3 238 (0x40000000000000000000000000028, 0x40000000000000000000000000002aa8022000000000000000000000000) :=
(br 91
(k 7 17 0x4d9821c23049d8dd2e43988313b1fe548d107097a59893a0616631c31ca58af13e688cf0b53649309b1664ec7087d90327e5c87d9525f8598cd1623046d8d9136538508af1fe5d8354a91763048193b0a12fc5395623e2fc6788d11f1627f8468dd1f6364af0bf2aca3)
closed_3_60)
set_option maxHeartbeats 8000000 in
private theorem closed_3_62 : ClosedState 3 238 (0x40000000000000000000000000028, 0x40000000000000000000000000002aa8020000000000000000000000000) :=
(br 97
(k 7 18 0x598b91dc5390f0cd21c639820e635c6386394e2ec8ba5e2fc18e468a71b25b835c858b946c3152f16e3646d93e0b996662c3d96e54c6392625e2966385f26e57837839a9e2fc48c9f15e17e314bd12323e31d2f28c45c418b325e2fccf08d96e2362f4a31764dc9f86099e4b82e51b15a2bcab)
closed_3_61)
set_option maxHeartbeats 8000000 in
private theorem closed_3_63 : ClosedState 3 238 (0x40000000000000000000000000028, 0x40000000000000000000000000002aa8000000000000000000000000000) :=
(br 101
(k 7 19 0x9f8c50c52866188983747c6d83e8bd41c30c5290733c364548c329e26442c6194a36c5995e1b626430c891aa6b86b98e07b186898cf17d30422cdb1a215a3c90e4ec36c9b8871a22f48f0db2061843155327614241ca9186112639560b533c618bd2a612a224ab2765f8618bd0c33249b8448c921c24cbf0c32ac6a94615230c818a12865b889846a361e435d432a64ecbb)
closed_3_62)
set_option maxHeartbeats 8000000 in
private theorem closed_3_64 : ClosedState 3 238 (0x10000000000000000000000000028, 0x40000000000000000000000000002ae8000200000000000000000000000) :=
(br 91
(k 6 13 0x628a717a36c6706da1e6ac33c9111626eab8618ff25c549a606b99eab8bd46c34c5591b28c31434c9f0ab4cc5e8db49c50c6588b13e2f48b89317218a5188793630caf)
(k 8 19 0x15a4ec8b86594a34424cb10d12fc2fc858db47c4d89192f1ae26c294978bd23c30c5e92e818958618bf116978819962644d93b34c1aaae8491222fc3749705694733c62a065989786687f32c34cbf1ae54835c9b1fe32c21e678dd2ac18a5f8dd1ae4588192b0cf2069791e18651c5f8c51ae4b88b9072262fcb330409530c8f16620e4bc609232fc438dd1b693813a33cd525e45c6b85699636d0305890319e44cad0ad1ae659a61b247c378bf11f32d1b27c1aa688c51ae23631483a061a63546e9620ab3346b8c536c40cb90d517e599461522c4558c917a20e61827ccb17a13732c9791e6c92712f14230c4f8db34c41c41cd311249c5c8ab2fc25c618db22e374598d528ca706588f1268786e89327636c679a610b43c69a8626c294858bf1ae1b48b8b311651835c4b9a64f86989716a61845ccf1862cc8f98240caf))
set_option maxHeartbeats 8000000 in
private theorem closed_3_65 : ClosedState 3 238 (0x10000000000000000000000000028, 0x40000000000000000000000000002ae8000000000000000000000000000) :=
(br 93
(k 7 17 0x12319e0c133c6288f1ae14a658ee0d73046586b95a2d4629160ad33c938d74cc17c5c8d719645c498a52bc23c9791747c24c2f8558ad22c30d1f2164b88b8bf19e1945a93e3fc23e9784499628c3fca913e5385197711e2b465867a6e15a9386594e598488b51171dc30448a3e2a44cd2b0b527cb7)
closed_3_64)
set_option maxHeartbeats 8000000 in
private theorem closed_3_66 : ClosedState 3 238 (0x28, 0x40000000000000000000000000002ae8000000000000000000000000000) :=
(br 112
closed_3_65
(k 0 0 0x0))
set_option maxHeartbeats 8000000 in
private theorem closed_3_67 : ClosedState 3 238 (0x28, 0x40000000000000000000000000002aa8000000000000000000000000000) :=
(br 114
closed_3_63
closed_3_66)
set_option maxHeartbeats 8000000 in
private theorem closed_3_68 : ClosedState 3 238 (0x80200000000000000000000000008, 0x40000000000000000000000000000a02800000000000000000000000020) :=
(br 79
(k 5 12 0x50c8f14332c2f49b0d12cc6485990b19e2ecab0c12b644c678b3156538df14212a718f7)
(k 8 23 0x2cc608cb0469462444787514a68828c5991e234918af38c16638c5e932294a78598b715ea38598fd24446c548e320cbb0898a31765e8cb1a256c578899c63f82b4a31124dc478bb33c9d88f90b19e15a598e32ac1d459847cb32ec6790b25c286224678bb2768f847c3b4dc899862b62ec2425c93b2cc2c6418af3442762ed4f08132444ca792e1726195253838ccf2ce51c5d829d0f0af4bc2ed4f4cc16a4687d1968592614232454ce31761c64a83543b04e8f8354891c633c648df2cc9b1ee1962cc508a51a247c8983e8a116a2bc234a94bc1f43288d1d241823647ace20c748c9166a38f70f71964d98e09125e26d1f0cf1265a8538bb17a998a109391a31c4791f42c34453a2619e718569331d237ccb1ee4586084ed5f1922bc5a98e1d24ec7199e1c64987194e2ec2367189314e5ac5087197699849ca794632cb30cb14e48c5988d42c31c5995637c4cc649163dc87))
set_option maxHeartbeats 8000000 in
private theorem closed_3_69 : ClosedState 3 238 (0x80002000000000000000000000008, 0x40000000000000000000000000000a02a00000200000000000000000020) :=
(br 71
(k 5 11 0xbd10a2bc59851cb11266f84491633c718458af276304c70e3256708e9)
(k 8 21 0x1be5e8cb14710f25c6f9621d251c658df2a432c748e32ac50c8f88715617a4595a1ee2565691f19e1ca37c95a7e59846ce32b650c7d87b8e12cc2cc7d9065785492b21e3142b4549963a54f08f8c52a44c89d19e38c7497e0599be43cb123e38cff07b9662f4a785f8b356c47d2f07518a47d3348c15e728cd1c68982362fa562cc898fb03fa5638c7d93a21c38c6491f25e458a38e31663ec9711b1e64bc599521d23ec8d31c21e38c8929e374918c513a1823a49704b9eead88d8e92f4598cf0f710232c46d5312e5594e2563cc658f71761826386399245c7fa6e1ca48c8f8b31923ec718c71d24d93b09791315e72858a1e2ec628659f615a3145c8fb33c5f89991716633c4094e19a7f8668ff37c7186f98e498728df1821ca2ec2f0668d632c305471c6215970f72fc2ec5893b1724689b0c74dc2ec7294e0e31ac419132863ec4695e3ccb7))
set_option maxHeartbeats 8000000 in
private theorem closed_3_70 : ClosedState 3 238 (0x80002000000000000000000000008, 0x40000000000000000000000000000a02a00000000000000000000000020) :=
(br 81
(k 6 13 0x46c998c91c221e44c8f19619614c3588f1923ecad0ff19e5f874865a365287297b1129184d8bf14e5b8528c719e5793b)
closed_3_69)
set_option maxHeartbeats 8000000 in
private theorem closed_3_71 : ClosedState 3 238 (0x80000000000000000000000000008, 0x40000000000000000000000000000a22a022a2a00000000000000000020) :=
(br 95
(k 7 14 0x1967b8e90f70d66388310b26c26e324c723e3f8304528af1d2324c724c3a43ec4c8ad24c29463936628344af15a32465862a664586886589b1a26388b12a3948f8689729f8cf2760549c2264418c93042168d9d232c3dd2320e2849f)
(k 8 18 0x7f25645c43846d3328e878399ee14a6f82c51b2862e454cb798b1729991e0df2a47b90b25c25c44c9b8fb172498d11d267814aa988d92b23c4b99644c6883dc8d8953064cc7488d9126587b8e923c42cc924c15a658bd226418e131c25e8988f1062f47083c8890df22e588f30c71ca32431cb149c999961963ec7499e458748df1ee1be25c7b8458e52d46499617a6393603798231ccb20e22c7d8bd1be18219a304438c51926589b1be3cc7d8cf2c41be46c3f8992666590b19207932c9b2e42265891f13633c6f8e12d49d93e26631441cd10df16227c628f71a27d84bcc119e34483885a26458314c90cd20c24ce100698e3348f3a43346f86f9f6394638d126caf))
set_option maxHeartbeats 8000000 in
private theorem closed_3_72 : ClosedState 3 238 (0x80000000000000000000000000008, 0x40000000000000000000000000000a02a022a2a00000000000000000020) :=
(br 113
(k 6 16 0x2862b450c3f99614a5789d14208b0c11fd371061e62b53f0a523e4886491e2963a4899262b630446cad8fe5ac4695e15e998648bd27c4d8e112e4ecc7)
closed_3_71)
set_option maxHeartbeats 8000000 in
private theorem closed_3_73 : ClosedState 3 238 (0x80000000000000000000000000008, 0x40000000000000000000000000000a02a022a2800000000000000000020) :=
(br 81
(k 7 15 0x6f8c70d113e1ba32c8598e3ed1b0c72f43346f96a0c11c244cf70c742c22c9316727c24c7f2fc2663a4c728626c5a8fb1fe7189394f26e224798e318e6783dcd11f62d45c8f31821d2678344b51723050f07d9a248c7993e18e7195e11613722c3ea363ec31ce51be1ee578cf0e343c38cb52b4838a1)
closed_3_72)
set_option maxHeartbeats 8000000 in
private theorem closed_3_74 : ClosedState 3 238 (0x80000000000000000000000000008, 0x40000000000000000000000000000a02a022a2000000000000000000020) :=
(br 83
(k 7 21 0x1ee11e4bca922e1be70811e59cc917237c6e8fb2a46a88d88b47ca309b982354d10c51a229e3846a88f4cc4486f88395242cb132c798659171063046892327448c708e91a2678a10a919222e3849b8ff3946f89d2fc26624c9d9821be7d8608d51a23ecc917221e37ccb07f3a49f0bf12b32c858a315e3cc648b90c91728787297a4d83e8589964fce3)
closed_3_73)
set_option maxHeartbeats 8000000 in
private theorem closed_3_75 : ClosedState 3 238 (0x80000000000000000000000000008, 0x40000000000000000000000000000a02a022a0000000000000000000020) :=
(br 85
(k 8 23 0x37c8d8958588f2314cb05a91732d530f7162548668af3a412a19c7999621e3ccb1344528162999963448f0df19a31c858658cd1a25890619642cfb0e918a1be4488ba668f8398af1be3cc344748a3a6663872a2e1333047d8c522cbf07d97e26649c7d99611e20c358e134417e3f86b2f4a30708d120c12cbf8be2166e8951021d218e448c595228ccb0c71ca1ac5e854a2e5f93e23e2fc6591b22e345070c511637c7f8b51f624424c6e96221e384e92b422e4f8ff0c50ca418688c5236668df112a18688879270b69588933c9d86f8cf21632c27cc699f2ae37d7311218a33c6f8fb216498728df25c17c608d1122284cd1d2538e3)
closed_3_74)
set_option maxHeartbeats 8000000 in
private theorem closed_3_76 : ClosedState 3 238 (0x80000000000000000000000000008, 0x40000000000000000000000000000a02a02280000000000000000000020) :=
(br 89
(k 8 21 0x7b8588bd28648c4e9be05c9be628729a212b37c72996324679221be3cc2044c93f12a6587349c2d4a98992963cc52c748a63443585f94b72c408952bc39437cb11962bcad9432263cd2f06124e3244d8d119612622c658f722626c68a9612a26c9f9121472346893f1be324b11f663823e959be3dc8986f8650de244cb12b192638f31a24b832ce521631c21c72aa61928b8688c518e3246e9620d159c8b97e9984d90713218e548c51a21964bd2723e1ca4f8e92ac15b2d46289b1c22a4c738c37c3449989b1f67b84893331c678e30c75cc42c7192e1c63847b8910f732cad28c9d84f8b10df17a728648cf1963446a94619642c8393a1be32ca90df1aa578e922e38ca7)
closed_3_75)
set_option maxHeartbeats 8000000 in
private theorem closed_3_77 : ClosedState 3 238 (0x20000000000000000000000000008, 0x40000000000000000000000000000a802a8808a80008000000000000020) :=
(br 111
(k 7 18 0x6c85297a35c1ae5587716a48c7f96e1ae48c8396623e23ea593f1521162ac9912a618838c32461dc7f9761fe12a35c9598642c8f06baae3648592e1a22d45289389530c931e60a3986498d92162ec9b14220635c2aca78b91ba5b85c92e17a4cca198626c374bb21c25c938bb24623e2dc5c8b50fc7488d0549862b4498b71363cc5a8961ae6885e8d140c83)
(k 8 16 0x15624c5989d1fe13a1bc5e8c90bd186186499231567b813a3e8bd22e6485e85ea96558a540c53c5994312a4bd332dc09e5b8619ee6b845c7d89b35c4bc35cab2dc15a244b71bca78ff2ec1b25b87295632426c4693b15652c708dd2ec3647b87297a374b30e535c618728c346c8f0c51922cc2e4648499863fc8b9ee21416e6c9521662dc478c546c41c4ec9d11a374bb25c1d22dcf718a1ae2dd4f0d91921c2558c14bc1822dce50d740d5f07b97630c6091e0d91ca5b89b15630c2ac6b94b1f65d8c12f416e2f4648db166729fe0792dc6ea1643809b36439a3e4bcb711b2be53c978a792f394870649ee47840c7b85f274478b725c3642dc8f35c83))
set_option maxHeartbeats 8000000 in
private theorem closed_3_78 : ClosedState 3 238 (0x20000000000000000000000000008, 0x40000000000000000000000000000a802a8808a80000000000000000020) :=
(br 63
(k 6 16 0x830e66b9130fb2ec4589b1b62ac35cb310e18a2746d91316635c971fe6c85d8ad1e6324438db18623d1b05b8c31e442c508c335c2f4bb0b91fe30c8b0bb246374870d11722cc5da5e1ae14a4598715a186b19063a4df)
closed_3_77)
set_option maxHeartbeats 8000000 in
private theorem closed_3_79 : ClosedState 3 238 (0x20000000000000000000000000008, 0x40000000000000000000000000000a802a8808a00000000000000000020) :=
(br 79
(k 6 15 0xff0dd22e20c4b8c93dc3ec6d8729863146ba6611f1fe324f748c5cc488e11ba48cbb030c6b8ff55ce51b25590b0931ae3646892f2466f8a10bd1aa2ec6f8ff0df2b437d2322e42c9d9661762e4648c51ae36cb1)
closed_3_78)
set_option maxHeartbeats 8000000 in
private theorem closed_3_80 : ClosedState 3 238 (0x20000000000000000000000000008, 0x40000000000000000000000000000a802a8808800000000000000000020) :=
(br 81
(k 6 15 0x3c9ae5b8bb0f716e648b30ab37440c728728fa1ae4f98a07d1c4548b70e544c55872a6e37c4d97a41c2065d86b98a3545e8dd192978b511325e47c2f4b51aa8d8a1)
closed_3_79)
set_option maxHeartbeats 8000000 in
private theorem closed_3_81 : ClosedState 3 238 (0x20000000000000000000000000008, 0x40000000000000000000000000000a802a8808000000000000000000020) :=
(br 83
(k 7 14 0x6b8fb0db20e5d8708db1b25a8dd1720b916a6f9a21264bc3e9921be14a3dc6a96a25e649630df25d1b1372e61cc4388f1c235c7f9662842dc6095f1132b47d8ff1b63446f8b92c441c3f87293b4fc478ff30c3fc689232261b2588c31572cc9f)
closed_3_80)
set_option maxHeartbeats 8000000 in
private theorem closed_3_82 : ClosedState 3 238 (0x20000000000000000000000000008, 0x40000000000000000000000000000a802a8800000000000000000000020) :=
(br 87
(k 8 26 0x1471d26a87b8df29e26c55a3e23e9b86a84598699861a560ff3dc354df49c7d8d70c336c35c4e8db48c2462d4df42c3a430c4ba5641c6f8db46c0c341c7089746c6f8d71fe08d034399ee2449f9761c237c688ff21c1a2618db08fa8e3cc4d92335437c729ba1be6b8fb0f71b62ecab27c1763a46d9823f8858688e147c374708db1ae9186e8d72ec8d87d8b71b65aa5e0df30c5d94f1f63746b8618871ba384bd09518636cc10df17a9186f8ad27c859661ee3046f8dd1ae1be858fb13f30c3052b29c9d86f8a11ba36c728d71aa518d9)
closed_3_81)
set_option maxHeartbeats 8000000 in
private theorem closed_3_83 : ClosedState 3 238 (0x20000000000000000000000000008, 0x40000000000000000000000000000a802a8000000000000000000000020) :=
(br 95
(k 8 22 0xc516e9f860a6e1fc22c22c9d14a6f862cdf1d221c21d2f26e4882c4d70df21c628f324c46ca58ad1bea386d94b09122c3a4c31b21b23f95e31630c2c51714a1be5ea4e1267d835c93a563a44e9131b65d8498df1b23dca58468691125a8608b71764a8a587b25649c408db4dcb302dcf718a4dc6f92636437c748e12bc314bb0c52cc970459623ec8f86c8b74bc364b50931d26f85a8951b6598c30b732440cdd23c0f31726fa3e15a3747d8c524c3a4af1761be2ec3f1b610e3dc628db40c3648b8bb1fc394b32ac2466f8b72b61be3644596a1ec7085b98216a25c6e8c12cc5d86f9563a5430c10dd2d424c6b98a2b4314c915f2ac79837c934dc3845595e16e1643d92f1e62ac1f4c547ca30af12662c8187fa8636c748fb0d91fe3945293f176558c30e11e6374a329c1c44b8d709745c30c628970fa22cf70b718a50ca31761b23dca71c24f93b)
closed_3_82)
set_option maxHeartbeats 8000000 in
private theorem closed_3_84 : ClosedState 3 238 (0x8020000000000000000000000008, 0x40000000000000000000000000000aa0008a00800200000000000000020) :=
(br 105
(k 5 12 0x314b90bd52c9b8930fb1fe48c890ab2c47b8448c51263449f11726c2563144f1a2578a1)
(k 8 22 0x19a34436c6c91326e51caf19321e1b22e4334571946892e0635dc178cd23c3146d86d903344a305199a208648970ce2442590f1b63b8558812661e4a38a58c91b251cad8592746d9861222464791712718a43861a8e9588b8d110b33c6188f1561a2c18b78588b56fc1f0c33344fc5592b36c4ac364ab21c9b0558972f46c8559f61565886c9ba2566daa60a91465e8af1b613a48d2b14a24e3dc4089512b172479861866ea9e4ec2163dc878572a6558db1921ba36d170cd1fe3249f8a130c930b511a22e8f8cf1672ac7d8dd0548ea274db15311a518878a31ca4b88b9624ecb3059a0647c508fb35c49c499331122162ac448c32465e8558d9246678559b60aa3b8518c395623c5ca5611f156284708c319cb30c316a154d71fc10f58c61953152558c50dd22e364af19219a518688dd1b245c8996208764c669772e459c7f8e125653cb31ae4ec9f))
set_option maxHeartbeats 8000000 in
private theorem closed_3_85 : ClosedState 3 238 (0x8020000000000000000000000008, 0x40000000000000000000000000000aa0008a00000200000000000000020) :=
(br 83
(k 6 12 0x4cc819b60973246d99e284558879a21b22d4648a90cf2bc9b0ff19e344a30b315f23c52a56216698558b31a63ec0fa95a1e2345093322635c9f)
closed_3_84)
set_option maxHeartbeats 8000000 in
private theorem closed_3_86 : ClosedState 3 238 (0x8020000000000000000000000008, 0x40000000000000000000000000000aa0008a00000000000000000000020) :=
(br 69
(k 6 17 0xa55dc5992b06c8c92bca793f1666e8a390e15e25c5993727e53c6c97228447c468dd28e2264aca393a6189d9c2172678538cf1c24983152316224c538af27c14a898a139445cdb)
closed_3_85)
set_option maxHeartbeats 8000000 in
private theorem closed_3_87 : ClosedState 3 238 (0x8020000000000000000000000008, 0x40000000000000000000000000000aa0008800000000000000000000020) :=
(br 93
(k 5 11 0xa512a2842552b09533c33c9b0a14cc538a393e276578ff)
closed_3_86)
set_option maxHeartbeats 8000000 in
private theorem closed_3_88 : ClosedState 3 238 (0x8020000000000000000000000008, 0x40000000000000000000000000000aa0008000000000000000000000020) :=
(br 95
(k 5 11 0x1a2478751232ac3895307b2a625c951261569b8db0ab0c317a54c870d11f46d86d94e2553f)
closed_3_87)
set_option maxHeartbeats 8000000 in
private theorem closed_3_89 : ClosedState 3 238 (0x8020000000000000000000000008, 0x40000000000000000000000000000aa0000000000000000000000000020) :=
(br 99
(k 4 5 0x832462cc9d0db1ba3ec8b)
closed_3_88)
set_option maxHeartbeats 8000000 in
private theorem closed_3_90 : ClosedState 3 238 (0x8000000000000000000000000008, 0x40000000000000000000002800000aa002aa20000028000000000000020) :=
(br 91
(k 6 15 0x8592622e518d3324528528ab3ec19236d570ff1b63ecaf0d124c9b0559a26b86d8689fe2164b89b1f64f8294d712e43c558ad19e36c6889b1626c84cccf1fe1b41a46c95634c4f8698db27434d3729c9d8f3)
(k 8 20 0x6d89b24c81812e8999e35d331421c235c34c934bc5583d8499f63a46da4e0d326c3d86c8a124e558ff4ac2762b449a2641c6b8c51e61b63ec559a20db324688d5156589030c52161a22046d89e698689131b63a5272bc3ec344b50af24e3ec569920dd2bd2b1ae3cc819071425185a8e91b63646b87498a1aa668589a61aa25ca98dd14620e5792744c3ec5590f112254798c511318a2ac9b1aa49ccf27c36c344678a31d29387b8b51b234caf05a8ab42c508f32c48f04c8930b528c579a2364628518931f6648629b635c2c4d312f136678e921c57c8390f12e09333cad89d0708d12ac7f99a97824c549f626c688cf15628c6d8e949c2a411e274db324728ff1d235c838d120634caf06d8d123c698819569594e2862849b83e85793f34474a5634c838698d720e26cad87495e4ac34c9d31435c25c538650db14e5295b3246895a20e558859171a62ac708a733c8b))
set_option maxHeartbeats 8000000 in
private theorem closed_3_91 : ClosedState 3 238 (0x8000000000000000000000000008, 0x40000000000000000000002800000aa002aa20000008000000000000020) :=
(br 65
(k 6 12 0x1b6345270559a214e6d8689ae5b8678d91a636c518a909b1b61dca545c36c5b8d322e12655cc907092220464a6e97849d0b0963ec34470a5e1ca314d708599235c7094e234314d31b2578f3)
closed_3_90)
set_option maxHeartbeats 8000000 in
private theorem closed_3_92 : ClosedState 3 238 (0x8000000000000000000000000008, 0x40000000000000000000000800000aa002aa20000008000000000000020) :=
(br 145
(k 7 17 0x5395b19e3941aa3dd5715e45c67916116394579560af344699171ec33c15e678b714e7d8578f72ac8305b9161c2558d50fb20e41a0612b1aa2d48b95e1aa8194611e29c206559174ac8986483b08e20c478d528c9f0579f628c2acd94cc364588ad1ca44c518d34dc9d8f3)
closed_3_91)
set_option maxHeartbeats 8000000 in
private theorem closed_3_93 : ClosedState 3 238 (0x8000000000000000000000000008, 0x40000000000000000000000000000aa002aa20000008000000000000020) :=
(br 143
(k 7 15 0x204d319e3ec688344d31b25784191e1ae3646290b2dc1b2314b71a223c364af0d133c8b0d512f40c6894e069a8e6886a8d121e5c885a5e1c23446a94e55833d0b0772168b88d11721633c55a5e24642c6694e1928190728c9d8f305588b1b29196b0a91b25388394634ca994727614625d2f22e3a52b)
closed_3_92)
set_option maxHeartbeats 8000000 in
private theorem closed_3_94 : ClosedState 3 238 (0x8000000000000000000000000008, 0x40000000000000000000000000000aa002aa20000000000000000000020) :=
(br 63
(k 7 14 0xee24c418dd0672d4354678a93142ac8b9031061aa34c8b91628c354e148c1b2214a39a22d4478878d32e48ba560cd3842e47718a40c2d4a790642c3fca70ff35cb709d8a72ac478558a741c34c588d916e8b8699ae8f9130b11926d8f3)
closed_3_93)
set_option maxHeartbeats 8000000 in
private theorem closed_3_95 : ClosedState 3 238 (0x8000000000000000000000000008, 0x40000000000000000000000000000aa002aa00000000000000000000020) :=
(br 89
(k 7 21 0x33c41cb915612333c5e89118a2a4cd0d637433c489c21fe7b85586c9f618a8f94f1fe58867867a6e374878a94bc33c4acdd0d319ea787f92b3143ec9b2dc47c818dd20e51813652ccd26e428528ab1f6499b60c5256355571261aa45c4d9b236c364b927c48c7d8db0db34c6c95e4ec3647f92f1426b8f3)
closed_3_94)
set_option maxHeartbeats 8000000 in
private theorem closed_3_96 : ClosedState 3 238 (0x8000000000000000000000000008, 0x40000000000000000000000000000aa002a800000000000000000000020) :=
(br 93
(k 7 21 0xcf1a63ec34c708b52ac47c838a535c1a6678db2b434c83a2e07090b2645a8ad16244c478910d51929baae91834d070db1ec5c82e48517a5294e2ae24c8b8b927c3146b8fb11e33c689361a62e4588d71b6598dd041d7d16e374930e11ae8fa663cc51c628ad1d23745c87f96626c59ca71ae5793b)
closed_3_95)
set_option maxHeartbeats 8000000 in
private theorem closed_3_97 : ClosedState 3 238 (0x8000000000000000000000000008, 0x40000000000000000000000000000aa002a000000000000000000000020) :=
(br 95
(k 8 15 0x10615e8b8890ae17623e4487b90b2c465c7b8d50e517a429161aa819721363546b8b38b126635cbd0b112b12c3a9432bc10e48cbd14e6c9562061a240cd518a498588d516e4cc5592329445c8384da2615622c4989b2268584d8c92c422d231a69f82ec7b19215e48c1d88342c254378a52ac668688bd10635c648ab21c41c558891ca51c9323c11c2c86b13614e438224d91524bc959563ec2acaf0ab2ec6988993720e59c8186a956479b60a517a20d170e136c4787d9261b645cb70e123e35c6d956598f3)
closed_3_96)
set_option maxHeartbeats 8000000 in
private theorem closed_3_98 : ClosedState 3 238 (0x2000000000000000000000000008, 0x40000000000000000000000000000aa8002aa0880000000000000000020) :=
(br 87
(k 6 16 0x589430c71ae5493f1a244ccb07b9f619646872a3e3252f0ad3a412a74a3611e1dc32cfb2661964690b21c192568c14dc23c7d87da4642c23c328ff0f23449b06f2c63fd2f28c3a46390f34c9d903)
(k 8 20 0x2a4d32764dc2c46993b33c7086487da66284cb07290f1c26387d8d3286678a10cd2263fc708971426591e05499a3846499633c508a50998d31cc648ff14a639261ca1ca34d2b12e1ca3746287f4cc1aa20e7b91e9187d98e19a31c7b99e4ec9b93618a1f6638838ad1c24ccf70e51d2384304749527f87b9a61a640c2e4f72364787b8d313650c3948191e679561a6354628659ee1fe1cc3ecc915a29447c9b31c2947f8e11322ac9d99e4584b91b0979c28784dc91936384a194f0cb22c30456926196479ee1172e44b8c90f726c668fb31c3a49d9a641809112a2b97a31c5889b374394c519a3842f423c5e9ca1fc669720e145c8f88b0bd1c25495a1ca65907142518748fb0c7236478dd0fb11b374ab17a22e2348f8469827b8608f71421f65c9960992e4508bd33c870699c285818a5e88f12625c9d0e929411e5c8cd28c508728e119a22ca18c52acd7))
set_option maxHeartbeats 8000000 in
private theorem closed_3_99 : ClosedState 3 238 (0x2000000000000000000000000008, 0x40000000000000000000000000000aa8002aa0800000000000000000020) :=
(br 79
(k 6 15 0x196364728cf1aa334608418c911a1fcb90d91822e46b8c92bc1927095a1ba1963046395a2e46ba66284394709461f65890b)
closed_3_98)
set_option maxHeartbeats 8000000 in
private theorem closed_3_100 : ClosedState 3 238 (0x2000000000000000000000000008, 0x40000000000000000000000000000aa8002a80800000000000000000020) :=
(br 89
(k 5 7 0x9b1c27287295e3cc15e728a522e35c3dc878814bd33)
closed_3_99)
set_option maxHeartbeats 8000000 in
private theorem closed_3_101 : ClosedState 3 238 (0x2000000000000000000000000008, 0x40000000000000000000000000000aa8002a80000000000000000000020) :=
(br 83
(k 7 16 0x1173a47d89d8e11ae47c31c658d723c5286593a7b832c649c21925287497233c6393b36433c638629ee1ee4d872a5619626d3f2ac69819e6998a374384b125e2f43ecb92761ee6b85c8bd19e1e4af28c3dc9b8c9172284324931ba838699661c240c698f71424f90b)
closed_3_100)
set_option maxHeartbeats 8000000 in
private theorem closed_3_102 : ClosedState 3 238 (0x2000000000000000000000000008, 0x40000000000000000000000000000aa8002a00000000000000000000020) :=
(br 91
(k 8 19 0x32d6320e20655897106234509ee08f3646988d136748698698f72144585c86e19e34c970fe4cc45c548b91ecfb066aa61ca4d90b10f1dc839372cc14a53c2587355c6593b4ac1a6748f719a3ec5087d9072aca313f1d21e6478709361e6a781b23289b32c7492e34c2e4749461a64a90b276578879ae1630d22846c9ca3ec4c8b18b918e40caf0e14cc394b34bc19a26c598a1394748fb2162162cca31ae4f8698d927e3dc3eca30e527e5593727635ca7)
closed_3_101)
set_option maxHeartbeats 8000000 in
private theorem closed_3_103 : ClosedState 3 238 (0x2000000000000000000000000008, 0x40000000000000000000000000000aa8002800000000000000000000020) :=
(br 93
(k 6 13 0x2845b9173dc4dc8f9133cc16e314e51d25192b0568bd3a47b8d714642ca70979e63dc6893b2bc314858d32cc14a74a661ee4f8ff)
closed_3_102)
set_option maxHeartbeats 8000000 in
private theorem closed_3_104 : ClosedState 3 238 (0x2000000000000000000000000008, 0x40000000000000000000000000000aa8002000000000000000000000020) :=
(br 95
(k 6 15 0x18a31c4884f9a618e34c958fe25c45c9b1760a146c638d32a4e91f60d534c8196e0c70ea25ce91f62a49f8ff206538708a9182364cb0fb1a618e538d92764dcaf)
closed_3_103)
set_option maxHeartbeats 8000000 in
private theorem closed_3_105 : ClosedState 3 238 (0x2000000000000000000000000008, 0x40000000000000000000000000000aa8000000000000000000000000020) :=
(br 97
(k 7 20 0x2cc658c543c3347d10b51c18a7b8fb53c2e4a38c52f42648f8fb07b96646caf22e1665ba5e2fc6a84bc5e89512e7091e4ec16672a6e0bd3847294e1ca3ecc70919ca384479371aa19a638669664d87d87291a23c5f9ae0b73945f83946f18e569070c118e578bb10f28c3948394e4f8ff)
closed_3_104)
set_option maxHeartbeats 8000000 in
private theorem closed_3_106 : ClosedState 3 238 (0x800000000000000000000000008, 0x40000000000000000000000000000aaa0002aa800000000000000000020) :=
(br 105
(k 6 15 0x629461b21fc8f9170e92c49f0358992d45c8ad1464787490622e47c5893622e2f4890569d23ec6891f25c162748fb1862065f90e1d2374448c51b22f48b0a322e1d25887495a498e5)
(k 8 17 0xbf19e3148585a8938f6748394871fe44c9b83446e9b24fc3a4c723c4dc918f71424b9861273a4648648fb30c384939a24f818e748f713e6184a89f3ec3645f8c32464c83651b49c2366ca2e284a305089f1867285f8d93cc314619fe0c33947d98e1b21ee608892948787b8a321e679361d20e53844ca461ca50c568d51fe4acc32262563645fa160d53947498e43c6286189b1f6679260e11ca5187087f25c1ca5189312e619270c521e36493a861e626e5a8cd26c9d84dc4b89b2be264959b243c7b8c723c40c6093e65827ce91c245c14228c499d23ed030569d23ecc709b9d245d270c318e2fc7d9272767b83dca516a2844f92f1261d2638c532c1ee9b88194649ccf22c16a2e4d912642c6782f8529b231c508b917e17a658a319e74828c9f97218232ca519e4ec30c7089f1365a86197e7b842ce543c83))
set_option maxHeartbeats 8000000 in
private theorem closed_3_107 : ClosedState 3 238 (0x800000000000000000000000008, 0x40000000000000000000000000000aaa0002a2800000000000000000020) :=
(br 87
(k 6 15 0x4f8cf2561722c4838cb19e1f64f8bd3948181fcb787327e638bd0a789331c67916184a190317e748749031031ca7d90b25c216728d929418e748cd2062e4d3)
closed_3_106)
set_option maxHeartbeats 8000000 in
private theorem closed_3_108 : ClosedState 3 238 (0x800000000000000000000000008, 0x40000000000000000000000000000aaa0002a0800000000000000000020) :=
(br 85
(k 5 14 0x708c319622ce51a2264878e907d92b1727ba4e1573a47b9a647c9d917)
closed_3_107)
set_option maxHeartbeats 8000000 in
private theorem closed_3_109 : ClosedState 3 238 (0x800000000000000000000000008, 0x40000000000000000000000000000aaa000280800000000000000000020) :=
(br 89
(k 7 19 0x3a47ba7e13724672a3e12739474a5e43c1b2748fe15a4dc9f8930e9254c70e921650c3a53728e5f8364f30c31262c4f721c192748e514a2542b49324634caf0e923e558728f30d32b45f8b10fe53c6a82f45f89d3dc7498643c3a5032164b8799ba2841d2354952b61d2499370c31a64fcdd26c25e7b87b9a21ca3a52727c196728e933c1327286e9d249ca3)
closed_3_108)
set_option maxHeartbeats 8000000 in
private theorem closed_3_110 : ClosedState 3 238 (0x800000000000000000000000008, 0x40000000000000000000000000000aaa000280000000000000000000020) :=
(br 83
(k 8 19 0x18231c569d23dc1ee32c5f2ce61830cd93ec3a4cf0e119e32cb122e1e63646686187995a52830c6c9ca4393f2268f87b8cf0bd19e7495e1d24ac8b8f734c3a4a78364e963c3d8650f3132274639ba24c22c7f969122438cf0dd1d233ca31a65984387b23e45c31c9315e33c91a160e54bc7487b9961d23dcd322e5585a86c9822e453cc322e1ca31cdd1c22ac344bd0e933c9586391b32c304659663249f2760d928c608608bd3a43a50b0e51d25786699e32c9b)
closed_3_109)
set_option maxHeartbeats 8000000 in
private theorem closed_3_111 : ClosedState 3 238 (0x800000000000000000000000008, 0x40000000000000000000000000000aaa000200000000000000000000020) :=
(br 91
(k 5 11 0xb1a6e2745092740c699d21a645cfb10f2ac33c3ccd319a40caf)
closed_3_110)
set_option maxHeartbeats 8000000 in
private theorem closed_3_112 : ClosedState 3 238 (0x800000000000000000000000008, 0x40000000000000000000000000000aaa000000000000000000000000020) :=
(br 93
(k 6 14 0x25c4989d1dc5185b8cf126458bf15611e2fc938ad0c31c24bc7d0618fa2b4990ad22c4ac568c121c33ccb09d25e5389da3e0830343995e728ff)
closed_3_111)
set_option maxHeartbeats 8000000 in
private theorem closed_3_113 : ClosedState 3 238 (0x200000000000000000000000008, 0x40000000000000000000000000000aaa800008000000000000000000020) :=
(br 83
(k 6 16 0x15219e30cd515a23c8189f16a2cc2b4970d94dc12c31cc119e2a420447a160fe23c638cf22c708bb0c51aa49c5d8bf26c2fccb15b0b531c6795327c42c678b52dc13e344c516e31cab142748f7)
(k 8 21 0xbb54c49856a0625e6891e0d52c45d86a9265f8448932162ec618bf25ce10498fb1862fc9b9531a2478972561726c9270d5314e91ee0c11aa2ec5e8dd0b311e254618a11baa9893093256999c208f2948790b28e17e4b9d2394b70354ad11a23c658b117e748f71c210717e748e524c3949b31c1ca8191f0b30e123c3dcb721447c47d372243945e9460bf22e2cc7290a47c9b2762661dc749170bf3747b91317a4b87988f1361073a55b18a40c3144b8b71423b8354e931c7b92613b14a748354a91427092717a3147b9166786786796e07d91a2fcc714a3345a8a793717e4785f8cd00d23c5c96e0ee2fc958c733c33c628b522ce90939c27f8f721c11f19e608678bf2b4519c20bf33c6c8c317649c8b8fb3a405d92e8f9c23a4668ad32c374598c12dc7b845c609273a47b8fb27663872a2616a11225c679d247c879624f843c6a9531b24ac6286592f27c639d23dcab))
set_option maxHeartbeats 8000000 in
private theorem closed_3_114 : ClosedState 3 238 (0x200000000000000000000000008, 0x40000000000000000000000000000aaa800000000000000000000000020) :=
(br 87
(k 6 15 0x2fcd11ba43c8f8668dd4cc679c20c514e24cc717618e99863ab621e315530a710e31ccf0ad25ce90669e63845e87492733c6a96e06299a799561173a49391f1fe1f647cad28e23e374c30fb2dc558d12264f903)
closed_3_113)
set_option maxHeartbeats 8000000 in
private theorem closed_3_115 : ClosedState 3 238 (0x80000000000000000000000008, 0x40000000000000000000000000000aaaa00002a82000000000000000020) :=
(br 101
(k 7 15 0xdd2dc3247f8e151c3dc254fb22c1e69f870a8e5f82e47fa7e24e2bc6e92a5982fc9d0fb1fe20d4730c192728e91ba3ec870ff12a2d43848b1062061ec689761b25f872986172598b72643546e9361ba49c4187d26e2fc5c8e10e5304364c323c26e7b90308192319206a5e1ee5f8709863041e6528ad1b25d8bd2164b8a1)
(k 8 18 0x688858a120c2348990b1ece905688f26e48c548d13a45a93b1b25d84ac7b3fc0b74bc418a118a87903099923106568dd2165d82dc364bb106568951ba42c870bb216479f605d91b2e4418af276374e905d8563743e8870af142529ee36440c374bb3848b06e8e50bb3347490a1824cd1f27610f1822dce918e42c7fa461f648c6e91345c21e3dc5d87716e749171822849185b89d3ec6895e1d23747d9aa4d842c9190716aab8a10f326637443c8993622c4093b216579171f60ad51c4191313a3dc508cd2468191f2cc1d23dcbb142206398ff1f613b3347f90b1ee1e63fcbb1ec3fc7493b23e4d8748f71f65982ccf72d43951704d8a13947d82ec8546c8b2fc08126ea78dd176284e90748992bcf70e545c3dcbf2060bb3a426cf717243831ce92463145f8d11b24b83784ea8e48c859f61763a46e8b523cc3))
set_option maxHeartbeats 8000000 in
private theorem closed_3_116 : ClosedState 3 238 (0x80000000000000000000000008, 0x40000000000000000000000000000aaaa00002a80000000000000000020) :=
(br 73
(k 7 16 0x46cbb21e4ec438e51ba0cd1424d846c9b1ec3dc638af2342848b3a43dc6093b2463743ecb312329e2a4e92dc46c2dc579373a4a98f707d92a599032762b40f279972898324f71824bccb0658970b320c449ca40c9d92320e3fcc313b166276728dd1e61c25fc9d8cb2dc394c92fc0a50c62550f384c5)
closed_3_115)
set_option maxHeartbeats 8000000 in
private theorem closed_3_117 : ClosedState 3 238 (0x80000000000000000000000008, 0x40000000000000000000000000000aaaa00002280000000000000000020) :=
(br 83
(k 5 11 0xb18a50da4bce904bc830c624c4d8c33850f04b9d23ecc724e0598f62246192b38503)
closed_3_116)
set_option maxHeartbeats 8000000 in
private theorem closed_3_118 : ClosedState 3 238 (0x80000000000000000000000008, 0x40000000000000000000000000000aaaa00002080000000000000000020) :=
(br 81
(k 6 16 0x43c7b8ff099266324930cd1fe8f872a061ee44d0b2761428b92f24e1e62c4688d916a43c508bd2cc538748c31ba14e3152b0c212a8d90b276364af03a8c511726c599ca658d5)
closed_3_117)
set_option maxHeartbeats 8000000 in
private theorem closed_3_119 : ClosedState 3 238 (0x80000000000000000000000008, 0x40000000000000000000000000000aaaa00000080000000000000000020) :=
(br 85
(k 7 18 0x364588bb25e10a18c61a1e4ec5f8b30d917e2ec8b093ace22c5b8cd18a0cb0acc31034bc508658d9162324b33948587d9fe0b1226728e131c196728e121e2ec9193b21641c8195e0cb1ba7281dccd3ec5993b172354162728fb13a3545997e42c9b0b18bb83540c5988b384a7040cbf16e354318a125e32c8b8c3394a3)
closed_3_118)
set_option maxHeartbeats 8000000 in
private theorem closed_3_120 : ClosedState 3 238 (0x80000000000000000000000008, 0x40000000000000000000000000000aaaa00000000000000000000000020) :=
(br 79
(k 6 14 0x618bb2fc4789b127344e508b1a226c6188121e17a5c8933a49d8cb1270fe2343a4c321645cb30e929c51c898cb05896624c6584e94e6c8bb18a4ecfb)
closed_3_119)
set_option maxHeartbeats 8000000 in
private theorem closed_3_121 : ClosedState 3 238 (0x20000000000000000000000008, 0x40000000000000000000000000000aaaa88a00280a00000000000000020) :=
(br 83
(k 7 17 0x628b325e4cce110f15a3145284ba7e728334e51f68f824caf917395130c5192294a28bd0c31c2999d21ba8387d8e51171ba47c878f62243dd070d518a618b32ac1562b45e9ca29e74a4e28443c9987b9d23fd0b04c8f33dc3a5270f34cc3cc6191319a818fb2dc186304528ab16e7b9071fe1d249c87a061863246aa664d92b)
(k 8 21 0x2cccd17a3640e13148592b43c839032bc364870619263349b85a8c32ac274879660f641c7491313226e4482b44a986324b302b2acaf0578ad236254c314a137066578ad2cc4bc9317a2ac873dc04fc6294a3b99a30c578669067984fd0f1861524fca191f2ccf703d90739474a4e1ee3a46887990b2544e95328647c839561d25882cc3d8b51567b8b920e49843ce93fc898628af3ecb713313315a3b8bd0d9132324559371132f4e50f716e1caa99d21b216e728f321e41c998c52cc11a4fc2cc5304ea2640c873947487ba3e48c3350730c45c8f8e52268d90b25c9d830c2ac528a125c46c9b8bd21c579ee0ab395030509ca8382d4e904c99a354f70d914a354a98b11bc2c46a9032bc1ee49cf32f43950b2dc13f3a5033749b))
set_option maxHeartbeats 8000000 in
private theorem closed_3_122 : ClosedState 3 238 (0x20000000000000000000000008, 0x40000000000000000000000000000aaaa88800280a00000000000000020) :=
(br 93
(k 6 10 0x5b8af2767285b9372461e4509d20a52267284a9373a48592e0f32944bc5b8fa2448790b20e538438598d125c224a716e7d8ff)
closed_3_121)
set_option maxHeartbeats 8000000 in
private theorem closed_3_123 : ClosedState 3 238 (0x20000000000000000000000008, 0x40000000000000000000000000000aaaa88000280a00000000000000020) :=
(br 95
(k 6 13 0x2ac30c930ea47c509ca19a68c14a728d112e3a84dc558a117a72aa64ac9f8873a42067b96e12a42c6a95317a7d8ff)
closed_3_122)
set_option maxHeartbeats 8000000 in
private theorem closed_3_124 : ClosedState 3 238 (0x20000000000000000000000008, 0x40000000000000000000000000000aaaa80000280a00000000000000020) :=
(br 99
(k 6 18 0x2dc4c8870af21e0fe21c8d1422ace92061ee5f9370588a117e264559d23649113647c9187492323645c859261d24b85e8991d240c9590b29c7f8fb)
closed_3_123)
set_option maxHeartbeats 8000000 in
private theorem closed_3_125 : ClosedState 3 238 (0x20000000000000000000000008, 0x40000000000000000000000000000aaaa80000280200000000000000020) :=
(br 71
(k 6 17 0x3385993326e1364dcb512e42c5785b97e44ca985b8bf136559ee02b2dc3dc74a6e2c5030e90d94dca58af19a3243d8b129c43c608af1a240ce110f1b22dc749860e9364538749662f4dd)
closed_3_124)
set_option maxHeartbeats 8000000 in
private theorem closed_3_126 : ClosedState 3 238 (0x20000000000000000000000008, 0x40000000000000000000000000000aaaa80000280000000000000000020) :=
(br 69
(k 6 15 0xa712e819d22062545491f17e2ec5b8ff3ec83847c79a4e2349b84b94314a418294e918a898d527614a2244b98611325c8392617a44c5b88f2fc30c748c90a52f4b33dc2842d4508b912e7491b1ba384c7)
closed_3_125)
set_option maxHeartbeats 8000000 in
private theorem closed_3_127 : ClosedState 3 238 (0x20000000000000000000000008, 0x40000000000000000000000000000aaaa80000200000000000000000020) :=
(br 79
(k 6 17 0x48c9d17e1232744b87f15618a5790b0ab47ccd3a47d82e4618ab12e374e91f631cd90bf18a8d85b88791f3a44a9071fe5d883a660fb364384c721e304548a129c11721659c558973a50f0f325e8188ba36354b3)
closed_3_126)
set_option maxHeartbeats 8000000 in
private theorem closed_3_128 : ClosedState 3 238 (0x20000000000000000000000008, 0x40000000000000000000000000000aaaa80000000000000000000000020) :=
(br 81
(k 6 13 0x6098a1b2344af17223c5f85994e17e17e6184791b2f42f49794a2cc639ca374958728cd1a25582446e9c24f907)
closed_3_127)
set_option maxHeartbeats 8000000 in
private theorem closed_3_129 : ClosedState 3 238 (0x800000000000000000000008, 0x40000000000000000000000000000aaaaaa000000000000000000000020) :=
(br 129
(k 6 12 0x23c9d8838a11923748b18a11711e5b91320c2d66a8b11924ec930bd19224c4689b16e45c839462cc46c8b8b72ace5)
(k 8 23 0x1262a45684993e126314438e606f12a6096612612a878a115a47872a461331f68784f815c931321824fa1e4cc72a2e1ca9f9d20cd3cc458e112a45c0e148c4a8891e67289d14e498af166285070668bb266748b929404c8ee2bc518e51aa8b8bb3a446cfb0e522c0cd3cd571424f87b8bb2a40e53148389f3a49d0f721e284999661d23eca72ac2ec5a8569270ab14245ce517648c999f63cd2b12b1660b319a4993b3dc7987d8e914248c9b90728c549272dc2745084d87b18a7286695e18a7d88b16628c334ab2f42842cd331163142dc8d9331660599827b92623e5392f22e7d9920ad94a45c45cc10cd20e5d85d9462a45b88f3a4d114b18a1ec8d88d91f14e5192b0f70e52bc8993622c18244cf717a1ca959663443dc3794316e28c5881ca2da362bc9b07b8af3a45885b92e50cb31a24982a4e9062aae2bc5885b92629cf72acdd))
set_option maxHeartbeats 8000000 in
private theorem closed_3_130 : ClosedState 3 238 (0x8, 0x40000000000000000000000000000aaaaaaa00000000000000000000020) :=
(br 91
(k 8 19 0x41c264e106ead2858858fb25a2f49da460af3448b0629f61cc7b02e4d122c8d952136818354488b91324ecd119a1ba6084b8c124621ce124c09a708d10e127c15e26d0b12e3052b0d122c2464d88b3143550320c17246c5489d41c408c514e3fc8195613620c538a10a1384558d91a21c24f87f8d92bc6a9461262f44ac5c8a713224d0b15623e709032cc1162a45e9fe0cd1f63fcbd2563148907f99a3245bcaf2043943ed0f2ac15e628bd1b249c43d131564e83dc3587f15224c9f99a19a648b11b234497045d5b1ba4d89911a4ac7d8c948c3643343788e10f0348f058cb787f0d687926a78668a31ba3b8c92cc27e8f84cc378ee23c5c8970cd20d031fe1c25aa6e07b8da3fc9b0cd20c17a0691e0d61c44d8912cc958e11a24f88b8e51fe28c998d124e3ec6494e4ece9)
(k 7 18 0x14f0b11927f82ac40a1e5cc6c8fb216478388dd0d12343947f9363847708b1462d4478c91a23f843c7f45c24d070419631ba878334931b2375270ff1a2558fb05aa1e3746297224e26cd527c3fc818d519a3846892e1b2a18a786ca4e3fc3fc558c93046a94e4ec43c43c6490726c7d8374b514643cc12061b24e8a110f25caf))
set_option maxHeartbeats 8000000 in
private theorem closed_3_131 : ClosedState 3 238 (0x8, 0x40000000000000000000000000000aaaaaa800000000000000000000020) :=
(br 93
(k 8 20 0x13730487817a4e91b43c09b0ee49c6f43c9f025c9b11ead89f1f60b725c4a97a578e53a42bc878b51f616a559a22841222bc9b9d217a7d90f29c3845a8b721e0418e9304669f63dcaf2b444c11b4bc729c244c5295e113394748b527c3eca70d143cb3028cc791e17c9f92f13e3a4f715e24e8797209315e8d90f1a22f44f8b70970f654c8d89b1722bce531427ca38b71562b45282340d0e6578b587f21644c27cb512726c5482ace522c1567294e748c541c2648d88f24e33414e284a52462d4879e6818dd)
closed_3_130)
set_option maxHeartbeats 8000000 in
private theorem closed_3_132 : ClosedState 3 238 (0x8, 0x40000000000000000000000000000aaaaaa000000000000000000000020) :=
(br 95
closed_3_129
closed_3_131)
set_option maxHeartbeats 8000000 in
private theorem closed_3_133 : ClosedState 3 238 (0x8, 0x40000000000000000000000000000aaaaa8000000000000000000000020) :=
(br 97
(k 8 21 0x52aae1f62546295b13226c7d0e11a231459a9e2f48987d91310625e5987094f16a8f90e0e93dc668c9045d5723e7b90f28c688224f7364bf0bf08d97a18a6c85c8fb2fce51d242c9708199a3a48f11b1464bc5f8344598cd1928d8598bd1f69785e8b928c5f9ca17e18a40842ce520cf327c3a4334a307d9ee43c5c95a0e93dcbf0a31a23a49ba2e0bd3dd1b0f704ba3e26e469d2274478c119a6c94e21e2fc48c4d8a710b2345989f13a4bc878bf394930d122e0a54bce52261ca3043dcb53a43a43dd2f23e0b33cd171a2294a70688fb1567b97b12249c879460ab3dc8d83dce118a5991321e4f9032bc3342ae2b4b31021f63d89d18a17e3846090b25c2146293f48ce509511a314e912f27644c688d92bcb708321e4bc1426c93e48c5f8b50d924c5b8a702345a91e1dc4fa06749aa0b314e13618a52c8d94e4ac4786293e25cd913241c5b8bf3a4ff)
closed_3_132)
set_option maxHeartbeats 8000000 in
private theorem closed_3 : ClosedState 3 238 (0x8, 0x40000000000000000000000000000000000000000000000000000000000) :=
(br 119
(br 89
closed_3_4
(br 87
closed_3_6
(br 91
(k 8 27 0x419b63a4688bb0bb1c62066088b44c304449c21b638c5e90325c206878fb17638c9110b1d236c7190e1032164b844c3990a40c5ea3608d97a6690354c6a8cf1c636c9b026d1f10a8783988f12e22cd9097274344458e31c29986c9765284d8bb10638cdf11a4ec36c8593708719e4d8e11e638cbf09711a26c648890791f617a8989711a1cd1b1aa38c38cbf27c6e88d88597e244708dd28c20cab93f1c62546d8df1ca19ea586f8e52fc798a38e32ec2fca304ca062ed0b1aa2846e9561be28c5d8ff19e6b8304bb13a1764b8d11162ac46c719462fc6d9ce12e1ca4788b8a12ac44c5d8cd2742ec4d8d71c2678e309b1ca25c99a0e39c7f92608f27e448ff20e6188189590b39c27e43cb11d22a48598623639c4594a1b246c6193628e3a4ab1c22066f8748e32162ac4d926374c710b1e639c1e6819563dc9d8fb0f72fc6189f1ae36ccb)
(br 85
closed_3_9
(br 83
(k 8 20 0xe52163a42b48386e87128c688e92fc1ae3fd0b1d22463fc8b1063ec8198e2061fe3448398e43c9b0b930420e4589b1f6678a113b0032264b827c958561b25698212b16c3c912103304458c91424785691b16233cc71ca69828c838c946c498d3136738a18e91f63247389f1fe5d83a4509132244e8ad19e41c5c8dd30c6d8568db1d21d25c87498e2ecdf039ccf1a24bc7313206f3044589f0e72c47d1ba0fa5c839d1b33e3f48711b16a4d8c327636ce3)
closed_3_15)))))
(br 117
(br 113
closed_3_17
(br 107
closed_3_18
(br 105
(k 8 24 0x2644891314215e1fcc70c70ad23e579a21a25989d8d1192304638b325417a638e1068ace284638fe4f809f0acc759c478b32a447c618831922cc2f48529e23e27c7392a31cdb0b31c230c8d8db54c27c47caf18615e47c974ac17a2cc9592f13e354a30ce25c638a922c1fe4788b12e1a24ac6395e91831c7f10a25e588958c32947f97e0db224b70d128e20c374b314711a3cc9590728c15254cd50ad44c858dd25c6188b1071d230c7745c0a339cdb29e2947f8d50db31c36c890dd13e2fc5295215e31c6e8f33142bc5f8a52c49b0a10c9254998b10e717e3fca50e942c30c648ff45c870918cb1f47386395e4cc5687f98a15a858b724c1d24d8830f31dc478e12762fc5b8e733c12f314d52b62cc4bca38911b627c73a3e15e648930c91d236c9b19e558488b107d20e7389f19e16e3a46a9431623448d17e0b634459885a9e21c3ea2e0933a4588af0fa1a2438bf4dca7)
(br 103
closed_3_19
(br 101
closed_3_21
(br 95
(k 8 25 0x264e719243d1b0db1521fca58818db2f52f06898247c59a6e0c914a6892f0c927c344739563fc6194618639c59c619373446487f88526e6d8b30fe2264e91e04a8a31fc3597a15651c56a7e2864cc8714a30c6d9132a66f8688dd1b67983fca30e737c5585e9d22ae2945aa1e46c9b0db1be43c2946490f15236c7f2a63d86f90310e1be5e8f34ac3cc5e85e8d92ac304e71b61b62a4df0bd4dc37cb129c39cbb08fa56186538ad0fe2ecfb054c589be4598e27e29c618db1c23043a8d90a71b65e8819fe1b63754718e17640c738c74bc1be30d67326528e917f1d23ed2b2bc9d86f8e90b13744cd370ff2f46c82a4b1166364c311f18e30c5890329c7d8cd10314e5190b25c1ce818569b61b61d29f93e2542947f8df4cc40c738dd1b64dca70d925cb7)
closed_3_26))))))
(br 5
(br 121
(br 109
(k 6 15 0x2e4898911ae3ec25a5486318e45c4b9822cc234509b214a374bb0bf12e31c4789f28e2bc679a60da27c678dd15e47c838b31762c4a30d734614e818c11a6418698850ff2a440ca31ae38c599361373646984e97628cb7)
closed_3_33)
(br 115
closed_3_41
(br 113
closed_3_50
(br 111
closed_3_59
closed_3_67))))
(br 115
(br 109
(k 8 26 0xdf15251c7b06f8e52cc998c925e0b3314858c91aa6592e1ca1a632c509be4d8488230fe1be1e87b8df26ca7029cd534c6f8f70f732c6191e2fc4cd3710b11a2f42f4429ee37cb7061aa64ecb1830cf72a4648d10d122641cd322c2dc7286290737c3946f9962fc830e50df3146a8bf1923446992616e52c374891523243246193323c498df1a6638e30b91522c4a98448bd152538b30b92fc718dd1425d83952f1be344344b72bc2a4598dd1422948f8c91a62bc8590e0c53944c8df20e1aa2fcbb23e1ca2eca9883166284a71071ca698af1c62dcab07b88f15e9188d1fe0e52964d88f29e0564c8a910629cbd0992dc31d372760c33952f0a79a68585d9be3547194616e2c4838b91be3947185c8e51fe5d86f95e28441cab10b11a374839464f8d7)
(br 107
(k 7 20 0x30cb70c329c314cb05895630465a1e33c0e62746597f17e3848b8631fe8d90f2ec30446c508992ec958d114e4b8a30314539162c468982334af16638c22ea188daa628c748b32d41d41664c8c12ec3085e90b1fc2f459aa624c2cca718617a23c568e922c42c871c6698408e914e16a2e87d96e32c51825c3fa3628c939a633c9f)
(br 105
closed_3_68
(br 97
closed_3_70
(br 93
(k 8 22 0x748fb4fc24c4e8cb3dc1e4418c509d19e4485f982136749161963054311b18a8f87b9070df1ee9591f0df30474a8e13612caf9470e924c8b85889921e33c838e932c53c958df20e918264c124624c4a8692fc9f052a36244182918c527c1be608e92547b95e17a20c20cc51222644a86f96255850c95a3631c4f9471362bc559c61aa1be354b91c61c68b87497a1be658c74cc7f8b987b8d62f47f85c91f52c41c9d1231ba4d8cf13e14f14caf0a920e1965aa8e5982fc658c73dc46ca910f20e4f8bd13317a5986e9c649ca327611b314638a121e2862447d963236658718e120c3849b0cb1728388d8a12f448c7d99e1aa588ab0e328e22c728912bc6e88b85c91a2bc5e9071fe5992e23e45c1963f8df18a18c6a9823a4a58b91c61c63cc5c9532e657c8b93e1be3746aa6623e45c799661d252ca98e32ac5094e162162638e12761622d4cb12b1823ec931aa37c6e87d8cb1463a47190729cb7)
(br 91
(k 8 24 0xf70938d631d0b04598e49c43c4a922a98638d11ee19a6e8e31721ee4ba5614f32c4d8e317a48d3f03450f1ee31c9b11622642c831c63ecaf0e50af13a31ce32168d83948799612b31c668973cc708638971c6648729721c62e46ea3616226c659131323a50b24c21e958bd21683843ccb0cb27e3fcc71f632423cd10fb19238cc11aa1165e8fe2363247d8e318e1723251f1ec3846a8c91723163fc899622f52f13f1ee5f8df0bf08d11e27d0b20e0e63fc4d98e44c719660c738c2fc9317211b31d530c11c63f86389304e3dd0b20e1ca224638e32cca30df1c21165186895e12a2fcc14dc5cc43ce92861ee5987491238cab2760d113e608df1923943dcb31d238ca7)
closed_3_76))))))
(br 113
(br 105
(k 8 22 0xb3172438b706e92e2dc374b51f4728d706aa6e2e45d94312a2c42144a8931324389b1ae394df0971b224c1bc7f96e39437cd753c1666a85d88d1ba5b8831be35c2dc6f8d73446491b1963948f07f8d52e46891714a176418c90a52265186a9131be608609c23f8728a529e37c9185b8df24c1ee3e95616a2944ac8d42ca71270c11be49c991623841be49a8e1965c8658b34dcbf05fa6e49c898d71ee638a10244d12d45f87d11a48c638d70b72544ec9194717e7f85d9aa1622e4df1071c23fd331b2578628c91be4ec37c7d8d92c41ba628d74cc45c508fb2fc37ca70dd0ff21c1e55714e35cab0ff1523ec6c95e1ae638f727c2dc8d82686316620c89a4e1ba4786090a3ec46d4f20e37ccf)
(br 103
(k 6 15 0xa38b714625c47cc71fe898748b1182618fb2760ad53c32c689be31c7d8a10df36e4b95e0892b63549d95e30c588db07d44d270569be5585b8c512e28c5a8c914e5f8d7)
(br 101
(k 8 21 0xb71562fc3b88b07f8bf0349b9431362c42dc8b8bf1fe5588391727cd90568a13dc6c95e0b720e818fe0c316e7b8d11aa284294ab2462fc6292e083156728d91920b90352f0bd294a90e50fe25c3951713e41c394af07f2fc5094627644c5f83687f2663648d12e45c5ea3611a1924d93b1fe48c394578bf1aa4b8912ec1031ba558a12465287707fa8e2845587726e28d2b1861624dc4dcb922c3449309728e48c3293e6f83dc6ea3e3445793304a9be588a119212a6186fa364783fc3742d1bc5f8a78ff57c44c971aa37c09e2c95f1ca37c4b8e94dc9d82943f9b2514ab08b17e4cc5d93e30ca70650da37c7b8304b90e626c57a9e25c2ed1709718a2fc8f94a4ecc7)
(br 99
(k 8 22 0xb91e62b46d96a14e11697992089a364d8a70f327429cdf11f2b4830c90bd30c6b91e1bc1765c8d71d21ae5e8d953c9d86d8b71425182dcb91ae30c9b85199228416e5e8a126c6d90352c13a46c478c91be4293b1b245c971c213713a29c5189113230c852064ec70a1618a3442346ba3e3846c8a12664f836d0323e09914a468db1c24385ea2e3a43649f2765f8628a90b517e2b4539322dc618e12cc44c6d8d11661ae9b89f0e52249d84f8e513a918c317f1ee23c4696e10e2fc528d73149311f0bf17a4bcb51b635c47c918b723436cc30b91e624c1ac6096e418a104196e36c9b1f608b20c3790b1863849d93e40caf)
closed_3_83))))
(br 111
(br 101
closed_3_89
(br 99
(k 7 15 0x1a23847493a1562ec748fb089aae4ed0b0d11f66783ed5736c8b02ad572764e85d9164d855c749161b63845ca7e1b24f93b29c35c878dd1121ae8993b1d23649304d8bb22c6d8e11b23cc8f06d8c99269f8498bd0d71c22e48522c3246c9365f82f5230b92263744da864ac838d71b24ec748db30c3a45f8ff21e384284d712b19e3ed3714614240c7093613630c7d9372dcb3)
(br 97
(k 8 27 0xd752ca19561720cf264568ab1a68f906067a964c8ee0b243c4c8cf21c2aca904e97e374950bf1fe2069191a05fa462749790a1561723153f19e8f8a39071ae6c856a264582b4558a92e47f8d919e3f82752329e4cc6e8ad0259231025e82fd171ba428ab264b307f8d72146c8919664f82ec7f8ab13aab8599471ba6c936192152628d513635c4a8ff05e9ca40cb316b1222ccbf19a4b8314679072f433c7f923364a30970a39b26e91705fa3e45c5d90348c2f4878c51fe59a561623247f8d72b611a2fc9d0d917e4b84ad572065996e15a3fc6990322617e4c83d9032ccaf1e620e2fc599b64ec2fc07745c991ae43c6c96602f9662751719240856cc52762a4728cd25c34c6c9fe16635c1662ba8651c9d8dd41c41c234b31ba5784d88389b2a4698d933c930d503797a5f89f136374818db0d51fe36c499032cc2fcaf1421766b85999e3a48f)
closed_3_97)))
(br 109
closed_3_105
(br 107
closed_3_112
(br 105
closed_3_114
(br 103
closed_3_120
(br 101
closed_3_128
(br 99
(k 8 22 0x41c304dd0f643c4d86191a18a4188b92b2ac10644c850ff2bca7966172324bf2767282bd2718a2fc9d8b110e15e648ab90315e2854313b2063247f0b117e5485089795e256a78a7a96618568598d545c40c878c550c2fd332ac4ec6c88795314220c61a0e2fc5893e15e2846c9432dc186ab8d925c10a4ece518248c1222f93b2bca73a47d830440c8395e7482cc74a8626c7f8ab17e2c43fc5592b1662fca70ab1d22fc50a0e1fe4688592b29e41cb73dc1a27298649814e48d132162fce505796a0a11760696e1fc548578a1246538c317e40ce91c24783745990b2762ac2d651a2630c30c688c90374b91a22845f9171562cc839462d96f0945d97b1131ba2ac324b323e2fc62907214489ca08f25e899070d525e20c4bcc92bc5086498615a27c5795625e8d9d23848b)
closed_3_133))))))))))))
end Case3

namespace Case4
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 4 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 4 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 4 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 4 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 4 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_4_0 : ClosedState 4 238 (0x440000000000000000000000000010, 0x20000000000000000000000000000000004400000000000000000000000) :=
(br 88
(k 5 12 0x1411c23246c8fd06b8df2e4688b74e426c7097e20a505210d51469886c98229421ca9)
(k 8 22 0x678d1186234948708d91662dc6b93a0cb4c45d8d11c210d26c70a4a21c8286a8d117621c82a6a0cb4c4c28df16e3644ba5a5086892d1b24a48c8c90e131c7e92a192111284648df262438c31c25a826cab16e1b24695516a0d91fa444869362d444942344c10c90ea15e365310de5548c8638d524c3546f9421a24e8e10d5304b905a8b95242e464a5a2142d4d91a20b9364c14f41c2578a10c11422e541126668a08e1064956384a115e2523245c9b2182324708e63441be5c8c91a2385510d50c118e3846696e4184c4d51823644499633c910d50af2422748a9263043044ea4a1123553d1391aa27c7e97233c990c717e304708b908d23a3845ca621566c84689f23a9484f97630ca50af0d522c7086c90523a30c8307111a2245c8cf2cc35c618b928c2e48c8b3504364b52a43849489118244446470a421c24189716a1ae2ec688e12842cc8a841976464a51492e4ad))
set_option maxHeartbeats 8000000 in
private theorem closed_4_1 : ClosedState 4 238 (0x440000000000000000000000000010, 0x20000000000000000000000000000000004000000000000000000000000) :=
(br 94
(k 5 11 0x8c9411963044446b94213a2cd250af20a4653d0a32642cc9118e1664b4c9)
closed_4_0)
set_option maxHeartbeats 8000000 in
private theorem closed_4_2 : ClosedState 4 238 (0x440000000000000000000000000010, 0x20000000000000000000000000000000000000000000000000000000000) :=
(br 98
(k 6 16 0x172132458830be1a44b4988b123a518cb1a22623045c8fa196aa8459222a42045592a33c2dc494af21a468cd)
closed_4_1)
set_option maxHeartbeats 8000000 in
private theorem closed_4_3 : ClosedState 4 238 (0x401000000000000000000000000010, 0x20000000000000000000000000000050100401000000000000000000000) :=
(br 102
(k 5 10 0xc714e4949b04d89f19c4e9662522e45a92524c284598bf20c1e44e92218e588bb)
(k 8 21 0x559d21f46e8524d32b40fa4346e922149504ad3246a91d0c918234cb8856af2534749311ba588698c919e474810678872fc538b713d17e988538dd3242c4658bb19e324ad264212434b30cf30a5b8a7185192558a09761aa26c450b7474524ae90d1824846e884a3a5681887d08e374b12847386e8e915a17e2b425c690ab504750d51ba2fca09212847a96a1624e4558991823a45d45595517e4d4a11be16a6a8f523437c888ad16e0a12524e456a3a3e8911d2374848f52742ec499151662d44845988d16a9e85d96e2ac7a8dd2940911825b89f14e2d49b0678ea494a31d217e4181e460a4a2645a8df21a295310bf14a5051513117e1f4489454447a9120912828a8a11aa2c4678869924444c4648cb2d47a92a222196588dd11a21c5042a8e94f46783f42a8f222c748c14c4355390d513e598558989fa31c9494a39c22a7489f1622b4518f55241264e475224b9))
set_option maxHeartbeats 8000000 in
private theorem closed_4_4 : ClosedState 4 238 (0x401000000000000000000000000010, 0x20000000000000000000000000000050000401000000000000000000000) :=
(br 104
(k 5 11 0x3045d8c709b12a5588d1ba28c8885588924a37463a3a3d417e9c8ad22a304b9)
closed_4_3)
set_option maxHeartbeats 8000000 in
private theorem closed_4_5 : ClosedState 4 238 (0x401000000000000000000000000010, 0x20000000000000000000000000000050000400000000000000000000000) :=
(br 84
(k 6 14 0x8a8d52522823547e8dd324868489512725b88e8dd21a4549908b4f42dc6394a0dd19c52a4227a254748dd2c47a8b5)
closed_4_4)
set_option maxHeartbeats 8000000 in
private theorem closed_4_6 : ClosedState 4 238 (0x401000000000000000000000000010, 0x20000000000000000000000000000050000000000000000000000000000) :=
(br 94
(k 5 9 0x224424648ad3042b48488493e2e474a821251d2a083c8c12249ea6219a588d1)
closed_4_5)
set_option maxHeartbeats 8000000 in
private theorem closed_4_7 : ClosedState 4 238 (0x400001000000000000000000000010, 0x20000000000000000000000000000051150000000000000000000000000) :=
(br 92
(k 6 16 0x9690d1554c42ac970d5202518e90f521a3a49f0a91ba28c6aa520f21ac438e915228c9b22a4d41ea38db118e4c8748db29438c748db2724a49d0db136568fd)
(k 8 26 0xe912d1e620c39ca34c46a8314f50488ba212629421a64e4b51d21f43747197aaa842474ae215eae86aade38c8d0b315e39c9f05989f34c594af112808314910bd1f44048909b2844fa221464042d49f4344a4374f30ea2241ce8a94616a4b46aa7a4081f48721a20436c9f53431c6a90d1b61564d88a9ba3c8354508c5564598e921a26c26d3d1b61d2404af1ba5484f5091c62048890d1ba908262d89a6354718a70b51a69c9010db2bc4e4699ba2223e46d97a15e548c70db212908cf26421c468679221baa084494d18a3752d49410e698f51c61c68886ea424041d2698db27c26cd52c42c48a8d51c619e36c7496a1d26e8d32744943e48498a3a43e45d8cf1d234ca10e75341064387917633c9e93114288847962528374748f52f4196614548c51ba29cf528233c5a90e0d32147c8b52341ba5e88d19e2d4629024043d4b11111b61069091511e5285294116a2cc80a7a568fd))
set_option maxHeartbeats 8000000 in
private theorem closed_4_8 : ClosedState 4 238 (0x400000000000000000000000000010, 0x20000000000000000000000000000051151510000000000000000000000) :=
(br 84
(k 7 16 0xc33f4698e31093a4474a28db2d41ce568e931c6e838c909a637c809152640ea2d4d310931c454bb434375250dd07490a3d4b51b65286f8db27c18e494948d622a4d88b35419e374d31be2a29487a9b629a3e46e97662905)
(k 8 18 0xd30fd23a2ec8684a9450cb1c44e8dd3a41c633d091fa25c6e8e7284b51b603393d23a8c8db37c8a9aa0fd2d4828dd1d236c810df0fd18e3a46d96a374890559963a44f9010df1b62dcd50c7374869220d7106534d31be1aa8e8cf022cd53a47c8dd454928368cf2ec6d8424638da2245f84495633d1126415139c868d732c6f8e927a4042026f9151d26a9251ba52823225ca111238cdf22a1491665e4bb1ba39c618b523a445090fd1ae32c3750919e48826ca29a631c454912027483f41d94211d27a2440d4446d8749011f233cbb264ad02b4429a608f5246a9fa50821c528dd34c6f9320993f4811120a5132328d510233c21a27cd31ce598dd2441323e4d32340fe2ad093a41d27e89e8b31ba698e3254c5))
set_option maxHeartbeats 8000000 in
private theorem closed_4_9 : ClosedState 4 238 (0x400000000000000000000000000010, 0x20000000000000000000000000000051151500000000000000000000000) :=
(br 88
(k 8 20 0x5f9be0c521c5aa121d216a0fc4c8db26a2fcfd4c437c19c7e9a65283145a9564648284794a3f84248c8b53e41fa7194a1a61b4810b54c48b0d31be16a988891c648830cf915623d2106f98a5042846d8ad1765f8e71ae2d4970d328a46432c628e920230c48a62484a303a46d14a8886b0fa46434c951124d48e8aa87d1224c8ad24a8a824c508e729e61871a723a437c61a2236c6993a18e37c6d87e93a6a85c44c92511e314638e91ae428e71aa548dd)
closed_4_8)
set_option maxHeartbeats 8000000 in
private theorem closed_4_10 : ClosedState 4 238 (0x400000000000000000000000000010, 0x20000000000000000000000000000051151400000000000000000000000) :=
(br 92
(k 6 17 0x950ca464628b5444444949192849a8a90b11c62cc5594a26430c9d1d22b4fd05a8991f24144b9961ba2745a8cf1c6498a945417e27cdf11131d2d)
closed_4_9)
set_option maxHeartbeats 8000000 in
private theorem closed_4_11 : ClosedState 4 238 (0x400000000000000000000000000010, 0x20000000000000000000000000000051151000000000000000000000000) :=
(br 94
(k 7 16 0x15a2544448289513128c910b336c254518ad20a34c262699111c6489fa11119c69a2a0df284558551a61963f4912025a89286995636d2d0b91421861a65690526c6d9521b69a850871102404518848c71f228d110df2e49913a08516a6f909109454212be8e31364885c94951415a314d31f22d4618db28c5f47c9522124049d1ba588e9)
closed_4_10)
set_option maxHeartbeats 8000000 in
private theorem closed_4_12 : ClosedState 4 238 (0x400000000000000000000000000010, 0x20000000000000000000000000000051150000000000000000000000000) :=
(br 96
closed_4_7
closed_4_11)
set_option maxHeartbeats 8000000 in
private theorem closed_4_13 : ClosedState 4 238 (0x400000000000000000000000000010, 0x20000000000000000000000000000051140000000000000000000000000) :=
(br 100
(k 8 20 0x1fa21237c34d412d415a848ab0df2d4850b51a64e86f8b522c1722fcdf16a4b85e9091091ac9489294254455a5a0ad34c6f834cad1fa3545987326ca90df2442125a88493a1ce4886f8b551434ca92c43f5211d224a39c7c8e90f51f24b8989091aa4d87a85594226c1d48917a1ea4094e37c34c5b92915626ca78e955416e508bd43439c509521f25a4a088921a478848cf1ce9e8449412b23a4b509f10e20c718f51fa568448ad1365882dca12aa34c5e93a11235473932608a89311363d4dd)
closed_4_12)
set_option maxHeartbeats 8000000 in
private theorem closed_4_14 : ClosedState 4 238 (0x1000000010000000000000000000010, 0x20000000000000000000000000000400014001000000000000000000000) :=
(br 90
(k 6 18 0x4347492a52454447a221d2414889120bd32c9b09547425467a6a3746543794528c474748c730c35c868f51ba474a50d512637c4447e97a33ca109eaea668db1191267189e8a11ba464e1)
(k 8 20 0xe920210e35d0d14523a4a49a8872f44244346b93a3f49e92910d1d25e90a1d2204449011fa4648d0cb0cb26a828aa97923e6f9011b22225986d8d31ae27d1d0a74347092a1721b24643a8db17a5386f8bd2540fe37c4489b13e4a51121ca28a08c3474dd07e8cf25433c8520a32a4148d15528a3f4bd1ba384a10a725a37c5f8d30e9434a506c97e2046f9010fd2f412e8e8671ba35ca10dd1ae37d3d2b430ca08d31be0cb424a089941423a6e9051fa464868d329c7086b935294c10679c21ba44471a32182468224b321a38c5e8b94d42b48c8dd1c64c8ae88d1c25099a1fa2746684f8b320214cb693619a4586f8cd4d45e89502e4c337c8d111214254991191be608888c32b437ca539c2644d95122219a53856a122823847e909304d508e8b93f42f5111aa13e39cad1d22223a45690d1ea30d551091fa29c108d52641d2a886717e424b304689f37c4ca42384c7))
set_option maxHeartbeats 8000000 in
private theorem closed_4_15 : ClosedState 4 238 (0x1000000010000000000000000000010, 0x20000000000000000000000000000400014000000000000000000000000) :=
(br 84
(k 6 17 0xbc89b0ca22432ce90868f921c6c8cb1d222c951b62224053d047a222d45e90139c29c7a8e32228c9150cb14a36cbb0638962445d96617a6e905)
closed_4_14)
set_option maxHeartbeats 8000000 in
private theorem closed_4_16 : ClosedState 4 238 (0x1000000010000000000000000000010, 0x20000000000000000000000000000400010000000000000000000000000) :=
(br 98
(k 7 19 0x1aa578e71fa0ea354748d35443a4c70af18634c6312d11a31c3548920431c538e1254678748dd1c217a519661aa6b83684794914c52474aba12ab09821826687a8bd21a35ca90c138c1d2a88c12d43e46395a1aa1d4848cf1ae2f4718ad19a384a1)
closed_4_15)
set_option maxHeartbeats 8000000 in
private theorem closed_4_17 : ClosedState 4 238 (0x1000000010000000000000000000010, 0x20000000000000000000000000000400000000000000000000000000000) :=
(br 100
(k 6 14 0x2e4568569fa0de4b47e98a18e39d511d215e3d4599151c64687a9112024f49b19a20a32c4a9411f25a91d11d13e3f4629521ce6c921)
closed_4_16)
set_option maxHeartbeats 8000000 in
private theorem closed_4_18 : ClosedState 4 238 (0x1000000004000000000000000000010, 0x20000000000000000000000000000410000010000000000000000000000) :=
(br 82
(k 6 15 0x30c24c6d97a1a63548ca2a1ba908d90d31923346c915314314464c712a4046c91a17e9286e8e918a6f8639ae0491425788718e688638b72e224c688bb1b25c81ec8a8f216e969f21ce35c8491d1be464c1)
(k 8 23 0x618e91ba3340c93f46715e25a4c91916a1849098e0a29924649088f2649287389326cdb07118623a2e4474c31be1265a93e19226c73a024e86a87f1361ba65892911202254990e717e2dcc909916a469b213237c474c91aa414888b90b72ec4051916a454a909b23226416a31d414c4748264af1264c4d51312924047e992688408891d246455855a0a5643d44b86d1b2648968d91a246820d63146354688e91924d9151191925498a23a1044689319256427c8297211e35c910229892dc6f8b51a24f5310b510e2ac689051be4c9c60ab37c9693d22a354418689391c631c912822fc888e92021be1fc4d97218a6c8dd0db1ba32c5791d2641723c9520f219ce706297d1762446f8f234420873284bd05b97905e3a97119239c2921144d0f239c6497a2a42f447915344354a4896a261924689b20a629a618a464848951a218a344a91654044246897a17e4046888d18a414a11c637cc1))
set_option maxHeartbeats 8000000 in
private theorem closed_4_19 : ClosedState 4 238 (0x1000000000000000000000000000010, 0x20000000000000000000000000000414001555500000000000000000000) :=
(br 98
(k 8 18 0x578f51760af2ecb68d71e44b4e91a20e94d4378833645144d9920ea3546c86a8971fa1b4718d916e4c4c90ab1f24185788722a7490a0fe2346783a8e94945d9291294b48c89488d1c63549092e4484b42cc8929a16e469313240ab2344495e748bb2b2408348e718629c698b32aa564354e91764e8968968c9176688748fd4a4928748d51fa4145d8968932dc8122a33c1924e8d51ea2349c9b24882dcd51054d4868748d556c0f26a8d121a4948d1061aa948f90ab32495046a4a3a4828e324218629c73a9a4e4cd)
(k 8 19 0x1323d4c919e37c3f4d12142ac618af1b233c928e918e35c8d08e8d313e18e5b88d324688fd19e4a85246596e2bc74895242242464d116634c19617e6788691240525092a3a8c8e91a22cc5546b9926c8f527436434c7e9351b226a4851927415e248750752749484a49d262469a21d24582746396e30c558a70b3344891251924a46c8d12543d4558af12a36499354274948bf2621bc1ce35c8e9010932cc9d1120e22246d8f20bf20a4a49d1224283c8bb625251311762cc8d09297e4a47a8bb19e234c30c31aa594388e721a9a87a8cf10d1ea409323e44a41aa599552623a4678db4944a48d0a31c6364992542146c8e7344cd))
set_option maxHeartbeats 8000000 in
private theorem closed_4_20 : ClosedState 4 238 (0x1000000000000000000000000000010, 0x20000000000000000000000000000414000555500000000000000000000) :=
(br 96
(k 7 20 0x689ea24c1d45f91209316630c7493a34c344cd0d71d26290219a27c689aa21a30c8484950d414738d50e93146890a14e34c808d524a3a41aa49a721d236c82a524a81d2628d520a3448523419e2dc8c9022243a851a0a2342ccd509f13533c7a8d52547909a90d17e4a8828b721418a6b8b3234314539aa5788090932430c649c60688c329c9890a19e578969ea38c990e70b321a4e859912658df)
closed_4_19)
set_option maxHeartbeats 8000000 in
private theorem closed_4_21 : ClosedState 4 238 (0x1000000000000000000000000000010, 0x20000000000000000000000000000414000155500000000000000000000) :=
(br 94
(k 8 21 0x1363047e8d10692b213664afa18a26c689260c93a44e4649a23e45986f9ea19239c5d98a1faa291a21a3f44b86d8c54c438cac8bf1d2968304749a21346f8e729c4393d0a71463152925424c648e927a14e3452d0fd2cc324e323a48414e524c11d23f4228c50832540d274324348d10e7304d30748cd2745844192a204344931a66a83f4c51392ca68868a1a0a721a3d4c12122727e868a8a18a6a92a18a3548690909538c6891a18a09c3a93a3c8678c50b308a468668d51664d8c912d3443a4fd0fd3e43046a8cf166848668c92128e90a1ce3148e8628ea3344390d0751761249c9be09c344d524437c9a98e18e4f4948599092263a49d09523a354811226583345f88329c4d4aca421a65453928a1a229ca291d4b425453915444990d526a21c7c84ea024746890d09527cd9)
closed_4_20)
set_option maxHeartbeats 8000000 in
private theorem closed_4_22 : ClosedState 4 238 (0x1000000000000000000000000000010, 0x20000000000000000000000000000414000055500000000000000000000) :=
(br 92
(k 8 20 0x1153244c8969b618a22c6396e20a3143691524236ccf0db192314f50c922a314df0649f24343c8c708d13a7490a1f2404cd08b082a5a468649ea3349f07498a33438c851be5586d8830d73a44586b93e3e4c10fd0ca19e4287399a454d113d13236c889860ea35c6f88519a344a305b9591ae234cf06f9961bc9f0ab314648888b71be325150df3e4324d1254624a89191a2314468a70a7504739b215e4f49886887f4e4808a28c53a437c7494e13a32ca28a71c64c8748a7364bd)
closed_4_21)
set_option maxHeartbeats 8000000 in
private theorem closed_4_23 : ClosedState 4 238 (0x1000000000000000000000000000010, 0x20000000000000000000000000000414000015500000000000000000000) :=
(br 90
(k 8 21 0x7e8a71f219298871a4a4143d46b99eba83a46d1a223c66aa20cf5d445972093434524b71ea3a4648df30438cc31b619a3a44094d0868ce48875112454cb12922a4d4409191f2404bf0c723a4143046f8c74342ccc92024f87a91122a3e46d93236422233d4907511432cc91f22228c8538e721a414b91d20931ce33c6481a6c8db27431c888bf0499a2445351751826786093e39c3f46791d196254388f52746c8e92020bf4346c8e31d236c992f437c3694d19a27c3a4bd1b227a3a48293a264d5)
closed_4_22)
set_option maxHeartbeats 8000000 in
private theorem closed_4_24 : ClosedState 4 238 (0x100000000000000000000000000050, 0x20000000000000000000000000001405040505150000000000000000000) :=
(br 98
(k 6 18 0x848af16a4443e4478c32824c4599621ce4b45a841a7a2c4c10a334411e729922aa25a368b528228c89058a2a3047c9290e55349510935428ca50d31ca15e3d4c12524884b4e518e40863a021ea2fce1)
(k 8 18 0x484719ce2a24146d94a14a3e86b87d23a3a8c71126082144894a09f39c5a4a521a608a324268833cc1242648888c90cf122738a52c41363690111e18e29c8c9014b43049494518e9e96a2124545a8c91a2162579aa19212e678b31b61622dc4b4b50fa638e114614e23c708a534c2d4d11aa4a86489b03e8cf11e28cc917e344891aa29a2bcb50bf21a3242d4a2996528608c91a229a5a92a136294988bf2c41f26493d1562c4608d517e4946890d244e505f4e5294254c118e4143047290d2443943e8cf14a588e112d3242c4618bf0b12bc4f8bb14a6a90218e4a4a88f91461f2608e50c74643949c9a22123947191909527a3e45398e5a86892918631cd511d1ce708544c71ca214488a315e15e608598b7204c910936c8d))
set_option maxHeartbeats 8000000 in
private theorem closed_4_25 : ClosedState 4 238 (0x100000000000000000000000000050, 0x20000000000000000000000000001405040505140000000000000000000) :=
(br 76
(k 6 12 0x17e638af1f26a86399222236c7c8bb15e5a8458b5314688648d118a4f45292112d2d44b48d394424638e515e5882c4e50bf2eccf)
closed_4_24)
set_option maxHeartbeats 8000000 in
private theorem closed_4_26 : ClosedState 4 238 (0x100000000000000000000000000050, 0x20000000000000000000000000001404040505140000000000000000000) :=
(br 108
(k 7 16 0x628d51020f5186529251462d4588d51f42c4a08b52323d46d0b312a4645a8b118aa685a8e51ce3153d0a518611e9a93113e354728c71ea4684c48a89b1bc4f94d2241a24a5051ca2ac468c51aa3d4910558d75742d49f0c723499)
closed_4_25)
set_option maxHeartbeats 8000000 in
private theorem closed_4_27 : ClosedState 4 238 (0x100000000000000000000000000050, 0x20000000000000000000000000001404040505100000000000000000000) :=
(br 78
(k 6 14 0x32c494e516a24a39c3e4b531c5147384f8d52d52904da0a3247c858a2a434949821ce29a5a8d11825d86ca0234c5187387d1111c61f4b50e5504648d331434ce1)
closed_4_26)
set_option maxHeartbeats 8000000 in
private theorem closed_4_28 : ClosedState 4 238 (0x100000000000000000000000000050, 0x20000000000000000000000000001400040505100000000000000000000) :=
(br 110
(k 6 16 0xa294118a24c4b49514e17e2bc648c524a728a30b12824f49c93118a6c8608c918a488608d90c918a4288e9224e48d0e525a4c8364e51462026093a15906622c452d4708d5)
closed_4_27)
set_option maxHeartbeats 8000000 in
private theorem closed_4_29 : ClosedState 4 238 (0x100000000000000000000000000050, 0x20000000000000000000000000001400000505100000000000000000000) :=
(br 102
(k 7 16 0x688b70bb17ea085589544418a4089512e274e108d23a10e9289719e18a5596624a424708c5294274688c514a33c344ab0a518e5d93238c4a49287c936384c909714a274708f918a4785287d156244484968951924c88d1c26a85b862996384679ba25a34c908911f231c5196a24a504559151762d4d9)
closed_4_28)
set_option maxHeartbeats 8000000 in
private theorem closed_4_30 : ClosedState 4 238 (0x100000000000000000000000000050, 0x20000000000000000000000000001400000105100000000000000000000) :=
(br 94
(k 8 24 0xbb10f1448c9391ca4b48e85590a23a5049293122424c970e511e6e86692d1124e4428973242421a46a8c21aa3a84358d26225c891861c25f8c520416e1dc9e949334728c1146468608cd0bb24c478970bb232729392946d8ae85b8ab3349c92a19a2ec4489712a6583695d1ca2149c9620c93943948b1764c819c2e8c91c6458a289b304335591462ec4d4968e65a81caa2883444708e71f22ec5a88d0454743245aa4a36c394b11464e84b4454144e4a092114a2d4ac8b719a25c374a2a6236cd9)
closed_4_29)
set_option maxHeartbeats 8000000 in
private theorem closed_4_31 : ClosedState 4 238 (0x100000000000000000000000000050, 0x20000000000000000000000000001400000105000000000000000000000) :=
(br 80
(k 7 20 0x12519241461962354908cca5a4741bc4a9491c62bcb51c26388a8a517e39c2c4d121a6988689513e1a2424e708d0fa2fc6998e2d413aae99912a344d70cf16a5798211a424a09492ba2748e8a512a34425468982126344b30892d46a8e133414a5d8cd08d2fc4346aa5a2dc354b50c917e294b139418226c8c9ae354698848bb2d44251509d3347a8e5364364728b716a1ca579ba14927a668335652ba6084f9253941ccb51ba414bd)
closed_4_30)
set_option maxHeartbeats 8000000 in
private theorem closed_4_32 : ClosedState 4 238 (0x100000000000000000000000000050, 0x20000000000000000000000000001400000005000000000000000000000) :=
(br 92
(k 8 26 0x36418a498d91ce9485aa22129364608e50c12d47ca7a16a3846e9764e43645d8f51f2538c90e1146a28a08f90d9234ab05718a2ec4d88d0b71769e8cb2044a45b88326a324468e131c31c668e52fc11c4445f8e726c454718d9234544c90c73025b8e12842448e8a32426d86391d1ca404d310118e24c4a46391a38c6545b93e4c4649ae202504468b314e26a458c513e374709aa2124047c84091d28a8a8e51ba414648e12641b64d8f91ea16a4687a91e1ca34cd5063ada274c11c24a86992518e4844c935434234a684889727c5f9620e521435cd928a4e4bd)
closed_4_31)
set_option maxHeartbeats 8000000 in
private theorem closed_4_33 : ClosedState 4 238 (0x40000000000000000000000000050, 0x20000000000000000000000000001500550510500000000000000000000) :=
(br 90
(k 7 15 0x24a37c4889293121a8887108d11e26c4f871a8a37cc11491b2564539c20d9384449021c230c608e31765686c8cb21a54822c5b996384468c511e33c1f4a28c51fa6092a1c227c4a8ad15624505073a8a2247c8dd0bb33c3d46f9824c901)
(k 8 21 0xa71c230c2ac30d3525224c851112044d4888972523e8db1f2126468828e72549c87c87a8f930430cbf0c31b64c4cb1ae2fa2ac57905434519520931ea4d4c113a414408f937430c379351b63843d46e8650ea16eba9c93624e4a90cf1ea374c10c11964a832c9d125222548a31f45f470895204304659122222220c94d1ba4148b0c1234d90f90f94441f2548c11d48088e8dd186408229b22023641e8af29c2dc9c86513a708364c11464698a1523846e85b89b13e1ba538df30439c548dd1b6628cf1ae4887189b1963848290d08898635c6e94e1ea3046b976222578d91464c873829c4924a37d191f21f2638448a30e14d47c98a4345f45f46910238c5794532c44471a0a0ca1c2469051ba1c255a421c239c6e9b20e1124be8e71c6242828dd264ad))
set_option maxHeartbeats 8000000 in
private theorem closed_4_34 : ClosedState 4 238 (0x40000000000000000000000000050, 0x20000000000000000000000000001500550410500000000000000000000) :=
(br 92
(k 7 16 0x1c6608fd0739c23e5190e3404304929b21ce3a8292949823154d05790a2a43e91920c29a274fb0eaa08708709863749e8968751b255a3a12d1b2709411be4046e9020d93050513d1b620c6c95a2523e45f8e145428c578df09f35c3f44f9861ba384c70912b499)
closed_4_33)
set_option maxHeartbeats 8000000 in
private theorem closed_4_35 : ClosedState 4 238 (0x40000000000000000000000000050, 0x20000000000000000000000000001500550010500000000000000000000) :=
(br 94
(k 7 14 0x2022e49c890919144384198b31c61c27389b23411e709610b72042dc9b0d94d46597e1ce2bc9903991111a8e92d2442b46d8b935c2cc6c8a33742e4be85ca0a30421ccb0cb24c6e86c8c32bc970cb2021523e48b1761c236490aaa12e3e541101524b5)
closed_4_34)
set_option maxHeartbeats 8000000 in
private theorem closed_4_36 : ClosedState 4 238 (0x40000000000000000000000000050, 0x20000000000000000000000000001500550010400000000000000000000) :=
(br 80
(k 7 13 0x628dd0db2347a8628df1827c85a8c51721ba3d4c11b24c81528690126c56880a5a2829289296a658608b522a32c2e53135c24a629053840ab5b4c10c51c292886a225f835c910d216eca89718a2fc7a8b91ba1723d4db101384bd)
closed_4_35)
set_option maxHeartbeats 8000000 in
private theorem closed_4_37 : ClosedState 4 238 (0x40000000000000000000000000050, 0x20000000000000000000000000001500550010000000000000000000000) :=
(br 82
(k 7 19 0x4532c8a9ce2f46b8114639c62f47394217a6d8658718d7222608db4643046b8db4341ae4c8c311910a60976122434809660bd1827188319e32c454719324848c8b32b44a4dd0c3142222568b31ea35c6e9b21ae196598e31b21f28c87c8c33049510513a404a68bb17e1168a8b32e4304468bb1ce708a3)
closed_4_36)
set_option maxHeartbeats 8000000 in
private theorem closed_4_38 : ClosedState 4 238 (0x40000000000000000000000000050, 0x20000000000000000000000000001500550000000000000000000000000) :=
(br 88
(k 7 19 0x20a3e46f86e9290e129cb0880a925e85192d1fa3e4c509315e39c6c96e1253846e97e20a2f42dcbf1ea4285f8d71ba9086b8a316636c4d85b9b21c62ad1d105484b913916e1ba5d88296a2fc9d0db204314738db1c28a83f87394e2444089a9f21c25b95a1b239c948bf25a8687092916a4748689ca421ba35cb92942b45b91521a20a6c8828c538437ca50e120a5a91d0df2f4a1)
closed_4_37)
set_option maxHeartbeats 8000000 in
private theorem closed_4_39 : ClosedState 4 238 (0x40000000000000000000000000050, 0x20000000000000000000000000001500540000000000000000000000000) :=
(br 100
(k 8 21 0xa11767e93504ba222ecc50c11667085d8af16627c484a54641823f4619c23748107098232c850b314a28428485135264d907e92d1765148921a4f45084486532c7c8d924c1b2658389823f44090d1c6488658c11f2364244458831144085f9c25483848c9822aa659564e42cc679a92aa166618e10cb3d4538f913e5a86e8a10dd23a608810f53644d4909863148d0608a939c4f88d1f228c98870a321c26287098e4a82d4c11fa4e4b10619fa4e4b9)
closed_4_38)
set_option maxHeartbeats 8000000 in
private theorem closed_4_40 : ClosedState 4 238 (0x40000000000000000000000000050, 0x20000000000000000000000000001500500000000000000000000000000) :=
(br 102
(k 7 16 0x23a4145c8578912cc4045ca922322a49b1011ae4a42bcb92ac3044082dc91182289960e7304448889222e48097a0bf1ae6085e8c5444a10bf1121125689d18a16e538a13841110e4c3119214708b92641c2928991ce434638d72624a44c5352c416647470931304c91f21564346d8391322da264408bd21450871aaa384a5)
closed_4_39)
set_option maxHeartbeats 8000000 in
private theorem closed_4_41 : ClosedState 4 238 (0x10000000000000000000000000050, 0x20000000000000000000000000001540054440000000000000000000000) :=
(br 82
(k 6 13 0x32c414659b236c3189d0ad0ad4245c8cf1b694838cd30cf3f4968db4941026c8cf1c62b44a9821111ba5486d10223421c368d92b42b4b32ec35c578bb0d74347386c92d29c6e8d52c4688a3)
(k 8 18 0x13e2cc7e8dd0949828488690914e3e4a28db2b42b44687392a3547e9092c44444a458a12688588e70e7234568dd2ec13227c948972b4588698569664846d8b123468a5a1621ae4a8d516617229c828b11aa7e9211ba4249d07a87925a2346a9be19635c8e8cf34c27c5d8af23a33c5b8fd1ae608b091116622c809721662526f9090cf1ae9093a26ca90434952c45d8d50911822c4619661be2c4439052e42748ca6a1aa4686a8e32b44345388b17635ca91ce6c835c588589c61624a87a8b112a38d510ad1764e8474f51ba2b44e8d520a549820ad5e49a86a90d2c4374d134c0b9414c12221866a9090c3234568e7364851461ae2dc5483488918634495068a0a4288d23a092494ad10d2743642e45b9523447e9aa2126e9020b93f43547e8d7364254d306793d19c968bf1ae548849712224746d8d72b4588e70679011622cd09494a1))
set_option maxHeartbeats 8000000 in
private theorem closed_4_42 : ClosedState 4 238 (0x10000000000000000000000000050, 0x20000000000000000000000000001540054400000000000000000000000) :=
(br 90
(k 6 15 0x4aa52544269f21ce9085d8b90c14a4930dd29c17e5b94914e3744a9621f22043e5292943f46e8991aa23c569352724e8538e31ea6c8598b113a4645f8d91ae1c6569421ce1ac509351b254901)
closed_4_41)
set_option maxHeartbeats 8000000 in
private theorem closed_4_43 : ClosedState 4 238 (0x10000000000000000000000000050, 0x20000000000000000000000000001540054000000000000000000000000) :=
(br 94
(k 7 16 0x4647c85f8ab15e2b4fd16a34c544428b50dd3d42dc5a93e16e4da4216a5644f8428c1484489551f2a484a8b91263744245da7a4b4b11251fa2bcaa91d0f927c589524041522cc478952927ea6a13e21c558bb1864044a4fd1012329a9b20e724436469a7a1be588bb1b61ea5486d94e4e8524a28c255426884a525646c8db0e7274a5)
closed_4_42)
set_option maxHeartbeats 8000000 in
private theorem closed_4_44 : ClosedState 4 238 (0x10000000000000000000000000050, 0x20000000000000000000000000001540050000000000000000000000000) :=
(br 98
(k 6 17 0x1ae29c618e73645143c845a0a694a09820d53644986f17e3f84845d0d91724096d2924048d0908f928a6c8c129427ca11a21964144c8a288d30495024c94892494c11b2578a30c1146544364972aa5a82987b14a588dd)
closed_4_43)
set_option maxHeartbeats 8000000 in
private theorem closed_4_45 : ClosedState 4 238 (0x10000000000000000000000000050, 0x20000000000000000000000000001540040000000000000000000000000) :=
(br 100
(k 7 19 0x26a4746292924a2222dca68c12f4274850bd18629c6896a16e34c9a8c50d32f49513d2823445989520a304a90c11ae2d4ab05f092344a527224a2d442867146364ad1ce0ad3f4b90d71be2945b8d31ce314a111d0b537c365751ce468dd)
closed_4_44)
set_option maxHeartbeats 8000000 in
private theorem closed_4_46 : ClosedState 4 238 (0x10000000000000000000000000050, 0x20000000000000000000000000001540000000000000000000000000000) :=
(br 102
(k 7 20 0x12514a254a49b629c404319521ba295211c60f9184bd1821ba36c718a53442fc4d95b0c617a26c950ad36c4b45e9012a4688e3224204808609112025e8e30a72a4848d12742c24e97921a38cd5080956434549210bb282568e33642a4688db14a364a10a929a2f46a8a11363e4689620975e47c9011b25a88c8d11125244a8e3272364c5)
closed_4_45)
set_option maxHeartbeats 8000000 in
private theorem closed_4_47 : ClosedState 4 238 (0x4000000000000000000000000050, 0x20000000000000000000000000001550000450400000000000000000000) :=
(br 80
(k 6 14 0x1010fd1923e46895a1b65446b952182848648f918a9887ea221f28684688712a3348289319233c34c9f2cc35c738d518a5c8354fd4b43046990d1522bd25)
(k 8 21 0x3c94e35c4f8a30d30c71a64c8c32b46d87c8db33439c498db30437c7a8f923430c6d8678db29c948f91464e84f89d14e4b4c50518d6434638c10c122c38c4f8c750431494a625c84345c9be39c4e4f93241c65689d2021ce404c10d92e439d1d10133437c9f18a11a2646f8c5324679221c61f2968a30e71f2454b919e1c62b4969be15e6282c86b0fa4e4578c5444890719320f93646da7a18a3648a8f927227cc90c918e3d45c91d2ac36cac8a30e74c48d0a711a3e5290d92824a49d2121fa4e44d8bf19a869052a44244e49b0c9112889510af1929886398225a544a9494274568428d938c3e4b30e74743645f9192023d48d0d910e31c428f52024c88a8b91662dc4a49f5244048686091a2fc7c92218e32c33525152474890f51c6649a21ea34c569151be1823244ca5a1513f4849721fa8687188b136549aa056892544678cd1924942b48937c81))
set_option maxHeartbeats 8000000 in
private theorem closed_4_48 : ClosedState 4 238 (0x4000000000000000000000000050, 0x20000000000000000000000000001550000450000000000000000000000) :=
(br 82
(k 6 14 0x3e4649fa1fa44438ca1192244af0a899639c6b8c3364314a386715a30c669290e3474d30d52123f49493a1b2574a89721be3545c8bf2a45186686695a28d25)
closed_4_47)
set_option maxHeartbeats 8000000 in
private theorem closed_4_49 : ClosedState 4 238 (0x4000000000000000000000000050, 0x20000000000000000000000000001550000440000000000000000000000) :=
(br 88
(k 7 24 0x790fe5148e8c5124718b714a43425cc90d92e42226f86d1b25149891613122c248f91924881143c9be24c8090d1b2968499291724047c8813341927e896982494a90d91ea1fa549a20cd6546b8b90ee32c37c66a5223435c9494a33c9d023ae21a24a8bf0df0d69a8e720a20a5c86598a4c8254738e350c3b91d12d3143f4b320a9e8a48cb2026a93906a8c91a26f868893334628718d92bca1)
closed_4_48)
set_option maxHeartbeats 8000000 in
private theorem closed_4_50 : ClosedState 4 238 (0x4000000000000000000000000050, 0x20000000000000000000000000001550000400000000000000000000000) :=
(br 90
(k 6 14 0x444df0d11024e8619124342fc488c32627c83e4ad18232cd90d121a2ac6c8b32a432c564489562dd350cb0cb182285650a09fa38c1717e2229a9624e42bc508b118222c688cb3541e42293919a528db)
closed_4_49)
set_option maxHeartbeats 8000000 in
private theorem closed_4_51 : ClosedState 4 238 (0x4000000000000000000000000050, 0x20000000000000000000000000001550000000000000000000000000000) :=
(br 94
(k 6 10 0x28cd938c1b66389128a4e4e70d910618298909272548638d91a6444424b3272564b50f92125086c8a118a354b1)
closed_4_50)
set_option maxHeartbeats 8000000 in
private theorem closed_4_52 : ClosedState 4 238 (0x80000000000000000000000000050, 0x20000000000000000000000000001554100110000000000000000000000) :=
(br 84
(k 7 19 0x4545787910629a2bcc917e2ec4f889262414c10c90c94f4be91d32c1824749688331c809111a65684c46393d444578c11924247c99a14a2f4658cd3f4518909352521664a8c914a15a27d113542225d8bd09231c5446498a404b5)
(k 8 21 0x13e3144b93118e13e1a4698f912617e5b93a05b8ea35d3518e38c950bf1c65a9820e312a608cd0cb4a46781d4cb314910454750d2414c111538cad2020e30e3254569821c60e25d92236cbd0cf1f221a38cb52021b61769898a20238cad0fd4742422e8952025e932092a2a718910bd13237cc10c716a37c568e332c6d9120cb202434b51862fc57886929222304718db2b431cb38669265b8668c7234182848cd29c26c4555128a334bd0f915e4d45e8cf2446299228c2543145fa020c536c990d712a314c12521a66586f91219a304c93540d32f4fd1aa1a62327c88c9923144c8d51be6086aa3a18e2444e87c98221a848d52b482822464a324c4629090832eccd109176404b509098e35c6f90913a2cc5688496a4046a96e5088e8ad0bf31c2dc951763f42dc6590935434c638cf20222c4052d324304638fd15e6282ec4a982828464c11222745b8fd1154248297a1fa43434ccb1924046b96a28ca5))
set_option maxHeartbeats 8000000 in
private theorem closed_4_53 : ClosedState 4 238 (0x80000000000000000000000000050, 0x20000000000000000000000000001554100100000000000000000000000) :=
(br 88
(k 7 17 0xab23218a354df13d0ae29ccd0cd23427c6690a19a222558659aa2a227c3794d304a912d3e426c6b929202908668e30cb16a1864a9821b64b84a9aa4c84d8cb0d71366a8b32748683b8cb1524646492945437c4547e92a40437c59a6a5e8628e317a2146384d93a186608c91aa568254fd16a4845b8c919a5089096912632c8086f9aa19230cc50c53e4a5)
closed_4_52)
set_option maxHeartbeats 8000000 in
private theorem closed_4_54 : ClosedState 4 238 (0x80000000000000000000000000050, 0x20000000000000000000000000001554100000000000000000000000000) :=
(br 92
(k 7 17 0x3a8698628b2224e306f0bb1824c88d17e1766a8c91c64f86f9111761a48ca5208d424db16733a534a190d2024a86f8d31b628cbd09517a404a504a9be3347190117a5884350910937c3046f97617e294b52843f45f9111661be5d8a30d51769687190127c34c9c8bb2d4a9)
closed_4_53)
set_option maxHeartbeats 8000000 in
private theorem closed_4_55 : ClosedState 4 238 (0x80000000000000000000000000050, 0x20000000000000000000000000001554000000000000000000000000000) :=
(br 104
(k 7 19 0x17e32c528d717a2bc2fd3127205296e578950b71824a48f0752f44a45a93e8486489f1964e45f90d4541966396214e2f42cd151464249d18a17a1a43a8d30f627c444b11466682925a885172244459291465b91a2224388889699a5d44e8a326415631cc124a16e84942262474d5)
closed_4_54)
set_option maxHeartbeats 8000000 in
private theorem closed_4_56 : ClosedState 4 238 (0x20000000000000000000000000050, 0x200000000000000000000000000015d4004100000000000000000000000) :=
(br 90
(k 6 16 0x33c6888688f0d14b5091fa25224a6990d1fa2f4951351623443a8953641aa2f4b71a64642c50d2749c823d2526a908679320914948ca3a36c3049090123a8a8684931622ec8e88692a404a1060ada3446a86ca62474ad)
(k 8 19 0x262328a720a548d1119264449aa2122448290a0af3546b8609a24682f89f28237c6786c9ae1a28c92a2420db3651d152464a28d11a64e84b46f8cf304638639b211a5f9050b32626894207d2dc4288d12a2846f9311a61be6085587d13a33cd12c43046f8691861f4234524a165424a6f8d918e8e81c4fd1b29897a27a2c46b8ab0d94d41a66a89519e5b8848d510a608a6976454304bf0611161f4548d12f4242494d522a16e484bd234519920c9202609112721825f9050ab1a2234608bf2dc454df1251223f4579112526a8324c71aa8c821c9c956464648c70fd47437ca12f4a50a11b21622f45ba3a3443446fa820cb14e608a31be364a508512228c5d8b135c0ce6c8bb146558608c70da214688a9146648d50bf1223446b8d5274474588d51a224298905264ad))
set_option maxHeartbeats 8000000 in
private theorem closed_4_57 : ClosedState 4 238 (0x20000000000000000000000000050, 0x200000000000000000000000000015d4004000000000000000000000000) :=
(br 92
(k 7 16 0xa28db1566a84f52d41411a968c12b42b4829012941fa6a91d101294a108a9fa2fc9685d20a5e8568a10fd2f49d0bd1522ac4b8d3504354284df20a34c951151ae4244248a8d12bd490658a137c6b8850fd2bc3f4bb2c416e8a9093244643786f91d264529311b62a4b5)
closed_4_56)
set_option maxHeartbeats 8000000 in
private theorem closed_4_58 : ClosedState 4 238 (0x20000000000000000000000000050, 0x200000000000000000000000000015d4000000000000000000000000000) :=
(br 98
(k 7 16 0x4945b43889342434d310d932431c4b9211091922a5552842b45249914282835d092c434cd10550cb1b4428a918213e3249d17a5c86a8ad18e1825f8b720a212588d12725282f4b92da17a5b831d5d294504a2a923643644b992468548b91a64e49514918e2dc6990d17e5a8c3)
closed_4_57)
set_option maxHeartbeats 8000000 in
private theorem closed_4_59 : ClosedState 4 238 (0x50, 0x200000000000000000000000000015f4000141400000000000000000000) :=
(br 94
(k 7 14 0xd927230c28c619291324588c97623a2b4948d520a46469a621a21c4568c318a2324a9621623448493a1aa33c6891d0d52ac474cd0d116e2ad0524434c8e8d7232225110a887b4742b496a8a18a4150906b93a28c9119a6484646998a354354d11ae19a35c498d3254598688c92b4324698b3494a1)
(k 8 17 0x1a619e644689153243244d9b223a454828648bf20a6a85f8ab3644c484919334688908a33149905f85f95a424689b635c314d516e14e2dcc921a488568d90fa4d49c94d0af4f43249892213e23c63945192668858430da4c8409853224f4538ab1b66a96224a4e4948b10b31622ecad0d10973146c8ad4b4558588ab3548906a8479924986a95e15a4548c9051aa6c91a1961411325590115e234699a235c1a6689191b6588968b120a34cc50cf19a30cd52542b49286d92e28c344b106286d6642b9251aa1b6538d12fc26c2dcc915a354d702c4450f26c864996264c31a64e83c8c711532c6886b8c71a64646895a1b60f288891212598688c31ae5d81a2a89aa4146c95625236c9086998a364af11513a414558b3494a1))
set_option maxHeartbeats 8000000 in
private theorem closed_4_60 : ClosedState 4 238 (0x50, 0x200000000000000000000000000015f4000141000000000000000000000) :=
(br 82
(k 7 16 0x5089899a474db17a48484864889444192909292121426d98a0989452b44486936c698cb43425c324c519a588539051162cc658ab1622f4d90d92122cc9a850a920a1194ab12a33cd50c519e2fd2514918a35c3652521a4e8a3)
closed_4_59)
set_option maxHeartbeats 8000000 in
private theorem closed_4_61 : ClosedState 4 238 (0x50, 0x200000000000000000000000000015f4000140000000000000000000000) :=
(br 84
(k 6 15 0x1aa0ad1bc6a99216e5948c8c917a32c9ca3a1aa3446491a1b62cc888948fa1aa349420951aa688bd1b2988468d9192528345311924886d91123266905)
closed_4_60)
set_option maxHeartbeats 8000000 in
private theorem closed_4_62 : ClosedState 4 238 (0x50, 0x200000000000000000000000000015f4000100000000000000000000000) :=
(br 90
(k 6 14 0x1a230c5f9353542a468939176678678d52ac94828cd11764a4658ad156354891491462cc4d4ab1765e88a92a1aa4649086a9665085092515652901)
closed_4_61)
set_option maxHeartbeats 8000000 in
private theorem closed_4_63 : ClosedState 4 238 (0x50, 0x200000000000000000000000000015f4000000000000000000000000000) :=
(br 92
(k 7 19 0x8c88c92a4449081c4be97a32d5109897a2bc6482c5b932c868bb224264a298a0bd23a988b714e23a569b20b121a658531aa23d3d0d11b24651510d1aa464468af07d1aa558668d521a4f8bb4a41aa2cc358f217c354d91292328a8bb28432c569211564a46c94a1192f45989927a3245285e9621665b90d0c9314324d12124e9390cb27a4646c89d18a2222f4a11663349c9521422bc324cb1464c4b5)
closed_4_62)
set_option maxHeartbeats 8000000 in
private theorem closed_4_64 : ClosedState 4 238 (0x50, 0x200000000000000000000000000015d4000000000000000000000000000) :=
(br 113
closed_4_58
closed_4_63)
set_option maxHeartbeats 8000000 in
private theorem closed_4_65 : ClosedState 4 238 (0x101000000000000000000000000010, 0x20000000000000000000000000001404000000000000000000000000040) :=
(br 80
(k 6 16 0x23416a2cd0522a4946f1aa16e2d47f0d718636c698bb24a1aa5a860a524f8618b723c568cd1051aa3349d0d518e464698b92c4728f5)
(k 8 22 0x2948c8f50e731416a4289510214a464828b51b458aba0b9162828d518a16a9285b9ca39c7d08c94a2925a8254493444845b8fa186628b123c3045c8c523239c348db0c51ce354729021022e47d09294a354b50b51ea588a88ab1764445894116a4293e0d1136828d529a2dc5d82fa8a18626d311b616e35ca29725e84d8d712114a5e88f2a45144d81d4452d42c43ea0a16a5b8e71a64e87284147d2aa504368b52623f84b8b52742ec988e716a4f83444da0a2d49a8db2f4990e70b91ae39c7d11e18e3147f0cb28a4a4628b92624f8738d3274910b51ae29439c6b93a16e4c46a8e512e5e8354559162dc73a7a23c89051a0a0b94148493e3142f46ba6a4c42944089510e4d4a698616235443a2a16a688539ca39c8d0a294d34c6088a8d527c2ac638b529c7a8bd109274548e51a25683444d9110bd5b431cab19c4e88d1ea2d426c73921224cd))
set_option maxHeartbeats 8000000 in
private theorem closed_4_66 : ClosedState 4 238 (0x100040000000000000000000000010, 0x20000000000000000000000000001405000000100000000000000000040) :=
(br 90
(k 5 11 0xf919c698d10e33845d83d5092a43846a9322442f43a8b91324a4cb0d113e384a5)
(k 8 23 0x3242b50909d13e2e48485c8bb28c2f47ca624741ea4095a1ce38cc926c2ec8e95d1c67085849b1922ac968578871365f8e11c62b499032cbd26c2e455932454708e31a64a8bc8c70b94f44549d2dc2e43944ea4a598394d30d22ca2224e9323245b94a047ad2324b709d0a23255d1c2488728308752da9489d2c21923545f98e3847c91a17e574928bb1ca23a4849d09d1462ecb31c62b4709a207295634c6590a31c3695d15e06d13238c612122e49b1c21c22ac5c94128c38491111294c502cc5290a288419291f25b55505518a3945e8e117e3e49b0bf1094f47c91a32411a429391ce5152d0e71c634c953043944e9550ca5041c2354678925783a8e523409d1cccb29431c728cf2e433c988e12f43447289d304719521462cc3d8c10fa24490925064a42494548a317e2cd410af0b72f44e89538428cc508510e394739a238c89))
set_option maxHeartbeats 8000000 in
private theorem closed_4_67 : ClosedState 4 238 (0x100040000000000000000000000010, 0x20000000000000000000000000001405000000000000000000000000040) :=
(br 80
(k 6 14 0x8f1962fc5e884a4223a32c39cbb15a4d8a08bb32470826ccf1ea384444bd2a42ecd10bd12a39c418c9304264679210d14248894a136274868bb1a25986387f25a224b5)
closed_4_66)
set_option maxHeartbeats 8000000 in
private theorem closed_4_68 : ClosedState 4 238 (0x100001000000000000000000000010, 0x20000000000000000000000000001405044140000000000000000000040) :=
(br 80
(k 6 13 0x1b61a2394a51ce3246b85f90134c4347290526c4246b91d4546944288b20a1f229d154641ca8e87295a2f4214d722a3d49f09d15a485290cf20221a3247f0e230c414a914e2552d)
(k 8 22 0x554b295d11653869084a6a0eaaa9192b439c29cbd15a52429c569923e85e8cf0c9394394bf13e428324718ab2f4324ad2123848e9360852fc5e84da7a31c474e523446439ca717e26c4684f9c24482fca5192224808738fa24ca0962145434738e50e531c1ea454a7232234c91c24082f4639124344691d0e122a3d4a295a17a434a74b4294739150cf2242bce30f52aa36c5d95a2324345e94e26c434e52a427c5788914e4e41d48b2820811343891a26a1d4589012950514925a13642a521260b628c5487d39c29c568bd19e428e53440d7514a911a26c26cbf09b3243247d1c2192474bb1a22cc8493a1ae3243e8e71150ee9a87c8cf1b65788a9051621fcd30db20a29ca51ca13a688a090514e598e125413a254529c236c274528fe4141f4708ad234538908b11b66987a89f11a24cd108d1c2648689ca33c91))
set_option maxHeartbeats 8000000 in
private theorem closed_4_69 : ClosedState 4 238 (0x100001000000000000000000000010, 0x20000000000000000000000000001405044100000000000000000000040) :=
(br 90
(k 6 15 0x598b141484830d6d45439c4995a14931d5504a90531c9caba20a564648ad112112324b32bc0fa2b49317a5389a8b129431c5687f13a4a4848af1ce50822aac8ad2826b9191c24a4698910e72525793e404344e5)
closed_4_68)
set_option maxHeartbeats 8000000 in
private theorem closed_4_70 : ClosedState 4 238 (0x100001000000000000000000000010, 0x20000000000000000000000000001405044000000000000000000000040) :=
(br 92
(k 5 13 0xcf21426a678b520a31ca105a9424f8e70b51c63d54908d2822d47a92a384988e5)
closed_4_69)
set_option maxHeartbeats 8000000 in
private theorem closed_4_71 : ClosedState 4 238 (0x100000000000000000000000000010, 0x20000000000000000000000000001405045540000000000000000000040) :=
(br 86
(k 6 13 0x4295e2745383a8c712a24c31cb10b11264f8d134c34c689412ec33c6882bc4930ce509d1b6584698e51a21a65d9520c264899)
(k 8 18 0x20c6a90519e07d39c458cf1aa588116429aa4c86486f1aa544948b7274494438912ba4644b90509d3249506d23222c4e84ea5a09d2bc6b9290fa474d50459ea2a2578991ae2fc6196238ca11c20d5196588d1086962344851c223a4447086a90d2c4a50b114a3d4708d52544544a8851a239c709428486488494a1b4428848e1274508d14843448c8688fa25a3444991a17e33c648458d1444a506a8894d43889726211a528d124a488688b71aa4b49508c921324718d512a26c6895908a9929a92512d234990c92745044c8b71a22fcb10869611c6968cb1762946889690d2c4928468b116e8e85b8bb26ca139419c39c3e93a38439c5fa120c72746995d29a9088488f1764753504a996928424852228686890d2326a86390916e33caf07098e2dc4248a8c312a868d52844646886c43b13a22ccb15e24a509ca414a9))
set_option maxHeartbeats 8000000 in
private theorem closed_4_72 : ClosedState 4 238 (0x100000000000000000000000000010, 0x20000000000000000000000000001405045500000000000000000000040) :=
(br 90
(k 7 19 0xd134c444e50619ca116638d31bc23232ce502eb62638fe0d5192228c731a3849d1150c719234d4913a18e4a4649ce46812638c911622244e86484b29c70a2a42430ce5063252658728e31aa30c538b32852d01fd1114e414648e131c6982bcc31a27292a2d22747184e98e1946a87391a12e274728d52bc990e112a24c7c9050e1234124d51154d4648992b4424728708351aa638928b114a6b8829a24a43846895a9e901)
closed_4_71)
set_option maxHeartbeats 8000000 in
private theorem closed_4_73 : ClosedState 4 238 (0x100000000000000000000000000010, 0x20000000000000000000000000001405045400000000000000000000040) :=
(br 92
(k 7 18 0x4d8971426789520229c4946984f4589ae1a4b08812a2468468a72a24288492a8a81250922a908455090da2ec4249d17e9c8648638c92649291d13672831d0909d1a6908e52b45544156d0e75344548091a1ca31c8095a18e4f96a10940431c5fa6a2ec7c86993a0b2a12d88c733c39cad1ca548e1)
closed_4_72)
set_option maxHeartbeats 8000000 in
private theorem closed_4_74 : ClosedState 4 238 (0x100000000000000000000000000010, 0x20000000000000000000000000001405045000000000000000000000040) :=
(br 94
(k 5 12 0x6a8930cb09d2a4bf0529964b45f92e1f24b4c911a09d1aa4d8a5192508ad1722c4e5)
closed_4_73)
set_option maxHeartbeats 8000000 in
private theorem closed_4_75 : ClosedState 4 238 (0x100000000000000000000000000010, 0x20000000000000000000000000001405044000000000000000000000040) :=
(br 96
closed_4_70
closed_4_74)
set_option maxHeartbeats 8000000 in
private theorem closed_4_76 : ClosedState 4 238 (0x40400000000000000000000000010, 0x20000000000000000000000000001500100005400000000000000000040) :=
(br 78
(k 4 9 0x26c5d8c913d2025a8bf02b2dc2fcb11c2202494a7)
(k 8 23 0x12505e8cf26c5f8fd28436c608f924220a474bd1fa4f84447c9424044f9052d45048285b9422d4e10a0925284708df0cb2d4ab09b1223844187089124ca70449c2364718cb2022ec24c9e8db2d455a8a17e2ac5a92120238c6caa217a2ec6c8cf202a68404a116e4f432d311f26681ae4f8ab5242c88e86f95636c244b72845e8384d91223e44b8b50a12ac5d9365c8718a8850a6237cb91022ec6ca5a142224558db0bd29c3846b8a152426c5b8e12e4434d92c41c2334579421c23348914e1b6484498af2e43048a9352423e96119e4c81322242689b5e43a8718ab544b90831262e47c982126284e113114e2624996221a6c9112142e43082fcb11b2708658c11f42fc5caa21722c46792d26423a2bcd71fc2c41266f956448a48e32dc9508a8b72845a8af1763647085d8c11c29885d89929c8691a06695638c9088aa9237d3517226438c8896a234c9))
set_option maxHeartbeats 8000000 in
private theorem closed_4_77 : ClosedState 4 238 (0x40400000000000000000000000010, 0x20000000000000000000000000001500000005400000000000000000040) :=
(br 104
(k 5 9 0x13516e498cb1495542d465883142968578b511a4586f8b524a5c8e1)
closed_4_76)
set_option maxHeartbeats 8000000 in
private theorem closed_4_78 : ClosedState 4 238 (0x40400000000000000000000000010, 0x20000000000000000000000000001500000004400000000000000000040) :=
(br 84
(k 6 12 0x1c216e38ca727a1a25789b0fd2ac6785b8bd1a22ac678891b26585647c96e3f428457956504b91411c24e905)
closed_4_77)
set_option maxHeartbeats 8000000 in
private theorem closed_4_79 : ClosedState 4 238 (0x40400000000000000000000000010, 0x20000000000000000000000000001500000004000000000000000000040) :=
(br 82
(k 5 13 0x1762fc868448c91c6988cb1a21c6224a916a364404b104c5791a2428d91b64f4589723844b495)
closed_4_78)
set_option maxHeartbeats 8000000 in
private theorem closed_4_80 : ClosedState 4 238 (0x40400000000000000000000000010, 0x20000000000000000000000000001500000000000000000000000000040) :=
(br 86
(k 5 13 0x222ae8404931b24445c96a2024c48a8d9234708b71a219640470a6a24a29c558e12c432ca9)
closed_4_79)
set_option maxHeartbeats 8000000 in
private theorem closed_4_81 : ClosedState 4 238 (0x40100000000000000000000000010, 0x20000000000000000000000000001500400000000000000000000000040) :=
(br 82
(k 6 14 0xa919a2d463a222323d5391c22c46b8dd08d1b23846e95a1ea33c9e9612726086c95128435ca693d1ce2ccb9)
(k 8 22 0x30c6e8e70fa32c4e4810659662dc4090514e5a8374459194a46b9720dd19e928a718e2ec30c739722bc6b9321ce4f4678dd0c321a4c83a972414a90e71662e433c9e96a18e2d48127432c5c8dd10235c464869325682ccdd1ae0f25686796a588518274fd17c3d9190ad1ce5982c4fd224e113d0c31824d8b10cb4a46b8dd1c26683d4992f21c2ac8a91b228c8c98a0e72646e8b50c3444478b11c235c9509a8aa4a42144c8d64544e91904c95e4f4b90cf2a46e829c7a916384619021964a9921623347385b8c118a3f45a921504658d7060a8235d3d0d72a4708588d71c25682ec539fa32c4a99250839c691ba4f41eaa08a71064c84d862ab2408e10df3248290d24424a33ca91391c243433c9b2c4828bb048a4a23c6ba5228233c6b98224a2cd190cf1c2284268b11b25688c8b333433c739193148d))
set_option maxHeartbeats 8000000 in
private theorem closed_4_82 : ClosedState 4 238 (0x40010000000000000000000000010, 0x20000000000000000000000000001500540000000000000000000000040) :=
(br 92
(k 5 14 0x139106186908921194e4751221212245f93d2324583848c946a492912a38c37c22962186988a1)
(k 8 25 0x1be39c8691918a1ce4f8af0c11b25e84f9ba1c229c67844a325283d5351111fa3846794a1b2514bd0af17a4989f1f414a9a8df18a464750c31c23147e86093e30a5352d214176658f91ba4745e832d1929c7093a18a30c9e8af0c529c3747a97a4c8708bf06588f3d5351be434544c5244292374869461ba6f88698216630519234464608e11328a85f8c50991fa5789f21a374810888dd5444786e90224438d7116d15e028390f516623c850c31f46286290e3843e49f0b333c3146e8f91c24e9520651c6888468e33143e49f08d18a5f8e1111182364a91ce508608609c2154bc8cb0cf1f232ca911923a3745785d31422462916222304a72ac142295510cb5b44c8ab08e94d1ce555b10f2264709521b24a44e8931c28c8618bf31430470899454950cb18620c6788d1c24d4186888c12cc304579ea27c7c86193d1f25489e8cf0de4a96a1c6374608629be1823d46f9521fa5a8a10fd274b1))
set_option maxHeartbeats 8000000 in
private theorem closed_4_83 : ClosedState 4 238 (0x40000000000000000000000000010, 0x20000000000000000000000000001510550111500000000000000000040) :=
(br 94
(k 7 19 0x73146304888f920a2fc11a608f94642340f8e723a598608d711249871a5a20238c6b8bb0d74b4658888f930c739321ae2648e90115a6c85b4d71ce4754109b1b24148e93a0c3364948c1514404608d911110e39c6d9361b64996a0ad35c6c8dd0d716625c6ca5a2025a911111474910b71822b53d)
(k 8 18 0x2325747e8498d90cf1b65591a19e4148c8519ce4081b2989ba4d4888e31864147390a17e4946e8e72545b439d250b74d46f9221662fc5b8e74f404f9ea505591463e46e9821863743047ca7a39cd91b61b24c46d92a1f214e6c91a24a27c6e8cf1b64898a1ba39c5246d8cb1b239cb70f518a5d8374c118a9a92d2641226c90122a4844e439ca731410a5c42894d1226c97e0b72fc4b8a298a404cb27423c7a87ca6a1f2374739662bc6b8829860e71aebe8b71f26585388d1ce374d90e71f235c31c679863646593256816e3a8ad6c42484d8c51b22fcf92a209316e33ccb24438820c6e8a7364459024841f2b68888d726c6e87192229c4d44d8e31ea374d91be608314c309111226d1109b3642446e8f53046b932404b5))
set_option maxHeartbeats 8000000 in
private theorem closed_4_84 : ClosedState 4 238 (0x40000000000000000000000000010, 0x20000000000000000000000000001500550111500000000000000000040) :=
(br 112
(k 7 18 0x1b22d4629352645e86d8c5244136474c11f4314608b32342ec618c5094919124c128a56830cad14e404828d90f21824691d4c43f4569120b530c6d8c555417a4b4c51b653423c60931112569051b215a224988b518a539021263642dcad0d92347f0d90d916e39cc115a1ae488c52544945e91d06ca822b4c111d2444a89918a0f618c6c8a31324090a129124be8569762f49d)
closed_4_83)
set_option maxHeartbeats 8000000 in
private theorem closed_4_85 : ClosedState 4 238 (0x40000000000000000000000000010, 0x20000000000000000000000000001500550111400000000000000000040) :=
(br 80
(k 7 15 0x2dd011252ec7c98a35c36c6e8e70e34d46b982202414559960dd504438e74341c64d9051ce4846ea2a13124a234911ba26427d051ea568448bb1c63748087c901196568d94b42626091121a22292a3a0a65a44891d0932227192118a39c6e83e4cb24a39c5f8c550432c538b71f23f48a8f51ba608608dd404bd0c511239c6c8991be414e1)
closed_4_84)
set_option maxHeartbeats 8000000 in
private theorem closed_4_86 : ClosedState 4 238 (0x40000000000000000000000000010, 0x20000000000000000000000000001500550111000000000000000000040) :=
(br 82
(k 7 16 0x105252186718122988ad2aa7c9964345d8738cb27a26239ca70e3574468fd3042bc6586595a1bc678659ce3749904f9862ccae9b20f528a2fcc30bf1ce375351be17e3746c8fe5e86b8c316639c8e8cb21a3749d0e31313046786e8f9264808e72d430413e71905454738cf1be37438c558ad2aa434cb13d2a229c6f8af19e2f4db1b2508738b31fa404e1)
closed_4_85)
set_option maxHeartbeats 8000000 in
private theorem closed_4_87 : ClosedState 4 238 (0x40000000000000000000000000010, 0x20000000000000000000000000001500550110000000000000000000040) :=
(br 84
(k 8 19 0xd486f1ba22223c32c8906fa32948dd39c2224a4c31223646e9062323f4808c50b3374ac982182468222449863046e8d90d92cc4f97e1022349284899616e32cb30f5196609560e72322f4cb1663744651d13d1b66094a1862dc6e8f91b636439c6e97e2f4b51252523f49a8db1b27086c8cb17a2222f4b50cb1829885e9c24d8659290dd1828e88894a0bf444598dd26d0d0e11b216e8e8474bd16e0f298a220af32ccf05e93639c6e98250838cb8a32294a08b71ba33c2845e8cf14a23c5b9960b721a65a3a0fd21a8c8bf1364046ea522323d4d91c24e905)
closed_4_86)
set_option maxHeartbeats 8000000 in
private theorem closed_4_88 : ClosedState 4 238 (0x40000000000000000000000000010, 0x20000000000000000000000000001500550100000000000000000000040) :=
(br 88
(k 8 17 0x4e435c7198212639d251fa1563847c98a28235c6ea421ce6785b8c10af2ac9097e26218c4488b0dd4849c86e9b6408868b30e131433ce71fa0fd2ac608bb2528e90a0c537c2ed250e31ae38485284314738b317e3851509b17e2845b88e8b719e488e71c22f4d90df16e4342dc7ea522fc4e4c71051ea384a9274414ae8259013843852517d1b63e45b8c729c3e45198a1c24e86c8f90e6554739421ae2ec739325687c8db1be22c708b31514845a87393a364a5)
closed_4_87)
set_option maxHeartbeats 8000000 in
private theorem closed_4_89 : ClosedState 4 238 (0x10040000000000000000000000010, 0x20000000000000000000000000001540000000000000000000000000040) :=
(br 100
(k 6 13 0x868771be21a8e9390989b2214ad0fd24a2fc5e8d3242538a4939212484a506d14a254429423744d46c8df202294a916a19e2fc91)
(k 8 23 0x16e0ad5944988133c2ec5a919364515010a712e474bd0618d92aca486d12e232494cf1b64a830cad16e4242dc7917a4d8d10cf2ba3f4909392922f46c8db2c2344a506d99e1be6c88092a1864986997a14a6883d8cf1aa539421421843f8bb1a24748d07e8d30e29a8b72022b4354a49423442846894a5881b624a5a2f45895914e3642f4688db1b2509523e438c808bd0b119e4047924424a868db1962b45a935162344719ba08143437493162254548e33044b46082dcc125aa4939139294718d931436c29cdd0ad33c0e6579491862f4970c517c2324b85f11a375210cf2025282f5193544348c8a3304504318732a4848e32744645785150d1be36c929192b42b45b8a94d42a45e8cf13a4d89a8928ad30c9505e8f22bc9097e12e10624c951aa608dd0578b71ba5d8c312a504c51a238c89))
set_option maxHeartbeats 8000000 in
private theorem closed_4_90 : ClosedState 4 238 (0x10000000000000000000000000010, 0x20000000000000000000004000001540055440400000000000000000040) :=
(br 64
(k 6 11 0x15a35414e6997e0a710a678bf1ce57836c689a63647398612219e548950952b45fa520a720a548d913a90832c6a8fd364544569765c8dd)
(k 8 17 0x8d13a1fa4a9a239c28c7e93512a39c6796219639c19e30c5989238c38ca71ce19e2fd454b41247c9a25680c319e6c92a9483e4d92b437c5694e4c4212a88910f2274b13541aa2b4d91be09537d1117e15a3f453895424a103c9fa15a1b24aa1a28a9682b51110d2cc5d93a17e1664b45899e9a8e704a8831be29d291626a86c90923a509052a42fa4b86f8d51fc0a3364659be4592115a0bb1627e8739b23687e8d94b44046b86bafa5445d93a12e39c8283f9aa434584b68cf5545d89b0d91fa33c3c8890ca39c3e8d54d4a903f9aa3f45787e952508e32e419634456a126e84e87e8658df3649a8f92e43f4d50df222474a105d9be28c6a9052225482bc488d737cd104851d1a26f8a30df1b26a8912c4254688cf14217e54867a5a32cd30bb12a1ae5c92d17e32c688c30cf1628495a37485))
set_option maxHeartbeats 8000000 in
private theorem closed_4_91 : ClosedState 4 238 (0x10000000000000000000000000010, 0x20000000000000000000000000001540055440400000000000000000040) :=
(br 146
(k 5 9 0x374889490952841ea56901142414df0509be34c718a31625483f4850f92b52d1051311f22c4ad1ea37521)
closed_4_90)
set_option maxHeartbeats 8000000 in
private theorem closed_4_92 : ClosedState 4 238 (0x10000000000000000000000000010, 0x20000000000000000000000000001540055440000000000000000000040) :=
(br 82
(k 7 16 0xe71ae6c9012e40ad3f4cf1b296925092a1a2a44b4e31b26981125688d2046c8f52ca2222dc7a8d72a44f8dd2ec1b2848912d233c5492d2724043645197215a3746ca42598124cb0db2e4598d51764249d0cf0fd15e698dd202354b11a20d53f43f4d919e15a2bc589a6344a1)
closed_4_91)
set_option maxHeartbeats 8000000 in
private theorem closed_4_93 : ClosedState 4 238 (0x10000000000000000000000000010, 0x20000000000000000000000000001540055400000000000000000000040) :=
(br 90
(k 6 13 0x948926f8949211ae848739b21be39c354f92943f4524d50f9294b11091ae3546c95214a354558ad4d437c355291862fc8483895a2a4a10479352424f43e4a534c6f8ab2dc808dd)
closed_4_92)
set_option maxHeartbeats 8000000 in
private theorem closed_4_94 : ClosedState 4 238 (0x10000000000000000000000000010, 0x20000000000000000000000000001540055000000000000000000000040) :=
(br 94
(k 7 16 0xb128a1562dc508ad0731722cc4896229c69848a927e849901162202928e314e968424589263745f8a71ce36c7c96a18626a2dcad12214e888b11ba908244df1a64e86f9092024d4b48f90d32743f4b11365482b4fd1c624230c9f0ad29c3547e8db244d90fd21236c17c719b21fa4049d10113e39c7c8dd2a4a5)
closed_4_93)
set_option maxHeartbeats 8000000 in
private theorem closed_4_95 : ClosedState 4 238 (0x10000000000000000000000000010, 0x20000000000000000000000000001540054000000000000000000000040) :=
(br 96
(k 8 18 0xb11050bf2c42fd3d3542c424a908b11b2505050b115238cd5214172544d71053549091a28a4947397a162414dd12513e2a430c498dd1ea2129e9624a44945897a4a87393d1ba1ba6b86b8d31862f49e8dd484598a31724e839c490b121a7c85d8bd514ad05f9ce4f44147391217a27c5f8e72546e86e8b111a1ecad0dd1ce658cf2447e87c8bd1064141c69294907f23a4f4952c4364b91ba2b438d2904f9623748493a3f424a5893d13a524949225a835c909ce1f46a83e4b1176928cf1721f24e8849962225e8b28d927a5686ca6237ca5)
closed_4_94)
set_option maxHeartbeats 8000000 in
private theorem closed_4_96 : ClosedState 4 238 (0x10000000000000000000000000010, 0x20000000000000000000000000001540050000000000000000000000040) :=
(br 98
(k 7 19 0x4f52917236c8c8d70ad29c7a82fcb315a2e45b98213a2345f8409252229e81c4c124413e26492b1a21c828bd5245c9761862fc9a8b70569253046ca423f82dc830f22343649723a354a30658ad3641ec5b8cb1f2524c115d10e354929214e4a50a7232508294a49390b32448884992915a4b9823652d1ba1b2304126609221943045f90a27235c618b926432260a4a284808dd2d424c71929272588d1)
closed_4_95)
set_option maxHeartbeats 8000000 in
private theorem closed_4_97 : ClosedState 4 238 (0x10000000000000000000000000010, 0x20000000000000000000000000001540040000000000000000000000040) :=
(br 100
(k 8 21 0x2e44a8e706d1ce254424792f46288695a20a4342b46b9be34c9d0d91fa1b2569460df4d49e91d24a435211251a6474474bb18a39c8510910a2fa5189ea42344a509f1162ec8e8284cf2029a95510a2dc495290bf2545587e94a35c738b08ab1b24d45297a5486c8b91be1724e86894a5a84349290917a4a8851ce1cea48bb0bd10a4e86c96a2c22b47394a3f4c10b324a37c3f4a90c52ec27cbd17e14a37c8e9821825a8cf1ea48821cdf12a2f4428b518a1fa5f8c30c116a28cad1ce468dd)
closed_4_96)
set_option maxHeartbeats 8000000 in
private theorem closed_4_98 : ClosedState 4 238 (0x4000000000000000000000000010, 0x20000000000000000000000000001550001451000000000000000000040) :=
(br 80
(k 6 15 0x1b2424498f91b6344658698cb1be1a64f90d0d3294b31aa2126286d8e31b2315350c70c7424868c907e90931c679b2314ab0559091f2324df1aa5c87e8d30df2cc5c88495a31c6c8cd4b4324688cb1a64b525)
(k 8 17 0x2b4fd1a631434c3547c90937c38ccd0bf14e629321aa27c4e8718ad0af1fa4293922a3347128225a4e5312e4544425111b61fa1fa7c9511b64c86f8a32e4a50e70a318e0ea4589b3f43e4cd0c718a33c718db234c90648cd39c7183e4b718a2b4889be14e584b887ea22579120c72e4658a519a0f531c71992202294649562021d4448cd2fc31c6da6a1be6290d2442645688c91557431c79063a9239c8b0b918e15a8488492a2645290a0cb2926f8a52322ccae8d32742b4528d3166464808f91191a62cc9d3343f4698cd24433c334b714a29c5f9126884d45c9be38c568659191722fc4687e8cf26462a62088932164489562e53d1ea2e22fc6789518e196568ab18a648618d10b622c32cb294918a9889895118a9a8988a71ae344b9294d90314910ea4a48c88c8b32b46b9fa0d137cd305c9be3d4d90d114a2fc2fc569964a4cd20204da4a7382dc853f4668d932481))
set_option maxHeartbeats 8000000 in
private theorem closed_4_99 : ClosedState 4 238 (0x4000000000000000000000000010, 0x20000000000000000000000000001550001450000000000000000000040) :=
(br 84
(k 7 19 0x3e423a31c6da8662c36c71a9a0fa469922022344e8f94a436c849020f90e23d8d12822fccf12912a2143b9151ce9888a85794d1be648db26233ca10df1561ce454a14f434c678c923a31c324af142928c50df12d34c458d135436c9c8e717e34c688cf11d2e43e52525252905)
closed_4_98)
set_option maxHeartbeats 8000000 in
private theorem closed_4_100 : ClosedState 4 238 (0x4000000000000000000000000010, 0x20000000000000000000000000001550001440000000000000000000040) :=
(br 88
(k 8 19 0x19288837cb31b63e4264c30808ce4999a1495d42644f8931e40f24f4529fa3f9b20794445b8b913130c648990ba87d192344fd2222fc4c8f53646691623a414868d118a1be66a8a04d98627c689be33c828cd03e9be33449a221113f4b32020fd2224585b2e24a4498db2949d0498a8912888ab0fd3e42346299236c910315112322544c9313f43e4cd28a1be334a11b29680fa29498a226f8cf03248b37c6695e12e4d4828b919e6c8db2529c8d50628c937c9c8b71aa2fca9)
closed_4_99)
set_option maxHeartbeats 8000000 in
private theorem closed_4_101 : ClosedState 4 238 (0x4000000000000000000000000010, 0x20000000000000000000000000001550001400000000000000000000040) :=
(br 90
(k 7 16 0x7e8cb0df1c654465a3239c142718a921a32c7a9321f215a4d8678c5475250ad10e4346391d3544e46a88896e4a535062aaa264718a312a4d5310ab0d14a484a7a1a617e948cd13e19e3e4a9294808294f91ea6c8224548d518a7e8d90e34e4a286c8fd2aa354990d94f46d86c942334b1)
closed_4_100)
set_option maxHeartbeats 8000000 in
private theorem closed_4_102 : ClosedState 4 238 (0x4000000000000000000000000010, 0x20000000000000000000000000001550001000000000000000000000040) :=
(br 94
(k 5 9 0xe745415a344e3364698b108b1021c639c62a6234c6d8b12a4424a1)
closed_4_101)
set_option maxHeartbeats 8000000 in
private theorem closed_4_103 : ClosedState 4 238 (0x4000000000000000000000000010, 0x20000000000000000000000000001550000000000000000000000000040) :=
(br 96
(k 5 11 0x22a3443448894e26a98863a9218e28c9d0c317a5445a9252c44c4a9142738fd)
closed_4_102)
set_option maxHeartbeats 8000000 in
private theorem closed_4_104 : ClosedState 4 238 (0x80001000000000000000000000010, 0x20000000000000000000000000001554100000000000000000000000040) :=
(br 92
(k 5 13 0x30c464a91021864a93d1213143e4cd1aa14e314790e32bc314b50cd1aa508df)
(k 8 21 0x4e9392f43e92506921c8485489916e38c64a3a15238c5d8c30c31524c55917e1ac3e9960852a27188107d11d19a4e9521ac98830db10f222c6497a9a8888991aa3249e8c72242125e88113e0aa1c489414464448d716e1c43e8e30a92a2152968bd4d4b10528cb2ac5d96109d38c1c6438a515e4f48309f23a2ac990bb1965644c91219a2c49a8e324cc50bb17a31c7c91113234c32cc52444945891915e17a4248c94e1526582f4a72246b8bf2922124f8c55341c62bcc523242434cbd0c919613a618bd2a4ad1be11146430c658fa2f408916d3517a514cd0af264264588c92a43247196e3f4828d513514a2dc568bd13e69869971116192a49114549507197619a09538c668e22a4c324a13e38cd31fa2a21ac5fa2a10938c5395113e224c908f23a25c6995a22a3143a8991fa2fcab0c5354a1088aa2314648930cb5349e92515e35c1c4971a628c38c698a32b44453114237cb5))
set_option maxHeartbeats 8000000 in
private theorem closed_4_105 : ClosedState 4 238 (0x80000000000000000000000000010, 0x20000000000000000000000000001554101140000000000000000000040) :=
(br 88
(k 7 15 0x4c46586293e46471832c6a9662743354515619a449fa0cd22c3389d31c1be3593529a4144a9011c6578449191f22926a8db48429a354fd0658f22bc648e33341be658d719236c71a7a274639212a44f45590d152254658e32640e22541cd3126a6f8c709889514e7eaa226c808e31765e8718c3176324a5)
(k 8 20 0x6f85d8cf2444c86f91218e28c908991024648499a1be14937c8a86f8bb21e2b4cb2448c86f8bb13e2fc55932628639c60569028a8cd1be34c16e638cd1fa12936c9290d4249108c8db18a5d8fd1c64c97a1292348e89b12511a5685b92a1021c48085b92a30c4344789516629c29d410f632cad10a8486991526a38ccd0d326427223d0d10131c6697a21238c6786997a4b45f8d5244629920bb1562cc6a9fa2422044a9014246485e9310d32b4628bb3343247c89d1a63147ea2a18e4048e8d7192355252842ec5f89915e1154248e99218e38c648af314354a108a8d5424628fd2b49282b4c71fa19220c4789534c4f97a414a50444a718e404579a60c31766f87e9962fc6498a1fa534449352f4508888c917a4f827453a22324519091c6669050af2b25847c85099a202648848db2f46595a19a4246483345e8c9142a783119653889354a9))
set_option maxHeartbeats 8000000 in
private theorem closed_4_106 : ClosedState 4 238 (0x80000000000000000000000000010, 0x20000000000000000000000000001554101100000000000000000000040) :=
(br 90
(k 7 16 0x6911219a31c9324a4c4678990cf132848488c52424744a90d38c2246787e8c52ac414bb13625c7196219e22a5b91115a264629922122ec58871a625e8948e31a64545d8949311926286f93e474a912124a2c4719424041fa28d112023246985e9c62ac38c8494235ca5)
closed_4_105)
set_option maxHeartbeats 8000000 in
private theorem closed_4_107 : ClosedState 4 238 (0x80000000000000000000000000010, 0x20000000000000000000000000001554101000000000000000000000040) :=
(br 92
(k 8 24 0x2f21dcd312630c4e91110d1be598c50df4e48081be4096640486a5a099202358691869082bc5da127c91d0cd0a08923350d1760fd1a6bea5238d4509d0a31867e8d31b65e87c8618b726a7e86d95e1be5d9620d516e668909fa9e838ccd1fa2028492a0d33f4669212842427e909294334718db22220c34c66a8a19636d4d1012bc9087e8cd11e2f45da720bb37cbf05d9be34ca50db1769e9520cf32c4d8951b64a42b4e312923c8e93d08f18a548a10d3294b5)
closed_4_106)
set_option maxHeartbeats 8000000 in
private theorem closed_4_108 : ClosedState 4 238 (0x80000000000000000000000000010, 0x20000000000000000000000000001554100000000000000000000000040) :=
(br 96
closed_4_104
closed_4_107)
set_option maxHeartbeats 8000000 in
private theorem closed_4_109 : ClosedState 4 238 (0x80000000000000000000000000010, 0x20000000000000000000000000001554000000000000000000000000040) :=
(br 104
(k 8 18 0xbd27a2d49684a8af1ec2343a8a72e42545aa9227244453a6212d4d4a486926252a122222445190d1092524e87d0b113a2944d911214524348d31921f4954541d4308c71152c421c5e93a24a4499a19a4c85f8c90598fa1125593d11e888991ae548c50751061f44f4a518a14a478d723a15e1d45f85f91e24c8b14607a23a27c668f24b4528b52ac2ac8497a1391e49690526425a4547b10a35c888d314e549820ab2b22646b91d18e6088aa4a5084993123a35cd5)
closed_4_108)
set_option maxHeartbeats 8000000 in
private theorem closed_4_110 : ClosedState 4 238 (0x20000000000000000000000000010, 0x200000000000000000000000000015d4004154000000000000000000040) :=
(br 82
(k 7 15 0x699310d926236c46860a5a5b89888d1aa6886386f12e648404c12fc325051050cb24a688c923a4f88a89f17e35d190891a21b2648bf0c92541ae6f8d916e558c12325e86f88d1aa1b25586b9252f45f9192cc192609110db1b2324489aa474828df0c72f4a1)
(k 8 17 0x42432d3128a2246b9521f44c9aa21232c4c8828d53642648c9a2428578990bb364264d123434c5b8cb0df222464d117e364950689be364909150db2fc8493a0931a22446b92937c698d90a71526391d2425081a4344448cf12a4896d0d516e4186c8fa8286398613e2dc4944a92232c86a3a0bf122344414619666f84d9b215e1f4a30654853106b8c3176274df0cb31c8e9425e87e8cf1151be8e8254cf1be2f46a9012844948691510d2f47e8bf4b418e275590af13a29c6f8ea2ed1930442423c4f9aa35c98823c4f9aa2246786992a9283049d2fc4951514d27a262829152141b221c8a96e41428c5d93d5042a55106c9163e8d12f42844845b9aa16e214c70679820f44a8d92f4494bf234c9))
set_option maxHeartbeats 8000000 in
private theorem closed_4_111 : ClosedState 4 238 (0x20000000000000000000000000010, 0x200000000000000000000000000015d4004150000000000000000000040) :=
(br 86
(k 7 13 0x3642023c8bd14e5f8338c71aaa0831cbd19e28c6a9ae05b8f25d4d90d128c5d8d52ac16e4c45f87d364c90d91fa1be5f868a723246a94a0bf1f46889b19237c9a86894f26a37ca53041aa6c8c71013046f8d12740f2274bf1a23548283647929423a6c8d54c499)
closed_4_110)
set_option maxHeartbeats 8000000 in
private theorem closed_4_112 : ClosedState 4 238 (0x20000000000000000000000000010, 0x200000000000000000000000000015d4004140000000000000000000040) :=
(br 88
(k 6 14 0x1a60b7414d904b44387d424989be33cd106887d1862352523a37ca505b895142294d92124b46f8d121a4e834ccf23251457852a6a37cc10bf13a244908c11ae5684c4548bb30c37d1d0d72442146b95e24cbd)
closed_4_111)
set_option maxHeartbeats 8000000 in
private theorem closed_4_113 : ClosedState 4 238 (0x20000000000000000000000000010, 0x200000000000000000000000000015d4004100000000000000000000040) :=
(br 90
(k 7 18 0x1fa1225b90d14a24a30c679821a24648688318e5e8d50c72323046a9450d3534c902e85e8f25b8d53641922f4d10c12dc1e50d1864e8449710b24649a9790fd2ad210cf4741b237c6791e224528bf0d92625396212233c8e8b11765085b88914a2fc5090d26434cac8bf09d2dc488df1a21be20cbd0d321a648d92546d8678ab0fa354494d92b24746086c8c7324ad)
closed_4_112)
set_option maxHeartbeats 8000000 in
private theorem closed_4_114 : ClosedState 4 238 (0x20000000000000000000000000010, 0x200000000000000000000000000015d4004000000000000000000000040) :=
(br 92
(k 8 20 0x4f8d70509be3046891a0a9122264929be30435c809aa3e84f8c713d2348c8bb1aa4046d09e9aa3a84c5210ea56431d052aa428444bf10a4946d8a91be3544f86dab235ca508e9be4249a92125a132639011ae212474b72744744e88c89f132354468d11427e90506f88a24c578d5424950ae89f3554115117e1612222ad1d2322843384892a174df1ae5e88e95520a23a454549be1aa4c4bb1825682dcc72126482944a8bf0a72ac4248d12e2842151907724a4e9be12537c6b8850849fa4b8bd4b4424bb2c42b44a8bf0df1263549926236c404a50ad324b5)
closed_4_113)
set_option maxHeartbeats 8000000 in
private theorem closed_4_115 : ClosedState 4 238 (0x20000000000000000000000000010, 0x200000000000000000000000000015d4000000000000000000000000040) :=
(br 98
(k 8 22 0x852a46c8b94241a64846ba72504790c711532c35cd554433c2ac6799627a6aa8a06592e324829b21c432c6a8bf34ca505c9314f49086ca0a2f42429ca3a4349283c95a4c8849311b2a48364792126891911d1ae34c6c85ca4222a6893a1b2a6855490883186429420ba444498b90f24944185c8d5284364ae89d15a474474a1294c10bf1362e435c4f9b213e6992a1a6484508638f21a64e94510a1422544987515a608b088b2424c4508d7364364a29513246891a08893e4348ea125885893119217e5b8cf172464b5)
closed_4_114)
set_option maxHeartbeats 8000000 in
private theorem closed_4_116 : ClosedState 4 238 (0x10, 0x200000000000000000000000000015f4000165400000000000000000040) :=
(br 94
(k 7 14 0x15519a12d1cc9c95652424a828cd15628cd91314244c5190d10be594988398c71aa3886998a17e32cc49120cb46434461a5a34c6c92a15e5396222228c4794914e20a34451a8a334c9068aa24e4588d32322ec990d10d22c4315092422fa1a4828891aa559550752426c45589919a34cc30cd324a113916e4745888ea621c4272688c51ae4249508f242354a105512a51462a2243491)
(k 8 19 0x324b717610d3543650518a1868e8d1264214668d307518e6586395506f264a09454745046d86d8c953440915314334698a88d9202558b729cb102648492d2acd11861a28e8c520a1a292888a1a0c3264688d93544b4658579aa30c6c9624a84c45189916e8e8d706c8cb2ac4786d8da1ae34575334494689921012c44f8ab1ae344539aa434910969923641766490a05789120a989a24a85d98a1565b86486892e18e5596217e28ccd0a49566a86899e448454c31a235419628c5f99230c848689b64146a8d92bc35c68a7a1513145f8a488119e464d91b6424b703eb2a2441d44c97e35c69a6a1b2464658649a234cb127424c29c8a86499630c699620754446c91520a464ab08c8f231cc506893d3246a8c30d3314809311b2578688b12625d84088918a4544e9010d920253a4a508668d50909aa2dc588d919a538648cd08111e274b11a66886c8d113225466864a322dcbf0d535c8d))
set_option maxHeartbeats 8000000 in
private theorem closed_4_117 : ClosedState 4 238 (0x10, 0x200000000000000000000000000015f4000145400000000000000000040) :=
(br 89
(k 6 13 0x618d515633c668c511d10a3347d3642fc5e8d51413141f5312c42825891208898a6d90516e33c1c4468cf2f4910539aa36c2c51107d2dc909090668d732c6a8c32f4a106a94232c8489d18a1aa6c8658c52c53d)
closed_4_116)
set_option maxHeartbeats 8000000 in
private theorem closed_4_118 : ClosedState 4 238 (0x10, 0x200000000000000000000000000015f4000144400000000000000000040) :=
(br 84
(k 7 15 0x274c30b14b42024948693a6c8d111a09692a68a6211e21c8688117e464474478d151418a5b48e93a2149b3243449a8c93542fc648bb26a32cbd0c91b2314438649862325e8d52520bb27a354c51b2324689361b22f4ab284354689224142c46d8233525e4948c90cb344cd)
closed_4_117)
set_option maxHeartbeats 8000000 in
private theorem closed_4_119 : ClosedState 4 238 (0x10, 0x200000000000000000000000000015f4000144000000000000000000040) :=
(br 82
(k 7 18 0x36436c6a89e8d5324354809421aa445093141ec698244cb1a64154905248499644d610d25090d2f434c628d920a1b234cbd4a41b2648cd17a1926794e1b22f4829561b6444414c51925d8659094742121bca10fa2546a935166474404508d3166628d92c4404848b110129c2f4bf49420a648a89011666c882a6a32c3151d1a62c42cc9a9aa4e8404c52521e4468bf051a8a648648d91465e8889293343546c92a35ca9)
closed_4_118)
set_option maxHeartbeats 8000000 in
private theorem closed_4_120 : ClosedState 4 238 (0x10, 0x200000000000000000000000000015f4000140000000000000000000040) :=
(br 86
(k 7 17 0x4d98a36cb10db1ae2f46792218a4485e8db2644a4a08b117a6c84e53119e234849a204b9b6424cf1a24543453923222431cb10972da34c9b3244841e54118619a9495211d36c5b94120a4246190d1621a66893a09319a26c6190932436cb10c9414365294f434c8c88299a28a2a4639922cc314d909d344344bd2840af1624545d88d36c5eaca17a2846ca5229c2f4bf1ae0a7142498a3324a5)
closed_4_119)
set_option maxHeartbeats 8000000 in
private theorem closed_4_121 : ClosedState 4 238 (0x10, 0x200000000000000000000000000015f4000100000000000000000000040) :=
(br 90
(k 7 17 0x688f2144908db11d20a3246d8c50c923c2a82dc6daea408d52241aa3e8690de3350d0d11322845885111232c6d95e4540d48c85e8db2244450d0c91aa33cc72742c4678d511211229cbd04f9a232caf22a9886a8524cd0de244a11b69484f8a11622dc9886aa4236ca5)
closed_4_120)
set_option maxHeartbeats 8000000 in
private theorem closed_4 : ClosedState 4 238 (0x10, 0x20000000000000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
closed_4_2
(br 112
(k 7 16 0x17630c2dc890e925ccd0b9142334648908552b4468b53642344086c9661b24490d244364335211660891424d4cd1b2968b51ae4e86c8892c41d2494cd1b22b46297a19a1b23c95d10a3a423456a4235c3649d1722d4664b129425a668d917633c5282849c9b2948b917a2dc5895221a2ec578468970f2434c510d11e2b48890a2221cc748ab15e528448af2522f458a4a1725a9820b12dca28b50ee314dd)
(br 108
closed_4_6
(br 104
(k 8 21 0xb71020ce528b91c619a36c6589b15617223455a721ea3345c93e2b4749821463344486b8cd17e528b48c30fa4a8668dd2645c8c115a63838c809824f431c668e91f25b82346a9ea2153915a2e4628bd244304638cb14a1865f8669722b4334b11d22f49d0809ce1946b8264cd20a4a8c32b24c4334a10cd1063046d94a0fa38c38d151ae4886693a1b63e4498c32f4334b90ac99a4149893e19a2ac528d52fc334c52bc22a7a88505111e9688d0b7232508d715a2c4334c52a44742843a90127a234c10c127431d311ba908c9)
(br 102
(k 8 19 0x3c9be252749090af0df4648488f2aa25c4a5491722d830ca91aa16628c4e8971522548291227c3549e8af2e471a0219220223e2a4749124654d07925c2a4508654a48a8e30f929c19c3c972a08748d30b904b9d23243295e474698bd0bd0e924c9e8bf4a45b1090f2a084b96d11a37c6aa024085085ca8220c4f44ea523e43f4548b91aa6d9221d23147a88d1862dc31c7c9320b33a49293e5d837c929b60a1274bb12518e618a08a32a4718d31aa5889c86288d112205291ea3821c49c88929c4247a92112d4e54d1c618a7488092d16e20c7a8699d211e324bb4f428c538e91c65c8aa8db28a4b4648b31d2508428870bd2dc9a9366082dc2f5591262a5011621aa2c4c30a11aa35cb31c63a46d45f89f1ae494628b3484a5)
closed_4_13)))))
(br 120
(br 88
closed_4_17
(br 112
(k 8 22 0x3746a85d8e31b24646a8dd2646f88e8cd2421949e97a0832145e8bb3142f46989913e38c6c95a1663145d8364cd1c65693a19649427cc10a71ba20c4446093e514bd0bd1c68e86c87f13a424ad0d53f43049299e0b2354c52541f26689f23a23a334c11fa3144f46c8951f2568629ba4486c8b313e3745e8568d92522f4951252f23546e98a434910bd242494598d918a6486789f262224204ad1ba1c63f46792a19e8489e8c53242ccc323417a274488f25c48e86799a1c6364ad0bd0d617a5689119a128568679564748510919a2ac868bf2545b89289521a334c528415e20c4990d3146c86e9761aa425290cd24a2ec3d8e34d44b47e97a3243145b8cf304a50bd0bf17a3749293e2122fc9295a17a375591922444952106596e23a4a8cf4d4374a52a41c64988c8b33144f8a90cd2623147c91d29c4c8d90e31864e96a0dd18a5d85e8d92b49c8678c51fa4e4568bd2546486f9352d4b9)
(br 86
closed_4_18
(br 110
(k 8 20 0x304808d11aa4a87485a8d52546d8c52041b64a88133426a4446a92a30c790948d53145a93d0c531c6890a1823346d8d12642648a97218a2e45a9b209f2dc5a9010d54645c8809321d21fa2d46893e36d2909f18a364598db4b48493a18627c2646399612640892a6a27a6a90122413e3a4ac9aa1a22ac80a521aa27511284334658db0a7454264bf16a16a455312444e43a4950b328a4d4810d534434c688a316a428749b22a24e46c9350e2344790d926a344990991464245a92222a2645a87118a404a10e92e4bd04e8b910a334e908097a334a324a18a488a11a21d2608929aa1aa448689fa31c8d15b1a236c12a628d11b69a868a3a17e34cbd0cd3645994a1d236c3a48d0db23a988b712516a4f89117218e4045f8a72f43a45b891294a9)
(br 84
(k 8 23 0x13e4246889923259407a12c3a9096c43c8b90cb4f42e4bb33c23c7c91a0bb2e4749fa1824d4928509966a83550931c1966a86f0bf37c5c82dce917238c8ea1a4549505f8cb13e6093123240432cb922a1964486a8a1262909ea121354688c10e71a24649d1fa5982422e9aa204538f907f4648698a08088a4596a1ea3646a9091c636c8a86ca4a0fe5c88091d4a41d24299e4842e4749be2d4a501d50d4745d8910e925c7a89f0bf1c637d310d51965144f91d21a508c70c542427c489721ce31c5fa0217231c7c94a2d4bd08e8712dc658951ce1ce6887e98a64905)
(br 82
(k 8 19 0x4648093524a0d72dc1e5210cd1ae599b20da2048a89326a20a679012d4404f51391261b2479651ce30c418669d21d25387e9666283146690d3a4464628b319a474a33442721d4c51862d45f8629067187e9151ea3448088595e4743f5211c66488687f0a334433ca88e71fa4a8748831926287e8e9292265350df4a4344629f219e4a48e942364bd0e920a31c6485b88b1be4a84e90d4045185b8e93643f52110d10639c405351f25e8d12e44345c8629d2264474598992f42bc4c99222a92a1216e4645f87491933c848869951ce688b2895116538738d15244045f8f50ee2049d1c61a233c7c8d31d26287a8d11c65e82fcd119e35c8096a1c6648df304212748c72420bb2bc4e8df1e44a4871922524a88c99a142254668b3494464488fd192334b50c9304d5)
(br 80
(k 8 17 0x2dc37c468af4a42549d08329a3e420c4f89517e968bb0e923a949a217e33c4989d1ae19e7c8a48d31c63447ea52444c109510e1124e8fd4044948c8d506aa4a598d119e2345d8951ce6c86a8990fe5b4988868993043d4d13340d69290912639c678c306aa0a988cd1052ecac8e30d51c66098a13a314828638cf4947387aa021ae3e4ab09f202444c309534c264a893d09d2dce90993346c9720ea17e688891fa0bf2cc9d06a93a6c8f90c116e32ccf20219633c3897235c628cd2d432c7c86a9062621a2438832123a8948cf18e4886f9761aa9e86899a1c64447384f8ea60822c4192a1d4488ab27a334b91b60d3444bf0d51591c4688df2d42d46a8bf3a4bd)
closed_4_23)))))))
(br 6
(br 116
(br 86
(k 8 25 0x708dd214a48e70e15143e46d8c5294598cd30418a4647a9821c6334e11152052d0af1ea25c3f8cd2440ec319150932c46288104527d0904689b1866086a95e14a6994212d1328e9311424644d8dd075424bb0c715e30c3e4ab1662ece505d8a526a39c6e9013047297a14130431cd325a244d70c514e454738dd19a394d90811711c2aa8bb2822322643588d122485350e122a3e44b0c121a454951ba1766d8d91ae548ae8a11ce374485410bb0db2fca91c2282628d72124e86c87092e454548708d92925d8e52e41c25789f26a1c2599150831c25089b1552ec6e8ac8951ba6189a9ae36cb50ae9a639434c9d16a1ca488a9242364d113508315629cc719a0cd50468a8a22a0e42a8c54b4c9)
(br 84
(k 8 20 0x528e5063a62ae94d04522a39cbf0f908134c8d0849ce394888c52bc2949888f36439c6c95d25a6a82345a8bf1147a97a38439c8a95d15e474728579aa3845e94223a2ec739151c234c9d11512a314718a54042f42fce711d09a2548088a2323e45088d4542f53510122a9684b4e7384c120a1123844d9111823e44c5151a605618c390e51a63a85e942045394911aa2d49c8d93342fc9c9411b63646b9ba0852fc334a116534c34cc720a374cf0bf13a2945e88d1aa18a739050cd11e3d4469011752f48e8328a511a4e88a4547086399e38cb9)
closed_4_32))
(br 114
(br 106
(k 8 28 0x1b8610ab18e3047d0ca262a894237c2fcbd18109a48427cfd2e432c4b9011b20b95247c8d91f4458812d42d45783f8df2e49905e8bf28423ac08df27a3e93138413e8e8ab17223a2e4b522433c6d880972a68508e10e12244c8e33344c4658991c6405350b71f232c678d710d2d432d3108f1fa5c9520bd29c718a10bd4448690e16e2e4498ab14e172335010b923a909620b71f4708bf04d89a1f48e86da4a21c709421b64493a142142578912aa15e5c8e13441566b8911c21425f86b91d2e43e45595e14e24cb10e13345e8cb214112538b51523f4688811b2648688688271b6268474a11922d45c8d11f432c870cb434a504d9722a45890d2222dc24d2d0e1334385311922949505d9b622436c52a6225413a71a4a55436ca70bb344484c91b246832ce3242384988d12021b63451514a2e425cd9097126588548e14f4ad)
(br 104
(k 8 23 0x1ce1ba548d706790e494a48c12d47085399a11139c6e8cf22421c929191161c24989b2e4186658df2741c2328dd25433c4b4e7135374991191ce6c8709411ba4d48286e96a5886e8b513d1c22ed592b42d4548d919a464c527216e20c6b8cf2443348884a9ea3846e8438c72e432cb52943846b4991621623a9111ae196529420669665b8fd1ae292588e113628c3046e9763642cd1918a4683e8518aa1c24086584e2ccac8a51722a46e89ea321be5f48d111254c9)
closed_4_40))
(br 112
closed_4_46
(br 110
closed_4_51
(br 115
closed_4_55
closed_4_64)))))
(br 116
(br 110
(k 8 22 0x17a22c32c2c44d9351564581151928c5c8c536418a2f48e98d12e728d92bc4a4524810e2444628e11b266825c4da0a1d44389494e3948e8af0a70af4a46c9051b64a86c98a3345c8e13043945c8b718a1b2564af0cd4a46d8ad1824e8659251c205b125290e522c384a318208a384b11b65a85e86689d1625b8db0ee3648290d2a4364888cd16a4b43351d1c23948090d2441726c8c5152334868e509e89b3945e8cf47426464a5a1ca334618b518a948cb1c24287282d99a1ca428911013046c8ad10116e3948695e21a2dc57952508d5)
(br 108
closed_4_65
(br 102
closed_4_67
(br 98
(k 8 17 0x1662b45889339c4f4b904e8bf39c5c91a0c938c4789d22a26c4648d0c92225585e9727284542aa924442228a95d1b42e46a8d1215091511964e4204648268c92ac4e48f39405f1c5310f631cd34b429c9e87c9ce1b6458af0bea1238c7f09b394c10658b14547288f0fe19623d25036926444598c129c4444e8c14b44545993e1724f44e9325a88086a9a61962f46a8c71a6988e70d329431c478e72e43547393530c31c3e8c31725a8224e522a4252d2a42342cc968bf39c23a6a9611726983890122a2bc7398218e34c4a89924a27c8096a11d2bc659ca212394d112d1ea2d4a9192488739510bf27ce1)
closed_4_75))))
(br 114
(br 106
closed_4_80
(br 104
closed_4_81
(br 102
(k 8 20 0x1862321baa485bab2428659292823e8618c52244a9820e25142dc388bd4446d8c524423a2acb72da35c629720db2dc568c109b12231460a224083d88929a4346e8438c323a33d29172504282888d74c46095218209b36d110cb20a5493523a0aea92658a72f4a112508320a464c11661825491a0cf4a4628b910d20a988db2c417a889051ba43426ab089b18e304c30cf1ba304a91622e49906195a26c5f85695611e9a8a10ad1424a88c93a23a304a938417e38486982648f9060a322a4b68990c31428882a96d152574ab1c238ca5)
(br 100
closed_4_82
(br 92
(k 8 22 0xe31b63d4c10fd1ba36d21149252385191b21ba364628ea1823f46c8448dd0ea364ab0dd27c3e44d8e14651d0dd18282828c479c2314564558e717e4d8dd1ae37c810378df3846e87097e36c2bce30db1c63a86e90235c7d1411662fc70a2a11e37c73a8a0bf1ea388719224045d87e9c235c9d0d91be39c3046c9c240430c6093653437c6e966314374f920a24a9684d8e1274a907091d49435cc11fa5087082b69c8e14744488f13e30ca29163e4488a29012cc495490e70811b29294526c3f4a12f422c618e70de3846f86c98217a305150fd284a50c113e36c5e85e98e3644048a8df294ad0a11ce38c38c7098e2ec6b86e86d0fa2029e9823f4292ae89f1be8c8638e312e30ca50f9136284a68d72f4384619212b499070a725446b86f9253e43748a92624a3754117e1fa5d8928df2cc3f46ba6216e3f46395a16e6c8568fd294b1)
closed_4_88)))))
(br 112
(br 102
closed_4_89
closed_4_97)
(br 110
closed_4_103
(br 115
closed_4_109
(br 113
closed_4_115
(br 92
(k 8 25 0x1963446c8d50950954446c8d10d11aa9c9621aa1392c4448d92f46595e0873444285f97a2ba6aa6233c2f46a93119e948628bd49424a8e8d525212c2f49119a5488e8951aa314ba9860d1424598cf1b20ce6191a05914531444aa22f4314811a2434c90c515225a988a34841562ecd529a2cc1126a8c510e588c91a21925ba7a059a8a4e5510ce27d150cb18627c928d526216e598629b23244a4618d94545d9420cb18a5e8b709ea8a6490d09e8a891165d7117e33c4a8bd30c8488c8d91a69c8868c93442fca92744a46794514632c3550917e2de2f4868bb32436494921284474ab2941a66a9551921a25548124a272494bd0bd4c459864a2a17a548d919e162324a54d44e44f8d52422a2334d121a0a116233d454644b4508c32ac3248694a4c8324cb142354358d1146484334539565a86c8b717a33c2f531232484ad)
closed_4_121))))))))))
end Case4

namespace Case5
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 5 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 5 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 5 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 5 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 5 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_5_0 : ClosedState 5 238 (0x2200000000000000000000000000020, 0x1000000000000000000000000000000000aa00000000000000000000000) :=
(br 87
(k 7 17 0x166a78cb1171aa69867a860c51aa35c4922c354698cb1b63fc678d726c33c8f92b18a8d84c9171a6978959171a63546794611656c45c4e97a27c6d8d72ac33c958930e24b8a18d322e4386d8cf2dc3746d8d71a632c6794b182538d9)
(k 8 19 0xdb13326e13622cb91822c4cf20e17221632d1f0d74bc5886d96a41c9f1fe0cf26c6986d93e3742d4cb21c1b26b8db19e41c668938d52c48b91e16a35c568d31b619e34cb125c2f47f9032163346985ea4623e3752b22e41c899460de25642c6b90e4fc1aa9394f2164f8448b113251c6e92e45c1368788b19642c8f2cc60c6789ba6651c6d8548db21c65c8b226069a9e0691e24e36c45936314598898d716626c930cb09d16a818db1664f88194619a44c528ff13e4b96e26e1dc35d231a22d46c8db03489f1c4c79371a25e8dd18a2464cc6e92718a5b9070d913e33c6b89532c36c6c8d71ba46c659665382165e8c925c3043b90b0d91fe3548591a2244a8b929c2161c44ea3e374918d527c6b8878d711a374b709d1ae27c4696620e43c5b8b323cab))
set_option maxHeartbeats 8000000 in
private theorem closed_5_1 : ClosedState 5 238 (0x2200000000000000000000000000020, 0x1000000000000000000000000000000000a800000000000000000000000) :=
(br 93
(k 5 10 0x8789f13f19e3fc9b96e12e13ab386a89f57c41c990c942c5b86f26c2dca709d25e2948f8a716e37533)
closed_5_0)
set_option maxHeartbeats 8000000 in
private theorem closed_5_2 : ClosedState 5 238 (0x2200000000000000000000000000020, 0x1000000000000000000000000000000000a000000000000000000000000) :=
(br 95
(k 6 17 0x588d319e36c8589f06795234c5889f1a2438bb0959a611caf8710a63449713b1a234c5291e19719e9989f1b65b88f8b71fe35c9b0b71a259855c6d8d7274448bb2ac47ca705388e32caf03ca3e4dc5b8d31ae334a3)
closed_5_1)
set_option maxHeartbeats 8000000 in
private theorem closed_5_3 : ClosedState 5 238 (0x2200000000000000000000000000020, 0x10000000000000000000000000000000008000000000000000000000000) :=
(br 97
(k 6 17 0x234978dd13e214939171aa18a5b8628cf2bc14a818b30af45c588cf196478598b521633c9708916232c6790e1a61a68b89113e1aa5491b29c2144f88d17e2b4579561fe46c938cf25641c699461ba2b4bb)
closed_5_2)
set_option maxHeartbeats 8000000 in
private theorem closed_5_4 : ClosedState 5 238 (0x2200000000000000000000000000020, 0x10000000000000000000000000000000000000000000000000000000000) :=
(br 99
(k 6 16 0x20c1a69d8cb27c578838b529c19653c6d0d629c6791612727c9594715e33c93058a9e1f4568cf1b647849a2e19e45c978d721c32ca38cf0fa2b4ab92e1ae5f8278af16223c628bf2cc2644a91315a558bb)
closed_5_3)
set_option maxHeartbeats 8000000 in
private theorem closed_5_5 : ClosedState 5 238 (0x2000200000000000000000000000020, 0x1000000000000000000000000000820280008a200000000000000000000) :=
(br 75
(k 5 9 0x13e1964bc429072fc2fc8f0ad2662c4609de15a57c838c312a39cc70ad256304cf)
(k 8 19 0x3b8bf0688c52fc3bcc724c45c5f90b0d13044ac7087754c32c7089e0ee3ec77862aa63d86598e4f83bc628b527c31c6298624e3153720e18e738670cb1265f906017c9f3046194f39c1c24f88d2d4295171de0bb51c549173546584bcd922e4ccb90cb1c26394e0a129c2347d8d549c658bb107334335330610ee31c4a8bb2e42ecbf0d517e6186389321e32c5d8a93bc8f07527617c2048d8ef27c42c9191e1de668958c51a220cbf08f17e618778a9162314738c72464983bcc111248ca70c517e4ad0709f17e5d90e15729c4f87b0a114e4185f8a71421a49306b0e61ec5d91e0c72e48387b13e2945f91b53c46c5395721e2ec891626782949991e1dc628d51122e411e938ef18a32c448b929c1ac778c331c29c5d9ce18e39c779372ae6789d8cf0cf29c5c90e3ec879160b51de5d8cf0b530433c6c8ef1ce5686790729c1dc81947176918304ef1aa2b43548f14e548bf0a71de1d4cb11b3149b))
set_option maxHeartbeats 8000000 in
private theorem closed_5_6 : ClosedState 5 238 (0x2000200000000000000000000000020, 0x1000000000000000000000000000820280000a200000000000000000000) :=
(br 91
(k 6 16 0x639530ae05f50b2665289f1f60691e57c5c8bf19e2a62645289f3344ec858738a65cd4f08f19a2ec5aa8e12a39c97)
closed_5_5)
set_option maxHeartbeats 8000000 in
private theorem closed_5_7 : ClosedState 5 238 (0x2000200000000000000000000000020, 0x1000000000000000000000000000020280000a200000000000000000000) :=
(br 123
(k 0 0 0x0)
closed_5_6)
set_option maxHeartbeats 8000000 in
private theorem closed_5_8 : ClosedState 5 238 (0x2000200000000000000000000000020, 0x10000000000000000000000000000202800002200000000000000000000) :=
(br 87
(k 6 14 0x1dcbb1264ac5f917136364284498a708b8cecf8d931c204738bb2063d832ca71761dc7790323c2ec6c8b11de4b8364c712e5b8538a111a4accf)
closed_5_7)
set_option maxHeartbeats 8000000 in
private theorem closed_5_9 : ClosedState 5 238 (0x2000200000000000000000000000020, 0x10000000000000000000000000000202800002000000000000000000000) :=
(br 81
(k 6 15 0x609de23c45c9b1f618a5384791b2d418a49a561ce254958c531c26e17c6692655c4d97e18e578b70b12e47b907)
closed_5_8)
set_option maxHeartbeats 8000000 in
private theorem closed_5_10 : ClosedState 5 238 (0x2000200000000000000000000000020, 0x10000000000000000000000000000202800000000000000000000000000) :=
(br 85
(k 6 15 0x41cbd88920645c6388d9de1aa2b4859620e72ec818b122e31c668ef22c4bc668c52564f86a8810c52344f8ef18e538628c71de21e529960ef45ca38f52421b23bc8f196578818a919a5b8f7)
closed_5_9)
set_option maxHeartbeats 8000000 in
private theorem closed_5_11 : ClosedState 5 238 (0x2000008000000000000000000000020, 0x10000000000000000000000000000202a8000000a000000000000000000) :=
(br 85
(k 6 14 0x192192449171c21f67387d91743c35470abe1de5d84084b1de3844697e0b120e1bcc511a30c7093e1ce2fc7d90f226598438c322651d2f0e71f6364235331ee6584a917192384a7)
(k 8 22 0x32c6a8b108b96b27c2b432d172d6438b350c21c28e41a4619a12c71a962069d8b32dc3345c8e7143162439520d62e41ec812060d92e45b92aa78334571c63149987193f52c56c7b07a8e62443d88318a2a42995f4ac6c95e0e32dc4f86586b4ac2bcd549c2e45f8b305f996438659032bcef1f617e49ca78b31de38c7da3611a32c6a8939c6276728588c11c63bcaf21e3ec8b046d4f21c4193f21e27e3b83685319a4592f09d2bd130c91f625e9d8ef03e92a1ac72a9e11a4581dcaf29e2b477a961c63bd330e31624c8838e327c3848390323cc303b31619caf8d51322a45f8b31c21863ecef2ec1162443ea0e16a4f8728e330c53c5792325e648cb1c25384e8af1822fc878ef18a3ec918898fb29c384bb1b235440c7d9621ce46d3304aa9e3847388f30ca3))
set_option maxHeartbeats 8000000 in
private theorem closed_5_12 : ClosedState 5 238 (0x2000008000000000000000000000020, 0x10000000000000000000000000000202a80000008000000000000000000) :=
(br 73
(k 6 14 0x6488d2fe48c264598e333420c8386494e57866abe15e0fc358b51ea4f83dc66a8e21e408878d624e2bc738a647839c6740c2649593b14e53cbf06c91a20c5a8d53bc2bc468ef0b12fcab0b71523bcbb)
closed_5_11)
set_option maxHeartbeats 8000000 in
private theorem closed_5_13 : ClosedState 5 238 (0x2000008000000000000000000000020, 0x10000000000000000000000000000202a80000000000000000000000000) :=
(br 75
(k 5 15 0x15a56c599ce43c5587d2963846188789d16230c9799227e1f47d9c628c38c7d95f0e32267387746c0f4bf)
closed_5_12)
set_option maxHeartbeats 8000000 in
private theorem closed_5_14 : ClosedState 5 238 (0x2000000000000000000000000000020, 0x10000000000000000000000000000202a88888a00000000000000000000) :=
(br 97
(k 6 18 0x2ac7d1662f44b92f089982738c51aa24e354599ba21638c3b8859ca3542f4bb2b618241c5d94a244978c51ba1ca45c7da4e32c9f06592f3dc5d90721c1aa3743fc7d0b545c73a06478ef)
(k 8 17 0x1c6878d91523391e3bc728958dd2262e4770cd0e748c5089113a4ac5e93e1a359c7b8c90e521e5a8ef13e4b87b90e1a212e7286f18a0ce4788711727c25c52a3e3fc1aa324f738c19c21cc139c26cef2ac2746e90f15a19a3143294f1420ce40c9f8c12d46e88589b1562646e9ca4f86088d93e7787b8345571264eccd0a130487065a1e1ca32d270e118ab188b29613652cd923c394e30899ca41c878648d526c6888d9de384971ce598608cd11e2b4648ff03849d3346a841c5f1963251f25e3dc27c72a363fc9b0529ee3346c8838d651c39c6490f0cb1928f9363852709b1ce3747090f09b2f4930912262ac7d90f42c39c6e95207727e49c8589544ca185989b16a4f8668b316a9b88792616324c4f91e37423cab3bcbb))
set_option maxHeartbeats 8000000 in
private theorem closed_5_15 : ClosedState 5 238 (0x2000000000000000000000000000020, 0x10000000000000000000000000000202a88888800000000000000000000) :=
(br 81
(k 6 16 0x7b82be3ec9b43c4f8f70e53444fcb51525d8ff20e1ca8b87f8951367785e8ff11e45c40c688e118a4f9071ce3bcc3066ade4fc6e8ef11a3ec8392b1ce38cb3)
closed_5_14)
set_option maxHeartbeats 8000000 in
private theorem closed_5_16 : ClosedState 5 238 (0x2000000000000000000000000000020, 0x10000000000000000000000000000202a88888000000000000000000000) :=
(br 83
(k 7 21 0xe5054a061a2729370fa20ca38ad0e545c718c91aa6188589f18a73841c7286924639c9b05c9365a88994b34439c6a9525d8648c33bc22e819fe3ec22638c5a8ef1ba608e50c3364a10619133dc30c779b222630c970d11de3ec7f9763543548994639cb306189ba3e1f4a78b311e2ace506d22e4cc5a9b239ccb)
closed_5_15)
set_option maxHeartbeats 8000000 in
private theorem closed_5_17 : ClosedState 5 238 (0x2000000000000000000000000000020, 0x10000000000000000000000000000202a88880000000000000000000000) :=
(br 87
(k 8 18 0x3944c8a913e38c589961ca61831471a1e73830ce50e543c738e313a5981dccd04ba1e41c648e71f63fc9b1864ccbb0ad0e72ec308c51472cc8f8c91fe1ba2f48ba568d8629271064ec2a4478930971264d89d9062546284f966668384852ee51cbb11f3fc658c33bc3945d82a4bb18a30c8f1ba26c7789f8f729e27c4a8dd1623bccb1c65585e8b3186254569171ce38c38c839ee18626c778ff2ec394cb1f6538588c50931ce878d51c618645c959ca51903)
closed_5_16)
set_option maxHeartbeats 8000000 in
private theorem closed_5_18 : ClosedState 5 238 (0x2000000000000000000000000000020, 0x10000000000000000000000000000202a88800000000000000000000000) :=
(br 91
(k 8 25 0x1ee0dd27c9ba1e1ee1ca4fa4e1c632c0348f2069f8374f709f1ce6c8cd22c43c588e329e32c938fb0e32e46190b4cc1ac628418e740c770d921e2168f9131f638c30ce528c05f2d4618ff3942044ea1e1ce49c449b24d849ccb13a3847390f13637440c5a8ff1c25e9132164b832cf719219a5a84b9b21ee689260a519c9f84da0623c6e8c33bc1a230cf70933345487721c42c17a0691e1ca4e87313f56c394e31fe1fe498718dd1a2518a915b1ba9b9760931de384659fe45c1f62c40d23cad88188f4fc718669031c64d8e70c51c65195e0811f632c488d11268789590b27e48ce506190b3dc878a349c27e54d0f1ca42cbb51c27e668878cb11e3bc7389b13a6c86c8b9394ab05e8d1394264779b29d89d87f96a2947186c9722ac7d9131ce53830ce522e3fc778a5953334518e70d9274b3)
closed_5_17)
set_option maxHeartbeats 8000000 in
private theorem closed_5_19 : ClosedState 5 238 (0x2000000000000000000000000000020, 0x10000000000000000000000000000202a88000000000000000000000000) :=
(br 95
(k 8 20 0x7b0ae48c218753bc5e84ecef17a448778792cc55cc51c60778e62f56324c32c838cd0cb0f64dc95a662ac618c510f196428e33dc1f6ab93b46c2825e84d90a32c508598e320e32cf70d13053f0730be26c6e88f84d98a354619ee304a30f718a2a41de4fccd21cb794b0d5156ab82a4f729c45c45ca914e3bc9b0e528c2c471a3619a30c6096609343cad2bc314688a315e7387d8dd20e27c41cd10e71aa4d8f71de50c39c559072bc374b30ff20e42c931c65d826c7089309b47ccd14b19614c619ee1c26086089b1aa3fcbb0f72c43dc9f9c627e2567296e16e30ca196634497)
closed_5_18)
set_option maxHeartbeats 8000000 in
private theorem closed_5_20 : ClosedState 5 238 (0x808000000000000000000000000020, 0x10000000000000000000000000002000008080800000000000000000000) :=
(br 85
(k 5 12 0x728992060b921c618f74ac7185893f13251c6c97e1c6364831b61962d45790327c3645090726c4acbb)
(k 8 22 0x107284628e317e4990311f18641c718932a62b48b94612f17e4987f36c186499ae22e24e2949317e6586d9231864eca786989935cb30b31232fc5cc619a625248883ac61669b8619ae1ca3146b8d344c4bc5f9b643c8b0c3116166628950e324445cdb0570e638d2f20641891861996146ad8618e54ec6d95e1b63062546d8c615e38ca10c335c3dc529071b65987195a4d8598d70898b3284bd18a1ae18c498db2bc7185f91f18a5692e1ae34c35d3b0cb36c2cc938d73142c45aa8e1665c835d3b1c64ac9198647830c9388d19a5c81722f99636d3f1aa0b930c6d97e13f172618db1463d848cc344c32c970db14632c5f9362566981e4a10b9226458db2bc30c5c8a920e71820cc327649c4b9172262bd1f0bd35c48c71a5e43838c9b0b51864885c8f617240ca58c322c48c6199625e6d8899272c45793e15a2d42c49391e18a24e7196f122ad86ba6e27635ca58e52ccbb))
set_option maxHeartbeats 8000000 in
private theorem closed_5_21 : ClosedState 5 238 (0x808000000000000000000000000020, 0x10000000000000000000000000002000008080000000000000000000000) :=
(br 83
(k 5 12 0x1c61c65089f15634c6b89b0b525438cad1b624638c698db2cc324bb)
closed_5_20)
set_option maxHeartbeats 8000000 in
private theorem closed_5_22 : ClosedState 5 238 (0x808000000000000000000000000020, 0x10000000000000000000000000002000000080000000000000000000000) :=
(br 99
(k 5 12 0x878bf48c438931c60a348c5590210e30c950bd4bc17e3393f54c6b8438931762ad43)
closed_5_21)
set_option maxHeartbeats 8000000 in
private theorem closed_5_23 : ClosedState 5 238 (0x808000000000000000000000000020, 0x10000000000000000000000000002000000000000000000000000000000) :=
(br 91
(k 6 15 0xdb1523643b8bd11f2842846d8c721c6b8508e3116498bb22e17638c6c8db2bc5bc598e329c35c5d8db1624f8ab)
closed_5_22)
set_option maxHeartbeats 8000000 in
private theorem closed_5_24 : ClosedState 5 238 (0x800000000000000000000000000020, 0x1000000000000000000000000000200aa22228000000000000000000000) :=
(br 85
(k 6 15 0xc11c22d46382fca32367f840cbf2e4438499572069b84293e1f648c8f107286182638a12ae7391f11b18e2d45e8e726c22639c52a0631c4a86c8e13943647d9465b8e3)
(k 8 20 0xe73649191b1c66786e8d119a2c49184389721623e5192338c38c978b11822d48305c8dd28c839266384789338405698e73937172374e31b232470916049cad31ce31231ba8d90f14218e688fb08f9462b4a38cd1f68191326c17a7f9271723ec1aa608d112626ce714220628c438e71363eccf0978cf44c9389b24631ce329c44c6e86e88728c324358e51ba28c6382367b8c94ec8f8a336473936192458718e72163fca508f1ee7d8182519a23841c2a98d911b3249b43c26c648739b213644d0f1c238c7294e1f644c71a8e22639c26d0f1ba38c93051a3623c6a8dd22638d172dc3dc4ec3fc6691620c958e740c2dc6a87b42c2dcfb0fb20639c39c6a8fb2e4a309392331ce306c96e4dc938b912741c548549924d97e0648d53047b8a59133ec95873a065b8818c90f626c324811f62c48597e19226c7099e38c9f))
set_option maxHeartbeats 8000000 in
private theorem closed_5_25 : ClosedState 5 238 (0x800000000000000000000000000020, 0x1000000000000000000000000000200aa22220000000000000000000000) :=
(br 87
(k 7 22 0xe11ca49c3444d8e116a254cd18a234a320e216558a10859221c260c9b09b43d1b08d98e51c5f9c61073443448b8e746c830a50a3304a18910ff384156418994ec344a92dc0f655c6292626c608728d12ad130dd24618e5589193620c62a3e10f2e4a58e311a1c66a8438c946c46c6e8e147ca707f8fb18a39c419821f6558e32164b8328608d52e4418dd17351c24c7d8a51062ad0b1c64f903)
closed_5_24)
set_option maxHeartbeats 8000000 in
private theorem closed_5_26 : ClosedState 5 238 (0x800000000000000000000000000020, 0x1000000000000000000000000000200aa22200000000000000000000000) :=
(br 89
(k 7 21 0x21e648c720e45c6781bc4894719e648a517e3344f8b940c718728898fb3642fcc719a49843c6f04f296898831ba5e8708d923e20c8b90f0ff3245f95e1f646c5b8bf1ba40d3f0fb0fb25443c7da7e214a78468e119e4894e14b0b717e4d89324633c70a0620e304cd12f3fc11a228e12bc7194219a38c21e6094240c3647d97e12246c728ff3243fcaf25c3646e8fb0e526c9b85e90e1b25f89909d1f6508b90e52064f8e32ac3fce7)
closed_5_25)
set_option maxHeartbeats 8000000 in
private theorem closed_5_27 : ClosedState 5 238 (0x800000000000000000000000000020, 0x1000000000000000000000000000200aa22000000000000000000000000) :=
(br 93
(k 7 18 0x8d86788f0972b44bcb738433ce704e96e2c439c508c92642748309da7e498d91c66685f8418c718a2fcad29427645ccd12a39c81851cab13a858e317e578384c518223c5f8a396238c46d0b27c46c3947d8a52dc669470c11c28586794616e24c6895a38c4ccc717e39c9b05b93b334638fb15a13a858cf52c7f860840d3b0d645cb711e3ec3ec8b93e1c2558c717e2d49794e0d928c8d85914224c33c728c722e25cad1ce3fcb3)
closed_5_26)
set_option maxHeartbeats 8000000 in
private theorem closed_5_28 : ClosedState 5 238 (0x800000000000000000000000000020, 0x1000000000000000000000000000200aa20000000000000000000000000) :=
(br 97
(k 7 20 0xe510731c2d48504898e3948b0c71fc11231ca799b17e728cf1ba41c5a9460b91922dce518e548719ce0bf2741ac438fb2dc16a9da0e23e528e343c20e6387f1ee1ca4292f0e50e521e498e7142549661ee55831c689aa31652c7093b2dc384a317a1ca5595e16e3846789d8fb4bc559760b743c7d8a124633c43cb51aa38c3ecaf21616e38c9392f1f633cbb1ba2ac8f09191316e7b90f12238c9f)
closed_5_27)
set_option maxHeartbeats 8000000 in
private theorem closed_5_29 : ClosedState 5 238 (0x800000000000000000000000000020, 0x1000000000000000000000000000200aa00000000000000000000000000) :=
(br 101
(k 8 25 0x103236c19270bf11c394a30f71b26786c9c21471462e4959b231c5f8f71aa1ce354678c749cab0ad112236678bf1f6076354ab1a24b84d8ab1462a628c971065e833d271563848f9231861ce2e4bf4fc26e5588317e39d4312705a9362ac4489917e728c34ec1867b84c887246638e324c10e558951a22e4508fb08718e738e31864787b8c72ce23c6788113248c17e7294217271828c419ce2e467a362466c86c9c24589588315a2d421c971ee6285c94b1364dc4dc83a0638c9f0639ee17e8187b8c318e45895903274b70fb2c626c4792718a16a9d88b8e129433c7d9225d83653f0ab11e385231231b238c950e51c62e53b0792069b87ba2e1ca364b710b18a5d82fd0b1c228c5c8d92646186c93e578364fb1060e6394ab14b1724693b18639c1ce0cc8d2765d8838d92bcb3)
closed_5_28)
set_option maxHeartbeats 8000000 in
private theorem closed_5_30 : ClosedState 5 238 (0x200800000000000000000000000020, 0x10000000000000000000000000002802008000000000000000000000000) :=
(br 83
(k 5 14 0xc154ccf22e12a22c718cf21c9b87196e19a2cc9b9261824ac678609662d49f08b26c40caf11b2e4558df)
(k 8 24 0x26e17612217c7f2dc0fe2c4bb1172dc7192612316e50c7194f51c3b8cb1b25782dc4995729e4fcaf2564dc5d99e12b19e8b8df29e26445cb71ce5185b8c527e40c528e708b9021dccf067b025b4e323c28e314819469381bc9d96e37c6a8ad19646c678b10d917223667a4e4f82dc2b8930de41c73a2e27c13c54c6f0ca43c6c99e1927191619e164d78718d91bc4292b0cf1c64ac3e93e5f8319530c911437c790b71222c46f926598b18578a524c3145b8991c65689f11b19a0ec658bb33c2dc738b5236598bf26c196678bb0c145c3149b1c613e6f87397e126599061ce13e958e31261966784c89b2bc970b70991be2dc8b92a12a2ece304d98a4589f0b71360f2a189f2cc4ac898851365f84d8bb16e6786f8c520c8705989f2c47194316e214739a61be16e678e30cf224334648b54fc2d46f93e16e8b8628bb20e2fc4f8e31bc44c4f9a618a27c71936126284878e32ccab))
set_option maxHeartbeats 8000000 in
private theorem closed_5_31 : ClosedState 5 238 (0x200800000000000000000000000020, 0x10000000000000000000000000002802000000000000000000000000000) :=
(br 99
(k 5 11 0x1c645c508508c524c2c489a462cc2848b0951662e537136166324699561622e4bb)
closed_5_30)
set_option maxHeartbeats 8000000 in
private theorem closed_5_32 : ClosedState 5 238 (0x200000000000000000000000000020, 0x10000000000000000000000000002802a8888a000000000000000000000) :=
(br 83
(k 7 16 0x629aa20e3745c95f1f66f83146889519a6a8df1ba598314d51be1ce8591e1a239c668d528c1e42590b0a93545c88f1be54cbb0b31ce8183a8d50b32ce738fb0589661d47092620643cb393e1ce3fc7d8a91762d48f17a11647c4f90e658688668a313e48c8b88339c7f88f89f32c6fa361a240c408e71761dc549170bb3541963553f21646c9193e6188d8df19630ce3)
(k 8 19 0x10f1131fc872166a8dd0d150c52cdf10721647818a838df11437c9328e73826c4b97a2a4738978b194321c9190f2c43648f0871be2a44787392e3748789524c10739cb11922f4508870fe40ca985e8ff1be4990f2cc2f4e332c38c5e88b92f126384719be11f58c479a211721638cdf19643c870971be5983a89724e294a98b921e51c818df37442ce720e5186286293643c45c8f0fb22638c4786289341c8590f25c3f81aca3a7e738ff0448be4ec718628b92163fc3d37cbb05d9aa1aa568c119619a738838c5162244978bb37c18a7f8df0cd39c5d8fe1f632c5990f09fa0e6890e10e71895859a1e2ec970fb1aa39c5c89b85f2466290b28cc30958df32c6187f92b2e413a32487a0e37c37cc309d49c30c669273fcb30d50fe37c618e11fe5d8e30cb0be09732c932261365d8dd0cb1c62ed3b08b136384ad1728f88f9670c32b45a9a220e44c458a324e43c274bb17a42ce710723e2c4738df3049f))
set_option maxHeartbeats 8000000 in
private theorem closed_5_33 : ClosedState 5 238 (0x200000000000000000000000000020, 0x10000000000000000000000000002802a88888000000000000000000000) :=
(br 85
(k 7 16 0x22e568a32c6324314688e343c9710f06498a3849790b0b318a4da0e15a384599fe38c870b31523447190723c46c918c31923845993f0fe13a2b4b3a0e2247193e2162cc5e8d512a1a24f9be22e43c6e8df20e4fcbb01f51f1fc628c32862a4598df2a620e498bb39c20c598c31c622437d6311f1662d4689171721aa4e8e343c41c6fa8e1be354b193f2eca7)
closed_5_32)
set_option maxHeartbeats 8000000 in
private theorem closed_5_34 : ClosedState 5 238 (0x200000000000000000000000000020, 0x10000000000000000000000000002802a88880000000000000000000000) :=
(br 87
(k 8 19 0x2cc718568d509514e39da70df2562f4738961862ccdd11c38c618b312f22cfb05d89114e61943106106598ee1be38c7391a052a3e858ff1ce41c7d8738ff20e598689c618a30c408d51c6959460df45c4a8bb1a239c7188d28630523061a0e1867f87f8c31aa978859ce4f810e29d2b1f66f8959aa1c250c6a8c34fc5c92f32c3543c89f10b2ec24c4f8df1ce5685e9723ec718628d53047f8719964d86f8ff1f62c621cc30c524c6586f84ca5e5e84689f2c4858e325c15c838e713214653d1713e17a314930491165c8689661be5d8cb0d108e53c4f8cb1724e85c89f2c5130c122e38c688991aa44c4d8629ce55903)
closed_5_33)
set_option maxHeartbeats 8000000 in
private theorem closed_5_35 : ClosedState 5 238 (0x200000000000000000000000000020, 0x10000000000000000000000000002802a88800000000000000000000000) :=
(br 91
(k 8 20 0x19a5991719713648d031c60c51c69f8cd1522cc4c9921aa50c919131c620426c9ba2e9786488b0c52cc71a8e19211340c7d8ff1aa5688ba1e254ab08728e2cc718c919a4b844d1716638cdf061a5e10e488274c51aa38459a261aaa38648e143c3fc87a4621e4cc71996498e70cb19259ca38ada2e19644c770e31ce3fc9d12e5d871871a5e1c6439130e324c44c8b206578a386696630c384658ff54c919331373647184e8ab2ec6f94e0ab8af3eca79371aa38d1715317238ca716636473881976518738479961ba3ec6497621e41c5c94e2463ecc1146196818e30e70de3ec6e8df2cc9f)
closed_5_34)
set_option maxHeartbeats 8000000 in
private theorem closed_5_36 : ClosedState 5 238 (0x200000000000000000000000000020, 0x10000000000000000000000000002802a88000000000000000000000000) :=
(br 95
(k 8 24 0xe321c16e818e11c63fc8b07c8c340c37d331ba558719131b23fc830b751c2d4a38ff13a5983246f9c62cc30d0328e3f8e70389be32c569430ab1ceaf8a11fe8f81be5693b192438ff0cb30c12a658df14293a561862144a8e70c149c2cc709671c65b93e19224e818e323e1fc3fc619272c4970df12a2d50b0e31624fc6f84f8b732c2d4ff1a239c8f01fc708ce1dc75166344384618bd2d4ab8979ce1ce3fc8796e5185e8e71fe236858b14dc44c2ccb710e2947d8a91ba2062cc739561a239c9f0e71f65e93616e30c818e721611240c7d93e1baaf84cccb2165e8df0891b25585a9c618638d3705e99637cb129c15a618539ba1c6a38a121639c17a2950b15a374618e31b2518819561563ec6e936578568df0e3192a38dd14a39cbb)
closed_5_35)
set_option maxHeartbeats 8000000 in
private theorem closed_5_37 : ClosedState 5 238 (0x80000000000000000000000000028, 0x10000000000000000000000000002a00a82222000000000000000000000) :=
(br 81
(k 7 17 0x4c92313e2241f85e8b90a4658970d27289987b97a4582265394316e204458bd65c7090b0892be2a4c746c3eca190f11a244609230dd27caf053a6639448cbd4bc42c879531be93846c4392f1526389915e2d4708ff38c18e7b8df1a2354db)
(k 8 19 0x1ca324a70fe2dc478d10a994e254394b705895251c8f32c344728a515a3145388597e1ca898b724c37c5f83dccb23c3949316e6d8394db21e1335dc4bce51be6591b20c2fc4e85899645ce30630e60a146c9f8db38c9990b22613f38c6d8c920c32c5b8db1c64dc9991324c7098e17e4cc1caa987ba6611e419961ca49c5ba2615a2f44491316e6d86591724e384e309789d1b6719130e61b64187191324c7d98e45831c649b62663dc538c910e2b46a9963042f45b9c21627190b25c0db31c7b90b1423ecb70dd16a44c9189fa2e6583dccb1c61ee6d91e50c54c648e33343ecdf0df41c9b08b1ee16e858c11f61ca42cab93f18e5f84589718e44ccb0e536c32c919be16e7193e18e31441cd10d12266d849cc92f64d883116304304859f60fa21c7094725648c7f8db38c1fe898fb21648c8d8e327caf))
set_option maxHeartbeats 8000000 in
private theorem closed_5_38 : ClosedState 5 238 (0x80000000000000000000000000028, 0x10000000000000000000000000002a00a82220000000000000000000000) :=
(br 85
(k 6 12 0x3151b0b519a46cb99a21fe3844984788342c3146392732ca905389b16a65aa622e126668fb1bea186f8e50bf17a549b61ee37c6386a8e63043348305a99612c6d8ff12e548a98e51be31c8b2c4508e3)
closed_5_37)
set_option maxHeartbeats 8000000 in
private theorem closed_5_39 : ClosedState 5 238 (0x80000000000000000000000000028, 0x10000000000000000000000000002a00a82200000000000000000000000) :=
(br 89
(k 7 19 0x1133943946fa66244394998bf29644c8b13a0d618a2e4532bc1b66f8e52263449707f9be3952f0df25e44cb9a4e51c9d88593b1f61ee6d86d92e21c5f8952264d83746d9ca1b66f88928c7182dcc91c623454889a563845098e0a91a22444c92e44c5a8ff0521ba4a83aa5e6588589927636c37ca91c632cab)
closed_5_38)
set_option maxHeartbeats 8000000 in
private theorem closed_5_40 : ClosedState 5 238 (0x80000000000000000000000000028, 0x10000000000000000000000000002a00a82000000000000000000000000) :=
(br 93
(k 8 21 0x598fb2666f85c8c51be8d86f8b350c1bc3d95f0fe2d4cb05a996a583ece51822d4a307336653c32c5ca66838538731325b8608bd1c687827cb928638c2dc4ca965cc9b1fe16222c438838e311636c5e8be2562a4c70e343c5ccb320c5cc659431c613659a8e4ec3146e8a99f636c588a113b1fe998608a12647195605222e7d8990d52c4548598ff36c5b8950bf1c2559260e3196a18c11364ec4885b962256264ab1ba4b86693f16638c46c87a8648ca794b1ca37caf)
closed_5_39)
set_option maxHeartbeats 8000000 in
private theorem closed_5_41 : ClosedState 5 238 (0x80000000000000000000000000028, 0x10000000000000000000000000002a00a80000000000000000000000000) :=
(br 97
(k 8 21 0x13f18e0e22c47315b12c2b45f8b311c214ad8ad14e304549720ff46c274b70f75ad5311617e36c718a9a561ee59a8e0b92b66f8c70df3748ba9e09607c648db10e1bea78bb0a71667292e23631c5491f22e9b93b0df16e498274e52361fc4a8b314725c579f612a25c6f96b15245c9b8b5a7e1be4cc8d2460fe4cc890df266ad99612326e25ce50e343c2dcc714337c37cb326c1fe2bd1b1522fca18a39f62d6658728df2cc5089b1c65584392f0e333443cc70af1166f91e2b61b66e8548db4bc264cb11e2264d8bf2462865588d95e3eca3)
closed_5_40)
set_option maxHeartbeats 8000000 in
private theorem closed_5_42 : ClosedState 5 238 (0x80000000000000000000000000028, 0x10000000000000000000000000002a00a00000000000000000000000000) :=
(br 103
(k 6 18 0x43142188e11c644c398d10fb1c644c9b1131c238c931431f642c718b12ac4f8509660fe2745a9961be394ad8a122c5f829cc90cb50c59889186344a314713632c5f92312e284bb)
closed_5_41)
set_option maxHeartbeats 8000000 in
private theorem closed_5_43 : ClosedState 5 238 (0x80000000000000000000000000028, 0x10000000000000000000000000002a00800000000000000000000000000) :=
(br 105
(k 8 22 0x28c244419123443a8978811fc56c5099e1c6354598479525387191b2662cc87059932284539332ec16e688cf176176998e32bc2ec5186725e2ccab0810ea2ec50c6a8bb1128f8899664d8718af25e37c4787f1a2a38538324bd28e29c548ea2265990b25c1fc2f83e95e2ee4ec5791e2346f9b619215e568569132543246790636cc71ee0e333c5d8950cb15e53c979521523a8d50753446d8c71ca4985388312a28437c9b09518e478af0b924cc30978cf49c6d8e327644c20c478a91124ec4d97a3948b09715656c729270993046d91311b29c9d8cf1c637c9f)
closed_5_42)
set_option maxHeartbeats 8000000 in
private theorem closed_5_44 : ClosedState 5 238 (0x80000000000000000000000000028, 0x10000000000000000000000000002a00000000000000000000000000000) :=
(br 107
(k 6 14 0xff12619a2ec558cb26432c5591238c59c498bb14e2ac3046892e1962ac5a91238cd30cf1c651842cd32cc2365e8a310a314678e31666186689d18619a448a11c619a264304bd166698a315e418db)
closed_5_43)
set_option maxHeartbeats 8000000 in
private theorem closed_5_45 : ClosedState 5 238 (0x20000000000000000000000000028, 0x10000000000000000000000000002a820aa008880000000000000000000) :=
(br 95
(k 7 14 0x3742dd3f1032b41ee5b8e11be4982dd0318237c364bb50c2f48b8c11629b86285a92f1fe6c83989126e8f9461ba4ac8b8628b740c970e51be49c7da8e0b7264518a51fe25437c6c9262064b9664ec2c42b47f9b228457c438e11be5e8488952cc8f0df0b59be5e93b17640cab)
(k 8 18 0x35c7b8ad0d751c35c709131fc244589030588564494720c22e226cb8ff1f620c4a96e22e6b9360d734c355270d116a6f85b9ca1bc9307f8b747c8d9171ca3246a8568c935ca302dc9311a69835d1f126324e50bd46c34c4989b1ba6f90e1a23041fe729031f65b82dd2715246cd30b735c8f1031623dc4ac7298a1a6648d118235c9708b0d322e519632561a6648649ca2266a844cb70ca1fc9592e1be42c3747b9a64386f8e535c35c35cb71724c95617a1bc568ab0d51a66f86e86c91f28c7f0e51a63746f91e1a63948714b1ca4b828cb70d14dc448952461262e47f35cb314208f9124bc9589d12a5b88f90e2062f47d98a16e4bc7d8de1ee37d230ad9ae2d4648d3172558b308ba063dc972763fcbb))
set_option maxHeartbeats 8000000 in
private theorem closed_5_46 : ClosedState 5 238 (0x20000000000000000000000000028, 0x10000000000000000000000000002a800aa008880000000000000000000) :=
(br 109
(k 5 11 0x2065b8c10912ec7f87f9661b25f8498bf2464ecab07f1262847f90e1ae3944d8d116e4186b8b70da3fca3)
closed_5_45)
set_option maxHeartbeats 8000000 in
private theorem closed_5_47 : ClosedState 5 238 (0x20000000000000000000000000028, 0x10000000000000000000000000002a800aa008800000000000000000000) :=
(br 79
(k 6 18 0xc91032dc3948994f1fe384bd06c95b2dc45851a2e36ca78fb2fc2fc6e9760912de2ece548c3649191f2ac5890b0bb1726f93b1631ca2443dcbf0df35c5587b9724ecb30df18a1b2958c91ee4ecd3)
closed_5_46)
set_option maxHeartbeats 8000000 in
private theorem closed_5_48 : ClosedState 5 238 (0x20000000000000000000000000028, 0x10000000000000000000000000002a800aa008000000000000000000000) :=
(br 83
(k 6 12 0x36cd50b734c49cd11821a623c7f8fb1ae304d91071a62e428c6f9572dc7092609d2dc558bb11a48c364b127c3848197e284134728d70d74dc41c4293e374b3)
closed_5_47)
set_option maxHeartbeats 8000000 in
private theorem closed_5_49 : ClosedState 5 238 (0x20000000000000000000000000028, 0x10000000000000000000000000002a800aa000000000000000000000000) :=
(br 87
(k 7 18 0x418fb0db2c46a89b8b71ba6f85b9ee0569ba728df1a2384bd0df15a3047d8db2fc3942dc832762fcd709d9be394488db1c24ccb30bf1b63f83551b1ca29e6f94b27e5d835cdf0bf394404b51761fcab0d714b2dcb787f17a4ac37cb30df2ec9f0bb1f61b6608d125c13e5b85da0e37c3553334c81849c588df34c6d8d71ca2f4818688db304838818b32fca3)
closed_5_48)
set_option maxHeartbeats 8000000 in
private theorem closed_5_50 : ClosedState 5 238 (0x20000000000000000000000000028, 0x10000000000000000000000000002a800a8000000000000000000000000) :=
(br 97
(k 6 15 0x25c3f8b70df35c394a50bf17218241c831071bc528ff0c121d1f1b61be3540acb716a3ecaf0e512737c394af1b64993b0e51231ee6f86faae1fc6d93e1be28449cbd0df3746891e14a41c498a10d52bca7)
closed_5_49)
set_option maxHeartbeats 8000000 in
private theorem closed_5_51 : ClosedState 5 238 (0x20000000000000000000000000028, 0x10000000000000000000000000002a800a0000000000000000000000000) :=
(br 99
(k 7 23 0xd61cc648db17627e304728db0e24d88d89d1363945d8f60bf2f47d8a121c47c5098618211f46c9d1522b450906236538d70a11ae30c7d91e12f3044c88d11e0c94bc8b9372f48b0c512f2f4818a127c1328f96b2b64ec6c9be17e45c6d8b70bf27c7d9461c23149d8d925c3050b0529b24ecd30972064ecb3044c9d1ee5b87b94637c6c8d324c36c47cc111e4ec3886d95a42c46c468714dc708d31b22cc4f87291f28caf)
closed_5_50)
set_option maxHeartbeats 8000000 in
private theorem closed_5_52 : ClosedState 5 238 (0x20000000000000000000000000028, 0x10000000000000000000000000002a80080000000000000000000000000) :=
(br 101
(k 8 21 0x3d8d308b2fc3747290e14f18c2dc3e90e41caf0d51ee30647cb718a4185690b0dd21c629460c650c439b61ca2dc6d907132314970bf1621fe5d8bd17217634cb72242f48ba660ad2dc4b8fe17e53c5788312e6381f4a521647c4ac8737c9d89792b0f718e5b9171424982bce50bd1ba6f98614a2fc3545b8dd1f49d94e2062fc6488b9762bc698638d31ba51c5790e29c172af9be30c9d93e12a2f447cdd14230c8f0df14e142728bd0db41c45c3186117e5287295a30cab)
closed_5_51)
set_option maxHeartbeats 8000000 in
private theorem closed_5_53 : ClosedState 5 238 (0x20000000000000000000000000028, 0x10000000000000000000000000002a80000000000000000000000000000) :=
(br 103
(k 6 16 0x37c45c8f92720c34cb114716a34d130df2b42a66f8c91a65189d91f2fc276698df25e5986f90725e384899261be4f80f24189f37c698699622562f48d9461be5695e14244cdb0a125e20c21d131b6638d7)
closed_5_52)
set_option maxHeartbeats 8000000 in
private theorem closed_5_54 : ClosedState 5 238 (0x8000000000000000000000000028, 0x10000000000000000000000000002aa082a228080000000000000000000) :=
(br 83
(k 7 14 0x1b62dc688ff10220e44c6897217e43c8592310a558498ff21c14642cb915625c25d0f1aa17e9ba3e2461925f9071fe1b26d88f9a24e8a10dd1b236c3fc5a9a247844cdb10242c528e534c2346a90b13636c3246a8b528ccf)
(k 8 21 0x2062fc688fb20e2f90f28c16239425cbd3ec6a85f8d53442e4b51fe558354d10a3324628839172f4830cd2561c25f91336c374358fb0f72f45f86c9925b8364ab0d91f63fc930fb51c374858d528c43c7d92e6787f89197e33c36cb72743749189196ea785f85f9260c93dc7d94619a12347d2b1fe5585f8ab36c8714217a23e42c4995a2e448cbf0cf1b63fcb725617a354ab0bf1564ac871ca4ecd312f1b63842444e97e17e2b448c55ac6234230d319e36c870a31722b44b9010931ee0ecbf324508698cf20e7f9161231b62ac4397e16217e5e8b53449d8ff0d1116224498e51b6698688dd12a3946d99e4786d8a31fe40c6993b2162ac708708ab0d31c2498c91b25f88993b21628c4ecd92dc9b))
set_option maxHeartbeats 8000000 in
private theorem closed_5_55 : ClosedState 5 238 (0x8000000000000000000000000028, 0x10000000000000000000000000002aa082a220080000000000000000000) :=
(br 87
(k 7 20 0x29c9fa26394db0329a23fc6d9232ac4fc53d331267d85c8b11f645844c978628bf1fe33c3d1b63ec8b1072462ac4794717c1c2458661b63ec3492319227851c5f49ca30558be124918a311322c830c52161528f88312b44cb70cf20e20e8991f0932fd430b719233c8b8d526c36c4788117a31445c6d8d11f64b88334c6c93b)
closed_5_54)
set_option maxHeartbeats 8000000 in
private theorem closed_5_56 : ClosedState 5 238 (0x8000000000000000000000000028, 0x10000000000000000000000000002aa080a220080000000000000000000) :=
(br 101
(k 7 18 0x2346c8a52bc3344b8f7202559230cf19236cb50678db17c870bb8b517c87946126364728cf2541724e8ab05f22472a3e2a63745c86d0ee2a4528d91b62552b0678a31264b8b10aa58c99867a0656c24c939565386c9270aa11e48ca39621f633c7706536c7f0439924dc6690125647d170d10fe14a958a71ca698588a523e45c36c678c52065788b8a52e445c7b9a64593b)
closed_5_55)
set_option maxHeartbeats 8000000 in
private theorem closed_5_57 : ClosedState 5 238 (0x8000000000000000000000000028, 0x10000000000000000000000000002aa000a220080000000000000000000) :=
(br 107
(k 6 11 0x2fcc782945196e8184d8a31a66286991639442c55a3e2162ac9d8e11a63dca70d322e44c508d92bc14a628ab28e1fc498a71ca364cb)
closed_5_56)
set_option maxHeartbeats 8000000 in
private theorem closed_5_58 : ClosedState 5 238 (0x8000000000000000000000000028, 0x10000000000000000000000000002aa000a220000000000000000000000) :=
(br 79
(k 6 14 0x5592b0ff12e20c4d88d1f65b8478d51563fcb510f1a644c8394e10740cb91422862ac6c8b91a2384cf0d71923145c9961a20cc5b88b1562266d8b91b21f66586a8c528e9587f9a6284af)
closed_5_57)
set_option maxHeartbeats 8000000 in
private theorem closed_5_59 : ClosedState 5 238 (0x8000000000000000000000000028, 0x10000000000000000000000000002aa000a200000000000000000000000) :=
(br 89
(k 7 18 0x958db4fc998f717a1c23945e9220ab22c5b84b48c1a648cbb8aa0dc1063c8fe17e36cbb95615681a6e0790ca9b8cb17a0c51e4b143c2dc67a9e152334628d926c32c7d8658fb2ac6da4e1966e87f8fb24e978c988b15240caf0ff25e6b93b)
closed_5_58)
set_option maxHeartbeats 8000000 in
private theorem closed_5_60 : ClosedState 5 238 (0x8000000000000000000000000028, 0x10000000000000000000000000002aa000a000000000000000000000000) :=
(br 93
(k 7 19 0x6b8a308123e36c6895624641c5e8d11b6a1835c4094a28c93a2e1b631467a5e126a392b0a52b6162a39960db2562f86b96e9984484d16e3443b86aa2e4d86591719241c918ab27c7f83ec6daae32c5e85e95635c2e49f29c1fc2586b16a3fc4d8c9a6e35c3fc6b95a5985b9372861b62cc8b8ce5793b)
closed_5_59)
set_option maxHeartbeats 8000000 in
private theorem closed_5_61 : ClosedState 5 238 (0x8000000000000000000000000028, 0x10000000000000000000000000002aa0008000000000000000000000000) :=
(br 97
(k 8 19 0x1b61aa20c5e8af17649d5b04aa5626c469072867f8bf25e09128c9994f0911763fc9913e9183dcbf18a27c958951362d42f48b89f1ee91a7e17e394818951323fc4d95612f1fe27c6d8f750ca594f17a40c0d6a58ab2e445cb12cc9d8314ff0a2ad61e4aca7e48c5588b8db1b23748132c45c6e8599324bc5c8ad92e34ccf04984b50c5b8bb1a6324658ab1426b841d2330651c4d8cd1b632c9d8d71ba12636c5896612a32c4f8d71461dcd915b33c8f)
closed_5_60)
set_option maxHeartbeats 8000000 in
private theorem closed_5_62 : ClosedState 5 238 (0x8000000000000000000000000028, 0x10000000000000000000000000002aa0000000000000000000000000000) :=
(br 99
(k 7 16 0x2143b8a123e4ac918e10dd30c678b715b1725393a0c3136374bd9324ac7087f8fb2243845da460ff5ecbf93b11256c24c650e22b621a260933244c8ab1763ecd1b5645830cbd1b63848190f23c11248d3f11620c8199624e26c7d8a11ae30cb3)
closed_5_61)
set_option maxHeartbeats 8000000 in
private theorem closed_5_63 : ClosedState 5 238 (0x40000000000000000000000000028, 0x10000000000000000000000000002aa8022000000000000000000000000) :=
(br 91
(k 7 18 0x8589b132256384a329e354af0b31c21c23592318a8f85a8dd2ec2cc15c709172e446aae0af1ba2d50b19a38427cd50d5116548709461c25d8cf24c48c6ea7e24e3ecab94e3649d855cb91761aa9991b206284539561362cc9d8e11572be274b9103246518ab88d1622cca90a125cbf)
(k 8 20 0x14e19a498374c11a23ec9b0959822b49b96622c2cc4f90620e23e4dc5c95a1125391723615226c538e123e5989f36c0d51f68592f2145e87fa9e49c3044c8c93142f49b08ba3e2149f2760b51362350725e38493042d0715a068732bcbb0931071829193b22e11b3846b8bd1161725a9171fe4f8838c109f266918dd23cbf0284931326a88b95a1f62cd1b31c1166b89ba4e44c46cbf0a525c9d93f099aae24c4c8a11b62cc9b13b17622c5f86316a4f8c50689aa166325432bc6e99e0a536c7086b8ff4ac3844d8ff162918c90d725e2944d99e17232467a2e41c44c67a161923749186498a3449f1170fa2349b9531522e44d8c111729e26cd92fc1723249590b29e3ecc70c735c5f88591333c8195e22625c5f97a5186c90721e324608b31571260ee5897e2363245d9030dd2fca71732568b86b8db49c3845c9012363546b9521722a46c8db19e31c6b9360b93547d95e284ab))
set_option maxHeartbeats 8000000 in
private theorem closed_5_64 : ClosedState 5 238 (0x40000000000000000000000000028, 0x10000000000000000000000000002aa8020000000000000000000000000) :=
(br 97
(k 7 18 0x598b91dc5390f10f21c12a7096d16a20c6692327c63a360c7234538d92dc36c6388317630431ca718a5682e65998b0f65b88918e49837839a9e2fc2e49f0bf22e5e89191f18e979460e631c5e8fb1462642b8b72bc2365b88d8bd28c5d93727e4b86288317e2cc5699e0b93044e8ad17e2bcab)
closed_5_63)
set_option maxHeartbeats 8000000 in
private theorem closed_5_65 : ClosedState 5 238 (0x40000000000000000000000000028, 0x10000000000000000000000000002aa8000000000000000000000000000) :=
(br 101
(k 7 19 0xad1b618a50cc310720c324619161863146d95e1862946a99e17a33c8f0c321e01a5692619a186b78530a52246a9ae0cf68c36c678a659849ccf18647c4497e2f61e44d8c31124cc6d8d71aa558558af132334598d731c4cc619031325b8618618bd52c6d8c108b18a30d1312f1e4871421862f430cc926e2a6324870c32ac24cbf1aa51889846a3658c35d432a64ecbb)
closed_5_64)
set_option maxHeartbeats 8000000 in
private theorem closed_5_66 : ClosedState 5 238 (0x10000000000000000000000000028, 0x10000000000000000000000000002ae8000200000000000000000000000) :=
(br 91
(k 6 13 0xc514e47c6d8ce0db43cd589111626eab8618dd25c549a606b99eab8bd46c34c5591b28c31434c9f0ab4cc5e8db49c50ca694b1421b438869a6e30caf)
(k 8 19 0x15a4ec8b86594a34424cb110b2fc2fc858db47c4d89192f1ae26c294978bd23c30c5e92e818958618bf116978819962644d93b34c5ec41c7f32652c5f86e92e0ad28e678c540cb312f0cd0fe6586997e35ca906b9363fc65843c8199e374ab06297e3746b9162064ac33c81a5e4786194717e3146b92e22e41c898bf2ccc10254c323c5988392f23648cbf10e3746da4e04e8cf354979171ae25e658db40c162364679132b42b46b9966986c91f0de2fc47ccb46c9f06a9a23146b8608c520e818698d51ba5882accd1ae314db1032e43545f966518548b11563245e88398609f32c5e84dccb25e479b249c4bc508c313e36cd310710734c448b51722acbf09718636c8b8dd166354a329c19623c49a1e1ba24c9d8db19e69842d0f1a6a189b0a51a22fc6b86d22e2cc459460cf23e49c6b9a64f86989724e61845ccf1862cc8f98240caf))
set_option maxHeartbeats 8000000 in
private theorem closed_5_67 : ClosedState 5 238 (0x10000000000000000000000000028, 0x10000000000000000000000000002ae8000000000000000000000000000) :=
(br 93
(k 7 17 0x12319e11b33c6288f1ae14a658ee0d73046586b95a2d46291612f33c938d74cc17c5c8d719645c498a52bc23c9791747c24c2f8558ad22c30d1f2164b88b8bf19e1945a93e3fc23e9784499628c374a913e5385197711e2b465867a6e15a9386594e598488b51171dc30448a3e2a44cd2b12727cb7)
closed_5_66)
set_option maxHeartbeats 8000000 in
private theorem closed_5_68 : ClosedState 5 238 (0x28, 0x10000000000000000000000000002ae8000000000000000000000000000) :=
(br 112
closed_5_67
(k 0 0 0x0))
set_option maxHeartbeats 8000000 in
private theorem closed_5_69 : ClosedState 5 238 (0x28, 0x10000000000000000000000000002aa8000000000000000000000000000) :=
(br 114
closed_5_65
closed_5_68)
set_option maxHeartbeats 8000000 in
private theorem closed_5_70 : ClosedState 5 238 (0x80000000000000000000000000220, 0x10000000000000000000000000002a00a8002a280000000000000000008) :=
(br 97
(k 7 21 0x18e37c19aa98bf1964583a8ee1be2a4638cd1cc3d8958a90df50c238bd1fc0df2f43aa6650cab86393a1c68790e0cd2ae2551b13a5384488b28e274a19ee2941be458e50df1ee9fa2e1c62dc3d8df0e32144c93717a5d85c89d18e29437cdd17a3154f0e509d2ece1087a3637c6391e0b93942a50f18e38c5b92621e10e958a71521be8b8bd1763947092e1ca37c274cd0df4ec31c851432ec9b)
(k 8 21 0x37c5f9331420f72ae274a711e3d90b08ba563dc4e89986f9f6314a70872fc4c87b96e10e48c234c523c529961ca54c4e88722e344830df17e2a647c6491618a2e45f85c996478b736c314458479962dc539c622615a2dc9b9c61c64789d92f20c32c32d170de49d332163ecc70e519a1320df19c7b91e246238ad0ea25621d171c2658628db27e344bf0d128e5b8e312b16a2949998e4986484397314e23c649962265b8729f642c7192e064a3e2fc7f91632c8b8fb0e137c11322cc71be2846da4e11331d0b0858fb24c508db106264e50a122638d0f26c1162369993f21c7d85491a15246c7b28e4ec2668d89d264284718c71523ecb10a11325b87d85b92a50c539ee0c52845386fa9e52c3053347c1cc7193349c9b816e7293f20c2a4918f61c6438a98e3266458998fe6d86e8950fb1fc629260992dc3f94f2963ec970fb1c620c9d94326cbb))
set_option maxHeartbeats 8000000 in
private theorem closed_5_71 : ClosedState 5 238 (0x80000000000000000000000000220, 0x10000000000000000000000000002a00a80028280000000000000000008) :=
(br 85
(k 6 14 0xcb0439063545fa361f62fc438dd4cc37c7b86591b54c374a90c719a4196218e334419a224e45c878c7095996374a92164987283f88530432ca930c51c588a71f63fc5f9760fe1ca5d8972661524389b36c528e3)
closed_5_70)
set_option maxHeartbeats 8000000 in
private theorem closed_5_72 : ClosedState 5 238 (0x80000000000000000000000000220, 0x10000000000000000000000000002a00a80020280000000000000000008) :=
(br 87
(k 7 16 0x8b88d1ee144ad8db1721ee36d130c738c18e2c4c32462d46498222e3947f8df3ec36c5f8831c230c314c11c6558638939563ec6da1604394e20ca921e4dc4e8c511a2644a8e513f48c2e46ea565d87d8db10220c49d131c62ec9b)
closed_5_71)
set_option maxHeartbeats 8000000 in
private theorem closed_5_73 : ClosedState 5 238 (0x80000000000000000000000000220, 0x10000000000000000000000000002a00a80000280000000000000000008) :=
(br 89
(k 7 16 0x2dc3dcbf1fe32437c9799613f3dd0b05c9963fc689131b6938688db13b2ec37d2b25e8f82dce514b37c42872a7e1c25d94e45c7184886589624c3d8e326627e8586fa76384c70310cb25e548851232764e8ab98e6182fd3314e4ec31c6f8a94ac6d8e31a25588389d97645c25c7b9b630c648d126c3544694317626c718fb24642caf)
closed_5_72)
set_option maxHeartbeats 8000000 in
private theorem closed_5_74 : ClosedState 5 238 (0x80000000000000000000000000220, 0x10000000000000000000000000002a00a00000280000000000000000008) :=
(br 103
(k 6 17 0x37c971563386fa7e2bc48c689131cc37cb317e28e4fc588658b350c509ee14314a4a8cb17e2d44d8fb1664ecbb0cb1c238c8b12f0df2ac890459be468878c925654ca70719323ec5c86faa6498254df18e3948f)
closed_5_73)
set_option maxHeartbeats 8000000 in
private theorem closed_5_75 : ClosedState 5 238 (0x80000000000000000000000000220, 0x10000000000000000000000000002a00800000280000000000000000008) :=
(br 105
(k 7 21 0x6d87705b91343ca785c9be2b4a70b515a3348b0d521e32c718b523c21c6f87199a4bc6d92625e36cab09914a4cc21cb92762d44697615a1b6558bb47c1ec458ab1c63245d93b33c2d4718cf26e32456856a3e4d86891f25e1426781597638c36c9b2cc25e2f4668fe15a9991310f22c429860631d46d84b11a48c85871a4e0ea6795e15e1c633cc92761765e8d125c1824ccad0a9a5e2344390636c32547216638f7)
closed_5_74)
set_option maxHeartbeats 8000000 in
private theorem closed_5_76 : ClosedState 5 238 (0x80000000000000000000000000220, 0x10000000000000000000000000002a00800000200000000000000000008) :=
(br 79
(k 7 16 0x2f6658c91ca19a344c10932469386584c8bf18a4ed1b0b511a918932ec222448fb17624cc715310624ca19be38c37c728728dd2ecdb06a93244c458e32b61728d95e23620c658db1a210a20c31aa638cab0db216324234bd0ab226538cf1be38c9b8e534c13a6f85b9ca49c6988990b2bcb3)
closed_5_75)
set_option maxHeartbeats 8000000 in
private theorem closed_5_77 : ClosedState 5 238 (0x80000000000000000000000000220, 0x10000000000000000000000000002a00000000200000000000000000008) :=
(br 107
(k 6 19 0xcd23623632c830c115a2ac858cb2242ed4318617633c858668d154c850c11c230c498990c34ad3f0a99824884fccd25c30487a4e1a24f8e30538bd56c328ab12e23c719a60d134cb30699a22c47d8c11c6578db)
closed_5_76)
set_option maxHeartbeats 8000000 in
private theorem closed_5_78 : ClosedState 5 238 (0x40000000000000000000000000220, 0x10000000000000000000000000002a8008a200200000000000000000008) :=
(br 101
(k 7 19 0x13613c6b8df2ac2ac6d8f647c68836cab1a25389b8d74bc3347198a1a21cc4dce311244c488718d729c870ad1a221cb308717a2246d821c0d2b46291617a2947191e0ab2a46890310b156899370599b644c992bc10e2446916638c5793321e42c4c96e0b713623c6d96a0a926cab1431c68784c9ae4985b8912a61562dca10e324cbf)
(k 8 19 0x24e2f43845c8df0b936c45ce319242c9f0d51071b2718df1ae1dcab025ca117a7190b08b9422f44b9b643835d0317a4781be558b519a3244b94247c334d722c36c6b8cd2463442f4e324c0e14bc6f97a1ae36c4c8a91f637d1b21e344899661823ec7f8df1a23346d86a97a1be6293623e2a62ac7090b35c364e30d736c8b94e17a354818d122645c2f4708d91a2324b305588b48c5e8d71623fc6d90338c324858b31b6438a50d11b244c6b8e329caf05c9c221c578db0e33146f86d8c51c62d44997a1f68d8d90549b624ccd1ba13e3650b0498bd37442c9709323e4388f91a3ecb30e111750c3ed1f1b62cc8188d8b342c669361523346286a8cd266918d9103304ab0bd1c238c818ab29cb70ab2763ec5c86487b2563fc6b8fb3042ac899aa23e1ba7191e37c2dc838ab1c64586c8fb2bc1826e94713e59847c6e8ab3642f4a926c1cc5588f1664ac7f8479b21be374479c616e38d2324cbf))
set_option maxHeartbeats 8000000 in
private theorem closed_5_79 : ClosedState 5 238 (0x40000000000000000000000000220, 0x10000000000000000000000000002a8008a200000000000000000000008) :=
(br 81
(k 6 14 0xdd2063147185c97e15f1b66e92317e5e84596f13a1c25f8e316664838c6d9b22f4c10931b635c559964dc2fc708c5236324a70588be32cd10bf1821366c8a71a25b8d5)
closed_5_78)
set_option maxHeartbeats 8000000 in
private theorem closed_5_80 : ClosedState 5 238 (0x40000000000000000000000000220, 0x10000000000000000000000000002a8008a000000000000000000000008) :=
(br 93
(k 7 18 0x6586b90719644c5c85ca766f84989f15a7d85687b13ea18db0ab1b64681c84714238448d2729e688658871b62e4c515315a2ac6d90b29c5b8608330b7196508870e124c859361c22fc9d870962136688e319635c4b8a71b6578dd)
closed_5_79)
set_option maxHeartbeats 8000000 in
private theorem closed_5_81 : ClosedState 5 238 (0x40000000000000000000000000220, 0x10000000000000000000000000002a80088000000000000000000000008) :=
(br 97
(k 8 22 0x1b632cc12ee29e25e4f8bf2cc52865a7e1964b815c3996625c528ee0c114c4f85295a538818cb2dc13a2f83313e50c979ae1961445b89f2867188d854ccb14c4f8ad3165588f97208932c628a91723445998b0bd13e718c90e335c3b90e15a01a364971564dc7195e10b0ac2886590e2e44f92f24c10e6586da5e11a25d4322625e919160cb2446d8558b94cc4685ca2635c2cc4e8e3172a19be17a23e6589922e17a9187091b2468586b8e12b4364b707d17e3844b94e0ca1bc3d8a7324578a528c1828f8919262bcbb)
closed_5_80)
set_option maxHeartbeats 8000000 in
private theorem closed_5_82 : ClosedState 5 238 (0x40000000000000000000000000220, 0x10000000000000000000000000002a80080000000000000000000000008) :=
(br 99
(k 7 19 0x36c688839921a25191711320c5b82c4a323635c8990b176918579070ee32c6693215636c44841a862ec35ccb24c0dd2846d8cd264264a326c46c2649b13b32c89a9614654c32d4319235d4f04ca461322dd4b10e1f446c9b14a2bc6b9c61a226c538d70f61b642ca330c2fc6e8c915638c9b9663ec186419371563fc6b95a0de5fc389770c51724184ca9e3ec8f)
closed_5_81)
set_option maxHeartbeats 8000000 in
private theorem closed_5_83 : ClosedState 5 238 (0x40000000000000000000000000220, 0x10000000000000000000000000002a80000000000000000000000000008) :=
(br 103
(k 7 18 0x3462c42dccb04e99642c5308995635865a0e206344658bf21e508870579324ac509531b26d837d131122dc2bc990dd234bb050a362ec6d8b1a160d732c5f90b1fe2953326c18c858b522e37c9f0bf22615e3d9371ae2164d86d9fe1a245cb128c21e3fcb717659836cd90d54ec658df0d717e4489886f19a21c50a66498354a111228c548b30b34ac8b0bf1ae59c528498cb50ca983aa066186887725646c21648499284c7)
closed_5_82)
set_option maxHeartbeats 8000000 in
private theorem closed_5_84 : ClosedState 5 238 (0x20000000000000000000000000220, 0x10000000000000000000000000002ac0008220a00000000000000000008) :=
(br 79
(k 5 10 0x1589326e2ac568b737c2f46b8b726e6c85b97e16e324628a7956294d3)
(k 8 21 0x34c608b51be25e3fc7086c9b63242062f46ba962344a90610311a355271be35c708dd26cb71031be1be6b840cb719e6991e16a0df2746292b0d340cb71b61a6679262ce2ce1be6792a13a4ecd70f21be46c4796236c8195e24e45c5b86d8dd10624c48a061062bca69a60b752cdf2fc3646f8790df4ac6b84994f1365343f9830f244cd30d92fcab0919262fc9593b0d317e1569192b37c398284d310737d3312f17a3542a5411be8d837cb129e59c2c4859a6578db21c33c47c6b8ad1622fcdf0931564acd30c144c2bcdb22c52840cb719235c2c4ab12b206578d50b745c5a840cb71be44cbf2164b847d0716a4fc478cf14a1062445492717e48c23e919071ae458dd11f16a589be618b185f93722e6991b0d32a41fccf09514a6f8528bf19e37c6892e17e2166f87324c1ba338d317e30437c81a8e1be5e91e1723546f89b14a4bc8b04a8bf12e6f93720e1d46d8d910714a698b72bccb))
set_option maxHeartbeats 8000000 in
private theorem closed_5_85 : ClosedState 5 238 (0x20000000000000000000000000220, 0x10000000000000000000000000002ac0008020a00000000000000000008) :=
(br 93
(k 7 15 0x25e6b8df1072ce6186b861a3e43834d531862a4a392f2dc35cdb1fe1231bc6e8871b65f85b89520e17236c871fe1f66186e9365782a66f8563ec56847aae234384b713a284ab09396e16a8392e1be2e45b8db1ba2fc9f0c525e2546e84ba7654ccb)
closed_5_84)
set_option maxHeartbeats 8000000 in
private theorem closed_5_86 : ClosedState 5 238 (0x20000000000000000000000000220, 0x10000000000000000000000000002ac0008020800000000000000000008) :=
(br 81
(k 6 15 0x1be1a26c8cf2e62066291306992640d2710319e4283fd031be2fc528b547c1ba6f8d320657820c478bf10e2c85e89619e6885ead62162fcaf46c2544b8a397e2f45686998a4dccb10336c8382fd1b1b637cbb)
closed_5_85)
set_option maxHeartbeats 8000000 in
private theorem closed_5_87 : ClosedState 5 238 (0x20000000000000000000000000220, 0x10000000000000000000000000002ac0008020000000000000000000008) :=
(br 83
(k 7 17 0x95a1641c4a9be0b5344d31c21925c8698df35c6d8698ff14a23c6b8e140c18c208ad2160ea33d270e248d1b0b70872245c8ff1032ac6d9760d32dc559232262465d93e0cf304c30e119e44c658db1ba40c6197e1be1c26c8c121641ca3)
closed_5_86)
set_option maxHeartbeats 8000000 in
private theorem closed_5_88 : ClosedState 5 238 (0x20000000000000000000000000220, 0x10000000000000000000000000002ac0000020000000000000000000008) :=
(br 99
(k 8 22 0x528fb2261cc618bb0c91132dc5d8c322e4d84885ea7e3647093e26e6d8344df35c0d657c628b92dc6189f1b635c830d72be45c37ca109d8b919c6087d2a65e90e1b62fc6b852a5e5786b85b95e30c2dcb51f64785f92314a1f47094e0e12a44c99e11a294628d70c31ae1745a88da264dd1f06d98223caf19e3848b06290e27c6b93734c22e2d4b71be3447092e0db10e5acb911b26c578d314a6585e8bf15e35c528971a63eca30b91172dc5a85b8df2a65e8a50bd30c37c5290b32c48ca719e36c93)
closed_5_87)
set_option maxHeartbeats 8000000 in
private theorem closed_5_89 : ClosedState 5 238 (0x20000000000000000000000000220, 0x10000000000000000000000000002ac0000000000000000000000000008) :=
(br 89
(k 7 17 0x19e1033847f9374bc4dc5c8dd15a4384787d1b22945a8ff19e4a87f90b23e45c698cf4ac58ca19031824ecbf0dd19e164628d110e17e3fcb726e5183c86c95e16e4dc6e9a64f84992b2161a65b94726e1a6919ae36c13e5c8db15a3147f97615a21c549630df4ac6b8bf24e36cab0751034ac4386c93e1ba518bb1ae36ca7)
closed_5_88)
set_option maxHeartbeats 8000000 in
private theorem closed_5_90 : ClosedState 5 238 (0x10000000000000000000000000220, 0x10000000000000000000000000002ae00022a0000000000000000000008) :=
(br 87
(k 7 15 0x16226c508cf1ae6f8458dd14a19e4d8b92b42466d8d7162478668c517e1be6894621e2fc5c86d94635ca70db0df33c3b90b0db29c5e92b34c2b4628a317e1ae588df17a60837ccf0fe19e4e8d30d329c6299618a1966f8369a64f903)
(k 8 18 0x8f8ad15233419aab8651aa29436c568b519a6f8d71fe558d30559172142ac4a8a91b66f90f13b1166986d8cf32c33d432fc3fc35cd30df23e6586f8ab21e48cbf0bf19a314cf24c1ae6f8c106b98237ccf1a62ae54c5e8811b624cbf0bd2464dccb23c1a66593b14a2d432c568ff47c1526d87516a24c8f97e17e2d46c98a42c970d322619e37cc123e35c8b8558bd1825f9361be2d46986d88b1a2568bf18a12a49c6293f46c34c81a3e4dc9f0dd25e36c8792717e31435c6296210a49c8b8a53442c48b8ff17e9190728c32cb99332a6324498658bd40c5a833cc916a4ccdf0cd1be3fc9391e1be2d43c91317e9186592712737ca58bf27c1be5f91f22e4d8a50df18a48c5a95335c33c4b9530d94bc4f8a534c32cad94717e34c32cdb28ca7))
set_option maxHeartbeats 8000000 in
private theorem closed_5_91 : ClosedState 5 238 (0x10000000000000000000000000220, 0x10000000000000000000000000002ae0002280000000000000000000008) :=
(br 89
(k 6 12 0x6d9ba1aa36c9f22e0a94ec4599e24e36cdf0df24e1be5486d9461b6698ff29c528294db0f226e518a78931464f95e1aa2d4498db2ce45c8997e17a29c378931fe36c36c3a95e314688b50952fc97)
closed_5_90)
set_option maxHeartbeats 8000000 in
private theorem closed_5_92 : ClosedState 5 238 (0x10000000000000000000000000220, 0x10000000000000000000000000002ae0002200000000000000000000008) :=
(br 91
(k 7 19 0x14e142a98c50cf3243151f2660df4345395608b37cb90d311e22c879b626643c9914a1173046f936085152698679be1aa5a92b0dd334930999a637c4589b236324b30999a66586f99f1363fc9390f25c14e36cd31be41c9f12b22e36c4b8a51663046a8ab28c2862a4cf2d63046f8509561be5c94d1964dcaf)
closed_5_91)
set_option maxHeartbeats 8000000 in
private theorem closed_5_93 : ClosedState 5 238 (0x10000000000000000000000000220, 0x10000000000000000000000000002ae0002000000000000000000000008) :=
(br 93
(k 7 19 0x12f17e12f54c588d91164fcd70678ea1946b90b1263b8568df2d49b86089331435c9b99615a48c679372cc2166592f14a4b86291f11e2945a8529be4f8978c51722cc858df13e5182e46f26e27c4486f8bf2aca70cf2de1924489328a4dc224ab18a5b8ff)
closed_5_92)
set_option maxHeartbeats 8000000 in
private theorem closed_5_94 : ClosedState 5 238 (0x10000000000000000000000000220, 0x10000000000000000000000000002ae0000000000000000000000000008) :=
(br 97
(k 7 16 0x34c3646d8d135c364cf20e10a2f43b8b519e3548f1032965dc5a85a9a624e8f93e0d540c93851c8f3346792620647c9f8ab16a4b86088195621e5686894645c9b13f0f21d4588c519e19624c6d9b225e354d329c16233c4f8c940cb30c11665b8668d30ad2369386592e19a538b7166364af0cf0b519e408bd06f27c1ae8d8d310a49c770cd14e59c628b51ccbb)
closed_5_93)
set_option maxHeartbeats 8000000 in
private theorem closed_5_95 : ClosedState 5 238 (0x8000000000000000000000000220, 0x10000000000000000000000000002af0000022880800000000000000008) :=
(br 69
(k 7 16 0x5fa4635cbd12645cc30c322e4ac6b86b98e5185c85c9132a6628bf26e5d82fc508892f444cc514a6982f46192b314328c728e18644cd714a6584c85689d3249b9b613252c508b11a618a5ca0e17632c6d99e12327430c4c8d52c4498cf1a66e90f)
(k 8 18 0x9390313610322e2fc9b32452849a3e0c732435c9b8284971cd031525b92b2460838a51dc3144f0951529595e5d844c6891f1aa4ac2c4ff4fc47cad8931321fe589032bca30568bf2bc2fc898d51ae2848b8a3a469f88b8c712a56c5d9461fc2769f9366184fc41c871b21aa3597e2b441d3b1371862fd1709728cdb05f93f2463fd0b1b231445c9999228e40cc31ae1171929f85f8ce8f842c449331ae8f8dd24c9b88b8871a231cdb32c24c5d8c30c92b62eca311f1aa51c628f60ff42c998c326c65844caf26e6d99e22642c5f89b09b0b724cd90cb1cc2fc6109b49ccd0bd15e1aa4982f4911ec3fca10d7256a38a512b07711c36d7f0b128c97085ab62e49b8dd2342f46b9121b61b6358611261ae448c521436c6e90714a4185c856ab651c6e9861763146e9070a3a4641d2b21c176978dd22e36ccf0cf1ba45c6a93616245c6e8a532cd3))
set_option maxHeartbeats 8000000 in
private theorem closed_5_96 : ClosedState 5 238 (0x8000000000000000000000000220, 0x10000000000000000000000000002af0000022880000000000000000008) :=
(br 71
(k 6 13 0x23e0bf47ccb0bf20e6d82fcd518a36cb10cf1b6354a305f97260c328cf15b0fa18d170db1426a986065a7e6189b26e818244c314a6b8528af1724ccdd0b116a48d0f13b12330c658d719e374d3)
closed_5_95)
set_option maxHeartbeats 8000000 in
private theorem closed_5_97 : ClosedState 5 238 (0x8000000000000000000000000220, 0x10000000000000000000000000002af0000002880000000000000000008) :=
(br 89
(k 6 13 0xb598647c30cb91ba18e41c5f9624dc26c9d9331222f4b70a32066784dc50a0648ccd10f11a33c518d714a6585b87b1225ac5893b34c19a4d8a11862bcdb)
closed_5_96)
set_option maxHeartbeats 8000000 in
private theorem closed_5_98 : ClosedState 5 238 (0x8000000000000000000000000220, 0x10000000000000000000000000002af0000000880000000000000000008) :=
(br 85
(k 7 16 0x334d119e36c4ac638db32c19a659061fe32c9b26e17212c4d8db41c2f4a98b11b233c6e91e0cd3446389d35c34c6d8dd2ec36c8791f22c40c668ad1363546b9861721aa9590118616e818a9952334bf16b1074ac6d8d31722a4b3)
closed_5_97)
set_option maxHeartbeats 8000000 in
private theorem closed_5_99 : ClosedState 5 238 (0x8000000000000000000000000220, 0x10000000000000000000000000002af0000000800000000000000000008) :=
(br 79
(k 7 17 0xaf44c6c8a50cb2e448c818c930c27e818db2cc40d2f24e1962944c8b30c91965c8c345c67852c9312a48c898cf41c2cc9b89917232ccd0b311e33cd311319633c6d8b326e41c5a8dd2ec34c5c87b19635c448c713a36c679a22e635ca986b8b542cab)
closed_5_98)
set_option maxHeartbeats 8000000 in
private theorem closed_5_100 : ClosedState 5 238 (0x8000000000000000000000000220, 0x10000000000000000000000000002af0000000000000000000000000008) :=
(br 83
(k 7 18 0x3246e8468931ba4ac6a8d61a228c659331b667836cc91523749190e12b28c688931965e82c4cb24636c8391e26e6b84890b1b64ac2e4a92dc2949590b24644d0f0711022c442c6a90f17e5c95614a2b46686aa5648c689a60b71b6438d70a547c2f4ab1ba5d88f8db1b235c488a51625983389d16648c35c529b2246218a590b34c9f)
closed_5_99)
set_option maxHeartbeats 8000000 in
private theorem closed_5_101 : ClosedState 5 238 (0x220, 0x10000000000000000000000000002af0000000000000000000000000008) :=
(br 111
closed_5_100
(k 0 0 0x0))
set_option maxHeartbeats 8000000 in
private theorem closed_5_102 : ClosedState 5 238 (0x28000000000000000000000000020, 0x10000000000000000000000000002a00008800000000000000000000208) :=
(br 97
(k 6 15 0xb90d74ec5988b0e51ae4c84393b52c1ca35d3f0af22c830dd16a2c43189951c3dc548ff32c6788393f10a11c5b8d71ee4f89d93625652c548e525c24e2f450a7e1ee49cb313e4984f9272562cc8f)
(k 8 21 0x6b9470d71a64996e10a1ae3d8931aa598569371423fc2046f10b1024995e25e58c5a86b9664acab040cd12dc6a8d326c156858e51ba3545e94612b2ac3195f1ae1ca35cb329c3744a8d333c33c598f71ae2c45e91e12b34c688cf25c16e688d71ca3546c8cf27c0b1374468cf2bc4b9031372ac7b8a917a48ccb037a3e40c13e36472abe23c5e99623e6791615e2dc6a81f4950d62ac7297216e5482dcd11ca2e5271ae0d715e558b719e2e4bd0bd4bc831231262a46e8cb1ae40c568cf2161ca3748196e1562e465a3e1aa33d271fc14e588b70cb42c2645b9722461945b9572ac728d70b714633d1f1aa12317a5884d20e25648cd30d527c48c8f9165790e20e28432cb123e4bc5b86a9561070ac9f16a3fcbb))
set_option maxHeartbeats 8000000 in
private theorem closed_5_103 : ClosedState 5 238 (0x28000000000000000000000000020, 0x10000000000000000000000000002a00008000000000000000000000208) :=
(br 95
(k 6 17 0x1ca2dd2b16616e9f8a588924ca18588e529447c5b8d72b48183948b13a364ab0bd15a5189709523c5d85d8b92d440ca7)
closed_5_102)
set_option maxHeartbeats 8000000 in
private theorem closed_5_104 : ClosedState 5 238 (0x28000000000000000000000000020, 0x10000000000000000000000000002a00000000000000000000000000208) :=
(br 99
(k 5 9 0x48c5d86b97a17a2fc8711f20c17e3388b24620cad0d728c678b5)
closed_5_103)
set_option maxHeartbeats 8000000 in
private theorem closed_5_105 : ClosedState 5 238 (0x20000000000000000000000000020, 0x10000000000000000000000000002a080aa808880000000000000000208) :=
(br 93
(k 7 15 0x3d8568bd21c3789389f95326ca58fb1a65b8699ce08f9827392f12f1525b8fe2a6314568fb28e2d4739460b7276728d91ce2c6699561ae2dc739b611e234728e723e598738838e518a4786b8d31f64e839cb70e71f68b8d71bc1ae39c590762ccb78fe4b8dd)
(k 8 22 0x7b87b8c535c16a29435c569271124d8e73643745c9ee34c9588189b09549c5892f0d93dc830e50f640c244a79064ac34c894cc3dc819b65b88392f0e50d71066c87f9a65b8699ce36c930548b70b7162499a636c1fe5b8d73dc8708f8e726c8b02c46d9ca3646b8e72dc1ee5a943142304d323c117304729a611b22e418739172546d96e1a63646d9621821ce5b8f71ba36d131a235c9707f9b21266988b9ca12b364478ad1ee6b8698dd1b635ce714d10e2dc648b521631473a3e354a30b706c96e54840cb711e354852c616e41c9d1ae20e44c8b0c91ae3445892e1aa1fe978998db1920acb749c44c5e88196e384858d51ae36ca30c51ae23c939071ba3dcd31ce558394a92961a63948b8ff1223f86e8d31b6478338b116a2446d8e51ba4b84cd2f0ad1ca488818d31ba9584992a36cb71ce09716e8191f1fe39c699461b225c518d335cb3))
set_option maxHeartbeats 8000000 in
private theorem closed_5_106 : ClosedState 5 238 (0x20000000000000000000000000020, 0x10000000000000000000000000002a080aa808800000000000000000208) :=
(br 79
(k 6 14 0x4bc9d9ca23e3147d94636c3645e9562c455ca58a318a5987296e18a354478ab1b62cca38a11ba5d81766a8b725e72a4639c18a518738e51fe384b734c2dd0b)
closed_5_105)
set_option maxHeartbeats 8000000 in
private theorem closed_5_107 : ClosedState 5 238 (0x20000000000000000000000000020, 0x10000000000000000000000000002a080aa808000000000000000000208) :=
(br 83
(k 7 14 0x1a6838e706c95a354bb06d9aa1b23252f2d411e39d031ee1f6698d50d3192394932dc16a5b88f2c40d717cd32e42dc6d87d1ba35cb3049cb734cd106b99236c324b71ce3fc699071a2518738b7246284478ad0c920e4e8568a142cc1)
closed_5_106)
set_option maxHeartbeats 8000000 in
private theorem closed_5_108 : ClosedState 5 238 (0x20000000000000000000000000020, 0x10000000000000000000000000002a080aa800000000000000000000208) :=
(br 87
(k 7 15 0x2466a8fb1b61b65b868a3e162738a787127625c6b92b16616e6e8db3dc46c2dc839ee4fc2dc6da5e47c7f9760db11e374f72ac172838b70b92c42ec688b125c4d83ecb727c9d84f92b2acd305b9f61a249cd317a35c838db1ee518d9)
closed_5_107)
set_option maxHeartbeats 8000000 in
private theorem closed_5_109 : ClosedState 5 238 (0x20000000000000000000000000020, 0x10000000000000000000000000002a080a2800000000000000000000208) :=
(br 99
(k 8 19 0x5e8c946c6d8d70912261b61ac629063dcb709b22e42c44c708d32dc2945c8509362265685b8a547c4898243856817ce721c698f71b635c7d91e0d6394a78db1ae47c34c508db1ce4386ba6e3ecaf056c7320634cb709b16e45c688c91b25693e1923045088f06c95a4f8fb29c2265fc488871ee5b92625e1bc44c8d9ce42c8b8af0af34c6d88b9ae29c7d946123394528871224bc518db1f6a187388327e3144f8529921929390b1f635c9711b16e24e978739463dc6b8a71f65982a47d8911025b85ba5e29c39c5c8f61ce384a30e150c5986b8e71f68185c8fb1ce4f84e92e5d83146d89f39c9189788f8e253c5c8a71ae8988f8db172314af88f1ae418bb12e0ad2268d8db11e5a8738932cc6986b8db1ce1b65a95e3848b)
closed_5_108)
set_option maxHeartbeats 8000000 in
private theorem closed_5_110 : ClosedState 5 238 (0x20000000000000000000000000020, 0x10000000000000000000000000002a08082800000000000000000000208) :=
(br 101
(k 8 18 0x1bc3dc698dd21c52c5486c9363dcb70e5176176738ff0992dc7f1171b64cc739070c51ca50cb706f0fe41cbb25c0ad182628a939c4c89717a4ec6998e1ca17a2e46d8e531c9308b1ce2b42dc9d8e734c45c56a060c526c508dd12a5d93e1ce57c5685f1a63743946e8fe2f425c898bb1ce4f94625e1a611c7b90e1ca25c60abe3fc3fca10e72263fca329c39c7b8ff0ff34c8f0f70f21aa39c5292e1aa2349b91f1ce548628d91ee1ba5291f1aa39ca32ac394608608c74ec7f8689a618e9186e8b1172294ab09d9aa3448d92e40caf)
closed_5_109)
set_option maxHeartbeats 8000000 in
private theorem closed_5_111 : ClosedState 5 238 (0x8000800000000000000000000020, 0x10000000000000000000000000002a20000000000000000000000000208) :=
(br 93
(k 6 17 0x5c839d5f11a49cb79571fc6b8a794312635c5291354c41c64a2e166314db09b2962642f8d612654c738738d52654725e0be518708a929c22c4486d25636cab)
(k 8 24 0x6887ba4641ca30d52641aa518b725418621c3891720e458899a22dc9d05ba7e28ca39071ca25c910c52469b83ecbd20630c47c974ac1162c4c316e244448e12cc1ac708b92060e147c6ca9631c36464a569783ec9313a45c6c86c8fb4ac48c6aa165782ccb10f6244858fb0e11a2918a50f728d330d51723ec598c32662c52719319a22c6188388711242c4aa9629442c598a52c48f07d96644c528d116e2d423ca90fb2bc9b10318a1b245c9d18e4bc6a82fa6e2cc5b9b61261c42444aa4626c385431b61c236d3339c2f42b89718e3843982f48b21c384738fa21639c6d8fb11a21c8f08f18e498439361269b8d332c2c483851c9d21c25cfb1071ca39c658fa18e41c9b93f10a2dc3852f2f4a70d923e35c8385485f384618e715e2462544994318e3648b0d91a29f8738891324dcb316e0cb21c5c8951ca9583843fa3e364498c70952c52f10736c1a23847908748c43c9b29cab))
set_option maxHeartbeats 8000000 in
private theorem closed_5_112 : ClosedState 5 238 (0x8000000000000000000000000020, 0x10000000000000000000000000002a2080aaaa000000000000000000208) :=
(br 83
(k 7 18 0x19633c708d120e1a6324688fb0d52265197219219c838e10ff40c738db21e2541e5331231fe3550b4ac4acf7068a563947386694620c42c5c99219233c7394a8f87d8b112a4dc678c92463447f88310f28c6da4e0d156c3185c8d92943ed2b0cf21c39c958d11c28f8e50633752f08592636c5c86d8d32c43fc9ba5e1ba6593e1f636c8595b1ba2d4658658cd4cc9b)
(k 8 19 0x1ce3747085686b1aa698528f70cf49c628db22665839c678f71f619a1fcbd32c33c729a636c58c5a8872764dd2b23c34c508358f721e5e82946299634cc90899a69789790b2c4970d91723443748588f34c33c6e8cd90b23c4b99636c830898cf17c8785898a20656834c4b87311e33c9b8be43c5697a0be334699b60c51922f45f19a5a8e71aa51818a39d3b2f45c8b103990318a958b91f647c418cd12b17a2568b97744c7b99636c264708db33c314838db19e0cf34d1f19a3ec2e465891a2e898e728c24c3ec7394636cad22c36c518cb19209713a6d8d10971fe33c4395720e4dcc92a41a66786d08ba2636434ce11ce528dd2b42266590b1b65a93613644c5187387f21611633468946196679030e719e9b90748c12a1fccb0ff12e518d11a641c738fb2c432c689b619e344116899b63ec2947f9622e52f068b263349d88325628c918db49c9f))
set_option maxHeartbeats 8000000 in
private theorem closed_5_113 : ClosedState 5 238 (0x8000000000000000000000000020, 0x10000000000000000000000000002a2080aaa2000000000000000000208) :=
(br 87
(k 8 24 0xcf126898d111e254508e71ba45c216314c912a6987b8ff21656862a561ca2c51f0cf22e3444394725e9188f8ad14248cfb20619e39c508ff256354629231b245822e374c91c236c6c9161b633c4a8c525e34c5f28c34c34d0b0e248c44c8b1b24182493b2463846d96a0ff20e678f718a0f66893b067a2636ca91c240c42d2726c354818db1f612636c678d91c2458330e11aa508518db1a638422d371aa9593e1b61b6234a31ca2564a88308d27e8990308588d3246c92e16244c7b8832069986793634c0a6368cf1a2162a38d927ccb)
closed_5_112)
set_option maxHeartbeats 8000000 in
private theorem closed_5_114 : ClosedState 5 238 (0x8000000000000000000000000020, 0x10000000000000000000000000002a2080aaa0000000000000000000208) :=
(br 85
(k 8 16 0x6e8a99b26587297201d88f3dc41a4683822cd51ba32c738db2c44ac738a919e8783354742c32c838a11ce3451f1231621ce5ea5e2463746d88f92f1aa20cd10bd1b63dc739964386c8bd20e33c978d30bd42c21c8790748c3446e90636c34c6a8d11ce2e412c870d13fd2b1ee5387d8708c60cd34432d33172bd885aa627432c6e8a72a651c7ba5636d270578b914e858738d11b68792702e92a1a653996172284d527c39c2249d93332c938fb1aa19e32caf14719e154579273449b)
closed_5_113)
set_option maxHeartbeats 8000000 in
private theorem closed_5_115 : ClosedState 5 238 (0x8000000000000000000000000020, 0x10000000000000000000000000002a2080aa80000000000000000000208) :=
(br 89
(k 8 19 0x19619e34c1f8f727c274364cb0e11ce8f9330ab13e699621ca2c45e9070b13747f0dd1a6358698f713b2f4679220791ba39c4689122c83053a0e374658658ff2c433cbd43c2a46584189f1125588f942384b50589031f62e48b19a51809c5587f58c3353b36c2c46d95f1ce1444ad0f0cb3fc5a98a0cb3dc3387913e20c22ca31b257836ca58e732c6a8588d534c394af1ba15e6283299a4b86790f0d318a588418931428fa5e1ee2a4938c521e40c9b)
closed_5_114)
set_option maxHeartbeats 8000000 in
private theorem closed_5_116 : ClosedState 5 238 (0x8000000000000000000000000020, 0x10000000000000000000000000002a20808a80000000000000000000208) :=
(br 97
(k 8 20 0x48ccb1022846a89f8cb20e3fc5c99212332c7f8cf24456c6a9b619633c838e714636c729471fea788b8a117a39c4a87f8cf0be41cb950c10e1fe4354312a354b924e44c2964e8931b6658970cb17225c83a66196579061b612a2d4629fe0fa28464a7e192918628dd25d2b04ad7d19e918c91ba9787f8cf06799636ca920e1fe5a8e715a4d86c8d531636c3dccb0a9276468a58af19e296568a11b64c83787f4ac3948390f25c41c9b2cc2f49584ac628f26682ccb920c3754b08b15e40c839b6286678679a647844d2f18a2d659893936172314a18c928441cdb0cf12e2bc599964f816a958b912c2a4830d927c7b87b8bd4bc2048389926cab)
closed_5_115)
set_option maxHeartbeats 8000000 in
private theorem closed_5_117 : ClosedState 5 238 (0x2000000000000000000000000020, 0x10000000000000000000000000002a28080aa2000000000000000000208) :=
(br 79
(k 6 12 0x10f28c49903066946618728e70c328cb90fb1ee44c668b921630cad0fb19a588729820b128c8d9a61ca42c648b118634ca7)
(k 8 21 0xd91ee23c6b87398e1ee1ca4b8c727e42c6c91311335caf0f718e8f9961b2838668f726636420e7290319a4587b98631d23061a0e52825c9d9ca608899431031925e8364e11ce4d83850f1ca618738dd19226c186314e721e4589731c0e525c738891ba56c40cc7034cb0d91ee30c6386687922d2323656832c5e8618bd26c384a515e728d518e1c2668708cd1523548f8c33fc1b2708618c51f67292e1aa3046290f0cd182579ae23e1724fc448c7394859071ae739460ad15e31c31c931867b86592311e0fb4bca523e39d030b395a18e8b88b8c72745e88fa4641ca31a25388381d4469ce3ec6a8cd22e518c11ee6980a32b4c729e2e4658d739c304658ad0ad18e45ca30cd29422e9789714e619ee4182bc6599a19a4893f15215e30c879131f6638d30ff11e3146387b90719a31c619720dd3eca71021ca978cb28c3dc668d118634c5792e46cb1))
set_option maxHeartbeats 8000000 in
private theorem closed_5_118 : ClosedState 5 238 (0x2000000000000000000000000020, 0x10000000000000000000000000002a28080aa0000000000000000000208) :=
(br 85
(k 7 15 0x878a93947d996304838578728af17a3f8cd1b21ee99a4618a3fd3711712a2243946697241ca30919ca3344c8c535c3dc5c90f1824f832ce515e34c8f9ce21e1ce8b94318e304324608f719a31cb19162f625c3c9361c251a5e0c51ce48d030c91b2638958c711244c9707b9962f53f10734ca7)
closed_5_117)
set_option maxHeartbeats 8000000 in
private theorem closed_5_119 : ClosedState 5 238 (0x2000000000000000000000000020, 0x10000000000000000000000000002a28080a80000000000000000000208) :=
(br 89
(k 7 22 0x4c8673dc1f615c858bd076978cb1825787386f1c246c618669fe4787b94e0e1394878fe19a21e7b90e14314e728e720c304d30619ca25e32c4895e46c6993e0a7256264f70e534c32ce125c34c878e526c34c384dd0a20bd64c9b0d321c34c7b88717a5785793e43ca308f92319a728e735c19a3fcaba5e41c43ca31529b832ce52361ce3145e9a61ce3744d8b14ccab)
closed_5_118)
set_option maxHeartbeats 8000000 in
private theorem closed_5_120 : ClosedState 5 238 (0x2000000000000000000000000020, 0x10000000000000000000000000002a28080a00000000000000000000208) :=
(br 91
(k 7 20 0x1fc19ce18b640c3949d0f719a40c9d88d0e520c8506c8991862c4e505b3ec970f727c1627b9ce1ce2bc7d8ab097a061541e88515e31c9713a2342746190e43c8b0619ca8d8354e71ee3ecd30830b91a25e8b11030c72749b1aa18a7094627630c9f89d8d325c4d88d90727e144a32cc384394558c329e6585788f1869d8a50a12cc8584b8812a62cc638b90be30c2bd3b2b5330e71f63dc2b4a910713a518ab29c43cd7)
closed_5_119)
set_option maxHeartbeats 8000000 in
private theorem closed_5_121 : ClosedState 5 238 (0x2000000000000000000000000020, 0x10000000000000000000000000002a28080200000000000000000000208) :=
(br 95
(k 2 2 0x3842a4e7)
closed_5_120)
set_option maxHeartbeats 8000000 in
private theorem closed_5_122 : ClosedState 5 238 (0x2000000000000000000000000020, 0x10000000000000000000000000002a28080000000000000000000000208) :=
(br 93
(k 6 15 0x23e699ce1423145c86098635cf706b8b93947398e0c53952f0ad1a24984cce71ca234618b715a1ce5389f1a2334a30f72cc5f8ff)
closed_5_121)
set_option maxHeartbeats 8000000 in
private theorem closed_5_123 : ClosedState 5 238 (0x2000000000000000000000000020, 0x10000000000000000000000000002a28000000000000000000000000208) :=
(br 103
(k 7 24 0x1531b216c3ec7f07d95eab87b0d326e2646b9531b23249705b9ca418ff07b8fb22e4b9962ae34c4c9660d73946c85c9a64785b8c10b71a644c9721c5d8bd17e1ca3ec9f0e51a64d8659260d3384a707296e2066591b21e45853c5b89b22e35ce528c3ecc7)
closed_5_122)
set_option maxHeartbeats 8000000 in
private theorem closed_5_124 : ClosedState 5 238 (0x800000000000000000000000020, 0x10000000000000000000000000002a2a0000aa000000000000000000208) :=
(br 83
(k 6 14 0x5aaa61ce24cd90cb3ec304830e716a45c588f734c34c7ba1619689859c7d90b3947f8e730c1fc688c51a61b24dcfb0c71ca61976216304659360619ce60a7e48c30439c7095a3345c83945f19a5891318a2d4a3)
(k 8 18 0x2047f9371921ca5f8cf10e14a3749706a92f394878c91b24986791710e24c85821cb90e124c3443d9321cce51fe5d86c93f17634412e4dc9798224c2744f8b9264e51fe6186082d4e13949b8dd1b230c8991612651c5f85d94a10e4ec858c3126085b266094a7295b0fb1866e8728931fe6790f26c09f3042243b8dd2ece10c114a33c33cbb1864bce50e543c2e4c71620a1394b50bb27631c5a92b1723148f32c10b2d44992b136708e534c51c4d82365e97627543045d1b2ec4d8cb54c498c30cb1262b4d339c172344678dd0c119661848c81a3632c4594a14a4fc9da9e7b827cc109f18a5090b1a673906091a060f626cc50d922c2ed270618cb24e6c8dd27c3152b1a670848c9787b13e7082e4e1196304c3070b26a78588bb1964c8c99361323848b39434c5d8cf39ca3))
set_option maxHeartbeats 8000000 in
private theorem closed_5_125 : ClosedState 5 238 (0x800000000000000000000000020, 0x10000000000000000000000000002a2a0000a8000000000000000000208) :=
(br 85
(k 5 11 0xc324e126588499721aa508cb3dc0ce738f743c3947d98e0d139c7b9a619625c858cd24e34c9b)
closed_5_124)
set_option maxHeartbeats 8000000 in
private theorem closed_5_126 : ClosedState 5 238 (0x800000000000000000000000020, 0x10000000000000000000000000002a2a0000a0000000000000000000208) :=
(br 87
(k 5 11 0x628b9304698978858e148c1728395632c32c5894633c4bcc7394818878d314e2ec628a319e22ce7)
closed_5_125)
set_option maxHeartbeats 8000000 in
private theorem closed_5_127 : ClosedState 5 238 (0x800000000000000000000000020, 0x10000000000000000000000000002a2a000080000000000000000000208) :=
(br 89
(k 6 11 0x6198232c45847d1b19622d430cf256979ca0cb34ce704f8cf162728e728c19a658c111b2e648cdd0e728ca70e70cb34cab)
closed_5_126)
set_option maxHeartbeats 8000000 in
private theorem closed_5_128 : ClosedState 5 238 (0x800000000000000000000000020, 0x10000000000000000000000000002a2a000000000000000000000000208) :=
(br 91
(k 6 13 0x2bcc10bb1261762c44e93249c619ce21c30cff0539ce51c2167391e48c7f9a61ce2ec4a8c519e51847ce72cc1a232c509ce384ab)
closed_5_127)
set_option maxHeartbeats 8000000 in
private theorem closed_5_129 : ClosedState 5 238 (0x200000000000000000000000020, 0x10000000000000000000000000002a2a800000000000000000000000208) :=
(br 115
(k 8 20 0x52c5589b06b1422ad0b03aa1e234418878ad29e44c8388f2a4a70a11722446482ac5f42cb78a71fc10e26c7509b4bc4184490b28c276978c91fcc7020cad1465e8c926629c6a90f22c08f11a158ad29c6186488d31d4703253b2462241468f88121e4195a41ccf0b916a0a73344688788725e47a662546385187f42c9308f28232cad96f04c88347c898fe41c3246a84d29c498cf2164b8f710b10b29c31c8595257849c47a9e2f4568508b51726785390b2bc729660ba2dc528cb14e48c2e46087f2543548b05e89e5481596626643c5c95e1122f4ab0cb49c22c999260cf1d45988b33e4b8e52ec0cb3445d94a43c4d817cc11762dca729e50c5986093747c5a9131ee33c9f)
(k 8 22 0x2ec1ba08cad12f2ec5f92e42c19a42c890b72ec6c85f99e4784b86ca6e2fc2fca116e3f8668d12762fc9312a0c11fc399620cb2368f8b725e3245f89312a14a588d913733c9f05e93e33c6a8b712f1aa588bf0d51fe4b88192a5984f8d50cb1aa498b70b33744eccf21e4586e9471523444f8b11664381dc5999e2ec4990310713e2fc64a3e2a49b03b9761d44989f16609f2b45999e16e4dc4f8b31fc5885693640caf059a16166959461031166788119612a15a54a0e49c364408cf2943646791e18633c5f92e2cc354a30cf26e24caf1072664d86586795a4f94e708e5))
set_option maxHeartbeats 8000000 in
private theorem closed_5_130 : ClosedState 5 238 (0x80000000000000000000000020, 0x10000000000000000000000000002a2aa00000a00000000000000000208) :=
(br 79
(k 5 9 0x2b46a8c90a19362ac6198239c39cd90c112f1ce819c22ee39ccb)
(k 8 18 0xab1a22262946e97624c3048998a22c2b48d89522e619ca15a13a16e3d8c322e66842a060a94bc6e97616e41c930d91763fc669160ab186878d91764b90b0858ff2ec8f3ec09315a25e2dc771524ed0f38430c30c9914a374e50e51423346e9760dd2dc56887a362048995e1ca6a8bd26c0b725e334529521764c8b120644ce51033ec15a6ca0e5981668787326e1823e8c33941764293b3ec3ec30cf717a3348b0899ee21e7d92628e1767b8dd186344970931422ec599330b31867290b1fe4d97e04992711e5489707d12a8986890e1c43c85f92715e09e419134ec0dc4ba86728568af9ca48c7fa0604d8be4ec5288739458a360b516e729072063fcbb1031520a93947097e1c25d8b11821ca5a87b8b518a3547f9662f42ecb922ccb11308f31c31d5706595a16cb513a1aa30c448a12ec32c8b0e525628426cc9176344970bd9234bc4595e3ece7))
set_option maxHeartbeats 8000000 in
private theorem closed_5_131 : ClosedState 5 238 (0x80000000000000000000000020, 0x10000000000000000000000000002a2aa00000800000000000000000208) :=
(br 81
(k 6 20 0x662dc169831cc36465abe55c348858ff294374871860bb32c9b18e4ac9785f8c327c44c958d92bce50cb06f1323951321673907)
closed_5_130)
set_option maxHeartbeats 8000000 in
private theorem closed_5_132 : ClosedState 5 238 (0x80000000000000000000000020, 0x10000000000000000000000000002a2aa00000000000000000000000208) :=
(br 83
(k 4 8 0x10a30c498658ad19a24d03384738738fb2b640caf)
closed_5_131)
set_option maxHeartbeats 8000000 in
private theorem closed_5_133 : ClosedState 5 238 (0x20000000000000000000000020, 0x10000000000000000000000000002a2aa88008280000000000000000208) :=
(br 95
(k 6 14 0x688fb21e364274649070b74ec738c13dc2344387b1421cea18d51025d8dd0f717641ca51531862dc738fb0c91c25d8d11ba4989990f27e40cab1621ce3dc8f)
(k 8 18 0x5e91b0c13149738422e588c908b51c6883044c8ee1bc3f824d3324630c4c98a3444d895334599ce11739c870c31aa2d4508739072b453c22cc319a324b30ad21630c59a6e13657c448ad18a354334619530fa4bc7f47c47c5285688d13a1865e9220bd25e5a8c928417c9da3642c8709998621c839130c3224509567281ce3389d3346c86c86c8e619a36507061a963653f15642c0ea4890b29e2f4b33dc18672a6650cb702a4a399a21ce70cd16e39cfb09114a16eb782f8b721c559ee4782ac4e8c308f42c30c5a8d516e488398ab4ece50e725635430c59a961ca9d99a16e2f44d9131860c93dc618ad20e2c4e72a40e630c9991339c7b86690b2944d9822ce47c6288b8ee2a4fb0c3296324152618911364dc978b73947f9b25385b8b915a21c18a6090f07d254599ce3446e825462a2639c4c84694a7b8729420a939c898e11b2374858a129cbb))
set_option maxHeartbeats 8000000 in
private theorem closed_5_134 : ClosedState 5 238 (0x20000000000000000000000020, 0x10000000000000000000000000002a2aa88008080000000000000000208) :=
(br 81
(k 6 17 0x186878c514e364126878bb39c1bc3f87d13630c9787393a2265f88f09b186529ee1ca43c6883358309e73956226304bd0d93740ad3dce72063ec8b93719a2f4334dd2cc588d5)
closed_5_133)
set_option maxHeartbeats 8000000 in
private theorem closed_5_135 : ClosedState 5 238 (0x20000000000000000000000020, 0x10000000000000000000000000002a2aa80008080000000000000000208) :=
(br 99
(k 7 18 0x39c5e9372561ca3fd0b0e526439c668b11324dcb320e08d39ca91720d52844a95321610e2cce71ba4987392e08910e7391e1ca539031f61fe2f4998b91a24ac818d51c25186088d26e4cc8f8a7a5641c818e12861ee3848388728cab)
closed_5_134)
set_option maxHeartbeats 8000000 in
private theorem closed_5_136 : ClosedState 5 238 (0x20000000000000000000000020, 0x10000000000000000000000000002a2aa80008000000000000000000208) :=
(br 79
(k 5 13 0x1b41fe668c72744586394644ce71c20a721c898fb25e47c8790b46c384d906c9c26180be8d9ce354ab)
closed_5_135)
set_option maxHeartbeats 8000000 in
private theorem closed_5_137 : ClosedState 5 238 (0x20000000000000000000000020, 0x10000000000000000000000000002a2aa80000000000000000000000208) :=
(br 87
(k 6 15 0x5488722616e50c858d525c30ca511e31c5988593b2ec30ca30a92ace50a3166166314919763443f8ff0998d143c9d14e7d903)
closed_5_136)
set_option maxHeartbeats 8000000 in
private theorem closed_5_138 : ClosedState 5 238 (0x40000000000000000000000000020, 0x10000000000000000000000000002aaeaa8000000000000000000000208) :=
(br 93
(k 6 17 0xb110e8590715a093384b92762ac5285696a18242c9b060a1613a4d92f30c13e2ac4790a2845ea2e142304599071a253829d0715a5788591f11723e608b114241c5385895a5b86090712a226918a10e14acbf)
(k 8 20 0x2b4a924625c879173846085c9a224e1226c90f20c2e43845e9070ae8d85c9a240c539361b2334b302f88d14245c8b2261aa2dc2dc8b18a708284b70c114a9187089527c628a926c13e0975ac2d9c244d070508b1364b719a23c930b70c927cb32fc0e11b25b89908f9668d8fe1923147b0c5226458859171924182e4598e12dc8d9360e124644cb317e0c12148311626e3d8ee2662546087d96e4382647d96e19248cc114a2362e52f27c1b242c3996e4bc930cd2362648b8d125c2b45b95e2362dc384ad29cc30919f647c6289b8ee3242262f88b17a4387090b2a6304a70d125c30c478c1172192498a50c322e5e97e41c588b30fb08317a918b30e125c9f90b20e5b8628fb0628e23848d97e2cc3848390b2dc9f0c31b241c5995e5184289313a2bc9d90f1721c24f95310725444c9996240c8b83843b9033048b8384852b42945c8fb2fcc305096727e838c50a11c28d9032dcab))
set_option maxHeartbeats 8000000 in
private theorem closed_5_139 : ClosedState 5 238 (0x20, 0x10000000000000000000000000002aaeaa8000000000000000000000208) :=
(br 114
closed_5_138
(k 7 14 0x5f12651ccd23c628344cd1b218a5189125c18a4cc5e8c9126878b11665f822e2ac4490a24cbf23e2161464bc8d8053145f92e5d85e89d9b22b45f8498bd11e2fc5a9764f84bc354bf1621dc628a93346c8b308795a5d85d8bf0bb25c838b328ca710f1b231443c5886f2fc2b430c46d8f15617d5b2ec498274bb48c3642689317259840cad4dc15a668d929caf06293323e2c50f0c10cd18a4d8a72ec45c618ab11e2849195e2ccb7))
set_option maxHeartbeats 8000000 in
private theorem closed_5_140 : ClosedState 5 238 (0x20, 0x10000000000000000000000000002aaaaa8000000000000000000000208) :=
(br 110
(k 6 13 0x1161162acaf8892a45389b0959b28d89f05e88f90f10c2387b2cc48c9b0bd22c2fcab08d13a23e548ab2565196e728c3)
closed_5_139)
set_option maxHeartbeats 8000000 in
private theorem closed_5_141 : ClosedState 5 238 (0x20, 0x10000000000000000000000000002a2aaa8000000000000000000000208) :=
(br 115
(k 8 17 0x27e15e2dc4c9ca17e3948b3ec1c244ce50b743c9305b9ca3245a88995e4d84088d95b44c488b91f641c3dc8da160d11aa304648a743c708689ca5b82743084f42c458899071fe3849f2bc18244cab864a6626ce51aa344bf28c42c459172860b53449f14e2247083849ba3672847cd114e31449a1e10e1c27288599a998568d50dd1aa45c66982126394af0c120e344a916a589561f614e20cc525628441c4f86a99a9185092b1ca4a86a93618a20c384369472e47b95e18a49827c991464ec5497e3fcbb04e9171162ace51172ec7f84ccc116e50c568dd18a2264aa1e15a2fc6e8c512a384ad95e12313a224979ca2ec668bd1fe5186691326c1ca8d8958a744c9989927626c2bcfb18a4b844ce50a9162878b724c0fb47c4598255c6291e6181462750b1c244c9794715e1a24b8c30c927c5585b97e1864d8bb394b3)
closed_5_140)
set_option maxHeartbeats 8000000 in
private theorem closed_5_142 : ClosedState 5 238 (0x20, 0x10000000000000000000000000002a2aaa0000000000000000000000208) :=
(br 99
(k 8 23 0xa796e2f4e50b739c9b046d5339c7b9560ab1622dce512b10b1925b9ce59846c9189b16242ce50af2f639444c5f937344998689827387392b2ac1927294e51847ca315a2dc2565b9ce3647f97624653c8f844c55a8e2744691f26615a2153b136738a70e73646e89f0e71fe1fe978b914e1ca4f9460d13942dce71b2599860831362cc5d8898bb30ce725c6a8fb0216a194f16247cb710b28c5f9ca15630c598bb0ff28ce702acc913226ce541c9306a90b3942dc4acb314246ce704489b39cc31c24783249da462fc6a8899562cc324c3049cb71ee898729860bd20c89a3617e3047b8b328c4ac528b317e558bb39c0b717e2e4c923629c304bd12a518ab1260b744c6096630cff21e3ec8b)
closed_5_141)
set_option maxHeartbeats 8000000 in
private theorem closed_5 : ClosedState 5 238 (0x20, 0x10000000000000000000000000000000000000000000000000000000000) :=
(br 121
(br 117
closed_5_4
(br 109
(k 8 23 0xd70b632c3d8778ad23e3b86792a12f31c6a8ef1b234c8b0a117e31c7d8d91a64dc9f0d70cf1aa6990324c3642e4549a635c8f0c51c215e35ca920655865c478c748c5f91326e3ec34c910c71925788b8c74cc718d729c2bcff0a51de34c6a8c72ec33c638ad156354528e11ae1ae8d8709330a529c6b97e44c6e92e0ef19e6985ea064d813a559b234c34cbb0a50be26c972dc0a25c8ab22635c2144e84e9562444b8a140c608cf1de1aa314d31fe418578fb19233c6b89508515e2dc5092319e698a79171de25c6989d8d71de2bd3330434cbb21c31c7d8b10ef2e46b8a50af1ae34cb719e2068f8698cf15e47c8194e2ec35cff20e5182ecbd86f46cb3)
(br 107
(k 8 24 0xe62c49f16625c2cc4c83c90b25c1cc8d1268185a8830b124c919a61ce47c2e4a78c323e39d0304f9822045c9a61a646c970d92cc34ccb29c34cb703c8b31fe818d308314e6093613618c4684d93b14e32c5b8b3364498ef1a64582d84f8a71723bcd321c16e2b45c9a609f29620cd30ce3bc4aa4e0d12d45cac61a64b8698d916e4591e1360972d4458990b32dcd91de34c9d095b2655834c46d4f27c64834c9f1863bc830d325c27c978c321c3bc618b12cc34c7792616229c568b51964ec4891e10634c9d09319246c8b1132acc706387734c4b8850d34fc8f90b2fc44c34c930c71a69f84a91313e24caf94316e5891f0639922348f94e364af09b9166783bc8312357c40ca72de39c34cb705c8c74ac4a937226498648c1256364af0d31925586097e33c6a9461862b4e3)
(br 105
closed_5_10
(br 103
(k 8 18 0xbf0e623e1e44e8738f64eccd07284c92a2b49b0e51fe5b8c31de5d80ae1dc9b43c2ec688ad39485037936264388659ca17e42c339764b8508b705b8561e4979ca2eca90bb1863bc11a429471ee2fc9b1471ec4dc898898c357c5f92e12e3dc5f93e60816c5c8e71862ec870e62862543595f1de30c830f61ce4b86191e2be4f98e1521c64b82e53b2ae6394e03dc7326c338b71768785d8ef11a4287b8b9176548538bb1de2a4970c931c718e724c0a930c598bb20e4ec959ca2463bca79071863dcc71c618625c52a363348b11f0f724c738778bf2165d82fd1f1265487298638c538548c131c2f48d90f27c588d50cd1ee5994602791f5ec44c6a8ee0e509ebd93227c9f93609b43c718cb0d5284a90f71766184a91a31e2846396e1963fc5b89310639c8b0419ee46cb10c721e30cb309b16e4ac59861186518a38c729caf)
(br 99
closed_5_13
closed_5_19))))))
(br 119
(br 111
closed_5_23
(br 109
(k 7 21 0x13b08d5149195e0e325d3710605b9aebb8c305e9462a46b8c31bcb18b30b32842a4508b30b354c858d725c1465b95b2464d82dc60a3e1129d8c320c2bc9f11724c7199a18a4ac2cc4392b13e23d1b0b315e23c439772b6a184c9ce6989d8af14a19cb986b13712c1ce508d71a2bf97b11753c23ca30c31a224c770c111e264bd8a320c978cf0e714a35cb310b29e2949593e29c5f97604f0861bc5891f1668d87389b15e50c959a632cab)
(br 107
(k 7 21 0x48c5d92722e176669461a63dc3dc8512248c45ca30b92d52f0d31ee0c524e698f72ac3d8bb19e2e4cb04bc85926214659ee334618659a6478629fe19a24e65867a5e4b817a568cb3dc6694a25e52c32ca31c234cc70528dd264488c3142324878cf22c1f6568cb09317630ca126c07b2e46989128c2e44c8a51c26589714e578658628a51564c891216324678ff18e418658669462963dc5189718e97966113334b7)
(br 105
(k 8 24 0x22614a4b88117647c33c2cd1f26e2047f9362062049f09793644c3149992e2264dc3587720c25cbf8529761ac648fe2cc668bf8b321e3149f46c1765687750c2ec2ec5a8a15fcb19961361ec6286291f18267873a9e18a4f86691b1fe4c88b9965184b85293e2ed2b09b09b5fc23e204a78ff26ca30e72545898e14b28caf03249922e608cb28e28c959560ff28c2ac4f9171463d4cb0ff19e5685887b2ec8792619e0c12b4572de182418608bd27c2b49311b1424c8e311b32c28c6789f28e334b30e7276578ab0678f62ac6e8932ec43c678dd0a320c2365e943126978bb2a48f1ee25e25eab87313632cbf14711e2fc4cc5f93b11e27cad1562bcc30cb12b15e28c9388d0f22a446c993146e89b11b2863743291e09746c578b51629d85493b19a39cb317e25446c6e99e12746d130a313e558c31ee438678e712a2446284eca989f15645c2b18e8d83649f18624c5f9174bca7)
closed_5_29))))
(br 117
(br 109
(k 8 24 0x2646988d1be3b86f85d8be3f8738dd17e418508529762fccf12f1be20c5d98e17e2e4668c30bf39c1221fcc30f240c918ee2ec2fcc711b1be678d323c25447cc711e39cab055a2623c2c48320634c5f8c327c0c92fcdf1332b4858618d139c638d325c2a4a38e725623c508ff0df4dc5e92612a25c6791f0b58c34bcc71ce15e33c738ff4dc3049791e18e2fcdf21e34c8b048c6f1321fcc135c53842cdf05728a2263b90b0c711cbf89f0af15242cb94bc878d31ae2ac9b0698cf0d3594348890d327c3fcab46c43cc321c09d0fe5c9ae2a45f90319a17e9b82f93615235ca7035a6e26c5fa5e34c7384d88f31c6f96e0a519a39cd111f21e6e8950bd0ea30c958df1569785e8b114a5c8669ae17a2e46b8dd0bd4aca394e1ce29cb728c0bf2546b9820bd0f22490f28c538b70c337cb3)
(br 107
closed_5_31
(br 105
(k 8 22 0x7391f1ba22e324314c71ce38c858b12bc1aa325170fe224718b11a24b85991b2562a422ecb90b18e384af21c15e318cb9ce17a5c87392b4bc2ccdd0ff21c6a94610731c5490b30c39c838ff26631c6492f11328e2847d8ea5b86a8c51a21dc7d81dc8594641c63a3e20c2c44399638c3847196e49831cff0ff2e44bc4a8ff1464986e9861ba438899ce2665b91614621c418e724667839cad10a46c8389528644c718b32ac18e5e8871fe1fe8b88d99e23e2b4930e719e5c8838ff19e3d42e8872ac3fcb30d519613c5188fa5e20caf26c20e4cc85a5e21c5189112333c598e323c45c5894f06798a518d51ce1aa33c910af0af52c9508d19e4194e2264ac47c739960e12f45789b2163252f0ad23c67839d1f19e8d89594e30c4bc8d8c92dc9f0fb19e2f46888592a374bf)
(br 103
(k 8 25 0x13b1722f4718718e121e3044b87d11f1cea18708992e21bc4b90a23c9b97e4ac164508fb23639c9387394314229cb132c10f29c4798232d630738850ee2f4bf04ec8b2c4cb13323c4cc5f8c329c7190b21c10a284b718220638ca711b24e59c958a732c38cc18a10cd2645286596249cb197e4a8658e314e314df04a8ab23e2d4438c337c2c45c8b528e25c30c719426590628e2c4c70e311b2c41a26f8cb2064ac8307196259c6188323e42c872bc2e437d0b05ba7e294a917e16e37d4712331cbb029d0b17e48d1b0b537c6c87088194e30c6f9961be5d86f98e4f8658708c121c3588f93e17a39c71a1e16e32cbb0fb17a43cbf26c17a3ec5d89f37c43c8b9231c62ecb712323e1cc548b51c66592617a24e858c31ce14a39c4a8852fc264609471ce6586691b26c2d44a90f18230ca705392612e5ea2e18a18a8f88d0d1264529032bc14e8b8bf1b25b83c8d12ec45c538892c4a3)
(br 99
(k 8 20 0x1922e41427190e1722dc5892617e3b85894f172418628d11c62f4324a517e48c9b0d120e3244a9663ec2f45b94f1f626ccb19c2862e4568752c44381f4b12cc39c6a8ff20c39cbf026cad39c5c943166648438bf226718fb22c17a718951724ac3588b10629e48c95a2624c32ca1966578958ff29648c5f8d129c0a124c5ca5638c41c5b8b11ce978588e721c344bf1c24784bc5895e0d52b48b0e116a4398611f38c9595312f44c51d230c925e20c918919c6458858e32465789192715a6193e16639c7085e8fb2fc22d1313e26644c8711313c578c32ac42c7088f9c620c344990ff48c6488592b2b63249192608f124b30992acbb)
closed_5_36)))))
(br 3
(br 115
closed_5_44
(br 113
closed_5_53
(br 111
closed_5_62
closed_5_69)))
(br 9
(br 115
(br 81
(k 7 18 0x32c7d8d716e2fc22c698d71ba7186f8d319246c7197a1a624e648cb33c0af55d1318253c658fb1a637cc70870cd18c21ccb23e09c708cf344224608fb08d17e3848f8a542cab041943136698df1ba6d9070679923ec658538cf13a8588f9b62e46a9660b94fc35d1b20e3fc678df2ec1765c8cb14a38413229c710c624670a260af1245b92326e6885b8bf304e512f13a2e424cc719e2f432cb388d1326d9371ae17e558378db2ecc3)
closed_5_77)
(br 114
closed_5_83
(br 113
closed_5_89
(br 112
closed_5_94
closed_5_101))))
(br 113
(br 111
closed_5_104
(br 97
(k 7 19 0x5b09252c2dc6492b2743f91f07f16e4388f0959ce41c6494e13e1965f8c907f17e52c1e87d27e4184992e2ac196528c917e4fca71ae7b8608f71aa47c4787f13e3fcbb0589ce29c5b85b8cb17a35cf717699814739c3e8a516e2f4588e6384c11ee2fc394cb0db42c5595e0e54fc5e8bf1fe23c5587b95e36d2719e1c21ee3e85b8c127446d1f0c11b6578608db23c36c72a8633c1ca5b93e35cc7)
(br 103
(k 6 17 0x519922d4708648b720e21c9d8c1256698db1670c928c44c5aa5e36cc71271132365092b23e99834d0716e36c8d868907182518951071ce3852f0d34ac31d1f1471b65986992e5786993e13b34cbf0bd18a658d7)
(br 95
(k 8 20 0x18e3ec5b8ce19645cf704192a2642653b0a18fe1cc5b91721d1b09da362647d8c71e435c60923056a8624cc71ee458528b90ff26e31d430f752c53c6292651c3153b34c1268187f1162967b8638f746cb308b9422b4588d313e22e35c819531a64c8739f65d8488e708b1f6638819760fb2b4598a146c35ce50c11426991e0e729e24cfb2564dc8f8448951ea4dcb70fb2e46da4e2364ec364508e13143fcbb08198a3fcb318e0c132d3706c96e304b51ae4b8588bd1ce3647f8db1471ee21c5e91615a36d271f634c6b895a7610316a978c12cc1fc698cb2ec24c6e92e578314648d71b65b86d8e746c1ca5b9722be2e46b8e750c5d8af1a69f8304c50628fa35cb710318ea18e10e714a938738dd1922d4bb0b71ba2b49b96605ba06b587f24e31c899172f444ccb0cb34c1c24991f2bca30c10cb2842366587b18e2b44b8fa28c5b88d8d321c7d94e1762bc58c578bb16e3eca30af4fcab)
closed_5_110))))
(br 111
(br 95
closed_5_111
(br 107
(k 8 19 0x658c71461ec4d831ccb27e40c698a52168f88b91f2162847f9072ec28462a4e176384728528c72f468a5e04997a508bb1a61764c83288f52c979861922745e84e9130f63546390b2844f87d8bb21630cad21c3145d89f1460cb3145d94a12242cb51fe418698c90d34bc284c71b221640d1f29c1967d8bd0b511227cd106592650885932334638c32ac3444d93b1763ec9b8ff18618a3fcc3a7e34c5596e0ab42c648cb14209a1dc4f89d50c8195e14f16a43ccb20e26e47d0317634c17a6c8bb14a2b46992719a394910c31a6224728d9264b3)
(br 93
(k 8 23 0x628104c51f63f8dd0e119644c33c7087e1ac6e93e1ce2e45e88f20e4dc708db1a23752b06d8c53246e8e70e716a3dc6ea561ba658488e718e5ea7624628441c858fe0c92e46b2b611e62a8606b3dca30e721649c344d314a32c679171fe2dd4706290750c4f8b11b622e2f4a11ba6187b8d50cb1a6628b50e728431c72a1630c6e9361a64ec638c30c333c919271fe28d2f1371362847d83f1ba1ba4092322616e4185e8d61c22f4ad4cc1ce325231f642c45c68a8e3fc20cad10b2f42e47f9421424ac7d93e28e394899960f733c838a91fe4d8d32bc23c6886b0d150c2e485a0e1b65786a8fb47c21c578a91a61aa5c8db25e3747da5628c2645e8d530c3846a93e55839c6aa46216a58fb12319634483a262de578db0ab17a418278af1b6998a329c1ac5c93b08524ea594308b1a62c4a51521ba1ac9b08b31c5185e8e11ba538af13b36c33c6d8ff4bcb3)
(br 99
(k 7 17 0xbd20e20c1b6a188916e53c6a93626e898b919c39c6293b0c348c2e46710b2c46da7e17220c3389195a36c2e46da263348b0649b62f4c99071022846e90b25648c3445c8d928ca70e71862849189194e42c8f0a50e711a958831372b42c4a32cc2d42d4b114a2845c8518cd47c3fc6ca9e658fb)
(br 91
(k 8 20 0x48c6e986344518d31031ce34c6d8ee057a5656c448d119e918870ff4ec30c5888b2b43645190b116628a58a920622c6e9066483fd0b21e33c998db20615a648698db274a709799e1ec4492314234cfb1031a23841f6ad90b29c39c678d12b434d3b1231468ba3e21e2e46c8e71ba1fe8b856a3e1b640ca74dc2163145188b13e244c91b630c3446193f1ee36d3b0c940c365370c93ec9b1031ce3147086e8e519e4689b0d92942851f2cc19a5e8830d917a5286c8d329c1cc819361b23ec5e8a12ccab)
closed_5_116)))))
(br 109
closed_5_123
(br 107
closed_5_128
(br 105
closed_5_129
(br 103
closed_5_132
(br 101
closed_5_137
closed_5_142))))))))))))
end Case5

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro p hlo hhi r hrp h3 h16 hx
  have hp : p = 4 ∨ p = 5 ∨ p = 6 := by omega
  rcases hp with rfl | rfl | rfl
  · exact solve_one 3 (by decide) (by simpa [Nat.shiftLeft_eq] using Case3.closed_3) r hrp h3 h16 hx
  · exact solve_one 4 (by decide) (by simpa [Nat.shiftLeft_eq] using Case4.closed_4) r hrp h3 h16 hx
  · exact solve_one 5 (by decide) (by simpa [Nat.shiftLeft_eq] using Case5.closed_5) r hrp h3 h16 hx

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2.result
