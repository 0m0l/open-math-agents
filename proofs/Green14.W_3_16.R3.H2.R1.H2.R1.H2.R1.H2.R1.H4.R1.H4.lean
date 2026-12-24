import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Proof of Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4
-- Credit: @GusEllerm

/-
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4` (single unequal reflection pair at p ∈ {23, 24, 25, 26}).
Lane-parallel bitmask unit-propagation engine with mirror folding adapted from merged
`Green14.W_3_16.R3.H2.R1.H2.R1.H1` by @bigdegenenergy / Michael Siebert.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4

def F0 (P0 : Nat) : Nat :=
  match P0 with
  | 22 => 0x3fffff7fffffffffffffffffffffffffffffffffffffffffffffffbfffff
  | 23 => 0x3fffffbfffffffffffffffffffffffffffffffffffffffffffffff7fffff
  | 24 => 0x3fffffdffffffffffffffffffffffffffffffffffffffffffffffeffffff
  | 25 => 0x3fffffeffffffffffffffffffffffffffffffffffffffffffffffdffffff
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
  · have hall : ∀ y : Fin 238, (0x3fffff7fffffffffffffffffffffffffffffffffffffffffffffffbfffff : Nat).testBit y.val = true → y.val ≠ 22 ∧ y.val ≠ 215 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · have hall : ∀ y : Fin 238, (0x3fffffbfffffffffffffffffffffffffffffffffffffffffffffff7fffff : Nat).testBit y.val = true → y.val ≠ 23 ∧ y.val ≠ 214 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · have hall : ∀ y : Fin 238, (0x3fffffdffffffffffffffffffffffffffffffffffffffffffffffeffffff : Nat).testBit y.val = true → y.val ≠ 24 ∧ y.val ≠ 213 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · have hall : ∀ y : Fin 238, (0x3fffffeffffffffffffffffffffffffffffffffffffffffffffffdffffff : Nat).testBit y.val = true → y.val ≠ 25 ∧ y.val ≠ 212 := by decide +kernel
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




namespace Case22
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 22 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 22 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 22 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 22 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 22 238 s :=
  branch p h1 h2
abbrev sB (s : Nat × Nat) (p : Nat) : Nat × Nat := (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))
set_option maxHeartbeats 8000000 in
private theorem closed_22_0 : ClosedState 22 238 (0x440000000000000000000000400000, 0x800000000000000000000000000000002800000000000000000000) :=
(br 81
(k 6 22 0x18e384628bb12e3644d8df19633c608870e11ae5489909718a588d11062dc2546b8cb1b2264af1aa1ae21c6888316e4e8bd)
(k 8 27 0x1bc5c8d517a11c2882cc9f324419221722145d8bd1e432c6892e0c724c3b8bd1ae588b50c31262c45c8791aa20c5a95a1c23246886498235424c638e12e45f8fa16a1823847916225c658c91fc384478c916225c3049f0f640824c5997226c5787d0c3204588618b332430cb521c3447087b18232c5c98a33c2cc5c8ad1aa1c2408b50c31723c8b119233c9505d9923842f8c516e31c668c11061ec3044196632c679321763245789316e3342dce11ae2e4354658b92fc32c6887b2043245d99e508588bb0fa33c37c6b8871222c4708f219e32c5a93216227c43172172344c318e2cca50d119a2bc708b30b320c5a86f94235c588bf18a548658ad0f63044c88b1223244789509b2845285c9c212e5e8b11a22dcd90931761cc31832ca115a418871be3241c45d986186324708cb1f430c3d8d718e4a8b91b22a43646a8b119225c418bb2fc20c4b8b91ae598668c32dc9d))

set_option maxHeartbeats 8000000 in
private theorem closed_22_1 : ClosedState 22 238 (0x440000000000000000000000400000, 0x800000000000000000000000000000002000000000000000000000) :=
(br 83
(k 5 14 0x35ce1136354608c91862fc30c9d1b210225c609421823644c96615a5a8df)
closed_22_0)

set_option maxHeartbeats 8000000 in
private theorem closed_22_2 : ClosedState 22 238 (0x440000000000000000000000400000, 0x800000000000000000000000000000000000000000000000000000) :=
(br 85
(k 6 19 0xbb196384a116e21c6b8364a119e324910bf0f64e8df0df2c45a8648d52540bb0f2419422546c94a1823542c8811262744a8a50ee28c708fa1926186c8c31ae5c8c50bb1c2324488d718637c9f)
closed_22_1)

set_option maxHeartbeats 8000000 in
private theorem closed_22_3 : ClosedState 22 238 (0x401000000000000000000000400000, 0x8000000000000000000000000d0000000000000000000000000000) :=
(br 83
(k 6 12 0xb711618e2fc5b9262cc304d309125c2dc678ab17e24c5986b3242fc4887b284284748ab2d431c5a85133422c9b)
(k 8 27 0x33c4088712623c1549919c4585f8bb11e3a46f8d119631c790de21421c5c8dd2746084389718e304428992ac15a5f8bb1323746f8b31824f84e87d1625b85b8971aa4885d88111e1cc498d118e1a226cab13e2cc6e94a0cf2fc5c8931362c41a89f0bf114428d514a5484d8a915a30426c559722946e86e99e4482ac4d8b31aa224a50730d63445d97e2742ac5992233c6f85297217e548dd28417c488751022cc678c113e0673a4598dd1565285892619e1ec449421964585290e1623046590a6985687b1722ac6889b1d25e8458851322f44e8c11aa14c6f8910d22fc2fc4e8cf102498891ba26c26cab0b72ec37455962648438589ba26c6485e8f21d2374a51a2354374648d32845c85d8c92ac6592a17e3a4598a11322c45e8c90e916e498c70f62eccd0bf0d21566e8b11aa32c6485d9361361ac508c91d234c5590e1a6528678591d25c8cd17a0ab2645887f14626c1292a2a4b5))

set_option maxHeartbeats 8000000 in
private theorem closed_22_4 : ClosedState 22 238 (0x401000000000000000000000400000, 0x800000000000000000000000050000000000000000000000000000) :=
(br 115
(k 0 0 0x0)
closed_22_3)

set_option maxHeartbeats 8000000 in
private theorem closed_22_5 : ClosedState 22 238 (0x400000000000000000000000400000, 0x80000000000000000000000005b004a12280000000000000000000) :=
(br 105
(k 8 22 0x408c106b0b639c2c84b0e25983a4c125c1ce608b50ee3342d94e38c19233cc11022544105b12a3745e86094a30c510bd1d21dc3b15e0c917a2043995a3743c83c94a2644a8cd15e3a43a48714e15a619420738d710a568c12cc618af10e25c7b0ad1d22bc6b85090e6587388714a15a548c30cb1ec6b8cf19a3748b0af11625c538b30e932c648748a7166608cf2440e9002658a12d43787118e1ec6188b07496a4386b1ba2bc6b86b8ad0f65e8cd0ad29c93)
(k 8 20 0xaf0d26482ccdd1363447186f1ce5e83247495e2cc910d11ce38c810f61223249914a08514e2949b0c61ec6a8b517222ccf0478d138c598dd2dc2944c8911722d46799616e16a3746a8b710e2e44c8c30a51722d4619021822e48b1a25686e8c316e2e4598d119e4885a8cf1ba4182b4d116a244418dd35c344738a517235c5e8cf16e4a85b8711ae30c67881182748618d71262d45e89b12a3444c8e329cc70b71a231c2bc830f61aa1ec47816c4289516a224239aa509860c323c5388314235c930499d24d8224e91aa2dc21c538f631c1548315235cb30e91a231c6b97216629c5c8d51a239c5b98238ccd))

set_option maxHeartbeats 8000000 in
private theorem closed_22_6 : ClosedState 22 238 (0x400000000000000000000000400000, 0x80000000000000000000000005b000a12280000000000000000000) :=
(br 98
(k 6 20 0xc91321dc578dd04c996438d71d21d2284930ad29c4a8a934c688b717223c738748c11322dc738d11c6668d5)
closed_22_5)

set_option maxHeartbeats 8000000 in
private theorem closed_22_7 : ClosedState 22 238 (0x400000000000000000000000400000, 0x800000000000000000000000059000a12280000000000000000000) :=
(br 109
(k 6 14 0xb71123145c8b310624c4d99a34c2dc528cf07b23c458d10a12bc659821662845789b1a235c738c32a4568e3)
closed_22_6)

set_option maxHeartbeats 8000000 in
private theorem closed_22_8 : ClosedState 22 238 (0x400000000000000000000000400000, 0x800000000000000000000000059000a12200000000000000000000) :=
(br 79
(k 7 14 0xc317239c26cc91022646d8e33340f65683d9d222c6d9a61a61ec6288111638c388611a24b8458db33c3345c8d10cd30c6d8d72a419a324738bd34c6889b0e719226caf1aa19234c488b90e626c538d52cc2bcdb0db2dcc1)
closed_22_7)

set_option maxHeartbeats 8000000 in
private theorem closed_22_9 : ClosedState 22 238 (0x400000000000000000000000400000, 0x800000000000000000000000059000a12000000000000000000000) :=
(br 81
(k 7 21 0x3c8cf1521441822297a12e628870608d314e5e899136738af1a212a2a4628bd12e31c7199a0cf11e2bc5e9a63344d8870cf264628610cf3046d96a0af1b6668c72e434c408ad1ce25c638b519e6b85e8af11e1a635c8118e2246783d89b21c2f45c8d727c689d21b624c718cb15a2e420cbd1ae1e45a8d31d24e8498cf17a24433c5e952304304448e726434c6093a27c749ba17a1f44889518a3a43c8d70a718e6e8cf0bd19a3146892e5b8d5)
closed_22_8)

set_option maxHeartbeats 8000000 in
private theorem closed_22_10 : ClosedState 22 238 (0x400000000000000000000000400000, 0x800000000000000000000000059000212000000000000000000000) :=
(br 95
(k 7 21 0x19a38c5a8c31a6374328770d31f43746387718628c4b8e313462834ccd1ce3746b0cd1ba2a4628631c639c7b0c31a62cc6e8e71c6324711aa1d22a4648af26c0af3a45c8790439aa6199a1d26986995a3143346495226c739420c61ac4389b19a3244f8e71ba688db05c98e34c2d4970863a428cd132c344b7)
closed_22_9)

set_option maxHeartbeats 8000000 in
private theorem closed_22_11 : ClosedState 22 238 (0x400000000000000000000000400000, 0x800000000000000000000000059000210000000000000000000000) :=
(br 85
(k 7 20 0x749821922f4528dd1ce698870c91a62dc638f20e9304698c91fc182638c91a6458698609d2182658cf2443546486b99e21c6e8950d33147396a19222c508d11221f43a98638c1d2638d7142324718d32742444b8c519e1a2638e31a635c304639d2354a30c90628d539c6489119e26cc11864f834cc116e32cdb0a114e5c8bf)
closed_22_10)

set_option maxHeartbeats 8000000 in
private theorem closed_22_12 : ClosedState 22 238 (0x400000000000000000000000400000, 0x800000000000000000000000059000010000000000000000000000) :=
(br 93
(k 8 27 0x19a608a119635c3c8e92dc568d30ea19636c748c515a4c8304d31ae33439cdb0f23a432c6b95a1dca50d319a3043c8e912e4082543b95a1cc738d733c2446287d0cd204528cf12a38c3c93e15a1f4658e719e5f839cc106b99a4e87915a518738c50e736c4f82892220c508cf0739a6528d72a4334748970e9294718c51b65a8304a516a39c719361b63a46295614a2fc6b8cd1ce2acc70851b6334578e31ce618508d718631c4c89b17e2ac2ac9f344254508c50fa34c2d8af1d213e348719862a46784289526c5a8d117e648dd)
closed_22_11)

set_option maxHeartbeats 8000000 in
private theorem closed_22_13 : ClosedState 22 238 (0x100000000000000000000000400000, 0x8000000000000000000000004172042076c1900000000000000000) :=
(br 104
(k 5 17 0x30c6089310e254588c91aa2d43b8cb1ae2fc5b8e70b316e668e3)
(k 8 19 0x831ae3244989917e3544b96232c16233972162196578c316e2fc2c46597a2e4e5032caf31c38c6a9ca1963c87189b1aa4c82bc468e732c3786d2cc5c96a0af17e29c3589317a2dc658b916a1cce52840cb1aa5a8af17e1f4509ca3d8428bd0ea2c41ae578a718e1ae4187525418635c610c92c49b0cf17a26c9309b1ae4686b8728c6508588e5186598678b12fc26c539726085a8770e21e43a89518e0ea2fc358b31924c85991a19e618678bd09a2cc4c87718e2e45f8c31aa5386a8a10c119e468c319225c7f09514e1dc4b8f619233c4d87b18632c6a8970c12d47d06392a2cc6796e7586b8330be19e3e8bf18638c3a8b91661ce35c3e85391a2e47189931c2c45c8bf18629c608bd196728348bf16630c638c913214e468b7142759021820c72bc2793225c2547384515e2f4b70b70612cc3187517231c8d0658c23ac738bf28418e498bd1aa1ec7596a38ccd))

set_option maxHeartbeats 8000000 in
private theorem closed_22_14 : ClosedState 22 238 (0x100000000000000000000000400000, 0x8000000000000000000000004172042076c1800000000000000000) :=
(br 68
(k 6 14 0x5786a92a2dc3b88119e1f45f9d61c63543e86b1ce2fc4b98e3442cc324468690fa2045f95e19e508d10af39c639820971a233c491425e8678c11a21a2598688eb2346a86896a15e33ca118e38ccd)
closed_22_13)

set_option maxHeartbeats 8000000 in
private theorem closed_22_15 : ClosedState 22 238 (0x100000000000000000000000400000, 0x8000000000000000000000004172042076c1000000000000000000) :=
(br 71
(k 6 13 0x2c45786b0aa3545c98e16a29c3a87b0cb26c3c88119e2fc5c9ca16615e5b89714225431cb51122fc738d51c6668d1)
closed_22_14)

set_option maxHeartbeats 8000000 in
private theorem closed_22_16 : ClosedState 22 238 (0x100000000000000000000000400000, 0x8000000000000000000000004172042076c0000000000000000000) :=
(br 72
(k 7 20 0x7f14e24c588eb2d4cb07112a6a86a8cb2141aa5785787d1123543691e648729021621ac758730ee1fc3d8d51022fc8d0cb15e2cc3888511a2643f8bf1aa7185785892a2dc5985b8d52343d8811c66b838ce51d6508728d514e284758c92e4394498c90931ca468bf30405312e2646392615c4a96e2d44487f14238ccd0bf112304398951aa38c618d711e688cf)
closed_22_15)

set_option maxHeartbeats 8000000 in
private theorem closed_22_17 : ClosedState 22 238 (0x100000000000000000000000400000, 0x800000000000000000000000417204207680000000000000000000) :=
(br 78
(k 7 17 0x1ca334334438731c65b8a11361f4378d7039c5799635cc71ca26c718731aa5a8728c715e648438728c92644d86f0fa39c6b87296a5c85f8af16e1cc5c86f1c615e648d72f42fc6b8950fa3345b8873ac3345e8e31ce1ccd107d1c62fc378cd1a22ccc1)
closed_22_16)

set_option maxHeartbeats 8000000 in
private theorem closed_22_18 : ClosedState 22 238 (0x100000000000000000000000400000, 0x800000000000000000000000417204207600000000000000000000) :=
(br 79
(k 7 15 0xbf3346a9322342643e8b128410623ccd15e284718d72dc378638b10f63ac4d972142538358970fe39c538b71ae5e81e4538b335c6789d1ce334c107596639c2d86697e19a4889d0e619a5e8b116e35c719a21ae1362ccc117a2dcc3)
closed_22_17)

set_option maxHeartbeats 8000000 in
private theorem closed_22_19 : ClosedState 22 238 (0x100000000000000000000000400000, 0x800000000000000000000000417004207600000000000000000000) :=
(br 105
(k 7 18 0xb72bc952c4538cf172244428d119a1a25a8688cb17e2047594212630c5c8bf19a2846798205b9624a8a70de3046887d1aa23c678cd22412a588d519e23c538810f6244508d10d12d4608cd2341ce2845f88d3045b8cd18e264578b11864f8e5)
closed_22_18)

set_option maxHeartbeats 8000000 in
private theorem closed_22_20 : ClosedState 22 238 (0x100000000000000000000000400000, 0x800000000000000000000000417004207400000000000000000000) :=
(br 81
(k 7 17 0x2bc668d31ae2fc718468811c639c3a8cd30419a6393a1ae23c508c913638cb10b71c6324588cf3442c4668bf0de162688e327c344588b717e7286b8c9162758254b70aa1bc738e513629cb90eb19239c668b715e19a4e86793e2c4718e52f42dc34c9d0e638c758d71725a8d5)
closed_22_19)

set_option maxHeartbeats 8000000 in
private theorem closed_22_21 : ClosedState 22 238 (0x100000000000000000000000400000, 0x800000000000000000000000417000207400000000000000000000) :=
(br 98
(k 8 22 0x13a39ccd1ca2c45f8334b3162136468d11aa24c6590a2446483389d1ca192334688e32dc3945b9225a85a9861aa69830c8f1061bc6389d10e3543d8e70c31ce408649361362d4489261aa5882d44188f32c498c31925b95e17e2cc338b116e244618588d52bc6993e1a6394618c90c71aa578578c23445987b13616631cb51ce538588b51a617c3d87517226c538c91aa38ca306a95e29c498c31a218e2f85d10e1d429c6a8fa2742bcb719a758324e50c93ac7397a13e234518af0af1662e4738c716a2c4930e326c7587394e394c1)
closed_22_20)

set_option maxHeartbeats 8000000 in
private theorem closed_22_22 : ClosedState 22 238 (0x100000000000000000000000400000, 0x800000000000000000000000417000207000000000000000000000) :=
(br 82
(k 7 19 0x1d605f3446788134c3c86b87d196324850eb1a633cd50b31a2668678971021cc508d519a3ace506a8cb394e30cf1ca1dc5b94639c3ac698cf2e43943d8931462c4738b927c334598b91d63546b8e71a64e86186b14e324658cf1d635c7397a0bd25c5383e8971d433c930cf1ae518418d30e70fe394618d729c358b127c35c9d19a13e5c9821d634c538c11863246a88f1ce38cc5)
closed_22_21)

set_option maxHeartbeats 8000000 in
private theorem closed_22_23 : ClosedState 22 238 (0x80000004000000000000000400000, 0x800000000000000000000000534000010000000000000000000000) :=
(br 82
(k 6 13 0x308cf0b63acd310a2e432ce50e517236ca318a1d6324428e50c928c4d8cb18a6384a8e518e30c7589318a608628db1ca2e4df)
(k 8 26 0x22c3c81acc9196334628cf31c18e4b87919a28c5586793623c5904d98a318770c518e12e31cc914e23c6b95211e2ac758cf1ae4a86297e1523ac628c917e2544b8a30f633c4d8a71ae5e84589512626c648d717e3343b87919e6a8448cf18a0b632c4a9021ec4d8511262f4619660cd324758b517a5b83ac3e89717e548d71462d4638b31a64e8758d30d63345389b37c1be628d51063343f8cf02e97a698b516e1a6649421be1666986f8cd1966188f1421be4d8eb1562dc990c515217e758df13a28c598cb16e354db02a4811323d85708b10a2d45b8bd2cc6681ec5e95218a36c990f23343511e28c67897156284638eb39434c3b89517a1a62f4a90eb37c4e8db0bd0ea21c4e86b11e354a3099394b903195231c4187d1ca2ac4785497e314508d70c719229c6b97a37cc1))

set_option maxHeartbeats 8000000 in
private theorem closed_22_24 : ClosedState 22 238 (0x80000000000000000000000400000, 0x800000000000000000000000534001016f00800000000000000000) :=
(br 114
(k 7 22 0x32c3342787b0ee27c408bd18a4c832c991a226cb50cb1863145f8bd27432c7917637c2fc648bd10e2044d9720690aa2fcb318a1a24e8bd1921cc5c9521362bc3a8730ee20c4f89311a1722bc8111631cdb0659522f45a8bf17625c678c91a231c7d0cb0cb1521f43b88317e4e87319e25c638c91fc32c5b8d10e61964087713a2fc32ca91762e46d92a17209b2e46887b19e4c85991a1c43c88117e2a4668c9196428eb)
(k 8 21 0x2f44a8cd18a2bc498bf16e214618d305e9aa33c638c31362fc578cd1e437c628cd16e2bc81032cb318a1bc4683992a6a89f0c5186354cd17e1be354bd1ae5486b833cb318a2f4d513632c890df09317a31c668d72a45b84489334c5796a1d634c458b51ae26c354658b52546686591a33c5e89f0d318e2ccb73441964388d0af16634c750cd33c334930599963542bc598bb1d46792a1d63449f06689b32c6f89f2045f8598d32f42543a8bb30c2cc758d315e5b97217e1525e8cd19e26c6185d10224c30c8905e8bf1d66f8d51265c82ecdf2d41766f8cd19e1ecc502f9762d43a8a918a1766689b32c32cd10d31d62ec6596e4c8354d31d60d511a17c4f9721e44a8d115e26c9907596e3545d90a2a4658df18e1be31c4e8d711a26c5e8d51a22e4c536c0753ac699aa32c32ca904989b32cb505a9964b8bd18e0b331c698578ea204344971962f45a96e1d626ccd0cb30c15e27cb706d32c5e8cd22cc9))

set_option maxHeartbeats 8000000 in
private theorem closed_22_25 : ClosedState 22 238 (0x80000000000000000000000400000, 0x800000000000000000000000534001016f00000000000000000000) :=
(br 71
(k 7 19 0xd32cc6588b12e33c6385f9a226c1b6548d10d622c4b98a1963543589b18e6486a8d10d126c2cc6898a31caf0a91322bc649120d5196698e51be5c8248951a234c6488b2d40fe5c8c71921925a8992dc32c4d8c716e618728c71922244d8c30b91866299a1a636cd7)
closed_22_24)

set_option maxHeartbeats 8000000 in
private theorem closed_22_26 : ClosedState 22 238 (0x80000000000000000000000400000, 0x800000000000000000000000534001016d00000000000000000000) :=
(br 81
(k 7 19 0x8926c4987d1a620c4788d0d11122044587b1ca5486589b2d43946497e2dc16a2fcd11a64e8758cd16e3946f8c713a2a46997a06f19a274478bf3446f89f0cd32c548eb0c91a23ac6997a5c84f8c71ca2f4bb0cb18e2dc5d8394758d30ca1c4318a91a2158c71065e9b61b66b8d5)
closed_22_25)

set_option maxHeartbeats 8000000 in
private theorem closed_22_27 : ClosedState 22 238 (0x80000000000000000000000400000, 0x800000000000000000000000534001016500000000000000000000) :=
(br 83
(k 7 18 0x354d3324354db18635c324cd0cb31418a758cd18634c6b93a0eb3549f0d519630c9b0669aa5c86a97a19e36c0f27597a0f24e8d51ae32ca30698891661fc9517219a4e88117a3242f4a31ae5b8bf05990627c4588112626c3a8cd19634c6d9be0f228c3988f12e3245e854966196368c31b63ace5)
closed_22_26)

set_option maxHeartbeats 8000000 in
private theorem closed_22_28 : ClosedState 22 238 (0x80000000000000000000000400000, 0x800000000000000000000000534001016400000000000000000000) :=
(br 80
(k 7 15 0x689463545b8b918635ceb06896e17a3444488f28c548cf34c28c4f8d50ea36cdf05d8b928c6f8a711e2546b8d533428c6f8950bf1ae5b8db2d411437cb519a25c4c8d131425c668d119e172344a30ea234548bf14e3ace50679a6394158c31162246289b1b6354c9)
closed_22_27)

set_option maxHeartbeats 8000000 in
private theorem closed_22_29 : ClosedState 22 238 (0x80000000000000000000000400000, 0x800000000000000000000000534001016000000000000000000000) :=
(br 82
(k 7 18 0x2e4548d31a20db2e4549020b528c7286b1062eccb0cb30c37c5d8eb16a32cb715e0e532c5b83f2541a65c8af1863946594e1d66b8518b71ca27c5d87f18e2546f86f94e2a4618d72f426c186728d332c3889918e27c6d99219637c4c98a08913a2488b0d12bc5b86498a6a86f8b911e26c618851ae344628cf1aa3247286b8db2d4a1)
closed_22_28)

set_option maxHeartbeats 8000000 in
private theorem closed_22_30 : ClosedState 22 238 (0x80000000000000000000000400000, 0x800000000000000000000000534000016000000000000000000000) :=
(br 96
(k 8 28 0x3594e4f8b70c62846887b0cd2f44c8c903a94e1c4418610fa2642f4a106b224d309f17a1b43445e9d625c668c922c1143c87513a3546b9460d714e688a92bc29c288a9102264649861ae34c3a8c30e21f435c9504e97a448991461aa4f9761aa34c5d8950d70f2254358bb1aa4f827cd31ae354758c328430cc92943ac5d8953942ec3588314a2044c8e51865c8448b91a630c458d114e294649960ea1f4254539aa1644c8c319a06b0fa5399214e20c4f86b13a354a507d13a1fc6499614a32c2c8d51a6264b90b714e729261a235464864926394324cb2fc2a4448a306d0b62bc519a2394089324698d129c529261a64c85488909a344cb0950ea34c7d0a92fc6191e1022fc668e513e23c6885f926628394d119232c698bf18a5a8528b516e30c408831921f4324bf17a638df)
closed_22_29)

set_option maxHeartbeats 8000000 in
private theorem closed_22_31 : ClosedState 22 238 (0x40000000000000000000000400000, 0x800000000000000000000000797004117340000000000000000000) :=
(br 74
(k 6 12 0xd50cb1763546b982196334810334c332c6b88713e354a50608cb2cc5288b3243344f8791922ecd10c90d51825289938c2cc6784f0ee38c6b8d10cb324b5)
(k 8 18 0xcb0c133c538d71c61c632c3f88d1ae37c678af30c30c4d8d51922cc538bf1c65a8718128af1261a4288810c6618bf1925e8668a710e27c378599922346b86b8a73043344c96e182678678d7204710c10a71946385e8b50c11c45796e196678931921862bc668cf1ae4089a0718b530c5789b19e354990b31322dc678d719a38c8d0c91e42cc2dc4686119a29cc319e4885b8cd19e4382d4c315e21c668c919e35c81164122264e30b532c5d8cf0bf1be26c678cb3041822f45d96e33c438d713e408608df196354c91f4304658910cb2bc5a88d19a196598719920c332c32cc111a324cf1aa21c30c608bb27ca506087910623c6f92233c16630c4f87d324990c12045b832cc913216ca50d51962ec4c88f1be2dc8d0b319e1aa32c6094a1e45d89b2d41cc408a51ae2bc328c7334d1))

set_option maxHeartbeats 8000000 in
private theorem closed_22_32 : ClosedState 22 238 (0x40000000000000000000000400000, 0x800000000000000000000000797004117300000000000000000000) :=
(br 78
(k 6 10 0x9916e618d532c0df30cbd10a718718d510e24c4f8d725432c6a8811be1ac5d84711a64831ccb1261dc4789f1be2ccd1)
closed_22_31)

set_option maxHeartbeats 8000000 in
private theorem closed_22_33 : ClosedState 22 238 (0x40000000000000000000000400000, 0x800000000000000000000000795004117300000000000000000000) :=
(br 109
(k 5 11 0x4f9ae32c4e8af1322541e46b94e132274528df2cc304668b71762648305799638c81)
closed_22_32)

set_option maxHeartbeats 8000000 in
private theorem closed_22_34 : ClosedState 22 238 (0x40000000000000000000000400000, 0x800000000000000000000000795004017300000000000000000000) :=
(br 92
(k 6 17 0x608d516e1ae1f44088f10e2cc648bf2bc1061e4d51dc2dc6a8688c3304930d518636cb50c91aa36c719320932dc9d0d717e30c6497a06b9061e44e8c92145e94a15e214388811222f45b8bf0911a24e8a50f22ccdf)
closed_22_33)

set_option maxHeartbeats 8000000 in
private theorem closed_22_35 : ClosedState 22 238 (0x40000000000000000000000400000, 0x800000000000000000000000791004017300000000000000000000) :=
(br 110
(k 5 10 0x7195e1a226c6789124c6b8db0933044a836c499821825a881122294bd)
closed_22_34)

set_option maxHeartbeats 8000000 in
private theorem closed_22_36 : ClosedState 22 238 (0x40000000000000000000000400000, 0x800000000000000000000000791004017200000000000000000000) :=
(br 80
(k 7 19 0x990991c65a8db0e31b66086d8df27c1b635c93132294398df1c61c64f97a07b32c6d96e13227c718af1362dc689761a22dc719ba04897a658d71b61cc418bb16e3746893a0d727c368631ba2044386a94a37c26cbd13a1aa5b8932e40946886f082254418e317637438c9f0af2e4c904d97a3746a8db15e1a4648b91326684f8730f23345d8c911a2dcbf0689362dc5a8cd0a63743b8d505a9963746d8b719a4186d926182648658c92fccf)
closed_22_35)

set_option maxHeartbeats 8000000 in
private theorem closed_22_37 : ClosedState 22 238 (0x40000000000000000000000400000, 0x800000000000000000000000791004017000000000000000000000) :=
(br 81
(k 7 16 0x294374bd17e1a418e2fcdd136294408bb1b635cb90374db1c65e8cb15e2fc6b8cf2842e45f8d713617e35cc713e6085c87510237460833c8d172264a10bd15e2344a8cb142458e332417e608d7192538538c111e2344d8a519619e6387713a688d5)
closed_22_36)

set_option maxHeartbeats 8000000 in
private theorem closed_22_38 : ClosedState 22 238 (0x40000000000000000000000400000, 0x800000000000000000000000791000017000000000000000000000) :=
(br 98
(k 7 19 0x6784b8cb0ca1964e8d119e648408d119e2544e8c7164324688c313a2fc638d21c419e2ec5b9961dc2dca718e4c8dd0c336c3746d85b8bb1b637464906274a10cb1b620c319821ba2fc5a8a118e71838ca115e1dc478b519237c619721721ec6385f1a22dc5f86492e17e6089f19e16e5786d94e51837c5b8d21544089115e1ec638c30c92fc21c5f8a11362bc4892e374bd)
closed_22_37)

set_option maxHeartbeats 8000000 in
private theorem closed_22_39 : ClosedState 22 238 (0x40000000000000000000000400000, 0x800000000000000000000000791000016000000000000000000000) :=
(br 84
(k 8 27 0x8f0d21cc4386f8cb12a11c6691a19e3447913629c3d8618de0de234db0cb1a22944d8db19a60832c649862bce3106182324458a713638cdd0c119e4f85289f1c61dc3d8911365e85e87d10e26c659461ba2043b8af19a21c6887b0df27c182658dd33ca11ae18237c6886f98635cb90e319636c6886087b1721965e8e30e327ca10cb3346198a19e15e6585c97a35cd50cb1922f46a8a11b619230cc50db2546e8b90dd1a2598d72741966787b1aa26c618b90ee38c5e8d714e3746285e8e32846d96a19637c648b918223c6b8dd0b91965185c93a20c33cb30c127cbf)
closed_22_38)

set_option maxHeartbeats 8000000 in
private theorem closed_22_40 : ClosedState 22 238 (0x20000000000000000000000400000, 0x8000000000000000000000005c6030016400000000000000000000) :=
(br 108
(k 7 24 0x6b93a23c6f8b31a234c3ac6b97a26c0e23ac6896e4c85f8d70bf2746989713614835cb70f62684287f0de23c488b318e34c4d88112c6a88d0eb1a617a488d7136354891c21aa5086a8d725412e2ec698eb2dc2fc708eb28c468df12a3542fca127c344698d51422344f89521c3546f8d113a3ac518c122c37c6b8b311a2545a8c71c2538508d71d62d4a9)
(k 8 22 0x19e3c8a3176224b51be1866a88713e35c1ae5b8cf0eb27c3844195228cbd06b91a2444586b10e1ae2fc5997a15e2f46a8bb17e4f97216e33c5f87516616c152679d62ec0cf2bcc13546988713e35c17c548c317e2d4709720b73045c8d72f49506b92221c6a8cf1be18633c6a8c129c1aa2f4af14e1d4950951662345e8e119e4f85a88316e34c4f8c71aa384a33440cf2d46a8c312a1f433cdf13e4287587d1222dc5c8a30cf18e5f97a0b72444f8c71461bc709a24c83446f8b51c25786a8c11a22d4618e12f43545a8a718e21cb926c1d65785d90a31c708c105f9861bc5a86092a2dcbd0d51c2518638b51c21be5e9a218231c4a8d72a46993a0c31c23ac5c8830ea4282dcc71d65e83ac6990a2f4a305c8c32145e8d71d6548bf1826286789d0cf17e6086793221c46860899186538b90451c2274478871866289f1ae146304bd09714e33cd50d514629c6b8d31a21462ecbd37ca1))

set_option maxHeartbeats 8000000 in
private theorem closed_22_41 : ClosedState 22 238 (0x20000000000000000000000400000, 0x8000000000000000000000005c6030016000000000000000000000) :=
(br 82
(k 7 19 0x16e29c2bcd30de1fc4e8b91d62f45a89b20c59818c758d91a22344c8b313a5b8bd18e2d43585e8c730c910688bd18a5b8d50b73649f0708fa274698bd0d12d43f8638d31b21d4af1aa18a364548650f23545e93e51815e758911a23843d88313a5b8a11866b85a8d51a62e4df)
closed_22_40)

set_option maxHeartbeats 8000000 in
private theorem closed_22_42 : ClosedState 22 238 (0x20000000000000000000000400000, 0x8000000000000000000000005c6020016000000000000000000000) :=
(br 100
(k 6 17 0x2dc628618bb18e4e8d10d71f44381d66b8c52dc5493e29427cd50b71aa2ec6391a2e429c3688d10e6c8304c31723444386f13e5086385189d2dc4d8a11825e85b8a712e31c2d8a111e2ec6097e0c112e508731ae254cf)
closed_22_41)

set_option maxHeartbeats 8000000 in
private theorem closed_22_43 : ClosedState 22 238 (0x20000000000000000000000400000, 0x8000000000000000000000005c6000016000000000000000000000) :=
(br 101
(k 6 17 0x628b93544088f13233c618bf1d637c37c8d18e0c71bc6f8a314e254578911865286f8d53443145d8951d6344648a717e33c4c96e1422e431c9112a3245b8c31aa2fcbd)
closed_22_42)

set_option maxHeartbeats 8000000 in
private theorem closed_22_44 : ClosedState 22 238 (0x20000000000000000000000400000, 0x8000000000000000000000005c6000014000000000000000000000) :=
(br 85
(k 7 19 0x13a224279922e46290a19235434c450f2508698df0f2234cb0c90df32c2687714230ca5018c1a81b08e2dcd71a230c658b90cb244df1d627c3545b9465e85289711e34c468751be112344328a111e3249113629c3149f3642dc678d51ae70827cbd18a192314618d70b21d49d11a3845c84e88d29cbf)
closed_22_43)

set_option maxHeartbeats 8000000 in
private theorem closed_22_45 : ClosedState 22 238 (0x20000000000000000000000400000, 0x8000000000000000000000005c6000010000000000000000000000) :=
(br 86
(k 8 25 0x3641722fc6498e35c2ec8518217e3ac9115617e518d11c25e85e8551c2344628d911e1022546393a5b817a4598e15620c70922304a50638bf182294d91a22e4708d729c364d50d917a3ac7087b1ae5486389b1aa32431c5f94622c1f46a922294628ab0c729c549961b23446a88b0cb1b22d4c70891163146a8bb2f42dca514e1c2549320c72f421c4a8a718e6c8314d90eb0fa31cbd1ae1fca31aa1b23ac6b9521d6154348a718a364850d92949f0709b23046b8c71022dc5289f10a59827c6b8d117e2d4790d70f63445d93a304a10bf10e35c7099e1220bf2345596e3ac2f48314e2044d85d8bf2e4364990d927c3445c93a2a4678b50bd2841565e8b9294df)
closed_22_44)

set_option maxHeartbeats 8000000 in
private theorem closed_22_46 : ClosedState 22 238 (0x20000000000000000000000400000, 0x8000000000000000000000005c6000000000000000000000000000) :=
(br 88
(k 8 22 0x12e6996e32c478344b51d621c388bb1963246288f28c34c688cb11e4c817e678af3acbd0b727410a284578e117e264679a63ac4793e13e35c0d7274698fa32c328d12dcd90991c21c24e8d11461d64f8c511633cad025cb518a5b8c308317e578cb13a364758bd15a608364b70bf2042a8d708518a3ac5d93e18a4b966027186658670ee2d44089715a27c5b8d91560be4c9be0579a625c5a8630ee30c658d913a5b8750b735c32ca118a1b24f85b95a16e598df2941766f8ad14a2745e8eb1061d62ac8b18a1be4f85b8cb2bcb9)
closed_22_45)

set_option maxHeartbeats 8000000 in
private theorem closed_22_47 : ClosedState 22 238 (0x10000000000000000000000400000, 0x8000000000000000000000005e6110003ae0000000000000000000) :=
(br 76
(k 6 15 0x11623c3d87310630c5785b8cd2c42dc508c33143ac698d512e2bcb50bf1622d46197616a2946a97217633c3b8eb12a2c45a95a19e2fc498b137c196678931a637cd9)
(k 8 21 0x5287915e35c15a2fca11022bc5285b8af20c2845799e24c5c8b52cc358224598df32c5784090a15e468c30a515a5c8b52ec2843e8df0659761ec6a95a2d42845697224c32c578d64586087b15e1a6618a517215a3182bcbf0ce2e4930c32ecbd0569d6214234448bd02b44125cb31862e4bb02448108a1646788515a2ecc12fc3ac5d96a62816e698eb2846b8ad11e1d62ecb30773145a8758931a62b48b1be15e2444197a5886582d45298a2f49310618c468b10d51be5088f0c52b425c3a8af1623d857986668678a10df24c284618619662d4970b511a19c6f8cd1962945d8ad23cd905699e12614a678ad3ac698678eb0e6244b108d1ae142294488b13acc501d4d52cc698ad1626c85b8d70b61e432c8511e2cc5f9721a63ac498851722b4588d92f42b45e8bf18a61824cc508a3543a8418c333c3f8ad1b223ccd0d918a2f43c8451862cc5c8ad2d495))

set_option maxHeartbeats 8000000 in
private theorem closed_22_48 : ClosedState 22 238 (0x10000000000000000000000400000, 0x8000000000000000000000005e6110003ac0000000000000000000) :=
(br 77
(k 6 14 0x24c4b8a11861dc3ac8b0eb2b42cc950bf2f4304568770f22c43f88f33419e2cc668bd304af04a9826b86a8eb3642fc668b11b2284df)
closed_22_47)

set_option maxHeartbeats 8000000 in
private theorem closed_22_49 : ClosedState 22 238 (0x10000000000000000000000400000, 0x8000000000000000000000005e6110003a80000000000000000000) :=
(br 78
(k 6 16 0xd70cb1661625a8b917a6c83b8a50fe23c6c8b133435cad0c515a35c2b87711e2cc3c87d1122e4319763ac6985c8cb12635cdf)
closed_22_48)

set_option maxHeartbeats 8000000 in
private theorem closed_22_50 : ClosedState 22 238 (0x10000000000000000000000400000, 0x8000000000000000000000005e6100003a80000000000000000000) :=
(br 100
(k 6 13 0x2dc2fcbd17219e4d8bb06f8d31766791e15a2e4348a111a34c4d88f19a458678a11ae4185e8c519e34c6c8bb11626c508a50ea5986b8c311e2ccb5)
closed_22_49)

set_option maxHeartbeats 8000000 in
private theorem closed_22_51 : ClosedState 22 238 (0x10000000000000000000000400000, 0x8000000000000000000000005e6100003280000000000000000000) :=
(br 83
(k 7 21 0x37c5781a44887512617c6792a2bccd0f60eb19e6686694a2643e87514237c3546b2dc1f4378d90cb1aa4e8af1421d63a87b0ca628629060c51946c8891866b86686c9a622c4e8511023146b8df096568698b31be354b50ad1863145a8690ad274c90d916e30c7597216e364348c51723243d8890d530c5697a0d32541b8bd0f20f22d4630b518a4082f1921a6508698eb1fc6f8b92fc1e4458c313a35c578df0c33649b)
closed_22_50)

set_option maxHeartbeats 8000000 in
private theorem closed_22_52 : ClosedState 22 238 (0x10000000000000000000000400000, 0x8000000000000000000000005e6100003200000000000000000000) :=
(br 79
(k 7 18 0x5997e2245286b24c19e508c11ae698770cf14a3043d8c513229c569b212614a33cd30cf1aa6c9621a62dc359161a64e86a8b316e29c4e9d60bf3546087595a1826186a93a1aa538b70d90f2528c52f416e498bd1a616e759921261ac6b86496e2c46c8d537c2343886b1862744d8bd0c12cc628d92bc3046f8b113a3245e88f16e2fcbb)
closed_22_51)

set_option maxHeartbeats 8000000 in
private theorem closed_22_53 : ClosedState 22 238 (0x10000000000000000000000400000, 0x8000000000000000000000005e6100003000000000000000000000) :=
(br 81
(k 6 16 0x2dc334468ad12e14e6589b1ae2fcc50810ae2e4bb1be15a2e4378731022d4478c11d62ec4b9b20d935c4188f17e2bc758df15a4f8d30df19a34c5d86293e588d5)
closed_22_52)

set_option maxHeartbeats 8000000 in
private theorem closed_22_54 : ClosedState 22 238 (0x10000000000000000000000400000, 0x8000000000000000000000005e6100002000000000000000000000) :=
(br 84
(k 7 18 0x3245296626c458c1033ccb1a6568931664b83244d95a2cc354731d653829cc91661e43d8d519a6f8498cd13634cbd1ae1362cc64834ccf1023aca70c1196448bd1be35cbf04f0ee2646c8a3192274528d51be35c9f06599a27c528b31222fc6b95e09b17e2b4cf1961be2fc9f1ae5d8678af1be2fc6b9621be2fc568d917635c4a96a0ce20c5e8a71aa2b45a8a31261664a8d70c12fcb9)
closed_22_53)

set_option maxHeartbeats 8000000 in
private theorem closed_22_55 : ClosedState 22 238 (0x10000000000000000000000400000, 0x8000000000000000000000005e6100000000000000000000000000) :=
(br 85
(k 7 20 0x5694e16e29c3b88b12e67865819cad17a668c1364364930568b912e224eb0da19a2e45e9b24a82544099e2f4458eb3246b835ca71b25a809929ccd32c5a8c119237c6b93a28c19e658b916a2f4418eb19235ca906b8cf1022a4518330ee428d911a2f46486c99a5d8568770cf1b24a8811762d4648d730c2a45d8d712a29cbf0d50d61e4518bf1523043289717635c6f93e10630c6f86a97217c4989516a35cb1)
closed_22_54)

set_option maxHeartbeats 8000000 in
private theorem closed_22_56 : ClosedState 22 238 (0x10000000000000000000000400000, 0x8000000000000000000000005e6000000000000000000000000000) :=
(br 104
(k 7 18 0x1762942946b9522546a85c8c31762b45e90a0ad37c698931421dc598b117a27c8b06a9be34c9d05e90a274528b117e5786f8d31ae2bc5d8c32441766f8d31662945796a3142ac2b8b518a2944e99a0bf2bc588c51762b46f8d50a527ca3)
closed_22_55)

set_option maxHeartbeats 8000000 in
private theorem closed_22_57 : ClosedState 22 238 (0x8000000000000000000000400000, 0x8000000000000000000000005f3000004de0000000000000000000) :=
(br 76
(k 6 16 0x354678bb1ba0bf30c6888f10628c28ceb176374b90792a424cab0b911e344558d51ba5882e4670f2374b503b88734421c6a97230c2a4dd16a578618b51262a4758dd0dd2c4b3)
(k 8 22 0x688d30d52e4468b31860b50de648344af2dc5f8770cf1721dc5b8c52f46b84598e0c52241e4b90f619a314b51d6192638bd2c45d8d528c3145e86b0e22dc638699462cc17a5f8b32c46a8314b13346b8d125c33c6a8d717631c4582ecb923c4b86688f0fa3545a87312e2fcb12ac35432c5f91a1aa4b88f1ae0c615c5d88f1aa21cb105e8f2354479561aa2c4478ab1ae6885f8c31aa35c758d13241aa3246b8f25185988f11266952032c8716a558971462ec6b8c91863147597a0b1314314eb20418a588d71563346a91617a214d10c50cb19a4b8b51d635cb30752a46792207311e2045a8d728c6185f95e31c1dc4b8cf2cc3245e85e8ae1f4658cf0d22d43d86b8b32bc619d619232c5f8d711e688648cd12235c689520bd344478710fa1946684897e33cab05f8b516620c491166a9260b11a2314678b332c314598a919e578548af16e2cc930cb126224678d11722a46a8d7234dd))

set_option maxHeartbeats 8000000 in
private theorem closed_22_58 : ClosedState 22 238 (0x8000000000000000000000400000, 0x8000000000000000000000005f3000004dc0000000000000000000) :=
(br 77
(k 6 18 0x5786316a6288d17e31c498dd0dd196678d50b51aa374488bf2a4668d70bb1ae3745f9860d110e6583d8811962ecaf1aa2fc619620b524c3587f1122146a8c319e2c4ab06a952174758d71ba2c4b3)
closed_22_57)

set_option maxHeartbeats 8000000 in
private theorem closed_22_59 : ClosedState 22 238 (0x8000000000000000000000400000, 0x8000000000000000000000005f3000004d80000000000000000000) :=
(br 78
(k 7 20 0xd72cc3245a8af0ee628891ba0c92443487d15e20c3b89717e1d4cb1461963246e8b51aa1ecb10af12221c478bf04e3542988b19626c588dd3442fc2c4429862246e8d50ea3446b9520c52fc6e8c30bf1925a8d731c30c488991d622c0ea6896a18e28cdd0992a46b9561621e44489117e2d4638bd08928c5596e0d62c4428870a62d417a3585717e2a4c30bf16630c7596e5c8d3)
closed_22_58)

set_option maxHeartbeats 8000000 in
private theorem closed_22_60 : ClosedState 22 238 (0x8000000000000000000000400000, 0x8000000000000000000000005f3000004d00000000000000000000) :=
(br 79
(k 6 14 0xc51863ac314d119a31c374bb06a95e5c8344af11e3343b8eb172588518b134c2e4628cd10634c2bcdd1263acb30b31866b8ab0c917234c35cd118e14634c599622ecb7)
closed_22_59)

set_option maxHeartbeats 8000000 in
private theorem closed_22_61 : ClosedState 22 238 (0x8000000000000000000000400000, 0x8000000000000000000000005f3000000d00000000000000000000) :=
(br 86
(k 7 20 0x688c717630c2f45d89f1867586b94619e3c86895618e33c559121a233c910851222ac5d8c72d43446685b0d6224558eb1a64c8498eb17625c378d70932ac9b0eb18a31c6497e0cf18a6989316a334b30bd06790a2f4791ae5483244b89f08a2ec6890a2f4b10bf05e9863445d8d32342f4990bb20c2f4ab14627c548cd2e41262644f889146628bf18e1dc558d31621566883b9722cc9d0548d124cdd)
closed_22_60)

set_option maxHeartbeats 8000000 in
private theorem closed_22_62 : ClosedState 22 238 (0x8000000000000000000000400000, 0x8000000000000000000000005f3000000c00000000000000000000) :=
(br 80
(k 8 21 0xad1ae2ec12e30c578dd31435c688dd2a45d9923ac102438850ea2ec618570ee314374ad2c42a4cd16616635c6e8d12d40aa30c6289d35c688d30d7186568759461865d8628a311225c698d1244344cd0ad1a2194c90d72a432c6b86f1765a97a05d2cc6e8c918a344d508b0e62bc6988f1d62cc5d8478d51d62ccb127c19635cd11522ec618eb0359a230c6587f2f46a8659ba55830c6e8d72bc3c8d30dd18a35c9f1d60ee4e8b30bb1a62ccbd1565b85e8a30ae3346e8c916a3542ecab0b30ae1fcb70c527cb9)
closed_22_61)

set_option maxHeartbeats 8000000 in
private theorem closed_22_63 : ClosedState 22 238 (0x8000000000000000000000400000, 0x8000000000000000000000005f3000000800000000000000000000) :=
(br 82
(k 8 20 0x3acb319219a658d708b1ba35c4087719a3545998a1926386e9761661d46a82298a31c5d8632c42ec6e8b31ae4f8374759661cc4c8c9126132629420cb1aa628b30f22ec589a60b3314668b518e33c698832dc192314a10b319e498cd0b65686a9561aa3242988f1023745189f0a31a632c628811d65886796e2ac4e8ad2e4324698cd18e33c5d86b8cf2b41962cc570eb2b46b8ca1dc5b8458cb2e432c648771723ac5b8bb28434c3144987f2844b8eb17228c7b1561722ac678d72a4192628d72bcbd)
closed_22_62)

set_option maxHeartbeats 8000000 in
private theorem closed_22_64 : ClosedState 22 238 (0x200000000000000000000000400000, 0x8000000000000000000000005fa083903880000000000000000000) :=
(br 91
(k 7 19 0xcb1b21fc3786c95e1ae5188506498a46832c9d15e408628d925c3646a96a07b11a2d46a9ae1ac6594205d81a6a85d11a35c2ec791922044a95a2643646688d0d935c298244d51ae56873132528dd0d50de2642b8c911a294354c51ba598d30d51922cc4a84a9961924c8811222ecc7)
(k 8 18 0xc51b210e2f44989d32c17a628628f618a4686f2ec35c468990de1dc528d9176508d105e8cd3546586a8cb12635c9513a2341166a8cb0d52d4468fa2844c8d12cc0bd2d44c89b1b2659ba1ba21c3d8629261bc3b8498791623543488113232cbd1a26981ac4a8871161d44d8b11ae24cd50b11ae3242f48d132354a31961aa32c3e86f1a6264a108b13232c599ba364af0699aa2c44485e9423344c82c4951363646692605192a25c3b97a2943a8911b2354669ba14a3344d8bd1a63d86c8b119a26c3b8bb10222cad1923f8324598d73545e85e8b52143545e93219221c318890dd1a24c95a0ad18a4386292658822cd515a2143a8bd1ae5286e8c52ecc7))

set_option maxHeartbeats 8000000 in
private theorem closed_22_65 : ClosedState 22 238 (0x200000000000000000000000400000, 0x8000000000000000000000005fa083803880000000000000000000) :=
(br 92
(k 6 13 0x9535c6e8bd0b131c32c850c716232c378cd2643b86b8d117a374a518a15e5081dc4686335c658ad19231c698991ba5b8b5)
closed_22_64)

set_option maxHeartbeats 8000000 in
private theorem closed_22_66 : ClosedState 22 238 (0x200000000000000000000000400000, 0x8000000000000000000000005f8083803880000000000000000000) :=
(br 109
(k 5 13 0x10626c328a11625e8d719a5184d863176568b30274469726b8bb18e34c2f8991665b8d9)
closed_22_65)

set_option maxHeartbeats 8000000 in
private theorem closed_22_67 : ClosedState 22 238 (0x200000000000000000000000400000, 0x8000000000000000000000005f8003803880000000000000000000) :=
(br 103
(k 6 16 0x7116e35c668668b728432c5b85711235cb90589962f46d8851f46985b91a1ae20c5c8451420642d84a90e2f46d96a1462c4a50cb26c6385887512e1043189b16e62820c5d8b528cd1)
closed_22_66)

set_option maxHeartbeats 8000000 in
private theorem closed_22_68 : ClosedState 22 238 (0x200000000000000000000000400000, 0x8000000000000000000000005f8003803800000000000000000000) :=
(br 79
(k 6 17 0x8d0ee20c4d87b1462246d82244a9aa2dc6d96617a2dc598b1374668669a219a1ae36cb718e1a25e95a1b62ec668d11ae5085b86b9922f4668dd16226c508bb2e41ae5b8b90fa2f45d8dd1b66c8cf)
closed_22_67)

set_option maxHeartbeats 8000000 in
private theorem closed_22_69 : ClosedState 22 238 (0x200000000000000000000000400000, 0x8000000000000000000000005f8001803800000000000000000000) :=
(br 97
(k 6 16 0x3743646d9661d4638d30cd0de24c3349f1ba6a8344d51ba1fc4f8c72b41a26a8b715a428578810fe25c5d8b719a4c85b8be2c42b4628b11b65a8cf0bb1625c8668b516221c6a89715a33ccb)
closed_22_68)

set_option maxHeartbeats 8000000 in
private theorem closed_22_70 : ClosedState 22 238 (0x200000000000000000000000400000, 0x8000000000000000000000005f8000803800000000000000000000) :=
(br 96
(k 7 19 0x36c599ae1aa6e86d8d51a23745e8951321f4af0d319e2845e8cd1a24f85089d126324658d11d43445e8cd13226c678571964285e8d51ba5a8508af1262d4678dd2dc19e6b89b1965c86d8b1196618344af16e2c4618c91aa5282e4d71a23746a8d312620c2dcb331417a4f8c50fe374ad)
closed_22_69)

set_option maxHeartbeats 8000000 in
private theorem closed_22_71 : ClosedState 22 238 (0x200000000000000000000000400000, 0x8000000000000000000000005f8000003800000000000000000000) :=
(br 95
(k 7 18 0xd71b232c608cd0a10e23244d87515e2cc588851a64c84d8d11321dc6b89f1a64e84d8d31a227cdd0d313e3246d95a0a319c608b31b217a4e8ad1b65a82d4670f2274598ad1b60f628cc106b9b23246693e34c6e96e10e1dc598d313233c6d8ad0cd27c689861921bc688dd13e36cc7)
closed_22_70)

set_option maxHeartbeats 8000000 in
private theorem closed_22_72 : ClosedState 22 238 (0x200000000000000000000000400000, 0x8000000000000000000000005f8000003000000000000000000000) :=
(br 83
(k 8 18 0x338cd1063142d45e8c118a334d50334b335460879294638459a635c1ae608791321f4304cb18e34ccf0a51ae5c8498cf0e6314518dd0cb1aa2946e966196374810f21ba4c8678d72e4b70c50d1244698cf0d121c6a88118e6183445a99e224398d31823745b8c318e5f832c468d719e6686b8cf2444a86797e28c6e8bd0cb1ba4c89b14a6c82e4a309d17e5b89316616e6b8d318e6d835c49982364438609661f433ccd0d719e5c8bd1ba31c2f4228930d620c488c73549f)
closed_22_71)

set_option maxHeartbeats 8000000 in
private theorem closed_22_73 : ClosedState 22 238 (0x200000000000000000000000400000, 0x8000000000000000000000005f8000002000000000000000000000) :=
(br 84
(k 7 20 0x2cc589aa304678cb1a217a5f85e8b3186294638f217a2fcc90d118a32437877126294698bd2746b85f8b517a324628d114e2446b9b217e3646587b12618e6289d18235cad0c719e35cbb06097e29c6b9b618a3545a86a9a236c608771ae5085e85e9823545d8b10d53646b93e0d317e31c5f16a35434c8b18a1dc508a51b26e8678951b629c6b8608d727cb9)
closed_22_72)

set_option maxHeartbeats 8000000 in
private theorem closed_22_74 : ClosedState 22 238 (0x200000000000000000000000400000, 0x8000000000000000000000005f8000000000000000000000000000) :=
(br 85
(k 7 21 0x6b98a3444f8b917a10e2545e8cd19235c3249f18e6a835c5e98a3446a94633c1aa6285c99e2743145c94e5b8314bd2ec1a25e89b1926c85b8a719e3344d9b610a14e6c9321b22f4638db10e35c4289b14e1925b8a92fc0bd334a716e3542f49f1922b45f8db30417e688db1ae3346086a8bd314354b717233c354991a6364a10ad0ba25c274770fe27c5088717216a20c5f9462dcdd0334a7214508bf1ba364c3)
closed_22_73)

set_option maxHeartbeats 8000000 in
private theorem closed_22_75 : ClosedState 22 238 (0x400000, 0x8000000000000000000000005f8000000000000000000000000000) :=
(br 117
closed_22_74
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed_22 : ClosedState 22 238 (0x400000, 0x800000000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
closed_22_2
(br 112
(k 8 27 0xbd304668478ab0e626c538f21d22fc618cb1561ec294b10bb2645390a36c3a4a10528ce4983049918a2f42eca509914a3c8830cd2843049b05b9824f8a717257814a2b982334648b114e2e47f0314af15a26c558cb304669160991621fc528ad0de26c659821826684f83714e408cf1a2488304e918a33c448a10e61d22f45295e19e3c86290224c3a45d93e0ad304669160bd16e314c12cc5f8a7156344970bb12e1542ec8b0fe1dc528931562cc6d83a4cd2bc5393a1d24a8d7050873106254538ca1dc588ad17e2e4648ab18635c6d96a03785b2b4448cb0f6338a115629c2ec558ee25c4986093e2c45a9b20db334658d9176172304990b52ac36cb10d927c5b8d728c25c678bb12636c688951922d46b8a50e92242ec9d17a27c5c84b9662c433cc12a42dc588c91362acdd)
(br 108
closed_22_4
(br 111
(k 8 24 0x18a1a6314528ad17e25c4d9623541862f89316638c36c4d8c313a2d47195a2ac1a64999a5083545596228c5f8529a6186568618e317e668c71e430c5a8cd18a6b8830c51ae2fc5a8a516228c24ccd2a42a432ce31ae1ae508ad05499a2fc558ad1966d8af22416a314d714a1c6418a919a2b42b4a315e5e85887d1b62b42eca50f63142f4588d722436c628ad20c314b30ad1624b8618db0ce4d8628d728c38ccd1aa2a4910c514638c638b30a12ec2ecbf0e31425586d95e4c85e8518bf0d63c8af1162cc244669420d52445e956294569721a625c448bf0af12e2b49b1722ecc90b9126172558db12226c2e45987b1b638ca116a5384489914a2a4588a31c6166618bb1562e45793e0c9214498bb18e2bc528cd1662f4324911ae29c628598db18a2eca11565b8e9)
(br 88
(k 8 26 0x658e919a3546b8b90ca6389b0658d511235c6198e334b502d4cb1ae1945c98e3347f0cd26419a2e4c716a354a31b61165689f0c70ad1ae3144a8991c431c7910622c4f8668b50fa27c6189518a4384d0cb10e3144a94a698344c71a62ac318cd15219a3445a94626c4f9760e90e22b4d711e39c6a89b18a3346892e0cb10e2b44b89934c5c9420c51422d44f8bb12e699c608b39c31c7910e35c31c9d0cd24451897142314748e32dc1f43a4870d31fc4289718a35421cb51b630c4f8a91362e45b97e0d5334699921d218c6488f1363344f8e30f62dc6d8d518a608dd)
closed_22_12)))))
(br 116
(br 112
(k 8 21 0x1a62ec598598f61762cc738ee2f46288305d99a34cb70811a6254588fe36c3142cc5893a1ce408991b62f4af0b117a36cdd0b71ba3043f8db0db2bc314b31ce2e4930cd1822cc7189d0ee23c5687f12a3546e8e726c3043b87b13a264498418951962dc498b52f42eca50bb2b46e83d8c31ce408d31a24b82fc5298234c568c51aa3747193e1a6334688bf12e26c718e71721ce5d8d51925183546d9a65385b86894630c5f89f0fe274658a71622546a8db1ba38cab0e716a38c2fcbb0ad11a2d46a8fe2844d8608d31ce578db14e374a9)
(br 110
(k 8 30 0x728d9196254628eb18214e488548fe12233c36c6b95229c210eb1b22a41465f8ab39460829c931542a4608fe26829c5497e35c678cb1e432c6a87f17a314a50d919636c3f91e1ae25435ca91b232c4888f0d72946d8cf204394c90eb0eb394299061622fc6290e0731b22a8e50fe5686c8758871b2369120890fa12a2f44488f10e228791242a4a11b2578548cf3342a42fc790e63944d8668892bc6c86c9564c8668eb0de1f44c87f15635c6c92e19a304518d71b2264548ad12e1965586b8db2945c8e5274394758bf0bf25c5c8cf05f314668d72cc31418a6593a284588c919e1622646495e2f424c578890fa2f47592e19a3ac309461d6558d714e5b829c629262846a8d71b22ac3346a95e15e2dc6c8a11565e8db27c26c2d8eb1562cc3ac598d525c1962aca5162338cf18a0b317a2495e1d64f8b71926186c8971062cc728c50eb1664387511e294538b70af1865e8a30c32b46a8a917236cb5)
(br 109
(k 7 20 0x34c6a9421824983e99e2146c85d94a0b73ac5185b9a61846a8d923433c758a50d51724193216e35c5f8cf29c23c5389d17e35c6c95e17e38c4a8a714a35ca90b91462ac5f86f0aa2142bc99152354538d70b71ae29ca52f42a46388313e29c5595a0af29c7588f1562ec609921825981f4568d70be758d91aa38c9b0d317e18234c5f0d917e3048d08512623c4e90e26c6498a18e2345f8cf1ae2f4cb)
(br 108
(k 8 26 0x1ae30c1a66b8ad18a3948f0618be1247f06d1aa2cc568b926c758cd0b513a2e4498cd15a438588d316a394618658b111e34c728b51fc11e658c31f4438932dc30c4d87d15a1865a85996e344970b71ca16e5a8cd0cb1664389b264334618c511a34c3d8ad0b32e434cb10b926c4c93e1ae1fc6a88f1362e416e3c93e2b4668d31ca5085a87b12a1864388d13226c4f85b9422b46691216e518618b310e27c518b718a2b432cb919a244c707598a31c1a66291a1ec7286392e35c3acb515a15a31cb90b926c2d46b94228ca708f12e284758cd097274518ad1ae548638b10972946686691e26c758728c314a21c4794e14a244638c513a394b70a528c334b908f1624f95609f16626c5a8b9354508ab15231c6697609217c4089d1d62b45c8ab18a29c27c6b94a334518d113212e7285d96e5e830c5e94e2c44d8a315624c7287d18a16230cb3176608e7)
(br 93
(k 8 28 0x9517e174658d12643f8d313e12a6186f16e1f47184a8451a627c639020d52bc658e518631cc906a9321f4728c91861bc334d1214214578c91a630c679220993344089d16e16e648c31c639ca10d11aa51863819c9d0fe4b88f12230c3e8d119a34c6a8a32d4192354378cf26c1ca4d8711221ec9906f2043e8509a65c82086d0ce354758990f619a4f86695e19a394358eb1aa1dc4a8d125c7386a8e71a23e86a8cb12e38c648fe19a39cb51865e8318c3136394718d50eb2f4ad0b71861f4738c916a1fc3246594234c6a85a9661a65c86995a5286a8c71ca3345f8710fe2b4478e316e264698448bf39c34c6494a2e4ab05f8cb34c274c709d1aa758639021aa39cb908f1c6558a317a196529520bf3446485e8e330c2f47f152294578e719a34cc1)
(br 86
(k 8 28 0xc70c317e1f4438d51923f81fce70be1e87389325c398910639ce35c6a8912a433c2d8630fe2445887d18610635ca9192428499361dc18234c5f99e31ccd0e719226c6b82711230cb506098e2fc3f8c31aa33c66866936264b30499a6334d10cf0c739c6b8d51a2718698771a238c618c9166628688c10cf334318771663146b8e32943544d8b11822ac688c91ae34c9d0cd0721fc6189b1562c4628a514e19a3144d8b91a23546b92614a3b8c71c64f814a2ccc319a33c5890a2e4719ca1ae13a2c4628ea17c3f86992e2fc668d109327ceb05999a324688731aa3ac294739a630c344b51c635c7294219233c688d718a39cbd)
(br 85
(k 8 29 0x30c488d719c3146b8e71aa23c3f8a934c31c3387b12218a5f89510621c4b88f0fe354cd09326c648314d30fe528628b70439963546498e35c6993a17e31c588d7192354a31c611e064378831360d46a8c7192192488668d52542146593a19a1cc638162c430c3f89b1c6138658d510c3d89709b152498a305f99a5b8a70c913a23c6a8cd294e50e717e3447197a17a3442e86899a21c3f89d17e35c5b8628d51ae519d61ca2fc648cb0f21ca548d717a3ac538e32e431c758c312218e39cc517a0bf204cd1c60d5214e50bd2e49f0258731d65f8bd0d61fc3ac8d0932446183444e97e30c9b1a61ca2f4a70c7324314a509f2e4c1)
(br 84
(k 8 23 0x14e32cd316a20c5f8ea0258ce638920c711e658cf1aa244cd0c511e31c5887d10a33c33c8d204334699a20cf11e2244b99a4d8638b118a354a31c619a12e6586f0fe33c32cc30ee38ca50950de3446987517e334418c509b24c468a53046b83048d0de314418b10cb2d4304bf1467285f8830de24c658c50cb2d433c6194a29c6b97a08d1d45f8d73ac3042d8d10f619a14c3e89b17a658e51d6294698d72743342d46291e28c34ca51d621c39c678d529c21cbf1ae1d65e82d8671464d85293a3947197211a39c538e510617e4d8e31962bc4e8d50d52d43546797a16a6186a9d635ca1)
closed_22_22))))))))
(br 115
(br 113
(k 8 22 0x649962dc34c578cf224508bd0d326411223c658bd1526395a36c5882dc649a65c82dcc71a64e8e10648bb2143a8a918a274458274b71523d84586f18a1d43f90216e30c648578fa314659620c52ec4a8b12641fc5b8831522bcb90b12b42ec6197a08f30c628d3284c1069992192264c113a1765e86996a17a324b715e36ca30cb11a1fc34c8916a2e44d8c31562dc34c95045982568699421a64f85a95e35c2bce116236ca50c315e1f4308a31062fc098b7116274134308b91121dc5989f116698ab13633c6b8db1c2538dd)
(br 112
(k 8 28 0x558bf1be7285b87312a2c45596a1264b8728df1d4688688cb15a2fca90610ea32c79075162354658c51a24282fc559ca2cc688df2046b82ace51622b4618771be20c6a8cb1ae3f8cf0a914a1dc5887f15635c5b86292e2ccbb08117233c418b118a2944b88f16635c6895e18225415e608d72a42eccb1a2448304bb1be2845487f1261be588b512a16633c5a8b12bc728d122c354618ad1ae3449b0619ca1965687f1162c45a8d70cb2ec5793a1aa1be3549b12a2dc314b30cf204478a90c5284176608a92fc3045d9561626b8d127c2fc5a8bb186344608952f42b4658cf16e6486f8d516e32c62883126224394b319217e324a917215a678af29c37c648b719613c2e44d9761a2458324bf27c568d70cb1a24e8688d7182578a71aa5182bcb115235cdd)
(br 110
(k 8 22 0x5e8a90a712a2a48b0bf2ac3046488b17a26c6d89d3942546d88d1122f4304ad15227cc70c91362cc6d95e0670fe2945689915e2ac4f8e52c4548b91aa31cdf0618a92cc3e87b0e23045589511e192568a713618623c5395e354688d725c2a4468a51322243048b13a1dc658db0db27c3245c97a13237cab1ae354a30c319614e264951a2394cd0ad1920c1192518d11362ace51aa35c598a51be334a10cd18231c5f8b717a1822cc8b0f628c2f4638d11ca5587294a36cb5)
(br 88
(k 8 22 0xce11a458438fe1f43c8cd32c334d50cb1aa33cb303c8d53ac668c316a5d86a93e1d66d832ccd09519e36ceb18a2d4990669aa10e2eccb1b6294638658d5344264b52743143883c99631c558af0cb19a36c6286b26c2cc9d12e16a31c4b8ab19a4086294a6f8668d712a0c3106758c911e2ac6698e19a428758cd13235c9716636c294669be1aa3349d2b418a2646f95a274668c91a23ace50bb0961d62ec831b61b62cc6790219e2f8950bb1865286693a3246886789912e334758d11927286f96a50830cc70b6184528668e619a408d71aa1ae30c9d15a15a344971661a231ce51421666f96e15e1fc6d8851d632c618df1661963346886894a4e82cc9918637c72976192314688b716636c4e88f27cb90669aa0e22ac5d8c737c3acad0df1665c8639b611635ca90df394bd0648eb0ba27c9518a32c3f8658fa1964e8658eb2d432c991561ae5d8e504592a5e8668c51ae3ac6595a37cc1)
(br 86
closed_22_23
(br 85
(k 8 27 0x3343f8df0e2254618d30fa18e608bf19e3ac5e8609aa2940e43a8cf23c458728cd0c61aa304eb19e5385a9ae1aa294468cf0a92fc358d71762f4c50a71ae32c4786b98a1a63acd519e37c890cb1aa3044486a9161aa32c870cd1063043a8892dc2d47d0b523c24c449461a65286698e1d6679a21d630c6b8bb19a33c728689461aa5b85d9be34ca10688c71a62a46288117e23cc119e1526a8759ae3946f93e19a2d41e4d114a284619360cd3446786099630c5b86a9761766285d96a4c85e8e518a2a46585e9022fc3c89916e3acdb)
closed_22_30))))))
(br 114
(br 117
(k 0 0 0x0)
(br 112
(k 8 30 0x1aa2ac4e88b1361be2d4538af14a508d91b61b65e89f0d51721d43c83d8b117a364498db214478ca1be608318df0499722f4a11b63885f8b91562742ac5f96a3047d0c11be22c6d96e1b62f4538d516e5686f8b70b924c2d8a313e284538b515a2c43b8af1b6418608d706085924c7d15a1ae418a915e3646d92217237c5b85397a1dc5f9020d716a20c519423045586b95a364970b726437c6d91a0733546d8d90851b2608a50b715636c5f96216e488990b72b435ca913a16e2fcb52541265b8830ba2e46f87715e2b46c8db2cc1722cc3e8b73045f8850a72042d48d1b60b91f4608db2b45589d0b915a4c8af30c29c5f87516227429c6a89d1343b8831b61aa5085092a186568a533430c5687b1aa2943b8b519a27c599a20991b2408db0bd15e5c89d1a26286f8990aa204538ab186304418b31162946c99209f18a5e8688c513a29430cad214588990d70962b423cc11325c8af0ad2dcbb)
(br 108
(k 8 30 0x4d8ab1c63245396a18232c8d1221f41965a92a36c0b21f44a88f0be6593a1c414e6089d156518d50e30f624453887136182558d71b65082acbf1c636c23c6787d1ae14ccb1aa2d4a90b519636c990c11aa1f46789915230c9f0c113a3544a8e31922646d8cb21436c6088f1ae35430c950d71b65489f0d71b6508dd2941ae618a71564586d8a11aa2d46e8cf2b41c660887132354568db2f435c4d893142294648d517e5886089916211e4a87f13a21c5e8e315a15a5283e89927c539660608fa33c328cb2fc38c5396a2b4588a10cb10e558509462646d96e07b2744889918223c6e8e30fa15645816e338be4b86d8e32542ac6e93e284518ad314182618b119e19e508ad0c323435c6594a2744c8a318a374d10a91a22c45e86196e354528db0d51ba2fc6b9422b4304b506197e36c58956314b9)
(br 88
(k 8 20 0xab0851265c82dc93374374bd0dd2bc16e6d8cd1aa2b45e94235c2dc608d738c38c6d8d72d438c5c89113628c6387197a2bc6098a18224cbf06a9422345f8b312225c558e31ba6f823c5d8dd0be6f8b512a12c558cf18224c6a8b317e31cc90af1be2e4198cf0b623c24c428991462b4830d726c23c8d1ba334374668d72cc31c9d0c91265a9a21222d44d8d115e1566f8bf1aa17e4e8d71b65486b86e95e1dc4d83c9422cc7186f89b1a25c8c71b6304a5)
(br 86
(k 8 23 0xcd0f220c6a9a22642649f0cd12e20c2488f1aa1cca50cd36c5d8ab02640d32c428d720430c30c669261863e86b94e608678c31321dc6a8ab18236cb50cb38c2cc4389119e19e21c6196a334418e31ae54835c9310a3041564294a156718bb2e41ae499ba0cf264528b91a229c6e8d71c66f832cd71b61666e86e93e25c6a8b70db1165c97a19a2944c89f0e62a45b8b51be2ec5e85b9ba35c27ce32842e4548971a21726f86f9ba2843449d14e5183046685315233ccb0991865388f0c319e468a317a38cc5)
(br 85
(k 8 23 0x2dcdb0ca35c4a8931ba33c1aa20c3e8cf0de1a45b8e31be659421c65f873026ccf1be1fc6686f9422746d88f32c6e8d717e5486a8a528c196718db15228cc50659b63745f8c50a528c36c668a51aa548df3041362d4d50dd38c528df09b1521e4bf1ae5c838c678d71ba1587916e2d4bb04d0ea2745f84789713a374678bf31432c7196a09119a194268c61d45a8c529c4599205f94235c678773546f8bb18a079284628db3049f062996334468548e32fc648d7172196528cf1820c918a658c129cc30db0cb17e374c112a314528810c128c398bb19230cc7)
closed_22_39))))))
(br 113
(br 109
(k 6 19 0x17e35c708c90bf1aa1f44589912a344708b736415e468c91a220c508c30af18e528d50a1264659821ae384a30d72a455835c5b90a284578bf1b25d82bcc12c4598dd)
(br 110
(k 7 24 0x2dc1be158791c233c559220559a637cb51962944e8d528c172578a11464f85b8b91a21cc4589719e19c4c89113e1225590e0cb15628c4c89114a27cdf2c416e6f8ab12e4685c9521be2dc6796625456827cd33145e8c90d312a162518a918a3245e83c8551a64386293e29cd907916a29c4a85b92e23c4887b1962ac34ca30cb2bcbf)
closed_22_46))
(br 112
(br 110
(k 6 16 0x678eb1a614e568608d70f228c6996e1b6478698c11ae4b8759560db32c1dcb711e28c758669163045495e16e2c4608970d32b4b319218a3249f0d3344354658b70e6314608911922c46d8af172344bd05b9d636cb5)
(br 109
(k 7 21 0x33cad1862bc5f8bd0bd2e4408668bd20c29c568cd2742fc5e8ad2342b46f9621725185e9a20ad0ce6788113a224648b91522f437c5697e1b234c4e8bd29c6590a0a917e274ad1464a8538b315e274518d91522e45e94a08f1be668568df22c5487f1461be4e8b12ac1726c98a19a2b45e88b15e264518c51725b8d7)
closed_22_56))
(br 111
(br 109
(k 8 25 0x14e2845d8d119a3143646289d10a284668ab1762047594a23426c4e8eb0c61bc3e8a114627c558750c719e2ac9912218a244518c71561926c8eb2945d88d03e89d324a72b43245d8d11aa31c758ad0d127c18a508cb26c354ab2c4122588931761625585f0d9234324ad2fc07b3649d07a194478890fe2b4314b10c9204668ab14a2eca90a91422b4648eb18e618428930cd26c358990cd2044e85f95a0812144994a0a5126204cd284658a91d629cb30588cb2146787713226c508274c910a284a70ca2a4528b31b25781e4cd0ca1bc3e88715e34c468d91a22fc5586c94e3acb7)
(br 108
(k 8 18 0x2b43588b14e15a678d10cb1ae33cc31aa0a913a618cf15a35cb30b31ae28c538ad28418a6e8c31aa13235cb327c14625cdd1663545f8d12c4314598a111a2b45886393e1ba5394a19a2b4688c719e224648599621862fc9d13e1ae324588d128435ca50c919e5396e0c6354528dd10e2a45386193e33c568a319a13a294538cf2cc6286189f16e314589425c83749917e30c658b90c72c45b8a909914e2dc6893a294ab0c513229c568bf0c23246884b946334638a906b0be19c668a72ac5281f8ad2c4bd)
(br 83
(k 7 18 0x8d3445489719a19a6a8758832f46b826c6699e2746a8d710e1f4c90c929433c518d5192294b90d51222946b8751925085c8cf0da2f46385e9ae5586a8649723ac5587d0ea1dcbf0b334c24c5f8d718e1dc3444c8a92f46e86994a56817c518d719e164699a20413445197a3244e8eb0eb2cc3746b8c90fa5096e067992498851aa3ac344b71562e42e45b9422942e4b30d134c9f)
closed_22_63)))
closed_22_75)))))))

end Case22
namespace Case23
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 23 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 23 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 23 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 23 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 23 238 s :=
  branch p h1 h2
abbrev sB (s : Nat × Nat) (p : Nat) : Nat × Nat := (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))
set_option maxHeartbeats 8000000 in
private theorem closed_23_0 : ClosedState 23 238 (0x440000000000000000000000800000, 0x400000000000000000000000000000000000000000000000000000) :=
(br 94
(k 5 11 0x384658c11421864f8609b216632cb709f1862e45a93628c588c7)
(k 8 29 0x578891ae25c678d917e658658d922c588658d71862c4ab0689964d8b30d117e25c6689b162364678b31ec354658cf214194678d10d116221c3e8cf354354528d11623d9062ec708598b90a21b4418d5162344c10d51122bc348b9182364678448cf0ce1ec588d920c668e12842ec4d8559961d4598d714220c469be12e2e432cab19e628284791122cc6c8608d521c708c329c304136508bf1626c8cd1c2196314688d519a3c8590cd2cc638df0629562cc668d529c6196e0c5176658c114e2dc598cd1aa37c990d71a230c658c5061996418991be2846a8508d1132176418891c2364a5172568304851aa3645f86c94e15e3046c96616633c4d8bf1862945a8d12ec3046a96e4f857885196364598708c321c3d85c93e1865f8a71762ac2345593a37c5b8cf1321966086c962354a30b719e3645f84e9be19a2fc708c92cc4d8599821922fc3c93e0d92fc6088d186518b518a35ca9))

set_option maxHeartbeats 8000000 in
private theorem closed_23_1 : ClosedState 23 238 (0x401000000000000000000000800000, 0x4000000000000000000000000d0000040800000000000000000000) :=
(br 82
(k 6 19 0xbd0c237c318911062c4378d11423341846689b1423543b8c72dc498698bd16e4f8a913a1be34c638b9196254ab0b71d232c568c71565d8dd)
(k 8 23 0x106172518771aa09534c6a8dd27c354790c71722cc588cb26c2b431c679724b8748a337c2cc678c11962e44b8678c7254ab0b919e2ac638d31ba2b4bf0c112e3545886a97e37ca10c11aa37cc90bf1ba17e678771a619e2fc9713612e33c4d8dd27c2143f8952ac2b4c922c33c3588b12e1ec4e8951d227c2346799634c2f44a89d1a65586597e354304748bf1aa5090e0d51922b4750a31ba1f4491a6284890810f63245989b1221ba458a11d2548254ab11a3a43e8911422f4d109b18228c558791621362ac8704d8f2304548cf284638e913e5b81626a8ad172374bf18e2ac6f8e916e2a42dc6393613627c5496619e28c748b71ba1546a8c7152438408cf0e219e438b1156648749a6498284970f63045b8c919e1dc638ab1a6374bb04a9662e45f8a913a2842dcb11922341624d8b3152274509262eccd))

set_option maxHeartbeats 8000000 in
private theorem closed_23_2 : ClosedState 23 238 (0x401000000000000000000000800000, 0x4000000000000000000000000d0000000800000000000000000000) :=
(br 90
(k 5 17 0x28c8711a34c4f8951ba2045885c8bf26c648698cf24c4b8cd0cf2ec528a9)
closed_23_1)

set_option maxHeartbeats 8000000 in
private theorem closed_23_3 : ClosedState 23 238 (0x401000000000000000000000800000, 0x4000000000000000000000000d0000000000000000000000000000) :=
(br 83
(k 6 17 0x9513a2b4648d31d22ec4d9161d2248690bf21c2e44b8531a61a44f9661925b84d96211a2245f8b712a1ec588dd2842dccd)
closed_23_2)

set_option maxHeartbeats 8000000 in
private theorem closed_23_4 : ClosedState 23 238 (0x401000000000000000000000800000, 0x400000000000000000000000050000000000000000000000000000) :=
(br 115
(k 0 0 0x0)
closed_23_3)

set_option maxHeartbeats 8000000 in
private theorem closed_23_5 : ClosedState 23 238 (0x400000000000000000000000800000, 0x400000000000000000000000059848200000000000000000000000) :=
(br 105
(k 8 21 0x136608304b518a33ce914a15e508748c91fc39c508c515e15e2490e06d9422a4c11d24b8314e924c28427c4298a2945789519239c5e8e32ac2946e84d8a50e23745a93e12439c3c89118a1365e81ecbd18a294a11d24b8932b4142418a90af156748931ce36cc30e315e36c488e91561ce60860932092374ad28c10a3a4c10a31d23143c92e0e9304a10a1186324ab1b65384d8a304e17c5a84292202c2486090e0db3047492e1a461851912294b106e9262842944f86f1ba4287b12e0853a4678c32ac648ad22c1525089510a22c4d87116a3744c8b11c61c65197e15224460860946182428519122bc15e7386f1b63044393222c2444d8c10ae182438dd1b64f86088512a508608a11ce36c3046d9464b83042b29c18a609561ba1b4bf2cc2c43f8790c5244738b517a14a2d48b0bd13e16c588910fe1b48906292e2443f8e71322fc498b52b42b4a30bd2cccb)
(k 8 24 0x15e718c91a21323546894e374738264539223a4648cf2ac2844b86f0ea1ec4e88d1921a44c8a917a2d4568e920c18a2e4ab1d233c5a8c927c10a2accf1723442bca70ab1dc5a8dd26c106578771d226c4689f15a38c678a91aa518538851aa1d2508b90e625c628830dd28c7186e95a27c4889b0dd18a5496607b1d22cc4b8bd1c6344af0d513e28c4b82296633c568d118a4888336c0c92ac4d87710e264af0c922c374a90e71a24b8cf0cf1aa5187393e1ce2844294e36cb70b51ce1644f88119e18a2346d92e2ac4d84b8ad2845e86d8ab17a4e8b31a26582ace71ba2dc4d8e91aa36cb1))

set_option maxHeartbeats 8000000 in
private theorem closed_23_6 : ClosedState 23 238 (0x400000000000000000000000800000, 0x400000000000000000000000059840200000000000000000000000) :=
(br 99
(k 8 25 0xe9304738cf0e224c6182d4cb1662a471833cc12b48705a8a915e1d4e71ba30c448cf1aa488738b515e1dc4486b1263547490218634c448a919e24c9b0548e3166234e71263a44087499e354970e91022646592a0dd3046a8ad12a3a44b96e0833047488918634c4a9561c634c548d51862544c8ab29438c4a8e71ba34c5489b2fc2fc488a51862ac2ac3a92a1ba2ac618a321c568e33442d4658d51861ba2d49314a25c30c6a9561865b8cf0c33a4374719a6458578bf0e6244388891c633c6185f9a226c3a46892a1265594e09332c2bc4b9c63445f86594a5c8718d31ba32c136608992b46188917220432c951565e873869122354528bf04a9a62942c8e7186438619a21d25b83a46890e244990d328c608a71722f4b1)
closed_23_5)

set_option maxHeartbeats 8000000 in
private theorem closed_23_7 : ClosedState 23 238 (0x400000000000000000000000800000, 0x400000000000000000000000059800200000000000000000000000) :=
(br 102
(k 8 25 0x8108d17a354508912cc6885e8850fe1cc25c3195e344639360d53a45c8338d50d2214b31a23d8638910e91823d8d120c1ec6393239c304344bd0e91a243899152354a30408851462f4549d239c4c8a124c304518b30ae2f46489334c0e92bc338871662543c89d152408510408991267494234c6897e11a2644a8c71422fc598c9126354a7074936244b502bc2b08a6a8911a261860861126324748b31aa182354638c32445f82ccc11aa3d85f8e91a24b96e14e2e44c8d516a3042dc9b1a6588608578a912a3444e90e1dc344970bd20c2cc448b912e354a313624c2cc6a96e6d82cc579822dc748d13142fc354c30db2846389313634c354b118a528e3)
closed_23_6)

set_option maxHeartbeats 8000000 in
private theorem closed_23_8 : ClosedState 23 238 (0x400000000000000000000000800000, 0x400000000000000000000000059800000000000000000000000000) :=
(br 93
(k 8 28 0xdb18a2144b94229c558698e7274408b11921563344687f1b6689821622fc689960d1304328ab0e21f4738a10ab1c6538cb2dc1a638cc51623445f8688c929c9f0851422045b8970c9274e90bf13a2c4718cb28c18a7189d1d22445f8811a25483a4408b113e32c6998238c9b0d31b65a8558e330c16a7489f16e30c3e8a918a1623349b156528608811b61a6528c31462dc6895a0b534c608c91961a61e4548a526c7399e12e314718d30fa32c678db057856538698a727c739660a91d24e88b0a92dc408990a9294688b1156638dd)
closed_23_7)

set_option maxHeartbeats 8000000 in
private theorem closed_23_9 : ClosedState 23 238 (0x104000000000000000000000800000, 0x400000000000000000000000410000000000000000000000000000) :=
(br 83
(k 5 14 0xb7116284618d51b61aa518d71ca2fc30c6c8d73042dc5f9520c31a44c8cb17e578cf)
(k 8 26 0x1f4648c31322142646191219a4195e1821bc678cd13a1863f8850ee5982145798a2f4658c31825586195a2fc30ca50b11ca2cc678db28c0d6518579123244e8679961462bc830eb36c30cb30c32ac8b0c91ca354668cb1864687286698a3547586a8fe1ac458c30e51665a91e1662fc679720b31d6558b51322546586590236c394cf0c122c3945191a224478429722b4648c326c1463f8b911e3541826299a32c5f89913633c334af24c3345e88f1362c4558668bd2bc234589461d6528668eb11e32c598b11fc618728eb19a23cb51925b85e9ae1821b44e89317a1962ac6289513624c668fe17a14c6191e2e432c5a90e2b4418e53643145988d1aa1d6618d71b62fc2fc5c94616636cb50e51d65b82d8589062ac6c8d518636caf27c394758bd15e294428cd1822e426cb315a2dc6b8d92841125f8cf0c526c478771b6254468628cd2946a8579422b45a82bce51d6334b71b235ca9))

set_option maxHeartbeats 8000000 in
private theorem closed_23_10 : ClosedState 23 238 (0x101000000000000000000000800000, 0x400000000000000000000000496000000000000000000000000000) :=
(br 102
(k 5 13 0x14a3445e8cb11a17a4d8558ad14a2546587318e47889152274508bb)
(k 8 28 0x12a35c12a3c91e1a64689d05296e3ac368d713a458d50711aa2e4698d108e2c4558344a516232cb725c19630cd71062e42e4588d72dc9b0c50fe2dc22c3f8c31d625c5887e394408d30310fe3146994a1ca5583146b856398d50a51962e432cab1023548d27c35c618ab16e43813e5e8d11726b8c51aa3946590a14a204588eb17a2ac4687288927c478b513a354a305c8b735c418951ca2746a94213a3545e8971ae23ca90d718a3545a8b918616e3146193e5982d43d8eb1963949f16e2244a8c31020b935ca115210635c5c8b518a3ac4794a5386b8d516621c4b85d1462a45b8ab0b73149308f1a62ac2b8350ca3545c85290226c498a90d5214598d10d528c5097608135c4e8bd12a1ae5c8ab10624c3e88b09f34c6286b8e518a538d117660823cbb10e2cc4d88d182344538a9142394ad08310e28c658b314e1aa498851822ac628b908d10a284438c31aa4f8ad1762dcc7))

set_option maxHeartbeats 8000000 in
private theorem closed_23_11 : ClosedState 23 238 (0x101000000000000000000000800000, 0x400000000000000000000000416000000000000000000000000000) :=
(br 115
(k 0 0 0x0)
closed_23_10)

set_option maxHeartbeats 8000000 in
private theorem closed_23_12 : ClosedState 23 238 (0x100000008000000000000000800000, 0x400000000000000000000000417801000000000000000000000000) :=
(br 80
(k 5 15 0x19e4c84588117e394b115217e6a86998627c196729c60bf3544c94e2cc5d8678d33ac19e588bb1d630cb7)
(k 8 29 0x1842995621c4c9961962dcb10b718a1f4c90c51322c4334b71924d8328f60629962dc349563243e9060cd32c7287b1925a83244798e12c6691610226c4a926116314d50cd1ca5e83249b16e24c2dc8311631c6599e0b733433c669ca354970c919a2d44d87b39c1522f4e511e2c46a87296a39cc305b96232c2547f0be20c4d87b12e23c3544784d0f6498cf34c2344e8cd0cd23c4a8b517a1ec6a8588510f639c368e526ca308b19208d0fa648d539431c6598a196394b529c17a2c4e516a0cb3946391626c679c61ce24c314c312a2041965a8e719e4c85a8e718a1449b0cd274718d52cc324618d30f2214718a91ce19a394739363545986993a1a6539760249a64a8810ca12c518610fa1e4678628c912e5e84c8d3136428cb0658d317c9d3ac30c638d51a62d4598cb0cb1663540a8b73149f0a90bb2044d87d14e224498e518a0be588eb0c519a5e85e8a930c314b314638cbf))

set_option maxHeartbeats 8000000 in
private theorem closed_23_13 : ClosedState 23 238 (0x100000008000000000000000800000, 0x400000000000000000000000417800000000000000000000000000) :=
(br 96
(k 6 19 0x14e1ec3288b10a1dc408c22c43484a90616c1c65a89531c18e718c939c558c50cf1522f4718bb334314bf0c90f20dc2d8711ce2cc5d8bf19a2a497)
closed_23_12)

set_option maxHeartbeats 8000000 in
private theorem closed_23_14 : ClosedState 23 238 (0x100000000000000000000000800000, 0x400000000000000000000000417a01209b80000000000000000000) :=
(br 99
(k 7 16 0x628e706f15a468b50eb1aa234648fe1563144c8871d63245a96e19239c2a8cd1022b47591e13a4b85b8cf1923ac5689716a5c8648e51563ac478ad19e354669160b718a368ab1622e42d43f8ab2341323399a17422ccf24c2046589916a718c30b11d62e4bf)
(k 8 21 0x2f49d0f226444936678c511e1ec528cb0c5344718234ab19e25c688659161f42c49b09b2f45c9ca11e09b394971ce344528930cd22c398b91625a82f45886710e2042e47d12a678c91a22b46285e9aa162528b53ac24c648cf10a34426c688ad1322e4e51aa19a3944c8c52d422c558b52741aa668e51022c4648fe16a394658411022c4308991a24b84d8d118a23c5887f196274eb1ce5983ac9909726c33c7199a1ca2f4718a51aa1ec5898a0f2688e72fc0c918a3444d8ab32c25cbd394758bf1ce618196314931a23c8bd0bd12a3f8990c52944b81e49b1a2448cf03144c99a344cb0cd18a264bd3943946688f1162242247914a5a8628c911e2fc528b53acb7))

set_option maxHeartbeats 8000000 in
private theorem closed_23_15 : ClosedState 23 238 (0x100000000000000000000000800000, 0x400000000000000000000000417a01209b00000000000000000000) :=
(br 79
(k 6 14 0x2144d8cf14a204688b5166728274589722d4408d515a2ac5f8991866383548b13630c688b5166758638cb1ce3acb7)
closed_23_14)

set_option maxHeartbeats 8000000 in
private theorem closed_23_16 : ClosedState 23 238 (0x100000000000000000000000800000, 0x400000000000000000000000417801209b00000000000000000000) :=
(br 105
(k 7 19 0x2944b87d0e72b43147f0c518e354930368ad31c9913633c1a24785f0f63345c88b14a3143b89913615a6791a0c718a498cb1aa33cb10b511e0e6528cf15a4f8638ad19e5f84b89f1ce33c3544b8950fe344668ee1d61b4bf196428e5)
closed_23_15)

set_option maxHeartbeats 8000000 in
private theorem closed_23_17 : ClosedState 23 238 (0x100000000000000000000000800000, 0x400000000000000000000000417801009b00000000000000000000) :=
(br 93
(k 7 19 0xd111633413e4c88b18c5c8d308f14a2e45f8d31f4264344650bd1e42e4291d62384f8bf1963f8c90e51d62e46493605f0c67286f0fe3346885e93e2b4b50689aa1d65e8bf1022144c8ad19a498568cd13a19a5a833c9b2e43f96613a23c5f8ad13e394678ab1aa1fc648eb31c2f42d4659121f46a8bf16631ce70e71962f4558c91362fce30990cd1a633c5591227c758e70cd204334698fa19a5296e17a39cc3)
closed_23_16)

set_option maxHeartbeats 8000000 in
private theorem closed_23_18 : ClosedState 23 238 (0x100000000000000000000000800000, 0x400000000000000000000000417801009a00000000000000000000) :=
(br 80
(k 7 18 0x19e27433cd30fe214458e50d11ca4d8e30e51722f49f0e50cf1ca20c5f97238c738738d32b46a84699a638638a5102224728bd13a1ca4589f13633c7199619e3343b8930ce32c758d30d32943f88f18e19a738e32ec3344d8bf1ce2646885c8e72ec344669d65983984a86119e22cc70d316c718bb17a344c30738b919633cc70f2294728bb17a3acb7)
closed_23_17)

set_option maxHeartbeats 8000000 in
private theorem closed_23_19 : ClosedState 23 238 (0x100000000000000000000000800000, 0x400000000000000000000000417801009800000000000000000000) :=
(br 81
(k 7 18 0xeb192334cf0930f23acb70d12d42945c8b519a5d85593a0cf176669ce38c2dc718e71724f833c851ce598334cf0ee1fc438e311a2cc738b71725085e8cd1ce2e4728e32fc6a8588b511e2fc5c8d51ca698728bd16a3246a9860c92dc6988b186116598bf1c6354c7)
closed_23_18)

set_option maxHeartbeats 8000000 in
private theorem closed_23_20 : ClosedState 23 238 (0x100000000000000000000000800000, 0x400000000000000000000000417801009000000000000000000000) :=
(br 83
(k 7 17 0x1ce2b4368771aa33c4d8cb34c32c4286597e2345089b3941a2728d51422cc6791612a354a3073186284c70124cf34c638a316e5c831cd31ca2fc528c31921ec688e73140fa6a8a50fe23c6889f17e1dc678b919675826cd318e3ac26c648e318e1d65b92639431c4d8eb0be34ccb09328cb5)
closed_23_19)

set_option maxHeartbeats 8000000 in
private theorem closed_23_21 : ClosedState 23 238 (0x100000000000000000000000800000, 0x400000000000000000000000417800009000000000000000000000) :=
(br 96
(k 8 19 0x1c60a62783b0c61ac5c838c689ce394830e31dc2ac618d30fe4d82f44699e38c738d32744586993e0c939c3b8568ea27c758b91162d4348619a6538668d111a3ac4f8810d238c6196619e39c2f44694622c4989f0ea20c39cc31a60e339c7294e3ac599421a6334688e71c65f838cc30e72d4538678c922c39c931a62fcc70e519e26c4f87d0c31c6738bf2c417e2d4669261dc2fce71161ce538728a719a4a8b904997e2e4468b327c2cc7193a3acc5)
closed_23_20)

set_option maxHeartbeats 8000000 in
private theorem closed_23_22 : ClosedState 23 238 (0x80000000000000000000000800000, 0x40000000000000000000000053e803a0b980000000000000000000) :=
(br 99
(k 7 20 0x196448cf26c2dc6788f1a232c950d10de1fc668710e63a8344c910e33c628b51964283acb716a4085b9621922c4668c510e13c2f86f0fe134678ad16a488698812341a26992e0479a6224438c52b46587596e5282c4cb27413a1fc7589b0e2658b71a234c528cf24c0d3324ad19a1a25b8970ad2f4a3)
(k 8 20 0x688b11d62f42c4770cb23c2c4cd02ccc532c6a8d31a24b8254629663346993a00d32c6988f1d62f4678758e2568344e50658ce758cd1a62748704e8c51d6568698eb1ca6593602d44932c569365282b4659921a64e8d118a0b318a26c479963443a8a517a728659d63d8658c91661663446a8c93ac810e51a215a2e4cb1923147f02cc68996324588b939433c598c5192354689d61fc15a17cb312e3444d8a534c83033c4d9962b46a9d61963245899a19e2c4970eb3443f8d324c196324b515a13c668408ad0cc3a8569262e45283343a99e2b45c97a0eb1725e8fe1a64e85e8b93946a94616a224568bd1321a24b8598ee17a3947f0599ca324830d11ec334699260b33945a93617a2cc3a8d5126394a314a3acb7))

set_option maxHeartbeats 8000000 in
private theorem closed_23_23 : ClosedState 23 238 (0x80000000000000000000000800000, 0x40000000000000000000000053e802a0b980000000000000000000) :=
(br 96
(k 5 11 0x1a23acb719617a518ad12627432cb10ad0da274c50930ea2045e8a316e344c7)
closed_23_22)

set_option maxHeartbeats 8000000 in
private theorem closed_23_24 : ClosedState 23 238 (0x80000000000000000000000800000, 0x40000000000000000000000053e800a0b980000000000000000000) :=
(br 97
(k 7 16 0x698c11921666386599a18e588b70c71923f85985996e34c6392e1723944c8b126c18e608ad1a62cc5c97a13a3ac6698a18a33c758b716618226c598eb31c8f0d31ca274658c5192528658b118e2043d8b92342f43249b0bd2942f48f1723aca3)
closed_23_23)

set_option maxHeartbeats 8000000 in
private theorem closed_23_25 : ClosedState 23 238 (0x80000000000000000000000800000, 0x400000000000000000000000536800a0b980000000000000000000) :=
(br 111
(k 7 19 0x102264618730a61622645291e2b430c5e89510a23c6688918e34c388a520c2b42cc6592213a19c728c50e2354b119a4b8528971ec23c4b8e519a1cc6a87b122294698cb16a3f8448d516a1fc7289918e518678a3106254668d315a30c639360b319e4889515a3346189914631c6a8d324c30c638eb16a394b7)
closed_23_24)

set_option maxHeartbeats 8000000 in
private theorem closed_23_26 : ClosedState 23 238 (0x80000000000000000000000800000, 0x400000000000000000000000536800a0b880000000000000000000) :=
(br 80
(k 7 16 0xdf19e2cceb0df15a3141026f92e3344a9862e42e43f887132254639a61a61e44a8831225285c8b12dc72834c1497a2dc728728b32e4a30a308f1621fc5e8952dc629a20df2ccd50d30661c46f87f1ca3ac34462932354c1)
closed_23_25)

set_option maxHeartbeats 8000000 in
private theorem closed_23_27 : ClosedState 23 238 (0x80000000000000000000000800000, 0x400000000000000000000000534800a0b880000000000000000000) :=
(br 109
(k 7 21 0x6a8df2cc5e8628d11aa32c508a5244618658e51fc1fc588bd1aa34c9d09d1d6438b7014cbd26c698d111a23c0eb0acbd1963f82718608d0acb707929430c7286f2b46f8d528c30c23c3688719c398d308928c3f89d1222c4378df196314c70c519621c348790fe2344d8830e62046187296228c698c71d61a6648d125c1be2c4c51aa344698a318632493)
closed_23_26)

set_option maxHeartbeats 8000000 in
private theorem closed_23_28 : ClosedState 23 238 (0x80000000000000000000000800000, 0x400000000000000000000000534800a0b800000000000000000000) :=
(br 79
(k 6 13 0x1a62e47586994a5b85b8750db2e4639461921cc508d11ca264518b93042746988d32c32c698e537c32c688b514a33c3586119226c7298a1be2e4608cf19236cd5)
closed_23_27)

set_option maxHeartbeats 8000000 in
private theorem closed_23_29 : ClosedState 23 238 (0x80000000000000000000000800000, 0x40000000000000000000000053480080b800000000000000000000) :=
(br 93
(k 8 21 0x5c8b31623543e8a11360da1dc5986309916634c5a8df1bc588b91b62f41a6528f61a66a84e0cb2642ccb51a61f44689114a2f44d8a119a1be638d206796234c2cca11b61486b18a1d6244c70d31ca1e4468db09b20c3d8729461f8a60b51a62f831cdf2849f0cd0ee1965a8bd18e1326a89116236c32c9b0bd142394d325c394668d31aa3acb70d50a51dc2e46a9061724d8b10db3ac658c71fc1426f8a30df31c5b83e89d26cc302f93e1c45b8a117a2c4c1)
closed_23_28)

set_option maxHeartbeats 8000000 in
private theorem closed_23_30 : ClosedState 23 238 (0x80000000000000000000000800000, 0x40000000000000000000000053480080b000000000000000000000) :=
(br 83
(k 8 24 0xc512e3449310a33c5986086d0fa314599d61d632c598f60b13ac598c920c32c609a61a608c6783327c508a50cd1122044a8b314234c9d0649826182b8eb36c32c758c119a19227c598fa182508db2dc234678cb19a30c4e8c90499a65b8d51825182cccb0f6274508db1622143048f14a18636ca316e3ace50588cd1926587d16e4d833c9518a30434c9d1462e4408db091394ad0d519a2546d8cb1622b4729be10e3045985f0661fc668a10db1663947b1862944d8b70b937c2e4348c127cbb)
closed_23_29)

set_option maxHeartbeats 8000000 in
private theorem closed_23_31 : ClosedState 23 238 (0x40000000000000000000000800000, 0x400000000000000000000000795010013e00000000000000000000) :=
(br 80
(k 6 16 0x571964c8791025b8bd0e60f627ce31b637c112658c115a38c36cbb1a231cd70d118a2246b8db1c6578578ad18e2246899a16e26c3086f18e3145e8df1162ec6b9721c61f46a88b17633cbf)
(k 8 25 0x30c668c517635c3c85d8b72643185d8871cc2642e8cf2cc0b530c9919a4588f05a89730c598690f235c6a92a16a448408630de23c438c70c33146086b1aa224679221ae132668db0e64d9961122dc344489860cd19e659662ec6d85b972186354348750fa22467906578668af17633c6a8cb2141661e46a9321ae1966088126c30c6a92e1b625cad18a1865c97a1aa2ec598c517a33cbf0db1662b45e8b70b71b64d8bf0bb1665c9be05b9322b45c97a32c5f89705c96e36c618bd2bc1aa578bf24417a578fa11a2bc4087921c1725790612a2648538c1725d86b98e2fc354cb04517a2e4438cd15a2ec639860bd36c35cc317e234b319e4e82b46097a2142f4c71be17a5b8d50bf1725d8718c51ae578cf0df16e20c5f8bb19e598429a236c9f))

set_option maxHeartbeats 8000000 in
private theorem closed_23_32 : ClosedState 23 238 (0x40000000000000000000000800000, 0x400000000000000000000000795010013a00000000000000000000) :=
(br 82
(k 6 18 0x8b034cb2346f8cf1b61c6264478830fa35c4495e12e36cbd19a1fc4d8bf0e32d415a20c468c719e26c4f9422fcbb04c89d19a2f44b8d732c36c4c95a33cc30639c635c618b51b626cb90d511a20c4489b16a2e4d1)
closed_23_31)

set_option maxHeartbeats 8000000 in
private theorem closed_23_33 : ClosedState 23 238 (0x40000000000000000000000800000, 0x400000000000000000000000795010012a00000000000000000000) :=
(br 84
(k 7 20 0x32c6a88f15e38c8d18a04899638caf28407730c5b9962144f8a10e30fa2246295e0e330cdf20c1b65b8f219e2046f8af0cf1c6668d118620c9b06895e23c4f8df1b62f43c94a0b7186658bd0e32944f87193636cb502443b8df0b23444489505a0dc4e8cd30c6799621438c6795e36cb30cf14a09d12a1646788b32c6f8b730c4f8c11665f8d7)
closed_23_32)

set_option maxHeartbeats 8000000 in
private theorem closed_23_34 : ClosedState 23 238 (0x40000000000000000000000800000, 0x400000000000000000000000791010012a00000000000000000000) :=
(br 110
(k 6 14 0x31c5c8c117a38c38c5e87b15222c668ad2dc578bf0db20c09b1725b90a2f43045e932254578df2cc37c37ce315e35c598db27c38c9d)
closed_23_33)

set_option maxHeartbeats 8000000 in
private theorem closed_23_35 : ClosedState 23 238 (0x40000000000000000000000800000, 0x400000000000000000000000791010012800000000000000000000) :=
(br 81
(k 7 16 0x2f46d93617a304678fa17a2e46e8cf37c1066e8551762944b8609ae4c8718990f60b92f4658d736c374bf19e4584c8b31763046d8df27c32c598529b617a4c89f15a21c6b95234411a658bd1b62e41722245f0ea4b8d10bd17218c2d89d1025f9860db2e4618cb1c634436ca12bc344344b90d131c6d86e95238c2e4870db1c65786e8bf27c6186e9765b8d5)
closed_23_34)

set_option maxHeartbeats 8000000 in
private theorem closed_23_36 : ClosedState 23 238 (0x40000000000000000000000800000, 0x400000000000000000000000791010012000000000000000000000) :=
(br 83
(k 6 15 0x354294718b52b41c6528d518e304669423745986b8d516631c6e9b615a354608b527c32c5096e06d8a62641b88732c20caf13e618374b709d30c30c9f314354448dd15231438c9f0cb30cbf)
closed_23_35)

set_option maxHeartbeats 8000000 in
private theorem closed_23_37 : ClosedState 23 238 (0x40000000000000000000000800000, 0x400000000000000000000000791010010000000000000000000000) :=
(br 85
(k 8 20 0x6d8d72a4468ad32c1e46d8ad38c36c668d72e40ac2289515a2e4c302e88d12a2bc618561142a4508a510621c791724d8196548b930c678811ae2842e48b0a538cbf02295e2145089b11e1aa5f93e0669522b4cb10a2fc718b92cc30cc70b917e6e8658e31721964389b0cb2fc32c5c95a1362e45f942374638719465b8428a119630c378658c319e5486797e11a2a4d51be608678db02b18e658af1862245c8ad3140c3244719960f231ca11663746286198218638cbf1be0db1e47196e5386f88d13a2b46285691e35430cc116e374bb)
closed_23_36)

set_option maxHeartbeats 8000000 in
private theorem closed_23_38 : ClosedState 23 238 (0x40000000000000000000000800000, 0x400000000000000000000000791000010000000000000000000000) :=
(br 100
(k 8 22 0x4f87b12a2fc4890a0a537c6a88d1ba5786f91e1863146e93219e10e33c3b8df17e4e88d1a22542945d88d16a244328950de3149911e16a1945f8bb22c719960bf21433c5f95e1862946799625c2fcdd1aa38ca30529963547188718a3744f8bf19e10a21ca32a431c6e8bf0f638c6597a0c332c5e8bb13e6081943d86f19e158451ba1f46a86598222c6395618228c33ca917e23c32c950c31a24b8bd05f0924f8619562e4b305e9823545c8e333415e658e317e3043e8bb08d0ea688ab16a0c332cc51be27ca7)
closed_23_37)

set_option maxHeartbeats 8000000 in
private theorem closed_23_39 : ClosedState 23 238 (0x20000000000000000000000800000, 0x4000000000000000000000005ce02201a700000000000000000000) :=
(br 107
(k 6 12 0x384678692b434c4d8d918a2b4b71323541d6498d92cc5e83acad16e384bf0a710215a2f48516625c4889d172354bb)
(k 8 20 0x2b45c8e117610a364a707b18a26c6887d1a64785a8c517a3845686991a1e42f42f4d90fa2049b2dc1d67088d07d16e314c91a22e46993e09b31c354b713e2ec6286c9c213e1f4539d634c34cd109f17634c6097243829cd517a2dc1d63c8d327cb30d906c96e2ec608b92b434c5d8e110e26c4f9522cc910ad02e4c92d46a94e14e43819cad1c227c3c8648b51fc5c88d18e2f4b709f34c9306c96a16a6981225a9a618a7589b1525b8304b72e45e84886715a23c538b52cc950eb16a324214b90fa2541726a85918e598a70c11aa4984189f0b9354548488bb2d43283acc5254b71a24b82544f90a1222b49317a344990699921e434c330d31162786b0ad1f42f49b1d61a63ac9f0609d6324950c11521d44f92e1a65984987717a2547588b12e4399e0eb16e2d4608c91226c84c8ad12215a398c918e49831c931b23a8810c71923146993a0c524c95031c8b0fa3143d95a2dc7097a0ad16a498bd2e4bf))

set_option maxHeartbeats 8000000 in
private theorem closed_23_40 : ClosedState 23 238 (0x20000000000000000000000800000, 0x4000000000000000000000005ce02201a600000000000000000000) :=
(br 80
(k 6 14 0x678c12b413e758d10de1f4598e12f46a8538bd35c354b90e11d62543e8d717a2744f88114e2e46c97e15a304698d9106204468a717227cbb)
closed_23_39)

set_option maxHeartbeats 8000000 in
private theorem closed_23_41 : ClosedState 23 238 (0x20000000000000000000000800000, 0x4000000000000000000000005ce02201a400000000000000000000) :=
(br 81
(k 6 16 0x3043246989b1325a85a8c917e2dc4997a21c5082fc5b8d10aa5e93e384638678c710224c4385f942244708eb0bf1c24f95a16a3244f97635413e5f8a718e284708d507d13631c6999e4e8648e117633c5b8a1132354d7)
closed_23_40)

set_option maxHeartbeats 8000000 in
private theorem closed_23_42 : ClosedState 23 238 (0x20000000000000000000000800000, 0x4000000000000000000000005c602201a400000000000000000000) :=
(br 111
(k 7 21 0x28c6b9a23645e8688b51362ec6787596e3785d8ad1ae27c4d82d15217a6c8661a23645e86889b16a2ec5b875882378688689b21983e15a2844e8a913233c3989b14e364408b511c17a344eb20c2ecd50d10d11b25b8cf2442d45b8fa1766986892e0be2f4568c72e42b45b8911722ecbf)
closed_23_41)

set_option maxHeartbeats 8000000 in
private theorem closed_23_43 : ClosedState 23 238 (0x20000000000000000000000800000, 0x4000000000000000000000005c602201a000000000000000000000) :=
(br 82
(k 6 15 0x6986998e3841be3446390a1a21744f8ad364b70d50a10e23447095a1d44c98a1aa4e86f8c72f422c6a9920d722c3c8e11a62746a94619231c628d31ae548418911a237c3a8b92d43ac638b5122324628810ad284bf)
closed_23_42)

set_option maxHeartbeats 8000000 in
private theorem closed_23_44 : ClosedState 23 238 (0x20000000000000000000000800000, 0x4000000000000000000000005c600201a000000000000000000000) :=
(br 101
(k 7 24 0x1b2458c12b422c3b8610da27c5b89b1b24a8810ad17a548911be1b23c82545f97a304831a212a2fc4d84a982244538d12844b85b8df2346a8d30ad1922a46f8bf1321162a4bd29418e2ec3b8d522c338d313617634c8712e1a6508d11825c83649f17a18e3648d15a1a61ac5694225422c2947b19e548c10a5264c5)
closed_23_43)

set_option maxHeartbeats 8000000 in
private theorem closed_23_45 : ClosedState 23 238 (0x20000000000000000000000800000, 0x4000000000000000000000005c6002018000000000000000000000) :=
(br 85
(k 7 16 0x708ad09f1522944b98a1be3ac6296e1d64186f9b20d534c15a628d13ac6c90e15a2dc468d51a62446f9761aa344679461ae3443ac930d71423846894a1524d97a0bd2dc568cf12e29c2b49f0d716e33c569463545d9920df34c2a88b1d65c8698df17a2b4354a319e6584c8c51763641b2568bd284408910c51b22449d14a2e4bf)
closed_23_44)

set_option maxHeartbeats 8000000 in
private theorem closed_23_46 : ClosedState 23 238 (0x20000000000000000000000800000, 0x4000000000000000000000005c6000018000000000000000000000) :=
(br 97
(k 6 17 0x17a0bd12a4586737c758c50df1d6254408a71721be6093a13a3047f0eb1be4886f8c131c6485e8a71aa37c37c2f92a2446b9521825b8254678bf1be498bd1aa5a8758b71521d42f8bd13e2546b94a0c5284bb)
closed_23_45)

set_option maxHeartbeats 8000000 in
private theorem closed_23_47 : ClosedState 23 238 (0x20000000000000000000000800000, 0x4000000000000000000000005c6000010000000000000000000000) :=
(br 87
(k 8 25 0x319aa33c254d318e1aa518518b91c231c870d527c16a4a8c730c7586a93a1d619e344c11aa5e82545199e354468710ea25c3e8b31a62845c8c30d51161c44d8d31864f9be1be34c4889d18e3845e9520d119e26c758e11722a4478ee1ac4f8c709f2343086389f2f427cdf0c728cb707d12a2f43acd118e29c5094a1be2745e8a514233c758c735c1a25e86b94a28437cb90b921c619561be34c308a51d631ccb055972274508d716e21c758c31c22f4bb0bd1d621c658e11825f8d9)
closed_23_46)

set_option maxHeartbeats 8000000 in
private theorem closed_23_48 : ClosedState 23 238 (0x10000000000000000000000800000, 0x4000000000000000000000005e6904002500000000000000000000) :=
(br 84
(k 7 20 0x224678591222345d8cd0758df2746986997a1fc1d65b8df2ecad0d30fe25c328810ad37c1d8648e63ac5d94e093224678bb14e2743e9660c91765386710e3044b8891662f4699361d63246f85d8cd32c37cbd1665f85d8931665a82ecad16e51832c5399e2f45f88716e57833c4b8b308212c318eb1be568831121f4358a313e2ec5e8b50df26cd9)
(k 8 19 0x9d1b21761ec6186a8d92f42ec4188f16e34c4b99e17a3244e8d937cad06f8b70cf25c438d52b41166793a2d433c5b9265c8618568b521c498bb0ad3242b45b99e59830cb319608d2e4cf19a364af0df19e16e354b92c42b4678568cf2cc5a87f0931965d8304932c42f4668b516630c4895e5f8658648c11be4087d18617e678b126408b3045b99e0bb2dcbd0b72e46185b96617a568498b737c6c9360ea26c5b85b89b1b221c34ccb1d65e85b8911be304359aa0d51f46496a0cf32c5e8d92b42dc6188915a33c6a8bb2fc9f09f19a2bc5b8b916226c2e4588bb2cc6c9461862e4274698971163342e87917e678668bb16a2b4d909d16a3246a96619e30c33cb90cd1d45f93619e30c448d517e1d4364ad27c334678d917e30c3549f0eb2d4b10cf1b2224618cd2bca7))

set_option maxHeartbeats 8000000 in
private theorem closed_23_49 : ClosedState 23 238 (0x10000000000000000000000800000, 0x4000000000000000000000005e6904000500000000000000000000) :=
(br 85
(k 7 21 0x2b45c8631922345d8a31261962b48917e1be1142a8c906e28c758cf11a3346a91615a3f8658bd1aa22c9d0871462ec419520c9334548549d630c5f8df26c12632c648bf33ca70a719637c5d89b27c19e6688712e2f46f86789d146324468cd22c5481a93e6c84f88d13a32437cad0d52fc6589b2cc21c678cd1b227c598c30ee1862fca70df26cb1)
closed_23_48)

set_option maxHeartbeats 8000000 in
private theorem closed_23_50 : ClosedState 23 238 (0x10000000000000000000000800000, 0x4000000000000000000000005e6904000400000000000000000000) :=
(br 80
(k 7 17 0xd32b4658b71aa234cf0cb1a6234578bf186274678a31265986a8cd06a9463345f952538678cd1d62fcb10ad11a1dc3c8af09337c5886f94e4f8618b11362ac3f8a71be28c699b20b21d4518eb12e32c618671062345f9720ea34c548830cb1aa37c9716e1d62c49f0df2b4bd)
closed_23_49)

set_option maxHeartbeats 8000000 in
private theorem closed_23_51 : ClosedState 23 238 (0x10000000000000000000000800000, 0x4000000000000000000000005e6904000000000000000000000000) :=
(br 82
(k 7 16 0x15a6585d9b22846a8d30ad1a62e4cf0630da648668b717628c56867192354ab0790ce34c1d8930da2c833ccb0fa5485c96a08933c498ab1421ec478d92bc32c37cbb15e3245a93e19a26c758d30fa1b2568a115e27cbd0cf0d917218c75942354b1)
closed_23_50)

set_option maxHeartbeats 8000000 in
private theorem closed_23_52 : ClosedState 23 238 (0x10000000000000000000000800000, 0x4000000000000000000000005e6900000000000000000000000000) :=
(br 98
(k 7 21 0x19e758cb06d3345a8bb04c9761d4488cf1062b42dc668cf14c618608eb2cc9709310a2746a8fe12630cd905d9d6132668d90cd32ca70bb10e1043a8c30d62d4678d919a578758cd0da30c599620bb1964b8af16e5e816a2ecb3132608cd17a5f809e498991962b44198215a2ecd914e2c46793e19a2646c8cf13e16e5e86595e2c4a50531722c44c86314e2fc618bd13e364a1)
closed_23_51)

set_option maxHeartbeats 8000000 in
private theorem closed_23_53 : ClosedState 23 238 (0x10000000000000000000000800000, 0x4000000000000000000000005e6800000000000000000000000000) :=
(br 104
(k 6 16 0x5f8ab37c578d317627c518568a912628c6985697a324658d52145886990e15e334588ab1523546794a1be5c86f8d315e27c1a8a519a5a8c5)
closed_23_52)

set_option maxHeartbeats 8000000 in
private theorem closed_23_54 : ClosedState 23 238 (0x10000000000000000000000800000, 0x4000000000000000000000005e6000000000000000000000000000) :=
(br 107
(k 7 21 0x34c6f996364588bf0c51aa498468ad26c27c5693a0bb15a608df1a224c648d31b21a2588d52142b44e9721be508588d90e22845c8d528c2e45b8c50df27c508ad19e344a50df16e2e4428b10d90b65d8a30df2846786f1a65381165d89f37cab0c509d24c468cb15633c5c8a514e364af06890a0e25784f9b21a25c85c8ad29c2e46894a5a8678d918615a608a117e2d42fcb91aa34497)
closed_23_53)

set_option maxHeartbeats 8000000 in
private theorem closed_23_55 : ClosedState 23 238 (0x10000000000000000000000800000, 0x4000000000000000000000005e4000000000000000000000000000) :=
(br 109
(k 7 26 0xdf0bd15a19a2345e8ea3b85686f8cd2a44f96e26c33c4985911e2242b4448cf10c4d8b7106364598d31a230c970ad2441945b8a91661d4870cd0f217a508d10b72b44e94a0a1334698b31a232ca30649be2a44e87f15e28c618d329c34c6f97e19a30c5e8b30fe21c5f8cf16e628699321a62cc618bd19e3445f8c52c45c8d7)
closed_23_54)

set_option maxHeartbeats 8000000 in
private theorem closed_23_56 : ClosedState 23 238 (0x10000000000000000000000800000, 0x4000000000000000000000005e0000000000000000000000000000) :=
(br 110
(k 7 19 0x658d10ad34c6b8ab172304538eb0cf1b6304c50cb16e3143689114e22c548628a920c518ab1823acaf0cd1d6588758d31a22a46b8c51924f8518ad13a3043a8db0eb29c628b91925986d96a0da3ac648c116a2c4628db0db2a4bd)
closed_23_55)

set_option maxHeartbeats 8000000 in
private theorem closed_23_57 : ClosedState 23 238 (0x8000000000000000000000800000, 0x4000000000000000000000005f300080b980000000000000000000) :=
(br 78
(k 6 15 0x2cc3c8c712a1921a45289712a31ccb0b318625c6387592a5c83749510a2945987519231c4b8d52c4324618950dd2e46a9460c930c7589b14631c4a9ae0ee254678b3172568d3)
(k 8 20 0x1a2374358cd31c4689122c3d8d30d719e2446a8dd1a217a344d324c1ae52833cd31725682f9d60be5a8dd2ec35c528b50d7126758698eb324b70c50fa2045a89119a374678b92cc16a2dc669a21d44c8a50bd2e46e8b31ae116638bb1aa5182646a8c90b31926288f1ae132699261723143a8cd1aa2d46b8b32f41c46a87b1022449530c3ac35c5d946314638628911023745a8cd17618a6b8c72943ac678931a235c9532c32c314c91a628c6a8991ae17233c4895a1d62e4618d52cc324758811462cc6196e186324cd1a24b8638c50bb30c6885a85514a1d43e8d528c4c85e86398a344970c519628c3e8d52cc6e8344852dcb10eb1ba32419e24cc90c61bc6e8eb2b4488a316a06299621449992374bb1ae08119e688679ba2ec318c514a35cb706e9965883d89719e618758b12cc9b))

set_option maxHeartbeats 8000000 in
private theorem closed_23_58 : ClosedState 23 238 (0x8000000000000000000000800000, 0x4000000000000000000000005f300080b900000000000000000000) :=
(br 79
(k 6 15 0x324c70d2568990932d4374698eb2dc374bb075926618648d116a28c618bb1d66786b9aa16e374b317206b0ae2543f8892e4638d70c328c374bb0b933c598d132c214314cb0cb2ccb1)
closed_23_57)

set_option maxHeartbeats 8000000 in
private theorem closed_23_59 : ClosedState 23 238 (0x8000000000000000000000800000, 0x4000000000000000000000005f300080b800000000000000000000) :=
(br 80
(k 7 21 0xd71a20d711e0841988d1d6334bd0628e6588d132c4d8668d71ba354a3019a4584b14a589963745188d1aa5c8498d71d62444d8991ba5981a4bd16206294a5e8d10fa244599162e46e97618a2545889b11a264598dd34c1ae1d4bd1622e4488cd0933144d86297634cc306198a2042585719a34c688dd2b41ba588d71aa1aa598588d52e42ccc30d12b49f0dd1d6294698b30dd2c435ca31861665c8698b92f4b7)
closed_23_58)

set_option maxHeartbeats 8000000 in
private theorem closed_23_60 : ClosedState 23 238 (0x8000000000000000000000800000, 0x4000000000000000000000005f3000803800000000000000000000) :=
(br 87
(k 8 23 0x324c532c408658cf3ac3a8649ae3440d332c7588a1e4398750663549f0688953ac468811964184a8a52d434c354d116a33c4092619233c3c88f14a35c4f82c4c51d66588506498a498d50c91aa33c589a2458528650ea3546b94603e9922f4d113a2d4588d326418a648b112a34c4986714618a4f8750d12d4468991ae4d8698cb2cc32c528bd12633c4c8d11ae34c759761aa2cc6894213e25447883132354698cf04c8b11149b0d522c498b337433c688811723743745c9621a24b86b8d1284b70bb19e2f4408499322ccc3)
closed_23_59)

set_option maxHeartbeats 8000000 in
private theorem closed_23_61 : ClosedState 23 238 (0x8000000000000000000000800000, 0x4000000000000000000000005f3000003800000000000000000000) :=
(br 95
(k 7 18 0x3444e95e31c34c6a9462d4528344c926c488b305789b3445a873166588649d615e2546a89319a3244d89130c22c488eb2b41a2354528c71922246197a1a4429721aa2c4578690d62b4598d714a5d82e46889516a5e8bb18e30c324b11d6658628bd1a23acb7)
closed_23_60)

set_option maxHeartbeats 8000000 in
private theorem closed_23_62 : ClosedState 23 238 (0x8000000000000000000000800000, 0x4000000000000000000000005f3000003000000000000000000000) :=
(br 83
(k 7 20 0x33ceb11a374499a2334354c90b10cf23c498c732c28c588cd1aa5c8658b114a354648990fa2e49f0b11062bc4e8b51262646a8eb0dd27c4b96612627c689a60fe2044a86912e1f4638b91aa24c2cc5c93e2946989d284324689ae10a1ec518cb14235c6e9760d721449858966284b70631623ac5289d18e32c5b8752fc214344930c927c324b71ba2ecad)
closed_23_61)

set_option maxHeartbeats 8000000 in
private theorem closed_23_63 : ClosedState 23 238 (0x8000000000000000000000800000, 0x4000000000000000000000005f3000002000000000000000000000) :=
(br 84
(k 7 14 0xdd17c3a8528cb0fa26c790c916619e568a70629926593a2843743c8628dd27c4a8d11425786e83c94e2945996e1aa33c4b8324c51aa2cc9d06598a2ccaf0d52d4c307914219c5a88f16e2ec578d52f430c648cb1a217a5b8a71765f8284b3196668d7)
closed_23_62)

set_option maxHeartbeats 8000000 in
private theorem closed_23_64 : ClosedState 23 238 (0x200000000000000000000000800000, 0x4000000000000000000000005f88850038e0000000000000000000) :=
(br 92
(k 6 14 0x2b42c44987122c688c3142214c714611e31cdd04a97a32caf06c94a224498590d6214578cd1ba324b7063992294b5)
(k 8 22 0x33421c6697e3247f0294a32fcd111217e374408a51923344b9620d12b4658d50dd22c378930cb1265898e1aa31c5889719a32cc302f4d1162264619aa0750e21a25f881106324bd1aa2c4a30a31aa1dc2c88319231c8b0dd2841aa589961a24b95e14a28c61832cb1254498ad1a25a81aa20c3e8610ea618b53445f8b11963342fcdd1924785f8c71ba1ba588cd16a15e32c8906a9a23344a8dd1624983544197a31c4a8bf112196588911923f8668dd0cd23c638af1222fcc32cc1325689114a19c4a8c904999a23c368c31423744c9662fcb701e4ad166264398b111e32cd516e17a638bf14a3346e97614224c648b110a254528619aa1aa2f43f8d125c344598ee1aa2b45d885196478568b314228c5296e2d4d905e88f19a25c5994613218c618910f228c6c87d19a25c6895a2dcdb))

set_option maxHeartbeats 8000000 in
private theorem closed_23_65 : ClosedState 23 238 (0x200000000000000000000000800000, 0x4000000000000000000000005f88850038c0000000000000000000) :=
(br 77
(k 5 8 0x6d8d11962fc1b6344ad196638698cb16631cdd15e1ba31c5d8a51b62bcb7)
closed_23_64)

set_option maxHeartbeats 8000000 in
private theorem closed_23_66 : ClosedState 23 238 (0x200000000000000000000000800000, 0x4000000000000000000000005f8885003880000000000000000000) :=
(br 78
(k 5 11 0x196192264bf14a2f46a84d97617e598658d50fa578658ad15e3346a8b3176618d3)
closed_23_65)

set_option maxHeartbeats 8000000 in
private theorem closed_23_67 : ClosedState 23 238 (0x200000000000000000000000800000, 0x4000000000000000000000005f8885003800000000000000000000) :=
(br 79
(k 7 17 0x34c5f8c913a2245c8931b21366d95a17a3245884b8d322c4d89532c57810a688bf1b232cbd1ba22c5a94616a374698c91665b86589d1ba5d8568bb1a636c688751422e4578c730c18e2246c89730c3f8910de2543e8bb1922f4274b50ad1ba2d44e9162c4d5)
closed_23_66)

set_option maxHeartbeats 8000000 in
private theorem closed_23_68 : ClosedState 23 238 (0x200000000000000000000000800000, 0x4000000000000000000000005f8881003800000000000000000000) :=
(br 98
(k 6 20 0x1863b8d11162f44a8c918e34c30c698d92bcd50b721412e6a8bd126324698d118e5688319a15e21c688c70d90c312c639aa2e46491e16e3749b05d9aa1ba3546496e59831cd52c42dcb5)
closed_23_67)

set_option maxHeartbeats 8000000 in
private theorem closed_23_69 : ClosedState 23 238 (0x200000000000000000000000800000, 0x4000000000000000000000005f8801003800000000000000000000) :=
(br 103
(k 6 18 0x1420ce4987915e17a4b80be4196a2c4991766586d8af176224658b108e30c528cd28c28c659361963445a93e34c142658a31b62ec6991e31c364508b911e5b8c5)
closed_23_68)

set_option maxHeartbeats 8000000 in
private theorem closed_23_70 : ClosedState 23 238 (0x200000000000000000000000800000, 0x4000000000000000000000005f8800003800000000000000000000) :=
(br 96
(k 7 20 0x19e2f46d8b10951ba36c5e87119a4386e93612a2fc598c91b6194a30cf1dc6a8354dd17e1b63b88f1fc2cc5f877196194648db1aa4f8648bf1b65685988319a36c3a8d115a6186a8c319a33c478ad1a219e658bf2841b6328d11aa27c428751623244d8cf0d5284658bf2bc3345a8d51ba5b86a8cf166628b9)
closed_23_69)

set_option maxHeartbeats 8000000 in
private theorem closed_23_71 : ClosedState 23 238 (0x200000000000000000000000800000, 0x4000000000000000000000005f8800003000000000000000000000) :=
(br 83
(k 7 24 0x528619aa2d4162678d511e334619961961962fc5a92a3446188f37433c698a51863749d0cf196344529361aa30cc50c51162142a8af1a625451879182344408990518c12c4dd13a2d4b30cf1461d4478c51ba30c3546096626cb70cd14a2c4b90dd18633cc70951722c4598b51ba3145286187b1624788336428c5b8d917e31c4e9b61b22e46d8bf18e32c6e97616e30c5986e8b332c6385987d1866a86a97634c9f)
closed_23_70)

set_option maxHeartbeats 8000000 in
private theorem closed_23_72 : ClosedState 23 238 (0x200000000000000000000000800000, 0x4000000000000000000000005f8800002000000000000000000000) :=
(br 84
(k 7 18 0x2cc24c6c87d13a344c917e1aa4f8498d91126d85f8c528406c81a568951422ccd517e36c6085f9ba5b8344d514e3143f8b30fa17e4e8991b66185b8bf0e626ca50db1923746c97617e2b44c8b313a27c4786389d284609960d313222c3b95a26c32c638bf284438c913a1f4628d909d1aa5d8db14a5e816a658c10ba2dcbf1a22945d86592a314cf)
closed_23_71)

set_option maxHeartbeats 8000000 in
private theorem closed_23_73 : ClosedState 23 238 (0x200000000000000000000000800000, 0x4000000000000000000000005f8800000000000000000000000000) :=
(br 85
(k 8 25 0xb31063244e89115a10a1d44089113a224508992bc6d8cd0cd0c236c5491e0b319a6a8c911e2044c8db15e344970d31b62bc314a11525b8688bd2fc3446299e0c51526a869102264678db1422fcbb0bf15a25c228851a623c5b8c91a22ec6a9461aa33c68889102264314831220853549d1762fc6d94e122224548970f6214348bd146254678a713a6c8568b714e33c608bb2e418a6a8b30de2045c8cf17e29c6c9860952fc5785c8d31925e8b30c129c254649aa2ec9f0ad18215a438db18a2543d8568bf28c4c8a70c52dcdd0ad16e26c538b310a1424f8cf18a1925e8569aa30cc7)
closed_23_72)

set_option maxHeartbeats 8000000 in
private theorem closed_23 : ClosedState 23 238 (0x800000, 0x400000000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
closed_23_0
(br 112
(k 8 28 0x234cd059897234678c916e2f4c10cd1f42f43b8d11922b4439021022fc688cf1363c8b906099a2cc678bb16e54815a4b87716e608cd22c25c25c93097234408cb19e1825490a08113e174358c9304668cf2442ec408bf1725a8b109717a2a45884b8cf27c5a893364244578931922cc74832cc12ec5a8c31b63345893a0e93346c9420af1a22846d99a3641e4b113a2e45a8cf2942c4548af1a23a45a89d05b99a4482bccd294508ad1b64c8428c90c113e6c8b71622fc618bb1a236cab0cd1b23044d89d0d92e43a46d8b72cc2745c8d11022d45d95a5186686c93a2d45789913e33c748db29c2ac518751021fc5a89918a2344889d0de6e8d7)
(br 108
closed_23_4
(br 111
(k 8 27 0x6684a8d715e508d51c612a3346d8bf1c63d85e8db2ac142698af1c632c35cab1e42f44e8d730c30c5592219a38c810af2343146d85e96631c4e8d515e38c558c320c30c3145e8db2847186b9025682b8671aa31c628a50fe1123d8770e325c669621962c46d96a18636c668d31562c46a94606529436c6287710a568bf18631c718639620d72b48116a2ac579761022d47186195a2c4558c726c0ee588db112162508ab17a314b706a98636c628af0f225c4e8bf16e2f4518cd1ae548658d518a30c1ec318c522c4887919a1aa5986a8bd19a5186a8bf1962f4529562b4b905f87316a4989b1aa2e4628b717634cc906a99238c6d8c31662d42ccbb1960c532cb907190a32cb10cb2ac5793e1b62ec3d89518e2ac598cd0e32dc354a10c719a324b916a538e9)
(br 107
(k 7 24 0x24c5987315a294618611362ac458d11222f46e8588991ba18a1b45891215a598568b129c489a636c6682e46e8d331c4c8af0b11a6668ad28c31c488ad16227c5c88113a1a6458c519a1022e4a30d329c6d96a19a34c688ab1b616a2b4a31ba5d83685687110e0ec489a62d42e4a7176284668db1a24b8b70569a6334498971a23145c8e91ba648cf)
closed_23_8)))))
(br 116
(br 112
(k 7 24 0x2dc5f97a344cd1a627c408b30d329c19a314931963f8354d319a458699621a6344658dd21434c53861166344970cd1a64e84e8b11665085f8d51ba29c5994636c334408c50c52fc618669421b6518a7166578e71c60bf0ee2cc408cd24c568bd13622c4689d18615e2f4568bf19a274970c517e2c4568bd1364f8d31ba324c105f8d1334698e71c613624c5f8dd304a9)
(br 110
closed_23_9
(br 109
(k 7 25 0x1465289518e34c6a85e8711ae3045089d18e38c6a8d322c17a6b8bf1a61aa4a8811fc3643a8cf1ae5385b8c71c629c6b9521723045e8d723418c638a91d6274ad0a711a648698bf0a529c608cf1ae3245692e1c6274398a30ee22c4b8cf1922345f8d314e2844f8d92bc284578a91c635c5b8bd26434c758d726c364cb0d50d517a33c9914a2fc5b9621825985886389d2e4478c117e26c2fca914a324c5)
(br 108
closed_23_11
(br 107
(k 8 27 0x33c19e3446188b0ee284558e22fc598960a110a6887119e3782d4d127c1bc5a89516234c6198e0a11a2264678de2c42ac5f8b30de1d4458570c71a23547f19e1644b0ec2844c8d11ce408344853241bc598cf16a5c8a50c10c139c508cf1322e4518a51d62d46494e16a2e46489f14a33c699960a712a2e4d30cb22c648658b11d61d63b8951922fcc723c2e429c679d61723244a8b131c5f8d11ce498324eb1a61166389f0c9132498a707b13e234c10cb2845f95e1922c43acb515e33cb708d0fe274619c612e2545789f192274bd)
(br 87
closed_23_13
(br 84
(k 8 25 0x6a8971063ac558c50cd294bd0c511a2b46a87f1a24286a8c524c394478d30da3444a87711a294358930e50da2543b88f1d634c9d03333c25c66916314cb0ad1862f4608bf39c23c698bf1aa39c2f43398612a6594219e3446988d11e0f21bc4097e354a3081132354354c511a39439cbf0e51aa50862996538698cb1361cc628eb12e28c126658a339c5396a14a39c6987d13230c3589b1161845686511e3445a8408a53542fc4c8b529cbb07510e2fc7388d0d51a63ac439561ce408c30d51d639c5f8cb2845d85d8eb33c608468bf1aa5198e1961ce618e513618a3e87396a23432c971560cb394a538c19e3ac4c8c332c498750cb204102294cb1321f4831ca28c394a717a1962247597e1863aca10a538cb7)
closed_23_21)))))))
(br 115
(br 113
(k 8 29 0xbf17629cc116e2343d82f4c121c31c438a713e25c8f19e18e5682fcc111a23c678ad20c176284c10c72b4538830b523c4f8b71fc3147d09d17e29c3047098e264679020c11626287d14e33c5a8990c72045b89f214558428c70f22ac4b89b13e2ec468cf13a2e4af1ae17635c5a9a60a13045b82dcb531c5f85f9c22c4558cf1ae4884c8a10b21821d43e85915e244419a627c568b117e2f4678d72546d81b4ad1a626c398b909b2d42543b8b925c31c6990a11e1b4468cf17e2e49113e2f4588c51b664831cb715a528304c50c72b44d8cf1b632430c950fe1e4528d332c34c5385e96e2cc34cb50c711e29c569262ec6586994a27c578ab08315a274e11b635ca3020c648fe17cc113232c0e21ecc11562644f8a7122104278cb23c4689d0c3254314a515a2cc31c5d96a2bc708d71b6548dd)
(br 107
(k 7 25 0xd117e1a43888109618a658408cb27c16a759661665b8dd08113e374678d11c24985d8d519e518758cf18a28c5d8e12ac264678690da24c518e11a2478518ad1962ac4e8659762846e8e1224468db0eb19a384608711b65782accd18236c5997a0c113a24c3f87d1aa1c45b8db15a7592a1261662ac668d12243044992a1d4156688bb2440ec7f0d125c2dc6091e3acd30c113a2ec508db1ba314304a30c12b4304b71c2538314eb29434cc3)
(br 112
(k 8 23 0x18a33c398c31762c42eca50a51763f8528bb1621e43f8b320c4384c8a51a25784087314a33c6892619e2ec608c311232c4387f15e2b49d0b71662746a8cf19616e32cbb0b30ea2dc418cb0ac2cc2ec551021b8df0fe3442cc6895e4f82cce51761ac6a8870d527c678770d510a4188f0cb19e568b50c31825e8d125c2fc5e8c515a3246893609b0ee2b4598df3944e8930d511e32c9f1a25187285e9822141881d1761e4ab03a93a28c6787292e1be5786297614a1e4648b127ca70e51be33c619420d139437c930658be5d89d0e52241d4ad0bb1aa2fca717a17e5086095e548dd)
(br 110
(k 8 25 0xcb0fa1b6598950fe1a25b8688e51662a44684d0fe5586d8b3146244658609565386889915a2cc2cca91b6498728b707237c668b31521222a4a71aa4784086b12a19a498688a91923f86d94e418728d11521fc558c1196428648c316e448608569ca18e3f8689564386d8a90a32cc5b8830c129c6f8d52bc36c728c910621c498b716633468962166344498c32e4192728df1722dc6194a18e3443449110a2bc2bcc90df32c9b0cb1861be394669621b6578a91aa146608658b3186538b90c32949d0b3132304548a30c12745887b1b65a82f8d118e2ac548af1622d45b93e0db28c618b30db2043c88915220c558b11aa3445c97a13623c528ad1b62cc588df19a354a1)
(br 87
(k 8 28 0xcf1621d634c5992a2044f89d19a6a85388311a23c1a26487110629c5a9362e44e8d51a61fc2989f0da0fa29c468eb394a308d13234c4d8b51ca2c4df0950d127c728811462d4a506a8be334bb0698c5354518e513637c5d9561d62ac5d8e518a1ca6497e05d91a1cc689aa37c3246892e1a24f95214634c5f8b91926d82c44a9be28c5398619a638354d11621322c44a8e51561844f9361625c8df1863ac6d8688eb16a528bb2dc1aa29c5f861344588c513e2ec618c909f18a184a905197e30c6498e37cc1)
(br 95
(k 8 21 0x26c648ab1b61be2d45498a09919c608d60c62f4598c71523a862899152304264cb27437c648b309d0da204418591be36c598c931c930b5073192608990c1196314a927c2cc648c51363ace50e518e1f4598d513226ca10cb1a236c6496e0921d4344c719224c4e8a11aa518648cb1a236cb901e4a33ac728a113a1cc598b9192314cf0c11be2cc638c51b61325287f0cb1be36ca90c1284354608852ac759761d61cc3e86313e1d64e8bb196314648e50e51965485d8db2841d4a319e5386f8e519210e548db1423acc3)
(br 85
(k 8 18 0x1a633c6581d495102668758c33946386394a075112728870fe284758db18e5486186399a2dc758d528c32c6a8ad1b633c354a1132628658eb0ea254698b712233c638b30d319a438638cf1422443e88f1aa519a2196354728669be30cb10d31a2354628890d331c344971b619a36ca90a11b62a4689462945b97a0d1334438a31021aa488e507918a6583a95a31c1fc688cd2f4314638bd2c46f98217a354344268cb304588c50b117a28c3289b1d6638df0c13949f0cd06097a264a11ca37c224608911d6334a71462c4bb)
(br 84
(k 8 25 0x1a6304669261663342cc8f0b31023ac4688e1f432cad29c166538c219a32c6486731424c7f0c5196204890c11962346698e18e334278871a64e86a8a71021e4628cd2841962b4b31d672829cc919a1ec658990d124c102538cb132344639821fc2cc569ca354a30870de1fc2b49313216c1943987f19a3d86390225c334698b328c7596a0d5196608c51ca2d46493e1ca3ac638c910e34c5189f1426d839447996254518a71aa334df0cb1a21fc4689d1be1f44189f10e354628812941463acc71ca1ec6a8c913e3146d8df2f42043a8668e51d631c4e8a2182438890cb1663949511a1820dc6594e2f43ac5e9a611232ca30a32943044088d1be28c758b3284c305f0922344e8c317a28434cc10d537cbb)
closed_23_30))))))))
(br 114
(br 117
(k 0 0 0x0)
(br 112
(k 8 26 0xbd1b2172224398830f237c3646d9660c32f4bb1a24b8b10bb18a30c9d0912142ec628db1862dca706d9be2dc6282e48f214538d92bc16e4286895e3545693210a2bc418618c11a2598d914e16e304619724d86f8d11666484887d0e21ec6d89d1aa2243c86d9661b6478a71360b72f4bb13237c2f46295e3442f4c927c1b66f8d51a22b46694a0b9162324568b33644289f16e37c3446195e354a305c89b2f4488a715e30c22c579463146097e1662fc4d8a314a3246c8d11ae5482dc468a519a2fc588a911229c850d71b63342889711a294af1863645989d0c132415a4593e5581ec5b88d15a6a8db1ae37c6886d8b72c46289d0cd1b635cab14a3643545189b156214578c513a37cb909b1161cc668df2f4a1)
(br 108
(k 8 27 0x32c608d51c636c528a108d1ae1f4418770fe1ba438a11c63546d8bd1a217a529462b433c6b8b51b630c9f0358c917c3a8e318a2841fc6297e2f46892e10e294618cf1ae36c3145f9962846a8ad1a2458658e31aa2f46285a97e1ae4586a8bd25c6d91e048996304c514227c6b8e31ba2b46d86194a5386b8db1862d436c618ca1ae4286b92a2446285f9421aa4b89d15a5c8458c5186186314a713e1965f8628c33042fca1172558548ad1962d4438c114e1ec50838c569222e4ab1b614e618618a714233c6a946344b703e8bf30c6e8e313e2e432cab0b936c304bd0d119638c6d85c97a5b82694e4d833cc11422e46a8229163442e4b717a5882ac678c32dc5c8d110628c6b8cb0c31ae2c47192a0fa2d44d93a0cf2ac418d11c626c6b8b52a43046599229cb3)
(br 88
(k 7 22 0xc722c3c8cd05796e35415e5b99a2946e9b635c19e6a8b7136374bb05c9422bc3b8dd1ae29c35cc71161362e4638a71ba5b8d528c2344d8c52ac214c10d117633c468dd18a6485d8db18a26c6e8a716e1b6354a31566f833c852cc33c4d8b71ba35c608b32fc37c5f8d519e35c3f899274264608db1723145b85b95e294558df38c1b638caf2d42e46288b19a26c5f86d9663045a86b8bf374bd)
closed_23_38))))
(br 113
(br 109
(k 6 18 0x1b20d53646095a2a46b85f98e2bc18e6c8e112230c5c8bf15235ca50559aa194528a315235c638af27431c4e88d136344578e11ae498568d925431c709321922b46399e2c4598dd)
(br 110
(k 8 28 0x3149f0d924c2dc770ea20c4388f13633c34cab14e2f42f45b8cf0ea354a30cf17a314689660c21dc6c8bd0ea1a2418c50cb17a28c4f0c51322045b90e1be598fe38434c6c8a518a354398cf12a29c3f8df1665485991624428c3449515a26c4896a0912944581e4cb27c3a86795626c4986f94e19e5a8b317a364af0771662f44a8af16a244438b71c2314679621be3646993a10e27c6a8ad1622f44e8c516a5c817c4e8d516a2e4df30c6484c8b116a1b2408699163245586c8b52445c8c30d32bcbf)
(br 88
(k 8 20 0x491d6628730b735c1265b8cf2443ac971422ac0489a65b9ae2fcaf0eb28c2dcd90a31722bc9d06c8cb11a25cb717e2e4628c313a3aca50d91821dc628d72f4304688698e11a25389d0d31b25787517e15e3accf0cf1ec34c4e88f1b2324759461a233c970cf264528364af17e5e85b8eb30c08f1549310a1f4c52d4284698c311a2dc5a9761963446989f0c31d46c87908e0cb15c850eb17e2ac6c94e1863b8618d315627c6c8d125c364a51762d41865c8d12dcdf)
closed_23_47)))
(br 112
closed_23_56
(br 111
(br 109
(k 7 22 0x5d8618bb14a31c324419161e4ad1a60a524c6c8c326c5181b24595a4f84f8eb1a628c9d15619e08b2944c89d31c3c8911a63ac688bb29c588568a51aa2ac4e89f1763ac5394213a284688c532c324758c31222ec558cd14a548324619b224c3445d8ad162324891963acbf03c8d53345f8d31861b43a8a115a33c5189f14e3acb30d112a2c4258771362745d8a913e28c618cb0a7234508b3156364af0538bf1366c8a115e3acb7)
(br 108
(k 8 23 0x791261d4488d5274668d714a1fc30c4986b106354678b91a2244970cb31c1aa2e4c314a2f4688c7152518618c912a344478cb1aa588458b90c2116618cf1522c46393e172374498a90be35c354a31a25086387510a2246e8411062945086891e24c5482a4cb2744f8cf2ac2ac328a912e19e4885c94235c5185093e5985286e91e2cc6b86793a0cd374a11462a46494e1263244b8d1156166588294d72842e4a70c318a31c9f1525b835c3e91613a2ac910ab214324830bd162344970e613a2ac6891231c478cb19a1662ac930d517a5186595229cbf05e8b722c678ab08219e5385f9221842fc538c70c2244679462cc688a12b41625585898628c648890dd2a4508d716e2b42dc6393e29c2dc6197e2cc9b)
(br 85
(k 8 22 0xd51ae2b4eb1121aa698a50cd0d51865e8a11d65c828c5c8d511e5e86b9421ae568cf09115a4986b98e6883349313a284348a50a12e4a70d106997a4487f14e30c5989d19e244cb09114635c3287b1862cc30cad14a1425c9ba1a2294678c31aa2cc668d71ba548678a90cf374688eb0610ea538890eb1524e9360eb2f44c8a918626c508cf196374224319725785f85787e1fc4c8d30bf12c40891186334598cb18e1a62449d0d128c334638b31322fc3e94e26c22c599ba5885e88514a1166a8bf0d510a294c70c72c45185094e374bb0c709915e6e8eb1861f4678d50cb2e4284ad0eb2cc344a90c72ec9f0d119e2cc258689522bc508688cd1466b89b1d61ae6e85c8b329cb7)
closed_23_63)))
(br 117
(br 107
(k 8 31 0x1b25a8cd1721dc4488f13e2bccf1920e24e87d1aa13e164449621623f8d313216a2749b0b71922746a8b10b726c254d324c56833c4488b2bc498ad0cf162478b5136364c509316e3144d89d15a27c2745899e4381b2628a32dc3e88b196264a10891b22c44986798a16e4386793e1f44e899172334a70c916e30458844932274304a71a626c5a9660af19a6289b1322044f8d314e19a598a32ac1bc658b91b226c678a70cd1b25b9761722744886f19a26c5387d36c2b46a8a118a18a578910d32ac32ca717626c6d98e0992dc31cad0cd28c2dc569721b25a89d0b52c4a5)
closed_23_73)
(k 0 0 0x0)))))))))

end Case23
namespace Case24
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 24 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 24 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 24 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 24 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 24 238 s :=
  branch p h1 h2
abbrev sB (s : Nat × Nat) (p : Nat) : Nat × Nat := (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))
set_option maxHeartbeats 8000000 in
private theorem closed_24_0 : ClosedState 24 238 (0x400000000000000000000001000000, 0x20000000000000000000000005a95642ba84100000000000000000) :=
(br 116
(k 6 15 0x13a1fc2fc871a61b2528770b91763747d1061262945c8d519e2fc408dd2b42e46a8d916a374b10bb3042fc5d86f1ba5086a84519e142438cb0ea274354a50ad182284831ba3d85a8d51962fc32cb126c374b7)
(k 8 22 0x4d9ce1a63644d88b18e19e3045917638cad17e10e10e2fc471761ac810d91ce304638d308714a34c7395a4c8738d50c70cb19e6c87b1765693a09939c6996214a09b14a6c89d1c6569261c61827389919e1322c4bf2dc1a633cad13a2046086c8d32644886996219671834c4b95a1ac5d86396233c5f8d539c7d0244d31c6568d51822dc4d8638d31f4679ba0cf08112cad09a19419e6c8d310439c6788316439c678d51f471833cd30e7364710a524c2b46a9ba1765b8c71e40d31b25287716a25c5f8e71c6568d50b51061086f0d52746e8568d52c40f22ec6789d364b70d31761ac6a8cf0d910e39c7195a3741ce5d932609420d922c528a10f60cb38c7390e1c62e86c8d61e45882c4679b231c932e43744d8791aa24c588bf0bf16217e509a632c85))

set_option maxHeartbeats 8000000 in
private theorem closed_24_1 : ClosedState 24 238 (0x400000000000000000000001000000, 0x20000000000000000000000005a95642ba84000000000000000000) :=
(br 68
(k 6 11 0x18e15a274529b216a658d30c115a2fce90d31d21965b8c71e42dc5f87d1362846a8638f2374b10d339c1325f89116233cb9)
closed_24_0)

set_option maxHeartbeats 8000000 in
private theorem closed_24_2 : ClosedState 24 238 (0x400000000000000000000001000000, 0x20000000000000000000000005a94642ba84000000000000000000) :=
(br 100
(k 6 16 0x4d8d90ee374b70698d933c5b8e32b45a899162274458588a119e5f8e90c11b234c718bf1ba5d825c3789b16a2c45d9b2498b9)
closed_24_1)

set_option maxHeartbeats 8000000 in
private theorem closed_24_3 : ClosedState 24 238 (0x400000000000000000000001000000, 0x20000000000000000000000005a94602ba84000000000000000000) :=
(br 94
(k 6 16 0x1d23643587b13a2e46492e1b2438a11ce08325cb50fe15a1e46586b34c21c208698e710a6486b1d207395a698b72843a4b526c34cb1)
closed_24_2)

set_option maxHeartbeats 8000000 in
private theorem closed_24_4 : ClosedState 24 238 (0x400000000000000000000001000000, 0x20000000000000000000000005a94202ba84000000000000000000) :=
(br 98
(k 5 16 0x11638c6e8cf1822446585886b0f23245f92e17e374489421822845a90e698b70529a638c6e9762f45c8d5)
closed_24_3)

set_option maxHeartbeats 8000000 in
private theorem closed_24_5 : ClosedState 24 238 (0x400000000000000000000001000000, 0x20000000000000000000000005a84202ba84000000000000000000) :=
(br 104
(k 6 18 0x1aa21c4d8a516e374488e718a304568e31d21762746a8dd1ce38ca117a1b224c4e87911232c6a8e31ce468c908d1ce32471873122304b9)
closed_24_4)

set_option maxHeartbeats 8000000 in
private theorem closed_24_6 : ClosedState 24 238 (0x400000000000000000000001000000, 0x20000000000000000000000005a84202ba80000000000000000000) :=
(br 74
(k 6 14 0x344e7132638d91423a4648dd05f95a2245e8c934c2f4438d911a32422ccb1121ba5f86c99e204b508d142324738e92e4628d5)
closed_24_5)

set_option maxHeartbeats 8000000 in
private theorem closed_24_7 : ClosedState 24 238 (0x400000000000000000000001000000, 0x20000000000000000000000005a84202b280000000000000000000) :=
(br 83
(k 6 15 0x6a8d116e2444d88516a1923f8dd0e91722c47198e0ad116648dd17231c5a9b2314738438e90c51924c89310a04890e159ce1622444595a07a1b42488b0a62d45b18e6986c8e718a2746887b18e374bb)
closed_24_6)

set_option maxHeartbeats 8000000 in
private theorem closed_24_8 : ClosedState 24 238 (0x400000000000000000000001000000, 0x20000000000000000000000005a842029280000000000000000000) :=
(br 85
(k 6 15 0x4186e97633c26cc90d3192438d1304132608e31926a86a98a18e0e624c870c719e3549117e0e64a82f8b534c719960d118e2ecd91821a23e8c517e26c6a8c91ba7485a8c91d22fcb90c1196196698c91d238cbd)
closed_24_7)

set_option maxHeartbeats 8000000 in
private theorem closed_24_9 : ClosedState 24 238 (0x400000000000000000000001000000, 0x20000000000000000000000005a842029200000000000000000000) :=
(br 79
(k 7 16 0x4c895122112314b10bf10e196124458892b4d916a1323645c8bf16a558a71ce0489963644c8b134c7397a324718748cb18a39c3d8e31623246e97634426c388a516a31439ca715a3442043f8a73a432c4d8d12ec5c873992354c1)
closed_24_8)

set_option maxHeartbeats 8000000 in
private theorem closed_24_10 : ClosedState 24 238 (0x400000000000000000000001000000, 0x20000000000000000000000005a842029000000000000000000000) :=
(br 81
(k 7 18 0x2744d97e39cd90d114e2b4628b71c633c4689b30432c2b49312a2fc4c8ab34c304498ad11617e6c93e0658ea608a71a22dc718d92f43045e8d93a42f44f89517e2b4719ba06f10e10e3149f1d216cd31b22ecb10739b25c8d5)
closed_24_9)

set_option maxHeartbeats 8000000 in
private theorem closed_24_11 : ClosedState 24 238 (0x400000000000000000000001000000, 0x20000000000000000000000005a842028000000000000000000000) :=
(br 84
(k 7 18 0x34c459d21a6718719620ce3981c63a4c70924b8730b6608c90bf1d26c82fce915a284738e3182418d10fe0e934c6c86a98e344528b10a110a3446e8d514a2c4c126c31c588569a6314648d124c2644387d17e2e4628931aa39c688e327c1b25f8b117a304438e71a23545c9460d1122294d91ba304b7)
closed_24_10)

set_option maxHeartbeats 8000000 in
private theorem closed_24_12 : ClosedState 24 238 (0x400000000000000000000001000000, 0x20000000000000000000000005a802028000000000000000000000) :=
(br 102
(k 7 23 0x2f87d11a1bc418d11d22a429ca110e14e5b8508850fa2a49b0748ce6386c8851ce2f4588b51423148103398e498508b715229c2d8e906731c304548e7204344509623d85b8b5162284628d11ce29c6392e0c534c34cbf176254738d114e518214bb12e31c498b7112254538e70b11d2518bd2742dc2f49b1b231c4986997612620c1389b12e508508c52c42fc5d93a528d507b18e2445885b182324688a71ce5c8e3)
closed_24_11)

set_option maxHeartbeats 8000000 in
private theorem closed_24_13 : ClosedState 24 238 (0x100000000000000000000001000000, 0x2000000000000000000000004b681b078181000000000000000000) :=
(br 78
(k 7 19 0x344ab32c973343f87710e3ac478ad18a3540f22ac990fa1bc688c51aa17c5697e1a219e7288b1b23ac478d50bf314a50cd17e1f43788b156294bb032ccd0cd2a4368d90fa1d66288f0343942b1321b20b42e8c50be1dc388cd1765296e0bf334394ab1b2354a303b8d91a4418bd0ae1ec568658bb2fcb9)
(k 8 17 0x2644a8d111229c334678668cf264354728214d529ca511e5d8338950d10d25386f1aa176668758d12941d66790636429c478d51965597a0ea3547289b06894a28c698c617a394890cf08929433ca310e2ac4c87f1a2548428931763b97e0752145e8d911e39465847926334408990cd1d62f43b94a0f23945e87f1a234c6a97e62811e6a8e52ec6786a99a20c126668e51aa2f4759020631d6334bb29414a698cd1ca62834c811522f46797e568264cd0a7196344951121f412a33c228693348107599a6287287919e5e833cd30de1944b8690f217c538770d93ac3646285b2042f4bb29433c4d8751d61ca278759121dc6297e5b82ec6587734c758950eb2f46c8cd1ca17a2fc498951ca334b70678bd22c728632642b45e8d51561ec5d94e19634c328d5314b9))

set_option maxHeartbeats 8000000 in
private theorem closed_24_14 : ClosedState 24 238 (0x100000000000000000000001000000, 0x2000000000000000000000004b681b078180000000000000000000) :=
(br 72
(k 5 13 0x4b8e50334d9294728c513a2e44096e1a234c354c513a5f86c87289d224538c50d2658cf0a716e33cbb)
closed_24_13)

set_option maxHeartbeats 8000000 in
private theorem closed_24_15 : ClosedState 24 238 (0x100000000000000000000001000000, 0x20000000000000000000000043681b078180000000000000000000) :=
(br 115
(k 6 15 0xcb1561dc6a87b10621c338b911e1a269833c9b1962e44a87714e29434c669561a63f9760d133469946176294408b913a5b8bf)
closed_24_14)

set_option maxHeartbeats 8000000 in
private theorem closed_24_16 : ClosedState 24 238 (0x100000000000000000000001000000, 0x20000000000000000000000043681b078100000000000000000000) :=
(br 79
(k 7 20 0xee21c268933343c8831b225c7282046599a34c4b8d106599a394ab0e65f8668c539c344a30bf1ce334629aa17634c4588311e0bb21c3c99625ca50bb17e1cc3c8d11b232c364830bf1a25297a1ce294418911aa394a70e719a2fcb905d89d1aa5e8cd17e26c408891a67585e86997e344528a71ca2e4ad)
closed_24_15)

set_option maxHeartbeats 8000000 in
private theorem closed_24_17 : ClosedState 24 238 (0x100000000000000000000001000000, 0x20000000000000000000000043681a078100000000000000000000) :=
(br 96
(k 7 16 0x274728a3314758558fe1bc548d11ce1a239c72839cd11ca3ac4990618c3b834c5197e628698c51ce344a92940da2b43e8ab18a7388312e2e4728eb19e5382fc548d3204318bb1a21a419e3145f8bb2047286924c3b9361ce6c8758cf0a726c358831ca364bd)
closed_24_16)

set_option maxHeartbeats 8000000 in
private theorem closed_24_18 : ClosedState 24 238 (0x100000000000000000000001000000, 0x200000000000000000000000436818078100000000000000000000) :=
(br 97
(k 7 18 0x1b21ca39c628a71061f4a90d50ab11633c4d97a3148906c94e1b2548eb156314738d3204394bb03c97a2049f0e51d618a4087f12e39c6590a0cf3946988b0bd1ce33cbb1d64c8688c52441ce698eb10a2442f4e52b41b26a8a91ce33c728cb0a7314950e72dc2f46c8d31ce1dcc1)
closed_24_17)

set_option maxHeartbeats 8000000 in
private theorem closed_24_19 : ClosedState 24 238 (0x100000000000000000000001000000, 0x200000000000000000000000436810078100000000000000000000) :=
(br 99
(k 6 18 0x314668951062fcab05f9325c85592217e354ad0c5274608bb0e719633439c9d0ca24c678759aa12ca90ad23c11e758711222e45d94e10a2ec678e71ca304c316e18a274438510ea2ec618ad1ce3348b)
closed_24_18)

set_option maxHeartbeats 8000000 in
private theorem closed_24_20 : ClosedState 24 238 (0x100000000000000000000001000000, 0x200000000000000000000000416810078100000000000000000000) :=
(br 113
(k 7 19 0x31c7286a93a17a3c86398619639c6a8bd1f431c5c8bb1aa408728c72244586388319625c8507398e394ad14a344518294e515a2e4a90d515639c5687f0d52a4688c324467826c5e9862fc628b914a344c10ad1a233c4b8d514a26c93)
closed_24_19)

set_option maxHeartbeats 8000000 in
private theorem closed_24_21 : ClosedState 24 238 (0x100000000000000000000001000000, 0x200000000000000000000000416810078000000000000000000000) :=
(br 80
(k 8 19 0xbf1a226cd512a1bc24c6c8c712a2e42fce70de408698cd1721bc7389514434c4d8548d1304458bb11e2e85f8d50bf2b4608d11724f88305d99a3946c8d30e63ac6388312a17633c699724c82e4548e731c4d8d51a27182047297e23c6c8831aa1a234ccf0773047194a19e224458d917631c6a8e529c1d43f8631a22944a8e31ca3044f86794e5e8568738a317e4088314e1bc5e86a8bd254c30bd19e1dc4a8eb09b1b24e839cd90ee33ca518631cb7)
closed_24_20)

set_option maxHeartbeats 8000000 in
private theorem closed_24_22 : ClosedState 24 238 (0x100000000000000000000001000000, 0x200000000000000000000000416800078000000000000000000000) :=
(br 100
(k 7 21 0xd10c71ca4a84798a2146a85d15618e4e8e709d33416e49885196314558b91ce4c89b0b91ce5e86a89d16e39c6689b0e52f4a10c71323344b8d117a758758c71ce3348b0689ca3ac5d94a1a2314538c72b42ec729860568491222ec7289e18c6394e30c7586d13a334c1)
closed_24_21)

set_option maxHeartbeats 8000000 in
private theorem closed_24_23 : ClosedState 24 238 (0x80000000000000000000001000000, 0x20000000000000000000000053680003bc80000000000000000000) :=
(br 81
(k 7 20 0x2042a8650f22e4478c31920c315a5e86d0c623c448104319a66484d0cd22ccf19615a2846787b1363ace506499e1ec6f8b90ee5f8394bd2dc33c448cd11a32c5f85e8fe1d63088f34428432ce5172334688bf0ee608284b916e334608ad2740d620cbd18237c3b8bf1725d8d5)
(k 8 23 0x264489962f46f88f18e1cc418c91422e47585688112a30c758658c92644d830cad1aa3aca133c1861e4d309e19c438c91be15a2446688716a3ac154699366384d99e32c21c479ca4481dc659923046f88910e1821bc6f8d52840730f61dcd31966389b2dc618991ca3a86481745c86134c2545096e324bd0cb17a3247589b3940b44889b2d47f0b919a33c6a8bd0eb0f23949b0ee31c334638e51be33c3b8b92843045c89919e31c9109b2d4bb02e4cb1864b8df0eb16a4d87f0b5284608bd0b921c26c6597631cc50568df16e1ec618972f4658618cb3146a8cf0d52ec668658bb19e25c508ad0fe314b522c2b4638c91ca2845b85697a1d62f464936314394c32fc1be5085d87b0ee4c832ccd1be394ad02249132cb50bb17e2f4c10bb1962dc5a8ad3ac18a399aa18e2845e8759be4186589518631430cbd16e5c93a13231c698758bf284264871221964e823cb726c2dc6a916314d1))

set_option maxHeartbeats 8000000 in
private theorem closed_24_24 : ClosedState 24 238 (0x80000000000000000000001000000, 0x20000000000000000000000053680003b880000000000000000000) :=
(br 82
(k 7 21 0x698bf0248911161b43c9a63447588317e5e8e508f1ca37c5f8b71122eca30bb15a6585d8bf1ca5a8658b51764e86789d19634cb906992a204728b917a20c344a313a1dc6f8c730434c448cf15a2fc4e8b93542b411232c4c95a3a8b517218e609921962ecc5)
closed_24_23)

set_option maxHeartbeats 8000000 in
private theorem closed_24_25 : ClosedState 24 238 (0x80000000000000000000001000000, 0x20000000000000000000000053680003b080000000000000000000) :=
(br 83
(k 7 18 0x891860ea144448cf0cb18633cc92542dcd10c11461e4618ad1aa5e83acbd0c6204608d52e434c3441c8790f4388b91920cc678d510222ca107592a21c678bd172274a506691618c5e8831862843c8a31725d86a8cb1a23046498a1922843344e88d17a4488f05e9822848114a1865689b079136488b71d67285d86a9d626c4a8b719a2442eca11ca32cdf)
closed_24_24)

set_option maxHeartbeats 8000000 in
private theorem closed_24_26 : ClosedState 24 238 (0x80000000000000000000001000000, 0x200000000000000000000000536800039080000000000000000000) :=
(br 85
(k 7 18 0x4586f8951aa34ceb053986354699421a633c728a71be1a45f8912041d6568df17e41814c478712f4628eb1aa4483349132c1fc678e5112354a3031c5d9a65e88318a5285e8bb1421a6528eb1aa2fc628df3042246989114a0eb1cc6992a2fc334830bf17a519a21aa34c3b8ad186304408658c11766293219e3445287f1ca2ec608eb132314b5)
closed_24_25)

set_option maxHeartbeats 8000000 in
private theorem closed_24_27 : ClosedState 24 238 (0x80000000000000000000001000000, 0x200000000000000000000000534800039080000000000000000000) :=
(br 109
(k 7 16 0x648b929c2dc6f8d5284638728639022eca501597a294658d528c37c728c706f9162149b14e1ca3ac8f172196518d52b431c31cbd1d61e4658c52ac3ac3c8cb17e314d106a8bb2f45f8cb18a2e43145c9ca31c2e4519023449108f16e344698a710a2845c8ab1221722dcd51be394950394a32f4688cb1aa18c628538bf1965c8c70b91aa5693a19234c558eb13a204518b71a235497)
closed_24_26)

set_option maxHeartbeats 8000000 in
private theorem closed_24_28 : ClosedState 24 238 (0x80000000000000000000001000000, 0x200000000000000000000000534800039000000000000000000000) :=
(br 79
(k 7 19 0xea2643f8c71926984c95620434cb5176608264408db2ac4e8bb12a20c6499618e36c3c8c92fc0fe2ecc10d1192658db2942fc6d8668db16a5d8a717a5c8688b914a2ec344bf182518688bd14a1ca3449911632429cb931432c758c917236cd50bb0b220c51899112274638b51a636c728264bb314df)
closed_24_27)

set_option maxHeartbeats 8000000 in
private theorem closed_24_29 : ClosedState 24 238 (0x80000000000000000000001000000, 0x200000000000000000000000534800038000000000000000000000) :=
(br 84
(k 8 24 0x32c438d115613c6991a17c3f8728cb2b4192394ad0de344c10cb11e234618fa1ca324bf0e50db12e324758b92b46097a1d6394308ad17a34c9905e8c93044c8db0c11926585e9721b65f93e0eb2b460823ce532c32cb93141862345e94e1dc5c8c51a221c4086087b17220c7293e1323443a8bd2ac12e2b88f172344a308d224cd07f1922fc32c559ca2f4628eb1b6528538cb18a22c5585593e294d505c9ca224758c511e21c224a30ee36c3149f0db196539be0d123c3d86310e1dc4b89f17e22c5e8eb0bf314648611b65a8608d11862ac36ccb0bd1924f88317e17a628608530bd1ec648eb1b65298e0c30e620c5c85932c2fc6889f0ee1bc9911a3542e4538d510e27cdf0eb29430c4389713e2fc4597a1963145289717a6d8658c331c9d)
closed_24_28)

set_option maxHeartbeats 8000000 in
private theorem closed_24_30 : ClosedState 24 238 (0x40000000000000000000001000000, 0x2000000000000000000000007968481b8504000000000000000000) :=
(br 95
(k 7 23 0x18a09d192658df0f21d4388e318a204c30c31023e8324659864287196a0cb1be558b518a33c9112e19e3049b0851ec2744485b09a18c3c8df1921c4930cf2ec3246093e16a27c268790e22ec6f8c93540df38c6c8e22046a871996324bd)
(k 8 22 0x4384d8e30ee354b517a2ec518ad02ecc50c51cc4f9920c132c68986378628618c90ee224688bb11e2f46909b11a24c478bb15430c4c88d1126f8ad1aa17a19e6490e1361862643d996186304d115a3544111c314344718718d233c38c6f30c0e3314608cf13e6490e04c96a718d519e3049b029cc91862b46a9962f44116c29c7185d89b17a33c618c51c65a8fa0d10ee2d4678bb11219e4688114e27c33cad30c438c90c9364830d119214e3445689d0f6618618a71963e86189f1a2448c509f0fa3545697a33c91029cc11966188f13e0a330c7186b182628871360d930c438b513e5e8cf1aa2b46892e030c2b32c6098a0c9186234cb18a4481243a8e332c590fa33c1c66494619e5682a4cb18233cd50851265d8618d513633c5d8ad37cab))

set_option maxHeartbeats 8000000 in
private theorem closed_24_31 : ClosedState 24 238 (0x40000000000000000000001000000, 0x2000000000000000000000007960481b8504000000000000000000) :=
(br 107
(k 6 17 0x2d45f8bb30c718d50d924c378d10e329c4887195a2ac2fc5a8ad1a24f84f8a72f417a5389d1462b45584717e32c850cb17624c5589d19e34487)
closed_24_30)

set_option maxHeartbeats 8000000 in
private theorem closed_24_32 : ClosedState 24 238 (0x40000000000000000000001000000, 0x2000000000000000000000007960481b8500000000000000000000) :=
(br 74
(k 6 12 0x1962b4478d11aa1566b8196618730a6548c11aa2ec6b89f2fc2a44f8810e22ec628870cb30c4886590a344c9)
closed_24_31)

set_option maxHeartbeats 8000000 in
private theorem closed_24_33 : ClosedState 24 238 (0x40000000000000000000001000000, 0x2000000000000000000000007960481b8400000000000000000000) :=
(br 80
(k 6 13 0x17e35c304ab0d51c64f89915a37c5d8c51a213229c628871be17e29c6f93e344304830df18a5d99217e2b4628c933c18a2746f0fa25c6a8bf102324bd)
closed_24_32)

set_option maxHeartbeats 8000000 in
private theorem closed_24_34 : ClosedState 24 238 (0x40000000000000000000001000000, 0x2000000000000000000000007960481b8000000000000000000000) :=
(br 82
(k 7 17 0x32c3b8991aa678d10cf2240ea3446786132c950ab364344559ae0b532c6c8df29c3245f86a8fa0bc6b9c61be38c9f17a1362ac4c8830e62f46f855992344679421421dc4d8990df1ec5e89f1aa5d8718cb17a1844c8df0df2ecad)
closed_24_33)

set_option maxHeartbeats 8000000 in
private theorem closed_24_35 : ClosedState 24 238 (0x40000000000000000000001000000, 0x2000000000000000000000007960081b8000000000000000000000) :=
(br 102
(k 6 12 0x658d71322f444825ccb132324608cf30c30c508ad19e418619a20cb13233cc314a2f4508d126c32c5f8d7192498e3)
closed_24_34)

set_option maxHeartbeats 8000000 in
private theorem closed_24_36 : ClosedState 24 238 (0x40000000000000000000001000000, 0x2000000000000000000000007960080b8000000000000000000000) :=
(br 92
(k 7 16 0x6b8d50b22ac648cd0bf156719260ab35c648649c60e32ac648632046a86b86f2648504f9aa35c5186319a32435c9916a1925d89d2842847185f11e628508c10bb1463b89d1a227ca50a51566c837c568c913225c6b8d6284bd)
closed_24_35)

set_option maxHeartbeats 8000000 in
private theorem closed_24_37 : ClosedState 24 238 (0x40000000000000000000001000000, 0x2000000000000000000000007940080b8000000000000000000000) :=
(br 109
(k 7 17 0x19a618c50a71c635ca90568ab32c428d720438c538bb27c6c8df0d719a30c678c508d1ae549220cd1ae608bb18a50818a558a932c6f85f13e28c5087b19e3549b06f94235c608a31b2354718971363345494a19a30c950d71462146a88f176314b904e9963546088f18a2e4518ad14a14e35c5c942364bd)
closed_24_36)

set_option maxHeartbeats 8000000 in
private theorem closed_24_38 : ClosedState 24 238 (0x40000000000000000000001000000, 0x2000000000000000000000007900080b8000000000000000000000) :=
(br 110
(k 5 11 0xd919e28c688df1c61be38cc906b95628c498cd1823446c97213606e324c116a1ec7197e1ae2fcbd)
closed_24_37)

set_option maxHeartbeats 8000000 in
private theorem closed_24_39 : ClosedState 24 238 (0x40000000000000000000001000000, 0x2000000000000000000000007900080a8000000000000000000000) :=
(br 88
(k 7 17 0x364a333c6a86b9c61ae2f4528cd16a354a11361ae324528e315a374bb0a736c0dd3446a942214568bd1c636cdf04792637c5086f9462f44b8e30df2643f8cd1ba3646d9721aa1825a8df2fc26c5a8dd1922fc718b914e2b4c5)
closed_24_38)

set_option maxHeartbeats 8000000 in
private theorem closed_24_40 : ClosedState 24 238 (0x40000000000000000000001000000, 0x200000000000000000000000790008088000000000000000000000) :=
(br 89
(k 8 23 0xcb33c3b8658751923f8324cb25c1a26590e2e4304689ae07f30c648cd11e33c8d0cb1822ac5c86590a3e8bf1ba0c33049f0c310a2ac6e8710ab2a41fc9d0a66d89b06b8d119e6594a19e19e4d84792a2243e8a513e37413a618dd35c5c9321a22e44f86797e14c6d9461822fc6d9620d720c5c86914a1c44d8bf13e1f46d8dd2ec35c658cd11a3245d8dd1362fc6d97a1b614a1f4518832a433c8911a2ec5f8bd1723746b86e8d7264374b137c1862e4931b22f44f86f8c12144b86091e12e2346c8dd2641ba4c8a92c436ca306e97a2146d8d9294e3)
closed_24_39)

set_option maxHeartbeats 8000000 in
private theorem closed_24_41 : ClosedState 24 238 (0x40000000000000000000001000000, 0x200000000000000000000000790000088000000000000000000000) :=
(br 99
(k 7 18 0x19a324718d70c914a3346e8cb34429c6e8bf102344719360670e238c4294e1c64d88315a2eca11721ba36c5598a0d5192508cd1ba0b93249310632c2b4e32641aa334a10e3196448bd17e374304718fa1924a89918a18a374ad2341766a8ad18220c6d8c52c436c6e8c533c2c44687d1362ac678e32cc10a5682b483102324b917a2ccc3)
closed_24_40)

set_option maxHeartbeats 8000000 in
private theorem closed_24_42 : ClosedState 24 238 (0x20000000000000000000001000000, 0x2000000000000000000000005d6000079400000000000000000000) :=
(br 86
(k 7 25 0xc70870ea3145d89d18e2044987b2fc4d85b1a233c3445e8cb2ac1d61746597a2dc830c71d66b8458c713623c31c5b93a33cc90bf0b62444d87d1be3445e88319233ca10df11e2146b94619234435c5f9d60872fc5e8eb3641a2758bf1ae518df27c364d50c91b21f46a94e05e98e3ac8b1a2154648931561d6324890c727c5386597618e6b8d50a718e4e9721362e4758bf1be314c1)
(k 8 20 0xc118e34c758cf0639921e46c8df1d6079314378830fe37cbb1a64d82dc6286f17e3acbd07d18a4285b9be1be6a835c5f96e6c8d12741821ac328cf1aa3649d10e2645f8d3106498348d91962fc3e86d13220c488d11aa4b8758df1221d6468bf1761aa4e81aa21c8937c7597a13a3144b9b255835c5d8cb16e1ac639322ac648bf0971563547d0bb19225cc50551a230c628d519235c5b8eb2f435c758c917625c37cc71a24e9720eb32c6a83c8d718e6f8d90cb1b26286f9a619634c6f822ccb2e4bb0759965f93e0c91321bc5e85e90630c5d982354354b90b913a1864888f1362ec698d1126364df2841d63644c89b1a60e22ecbf0bf284c51022446f81322dcbf1566c8df1a22144d8bb2742fc338a11a20fa5588f12226c5d8df16e5e85b85f98a34c478650ea25cc11aa5186489d1d61f43544f8c913a5c8648bb28c354519421aa31c6f98211a24c4f8ab364a7))

set_option maxHeartbeats 8000000 in
private theorem closed_24_43 : ClosedState 24 238 (0x20000000000000000000001000000, 0x2000000000000000000000005c6000079400000000000000000000) :=
(br 112
(k 6 12 0x33c990c51764e8a117e142364418a716e5686a8c10c12b4850bb1822b43045d9022ac304931064684f8a11862fc679221d62ec6b9721862ec5f86096e5e8d1)
closed_24_42)

set_option maxHeartbeats 8000000 in
private theorem closed_24_44 : ClosedState 24 238 (0x20000000000000000000001000000, 0x2000000000000000000000005c6000079000000000000000000000) :=
(br 82
(k 8 21 0x31c871be1d62dc6c8ab1be568d50314c124c65824cc11962dc3692e1e424c9d15637c7597e1822b45f9221aa34c3a8a70c131cc90d91be34c3a8364cb1aa628350d32fc9f03f89b304568830bf2442b4c91a22144f8ab14e1ec6a8df0c913e5c94208713e3243688b1d66289b1a21a6344b71be354a30ad0eb1025187b122344638ab1be6b85689119626c6f8b71a216e35c4489b1942dc6b9061b24f86c9561be2fc558eb2e460837c791825097a146354568c106b90a5b89f1a22f4e1)
closed_24_43)

set_option maxHeartbeats 8000000 in
private theorem closed_24_45 : ClosedState 24 238 (0x20000000000000000000001000000, 0x2000000000000000000000005c6000078000000000000000000000) :=
(br 84
(k 7 21 0x1963549f10629c6787589711a274538a118631cc90ce1a633c9104198e29c678d51225686488317a3143147595a30cc1017cd33145e8d528c1aa6589d18220c3b8bd2dc3545b8c518e324d90c516e0fc2f89d1061924f94a17a354488cf10e234568b71d66f8568c110e31c628d51a65c8418c11462443389f1b2708d7)
closed_24_44)

set_option maxHeartbeats 8000000 in
private theorem closed_24_46 : ClosedState 24 238 (0x20000000000000000000001000000, 0x2000000000000000000000005c6000068000000000000000000000) :=
(br 88
(k 7 18 0x628b711a2142f8cf14226428c6588d11e24c4f8a712e19e4c9d614a2b4d905b8a115a344d91d64e84e8a510632c498ad0eb3145386792e608658c91b222c6989f2ec3ac5d98614a27c3385f13a20c538d72a43846187597e35cbd0ad1a22e42e47590a1963e8b70ee1d6538a51b21a25082dcbf1a24e85b9862a4df)
closed_24_45)

set_option maxHeartbeats 8000000 in
private theorem closed_24_47 : ClosedState 24 238 (0x20000000000000000000001000000, 0x2000000000000000000000005c6000048000000000000000000000) :=
(br 89
(k 7 20 0x6098a244678670df16e33cbd0df1d633c8507598a37c548891a233c5088516234c7088128c2fc468d10ba28c5085f9623ac7094a35437c37c9915624c31c7588d16252897146354d70699ae1be588bd1825c8354629b224c758df0d91aa37ca51724f8384d914218a354bd10a17cbb)
closed_24_46)

set_option maxHeartbeats 8000000 in
private theorem closed_24_48 : ClosedState 24 238 (0x20000000000000000000001000000, 0x2000000000000000000000005c6000008000000000000000000000) :=
(br 90
(k 8 21 0x8d1aa3046388509b11222c2d8ab1aa29c6991e33c2dc4c8c50fa3543f8b91c22ac3646388f0fa538cf2b431c6a8d3085324558cf2441a23146496e30c4586499e19c638f215631c618d519e3acdf1661a623c258c30a12442845393637cbb0b712234c1b25b8fa3845d87094e37cb10830791c25b8a11562c4688cf1d618e33cc92f434c3e8eb11625c508608f630c3a8910ce182418488e12b434c708c32e45d8df0b72f4bf06a9922cc758508d32fc708708a12c4a5)
closed_24_47)

set_option maxHeartbeats 8000000 in
private theorem closed_24_49 : ClosedState 24 238 (0x20000000000000000000001000000, 0x2000000000000000000000005c2000008000000000000000000000) :=
(br 110
(k 7 18 0xd65c8cb14a1e4628b716a2c4648ad1662f41e45889f18a3244989736434c6f8b11722cc5e9420c93646f877136214698648bd1365b8ad1c2354284678bd2cca30911723646288b0ad2d42dc588b51164b8c32fc1622e46a8cb15a6f8d9156384a7)
closed_24_48)

set_option maxHeartbeats 8000000 in
private theorem closed_24_50 : ClosedState 24 238 (0x10000000000000000000001000000, 0x2000000000000000000000005e6904038180000000000000000000) :=
(br 84
(k 6 16 0x354668df0d519a324a70d31be4d834ccf11a1cc4387f1d637cad0eb1a6234648c119a5f8bd0cf14e1be568bd2743246a8cd17a6c83343d88d33c438df17e2f4ab0a717e5a8678eb15a2fc5e86794e274b9)
(k 8 21 0x952ac758309320ad3044f0b91964286f8ea34c304668bf0ee2ac970bf1aa34c6691606f8c111e1844997211620cad2143a8a316e32cbb0ab1323346a86a88f2b43b8678d318628c973642dc4b89317e254b50428c308311a3683087517e37c951166786f9b219e37c5f9564d81aa5b8364cd30c951021d434c458a31b22046f95a2ec6486c97215a25c3d8d51a65a94e19629c6a8631261866c87b19e4882143c8b919625c438eb0831926699e0ad1dc1d8b91961961dc608cd204bb05689b1926f88712628c608d51a625c5a8bb1d66c84283307733c33ccb1261ec7529409b10a5699e3543ac254398c91361dc4388b33c518d529c6f8a51720771022e4458cb33cbb0bb2d49d0559763544b8558ad16e26c4286592e3346a94e14e2ecc30429be30c658b72e418232c478bb30c7587b12237c438c91724e86a96a2fcbd))

set_option maxHeartbeats 8000000 in
private theorem closed_24_51 : ClosedState 24 238 (0x10000000000000000000001000000, 0x2000000000000000000000005e6904018180000000000000000000) :=
(br 89
(k 5 11 0xab05f9aa2946f9262f44e8bb0df1a63643e86c92a2fc6a89d1726782fcd516e33cc3)
closed_24_50)

set_option maxHeartbeats 8000000 in
private theorem closed_24_52 : ClosedState 24 238 (0x10000000000000000000001000000, 0x2000000000000000000000005e6904018100000000000000000000) :=
(br 79
(k 6 12 0x698c90b515a32c378ab15237cd50a915a3645d8d3186538648bb16a5286589d0eb1a64a8a50d913632cc3095164568568d5152324a72f42ecbf)
closed_24_51)

set_option maxHeartbeats 8000000 in
private theorem closed_24_53 : ClosedState 24 238 (0x10000000000000000000001000000, 0x2000000000000000000000005e6904018000000000000000000000) :=
(br 80
(k 7 17 0x32425c4a8ab1161e46c8c91866786487315616e5f9520bf354528911a63246f8a32cc37c678c31aa2fcb908f1463246f8b927437c5b87f17e5a8354c30df2e45286796e1aa37cab16a53830c5494e2e4418ad1922dc5f8d31d65e86a8a71522ac648ad17e2f49f)
closed_24_52)

set_option maxHeartbeats 8000000 in
private theorem closed_24_54 : ClosedState 24 238 (0x10000000000000000000001000000, 0x2000000000000000000000005e6900018000000000000000000000) :=
(br 98
(k 7 20 0x658658cf176428d50771aa09d29c5b9864a8618cf1764888d0c31b22ec990bb16e4d8bf09918633c348d51b25686c89d1765985b8c91b22645389d1762ccb5059926204568b50b51365b85992e32c678d50bf17633c991b26086c8650c109e194bb13629c6493e0a71aa658b31362ec2546488727c5b84c8c91365694a19233cb90d517e2ec5b8cb2f419e24ceb1162fc264b517a27c5c8c90d5364a1)
closed_24_53)

set_option maxHeartbeats 8000000 in
private theorem closed_24_55 : ClosedState 24 238 (0x10000000000000000000001000000, 0x2000000000000000000000005e6900008000000000000000000000) :=
(br 88
(k 7 17 0xc319e08f13630ccf1be2dc6a95a1d637c4a86509335433cad0e61b25294e27c254b50df16e16e698678d929430cb513e3aca10eb17627c6f86794230cb30df17621c668c314e5e82543990a2f4498699422ec3549f15a1d66197e1862f44a8d51662945a88717e27cc506f9b230c6a8ad17a27433cbb07a21c1326f97e314b9)
closed_24_54)

set_option maxHeartbeats 8000000 in
private theorem closed_24_56 : ClosedState 24 238 (0x10000000000000000000001000000, 0x2000000000000000000000005e6800008000000000000000000000) :=
(br 104
(k 6 19 0x1722ec4283c9522c44e89b0bb1d4df1a61aa568a505c8b137c698a519230c950df27c2fc6794207537c6988514a354bd06f9261c441895172274588a52d4668c5)
closed_24_55)

set_option maxHeartbeats 8000000 in
private theorem closed_24_57 : ClosedState 24 238 (0x10000000000000000000001000000, 0x2000000000000000000000005e6000008000000000000000000000) :=
(br 107
(k 7 16 0x214658d90d918a4585b8ad2443146a92615a2d45c8b72543449f0c51725085a8bb12630c428b92743046c99e1062345186095a24c298364c515a2d49f0f6344a505c90213c6189f1162546794e0bf1966f9560a1364678b71722546884a9a629c629621b22e45088b0d92d4558bf1aa34497)
closed_24_56)

set_option maxHeartbeats 8000000 in
private theorem closed_24_58 : ClosedState 24 238 (0x10000000000000000000001000000, 0x2000000000000000000000005e4000008000000000000000000000) :=
(br 109
(k 7 25 0x488bd23c428650e62fc4089719e314468c91b212e2cca90df0df2dc5e94208f3645e8bf10237cad0a30c937c6c86c92e0c51e4810b72a4a50c318a2f4518a929c5c83f8a30cb1461dc790ad1be458970df29cab0b317a2b4398950aa2145186d122314548a5172588478bd18a1be5386f94a2cc588b92741a62c4689be4f8d7)
closed_24_57)

set_option maxHeartbeats 8000000 in
private theorem closed_24_59 : ClosedState 24 238 (0x10000000000000000000001000000, 0x2000000000000000000000005e0000008000000000000000000000) :=
(br 110
(k 6 15 0x28c2dcad1a226c558c91ae1ae6087589d1a21d4608c92cc33c6b8b31b6324c50559963246293e19e2dc6b8db2c42ac698db2d41b6698eb1623045b8c52f43acb9)
closed_24_58)

set_option maxHeartbeats 8000000 in
private theorem closed_24_60 : ClosedState 24 238 (0x10000000000000000000001000000, 0x2000000000000000000000005e0000000000000000000000000000) :=
(br 87
(k 0 0 0x0)
closed_24_59)

set_option maxHeartbeats 8000000 in
private theorem closed_24_61 : ClosedState 24 238 (0x8000010000000000000001000000, 0x2000000000000000000000005f2000008000000000000000000000) :=
(br 84
(k 5 11 0x5f8dd0c91a23546e87d1e42cc658c32743446e96e1ba354a717a19630ccd)
(k 8 25 0x12c5f8c907e2cc468628b21f46a8698bf1761fc3d8b72947585d8658eb2fc2e47591a34c2fc6298623c5b92a1a66881924598a1925287511a30c3b8d516e518204759964d85d8bd0d61ec758324b930c3446488d28c6a8b30b31aa4d9420a314a2cc759722543e8d514217e324d116e4e82f4c31a618c528b71421dc30cc51a21a25189b0a1274ad04a8c918a658771a21723aca11662442ccd30629925693e0c718a6584890a186344a10872f4cd06a9721743b8750bf1864a86a98e136284638793144f82fcbd18a568509a20be6693216e204478bd11a32c4a8c714a354648598d5284324a313227c344ad36419c658b30cb2942b8b70b72842ccc51a218a19c758d11b24f8628b32641863a8b72b41f4508a50ae17c358c52546a9ba18a324688b713e26c508990d52ec6e96a1a212a344cb065916344a30d123c34cd518e196758b50d52f4a7))

set_option maxHeartbeats 8000000 in
private theorem closed_24_62 : ClosedState 24 238 (0x8000000000000000000001000000, 0x2000000000000000000000005f300001d9c0000000000000000000) :=
(br 110
(k 5 14 0xb30b91924c8eb1a216e4d8a315619e4884c8552d432c5a8c519a2346b8d31d6294448d519e28c95)
(k 8 23 0x678bf18e1745d87f11e5e89318a0b92ecd51ae334a518617a1261765e8cb19a35ca51864a85986199621c6b8b717233c911a21962346a8710e62fc3b87510634c678bb3241966288f10233c3443448f0b921c32cc52f43146798616e30cd70bd1ae33cb3176354a305f8d5314478648d30d22f46b9761264083145d972618cf02e48b28c668d7344061916428bd2e4c70518bb2e45f8c311e21c6a8d73ac2ec618b90ee31cb50cf08317e618d71263acb326432c32c4286317e24c324cf314324c71863343ac669660a518e2fc6198a334b709518e5a8314c90cf17e5b8a30fe2443acb512a334479a24d82e44384d1aa1946985c8d511e21c3a9122ecbd126334678c705c97a24c658c70650ba134318752441aa488fe1962f46396a0c724c99099334679a217a23c3f8bb18633c5c8993ac1aa24cb31960b518e3c8553449b0658bd344528cf18635c6a8bb28cab))

set_option maxHeartbeats 8000000 in
private theorem closed_24_63 : ClosedState 24 238 (0x8000000000000000000001000000, 0x2000000000000000000000005f300001d980000000000000000000) :=
(br 78
(k 7 18 0x6789b324690d62fc5e82f4678750ee348271ba518d116617a1ac498a619231c5190216a314124459222046487518e28c679860b916a5e8eb08b18a5f87518e3744d8931a24a8688a517a3ac599aa0d51865e89b18e10617c2b86f18e2fc4c9a233c354a314a12228cdd2ac0ee374b31921d66288711e31c4a9ae18a17a33c3b99231c1d6648912e43e863986254b7)
closed_24_62)

set_option maxHeartbeats 8000000 in
private theorem closed_24_64 : ClosedState 24 238 (0x8000000000000000000001000000, 0x2000000000000000000000005f200001d980000000000000000000) :=
(br 108
(k 7 25 0x1ae30c648dd0b91ba2a8d119e3540f87f22c1861c42897e33c688dd1961e43d8408c918a2246e9ae20c2dc648cf10235c871aa4e82dc518712744487b19e3446e8d524c3746b92a33463830c9d1663546e89526c35c6888918e26c4a8cf19a374990c91ba1ba658cd0c509620c4a8dd196488d51365286e8b90ee31c6a8a523418a518bd19a31c4d8b323c254598bf17a224488b913a2941d4a30b90cb07e28c2084911e19cd121cab)
closed_24_63)

set_option maxHeartbeats 8000000 in
private theorem closed_24_65 : ClosedState 24 238 (0x8000000000000000000001000000, 0x2000000000000000000000005f200001d900000000000000000000) :=
(br 79
(k 7 18 0x648910dd2ec4c832c619161d44c8d3176518791a20688bb324cb2e430ccd0b93541726587f1a62ec6a9561a62246b85917624cb30dd14a3546b8ab1662e4b50851263546b8a316616a558bb3ac37432cb90d626c4982e48b28c418618a518a2e4419662acd9)
closed_24_64)

set_option maxHeartbeats 8000000 in
private theorem closed_24_66 : ClosedState 24 238 (0x8000000000000000000001000000, 0x2000000000000000000000005f200001d800000000000000000000) :=
(br 80
(k 7 20 0x6c8c71721ba5d86e9a21ae3545c8d91365582ecb91ae1644989b19a6186b8811721fc6e8d31122ecb30d11723249d0ab1a22ec598d528c3145c8c313e3445d9d60c535c688dd17231c4a82e481126344c907d2ec6986294a5b81a62f9a22243787b172354358b30d530c344d70d12dc4685c98e294344c919a5e85c8c51ae2f44d8890fe37424cd10c52ecb5)
closed_24_65)

set_option maxHeartbeats 8000000 in
private theorem closed_24_67 : ClosedState 24 238 (0x8000000000000000000001000000, 0x2000000000000000000000005f200001d000000000000000000000) :=
(br 83
(k 7 17 0x1a24283449524c1e46e96a2446685d9a615631c408731a633c759961722946e8690d62646a8c712a4e85a8dd35c13a354d1172648688bb1ae24c698688b91766489d2842ec528669ba3ac4a89d2dc3445c8bb28c2e4418cd1ae25432c669461765085c9561925a8518752dc6a97a0cb2ac4c86b9061dc2ac6b93e0558ce6e8c924c4d8a30d72dcd9)
closed_24_66)

set_option maxHeartbeats 8000000 in
private theorem closed_24_68 : ClosedState 24 238 (0x8000000000000000000001000000, 0x2000000000000000000000005f200001c000000000000000000000) :=
(br 84
(k 7 20 0x30c33c5c8658c31e44e92a0dd1e4a31aa1724386e8d110e488628d919630c518a527c2e45986a8f2274a10dd0b62444389f0d620c498a11aa30c758d132428c658c9132538648b91b2274758751861ba598a52dc32c4f8d514229c6499a10e324628eb14e2846a8910cb3345b97a13a2143d8791d62d4598c514a1862d4628b71d65e8c919a5f8d7)
closed_24_67)

set_option maxHeartbeats 8000000 in
private theorem closed_24_69 : ClosedState 24 238 (0x200000000000000000000001000000, 0x2000000000000000000000005f8830388200000000000000000000) :=
(br 98
(k 6 13 0xa71ba6a8408a90c62c4498c32b44e85588d19a2c4498bd1a633ca10cd19e528688d515a6086a8bd1663348705887514e2a42c8dd1b26a85998231c95)
(k 8 22 0x16a6e8374bd14218c4688f0f62d4b11a204f966374699aa30456926126344cd0d5152264354c70dd15a334931a65581a4bd1521ba5988f0608d3354870d62c47f06a98e2ac3c8cd29c3043b85e8c72542f4a10bd18e23c3a90a0c72b4810bd23431ca514e6d81f44f88d1423443a8ad3546d86a86b15a1e4589ba1ba36ca50d11ba29ccd2240ad24cd51062cc2b46a89315231c790d51ba35831cd5224374b10c71624c87f0688933343c8b11b6539860b11a621cad0dd162608cd08508615c668bd2ac6186d8fe5f82fc688b514a2f4588a7304cf0ab1b62642a4608dd1662c4d50ad16230cbf19e1aa5284294e1b633c5f97a0d110e2fc528cf1b60699a4e83745a8d111e3345895a3540bd27c4a8cd09a6a9661aa448568d519e4c85994a29cd9))

set_option maxHeartbeats 8000000 in
private theorem closed_24_70 : ClosedState 24 238 (0x200000000000000000000001000000, 0x2000000000000000000000005f8830388000000000000000000000) :=
(br 81
(k 7 19 0x5886899a0568fe5e8b119a6e836c3b9ba344b304a99e2b4688dd0dd1a2528771021b2374689565f85f8cf1a2214c3034cbd19a6e8d10fa30c344bf27c2c426c6897a2b4558c30bd364c50bd1261bc418d11a62c42087d11230466866986364408991ba538d5)
closed_24_69)

set_option maxHeartbeats 8000000 in
private theorem closed_24_71 : ClosedState 24 238 (0x200000000000000000000001000000, 0x2000000000000000000000005f8830308000000000000000000000) :=
(br 91
(k 7 19 0xdd18a428a11a63543a85f8cd21c3343a8d31e45686685311a30c6989b12e2b4db0cf17e264618d51ba5188b06a94218a4289916a2b4950598c52045685705f81a368568d51fc1aa3f86d0ae1ec4509d1426789936431430cb312a28c698cf24c33c6a8dd1b65385f8b31b6036c432740d364679521aa3144389519e36cc7)
closed_24_70)

set_option maxHeartbeats 8000000 in
private theorem closed_24_72 : ClosedState 24 238 (0x200000000000000000000001000000, 0x2000000000000000000000005f8830208000000000000000000000) :=
(br 92
(k 6 22 0x6e8d113e31c628a71b225419e2b44489d0a21a4db0ce29c6c88316a34c628dd2945885b9463343145395612e27c3588318e36c678a72f4254688a70b7334608689462d499)
closed_24_71)

set_option maxHeartbeats 8000000 in
private theorem closed_24_73 : ClosedState 24 238 (0x200000000000000000000001000000, 0x2000000000000000000000005f8830008000000000000000000000) :=
(br 93
(k 6 17 0x1262acd519e20c5c8db23c0791c4629aa33c870de1aa36c6893e093354678b91b63f8518ad2fc0ab3446297a3645c8a51b6538334d91262844a86919e5b85e89919e2dc33c6d8b71623142c8c30f45f8a1166638dd)
closed_24_72)

set_option maxHeartbeats 8000000 in
private theorem closed_24_74 : ClosedState 24 238 (0x200000000000000000000001000000, 0x2000000000000000000000005f8820008000000000000000000000) :=
(br 100
(k 7 16 0x1b62645e8871a611a2f4698d91b625cb305689313e639a215a2743491e0bd2b4608cd1a25f86c8d31aa51828c4386d11e4b863126344c50224cd1b25989916a2b44b8bf12a166548c71a65b8354d10de2643541c95621c6288f16e36cbb0c719a2646987716e314b9)
closed_24_73)

set_option maxHeartbeats 8000000 in
private theorem closed_24_75 : ClosedState 24 238 (0x200000000000000000000001000000, 0x2000000000000000000000005f8800008000000000000000000000) :=
(br 101
(k 8 23 0xc927c27c648cd15a2649503e88b1922cc9f19c31827c951ec0d51b24f89d17e3e83f92a1bc4c8d321c5a88f03a8bd3744f8d51a62d4a709916a334538c925c304478cd16a21c4b8d30b11aa538568e2324930ad14e16629c951ba264b70b30fe354608991462b4588a709714e4f98616e21c408c313e3541843d8fa24c3544b8c11642fc5a8d614e4e86e97613e2745b9661ba6991216a2cc6486f14e2c429c9311e2f4224618bf27ca90bf16216e4a8588bd1524f8a711e1ba498589761065a98e0bd31c6689719218e5b8b51865c85a87f11e21c2e86b0f22ec2dc5a92a19c1e4418b925c154298c312e5389b0c124c1365e8d928ccf)
closed_24_74)

set_option maxHeartbeats 8000000 in
private theorem closed_24_76 : ClosedState 24 238 (0x200000000000000000000001000000, 0x2000000000000000000000005f8000008000000000000000000000) :=
(br 107
(k 8 25 0x1b22dc6a8b928c1626288b1963546792631c33c588ad18e3243792a0fa33c4592e2fc3246c96a16a3643188b15a2349f05a96231c3a8cd16e4288309713e2d46a8c711620ca106c9462fc3d8c71721d4418cf0fe0b128c678c724ca50c51b23544b86f16a2e433c7d1421963548d13e08b102254a3294304659a6448114b712e31c5f87d116324db05b88a24c4582296a334528c717227c6d94e0c71a628c4a84f3146789f14e36cab0d516e364608b11a63344689f1b611a3e8b514a126559661722ac478d50d512a2e4558f236c678cd1622fcbb0069b21cc6489518a01a3044288333c588648c11724f8568c11622143e97e0b9034bb06c88a538628a72ac354608b12cc9d0b31b232c6a8cd16a3245b89d1562b42b43f8b72ec16e2294e2e499)
closed_24_75)

set_option maxHeartbeats 8000000 in
private theorem closed_24_77 : ClosedState 24 238 (0x200000000000000000000001000000, 0x2000000000000000000000005f8000000000000000000000000000) :=
(br 87
(k 0 0 0x0)
closed_24_76)

set_option maxHeartbeats 8000000 in
private theorem closed_24_78 : ClosedState 24 238 (0x1000000, 0x2000000000000000000000005f8000000000000000000000000000) :=
(br 117
closed_24_77
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed_24 : ClosedState 24 238 (0x1000000, 0x200000000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
(k 8 31 0xbf16a498cd0c32dc588910cb21c408e118216e354678c11a2364658f613a33c648a11b22fc588b7182384830679923846085f8c31f44087b2ec16e33ca11622ec6f8d118633433c619022f4709361a23845889b0bf204608d517a21ca30bb1c230c6c88929c19612c3988d1222b4d91c23145e87b0cb164318b119a304448608cd1c2418a31a23245392e17e384c70d91922d4638871be17a2d4438971b231c5f19a284b90c31a22e4678c712e2f465841946334d706f9721ec708971362fc6a8c11763649f0708f22a43d86889f19e418890ad2646c8cd1aa2e4a50c91862d46f8bb18235c7086f9721725185c8bf1c230c7d03c87b1826c893146324618ea19224c6c87b10e2445c8d71be26c70942172629560df24c658a50cd2145f8418bf3645e8608cd1724b8990a926c156609c21be2646c93e19e35c5c94618264860976598af)
(br 112
(k 7 32 0x196608cd0ee2fc30c3b8872342749903a982568950cd3442fcb51720970ce1443c88332c5188111a1dc4c8cd1923045a8bb0de24cd90bf19a2dca90cd19e15a3a4c126c3046c8990f6344568a916a2fc6193e1862d46597a09b11a5d88712a3343647915224c364b90bb2642e49d1a22d4a506096e27c7489513a344618c51722fcb10d912e294598b7284294182418c913228cd913a30c748bf10a2d45d8d12ac3345d94e13a6d8518ab374578d7)
(br 87
(k 0 0 0x0)
(br 107
(k 7 23 0xc937c658bb1462b4688c50df2dc19a314498a734c648a115a30c2f4731a236c890df1761fc568a31324e86f8ad17a32c6894a1a6344618a713227cb11d2156274508c315a27c748558e92946d96a19a5c82c4649a6334508d11b64b85e9ba1621c45289315613a30cb917a3346e8d11be638cf)
(br 111
(k 8 22 0xc332c4986589b17e428618c5204314658bf0c52c4638e322410e2fc518c332cb909310236c638c3172568718b115a2e4990ad1323145c88713e2ec638db2d42ec6185a8c318a658ad2542fc568931066c82b8c312238c4989515a2ec6296e16e2b45c9920b21d46a832cbf21c5a8931063240e322cbf18631c4888316a568db27429436cb518a2e436c699661c6294bb1b20e62ccb70b31b64e94216a20c3d8d318a2245b8619423245697a0f22fc6c8c714613a4386587525432c3987d1662fc618c720c2e4991361722f4a10d518e5a84a9a61aa2d49f17636cab0c91aa38c4a8a11a618e5585597a36c5b86493a2d4a70e318624c6d85c8db1e42fc588db2742dca103d8b330c5f93632430c7199a548e9)
(br 109
(k 7 23 0x588891d21ec3545b89b1461664a8931a22f42f46a902668e70cf2ec3348b0418931766694a1d22ecab05b8b33349d1722b47183545986a912508851462f428cb71c61a238c5c94a112588ad3043a4568d5172304558b31c64f85e8930921cc4e88d10a2fc34c668c3284738e315a548cb)
(br 89
(k 8 27 0x1922fc3e8a5364658659a62244688506791634ca10354a1192294d91fc0bf19c128a518e6c8d32a417e324d91a62ac7492e0d91d25582446488a1b4749422dc2dca9196608608d311a08a508c90a120c284971266686c8c10931b23543d85f18e668732741226c8890de33c6388d08d334649720cb304668931b24f8678c911a32c498d5314196628bf13a2dc748b90e93346a9461a6738748a311a32c698cf1921a64f8c118a39cbb0c11923a434ca113e24c739ba1ce2e46e89f14a33c5f8ab1aa718608c916e182368850b73343647f0ce10226c5587d10e32c6c92e1a6518b90d91a64c86694219a4e8e70cb3147197a0d513e668cf1ba3a4398e31ce1fcc3)
(br 97
(k 7 21 0x34c6386b0e90ea38ca91aa1d25881d2698c72149113a1aa38ccd0d319a31c7488e19a31c31cad13e16e4e8c6112354748a90ee39c408bf1ba38c7d0510ea244648631a23748d0d319a354719420c72b4718d51ba6782c4d319a3446a8dd28c3a44e8d52ac374448e318e1fc33c5d9261dc334719421aa5589d2d45c8638cd1d25e8cb)
closed_24_12))))))))
(br 116
(br 112
(k 7 23 0x14e2dc4a8b318a2f45c8dd05e91e25c6a8c315a254628b91ba2ccb51ce38c1463145d9ce24c4d8970da2ac4a8b316a2f43145d8a515a2f49f1a6374c10cd11e374304b31aa2d49d0cd17a1cc5188b1ce2dc4a8b313a38ca10609a6314738dd2c46d8af0cd0e6274558d11823545c8e71c62bca9)
(br 110
(k 8 25 0x1ca3ac6c8d70f624c6d8d507f1365883146b8cf124a906c8cb2c4648c5274274548db19e3248b0bd0f62743b8c91ca1262145e97e364658d72ac2745484b8bf2ac648cf1ca35c990eb17e2a46d8c91ae568af0628fe25c25ceb19217e7284e93228c458af1ae598568a31962bc6499a10a1d44589319635c518911aa36c588b313a1ca30cc515e15e6693e1562443e8cb1322241c88513e1ca3d8db0b33ac5683247f152458678cb17e588d52941663f88f14a27c548ad1aa394578db2d433c648c11363946b8d915e508458bd18a3ac588d919e35cb90c111e2444589716a2a46d89b17a0bd30c6d94611628c548b51222e47919e1d65286c9422bc7294e0e60fa4b87f0b320c4788b0b128c3aca50ee0c53ac8918612e28c9b0e529c2f4728c52d4508c915e35cb7)
(br 87
(k 0 0 0x0)
(br 109
(k 7 21 0x931b2538d31821fc1fc9504494e3546b97a2b42ec5e8ad1aa508bf0c10fe2ec528ad0c633c5f9220c722c9d0ad17a29c4a8a51c635ca905094a33c638971a635c2845e97e38cb70b71a63545f9620cf3ac698d51b21b25b8e326c5983f8d713634c9f0a517229c2fc6089d15231c8713623c5b8c93143245f8cf1ae2f4cb)
(br 107
(k 8 24 0xd339c4a8c917211e30c2e49f18e1fcb505c8951625a8c918628c5f8e7284344588c912a2e4518cf2142cc4f93a1a23246195a13e30c688cf0cf146388b10b12544085c8cf186418fa09f13a33c5f8970ac3c8a315a5284389f19e244274c90d12945691607393e3a88b19e3ac5a8d912a294438b919218e22c648d118639ca106188a5194e1d61624288f0b91664a8cf0b11a2528bf0b91d6569261722cc5f89d1a2558478c71722c43f88b16627c29c7d19e658538ab1721f4568bf0d92742e44f8cb2c4689320b11321f4528c917e33c9d1a234c7385289d1d65a8c32dc2842dc1ec8b12a6c8ab1922fc6a8852f42b4e3)
(br 90
(k 8 27 0x29c23c5c8cd15a438499b21924a86a8fe25c1266a8cb1ca3244a89118a598698cb19a2b4c70cd1a20f45d8d309312e6c8690a718e568910cb1f475053996364638d30d93547b05698e364628e51661fc9906392623c3e9c61c61d44c86998e5b84c8d51661266384c96e508638991923141920696e4e83648f14e2ec3485d8a71fc344971c613a38cb72942644b8ad0fa1fc3244c90e18e4e8a10c71c63d8a539c3543f8e713238c23c7196e1f432c5b8e32946c95214e3644e8a91a211e3644e9aa1f432cc715a758638758d91a24e8d51ca38c699620d9354394b318e21431ca118a3ac538d115a34c34c6a8bb1b2528699621622cce727c16e334970d23443d8a71aa38c38c5d94a1aa4e8e70d51c64c8528e727c334a10d925429ca91d62c4bd0e3132354338c50e30f625c8f18e3ac284ad0eb27c599860e52cc698c707527c738b117a1666484f8b31926185394a3acc1)
(br 89
(k 8 24 0xcd16225c9d1120cb3346c8b108a354324c50a64a8448930cd18e7587f19e324810c518e2745887f19e428990cd12a1c43f9060d13345887f13a33c4c92216e3447281bc4b10a1fc4e883176758cf192528528c527c31c2d8711b227c4e8668ce1b251863176394324992e431c4c89516e19e334a513e508334a11222c4334a507e2043f8688eb25c518c518e394bf06298e738638cd1a213a4d89906899a3ac9f0eb18e5f8e51ce5584289518a39c4798618e3146a8cf38c126688a11b22e4378408691122843889d26c4b8629c62c44a8c918e30cc1)
(br 88
(k 8 28 0x5687598a15a22c638d111e30c7d0639266a8699220bf21c3e86315a20c0c88b122114618d119631c851ca18e33c658b7324324458d51a23945b94219e3544987711e324658b7142394a504a9a62dc3ac638fa394648d50aa23c629720759363244b99e2b4488b917e264638d515234432ca52743243949d1723ac6288f1aa30ca30b71aa31cd91c604b99e354eb1b239430ca31a21ca5097a13a2b46787318a73831c850c518e498e71863244d8a317a364c10c717220c528498d93046589d0fe2f4738d114638c9f)
closed_24_22))))))))
(br 115
(br 113
(k 8 29 0xbf0fa32c628750f225c1926094220c18a2f45d98232c870d31062848d05a9921f4628e113221c8f0618bb304b104883e91e638992b421c4b8ad0cb23c3f86591a2c4a916635c142638d3172196548569062c48908f0de1fc5e8bf18633c6b8e11762cc5891618e6d8588850ee1fc708c511625c3d87919e18e568a91ae36c9d0c916a2745085e8cf18a568db1c24d86988513a2cc5f8cf15a2ec708d71b6518af0bd0d31d44e86395215a2343889b16e168811722d44c8c50bf0f620ca11c22c4578d71b6528ab0d314235c6d8b11723845793e0ae20c5489f04e9825088f0fa2c4568ab19e35c6d8af1c2538dd)
(br 87
(k 0 0 0x0)
(br 107
(k 8 23 0xc50f234c5e8558b71764c85d8a7146508dd05398232c5f8c527c3ac658812c419e2c4a7132354658458de1dc3049f18a19e388dd22417633c631a60a633c892d42745e8a318634c5392e0cd1d6628b10c527c5b8dd23c2ec53897156334508b114633c910a71d61822f44e8eb1cc678e11ba4a86684f98214e288b1132384d10bd1aa30c688b71ba598db0a311e2fc4e8c31b63ac65834cbd12a344c11c2374830cf17a1824a89f1b6344628ab162374a5)
(br 112
(k 8 23 0x1763044085d932354678c517a22c166728a31a233c970c317e32c518df19e5686588b1a22cc678df1aa1765e8658c32b49d0ad12e2dc6488b2d42d4598b718220c5e8d12541a2728df15a20c649361be508598b71162d46a8df1a233cb10bb1ca28c408b916e3445e85d93a19e588c516a5285988f1aa37c2eccb27c37c658b114a3544b84315a2e4418c914614a5d86493e538678cb1463044c8bd1762d4688a52ac16637ce517a1be3949d162192538ab2a42f4dd)
(br 110
(k 8 23 0x638d11b62a4728728db186334548df0ee3545f8cb28c2a48b0e511637c618a913255836c649ca2046f9661662a4488659320e42a4830df22cb108918e2dc588db2d431c458d518237c344ab162334a105a9a236c508811620b122c8918628c568344b71b6648d526c2c4618c10e52dc32c8d1aa18e548658d126436c4b8c12b41664c8db1625a8599464e8658df19a2f45a8a90cb1fc648890cd2c49f0e51be274608d517e3445a8cd0f65c86d8e51823444a8a90db1862e46a88b23c1d4518e50f220c5c88b1a25e85c8d128432c9f1565386f87287f2ac5389d1722d4a5)
(br 89
(k 8 27 0x64996204338bf18637c758d10b52ac63831cb71be4d86f8c71d43244c86b15632c408cf244324559b60e53245e8eb0a62045b8911be192658db0cf1a4a304786f3245e8eb1b63449705e96e1a2518cf0f637c5a94208330c3acb514625c638db1a24e81d46488d0de658729461b66f8eb13a5486486589109e468990ca1322e87293a13a6887d19e1be4d8bd0b71925096209137c37ccb12e36c37c638eb27437c3b8892a46898a0db1624d8d11422ac5b8cb13a25c32ceb192192549aa072922204688cb264378688c525c3d82f90e20c6d80acb728c1be2f8b72745484e8cf16a5097206391e1bccb0e51161bcb717a35431c478e534c274658d33ac354bf0d31363944e8bf1862a4db2540cb17c678750a64c8db02222c37ca10df11a354a30db1964e89b0cb1a64a9761aa2ec4e8519a22845c8b50b537c26c689623149f)
(br 88
(k 8 23 0x668c329c30c9712206d9d6394971be30c30ccd26c3ac8707295a418354648cf3ac6691603a88714e23c8b3ac6d8cd32c19a618cb26419e4589519a2f44c8b91ca3544b8db2740c319c728cf23c17a33c4e9863348b12e1f4438cb18a6386789b0df32c6294a11e192468830fe2944b88718e1f430cbd13a264668e52a411e21c408c71326589b12e36cb50638cd14e658d51b668826cc919618c6f8b90ea36c6a8e50e519a688729325b81a49b08317a4a89114a0e526c659321e43f8c30e52e4334679420b7284db2ec1866587f1923345e89916a18e5686316e1ac6a8e51763144b8df30429c4089d12a354298659521cc3348b18a2f4648d116a1162045e86b106638970eb1a2508638df2945c86f8eb192284db0df1162f4638b519a36c508b92ec9f)
closed_24_29)))))))
(br 114
(br 117
(k 0 0 0x0)
(br 87
(k 0 0 0x0)
(br 112
(k 8 20 0x27430cc11523346d830c6b90a364ad0d119a4c8a105689930ca71aa1262ac689be324354668c112a20c4989b1b6588558c30c621c6d88f10a37c36ca30d72c4b90a711e2345a8970c61e4648a910e2845c8df2f417a608df2cc254538a11aa19a4985c89716a478c105f0de25c508bd26c095184488973046d8a3152598668811424c8df2dc1be498771023046187d17a2d430c9d0c32645285e88f27c558274492b430ca708f2dcbb0b719235c6f8c11aa2ac3546093e12e2dc6685b16a18c6f8b3186324559262e428424c6093e2a46486b18612a284408c3134910b31be2e4b10ab2ecbf04c8a325c2dcc106516221c5e8bb2e4c5)
(br 91
(k 8 25 0x364588bb0c6304488c51c61a238c6293615a38c8312a1c65489919e36c18a4d84b8b532c468c108d29c36c8307b2b46898609932c498a916233c608a71aa344cd0e31962444b87119a2b46d8c52f46386888d13624c5e83f89d0be36c3e98628c678e32cc36c488588970fa274408bd1b219e6d8d526ca10499c6364408bd19a3144786688326436cb1099186334d11aa1062f4a12e426c398b30f230c388619c62342745e92233c6683a8b33041ec598cf182548b10c3166334950c11362c46798a1521ec488930f22c4a106b1822c4b92fc1a2304358bf1c6498bd0931c63f8810a91ec0ea1949317a3347191e1a238c9715a274628b514216216c4b8a113a2d4418e326c38ca70b31721d44e8b119e519ba1c62ec5e8dd1a226c6d8688db2846785f9261ba2c45c8bd2ccdf)
closed_24_41))))
(br 113
(br 87
(k 0 0 0x0)
(br 109
(k 6 18 0x33c6a8c116e16e304568bf294688638a71aa5c8a1156384364a31ae1823645b97616e384468d72a417e609622cc618dd)
closed_24_49))
(br 112
closed_24_60
(br 111
(br 87
(k 0 0 0x0)
(br 109
(k 8 24 0xc52146c85f8cd1b22dc4088911e20c468eb294698bb14632c324488d91d653824c668850ea2fcc9102224488c31d634433c8d0fa29cad05288f18a3c95217e3346788114e32c548d31763acab02fcb711e2ec850c732c538a31d6588324a712232c668d914a30c3346495a2ac548d527c1a2314a919627c418a712217e568ab0cb2c43acb71464e834c61962244528bf0d524c4189d15617e548eb2cc3545183549b13e588d314e2ac5d8a91860d5334b316e3aca1)
(br 88
closed_24_61
(br 86
(k 8 20 0x2e4688cf08d19e34cc90c516a2446993610a24c4a8d70b6528ab0c91d611c4189117233c4a8ab1a24e8688991562e49f0648c3156678d117231ccd06899230c3449f0e62ac344cd16a1924e9420c924c5087313a2044a83b9ae0d124c9f15620c5f8b9176518344cd13e31c5a8689ae28c5d94e0d11a63ac850d124c344a114a6e83ac790dd1a23142393a2245c86297e35ca90bb1a217c2ec688fe176438cf0cf1764186398617635c618891a631cab0c918e30c3986b28418c5d8cf1a2518648d11322eca70eb2a4bd0dd18e344294bd19e28c5486793a1364f8678bf2acd9)
closed_24_68))))
closed_24_78)))))))

end Case24
namespace Case25
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 25 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 25 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 25 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 25 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 25 238 s :=
  branch p h1 h2
abbrev sB (s : Nat × Nat) (p : Nat) : Nat × Nat := (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))
set_option maxHeartbeats 8000000 in
private theorem closed_25_0 : ClosedState 25 238 (0x440000000000000000000002000000, 0x100000000000000000000000000000040000000000000000000000) :=
(br 85
(k 6 16 0xc10f223c4388119626c578c311a1b2528d71be2c40f2528c910e37c4d8d70bb1ae3647b0d9192578e12841f4c5)
(k 8 26 0x384648c11b233c658bf0bf11a224678d528c324688d90ea1e46692e15e33c5f8e1182314518b92a41aa578a90ae264658871624086a8d918233c648fe18e304428a91aa32c6793604b996578a9172364608cf0cf17e4d8b11c2508628e111e2c46887b10231cbb0b90bf24c438831162a4608cd1c21825b88519e1c23449b1763e8364b714631c6597a1821e44488d1522f4588c719a2e45f8e1176364a50bb1422944389b19624c6a8b737c14a658df1462dc668e1274364708b718e2e46f95a1923844c88f13633c6086c96e2b4384a51be1825d93e13221c4489d17a3845c8cf1621c22ec658cf28c3448313e334d70d510e1f4568b713637c344bb0d108235c3e89d112384a11b211235c4d8431763549f29c274708c915217a2a44d8e118e5c86594a14a32c8119e29cc30cd1863244b89b15e1823646493e1822b4678cb2242dca713235c6f86b8c92e4b3))

set_option maxHeartbeats 8000000 in
private theorem closed_25_1 : ClosedState 25 238 (0x440000000000000000000002000000, 0x100000000000000000000000000000000000000000000000000000) :=
(br 90
(k 5 17 0x628e117e2243186f19e35c4f8711721c24589b0cf2ac384bb0e1136548c3)
closed_25_0)

set_option maxHeartbeats 8000000 in
private theorem closed_25_2 : ClosedState 25 238 (0x401000000000000000000002000000, 0x1000000000000000000000000d0000000000000000000000000000) :=
(br 83
(k 6 18 0x2544e9561c4468bd15a0845a8690f6334588458b137422c810cf17e374a10cd2ec37c518bd18e3a4598a116a33cb9)
(k 8 30 0xad1766986e8d118e4b8b106994a374679162642f4698bb182264589561ba33c830791762c45696e12e2ac36883132274678d11ba2c48d09d12e16e2647d1122343588317634c588d110231c398ab1ba5f8568b724c1162746e97e2f4608b11d2518204bf1562f45d8c11622dc2345d8dd2949f0ad37c15a438bb1461ec4f8e90d213a3e8972cc374588890d21cc3e89d13e28c598df19e32c9505897e3a43c88d3542b43748b17634c4a8b10cf2ccc90cb11a2c46e8890d21ba5f8658ee196418bb0a31964a8971aa324b50609961cc2b45289f22c4a85f8d51d25185196a11631c679262ccb906990e2ec3e8571aa2c45285d91a224398d108b0962342744c8d521c448428e62acbf0e91062ecb51be1aa304748df2e4a103d90620417227c812cc5884087116221c5c9262eccd0678bb16e0b72fc529063385f8a51ba1544191612a374c90bf37c6686793a1763746f9422d4a9))

set_option maxHeartbeats 8000000 in
private theorem closed_25_3 : ClosedState 25 238 (0x401000000000000000000002000000, 0x100000000000000000000000050000000000000000000000000000) :=
(br 115
(k 0 0 0x0)
closed_25_2)

set_option maxHeartbeats 8000000 in
private theorem closed_25_4 : ClosedState 25 238 (0x400000000000000000000002000000, 0x100000000000000000000000059c48041000000000000000000000) :=
(br 96
(k 8 27 0x508ab25c378651c61ec5d8c51ce0e925c5585311e104688e71c61563c94a0e634c628e31ce3b823ca517a2ac6d8fe0d11965291608f1566d8cb1021ec5e88918a39c7495e1a64c8688ab1322f4748db20c36c39cd319e5182bc738be2b46786994a1e49f0e707a1e4629620558b139c509961462c4d3079076294418af27c294ad1d22f41a65299e43810a2945f1c669838cad1d2508650a11e4418af1a21a632c679564d85088b1122c44d8ab10639c5787393e264c906295e1966989b0db214b30a51361bc4187711239c688b318a5b8228750972cc698ad18a2dc3c8e70ad28c588d137432c518db1a2374b9)
(k 7 18 0x1c63746481ce278bf0b31247488528425c628853246e95a0a12b44688512a1b4528c31ba38c7914619e2cc4a8ab1ce29c4d9120ab324628e317e2cc3688508728c528af2646d8568550c22143c8568fe1ac518db15e19636c32c599424c97a18a1e43788112a19c538bf09721c5d8c909526c6187489710a224a52c4d3))

set_option maxHeartbeats 8000000 in
private theorem closed_25_5 : ClosedState 25 238 (0x400000000000000000000002000000, 0x100000000000000000000000059c48040000000000000000000000) :=
(br 84
(k 7 18 0x2fcd31d23445d85d9622241c66991a1822bc5088d1326d8748c10ee224718d12944985287512a2c4438bf1d236c9b0648db3041266995a20c9f0698bb1ba38c8512e3246286910e1ba5285512a6781e4569a62fc1e88d1d23444d8b10d3374a306e8d114a6096e1a6618678e71c636cb9)
closed_25_4)

set_option maxHeartbeats 8000000 in
private theorem closed_25_6 : ClosedState 25 238 (0x400000000000000000000002000000, 0x100000000000000000000000059848040000000000000000000000) :=
(br 106
(k 5 11 0x648db15627c378871623742bc5c8dd0fa2c49b0db13e598cf)
closed_25_5)

set_option maxHeartbeats 8000000 in
private theorem closed_25_7 : ClosedState 25 238 (0x400000000000000000000002000000, 0x100000000000000000000000059840040000000000000000000000) :=
(br 99
(k 7 20 0xa30ea214568438b719e3544298214a1ac698932244685b88d14a2bc618d51ba344358bf2a41ac6e8a319633c5992a17e30ce9074982374254d12ac19656852855152688c115633c6a8691064c8518ad1d232c2a8c10a31d24b97215a3544c8d31ba2e4a70558931062741dc8739c4c8b90b93a432c5288912a6988d14e354b10a515a33c6e8e31d25d869899172374558890d62c4bd)
closed_25_6)

set_option maxHeartbeats 8000000 in
private theorem closed_25_8 : ClosedState 25 238 (0x400000000000000000000002000000, 0x100000000000000000000000059800040000000000000000000000) :=
(br 102
(k 8 30 0x5e9b6324588c51a639c5c825cbd16e36c3c87d0c61bc4384291a34c34cb11524d85b8db04b95e478b91ce16e438f60a911e5b8db11a274739061b63a44787f10a2243988d152182578b918a1b62dc9d28c3a42043e8e910e4d8730e91ec4189718a16223ca317236c9f0b718a34c40897172498608b70b21a4648e91a212e3449d0d120cbb06d92e2f4418c90a2234304650f626c144748db2dc2e47488d0f634c872cc274224b70da39c6985b96621c628bb0c52a43a4b90d31766492a0e92bc3a4851a616e4987493e5f85886896e34c4b8b329c2ccc302b0f21b44a85f0e91463d88f17229c34c5c97e1462dc930c120c990d11d2224468b317224c2e4689622f4344a70d1264c706095e18236c588c32142fc991ce6a85e8e90f61d2478b118221c3049b126182698499321d259874976528e3)
closed_25_7)

set_option maxHeartbeats 8000000 in
private theorem closed_25_9 : ClosedState 25 238 (0x400000000000000000000002000000, 0x100000000000000000000000059800000000000000000000000000) :=
(br 90
(k 7 19 0x459a62e4618dd19e2ec30c9b28c31c6488f12e2c45d8c3172374e90d3274186749420dd28c748af12e30c648cf27c28c538749362046497a146558518751ba15c374588cf22422cc50ee1465c87388b18a2bc748b927c418698c918e38c9b0e9284c10748e71464c87388914626cb11061d439cab0c72341ce698b91064989519e1d25d84397a30ccb0588bf31c4f8b910e284648cd1c66a8db)
closed_25_8)

set_option maxHeartbeats 8000000 in
private theorem closed_25_10 : ClosedState 25 238 (0x400000000000000000000002000000, 0x100000000000000000000000059000000000000000000000000000) :=
(br 107
(k 7 22 0x5b99a0da19a4488d06d1ec628b91cc3f81b65b99a34c9d0d319a4581d2368658e909618c468a72244a86f18a30c649a6334b50588c934c6692e18a1a6558b71d219a5882d4d327c59836ccd2e4619462b41a2668d31425d8dd0b515605f32cb10de05f32c5c90e30c498bd14a334688ad1ba638cf)
closed_25_9)

set_option maxHeartbeats 8000000 in
private theorem closed_25_11 : ClosedState 25 238 (0x101000000000000000000002000000, 0x100000000000000000000000496000000000000000000000000000) :=
(br 96
(k 5 17 0xd710e2744a8b9102294558bb1a62c43b8c715a1f4688c5)
(k 8 31 0x112668c53ac3e8d10de34c728c31622d45e96e3541d62d4619662f4448cb1a62c434ca527c32c274e50e21ac588bd13e558658d10a51ca2d4b7186438658c316a14a698e50a51ca314669562c48f0d51564a86a8c312a3442dcbd05f2d45892e19a30c758b518a2645888712e354479521a65684f89514a2a43b88d1a62c4568bd2e417a5b8851aa2e44a8b30b92b4688cd2ec27c328b11aa30c2b45c8b12344898e0b92f4408b111e13a598bb18e354a30528b318e6a87d13a2b4688bb1a6394a10431622e423c3f8972d42c45c91a31c31c5992a22434c9d0811722944a94613e2dc5c8b10e25e9ae1ae11a2f45588f2942ac9918e0ab18e34c8d1322043d98a0cb1864692a28c2dc638c52e45487294212e3ac5c96a18e568b329c274538c518e3ac314638da16e314638eb27c2d4b906713a23c5a8eb3342644b87b13e0bc588fa1563ac3d8b10ea294bd0c735483))

set_option maxHeartbeats 8000000 in
private theorem closed_25_12 : ClosedState 25 238 (0x101000000000000000000002000000, 0x100000000000000000000000416000000000000000000000000000) :=
(br 115
(k 0 0 0x0)
closed_25_11)

set_option maxHeartbeats 8000000 in
private theorem closed_25_13 : ClosedState 25 238 (0x100000000000000000000002000000, 0x100000000000000000000000617c0045ab80000000000000000000) :=
(br 82
(k 6 20 0x1a22ccbf19233c192428cb0d20dc5f8991522044b9ca1966984b8c91ca5d8056658851022ec649ca34cc30668d3214ad0698bb32cb71ce1a6394b905d8c3214738c913a34cc102fcc3394648a911a274568d11662dce3)
(k 8 24 0x648b918a33c19c4e91e25c568c30ad0ad25c478c319e4580f23249d13221c344970b326cb715a136548b919e38ccd06899a31c39cb715230c56976196344628bb34c19a11e344b7176658668ee314568b90b92a42e44b89d1524d9ca0b932c3889918631c718b31a2314738bb15a5f86488b0de2cc6198217e2b4648648b3132738cf0cf15a2a4649360a9394608c911e174738c530c33c619c619a194628951360e532ca91925b9061862fc1ca548871123445c8b3176658e70e534c8104889712a274668992142fc639ce1ce214689c619e2dcbb1923f8678791c608139c378772b418a658e72dc468698e519a25c3c9722ec7d0e70cf32c2e86f0ad182418609c619a2ecb90e71962ec378b92fc1a6738cb204468728bb3247b))

set_option maxHeartbeats 8000000 in
private theorem closed_25_14 : ClosedState 25 238 (0x100000000000000000000002000000, 0x100000000000000000000000617c00458b80000000000000000000) :=
(br 85
(k 7 16 0xcd0e71923f88d0cd32c698a509d0fe234529520fe68831ccb1ce1fc418c50fa1965496e1ce1544e897166184548c11a64d86987523c31c618ad14a22c3e87f12e1665b88f0c51824d9ca0b3274728991822b4628e718e5f8324618bf394e30e71c6324bb)
closed_25_13)

set_option maxHeartbeats 8000000 in
private theorem closed_25_15 : ClosedState 25 238 (0x100000000000000000000002000000, 0x100000000000000000000000417c00458b80000000000000000000) :=
(br 117
(k 5 14 0x3343088b0ea21c4488d1862cc638c932c31c568a918634c658d121411a678bb1361f4568c919a314b9)
closed_25_14)

set_option maxHeartbeats 8000000 in
private theorem closed_25_16 : ClosedState 25 238 (0x100000000000000000000002000000, 0x100000000000000000000000417c00458380000000000000000000) :=
(br 83
(k 6 18 0x6890a32c478b71762b43e89b394394d31721ca5485c8911666286999e08534c728549765f82146599e2fc629d60cf1d6428cb18a324c7)
closed_25_15)

set_option maxHeartbeats 8000000 in
private theorem closed_25_17 : ClosedState 25 238 (0x100000000000000000000002000000, 0x100000000000000000000000417c00458300000000000000000000) :=
(br 79
(k 6 17 0xe717632c638831c61ce29c368911662dc618bf1c6394c519e07f1661bc3c99a30c7187129409b334618cf18e4295a0f22ec7297210a39c5288b18633c6398207d1363045f99a34c568c717229ceb)
closed_25_16)

set_option maxHeartbeats 8000000 in
private theorem closed_25_18 : ClosedState 25 238 (0x100000000000000000000002000000, 0x100000000000000000000000417c00058300000000000000000000) :=
(br 94
(k 7 19 0x5386d0cd0da528ad0cf19a4f87906599a5b8c50cb18a324478e506b2fc3985f94a204334b7274214e3026ccd18a5f8e31923f826ceb09b32c5685697e27c32c6496e1fc6892e17e27c3e8649d638cab0cf1922e4719ce19a3246886494e1923ac9b0fe0f6294810c92143344f8e7112558e315a5d825ce530c2ac3244192e1563b87393a27cc1)
closed_25_17)

set_option maxHeartbeats 8000000 in
private theorem closed_25_19 : ClosedState 25 238 (0x100000000000000000000002000000, 0x100000000000000000000000417c00058200000000000000000000) :=
(br 80
(k 7 17 0x698d116611a2a471899166678cb0294cf304698992fc33c6086195a23c5d8a908d2e45f86786195a1fc5f93217e698cb31c34c6386397e5386488b17231c468990bf29c548ad3943944e8cb11e33c5f97a18e34c394ad16618e6093e19e2fc5688313a2f41965e8ad27ceb)
closed_25_18)

set_option maxHeartbeats 8000000 in
private theorem closed_25_20 : ClosedState 25 238 (0x100000000000000000000002000000, 0x100000000000000000000000417c00058000000000000000000000) :=
(br 81
(k 7 20 0x2ec1ce679361ce3f86795222c698b711a1a62347195617e234c71ca1ca31c598e311a4f8468c711e618668cf16e19a4d88d1862fc7297a08312a6785f986394394bd2846284b88d0ea2cc698950751122ec5994a2dc629d617a1a6508b3176394348e312a17a628c729c3946386293e294b9)
closed_25_19)

set_option maxHeartbeats 8000000 in
private theorem closed_25_21 : ClosedState 25 238 (0x100000000000000000000002000000, 0x100000000000000000000000417c00050000000000000000000000) :=
(br 87
(k 8 25 0x18e33cc91761f45486585d9925b8728bb18a33cc30c91963343d8a920c738738b71761f4548cb186408628ad186254548cf1ce538448b712a32c548a7264394668b71862a4970cb18a6982a46385110e244cb0d218a6489917639cab0468c91662b43f8cf196264cd1ca29c548394c5152324ab09919e6993605698a274c914e2ec4a8c319633ceb0334ab132408b317639c7597e0c933c658679a62ec53819e46885324569ca254759421363944184d95a19a394698c7314488639423ac9f0508cb31c728ad12e2cc4a8bf38c2fc408b31ce33c538e3142518718cf1862cc4f861992608668e51d61d64087f0cd19e5b8c50cd20c334758c51324e86293e2ac5f86794619e1fcc118638cbd)
closed_25_20)

set_option maxHeartbeats 8000000 in
private theorem closed_25_22 : ClosedState 25 238 (0x80400000000000000000002000000, 0x100000000000000000000000534800000000000000000000000000) :=
(br 91
(k 5 16 0x7589f1722cc368c90e625c5e8c116236c6884d8eb2ec578bf)
(k 8 23 0xd319e19e3147595612e254568cf2cc418698c519e3348f0409a6538678cd0c229c36c8118a18a758c91fc688758d31b62043f8cf1a23348b0ad0ab1662b4eb19e3342ccdb2242c4658b91663246d93e166344488a7172324678db284116758cd1a62cc6885997a438688c90c90d225c6896614e2c41d4db1a25c8cb2143446f8d33043ac6f8cd19229c5c8d31a2548548c916223c34c6d13e2cc678db1be49822cb114e3144f8eb0f21624185c96616634c5c8589064d86f8871965484389715633c608b924cbb0df1b6204688c91422b4478cf2fc1f4478ab10e2244c8a117e324588254bb3046885d9d61a627c65952528628ab1762fc4d85592a1563148b0d123c11e2689b12222c3088111c1725d89b1923ac9f08f15220c870d133c3446789f2642ec7588b0a2324688c52cc2545486b0c227c478bf2941845c85d19e538244d31d6568698ab334af))

set_option maxHeartbeats 8000000 in
private theorem closed_25_23 : ClosedState 25 238 (0x80000000000000000000002000000, 0x100000000000000000000000536c04231980000000000000000000) :=
(br 95
(k 6 14 0x609a232c6783a86d10a2e43b86315a518729161ca4e8df0678993ac618b91ca324bd0d11922bc5e8ad14637cc70eb12637c174c71ca2e4b5)
(k 8 21 0x5b9a23ac618d3033ca32bc5b8c31be2b4699322d413a5a8ab0c1344378df172172678c30e52b41327296e19a37c951163accb0559a237c668c31a616a2dc6088912a22c669964785a855922254568b71d6638658b718234416a6887519e394af0cf23c22c3089519e1ec3488110e1bc658991122dc4995a1ca61992099172728224cd0fa33cd111619e4e8568b90e52dca315e37c32ceb11e31c33c7287295e6490619608f2ac4c8eb13a1f46789b19621c3a86389115634c953443c8ad0c118e244688af1d672830c4d98e3943989115e3ac6899237c33cb92942ac478c10d633c2f85196e1c4648102698d128c5b85b9564d8e508111231c6486487112221c8b0409d62449b0de1f44c8b719e394ad1be1ca344518678c91a21ac7289a2241c8568ea5c8728cd19e22c6389d30cbd))

set_option maxHeartbeats 8000000 in
private theorem closed_25_24 : ClosedState 25 238 (0x80000000000000000000002000000, 0x100000000000000000000000536c04230980000000000000000000) :=
(br 84
(k 7 20 0x33432c698c31564a8af1a211e569261923f8658d10fe1f4b5102047996608ab3941964987f132344eb172224304618c915e0ea3688908f0da638b92943446588b10e28c398ad16a2e47288113230c6497e0ab1862e4e519a6f830ccb18e2546f8af1a615e22c438732fc9d)
closed_25_23)

set_option maxHeartbeats 8000000 in
private theorem closed_25_25 : ClosedState 25 238 (0x80000000000000000000002000000, 0x100000000000000000000000536c00230980000000000000000000) :=
(br 98
(k 6 24 0x870b20e42186f0f62244888b0ca658d1136196344678ad23c334b51721722a4df0ab0cd1442285d31c57832c4d8ab2645c87511e2bcc31d61ca3acc90c71563246897a0c7304618991be324bf)
closed_25_24)

set_option maxHeartbeats 8000000 in
private theorem closed_25_26 : ClosedState 25 238 (0x80000000000000000000002000000, 0x100000000000000000000000536c00030980000000000000000000) :=
(br 93
(k 5 13 0x18a34c608e51be1f4678eb32c1826592a2e432ca90b90ea2ac638c519e3acbf)
closed_25_25)

set_option maxHeartbeats 8000000 in
private theorem closed_25_27 : ClosedState 25 238 (0x80000000000000000000002000000, 0x100000000000000000000000536c00030900000000000000000000) :=
(br 79
(k 6 13 0x33c659921d44086495239426c758a31962a4b917619233c33cb91325f832cc10cf2e4648af2943ac558bb18234cbd0ab16a16a478df15e2ec5f8c918e2f4c5)
closed_25_26)

set_option maxHeartbeats 8000000 in
private theorem closed_25_28 : ClosedState 25 238 (0x80000000000000000000002000000, 0x100000000000000000000000536c00030800000000000000000000) :=
(br 80
(k 7 19 0x18e264628bf06788915612c698991a25e86897e17a728be1862ec2b4cf0fa1bc4c8e520c4a8698bf0df18a758830d330c4a90219e1821ccc71be3ac5f85f8832ec6194a1ca3145d8bf19e5c8689520679a622c6198e224628e51a26483144c8b51163ac6498237c9f)
closed_25_27)

set_option maxHeartbeats 8000000 in
private theorem closed_25_29 : ClosedState 25 238 (0x80000000000000000000002000000, 0x100000000000000000000000534c00030800000000000000000000) :=
(br 109
(k 8 28 0x1a631c6887f1920c32f4528d115e1e4648ad2642643a87d1464285187f0fa214728c92242143687d20c2f4618710f2344578c91324782b42a8830e630cbd1921122dc6894a2bc8b0eb15e31c3e92a0ad1a65e8579321f4910d124c2e4a915608f394cb057992344970eb1925f8df05f95222c6184d92e2f46382587917a488d1172324c50bf1a23ac4c8a316e1325e8d315e4e8728df12e30c75830c4c88311e519722a4648bf0df294a10bf1725d8648cb14237c9f)
closed_25_28)

set_option maxHeartbeats 8000000 in
private theorem closed_25_30 : ClosedState 25 238 (0x80000000000000000000002000000, 0x100000000000000000000000534c00030000000000000000000000) :=
(br 83
(k 7 15 0x294cb17e344678bb1d617e2046f8a50ee33c689720cb11e2ec688ab3947598a0df2e45f8d118a5086f8cb27c3447599a0a137c5688118a23c4489f19a1d66897a0e532c568a915e184669920c62ac568cd0fa1725e8c9146394b7)
closed_25_29)

set_option maxHeartbeats 8000000 in
private theorem closed_25_31 : ClosedState 25 238 (0x80000000000000000000002000000, 0x100000000000000000000000534c00020000000000000000000000) :=
(br 88
(k 8 24 0x30419a2c8810fa33ccb1763ac19a6589b0fa2ec7292625c18e628cd16a1f43a8810f24f819a3ac3e93e19ccb17631ca90618a90ea33c5a89313e6593a36c4281822f8510ba2f4448cf334758e51b625c27c6793a4c8658c913e1f46789915626c6d92a08911e33ccb344508324c11d6214728d11b6284a509b1223146389f0c7186314a108b0ce27c428e519a2ac9712a19a314990bd18e4e875952294df05d9be32c498951a21be529720499166584b85113e5494e066916394608db0b53448f0cb1822e46302e8611225c8891824c84c93a1823e8df0e529cb7)
closed_25_30)

set_option maxHeartbeats 8000000 in
private theorem closed_25_32 : ClosedState 25 238 (0x40000000000000000000002000000, 0x1000000000000000000000007914101d3000000000000000000000) :=
(br 80
(k 7 20 0x19625c5d8490d22643197a37c6d825c4e97a304639ae18e6e86e8e329c3746289d0c222c638df10229c871a21962346f8ad14e31c4586b97613629cdb1a2374a5031c4c91a5687f13628c3d8dd18a344af0db1be14a374bb27c30432c4c95e15e2ec3c8c718252889126374cf0bd1c61ae38c7d18e27c5388b18a2bcbf)
(k 8 22 0x8d13a16633ccb18a3743748f06591a518df0cb0e631c93031cc31ba334ad1be10e36c5e8df0bd25c478c70fa658d7085126688344c31ae23c3a87b10e164498bd1ba5786198a33c910cb0dd18e32c6687f36c8917e0a30fa1a24b8cf1be0f23442948b126569861b625c3981911e1865289314626c5e8d12bc1a25987312e23c30c9d0cb18629c4489d2b4d70688c730c5e88911e33ccd0458d113636cc33149905687912e37c2bc528be194c319a35c4486186694a35cdb1ba1ba35cbb17e408618c50cf26c1b6598fe1963743a8d10d233c9313207530c6e8811065186d87b15a1ae688bb0ad1a2308688fa1a23f94a2fc6f9820df15a31c7915e2fc6e8304c311a37c568dd2442b45789d1ba2fc7d0c329c36c568d717e3748109d14e36c6386f11a2b4990db1ba0cb2944e94e1b63e899224264c538c1c635cad18216638c5e8dd28c5f86098a132224458c517e1e4cf0e337c33c6d8dd2ec9f))

set_option maxHeartbeats 8000000 in
private theorem closed_25_33 : ClosedState 25 238 (0x40000000000000000000002000000, 0x1000000000000000000000007914101d1000000000000000000000) :=
(br 85
(k 6 12 0x2b46f9b62fc6e8cf0158ad0f2528dd38c204bb18a14a2443f8bf18e33c458c522431c5689d0fe37432ccf17e15e374c50df27ca10bf19626c5288118637cc1)
closed_25_32)

set_option maxHeartbeats 8000000 in
private theorem closed_25_34 : ClosedState 25 238 (0x40000000000000000000002000000, 0x1000000000000000000000007914001d1000000000000000000000) :=
(br 100
(k 7 19 0x1762f4418e30bf2842343b8691062fcaf0f627c498dd15631c6682ec62893122658df29c2bc638c514a688628cb15e244328a71a231c528c10df1a23047130c1862245d8d132c609660cf1a2658c113e13e2bcc31be314669320e623c4f88710230c528d10cb2cc6e8ab18e3348b)
closed_25_33)

set_option maxHeartbeats 8000000 in
private theorem closed_25_35 : ClosedState 25 238 (0x40000000000000000000002000000, 0x1000000000000000000000007914001d0000000000000000000000) :=
(br 84
(k 7 18 0x19e08117c5093a23c6e8890cd1ba37cc10658cf30c508dd26c3749f0678cd15e23ccb1122346e8df2ac2ac6e88d182264619b61961cc4c8c111e1961743888f1822646e936154304871222b4579c60378c31361599621c7189f1ba1966f8db2942846e9460dd15627c6285617c1566593a1963749b142196538af1be5f8d7)
closed_25_34)

set_option maxHeartbeats 8000000 in
private theorem closed_25_36 : ClosedState 25 238 (0x40000000000000000000002000000, 0x100000000000000000000000791400150000000000000000000000) :=
(br 91
(k 7 19 0x6889b0f22f46d8c118a264678930e30991a2658c10d10ba1e4638c11c649986122344668db132578a30e30f62044d88b13a28c578cf3741ba688e31962ec6d94e1863046d87195e33c334cb0dd274a907192236c4d8650e32746f8c719e2ec6e8c104e9963746095228cab08319a23c4e8931462ec5e8c11661e46e8719524f8548c517a1266089b1be2ccbf)
closed_25_35)

set_option maxHeartbeats 8000000 in
private theorem closed_25_37 : ClosedState 25 238 (0x40000000000000000000002000000, 0x100000000000000000000000791400140000000000000000000000) :=
(br 88
(k 6 17 0x12616e608c711e324678678db2146f8e30e326433ca306298237cab05b926214bf0bf136374bb05d8dd26c718ab0c51b638cdf1322145f94210a284448d129419a4c8c119e344d7)
closed_25_36)

set_option maxHeartbeats 8000000 in
private theorem closed_25_38 : ClosedState 25 238 (0x40000000000000000000002000000, 0x100000000000000000000000791400040000000000000000000000) :=
(br 92
(k 8 21 0x2f45689118a1e4264e30e31ba2bcb30c118a2f4a31a21ba2cc3a8579c63445e9360d728c5b96209b374264d10d719a5886b9c64986d9761c626c5e8a31761a4568d125c1ba35c3e8af28c27cc10b1214a10bd116264428488bd2cc17a3c9461ae2ec608d125cc30b313e26c308971163446e8c71760db304a11625284f85f0de2b4668af11e3745b8d11ae548718429662f42c4791422a4529be08b1461585f1622ec2ec9318e26c508cd15e5f81861587937cc9)
closed_25_37)

set_option maxHeartbeats 8000000 in
private theorem closed_25_39 : ClosedState 25 238 (0x40000000000000000000002000000, 0x100000000000000000000000791400000000000000000000000000) :=
(br 90
(k 8 23 0xcb1a20ab19e658d1244182659861a23b87d17a0cf05e1dc2f88f156658659821866f966196344d70cb1262ec688b317a162559360b732c598d70f6166678b11124c817a2cc6510225c3b87d30c6488918a718588688b321c5d8d70d126c3e8e329c35c6197e1022ac4d8bf1ae30c719520df1ae5e8e318a344678992842fc6b8c514233c9f0cb1be2dc4789b14e2fc6b8bd1561a24089f0cb1be23c5b89b1ae4c8a11c65782f4e31a22cc6788b13e2acdd0af12615e4c871142344478d71ba5c8db)
closed_25_38)

set_option maxHeartbeats 8000000 in
private theorem closed_25_40 : ClosedState 25 238 (0x20000000000000000000002000000, 0x1000000000000000000000005d6402169ca0004000000000000000) :=
(br 63
(k 6 15 0x18a3445e9ae5b8c110618234c678c50c517cbf0499d65686988515a2f4a30568bf17a759561a63045686c8cf1a625c4697e18a25c5f9564385b88518e2b4488c117e5d81424686b88e1dc2e8cf19c3c8851a66f8c9)
(k 8 18 0x1a61ec5e8688b71a6264589260b133c6292e12a3145e8b123c264688c704692e31cc50c92f4870698d119e2345e96e6b83ac9d18a25c6985b91a1d6264698c5254bf0c51ae2442dc872ec1922fcb706c91a254428d119e304870c916e3448f0c119e35c930cf24435c992b406933c6998a2745e8bf15a1b22ec5888f1a63ac678ad35ca30b713a25c688c519e18e234689d616e304758c52fc2dcd720c33c34c64887122214688bd3ac17a5b9761d6314d909d1ae4b86c8eb2642ecbf2ac2f45b828cbd3ac2dc7589517e4389707596e488cb06b97a3644889905097a258cb2ac6784896217a5d8559a66f86287514232c518d10a335c17e7595615a3149911e0d911a344d72443046c90e34c196688d937c81))

set_option maxHeartbeats 8000000 in
private theorem closed_25_41 : ClosedState 25 238 (0x20000000000000000000002000000, 0x1000000000000000000000005d6402169ca0000000000000000000) :=
(br 62
(k 5 12 0x7b274689ae32c1b22849d1be5f88d15a08312e234699b232cc50d913a344628ad12e7585f97a1be3acab)
closed_25_40)

set_option maxHeartbeats 8000000 in
private theorem closed_25_42 : ClosedState 25 238 (0x20000000000000000000002000000, 0x1000000000000000000000005d6402169c80000000000000000000) :=
(br 77
(k 6 17 0x32433ceb0ea15a15a5089918a3acc70b720c18e324c121c3247f04c8cf31c5b94625c3acd712a0973acab1a60c532413a5b97a35c6997616e32cdf)
closed_25_41)

set_option maxHeartbeats 8000000 in
private theorem closed_25_43 : ClosedState 25 238 (0x20000000000000000000002000000, 0x1000000000000000000000005d6402169c00000000000000000000) :=
(br 79
(k 6 14 0xd718a26c1f4569d616e2b4d91a625c6f8658cf1321c45e8c52c41a65b8cb15a2f4264c72fc3ac5e8bf0bd18a6586b95a5186289b13a20c568df1ae33c408eb17e324ab07596e32c298b11a637cbb)
closed_25_42)

set_option maxHeartbeats 8000000 in
private theorem closed_25_44 : ClosedState 25 238 (0x20000000000000000000002000000, 0x1000000000000000000000005d6402169800000000000000000000) :=
(br 82
(k 6 16 0x699b23440c12b4a116e34c468eb31c6f8bd0c132418e5e8811363ac688c935c15a37c5b9822246b8c92fc3046c889126324688d70df1ae519621a615a2f4d90cb37c9f04c8833642f4df0d61d46b8971922fcab)
closed_25_43)

set_option maxHeartbeats 8000000 in
private theorem closed_25_45 : ClosedState 25 238 (0x20000000000000000000002000000, 0x1000000000000000000000005d6402168800000000000000000000) :=
(br 84
(k 6 12 0x13e698eb3142dc658951321f4cf04a9a61cc759821321f4678912b4196304638ad3244f8ab26c6f8304b71be528d7)
closed_25_44)

set_option maxHeartbeats 8000000 in
private theorem closed_25_46 : ClosedState 25 238 (0x20000000000000000000002000000, 0x1000000000000000000000005c6402168800000000000000000000) :=
(br 112
(k 6 14 0x851261bc5682dceb16234ccf1ae3445d8d917a16e3146c8bd1764f85b8d72ac34c678c10d713a3f8d1146478608d31ae2ecbf)
closed_25_45)

set_option maxHeartbeats 8000000 in
private theorem closed_25_47 : ClosedState 25 238 (0x20000000000000000000002000000, 0x1000000000000000000000005c6402168000000000000000000000) :=
(br 83
(k 6 14 0xeb1c21d635c6c9621b2384bf0688d32dc5f94a0b73846c9521a6658bb0cf1c2638678cb1ae31c468a527c364658c717e5682ecb71961b25686594a6485b8d71be2749b)
closed_25_46)

set_option maxHeartbeats 8000000 in
private theorem closed_25_48 : ClosedState 25 238 (0x20000000000000000000002000000, 0x1000000000000000000000005c6400168000000000000000000000) :=
(br 97
(k 6 22 0x628c91ae11e1fcc70b713e2ec850c71921f44f8d72946f835c588cb2843887d0ca1d46788513a2944d87f15627c5d8c51a2384bd0c5192384bf)
closed_25_47)

set_option maxHeartbeats 8000000 in
private theorem closed_25_49 : ClosedState 25 238 (0x20000000000000000000002000000, 0x1000000000000000000000005c6400160000000000000000000000) :=
(br 87
(k 7 19 0x1d65e8cf0bd11a274b70699a2384a305b9d634cab0e11a6478274d11a6234528811426f89512e18e2849f0df30c5d84a8ad32c548134d116e19e6189b18e384254a117619e26c6395225c6f98214a3ac658df1525383e8cb14e34c618df13a5f8d9)
closed_25_48)

set_option maxHeartbeats 8000000 in
private theorem closed_25_50 : ClosedState 25 238 (0x20000000000000000000002000000, 0x1000000000000000000000005c6400060000000000000000000000) :=
(br 92
(k 7 22 0x2946b8bd18e18e142204658911ae698c321c19c8308d1a617c5f8eb24c31c6985510a1d4618c91d620c498fe05914a224638c934c338d725c10e25c3a89519c9f0df1ae31c6489f17e5382fc648ce568638d70d12f45385b8df27c4b86f9421ae698bf2bc30c638d715a5d831c2e94a2b4578df3042f4578950c12b45393618e34c27ca51ae5485e8d738434c608a917a27cc5)
closed_25_49)

set_option maxHeartbeats 8000000 in
private theorem closed_25_51 : ClosedState 25 238 (0x20000000000000000000002000000, 0x1000000000000000000000005c6400040000000000000000000000) :=
(br 89
(k 7 17 0x1ae2fc304518fe1821ae488fa16e2fc950bd18e42834cb72342fc6391e0d90ce6289511e214970c118e35caf035cd91d65b85e8c528c578b927c31c5f8d31861b24287d09113e5c86c92e1725789b37c37c6c8c71ae538284d918e0643c88511a35c6f95a1a6184428bd1be678588bf19e2b4628568bf1be6c86b92e1a235ca51c25586f88518e35c27c2f97a29cbb)
closed_25_50)

set_option maxHeartbeats 8000000 in
private theorem closed_25_52 : ClosedState 25 238 (0x10000000000000000000002000000, 0x1000000000000000000000005e68061e8200000000000000000000) :=
(br 95
(k 7 17 0x2b48711a3443346f8991a620434c758df2a4a71361a63aca10a71923f8758df1aa3047506f94e344509260ab0e6194388890ea428a111a24cb10df19e304659760bb22c498a11023346891e0eb182678b11763549f08b10a37c668d115a224bd)
(k 8 24 0xcf0438df10622c1b2678f6568bd1d6538304cf17a29c930cf1be58837c678832b44997607714a6685f1162241921643087917a2eccd0ca224458491d6538b10cb0f61e4588eb1766f83aca71966a81be6c94e3544a8cb1522c46490e558608648c11be5687d07599e37cab0eb1a61f4398910f25e8558cf2ec33cb127c1825588917619637c4889913a254678d329c27c6784b0a2234ad0ad3545891e0bb05d90e5589515a6f8d319a688568c90d217c3344592a20c5881e44599e3444e8951626f8324cf19a47837c9327c24c428bb29c29cbd0731121a4588df1d627c5e9561d62ac5488b15a37cd526c1ec1e8d11d627c2c4558810f21ec759be1be33c8f1aa0bb33c568df304648fe1522b4698cf1aa3ac5886f8ab11629c688d52f4a1))

set_option maxHeartbeats 8000000 in
private theorem closed_25_53 : ClosedState 25 238 (0x10000000000000000000002000000, 0x1000000000000000000000005e68041e8200000000000000000000) :=
(br 97
(k 6 23 0x6a8cf254488eb0ee2045e8751061e4a71762c4608608771d6568668bd1aa304478b11a22ecab0d528419e608d50bd2ac9b0c11fc1e43f8911a62ec364bd0cf2849f19219a344428bd1622acbf)
closed_25_52)

set_option maxHeartbeats 8000000 in
private theorem closed_25_54 : ClosedState 25 238 (0x10000000000000000000002000000, 0x1000000000000000000000005e68041c8200000000000000000000) :=
(br 89
(k 6 19 0x1e4438b13546589117a294244eb0d5196698162678d30da234d50b21d4488d117a3248b17626c3642e8d119230c5e8911765685e88f3042c4508bd0b12ac569be1be0047586517621cbf)
closed_25_53)

set_option maxHeartbeats 8000000 in
private theorem closed_25_55 : ClosedState 25 238 (0x10000000000000000000002000000, 0x1000000000000000000000005e68041c8000000000000000000000) :=
(br 81
(k 4 8 0x15a2ecdf0bb156344bf16627c6c8d5)
closed_25_54)

set_option maxHeartbeats 8000000 in
private theorem closed_25_56 : ClosedState 25 238 (0x10000000000000000000002000000, 0x1000000000000000000000005e68041c0000000000000000000000) :=
(br 87
(k 7 23 0x14e33c3b88d0771162f4688e61a61cca90f20ee2946588d3342b4530a90cf32c344df17a418931821be3046591e08734c608eb1be1e4b30678bd29c148831a24d85e8d11a62cc2f8932fc15a2946599e244758d317e1be688c126419624cd128c3446785e8ee2fc3acb330c0ee294d119630c4d9560cf2b46f8cb14e19e34c6894a2fca10cf0a51061bcad17a0a533ca11364f8d9)
closed_25_55)

set_option maxHeartbeats 8000000 in
private theorem closed_25_57 : ClosedState 25 238 (0x10000000000000000000002000000, 0x1000000000000000000000005e68001c0000000000000000000000) :=
(br 98
(k 6 15 0x6a9d624c6582b4669963acd90951664f86597618614c378b319624c6c95e1b23ac5d8b308d142274618d11265786d13e1ec6a9462fc24c678ad1062544e8a30c617e28c4193e2646a8d93041aa758c113e2fcb1)
closed_25_56)

set_option maxHeartbeats 8000000 in
private theorem closed_25_58 : ClosedState 25 238 (0x10000000000000000000002000000, 0x1000000000000000000000005e68000c0000000000000000000000) :=
(br 92
(k 7 20 0x3245d8b137c6a94e3142f4658d51863acad0d524c4c8678df2541162c4598bb37c8f1361b23ac618cb0ea324a1029c6a87b22cdf2fc33c1d4b310222c508c514e14e568c317e26c37ceb1923f821cdf18a254428d528c2ec6c8df18a608568df1461be4386a94e1be5f85f9361be5095204397629c6895a14e6f8611662f428c4398a364af)
closed_25_57)

set_option maxHeartbeats 8000000 in
private theorem closed_25_59 : ClosedState 25 238 (0x10000000000000000000002000000, 0x1000000000000000000000005e6800080000000000000000000000) :=
(br 90
(k 7 19 0x364ab12a3246986a8c114623c4a8d31be598698bd14e30c758691461be5987f0f65f8699a226417e6a86a9462743f8599be344a10cd1863acc50df19a1b4618c513a5d8284df1d6304618d918a354b90d31aa3445c8731b22ec559520df2fc618d311631466899156364af)
closed_25_58)

set_option maxHeartbeats 8000000 in
private theorem closed_25_60 : ClosedState 25 238 (0x10000000000000000000002000000, 0x1000000000000000000000005e6800000000000000000000000000) :=
(br 91
(k 8 25 0x538d332c5e8c519a0c532c5e8cf2443c85c90a1fc354648b917a2cc930cd1a624c679763043ac3c8b31822f45d8cb2ac354668758bf172334a70d6184334659261965d9520eb33c538a912220c3345395634c2b8ad1964c8668eb0ee17a254610721e4548b90eb2cca503344199e4289317a0892f4678930c23ac568c52ec3acb326c2ec6487f17e14e5e8308bf136498568d317e26c770bf2ccdf0d31d62b45487f18a17a32c2b88f1d65d8df27c19a428a90b937c5d9620c517e2e49310a29459849976354a30629d6304698b1093354478bd1762acb505495a2046089f17a3143c8628c119e418991262e4478ab0ad17a3343b89f18a4d8a316a57827c5a9d62e4608b3162334c3)
closed_25_59)

set_option maxHeartbeats 8000000 in
private theorem closed_25_61 : ClosedState 25 238 (0x8000000000000000000002000000, 0x1000000000000000000000005f3440833400000000000000000000) :=
(br 79
(k 6 12 0x3243acd713234c628cf19618624c6795e0fe264539721722647594612a2843e88516a1d4538dd2ec2e4538d3176374b7)
(k 8 21 0x13a11e22cc505d90222c428870ee508dd0eb30c0c92744695e2ec1d4b512a678628a71a2244698c30eb1a211c3487911e34c3988714e30ca12f41ae30c5386b1225e8710fa3744a8cf1a24b834c6186992e5e86899e2d46e8831ae2eca304b98a3444d8a31a62545d8dd14e1a26795a08711e3445d8952bc6e8911862b42f4a306498a374a10eb1462ec6e94e5c81427587b18a3744a8d119c4e8508bd12a3746789d22c1a23acc926c6586e8cf15a3acc30689ae32c628dd19e4986894663830c6897a33c518c712a09719e26cc31ae3446398a0eb33c538a318a5c86796a14e1b4d3264314264cf14e1461ec638b51ae29c5d8d12f429c6b8dd1867586989111e29c5a8b9284648fe1a21ae3746395a0ad3249d14625419e374c91a24b8688cf1ba35cd30d118a244314bb16a19e3446e95a18c6b8c312a31c9b0b91ae3744a89113a34c758cf29cb7))

set_option maxHeartbeats 8000000 in
private theorem closed_25_62 : ClosedState 25 238 (0x8000000000000000000002000000, 0x1000000000000000000000005f3400833400000000000000000000) :=
(br 102
(k 5 10 0x1962546185c9320b934ca30c525c678678c926c24468881172568324a718a33c9f)
closed_25_61)

set_option maxHeartbeats 8000000 in
private theorem closed_25_63 : ClosedState 25 238 (0x8000000000000000000002000000, 0x1000000000000000000000005f3400832400000000000000000000) :=
(br 84
(k 6 14 0x6799230c5c8dd0c9172192758c31e430c4f87511a23c508a70830fa3accb1a24e8648324c51a265829cc926c4689911e2e44f8dd2bc3445c8dd0fa2ec6189f0c65b8d7)
closed_25_62)

set_option maxHeartbeats 8000000 in
private theorem closed_25_64 : ClosedState 25 238 (0x8000000000000000000002000000, 0x1000000000000000000000005f3000832400000000000000000000) :=
(br 106
(k 7 20 0x62867972264af1223742bc9f0c51a21843448d19e0be4784112225c6185797235ca906b95e2443b88526c2ec2546795e26c6e8eb12e538648c317235c5d96a0af13e628d716a344458a71725086186194234c5c97a1ba344628b5132638cd)
closed_25_63)

set_option maxHeartbeats 8000000 in
private theorem closed_25_65 : ClosedState 25 238 (0x8000000000000000000002000000, 0x1000000000000000000000005f3000832000000000000000000000) :=
(br 82
(k 6 14 0x1ba11632c5787b1222ecc90dd3ac4c865835c7b0ee1a45697a2644d8eb1ba5083ac7918e254518b71ba27cb90cb0be1d45b8cd1ae548648930ee1ba578a118e334d5)
closed_25_64)

set_option maxHeartbeats 8000000 in
private theorem closed_25_66 : ClosedState 25 238 (0x8000000000000000000002000000, 0x1000000000000000000000005f3000830000000000000000000000) :=
(br 85
(k 7 22 0x274488470ba2d46e8a3024cd129c6b9d630c29cd304a8b53448f136214678498bd18634cd50932641d6688c30c73544d8d31ba5086b95217617a6b8751ba578538d31323349f0dd29414634c348753442f46894230c678a913e35ccb)
closed_25_65)

set_option maxHeartbeats 8000000 in
private theorem closed_25_67 : ClosedState 25 238 (0x8000000000000000000002000000, 0x1000000000000000000000005f3000030000000000000000000000) :=
(br 95
(k 6 18 0xd10be1b43d8d31720b92f4a30d129c5689516e0649a25e8b7186758618c51465485b8990da31c9b0c52ec2545b89d29413231cd119a5586488514a2d4398d317213224c638c522cd5)
closed_25_66)

set_option maxHeartbeats 8000000 in
private theorem closed_25_68 : ClosedState 25 238 (0x8000000000000000000002000000, 0x1000000000000000000000005f3000020000000000000000000000) :=
(br 88
(k 8 25 0x668d114e3246a8648d518a2d4668a731c05f30cb91a23f86d06887a2343687f11e3145a8c31925f82e46291619c12a1585f19217a21c45087204d319a29c6892e18e18e254cb12e3143c8f61aa29c3147b17e3242e4628c325c408618fe758618bf12e1c44a8d11a64e825c4687104b2844c97a29c688669161ec3989d0c331c5a8629d6354a309514e2fc4c877116354759361963544d8a312a2646993e0f23443449d12e354a903d16a3543489b1522643c8a118615230cbf2ac284428c90da1166a8bd1d62d4618a91465d86189b13a25c5586d14635432c5593e254549ba19a3241f4758dd2e4354758d32845f94a0d1214b7)
closed_25_67)

set_option maxHeartbeats 8000000 in
private theorem closed_25_69 : ClosedState 25 238 (0x8000000000000000000002000000, 0x1000000000000000000000005f3000000000000000000000000000) :=
(br 89
(k 8 25 0x1461746a98a32c6b8dd14a27ceb1a633c2bc4f8dd1021ba27ca51865c8628eb13e3343587f10229c388470b632c4685f13604e8a6659ba136619620e23543089b10231c678628cf2e46986a9623ac990cb172374588a318e26c5a89f1320912f4c30c71861d45e9aa5086e8cb1861862e4468a113e3744e96209118a699461866692e0ba34c5e8b10f23342f4910b519a658cf2ac33c668dd2b42145e86e94e24c6796e0d518a618ab14a34c5689316e334bf)
closed_25_68)

set_option maxHeartbeats 8000000 in
private theorem closed_25_70 : ClosedState 25 238 (0x200000000000000000000002000000, 0x1000000000000000000000005f8c1c20e100000000000000000000) :=
(br 79
(k 6 19 0x34c5889b0ee3646685e94e33c5c89712a2345486e8cd30c34c448d92cccb0db0669ba2fc4a8db0ba598a916a18cb70cd1b61745a8950ea2e4698b717a608658db0b51b6598590fa2dc618cf0cf2fca3)
(k 8 20 0x1ba6586e88b28c448951721466d89b14a18629c668db11a3440aca304494630c468b113a2386192614632c9b33c36c36c3892a34433c618cd26452830ccb29c17c6d9360c11862f82b14a5197e19e3445389319630c4a8dd34c3345c8c31820dd11634c4a946538518c11b65f86c89333c7f0991822fc0dd2544d8b317a5899612618c6c84d8470d25f87f1a2294448cd33c2fc238630de1dcc30dd34c870678d11b65185e8b932c1863444694632ccd0cd1c434c5e8b1374970c30cb1361fc4599e24c13a6594e2e46d8dd2a40830c626ccf1122e46699628c36cdd18229432c22cb114a3445e8db0cf1a25197e19e698f60db19e34461946304790669722740993345499e36cbf1a60852fcc10db2d40d21eccf21c6e8374851b2598678a912a2e4668678a2204468b3132374cb06e90a32c9b0951523645c8cf24cb7))

set_option maxHeartbeats 8000000 in
private theorem closed_25_71 : ClosedState 25 238 (0x200000000000000000000002000000, 0x1000000000000000000000005f8c1c20e000000000000000000000) :=
(br 80
(k 6 13 0x14a36c17a2c4a318224c3d8a50551866599e2a40bd2c4678c315222ccb1821826d8d90c328cbf0cb1821c43f8db15230c2d46d97e3649f)
closed_25_70)

set_option maxHeartbeats 8000000 in
private theorem closed_25_72 : ClosedState 25 238 (0x200000000000000000000002000000, 0x1000000000000000000000005f8c1820e000000000000000000000) :=
(br 98
(k 5 13 0x6794e26c598679822043886e86e90221c518cf11a5b83c8d107a2e4488750d23643f8450e221cbd)
closed_25_71)

set_option maxHeartbeats 8000000 in
private theorem closed_25_73 : ClosedState 25 238 (0x200000000000000000000002000000, 0x1000000000000000000000005f8c1020e000000000000000000000) :=
(br 99
(k 5 11 0x2f44a8dd0dd12a4f85891a25c54996172374b70b51a2598c5)
closed_25_72)

set_option maxHeartbeats 8000000 in
private theorem closed_25_74 : ClosedState 25 238 (0x200000000000000000000002000000, 0x1000000000000000000000005f8c0020e000000000000000000000) :=
(br 100
(k 5 12 0x13a32c5a8c72dc2fc6390e1964982dc608bf334638d31964f8bd0b72e4628d1)
closed_25_73)

set_option maxHeartbeats 8000000 in
private theorem closed_25_75 : ClosedState 25 238 (0x200000000000000000000002000000, 0x1000000000000000000000005f8c0000e000000000000000000000) :=
(br 93
(k 5 12 0xd119e36c31479186254528bf19a13a29ccb0cf1b65b8dd)
closed_25_74)

set_option maxHeartbeats 8000000 in
private theorem closed_25_76 : ClosedState 25 238 (0x200000000000000000000002000000, 0x1000000000000000000000005f8c0000c000000000000000000000) :=
(br 85
(k 6 17 0xdb1ba5b8648d13046781c43e90a16e1646884636c6e89b0f631c5e97e0dd18a6094217e33c668951a22d44389716e314a305f9821f49f06d8dd2dca717614621c4b8c718a29cc3)
closed_25_75)

set_option maxHeartbeats 8000000 in
private theorem closed_25_77 : ClosedState 25 238 (0x200000000000000000000002000000, 0x1000000000000000000000005f8c00008000000000000000000000) :=
(br 86
(k 7 19 0x5b8db1922ac3a87d0cb1b65e8668dd20c16e6e8cd1925286e90e3442dc388a51921642dcab0fe2f45d87d1a65f8374bd10a20c2c8bf1961ac2e46491224434ca91a22ecc70a91b6294468d31763446398619630c6d89711a3744d8d31a25184489d1761f45487f18230c6d8bf06e97a30c6d93e364a10c70cb2f431cb91863346893204997a698771062ec638d116e334c5)
closed_25_76)

set_option maxHeartbeats 8000000 in
private theorem closed_25_78 : ClosedState 25 238 (0x200000000000000000000002000000, 0x1000000000000000000000005f8c00000000000000000000000000) :=
(br 87
(k 8 30 0x6c4984b2b44c85d11a1a2428688cf164448689820bd12634cad112324470ad18a3286d8b718233c4489917c36c468cf18a3e8951660d30be1f4438850ea314bd15624c448c316e33ca31060bd1322ac679a222c328b70b736c3a86d98e34c36cb326c2f45981fc7728c2e88311226cdd0930c712619cbd18a33c418951ba304b9099166374629421ba28c418b318230c678a11024f86e97619236c4a8a5142374418b31a24b836cad0d130436c5e8f61a6374a31765f86e8cf1822cc468c3192274cb0688bd0d22046e8b91122fca3196538d9)
closed_25_77)

set_option maxHeartbeats 8000000 in
private theorem closed_25_79 : ClosedState 25 238 (0x200000000000000000000002000000, 0x1000000000000000000000005f8800000000000000000000000000) :=
(br 106
(k 8 25 0x2eccb05908a27c4188b1962ec4a82343b98a32c810ab12a6895e0fe32c5d8d10d25e85786e8ad11c2c85490e2ac32c6389f2f434c558fa4986e9820bb2b46e8c518e25c4687d196618698970ce21c3687d1a220c638bd0952ecb30c719618e548950c318a2046e8cb1162343f95e18e5586397a1866082c8c712a5994212e1bc648bd10624c598870fe30c548628ad22c509b218e1866e8951661f44d8ab1a61a2448d91964285e8dd1a22ac4f8b309f166508d92d41163145e87d1bc4f8b50c512e4d8a10c717c6e9620b312a6c8bd1562c45d99a1a230c578c71623649904512630c5b86c95a10e688dd0ad1763e86e93612a24458942304a50334b310631c588ce0d22cc4688319a458d30cd2dc264a90d330c628498990fa5285288d2ec2ec488cb2bca7)
closed_25_78)

set_option maxHeartbeats 8000000 in
private theorem closed_25 : ClosedState 25 238 (0x2000000, 0x100000000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
closed_25_1
(br 112
(k 8 28 0x428a310626c229d2578bb12629c4a8db0892dc618c53342dc558579121f4678bb10220c658b30bb27422cad1461543a8c50cb19e4c8b93040b7184398cf17a2243c87f0ea2ecc127c2dc6189d1a22545e8c509d36c748b917e58832c5d95a2045c8538c91021f4950a72645586093e1922e48d0c120c5e8cd1261962ec609462c4d90569b25086c87910a274748d11b63344d8578db0fe4f8cf16e2c42b44d8af1562343c8b119a5d94a0953346c8c10c12ec2ec5794a2dca90479823346c8bf18636cb50b11462b43a8b318a6e8d7)
(br 108
closed_25_3
(br 111
(k 8 29 0x38c2f87b12e164638691463143e88d1aa1c636c3687b1aa24c4b88d19a2cc0e332cb121c6290215e24c628db1664c8d70973241862acb113220c498d71a636c6493a1921944a8db18a5b85a8cd1ae29c4e8d316e3246288b1562c4638f20cb19c57858902334518790e611a3544f8cd1ec3344b916324334b30c25c8334b919234c4c84b8b51a6314b11562dcbd02e4c31aa3584b0b62f4398c91a61b46287b0fe1964b8a70c31aa458930b518a5d8648c335c30cdb0b51c62ec6b9361aa5586a9665085e8b716227c2f4a10b31c65c8d71765281bc4088330c4f87d18a24c5185789526c6d8578f625c4e8bf14a2dc28cb919a35ca90b31362ec528648c30c32746294238c638b917a568e9)
closed_25_10))))
(br 116
(br 112
(k 7 23 0x8f0b31fc4386097e284538538d534c39c17a668c11862f8a71a632c3345e8c320c6e8718b321c5095e0af334699320e70de1dcc11a62d42f4831aa3747193e19a2f4204568c914e5d8d51ba38cab1b60e3334698c10e718a4f8c30c12ac6a9461a63346a8b31c636c6e94a1a6304718bb0cd12a5586990e182528d516a374a90e717e34c478dd2c4156374cd1a62c4334a516630c738e32dc304b9)
(br 110
(k 8 24 0x33c388648bd1623f8598cf12a3346c94611620c668b521c364668911b62d48f08d1661ac608c91621d4679860b130c478a30cf2f43e8db25c25c2f4d935c33c6d8b312e18a2d8710cb17c228d71823246193619630c3a88f1ae1f4668c917a2848106597a334598e513a2d43a8811ae26c314b114236c9f0eb354394588d719e5c8588cd182314bf0458d71b24681ac4a9b233cc30d91ca1c86788f19a3247f0e51b25e8b91aa528758cd1ca294588d91ae5483acdb1663343f8e513e2f46c8d718656860832c9d186304c51b610a32c478fa10a32c9b0c92bc364294451923948b0c1116548d72ac364658830e60be3f8a51b62443648b0b51664b8b908b35c30c6a94633c72867952186568bf1361ca3147588b2aca704e88b32c5e8c314e28c3947595e1d6334b515235cb7)
(br 109
(k 7 19 0xd31ae19e35c99192294568bf0eb1464685688d1823244e8d722c31c648a311a2946b8eb29c1aa22c851424d8284568b914a5f8d72a4558758bb0cf1766486995235c6086b95627c5195e2dc1762745f9d630414e758c11562fcaf11e2dc6a8d72f42dc4b8c712a2b43f8a91a61a61e48f0bd29c468a1364364cb0488d3364548c10d331c34c6517e324c5)
(br 108
closed_25_12
(br 107
(k 7 20 0x344618cf05a89d16e598cf18226ceb1a60eb2cc528c91a234c8b0b50de26c618eb19634c9f0e71a6354a30eb2ac344698eb2b42b46494e0ad3ac738b51a6354af0af13e11a2c4619420c91fc58922162608ad08d1a64e8558c90de4a85694e14e5198e0e625c598cf1822d4538a315a354b90c338c3446184d8711a230c67916284bd)
(br 90
(k 8 25 0x1763789d1962bc1961c4c72dc16e638cd21c38c12a638cd2dc5991a1d40bb334c91ec0d21fcc719a38c990c72a4264629a61321d4b9025c5f0566586295e1f45c9ca1ca38c5d89716e2a44285d29c1964c94228c13c628a911623c3f87b12e28c688e31ca588728d327c116578a119605d3946392e27c25c7d1a66184d8d30c72bc31ca11722c4688c31c639427c689766a829c639961aa508d10b31a2429d61ca1f4588a10d128c4f8728cd25c398d514e1c6578c31d65e86489b1ca1d43245e92e2743d8b10c9254438c517227c518d31a23acc1)
(br 88
(k 7 19 0x851962fc728659a60cb34c7294a18e3945f89b14a28c6297207f19220c4589d17e6385f9ca19e5188f284214970d313638c9f07f13a1c44f88f0ea2a4629ce09d19234c951121f4458ab1663944d8c50d31364f8bf1466083388111a31c4a8a31362cc4b89f192314eb04b8c71d6154548d121431ca11ce324d50eb1ca1fc6a85f92e344558c118639cbd)
(br 106
(k 8 24 0x668891c6394648cf1a60a92ec598c939c1d63247290a39c488d31dc2cc468ab152224718e51924d8758e51222b49f0e52841ce1e4bb1922645987b11a20c4d8568a7244758698c319a38c7709919a458678bb27c254ab0eb284af0c317616630c6489114222caf15a4785d833cd319a27c648b339c3b8a11c6394b90192468ad3ac698a913e578e73143ac6688311a2e44d8e51c60971062f8cd1c657853956314508c31a25e8668d30e621c6185d95e314528a11ce5f817c668c91522acaf03a9322a46188b2145f8648c30ba2347585f0e2192538911522fca112e2ecc7)
closed_25_21))))))))
(br 115
(br 113
(k 8 29 0x30c5b8e631c4f8bb1361e431c890cb1622ec598e11b624c6792217e284628bb1362244f93a18e30418a6093a16e144498db166268b913e33c970891363843689121c30c678e117627c4e8db21426c4b8cf16227c0bb30cc1274831020791b64e85c89114233c6d8c925c4f89b1fc314658fa2ac1b4398b513a2f43f8c517e4c8d70324b514231c8f0ea2cc558b90fe12a3242f90a1e44383a8fa2ec4f8cf1ae6985a88917e33c418b313e2045d8478830f2708cb1ae36ca30c910e28428c830d32545c89f1c22c4558db1ae528628bb18e294618c91b62e42ec588b927c4e8e11ae548518548a317e638991362cc558d7172384ad14e12620c3c8bf15a204678e117629c3048712e11e31cc30e1294384a90d32ac4f8d71b6578dd)
(br 107
(k 8 29 0x759aa23c4a8bf16a32c608658952640af314eb1a2498d30932dc708448e118a3046697616a32c678ad2cc3545d8c115a1824597a17633ca30e11823144c8bd16634c9d0c513628c4c8d316633c5e8d11c24385d8cf0cd1a22ac891662745e90636c304658eb1261c42f47f19e36c6892e19a3ac5d86092a33c2ec791021d62ec931662742ccb72c46e81822c8890fe1e4eb1a61a65e8e118a36c6e93e0c53ac304bb0eb27c5889b1a23747094217a36c508eb162314708dd29c1762f4c11d62c4688dd2940ee2c4c11a62b4498a714633c598db18a384c3)
(br 112
(k 8 23 0x17e728c50df1964883087511229c6f8b121429c950df1e42c45e8df1dc192728df1aa3144887b0df24c30cab0da3f8d119e2cc3546086a8c12ac37cb10f2182428cf1a2458538c519614e458459262ac2e4bf0df2ccbb0cb1a222c21c498f61864286195a1fc2ecc11321325293a1662ec6f8ab1a25a82fc558cb3046f86296a2cc1cc3c89327433c628c91fc196448cf0e61e45997618232c6494a1be5093e0df1a27284e9761965986896a1964f8d528c304658df1722d46486f8cb156344bf0da17e21c588ab2ec3245f9421a24e85f8c91965695217e2a4608394c51be408ab1a219e344990df1a25a8a513a1824f8b70b330caf0af196274dd)
(br 110
(k 7 22 0x16e2bc6d8ad1561a23345790618e334728af24c5285f9523546f8728659562944a8df1b62a4b10c91b631c6892e1622a4b90b714a21c2dcc71be2bc9d06d9121645586d9521e45c93e17e1e44f8b90fa2a46a9461ca3546f8af17e1ac5c86d9462aca70df18e36ca109516a1e4568af10237c5c86f94228cb30a31b622c5888914e1e45c8831922cc6897a1622f45588514624c4789b17e32c578b30b337c538b914a36cc3)
(br 106
closed_25_22
(br 89
(k 8 24 0xdf17a314678658df0bd19e1f45f1b65a82e4df1e4394648cf2c41ca5b8df1962c44084d8d22ac17cb521437c628b50c916a659160e52dc658c51be344970629be2dc658628fa18a324831a275836cdf16e22c4286d91e32c648cf30c0df1ac6d9962dc618cf1a618633c659623449d06d9be5784e86492e2e45a8648b517a758af27c1862f4db11232c67885116324394d32b417234c6d9be2b4648d12841741d4bd11e1b43e8df0db29c3449d1ca1a46784587513a6585e8d125c56834c688565b85a93e5183249110a20c3682b4c919621c891a615a3a8b10b130c758df0cf1be508a315e6386385194233c6f8e52fc34c3e8cf0b131c5f8af15a2846192a13a1a4638e51d62846d8cf17e1be36cbd162254bb)
closed_25_31))))))
(br 114
(br 117
(k 0 0 0x0)
(br 112
(k 8 22 0xdb1ae13a618d50db1be4d8618c10c52f46b86f8b513a499761b630c5e85e8cd11e1445a865186498df2dc2e45e88716e334628890df17a35cbb06695a344a5186364af05e8c329c628b70bd1322a49b0bd1865685e94a14a578304bd15e37c499764f8538d117a36c5c8af15a324629420df1ae5c85893a1a25288f0b10c61d4568a518a5d8b713e126608d528c37c6d8d71762246c8c9186304548af0b71864d8a12ac1aa318370b6324628c110a2ec4686a8c124c6f8ab19a1821945c8a918a448448a90ea1943e8c51462ec9f0df2bc28c6089f16a2a46296e30c24c5586f16e3245189f0ee4797e0c32dc448bb16a37c6d8609720c924cab03f8bf172608db1be4d830cbd0fa37c6d93e18237c6d8ee2945789d1a21762dc458a518237cad146364b3)
(br 108
(k 8 20 0x2fc508658d525c16a5f8d724c5e85f8dd1ae4585e887132304658d118a354a3022c628bd1825f87b1f4478d11225b85b8bf18a374a715a0c932c6e8cf0e62fc33c8b18a5586a8e31322a4538c516e2446e8ab15a4f8db04e89132c25c6794632432c7117a2146086b8b71824f836c5f29c29cab30c36c6b8c11a20fa3044f8bd0d636cc30cb18635c689522c4a50991622dc6486097e2f43f85f8c922c47887065986344971c619e5585f8d719e4f8ad0d129423c4f94e14a5196617a36c608911aa1aa30c518dd27c2f4b70d724c2dc689662b430c518ad16a294598d11ae4b868962314b9)
(br 106
(k 8 23 0x13e3246386595e33c6884f9760d72844f85a9c633c5784f87f1422f4b91b649827c6094233c6f8bb1b617636cb90cb2946393614a20c4f89b17236c344bb22c31c4f8d111633c5291217637c488611921bc4586496a34438caf19a43838caf18e27c31ca111226c678cb2142e46b8d119e304669620af19237cb91c61c6448870c73446791e1be38c38cb50fa2f46d89b0c92ec324b119a5382bce31a233c29c378cd0e2224cb1ae548508a919e19e588bb1921b635c678cb224609561a22e44c89f19e31c264af0c711232c8b19a1c6344a70fe19624c718bd1b6508668b91ae5482ec8d0fe5595a0d12bc608cd1b626c3045495619a23c458d12e4588c72dc1bc528df1561563e8811422242d4cb1921121743e88b176538cd17a2dcbf)
closed_25_39))))
(br 113
(br 109
(k 6 26 0x34453899142354324850f21823643986d10a3449719e0cf3047d0c32443f88d05f94a1f44893a3845185c8a11c25482fcd92042b45f8c71c2364af0e126c5585f9622cc6b8648d51b25d8dd)
(br 110
(k 7 18 0xb3172698df0df1a63145992a0678f2354438b937c830af15621c5c8e119e48832c598b71726f9621be34c5b8e11662ac408b91623149f17a18a2d45e9b232437c6c8d312229c5886493e2bc528b92a433c5589116232c4a82accb294548d917a17a4f85e96616a708d528c37c5c8c91521be598e11aa568364d31562bcbf)
(br 106
(k 8 22 0x1b2304b31722b44f85082049534c6c95e1b227c34caf0af23c192699361fc2bcc12a4618314d31b230c608bd0fe2cc568b913e17227c912ec1662bc5c9a615e1fc4797607d3048314227c6c8d125c1926995635c2e45d8810b9176488d319e26c2bc6989b0da1e4688cf2542344b8d71562e4a91b26f8448bb1721f4688cf15e284708b32d427c608911562045c8ad0d92a46b8b52642cc6182685f2bc4086f8e11b22a4830df2e45a8c90d927c2546c8b313e2f45597632c8506588534c24c688c31722d45695e538658d319227c538698a12bc558df166079364ad186344a5)
(br 90
(k 8 26 0x34c7597e0eb2fc6c8d119e4a8708f20eb2fc5e8d11dc0bf3649d1d61d4508fa182598708bf1661c24e88f17a5183647597e3848307097e3f8688cf24433c698d92bc3643accf0ea2c44c8911a24b833cc116e63828c48895162688bf132284639be16e264698df18e4d8578bf1c226c6c8b318e5382dc790eb17a3644b8e128c146689be1be588a72ac17a364b717e37c5087b2ec1066f8b30df2f41d84798216e384598c51e433c6f92a31c37cbb04a9823149b0832acc30eb1b254823c678691d618c3b8c50de3645e8759365b8498d917a3acc108f0ea2ac629866485f837cbf1224c8c511a2ec708a715e324b9)
closed_25_51))))
(br 112
(br 110
(k 7 18 0xcf1a62cc478d71922e43ac699822d419e668c11362d47596e07f34c668a71ae36c7595a0cb16e7587f1aa1cc488b5162314648d71b64f824c5896e2846486994a2d44f8d71b6548698931ae2c46086996a1a65489f1721625b8d528c3acab09319a26c518679222d4334db0c51b64e8698cf1961fc0ea2b8792cca50679a63aca10cb16a2f45b8c527c33ca90eb2acaf)
(br 109
(k 7 18 0x2c4cf17a19e2c46f91e17c34c891022e45486f97e19a1be34c6699e2045e8bf1723642145c91e57822c4e867254658bd15e1961fc5f94e558c30df1a6254629660b337c2b4af12228c548d916230c5f93e06999e204851962bc224a917a2e46296e0b7334364851222c44e8b317228c6885987914e2845b8bd1b25785b952528d7)
(br 107
(k 7 22 0x950b7204448910fe21c3646593e1a6468d50a737c1be658d916a4585c8a715a37c4686d0f234c588d528c3646f8ad11233c6894a2fc30c6a8c51a22fc659420a73643f8911be28c2988d0c11dc448c31aa3446790610237c5b8c519e2945c8d524c558538890ea30c688cf12224c5886794a2acbb05d9be34c6093608919e2c4388a110e324499b22ec364a515637c364c31a64e8608d31be17c468b513a3444986f9061a2528b914e364af)
closed_25_60)))
(br 111
(br 109
(k 8 26 0x1922347595a28c314471323443e85891e0ee6a824cc933c34c678ad0fa2446c94e0f225ca907598e1b25687d17e2a4a50d918a33c758d12dc2fc528d31d65d8132569923646a8c50fa244518a519a30c5b8499764182c4c507e1d44c8d51462ec758ad14a34c810bf1522ec588eb2ac29c6c89114a2dc638ab16228c6993a1b21d6538d31762dc9f0a509b0de2745295a214268bf0a90fa2744a9a22ac4f8a31862dc6c95e12e34c31434cb113e2a449992364364c31aa29c5d8498bb294758ab284126668ab062891162668d526c5f83549330c2d8a10a13ac5796615e26c638ab0ab204418c317e2cc1d4358c30fa3348d0c315629c549220c33145394233ccb)
(br 108
(k 8 21 0x33c6e93a2e45f8d119625420c5b89508316e4e8dd1ae23ca90b919e32c4a8dd29c5685f8c70c2344478dd19e4986e8810ea1dc688c516e35c5f89718e5185e8d718e2dca50d119a324538b70c32fc5c8bd09728cb10b117e3341ae2f4409864b85f87923c35ca3126294678ad2cc1b4678d118e1ae598a51624c8568b30cd32c5b8bd17e1964385f8cb30c3445e8ad17e518a506510e374a92ac2c40d8631ae1ae528669662dc1c8ad18a264678ab27c2cc628589721864f8618d72a4568d11561ba2e4a52841ec5c8b10c312a458c90c928427ca51262344089115233cd5)
closed_25_69))
(br 117
(br 107
(k 8 27 0x2245f8d919208234c6093a19e4889916219e304658691122044c82e4632c43c87128c598598b11a61f4678af0d90b64e926116224698750fa32c4693e16e24c4c9aa15e1c4354629264d8658599461c44e8cd1322e45794e1622245c8cf19a274bb05b9b232c6285b9261f41f45d8cd35428c4c8bf12a3b8458a716e6786a93e43832ccf11a3345d8d520c32c4c8d50c91624392e071102628c917e334488bb13a2645389f16a5586a87d09d1965d8c11723244a89f1a6264ad0648c12bc499b61962e4578bf0d52344886295a36cc7062853126264d51b627c3e8b90de12e2ec4e9623645a942162324608930d91b65c8a115a31ca5)
closed_25_79)
(k 0 0 0x0)))))))))

end Case25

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro p hlo hhi r hrp h3 h16 hx
  have hp : p = 23 ∨ p = 24 ∨ p = 25 ∨ p = 26 := by omega
  rcases hp with rfl | rfl | rfl | rfl
  · exact solve_one 22 (by decide) (by simpa [Nat.shiftLeft_eq] using Case22.closed_22) r hrp h3 h16 hx
  · exact solve_one 23 (by decide) (by simpa [Nat.shiftLeft_eq] using Case23.closed_23) r hrp h3 h16 hx
  · exact solve_one 24 (by decide) (by simpa [Nat.shiftLeft_eq] using Case24.closed_24) r hrp h3 h16 hx
  · exact solve_one 25 (by decide) (by simpa [Nat.shiftLeft_eq] using Case25.closed_25) r hrp h3 h16 hx

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4.result
