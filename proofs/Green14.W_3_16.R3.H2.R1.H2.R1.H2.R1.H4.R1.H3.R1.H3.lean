import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
import Mathlib

-- Proof of Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H3
-- Credit: @GusEllerm

/-
Branching certificates for `Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H3` (single unequal reflection pair at `p ∈ [85, 90]`).
Lane-parallel bitmask unit-propagation engine with mirror folding adapted from merged
`Green14.W_3_16.R3.H2.R1.H2.R1.H1` by @bigdegenenergy / Michael Siebert.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3

def F0 (P0 : Nat) : Nat :=
  match P0 with
  | 84 => 0x3ffffffffffffffffffffdffffffffffffffffefffffffffffffffffffff
  | 85 => 0x3ffffffffffffffffffffeffffffffffffffffdfffffffffffffffffffff
  | 86 => 0x3fffffffffffffffffffff7fffffffffffffffbfffffffffffffffffffff
  | 87 => 0x3fffffffffffffffffffffbfffffffffffffff7fffffffffffffffffffff
  | 88 => 0x3fffffffffffffffffffffdffffffffffffffeffffffffffffffffffffff
  | 89 => 0x3fffffffffffffffffffffeffffffffffffffdffffffffffffffffffffff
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





namespace Case84
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 84 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 84 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 84 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 84 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 84 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_84_0 : ClosedState 84 238 (0x400000001000000000000000000000, 0x200000000052904100100000000000000000000) :=
(br 96
(k 6 14 0x18e2ec698dd0dd28c324cf1d219e2dc579120c934c5d8b727c6a8324cf1d23346a8dd06e90a354af18e38c9b0e91ba234428730dd28c3749b13e2ec4595a16e598df)
(k 8 25 0x488d90639ce24c2d88b19e2746a8d914a598e90dd2ec1a633c438dd2b45288912e20c112374359a6518264439a633c951b25a86a8cf11218e5a87f1c64d8748dd19e22c598590f22243887b1362944a87f1ce5f86e88f10e3543f8e71c658838c851262c43e88d1ce15a354a31222ccc30d31b22cc428951061e42b8e31aa23c2cc679322746e8bf176648618c910239c748b51621d24d8911c666826c3b89330c448ad0c316c5d8cd122294749be10a1923348b0f224c1663a4cd23c678598e911238c9715a2fc6e96e0bb28c6f8d51121ba5b8518b71921d44397e1a63645b8df1c6568439860ad34c6c8bf33c9f0e908f2044284b0d62ec5b8a511238c6e89511631c3549113e1924d8d92bc28c6c84091e38c6f8930d92b45a8e919e3342b47493619234c6e95e1d2618718dd18e34cb10cd1a632473881274bd))

set_option maxHeartbeats 8000000 in
private theorem closed_84_1 : ClosedState 84 238 (0x400000001000000000000000000000, 0x200000000052900100100000000000000000000) :=
(br 98
(k 5 16 0x6788115a304458970d31be3749f0cf2442f4a51aa3347386e8c91ce598748b124c2cc6995e1a638cbb)
closed_84_0)

set_option maxHeartbeats 8000000 in
private theorem closed_84_2 : ClosedState 84 238 (0x400000001000000000000000000000, 0x200000000050900100100000000000000000000) :=
(br 109
(k 5 11 0x254af1622fc628e70e728c176478891662bc619261ce5687397a1be2f4428e915a2fc9b)
closed_84_1)

set_option maxHeartbeats 8000000 in
private theorem closed_84_3 : ClosedState 84 238 (0x400000001000000000000000000000, 0x200000000050900100000000000000000000000) :=
(br 80
(k 7 19 0x13a568d537c10a25cad34c354791d236c6e8738d516611e648db1be608354450be1e44484b0ae1926188b1b65785d8af1aa36c7398a18236c4b88909e26c3b8d318a24c488df1ce668748e31aa0e337c6988130c4a8cd0e625c738db2d430c398cf16a244718c51be1fcbd09719e374738df16a6c83d89111e3546c87719e3a45e8dd2dc364458af0f61cc6689712a36c628c91ce2dcbf)
closed_84_2)

set_option maxHeartbeats 8000000 in
private theorem closed_84_4 : ClosedState 84 238 (0x400000001000000000000000000000, 0x200000000050900000000000000000000000000) :=
(br 92
(k 7 17 0x6c8e71c637c51893050982354528cf09639c6e8911be5986f98616630c6f8a311a3a46d92a0dd19c6098e1662546e8e71be30c498e30cf2b46d93a0d53343384317a38c6f8c718a24c6e8911b2578668df1d231c528e715e36cbf)
closed_84_3)

set_option maxHeartbeats 8000000 in
private theorem closed_84_5 : ClosedState 84 238 (0x400000001000000000000000000000, 0x200000000050800000000000000000000000000) :=
(br 104
(k 6 19 0x6c8c11b639c136668bf2bc6a8c717624c31cc30d91763746091a1ce2fca30c31ba2345f97218e2e46a8dd24421c4c8bb11e10c488b11ba4f8618c72b4334c50b71863546e8e717e508c9)
closed_84_4)

set_option maxHeartbeats 8000000 in
private theorem closed_84_6 : ClosedState 84 238 (0x400000001000000000000000000000, 0x200000000040800000000000000000000000000) :=
(br 112
(k 6 15 0x1820bf334890a50f227c648a317e4d8b91b21922e44389911213c3c89317e6786792a1d236c679420c9364609663742c4b7)
closed_84_5)

set_option maxHeartbeats 8000000 in
private theorem closed_84_7 : ClosedState 84 238 (0x400000001000000000000000000000, 0x200000000000800000000000000000000000000) :=
(br 114
(k 6 16 0x30c708c915e182598478ad13a1864489b182418568c10b32146f8d51020e46c8cf23416e578ad17a2e4608df2842dc708cd2fc30c6f8d519e2fca318a0e12dc6f9621c2364b5)
closed_84_6)

set_option maxHeartbeats 8000000 in
private theorem closed_84_8 : ClosedState 84 238 (0x200000001000000000000000000000, 0x200000000420886180400000000000000000000) :=
(br 80
(k 6 16 0x1d220c6988912611c6c8950bf3846a8df06d9165a8608db1ba37cb307489334cc70bd16a22c3f87d11a2546f8e113a2cc478c132c274bb)
(k 8 24 0x36cad0d3374738df1aa12c39ccb0bf12e37c7d06497e3746a8df1fc0df32c69962364951a217a39c3985e9b226c418e90bd3746a88f0c11ba3546593a34c1cc5f9a25386e8a713a21c568d90ee15a738d122439c3a4cb1a6374448d1182468344658c934c9106d94e26c698dd17a1b63f88d122324192658fa37c0fa658db1ba34c6f95a15a374d127c17a3246a8dd1b64596a0588c915a158588c912a29c29c8d1b4688070626998e0bd0fa4f89312a17a5389716a3646e9c21aa3744288112e37c354738df2f417a608df1923546c93e31c18e6e8d51ce3448d16a17e709560dd0b23248b10a31c2f88909632c2fc688e11a61ac5393a0c922cb50d32446d82f9be1be2d4458dd26cb30d51a22fc568e109f1a224c7486b17a17e558ad0c61bc708db0e64e807092244638df1b2374bb))

set_option maxHeartbeats 8000000 in
private theorem closed_84_9 : ClosedState 84 238 (0x200000001000000000000000000000, 0x200000000420886100400000000000000000000) :=
(br 91
(k 6 18 0x6a8951b60aa34c4b8bf1b65687f11a1b23a45a94237436cb312237c7084e8e91ba324709760d51921a43793a2845d8b51ba31c698db1be3849f0d91d23743c8751222cc6f8db1a6538698e11be374c1)
closed_84_8)

set_option maxHeartbeats 8000000 in
private theorem closed_84_10 : ClosedState 84 238 (0x200000001000000000000000000000, 0x200000000420884100400000000000000000000) :=
(br 97
(k 6 16 0xd109624c3e8c11be36c658488db2cc3f8688bf2ac538658d1083354568650f634c6f93a39c2fc6c8831122d4638a71963a4b10d91d22c4bb)
closed_84_9)

set_option maxHeartbeats 8000000 in
private theorem closed_84_11 : ClosedState 84 238 (0x200000001000000000000000000000, 0x200000000400884100400000000000000000000) :=
(br 113
(k 4 13 0x708df18625c538b51162f437c9f142244638d3)
closed_84_10)

set_option maxHeartbeats 8000000 in
private theorem closed_84_12 : ClosedState 84 238 (0x200000001000000000000000000000, 0x200000000400884100000000000000000000000) :=
(br 82
(k 6 14 0x16622c6c8d51223842fcd31c60db2146c96e17e36c718d130c34cc70c318e7386a87f18e2dc6e8df2ec0df1d4bf1c626cbd)
closed_84_11)

set_option maxHeartbeats 8000000 in
private theorem closed_84_13 : ClosedState 84 238 (0x200000001000000000000000000000, 0x200000000400884000000000000000000000000) :=
(br 92
(k 6 21 0x638bb11e39c32c478630fa31c9f1d218e498db1a236437ca70cb1d24b88b16a3741fc6e8831be38ca50d938431c6d9361c6558538c71ce37cbd)
closed_84_12)

set_option maxHeartbeats 8000000 in
private theorem closed_84_14 : ClosedState 84 238 (0x200000001000000000000000000000, 0x200000000400880000000000000000000000000) :=
(br 98
(k 6 22 0x5088b11e12c5c8d10d6294718970d530c6f8738c310e598d90d51be5d85d8b31062e43b8df1c64a8910931be39c618e32b42b46f9921165a85e8e706a2545d8b51aa53837c6e96630c638d317a38cb1)
closed_84_13)

set_option maxHeartbeats 8000000 in
private theorem closed_84_15 : ClosedState 84 238 (0x200000001000000000000000000000, 0x200000000400800000000000000000000000000) :=
(br 103
(k 7 18 0x790a70f22ac5d93a1b23848d1c61c25083c8e91a25f8d318e1722345f85d0bf27c6c8a11be31c438e31765e8508b91d229c4c8d917637c638e32542e4688c317e17e5e895182528608e91961b232c5d92a224529620658be24c4f9165a8c5)
closed_84_14)

set_option maxHeartbeats 8000000 in
private theorem closed_84_16 : ClosedState 84 238 (0x100000001000000000000000000000, 0x200000000606881810400000000000000000000) :=
(br 91
(k 6 16 0x4c99a2d4478638b52342e881146384538e51c61b25e823cb51ca2f4a10950ea1bc538e51c65c86c8a10e61d44a87d10e2ec4c8e51a638c9d)
(k 8 23 0xad24c2d8e11ca172384388e729c2d47d0a71262e46691618e1ec2d8cb0ba394718910fa22c8f02b47531c6c88b0fa384668e325c3347285b11638c658d91c25781c65798e394368710d63342d8cb12e3847f0711962e4708d327431c708cd0c734c5689d0fa16c5788b1ca172384cb2841ca658af2f432c6988505624c318579422e4568e110e1ca538d926c39c708e311e1742547d0de22c4b8370579963549d0d512a468991b22e4394d30e52443344888d1021f4438e71a6384c72ac1b22f4d51c22e43b88f1222843f8731c631c31c6993a1a631c6c9565d82bc5e9ca364738c70d925c1f45e8d52d42d44b8d526c69831c8112a22c4889b17a3943d95a13632c718bd28419c3c87f0ee3945a88b12232c2d8e7234c30d51ca334618668d52acd10e318a2ec688d913630c3848d0cd2f417a619ca354a3))

set_option maxHeartbeats 8000000 in
private theorem closed_84_17 : ClosedState 84 238 (0x100000001000000000000000000000, 0x200000000606881010400000000000000000000) :=
(br 95
(k 5 16 0x19a0e5334bd0da214518d318e21c618d10cd1a63949d04d14e31c688d331431cad0c539c39cbb)
closed_84_16)

set_option maxHeartbeats 8000000 in
private theorem closed_84_18 : ClosedState 84 238 (0x100000001000000000000000000000, 0x200000000606801010400000000000000000000) :=
(br 103
(k 6 21 0x38936354cd18634c2f4618af09a254a117e2dc6385e94e32c176408590fa1cc4b8bf0ee2744a8bd16e32c639720d33545e8cd22c2fc4e85b17a468638a712a2dc4587f0fa25c658e517a478d10d11aa518e3)
closed_84_17)

set_option maxHeartbeats 8000000 in
private theorem closed_84_19 : ClosedState 84 238 (0x100000001000000000000000000000, 0x200000000606801010000000000000000000000) :=
(br 82
(k 7 26 0x651a61ccbf11621c10c368970ea2fc468810d61fc4e96e28c16e6592a1e4708e30d90ee1e4328d31c6618d50bf3147383f8d91c6394b50bf2e417e658e112e1fc718d91861b2518c51ce5e8628cd1b22f4930d31aa1fc5f9761a6354498bd12e334cf)
closed_84_18)

set_option maxHeartbeats 8000000 in
private theorem closed_84_20 : ClosedState 84 238 (0x100000001000000000000000000000, 0x200000000606801000000000000000000000000) :=
(br 88
(k 6 24 0x34caf16a1fc4b87b0d63446a88f10238c728698af1ca5b86994a0ea22c3d8c31a238c7d0e736434c7393a1a6294cf08f1c634c679461ca2d47397a38433c6993615e394bf)
closed_84_19)

set_option maxHeartbeats 8000000 in
private theorem closed_84_21 : ClosedState 84 238 (0x100000001000000000000000000000, 0x200000000606800000000000000000000000000) :=
(br 96
(k 7 20 0x56986384668bf1ca2343847f08517e4d8708c31a6254a305299e384669161ca558718a31a65d8738cf34439c588d11ca4984d8a31c634cc50cd17e1d4698d111a24c26895284284138390ea3145188d19e1bc30c9517224c7098e0e72b42e82504e2545186312e31c3f8a11a2394498c51162f4a708d09a204438411621145d8e11ce2ac3849305b1ce3349714e2845f8c50e331caf)
closed_84_20)

set_option maxHeartbeats 8000000 in
private theorem closed_84_22 : ClosedState 84 238 (0x100000001000000000000000000000, 0x200000000604800000000000000000000000000) :=
(br 109
(k 6 18 0x6395622c4c86c91a24c4b8b11c234c4882bcc72542f4468e128c6085e8a712a508e306c91a25c4c89b142224628e12b4314a5)
closed_84_21)

set_option maxHeartbeats 8000000 in
private theorem closed_84_23 : ClosedState 84 238 (0x100000001000000000000000000000, 0x200000000600800000000000000000000000000) :=
(br 110
(k 6 27 0x16e2fc468610f6204669ca25c2fcaf05e96e418ab0cf2644289d0e526c5382f4cf2847086698a254608b515a36c6c8d5)
closed_84_22)

set_option maxHeartbeats 8000000 in
private theorem closed_84_24 : ClosedState 84 238 (0x80000001000000000000000000000, 0x200000000700c02610400000000000000000000) :=
(br 85
(k 6 24 0x344708e532c3888515e18c458811ba30432c608812244f8334d11223a88717e15e24c991be1ca598e30df18238ca11b61322cc4f88717e394258db14238cc5)
(k 8 28 0xa71b63747195a3443946e8db1223847195e1963044c8931ba25c810e314e32c850609c63846d8d121c3842b4cb0cb22c408851c636c890af1c636c6993a11e38c36c4785529c36c8108725c3f8e11ca5c8394cb0e52b4719661c61c2324478d31ba18c459821644485692636c6889119a1ca344b928c2cc3448f19624c5186f19a196468e131c11e32ca70c11963442c9724f8568dd1c2394688cd14e0c938c4a8e51ba1bc458d1304304598db2e44f9420911a23348d0d21cc3f8e30e51c631c7b10a1bc388810658c92cc479160fc4386392e1c64c8dd1c21a2324498dd0b21c47086128c5089f1b65a82e4e51a231c478384e518e508b310e1a231c9f0b32744c86396a36cbf0638c113a6589f15e3445f8729b62cc3046889d10a2bc5994e1c65086597262832cb30fe24c4386295e1b64789714e28c4f8a11ba334df))

set_option maxHeartbeats 8000000 in
private theorem closed_84_25 : ClosedState 84 238 (0x80000001000000000000000000000, 0x200000000700c02210400000000000000000000) :=
(br 94
(k 6 18 0x1a61bc6d86992222436c719563947085697e1824f8608e31c438cb50db264394c51be0bf37c6d8ad13e5c82e46d9463846f8cd29c37c9d)
closed_84_24)

set_option maxHeartbeats 8000000 in
private theorem closed_84_26 : ClosedState 84 238 (0x80000001000000000000000000000, 0x200000000700c00210400000000000000000000) :=
(br 97
(k 6 18 0x2b4648cd03944f2b46693a1cc6086d94e1323046590a224304d307296629c6d8bf2e42b46f97a1b637c5986f9721be628bf2842846d86913232c3e8cd28c2cc7295617a324e30c91b628c498ab12a2ccc7)
closed_84_25)

set_option maxHeartbeats 8000000 in
private theorem closed_84_27 : ClosedState 84 238 (0x80000001000000000000000000000, 0x200000000700c00210000000000000000000000) :=
(br 82
(k 7 16 0x5f9ca36c6488b0df2bc2fc9f0519a232c6f8e1126608579c60af10e2fc649a2234708b531c37c728dd27428c608df2f422455891106254468af17a394d30931c238c698db2e417e728930de194638891a62e42fcbd30c17e608df196324c5)
closed_84_26)

set_option maxHeartbeats 8000000 in
private theorem closed_84_28 : ClosedState 84 238 (0x80000001000000000000000000000, 0x200000000700c00200000000000000000000000) :=
(br 88
(k 7 23 0x3343e8950669964886f11a36c728559be18237c6d8c92bc334728db2641dc6488f1b64b8558c921c18e659a23743046588b09a3946d8df1ba528578510de18c4387d0cb096558971321345a8df1b63749f08918636c628970a23446f8471ba5384b8c708b2ac4396638432c4589315e374708df0c636c214b310e3949d0dd0fa19c3188313223c6d97a15e30ce3)
closed_84_27)

set_option maxHeartbeats 8000000 in
private theorem closed_84_29 : ClosedState 84 238 (0x80000001000000000000000000000, 0x200000000700c00000000000000000000000000) :=
(br 93
(k 6 20 0x4c85f93e274498b103e982314cb18e23437c9508b2d46d86d8cb1c25c857922162314b30c134c5e86d8c71662f4a30659823146d8df1c21825e89529c3046f8bf18e508dd)
closed_84_28)

set_option maxHeartbeats 8000000 in
private theorem closed_84_30 : ClosedState 84 238 (0x80000001000000000000000000000, 0x200000000700800000000000000000000000000) :=
(br 106
(k 6 21 0x5d97a18a29c9f0cb194448730d31c24587088724c32c5d91a0cd22c5e9222ac4c8234bb1963345c8e114e4a88f08f172314a51ba1a664822cd31be0ea2c4971565982f4539a6334ad0df182508d1)
closed_84_29)

set_option maxHeartbeats 8000000 in
private theorem closed_84_31 : ClosedState 84 238 (0x40000001000000000000000000000, 0x200000000780800940400000000000000000000) :=
(br 89
(k 7 22 0xc311a15c3388b1c61dc678990cd29c5786692219608c498670ae1f45386e87f1821ec308752dc830cf37c588678af106374c90b1192558649b21a27084c8570ce1dc2e8710d22dc588ab0cd29c6c8e1274304718d91c23449b0c91961a4a3)
(k 8 23 0xb71b2344dd19630c3342386b1a2364618772342f48108d35436c4985f1963446a87b274344348d51c6374334428df1c6538c50db1aa38c87056856398688fa3c8618dd1c62246a8718dd2bc4387198a364830bd1ba6486886898636c36c7199a106578d50c33249f0cb1b6374688e315a1b64f8750db1c6578d912a2dca10c91423741b661869196284648fe0f4128df19a608648411823346199e0bd0de1e44199637c688dd19e0fe37c668dd3044a8d526c1821ec628cf30c6e88f0c51ba38cc91a220c30c5e93e2dc6a9460a1354608df1b6274468af0e6364648d13840e33346499637c6e8c513e0c532c6f91e18632ca30c322c3847196e186334648e1304324708df19e6a9561c226c38cab0c528c648d51a2182498d909922c304830dd1b6354718e12dc28c688d91aa6786d8e319e2dc478d1274b1))

set_option maxHeartbeats 8000000 in
private theorem closed_84_32 : ClosedState 84 238 (0x40000001000000000000000000000, 0x200000000780800900400000000000000000000) :=
(br 90
(k 6 18 0x4999638c6e8cf18615a224718dd20c30c870fa384324688891ba38ca706f9963747195615a254558591be1e433c9914e374708e32cc32c5e8d51623449b0cf1864f8408cb13633c6e8e32846c8db)
closed_84_31)

set_option maxHeartbeats 8000000 in
private theorem closed_84_33 : ClosedState 84 238 (0x40000001000000000000000000000, 0x200000000780800900000000000000000000000) :=
(br 82
(k 6 19 0x14632c678478dd1121fc7196637c33c64956334438d50d50e22643788f1ba19613cdf1b2578354cf1c658830ccb1b25a8e11b61b65e830ce31b63846893e0e330c4789b13e36c6f8ab19a384c1)
closed_84_32)

set_option maxHeartbeats 8000000 in
private theorem closed_84_34 : ClosedState 84 238 (0x40000001000000000000000000000, 0x200000000780800800000000000000000000000) :=
(br 92
(k 7 17 0x6282dcdd2f46c8c10e326c30c6f1260b72ac6c89b19a6a8951a21b63644d9c21aa26c36c4d8e32f417c7095e1b62dc5e93e1ba4988b19a508718c311e13433873146364708db15e37cb30a11b23446d96a17a30c688a11c226c9d0ab0de2f4708dd11e2cc6f8d516a344a5)
closed_84_33)

set_option maxHeartbeats 8000000 in
private theorem closed_84_35 : ClosedState 84 238 (0x40000001000000000000000000000, 0x200000000780800000000000000000000000000) :=
(br 95
(k 7 23 0x1126195628c2f8cf13625430c6794a2cc3c87f16237432c648df304324e10bd1825b83c8e11be0644789115e254528cd2e4384598d92d43246289b16a18c6c87915e3345c8e10cb1b25b9420c31923d8dd0c93046f94e1be3145b85f1862f4538271122e4598598cf0fa224479b24e8374d916e0ec678c914a1ec4d8e10a33049f)
closed_84_34)

set_option maxHeartbeats 8000000 in
private theorem closed_84_36 : ClosedState 84 238 (0x20000001000000000000000000000, 0x2000000007c0804000000000000000000000000) :=
(br 97
(k 6 16 0xdf19e36c638b51162ec37cb11220871624187913232c328cf1765e82f4df2ac2bc5e8a518e4e8418c7176204488b91b6508c90c716e3245288b1b64f8324c117611c3f89b13232c6d8791622dca7)
(k 8 25 0x354374bb06c96e374910fe1f4678750b520c4d86a9560cf166698df1b22eca10d91be374ad0509aa1dc2b8dd1561cc3e87f116364af1b61b2658708dd2c41766a8e114e20c5b8771b634c588dd27c11a33c5089f34c6c82dc6e9b2568db3243546c8c913217c358830fe22c398db1c22ec6993a1b237c3744f88b09e1e4ab0ea1dc3e8b116a2643745a94632c6489b0b7274508cf2f420c4a8a313629c4b86795e1d433ca116614e5685099636c6f982027c6797a364a114e4d8b70c117a578450a625c2bc9d1a62645a8e131c3646484f1661ba698162698db1b25b8b32bc3f84d8b331c6f85584f1be658648db1ba4f82dcd918e26c6f8cb132304bd29437c658a11362045584b0ea29c438db18e1be528dd0b70e226c3f86d0ca2d42f8df1ba354ad0db18e2949d0c714a2b45588b1ba4f82dc870d63744e89f2f4b9))

set_option maxHeartbeats 8000000 in
private theorem closed_84_37 : ClosedState 84 238 (0x20000001000000000000000000000, 0x2000000007c0800000000000000000000000000) :=
(br 98
(k 6 16 0xbd18e30427c648d91aa5186c8d61a65d86a83912e3044c90e2541ba4b86c93e224258990fe31ca505f15634c5e8dd12a5c8698dd2cc1924d87d2b433c6e96a1a6588c3)
closed_84_36)

set_option maxHeartbeats 8000000 in
private theorem closed_84_38 : ClosedState 84 238 (0x8000001000000000000000000000, 0x2000000007e0842400000000000000000000000) :=
(br 86
(k 6 24 0x19e3149b12a24c2b824cc91a253883067992408648cf2dc3f87911a17c5a8bb1ba0dd324408790b611c2f88d16a2eca1146224364508b71ba598648831462d46c8872fc2ec519721a233c91)
(k 8 26 0x9d0a2194498cf13221c2ec810b11aa7083846895e4b8951b20e12bc658d10c91c24e885126364a70c50ae364659060d52bc2f8709623648d06c93624c688850f21f4dd07928c1b64b8a30f22bc418bb1ba214448e111a15e3645888909f2344788332ca50cb18a2c43589912a33c43832c708ea17c791b6374b50589a23842589f0e224c418870e11aa5a8a314a36c2d4bb102374ab0cf1b63144b86a956374b30648c536c688871b21962244a8c51664e8a514620c162264d110a3644e8a314a5597e17e2ac6d8e110e204374a70d127c6c86493a2ccb70bb11a19e2345a8d5224628610ee2cc33ca51ba28c344b70bf36420c9d0b727c3746a89f0fa33ca72e4354558dd1a22dc2dc409922fc5c88719e4886c8d518a1924d86e976176558558cb1765c86d8bb2cc1aa688b9176314658b71b65a8598c5244a1))

set_option maxHeartbeats 8000000 in
private theorem closed_84_39 : ClosedState 84 238 (0x8000001000000000000000000000, 0x2000000007e0842000000000000000000000000) :=
(br 94
(k 5 17 0x2fc6a8c912633c628bb1961722fca507928c2fc65875176354ab16a2645885d95a1725085886312638491)
closed_84_38)

set_option maxHeartbeats 8000000 in
private theorem closed_84_40 : ClosedState 84 238 (0x8000001000000000000000000000, 0x2000000007e0802000000000000000000000000) :=
(br 102
(k 5 12 0x254538cf18a3446e84996635432cb909327c5685e8d51c2344a1)
closed_84_39)

set_option maxHeartbeats 8000000 in
private theorem closed_84_41 : ClosedState 84 238 (0x1000000000000000000000, 0x2000000007e0802000000000000000000000000) :=
(br 111
closed_84_40
(k 8 29 0x34c4581a1246d8dd10a2843386d0d926c3646994620c6889f0fe21c33c698d10fe244518dd1b65986a8dd2ac33433cd31361346888512221c41834ccf29c19669966294498d92bc14e668679a62946e89f1062ccb70db16e19a5388312a2cc6c9621aa2dc6e8db2d413e324409a636c5387715a1b65789b09b29434c9d16221c6c97a0688cf2bcad1962c43e8b516e166538a30fe2ac6e9760d30f22646499e204448bb1a22cc4d8ab17a2c46d8668d12bcbf02b45d88733c5a8bd364b909b112104468750fa3245f85f9623545b8b914617232c951661661bc6686310a2f45d8c9146568dd304e1))

set_option maxHeartbeats 8000000 in
private theorem closed_84_42 : ClosedState 84 238 (0x1000000000000000000000, 0x2000000007e0800000000000000000000000000) :=
(br 97
(k 6 19 0x4b89d314568cf12a3645b8bf06a932364b309b16a354598ad13e2eca107913a2fc599721962d4ab0a310e1fc3b88d0ca33c2c89315e264568bb09d2845a97a18a28c348b5076254558cb0be588678c9244354cd)
closed_84_41)

set_option maxHeartbeats 8000000 in
private theorem closed_84_43 : ClosedState 84 238 (0x1000000000000000000000, 0x2000000007c0800000000000000000000000000) :=
(br 113
closed_84_37
closed_84_42)

set_option maxHeartbeats 8000000 in
private theorem closed_84 : ClosedState 84 238 (0x1000000000000000000000, 0x200000000000000000000000000000000000000) :=
(br 107
(k 0 0 0x0)
(br 118
closed_84_7
(br 117
closed_84_15
(br 116
closed_84_23
(br 115
closed_84_30
(br 114
closed_84_35
closed_84_43))))))
end Case84
namespace Case85
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 85 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 85 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 85 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 85 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 85 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_85_0 : ClosedState 85 238 (0x400000002000000000000000000000, 0x10000000004840a920500000000000000000000) :=
(br 77
(k 6 17 0x16e20c33c910ea234688cb1ce35c374488d30aa1d4468e71ae32c4a8d11b2578e31b60be588364cb182374328a71c636cb5)
(k 8 27 0xd70c52142f4458590a2408d10ea18a3c86b9122542ec628dd0d32c49916a0d1304e70bb1ae4182d4d317639c4c8831a22f49106e96a0ac3a89512e1446c8d117a314a306e90a39c5e89f09f25c13e244738a734c891c23447d0bd19234c5d84f8c51a2408428d72444a8750e11a2518609ce0dd304699321c25a8d92bc34c588e717a28c2f8970609a63e86f1a23846b90e0b514e0ec5d8e734c6e85d9b2384304d12341d2698d91061ba5d8c924c3046c8d71a64e84f8739461d46b8510e61ec3146095e0ea3f86c91a1a6384748d11b24b87388715e25c3f89517a5a8748d92441d44a8b5274162699266582c48f0ea24c3989112a274538890c127c658831ae384db0538dd15e2ec649a67186c8e70739825d88b10a1ce5387b0e128c438688e71964888d13a1466e8951c635cb70db18a1d4738bb1ba1ce518324c11f41766c92a1ce3146493e35ccf))

set_option maxHeartbeats 8000000 in
private theorem closed_85_1 : ClosedState 85 238 (0x400000002000000000000000000000, 0x10000000004840a920400000000000000000000) :=
(br 80
(k 6 20 0x7387d0771a2648891261e46988f1b63143046990e2f4374678d31ce36c9b10238c588cb1c216e3744d87511a38c6d8e11b2578d7)
closed_85_0)

set_option maxHeartbeats 8000000 in
private theorem closed_85_2 : ClosedState 85 238 (0x400000002000000000000000000000, 0x10000000004840a920000000000000000000000) :=
(br 82
(k 6 19 0x3a4629a63843a8d116e1423446e88d1ce24cd90d91a64586c92a0fe25c6993633c2446e8cf10634c9d08319e5a8489b60e73045b86f12e2042987b12224c4e88519e2d4708e91ba5d8d7)
closed_85_1)

set_option maxHeartbeats 8000000 in
private theorem closed_85_3 : ClosedState 85 238 (0x400000002000000000000000000000, 0x10000000004840a820000000000000000000000) :=
(br 92
(k 5 12 0x1b626c518dd1c2344748a7025c79182659b2324718d7)
closed_85_2)

set_option maxHeartbeats 8000000 in
private theorem closed_85_4 : ClosedState 85 238 (0x400000002000000000000000000000, 0x10000000004840a800000000000000000000000) :=
(br 89
(k 6 20 0x1b41287d19636c7098212a69836cc109534ca10c10fa428a50a51221f4448cf1b63a45c9323141ba36cc11963845c8d925c29c4c8a510a254628cf0a625c699161ba34c9d1ae24c718e7)
closed_85_3)

set_option maxHeartbeats 8000000 in
private theorem closed_85_5 : ClosedState 85 238 (0x400000002000000000000000000000, 0x10000000004840a000000000000000000000000) :=
(br 95
(k 4 10 0x1425b8cb13a28c6e89917639cd9)
closed_85_4)

set_option maxHeartbeats 8000000 in
private theorem closed_85_6 : ClosedState 85 238 (0x400000002000000000000000000000, 0x100000000048408000000000000000000000000) :=
(br 97
(k 2 3 0x1623a4d3)
closed_85_5)

set_option maxHeartbeats 8000000 in
private theorem closed_85_7 : ClosedState 85 238 (0x400000002000000000000000000000, 0x100000000048400000000000000000000000000) :=
(br 99
(k 7 21 0x6c8b311234c7487493a1b22f4950d91ba3a4830cb1122544e8d110e124748d31ae518749861a65a8698e922c224738c30e720c3e8d1116588658e91b25f86e8d91822945a8d31d22c4990c1162344618bd29c35c738a516a3746c976182678e1)
closed_85_6)

set_option maxHeartbeats 8000000 in
private theorem closed_85_8 : ClosedState 85 238 (0x400000002000000000000000000000, 0x100000000048000000000000000000000000000) :=
(br 106
(k 5 15 0x16e274539422145a8af16233c6883a4bf12e2c45a8cf16e30cc711e254738e3)
closed_85_7)

set_option maxHeartbeats 8000000 in
private theorem closed_85_9 : ClosedState 85 238 (0x400000002000000000000000000000, 0x100000000040000000000000000000000000000) :=
(br 111
(k 6 21 0xb51aa6188911625c5f8d90d72946387d1b609636c6a8c70f60f44b962264538528d316236c6a8af1b25084b8a71321ec408551962545a86a91e2cc578a52e43545a8af1b24f8508b52ec5b8e9)
closed_85_8)

set_option maxHeartbeats 8000000 in
private theorem closed_85_10 : ClosedState 85 238 (0x400000002000000000000000000000, 0x100000000000000000000000000000000000000) :=
(br 114
(k 7 21 0x1b233c6a99632432c811be35c638e11821822544e8df1ae29c648931c25080fa608cb2844a89d166384b70d71c230c6f8c72ec3845a89116630c649161923045b8d523c1365088912235cb10df186304b90c117222c578c31aa51833cc11be3549f0af1922e4c5)
closed_85_9)

set_option maxHeartbeats 8000000 in
private theorem closed_85_11 : ClosedState 85 238 (0x200000002000000000000000000000, 0x100000000434283908300000000000000000000) :=
(br 79
(k 5 12 0xb31b61ce668911b21aa3a4bd0db32435ca907497a3647386315237c378db102324bb)
(k 8 23 0x2dc344df1b218a1d46c8c91a25e8378d11b21cc308a924418a25cbd0b21bc6c8c71ae2dc34436922224a71d218a2546c8e71a22f45387b1aa668598df16a16e66875122364688bd0c516e16c448911b20f43a8d729c9d0cd0f626c428911121e45489d0df174648e91f43343b8e71521cc2e89d0e92dc448971923f82f4e91ce37cdb0d50b32dc2f4e907e17a4e8891a21fc3446b9523643a4db23436c6f8d71ce2d4668648d919a29cb72641ce638991b237c3e839c9b36c1ce639062f46895a13a1f45e8e712e0dc6886d8c519a364448d729c4086a91a1ce3344e93217a364748db1a221c4195a14e2347f09931c2b4df2ec1325b8d51263a436cad1221b25a8498db13224436869116648628d72a43d8748e71b62446b8ad1b24386a9060d52cc458811323a46b8db29c3146b8cd1aa5d8738a716a2b4d10bb37c8f))

set_option maxHeartbeats 8000000 in
private theorem closed_85_12 : ClosedState 85 238 (0x200000002000000000000000000000, 0x100000000434083908300000000000000000000) :=
(br 105
(k 5 14 0xe91261f4538870da27c2f4850d11d24888f1ae17a2444a8531a223c5b95a264354c9)
closed_85_11)

set_option maxHeartbeats 8000000 in
private theorem closed_85_13 : ClosedState 85 238 (0x200000002000000000000000000000, 0x100000000430083908300000000000000000000) :=
(br 110
(k 5 12 0x1be27c4685e9221d24287b11e34c2d4ad0e92dc4c8d9)
closed_85_12)

set_option maxHeartbeats 8000000 in
private theorem closed_85_14 : ClosedState 85 238 (0x200000002000000000000000000000, 0x100000000430083808300000000000000000000) :=
(br 92
(k 5 13 0x1b21b65386d8fe25c2dc891321b64a83c8d72ec548d117a1ae4f8df)
closed_85_13)

set_option maxHeartbeats 8000000 in
private theorem closed_85_15 : ClosedState 85 238 (0x200000002000000000000000000000, 0x100000000430082808300000000000000000000) :=
(br 96
(k 6 20 0x438730fa2d4448e70b2234548d31921a639c428810922a4318751924f8538f21ce4786295a36c2a4738dd1b65b8b90c91b64c8df)
closed_85_14)

set_option maxHeartbeats 8000000 in
private theorem closed_85_16 : ClosedState 85 238 (0x200000002000000000000000000000, 0x100000000430082808200000000000000000000) :=
(br 80
(k 6 18 0x37c468639aa18e4489d1a621434c6a95a1ec4c88f0c11b65b837cbd1ba5d8d70bd1aa22c608d331439c6a8d718a264cd0b71062ccd90bd1be374b9)
closed_85_15)

set_option maxHeartbeats 8000000 in
private theorem closed_85_17 : ClosedState 85 238 (0x200000002000000000000000000000, 0x100000000430082808000000000000000000000) :=
(br 81
(k 5 15 0x6f97a35c4285e8d728462862912176344c916a2dc36ccd0c93046e8688c919a304428d31ba4c8d5)
closed_85_16)

set_option maxHeartbeats 8000000 in
private theorem closed_85_18 : ClosedState 85 238 (0x200000002000000000000000000000, 0x100000000430082800000000000000000000000) :=
(br 87
(k 7 24 0x93136204738d50ba1646f8910db17218c3c8df2f4314c10e71aa1545b84d0ba3247f0b9264324890c51ce3045c8df344324408db17a3445c8df01e5d8628b91221fc3d88d1ae1be5d90619223c488e7112438698c917236c6f8d727c344648890b621c6d8751ce1f45e98e3741ae37c4a8bb17c5b8630ea1a24c8d31ba4e86a8831a221c448d31ba508d9)
closed_85_17)

set_option maxHeartbeats 8000000 in
private theorem closed_85_19 : ClosedState 85 238 (0x200000002000000000000000000000, 0x100000000430082000000000000000000000000) :=
(br 95
(k 7 21 0x18237c1a25e88527439c7f1922243d8748c9112578649321a2324bb11e3746b8d90e71ae36c3e8df1d2374ad0d717a5086c8df1ce35c748dd2dc3445e89f0e6284cd0c9112374748851ae2dca30df1222544486893a2ec2dcd919a264a7)
closed_85_18)

set_option maxHeartbeats 8000000 in
private theorem closed_85_20 : ClosedState 85 238 (0x200000002000000000000000000000, 0x100000000430080000000000000000000000000) :=
(br 97
(k 7 23 0x102628d113e3748d18222428c6906a9a22045d9422fc3445993213e3745f95a39c6f8508570fe314578810f63646f8dd274698428b3244354748dd09a1f4448bf13239c408d31a2538748d110e6383545d0962643b88d13e204738c71a234ca906090a364b504c91e29cb9)
closed_85_19)

set_option maxHeartbeats 8000000 in
private theorem closed_85_21 : ClosedState 85 238 (0x200000002000000000000000000000, 0x100000000430000000000000000000000000000) :=
(br 103
(k 6 16 0x1ce1dc638d916a0db2dc608df0f6204688e7186538618c51463645b8bb1262d48f1522bc1465b89f0c220c3487935c27c6984713236c688e710637c639361ce2845b8890c62a44a88f1b635cbf)
closed_85_20)

set_option maxHeartbeats 8000000 in
private theorem closed_85_22 : ClosedState 85 238 (0x200000002000000000000000000000, 0x100000000420000000000000000000000000000) :=
(br 112
(k 6 22 0x19e538b91361a45487f1922746e82f49519a324871b22b41fcbf0ad224364568df27c364c30b317a2b46691a1262746c8cf16e37ca10bf2bc518bb)
closed_85_21)

set_option maxHeartbeats 8000000 in
private theorem closed_85_23 : ClosedState 85 238 (0x200000002000000000000000000000, 0x100000000400000000000000000000000000000) :=
(br 113
(k 6 18 0x13a2345d96e628d113209d2dcd91063845f8c313e37c2143a89914e20c6f8912d437c5a88518a5e85b8a311a1f45e8df16a26c508991a217e4f8e12b42b4b9)
closed_85_22)

set_option maxHeartbeats 8000000 in
private theorem closed_85_24 : ClosedState 85 238 (0x100000002000000000000000000000, 0x1000000006048101a0c00000000000000000000) :=
(br 76
(k 6 16 0x6188d1a226c34c739620e7034ad1b638432c198e11b62744b88912222c6c95e1a25d86a87b1123143e89b126384688669762b4588c31ce5f8e3)
(k 8 21 0xc13846d8d30bd3546c86d8bd1b21e43798a33417a4f8e734436c5e87b0be2746a8388d519a1746d93e2c46197e06d8b13046a8bd2fc688511b225c930d51121e44b8cd0d5344458c31b248839c618e131c5e89d1a23342bc910d524c6c8db20c39c6989116236c3146a95e20c708bf0d918a6689323c39c638d50de2f4708bb19a15c5f8618d52440ec5d8bf19a498668d11c2418db0e11aa4e95a38c3545f82fca9244478c116225c3c88d0c724c6c8bb3941525d8e51a22c4518bd0bb2b43c8698cd0ea2b47291a0e530cc51b61a64986c8db12625c4e8e531c7092a1a62c43a8c30c339449827cbf1a6608698cd126384a91b219a30cd10629a6568e30d336c9b05798a3343148d0fa25c708db09f162364698e1274364668e12542c46c8d3186488e31ca12e26c5f92612e38c2a8952f4cb))

set_option maxHeartbeats 8000000 in
private theorem closed_85_25 : ClosedState 85 238 (0x100000002000000000000000000000, 0x1000000006048101a0800000000000000000000) :=
(br 82
(k 6 12 0xcd0d12fc608970cd1a65d85f97a38425cdb05e97e25c9d0d31b225ccb1c60e30fa6188f13a2b46a8c119a2ece5)
closed_85_24)

set_option maxHeartbeats 8000000 in
private theorem closed_85_26 : ClosedState 85 238 (0x100000002000000000000000000000, 0x1000000006048001a0800000000000000000000) :=
(br 100
(k 5 19 0x568af18a28c2f88f0f2244498db0e518e4589d17a26c668669322ec688e1)
closed_85_25)

set_option maxHeartbeats 8000000 in
private theorem closed_85_27 : ClosedState 85 238 (0x100000002000000000000000000000, 0x1000000006048001a0000000000000000000000) :=
(br 83
(k 6 15 0x314738cb0971a639cd90d90ae1bc4c8812ec3a8e317e06c9862b46a8bb294629ca176314388d10c22443a8831c63948b0e53242ec5f87d1ca17e628c930425c388d3192638e1)
closed_85_26)

set_option maxHeartbeats 8000000 in
private theorem closed_85_28 : ClosedState 85 238 (0x100000002000000000000000000000, 0x100000000604800180000000000000000000000) :=
(br 89
(k 7 18 0xc311a11a348e306f1a2244618e52fc38c688cb0f225c488d51ca4f8668c912e364728891c61c46a936264344488d51362c44c93a18a31c6188d13a2444c8d525453830c8f0ca2fc4289d0e22044c8e31aa528468c339c6d8e1)
closed_85_27)

set_option maxHeartbeats 8000000 in
private theorem closed_85_29 : ClosedState 85 238 (0x100000002000000000000000000000, 0x100000000604800100000000000000000000000) :=
(br 91
(k 7 24 0x33439c7098e11439c8910e28c2245e90612e104438e10e6204418cb0d2648d10cd0d31126883b0e22044a86b0ea1f45d8e11b62f47394a18e2f43784514616c458691b6364528d32743446c8c70ae224348e11ce59818e468d13346498a38c334628e339434c5d8c918a394a70e51ce21c3b87113236c7087317a17c548892fc334648e117a1cc538bf0be2246d8d11b239c9b)
closed_85_28)

set_option maxHeartbeats 8000000 in
private theorem closed_85_30 : ClosedState 85 238 (0x100000002000000000000000000000, 0x100000000604800000000000000000000000000) :=
(br 92
(k 7 20 0x26ccd2dc6a8394cd1aa3148f0b322c5e87d0bd19a38c970e5294568990c517a25c598e329c2dc6d8bd1b238c7295215236cbf0a717e1e4648e52ec334698b11b62fc6a8bb28c708698d91b629c629821b622c628e31962445d8a30e225c9f)
closed_85_29)

set_option maxHeartbeats 8000000 in
private theorem closed_85_31 : ClosedState 85 238 (0x100000002000000000000000000000, 0x100000000604000000000000000000000000000) :=
(br 107
(k 5 13 0x15a30c5886887b14623c578cb16e698e314a2e45e8bf)
closed_85_30)

set_option maxHeartbeats 8000000 in
private theorem closed_85_32 : ClosedState 85 238 (0x100000002000000000000000000000, 0x100000000600000000000000000000000000000) :=
(br 110
(k 6 22 0x972cc5e849122164648b90b913e2c44b87f192314e50f61826c8cb1320d91ca2495e166364729161962bc9d16e1862dc4e8b128c0b1394bf2a42cc5789736c6b8e1)
closed_85_31)

set_option maxHeartbeats 8000000 in
private theorem closed_85_33 : ClosedState 85 238 (0x80000002000000000000000000000, 0x100000000700105000000000000000000000000) :=
(br 87
(k 5 16 0x6e9be28c3c8c716e2245a8cf1ae38c35cd30e333436c588e126c28c718dd27c34cd5)
(k 8 31 0x3844a8770c624c3848b0fe26c2d85f0f223c678708cf2946186e94214230c4190e25c6980f44d82b09e1e46387b34c4188717e3746185514e25c7097a38c6b8384a50df0da38c4294233c3d86f92224c3c8971ba5d8384a116e2444b8d71c634c2ec6e8c312e0f45f8e32f4448cf28c1c633c910599a635c4888516e448bb0fe37c224e51ba3845e85b8e11a638ca5016649922658e121c32c728d726c38c7094636cb502f87f0ea38c528a332c638e10e236c6e87097e1c25d8718df2f46186f8e11ca374a10bf186458d72a432c31c709be24c31cb510a26c538831ca1ca678bb0638c337c4d88f1ba508e31ae58830cdf06b91e2b4d31b64c84c8b118621c6b8bd17634c34c4787b284394588c72a47199a0bb1262c4398cf196488cd1062cc4486990a2fc5082ecd32642fc6594a17a7086f8cd17a549aa1c233c658cd1aa23c354708d32f41ba5d8cb15225c6d8e32c43946996635c2cc698db2d49f))

set_option maxHeartbeats 8000000 in
private theorem closed_85_34 : ClosedState 85 238 (0x80000002000000000000000000000, 0x100000000700104000000000000000000000000) :=
(br 96
(k 7 25 0xad32c708bf0e62445b8651ba1c2638d31761c229c8b0e123c3845b8a719a34cbd0e116e2ec538d31165286e8c711218c328cd1a621c618bd2a429c668dd17e508549aa15232c488971ca354708bb2c42ec9905d97e23c5895e0991a631ccb1463945d8731c2354328bd14225c5793e1a622c5e8a313e5a8df)
closed_85_33)

set_option maxHeartbeats 8000000 in
private theorem closed_85_35 : ClosedState 85 238 (0x80000002000000000000000000000, 0x100000000700100000000000000000000000000) :=
(br 98
(k 6 21 0xb310e22cb10be1fc5f89f1ae334618669320e518635ccb2a45084b899152608d508314e35c448a118e5d86195e1b62645485f11e1fc6a8af1ae33c4d8c32945e8e3)
closed_85_34)

set_option maxHeartbeats 8000000 in
private theorem closed_85_36 : ClosedState 85 238 (0x80000002000000000000000000000, 0x100000000700000000000000000000000000000) :=
(br 104
(k 7 21 0x334638d30d323c548698752cc6285f8c11522642e8c516635c931060b7244418d7224438608bf1422cc4688310e3348b0cb15222c6e88f16a35c628b327c0e64989f14a34c4689517a334628b3136538334cb2c467831cb71821ae4589f10e2c46795e15e2fc6381fc87132528b70a52f4678a128c6a8e1)
closed_85_35)

set_option maxHeartbeats 8000000 in
private theorem closed_85_37 : ClosedState 85 238 (0x40000002000000000000000000000, 0x10000000078000e200800000000000000000000) :=
(br 79
(k 5 16 0x579aa35c6787b11e2144e8dd16a364708c90df2cc26c6c8b32fc0de384bf1b637cc1)
(k 8 27 0x6d9aa37c354b50f615e334278790ea2146f96e1c637c7f0b70fe2145891a0e3334548df1f4598dd0b71ba204288310b62445486e92a1042c87d1aa1dcbf09b1b62c46a99e0db24c408830ee3742c4cf274354718bf05f90a5c94a16a12633c910da08c258db15e19e4785491a38c5286d90e1b6598d732c2e4708dd19e6c835cb90ea2044688716a1bc3f8db0db32c4e8d90f6166364cf2242fc3c8671b637c17e6a8df2e44e86f96237436ccf1b21c22fc4e89b12216c368df1ba364b72842dc468811ba37c6c8cf0cf2941ae3343f81a658678cd284ad0dd05c8830e62fc3c8cd1b23549b2dc3a8b51b61b64889719633c33c7b0cb2042144d8d519e32c6695219e568658db29436c36cb70db2a43d88915a374a11be608678d915a2c44b8871c632c32c9d0e12dc2dc6d8b119e32c52982354a307d15e0226c87913a3346a89316621c12a658e32d45c8609c222cc9))

set_option maxHeartbeats 8000000 in
private theorem closed_85_38 : ClosedState 85 238 (0x40000002000000000000000000000, 0x10000000078000e200000000000000000000000) :=
(br 83
(k 6 13 0x1963846f8b31b61b638cb71b237432cc10c127c2c4a10a111624c2386b1621e4708cd1be5f85f8b511e3344e89f1c22ccc9)
closed_85_37)

set_option maxHeartbeats 8000000 in
private theorem closed_85_39 : ClosedState 85 238 (0x40000002000000000000000000000, 0x10000000078000e000000000000000000000000) :=
(br 93
(k 6 15 0x324850db192498cf05c9263987d08d13a5f8324852941726f88d17e1f4678c92bc37cc11421c25b8284d717e3046a8c929c384648b916a4f8dd)
closed_85_38)

set_option maxHeartbeats 8000000 in
private theorem closed_85_40 : ClosedState 85 238 (0x40000002000000000000000000000, 0x10000000078000c000000000000000000000000) :=
(br 97
(k 7 23 0x6582d0ba3845f8c90fa19e3b8708cb21c37c9f07d25c32c2e89f072384891ae1be5c832c790a62045a8871923849505f8cd19e658c10cb254a51161ae384408970ee2fc4a87d19e46838c2b1c2578609761ae3846485713a1b2208df15e0e4608cb28c384488b91be33c6b95a1821f432c8717627c358d715a384a7)
closed_85_39)

set_option maxHeartbeats 8000000 in
private theorem closed_85_41 : ClosedState 85 238 (0x40000002000000000000000000000, 0x100000000780008000000000000000000000000) :=
(br 98
(k 6 20 0x196364328cf1b61924a88b1522242dc6d93a1b2468bf0b91c62dc678650f622c6d94613638c6594227c1025b8cb1ba36c5c98213632c618e3334304648af17e38cb10cb16e1f4668c11362c46d8dd29c30cad)
closed_85_40)

set_option maxHeartbeats 8000000 in
private theorem closed_85_42 : ClosedState 85 238 (0x40000002000000000000000000000, 0x100000000780000000000000000000000000000) :=
(br 99
(k 5 13 0x36c6b89114e374374c10db27c17e4999230c32c6d8a514e30c9b06e98232cb30609665b8e1)
closed_85_41)

set_option maxHeartbeats 8000000 in
private theorem closed_85_43 : ClosedState 85 238 (0x20000002000000000000000000000, 0x1000000007c0002800000000000000000000000) :=
(br 93
(k 5 12 0xd313e274518ad16237c4885a8e12f42e46d8d9192508698d91b6578dd)
(k 8 24 0x708d519e5a8d71161f42d4a517225c698dd035cd11aa5b8b30fa2e46e8cf2441b24d87d1120b52dc9714a19e4888b1ba2e46b9921ae354598751723243b8649163147090e15a3146b8cf2846d8364b71be3146a8a11c21b2418cf1ae548284df15a36433c9113a2a46d8d72c42946e86f92219c4b8d518a234678db0c90f22c46d9522b4cb0698c52c46b8a711a2b437c8b1b6364708698cf1c2354689660d537cb927c374628cf0d31ba204448750da37ca915a36c6b86b8df294364648c512e2b46d96a384274678dd0fa3146b8db1c25b8d528c37c6c8e119222c3e8d70d724c37c9d0d91be5186f8d51362ccb52f433c37c659621ae4e8bd0f21fc4683c8d72a440835cdf22c374688bd27c2f45c8770ea27c658791522346a90e1a62dc3449d0ee2141e87f0d2204448791ae354a30d31725086f8dd196204468a10f2528db1c2364af))

set_option maxHeartbeats 8000000 in
private theorem closed_85_44 : ClosedState 85 238 (0x20000002000000000000000000000, 0x1000000007c0002000000000000000000000000) :=
(br 95
(k 6 18 0x16e6c84f05c95a2345d9223743e8568c50fa164288cb0fe5189f1421b24e86f94a172284658dd29c4086c95e2cc678e1)
closed_85_43)

set_option maxHeartbeats 8000000 in
private theorem closed_85_45 : ClosedState 85 238 (0x20000002000000000000000000000, 0x1000000007c0000000000000000000000000000) :=
(br 97
(k 5 17 0x5c88b1aa1844f8970ca21c5f8d713226c5087919633cdf)
closed_85_44)

set_option maxHeartbeats 8000000 in
private theorem closed_85_46 : ClosedState 85 238 (0x10000002000000000000000000000, 0x1000000007e4004200000000000000000000000) :=
(br 91
(k 6 17 0x528a917e2b45e8930bd0be1fc2a49313636c509be35c33c6d8a90f61b43f86911257833c5499a4c8668319b621c308b317a24c9719235437c5e9821b65a8a3)
(k 8 24 0x6a83387917e6686689b0f615a47866942224499b219a294478c912a3545990e1aa6185f91a19a1245c82fccd1be508c914a24c3688111a32c850670f230c688db2640a710a6f8f25881925398637c4987f16636c4c8678d51be568668d52c49d1ae03397e174238d119e12a4185395a17e2b4871b66f87711a35c648cd22c2e4658491261e42c8cd05399a618db0df2cc6892e0df1064a8871b6334648990df2fc344498830ee36cb11ae548588659be234368a917a30c408bf1924f8668a70c32c435ca91322945c8931163646d96a15a2fc2b8c316627c6c8bd106324658324cf2945a8df304324618d70d72c44f8c117e3646a9460d737c688771961a26687f0d71b65286d96a1ae4e86b8b910a3045f94619a33c6586594a5086f8d717e1c45e85f1723449b08d17a4f866986364af))

set_option maxHeartbeats 8000000 in
private theorem closed_85_47 : ClosedState 85 238 (0x10000002000000000000000000000, 0x1000000007e4004000000000000000000000000) :=
(br 93
(k 6 14 0x1a21dc5a8cd0df2b46b86b93a1be518568d116a35c970cf1ae37c5794a1125b824cdf1821fc518af19a5f89f06695a37c6b8791922dca7)
closed_85_46)

set_option maxHeartbeats 8000000 in
private theorem closed_85_48 : ClosedState 85 238 (0x2000000000000000000000, 0x1000000007f4004200000000000000000000000) :=
(br 91
(k 6 17 0x1b23444085112e36c638cf0d929433c6b8db29c0d620cd119e2944b8b32e42f4688d72a43e86b95e1a25a85f8a516633c4e88515e35c9b05e9a235ca1)
(k 8 26 0xd118e34c4b962354678953344e81aa598c73346c8d10d11aa36c9f05a1d4478912843446586b11e25c6390e099162344cd142214448872b4354831ae1b232c568b130c3646a9461a22645888513e36cb506899635c5a87f11e24c3286991231c35c668d518e0a4448d328424cb30b329c186458d12b4224831b25e86c83508e1f44088f10628c378b51962f43d8d72943644e8a51461e43e88710236c2cc6899a1865e8d72a43544f8671861fc348d90f20c32f46590e0d52c46891e20c30c810cb2146786a95219e2a4658792cc17a2f8832b432cb50bd19e364a713218629c6c9421aa5297206310631c6a9a224c6d8b30d530c6685e95235c30c9914a1a23546c94619a568688651463544c8cb14a5c85e8d514a2c44c84b1721f46394e5f81ec478250961e4418b51322f83305f9a220c8b10233c4d89f1420b52c47d10a1d4548c314a0b52c4cb1b6364af))

set_option maxHeartbeats 8000000 in
private theorem closed_85_49 : ClosedState 85 238 (0x2000000000000000000000, 0x1000000007f4004000000000000000000000000) :=
(br 93
(k 5 19 0x5797217234cd10d61bc618bd1ae31c508ad14a2dc3545e8831322e4a713e2042c44c8b92d46d8a3)
closed_85_48)

set_option maxHeartbeats 8000000 in
private theorem closed_85_50 : ClosedState 85 238 (0x2000000000000000000000, 0x1000000007e4004000000000000000000000000) :=
(br 112
closed_85_47
closed_85_49)

set_option maxHeartbeats 8000000 in
private theorem closed_85_51 : ClosedState 85 238 (0x2000000000000000000000, 0x1000000007e0004000000000000000000000000) :=
(br 110
(k 6 21 0x1b26189316e34c688cf0d71965188707503a1ec4588511e35c5083312225c5c8b31a62d49f0d92bc33c6895215e1143e88114e1863f85512e21c5c8a31162cc549626f8e1)
closed_85_50)

set_option maxHeartbeats 8000000 in
private theorem closed_85_52 : ClosedState 85 238 (0x2000000000000000000000, 0x1000000007e0000000000000000000000000000) :=
(br 98
(k 0 0 0x0)
closed_85_51)

set_option maxHeartbeats 8000000 in
private theorem closed_85_53 : ClosedState 85 238 (0x2000000000000000000000, 0x1000000007c0000000000000000000000000000) :=
(br 113
closed_85_45
closed_85_52)

set_option maxHeartbeats 8000000 in
private theorem closed_85 : ClosedState 85 238 (0x2000000000000000000000, 0x100000000000000000000000000000000000000) :=
(br 118
closed_85_10
(br 117
closed_85_23
(br 116
closed_85_32
(br 115
closed_85_36
(br 114
closed_85_42
closed_85_53)))))
end Case85
namespace Case86
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 86 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 86 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 86 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 86 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 86 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_86_0 : ClosedState 86 238 (0x400000004000000000000000000000, 0x80000000048000000000000000000000000000) :=
(br 105
(k 8 32 0xfa608630a620c2086f11e2045497611c448cb0f239c638c31ba2f46b8608dd18e35cb50a50f23a46b8cf1666286b8c316a182548dd1664f839ca918a1943f8c31121243c82f9221ce4284890232c3049f12635c304b528c3645a8c716628c6e97e14a2fc4f89b0c21c4478c71522cc488811ce30c5a91615239c5f92a1421fc548d717a1ae498bf0fa3142fc6394a39c22c9126435c448408911822f8d918e18e458bb12a12e508992c42a44289f16a12e2145989f16a6089513235c588c318a648364c1102244738c316224c24cc5176264a7)
(k 8 25 0x1c639c388b31a23744c8cb16e22c6a85c8d11ae5885e8d516625c6894a16638c7497e0cb2e46e8bf1aa1e4588b71921c23749b11e12a344709160511125f89b1ba33c930bf19e1ec398e117a26c5b88f1ba4f8e90e119631c6a8a312e27c748bf2cc38459889116344498e91ba5280241a97e1e44d8891223845888d1ba294748d1284739b236c1d238cc71b21b24d89f19e18e254458a3136204498c3106658a11b65a831ca914225c488d106198e4e87b10619e35c950c71b2384b10d91c25186b9321ae598bf1c61b231c618cf1c25285a94e3746d9760e119e5c8b50fe15c418658b916a738bd0e12a4688678e316a39ca11ba12e23c5a9921ce1ce648d129c32c639621ba5d85e8811222743e84d0b6224238cb1c6364428c72cc324428a716a4f8db0e11b227c748d11c631c36cb91ce529820e310e39c6d8e916629c548d1304c5))

set_option maxHeartbeats 8000000 in
private theorem closed_86_1 : ClosedState 86 238 (0x400000004000000000000000000000, 0x80000000040000000000000000000000000000) :=
(br 111
(k 6 25 0xc522c4b8430e6324618c71663642fc598bb1b630c930328b3314618c91fc2c49b0c92a4718638e32d41b6499061b24a86d8c528c2844d897106244518d718a38c8709b1662c4718db27c25ca71721865e8e9)
closed_86_0)

set_option maxHeartbeats 8000000 in
private theorem closed_86_2 : ClosedState 86 238 (0x400000004000000000000000000000, 0x80000000000000000000000000000000000000) :=
(br 114
(k 7 23 0xe11ae2c45e86b93a518a50d72cc4c8bb0d723c4b8b71aa20c384448c11222946c8cb16633c85085196204328d91623545c85c92e4586f8cb13223c678d91aa2dc419261c22dc5d8d9182354a70971a224c428991721c26b8df1aa4f8c505d8be186458c113e29c6296a1061e41988d0fa2245e891182204398c510a2a46f8d91c22dca1)
closed_86_1)

set_option maxHeartbeats 8000000 in
private theorem closed_86_3 : ClosedState 86 238 (0x200000004000000000000000000000, 0x800000004208638c11c0000000000000000000) :=
(br 115
(k 6 14 0xc51621f4488770c518e37c5893618e34c830c524c314ab093132354698ab172478638c51ec2f4a309517234c850c915e2c487)
(k 8 27 0x6d97a1721a24c85d09634c4188111a3a42544d8b91923f86894a578e10db17231c708dd2ec1d25e8d50d12ec258731be3847d05f1ec1ba5791e0db12a1e4398e11be2ec6989217c910dd3641aa31cbd1b234cab07495e3544b857976364478b91921ba6f9261220529a2374bd192234af0528df2f4810fa3846c88f1aa518374bd192384478d92c418e5e8af1c208e17c358831c23448d0662ec2c4258631c2354a30b11c2354638e92443844b8f61aa3842c8df1d23b85d8d31623a4930d117631c8f0d536424c648812acc503445c97a3745288d05f254af07497a3e8671c223c558d90d91d23846f98a1d237c6298e1be5887b214384748dd0d11aa3143e8c91765784989b2140ea578bb1624782485f2442c46a8dd28c6c85e8df1ba3843f88f122364ab21c3a46e8e11b21c26285f1621be3a46e8d91b6428d30c735489))

set_option maxHeartbeats 8000000 in
private theorem closed_86_4 : ClosedState 86 238 (0x200000004000000000000000000000, 0x800000004208638c10c0000000000000000000) :=
(br 80
(k 5 13 0x25c3446e8e931c7085e9461ec3a4d50df18a354639561d23147095e3646d8578e918e374bb)
closed_86_3)

set_option maxHeartbeats 8000000 in
private theorem closed_86_5 : ClosedState 86 238 (0x200000004000000000000000000000, 0x800000004208618c10c0000000000000000000) :=
(br 97
(k 6 24 0x1ba408730622ec44834caf3141687d0c50b61f4449221ec2285906295e3f8ab0d528c738b91be0a139c748c51a6374b11c216239c5187d156224228591be10c7090a18e438578d514237c93)
closed_86_4)

set_option maxHeartbeats 8000000 in
private theorem closed_86_6 : ClosedState 86 238 (0x200000004000000000000000000000, 0x800000004208218c10c0000000000000000000) :=
(br 102
(k 3 4 0x1b630c688bb)
closed_86_5)

set_option maxHeartbeats 8000000 in
private theorem closed_86_7 : ClosedState 86 238 (0x200000004000000000000000000000, 0x800000004208218c1080000000000000000000) :=
(br 78
(k 5 11 0x5d8890f62844087f0db172374af0e91922acc50b918a384c30c51b6738d3)
closed_86_6)

set_option maxHeartbeats 8000000 in
private theorem closed_86_8 : ClosedState 86 238 (0x200000004000000000000000000000, 0x80000000420821841080000000000000000000) :=
(br 91
(k 6 22 0x12226c648931be3343d98a2e46388518619a3848112a39c6d836463186334708e71725285d8db2341c2339320df3146d8e1284698dd)
closed_86_7)

set_option maxHeartbeats 8000000 in
private theorem closed_86_9 : ClosedState 86 238 (0x200000004000000000000000000000, 0x80000000420821041080000000000000000000) :=
(br 95
(k 6 19 0x6f8c914a3a4618e105e9be22c618e12c431c7d0db1863846385f2442c48f1562ec4e87094233415639c993645b85e9a60d31b25e8bb1ba30ca3)
closed_86_8)

set_option maxHeartbeats 8000000 in
private theorem closed_86_10 : ClosedState 86 238 (0x200000004000000000000000000000, 0x80000000420821041000000000000000000000) :=
(br 79
(k 6 13 0x1862e45186199a2dc508e10c919a34cb10b7364156688a1172364638dd1c22c4698c92f41923649d1ba2c45e8d318e384bf)
closed_86_9)

set_option maxHeartbeats 8000000 in
private theorem closed_86_11 : ClosedState 86 238 (0x200000004000000000000000000000, 0x80000000420821040000000000000000000000) :=
(br 84
(k 7 24 0x5f9b217e508850a637c4b82048936c498384bf2f44687d0d51d214c3e89323c5c8d112231c0bd0ac9716e384478d117e698698931b614c4587d10e3446f93616e3543b88718e1f4688df27c17e6f8c716e23c6a99218e7385f98610224c6f8e7186324c5)
closed_86_10)

set_option maxHeartbeats 8000000 in
private theorem closed_86_12 : ClosedState 86 238 (0x200000004000000000000000000000, 0x80000000420821000000000000000000000000) :=
(br 90
(k 6 21 0x172344c90d621c6a8dd1323846c86286b27431c9510616e3846393e1262ac851d2126618498d11be264a10d11be364a30e71c25f8db)
closed_86_11)

set_option maxHeartbeats 8000000 in
private theorem closed_86_13 : ClosedState 86 238 (0x200000004000000000000000000000, 0x80000000420820000000000000000000000000) :=
(br 96
(k 5 16 0x334708dd274518af1ce314698931a21a63749b0e717e528739621a23743b8db14a21c738b11c25e8df)
closed_86_12)

set_option maxHeartbeats 8000000 in
private theorem closed_86_14 : ClosedState 86 238 (0x200000004000000000000000000000, 0x80000000420800000000000000000000000000) :=
(br 101
(k 8 26 0x4c96e2e4364af0b72343749b12e1f41943e89710613c6e8810e2234608b91361925e93e0c92746a8830f213c4b8c117a26c3e90e1aa1d43e8971724486e8bd0b721c2dcbf1121943e8a92441722ecbd1b2354a31a639c11c3c87d13e2e42b8a3176364668d5192234699621ce27c4a8970d61dc5b88906b17a548bb24c364b50438b1274468cd1ba2d43b8e130c1aa5b83b0da234578cd1ba1ba2bc5f8cd16e4f8c116a5086a85493e2e4738739622ecc7)
closed_86_13)

set_option maxHeartbeats 8000000 in
private theorem closed_86_15 : ClosedState 86 238 (0x200000004000000000000000000000, 0x80000000420000000000000000000000000000) :=
(br 107
(k 7 24 0x13a2246a8c90fa2bcc519625c5f8c71a6254354e71d22146085d8952c4102628950e22ac6f8e916a31c9113218a3545789911e284608b719637c8d04d8c91264587110e2fc5b8330a63344c8e918e5285d97216a31c6988d1722c49f)
closed_86_14)

set_option maxHeartbeats 8000000 in
private theorem closed_86_16 : ClosedState 86 238 (0x200000004000000000000000000000, 0x80000000400000000000000000000000000000) :=
(br 113
(k 7 19 0x2f4df18232c31c658d7102234af0cb15e314891c22fc2c4658bb0f62fc709421be498578bf2746c84a8d706f9722f4af102274518a11b22c45f8e127c364628a513627c6f8e12dc35c458910fa3645f8c115e3846891e0df2545b8a50fa2844e87510223c708d71a24c8274c51161f45f8bd1be3442fc9f1322e4709561be344648c518e22cb5)
closed_86_15)

set_option maxHeartbeats 8000000 in
private theorem closed_86_17 : ClosedState 86 238 (0x100000004000000000000000000000, 0x80000000607000f01c00000000000000000000) :=
(br 85
(k 6 19 0x931661844a8791a23246b88f1ca182394619221a24b86a8c933431c990971a23049b0638d72149d1c238c10238c378d72149f)
(k 8 24 0x334638c112a578770d5244458638af0961ac7093235c166639860e32bc7d02d49513222c4886b18a638e12346982cccd1ae34c719360950ee3549b1c63246b88918631c334b311e144358d333c6886a8e70ea2743e8738c3304708d10d118e6688f0c32d433c5f0d134ca106198e11c31c6190224426c8d1ae34c688304811066790a06a96a314668950f6578851822041c657942728254c71aa3147089913634c30c69942092478e31a2394b10d50b134c6b86095e1666786b8cf21433cc903a936264648b50ae39c7199a1a6629260c12cc3e87b11e2546489b1ca33c26cb11a63846892e09d106224628511865782e86f1861d4448d71a2304a10c116a1d43f8c50ee468e111e18a3443f85b0d626c4087919e30c468d50cd284344d71c2598e30811a6344678e51c625c458d51ae498698d72c49f))

set_option maxHeartbeats 8000000 in
private theorem closed_86_18 : ClosedState 86 238 (0x100000004000000000000000000000, 0x80000000607000f01800000000000000000000) :=
(br 82
(k 5 13 0x628c1132334708b31c6394166728e31c2324668cf12642830ccf1aa3346287b10e2cc708e327c4b8d7)
closed_86_17)

set_option maxHeartbeats 8000000 in
private theorem closed_86_19 : ClosedState 86 238 (0x100000004000000000000000000000, 0x80000000607000f01000000000000000000000) :=
(br 83
(k 6 16 0x19e2944b87712222c6887f15631419e608d515e2646288b1c26984298e1ae314870851262bc6a8973943046187f0ee394268e31c22344c8d50d231c9f0af08e18c428e10c72542287912e35c24c9f10e394b5)
closed_86_18)

set_option maxHeartbeats 8000000 in
private theorem closed_86_20 : ClosedState 86 238 (0x100000004000000000000000000000, 0x80000000607000701000000000000000000000) :=
(br 95
(k 7 20 0x11a384a11062ac598770c71fc3e8c50699423c8628e11a4738668e318e18e508d319e488698b10b6224228cf0c71f47090a10a39c508731a64e8c30c514235c4387319a274478430c120c314931325784987715e334318b31c24b8698e312e31ca7)
closed_86_19)

set_option maxHeartbeats 8000000 in
private theorem closed_86_21 : ClosedState 86 238 (0x100000004000000000000000000000, 0x80000000607000700000000000000000000000) :=
(br 84
(k 6 17 0xd6354c71821a64e86698a1ce5a8850d32842bc668d524c728d10e31322746887712e23ccf0751c2314718d126c31c6a8d31a214e678c116a28434c9b30c34c668e119e5f8d7)
closed_86_20)

set_option maxHeartbeats 8000000 in
private theorem closed_86_22 : ClosedState 86 238 (0x100000004000000000000000000000, 0x80000000607000600000000000000000000000) :=
(br 92
(k 6 28 0x699361f43588312a6786f19221c608b51ae2fc1521ccd316a538971c631c18e608ee2642a46789b1a64e8699620ee3348b1ca19a394ab0668b524c9f0850ee2647188b1ca528e1)
closed_86_21)

set_option maxHeartbeats 8000000 in
private theorem closed_86_23 : ClosedState 86 238 (0x100000004000000000000000000000, 0x80000000607000400000000000000000000000) :=
(br 93
(k 6 21 0x2fc638cf2142fc6a8770361b43d87310a23c718c118633caf04b95e214538e126c2fc709662d42e4478490da3044a87708119e4d84d8cf214548ab1a24984e94219a34c348811422cc378891c2528e5)
closed_86_22)

set_option maxHeartbeats 8000000 in
private theorem closed_86_24 : ClosedState 86 238 (0x100000004000000000000000000000, 0x80000000607000000000000000000000000000) :=
(br 94
(k 6 25 0xe518a3447188d0fe09c428378c32a43049b0ca08f152618cf1364089916215e2ec9512617655834470982394a51721ca50883192136344d70d7156738bf)
closed_86_23)

set_option maxHeartbeats 8000000 in
private theorem closed_86_25 : ClosedState 86 238 (0x100000004000000000000000000000, 0x80000000606000000000000000000000000000) :=
(br 108
(k 6 23 0x264458510c61f4588b91362d44288d18214a34c638b927c16a5993a1aa27c558c71824386a8c5224334639420c134c5c8bb16a538a91a23945e8e7)
closed_86_24)

set_option maxHeartbeats 8000000 in
private theorem closed_86_26 : ClosedState 86 238 (0x100000004000000000000000000000, 0x80000000604000000000000000000000000000) :=
(br 109
(k 5 20 0xc50de33c4c8950da29c4b8bd0c11b225c850c111a458a113a27c4d86c95e2cc5d84a8c5142548e1)
closed_86_25)

set_option maxHeartbeats 8000000 in
private theorem closed_86_27 : ClosedState 86 238 (0x100000004000000000000000000000, 0x80000000600000000000000000000000000000) :=
(br 110
(k 5 15 0xd71922cc3f8b51c2334588a51ca30c24c4b8af1ae30c549362e46c8d5)
closed_86_26)

set_option maxHeartbeats 8000000 in
private theorem closed_86_28 : ClosedState 86 238 (0x80000004000000000000000000000, 0x80000000700600101000000000000000000000) :=
(br 102
(k 6 23 0x304658590d21fc4e8531ca37c678c316e3746384c8cf2542c4618c723c5788916a19e1441a86d1ba1643e885182648618c9182394a10cb14e518e3)
(k 8 23 0xc50bd1c26f8618dd31c678384df18e32c7f0e11be1b44c90e0c737c4785b1963849b0df19630ca70c31c21b43d89b17e075314db1ba2546590a1ca12c5285f12629c5b8628bd1866d8cb0e538432c6f8e121c2f470936458678679ca2dc6387d0e532c9709b12e2cc6386318633c478bf28431c5b8728c72c43e8890c328430c870f622c37cc514e2fc9d05089b12220c558df14e6d8cb13a3842f4b319e51841897136314af0a51962dc4289d1027183385b8c311e4589b15e2946d8bf19e6480be2dc4088932ce50bf31c314718e122c384970891c2264870c7166264708e32ac31c8519226c508a31be36cb50c518e32431cb10c90c22146e8c529c31c8f1ca1923845f8c720c32c6392e18e618708e528c3146383d1ba2d42f88b1c20be374b1186558648cb08f30c31cab0c328c7094a1c62247085f0f63244b8c52bc29c30c5392a1c24b8b12f428c648c312e18c5a8dd2846f98218628cd7))

set_option maxHeartbeats 8000000 in
private theorem closed_86_29 : ClosedState 86 238 (0x80000004000000000000000000000, 0x80000000700600100000000000000000000000) :=
(br 84
(k 7 27 0x19210a2d4a30c2164488971ba384728c51960c9304458cb1c23a87097e1c63c8df0c71be394b30e325431c649b61ca17c4b8a71b62fc3a8df23437c728c519a578648c10c128c7288d0b332c23cb524c314638cd17e304718e110e4e8304a71961dc5988d1462fc6f8db0b3284639861be16c3f86d10e374648cd0db2bc1ec2d8c91b6618e11c64c8728a70ee18c618c512e264708bf1be5e8d7)
closed_86_28)

set_option maxHeartbeats 8000000 in
private theorem closed_86_30 : ClosedState 86 238 (0x80000004000000000000000000000, 0x80000000700600000000000000000000000000) :=
(br 92
(k 6 18 0x3946689b15e1ec394930cb19a4e8bf0df29c6e8bd1221ca6d8728df19a32c648b51c25186f8b11963245389519e5286f8cb16a23c6d8e50a32f4a90668cb1c2548e51be608e3)
closed_86_29)

set_option maxHeartbeats 8000000 in
private theorem closed_86_31 : ClosedState 86 238 (0x80000004000000000000000000000, 0x80000000700400000000000000000000000000) :=
(br 105
(k 7 27 0x17a2e46086d1be2dc31c618af1064785e9123343187d10a35c172408c129c18e648b925c558930cf14e2ac8d0bd19e488324bd14e3348b16a32c23c4689110211c618af07e2f46b952264224558a916a17a408df1ae2644b8cb2cc33c20c3a8711865185f1022144c8ab152244448528f22d46f8b719a508e5)
closed_86_30)

set_option maxHeartbeats 8000000 in
private theorem closed_86_32 : ClosedState 86 238 (0x80000004000000000000000000000, 0x80000000700000000000000000000000000000) :=
(br 106
(k 5 22 0xcf1121443188d10e25c4c8c913a1a6598770792f4274458b31322f4a91422fc628d716236c6e8e1)
closed_86_31)

set_option maxHeartbeats 8000000 in
private theorem closed_86_33 : ClosedState 86 238 (0x40000004000000000000000000000, 0x80000000780006401000000000000000000000) :=
(br 101
(k 6 16 0x334990d72342d49308718e2345d8d72841b62640d18233c910d522c4486d94e38c354d901bc3e91a29c871a233ca50b518238c6d8cf14a35c469560fe3446a8a728c0d52dc6d871034158a31a233c9d)
(k 8 26 0x418a51c636c6e9763346387096e1c63f86d8e3176598558d7234850ab1c617638c5587f1165c8db0b7334930cd1ae1cc3e88912a31c498dd1c61b63747194a1c25b8810a520c4685b88711a2942c8cd18e6a8688e11fcaf0db0e624ccf07112e21c478931a22941a8890f237c67871966384558709ae4f8384b710e31c31cab1c614a3446788316e38c6e976508344678558cf2c44f8890fe36c718b31ba4285c8d124c172638d722c2e46d88d11238c6e95e1ba344708cf2846a9460d719e4289313e284718db1be6086087711e264708dd166344679b210a37c388d11261c65b89f1461c635cc11b25382e4449aa364678d71c21ec35cab0d12cc6e8830ab30435c6e8b327c304688bb1c2364a70b714e2242bce31061ec8b0e317633c6b94236cb5))

set_option maxHeartbeats 8000000 in
private theorem closed_86_34 : ClosedState 86 238 (0x40000004000000000000000000000, 0x80000000780006400000000000000000000000) :=
(br 84
(k 6 22 0x2bc8d1c236c6e86d8e31962cccd04f1123843483b20c3847190e1e436c448e31f4354709021dc3746590a16e3849d05b95e2d46e8e3284384718db27c6f86699e1c65c8a30dd1c2608d7)
closed_86_33)

set_option maxHeartbeats 8000000 in
private theorem closed_86_35 : ClosedState 86 238 (0x40000004000000000000000000000, 0x80000000780006000000000000000000000000) :=
(br 94
(k 6 20 0x374588c11aa364458e11661e43d8d70d71661f45d8c124c3046c8e125c384a104b9ba518cb0a118e32c6b8b329438c498a318e35cb90509ba354708c71ae4f8df)
closed_86_34)

set_option maxHeartbeats 8000000 in
private theorem closed_86_36 : ClosedState 86 238 (0x40000004000000000000000000000, 0x80000000780004000000000000000000000000) :=
(br 97
(k 7 24 0x3991233c36c678e120c3c84916a1c25b8678d120463833ca915e2d45b8cd18e2246d8e12642d46d8cd22c6f8d70cb1c235c850c115235c5a93e1c25c8658cf17235c2dcb518e1bc7093a1323843b88d15e254bb0991ae1bc468811061f4708db29c36c3f869176204238e115e37c5c89f18e5e83f8671261945787d1a222c638d70d727c6f89d19e5186b8cf18e3045d8db07d1b6538bd0d728c35cb90c11ae4f94a1222e46b8df18e33cab)
closed_86_35)

set_option maxHeartbeats 8000000 in
private theorem closed_86_37 : ClosedState 86 238 (0x40000004000000000000000000000, 0x80000000780000000000000000000000000000) :=
(br 98
(k 6 28 0x1c24e88b10a1dc3c8bd0e10be14c8110e1a42b8708b720c468a10c32bc29c5e8db2a4248618e122467867946304478618891422a4608d914637c6793e31c668619561c2588e3)
closed_86_36)

set_option maxHeartbeats 8000000 in
private theorem closed_86_38 : ClosedState 86 238 (0x20000004000000000000000000000, 0x800000007c0004000000000000000000000000) :=
(br 96
(k 6 17 0x17e4a8cf0c61fc6882fca519e3246c8db28433c6d96a2cc588528d129c5d86484f0be1bc538bb10a2c49d0bd2a47085f8db1c211c4e89314e5c8df)
(k 8 30 0x6e87516226cbd0fa32c508a510a17e2dc9f12a15635c428350e625419c930d92945089f1362046e8689066f8db19e3843846885f93e36c658cf13635ca31aa0d11ba6f8d92bc0f26c8851ae384578a31aa5381f44a8a537c2e87b1c217e51835c6c97a384891021ae4288f14e1be364af13620c6d8d50d932c8b0df1b6374bb0a11c23746b86c9aa2ec9d0418af05b97a2bcbf14a374df2e432c2e43d91a1444085e8d726c488579461723448b11e0d11725294e224418bb02e97a2944086f14e2443e8d12645b8db0d1274678b331c2dc518a50de2fc538658b713a374508d5364c90e11b23741c25b8cf2f43889b1b631c37c6a9421c2374a31961ba3845b85d0f21946d8cf1be4f88b0d91ba4e86f9721b23744599235ca905f9be364364bb0cf25433c6a94619e354b305b9a22ec6e8951724d82fcd91be33c990d92a4458c70cf1aa5086399236cb5))

set_option maxHeartbeats 8000000 in
private theorem closed_86_39 : ClosedState 86 238 (0x20000004000000000000000000000, 0x800000007c0000000000000000000000000000) :=
(br 98
(k 6 18 0xd918e26c3844d93a22c26c708c928c6a8931ae21c364bb05e98e4186390a0b73646b8bf29465822c6397e19e5187510e13c658b317623cc10b51923644484109a1c42f8631ae548b1)
closed_86_38)

set_option maxHeartbeats 8000000 in
private theorem closed_86_40 : ClosedState 86 238 (0x8000004000000000000000000000, 0x800000007e0000510000000000000000000000) :=
(br 82
(k 6 20 0x19e384b30e22646386f12622c4a8d71760d916620cdb17634c6b98a1c22ac6b94618a364248c706e1e44a8d727c35ca70d309e1e44a89313236c538d92bc116498a10db2bc3b8d914e31c4288d19a384c90d9374324bf)
(k 8 27 0x1922dc2a4324c50ce21c4f86313235c6e8c70dd2d49b0c91ba1a25b8b519e498314db1b22846b8dd1c2598508c718a3644b885112264398c91fc2246b8b30c9374438c71b246833c9b11216c638cd1b62cc7082d44f8771121ccc9166384468391ba5790611a364448e116635c6e89719a31ca30c91ba0cd0aa499321ba578628b313e33c6b8712742cca10cf1ba51986166384192628e128c688d90e11923f8cd22c36c708d70cd30c428d11ba33c910d118e33c6e8c31b24a85b88d1422444a8c31ba344d30344af1b23345b8570c21b4498d333c398d70b71ae4e89116a37433c6d8e10864f86c8db31ca706c9a236c7083649b2cc6988b0d927c3647090e22435c7082d1b6508a3186558688b31ae314508a71b62ac344678e12d431c9514630c6e97611a21c2c8649861524185b8c324c4a8709321c25a8d319a1863849114e186518bb18e2acbf))

set_option maxHeartbeats 8000000 in
private theorem closed_86_41 : ClosedState 86 238 (0x8000004000000000000000000000, 0x800000007e0000500000000000000000000000) :=
(br 88
(k 7 30 0x688dd14621c4088d0b31463847718e16634c0786707614c2587d0c61bc2f88d12e22c518c71b2374a50d11ba34c9b0dd1a2538669221a64a8708891b62cc698c7264374bb04d8f222c698873242146c97e0d1324638bf0c6264324a31c22446993a1ba6185989113631c438d3186344c5)
closed_86_40)

set_option maxHeartbeats 8000000 in
private theorem closed_86_42 : ClosedState 86 238 (0x8000004000000000000000000000, 0x800000007e0000400000000000000000000000) :=
(br 92
(k 6 21 0x6885f10233c668870952bc488dd0d231c3b8d916a11617c6689517e5186c8cd19e2044c8bf2ac1562c4d117e374bb1861b233c364ab1864f85d8a3186548678c91622ec6988b1322fca5)
closed_86_41)

set_option maxHeartbeats 8000000 in
private theorem closed_86_43 : ClosedState 86 238 (0x8000004000000000000000000000, 0x800000007e0000000000000000000000000000) :=
(br 94
(k 7 22 0x7f192314688cf0af0d633c689261a25d8688cf176538c7097132294d90d119e314528811765185f8731ae24c448831762942e4a709e384224870ea1a24b8a318e5582dc679a6364b305586f0da34c4b8572fc688590a61dc5d8b318a204538a30b917cb10c519e194638bb1ae1625587515e6184488d1a63244b8570d6384588a31a25085c8e117633ca9)
closed_86_42)

set_option maxHeartbeats 8000000 in
private theorem closed_86_44 : ClosedState 86 238 (0x10000004000000000000000000000, 0x800000007e8000000000000000000000000000) :=
(br 96
(k 6 18 0x6589714637435ca917a2cc374af11620c5f84b89b0f622c6e9720b12145e8dd12e558d90b317a1bc618a31621fc458d927c196678b10ee20c578bd1b2528418631ae28c32c9f14a2c46c8cf314364b5)
(k 8 28 0x1964a8770f625c6294e35c214b50c520c508dd13e34434c5a8d113e1bc4388513a3746b95236c19e668d30db29c3888f17e35c5a8679a231433c6290622c4f95e2342a42746e8c52bc4388d26c35c4f87d1222344b8db1862fc628d528c112699660cb0da2046d8a31a26695618a18a4b8a717e12e5a8344cd1a64e8a916628c214ab1ba5d8678d518a2d46988f12226c3245a8c52cc33c669766c8598cd1b63146c8a70672ac34c850db16627c468c50db29c6c95e15e3646a8c915634ca30af1a62cc6c8a3156374bb1ae528334851a21b25082dcd32944f8698cd27435ca31b63146e96204b99e29cd92e43645386d1721dc5b8d116235405b9ba448d934c9709f192344628b90e225ca51962ac1ba698d92ec2c4a10d31b226c5c8772a4bd))

set_option maxHeartbeats 8000000 in
private theorem closed_86_45 : ClosedState 86 238 (0x4000000000000000000000, 0x800000007e8000000000000000000000000000) :=
(br 112
closed_86_44
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed_86_46 : ClosedState 86 238 (0x4000000000000000000000, 0x800000007e0000000000000000000000000000) :=
(br 111
closed_86_43
closed_86_45)

set_option maxHeartbeats 8000000 in
private theorem closed_86 : ClosedState 86 238 (0x4000000000000000000000, 0x80000000000000000000000000000000000000) :=
(br 118
closed_86_2
(br 117
closed_86_16
(br 116
closed_86_27
(br 115
closed_86_32
(br 114
closed_86_37
(br 113
closed_86_39
closed_86_46))))))
end Case86
namespace Case87
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 87 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 87 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 87 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 87 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 87 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_87_0 : ClosedState 87 238 (0x400000008000000000000000000000, 0x4000000000521a440a00000000000000000000) :=
(br 78
(k 5 20 0x5b8a5072194448991ce668d50b60db334a11c632c688ab0d11b63f8d71c21be5c891)
(k 8 26 0x689821a4728658770d2488d720c6d8850659823346d88f1e43049b0738b7304728cd0ea21c218fa1823946b8e12343446d92a0c11ca1f4830e61942ec468691ae4d8db1c21ae6686690a508668e117639c4f89b09e244218e51aa3146b95218232c6a9020e7304e30db0aa13c4183e8db27c4d88b1aa3944a8e305f196384a11ae39cb309f18a3447384b8d11ce38ccd1c23946b8489965c86288312e27c5b8871b635cdf0729960cb27c4a8a115219c4296618a6f88f0e51be254810cb294334508c5156244548df1965b8608b9152738e322437c5287d0e53445585290e1fc6a8b91c64986089f0bb1ec3f8a910e16c668e711a2e44485b9260cb1c236c298b9304ab1aa182598df26432c6f86f9122a4354b310617637c5488710a2cc708cb264718e72fc2ec3b87908525c458b71562646d8a90fa23c166314cd08a1f4368851322ac890bb2443345d8b728416e669062542ccd51ae32ce9))

set_option maxHeartbeats 8000000 in
private theorem closed_87_1 : ClosedState 87 238 (0x400000008000000000000000000000, 0x4000000000521a440800000000000000000000) :=
(br 81
(k 6 16 0x37cb90d13141c82d11a1a25f8688db1ae384cd08d26c384b70bf3a4738e30cb0ee21c5989b1d236c204cd1c6608708c51ce488d5)
closed_87_0)

set_option maxHeartbeats 8000000 in
private theorem closed_87_2 : ClosedState 87 238 (0x400000008000000000000000000000, 0x4000000000521a400800000000000000000000) :=
(br 90
(k 6 19 0x658d711a16432cab1ce146608e30ab354748718c11d235c739361d23848307299635c629220cb394738cd1d21a4398e325c35ca10658ab37c9d0e72942ac518e11d24f8db)
closed_87_1)

set_option maxHeartbeats 8000000 in
private theorem closed_87_3 : ClosedState 87 238 (0x400000008000000000000000000000, 0x40000000005218400800000000000000000000) :=
(br 97
(k 6 20 0x1c62cc468e10d127438ca511216a2cc2f88919636c7088f14a20c5b8d12843942fc851121844f8db106334a90a11b63847287294a23c418a31ec488508d50fa344ab0718a50ea5b8df2ec738e9)
closed_87_2)

set_option maxHeartbeats 8000000 in
private theorem closed_87_4 : ClosedState 87 238 (0x400000008000000000000000000000, 0x40000000005210400800000000000000000000) :=
(br 99
(k 6 18 0xd51a239c5b8910fe22c4d88f10632c7185298219622c3b87517e12c528811262643049b12a394ab0e919621c5588f1062743a8cd2d4344d706597e2d4468e315226c264b311e5c8e1)
closed_87_3)

set_option maxHeartbeats 8000000 in
private theorem closed_87_5 : ClosedState 87 238 (0x400000008000000000000000000000, 0x40000000005210400000000000000000000000) :=
(br 83
(k 6 16 0x8b1421f4358cd1b638431c910e91b63349b1ca1ca334d11ce1a25d87298a13231c6f8bb1d226c4b8b53043345d8e31a2194354870ea1f4498db1ce394c3)
closed_87_4)

set_option maxHeartbeats 8000000 in
private theorem closed_87_6 : ClosedState 87 238 (0x400000008000000000000000000000, 0x40000000005210000000000000000000000000) :=
(br 94
(k 7 23 0xcd1ae36c688c11be31c3a4ab0db156344870c315631c7d1c619a31c5486d12e1a44e87b1be35c830cd1ae21c7f0d124438c6b8db1a24d8688db254384688c112a2ac7193e16a30c748db28c37cb90e91b64c86b89b10e36c6f94e18637c6b8db2cc37cc5)
closed_87_5)

set_option maxHeartbeats 8000000 in
private theorem closed_87_7 : ClosedState 87 238 (0x400000008000000000000000000000, 0x40000000005200000000000000000000000000) :=
(br 100
(k 7 25 0xb723c6b85d942104628811a23946a8344bb126314a70e920c3147491a2445c8e707d17225c2b8e51ae314739661d24384789318a204608e71a22e459916142344458a717624437c408f6224738e930c3341c8bd1721b4738c11be35c9f0a71ae304b50df1763544f8509161d2598a917a244738b51721ce538d126c30c058991261e45e89f1723144d89d16a3446b9561aa37cbf)
closed_87_6)

set_option maxHeartbeats 8000000 in
private theorem closed_87_8 : ClosedState 87 238 (0x400000008000000000000000000000, 0x40000000005000000000000000000000000000) :=
(br 105
(k 7 22 0x1125a8bb1b62f4598df1921922d45e93e31437c748c5192558e704796a3246f8b317a1664f8db264314618bb1ce324910cd1322d43587d18631c6d90e1d237c3e8911b62ac629420c73a4a90c716a314bf14a1d21463a45098a1643f87b13637c5f8bb32c1926f8cb14e24c5f8bb1ce36c548e925c2ace3)
closed_87_7)

set_option maxHeartbeats 8000000 in
private theorem closed_87_9 : ClosedState 87 238 (0x400000008000000000000000000000, 0x40000000001000000000000000000000000000) :=
(br 110
(k 6 22 0x4c8d51d4c11c634c618228c31c62e4ab1062cc0871663a98230c698f608a15c5a8e70f2254418d51c630c8b0c71a64d89f0d32a45286992e1a6508e10ab324748bf)
closed_87_8)

set_option maxHeartbeats 8000000 in
private theorem closed_87_10 : ClosedState 87 238 (0x200000008000000000000000000000, 0x40000000435020c20c08000000000000000000) :=
(br 93
(k 6 18 0xdb1a21ae168471721d47485d19e1f418a3b91a0b71863a4d51b633c810c515a20c748d719e6f8e70591ce0b44887d16e3144e8cf1d24a8648d127c3a4689421b635cb1)
(k 8 22 0x1d22b4b7156408d31261be30c739b61a61a44986f186264c706d8d52b4558d3186264349a218a1d4608d714636c688c31923f868863936244618d31ae4486b8e70ab1aa2046188d314354d118e458688db13239c638c31d2678688c318e1ac3a88b0b71be5688919e438568d51a24a837c629a23a4188324ad1ae30cc719e16c4390606b8c9314b70ea20c4c8d106b98a36cab18633c6993a1a2204358e919e22c2a86512a1d46a86898e21c3e86b8d513a1dc2a8b72b46193e0cf26c478690d13043887d0cf37c35ca30db1a255833cd73144986b98e1be3146791613639c608d11162ac678df27c1123588d15a1a44c92a19e26c738d112a419720d528c6188115a1bc418d11b63a4698558950ba22c358c331c37c639721f43446d93e224679421b63a46a8c710e2643246f9122e46b8950951723a4648d518e4587389b1aa2e46f93e17235c3d8631aa27c698db284b1))

set_option maxHeartbeats 8000000 in
private theorem closed_87_11 : ClosedState 87 238 (0x200000008000000000000000000000, 0x40000000431020c20c08000000000000000000) :=
(br 110
(k 5 12 0xb91322dc518c11b623c2c46391613e3b8890b11824d8ab)
closed_87_10)

set_option maxHeartbeats 8000000 in
private theorem closed_87_12 : ClosedState 87 238 (0x200000008000000000000000000000, 0x40000000431020c20c00000000000000000000) :=
(br 75
(k 6 16 0x192184bb0a634c618dd0c91be224618dd1a624c438953146786a89511a37c628931ba18a619620d51ba588ad18a418374b111235ca109b1062ac3083110a1e4498d31ce2545d8d715a5c8d1)
closed_87_11)

set_option maxHeartbeats 8000000 in
private theorem closed_87_13 : ClosedState 87 238 (0x200000008000000000000000000000, 0x40000000431020c20800000000000000000000) :=
(br 82
(k 7 17 0x12630c6e8df0d528c6998a33c6d8618cf1ae588698cf1b61ba588d725c1aa4a88113230c678db1ba5d8678df1460cc388930d235c3d88520c23c228931862b47388110637c6a98218e1743e87711a34c5d99218e33c6d8e718a19e508c90fa224d10c51ae3449d)
closed_87_12)

set_option maxHeartbeats 8000000 in
private theorem closed_87_14 : ClosedState 87 238 (0x200000008000000000000000000000, 0x40000000431020820800000000000000000000) :=
(br 94
(k 7 19 0xd519236c192698c52b436c9b0ad344408cf09b18a7486289f18e4584a8850ea20c648ad1aa608639621622ac6a8e915a6f820c6f95636c3e8c916233c568c721c31c568610fe3a46e8d51a64c8568c51be2c46d8dd2ec2ac408c91be33c7486493615a5c8d125c1a237c5f0ea4e834cdd18a20c678c113a344a5)
closed_87_13)

set_option maxHeartbeats 8000000 in
private theorem closed_87_15 : ClosedState 87 238 (0x200000008000000000000000000000, 0x40000000411020820800000000000000000000) :=
(br 113
(k 6 19 0x5b88118216e5686f89b1f4448568c11fc618a11561822b4638b721c3045b94616e5284a89f14a31c8b04696e6b8608df2c43045691e2ec34497)
closed_87_14)

set_option maxHeartbeats 8000000 in
private theorem closed_87_16 : ClosedState 87 238 (0x200000008000000000000000000000, 0x40000000411020820000000000000000000000) :=
(br 83
(k 7 18 0xdb1a2254739463a4234589aa18a3a4688c71aa4d85287d3041243a8a3116304dd1be1b635c6e8e72e436c688689261d45c88316221c6a8688fe374628c7083294bd0b91a630c639c61aa35c4a8891a64e839c5f0ea35c36cdf1ba38cbb)
closed_87_15)

set_option maxHeartbeats 8000000 in
private theorem closed_87_17 : ClosedState 87 238 (0x200000008000000000000000000000, 0x40000000411020800000000000000000000000) :=
(br 89
(k 7 21 0x132204238910c91ce354a30c53047482f92a1822f4628fa1aa25c6f8d71323045d91a2243446a8e911e2546b8c122c3543a48d112204648fe38c2f44a8d30fa2046d8e31223a46f93e1c636c738d130c1a22f93a1aa37c448c31222ec718db19235ca50c50ee27c4e8a53743544587d1ba6386a8d114a184698bb1b637c6e89d102244a1)
closed_87_16)

set_option maxHeartbeats 8000000 in
private theorem closed_87_18 : ClosedState 87 238 (0x200000008000000000000000000000, 0x40000000411020000000000000000000000000) :=
(br 95
(k 7 16 0x3743a8e71ae3042ecc90d71422b4638dd1d230c8904a9a25186d8a115a3246e8c722c718608c71a63246b85d1423a46e8852c41fc718810ea1bc37cab1ba36c748748991a63449d09508e588c92f42243a8dd18e35c9b09517631c738db1d2304698e31621ce36c8b29c1dc388990ba26c1a8d71922b4598599121ba5d8e314234497)
closed_87_17)

set_option maxHeartbeats 8000000 in
private theorem closed_87_19 : ClosedState 87 238 (0x200000008000000000000000000000, 0x40000000411000000000000000000000000000) :=
(br 101
(k 7 22 0x6a9622cc448811221aa538e30338a712a3a46b9623e88f0d52ec3046f91a0c71aa588f60dd2c49b06396230c990e32b42c45d9921623545387b1d22645f88911e26c698c915a4e8638df13a1945189b18234cb90d309e0c4438bb11a23c2c8c31c6204748c91162646b96e0b91fc538b713a1ec618df33c354538e31d22b497)
closed_87_18)

set_option maxHeartbeats 8000000 in
private theorem closed_87_20 : ClosedState 87 238 (0x200000008000000000000000000000, 0x40000000401000000000000000000000000000) :=
(br 112
(k 7 19 0x17a2ec38cad0b714a3747f1462745388f1be2fc2b4c319626418a5b8a71be33c2b4831a62f45f8a32042f46f8c317e5983c8df1022343b88913223c4b85d0ca2dc314ad0ad21c5f91619e38c5f8b12842dc7188d18633c6f8679422c49f0cf10e25c5b8dd13a2ecab)
closed_87_19)

set_option maxHeartbeats 8000000 in
private theorem closed_87_21 : ClosedState 87 238 (0x100000008000000000000000000000, 0x40000000603a004922c0000000000000000000) :=
(br 98
(k 5 16 0x728c70c91ca568cd0c926c0c13347096629c4388f03a19a458dd15a324930c3196548538c71964a8d5)
(k 8 26 0x1ba33cb317e38c6a8bb0d519238c738649761825f8729ba538608718e52b4478bb1ba3e8cd0d50e53245f8e31ce19c31c7311e3348d02f87d11230cc711e20c348dd1aa33c669160e31ca33cc319a25c6e8bf2a40bb1920695a0d517ca71ba22c29c669121ba214438a71023545d8e72cc2a4738dd2fc9907388304e4088b0cd264288668f613c3686911a3746a8e50c11ba394b30c110a144418790f62343486d1ba4488f1521aa5f8e326c0a933c7198e1ec408cd0fe39430cbf0cf2ec19e638cd1ca2ecc906a8ad31c6691e19e3246a8e50de22441936374a102ccc917e728c70c73346e99606f2fc738a90ce25c2f8711361ec658dd0cd24c4c8a114e70831c6696630c244950cd18e648e50e219a394718c325c3e8728390e221c4a8cd1c2418dd08711a1ec2f84b1ba334890c91aa4d8638e51ba38c7094e1c25083248b14217c3985712a26c708cd1ce4c8618a712e1f46e8cd32cb5))

set_option maxHeartbeats 8000000 in
private theorem closed_87_22 : ClosedState 87 238 (0x100000008000000000000000000000, 0x40000000603a00492280000000000000000000) :=
(br 78
(k 5 11 0x17e152284c71963845d87d0d51662b4991921966e8b5)
closed_87_21)

set_option maxHeartbeats 8000000 in
private theorem closed_87_23 : ClosedState 87 238 (0x100000008000000000000000000000, 0x40000000603a00482280000000000000000000) :=
(br 88
(k 6 18 0x2a46798e3946e8458d21ca33c7b10235430cc91262fc2fc970e517e4d83b8d519e26c4b8e717e4c89d0e516a30c7187297e508e1)
closed_87_22)

set_option maxHeartbeats 8000000 in
private theorem closed_87_24 : ClosedState 87 238 (0x100000008000000000000000000000, 0x40000000603a00082280000000000000000000) :=
(br 94
(k 6 16 0x1ca19a374bb13219a448cf0e12043d8668a925c418668a71ba1c43f8611c66087296219a4a8728e32d46481764d8e13349d)
closed_87_23)

set_option maxHeartbeats 8000000 in
private theorem closed_87_25 : ClosedState 87 238 (0x100000008000000000000000000000, 0x40000000601a00082280000000000000000000) :=
(br 109
(k 4 10 0x608bf1523747188d12a32c4d8e1)
closed_87_24)

set_option maxHeartbeats 8000000 in
private theorem closed_87_26 : ClosedState 87 238 (0x100000008000000000000000000000, 0x40000000601a00082200000000000000000000) :=
(br 79
(k 6 21 0x4d8cf1322f4608bb12e166738711c63844886696a1aa628dd0c51661bc6a8e31ba6185698e0b33343885d12221c5a8c318e38c6a8e11ba50839c7098e5885d8c732c31cdb)
closed_87_25)

set_option maxHeartbeats 8000000 in
private theorem closed_87_27 : ClosedState 87 238 (0x100000008000000000000000000000, 0x40000000601a00082000000000000000000000) :=
(br 81
(k 6 13 0x6689d16a37429c5a89d324628e50e316a36cb10e11c64f87197a1ca3246e8791ce314478e116a6185e8cd10a244508c31122cc4e8dd1ce5f8d5)
closed_87_26)

set_option maxHeartbeats 8000000 in
private theorem closed_87_28 : ClosedState 87 238 (0x100000008000000000000000000000, 0x40000000601a00080000000000000000000000) :=
(br 85
(k 7 25 0x8d0d26286f152224618e10e52c4718629aa2f4394718e7186478618c124431c2e8350de2245e92a19a254548c117e5d8708e31124b8668891c63944888d1c22ec2e93e36c2fc619ba1822a4448b11b639c7193619a2ec6d8e11363747193a136314c90a90f231c4889f1c2374588e31b66586a8bb12a39c4f8db1922245888b13637499)
closed_87_27)

set_option maxHeartbeats 8000000 in
private theorem closed_87_29 : ClosedState 87 238 (0x100000008000000000000000000000, 0x40000000601a00000000000000000000000000) :=
(br 91
(k 8 21 0x4c8c91c222c5d8488e71ba384ab0c52041ca559060c92ac4c8dd24c71832c3698e3946e88b1c2588648dd1624b8728cd0ee254558648c52047193618e1a42b8b10da23c4b87317639c6e8e327431c6286112e2ec4e8931222c4708e327c3244987d102234728629362444a8e328c3347286d0be314518448c5204334728610ce1b44c89f0be2ac4189325c3349d0bb2547197a19a204588931461344486d12a38c468c733c12233c588dd034338bd0da3842d88b12e2eca91b618e1843c8910fe30c4a86396a2a43749f1b6384a1)
closed_87_28)

set_option maxHeartbeats 8000000 in
private theorem closed_87_30 : ClosedState 87 238 (0x100000008000000000000000000000, 0x40000000601800000000000000000000000000) :=
(br 105
(k 7 19 0x6a8391c22d42546a96228c4289f1b633c39c678cd132384890d517e2d4589360c3354678b518e2fc6d8e129c658588c716e36c4d8cb2ac31c5a89514e21c548cd3141226a8991ce17c4d88511a384368b517e314638679421c24f87b2b433c568bb19638497)
closed_87_29)

set_option maxHeartbeats 8000000 in
private theorem closed_87_31 : ClosedState 87 238 (0x100000008000000000000000000000, 0x40000000601000000000000000000000000000) :=
(br 107
(k 6 23 0x12a28cb10f632c418610de36c6489915a22434c9708922c2246a8d316232c9f1261ce2646d8c129c558b709b14e6784b87913e5e8e3)
closed_87_30)

set_option maxHeartbeats 8000000 in
private theorem closed_87_32 : ClosedState 87 238 (0x20000008000000000000000000000, 0x40000000701029800200000000000000000000) :=
(br 94
(k 5 17 0x16e27cd71ba23c3e86b9521ba618cf16205c8966f95626c68830cdf2741aa728df2d4274258c31a2528e1)
(k 8 29 0x6f8b906a9a64886e8b92ac738e10d50d72e47090a1a637c3c8e71c24683744a9aa1cc3b8791ce3846b95233c172698cf1ba588db0b916236c428a9106374e5037cd32e43c89f13636c738e51f436c678e11ce4082a4d50760e44f8e11ca2c46d8cf0f21f47390e16e37c6e87090e1ae3e8811ca448728d319e1e47f05c8d71b65d8cf22c36c6e8374d51b635c588e12dc3e8e723c12a6f8e51ce384c30698bb12a2442b08a1e44788719e30c6d8e1284374678c30f22246d8e71c253830c4387f11e24cd51ba39434c7293e204488db1ce384b302c4d32dc6f8d51ca25c3944888f10a1ac408e11a6254831161aa4d8b90fe1aa538678d32846d96a13633c354ab1221624786793a15633c9f0fe21c5086794e2cc708c31b66885b8df1aa1a6558a71c20b134c871b635c688619421aa5994a0d72dc6789b11e2ec5988b06b9722cc6793e36c2ec6794221c528e11ba39cad))

set_option maxHeartbeats 8000000 in
private theorem closed_87_33 : ClosedState 87 238 (0x20000008000000000000000000000, 0x40000000701029800000000000000000000000) :=
(br 81
(k 6 20 0x708d134c6f89b0d312a5b88b0e11ba588870d12944f8ad0df2cc6d8d71ca1ca5e8374d31be2ac388951ca36c6b9421ba488d5)
closed_87_32)

set_option maxHeartbeats 8000000 in
private theorem closed_87_34 : ClosedState 87 238 (0x20000008000000000000000000000, 0x40000000701029000000000000000000000000) :=
(br 95
(k 6 20 0xc313a20c478311262cc528b51766f86f95a1fc4082e4df29c5082f4528b937cab0df14e35c698e116a2445088128c6d8e7)
closed_87_33)

set_option maxHeartbeats 8000000 in
private theorem closed_87_35 : ClosedState 87 238 (0x20000008000000000000000000000, 0x40000000701028000000000000000000000000) :=
(br 96
(k 6 17 0x1ce2544b85b91e2e4598bf0e716a2f4488fa36c568618b915a2fc5a94e1c2678538ad19e68814a738b73846d8d519e518708cf26c33c6d8ad17e508df)
closed_87_34)

set_option maxHeartbeats 8000000 in
private theorem closed_87_36 : ClosedState 87 238 (0x20000008000000000000000000000, 0x40000000701020000000000000000000000000) :=
(br 99
(k 7 28 0x4d8871262cc678d10d21c46986d91e22433c8b14616a428771ca0c116a5b89319e418a70b51ca2e48d0d1274508d70508e717e36cc10e62245189313a34c344b729416e4883b0961cc678a30821c46b8c12f436c7298617236c6b8d31ce548508d110a274298b71b633c518d31ce4f8e1)
closed_87_35)

set_option maxHeartbeats 8000000 in
private theorem closed_87_37 : ClosedState 87 238 (0x20000008000000000000000000000, 0x40000000701000000000000000000000000000) :=
(br 101
(k 7 23 0x678d518630433c7d0be1be5588f0d5244374890ab26c1546a91636c7286a8cf16234ca90df1ca354970dd10e34c6a86a9562a46894a1a2374b705b9ca3046d8b12340f26f8b71762a4678d527c394ad0ad1825c85c8b71a636cc7)
closed_87_36)

set_option maxHeartbeats 8000000 in
private theorem closed_87_38 : ClosedState 87 238 (0x10000008000000000000000000000, 0x40000000721003420000000000000000000000) :=
(br 79
(k 6 14 0x32c6e8658d32845487913636c3147296e16e1fc458e712620c4d8dd18a33cb10c51ca344588791ba5d85b8dd196314a30bb1a22d4ab)
(k 8 31 0x9919e1ac698d71b66f84495a1dc1726f836c992b48b0df1a63945d94e0b937c790d119e1843c8d321c0d32b4729764082e4e51a62144383b0ee204538790e24785692215a35c4786f9721ce24c729024686f93a09d37c699961a63943c8931fc1962743286f12e23c4d8712b4688e51b61e44689333417e36c4e8d337cb10cb0d31965688f0a91a24382a4728d12b4cd16241811e668d71ca2fcad0f237c5886f9725083346f8e52b4738d70f234c3d88f1263446d8b11425281ca2ecbf10624c1c84d10236c6b8a11a2294df0df32c2ec9d2ac33c6d86b95219617c3c8912045586d91e06d8ce568cb264728b10df1ae394a10df1ca5c86b92619a3946d8b926c7396e1b632c2b4d311e39c558b91166e837cd117e20c3a88d196334698dd0cd1a65886594a1ca5b89128c3445c8750fe2b44889714229c528b71a62746e8cd1b65a8728cd1261a43c8d116a2fc5189d1622946e8cf1ce35cc5))

set_option maxHeartbeats 8000000 in
private theorem closed_87_39 : ClosedState 87 238 (0x10000008000000000000000000000, 0x40000000721003400000000000000000000000) :=
(br 89
(k 7 16 0x1963444e8d308b1a61d4378e7196568b51ba1be39437cad16a3746994a1ba2d4688270d21ca36c6595a2047393e1be3946d8d312e2e49b0db0fe25c3749f11a2942a89116a344a108d1361a42a8e7172344729460ad37c6987f10e23c458a31a25f8c5)
closed_87_38)

set_option maxHeartbeats 8000000 in
private theorem closed_87_40 : ClosedState 87 238 (0x10000008000000000000000000000, 0x40000000721003000000000000000000000000) :=
(br 94
(k 6 19 0x2ccbf1a62c4148a706a2a43b89d0ea20cdf0dd1b63944d8d12b41a6568df294628cd0e51be334698dd2dc3949f)
closed_87_39)

set_option maxHeartbeats 8000000 in
private theorem closed_87_41 : ClosedState 87 238 (0x10000008000000000000000000000, 0x40000000721002000000000000000000000000) :=
(br 96
(k 7 24 0xbf1363145b8629721c46e8cb0dd19a33cab0c51ba3f82e46289b09e1c4532343148109b0ae1642c4c50e2374930cd19635c469061ba2044991e1ce374678812442345484907233c408cb1561ac9f08d13e20c6295a16e20c558972d42fc589461462c46b85319e2a44c8ab11e24ca505d8791365f8cb13e28c2786f172374b30ad1ba5e8df)
closed_87_40)

set_option maxHeartbeats 8000000 in
private theorem closed_87_42 : ClosedState 87 238 (0x10000008000000000000000000000, 0x40000000721000000000000000000000000000) :=
(br 97
(k 6 22 0x76194598b517e214398db19a19a478e713a1ca1dc688db264ad1461a22cc6794225c2044b8cd2dc34c5a8b317a28c9f19615a33473982196344ab)
closed_87_41)

set_option maxHeartbeats 8000000 in
private theorem closed_87_43 : ClosedState 87 238 (0x8000008000000000000000000000, 0x400000007318004c2500000000000000000000) :=
(br 89
(k 5 12 0x1ba394388c3196204458729721724f8699461aa538db)
(k 8 27 0x17e17e4b88f10212c6581243a8db3249b2a46e8d30951ce3546e86a8e71ba4d8d30c918a394348dd1a24b9620d118a23c2b85f0a60fc258770fa1ec548e51ba588cf1ce274890c908917639c2f8451a23543c87b2c43e8cf12636c8b05d8751ca24c4d889324328cf1a63548d0b1186186274498e72fc2ec891ba34c9906e9761a43e88913a2544b8d31862346d86e9963443446590633c9f08d19219e3545d93e39c17c9d1a60be21c4e89f2646e9720dd1a2588990be2344d83513a31418a6488a1944a89f10636c738648c51961944a8bf1ce5c8cf1a6354a30d11b6194418344c91aa34c9d1ce33c6e86a8650fa2346e8e71525c86889511e1d47289913634c658dd1b65d94e07110230cc90711023449911a194738b90d117e518890b922c7282045c8d10be648e70ca0ec398951ca538679763740d11026786f1a627c6d899324738dd26cad))

set_option maxHeartbeats 8000000 in
private theorem closed_87_44 : ClosedState 87 238 (0x8000008000000000000000000000, 0x40000000731800482500000000000000000000) :=
(br 90
(k 6 17 0xd128c6e86192a394428ad0b11ba2e4a711a354498689361a22e49f1ce2cc2cc568e71ba2fc6489b1624c8db)
closed_87_43)

set_option maxHeartbeats 8000000 in
private theorem closed_87_45 : ClosedState 87 238 (0x8000008000000000000000000000, 0x40000000731800482400000000000000000000) :=
(br 80
(k 6 17 0x648d32c4618790a31a61dcc513e14634c891aa3443946d88f13a25c6988d1aa4d81723d99226c6989f18a30c6d8dd2ec36c728dd12a3444e8d529c3746d8c92a430c6a8d111236cb505199234c5d8d1186568b3)
closed_87_44)

set_option maxHeartbeats 8000000 in
private theorem closed_87_46 : ClosedState 87 238 (0x8000008000000000000000000000, 0x40000000731800482000000000000000000000) :=
(br 82
(k 6 22 0x588bf12634c162628dd0b2254418931ca3549f15233c738db1661a65d8739021923749904e9922547388116632c6e8cf10653819e648e736c6985b1ba568598db2d42b44085f0ca23c628b5166354a1)
closed_87_45)

set_option maxHeartbeats 8000000 in
private theorem closed_87_47 : ClosedState 87 238 (0x8000008000000000000000000000, 0x40000000731800480000000000000000000000) :=
(br 85
(k 6 19 0x5d97234c4988919e2046e8cb0f209517c2488b09a688738dd1ca4f86886a8dd2e4678791024c8728d517217c418931ce5a8688bf0f224c448811a64e82d4339a2354738dd1a633c9b0e51ba5086e8b529432cdb)
closed_87_46)

set_option maxHeartbeats 8000000 in
private theorem closed_87_48 : ClosedState 87 238 (0x8000008000000000000000000000, 0x40000000731800400000000000000000000000) :=
(br 91
(k 7 23 0x344628dd0c51a2588951ca2347385898636c16228c3d99230c739021ce34c6e8d125c3281445899234c6d93a18a3744f8ad09e21c3c89d12a394314a316a30c3e8570ca2346d94212a20c6285f1ce394468cf2e43745c8832a4558a5)
closed_87_47)

set_option maxHeartbeats 8000000 in
private theorem closed_87_49 : ClosedState 87 238 (0x8000008000000000000000000000, 0x40000000731800000000000000000000000000) :=
(br 94
(k 7 19 0x7114e0ea34ca31660254bf3446297225c4987316633c8b14a2ec2fcc30a717e2e4a90bf0961c4448d114629c338d5152164728bb2c43245996a1a228c318e51762a43289d14a2d4b708b126096448970662045487510630c5b8bb16a294ab)
closed_87_48)

set_option maxHeartbeats 8000000 in
private theorem closed_87_50 : ClosedState 87 238 (0x8000008000000000000000000000, 0x40000000731000000000000000000000000000) :=
(br 107
(k 6 23 0x5f8bb2ac4d9a21dc3a897196324568e51660bd344648b51663949913a192394628d527c3447d14a23434ca30d51a23245689713a2cca10d129c324b7)
closed_87_49)

set_option maxHeartbeats 8000000 in
private theorem closed_87_51 : ClosedState 87 238 (0x8000000000000000000000, 0x4000000073f220002000000000000000000000) :=
(br 97
(k 6 18 0x518b50679a24189717a2dc5f8304a707e0c71f43595a1624383519e26429c970b1274628538c523c1ca569662fc304a339c508d5)
(k 8 23 0x9f334638638cf12e2d41687b13229c9b1aa314729ce2745e8d706a96a21c18e739622a43e8ad1321ce394c91720d72dc5c8c914e2b46287d24c19e35cb715a4d835cb715a1dc4393e27418a35cb715a668bd34406b96e31c539a22c4668ad18a739820cf0c12b44989f13a2e4478a711a35ce707d0b926c478a718a27c3b8ad14a2344a8d73945e8d528c3246688f1720c71ca568244c91ca2743085316a518a71aa738bd04c8b9394738c935c3449706b891136728cd27c609660589361921dc4a8d51ae5188915229c5a8ad0ad294468cd394a10608cd1667386a8ad16e39c628bd11a72833c228791161bc3e8a918a234598e539c9f07398239434877102274568b319a528334e71ca5382dc629ca508c92ec0ad1526387513a2646b89b1aa2e45d85d94e738e50609ce1643288f0ea1f4628a50aa1e46889113a2844a8b519a354a306a9ca5e8354e52c4bf))

set_option maxHeartbeats 8000000 in
private theorem closed_87_52 : ClosedState 87 238 (0x8000000000000000000000, 0x4000000073f200002000000000000000000000) :=
(br 101
(k 7 26 0x618c90fa234379323446687518a35c508c71aa20c2846a9021a235c890490be1f4638cf244344678a1106314408a511235ca90b5142264b70d71aa344bb11e1865f8548cd17e2d44b8d726c2b4528b318e2fc6b8d528ce5)
closed_87_51)

set_option maxHeartbeats 8000000 in
private theorem closed_87_53 : ClosedState 87 238 (0x8000000000000000000000, 0x4000000073f200000000000000000000000000) :=
(br 85
(k 7 18 0x152658b117224c3544d86693219a31cb7146394469ce06a9622e4e51ce19a6889f0e531c458c935c0c732c6b8b70fa27c5c9ca508738e51425286a8b7152304394c514227c408c91a25d8738629820b922c629aa2643949b0e52c439cbb1965f832c2b1ce2646088f18e284688d530c4e8bd)
closed_87_52)

set_option maxHeartbeats 8000000 in
private theorem closed_87_54 : ClosedState 87 238 (0x8000000000000000000000, 0x4000000073f000000000000000000000000000) :=
(br 105
(k 6 20 0x2b4408b919e20c4f84b15610227c9b1ae21c6a83a8b91aa344b31321722cc6789f2ec2ec298a513e12c6b8ab19231c689521763449701ac8133c468a515216c4a8cd0a92ec6b88f1a2538648c730ce7)
closed_87_53)

set_option maxHeartbeats 8000000 in
private theorem closed_87_55 : ClosedState 87 238 (0x8000000000000000000000, 0x4000000073d000000000000000000000000000) :=
(br 109
(k 7 19 0x618cf18e2f45c9ca3244d8cd13a344ad05c8d3132478c31621e41a24792e35c3b8728c726cb706b9ca6583946b96e2b46189310e2446593e0cb3947389313a27c5f8711322f4649560cf1862b45b8b31962f4e51a2334a305c8b7176294588cf0b928c539ca508c1)
closed_87_54)

set_option maxHeartbeats 8000000 in
private theorem closed_87_56 : ClosedState 87 238 (0x8000000000000000000000, 0x40000000739000000000000000000000000000) :=
(br 110
(k 8 28 0x618db39c728598c72e42fc31c5f9321f46d8ad19a30cc90c9186418d519e31439c648711862f4628831aa33c970479661444989718a29c418911161745e87711233c6a8b92a4304518831aa5882c4a315a224418c918a354609360cd28c394ad12e2c4548d518a24ca50639ce4e8136638cd0da274e71ca2945496e0a2244588931b626c4a8c51663546193e1923044a8b71321ce24c971862941625193e2f44e9560c713e1644486912225c5a8771b6334548a714a2b4e5284658d3)
closed_87_55)

set_option maxHeartbeats 8000000 in
private theorem closed_87 : ClosedState 87 238 (0x8000000000000000000000, 0x40000000000000000000000000000000000000) :=
(br 108
(k 0 0 0x0)
(br 118
closed_87_9
(br 117
closed_87_20
(br 116
closed_87_31
(br 113
closed_87_37
(br 112
closed_87_42
(br 111
closed_87_50
closed_87_56)))))))
end Case87
namespace Case88
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 88 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 88 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 88 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 88 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 88 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_88_0 : ClosedState 88 238 (0x400000010000000000000000000000, 0x20000000050808500a00000000000000000000) :=
(br 102
(k 6 19 0x1b239c9b1b630c498850b20c12dc6f8c31762d45291e11e4185a8df13e24c6292e3543545d9421423d86190e34436c618a11a24e8688df1a64c8e3)
(k 8 26 0x6c86c8651825288f06c8dd1523147491620c478d11263046d8fa17e4c8428931ba3648d10e16e3146d8dd24437ccb06c99637c7188b19236cb504f996738718b5126182738db15a3446e88f2ec15a27c5f9b224c6d86d95224416e2b4d91a2374bb1961ba3a46d96a39c9b0bb05b9b237c718d117e5282fc469b23246588b0b61b4688870f636c9b0529b237c648fe2646283c9123a42ec6d96a39c6e9421921444487b1d236c6a8e30bb37c5f86c9ba1be38c688c912e43837c5f26c37ca10dd314ab0659562846c8670831b631491126142234648df21c16a5588112a4d8a917e1a432c4888b0f23645d8951362d4364a11be528294c51563a44d8a10f22ec9708d1263145088114a1a44a8991b637c8906594a2345f8d912626c648bb05f8e9294a109322427c7488d09626c3f12a264ad34c09d1ec568b51c66f8d31122ac1d2428932a46d8d11ba39cc3))

set_option maxHeartbeats 8000000 in
private theorem closed_88_1 : ClosedState 88 238 (0x400000010000000000000000000000, 0x20000000050808500800000000000000000000) :=
(br 81
(k 6 26 0x18a3288d0f237c3f8490a2698b50d22043049711e1c66687b0cd2745d8d91a226c274b707710a2d46d8b730c34c628972b46e8d5)
closed_88_0)

set_option maxHeartbeats 8000000 in
private theorem closed_88_2 : ClosedState 88 238 (0x400000010000000000000000000000, 0x20000000050808500000000000000000000000) :=
(br 83
(k 6 17 0x3548b15a1a63f86716e3046e8d912e08b34c6a8dd16e36c910d91262d45593639c3547199a1c63046c8db28c618d1)
closed_88_1)

set_option maxHeartbeats 8000000 in
private theorem closed_88_3 : ClosedState 88 238 (0x400000010000000000000000000000, 0x20000000050808400000000000000000000000) :=
(br 92
(k 6 20 0x8b0ca2acbf13a114528a70cb12a17c618ad14a1964686188d12e4e899142314648e937c688dd0df1b225c6e9463346d8e7)
closed_88_2)

set_option maxHeartbeats 8000000 in
private theorem closed_88_4 : ClosedState 88 238 (0x400000010000000000000000000000, 0x20000000050808000000000000000000000000) :=
(br 94
(k 7 20 0x13e17230c7194624c36ca70df2ac3d86f8cd2044a8d11d23746c84a8c534c334478a314e1ec438e71723a4688d926c37c538ab18621c738ad1a21ec6e8e31d2508698c51421945a88713e29c668e71ba3447492e1be36c668d11ce3644b8d327430c6f8db1a63143d8d91ba3a4a9)
closed_88_3)

set_option maxHeartbeats 8000000 in
private theorem closed_88_5 : ClosedState 88 238 (0x400000010000000000000000000000, 0x20000000050800000000000000000000000000) :=
(br 99
(k 7 20 0x16e1646a8c115a2444a88d0c121c6f8cb1323a432c5d8830de2a4618cd2d43046c8d11aa264ab0cd1ce30cbd0951862b4458ab17a698698b50d32944b8a91b25f8618d116a2ac5f89129c3a46c87d1261bc688a711e3345182d17a30cb9)
closed_88_4)

set_option maxHeartbeats 8000000 in
private theorem closed_88_6 : ClosedState 88 238 (0x400000010000000000000000000000, 0x20000000050000000000000000000000000000) :=
(br 107
(k 6 24 0x2786111a0cc4c8a50fe3145a88f0cb2e4688e719229c508cd16e18e244699761a62ac9b0cd1761764c87f11e3a4314b514e26c5b9461d226c3d86f11e39c568bb1a22846692e05e95625c649a64f8dd)
closed_88_5)

set_option maxHeartbeats 8000000 in
private theorem closed_88_7 : ClosedState 88 238 (0x400000010000000000000000000000, 0x20000000040000000000000000000000000000) :=
(br 112
(k 5 26 0x851262243f86d0b72943c89f1522ac6888716a284538c509d36c4889517215a6c8bd17e35c6e8e9)
closed_88_6)

set_option maxHeartbeats 8000000 in
private theorem closed_88_8 : ClosedState 88 238 (0x400000010000000000000000000000, 0x20000000000000000000000000000000000000) :=
(br 114
(k 6 24 0x28c3387094e1464488d12e20c548911aa26c408709162841426892a2ac628b51be3646486f8850aa11c448830f62dc2f8a918e3147097e0e124c508971822dc4d88d102254558b517e37c6497617e31ca5)
closed_88_7)

set_option maxHeartbeats 8000000 in
private theorem closed_88_9 : ClosedState 88 238 (0x200000010000000000000000000000, 0x20000000406042304310000000000000000000) :=
(br 75
(k 6 15 0x6b8bf13633c124458f619e5287f14e23c7185e9be23431c538e319e294498833143142e89f1261fc4688f13635c678b51927387489b11a27c6f8891ae2fc6488f1c6364af)
(k 8 25 0x17e27c2fc7512238ca91a60d324c2d8850ce184488e731c39c3a8e323c578698af1c637c7394a35c1243a85d0e71264586f9520d4718e90c71264798a0c717e548af18a35c7b0bf13e31c698af1c6314830cb16620c478df17e3247f06292632c4e8649ce081314af0e720c39ca526c1b41cc448d3294314af1061ec3549f09f26c3c8df17e38ca706718229c7189d17e12629c9f2d437c698e91521c63e88115e1d23f8791ce31434c9b09315e20c628c729c1a64a8e718a5997a0e3304658470f631c7482f82b0f21045e86f1a635c628c72a41965a8d718a39c7491e18a3f86b8e718a18a578a726c3a4a50a717e18c718b51ce4499e1aa3044d8bf18a38c3d88914a17e428cf0df2bc33c830df1fc33c8f38418e748830de29c35cc51c60c52bc5a88315231c5399e14e4483a4cf1963246f9361d235cd31c2468678d71661964f87b12a1aa4586594e38c5289319239cd9))

set_option maxHeartbeats 8000000 in
private theorem closed_88_10 : ClosedState 88 238 (0x200000010000000000000000000000, 0x20000000406042304300000000000000000000) :=
(br 76
(k 6 13 0x1aa20c2bc6b9d21e4488d91c20ce1fc578e10a7304cf12e1d235cb50e919e3846a98e11a4786a8af1be35ce7)
closed_88_9)

set_option maxHeartbeats 8000000 in
private theorem closed_88_11 : ClosedState 88 238 (0x200000010000000000000000000000, 0x20000000406040304300000000000000000000) :=
(br 97
(k 5 13 0x32c708c715e39c6285f8e919e408d90e91b2528738c529c39c639261be314498a711a39c3c92e0e9294d3)
closed_88_10)

set_option maxHeartbeats 8000000 in
private theorem closed_88_12 : ClosedState 88 238 (0x200000010000000000000000000000, 0x20000000406040304200000000000000000000) :=
(br 80
(k 6 17 0x6f8d72d46a86a98e16a4189f0c724c738b30c31d235c5f8cf2943f88d0cb1c62fc3d8e90c71aa4f8cf11a5e8d30e31a630c49883314354e1)
closed_88_11)

set_option maxHeartbeats 8000000 in
private theorem closed_88_13 : ClosedState 88 238 (0x200000010000000000000000000000, 0x20000000406040304000000000000000000000) :=
(br 81
(k 7 23 0x628e910223c6b8cb12629c61838cc51d235c8506299e24c3f8631863d8991b23841c6678c51c23a46196a0cb0fe234428af1b23a4cf1ae24c7094218a6f838cc51d235c970af1362146f8e1186364a505e98a3a4b30d715e37c3d8651b26485a88f11238c708df1924f8d5)
closed_88_12)

set_option maxHeartbeats 8000000 in
private theorem closed_88_14 : ClosedState 88 238 (0x200000010000000000000000000000, 0x20000000406040300000000000000000000000) :=
(br 86
(k 6 20 0xe71d26385f18237c5f8698932f43d86b88d1be354a11c61a66584b8d528c708648891263a46b8d51824f85f9b21b24d8648e113634c9d0e91aa34c6b85d1ce4c8c3)
closed_88_13)

set_option maxHeartbeats 8000000 in
private theorem closed_88_15 : ClosedState 88 238 (0x200000010000000000000000000000, 0x20000000406040200000000000000000000000) :=
(br 92
(k 7 18 0xdf18a384738c318e3246b8e90c723c39c5792614239c648e31be314578d91864b8568c31b234c7186f1ce37c7094a14a31c708c30d725c738cf224314568a51ae364a305e94637ca70cf0f223c4e8a515a324658d91ce4d86489b1b233c568971462846b8e314e3a49f)
closed_88_14)

set_option maxHeartbeats 8000000 in
private theorem closed_88_16 : ClosedState 88 238 (0x200000010000000000000000000000, 0x20000000406040000000000000000000000000) :=
(br 93
(k 7 23 0x19e254468a90d519e4e88111e1ec5f8c90a911e2744086f17e33c9f1c628c4486f8e31ae1f46497209219c478691122e4648a324c7086a8e71ae33ca50a31aa2546487f25c3646b8a51ce37ca10bf1c237cad0df1ce6185e8cf1aa30cc7)
closed_88_15)

set_option maxHeartbeats 8000000 in
private theorem closed_88_17 : ClosedState 88 238 (0x200000010000000000000000000000, 0x20000000406000000000000000000000000000) :=
(br 102
(k 6 19 0xe713e12c5c86b8cf1fc2646c8b929c27ca30cb1ae33c7094230c354619660fe408598c3176204890c31663846b91a0d71963396a166628598c515a0041b8bb13e30c970599ae3545a8d91c230ca509b16a648e3)
closed_88_16)

set_option maxHeartbeats 8000000 in
private theorem closed_88_18 : ClosedState 88 238 (0x200000010000000000000000000000, 0x20000000404000000000000000000000000000) :=
(br 109
(k 6 17 0x15e39c5c89b0e7234418d319e30c6686189f18e37c4b8bb1d22fcad0e92f43a4698df12e5087489b16637c4b93215a37c6694629c37cc1)
closed_88_17)

set_option maxHeartbeats 8000000 in
private theorem closed_88_19 : ClosedState 88 238 (0x200000010000000000000000000000, 0x20000000400000000000000000000000000000) :=
(br 110
(k 7 23 0x2f4a712e2644d8890fe21c6f8c50af1163043a84310636c4b8d92542f45a8cd1d236c4d90219a3046289b1be468668c329436cad13a196508e10970921bc5e8830ba384508991be28c4389b13a294b30ad1be2844489b1b23345a8db27c17a658e9182254528ad1665f8608d518a37ca90991be30cb9)
closed_88_18)

set_option maxHeartbeats 8000000 in
private theorem closed_88_20 : ClosedState 88 238 (0x100000010000000000000000000000, 0x20000000681001440000000000000000000000) :=
(br 84
(k 6 21 0x628d10e636c7187b0fe394314728bf2bc2346288314a478728d32743943e8d118634cab0d322c4b8728a524c17e729ba3841a65288d1c2518728cf1863844b8dd26c25c708dd1266a8d7)
(k 8 26 0x234648731ca5b8d10a134c394930d31f41a62fcc71ca26c6b8d1264394ad0e5294628394ad0ce1dc5b8c511e1ca5287d1b632c6b8c91fc394dd0d715a3247285b8bf34c679221ae2fc344448d716e244d31663749f0e518a12632cd31a2558528ad166394688c90c73144489f0e5192558628c914a2ac7d196428e305c8b734c2a8e50e5166508469263442847f0b32b43d8e30b73246e85c8d30fa23c4f8dd2ac8b0569a638c528b31ca3741ca34cb914a3748b1922dc4d8d125c0951925698e32c4d8e316e3146e9860b313a1dc3d88912e38ce51ae1f46989f0c931431c6b95630c6d8d528c7081ca5b98a2146d8bf0fa30c7089d1a60e5324708d312a508991ae1a62544e8c53543542346788316e728931561f4708c3196458628e11ba4f86a92e38caf))

set_option maxHeartbeats 8000000 in
private theorem closed_88_21 : ClosedState 88 238 (0x100000010000000000000000000000, 0x20000000601001440000000000000000000000) :=
(br 115
(k 5 20 0x469162042f8cf12e1c4328ab0fe32c4a8751522745085796e1f44f8e1)
closed_88_20)

set_option maxHeartbeats 8000000 in
private theorem closed_88_22 : ClosedState 88 238 (0x100000010000000000000000000000, 0x20000000601001400000000000000000000000) :=
(br 90
(k 7 23 0x192638e3095234358d115238438c458911861d47091e11e4d8718fa0e11925788f1fc6b8384c71ca3d8728d71a24b82645798e38c7293a15e24c548e51a26a83546b98e30c3189b1c238c729421ca528dd1461aa35c5283f94225c4d8d11ba4f8db)
closed_88_21)

set_option maxHeartbeats 8000000 in
private theorem closed_88_23 : ClosedState 88 238 (0x100000010000000000000000000000, 0x20000000601001000000000000000000000000) :=
(br 94
(k 0 0 0x0)
closed_88_22)

set_option maxHeartbeats 8000000 in
private theorem closed_88_24 : ClosedState 88 238 (0x100000010000000000000000000000, 0x20000000601000000000000000000000000000) :=
(br 96
(k 7 25 0x2b41d8831122047286b9522343687d0cf22c3d8dd1b6314708a30c724c38c648dd1b633c39c5a92a3146b95e15e0dc4e8a315a394498db2f4384374a9126244698871ca314ab0528ab24c428af0da2a4178c713a33c4389711235c7297e08d33c4e88315634c498b51c2374628e50c52fc6493612e30c718bf11226c4e8e51b635c519660c52fc7089d15a24c578d716a26c35cbd16636c9f)
closed_88_23)

set_option maxHeartbeats 8000000 in
private theorem closed_88_25 : ClosedState 88 238 (0x100000010000000000000000000000, 0x20000000600000000000000000000000000000) :=
(br 108
(k 6 22 0x5b897126244518b318e3946a8498e51aa528850dd196458d30639862d44e8d31ca468b90d72f431cab0c73042d43588518e3545986a9362ac608bd27c354638d30b52943a8c311a2e4458e51ba5085e8e51ba568e7)
closed_88_24)

set_option maxHeartbeats 8000000 in
private theorem closed_88_26 : ClosedState 88 238 (0x80000010000000000000000000000, 0x20000000720019000000000000000000000000) :=
(br 90
(k 6 19 0xcb1ba22c2eccd18a0dd32c9b1ae0cb2ac6e89b17a35c7d16e1763448515e27c17c8112e33c3446793a1265286f88b1c2508db)
(k 8 26 0xcb0ab0d21846a8dd11233c61877334708628cb1861e4669160b93349316636c19c72871106334558870ca24c6788b1a24b832cc517a3946a8cd1561ac3e85c8e5254458e119e488728cb1be30cb70b91861ca5987292a1fc2cc810c319a568910cd2dc394db0fa32c850cd1a21be3e8e110e30c394cf0e519a33cbd2746b84e8b711624c3c8e51b619a3f86d92e2ac334a11ba5d836cdf0bb3345389311e2044586d8dd25c6286290a20c2ac628dd13a2f4429a235c9f0e1112214558df18a33c3c88b0fe1aa254830d521c37c6a93e1f46e8688d519e4e88118636c354a72bc2dc6588b1221fc688c50db2bc37c728bb2746b89318652836c6a9562447288d0ee29c2888712a374394b30cd2043446590a196618628b30862546e8fa16630c9d0c329432c6d93e3841ba6f9761ba36c5d97a35ca9))

set_option maxHeartbeats 8000000 in
private theorem closed_88_27 : ClosedState 88 238 (0x80000010000000000000000000000, 0x20000000700019000000000000000000000000) :=
(br 113
(k 0 0 0x0)
closed_88_26)

set_option maxHeartbeats 8000000 in
private theorem closed_88_28 : ClosedState 88 238 (0x80000010000000000000000000000, 0x20000000700018000000000000000000000000) :=
(br 96
(k 8 25 0xdd0cb156448990c6384628e30e51c230c5e8e323c358851221c2314728fe35c38c628ab1aa2ec6e8d7132578668e3106244398d51c21ac4987f17637429cbd1f4334578531862144b86f0fe3745e8e50d63546b90211e32c188551121ac6e8d71aa244728bd1c24a84c8bd0fe2ec708950e225c6a8d727c38c6a8cd1ae29c6e96e0e5384628d71965a830c951ae2dc498810fe1063e8910d221c6586596a3749d0bb0e1254478a716e30c4e8b50fe35c7294a0ab196628950fe374728e11ae30c5e89713a568df)
closed_88_27)

set_option maxHeartbeats 8000000 in
private theorem closed_88_29 : ClosedState 88 238 (0x80000010000000000000000000000, 0x20000000700010000000000000000000000000) :=
(br 99
(k 6 21 0x658ad10215a558618731f46f8cd11a0c32ec6688f2844e8c508f11a2845d8cd1ca418cf08d25c3045087327c32cd105588732c468bb1b63946188124c2345a8bd2a430c4695e1ca598e1)
closed_88_28)

set_option maxHeartbeats 8000000 in
private theorem closed_88_30 : ClosedState 88 238 (0x80000010000000000000000000000, 0x20000000700000000000000000000000000000) :=
(br 100
(k 6 15 0x8d126458af19e334628e50398b72547298219a31c688851664f8608d519a2346e9521825a8569c6152658db)
closed_88_29)

set_option maxHeartbeats 8000000 in
private theorem closed_88_31 : ClosedState 88 238 (0x40000010000000000000000000000, 0x200000007801dc000000000000000000000000) :=
(br 86
(k 6 19 0xdf1320e45287b10e23c6a8a70df28c238830fe1be36ce10db1764b88b1b21ba5b85b8ab14a1fc1d88b10e364a1)
(k 8 25 0x1aa35c5f86b8dd1b64a82fc951b25986e9761ae38c6d8dd15e448498af1b6364718608e12ecab0d511e26c8b0931b21b2488951322346f8db15e1ba5d96e0d72f4708bf1562bc6c8b71fc3546f8bd1b64082dc9315e38c5f8d9116374830bf0952ac468df1b62bc4188b17615e5b8b321435c6086d1c637c35cbd15e3743f87096620c870ab1661cc4c8db1521ae4388317a3749d0d71762746f8bd1021b2578ab116354a30bf1ba1be3c8850ca164418b31b626c488530d51b6408d90d92dc37c5b8530aa1944789b1b63f826c5b9aa38c6c8db25438c9710e1aa6b86b8bd16638c6d8831ba2dc990df1ba20c6d93a5c86b8db156204438df0df3544585d8db2d4448a70374db28c6a8e11be5e86a88511611c3f8a715e17c3d88912e1dc5e8bb1c65f9421ba0bf1ae428d92e42ec5f8d7284a5))

set_option maxHeartbeats 8000000 in
private theorem closed_88_32 : ClosedState 88 238 (0x40000010000000000000000000000, 0x2000000078019c000000000000000000000000) :=
(br 102
(k 4 12 0x598dd12e104408992dc6b85c9362ac508e3)
closed_88_31)

set_option maxHeartbeats 8000000 in
private theorem closed_88_33 : ClosedState 88 238 (0x40000010000000000000000000000, 0x2000000078011c000000000000000000000000) :=
(br 103
(k 4 9 0x3046d88b1b237435ca31321b2598ad)
closed_88_32)

set_option maxHeartbeats 8000000 in
private theorem closed_88_34 : ClosedState 88 238 (0x40000010000000000000000000000, 0x2000000078001c000000000000000000000000) :=
(br 104
(k 7 23 0x17caf19e22c2a87316e234384a10821c2418d91ba1c24d86f88710626c5b83b0ea3643c8dd2e419e4d8d504e21c3083f11218c1987b12a35c8113a15e2e4708bb28c2e46e8d719e568a506e89b2dc6b94e1b235c468a710a598cd)
closed_88_33)

set_option maxHeartbeats 8000000 in
private theorem closed_88_35 : ClosedState 88 238 (0x40000010000000000000000000000, 0x20000000780018000000000000000000000000) :=
(br 98
(k 5 14 0x548991ba304438df1a2224518af1c222c7183685112223c4b8df19a194448dd1c62acb9)
closed_88_34)

set_option maxHeartbeats 8000000 in
private theorem closed_88_36 : ClosedState 88 238 (0x40000010000000000000000000000, 0x20000000780010000000000000000000000000) :=
(br 99
(k 5 17 0xcd2645d8a512a21c6b8c514e2445e8b311a30436c629561aa5f8e1)
closed_88_35)

set_option maxHeartbeats 8000000 in
private theorem closed_88_37 : ClosedState 88 238 (0x40000010000000000000000000000, 0x20000000780000000000000000000000000000) :=
(br 100
(k 6 25 0x6e86e8b90c621c2089d0e26f8951aa23c5f86a92633c488d916638c6086f8e31a25487195633417e5088d19a2943a8871c63046c88f156244598a929c37c6796a1be38cc5)
closed_88_36)

set_option maxHeartbeats 8000000 in
private theorem closed_88_38 : ClosedState 88 238 (0x20000010000000000000000000000, 0x200000007c2005000000000000000000000000) :=
(br 90
(k 7 24 0x2446885b90617a3e85b91a1d430c810f62ec448ab0da324678d30cf0f22ec648d921437c6e87b19e4c88b0e11ba33c698bb132324a30d31b2384a912e0d92dc3a83d05237c5588b12e5386e8cf1a63445387d0e120c498bf284344648bf0f637ca5)
(k 8 24 0x1be364bb10a1be5b8dd037c871e42dc6712a1dc649221ba3442dc559b23845d93a0b7364830d90dd2dc328d110a35c418c927c196364688771566f89f1ba0851963746889f37c8722c1ae5b88b11a344558e11ba4983744a83f1021644788d16e3444f9be364af19e0d91925b82dcb937c678cb106698698bf0b22845587d1c22e43b8831ba1b23248b11e224678af1865386b8bd0c217c408871c234c2b46f942122558b91a21a64288b14e30c498cf1ba598364b71722ac598a710a12a698cf1ae344970d719229c5987d12e34c428d10dd2dc678708d92bc344bd28c32c6c8dd1922fc364df1ae19620c688d71b22fcaf0d919234c8b0f61a23246c92e1c23746b87b0ee24c6489728c2fc6493a30ca50cf1a620c324a50d31764e8c30831963846e97a35ca9))

set_option maxHeartbeats 8000000 in
private theorem closed_88_39 : ClosedState 88 238 (0x20000010000000000000000000000, 0x200000007c0005000000000000000000000000) :=
(br 109
(k 0 0 0x0)
closed_88_38)

set_option maxHeartbeats 8000000 in
private theorem closed_88_40 : ClosedState 88 238 (0x20000010000000000000000000000, 0x200000007c0004000000000000000000000000) :=
(br 96
(k 7 22 0x14a5f87519e10c2dc8f18622c3c8cb0db14a13c6c8cb06e33caf0db28c33ca905a96e33c5193215220c2184b0ea23c2c865146264498c321c0db2d45f96e17e4886519e264548d314621c970a50a52fc5788310a1d4618971462645494e2ec16a618cf2f459829cbf1c2568df)
closed_88_39)

set_option maxHeartbeats 8000000 in
private theorem closed_88_41 : ClosedState 88 238 (0x20000010000000000000000000000, 0x200000007c0000000000000000000000000000) :=
(br 98
(k 5 15 0x11e2d4518ad19e1ae1e4428b311a3045f8a91a22d4679a63745e8c3)
closed_88_40)

set_option maxHeartbeats 8000000 in
private theorem closed_88_42 : ClosedState 88 238 (0x10000010000000000000000000000, 0x200000007e0004000000000000000000000000) :=
(br 92
(k 5 12 0x571aa6f86b9b210a2746b8fe1ae33ca50df29c35ca30d11b233c6b95e2dc6e8db)
(k 8 24 0x6a82742e8713046a99e17e35cab0c130c3545e8a91223349308704e15c3a8c311a2645d8771ae33c8904997e2f4488c118633c950c111e418db06092a1bc388bd1a237c5d86b9261a62a45d97e36c9f0679822fc5e86b9761746a8cd1b618234c830bd17e4f95a19a6e830cad0df2f4698930fe3745f86f95e17e4f85f8c31b65a8d71a25083687b1b61d44d8c1116364548dd1ae1ba35c9f1a6354a30d30f219a458830932443783d8cf3644f87f0df284548dd15e11e374b51ae1aa5194e0d91c42a85f1b617e33c950270fe36c6f93e24c1fc830cf2a4488bb1a221c518678c329c6e9660d719a374930ad19a21c3c87b1b62a46190a1aa374a30d716a57833cd32846f96e15e23c3987b1b616e4488310a34c688df06d90a568b30ad36433c5b92a0cf34c6687b16a24c6b8d12842dc668cf10a23c3d8dd08235c578931b65386c8df354a5))

set_option maxHeartbeats 8000000 in
private theorem closed_88_43 : ClosedState 88 238 (0x10000010000000000000000000000, 0x200000007e0000000000000000000000000000) :=
(br 98
(k 5 16 0x5f8ad14a35c578531462546a8dd093146668831862cc5e8b9)
closed_88_42)

set_option maxHeartbeats 8000000 in
private theorem closed_88_44 : ClosedState 88 238 (0x8000010000000000000000000000, 0x200000007f0000649000000000000000000000) :=
(br 85
(k 6 18 0x12a6885c94e31c618b304a8c732c9d0ae1444c8850d31a26a8659b604132c618b31b63549b0b309a1142a88712e2146c8c323c354a30b91664483645c9a2354bf)
(k 8 24 0x528db0d61d4628d50688c5324338cd1aa458648648dd0d63443a8cd22c6a8db27c2e42885f1ba1ba598db2b4284658b91a6354314b32241b6648d51723643146a96618e3586a8c71b22e4a7196428314c91aa36c318590c52dc3146e9661b63546e94e1b6668d125c36c288c71661b66591a18a164668cb15a17c468649122cc6d8d52443246e8c50dd15a688528c918a4f8a71aa32c9b0c913e25c668324a11964d85111a31c6a90e12e2843586d94e234438d11b24785c8c716e26c6c8dd1964a83249f1461c44388f1b63441a22e4c91665686898e16e36ca51aa34c9d0d31a232c2b45b8db274528c511e1b24d86c9665f825c3b8b31021ec1d8550ce11c3586311e334d90d916615ca108d17e1fc6990a142658228dd1b24a84b90e166639861a636c4286e9661724e86c97e2342e4668dd30c99))

set_option maxHeartbeats 8000000 in
private theorem closed_88_45 : ClosedState 88 238 (0x8000010000000000000000000000, 0x200000007f0000641000000000000000000000) :=
(br 87
(k 6 20 0x1a6224649a215c3a87718a30c2ac8b0db26436c6a9461562646a9363741d46a89b1b61aa518628d22649f04e99236cb709d12e204458b71a6354a50db0ae1f46e94e13a468d9)
closed_88_44)

set_option maxHeartbeats 8000000 in
private theorem closed_88_46 : ClosedState 88 238 (0x8000010000000000000000000000, 0x200000007f0000441000000000000000000000) :=
(br 93
(k 5 20 0x2987f18e2ac6d8438db2644682ac649161e864942204488a516e26c618b314632c568dd)
closed_88_45)

set_option maxHeartbeats 8000000 in
private theorem closed_88_47 : ClosedState 88 238 (0x8000010000000000000000000000, 0x200000007f0000440000000000000000000000) :=
(br 84
(k 6 17 0x923d8990d125c5285f1aa2242545d88712e2146d8d52ac36c6a9663741e4a30c51aa3746c93e1ba344b706a992374598bf29c488cd)
closed_88_46)

set_option maxHeartbeats 8000000 in
private theorem closed_88_48 : ClosedState 88 238 (0x8000010000000000000000000000, 0x200000007f0000400000000000000000000000) :=
(br 90
(k 5 11 0x18617c528c713a27c6a82bcd1152354ab1321ba5d8db)
closed_88_47)

set_option maxHeartbeats 8000000 in
private theorem closed_88_49 : ClosedState 88 238 (0x8000010000000000000000000000, 0x200000007f0000000000000000000000000000) :=
(br 94
(k 7 22 0xcd3446185717e35434c6a91231c1965f8470e21a25585718e3546993a1dc32c6a9663142fc4886f10e17c398c719a3546c8d12643342586b1a219a2e4ab0663545994218634430c6598a354a30698c32fc628530be3442e4a3142568344bf19628c4c8b31aa19c1f85715a2046c89529c30c638a30a22646a96a11617c6a8d30ce1d4618d92bc16a688a11862b46a8b32ec32c6287711e2245d8d91aa29ca9)
closed_88_48)

set_option maxHeartbeats 8000000 in
private theorem closed_88_50 : ClosedState 88 238 (0x10000000000000000000000, 0x200000007f0000000000000000000000000000) :=
(br 111
closed_88_49
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed_88_51 : ClosedState 88 238 (0x10000000000000000000000, 0x200000007e0000000000000000000000000000) :=
(br 112
closed_88_43
closed_88_50)

set_option maxHeartbeats 8000000 in
private theorem closed_88 : ClosedState 88 238 (0x10000000000000000000000, 0x20000000000000000000000000000000000000) :=
(br 118
closed_88_8
(br 117
closed_88_19
(br 116
closed_88_25
(br 115
closed_88_30
(br 114
closed_88_37
(br 113
closed_88_41
closed_88_51))))))
end Case88
namespace Case89
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 89 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 89 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 89 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 89 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 89 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_89_0 : ClosedState 89 238 (0x400000020000000000000000000000, 0x10000000050822502400000000000000000000) :=
(br 80
(k 7 19 0x6a8d90bb3a4568d30cd1a44b8db0e90ae234810bf1aa26c930d538c33449891192364698810e62b4870e31b634c5d94e0453346c8d31c64a8698ad0c61bc6d8c11be4c86c8d333c7383043d8911063a4739b236c6f96e19e2dcdd)
(k 8 23 0xc517e18a408e31d215a39cd505f8c52bc6c8e70c1244568c721c39c629760e734c608cd0ad10238c7398a354388df026caf334e923418a6986c8e72fc6087395e3a4990c104d8951a6668df2bc388e71c635434cbf0fa2b4304d91b64f84a89911a244608e31ce5b85b8c10d32b45d8c50c11d233435885092244238bb18a4b8748951763148f1120e717c228ad1aa4f9920e72ec458630d638c628711aa2dc17e6c8d321c3e89b0e72044485f93e36c7499e1b217e458b706d21c478cf0d915a5d8691ce31c39c638d511226c6788d2a42bc338b710e3647199a498314d31c63046f8e90e73246c8c709918a334930bb27c364518e91c636c3788d1ce5b86999e53825cd318e192578cf1ce24c749ba15a3a42dc498a9334488cf0ca29c6e8c11a63649d))

set_option maxHeartbeats 8000000 in
private theorem closed_89_1 : ClosedState 89 238 (0x400000020000000000000000000000, 0x10000000050822402400000000000000000000) :=
(br 92
(k 5 18 0x2bc498e91b614e2444e87112a19c458991ba37c74893284678d90a31b2274458e925c648e7)
closed_89_0)

set_option maxHeartbeats 8000000 in
private theorem closed_89_2 : ClosedState 89 238 (0x400000020000000000000000000000, 0x10000000050022402400000000000000000000) :=
(br 107
(k 4 11 0x19234c438e716e374638b90b927c748cf)
closed_89_1)

set_option maxHeartbeats 8000000 in
private theorem closed_89_3 : ClosedState 89 238 (0x400000020000000000000000000000, 0x10000000050022402000000000000000000000) :=
(br 82
(k 6 15 0x1523546385f926254354af1ba2dc35c5f8cd1aa36c578750da38c6e8b728424c678b71ae3746993a05d94220c310e62b4638d313e274549b21be364b9)
closed_89_2)

set_option maxHeartbeats 8000000 in
private theorem closed_89_4 : ClosedState 89 238 (0x400000020000000000000000000000, 0x10000000050022400000000000000000000000) :=
(br 85
(k 6 15 0xc71ce38c748d712637c5c85b8cf12a2e46f8c71ce6c837c418c9304458cf1a6204738d71c65083648b1a652837c8b2fc364678dd1ae34c9d)
closed_89_3)

set_option maxHeartbeats 8000000 in
private theorem closed_89_5 : ClosedState 89 238 (0x400000020000000000000000000000, 0x10000000050022000000000000000000000000) :=
(br 94
(k 7 18 0x1223d9a6568df126374718ab16e0112dc578dd1a638c568853043046f8d71c633c6689328415636c2b126538648b71ba156608c511e204508a719a24c5c92e17225c5b8490e237c6e8ad10a12e4086e93233c718d914e518668df1b229c678d3274244558cf0da1cce7)
closed_89_4)

set_option maxHeartbeats 8000000 in
private theorem closed_89_6 : ClosedState 89 238 (0x400000020000000000000000000000, 0x10000000050020000000000000000000000000) :=
(br 97
(k 6 23 0x2dc6f8af12226c2b86f8af1946b8c910e20435cc71c61be5c84191e0913346f8b927c2745797a0cd3545b94e0b937cab19e3a4738dd)
closed_89_5)

set_option maxHeartbeats 8000000 in
private theorem closed_89_7 : ClosedState 89 238 (0x400000020000000000000000000000, 0x10000000050000000000000000000000000000) :=
(br 101
(k 7 19 0xc70ad1ae23c739a636c2e4738d32746184e8d315a30c6b8d51fc3a4618d51ae2e48b12a15a2e46b8e726437c5694233c39c6b8c52ec4686d8e91aa364af06f9722b4638bb1ae1245e89519e3546c9461a62ac3149f1422b44688b17637cc1)
closed_89_6)

set_option maxHeartbeats 8000000 in
private theorem closed_89_8 : ClosedState 89 238 (0x400000020000000000000000000000, 0x10000000040000000000000000000000000000) :=
(br 112
(k 6 18 0xcf1726c85d9821823645c92e2ac2b49d14229c2b4950871021b23d89d12a29ca30c12a4448dd16e36c5f8c3)
closed_89_7)

set_option maxHeartbeats 8000000 in
private theorem closed_89_9 : ClosedState 89 238 (0x400000020000000000000000000000, 0x10000000000000000000000000000000000000) :=
(br 114
(k 7 25 0x156234578890a51524186d0b6194638d70df2e432c871c21c24785c8e127c5e8cd19218e32c549821962dc708af10618c2e49d11a1b45f8cd19223c4592e1b232c678af1ae2f4a306598625c6b95a1923649907b19e2fc6f8d72ec324608a3176364a7)
closed_89_8)

set_option maxHeartbeats 8000000 in
private theorem closed_89_10 : ClosedState 89 238 (0x200000020000000000000000000000, 0x1000000042020c083000000000000000000000) :=
(br 97
(k 6 11 0xb512e1b6508df0e11b22d45f93a0cd29c578b5234458668d917e588374d11962d46f8db264374668bf1b6528e7)
(k 8 25 0x204488af1aa20c658791d235c6f84d87f1b6324418bf10a3a4b107d1961c43f8df1aa448748d51b227c6f86f97a17a2c47f1964e8498630e61a4738a31b23445787917e20c749420649ce20c2f8890e2518e91ae37c2ecd513a23c364b11964c8354748cb11e4e8a31123446d96a17a32c6d85f8fa1e42fc6b93219a478df30439c6a8471be24c4e8738da154748b51ae3348b0bd1623344b89b0fa1c45a8c911e2245d8d12343242a8e70f228c4484596215e5d8e91b616a2c45f86b19236c518d52641ce5d8b11163045a8d71d24692a1aa39c39cbd18217a4c89d0e91ce6887388d1a23046f8e916a35c4893e36c234418d51be264518db2c4a709d19a27c498d117e2c41622bccb1b63044f8d119a25c7f0af26c1dc8d1be6e813a5e8d512e658bf16a37c5786a8bf10e4485e8b517e509c211e37c6a88b1a22bc5e83a4cd2fc3a4b11c217a2fc6688d1c24a86f8af1c23645a88b1aa5085f8d1374a5))

set_option maxHeartbeats 8000000 in
private theorem closed_89_11 : ClosedState 89 238 (0x200000020000000000000000000000, 0x10000000420208083000000000000000000000) :=
(br 98
(k 6 22 0xbd14a3846a88b11e1f4648870a714a2bc7092208e4285d0c914a22c298bd1c23744191a33437c970e11763347383526c3a46a9122c45a8364af10a2245a88f19a37c588e91aa518648e11ba4a8c1)
closed_89_10)

set_option maxHeartbeats 8000000 in
private theorem closed_89_12 : ClosedState 89 238 (0x200000020000000000000000000000, 0x10000000420208082000000000000000000000) :=
(br 84
(k 6 20 0xbb1ce3445f0ca21c528b519222c468d918a3542d46d8b11825385f8d11aa29c248db14a618588bb13a3046c8d51c26585d8db284488d7)
closed_89_11)

set_option maxHeartbeats 8000000 in
private theorem closed_89_13 : ClosedState 89 238 (0x200000020000000000000000000000, 0x10000000420208080000000000000000000000) :=
(br 85
(k 7 19 0xfa37c344c91c21d23249f1b21d23749d06698a3846f8f216a37c890dd2a46d8bf0d518a738738bd0f218a3a4cd1524687486c9862246487f15221c910bd19a2446d8631522346c8e716a2fc950bf1be39c6e9321aa37c5f8851323646d8e7284324d7)
closed_89_12)

set_option maxHeartbeats 8000000 in
private theorem closed_89_14 : ClosedState 89 238 (0x200000020000000000000000000000, 0x10000000420208000000000000000000000000) :=
(br 91
(k 7 26 0x6b8bf0961c42e8731563244282f12615c4b8d50d72a4708df1ba0c31aa1943f8933346b8c117e2244286313625c6f8e11924f8e70cd36c2146d8991d237c6e8e11ce234a10d91aa374a30a110a174468cb14625c738531323a4708c92543846488d093254234a318237c6a98a0618ee14c328d71366c8db1523744a8a11c2354a5)
closed_89_13)

set_option maxHeartbeats 8000000 in
private theorem closed_89_15 : ClosedState 89 238 (0x200000020000000000000000000000, 0x10000000420200000000000000000000000000) :=
(br 99
(k 7 23 0xd711a1fc6286b8cb1aa324b107f21c35c7d09e23c688910c318a344a70cb1a24c86b8a113230c7395e3743745a97e11619c3e8af17e3746292a1ae314688bf10e528628d52dc3546e8d11ae4d8648d51a229c748d72ec548e1)
closed_89_14)

set_option maxHeartbeats 8000000 in
private theorem closed_89_16 : ClosedState 89 238 (0x200000020000000000000000000000, 0x10000000420000000000000000000000000000) :=
(br 105
(k 6 15 0x1a2738cb0739463544c97a192344910d51962f45f90a12a32c6a89914e31c4695e1b631c9b0c117a4f8688d522427c6d96217a39c6e88928429c324d51523746098a0bd3145b8a117e34454881136374a5)
closed_89_15)

set_option maxHeartbeats 8000000 in
private theorem closed_89_17 : ClosedState 89 238 (0x200000020000000000000000000000, 0x10000000400000000000000000000000000000) :=
(br 113
(k 5 17 0xd115e37c6988d1262a42fc8714e3146b8629622ec37cbd0d71b22f45792a1be4f8c1)
closed_89_16)

set_option maxHeartbeats 8000000 in
private theorem closed_89_18 : ClosedState 89 238 (0x100000020000000000000000000000, 0x10000000612001a08200000000000000000000) :=
(br 83
(k 6 17 0x18a364378648fe18e428a11860f23949f1c63446a8528d51c61bc2a89f2d46e823cc71b25c85c8b51aa324618dd25c678e7)
(k 8 27 0x1aa35c6785c8c31ae2acc702ace518e478c31ae33c910d91061946a8e31ae30c950d91e40c3294d918e18a394b112a3247f03d8d132c6481e4b71ca5286d1aa38c6799a0ab1061b43d89310e2e4cd0c231c648e318626467902156334528830fe3246c8d118632c850cd1ca30c5588d0da35c8906690a24c718d71b2568364810ce2c43f85d15a314448d51c63246b9361ca3344d85d1262e4298b718a1bc468d71c62c49f0e51ae2545687f19a1ae4d8c31a24b826cab1ae33c2646b86d1625b88f0d72942344187293e19a4b8d714a5c93a11e33c498811c61bc3689712a18c4e87b39c22c6684f0de1b4568d71aa1846c8550ce394328e31a226c32c569861aa38c6b8c71fc31c568d713230c830639323544d93a11e30ca513e5a85b8cf0b7394568b518635cdd0619b218617cc707e1fc6583f89f2dc2d49d0ad1c63544987f23417c5b89332439c618ad13a1fc718d533c6e8468d1334a1))

set_option maxHeartbeats 8000000 in
private theorem closed_89_19 : ClosedState 89 238 (0x100000020000000000000000000000, 0x10000000612001a08000000000000000000000) :=
(br 81
(k 5 14 0xd910a1b4468cf0c90de3446e8cf19a5086794e1ae4b8e716a0d71625b8cf27c718d5)
closed_89_18)

set_option maxHeartbeats 8000000 in
private theorem closed_89_20 : ClosedState 89 238 (0x100000020000000000000000000000, 0x10000000612001a00000000000000000000000) :=
(br 87
(k 7 27 0xe21924887f0c238c6b86395a1ae354830d518a3b8650b515a324850d718a234890c528c678dd12a33433ccb05b0ce1dc5182f0e217c2b88711232c7189519a2d4328dd1ae1eca10cd1ce24c1b87114e38c810e516a24c4a88915a204738d72641ba678d51923149b0e51ba32c628a31222d4738d727c3344d8931ce35c648dd15a4b84f8cb1ae3744c89711e4e8d9)
closed_89_19)

set_option maxHeartbeats 8000000 in
private theorem closed_89_21 : ClosedState 89 238 (0x100000020000000000000000000000, 0x10000000612001800000000000000000000000) :=
(br 93
(k 6 21 0x19e23c318e30e727c3b87394e32c39c8912a18e4884f8c91fc13e5a895284518cd0d919a324af0c72042bc688cd1362049d0811c62843b83b2b41b25a8c919a528dd)
closed_89_20)

set_option maxHeartbeats 8000000 in
private theorem closed_89_22 : ClosedState 89 238 (0x100000020000000000000000000000, 0x10000000612001000000000000000000000000) :=
(br 95
(k 6 19 0xcd18e1761bc4688f1aa4e8638cd284388668e319e1bc5d8fe0de2eca306899a4d84996e374588e518619a2ec728e32bc30c4c8c71a24b8d7)
closed_89_21)

set_option maxHeartbeats 8000000 in
private theorem closed_89_23 : ClosedState 89 238 (0x100000020000000000000000000000, 0x10000000602001000000000000000000000000) :=
(br 112
(k 0 0 0x0)
closed_89_22)

set_option maxHeartbeats 8000000 in
private theorem closed_89_24 : ClosedState 89 238 (0x100000020000000000000000000000, 0x10000000602000000000000000000000000000) :=
(br 96
(k 7 24 0x26c3786918a384368dd1ae3446c8314af1ba35c810e120c35c89146192538618af1021a43a8a309a3447092e2e4668728dd2ec2bc628e51763349f04d89f1466286f176214418971a235c6e8e52fc3445d8e12741a25f8c9186384ab0dd17e28c6c89f1ca35cb1)
closed_89_23)

set_option maxHeartbeats 8000000 in
private theorem closed_89_25 : ClosedState 89 238 (0x100000020000000000000000000000, 0x10000000600000000000000000000000000000) :=
(br 109
(k 1 1 0xc1)
closed_89_24)

set_option maxHeartbeats 8000000 in
private theorem closed_89_26 : ClosedState 89 238 (0x80000020000000000000000000000, 0x10000000700802092980000000000000000000) :=
(br 74
(k 5 10 0x394719a605e9a66a97631c274678991061bc6e8d5172384cb)
(k 8 24 0xcb1a618a3844895e07e24c578551aa324a90cb1a63248318e172384348b510a31c6892e04b96a36c418b932c6a8df11234c9d0b90fa2bc36cb513a196678d528c33c32c7093a354648d318e126488648cf1b6518698c711e3d86590a1aa33c872b41b628cdf0ad1b6698648b911a3446283a1263a8870d325c4287098e408328730c213c708df15e1443948f19e08d2b4830cf1a64e869952192688579aa458688c711621c3e8cf1ca2747086d8df0d333c4b88b10e274288e12b42bcd526c37c678d31b62bc358299320a932c9118e28c17c5a9360b932c6a8991b64b9761c234451883152324324ad1320c915a639025f8688a912e1ca498659161924d86893a2046f8b91c26e8688b91b62642f82703a9464d87d11214c1a6518df2043c8971aa31436c6993a192568728df22c36c831c22ec6e97a0a30625a87517636c708b917a374e3))

set_option maxHeartbeats 8000000 in
private theorem closed_89_27 : ClosedState 89 238 (0x80000020000000000000000000000, 0x10000000700802092900000000000000000000) :=
(br 79
(k 4 8 0x1be36c688ea17c658658951ca698e3)
closed_89_26)

set_option maxHeartbeats 8000000 in
private theorem closed_89_28 : ClosedState 89 238 (0x80000020000000000000000000000, 0x10000000700802082900000000000000000000) :=
(br 88
(k 5 20 0x4d8cb0e524c4488b11a1ca418e119e3243e8870cb214408d118a2a42b46f8bb1c26381763a9be4f8e3)
closed_89_27)

set_option maxHeartbeats 8000000 in
private theorem closed_89_29 : ClosedState 89 238 (0x80000020000000000000000000000, 0x10000000700802082800000000000000000000) :=
(br 80
(k 6 14 0x37c5d8d312204d98e56899324324688bb2a4274548dd1a2384830bb19e5c86f9b61be31c688c910e588bf12a3543549f)
closed_89_28)

set_option maxHeartbeats 8000000 in
private theorem closed_89_30 : ClosedState 89 238 (0x80000020000000000000000000000, 0x10000000700802082000000000000000000000) :=
(br 83
(k 6 20 0x1a2698df0d31be548689021a637ca106d9724287b0fa274728dd1961aa2e46d9761be2e4679621be33c6897a2542ec6d8cb192214588d327c718c5)
closed_89_29)

set_option maxHeartbeats 8000000 in
private theorem closed_89_31 : ClosedState 89 238 (0x80000020000000000000000000000, 0x10000000700802080000000000000000000000) :=
(br 85
(k 7 27 0x568b11c225c6a8d311638c408a710e0e46d86d0ea3741be448a716238cbd0b517a3547b0d51624f8699a22fc41836cb51623746893212a34c5f8d110e36c6e8d516238ca918a1a233c6e8d313637c5f8e131c3446a8e11522fca1)
closed_89_30)

set_option maxHeartbeats 8000000 in
private theorem closed_89_32 : ClosedState 89 238 (0x80000020000000000000000000000, 0x10000000700802000000000000000000000000) :=
(br 91
(k 7 20 0x1ca37c7086d122234588d111231c648e30ad1ca324689a611e384728bf13a37c699161c2394658db1c6264ab0c918e3444186d12a1ec328dd0d223426cab1322045f8e12841a4448e319232c7294e0dd0ac4d8c717e3242f46892e27c7087094e1f44c8e328c324d5)
closed_89_31)

set_option maxHeartbeats 8000000 in
private theorem closed_89_33 : ClosedState 89 238 (0x80000020000000000000000000000, 0x10000000700800000000000000000000000000) :=
(br 97
(k 6 18 0xb12644785892a1ba264649361ca4484e97221c22cbd0b92847086488506a1243c8e1196314478c710e4b8db09d1122c4648970fa36c438a118e2e4a90bd18a2847095629c37c4c8bf14e578e3)
closed_89_32)

set_option maxHeartbeats 8000000 in
private theorem closed_89_34 : ClosedState 89 238 (0x80000020000000000000000000000, 0x10000000700000000000000000000000000000) :=
(br 107
(k 3 5 0x688a71c62b4d3)
closed_89_33)

set_option maxHeartbeats 8000000 in
private theorem closed_89_35 : ClosedState 89 238 (0x40000020000000000000000000000, 0x10000000780138200a00000000000000000000) :=
(br 87
(k 5 18 0x1c26f8590c221c4286512a23c668cf1b61c64b89b1ba2e44c8d9)
(k 8 27 0x17e3746d8df1ae0bd09a12c358dd2dc2f4b51b64b8608df1222fcab0b916a3844890e17e194318d923c2d48b0c11b235c558dd17e4a8498d72a436c6e8971b22545c8450df2ac37c5c8d90dd2dc7f0bd22c548871ae5885f8d718638ccd05596e38c458d71be3845a8a90e130c8d0619be2dc468cd0df1f43b86f95637430c5f8d72a49d0ab16e3345a8a91861ae4e95a0db1ae2e4709263648307191a37c5c8bd0b9274568b11b64285c8e31be1c6468b111e0b524c6197e0c11be49906334548718db2142f49d2243044e88f1b63746f8b51c21b638c6c95a2ac2e4709060dd2f4850c313a1ac318ab1061746b87b0ca334718dd2fc36c5c87d15637c8927c17a6f8ad19a30ca50db0d92c46b99e0ad24c36cbd11a2c46e86d98223c1865e93e36436cb710a1ae4a8cf0719862142788d11e2c46f8cf22437c6082d0b22dc6e89b12a2c44288313a23c214db2e423c4a8d929499))

set_option maxHeartbeats 8000000 in
private theorem closed_89_36 : ClosedState 89 238 (0x40000020000000000000000000000, 0x10000000780038200a00000000000000000000) :=
(br 104
(k 5 16 0x568c116a27c4988719a23c4d8dd0931b230cb70d716a294478732344e86b8cd2c4448e1)
closed_89_35)

set_option maxHeartbeats 8000000 in
private theorem closed_89_37 : ClosedState 89 238 (0x40000020000000000000000000000, 0x10000000780038200800000000000000000000) :=
(br 81
(k 6 14 0xb7364162304dd17236cbd0bf2146786d8bd11a3849d06b9321fc3e8df1c24f86795a22433c6d8e117e578d1)
closed_89_36)

set_option maxHeartbeats 8000000 in
private theorem closed_89_38 : ClosedState 89 238 (0x40000020000000000000000000000, 0x10000000780038200000000000000000000000) :=
(br 83
(k 5 11 0xe33046f86e8ab19a5b8708a516a37c668dd1b64f85b8dd19a4e8618dd0ee35c579a21c235ca3)
closed_89_37)

set_option maxHeartbeats 8000000 in
private theorem closed_89_39 : ClosedState 89 238 (0x40000020000000000000000000000, 0x10000000780038000000000000000000000000) :=
(br 93
(k 6 17 0x2d43449713238c6d8b90cf1724586d8e11a23e8679362145f8950cf17a36caf0d119e36c9f0af17a2fc7094a1a2538dd)
closed_89_38)

set_option maxHeartbeats 8000000 in
private theorem closed_89_40 : ClosedState 89 238 (0x40000020000000000000000000000, 0x10000000780030000000000000000000000000) :=
(br 99
(k 5 16 0xc319e3745188915e1ac478cd14a38c5f8ab0dd29c688e1)
closed_89_39)

set_option maxHeartbeats 8000000 in
private theorem closed_89_41 : ClosedState 89 238 (0x40000020000000000000000000000, 0x10000000780020000000000000000000000000) :=
(br 100
(k 5 15 0x6e9821762346e88b12a25c5e8c111e2a45f8e11b229ca3)
closed_89_40)

set_option maxHeartbeats 8000000 in
private theorem closed_89_42 : ClosedState 89 238 (0x40000020000000000000000000000, 0x10000000780000000000000000000000000000) :=
(br 101
(k 7 21 0x548a712e10429c9d11e1b633c910db19e578618cf21c16a6188f1762bc8d0578971ae2f95a186274488670fe3246f88f1b65e8398cf1b22a4418bb08e1fc468751be29c4791619233ca305e8af30c568831ae23c678790ea37ca50a71a21dc478ad1ae668438648cf22c608751263345192a15a334254568c130c648cf1ae558c70ab07e1fc4782f0be20c458d918618c438d118e33c6d87517a264b7)
closed_89_41)

set_option maxHeartbeats 8000000 in
private theorem closed_89_43 : ClosedState 89 238 (0x20000020000000000000000000000, 0x100000007c0008000000000000000000000000) :=
(br 93
(k 6 14 0x5f8e115e29c6f87097216a17c538d70de264478bf25c2e4a10bd1aa3145c8691223845f93e1a637c428d92c46d8dd)
(k 8 30 0xd313e1c46a8df1ae1f4308e11363c88f1a26c83c8d318a1443086719e26c468bd11223c1e46997e3f82c4df0c52b46a91617a1445f8671c223c588384d91ae56835cdf2241c26c8fa33c9112a1be3544d8cf2841aa294d309e24c6f87d116174568569122545090a17a1bc3f87d1022dc6e98605f97a6f8d91a6354b50d917a18a37c5687f11e1cc3389519e144408e11ba34cbf1121c2364628d12d4384408871b2344a11ae354a306c89b3146f8dd0c52c43647f12235c508c316a344970d91aa1d43f8dd0dd2b44686a8c32846b9521a61cc6186992a2443e86f90a21c37c8f10210214430875122468698df1aa1fc2c87111a2fc6b94217a4d85a92e1a64f86e952364af0284b137c5e8c51ba1d46a89f1ae1be578931c25c81625f8d3172628bd0b91a22fcaf1362a42bc5895a2846a8df30412a5b8df16a1a2518d513e3646b8c1186538db))

set_option maxHeartbeats 8000000 in
private theorem closed_89_44 : ClosedState 89 238 (0x20000020000000000000000000000, 0x100000007c0000000000000000000000000000) :=
(br 99
(k 5 13 0x2446b8df06b94a2d4468b72b4678a718a1ae34ca309114a5f8458b517e5d8e1)
closed_89_43)

set_option maxHeartbeats 8000000 in
private theorem closed_89_45 : ClosedState 89 238 (0x10000020000000000000000000000, 0x100000007e0002880000000000000000000000) :=
(br 85
(k 5 16 0xdb1962b4df10e162324439522d4608608810da1146d86910e2d42c8c917a4f86d92e2346e8d1)
(k 8 25 0x19e698d91be36c33c328bb1923145e93e0bd32c568c521c1e43a87d18a3646487319e488568d117a1d46e8c523437c9305e9962b46e8d117634c9d0278791b61dc490d11d4498071923148908708a1e4478c91a23745a8d322c2b41487d06a3645e8911a236c629361be3644e89b19236cb90d31b237c6d86c98a374364b51723449704f97a3446786994a2e4648d90df2d4a10d31b63144d8bb192374374b90c525c25c6e942518628b51b61fc37ca113a2444485a9a62ec37c2788f19234c448db19e4f8628db25c314658bb192518dd29c32c698d117233c2e46794a1966485510e374518678dd29c37cb52a4152658b51a633c5c8d118a6a8314d91a636c324448871b633cad16a4a86f86a95a22c3f8590f636c3a8a10aa1aa37c9f126244354a312a21c5486d8cf15234ca71ba314b10af06f17211c1a8a91461f44e88f1ba5d87b16234c1e45889515a34c4793e3246c8b51aa37cc1))

set_option maxHeartbeats 8000000 in
private theorem closed_89_46 : ClosedState 89 238 (0x10000020000000000000000000000, 0x100000007e0002800000000000000000000000) :=
(br 91
(k 6 20 0x1961b6508810b61b44989515a2f437c5691632433c910df2c41ba6993e17a4789b1821a623c388c11363749706f942518c5)
closed_89_45)

set_option maxHeartbeats 8000000 in
private theorem closed_89_47 : ClosedState 89 238 (0x10000020000000000000000000000, 0x100000007e0002000000000000000000000000) :=
(br 95
(k 6 16 0x1a65e893182314688cf1920c524cbb0bd20424c6892e16e5085095218234cb51460db2b46286d92621c548a3142344af)
closed_89_46)

set_option maxHeartbeats 8000000 in
private theorem closed_89_48 : ClosedState 89 238 (0x10000020000000000000000000000, 0x100000007e0000000000000000000000000000) :=
(br 97
(k 5 13 0xd527c578338750f626c488b1142324d91a22dc5f8db)
closed_89_47)

set_option maxHeartbeats 8000000 in
private theorem closed_89_49 : ClosedState 89 238 (0x8000020000000000000000000000, 0x100000007f0000a00000000000000000000000) :=
(br 87
(k 4 14 0x2e4a313e144568d71aa30c508a913624c6d8d9)
(k 8 23 0x314618ab0c3156354668530ca5c8d30cd16e294698d714e174679220cd2e46b91a19a3145b92e374294468cd0a51b2478d514e18a5b8dd0a71ba4b8658cd0fa1544e8dd2acb10d50c52c41b86511a35c498b719e3348905c98629c6c8ab0a718a374b118e33c9906294a19e354b914e3742e49916219620c2b8651ae354ab27c1ba5886199a1944686b8fe196374a516e19635c6189916e1d4bd0ee2241865e8651121dc5392234c1563647912630c4493e5085b8b111a34c668bd19e22433c5898a1a64b85c8dd26433c6b8c527c2f4a11aa518508d718e24c6c93618a36451849126194468a114e2dc4d8dd19e156668911ae548638891323346b87712616c6c8cf1062342ac508b12f435c6e9462a4ad0c30ba234448d517a31c6b89f0aa26430c4f942196428ad0dd26cb50658f228c1885506192e1ec4189919e294c513a3546981aa3c8d312e6694229cdb))

set_option maxHeartbeats 8000000 in
private theorem closed_89_50 : ClosedState 89 238 (0x8000020000000000000000000000, 0x100000007f0000800000000000000000000000) :=
(br 93
(k 5 18 0xaf0ac6385f1221f4498d70c52b44d8b114e27c2e4b51b6284518dd)
closed_89_49)

set_option maxHeartbeats 8000000 in
private theorem closed_89_51 : ClosedState 89 238 (0x8000020000000000000000000000, 0x100000007f0000000000000000000000000000) :=
(br 95
(k 6 18 0x3643649b1260cc668911462dc314668d525c3548b1ae2f4468d30af1362a4698a51762d42e88d1462249918e1b63143e8c30f623c2f8a5152234448c71765885688514a35c5b8c719a1943e88915236cab)
closed_89_50)

set_option maxHeartbeats 8000000 in
private theorem closed_89_52 : ClosedState 89 238 (0x20000000000000000000000, 0x100000007f0000000000000000000000000000) :=
(br 111
closed_89_51
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed_89_53 : ClosedState 89 238 (0x20000000000000000000000, 0x100000007e0000000000000000000000000000) :=
(br 112
closed_89_48
closed_89_52)

set_option maxHeartbeats 8000000 in
private theorem closed_89_54 : ClosedState 89 238 (0x20000000000000000000000, 0x100000007c0000000000000000000000000000) :=
(br 113
closed_89_44
closed_89_53)

set_option maxHeartbeats 8000000 in
private theorem closed_89 : ClosedState 89 238 (0x20000000000000000000000, 0x10000000000000000000000000000000000000) :=
(br 118
closed_89_9
(br 117
closed_89_17
(br 116
closed_89_25
(br 115
closed_89_34
(br 114
closed_89_42
closed_89_54)))))
end Case89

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro p hlo hhi r hrp h3 h16 hx
  have hp : p = 85 ∨ p = 86 ∨ p = 87 ∨ p = 88 ∨ p = 89 ∨ p = 90 := by omega
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact solve_one 84 (by decide) (by simpa [Nat.shiftLeft_eq] using Case84.closed_84) r hrp h3 h16 hx
  · exact solve_one 85 (by decide) (by simpa [Nat.shiftLeft_eq] using Case85.closed_85) r hrp h3 h16 hx
  · exact solve_one 86 (by decide) (by simpa [Nat.shiftLeft_eq] using Case86.closed_86) r hrp h3 h16 hx
  · exact solve_one 87 (by decide) (by simpa [Nat.shiftLeft_eq] using Case87.closed_87) r hrp h3 h16 hx
  · exact solve_one 88 (by decide) (by simpa [Nat.shiftLeft_eq] using Case88.closed_88) r hrp h3 h16 hx
  · exact solve_one 89 (by decide) (by simpa [Nat.shiftLeft_eq] using Case89.closed_89) r hrp h3 h16 hx

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3.result
