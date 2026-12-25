import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
import Mathlib

-- Proof of Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1
-- Credit: @GusEllerm

/-
Branching certificates for `Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1` (single unequal reflection pair at `p ∈ [73, 78]`).
Lane-parallel bitmask unit-propagation engine with mirror folding adapted from merged
`Green14.W_3_16.R3.H2.R1.H2.R1.H1` by @bigdegenenergy / Michael Siebert.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1

def F0 (P0 : Nat) : Nat :=
  match P0 with
  | 72 => 0x3fffffffffffffffffdffffffffffffffffffffffeffffffffffffffffff
  | 73 => 0x3fffffffffffffffffeffffffffffffffffffffffdffffffffffffffffff
  | 74 => 0x3ffffffffffffffffff7fffffffffffffffffffffbffffffffffffffffff
  | 75 => 0x3ffffffffffffffffffbfffffffffffffffffffff7ffffffffffffffffff
  | 76 => 0x3ffffffffffffffffffdffffffffffffffffffffefffffffffffffffffff
  | 77 => 0x3ffffffffffffffffffeffffffffffffffffffffdfffffffffffffffffff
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





namespace Case72
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 72 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 72 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 72 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 72 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 72 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_72_0 : ClosedState 72 238 (0x400000000001000000000000000000, 0x2000000000000515a8084000000000000000000000) :=
(br 98
(k 6 15 0x850b61be36cc119a39c3046f97637415e698db1763d8304af20c14a254d31ae1e4738c91ba2a45c9420af34c890c915e2ec6d8e72cc1a6428af1ae37ca30b319239c4f8d71ba2bcbd)
(k 8 24 0x739822e46f836c368210de2bc538b90d61e44198237c3045c9d2508608970ea26c5c8df14236cb50468db10e508e71ae37c3c8508bb29c5a89913e38ccd0df16a334738db0e71562643e8af09e36cc10c11b6718a321439c3b89d14220c2cc6b8df1566486995e1be5c8608771722bc698f638c890668c11c64284287f0f6254358e31a61a4238d722434ce910658819a2d4df1d234ca10b114e2cc3e8bb19a428a315e618748570d22344d8619a62c46b9ba038cdb3046f8cd1d21aca113235c4489f10225430469962374618509665282046e9a637c398b31723346b9520c30921125986712e2e466881152324df06999236c578a50f226c718cd1be6089f0c11ce3747193212a2e43c86b1ba1a6578ab1c637c2ac6e986518718870f225c738990df12e5c87b0a32746b8dd2c4bd))

set_option maxHeartbeats 8000000 in
private theorem closed_72_1 : ClosedState 72 238 (0x400000000001000000000000000000, 0x2000000000000514a8084000000000000000000000) :=
(br 104
(k 5 10 0x14e36c738304db1ae30ccd0ab18635cbb1523246e8e3)
closed_72_0)

set_option maxHeartbeats 8000000 in
private theorem closed_72_2 : ClosedState 72 238 (0x400000000001000000000000000000, 0x2000000000000514a8080000000000000000000000) :=
(br 86
(k 7 21 0x850d339c35ca91c61ae374698e712e2d4a106194234c739661be4389906f9b61e42786f16235c2c84110e25c6089513238c6e8e729412a28c3c8dd186294589a636c6f97a0a1162698d71022d44c8871662f4748db1ce628d1)
closed_72_1)

set_option maxHeartbeats 8000000 in
private theorem closed_72_3 : ClosedState 72 238 (0x400000000001000000000000000000, 0x2000000000000514a8000000000000000000000000) :=
(br 91
(k 7 21 0xa114e1b49d06b962344a515a26c37cb31c61c63449710e1be334a913219228c668830f21365884d94e2944e88b0e7264438b313e1dc6f9821be558344c12bc37c6486f8d125c344a30fa0d13349f1322b4548af2f4334c5)
closed_72_2)

set_option maxHeartbeats 8000000 in
private theorem closed_72_4 : ClosedState 72 238 (0x400000000001000000000000000000, 0x2000000000000510a8000000000000000000000000) :=
(br 106
(k 6 27 0x10a39c468990f222c238871422543489d0df16a558558a719a27c349121be334b10a110e2ac738690f24b82e4df1ec418a50e319a5b8a918a3446e8e90e3172314538d113e578ad)
closed_72_3)

set_option maxHeartbeats 8000000 in
private theorem closed_72_5 : ClosedState 72 238 (0x400000000001000000000000000000, 0x2000000000000510a0000000000000000000000000) :=
(br 99
(k 6 18 0x6e9a21a24d8b509b0fa20c4a8cd22c598688d61ce5d8d71d21d25585e97225c3744384395a1645b88310a2cc749821ce2ac4c8c11d25886186b1663a4458b51822ac588cd29c2bcd5)
closed_72_4)

set_option maxHeartbeats 8000000 in
private theorem closed_72_6 : ClosedState 72 238 (0x400000000001000000000000000000, 0x200000000000051080000000000000000000000000) :=
(br 101
(k 7 28 0x37c698c50b21c42e47d09e1844b8730d30e21fc2c8510e62344c89d2ac37c6087f0e6314891d220c34caf02298a224718e70e22aca50d31b637cb50b916a4d82d4df2546a8738b10e62245288312a2ac4b89b1aa63839cc70f620c698a51b625c6295a1a62e4558a50c2234738c712a3a4b305887d39c628df13e25c518af1d25d8698df1d22d45d87b08d1b65686d98a354a10e31462b45889f1362d4638db2f41626396e0b90ce1dc328b537cc3)
closed_72_5)

set_option maxHeartbeats 8000000 in
private theorem closed_72_7 : ClosedState 72 238 (0x400000000001000000000000000000, 0x200000000000050080000000000000000000000000) :=
(br 108
(k 7 21 0x4b8ad09f234428991a231c608a306894a2c45c8970e22544e89f13228cab0791822e46689f0fa25c3444313a2a4569120608bd1562cc9b2dc4a99237417a2f88b0ea2cc4a88d192156438890ee698698590da1fc388951d237c568b911a2946a8d119a374a10cd13a1443786b08e174468d314220419a5b9123a42ccb915a25c638a31ba538e7)
closed_72_6)

set_option maxHeartbeats 8000000 in
private theorem closed_72_8 : ClosedState 72 238 (0x400000000001000000000000000000, 0x200000000000040080000000000000000000000000) :=
(br 112
(k 7 26 0x2cc278bd1362dc648850ba0bd2dc6199a0b73046689b186344bb06f13e3e88b0459825685793a19a5185b92a36436c668a313a2143e89517a3445688b1864086c9521b23345b90e09f32c568d10f636c579321b225ca70c12c43345d8a52d46e8d7)
closed_72_7)

set_option maxHeartbeats 8000000 in
private theorem closed_72_9 : ClosedState 72 238 (0x400000000001000000000000000000, 0x200000000000000080000000000000000000000000) :=
(br 114
(k 8 29 0x19221c4c8a91aa2e46f88d15a17227c9718a3445086f8f21dc408599ae1665285c8c91b22ccaf0649be384688b714a6183846c96e2cc328ad18a264378790ee30c6b8df20c182598df15e30c890d71a23246187718a22c6a8af1be5384d8c12d42846c8b714a3546893a1ae5884188d1623047098e1061cc3c87113a2245e8530fa2cc5b89b0b73544a8df18e3646199619230c5c86190e0ea4b8608d52dc578d70c329432cb518e2c41be3544518e458608d927cab)
closed_72_8)

set_option maxHeartbeats 8000000 in
private theorem closed_72_10 : ClosedState 72 238 (0x200000000001000000000000000000, 0x2000000000004342aac41000000000000000000000) :=
(br 86
(k 6 12 0x99334578871ce35c4a85d9be1aa35c6c91a1aa364a10810fa1c4418d11d23645898a1aa2046b8791be2544689917239cb7)
(k 8 20 0x36c6899a37c344588d932439c6b8d50c624c4d8d119237cbb0d11623647b0df1d2354538850ae364334649663e8344df14e3a46a8d92241aa21c418810c65d8b31b235c6f8b11924a86889b11a1aa518c91b22bc6b93e0e71ae5d89f15e36c6c8850d7324479560bb35c538a309a24c4486c8d5294438631ce1ae22430899192234739661b24287b0649ce214518791d22bc951be5b83a4518631362c4669b624c6489f0e936426c689561ae448950fe19a2344d8990c61b4428e712a5b8df2e42c46a8cd0d53a46f8738c90c928c439661aa2c46f8b319a4d851893112164318c911e2046a89b06914a324b30df1924296e15e24c3f84d1ce1c4478a710220c598df2ec2dc738d50c61340b8739921c46c8d716220c8d04696e39c588c92e4c50bb19a1be2dcb311e1762dca51aa1b228c6a86b1a239c66883314a1))

set_option maxHeartbeats 8000000 in
private theorem closed_72_11 : ClosedState 72 238 (0x200000000001000000000000000000, 0x2000000000004342aac01000000000000000000000) :=
(br 90
(k 7 18 0xdf2cc538631aa2dc3246b8551aa1c45093e16624c4f86b1422243e86313c588598a51ce2dc3244f2042c4738b71064a8498e716e27cab0ab12639c629722b42dc538751562e42e8710fa1ec478ad1aa254648b13344c8db)
closed_72_10)

set_option maxHeartbeats 8000000 in
private theorem closed_72_12 : ClosedState 72 238 (0x200000000001000000000000000000, 0x2000000000004342a2c01000000000000000000000) :=
(br 99
(k 6 24 0x628891ce36c688871062cc558c90d12b4398568ee15a4d86d0c218a3a4b70b115a3243589b0da1848d0c91a24f8748b718a344b90e91722cc368612642944489912a1cc3684d1362cc688ab29c5a8bb)
closed_72_11)

set_option maxHeartbeats 8000000 in
private theorem closed_72_13 : ClosedState 72 238 (0x200000000001000000000000000000, 0x2000000000004302a2c01000000000000000000000) :=
(br 110
(k 5 16 0xb116a1dc508b91d2294354748b529c6f85893e0ea1f44c8e90b6294810a72342d45c95628c668d9)
closed_72_12)

set_option maxHeartbeats 8000000 in
private theorem closed_72_14 : ClosedState 72 238 (0x200000000001000000000000000000, 0x2000000000004302a2801000000000000000000000) :=
(br 94
(k 7 19 0xa308719239c668db3446386f8ab08e1d4498cd18e5c85c87d0e70e44c887162334638f220c1b63544989217c6888712a0ab18cdf2b439c638d531428c6f89519a5986f8af18e36c418cd2946c8518631722b46c86b14a1dc468ab1a26e86f87319a354418dd0d531ca10d527c354b5)
closed_72_13)

set_option maxHeartbeats 8000000 in
private theorem closed_72_15 : ClosedState 72 238 (0x200000000001000000000000000000, 0x2000000000004302a2001000000000000000000000) :=
(br 95
(k 6 14 0x2c4851ce3243a46e9461465e84289b0ae1ec438bb192668d909b27c36c748c71ba334ad0748bd3444a8db0e250839cdf15a36cb504a9923a4b7)
closed_72_14)

set_option maxHeartbeats 8000000 in
private theorem closed_72_16 : ClosedState 72 238 (0x200000000001000000000000000000, 0x200000000000430282001000000000000000000000) :=
(br 101
(k 7 22 0xe90dd0de37c518af27c2246c9aa32439c7b09f1b24689906f96227c518e71923644c90e1aa39c6486692a13a29c648f22345788f1325b84f8b71ce23c4c8af2e41aa6c89520c27c6e8df14e2e49309f2845a839cb116a224388870e7254648a105399a5b8991b22bcb30a116e2645c8b531c2e43d8930fa3744a8b51ce31cad05c9be2d44c8ad0fa26c264bf19a0fe26c9f1922ccbd)
closed_72_15)

set_option maxHeartbeats 8000000 in
private theorem closed_72_17 : ClosedState 72 238 (0x200000000001000000000000000000, 0x200000000000430282000000000000000000000000) :=
(br 84
(k 0 0 0x0)
closed_72_16)

set_option maxHeartbeats 8000000 in
private theorem closed_72_18 : ClosedState 72 238 (0x200000000001000000000000000000, 0x200000000000430082000000000000000000000000) :=
(br 105
(k 7 27 0x1b6314748d51ba1c46b82f4af2544186d0e717a3c88107f1ce688688e729c07f39cbd26435ca90d71a229c449561aa39cc91961a2478354c51a232c870344af10e374490ea264748e711e2a4a5039caf0ae19c2286514a2544487904a2c46b88711e518cb2cc2f45288f1963a4a106597a35c7493e13e2ccb70ad1ba29cbf)
closed_72_17)

set_option maxHeartbeats 8000000 in
private theorem closed_72_19 : ClosedState 72 238 (0x200000000001000000000000000000, 0x200000000000430080000000000000000000000000) :=
(br 97
(k 8 26 0x338cd1ba688d90ae15e3648112616436c870519a23643a84510e234418931dc658b51be16a24c6d8a51a23a4579661be2746686f95a1ba5a887146284c50af0fe274319120cd28c4487312632c4e94e0a50c6668a309e1bc4285715e2fc2e8810ea37c5689916a5b8374168610ba4e87d0ee214508db1a23a46f86d96a28c5793e1462dc748df1ba5d8658b51a22b44c8b11b65c8a905f9a22a43748f0de21c4c8b713e36cd308516629c748ad16a558374ad16e3a4c7)
closed_72_18)

set_option maxHeartbeats 8000000 in
private theorem closed_72_20 : ClosedState 72 238 (0x200000000001000000000000000000, 0x200000000000420080000000000000000000000000) :=
(br 112
(k 7 20 0xc30c313a2b43e88d1924089b1ba37c588588dd27c6986f96615e3544f87d1b23346f97a16231427cb31062b4950bd13a334478ad1b2508598bd0de1ec618bb13e5f82fc438a734ca90c316e254648c510a3344c8ad152374b5)
closed_72_19)

set_option maxHeartbeats 8000000 in
private theorem closed_72_21 : ClosedState 72 238 (0x100000000001000000000000000000, 0x200000000000607a87014000000000000000000000) :=
(br 92
(k 6 18 0x658b503d11a6384e8b31924188f0c72a43d8950cd18e4b8728c720432c851461022a4649761ca23c5a8b308e1dc5193e35431c548e71aa5f85b8b309a1ec4f88d116558a7)
(k 8 28 0xb7394394669661c438c5988215c1ca5b86b20c3b838ccb1ce4b8528e3192274d10fa0e33347f0b312e3d8598572643343e8e30de498648550d61a4498970f61f44c8e131c24cd509914a19a498d108f354bb0991123446a8e305b99a3946a8cb2947093e05b99a658e71263446a8e52041ce264b317642816a39cd1192598511c20b5334398e11ce38ccb0b72043e8598b70fe2043e8e131c3d8d5234294498e31c21261f46897627c468851aa5181f45b8bb324348e11ce538528c913231c2786f0f61cc2cc6114623c4488b0d239c6a87292a1ca538d10cd13a5d86593e558354e50648e71aa1598e1aa518bb1c257832c688a13345d87d1c238c7387098e1c62ec638fe25c1a238c6399a384739321c2344d50e5214394689061c2344a715e5f82347098e33472885146354688a70e52042344c8e31aa344ab1761aa1fc498971c22ecaf04514e31c7387f1c23445d8af2fca9))

set_option maxHeartbeats 8000000 in
private theorem closed_72_22 : ClosedState 72 238 (0x100000000001000000000000000000, 0x200000000000607a83014000000000000000000000) :=
(br 98
(k 7 23 0x2bc498669661545b8298b70da34831c8d11c688668b51c24f86394e19a3a877066916394b90b915e1dc830cd28c15c3b8d11ce2048f07098e3947b0e119a39c8907b0ee34495066902384578e5106344bf0af17e548388a912a28c688e111e528d5)
closed_72_21)

set_option maxHeartbeats 8000000 in
private theorem closed_72_23 : ClosedState 72 238 (0x100000000001000000000000000000, 0x200000000000607883014000000000000000000000) :=
(br 105
(k 6 19 0x9312e344408e11aa2144c8a511a1fc2a4af17e0bf2949f08b13e558558a513e354890af1021cc368ab1121bc708b916a4a857857172628e5)
closed_72_22)

set_option maxHeartbeats 8000000 in
private theorem closed_72_24 : ClosedState 72 238 (0x100000000001000000000000000000, 0x200000000000607883010000000000000000000000) :=
(br 86
(k 6 19 0x6389d0ee23c5983e8a91c25f85f093314394629a63442ec7092a28434c478971a238c738e529434c890f61c62cc6385b0f63448d05a8bf18a3444b9a631c448e529c344668d32ac1762a4459a63344e8e51c631cb9)
closed_72_23)

set_option maxHeartbeats 8000000 in
private theorem closed_72_25 : ClosedState 72 238 (0x100000000001000000000000000000, 0x200000000000607883000000000000000000000000) :=
(br 88
(k 7 16 0x126638d50e7126578468af17c5f84a8fe38425c578bf10269839cc71a6224478b332c34c4486b1aa2fc2d8971664f8728d51a655832cb711a34c7385513e314b91c608d31c728b31721ec528e315632c3e99219234c558971c6354a3)
closed_72_24)

set_option maxHeartbeats 8000000 in
private theorem closed_72_26 : ClosedState 72 238 (0x100000000001000000000000000000, 0x200000000000607882000000000000000000000000) :=
(br 96
(k 7 23 0x1ce498598b90de1d4328d12046685f8cd1a2204970c7394398950e11665883794a11620c4b8e10c61dc628b31622e4a30bf224314728b5082344408270ba1a2528731162745893e1a25d82b4bf1ce6984a8c50a316a2b45d9a21f45c8e516631ca70bf14a334418651621bc598b90e634cab08d13a334c905886d08216c3e8ad24c4b8bb1922245187394e2844f8950ee2acaf)
closed_72_25)

set_option maxHeartbeats 8000000 in
private theorem closed_72_27 : ClosedState 72 238 (0x100000000001000000000000000000, 0x200000000000607880000000000000000000000000) :=
(br 97
(k 7 20 0x1ca2a4314708e31a25f8b30e52bc3e85295632434c8b06991222c4087f1c22544b8751ec5882ace5234192428af0f63845498e18e34c688bf28434c3e88d28c1925a8e511a2ac528a713e384518d31a2608698e51a21820cca71422fc558b118e56829456942214578a3182344bb)
closed_72_26)

set_option maxHeartbeats 8000000 in
private theorem closed_72_28 : ClosedState 72 238 (0x100000000001000000000000000000, 0x200000000000606880000000000000000000000000) :=
(br 108
(k 7 25 0x274cd1a615cb70fa2144a8931322c4568971ca19a5c834cb71562e4728c51121a45893e1ca468d518e18e608394a51521f43d8c11562c4598c730c1ca5288d1aa5086288d1aa5182dc6194a314118850be1dc468831422b44b89518e2a4388b9146538e7)
closed_72_27)

set_option maxHeartbeats 8000000 in
private theorem closed_72_29 : ClosedState 72 238 (0x100000000001000000000000000000, 0x200000000000606080000000000000000000000000) :=
(br 107
(k 7 21 0x2e45b8b31161b222c558d3274738d10b914e2c47398225c418c90b91b2344608c925439c588751322e45b96a0d111a2c4d91262ac6494a1b2618388d10b618e1c45c8771d43f8491ce0925790a0c727c6185b91a1865189306511e2cca50a3214739420ab162639aa16a254738af1562c427cb3192354890589a62845c8d518e23c5289d2b42b4e3)
closed_72_28)

set_option maxHeartbeats 8000000 in
private theorem closed_72_30 : ClosedState 72 238 (0x100000000001000000000000000000, 0x200000000000604080000000000000000000000000) :=
(br 109
(k 6 20 0x27cb917e1725385f0d225c708a915e18a2fcad0e115e4a8a51c61562bc2b89512e34cc11ae1c234c6b91217e364698cb1aa508b30c11a61fcbb)
closed_72_29)

set_option maxHeartbeats 8000000 in
private theorem closed_72_31 : ClosedState 72 238 (0x100000000001000000000000000000, 0x200000000000600080000000000000000000000000) :=
(br 110
(k 6 30 0xb122c2f87510a1c44c8c512625c558b9364648cd17e1b24185f8c323c364608b122435c95030ca5364a70d92bc5486c95a1b232ca116a3842a4539ca1ae6d8d5)
closed_72_30)

set_option maxHeartbeats 8000000 in
private theorem closed_72_32 : ClosedState 72 238 (0x80000000001000000000000000000, 0x200000000000720ad0000000000000000000000000) :=
(br 104
(k 6 17 0x2e4932fc4a8e53044289b16638428c990a314229c5985197e5b88d028cc12fc438951522d4ab0bf3545e8db)
(k 8 32 0xdb15a1bc338710fa25c3588f0da2943a8951c23545f88515e29c264ab0b11b62b4708bf10e29c368af1ba354a90ad15618c4e8e11aa448a30234a907b2d4708950d61d4518a732c4d8af162598658d52dc1aa6f8e52e40d522cdf2ec3946e9421aa25c6e86f9462a43f8ab1761c25297a06e9121bc348bf16a2845288722c7285f8b524c5687b1021dc1445f86d0aa25c5d89514a384cb1322e432c5b8bf14e224408951724e8a30d51325e8df3041aa658571c21aa5f88f15e0a91966f9661ca3687293a29c394b91761322d45c86d0bb274478df3041762b4cb0ae12c2f87115e3947086913a354890991b62a43f86b102224478b114e2bc6a8e129429c4d8e117e508708971522ec5297a628558bf14a1bc3e8c50af2a4508b30b323c5b8658c51b623c3e8bb0d62f4224ad15e1965596225c1c4518b712a31472982384c7))

set_option maxHeartbeats 8000000 in
private theorem closed_72_33 : ClosedState 72 238 (0x80000000001000000000000000000, 0x200000000000720ac0000000000000000000000000) :=
(br 100
(k 6 13 0x5f87d0aa14c369ca6582f4708d11266396e1ba2345288117a24c5f8a928c32c5f88b18e384518bd1ba2bc5098218232c3e8dd136588d5)
closed_72_32)

set_option maxHeartbeats 8000000 in
private theorem closed_72_34 : ClosedState 72 238 (0x80000000001000000000000000000, 0x200000000000720a80000000000000000000000000) :=
(br 102
(k 6 30 0x6485b84d0f6214388610b22b43b88106a1a44e8951ba224508b91927288716a1725d8a31be1822c45c8c92f42c4658b531c394a905c8bb18e23c538b132c6084b16a1e4448a110e37cc50a718a31cd1)
closed_72_33)

set_option maxHeartbeats 8000000 in
private theorem closed_72_35 : ClosedState 72 238 (0x80000000001000000000000000000, 0x200000000000700a80000000000000000000000000) :=
(br 113
(k 6 28 0x18e16c5c8bb0e21cc4b87f0f228c324a10b7214284a51621d44388d15216232c7d0c912a26c5c8cb2044c85b8bb15a4e821c5b9822245495e1622dc518a50e22f44b89d0c62ece11662ac6d8dd)
closed_72_34)

set_option maxHeartbeats 8000000 in
private theorem closed_72_36 : ClosedState 72 238 (0x80000000001000000000000000000, 0x200000000000700880000000000000000000000000) :=
(br 105
(k 8 27 0x438ab16e28c3d8991960da37cb306f1666486a8b312e1b6508c10db2ac158570c112e3e8791321645186d1925e8354db14e324658609c6408648e317636c6a91611e3246d96a0fe1e42f8db10e1bc539a21a21a25b8b30a22643385c8b32ec5a8e323436c689260bb1be3a8670b228c408e311a16e324658df1aa4594a1121bc4685f1761f46d8bd142344a903f8610d65e8a91323544689b1962cc5a8932b41aa5c8c91a22dc3549515a1a2598e30b31b65a88914a578e5)
closed_72_35)

set_option maxHeartbeats 8000000 in
private theorem closed_72_37 : ClosedState 72 238 (0x80000000001000000000000000000, 0x200000000000700080000000000000000000000000) :=
(br 107
(k 6 19 0xd116e23c558dd1622544085594238c3044c87f12e26c568e334c518668d31c6468699261a62c44a8e32bc344498b119a28ca70c110229cc50689a6598db)
closed_72_36)

set_option maxHeartbeats 8000000 in
private theorem closed_72_38 : ClosedState 72 238 (0x40000000001000000000000000000, 0x2000000000007801ac080000000000000000000000) :=
(br 97
(k 7 24 0x2e4df0f62545586b0df26c418e10d21be648811520d71c6499321be3044186f1ae3848505a98237c288a91722046d8852f41be598811b62a45591a0e31662e4df27436c3c88d1c23044482490a2544e8ab2b41c6608ad3342b44489d1525282ac4d9be5f85682311a2942688113a2ac5f8d929c2b4af)
(k 8 28 0xdf2e4478a50e6184439662546e86e8d712a2249f1923642b42386316236c8b0b31b67088106d96a11c318c90df3046e8fa0e135c6f8d5192418cd0c11ba37c9b0b30b320c608599121723047d1622b4378e12142c4528b515a2cc6491a1aa214448830d61ec458d90db17c528470c638438c6f8db2f4398cd0c12344e8c915a5086a88311a2b46b9520a136c71836cd51022c4598931ae5c86f96a1a46e8d9182324ab026cc11563845a9ae36ca705e95a12a6a85c956284448dd1c229c6c8c92bc25c398dd06a93e3e8530e12d46f8458b51be5c86f8ee136418709022543848515e234234598950f2324ab0bd1aa2c44a8c911a27c9d0df294364708c913a2e44284712a2ac468af14a38c3b9423340d53245a8cd162498ab1361e42687715e11c6c8dd14a2346f94e2a4bf))

set_option maxHeartbeats 8000000 in
private theorem closed_72_39 : ClosedState 72 238 (0x40000000001000000000000000000, 0x2000000000007801a4080000000000000000000000) :=
(br 99
(k 6 17 0x2b46a84994e2cc6b86a9422e45f830cad1aa2ac7190a15a4789508d2c43545f8d71ba264374558b317e3545888911e3244f12a2e46d819304578e1)
closed_72_38)

set_option maxHeartbeats 8000000 in
private theorem closed_72_40 : ClosedState 72 238 (0x40000000001000000000000000000, 0x2000000000007801a4000000000000000000000000) :=
(br 91
(k 7 22 0x1b26a8e10f62142e47197a1c22cc5e8850be234558e319a5f8708851721b45588d1323a85f8b919a2cc9d0e10d22cc2583713a334428991c64f8384719aa5a8a70709aa334598ab1c62d4a90bd37c19a2fc6f9263642746f972166438a90e118238c8515a29c469861aa3845e98e1c64a87089513a2ac3388511a2b4438df18e508638d9186384af)
closed_72_39)

set_option maxHeartbeats 8000000 in
private theorem closed_72_41 : ClosedState 72 238 (0x40000000001000000000000000000, 0x200000000000780184000000000000000000000000) :=
(br 101
(k 8 24 0x1b22b4c30ad166448d516a15a508248b51be284ab0ea1be30c950c91be608508ab0de37c7d0a51862ac3b8952fc6d87199a0ad30c6a87b1be2d43e8db19a408228b5126254718c10be37c9b0a116a3243788917e2ac408a51aa5486185d0821422a85f0f22d46a87d19a2b44b8b30df3044089b1b65e8438a717e2d4528bd23c26c718a910e30c2b49516623c3c8cd2dc11a2746689730c6d8bd1b21f4478c916e4c85288118616c5f8b5132194648b30c92244a80696e0e31aa0692e23c558d92bc15629c5b94236c4c8ad15e304c7)
closed_72_40)

set_option maxHeartbeats 8000000 in
private theorem closed_72_42 : ClosedState 72 238 (0x40000000001000000000000000000, 0x200000000000780180000000000000000000000000) :=
(br 98
(k 7 19 0x4f8af08910a1ec4d8db15e61836cdf196364991c21b230c3a8791c237c2596e13a25c478d92b41864e8af0ca2b45a8490ae3748d0cb192364578c31ba538384b71be5f81422e49b1b25b8dd1be32c6d9821962bc5f8e131c1b64d8cb1862246e99a1c25885789f1862fc3484710621c538b119a324a9)
closed_72_41)

set_option maxHeartbeats 8000000 in
private theorem closed_72_43 : ClosedState 72 238 (0x40000000001000000000000000000, 0x200000000000780080000000000000000000000000) :=
(br 104
(k 6 23 0x5c9be2b46b8d50c91ae538c1166234284428e12942a41b81f0921a4438351022941789f0f231c2cc638c23344e8c91c2314c30b918a3246395e1866c8578c511e2d44f89514237c3d8c70a7334b7)
closed_72_42)

set_option maxHeartbeats 8000000 in
private theorem closed_72_44 : ClosedState 72 238 (0x20000000001000000000000000000, 0x2000000000007c00ba000000000000000000000000) :=
(br 96
(k 6 23 0x21c6c8b1146284428771a61f42b47f08e2744c8d10ad23c344971661b6354b505290a24c578d11b22744685110e15e6a8b31765b8569361a22b43987716228c6c8871425e86a8bf13a134328d116e1ac4988715a5c8df)
(k 8 24 0x4d8d513a18c4787d07a384448708631ae4187092a19c1ae6c8df09f15e5284f8ea25437c850e628c3647d0df264bd0a51be2f44486f91617a5185e9c20d73646f8fa1b24a8af2cc2744287f0ce23c4a8e10e12cc810bd1a63843287d1422546f8b31ae5486f8d90d91f4478384bd224364851422643546b952274ad0d93741ae254b717a20c4588d1be2ac5688112e374b106996e37c5587f116264598ad0ea25c6a96a36c16e354d31be27c368bd11222c3986b8d51a24b86b95220c4d85784b0e622c598a91362f49515a1a64e8b50d32846d9720bd2543a86510a2245a8ab0d713227cb916628c4b8a11b6374bb0dd15a2945a8d30732dc408951c236c3647093e0ca234528a313a2c43e8db1ba2bcab1761b6374b90d3284bf))

set_option maxHeartbeats 8000000 in
private theorem closed_72_45 : ClosedState 72 238 (0x20000000001000000000000000000, 0x2000000000007c00b8000000000000000000000000) :=
(br 97
(k 6 18 0x9d37c1422ecdf13e5e81ae6f97a3048b0e11ae5880f24a8e110e24c4b8a116e6095e04a8b52f4df2fc6d82c4df374142274428811ba6f9561be548d105095e52889)
closed_72_44)

set_option maxHeartbeats 8000000 in
private theorem closed_72_46 : ClosedState 72 238 (0x20000000001000000000000000000, 0x2000000000007c0098000000000000000000000000) :=
(br 101
(k 7 19 0x1aa2245f86e8d52ac188db1b22a43986e91a2c437c9313230437c6c8c112e2543b8711aa264354ab152528294c11b22ac4c8dd12636c5487d2b4172254df1825e85c87f12e2fc3389313e264478bb11a2545e96e0dd37cc3)
closed_72_45)

set_option maxHeartbeats 8000000 in
private theorem closed_72_47 : ClosedState 72 238 (0x20000000001000000000000000000, 0x2000000000007c0090000000000000000000000000) :=
(br 99
(k 6 18 0x2f4518b91b63644b8d116a35c28c5e8b91322d45b8731123646d95a12e2d4b30db1721ae4389f1464585087309214c308a31b625c6c99610a2a4bb06f1162e41965c93223c598730da1946c87d13e2ec418a31b65f8e1)
closed_72_46)

set_option maxHeartbeats 8000000 in
private theorem closed_72_48 : ClosedState 72 238 (0x20000000001000000000000000000, 0x2000000000007c0080000000000000000000000000) :=
(br 100
(k 6 22 0x1a61dc2f86f1ae2dc4f86e9622ec5c85b8d32744582dcd92f4364930d3294688c309d16e22c6c8731ae638638d314a344408d912e3748d04e9b231cbf08b18634c6a8cb304214498bd14a2c431c9712a2e4b5)
closed_72_47)

set_option maxHeartbeats 8000000 in
private theorem closed_72_49 : ClosedState 72 238 (0x10000000001000000000000000000, 0x2000000000007e4580000000000000000000000000) :=
(br 84
(k 4 10 0x1b62545288916e698d90c937c6b8cd)
(k 8 25 0xa514e2044b8ad12a3646b830c598510e22841d8890ca36c568970f21fcd931435c6590a18a58835c3184b0fe25cc50de30c35cad0c513a1ec3f8972944287d0952c4698931be6085089310a25c658af18a5b8598599a62144b8c51b637cb50578df1665687513e12632c4796e1ae5185692e09711a27456871092264318b319628c3e843304c51862d4314852ec1a637cad1b2254658c516226c314930e60490ae274478a5224628d911a1646193e1f43044d8c52dc5a8698b513a508db2f42cc2c48f0d6224398af18232c37c3286b0de32c608b52b41b669902264518a70b70721345187110a27c4a98a1be2c43786d10a27c5a8a30365d97e16e1466289b1be2ec5986f94a1821c43e88512a26c628d31b25e83149f23429c6b8c52d437cbf32429c3a89314637c648b71322fc2dc5f90218a4285f91a30418a6089d2ec2ec408c113a294bd0bd2c436c4087b2d4cd))

set_option maxHeartbeats 8000000 in
private theorem closed_72_50 : ClosedState 72 238 (0x10000000001000000000000000000, 0x2000000000007e4480000000000000000000000000) :=
(br 104
(k 5 16 0x17a6f8a310a3246b8af1522945a8b306995e37cad18a334508c3)
closed_72_49)

set_option maxHeartbeats 8000000 in
private theorem closed_72_51 : ClosedState 72 238 (0x10000000001000000000000000000, 0x2000000000007e4080000000000000000000000000) :=
(br 106
(k 6 21 0x498224bf15a5e85b1023644c87f13a35c2fc9f0d72a435c8d10a29435ca118a13e12e6c87318a2fc5099615227c528850c21265889b1062646689d18a538d1)
closed_72_50)

set_option maxHeartbeats 8000000 in
private theorem closed_72_52 : ClosedState 72 238 (0x10000000001000000000000000000, 0x2000000000007e0080000000000000000000000000) :=
(br 110
(k 4 12 0x344628d71b63345189f16a1ae548b114e0db34caf)
closed_72_51)

set_option maxHeartbeats 8000000 in
private theorem closed_72_53 : ClosedState 72 238 (0x8000000001000000000000000000, 0x2000000000007f20a0021000000000000000000000) :=
(br 97
(k 7 18 0xb90991162dcc51561b22842c899274364428ab12e18cb10b91a62d44c8590d2234338ab1464085892a1ae26c5a92616a1ec830dd2ec2842c8bb1ae1bc3889316a334bd0dd2b43346c8971a61543e8a30b220c248c50de2dc4e8c91262b4bf)
(k 8 26 0x3d87719a264408b51561921f42286919a22c3188311a27c344971122944a8851a61a62b96e1b21b2538a10d91a6468344c92dc3249d12a2d4b90264ab344628d911a294ad06a9b20c534c850c9234569621a23145b8ad112294408689922e4588190b628c3688516a374bb07f106284258d906b9a63446c92e1a22ac6b8270ae1dc3196e0d22943a8d528c1e4cd0559a64286488113a28c3f8490c61746692612e28c8d0d12645a8b10ab102264518d516a2c4bb0d10c62c46c8b92b4bd08b0ea1a46c8cd0be34c2f4648550d20fc2f89710e34c710a216c2b87b1361fc5b84c85513613c4e85f0d21f4429560b914634cbd254364a70b91b21f43d89b16e314648a72c43245894a0b914a5e95a2d41aa498852ecbf))

set_option maxHeartbeats 8000000 in
private theorem closed_72_54 : ClosedState 72 238 (0x8000000001000000000000000000, 0x2000000000007f20a0001000000000000000000000) :=
(br 89
(k 6 23 0xc32744c8ad14a3342e86112e2acd911a1b25888f1122d42ac518970ce334b90d727c428629a604f9b26b9421ae5d8a7)
closed_72_53)

set_option maxHeartbeats 8000000 in
private theorem closed_72_55 : ClosedState 72 238 (0x8000000001000000000000000000, 0x2000000000007f2080001000000000000000000000) :=
(br 101
(k 7 23 0x1621f44d8d31421d4558b518a1626685904a96230c288a11922d47f1061a62d45c8a319a2ac8112e16a2ac6494a0dd31493166186314418931a62942ac5a8a122430c971925e85c8b10ea25c528b51262cc1d45a97a468648931a61945a8cd2fc12a588c91422d45994e1622fc368a716a374bb)
closed_72_54)

set_option maxHeartbeats 8000000 in
private theorem closed_72_56 : ClosedState 72 238 (0x8000000001000000000000000000, 0x2000000000007f0080001000000000000000000000) :=
(br 109
(k 6 13 0x254bf19a3145288d13e26429c698bf2c40ab12e588a53345f8d31425983382f126264468651a622cc30b110a2546c88d13229c5f8c31a2568508ab16230cbb)
closed_72_55)

set_option maxHeartbeats 8000000 in
private theorem closed_72_57 : ClosedState 72 238 (0x8000000001000000000000000000, 0x2000000000007f0080000000000000000000000000) :=
(br 84
(k 5 14 0x1961f4438a1097102294688dd3245b8bf15a30c5c84997a1b6598d7)
closed_72_56)

set_option maxHeartbeats 8000000 in
private theorem closed_72_58 : ClosedState 72 238 (0x1000000000000000000, 0x2000000000007f0080000000000000000000000000) :=
(br 111
closed_72_57
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed_72_59 : ClosedState 72 238 (0x1000000000000000000, 0x2000000000007e0080000000000000000000000000) :=
(br 112
closed_72_52
closed_72_58)

set_option maxHeartbeats 8000000 in
private theorem closed_72 : ClosedState 72 238 (0x1000000000000000000, 0x200000000000000000000000000000000000000000) :=
(br 103
(k 0 0 0x0)
(br 118
closed_72_9
(br 117
(br 113
(k 7 23 0x2f46f86890220c37cbf0df1ae10c578d31c23247f0a123c37ccb0df2c435c6f8d122432c6f8d11f435c9b0b71961f4708d72b42dc6f8d72ec3245b8e131c2dc3188d0fa2145d8e11a61d46b8b1264548344bd1b22dc3e8851922a45d8d31ae558658c719237c31c6b8931624f8638d72ec32c6f8d720c0e237c9f284548d31565c86f8a51a2384639861922ac568b91a231cb5)
closed_72_20)
(br 116
closed_72_31
(br 115
closed_72_37
(br 114
closed_72_43
(br 113
closed_72_48
closed_72_59)))))))
end Case72
namespace Case73
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 73 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 73 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 73 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 73 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 73 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_73_0 : ClosedState 73 238 (0x400000000002000000000000000000, 0x10000000000004551a189000000000000000000000) :=
(br 94
(k 6 20 0x588b51d23346d8490e919a4b8698fa1d22d4398491fc628cf10e06f9425588f0fa1cc2987519a33c748f226437ca70df2cc26c588df2b4718698cd16638c7093e1b61ec538ad1c63a4a3)
(k 8 28 0x490561fcab0d219c398cf16a19e2fca315a39c3149904b99611c3087f0ce234398cf04b1161846595a2645a8ab1ce528284b523cd30990d316a5d84108a14c3c86d11a2fc558e937c1762fc6788b1023a4d30991d2628b11ec19e2d4528732fc1386713a1a637c6795a23c2b4811ae1623d8cb2140b52ac738cf11e1962c4ad14a20c6d9a616a6f87b17e44837c7496a1ec408db15a1f46b85297633c9b05287b11a33c448a31b635c478731ce698df0f21b65a93e38425c508891c236c398df09711e27c448d716252812e3483b09e1544388313628c629d2264448e12fc4e99a0b51626985694a1be4f82d4a519e27473906079142628df21c4d8db38c0c519e5186715a23c6b9a637c37c5a93e1ec2c49b1ce38438ccd29c1ae6f84e99a26c5388f10e2ac678e71c6384b3))

set_option maxHeartbeats 8000000 in
private theorem closed_73_1 : ClosedState 73 238 (0x400000000002000000000000000000, 0x100000000000045518189000000000000000000000) :=
(br 97
(k 6 21 0x4e8568b123c2b8bf10621c678b31c61fc4d8e10d319a38c6f8db1c25a8438d31463c8668df16638c850cd1a633c6d8e322c37c5a93e1a6334a50cd17a1e4a70df19a384bb)
closed_73_0)

set_option maxHeartbeats 8000000 in
private theorem closed_73_2 : ClosedState 73 238 (0x400000000002000000000000000000, 0x100000000000041518189000000000000000000000) :=
(br 110
(k 3 5 0xbd15638c508c5)
closed_73_1)

set_option maxHeartbeats 8000000 in
private theorem closed_73_3 : ClosedState 73 238 (0x400000000002000000000000000000, 0x100000000000041518181000000000000000000000) :=
(br 87
(k 6 18 0xcd1be39c2f4d317e224384c507491e2fc628fe20c528dd0749a636c7095619a4586f8bd38c19a748df26c2f4528e31022d4628db1c24f874976112384c3)
closed_73_2)

set_option maxHeartbeats 8000000 in
private theorem closed_73_4 : ClosedState 73 238 (0x400000000002000000000000000000, 0x100000000000041518180000000000000000000000) :=
(br 84
(k 7 24 0x628748db0f62c44391e20c23ca50e630c468698db2b44c809e568e918a6999e22c30c678751161fc7488311a5086993a1a637c6d8a50e6314bb1c237434c478cd18a2ec6e9ce1d237c3a8871322746e88b11a39c6195e15a2843a88513239c708dd19e598d7)
closed_73_3)

set_option maxHeartbeats 8000000 in
private theorem closed_73_5 : ClosedState 73 238 (0x400000000002000000000000000000, 0x100000000000041518100000000000000000000000) :=
(br 91
(k 5 18 0x1be38c5f8970f61c4458e713a30c568a11620973346f9760e93346b95232c678dd)
closed_73_4)

set_option maxHeartbeats 8000000 in
private theorem closed_73_6 : ClosedState 73 238 (0x400000000002000000000000000000, 0x100000000000041510100000000000000000000000) :=
(br 99
(k 6 27 0x7487d2ac4b88504216c3488f1ce264538a51121d239c5f96a1ec668bd13638c37cc319e16239c619762cc6e8738891ae3744d8b31865486e8c316239c4d8cb17a38cb7)
closed_73_5)

set_option maxHeartbeats 8000000 in
private theorem closed_73_7 : ClosedState 73 238 (0x400000000002000000000000000000, 0x100000000000041410100000000000000000000000) :=
(br 104
(k 4 12 0x6716e2c4258bb15229c7188518635cc7)
closed_73_6)

set_option maxHeartbeats 8000000 in
private theorem closed_73_8 : ClosedState 73 238 (0x400000000002000000000000000000, 0x100000000000041410000000000000000000000000) :=
(br 92
(k 6 21 0x1662742b87f10e2f4588e71c609d35c718bf19a2f4c718633c3347196a18e2c431c5719e4d8738d72a418e35ca32bc688519ba2ac568e1)
closed_73_7)

set_option maxHeartbeats 8000000 in
private theorem closed_73_9 : ClosedState 73 238 (0x400000000002000000000000000000, 0x100000000000041400000000000000000000000000) :=
(br 100
(k 7 27 0x1be2e47485118a2646b8b30da0993346f8bd12e3d8bf04095e1dc6286b1ce25c8d14230c3348b09f1be3a437cbd11e35c6190a2b437c4283112e27c628bd0e635ca91c22c437cb505f1723849d0b709d2844589f17e20c5a8c51661d24b8b11361e4bb15633c688e3)
closed_73_8)

set_option maxHeartbeats 8000000 in
private theorem closed_73_10 : ClosedState 73 238 (0x400000000002000000000000000000, 0x100000000000041000000000000000000000000000) :=
(br 106
(k 6 22 0x5a8990c71cc658b10df18e528871421be3f8ab0df1c6458638df25c6d86f8e31863249d0599be31c589522bc688ad16e2e46e8e7)
closed_73_9)

set_option maxHeartbeats 8000000 in
private theorem closed_73_11 : ClosedState 73 238 (0x400000000002000000000000000000, 0x100000000000040000000000000000000000000000) :=
(br 108
(k 8 29 0x2846a89716a2fc2ec748c70b22ac4289717e1743a96e2cc2847113a33c20c5d8cd1d226c4788918e1cc7d0b70bf1846786796a1cc3b89d0b52ac870438b710a1cc4c97e15c5487b1622ec748cd22c70870946136334638cf10e2cc3788f1c228c4b8b51d25383d8b116a2ec4d84d94e224ad0c71522c4569ba0b51e43388b0f61ac388a31be2cc678971ba3849f06a8b122c4d8ab18e3a43d855966384b90c71563a4418ad16219a2acbb16a3747094a09b2fc5d88f1522b4588850e62946e8b918e68831ce90b12b46e8bf0bb26431c7114e21c29467916698e7)
closed_73_10)

set_option maxHeartbeats 8000000 in
private theorem closed_73_12 : ClosedState 73 238 (0x400000000002000000000000000000, 0x100000000000000000000000000000000000000000) :=
(br 114
(k 7 21 0x3546f8cb16e1c2224658d71f4344a70c92cc4f8588d12b42b4c313614226c518ad11e2c46b9521a223c588190aa22c4b8e114e3546c8619922cc8709b1862247096a1aa22c478a31362c45a8bb1ae37c6595616e1a25488714635c6c8d52bc2ac5f8d515e26c354d91665c8618b914e27c588c91c22dcbd05c9622646898e0b32dccd)
closed_73_11)

set_option maxHeartbeats 8000000 in
private theorem closed_73_13 : ClosedState 73 238 (0x200000000002000000000000000000, 0x100000000000420aaa180800000000000000000000) :=
(br 115
(k 6 20 0xd51a21a43e86d13a1be3c8344af23c6087f0e61be5486888f1b637c9f0491b637c830c5182558648d125c3147b0549aa314bb19a0c9344a3)
(k 8 25 0xdf354bb1ba1ba36cbd10a1be0bb2ccd50e63e8e10d51ba3443589d0ea5286892e0b317c3a8e932436c3e8851b23846e8f60c91666f8d91ba448324b31b64583245e9be3543d8d91ba5683a4d50ae3844d8ad0ad25c4487910a3246c9560ad17a3a49f0d21d44384b0ba15a6a8ab0d11b62b4a5112374708d92bc17a324df1d234437caf1c262837c508db2ec6e8c50df18a648e123c1562246d88711e294d11d21be1243e8690ea23c558e9314508e11b23746a94615e28c308a11c23642ccdd0e1314b10c51662843589513e18a4d8a30c92f45287510a1ec748b11b65a81663f9ba2d44f84084d036094228c916221c3e81f0ea224344ad1c25785a91e1d236c7708711e26c558f20fa384688b51aa5186898a1ba23ca10e11aa528df3041d2598bb0dd3143386d8fe1bc3a4c909f1b65a8a30e22f44b8e108f1762745e8c52accd))

set_option maxHeartbeats 8000000 in
private theorem closed_73_14 : ClosedState 73 238 (0x200000000002000000000000000000, 0x100000000000420aaa180000000000000000000000) :=
(br 83
(k 7 20 0xe91ba36c238310e61e4448910d217a3a43c9a20e12f4af1ce1aa17a4f87714a0c4398b513637cc10b51623846d91e0df2f46d8b11c2354a30b515e39c7098a1821e4748dd0ee224378511c20b23846e8792f4628971b6558d90628dd304cd)
closed_73_13)

set_option maxHeartbeats 8000000 in
private theorem closed_73_15 : ClosedState 73 238 (0x200000000002000000000000000000, 0x100000000000420aaa080000000000000000000000) :=
(br 92
(k 5 12 0x18a29c748dd10a2f42c4568c922c5a8688ad19a254548d92ac254e10e114a608a1)
closed_73_14)

set_option maxHeartbeats 8000000 in
private theorem closed_73_16 : ClosedState 73 238 (0x200000000002000000000000000000, 0x100000000000420aa8080000000000000000000000) :=
(br 97
(k 6 14 0x314688739821ba2bcad0e71dc2b49f1421c25d8739b21c24b8448d914e2945d85d95a6a8628b910236cb509f14e314739520db2ccdf)
closed_73_15)

set_option maxHeartbeats 8000000 in
private theorem closed_73_17 : ClosedState 73 238 (0x200000000002000000000000000000, 0x100000000000420aa8000000000000000000000000) :=
(br 91
(k 7 21 0xd9034ad112374d51c20a312e1ec3f891384228ad1b2274558dd3146086a8d92842b4648c51c2478b906e90227c5586d1b23043c8b926c7486687f06225c548d91923a4508d50d51924a8e72cc30c668850f22e45184287b136628e91b237ca7)
closed_73_16)

set_option maxHeartbeats 8000000 in
private theorem closed_73_18 : ClosedState 73 238 (0x200000000002000000000000000000, 0x100000000000420aa0000000000000000000000000) :=
(br 99
(k 7 21 0x458751d21fc324950d52946d86f8d51b63a4a709e14a3244495e1ec3546e8951d24f83a8c516a478648e718a5885a8b130c3547486f13e314589421ce2545a8e918a5b8749721aa5e8324df1aa2c4478b91d236c618dd17a5d8a9)
closed_73_17)

set_option maxHeartbeats 8000000 in
private theorem closed_73_19 : ClosedState 73 238 (0x200000000002000000000000000000, 0x100000000000420a80000000000000000000000000) :=
(br 101
(k 8 28 0x13a21c6f8e72cc398a30f217a458751823243d86b0d51824485e8bb2b428c568c919a5886087f19a3746f87730c1fc970709aa2544b8e71662c4489521aa1ec4187515a3344b96a17a39c618b52e42a4668b53a421c3a8bb23c2a46f8b517a21c6e8c126c3845982d11e1ba5088712e0f62847092a26c3a8e91722d4b704f9162a4598771122445a8971ce1522ccb10b51be608c309517a6685491e152374b70bd1824d94e1622d45e8b90e929c478bb1362a4c7)
closed_73_18)

set_option maxHeartbeats 8000000 in
private theorem closed_73_20 : ClosedState 73 238 (0x200000000002000000000000000000, 0x100000000000420a00000000000000000000000000) :=
(br 103
(k 7 24 0x1d21fc318db10e304618384a727c1c2538c52bc37c749062d43d85a9021c25d8a30e10c62e43b87f18e2ec6d8e923c2843a88127439cab0c51d2548d90a91b21cc2086514221c5188f1763a43d96e18237c7388118a2ac578c70ea1765b87b1b63a49b0b5072184418711be1e4318771521d4738bb0bb13e5c89b0b92dc7499612e204668b5152284418c70a708a5c87483e2943045287d1b62049b0df314bd)
closed_73_19)

set_option maxHeartbeats 8000000 in
private theorem closed_73_21 : ClosedState 73 238 (0x200000000002000000000000000000, 0x100000000000420800000000000000000000000000) :=
(br 105
(k 7 23 0x1aa38409f39c6a982384638d118a1a4a70c324433c6290a1d2354af1b60c53a4618db1c2588508c11521e45286518e354458b119e3147097a18a33c5e85894a39c9b0d11ba304738c319e5c8638871622e4749960db19e608af18e2e4748d523c1ac6a8b11423044f85e8d118a418cb15218a4d88f1ce5685e8d114e1b45689115223c5c8c514233cab0b915e214568691c233cb7)
closed_73_20)

set_option maxHeartbeats 8000000 in
private theorem closed_73_22 : ClosedState 73 238 (0x200000000002000000000000000000, 0x100000000000420000000000000000000000000000) :=
(br 107
(k 7 24 0x1d2354658668bb19e3a46c8a526c6f86597236c6484d8cf1562c47398a0af18e2acc5166364748d519627c6d8cd22c2e431c5c8aa26c4f8a310236c6f8c529c18a3b88b0ea2045d8cf0b6254428af15626c6a89f0b929c658e7095192334b30771b227c6a9423a4b70558c93144a89d13e2e45889b2b4254458771022144f8cb1ce2dcd3)
closed_73_21)

set_option maxHeartbeats 8000000 in
private theorem closed_73_23 : ClosedState 73 238 (0x100000000002000000000000000000, 0x100000000000605924681400000000000000000000) :=
(br 85
(k 5 10 0x1ca2bc738bf18236c394d30d31722fc6d94e11a2fc3f8b111621c4b8d30c929cc7)
(k 8 27 0x334b90fe234518950951ec2ccc106699e17c6a85316a508d31c219e2e42e8b50d534c738e129c12e1e427895354328610fe304648e719a3847d0d31aa1fc708e30a730433c638cd1c23e9021a63042f8e11c614e728598e32d48307299e38c394c11c21a6394a726c16a598a71023042c87198e34c708a327c354538e31461443e8d312a19a3942b8830e234c2d4a70d21449b1c20a733c4f8b31c260839ca70ae1c4728d5106214c92bc3342e4668e31662046a8c9096638e50e51c6254af23c34c04e13c318b31921dc468b926c3587b18223c4b85133c5a8e30cf0f6304e50718b333c850d51a645834c4b99e38c7285127c394a12b411e6389b15e384738458e52d434c6392e1a62bc9f1c61c62cc7289b15a34cc10d528cb105c99e31c3f88510625c388cd15a204598e31c21a63946394e1c631c870d32642b46a8d31ca57834cd51ca384b12fc162638cf1820d534ca311625c2fcad166384db))

set_option maxHeartbeats 8000000 in
private theorem closed_73_24 : ClosedState 73 238 (0x100000000002000000000000000000, 0x100000000000605924681000000000000000000000) :=
(br 82
(k 5 19 0x4b8ad0d22846487d146678e106793e1c45888b16a23c33ca11c22e44a87b132698ab166334718db)
closed_73_23)

set_option maxHeartbeats 8000000 in
private theorem closed_73_25 : ClosedState 73 238 (0x100000000002000000000000000000, 0x100000000000605924481000000000000000000000) :=
(br 93
(k 7 20 0x19a14a264428af2fc2fc6689f1c25c85990228c3e8e519219e2cc5c8691823949b0cd1a65a85c8671821dc5285f0a621c648a31ca2d4950b523c2944a8b51463946494215e2e43b89b0de2545a8851821a6528a11ca568569b61aa23c708e717e1d4648e52ac36c678e7192334c7)
closed_73_24)

set_option maxHeartbeats 8000000 in
private theorem closed_73_26 : ClosedState 73 238 (0x100000000002000000000000000000, 0x100000000000605904481000000000000000000000) :=
(br 101
(k 6 16 0x6389b0da1ac718e114e33c728c90a719e5287291a0e33345c8c92ac3243e8a514e18e4696a08d11e27cc717e588db)
closed_73_25)

set_option maxHeartbeats 8000000 in
private theorem closed_73_27 : ClosedState 73 238 (0x100000000002000000000000000000, 0x100000000000605904480000000000000000000000) :=
(br 84
(k 6 22 0x3d8e716a538830fe3344789514216c6083344c89533c608b526c358ab1ca15622c408b919e658e10d51ce2e4658cf18e23c5097636c3845788b2c439c5887f11e334a5)
closed_73_26)

set_option maxHeartbeats 8000000 in
private theorem closed_73_28 : ClosedState 73 238 (0x100000000002000000000000000000, 0x100000000000605904080000000000000000000000) :=
(br 94
(k 6 16 0x1c633c578a30729c63f8810c919e2bc9716208512e678e130433cad1b60f62bc338e10da32c5a8811ca3544b8ad2ec3345d8d514e5583d8ad0fe2e4558e314e5286a8cd1322b4528e31b633cbf)
closed_73_27)

set_option maxHeartbeats 8000000 in
private theorem closed_73_29 : ClosedState 73 238 (0x100000000002000000000000000000, 0x100000000000605900080000000000000000000000) :=
(br 98
(k 8 29 0x19a31c2785b0ce19a3f8810aa14a3687b1c238c0d32349f1c636c738c7304588870b316234c9b0c11a633442972132334588cb0ea1ce3582710e0fc2a8e11b65a834cbf18e3c8950c114a2cc5c8e71c2538102668b519c3c8db23c18e7387704e1143a84912a29c428639a61ce3348b08b2c45c88f19638cab0bf1c61c6214c71b629ca30639ce1ec5888b13628c698db14e548738e30ee2a45388f1b65686681d08a21c178a711e2b44a8d30a31a6558a92bc5e8c9)
closed_73_28)

set_option maxHeartbeats 8000000 in
private theorem closed_73_30 : ClosedState 73 238 (0x100000000002000000000000000000, 0x100000000000605800080000000000000000000000) :=
(br 104
(k 6 17 0x192728d314a27c2ec9118a1ca2444f8270a62b4a70d528c34cab17e2045e8538bf0f22845185711a1cc4589b1663945d8ab17a608e3)
closed_73_29)

set_option maxHeartbeats 8000000 in
private theorem closed_73_31 : ClosedState 73 238 (0x100000000002000000000000000000, 0x100000000000605800000000000000000000000000) :=
(br 91
(k 7 22 0x1721b4708e30e32d4598c918a0b932c3885d192384268e70ee668718e528c1e4810e716a1ac4c85d15621c728b919a3147182d47f1021ac9f0e328cc70c516a3245c8cd22c394668bf1c2344970cd1921d4298e11160fe4b88118a3445597a18a3845e8e519a22c4f8971c65785c8bd1323943699e19a25c688e517229c678e12a423c3b89b19e284324c70cf2a4bb)
closed_73_30)

set_option maxHeartbeats 8000000 in
private theorem closed_73_32 : ClosedState 73 238 (0x100000000002000000000000000000, 0x100000000000605000000000000000000000000000) :=
(br 107
(k 5 16 0x1aa1fc4385d0862fc578ab1b6254658b10a717231c3a88b0f6264438831ce26c659a62945e8cf)
closed_73_31)

set_option maxHeartbeats 8000000 in
private theorem closed_73_33 : ClosedState 73 238 (0x100000000002000000000000000000, 0x100000000000604000000000000000000000000000) :=
(br 108
(k 6 23 0x638d712a1bc5d8a314a36c548870d32b434cb518213236c5694e1a62e42e8c116a418638d70ba2945991e1a62d4638db314558d10b93943145c89f10231c6b96e18e27c528870ae2b45488d176668e7)
closed_73_32)

set_option maxHeartbeats 8000000 in
private theorem closed_73_34 : ClosedState 73 238 (0x100000000002000000000000000000, 0x100000000000600000000000000000000000000000) :=
(br 110
(k 6 27 0x668bd17e1dc208cf1362e43c8810e117a608ad0c129c2ac608c52a42dc708a919a33c3d92e16e31454962244334679461ca304a10e50f2244708cd22c2f45388b1023845893e17a2bc458a91666d8a51ae364658d5)
closed_73_33)

set_option maxHeartbeats 8000000 in
private theorem closed_73_35 : ClosedState 73 238 (0x80000000002000000000000000000, 0x100000000000700fc0380000000000000000000000) :=
(br 85
(k 6 17 0x36cb50ea254528dd1621ba638af1323845f8ad0af11e20c5486d1322946f9820cb31cc50e51be2944a8b318a538e3)
(k 8 30 0x234e51be23c4d8410965a8730fa1643a8831c636c4f8e11ba2c41ba2a4cb1be638af0658a221c6e8e31c22c4c30638e32cc588588fe1b4618438830f222c3f8b12a4578588af16a4788d0e327c3a8e13140a9394cb3241b6324c71ba30ca5001a599ca658dd15e04913a374b319661836cdf26c5888f0ea294718c92b432c3a86d8c92946e8ad13e5f8658af0af0aa1c43b88110e2b44b9621f472825cb11ca618618dd0ea25c3e98e18e3d8618e10e12bc3786b10e2245f8990da4186186d0ea2fc4c93a1963842b89d1061c2368bf0e32d44c94a15e2c43b85311e21c368dd2a412e6583d1222247084b16a1b4298af152628648b115e31c9f1be60831cc116a36c708618c737431ce30e318e6487b072996294718c92b4274638df1ba2b4528c31325f9460921bc2a88f0b625c358710dd28c1e89117e20c324548b115e2b436c8f09a3745f8e13946f89b0e51be4f86f891162528619c6314a7))

set_option maxHeartbeats 8000000 in
private theorem closed_73_36 : ClosedState 73 238 (0x80000000002000000000000000000, 0x100000000000700f80380000000000000000000000) :=
(br 102
(k 7 23 0x1d4298390ba114358dd11e314c310226c6384e8dd12e304438830d626cb10a71364f84c89b2244689109f13a2044c94612a26c3988118e264c906399628cb503183515e1945a88d314728830609ca538df18e2b44a887146558e3)
closed_73_35)

set_option maxHeartbeats 8000000 in
private theorem closed_73_37 : ClosedState 73 238 (0x80000000002000000000000000000, 0x100000000000700f00380000000000000000000000) :=
(br 103
(k 5 18 0x32c3f8184990b629c4e8cb2b45288d11e2fc324398892d43944c8c317e27ca30c315e3849715622c718c7)
closed_73_36)

set_option maxHeartbeats 8000000 in
private theorem closed_73_38 : ClosedState 73 238 (0x80000000002000000000000000000, 0x100000000000700f00280000000000000000000000) :=
(br 92
(k 5 12 0xea2644a99a658668e52b42bcc114619a5386089d14e33cbf0971222b4538af38c32ca5)
closed_73_37)

set_option maxHeartbeats 8000000 in
private theorem closed_73_39 : ClosedState 73 238 (0x80000000002000000000000000000, 0x100000000000700f00080000000000000000000000) :=
(br 93
(k 6 17 0xe51c22c4cb1be1fc678b914a0bf19e5a8b90ea20c5292a30c3945a9461121e4518e51322a4384830b92bc2a4b112a1ec618df3043945a88912a2c4709561321ec438ab19e1dc518b50ea668dd)
closed_73_38)

set_option maxHeartbeats 8000000 in
private theorem closed_73_40 : ClosedState 73 238 (0x80000000002000000000000000000, 0x100000000000700f00000000000000000000000000) :=
(br 91
(k 7 19 0x728c70729963246388918432c638c913e398394638b132c708c908a2ac3f92238c1926389515a16c4f8e51c25a8728b50c92b44a87f15e2ac618cd22c30c4e8710ee22c448970e320c488b919a27c559820cb394718c92fc38c638c916a234669460dd1c6608e529c32c618c70ea384558c11ba5d8df)
closed_73_39)

set_option maxHeartbeats 8000000 in
private theorem closed_73_41 : ClosedState 73 238 (0x80000000002000000000000000000, 0x100000000000700e00000000000000000000000000) :=
(br 104
(k 7 25 0x95394638530de2941488317e18e3f8811c227c6e8b932c234488af0b614c3f8951ba2fc4196e0e6394c10c122c3045f8c70ee23c5c88d1522d45b94611e3745783588d394a708914e20c2685f8a31121fc5898e234709560e513a2e4cb14e2445489921c628db)
closed_73_40)

set_option maxHeartbeats 8000000 in
private theorem closed_73_42 : ClosedState 73 238 (0x80000000002000000000000000000, 0x100000000000700c00000000000000000000000000) :=
(br 105
(k 7 24 0x5a9961821ec2f8690f22a45591e1a23f8b919a16e334658ab1222a45c8af29c32c5a8cd18e38c2690e0a923c7187f14e2445787911a2e4a50529a231c548cd1c6418cf15a1c62d46393626422c438ab15e2e45484d19e1d43b88d2ec29c4d87f15e1ec288691762644b8b70b222c6398637c6d8e5)
closed_73_41)

set_option maxHeartbeats 8000000 in
private theorem closed_73_43 : ClosedState 73 238 (0x80000000002000000000000000000, 0x100000000000700800000000000000000000000000) :=
(br 106
(k 6 20 0x2bc5984a8b30ea174558db17e12c3b8dd19e5d89f0df25c12a699722dc588578bf14e25c5c89f0991e46f8dd304688c9)
closed_73_42)

set_option maxHeartbeats 8000000 in
private theorem closed_73_44 : ClosedState 73 238 (0x80000000002000000000000000000, 0x100000000000700000000000000000000000000000) :=
(br 107
(k 5 16 0x19a34c5d89f12a294598bf14633c618db1c63546e8e1)
closed_73_43)

set_option maxHeartbeats 8000000 in
private theorem closed_73_45 : ClosedState 73 238 (0x40000000002000000000000000000, 0x1000000000007801b8200000000000000000000000) :=
(br 97
(k 6 15 0xe12e4a309f0be28cc11be2a437c378bd1b65a8ad0df1b62b44e8a91ae418708c116a3644d89d0d720c8d0e108e2a4468ad1be364b70b316e2b47199a15a57822c4d9b23845a8bd19a38c6f8892fc28c5b8ad18238ca7)
(k 8 22 0xa138c384548af16222c538950e21d4468792dc428991b60dd1c65b8db0de2ac3547192e1c65387115a1b65489f11228c708df30437408e244dd1363543e8891666d8e10dd2dc4e8971be5e85987913e25cd70264a335c2dc6b8990fa2246c8793543b88b0e313222c3794213628c7097a13a1f45589109a22c5786710e28c5e86525c2f46c87d11e35c9f0d91ae5686e8e33045a9721b222c598d717a38c1826a8bd1c635cb91ba2343f8608e11462cc7188517a374588950952d44696e1622d4830d72746f823ce11362c42d87f166364718b70a21664886c93a1e46f9561ae25428c390a21bc3d8c11c623435cab05a9aa588892842847088d1c62bc6f8bd29cbf0569b61c226cb70709b64a82b4db1722dc709561722f45997e38ccd))

set_option maxHeartbeats 8000000 in
private theorem closed_73_46 : ClosedState 73 238 (0x40000000002000000000000000000, 0x1000000000007801a8200000000000000000000000) :=
(br 100
(k 5 20 0x5089d1621a4428d910638c5c97e21c598364c117e618719162645485f9be1662e4af0df2f42fc8d)
closed_73_45)

set_option maxHeartbeats 8000000 in
private theorem closed_73_47 : ClosedState 73 238 (0x40000000002000000000000000000, 0x100000000000780128200000000000000000000000) :=
(br 103
(k 5 14 0x5587b2cca910e1e421cb51362846a85097e09b2fc569821662fc6b8d9182618c9)
closed_73_46)

set_option maxHeartbeats 8000000 in
private theorem closed_73_48 : ClosedState 73 238 (0x40000000002000000000000000000, 0x100000000000780128000000000000000000000000) :=
(br 93
(k 6 17 0x558df15a35c7086a8b50de1dc388c115a5c86794236c3546f8c911a2b46d8cf2bc2d4648e12f437c648cf1b64f85e8a11ae33c9b0b915a2344d8c915e37c4a8cf30c5b8dd)
closed_73_47)

set_option maxHeartbeats 8000000 in
private theorem closed_73_49 : ClosedState 73 238 (0x40000000002000000000000000000, 0x100000000000780120000000000000000000000000) :=
(br 99
(k 6 18 0x6d8ab11e26c4686110e3345b8cf16637428c3e89511e2fc6b97211214c4785d12a1bc418d51b62fc36cab16227c678c93041dc2e8bd11a33c6d8d730c2bc388c909a23c4f84913630c598e319a35ca7)
closed_73_48)

set_option maxHeartbeats 8000000 in
private theorem closed_73_50 : ClosedState 73 238 (0x40000000002000000000000000000, 0x100000000000780100000000000000000000000000) :=
(br 101
(k 8 29 0x438711be1cc548990da1bc12e6499e1dc7183c8e31823243b8a730c3247f11a16a5684b9b6132284d70b50f61d4448d51ae4a82f46f9861f46d8d708b12e35cad11a254b30650a61dc4a8a10e61c4318a311a2b46a8db1524e86d8891be33c468d715a38c1bc6f94e558304c31b62ac288e311a37c2647f0c113a548751aa35c830548b52ac3d8c308321c398950e2264718bd0ab29c2d45e8ab3046b936166304488a70c61d43b8598d72ac4a8e333436c668e314e28c5e8d723c1925587513a2f4328711423344d86090623cbf0ab14e1ec5188f1ae2cc4689531c1cc2288f0fe19c5e8e317e12c4a8b319a33c5485094e15221c719860b32448b18e264b709b1822b46b88f10631c3b8bf1aa33cbb)
closed_73_49)

set_option maxHeartbeats 8000000 in
private theorem closed_73_51 : ClosedState 73 238 (0x40000000002000000000000000000, 0x100000000000780000000000000000000000000000) :=
(br 104
(k 7 27 0x708384bb1162ccd715226c6f8b51221d4354790b11aa468a113e3646e811626c85374328d50f22ec6c8af16a1ba368599221c43d8a10fe27c6f96e176184488d916a27c6a9821ba2ccc70b928c13a598d70f23042686f0c12344a8731c228c578c730c37c31caf11a2d4508751520fa6a8b11666485b88918231c6a8dd14221c478d716228ca70c31921bc448df0f626c478c114e31ccb)
closed_73_50)

set_option maxHeartbeats 8000000 in
private theorem closed_73_52 : ClosedState 73 238 (0x20000000002000000000000000000, 0x1000000000007c0038100000000000000000000000) :=
(br 98
(k 6 17 0x4e9b25b86c8d328c3643f88f12e2143c9820d31c2518c10c62cc4b9162c4568608a31562dc7090e16a4d8384d927c30425c5911a17e35c9d09e22c588d10d927c5686c95626c598dd2945e8c3)
(k 8 23 0x2b40af2444a8a33443d8ad1b21aa5388b12e33cb51b635c33c478691c221c2a8dd0d92bc4f8971b65986c89f06e9462b4a71b62bc4186c9561566f89d14a5f8518ad16621c578db2c409f35c6e9be3642c46c89f1be374d30d31361e46e94e1ae1c4364ad102374ab0578ad3446a8d90ca26c870d71aa518cf05a9a6708568ab0f21ec288a31a621c678e11fc3645a8cf26413a2d4d90f620c268cf0d22346e97e1ba3544e8d125c1aa6c9665b84e8cf0c6354254af1022142bc831a215e4789b1c213a2443c8870c62144d8d91aa3444185f92e5b85a8a51061d4688b7136354a70871b6588488db2cc3445a8cf14e204598b12b46f98219e0e6174508950911bc2c87b14a1563f88f1321562645090e112284468d12b43545788f20c678a337c4f8b11ba384bd06895e2745b88f166284538cf0990d225c678650be2544088713e3745785a97e2dcdf11236cc3))

set_option maxHeartbeats 8000000 in
private theorem closed_73_53 : ClosedState 73 238 (0x20000000002000000000000000000, 0x1000000000007c0038000000000000000000000000) :=
(br 92
(k 4 8 0x2544387f17e16e22c6a9a627c568bd)
closed_73_52)

set_option maxHeartbeats 8000000 in
private theorem closed_73_54 : ClosedState 73 238 (0x20000000002000000000000000000, 0x1000000000007c0030000000000000000000000000) :=
(br 99
(k 6 18 0x294408d318a2d45c89905c8c53046f8d92fc2946194e17e4688313e2bc678688a119e29ca30d11723145a96e0f61c44f8b90b52dc628a319e5e8db)
closed_73_53)

set_option maxHeartbeats 8000000 in
private theorem closed_73_55 : ClosedState 73 238 (0x20000000002000000000000000000, 0x1000000000007c0020000000000000000000000000) :=
(br 100
(k 6 14 0xb50b72b43688d1b6354d90b717e6386c8c710e1349b0870da22c5687516a11c6d8c33042fc638b118a3546b8ab23c2b45b8bf14e314558771ae678284c719e2fc6b97a16e22c9f)
closed_73_54)

set_option maxHeartbeats 8000000 in
private theorem closed_73_56 : ClosedState 73 238 (0x20000000002000000000000000000, 0x1000000000007c0000000000000000000000000000) :=
(br 101
(k 6 20 0x374df0ea31c6984f89b182254374608d128c418c329437c3686718e34c8b12e36c2944886714e25c6e91a2c427c5e8b11ba30cc50670f21fc468d114e1d44b8c5162558b703f9822444f8b71a65c8d50a72b42f4c9)
closed_73_55)

set_option maxHeartbeats 8000000 in
private theorem closed_73_57 : ClosedState 73 238 (0x8000000002000000000000000000, 0x1000000000007e4202280000000000000000000000) :=
(br 87
(k 6 19 0x264518c91aa18c538558d522cd119e314344678e126c4681f44b9925686495217e20c548630da28c568a718a4a85389d0aa214688e10c92942989515628c549b617a314b30c50e11a2458331aa4f8d9)
(k 8 20 0x13a354a119a35c22c6d8831361243e8cd196638890d11ae19a36ccb122558688c71121546689519633c384ab0cb2144c8db2d43846d859112204364ab1421c4658658cd29c4c86692e35c35cc70cd22cb30cb0294cb1c22d4518f6264638cd28432c6b9560e1112658d51ae4a8488851ae1244c8d511e29cd12f418e354a31b62146b8871363346c86c8851ae1b2638cd14a32c1e4bd2ac32c648d912e1343d8d10fa28c6394e1b65a8b32fc2fc6d88b12a1ec638cd1ae045996364c919a25c3d8db0db26c5f87729426cb30a519a2cc3d89518e2145a99e19235c5487b166344bd31413a6786d9562846884e89b27c4688b0cf28c344a71ae0fe2542488d106164558d719e528508d71b2598648a515635cbf0d12f4ad))

set_option maxHeartbeats 8000000 in
private theorem closed_73_58 : ClosedState 73 238 (0x8000000002000000000000000000, 0x1000000000007e4202080000000000000000000000) :=
(br 93
(k 6 14 0x1ae2f88b04a8be12a458a51ae314af0d12b41ec628571361a4344638db18a24459916508708a5166254628d527c10e688a51aa2a4388c715a284678db2ac1923845f1425a8a3)
closed_73_57)

set_option maxHeartbeats 8000000 in
private theorem closed_73_59 : ClosedState 73 238 (0x8000000002000000000000000000, 0x1000000000007e4200080000000000000000000000) :=
(br 97
(k 7 21 0xdb19625c668d50d918a20c428cb18e1843f88d19a598658d519236cb508519231c3087f16a3349919e09119e194c511a0c93145993a1e4668d51ae548264c51b631c6a92a14622c168cd07f15225c6792231cbd0cd1aa3644687b1361bc4a8b519636c6497e059906628bd11a35c5086f17e36c6495a0c91aa4087117e36c6c95e17a2645488d12a26c5a8ad19e354bb)
closed_73_58)

set_option maxHeartbeats 8000000 in
private theorem closed_73_60 : ClosedState 73 238 (0x8000000002000000000000000000, 0x1000000000007e4000080000000000000000000000) :=
(br 105
(k 6 17 0x2f86295e33c6a8bb1361aa4586b8db21433ccd08118633cad0e127c3147094217a28c478691221e44b88b1322fc6a94a15a344a70d714e334678db1aa5586b8a308a1ac348411361dc3c89110221c558d114e2fccb)
closed_73_59)

set_option maxHeartbeats 8000000 in
private theorem closed_73_61 : ClosedState 73 238 (0x8000000002000000000000000000, 0x1000000000007e0000080000000000000000000000) :=
(br 110
(k 5 19 0xcb1b2558590f223c3f8911a6132618851aa29432cc51122a45684f899186598af)
closed_73_60)

set_option maxHeartbeats 8000000 in
private theorem closed_73_62 : ClosedState 73 238 (0x8000000002000000000000000000, 0x1000000000007e0000000000000000000000000000) :=
(br 91
(k 7 22 0xdd29c3f88907095628c5497a2b43748b070956374bb0ad1522ecc913e1ba27c5a8a31cc4b87099e1ae384af0d119e2b46b8611762d44f8dd26c4e82743e8973246898a18a374c303687319a6b8891a220c2d8970ba194558ad14e33cd90d91a235c618d318a5f86b8330b6134558ad0ca2146788b0aa25c628bf1123845e9661a2324c7)
closed_73_61)

set_option maxHeartbeats 8000000 in
private theorem closed_73_63 : ClosedState 73 238 (0x2000000000000000000, 0x1000000000007e0000000000000000000000000000) :=
(br 111
closed_73_62
(k 8 27 0xa5314288810da25c548d128c65836c3d877102518cb1a261836ca32d432c4188b132224698b50ca1a4588d113e2a4578dd2ec19a29ca31966486588d1a22c45a8bb15e3746b9562cc13a6c9720c51ba29ccb2f434c4f86d17a2546888f1ae36c448af19219633cbb1562c4598b92fc4d82fcc50cb13a4f8d919e1761cc668a31ba4b8678d31b25286688311e2946e95e1ba5486e8bf2ac2fc5587b1362946c8a9146374b904b98a374b318610a2a46c8b31861d4c90c32d42bc528ab12e1643e8dd1622d4bd3042fc3645493e1fc1b24a8bf2cc4e88f0d32942a45e90e2c434cb51563446b9aa0cf34c23c4099a19a4b8a30bf1ba27cc10cd2ac1a6354cf196548698cd18a374b11ae1ae2ac608cf16a374bb05d98229c6293617626c3a85912219c6e8c11523542ec9718a5e86e8a91a635c478811462d46195e2cc2fcb92dce1))

set_option maxHeartbeats 8000000 in
private theorem closed_73 : ClosedState 73 238 (0x2000000000000000000, 0x100000000000000000000000000000000000000000) :=
(br 118
closed_73_12
(br 117
(br 113
(k 7 27 0x16a5b88f14e31c6b8a10753046188315e16a2bc9d1be3443445093e18a2d49b09d1423f8608d71be5284f8df2cc37c5b8d91ae48835c4198a3445a8a70ea384ab0559ae2944b89f14e2d46397209f18e5b86d1163444b8a51821bcc909f1822bcb10df18e33c458b11562e4708c918a27cbd0c917a154628831b22d42e4ab18228c3445e92213e508628df2943246c8b51be448b12b42dc638df14225c3b88f04a1d4538c31a62c4cb)
closed_73_22)
(br 116
closed_73_34
(br 115
closed_73_44
(br 114
closed_73_51
(br 113
closed_73_56
closed_73_63))))))
end Case73
namespace Case74
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 74 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 74 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 74 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 74 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 74 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_74_0 : ClosedState 74 238 (0x400000000004000000000000000000, 0x80000000000051050000000000000000000000000) :=
(br 92
(k 6 22 0xb532c458a11aa30c5588117a314518628a31aa2c49115a3a4df0af11630c6789b31c37c5a8cf17e1d4718af2742bca91a22cc6d8e7)
(k 8 22 0x6f8771ce2bc0ab37cd52841c66f8d32a44682bcd32944f8b330c6b86f96e1ba36c3b8af15615a3c8b713629434ca914227c7397e1a62b4598e914e2ac4f8af1ce374bb0df11e35c6e89f0ae234408b31560e934c6f88111635caf14e1a62cc6e8e32ecc50628d713a6f99613e15a3a8851ae2ac588a10d314a2b4628d71466f82acd3186374488b31061e47195e26c538b71ce3a4bd19e3441d22cc4c8bf2141a2518e92bc7382c4e710e35c748b31322bccb1be19637c408af1323446b91e1a62c44489b1861f4358bb1be2ac598d7152528518e716230c5688311a2a4748df2dc32c6f8dd132186248b72f43a4cf31c37c738ad13e1fc37c5698617630c7191a1ba27c738c32fc67839c4911630c6799613234c870d31be628234518a71242f8bd18a374e90bd18622c3f8d70ee2fc658e719e5086e88d1623a42b82713637c6188714233c6b95236cb5))

set_option maxHeartbeats 8000000 in
private theorem closed_74_1 : ClosedState 74 238 (0x400000000004000000000000000000, 0x80000000000051040000000000000000000000000) :=
(br 100
(k 2 2 0x2b4d3)
closed_74_0)

set_option maxHeartbeats 8000000 in
private theorem closed_74_2 : ClosedState 74 238 (0x400000000004000000000000000000, 0x80000000000051000000000000000000000000000) :=
(br 102
(k 8 27 0x748df186448e710a3541aa578bd2843a4990e91a6478a309b1b637c698a32a41be698f61f43685088110a2445e89f1a65983d8d516619c6f8e71325b86886b1d22dc5e8e71a64e87388f13237c5e98e18634c508d51be538598d31423544e8df2fc354748c70f60f64086b0e923c4c8df1a228c5f874936154739721b62843c8d33142e40584918a1944f8911a61a6408bd1ce36cb50e913e344638e71861d25b85998a2d4bb02847b1862285f056224274910ea1c45b89909d23c5c89f0f239c2dc9b0b32a45a8bd1a6648e3)
closed_74_1)

set_option maxHeartbeats 8000000 in
private theorem closed_74_3 : ClosedState 74 238 (0x400000000004000000000000000000, 0x80000000000050000000000000000000000000000) :=
(br 108
(k 7 22 0x2644e99a374688cb0c7132558558b31aa1f44f8dd1725286e9622b413e2c4b919e2ac4c8711a237c408651aa3348d0679662c4a105888b11e11cad1d221c508ab34c284588bd1ba28c458ab19e5381ecd315626c668dd2ec2846788d1462ec6e8b11be54834cad1aa6486e8cf0cf21c508b9102324568cd1525a8e7)
closed_74_2)

set_option maxHeartbeats 8000000 in
private theorem closed_74_4 : ClosedState 74 238 (0x400000000004000000000000000000, 0x80000000000040000000000000000000000000000) :=
(br 112
(k 5 17 0x29c5a8c9364668bf0d92141926c8cd22c588a50ad0ea214cf0d919a548d11b62dc6b8dd)
closed_74_3)

set_option maxHeartbeats 8000000 in
private theorem closed_74_5 : ClosedState 74 238 (0x400000000004000000000000000000, 0x80000000000000000000000000000000000000000) :=
(br 114
(k 7 25 0x689ae30c5587b1be2142e44c8d11c22887f0d91a2384890ab274548658d919e2a4638f2354384bf19a1563448d0bf1c22bc5589d196354b70ab0ee2fc3d8a919a33c6c9421a23845f8a919e628c90a11ae3444e89b16630c6497616e14c468df1922ec6b89b1b2588428d919633c618df1aa568658bb186224378b11b226c558c50a2324b5)
closed_74_4)

set_option maxHeartbeats 8000000 in
private theorem closed_74_6 : ClosedState 74 238 (0x200000000004000000000000000000, 0x800000000004302d51c0000000000000000000000) :=
(br 95
(k 6 20 0x1b63744186f2c4558bd0df264264e71a21be2247909d1522c47d0dd1ce36c689021ba5d89f0dd13e5184f8bb15231c6d8e72842f46e88914e36c6f8730da2ec588a1294598d7)
(k 8 23 0x354d11b2374bb0de214344374a70d11fc4f83f8fa21c398d906e8ab344910df32c4197a1967383547484b99620c32cdf15e5e8891ae4686887397a0cc378dd0d932c354ab2640ab3444c97a2244e8d719639cad02a8df0de25c558991063644e8691ce5e91615e39c3a4a71223644288736c2845e86910a2b4418e913224c1ce21c578df32c8b0d91be1ce5e94e3546d96209f2f4298771b61ba5386f9022ac578891ae3a43745e8e70b21cc0e8db0e227c6b8e92b4488748dd2ec6898e1023740f224caf14e3a4738bb1b2244418a11be5e8d71621be35c6898e528688e91561dc488a51b63746b8c72a41422241988312e3f8a30c6154748e70d71aa4c86589f06628c7491a2a429c428973743745e94a1d2374c715636cb3))

set_option maxHeartbeats 8000000 in
private theorem closed_74_7 : ClosedState 74 238 (0x200000000004000000000000000000, 0x800000000004302c51c0000000000000000000000) :=
(br 100
(k 5 15 0x2a4354688a50be28c6b95a2f435c7d0d12fc35c6893a2ec5889f0ad13222c688db18e3a48d)
closed_74_6)

set_option maxHeartbeats 8000000 in
private theorem closed_74_8 : ClosedState 74 238 (0x200000000004000000000000000000, 0x800000000004302c5180000000000000000000000) :=
(br 90
(k 6 17 0x35c4884f8e72cc4486f95631c32c8b0d923437c498e929c5486f8e934439c558df17a2843086b1b24c8538dd11635ca30c71b2374418931be344ad0d1196428538a315235c738b31125f8db)
closed_74_7)

set_option maxHeartbeats 8000000 in
private theorem closed_74_9 : ClosedState 74 238 (0x200000000004000000000000000000, 0x800000000004302c4180000000000000000000000) :=
(br 96
(k 7 19 0x3b8d70dd1ae39c5a8991a2284bf0c911a3446d93e17a3746b8f20b127c689021ae518e90bf13e344738931121ae588811965784f8db0fa3245e84f93a2a436cbf2cc39c6889f35417a658810f21c4688e91663541cc5993e1ce6b86a94613e1c46896a5386486311a35c588771aa3a435ca7152528df)
closed_74_8)

set_option maxHeartbeats 8000000 in
private theorem closed_74_10 : ClosedState 74 238 (0x200000000004000000000000000000, 0x80000000000430284180000000000000000000000) :=
(br 102
(k 6 18 0xbb0f22ac4185d91a1764c89311232456829c672d46e82747d0c62d42a8ab1923a446849912598db0a71ba2ac688db28c264468d11b6374749821ba2b45a8890e62cc6497e11a224498d91b62eca5)
closed_74_9)

set_option maxHeartbeats 8000000 in
private theorem closed_74_11 : ClosedState 74 238 (0x200000000004000000000000000000, 0x80000000000430204180000000000000000000000) :=
(br 103
(k 7 25 0xbd1c42087506625c348e715e1fc418df0c62246b8d90518a735c35c9f106264438cd1b65a85e8891be1a44b8e71063645a91a12e2042f8db14e1a429c8910a27cb10cd1be5d84c8a30c6224348791765f83b8bd0c61c46b86911a224588bb1ce37ca50b51ae558c70bf1961a41b89912e29c6f8b51b22ac6388d0be35ca9)
closed_74_10)

set_option maxHeartbeats 8000000 in
private theorem closed_74_12 : ClosedState 74 238 (0x200000000004000000000000000000, 0x80000000000430204100000000000000000000000) :=
(br 91
(k 7 18 0x36c7485499635c568750d724c73866976176648658690de16c6f8751762845f8a71b64f8c708d12e29c6d8c71ae264508a92cc528af0bf10228c4686d8a7294598b519224c738df3041a4738610a61bc5388715622c66829c9d1822a46496625c5085994a2bcd5)
closed_74_11)

set_option maxHeartbeats 8000000 in
private theorem closed_74_13 : ClosedState 74 238 (0x200000000004000000000000000000, 0x80000000000430204000000000000000000000000) :=
(br 92
(k 7 25 0x17a1be678910ea2b46b8bb14636c6c8cd0cb1be3e8851d205b2bc678e71be2ec990d919a33c6f95613264837cb117a3a46d8c910a6383d8ad24c33c668df1ce3244f8db2d42f4648c71ce688678d72a40a61bc458e9274638cf12e08a428ab0c2264348cd0da39c6d8a31be5b86b8d91ce324178d11b628c5b8df29439c4987b19a19e5b8a51d21ae518d10fa37cc1)
closed_74_12)

set_option maxHeartbeats 8000000 in
private theorem closed_74_14 : ClosedState 74 238 (0x200000000004000000000000000000, 0x80000000000430200000000000000000000000000) :=
(br 98
(k 8 21 0x6a86a9761ba02cab06897a354a30df1aa6b86b8d91aa21c2c9161ae6386a96e0d13a46c8bb1aa2745b8d729c1ac288278d217c7486c97a18c638dd1063448d0d51d22ac6b9521aa374498ab106244438b718e224b30e9166374b50bb1661f42988d12e3445e9921ae37c4185311a3a4649721d224c6e8a71522cc418c92c428c748dd16620c5c8d11be60824c5186935c4185e91a18228c330a619c5a8a71522c46399e11a3a4318bb1720846c8571ba344cd)
closed_74_13)

set_option maxHeartbeats 8000000 in
private theorem closed_74_15 : ClosedState 74 238 (0x100000000004000000000000000000, 0x80000000000606881704400000000000000000000) :=
(br 89
(k 6 19 0x638b108a23c328e50a639c39c638710ba2444e96a1361365b8530de2c47391a264618728cd10e25c4e8e71b2578669aa19a2345789d16e508658c90ce1544b8ab1322845b8891ce354a71c61423645a8af1aa518e1)
(k 8 22 0x18a2485f1a23940ab2bc4919a19a499961ca17c17cc71b2408728b50770fa3946998e194990638e52c42f8711a62646885489d1ca3444795619a2c4738d10f2408448d126cb70b511e2dc738c71a21ca4498616239c698548d311e638870e52dc34cc51863a81b4c51b211e6685f1862a41ccb50fa1fc3d8668588d33143487d15230c1fc6196a6385589915214c4087b0ea34c578c339c8d0d11ce314e10d312e364384c71121dc3d89128c11e578851521a64e85f12228c7081a65898e2a44685f1c2344b7186061962384c71a27394219a13a2acc709b23430ca30cd1ca509921a6364588e71a2394d50658af1861923e8990af21430c579022a46a9ca718314739a6364364ab16e1a6638c90cb1a63845b96a38ca7))

set_option maxHeartbeats 8000000 in
private theorem closed_74_16 : ClosedState 74 238 (0x100000000004000000000000000000, 0x80000000000606881504400000000000000000000) :=
(br 93
(k 6 19 0x6899230c1dc871961ca30c6896e29c6984f0fe19a354990a11c6394af1ce2a439c669b219a1dc578a916e39c9308914e39cab0690ea2ac618990fa1fc5398e19229c738991aa274b3)
closed_74_15)

set_option maxHeartbeats 8000000 in
private theorem closed_74_17 : ClosedState 74 238 (0x100000000004000000000000000000, 0x80000000000606881504000000000000000000000) :=
(br 82
(k 6 24 0xc50e71965386996e25c3145f0d30d2204488790be1cc5088304a09c3d8751123544b8d93342dca319238c284688a31122643f88f162728334d51ca30c538b72cc3545b8a91ce394bb)
closed_74_16)

set_option maxHeartbeats 8000000 in
private theorem closed_74_18 : ClosedState 74 238 (0x100000000004000000000000000000, 0x80000000000606881500000000000000000000000) :=
(br 86
(k 6 18 0x16630c3b8e71521ec7186889915230c7297629c2ec4489d10e15c428771ca23434c9b14e25c718d92bc3845388d1a238c6196a152264728cd16a1ec5d8d914e63831c7913a38cc9)
closed_74_17)

set_option maxHeartbeats 8000000 in
private theorem closed_74_19 : ClosedState 74 238 (0x100000000004000000000000000000, 0x80000000000606881400000000000000000000000) :=
(br 92
(k 6 21 0x1366a86f0fa21c4e8b11ca38c658c90e526439c7191a1ca5a86a88d13239cb30d31522ec7298e0b131c7298a156354a30e31ce2ec658c52943346388d1221dc718e71a62c42f8c509b28c528669525b8e1)
closed_74_18)

set_option maxHeartbeats 8000000 in
private theorem closed_74_20 : ClosedState 74 238 (0x100000000004000000000000000000, 0x80000000000606880400000000000000000000000) :=
(br 96
(k 6 17 0x2c4c31c23344984b94a324438a10e32e45a88d0e131c1bc708cd12e598708e5314192738b513628c6c88718a294598bb29c26c538c518e364af)
closed_74_19)

set_option maxHeartbeats 8000000 in
private theorem closed_74_21 : ClosedState 74 238 (0x100000000004000000000000000000, 0x80000000000606080400000000000000000000000) :=
(br 107
(k 6 16 0x308d12c46486c996204324830698c70be588c924c31c6889b12e28c538cb1923e8608c91a2508699320de2cc5a8992e45b8304d92946a8e3)
closed_74_20)

set_option maxHeartbeats 8000000 in
private theorem closed_74_22 : ClosedState 74 238 (0x100000000004000000000000000000, 0x80000000000606080000000000000000000000000) :=
(br 94
(k 6 23 0x6186a8ab364498e119a38c2244c87b0ba1cc338ab13a3443348f0cd1b25785595a24c6486696a38cbb0c119a508669961ae2ec6c88f1c232c668e31465282ec658ab0a21fc2388303e29470893334b70e31b25c8c5)
closed_74_21)

set_option maxHeartbeats 8000000 in
private theorem closed_74_23 : ClosedState 74 238 (0x100000000004000000000000000000, 0x80000000000606000000000000000000000000000) :=
(br 103
(k 7 23 0x588c7106324598b903784f0921fc4b99a3941762f4cd12e32caf0e52cc9b0b11723e88f07d294334638e50de2c45287d2dc162728388b131c5b87b2341ec658659422145d95218e2c44188f17a354c302bc9b0e22cc4e8ad12e668e51862944684d9521e43d91215e29450889186184548931aa518a70cd14a29c6487d1860fa2948d18e18e324a10c92745c98212e718d7)
closed_74_22)

set_option maxHeartbeats 8000000 in
private theorem closed_74_24 : ClosedState 74 238 (0x100000000004000000000000000000, 0x80000000000604000000000000000000000000000) :=
(br 109
(k 6 19 0xc91362f46b8c112228435ca914a1ae5186a92e38417a6c8d71a63546494e33c2a46095a1b234caf0d32dc718b3)
closed_74_23)

set_option maxHeartbeats 8000000 in
private theorem closed_74_25 : ClosedState 74 238 (0x100000000004000000000000000000, 0x80000000000600000000000000000000000000000) :=
(br 110
(k 6 20 0x598cb1b235c35cc10668e52cc508cb214528a91222242cc970509662a4a30cb2ac334508a911e244558d91825786c94e1b25e81f4429b21d44189915a32467986166334548e514629c7096a0fa6d8d5)
closed_74_24)

set_option maxHeartbeats 8000000 in
private theorem closed_74_26 : ClosedState 74 238 (0x80000000004000000000000000000, 0x80000000000702b00500000000000000000000000) :=
(br 89
(k 6 25 0xe50c931c31c610d6244428488e12244e8659621ca23c6e9861f44d872932196154368c31162747099e2044f8bf15e1c21627289f1325b8a10a11ba274678e120c1ba6597629c6a8e3)
(k 8 27 0x1562b42d4e10d519e588b71060b532c196588911aa5587096e4481ca6596a37c5f8d5264112264728d532c558dd2ec668af0e113a2c46e88b30c2c41e4448631021d4930fa1cc418bf0da2644f8cd15e1ec6a86e87d1865d8b71be60820cb117e2d42fcbb1221ec318cd1821c2619420cf16224cdf1822bc6186e8d51865d94e1822443488315a2741b8531622244b8d50bf3846e8658b11aa558af0c11be2ac6e976182508658b1182384c70cb1562c43b8bb18e619521ca24433c618e631c5b8e10cb1c22b4278df30437c638d51c2374a92943045687296232c6a8394cb18e284588dd1c22fca90cb1ca2849707299626c910549822844889b1c22046794e0a131c4f8e12dc1ca658b718e26c4f8e12d4c90658bf14e11e274850e129430ca107d13a32c5f90613a548bb0bb26429cad0b720423caf304e3))

set_option maxHeartbeats 8000000 in
private theorem closed_74_27 : ClosedState 74 238 (0x80000000004000000000000000000, 0x80000000000702b00400000000000000000000000) :=
(br 92
(k 6 16 0x26c588e516619a4e83c8cb0921cc6a8b124c3d86797e2bc1be4f81b14220c58877166394bb1c61763346a8df304136408b319e38c4e986182394708c916e38ca50b31ca2fc6187715e3345289112e38ca9)
closed_74_26)

set_option maxHeartbeats 8000000 in
private theorem closed_74_28 : ClosedState 74 238 (0x80000000004000000000000000000, 0x80000000000702b00000000000000000000000000) :=
(br 94
(k 6 21 0xcd3046f8891c26189f0df1aa18c58883112374bb0f6244354ab16e26c71837ca11c63846e94a1c65f8718c116e374990e112217c4b87913226c7195a1c238cc90df1c65c8b3)
closed_74_27)

set_option maxHeartbeats 8000000 in
private theorem closed_74_29 : ClosedState 74 238 (0x80000000004000000000000000000, 0x80000000000702900000000000000000000000000) :=
(br 105
(k 7 21 0xe326c2e4971161c65a8ab05b9761fc2486d10222c3c8df16a5085e8a51c62dc910b713e6484f90a08b0da1742088110a158931122ac358791be2446a94e1361d44b8c10823244695a1c625c258a10b21f435431172224488b51762bc528ab2a41066a8b716a116568ab14e1aa649660c914a5689f0e61f4558af0ee2cc4d8b5126638e5)
closed_74_28)

set_option maxHeartbeats 8000000 in
private theorem closed_74_30 : ClosedState 74 238 (0x80000000004000000000000000000, 0x80000000000700900000000000000000000000000) :=
(br 109
(k 6 20 0x6198e2bcad16e2646f8d51a61be538bf05898e2dc5f90a1ca5086e93a15a3747295216e354b30478b711a2bcd31ca5c86a8df24424455830cad31c468b114e3745f8b30e65e8e3)
closed_74_29)

set_option maxHeartbeats 8000000 in
private theorem closed_74_31 : ClosedState 74 238 (0x80000000004000000000000000000, 0x80000000000700800000000000000000000000000) :=
(br 104
(k 7 22 0x1ca31ccb1821964f88f10634c2fc728a111632423889136384a50a91ba2744294e2c46d8458db106244608e51922fcb70d32f432c5b87b14a2046e88b23432c5b8bf2643944f8bf1965c82e4cb1a617a538dd142244638a933432c5b8910ce2c4548dd1262fc4c88314a384ab04c96e3045286397e36c698a713a578d5)
closed_74_30)

set_option maxHeartbeats 8000000 in
private theorem closed_74_32 : ClosedState 74 238 (0x80000000004000000000000000000, 0x80000000000700000000000000000000000000000) :=
(br 107
(k 6 22 0x16e0ec408990fa1c4d31aa32c588588cb2ec4986587d12e234498d115e2042d8ab20c0c113e699a22c48f17e284528e31c233c6d8dd)
closed_74_31)

set_option maxHeartbeats 8000000 in
private theorem closed_74_33 : ClosedState 74 238 (0x40000000004000000000000000000, 0x80000000000784058820000000000000000000000) :=
(br 93
(k 6 15 0x6b95e274678ab14227c608509a21a21e4508df1565c85b8fa1623445c8e32d416a718d111a2b4c30cb1422bc688ab3142b46f88d10e27c558b9186354a5)
(k 8 22 0x4c86b12234414626cd71c66087b1be2c44586b9520e32e46f8d11522c4a10d51c236c6089b1f41366091a1b638cc509f1b65a86b826cb13443e8a31b62346c8c52bc1c25c89b1c62bc1aa709261c6354a31be3443448b06d98223c348af1c6344990d12a42848d0e11b65696e14636c458990fa354508c51362746f99e0a11ae2b43b8af12627c3a8810aa18c4d8d92e44e8b50b912633cb70b7314ab04b9c2304488890f637c718718972dc364b515216a1fc4482f0e22a4688510f64c88d1562b4578cf30c3541865588d15e5486a9121b25a8d70cf30433c5a8e3284688558a11ae4987195a0cf30c718a11ae4c83149111a354508930fe1d4458a9132344b732c2b43b88f1a22c43f8e11362a46d89f1be15a2645099e14637cb906599e2e46c8e10f6558458ad1b638c3a87b0fe1f46c8b9132344c30c1354a5))

set_option maxHeartbeats 8000000 in
private theorem closed_74_34 : ClosedState 74 238 (0x40000000004000000000000000000, 0x80000000000784058020000000000000000000000) :=
(br 95
(k 7 23 0x24c4b8709420ac478910b9142558e313a27c408388a30d237c9b0328970f2284e115622c1284b13a2447196e1c66285899e09b3045d8e31562dc318971be468498b111e18c6f8c508b2dc3d8cf1122747f0d711222c4d8c519e5a86099619637c4789d16a2e4388c51ae5486f87f1361c44887d16a2a4658c52bc2e4708971c62bc3b88d11232c314ab0b727c32ccf30c2843888115e27c32cc3122354a5)
closed_74_33)

set_option maxHeartbeats 8000000 in
private theorem closed_74_35 : ClosedState 74 238 (0x40000000004000000000000000000, 0x80000000000780058020000000000000000000000) :=
(br 110
(k 4 7 0x1be38c6b8bf0bf304568d1)
closed_74_34)

set_option maxHeartbeats 8000000 in
private theorem closed_74_36 : ClosedState 74 238 (0x40000000004000000000000000000, 0x80000000000780058000000000000000000000000) :=
(br 89
(k 7 20 0x3844e8d91c61d4c30c3304304428a91563e86d96a35c1ae498d92646e8618871ba35c3e99e0c31c235c932341c26c94608516a498cf18638c3989d1522444b8a32fc5285c8db12e3644288f17e5785a89b1ba33cbb03c98635c0b4528cf22c498ab0ea23c5b8bb146304cb)
closed_74_35)

set_option maxHeartbeats 8000000 in
private theorem closed_74_37 : ClosedState 74 238 (0x40000000004000000000000000000, 0x80000000000780050000000000000000000000000) :=
(br 99
(k 5 14 0xdd16228435cbb16e162558508ab2942dccb0dd2cc3448f0b11762ac408c51123748d0dd2fc618e1)
closed_74_36)

set_option maxHeartbeats 8000000 in
private theorem closed_74_38 : ClosedState 74 238 (0x40000000004000000000000000000, 0x80000000000780040000000000000000000000000) :=
(br 100
(k 7 20 0x1960de468d51221ba3044888f10e24c719521765289f0ab38432c7189f1262ec528770a3234c308d05097e0bc1f8bb18a23ccb22c33c628c30be354708dd26430c528a91c26886288b1a25886889918230c7098e18616c708bf18e186428a313e116234971762c46e9660bf13a1944f8c728c6a97208b32c60899172384b5)
closed_74_37)

set_option maxHeartbeats 8000000 in
private theorem closed_74_39 : ClosedState 74 238 (0x40000000004000000000000000000, 0x80000000000780000000000000000000000000000) :=
(br 102
(k 7 24 0x5f8c119e36c3e8c318e17e3484f8a22942848d11216e32caf0e13540f2344cb1aa3846d8b70c6304a90db1c2478618cb12e204ad0e10ee23c3d8a119e1c2568891aa4c8dd0b70fe17c478cf17e224578ad10e27c6e9261c2374c90c91222ac4d8a51962345788f17e5982a44d9b62fc628d11925c8e3)
closed_74_38)

set_option maxHeartbeats 8000000 in
private theorem closed_74_40 : ClosedState 74 238 (0x20000000004000000000000000000, 0x800000000007c0020200000000000000000000000) :=
(br 92
(k 6 23 0x34caf1422f42bcbf1320af1aa6f8d322c184930df1a64e8344b71621cc0b8990d324c2984b0ce2b435c811aa4282444f9be6185f8df15a608c51921925a86989117a2d4b30d51ae294a90b715e6d8e1)
(k 8 28 0x374df15a2746c835cd91a63444f9921be678e113211e384568811a215a354a71321ec6c8d31be6083b8b113a23c538d10931ae162429a62b42bcdf0af36cb706996e3746d8cf2cc34414e6882707e1e42c87b13628c45865112698d91ba16e568df0df33c33ca106790a2846c95219e4c86796636cb50d916e2346f89d09228c3646f96a1b22dcc90df28468828cd91be2dc608a10e61dc7094a5e82dc3886f10e27c6e84315e698ad1ae2f42c4df1b61162dcc90b50ee6797e1b6244588e116e1dc4d8a114e1844e8c911e0db2bcb50a52a4678418971aa2bc5f8cf13e26c548b737c449861aa146354d910226c42825ca32d4384528d120c438b109314213c3849708a234408631a21b44e89b1aa6082f4a31aa21c6096614635ca909710e294b719e30cc5))

set_option maxHeartbeats 8000000 in
private theorem closed_74_41 : ClosedState 74 238 (0x20000000004000000000000000000, 0x800000000007c0020000000000000000000000000) :=
(br 93
(k 6 18 0x698a709e2c4318991ae2b46f96e36434ca10c116a34cc50df17a4f86a89d16a3146489f1525c86b89d0c6224568df2fc2745e87112e2d45388918a618dd)
closed_74_40)

set_option maxHeartbeats 8000000 in
private theorem closed_74_42 : ClosedState 74 238 (0x20000000004000000000000000000, 0x800000000007c0000000000000000000000000000) :=
(br 101
(k 6 18 0xcf13e29c6895e30cdf1b231437cc10df2f45f86f8d916219c398d50df2f46792218a354368af2e42e4578bf1be374bb0d917a2ec4c8cf17e2e44895a1be3645688d132548b7)
closed_74_41)

set_option maxHeartbeats 8000000 in
private theorem closed_74_43 : ClosedState 74 238 (0x10000000004000000000000000000, 0x800000000007e0000160000000000000000000000) :=
(br 98
(k 6 18 0xa313a30c2743388d142264448791161c4369b2354364498cb0cb2444e8851ba6084f83b1aa5f88717a126588d1)
(k 8 30 0x19a344438d711a3546e826c518cb1aa20c448810a32ac19c99334478d72b46986d86b9b234c4788111a374488d113e64834c6b8c921433ca10d51ae4989f1965b86683909a1d435c891222b46a89f1921266797e12620c3a8a11b61dc5b88d0b62944f87f0ae23c4e86d92235c678419b2374b10cb1b6344348930d113a21c6a85914224c419be3246988d1361b66c89f0d91aa2443482911a1c42b8831363246885119636cad0488510be338791421dc4d89f1a213e6989319252834cdf1b25883449710a6e97a0528b726c478ad19622c6c99e0d717e324cf2a412c4f92e19e35c6a8d32746e86b8d915a1b24f88f106374b10cd16e5e8df30408f1b25e99a24c698811a22145187d0ee1aa3a85089f1465f89b0fe2445b8db1921aa2dc6d8cb17e4485b98217a3048313201a2143f8a3182568508ad17e4686096217e354ab0cd33cc3))

set_option maxHeartbeats 8000000 in
private theorem closed_74_44 : ClosedState 74 238 (0x10000000004000000000000000000, 0x800000000007e0000140000000000000000000000) :=
(br 89
(k 6 17 0x33cd90d92ac3c86997a1a6508dd0d932c34c6c8a10c61b4558dd1b615c971021b22f4a70d32746286c8d517e5186598612e274518cb15a3746285d1922fcc1)
closed_74_43)

set_option maxHeartbeats 8000000 in
private theorem closed_74_45 : ClosedState 74 238 (0x10000000004000000000000000000, 0x800000000007e0000100000000000000000000000) :=
(br 90
(k 5 19 0x6289d17a2c44c8d919230c6985b88b10a2644b86b0c615c4886517a37c568c3304548698a72cc6e8db)
closed_74_44)

set_option maxHeartbeats 8000000 in
private theorem closed_74_46 : ClosedState 74 238 (0x10000000004000000000000000000, 0x800000000007e0000000000000000000000000000) :=
(br 92
(k 7 27 0xdb0d615a5287d0db1fc2f86d90e2344786f1262fc364751321be688d714626c0bf37c8b2c4618b306c85106e17c2c84d11e234358d1162354378a137cbd18a0b133c518b318636c5e8c51ae4e82b46b99e3144189316628c6c9821b237c4e8b31b65a8c9)
closed_74_45)

set_option maxHeartbeats 8000000 in
private theorem closed_74_47 : ClosedState 74 238 (0x8000000004000000000000000000, 0x800000000007f0000180000000000000000000000) :=
(br 90
(k 6 19 0x3346b95624c198dd344618619422b46289f11a2a4678990bd1ba314288ab13e18c4c85f14e2a4b10d11ba5d8db)
(k 8 24 0x6e8d31aa1aa548850d52bcc50dd0d12bc668c510e164498a90d72244888b0fe6588d09b13a1843f8631a62146d8698a11ba628591223642845599619636c6991a294b10a50a92ac398344af0b60d4b114e234668910cd32cbf0ab0ab1ba658990d51643187f17e2343346a95208a25c6d8a113617c5f9626183644c8cd0a3204298830fa5587f11236c5f88f0f6234628b108b1462fc558cd2946198e08d16229c4e85b0e628c29859364418931862a4448af1ae2fcad0468d31ae6888114a32c628659222843549f1862b4518dd2ec2ac6986895e1ac618bf0e21a220c6289d1864986a9461fc28c5f8c31b25685791a116354990d11862b45f88d2c43543888315e30c628a32ec35cc70d112628c628c71ae6585d8d70ce1d44887f11a34ca10d71622844c8c712e28c6c94e14e3646887f12e1644499a1ae32c508a70e21a62acbb294bd0d91b629c5587f0d92b44e8a519615a334a90992eccf))

set_option maxHeartbeats 8000000 in
private theorem closed_74_48 : ClosedState 74 238 (0x8000000004000000000000000000, 0x800000000007f0000100000000000000000000000) :=
(br 91
(k 5 15 0xcd26c548a718e2145f8910519565e8d70a91b65089d16230c36cd3)
closed_74_47)

set_option maxHeartbeats 8000000 in
private theorem closed_74_49 : ClosedState 74 238 (0x8000000004000000000000000000, 0x800000000007f0000000000000000000000000000) :=
(br 92
(k 8 31 0x8b21c0e8290a21e4638a306e3342f8d92f42fcb70cb1fc3645d102284364c306897a32c2a83506234c3586d0fa15c508910b22dc6c9620d92f4418cd16e34c6891a1864f82dc589a2364af0451022bc2f8518f23346998a0ab2c43c8cd1061fc508c31b21564f9aa17a28c3f8d315a154328590b61ac508c30ce11634cc5264204458cd0cb2ac638b733c344b501f88119e1844f9aa21c638cb18a30c358a31422b45a97619e2b4488871a22ac5f8cd16e5485f8cb1621cc5086593e2b4678bb0d92a4a5)
closed_74_48)

set_option maxHeartbeats 8000000 in
private theorem closed_74_50 : ClosedState 74 238 (0x4000000000000000000, 0x800000000007f0000000000000000000000000000) :=
(br 111
closed_74_49
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed_74_51 : ClosedState 74 238 (0x4000000000000000000, 0x800000000007e0000000000000000000000000000) :=
(br 112
closed_74_46
closed_74_50)

set_option maxHeartbeats 8000000 in
private theorem closed_74 : ClosedState 74 238 (0x4000000000000000000, 0x80000000000000000000000000000000000000000) :=
(br 118
closed_74_5
(br 117
(br 113
(k 7 24 0x1bc648d71161dc588991c21c237cbf1a617e37c588d91723846994a13e37c458b913a32c7d0d717e26470902192344659121be28c578d733c2948d0df19634c678e11a24b86098a0a333c628911722b42b88d1c23243b8971a2364b50b518a34c4686f15e37c608cf14615e4b8bf1965b86f8b111a27c528d110e384698d71b2538568b71922844189114a364698c51ae5485e8d919227c5b85e98a29cbb0b517a2fc6b8b115e304b3)
(br 112
(k 7 22 0xab16a3049f0ba12620c5a8df21c668971a61b23347f1922fc2cc5f9122dc24c648bf1b2548990d91122dc244b30fe25c5f8a30bf2a44c8d329c3344b8a71aa1d4418c916a2346e98a16e3045488d13e32c6f88333c2a43b8cd19e2646f8bd1822b46c8c929433c4e85d17e2d44c8df15a294468a11ba588588b719228cb9)
(br 105
(k 8 29 0x4b9463a45c8e718224c448d50d11261fc208590e612c388c110222474899146354ad0971aa1bc459521aa324ab05e92e4281d4bd1aa3a4638db0fa39c5c8892bc6b8344738b91b6578ab19235c910e9152284568db12635c638c92c41aa1dc418d7314398c11223246d8d121c18a2488b1522842787f14a18c588c104521c558d70bd2446396618e354568931ae2bc6d96e1b635c588c70e21bc5b87d1a23249f04698a2a4598d115639c6086f16e1aa5189f1b6538688db1ba29cbf)
closed_74_14)))
(br 116
closed_74_25
(br 115
closed_74_32
(br 114
closed_74_39
(br 113
closed_74_42
closed_74_51))))))
end Case74
namespace Case75
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 75 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 75 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 75 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 75 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 75 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_75_0 : ClosedState 75 238 (0x400000000008000000000000000000, 0x40000000000050950548800000000000000000000) :=
(br 98
(k 6 17 0x36cd31ce38c1ce608d31e44986586f1ce374678b72841c6609622042ac890e3176478719aa37c18221c5889119e6994613e28c679520cb34c558e72cc37c6a8b310a374bf)
(k 8 26 0x6c94a37419636c5287511e18c4d8d52ac3a4288dd1aa518830408cf32c9f1be6086a89f1b626c6c95207531c2d8e91aa1a66588b13e1d2374a512636c6f95a1ce3747187398227c518a91b637cb70738d5136608d908f31cb10ab1021a62ac8b13e20c748930c1374b30c10ee2c4738a318e2ac6e9760cf1061dc6d95a0ba0c41287d0b61844e88b15221c418751ce608731123746a85d86719e2243689313a3745496e37c2944989d1be36c5b8d532c4086f8d91a6204658bb12659834cbb2c4a102c8d311a31cd90d61ec6d889136374528e30df1d231c2e89f1b226c448dd2c416226cd92a42c46d87b0a218c5287711a32c810678471161742c8b1364698a519638ca10a91b6274258c71a62344f8e31ba2047496608d18e32c6d95a2c46e97628cbf))

set_option maxHeartbeats 8000000 in
private theorem closed_75_1 : ClosedState 75 238 (0x400000000008000000000000000000, 0x40000000000050950548000000000000000000000) :=
(br 83
(k 6 22 0x34c6789d15a1ec348d90ce234518e30da2fc6f8831b61826a86096624c2cc6d8bb284284558c7122588678d517e374c5)
closed_75_0)

set_option maxHeartbeats 8000000 in
private theorem closed_75_2 : ClosedState 75 238 (0x400000000008000000000000000000, 0x40000000000050950508000000000000000000000) :=
(br 90
(k 6 16 0xc71ba364748bb0e71566586e90633c1944d88d1aa2ac588e7122438498cf1ba39cad0c11b25185289b1ba38cbf0d92a41466098a1b24f8db)
closed_75_1)

set_option maxHeartbeats 8000000 in
private theorem closed_75_3 : ClosedState 75 238 (0x400000000008000000000000000000, 0x40000000000050940508000000000000000000000) :=
(br 100
(k 7 20 0x11626c608dd1c616e1546299e1dc738428e7162698698df27c2c46e8710ee204628e32fc2dc1285b0da374628b11be4786f86d0d61bc5889118a5386c8cf1ba5d86988d0d63144888511e11c4089f1763045f8dd0da224b31d21b234c60956182364b5)
closed_75_2)

set_option maxHeartbeats 8000000 in
private theorem closed_75_4 : ClosedState 75 238 (0x400000000008000000000000000000, 0x40000000000050940500000000000000000000000) :=
(br 87
(k 7 22 0x3a4c91aa2fc5d88b0ca27c718dd0c21aa38ca10f236c3a4408750ca1dc738e31b62344f8df3043a46f8bf11a24c718d3224304508bf0ee234738d50c26286e8911362743c8610ea2346a8df1c636cab0df13a3a46a9961a63046a8df1b623ca50c91d220c7189101a5a8d9)
closed_75_3)

set_option maxHeartbeats 8000000 in
private theorem closed_75_5 : ClosedState 75 238 (0x400000000008000000000000000000, 0x40000000000050940400000000000000000000000) :=
(br 92
(k 7 27 0x13a4389f04f97e3a48b1521840ca3a4bf13e154378d61fc39822cbf1ec3a481055244608358e926c2fc7499e18e3c8608d519e3a4ab0749b2354718c1156244a70559b23a46388713638cb111e1b237ca30df314244679421d2284b31921be244648d92bc32ce7)
closed_75_4)

set_option maxHeartbeats 8000000 in
private theorem closed_75_6 : ClosedState 75 238 (0x400000000008000000000000000000, 0x40000000000050940000000000000000000000000) :=
(br 94
(k 7 25 0x4d8dd1d21b25b86d10a1a6304408650e6294748f61d24f8748d928c3248718a0da314518fe37c3249307519213c4f86d12637c748c52ac374608610f226c748d92bc3a45593a1b234c6288f0c5204314670d32842b4e7126274b30d92e423c508449be1fc5b8e919e6584d8608d928c4786985915a3e8770da2145283e956204448931962746f8b931c3246f8d918e2b44d8e710a314a709b172284738dd2c4146608cb1d2364b5)
closed_75_5)

set_option maxHeartbeats 8000000 in
private theorem closed_75_7 : ClosedState 75 238 (0x400000000008000000000000000000, 0x40000000000050900000000000000000000000000) :=
(br 102
(k 7 21 0x2a4518c90e91aa14e6083046f27432966182738508c914e1ec2e49b1521d4738932bc1c45091e15e5a85a8e711a27c5997615e1dc5d87b1262344f8a91366d8304bb14629c4989f172588304bd15e2144e8450e239c3d8d50bd0e23a48f16211e5d89317e5b8608b711e1bc3c8b51ce628c704b0f20b42c86b0ea2d42387311e2bc468bd09b2dc4f89118a31ca50c916e2fc5e8b11d26f8e3)
closed_75_6)

set_option maxHeartbeats 8000000 in
private theorem closed_75_8 : ClosedState 75 238 (0x400000000008000000000000000000, 0x40000000000050100000000000000000000000000) :=
(br 107
(k 6 24 0x448ab3243287f136374748c70ad2445088d14639c668648cd2c42046e8a31622ac7493e18e334b50cd2e43a4a50e70f2274308a514232c5a8b919a578568cb2ec678db)
closed_75_7)

set_option maxHeartbeats 8000000 in
private theorem closed_75_9 : ClosedState 75 238 (0x400000000008000000000000000000, 0x40000000000040100000000000000000000000000) :=
(br 112
(k 7 20 0x15a174428630e23a44e8b316e17e16e448830fe2745099a1d226c2286913a2fc5983a4c11fc568569065d82b4cb17a6c86d8bf2d41b6294388a1334568cb19e2ec6c85d9022cc5a91e1b25c87494e17627c5e8b51721b46d9560f623c5b8ab1723646d94616e6e8d7)
closed_75_8)

set_option maxHeartbeats 8000000 in
private theorem closed_75_10 : ClosedState 75 238 (0x200000000008000000000000000000, 0x40000000000420114708000000000000000000000) :=
(br 88
(k 6 14 0x37c5089b1523643c86f8dd28c3a46e9aa1661543c8c71a66b8368dd24c3a46a8dd1b62cc6f93e06737c6a9ce1d224c6c8dd1ce354ad079186264cd)
(k 8 24 0x11634c4c99621473835cb533c3a44f8a92cc6d82dc991522d4d907499e36c5b8df1ce34c6a8f61fc32c2cca90fe37c6d8d724c196678b70f234c748d528c35c598b71ce33c4785b87928c3f86d1be34c6d94209f3a45186b99e36c739060d51d22545487f31c738931ae28c6f8db2b436c5987f0569aa498590ce0b331c5a9063a4478d93742846d8598e91f42d48f1461d25487f11a33c28c748df32c739860b52cc678ab1ba16a2cc439521fc4d8ad38419e364468db2d436ca91561fc698e11ba37c2a44a8cb354618e729c2b4748a30fa32c2a8d31c208a36ccf0db254364d71be1fc3744c8e131c3a4708db1865397e16633c388e91562044d8b71ce2646e88d1b60d615c3a8a719627c408cf1d21b4498991e45699a16a36c6e8a91262b46a85f8ad31c2a46398617e31c4a8db29c11e29cc33642d4568c735ca5))

set_option maxHeartbeats 8000000 in
private theorem closed_75_11 : ClosedState 75 238 (0x200000000008000000000000000000, 0x40000000000420114508000000000000000000000) :=
(br 93
(k 5 18 0x33c508b116635c4d8db0d52b4558e716e12a39c6a8ad1422ac618930db1d2384b71e4308370fe31c668dd)
closed_75_10)

set_option maxHeartbeats 8000000 in
private theorem closed_75_12 : ClosedState 75 238 (0x200000000008000000000000000000, 0x40000000000420114108000000000000000000000) :=
(br 94
(k 7 22 0xcf2642f8c71be35417e698df1d2568698c71d2264cb0cb1d23546e899162294438ad1be548e11b21ba32c8d0374a334c7f0dd18e2a46c8cb0bf264468a31aa2c4a7037c8b31c1386f15227c6a8a716a264e708b0c61bc338a714a1a46c8bf1c23a49b0d31b21fc6f86e92626cb30cf1d232c4f8a70658cf2347906e184708dd18e1fcbb0cb14e2cc3847917626c3f99a1aa3a43a45d94e1c22cc539b21b229c9b1be2a4ab)
closed_75_11)

set_option maxHeartbeats 8000000 in
private theorem closed_75_13 : ClosedState 75 238 (0x200000000008000000000000000000, 0x40000000000420114100000000000000000000000) :=
(br 87
(k 6 16 0x3a8d7186354538930e1294254308db2dc29ce719e26c3a46e8d71261e44f8bb1aa588ab0539aa3a44c88d11621c3a8e11be2fc4d8ab19e5e8d9)
closed_75_12)

set_option maxHeartbeats 8000000 in
private theorem closed_75_14 : ClosedState 75 238 (0x200000000008000000000000000000, 0x40000000000420114000000000000000000000000) :=
(br 92
(k 7 21 0xcb1ce37c698ad0fe31c508950ad1ce384b70e91962d4568e71c2498c30951be518679121be33cab0cf1d21c4558e71462d46f87f11230c9f07918e34c5389915a6b8678e913634c2e89513e39cb10e712a31cbb06593e2c4538bb0da66837c6589933c558210b22b4708bd16224c5088f16e364af)
closed_75_13)

set_option maxHeartbeats 8000000 in
private theorem closed_75_15 : ClosedState 75 238 (0x200000000008000000000000000000, 0x40000000000420110000000000000000000000000) :=
(br 98
(k 7 22 0x2048d14a254238891422a42e8c71ba384d51be0791122a4d51be31c528e10d530c870af17637c448e10b224c548d90932acad0df1862cc478c711a20c5689319e588b90528d333c6c8b31762ac438e11be354a30ad19e374b50ad11e1646c85b1562946188d18e24c6f8b319e28c3f8b91ba5b85b8a11ce30c538b10ea1dc568bb1721b4cd)
closed_75_14)

set_option maxHeartbeats 8000000 in
private theorem closed_75_16 : ClosedState 75 238 (0x200000000008000000000000000000, 0x40000000000420100000000000000000000000000) :=
(br 100
(k 7 27 0x74808739c558db1d44c8e931c6c95a2342a4df0ad1b2578598d727c65831c851962bc6c9120e239c6b8ad1b61e437ca906b9163d8d924c2b4558d31d22bc6f96e18e2bc408df1562d4548b323c34ca317218e36c6b8d31be1ce579621d236c4689916e15c3a8bd162668698a30fa26c4a8a917a3647494a1be2543b8af11e26c658a519a2f4bf0b719a5d86c8ad17a2e4368a314a254548ab17634cc5)
closed_75_15)

set_option maxHeartbeats 8000000 in
private theorem closed_75_17 : ClosedState 75 238 (0x200000000008000000000000000000, 0x40000000000400100000000000000000000000000) :=
(br 113
(k 7 24 0x670cf3143f8a910e31c458d311a32c6b85b8cb25431c6b90a16e5286794e19e32c830d72e421cc30d727c33c6b8c90fa29c4689f2ac6f86f86f94222c548931b23246296218e35cbb0d719e284478bf0fa164658bb166364af)
closed_75_16)

set_option maxHeartbeats 8000000 in
private theorem closed_75_18 : ClosedState 75 238 (0x100000000008000000000000000000, 0x40000000000603b08890000000000000000000000) :=
(br 89
(k 6 22 0xcd24caf0ee3747289d0cd27c384830cd1363f89111e2ac354b913206615c4886106a1b4428951ba648810d529c3946e98608f13a728cd32c518e7)
(k 8 25 0xcd1ca1962ec7f04f8e33946696a0e52ac5291e18c32c394669761643486310a2b43093609b334728b51262643188515a5e8728ad0c224c318991ce648728e713e24c5c8631aa408718470fa2144a8550c626c568d522414a728bd13e39c8306489b1561fc478731227294e0c92ec5a8e31c2192334558e313e384cb0cd1925e95e0e52ec324498e32bc418b50bb15a538893040fa15c388b910e18c368830c92bc458691963949b1321763047f08b1324488f1c629ccf0cf087106044498ad12a2946a8b916a3847199a29ca90bd3740fa648730ca134658e119e1ca5e85e93e19e528182728563845d89f2d46e8a911e354c304d9ce17c2689f1063246e8e51261ba33ca707711e1b4428a50ca394618dd0e71865589f2f41c6608cd2d419a5d972354a3))

set_option maxHeartbeats 8000000 in
private theorem closed_75_19 : ClosedState 75 238 (0x100000000008000000000000000000, 0x40000000000603b08090000000000000000000000) :=
(br 95
(k 6 13 0xa71c639429c708fe10a4e8bd0e514e6588f09d26c19a408e51222b4608e32bc3346e8891963845395230c30cb3)
closed_75_18)

set_option maxHeartbeats 8000000 in
private theorem closed_75_20 : ClosedState 75 238 (0x100000000008000000000000000000, 0x40000000000603308090000000000000000000000) :=
(br 107
(k 4 11 0x5a88512209429c6795e16c4e85e8fe28c6e8bf)
closed_75_19)

set_option maxHeartbeats 8000000 in
private theorem closed_75_21 : ClosedState 75 238 (0x100000000008000000000000000000, 0x40000000000603300090000000000000000000000) :=
(br 99
(k 7 25 0x334b51822b4324669321cc48849972126324bb0738ad1ae324b51fc32c6b8f62044a84c94e1f4478458c119a6786b87f1c64f85c8b51ae33ca90cb19a2a46b95616a25440899192618a3085126244669aa05d9324e8c113e5f8e1)
closed_75_20)

set_option maxHeartbeats 8000000 in
private theorem closed_75_22 : ClosedState 75 238 (0x100000000008000000000000000000, 0x40000000000601300090000000000000000000000) :=
(br 109
(k 4 11 0x156638c11462a46e89f17e32c4d8e1)
closed_75_21)

set_option maxHeartbeats 8000000 in
private theorem closed_75_23 : ClosedState 75 238 (0x100000000008000000000000000000, 0x40000000000601300080000000000000000000000) :=
(br 88
(k 6 17 0x33c2d4e51ce15233c6a8d731c5f81ce6092a2cc478bf0ea2f45a8d71ba618428e718e2744d89315a33cc9037461186608671ca5187288512228cb90d71ca528db)
closed_75_22)

set_option maxHeartbeats 8000000 in
private theorem closed_75_24 : ClosedState 75 238 (0x100000000008000000000000000000, 0x40000000000601300000000000000000000000000) :=
(br 91
(k 7 23 0x264708478511c2334b50cb324324638fa19a324639061923348b186192578668c915e1f49313e0e1334649ba19a518418e111e548578e10dd1964f8e70cd1c24d875156254418648dd1fc27c931462a4bd02b99a3244d8a91c6166728e71c25c832c5485624c5c8c71c667839cc71ca27cb105d89519e6694a13e2cc488cf04099a33c6e8b1186728891c25f8db)
closed_75_23)

set_option maxHeartbeats 8000000 in
private theorem closed_75_25 : ClosedState 75 238 (0x100000000008000000000000000000, 0x40000000000601100000000000000000000000000) :=
(br 105
(k 6 22 0x1863043f85f1ae2e44c8bf10a22439cbb1c233c2ac488e11122ecad0e715230c708d719e45840895152528cb06b9823849f0991525783a8cf15a29433c4911619e5c84992226c519621ce5b8e5)
closed_75_24)

set_option maxHeartbeats 8000000 in
private theorem closed_75_26 : ClosedState 75 238 (0x100000000008000000000000000000, 0x40000000000600100000000000000000000000000) :=
(br 108
(k 7 22 0x1aa3743289d1ca32c6b85d8ad1ba2ac728cb29430c5d96a20c35c5a8831ba30ca70d51ca2f4b90c3244394a315236c6386a8ad16a3946e92617a30c4d8b5146394b108917a16a4d8a310219626c4e97221c548b112636c6396e16a2dc5588b14e23c6a89b10e2b4638bb186598e7)
closed_75_25)

set_option maxHeartbeats 8000000 in
private theorem closed_75_27 : ClosedState 75 238 (0x80000000008000000000000000000, 0x40000000000702f00288000000000000000000000) :=
(br 92
(k 6 14 0x25472986384df0c532c1be658b527c518519261965686f8c918a5384e8551c21e44a95218a30c6f8e114e608e3)
(k 8 23 0xdf30c264568831366585e8618992ac428cd0e21962ac3494e0b2264c514237cc10ab19e38433c7094e20c618dd18e274930cd13232c4883a88119a31cc11c25181c24999637c5e8870a230c384a112a1863042984d1221444994e23c3348b09d11e31c6098a18223c5e8dd1c2559521ca1ca478870ba1dc4086f11a1ca368cf18a17c5e89b0a319e24cc70c52146e9920a914228c3b8fa2741184d18a0a3304708c513a6388d13633c6e8ab38c196558314cb2a44987d10a19e518dd0cb324508e327c3042888702a274678ad0d61044c86090a20c30cc70df284648648872a42a4628c90ca2344e8c724c4f8e32c430c2a4c503732c3588712232437c658911c26386289118e3249b0cb1ca0dc4d84917a4a86589d1ba4286e8c313a3842888518a5382f4df1925089f0c91523846394638cb30ad13a2f4508e106495a5989b02cce518e2a45f0c922c4d84932c518658e3334b5))

set_option maxHeartbeats 8000000 in
private theorem closed_75_28 : ClosedState 75 238 (0x80000000008000000000000000000, 0x40000000000702f00208000000000000000000000) :=
(br 91
(k 6 14 0x6f8dd3944f8a31c631c1c66086732431c649661823246f8e12f42d46f8e51823843249319a27c8b0e12b43944f8e318e658608991c238cab)
closed_75_27)

set_option maxHeartbeats 8000000 in
private theorem closed_75_29 : ClosedState 75 238 (0x80000000008000000000000000000, 0x40000000000702f00008000000000000000000000) :=
(br 93
(k 6 17 0xcb16e28c558e318e254488518b72843f8708a31ca27c6589116e2f438c951566087189b2c4304518cb0b51323d8a11222144d8cf18623432c951625c832cc71ca598718e1196538dd)
closed_75_28)

set_option maxHeartbeats 8000000 in
private theorem closed_75_30 : ClosedState 75 238 (0x80000000008000000000000000000, 0x40000000000702d00008000000000000000000000) :=
(br 105
(k 7 27 0x638bd0be12c3387911a2b44a89b1722ac38cb30bd1922cc810c91c64186490a37c2042688d1c62ac5c99e17a324678e327c3045c84d1062ac6790e22c1344c88d17a2b4598b92a41465e8b9192618568b924c1443e8a1076214498c318237c458ab1065385e87d0ae2ac6788b1665d8e5)
closed_75_29)

set_option maxHeartbeats 8000000 in
private theorem closed_75_31 : ClosedState 75 238 (0x80000000008000000000000000000, 0x40000000000700d00008000000000000000000000) :=
(br 109
(k 6 21 0x5989d142628c318e324698648d31ba548638c92c432c810df19234c850c71ca374409161ba3246991a21c1ca628dd2ac32c9f14638c5d8b7)
closed_75_30)

set_option maxHeartbeats 8000000 in
private theorem closed_75_32 : ClosedState 75 238 (0x80000000008000000000000000000, 0x40000000000700d00000000000000000000000000) :=
(br 87
(k 6 14 0x192728df0951ba23c538e130c2b4cd0e118a3343149f1322e4568df3041c22a4488b1172609c613230c7089b1c65587289510a3746689d1c636cb50c319a26c428ab16a254458bb1c62c4cf0a91c6254498bb13e36cd3)
closed_75_31)

set_option maxHeartbeats 8000000 in
private theorem closed_75_33 : ClosedState 75 238 (0x80000000008000000000000000000, 0x40000000000700900000000000000000000000000) :=
(br 106
(k 6 14 0x629be1a6548b11ba1566086f93e182578538b12e466834cc11b62c44c8610b32e44d8dd2ec2b4598df1ba498698b91623043989b1423744f8af1665b85c8c51b6384cb)
closed_75_32)

set_option maxHeartbeats 8000000 in
private theorem closed_75_34 : ClosedState 75 238 (0x80000000008000000000000000000, 0x40000000000700100000000000000000000000000) :=
(br 107
(k 6 21 0x7097627c698c30e6234498ab11e32c568a319e19a588b30bb14633c588b32d42c4248cf1322cc6995e29c6d8e3)
closed_75_33)

set_option maxHeartbeats 8000000 in
private theorem closed_75_35 : ClosedState 75 238 (0x40000000008000000000000000000, 0x40000000000780192120000000000000000000000) :=
(br 81
(k 6 14 0x718e10bf2845283d1be36435c4489f1b237c6e95a2c4384c50df1c2314ab0709822c46c8e31ba2acb70cb18a5e8d5)
(k 8 27 0x8938c6d86a8a50d226c6c8b50b520c3f8531c61e44781e4751c65586b92637ccb1c215a38c3188111a23c3889516236c1645686d0761142787f11e36c5788b11a24c4a8e332c4c8df2dc6e8498b113220c0e8530c61c4708a114e2242ac7095e0b70ac9b1ba38ccd06a8b726c4785316224c708951122b42dc4d8d51c2558a71c619638c6d96a37cc10dd1361b4438e30ae0d92dc5391e1c238c830e322c588708db19a568890d92ac6f8658d92bcc50d91b6334348790e32ac6b86f8ab3049f02b1ae1e462838cb726c35c8715619635c4e895156528579c21ae384930d527c2ac70982374bb05a89d1be23c569961a4384bb14a2bc5889b1b21ae4f84c8d93146e97a1ba38c668df0f60f6658d70e32843546584d0b22d43186d1be2bc668bd0ee3749306f8d52243d8b713623c468b512a314e10e31be35c448cb1ba608a50c51ba5d85d86d0f6274418e314a334328dd27cbf))

set_option maxHeartbeats 8000000 in
private theorem closed_75_36 : ClosedState 75 238 (0x40000000008000000000000000000, 0x40000000000780192100000000000000000000000) :=
(br 89
(k 6 16 0xdd3046f8d724c6c86b91626435c4c8df1623743f8b50d72244d97a17a23c448db28c3746d97615636c6f8b732c304718db1761c47094e14e26c4680917e38ccd0bd1b2334af)
closed_75_35)

set_option maxHeartbeats 8000000 in
private theorem closed_75_37 : ClosedState 75 238 (0x40000000008000000000000000000, 0x40000000000780192000000000000000000000000) :=
(br 92
(k 7 21 0x1c6244368cd06b92655835c932cc2687711e1c2578669161ae354388a109a27c4a87d2ec284709be18227c668d51225f8718e12741426a8cd26c3044e8e30ca26cb50e13643645788f1be628598d712635431459936334bd04d8bb2845e88b156364a5)
closed_75_36)

set_option maxHeartbeats 8000000 in
private theorem closed_75_38 : ClosedState 75 238 (0x40000000008000000000000000000, 0x40000000000780190000000000000000000000000) :=
(br 97
(k 7 23 0x32c6096a0fa0ac3f82526c4084f89d20c32c6b8831223d8db0d70f61f46d89113e3849907196a4586597e1c62245f8791b6244c51be0e124c6c8bf1be5c86589d1c21c25a89b172364bd0b317e3844e89918a38ccd03c9963046f87d2ac2dc6f88b1b63647195e1965282f8cd1c62745f85f97a1d46287d15e18259860956384a70b709317a609761b21d46f8bd17e182538cb0d71962fca518a2aca3)
closed_75_37)

set_option maxHeartbeats 8000000 in
private theorem closed_75_39 : ClosedState 75 238 (0x40000000008000000000000000000, 0x40000000000780180000000000000000000000000) :=
(br 100
(k 7 19 0x658df12612622c408a51ba4386e8cb14a23c718c528c37c718dd30410e658c11be18a519861961ec6e8b118213a6192a0c12fc578bb1be3747193e0c518623ccb1825a811c629962044589f0c63046e95617624422cc312a2d4558e32e41c66099a0cb1762b8591621dc368d916a29c398ab19a2fc478b9146374b3)
closed_75_38)

set_option maxHeartbeats 8000000 in
private theorem closed_75_40 : ClosedState 75 238 (0x40000000008000000000000000000, 0x40000000000780100000000000000000000000000) :=
(br 103
(k 7 16 0x7516e21c5689f0c92842ec6d8d71ba2c45a86311a5286d8dd1b235c448df22c2845686117618c468d71b2578c50c1132324cd0658c10fa3c8691ba2ac4588d0c62bc6f9360c91f46b8a3176334588dd13616a5297e18226c628cd12a2fcc3)
closed_75_39)

set_option maxHeartbeats 8000000 in
private theorem closed_75_41 : ClosedState 75 238 (0x20000000008000000000000000000, 0x400000000007c0120000000000000000000000000) :=
(br 92
(k 6 21 0x558410b26f8b714a234498c118a1be27462906122638e10d52ec5a8a71ae1be22c4d8c114e164708b51422ac4395e18637c578e11ae5f8c90578a10ee29cdf14a27c4185915616c648c51ae2ecb1)
(k 8 24 0x28c4988518e164418cf1c26289114e36c6b8c30c72d434c5a8d93242d426c4e8ab1b623cd90dd12220c930c51b24f8c312a5b82ac6d8c3354364b71222845186d06198a2849f1ba5d8142628dd1b2324a30d92dc6783396a0b528ca711630cbf06e96e1ba518c519e2a45a88f0628dd28cab14e22c618db2c431c698e111a29c498c317e374354708dd11a184498c31224f8b10d31b2354b71b659836cb718e0ba20c5b88d21c31c5288d1b6488a319e12a1265a8a5116648498a104e1a44788d12220c648b712a18a438cf1b622cbf0c319e26c6a94e14e3146788716658835477146384468b72ecc10c31aa29c528b11b22fc639be1760c337c6a9ba35c7087096e24c30ca50f21862447d16236c1262dc359aa36c708cf1be6086e97e12a33c6d96a364af))

set_option maxHeartbeats 8000000 in
private theorem closed_75_42 : ClosedState 75 238 (0x20000000008000000000000000000, 0x400000000007c0100000000000000000000000000) :=
(br 101
(k 6 23 0x628830be0d31b2234c517e2542a8650ea2649f0f23543246296e0a93146a9561fc6d8cf18637c1fc6989918a1142d8b70aa2a4488671aa2544d8ab1925c86f8b70c2224478a71b633c6c95e18a31cbb)
closed_75_41)

set_option maxHeartbeats 8000000 in
private theorem closed_75_43 : ClosedState 75 238 (0x10000000008000000000000000000, 0x400000000007e0100340000000000000000000000) :=
(br 89
(k 6 18 0x2f46a93e23c548df17e12a6d8508cb0ca26c6086f97a1c4b70db24c4384898631413e284d518a37cd91ba1b25186f8931ba354a70d91be36cab)
(k 8 28 0x8f19634c284278811161845489d0ba21c498d70449be34ccb0e21e46e8298dd10e214418891361c4468933344795e0a91ae33ccb0d7126224af0cb27c6e8632ac2244a8510f615c348711321964e8751aa18c698931ba15a2548511e20c488df304304a30d30d314a15a5489911e18c6599e244608659261a63889f0f228c6a96e1aa22c518d31ae6c837c890df254468ab0e63043788f0f61be2546a89d19a508850d31be568699b22bc15a6f94e15e23c488933744d97a19e264498531a61a624c9f14612a36ca71aa14e24c2c85314227c6988f2f4bf06a92a3644688713227c2c8810ca33c4187f0d92746086695e0cb3344d8d912234c5089313e5e86786714627c6b9562dcc30578773346c82bc488a132ca70db1160dc1185910e26c5b8832b42dc7f17e35432c4f8950c62b4418dd1aa608608d528cc5))

set_option maxHeartbeats 8000000 in
private theorem closed_75_44 : ClosedState 75 238 (0x10000000008000000000000000000, 0x400000000007e0100300000000000000000000000) :=
(br 90
(k 4 9 0x17e35c35cd919a2a43346196e2946e8db)
closed_75_43)

set_option maxHeartbeats 8000000 in
private theorem closed_75_45 : ClosedState 75 238 (0x10000000008000000000000000000, 0x400000000007e0100200000000000000000000000) :=
(br 92
(k 6 27 0x2b48b0be1e44e87b0fe164608831aa35c498b70d71b25786f91e09515a6f97a0832546b94226c1be448932fc61822cad17e30c3c94e1b25186f9321b26286c8df2cc2fcb5)
closed_75_44)

set_option maxHeartbeats 8000000 in
private theorem closed_75_46 : ClosedState 75 238 (0x10000000008000000000000000000, 0x400000000007e0100000000000000000000000000) :=
(br 93
(k 7 21 0x1961b223cad126126364c50c118a0846996e0c133c408cd18a3f84098618a5183148b0be1b4b90a517222c2f8cd29c2dc538d72ac0f25b8ab14e20c6189318a364bd013cc11b208c5e8b714621cc504e1442f86d15630c6793e0c5304698d917226c538690bd2b44796613a5a83045198a35c5a8ad19e2e45388f1965f8dd)
closed_75_45)

set_option maxHeartbeats 8000000 in
private theorem closed_75_47 : ClosedState 75 238 (0x8000000008000000000000000000, 0x400000000007f01e0082000000000000000000000) :=
(br 94
(k 7 25 0x2c46c87f106224378592e43a85d0d635c4382f8c7314498698d9244308628b93241722fcc31925482e4c31922242b8690de1ac33875152354a10b912631cad05f9a6364a514e0b91aa2fcd328c2c45686b1aa2844786294629c308bf1262bcb3)
(k 8 23 0x27c22834c6d8c33144e8dd08a5888d1b209530c448509b221c358592e43f8214b913634c6c8db20c30c4d8d91b6488628dd13e234418b90c534c4894a1b23546392605298a3546e9a651827c6d98a06c4a8d51862c430c911122345c87f14654836cc91b21642f89b1621fc698a30db114314a91222545c95a0db2bc30c2c8d92c4468990af1b456823c439b6314618451321ec388b93242146c922186354930629923546994a13630c5c95228cbf0d918628c698d535c35418e23cdb1726487113608d11e578ea0b4508648d52a434ca31020c936c508a91a6498d71ba5385f8d71361bc508890d52a43f89114e194354d311a2b46e86c8ad1ba29c639620a134ca30d52e435c618db27cb3))

set_option maxHeartbeats 8000000 in
private theorem closed_75_48 : ClosedState 75 238 (0x8000000008000000000000000000, 0x400000000007f01c0082000000000000000000000) :=
(br 101
(k 6 19 0x192364548b917e1b6418618c927c4a8c71ae1b235ca50672442fc930fe28c6986c94e0da17c6387518620c3f8731a628c488a91ae18a2844a8c70e635ca514e5e835c6197a36cb3)
closed_75_47)

set_option maxHeartbeats 8000000 in
private theorem closed_75_49 : ClosedState 75 238 (0x8000000008000000000000000000, 0x400000000007f01c0080000000000000000000000) :=
(br 85
(k 6 15 0x579aa5c89b18e35c698930dd1ae5984990236c6585c8cb0661d4194b312631c6c97a17a35c5c8dd29c36cad)
closed_75_48)

set_option maxHeartbeats 8000000 in
private theorem closed_75_50 : ClosedState 75 238 (0x8000000008000000000000000000, 0x400000000007f0140080000000000000000000000) :=
(br 103
(k 6 15 0x3244c8c312a36c6c8dd1561963745593619236c6e94a28c3643e8c31722344089911e21c519520b93246e94e09b0ee31cc91b2274448a91722acad0b90d21dc4486511a2b4bd)
closed_75_49)

set_option maxHeartbeats 8000000 in
private theorem closed_75_51 : ClosedState 75 238 (0x8000000008000000000000000000, 0x400000000007f0140000000000000000000000000) :=
(br 91
(k 6 18 0x6985c8d30f631c679923745285c9521ba618db0d31b236cb115618e2b4508590ce30c6d85b122294368ab1b22545193618a20c3a8ab14634c5e8db2cc30c5e8d314a314bf)
closed_75_50)

set_option maxHeartbeats 8000000 in
private theorem closed_75_52 : ClosedState 75 238 (0x8000000008000000000000000000, 0x400000000007f0100000000000000000000000000) :=
(br 102
(k 5 18 0x29c5e86d8d511e17c418b70da0644d86517e35cb30cb1ae2f4930648db1cccf1ba0b233cc30658db244c5)
closed_75_51)

set_option maxHeartbeats 8000000 in
private theorem closed_75_53 : ClosedState 75 238 (0x8000000000000000000, 0x400000000007f0100000000000000000000000000) :=
(br 111
closed_75_52
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed_75_54 : ClosedState 75 238 (0x8000000000000000000, 0x400000000007e0100000000000000000000000000) :=
(br 112
closed_75_46
closed_75_53)

set_option maxHeartbeats 8000000 in
private theorem closed_75 : ClosedState 75 238 (0x8000000000000000000, 0x40000000000000000000000000000000000000000) :=
(br 104
(k 0 0 0x0)
(br 118
(br 114
(k 7 25 0x32c9310e2945886f19a304538d71c21923647b11a23c1923a95615e2f4528791363645f88319a35c7d0559121e45c8c9314324364b911e194378c50df2ac418cd1ae3848b03649b1966a8e111e274364ab1be5b8708c11b22dc6693e19637c5b95a14a324608ab11e26c458609022246b8c533c2c41623842b1e45f8810d2324324c12ec3045c88f1021ec558df1622dc5e8d528c3345c8df15a23c5e8c914e11a2dc5e9462ecb3)
closed_75_9)
(br 117
closed_75_17
(br 116
closed_75_26
(br 115
closed_75_34
(br 114
closed_75_40
(br 113
closed_75_42
closed_75_54)))))))
end Case75
namespace Case76
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 76 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 76 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 76 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 76 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 76 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_76_0 : ClosedState 76 238 (0x400000000010000000000000000000, 0x20000000000058858508800000000000000000000) :=
(br 96
(k 7 20 0x314ab176738e310e354678688cf2946d82942b34c2ec428e319e21c7d0b519e1962c8c50d238c5d91e0bb294438831a21dc7386d8e71a65587d11a354a10db2246e83f8e30d623c2c88b1b23545d8dd2c439c6e88719e36c718a32dc34c6a8db14a33c6888d1ba2dca905f142374b3)
(k 8 23 0x17e374b51562943d8671ce6c82fc6294a2244a8ab1ce374d30559a63e834cab1aa4685a8951121a46787d1ce38c6593e0cb36416a4988d12a314479a616a4f8628bf16a4586993a38cad0d30f623c5585f1ce58838c628dd34c6c86715a39c6a8cf24439cd11b615a17c468e71a238c6d89f0e63544887f2a41b25285f11a27c678e712238c6d8c50d31b236c718cf2b46886c86d13e39c7d0cb2c42d48f2ec1562445d8e73642d4348e71021fc418db34c08738cd31b23446e962354a30569a617634c659423a45587497e27c34c8d04597e6a8dd06995a354a90e71ba518892cc14a2ec4789f1522c4658e7364b7))

set_option maxHeartbeats 8000000 in
private theorem closed_76_1 : ClosedState 76 238 (0x400000000010000000000000000000, 0x20000000000058850508800000000000000000000) :=
(br 99
(k 6 18 0x931d234c4688319622c4a85499e24432c498a91c65a8bb0d516a33ca50e91b234c678dd2ac374568872dc2ac678d10b2294c109316e33c2c8bb23c1d24387d1aa244558231463046c8bb11e344b1)
closed_76_0)

set_option maxHeartbeats 8000000 in
private theorem closed_76_2 : ClosedState 76 238 (0x400000000010000000000000000000, 0x20000000000058850508000000000000000000000) :=
(br 83
(k 6 15 0x698dd1461c43e8e318e354688c10d91a6314748d51a21dc910b71c628c3888f1aa3446396212638c6895a36c244bb)
closed_76_1)

set_option maxHeartbeats 8000000 in
private theorem closed_76_3 : ClosedState 76 238 (0x400000000010000000000000000000, 0x20000000000058850108000000000000000000000) :=
(br 94
(k 5 13 0x678608e927c314a31a20be658b70d31ba56824cd319e2dca10509a6364b30e738c32c7187b31c364a7)
closed_76_2)

set_option maxHeartbeats 8000000 in
private theorem closed_76_4 : ClosedState 76 238 (0x400000000010000000000000000000, 0x20000000000050850108000000000000000000000) :=
(br 111
(k 6 31 0x528c50621543685d10a23c488bd0d62744a8771c62c46a87916a31c294bf15217a2d4a30d316a36c831b216a4386d8a129c34c6d91a27c2444188f14e1cc508db1a6558e9)
closed_76_3)

set_option maxHeartbeats 8000000 in
private theorem closed_76_5 : ClosedState 76 238 (0x400000000010000000000000000000, 0x20000000000050850100000000000000000000000) :=
(br 87
(k 6 17 0x488cb0fa23c738738d51966086993e36c36c698e917e5484f8db3442fcdf0d31963046d8d128437c698e72ec3746094e0ab146608e9176176528a112232cb70d31be5e8d9)
closed_76_4)

set_option maxHeartbeats 8000000 in
private theorem closed_76_6 : ClosedState 76 238 (0x400000000010000000000000000000, 0x20000000000050850000000000000000000000000) :=
(br 92
(k 6 19 0x32c5087b11e24c3e8b315629c48832cc71be4e827c5585631cc10dd10e24c638cb2bc688bd0df18e1a4658a71663145e8d528c1966386112229c3f8c51422ac518d11aa374b102b36c0ace7)
closed_76_5)

set_option maxHeartbeats 8000000 in
private theorem closed_76_7 : ClosedState 76 238 (0x400000000010000000000000000000, 0x20000000000050840000000000000000000000000) :=
(br 100
(k 7 26 0x20c358b310a27c5b89114216e558c51722d45e86c95e14e2344880903a2041987b096184478591522745e8b513e33c6f98239c3043a85110a1c44887d0da2d43c8ab0ee3145e8af1be698698df172374558b718227c364af16a4586f8cf2ec688e9)
closed_76_6)

set_option maxHeartbeats 8000000 in
private theorem closed_76_8 : ClosedState 76 238 (0x400000000010000000000000000000, 0x20000000000050800000000000000000000000000) :=
(br 102
(k 7 22 0x15e34ce911e27c5e8d113a09f3a46c8a71ec738749262e429c468b517a37c698a91aa518c10c110223cc51221ce5884a88116a314bb05b16228c5d8b515e344c709d0d6324608bb12a3144786f1ce18e498bf2dc2dc308b51aa23c6c8c705f9d22dcbb18224424cc51be528e3)
closed_76_7)

set_option maxHeartbeats 8000000 in
private theorem closed_76_9 : ClosedState 76 238 (0x400000000010000000000000000000, 0x20000000000050000000000000000000000000000) :=
(br 107
(k 6 18 0xdf122344668a114a2dc34c3d8cb1d25786993a0e63a46994e0c934c6f9562e43346887b1725886f87912232c698559625d8698c916e32c748b92cc34c0f66995620c538bb1be22c598b728c6e8db)
closed_76_8)

set_option maxHeartbeats 8000000 in
private theorem closed_76_10 : ClosedState 76 238 (0x400000000010000000000000000000, 0x20000000000040000000000000000000000000000) :=
(br 112
(k 7 21 0x1b23145686c942254418b116a2dc2ec5b91e2243343d8d119e528588b70c613c4489d1922d45487b3041dc7489f1620d42a8b717e2545a95618a3445f87b28c33ca70cb1d22a45f88d16a2845189114e364af1ba2e46b8db)
closed_76_9)

set_option maxHeartbeats 8000000 in
private theorem closed_76_11 : ClosedState 76 238 (0x400000000010000000000000000000, 0x20000000000000000000000000000000000000000) :=
(br 114
(k 7 20 0x7089d2ec6f8931aa334638638c118a2044f8d51223e8a90b519a31c7095e13a31cb717a0c13846b94636435ccb19e19635c5788915233c4e8d51be2f46387919a2d46c94a1aa35c568c719a314358c11be5c86b8cb15a33c468b71be294b3)
closed_76_10)

set_option maxHeartbeats 8000000 in
private theorem closed_76_12 : ClosedState 76 238 (0x200000000010000000000000000000, 0x20000000000430238184000000000000000000000) :=
(br 90
(k 6 15 0x354b31ae22c354a11ce3343647497a1ce30cc10d91aa35c811520c12fccf0608df1ce5f8d7166364950d919e558db)
(k 8 23 0x1ce1363547489d0151d220c5294e1d23646a8fa1a24b97a05f3a40332f4a33443a8e71aa2246c95e0791d237cbd15e354a11ba0a712e5e8dd04e2246f8691d21d22ecd50bd3644a96607f1242f87511233c3a4a1176364bf028c4a99e3745797a2242c8b30ea2743646e8cf2fc6a91619e18c6e8bf23c17e3746d89b0b25e8d517639c2fcb312254837cbf0bf2bc6d8e71aa1422a46c8e72ec518972ac17e4e8a112e1d21fc6e8af0e62246d94a28c3d8bb0e933c1a24295239cc30d51be284458a90e63641ec4389b2ec12cbf04e9d26786789d15239c5988510e6186f8730c62cc6a9121b62fc618cf29c2f4458d917633c6a946588588e71aa30c528a913620c4e87391e1aa20c4e8a517a33ca716614a39c4197e1ba3546d95637cc10749a233c538ab0c21764689b0e728c2fc6798223c588dd0c130ccd0a710222c528ab19a3641fcdb1be3a4d7))

set_option maxHeartbeats 8000000 in
private theorem closed_76_13 : ClosedState 76 238 (0x200000000010000000000000000000, 0x20000000000430228184000000000000000000000) :=
(br 100
(k 6 16 0xdf1ae1ce51839c6f8d5344748d91b65786893a14a25c398a31b22a44e8892ec37cbf0d51462ec5f92a1ce608cd0e723c2fc668d71b6364ab)
closed_76_12)

set_option maxHeartbeats 8000000 in
private theorem closed_76_14 : ClosedState 76 238 (0x200000000010000000000000000000, 0x20000000000430208184000000000000000000000) :=
(br 101
(k 7 24 0xa914e3e8610de18c4d88d1ae33433c738d91763349511222c0ca2c4cf1ce3346b8e92d439ca309537439c8105a9d21642487911a2a45d85f94e334bd0e732439c5d8a719a2344492e12e39c5a87393a2446c8a92cc3646495e1823745886e95e1e4488a319a618254748b133c578891ba1bc6687f0ea35c33c7d176234a1)
closed_76_13)

set_option maxHeartbeats 8000000 in
private theorem closed_76_15 : ClosedState 76 238 (0x200000000010000000000000000000, 0x20000000000430208180000000000000000000000) :=
(br 86
(k 6 19 0xd11b65789d1122ac3d8d91ba1a26685792a2fc5a8cb1ce1be39c6d85d1ba244a90db1ce2fc398cb2f46b8458d919639c4a8cd1aa35cb1)
closed_76_14)

set_option maxHeartbeats 8000000 in
private theorem closed_76_16 : ClosedState 76 238 (0x200000000010000000000000000000, 0x20000000000430208100000000000000000000000) :=
(br 91
(k 6 25 0x1366b88919e2ac4b9b216c4688f1b6304648e70648be5986d8c11e41ce6c8db0cf3045788d28433c9515a1ce36c748c92ec3a4648d72a4618dd0cf1b63a435ca91ba538cb)
closed_76_15)

set_option maxHeartbeats 8000000 in
private theorem closed_76_17 : ClosedState 76 238 (0x200000000010000000000000000000, 0x20000000000430208000000000000000000000000) :=
(br 92
(k 7 19 0x4e88f16a0db19cab12e1c411a678cd22c3349b0df0ee36c6488f12e19e4586b8cf2843895e196324a316e1b62dc5694a0d714a2744486b1066d98219e36c5b8bb30c6e86788b1562bc618cd1ba2ecd10a51d22ec668579ae374a70c91a21f43d8cd05f29c4a89d15a1be34438835192214af1ba32cbd)
closed_76_16)

set_option maxHeartbeats 8000000 in
private theorem closed_76_18 : ClosedState 76 238 (0x200000000010000000000000000000, 0x20000000000430200000000000000000000000000) :=
(br 99
(k 6 16 0x6a9421aa324a50c91ba3a4bf0dd1aa36caf0e90e21f4468af186254b30e91aa5387499e1aa33c6d8c92f4354748870d52b4598bf2c42b4528a111e2ccb70234b122c578dd16e6583a4a117a5d8a9)
closed_76_17)

set_option maxHeartbeats 8000000 in
private theorem closed_76_19 : ClosedState 76 238 (0x200000000010000000000000000000, 0x20000000000430000000000000000000000000000) :=
(br 105
(k 7 17 0x14e1ba5988f0f21ec658c905c8c92bc6598e18e32c749421aa3a45c8d71925586d98604a9723246a98e2cc8b0db1ce374a917e1d22ac618c9112568658970ee174578bf12212c378c90c136c428a91aa5e82f44d16621c5f8791421aa458cb15a30cb1)
closed_76_18)

set_option maxHeartbeats 8000000 in
private theorem closed_76_20 : ClosedState 76 238 (0x200000000010000000000000000000, 0x20000000000420000000000000000000000000000) :=
(br 112
(k 6 26 0x17e1e4488851361bc418811921b22c4a90ea25c528b51463046e84e8dd2ac5b8d51a6146364558831222044e8a51a6354a70b11b25785897230c32c538b912e19c578c31562c4bb)
closed_76_19)

set_option maxHeartbeats 8000000 in
private theorem closed_76_21 : ClosedState 76 238 (0x200000000010000000000000000000, 0x20000000000400000000000000000000000000000) :=
(br 113
(k 7 21 0x6b8b918e29433c708d7284304b30a518e428df0c11962e46b96219e37ca30df18617e4087514a2442d8b315222c4689b13a2e46c8c72d42e45a95618e6882fcdf1961f4608b111a26c5c8c70a32145a89d1762a46c97a17e1f45489b0ba2ec6c8b70df2c4478a10bf2944e8b50ea204688ab1c235cad)
closed_76_20)

set_option maxHeartbeats 8000000 in
private theorem closed_76_22 : ClosedState 76 238 (0x100000000010000000000000000000, 0x20000000000601a00050000000000000000000000) :=
(br 87
(k 8 23 0xcd26c5087d0bd1763d8db18e19e31c6e8bd12664831c318870b61146e81a56826cc917a374569120e526c2689309e18c6d8c71aa4089704d99e2ec638b72a42f4548970f2374c30c715233ca70649ca334638b71b66585682b9ca1e42184d13e24c5b8db19e2ec910c917a1041786512236c548dd0a63545693a1ca24c4889700d2b44d88113e36c4e966384192669ce19a384658d51865f85d8c30d2134278b71ce27c6489b1b638445897112374ab)
(k 8 33 0xd113e0f4438630762243785f0ea24c6e8cf12a2843087b1723246a83d91a0b72fc3e8cb26c2fcad1c21962745c98a38c1c6408d111a2144e830cbd22417a339ba33c4a84586497a13c4a89113a2846e8cd2946a838c0d2b45c9ca1ca344334a10e532417a72986384488284648c30e638c4f9ca538669720791c20695a2fcbb0688c311a2545689f14e38c5d89b172729660629962143e8e71362b44a84b1263846a8bb17205f3144a8e713a1ec5c8e11aa468c91c6669560930ac0685b0fe1144a8d118a39c6a8bd11a2446e8e316e1022444a8c514e2b4468771a22944e8d51c6728bb2a46d8668b719e2146a88d102172628950fa29c568538bb13e32c3e8d515a334a10fe19a354448b315a314ab097142718658cd2fc19c4e8871c636c3e8232a422c4386796619c5b8a90f625c71986384c7))

set_option maxHeartbeats 8000000 in
private theorem closed_76_23 : ClosedState 76 238 (0x100000000010000000000000000000, 0x20000000000601a00040000000000000000000000) :=
(br 88
(k 5 17 0x2e4188610e6314488d512e224598678d5284568c30b91ba26c318c517a344719ca2fc708e7)
closed_76_22)

set_option maxHeartbeats 8000000 in
private theorem closed_76_24 : ClosedState 76 238 (0x100000000010000000000000000000, 0x20000000000601a00000000000000000000000000) :=
(br 90
(k 7 21 0x1aa728658b3186638728c70de164830c719625c3a8910d620c930c716630cc906f106154648bb16e4a831c6489b034ad0e518e27cc51c239c374cd0e71c230ce30c70c6234438e718a20c39ccb12a384648dd2e430c658c72a42bc5b8a912627c3d8831961ba32c9713a39c648732f43341d8e7166528db)
closed_76_23)

set_option maxHeartbeats 8000000 in
private theorem closed_76_25 : ClosedState 76 238 (0x100000000010000000000000000000, 0x20000000000601800000000000000000000000000) :=
(br 105
(k 7 24 0x3343a877116284618b71b61aa638638d51f43289f0c72345385d8c711229c659562444b817629caf1ce25c4f8c7034ad0af0fe27c6a8ad13632cb10cd12612c6587711a5f8354569161d46698a18e2fc538551b625c568a116239cb90a917e17e628b916a528e5)
closed_76_24)

set_option maxHeartbeats 8000000 in
private theorem closed_76_26 : ClosedState 76 238 (0x100000000010000000000000000000, 0x20000000000601000000000000000000000000000) :=
(br 107
(k 2 3 0x1622e4d3)
closed_76_25)

set_option maxHeartbeats 8000000 in
private theorem closed_76_27 : ClosedState 76 238 (0x100000000010000000000000000000, 0x20000000000600000000000000000000000000000) :=
(br 108
(k 7 21 0x26c672dc32c5b8db2d44a87b11a136204528d116e254628e51aa1ac6d97a01a568658d117a34c6a96216e26c4b8a115a36ca70b51aa21c5389b15a3146896615a1c42b8b3196254508a71a2334bb0b115a25c5d88716629c4898e07f294638cd0cd1ec4a831c0d2b44489b162374688bb2ac548e7)
closed_76_26)

set_option maxHeartbeats 8000000 in
private theorem closed_76_28 : ClosedState 76 238 (0x80000000010000000000000000000, 0x2000000000070021088c000000000000000000000) :=
(br 85
(k 6 26 0x19e5899a2345a8591221d43687b12e35c5983118a294508679463740f2659a22246a8658d51c22d46e86e9623345089118637cc10cf16a37c708d72ec6d8e3)
(k 8 27 0x1765989510626c3c8dd11e24c708cd37c334729961963d82eccb0bb37c7f0cb1b65a84e86d96a19c3e8d719a40826cdf0e532c6e8cd1c22ec6b9220479ca6586d06d0f66686f8cd0fa2346d87107615c4a9862ec708d71ba5481622ecc316a254488cd37cbd0d719a19636cb50bb2a41be5c8a919a374c30e519a37c6187d0f21ec4f8a92f4a31c61521ec358bb0728730de15c7088732c8311235c2c46e8190da134668bb1ae4a86b9022e42e46b93e19638ca307299628c7196a1ae374518e32f438c5d87f18a27ca11be608384df196394518a11c66782e4cb1822845e8b31c21ca304a30d72a4438db34417236cdf06298237cbb19a344d506f99e19c3d89111e3746886f9b62a46b84389d1c22e42a4bb16a35c6e9961ae19c478db1ba61832cbb1362242ecb90d6384408d119e30cc509d1822a4d50a338ca5))

set_option maxHeartbeats 8000000 in
private theorem closed_76_29 : ClosedState 76 238 (0x80000000010000000000000000000, 0x2000000000070021008c000000000000000000000) :=
(br 95
(k 6 21 0x37c6a8b30ba166418ab1261be3547f0a925438ca50e115223c4f8711ae28c5296a26c508719722f46182888716a3548105a982658508d73446e8cf)
closed_76_28)

set_option maxHeartbeats 8000000 in
private theorem closed_76_30 : ClosedState 76 238 (0x80000000010000000000000000000, 0x20000000000700210088000000000000000000000) :=
(br 86
(k 6 16 0xe11062846185993618a5589312a1c230c6f86f1ae32c4a9620e53146e8c336c32c6f8bf10e3843f8c31ba3346b9521be33c4d8972f419a37ccf17a3946d9722946a8e3)
closed_76_29)

set_option maxHeartbeats 8000000 in
private theorem closed_76_31 : ClosedState 76 238 (0x80000000010000000000000000000, 0x20000000000700210080000000000000000000000) :=
(br 87
(k 6 20 0x1c26f8e51b61fc5487d11e2d46e8cd1a21aa1ac4487511a2ec488db1ba558d70e11ae354a30d11563742a4b10c22d4438df0fa28cc10d11ca2d46e8db2942cc6897e1be3045f8e130c2e46d89b0fa1fc4b8cd1aa35cad)
closed_76_30)

set_option maxHeartbeats 8000000 in
private theorem closed_76_32 : ClosedState 76 238 (0x80000000010000000000000000000, 0x20000000000700210000000000000000000000000) :=
(br 91
(k 6 17 0xcd394c31ae1ae578b511e1466089115638c2545589310625c488a11ca36cbb028cdb394668c12f417a35c418b1112228729261dc4a8db3441a238c5198252828cd11c65f8cb)
closed_76_31)

set_option maxHeartbeats 8000000 in
private theorem closed_76_33 : ClosedState 76 238 (0x80000000010000000000000000000, 0x20000000000700200000000000000000000000000) :=
(br 100
(k 6 15 0x19e0c3394cb1363543346a87d12e30caf0618af394a50cd2b45e8668ad01e2945e8e12d4438b70bd3045f8db)
closed_76_32)

set_option maxHeartbeats 8000000 in
private theorem closed_76_34 : ClosedState 76 238 (0x80000000010000000000000000000, 0x20000000000700000000000000000000000000000) :=
(br 105
(k 7 27 0x1b63544f97a2ec3885d8bd1b628c2987b0fe5c86a92e19a438d71c61c66086090a1824985e8d712638c60871244304ab0b311a27c6d8bb2d40e627c3688519a35c48883114498b51665b82ccbb16a36c3e8972bc35cc304189b2f46a8e3172528598e316a35c5e8db2a42e4438b50e635c598b714a6584983b0ea3544d8ab0e21e4488b92b4648e5)
closed_76_33)

set_option maxHeartbeats 8000000 in
private theorem closed_76_35 : ClosedState 76 238 (0x40000000010000000000000000000, 0x200000000007800fc000000000000000000000000) :=
(br 97
(k 7 18 0x35c930db2f43488b0e32141b66094a0bd37c6082d13636cb91120db1c65e89313a5d85c82713e22c4289d28c27c4e9c2182384d10db1c2224538b52342d42c87b112144548d10fe2945988d2542745c8e109d24c6d88d2dc2d43d8db11a20c408a71122947095a166344af)
(k 8 25 0x9f1b66b8e314a344708df3044589d0dd14220438c931122444f88f1162744b8df2f41b65e95a0ca2f45688d13e2946c95e0d73044e8a91062bc6c8a51a22546f96608915a6b8dd1c620c3849511a36cb509f10a2bc5a89b07f1c26d86f8db24436cb313a0d535c338751221fc4189b1c636cb10d51be374bd0e317a36cad2e418235c6a8b30c222c4a8db1be498e311a2841b6498a11f42849f0a11c24085094e2f43d86b8e12b41aa35cb90a61ac4f8b317a26c4087d12a28437c688e12b4468a72bc1bc6086d8f61a44a86d91626ca50bd16238c708db2d4bb0930bd1722043e8a71622b45484590638cdd0de254488db0931727089d1761a21d4498a715a1fc4b8b1176384a10d12bc6c8708db2d4b7))

set_option maxHeartbeats 8000000 in
private theorem closed_76_36 : ClosedState 76 238 (0x40000000010000000000000000000, 0x200000000007800f8000000000000000000000000) :=
(br 98
(k 7 20 0x1c6364618e12dc1b25b8fa1423c8710e328c384bb05b8d938c3b8832746888f06c96e36c9115237c1c65c88d13623c3c8dd2f4374608d113e2a42dcc30a223ca70dd1463044285107e15c304650f622c448d11c238cb105d8c33845e8b111e38cad)
closed_76_35)

set_option maxHeartbeats 8000000 in
private theorem closed_76_37 : ClosedState 76 238 (0x40000000010000000000000000000, 0x200000000007800f0000000000000000000000000) :=
(br 99
(k 6 22 0x5084d96e2240826e8b9304488770c116e2e86912a1bc588af0f61ba568d51c623c618718c3234374468e32cc528e1)
closed_76_36)

set_option maxHeartbeats 8000000 in
private theorem closed_76_38 : ClosedState 76 238 (0x40000000010000000000000000000, 0x20000000000780070000000000000000000000000) :=
(br 103
(k 6 26 0xb1116214638bb26ca1166162578770d11f4398a916a25c4e88f12627c374811aa2b4608608d114223c6394a182618d9)
closed_76_37)

set_option maxHeartbeats 8000000 in
private theorem closed_76_39 : ClosedState 76 238 (0x40000000010000000000000000000, 0x20000000000780060000000000000000000000000) :=
(br 100
(k 6 19 0x37cd112e2a4608cf0c12cc5288f12a10a24cb91ba3141726f87b1c233c609421762ccbd06f19e2946186e9be2444695e1a2224508950f627cd50e118a5a8d9)
closed_76_38)

set_option maxHeartbeats 8000000 in
private theorem closed_76_40 : ClosedState 76 238 (0x40000000010000000000000000000, 0x20000000000780040000000000000000000000000) :=
(br 101
(k 7 22 0x30c3a87d15e224294a71b218633cb306b81a568d10c10ae18c3788f12a29c4d8d91a238c8d0529821cc538af146344a10a5142224468db2d4224608931a238cbb0b512622c2d8c311a19e2a47d0af18233ca11b2648498c314a2a47188f1921b63e8619361b6518529665e8508c90fa62829c318c130c718970be2f43e8751b223c6486498a33c910490be2243f8a704e1f45d8ad0cf31420ca90c52f4518db274638b7)
closed_76_39)

set_option maxHeartbeats 8000000 in
private theorem closed_76_41 : ClosedState 76 238 (0x40000000010000000000000000000, 0x20000000000780000000000000000000000000000) :=
(br 102
(k 6 19 0x538b732c4989f0ee33c33c7095a19e448a10e10ea1dc4f89b1262846795e35c384b10b71ae5e8c91723546e8e3)
closed_76_40)

set_option maxHeartbeats 8000000 in
private theorem closed_76_42 : ClosedState 76 238 (0x20000000010000000000000000000, 0x200000000007c0020400000000000000000000000) :=
(br 86
(k 6 23 0x14e3744389f0e636c4587512a354709b21a22e4df0df1623746a9121be374b306c9563745c8fe176508a519e1b2628374d91be33c6d96a14a1c4408a716e33c6d8911a22d45c98e0dd364a9)
(k 8 27 0xd31222042d84110e224498a512a35c689be3846c8db1460d73643c8a11361bc438d5186628698d914a2446d8a718637c6b8e12a43742e4344a112217c4e87711e2a46c9be36cb104e8d33646e8591c227c2f86f0d91ba588c512a234374b911e30cb70d91421bc27cc512e2246186a95628c37cb11c22dc4889d2ec214498a11862743a8d114e174588d911e37cc10c51ba1ba5186295225437cb11a60c53046c89b1a61bc468dd2dc6d96a1822244889d1be364364ab13e3741ae314d91c2254698dd0dd1225a88d2dc1ae314b71be2d47f18613a1f45089f1a630c7094e01e98a608dd16e37ca52fc3140de1fcc107e1b46f82f1b2244a50d32dc6185f8c52d4364a91b63447098e1be2745488516a18e5b8bf1c22c4cf))

set_option maxHeartbeats 8000000 in
private theorem closed_76_43 : ClosedState 76 238 (0x20000000010000000000000000000, 0x200000000007c0020000000000000000000000000) :=
(br 94
(k 6 22 0x568dd0f635425430c5289524c338b911a21c3f8438d71661acad1b2344679be2844d86c8df28c2844d85d13e17c1f8531b21c45187d16e30cc70912a41626f8d918e5a848871186254bb0b514228c588a91b237cc1)
closed_76_42)

set_option maxHeartbeats 8000000 in
private theorem closed_76_44 : ClosedState 76 238 (0x20000000010000000000000000000, 0x200000000007c0000000000000000000000000000) :=
(br 101
(k 6 23 0x3141bc638b91163442a8790da12c6c94a1fc6d82e43981a568608b924431cbb05f9162ec6097a2a42fcab16233c618b7)
closed_76_43)

set_option maxHeartbeats 8000000 in
private theorem closed_76_45 : ClosedState 76 238 (0x10000000010000000000000000000, 0x200000000007e0000180000000000000000000000) :=
(br 90
(k 5 15 0x17625c4195a22c548951261b22ec26895162324438c319a6286c8d712a5084a9be2946e8db)
(k 8 27 0x33c6686d1062343789f0a62544285b146204458d31ae374142324468a31ba35ccb2ac1b20684f86f94e16c418811363746999223c32ccd0cb19a5086c8db19e5283344e99e29c4f8490da22c6e8db1ae37cab2b46a81b26a89d11e26ccf1b628c498dd1ae34cb1026ccf37c6986599a1be36c6995a364af0448cf37c658a913a3344b8d306c90e1bc548670ae34c688832b43643c8d31922a4a50811525389f0ad1b233c689561a2519760ab11e24c518d3122324df0ab32c4f8cf0cd19e6a8698b11be2bc4f8a92b4bf0bb0ae3646b85f93e17632447897196678518dd1ae1464f85725435ca50cf1ae374af1be608698790be28c5889f1a233c344af1b635c344bb0d51ae609860f60be1a46484b10e30c509963443645d946254334498db1463443d94a26c588dd19e354364428cd12e33c3c881106274658668d717e5d86794a1463e8dd304c5))

set_option maxHeartbeats 8000000 in
private theorem closed_76_46 : ClosedState 76 238 (0x10000000010000000000000000000, 0x200000000007e0000100000000000000000000000) :=
(br 91
(k 6 20 0x628a33046e88110e30c5386e9122b44f8a10334811ba6292e1765285395209b3345289715a3146e8a133c6d8698db14635c3c8a910230c5095e1761b4518a91ba2d46b8891b6558cb)
closed_76_45)

set_option maxHeartbeats 8000000 in
private theorem closed_76_47 : ClosedState 76 238 (0x10000000010000000000000000000, 0x200000000007e0000000000000000000000000000) :=
(br 92
(k 5 17 0x22c4e8d11426f835c529763544a8c53045a8344559be304498a30c21d44e8671ae2d4af14e2dc6d8dd)
closed_76_46)

set_option maxHeartbeats 8000000 in
private theorem closed_76_48 : ClosedState 76 238 (0x8000000010000000000000000000, 0x200000000007f0000150000000000000000000000) :=
(br 95
(k 6 21 0x912745497a1a43a87d1aa2bc354470ba234538ad12a294324bb16618e3546b80314e2945684b2ac15654986186354d3)
(k 8 25 0x1b63389d0e61f43644a8dd1ae1b6518cd08334cc510e0dd0de35c9b0c620c4a88d0c722c4485b12214e26c6385f36c126648db0fe5086288309e2546685b1222042b8630de3746b94a34cad0871363546e85b1222944986e8cf1a2354c512a3346b9520dd06726cc710a1ac478d715234cab025c6e98a498a11b631c4a8d510a2ac6788f30c3446a89311615c2f89b1123741ba648d133c478950dd30c1a224cc918654822cc929430cab1ae364af0678d3354488d90a51ba628c72cc3244286f09b204418910d61b4548af0be33c568ab0c51126b8648d52942ac568d71a2538b31465d834c8b1a228c5d8d51861ac344518c30d634ca118e1a2538698c918a1543c86d03e0c4318471222343b8a718e30c6786b1b2344ad0bb2a42a44e8770e6254468d314630c6c95e1a6364678c32ccbd))

set_option maxHeartbeats 8000000 in
private theorem closed_76_49 : ClosedState 76 238 (0x8000000010000000000000000000, 0x200000000007f0000140000000000000000000000) :=
(br 88
(k 6 25 0x15e2842a87111a214668d914623c539a22f4438771a60d93444a8a917a34cbf06a9a22f49d0bf2b46d85e96619a618508a3186374374b315a6286198e1aa2fc4688f15228c5985718e30cbb)
closed_76_48)

set_option maxHeartbeats 8000000 in
private theorem closed_76_50 : ClosedState 76 238 (0x8000000010000000000000000000, 0x200000000007f0000100000000000000000000000) :=
(br 90
(k 4 11 0x1aa2fc5e8cf15635c6e8a11621925d8db)
closed_76_49)

set_option maxHeartbeats 8000000 in
private theorem closed_76_51 : ClosedState 76 238 (0x8000000010000000000000000000, 0x200000000007f0000000000000000000000000000) :=
(br 92
(k 7 27 0x5f8910d61dc638cf2f46485e95a15a4a85b0c534c33cd1102354668a70648d117e29c4a8831aa5e9462ec6e89f0bb14629c408570de3746a9420be1925689d1ba12a354a32bc2bc1d86b14e334508c30ce20c488ad1ba204ab06e96231c4088914e354338bb19e27c354a11565986389d18a3245d96a1ba33c5e87716628c5f8b515a274a5)
closed_76_50)

set_option maxHeartbeats 8000000 in
private theorem closed_76_52 : ClosedState 76 238 (0x10000000000000000000, 0x200000000007f0000000000000000000000000000) :=
(br 111
closed_76_51
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed_76_53 : ClosedState 76 238 (0x10000000000000000000, 0x200000000007e0000000000000000000000000000) :=
(br 112
closed_76_47
closed_76_52)

set_option maxHeartbeats 8000000 in
private theorem closed_76 : ClosedState 76 238 (0x10000000000000000000, 0x20000000000000000000000000000000000000000) :=
(br 118
closed_76_11
(br 117
closed_76_21
(br 116
closed_76_27
(br 115
closed_76_34
(br 114
closed_76_41
(br 113
closed_76_44
closed_76_53))))))
end Case76
namespace Case77
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 77 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 77 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 77 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 77 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 77 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_77_0 : ClosedState 77 238 (0x400000000020000000000000000000, 0x1000000000005288052a000000000000000000000) :=
(br 84
(k 6 15 0x5f8751061cc4a8d1176176568a318629430cd5069942718294bb10e3547189714637cc10d312625c6e8d119a2fcc7)
(k 8 27 0xbf364478e91ba34c30ca50d510632c5b88f0b710e0943588f112528950f61a6498651ba30cb105297e30c6e8c91fc34c6f8970fa15c4086999616c6a95a39c14a30cdf1b215c458d30d91dc738970dd2546486e95a5a8508e70d62545f8651be20434cad0e616e32c971d223c648c31ba5d8738b50d62ec458dd186488408b50a21f43b8831ce30c5b8bb0b7294176478832c44b89133417e6c89f1ce244658c3176374d10d516e27c3244491e1ec4385a94a204458cb15a1f4689c60ca38c5a8cb18623c6e8688e32b4364668dd2c46a9460f639c5d8c310e2dc6e8698da3446686886d38c6a8748d31ba38cb529c374718d31461b43b88f0d310a3d881162192568518811622b4870d31d2374a70fe16e324568d110e4f8719aa14e38cb50d31760b43d8631c63545a8d12942b44f8d132c6f98215a20c6585911e34c1766c8e31a2528bf1aa1a65a8689261a253838cad16e294688d5304c7))

set_option maxHeartbeats 8000000 in
private theorem closed_77_1 : ClosedState 77 238 (0x400000000020000000000000000000, 0x10000000000052880522000000000000000000000) :=
(br 87
(k 6 24 0x4489112a31c718dd1aa2d43a47189f1ba608608b51aa5186a8b537c3a4bf0c132c3a45b82f0862143086d0661343e8911a615c458dd0d62fc668b51c6508668bf142204498c93441a6428751aa31c6f89517e548d9)
closed_77_0)

set_option maxHeartbeats 8000000 in
private theorem closed_77_2 : ClosedState 77 238 (0x400000000020000000000000000000, 0x10000000000052880422000000000000000000000) :=
(br 92
(k 6 20 0xaf12227c378b223c688dd0d630c2e8a30cb0d65f86c8c729c364b11ce18238ccd1d2324364578e318632ca1)
closed_77_1)

set_option maxHeartbeats 8000000 in
private theorem closed_77_3 : ClosedState 77 238 (0x400000000020000000000000000000, 0x10000000000050880422000000000000000000000) :=
(br 109
(k 5 19 0xd32c43988b12a214488e90619021cc4795228c658ad1a22e47382dccd1be34c7495e29c6a8e3)
closed_77_2)

set_option maxHeartbeats 8000000 in
private theorem closed_77_4 : ClosedState 77 238 (0x400000000020000000000000000000, 0x10000000000050880420000000000000000000000) :=
(br 85
(k 7 25 0x1823643689112a32c364d10a21b23a43f90612a438e30d129c498e706b1ba15c3b8871c632c698e728439cb10dd1c65c8c3048996304418c314e38cb51aa0f22bc4a8891221cc498551a625c538e916e364df0d90e637c358951a65281be3c9b22bc4f8a5186344658e71d25f8699b618220c7389316a29c6f8dd18634cc7)
closed_77_3)

set_option maxHeartbeats 8000000 in
private theorem closed_77_5 : ClosedState 77 238 (0x400000000020000000000000000000, 0x10000000000050880400000000000000000000000) :=
(br 89
(k 7 21 0xc915625c448d30e91b21442e88b1466088d04f8d5304698d92bc12e6c8e71a61fc348712442dc638970fe1824887497e38ccd05b99a364930368750366c8e91c63746986a95e334354b912639ca10d336c122668d537c334638b930c324158950a216c6e8669261be618c72a4254518870a21fc498d50d32a42e8e30c7304618df0c127c6d8e92b41be364671a619a458a90c32b46e94a12a2144b8ad0df294518c71ba39cbb)
closed_77_4)

set_option maxHeartbeats 8000000 in
private theorem closed_77_6 : ClosedState 77 238 (0x400000000020000000000000000000, 0x10000000000050880000000000000000000000000) :=
(br 94
(k 7 18 0x568e91861a6428c90cd25c488cb0cb31c364688e91425b8e30669423443989f0d12b421ccb1d2608738db1a630c658d91c6344a30d31b630c4b8a10ea3a438c6d946364428c92a4304658e91b2294438cd1b639cb50d115631c7182a96a28c3a4a917236c698d92bc334698591722a4748d11b2588618c71b639ca7)
closed_77_5)

set_option maxHeartbeats 8000000 in
private theorem closed_77_7 : ClosedState 77 238 (0x400000000020000000000000000000, 0x10000000000050800000000000000000000000000) :=
(br 103
(k 7 30 0x3a4d30b222c3f86d1721445b8930ca2945987510630c6a8dd1ce31c12e39c429a638c638d517224c6195a10a31c7917e1a631c39869926224428a513e2cc6e8c917e548951960e62fc5b8c910a254638e71ba5d82f4d318e22c658891820b4468b712a2fc6e8d528c31c4a88d10e20c558d50f622c428a31ba39c618bf16e538db)
closed_77_6)

set_option maxHeartbeats 8000000 in
private theorem closed_77_8 : ClosedState 77 238 (0x400000000020000000000000000000, 0x10000000000050000000000000000000000000000) :=
(br 107
(k 6 16 0x1a6244438a11162946e8c71b63442dccd0cd16e5882d4a518e3446e97619a36c5b8dd18e518698db16e30c638dd1d2598cf)
closed_77_7)

set_option maxHeartbeats 8000000 in
private theorem closed_77_9 : ClosedState 77 238 (0x400000000020000000000000000000, 0x10000000000040000000000000000000000000000) :=
(br 112
(k 6 23 0x23c56982344618791160c12eca912a2846c86084311630c678b72cc364870d92e45f839946083304ab0d929c2dcdb05b99a364930db0e624c5e8a313e2445987514e2a4558b91a2364af0b71926e8d7)
closed_77_8)

set_option maxHeartbeats 8000000 in
private theorem closed_77_10 : ClosedState 77 238 (0x400000000020000000000000000000, 0x10000000000000000000000000000000000000000) :=
(br 114
(k 7 24 0xae27c598d90d11b23d881146194344c111e182334871aa1c23047f07d12a2fc6a8af11e35c408c32ac678931be1822ec5b85710a22c6f8cf1263846c8498d92fc2ec810691b2578cd2843046f8d51b22cca90c11aa1bc304ab1865c85d8df1562e4608cd1ae5886b8a119628c498c716223c5c97a17e334688c318e2ec578d71be5384a88d11e1c4458bb1ae20c5e8a918629cb5)
closed_77_9)

set_option maxHeartbeats 8000000 in
private theorem closed_77_11 : ClosedState 77 238 (0x200000000020000000000000000000, 0x1000000000043028c103000000000000000000000) :=
(br 96
(k 5 14 0xdd13234432cb50aa1dc2d49309f10a1f44c89d19a5384f8dd3543a4bd14a17a3445795a13a5b8df)
(k 8 24 0x5b8cd05e2944b8d71462044986b1ba0d72dcdb0fe39c6f837c6e8b51b2354cb1ae3346d96219628c648cd0e21f46b8590fe294748e72fc0d72dc528db364588930d920c3b8e719a354a70b71ae3344683a46a8f22743b89310625c588c92043f8df17e374739761b216a20c74962204428db0b517e244328551b666837c459963f83c9761b66486d8c916237c6b95a4f82c4748933244e8a716e35c658d50df1965d85693e3746c95e0b73541aa4c90a1764e835c6d96e6684291a1261fc368bb2943644e8df1ce2fc6b8db2d43546c95e374b30df1d23346d8870f2264528ad1ce16a2b46f94629c146738a715a578649766885f84e8e729c17e6d90a0563e8971221d25888d06d946598739761a229c5986f12e194418751b2578d50d51d20be5d8af1924f8688d513e21c7395a08b13a27ce915a354cb06493e1844186f19a36c658870d129c930ad294bd))

set_option maxHeartbeats 8000000 in
private theorem closed_77_12 : ClosedState 77 238 (0x200000000020000000000000000000, 0x10000000000430288103000000000000000000000) :=
(br 98
(k 7 20 0x7389310e1dc748cd049992334528d52dc24cd70b30ee0ee408d72bc25c668c10862c4568a52346885b8d51a2294a30748ee3d8688e71ae24c448b10c91a25992216e1dc7385716235cb507f0da164608b51263a45890616e3544688315a3445197615e6e8518e919a344738d529c3547488b1262c4bd)
closed_77_11)

set_option maxHeartbeats 8000000 in
private theorem closed_77_13 : ClosedState 77 238 (0x200000000020000000000000000000, 0x10000000000430288102000000000000000000000) :=
(br 84
(k 6 18 0xd92fc6f8c91322d45e8350c91dc6a8a515a3141cc4f97612e3545689916a1dc478691be6586d8bf1a23643b8dd2cc488d7)
closed_77_12)

set_option maxHeartbeats 8000000 in
private theorem closed_77_14 : ClosedState 77 238 (0x200000000020000000000000000000, 0x10000000000430288100000000000000000000000) :=
(br 85
(k 7 19 0xd13346e8689821ba5a8890c91a2628831aa10a3546c94e10a3649f0d11663243346c8c927c354ad1225e84f8b31a2738df09f1b22f44b8791be2d4a90dd1b237c738bd1825f82c8b514e27c5f9ae1aa2346e8d713237c248b71b2578db)
closed_77_13)

set_option maxHeartbeats 8000000 in
private theorem closed_77_15 : ClosedState 77 238 (0x200000000020000000000000000000, 0x10000000000430288000000000000000000000000) :=
(br 92
(k 6 17 0x344af19a2dc6c8cb06895e39cbd0bd24c334b10e71a2116344ad0fe2c45a93e16e2c42c89f12e3a45a94e1ce5d8dd0cd314344478890d13244c8db2ac2946598218a374a9)
closed_77_14)

set_option maxHeartbeats 8000000 in
private theorem closed_77_16 : ClosedState 77 238 (0x200000000020000000000000000000, 0x10000000000430280000000000000000000000000) :=
(br 99
(k 6 19 0xd10d624c5e84c8b22246704c8c92d46a8d70d21f432cbd22c3745e8d51165786b91a1aa2f4a708931429c5f8c51ae528648df14a36c6296e1be3146e8d11ae5985b8cb1ba5c8738c51a23746b8cb1725d8a9)
closed_77_15)

set_option maxHeartbeats 8000000 in
private theorem closed_77_17 : ClosedState 77 238 (0x200000000020000000000000000000, 0x10000000000430200000000000000000000000000) :=
(br 103
(k 8 30 0x6d88110625c46839ca70d21f45297a0c63443e8750b21a44187912e3a48706094e35c4316227425c668b10c61f4448d713a3d8608ee1fc2948f07114e6582f44694e36c658811621fc9f0b117a17c4b89f1a22946b9520c129c4f87f1ce32c3a46692e2a4b90cb1a239c3f8d72ec3343f8a51ce2ec6d8d70c6498df05d91a18c4f8d113a1d44987f1ce1a239ca319637caf0af0a7172294c112e39c6f8bd31424c348751be25c5d8a30c6294448bf1b62bc6588b2dc2f46298e1261a42987d15e2a44c8d117e39c638831be36cab)
closed_77_16)

set_option maxHeartbeats 8000000 in
private theorem closed_77_18 : ClosedState 77 238 (0x200000000020000000000000000000, 0x10000000000430000000000000000000000000000) :=
(br 105
(k 7 26 0xc73146e8911462e4478e71b618a6488b19612e22c208190ee36c488af0c5234428ab0d2204498cb1aa5e87499e1924f8638db1d223c6e89114e33c4f86295a22c6b95218a35c6a8bd192608648c719627c6b8cf21c33c578ad1ae27c5e8db2c43142388f0da214418930f21c4408c119e1a4438dd152224588a711a5283549710e13c388911ba27c17a518d52bc548a511e31c6b96614a374bf)
closed_77_17)

set_option maxHeartbeats 8000000 in
private theorem closed_77_19 : ClosedState 77 238 (0x200000000020000000000000000000, 0x10000000000420000000000000000000000000000) :=
(br 112
(k 6 19 0x304518871ba6282c4af22c6a8c91be19e3345c8bb29c488698b92f42e4608dd2a43546e93e3641244585f19225c528df1ba598628d51ba2cc2b49f2dc29c6a85d11237c578c91522dc598dd2ac2f4bf)
closed_77_18)

set_option maxHeartbeats 8000000 in
private theorem closed_77_20 : ClosedState 77 238 (0x200000000020000000000000000000, 0x10000000000400000000000000000000000000000) :=
(br 113
(k 7 20 0x1965e8a51ae3144e8122324bd18a2a46898e35cad09d14a2b44c8711c228c5989f11a32c6796e304364688c112e35caf0c70ee2745286496e3846989718a304b909d1ae2ec548b929c314678bd1ae558df0314559922445196e37c6388b17a29cb5)
closed_77_19)

set_option maxHeartbeats 8000000 in
private theorem closed_77_21 : ClosedState 77 238 (0x100000000020000000000000000000, 0x10000000000602a00803800000000000000000000) :=
(br 101
(k 6 14 0x2dccd1862d42f46793a11e38c6795e224588dd0b118627cd90bd1123643e8730e239c718af19e344970e716a24c628811322c45e8cf1c65c8c9)
(k 8 25 0x6893a19c468790b72cc7199a0b3334e50e319e2cc708c91fc0f2264688e51c6668e72041ce598cf17a384288e324c3945a8971c23d8668e512a2cc5a8334648812cc448bd1ec288324cd1ca508e11c6578142579ca6a8728b50cd0ee1d43086d1c25b8c920c3941025999a2f4148831c610638c5e8890e21743495e0b3334b71c24f86a8cf0711321a4bb0d519e4b8950e50f22144b9021ca5e8678bb0d238c9f0f61aa518e12e40d12cccd1ca28c5e8e11ce1ca578c91aa628324708e3334ad0679ca588678bb1120e12bc6695a2cc0ae57926284728679721c24f8b50e331458857906344c10b30b523419e5e9463245b8a10bd1ec568b111e354739860b530c4e8ad1a23343984993e22c588b90bd19a1f43c89d0ee5b8990b72242f4830e5234739b204e86f0fa23ccf18a728c31123646484b9c2354dd))

set_option maxHeartbeats 8000000 in
private theorem closed_77_22 : ClosedState 77 238 (0x100000000020000000000000000000, 0x10000000000602a00803000000000000000000000) :=
(br 83
(k 6 15 0x728689761cc7185d95e24c628dd05a9ca658618bd3643745a96e1c63546e97215a1cc1d8511261b4428b933c708e7)
closed_77_21)

set_option maxHeartbeats 8000000 in
private theorem closed_77_23 : ClosedState 77 238 (0x100000000020000000000000000000, 0x10000000000602a00802000000000000000000000) :=
(br 84
(k 6 18 0xbb1c2254428ad1262d44c8d10e129c2ec5095e20c6c8c504b99a2bc678578cf284448d114e2ec6c99617a2d44b8cf1423546c986186588dd)
closed_77_22)

set_option maxHeartbeats 8000000 in
private theorem closed_77_24 : ClosedState 77 238 (0x100000000020000000000000000000, 0x10000000000602a00800000000000000000000000) :=
(br 85
(k 7 25 0x669661bc478b916225c388d115a1ca2a8731c61ca364688e3274364bd1aa1ca5388919238430c4b8a71062f4c10d118a23c3d89712638ce70cd1ca364718bd2bc0793346299630c3588510621c448d91623545e845126264608d11ba384a90cd172324398970d23845e85f1123446c8dd14e39cb7)
closed_77_23)

set_option maxHeartbeats 8000000 in
private theorem closed_77_25 : ClosedState 77 238 (0x100000000020000000000000000000, 0x10000000000602a00000000000000000000000000) :=
(br 95
(k 7 20 0xbd18a214518a11c219c6587b13e20c5c8cf0c310a234348711561b4678d51663745c8b139433c708334c514e394378d119e1f45c92628c394a116225cc10bd1123846089d0ba204224ab18619e3f8c50e52c46e95211233c5c9320c5204588e11961e4608708b12a44c8a10991c25995e1322746a8e51ba5d8e7)
closed_77_24)

set_option maxHeartbeats 8000000 in
private theorem closed_77_26 : ClosedState 77 238 (0x100000000020000000000000000000, 0x10000000000602800000000000000000000000000) :=
(br 105
(k 7 22 0x13e364148610ee1ec708cd19e1ce2d4508cd1322143d95a25c2bc668b525433c6a84b12e2bc6187712a2847095219a5582e88716a1ec558cb19a2644a9723042d4388ab1c23046691a2fc32c578cd13e3045f883314234628d51c25186a8bf12e588e5)
closed_77_25)

set_option maxHeartbeats 8000000 in
private theorem closed_77_27 : ClosedState 77 238 (0x100000000020000000000000000000, 0x10000000000602000000000000000000000000000) :=
(br 107
(k 6 19 0x3a8330f234434c6c8d113e5a88f1421a64e86c9162dc598dd0af1662fc6189f10613a364689426086995a16a2f438845132344498cb16e2aca705b9b220c5f8d31ce254a307f13a2b4428a30b6204348bf33c6a8e3)
closed_77_26)

set_option maxHeartbeats 8000000 in
private theorem closed_77_28 : ClosedState 77 238 (0x100000000020000000000000000000, 0x10000000000600000000000000000000000000000) :=
(br 109
(k 5 15 0x589a61b25786c8d322c5b86a92e1b25685f98a1b2548698d91aa518b319235c6e8e3)
closed_77_27)

set_option maxHeartbeats 8000000 in
private theorem closed_77_29 : ClosedState 77 238 (0x80000000020000000000000000000, 0x10000000000700600200000000000000000000000) :=
(br 87
(k 6 22 0x729462dc3088b13e1463e8db1ae3344085b90625c36cad1be1a2384c50e11be6782dcc719a19e31cad11e20c5f8dd18a36cc906696e37cb10b91923344a8d118a374a70b538c37c5f8c51b638cab)
(k 8 27 0x19637c30c5f8c71c2344679461864589706194637ca10a314a37c508990fa23c498971c25b86f8e10fe33c5c93e0d117e30ce50a21e4408df0dd1b62e4a110e1be4482dcd1186458cf12a27cb30df1961be528d11c2628e30b711e24c6d82d1c2294678bf3241323145c8a532c394638e32dc4f8c916628c6f8db2d436c5f87b0fa1fc618e10618b336c709ca1b65a89f04596e418cf18a344bd07094a1d44988918a32c4b8911a22642cc4c8db2d45e8e32ac186648c50c51c26f87b0fa32c36cb506496a314e30db1865e8b92b437c7287295608b12a6f9ba194688cb19e1f437ca50df2dc4f8890e51be2f4628db2d46496235c1225586b0b712e5888f16a21c568df12a19637c5b88f1261b47293e162508cf18e2f44482f4991626186799215a2e4658b512e37c6b94638ccd06889d15a3147912609d1e4678d1106668659862f42fc678c31c2518b717235c2dc8919238ca7))

set_option maxHeartbeats 8000000 in
private theorem closed_77_30 : ClosedState 77 238 (0x80000000020000000000000000000, 0x10000000000700600000000000000000000000000) :=
(br 93
(k 6 19 0x16a384384c50fa35c6689718e19e264911420972c44c8a51ae384b717a0cb31ce30e31ae32c678990f2394528e1172518628911c62e4a70df146598708c514235cbf0c5172578dd)
closed_77_29)

set_option maxHeartbeats 8000000 in
private theorem closed_77_31 : ClosedState 77 238 (0x80000000020000000000000000000, 0x10000000000700400000000000000000000000000) :=
(br 105
(k 6 30 0x19e418c92f45c83585b0be2042689511630c3389119a568891321cc658d71c617a5a8850a336c4f85692615a55833ca315a27cb30ad19e2044a85d0962ac4f89310635c668e32bc1726597619627c5d8db29c6f8e5)
closed_77_30)

set_option maxHeartbeats 8000000 in
private theorem closed_77_32 : ClosedState 77 238 (0x80000000020000000000000000000, 0x10000000000700000000000000000000000000000) :=
(br 106
(k 6 15 0x538c90fa19e34cdf0d3166578ad0b90e21f4508dd1064b8bd1961a632c5886b12e27c458a713a2445e8dd2ec5b8d7)
closed_77_31)

set_option maxHeartbeats 8000000 in
private theorem closed_77_33 : ClosedState 77 238 (0x40000000020000000000000000000, 0x100000000007800c0032000000000000000000000) :=
(br 92
(k 7 26 0x38c2d9421743f8711861867084d0a313e4385b93a2942dcd915216e36c2e86f0da2f4709aa16e4a86a8a310a31c790d515e254358d91521e4930d52ec2dc708e31861fc428a914631cc111e18227c6389113a294618832fc364719ba13a164628c10ba28c4786197a0d92dc5e95e4b8618bf12e18c388dd15e23c4389d1b65a8708c313a2546c8a90f22d4d1)
(k 8 24 0x6d8c71c25e8791c61962643e94a20cc312a14e294388930fa254368911aa384c111e37c5b8214468df30c35c951265d86386512623c6086b97a2ec9f0bb0bd0f627c5d94a274488d91b628c6f8e116e5083846096e1fc468d70b717a3047092631c5388b10613a618df14a2ec182708d911620c348a518e35c6193e23cbf0cb14a38c1dc358bf0fa6182e8df1323047196e1c65d8508c31824386c8e329c2ec4c93e1aa38c8b0bf1ae4a88f1b65a8718a110a1fc6f8991820cb2dc5e90223c6385e8c32fc38c6193e16a30ca73142945d88f1261ec638a112229c4e87510e14a658df16e2d4d10639a23046d8c51c66e832c4887d13e1bcc30e63644988f0e31865a86594a28c13e619822f4508294c31b23746097e17e708d51ae5487187b1262646d8a71ba2fc6284c8bd2ec708d10bd17e38468952364af))

set_option maxHeartbeats 8000000 in
private theorem closed_77_34 : ClosedState 77 238 (0x40000000020000000000000000000, 0x100000000007800c0030000000000000000000000) :=
(br 85
(k 7 17 0x528d70cb354408dd1c21966086e8e11ae508708dd1b635ca90d50b21fc328950f237c548d71c25f86093e1b6384548bf1b2578658af1b66285f87512e374408a513e1dc5a8e318a5c8538d91823845f8d70cb2945c9860d23145b859186384c7)
closed_77_33)

set_option maxHeartbeats 8000000 in
private theorem closed_77_35 : ClosedState 77 238 (0x40000000020000000000000000000, 0x100000000007800c0020000000000000000000000) :=
(br 88
(k 7 18 0xd9384468d71ba1c223c3d8d913a35cd10fe1423745c8df21c35ca50b71b235c3a8d528c3745188311e37cc10d115e3545f8e129c2fca90e11be2fcc50c52f42bc538b712e354528dd36c1ba5f8d518a36c5c86f942364ab)
closed_77_34)

set_option maxHeartbeats 8000000 in
private theorem closed_77_36 : ClosedState 77 238 (0x40000000020000000000000000000, 0x100000000007800c0000000000000000000000000) :=
(br 89
(k 7 23 0x618d717e2acc10618bd3044e88712a234b71462146f8db0b71be35cdd08d1b22dc6e8df1b64c86194a0c32dc608a3132374b90b71b23846f8b522c1be5f8b90dd186608db1ae5486c8bd1b635cb10c31c62e47098e1ba35c708b53442144f8e317a374bb0bd1c236c6b8911b2344af)
closed_77_35)

set_option maxHeartbeats 8000000 in
private theorem closed_77_37 : ClosedState 77 238 (0x40000000020000000000000000000, 0x10000000000780080000000000000000000000000) :=
(br 102
(k 6 17 0x1b6488d71a21c23146b98227c528304c313e2dcbd0d120432c428771022f44f8d7264234628991a2384a105e8ab14a658c12a432c5b8972bc35c689621ae344528c715e5986d8bf1a25c8e3)
closed_77_36)

set_option maxHeartbeats 8000000 in
private theorem closed_77_38 : ClosedState 77 238 (0x40000000020000000000000000000, 0x10000000000780000000000000000000000000000) :=
(br 103
(k 7 16 0x1323746d8c5077182354a113a0ee23c438a51ae354609621824983c8c71be35c498c12ac2c45d8dd18a5f8cd0db14a3145d8bf27c17e658c51ba3445089f126264668d510e35ca908d17e35c558cd17636c589660991526589319a2fcc3)
closed_77_37)

set_option maxHeartbeats 8000000 in
private theorem closed_77_39 : ClosedState 77 238 (0x20000000020000000000000000000, 0x100000000007c0000600000000000000000000000) :=
(br 92
(k 5 11 0x18e182438b715629c5784395218e568db06715e4f8e1)
(k 8 28 0xd91c23746a86b88b19e3846a95a2743444f86f1121ac6d88d12e2443087111e254658c71aa384b70df14a618618d71ba384a906c8d1196294df1b6384364a911a5585b8ad1160ad1565b8dd11a22cd9324384c506286598e1aca905198a3546489f0be528df12a24c6c8d70911aa324528d91ae5586a9c26986487d1ae22c4b8931a61a2638354c91ae374a91c230ca70528e120c408990da2443f8cf0a53243148f0d530c6885286b0da1e4378d11aa1aa618992845987095a1060fc6285f15a264598771c2548294c91061bc2e8d51261fc368ad0a23444c94e37cc1034cd525437c6a9421fc4985091a2243088f1c21be5681a66a99e374a90df274638344cf1c2538709821be20c638dd1c25b86f8d3196558db1b2578374d51be314638950911ba2b4b70c520c314d114a11e1dc4a8a51463146a8d33240fa648af1ba34c288d529c24c578d914a20c6e9561425486f8c51ba1ac6a98636cb5))

set_option maxHeartbeats 8000000 in
private theorem closed_77_40 : ClosedState 77 238 (0x20000000020000000000000000000, 0x100000000007c0000400000000000000000000000) :=
(br 93
(k 5 15 0xd72b45189d112314638a10c732431c9f09d15a3843047095e1c24f96e1b23146a96a30c6f8dd)
closed_77_39)

set_option maxHeartbeats 8000000 in
private theorem closed_77_41 : ClosedState 77 238 (0x20000000020000000000000000000, 0x100000000007c0000000000000000000000000000) :=
(br 94
(k 7 21 0x1b231c418a10c22dc2dc9d126344678c10fe32c31ca50a513a24c3e8c519633cc90a528c192638d90ca23c6a8cf1ae384a90c91521ec528a30aa19c458731b22cc4a8d12d45585685506e18c218490c222c6787313e28c548e11a22ac6c95e196384b9)
closed_77_40)

set_option maxHeartbeats 8000000 in
private theorem closed_77_42 : ClosedState 77 238 (0x10000000020000000000000000000, 0x100000000007e0000400000000000000000000000) :=
(br 92
(k 4 15 0x9733c6a8ab14a2dc4e8c510628c618b31ba608d9)
(k 8 21 0x4e88f0ca254528d737c1b25d89f1922a44a8dd1165681b2569764b8648bb1b22a46e8d728c1ba428d912637cc10609262843a8d9192344b30a31822542546d95a27c648b330c24c33c851b61a4508c91ba628304b310635c364ad10a28436460986314d506a8c50fe2cc5d87510e35c428df24c508cd0bb28c33c509525f835c4b8df06a34c9d0e610a678bf1261be4f83c9322c4176568c51261be5894a2241265f8c312e2b44f89d18a2a4d51ba53820c4c8d52b43c8931122cc364c310e2a4182679923443649f093142334bf1ae1be2c44486917e24c6b94e374ab06b9be0db33c688d70e25683a8ce37433c498df1ba6084b8752cc5f8374c13141b6568c117e3144999a1b63146b9460cd13236ccf17e2ec628b11262246e94e18237468956364af0ad1862242f87b0ce29c528db16614a6f84a8b31b6558971421be3046695e182518d518a374b7))

set_option maxHeartbeats 8000000 in
private theorem closed_77_43 : ClosedState 77 238 (0x10000000020000000000000000000, 0x100000000007e0000000000000000000000000000) :=
(br 94
(k 6 18 0x27c4b88715a214458d119a19a508ab1b62dc5f8b90bb17e5486d88516e2e46c8d117e5785d8970e6274588c31aa538c5)
closed_77_42)

set_option maxHeartbeats 8000000 in
private theorem closed_77_44 : ClosedState 77 238 (0x8000000020000000000000000000, 0x100000000007f00802a8000000000000000000000) :=
(br 86
(k 6 16 0x3746b324618510b21ba508d70c31b64f86d8d92ac19a324db1ba528d30cd0e63245289f11634cb106d8c3284428931a62c4c50a71323246d96a13e30ca9)
(k 8 24 0xc91b628c6b83587f102254c310a354196618710d62646a8dd14616c438628db196214a10c3244314cd11235ca91a21ae3748d0dd1322242885f1ae354528658d12146d96a16a35c688d51b609336c6594a1aa4597e1963246d8618dd12e28c2c8631a2628990cd10e374a912a1921cc348990a21242f86b13a2546d96a07711e658d91b6528668db12a2d49f1aa1b23443f85b0d21cc528c52fcb10cb18a27c478dd1ae698344db0e63346b8dd0a51ba5a8d50cd17e3246a8db2c46994e0cd17e1a448881132688d712e09514a3389d1126382d44e8993446c94e1943882f8cd36c3446d89115235c5a93e0d714a659423543342a87913a2d42889911e2845f88711236c6a96216a0dc348470ca25c4188f1322843f88113e31c6a8d730c1b6668dd34cab))

set_option maxHeartbeats 8000000 in
private theorem closed_77_45 : ClosedState 77 238 (0x8000000020000000000000000000, 0x100000000007f00002a8000000000000000000000) :=
(br 103
(k 5 16 0x8b13a374688688dd19a5386893e2544787b14632c618d51121ba30c669521aa344ab)
closed_77_44)

set_option maxHeartbeats 8000000 in
private theorem closed_77_46 : ClosedState 77 238 (0x8000000020000000000000000000, 0x100000000007f00002a0000000000000000000000) :=
(br 87
(k 7 23 0x771ba1c42986711e34cc91b610a2fc9311a35436c990c50a219c3c8751ba28c6989911a354b10cf1aa4f86d8650ce2644689f1ba354a10628d132c4f8990ca18c0c8410d220c498d51ba548648d51322a45886d0ea374a709f1ba3546d96a35c16a688dd1a633c1149f0f22842d4891021946d9560a70ea264c91ba1ba508511161b425cc51ae568d9)
closed_77_45)

set_option maxHeartbeats 8000000 in
private theorem closed_77_47 : ClosedState 77 238 (0x8000000020000000000000000000, 0x100000000007f0000280000000000000000000000) :=
(br 89
(k 6 20 0x529b635c2c4508651526a81dcc314a2fc1a8d511628c448d3162628699ba0a5334cf0294cd1866d8dd1a635c498cf0cd2a42d87111a5686e8b11223149f0cf1b6578618d71ba3146d96a31c2b4d9)
closed_77_46)

set_option maxHeartbeats 8000000 in
private theorem closed_77_48 : ClosedState 77 238 (0x8000000020000000000000000000, 0x100000000007f0000200000000000000000000000) :=
(br 91
(k 6 21 0x6e8374c50c22443189d0ca364c912a0d128c618b51122442f89f12a3346c89d2c41cc3b9b61ba538c714a12e1b44a8cd1a2294bf0d717e224638c51b6598528cd1666786884712e31c598cf13a214578a11ae374ab)
closed_77_47)

set_option maxHeartbeats 8000000 in
private theorem closed_77_49 : ClosedState 77 238 (0x8000000020000000000000000000, 0x100000000007f0000000000000000000000000000) :=
(br 93
(k 6 23 0xaf08217c408a90ca1bc368bf0d231c6b86494a0c714a649422cc568649861aa588314c916235cb70d129c294598d52d4518dd)
closed_77_48)

set_option maxHeartbeats 8000000 in
private theorem closed_77_50 : ClosedState 77 238 (0x20000000000000000000, 0x100000000007f0000000000000000000000000000) :=
(br 111
closed_77_49
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed_77_51 : ClosedState 77 238 (0x20000000000000000000, 0x100000000007e0000000000000000000000000000) :=
(br 112
closed_77_43
closed_77_50)

set_option maxHeartbeats 8000000 in
private theorem closed_77 : ClosedState 77 238 (0x20000000000000000000, 0x10000000000000000000000000000000000000000) :=
(br 118
closed_77_10
(br 117
closed_77_20
(br 116
closed_77_28
(br 115
closed_77_32
(br 114
closed_77_38
(br 113
closed_77_41
closed_77_51))))))
end Case77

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro p hlo hhi r hrp h3 h16 hx
  have hp : p = 73 ∨ p = 74 ∨ p = 75 ∨ p = 76 ∨ p = 77 ∨ p = 78 := by omega
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact solve_one 72 (by decide) (by simpa [Nat.shiftLeft_eq] using Case72.closed_72) r hrp h3 h16 hx
  · exact solve_one 73 (by decide) (by simpa [Nat.shiftLeft_eq] using Case73.closed_73) r hrp h3 h16 hx
  · exact solve_one 74 (by decide) (by simpa [Nat.shiftLeft_eq] using Case74.closed_74) r hrp h3 h16 hx
  · exact solve_one 75 (by decide) (by simpa [Nat.shiftLeft_eq] using Case75.closed_75) r hrp h3 h16 hx
  · exact solve_one 76 (by decide) (by simpa [Nat.shiftLeft_eq] using Case76.closed_76) r hrp h3 h16 hx
  · exact solve_one 77 (by decide) (by simpa [Nat.shiftLeft_eq] using Case77.closed_77) r hrp h3 h16 hx

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1.result
