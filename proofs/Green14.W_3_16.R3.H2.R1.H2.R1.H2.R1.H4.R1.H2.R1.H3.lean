import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Proof of Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H4.R1.H2.R1.H3
-- Credit: @GusEllerm

/-
Branching certificates for `Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H4.R1.H2.R1.H3` (single unequal reflection pair at `p ∈ [69, 72]`).
Lane-parallel bitmask unit-propagation engine with mirror folding adapted from merged
`Green14.W_3_16.R3.H2.R1.H2.R1.H1` by @bigdegenenergy / Michael Siebert.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3

def F0 (P0 : Nat) : Nat :=
  match P0 with
  | 68 => 0x3ffffffffffffffffdffffffffffffffffffffffffefffffffffffffffff
  | 69 => 0x3ffffffffffffffffeffffffffffffffffffffffffdfffffffffffffffff
  | 70 => 0x3fffffffffffffffff7fffffffffffffffffffffffbfffffffffffffffff
  | 71 => 0x3fffffffffffffffffbfffffffffffffffffffffff7fffffffffffffffff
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





namespace Case68
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 68 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 68 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 68 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 68 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 68 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_68_0 : ClosedState 68 238 (0x400000000000100000000000000000, 0x2000000000000055995108080000000000000000000) :=
(br 95
(k 6 16 0x1d231c408991b638c670c316a36c5693a19a37c4a88311a19a398471563a4638f21c65186d92e1d231c718431465985885f1361cc5989714230c748fa1d211c598ad0fa31ca9)
(k 8 24 0x31c498db15226c5b8670ca39c478b307b10a28c468770ca39c698e33342ac738cb3541666686597a24c528fa1c634c970e31963546906f97a1ce34c428618db2943b99a1ec359420d332c5b8df19a26c37c3e89b1ce558638791be2ac8f0e316e26ca30b725c2acd50cb0ce1bc3d8e716e30ca12c412a5e8a318e18e39c618cb2c4718619aa40823c6199619630ca31aa1aa1d45490215623c518d31ce4e8970d51961fc4b8df0de39ca11b65a8618ab1aa1aa2f47d0c711e25c6a8db17a2dcb10cd2944686590219a508698cb17a28c668f60a1334b33a41c623c508db2d45986d97a3a4334518830d231c4a8e90f6354b116e4c8718d30e626c3a86992225c354a10ae1e4748bd09319a5a8b71b6538718df0b110a254539a618e3c8718fe0508951ec409a636c619660d32cc5b8e318e4886993a32c244588e31b637ca30d33a46a8498b125c244698db2d4ad))

set_option maxHeartbeats 8000000 in
private theorem closed_68_1 : ClosedState 68 238 (0x400000000000100000000000000000, 0x2000000000000055995108000000000000000000000) :=
(br 79
(k 6 13 0x1664299a1a47389305999a408970e9196184478db11a2047394a04b996698c31d25e8618df2b415a698c31aa548bf)
closed_68_0)

set_option maxHeartbeats 8000000 in
private theorem closed_68_2 : ClosedState 68 238 (0x400000000000100000000000000000, 0x2000000000000055995100000000000000000000000) :=
(br 87
(k 5 20 0x95136748e712630ccd0c32d43c8bf14a37c37ce31561d25e8749221d25b85b8ab1c64b8548df27c30ccb)
closed_68_1)

set_option maxHeartbeats 8000000 in
private theorem closed_68_3 : ClosedState 68 238 (0x400000000000100000000000000000, 0x2000000000000055995000000000000000000000000) :=
(br 92
(k 7 22 0x6709b1965784308e1ac3d8e31222f45586f8b51c630c6f0bd08e2d44789b0de1843f8630d638c6392e1aa27ca70e31be2ac3689b15230c6a97e0bd37c668d51e4334308a90d62f47185198e30c7d09919a1ec468bf2740be6f8e71c6274a50e7186354ad0659be0cb37c6689f0d610c498be29c7389b186588db)
closed_68_2)

set_option maxHeartbeats 8000000 in
private theorem closed_68_4 : ClosedState 68 238 (0x400000000000100000000000000000, 0x2000000000000055994000000000000000000000000) :=
(br 96
(k 7 26 0x1623342b87510a2446a8b313e36c748538e91cc548738be0bd34c5b8c71aa4d86a8db1e44684b8e716e1b6334d50d329ca10739a628c598db26439c810748a134c6a8db2d409f25c3b8a716e39c5199a578244588830f21bc6385739c508db32c3346d8770e62bc5389b0d51ce4889d0f631cb9039ca11621cc469a631c5a8b91b6568df)
closed_68_3)

set_option maxHeartbeats 8000000 in
private theorem closed_68_5 : ClosedState 68 238 (0x400000000000100000000000000000, 0x2000000000000055990000000000000000000000000) :=
(br 98
(k 7 20 0xe90a219a2f8658e72343f8a507499a37c6995e1825b8498b91be32c6a9461ce34ca90578a934c4b8ab1ce418e30b91c62a4668811aa4a84b8cd1be1a65286310639c5e8b71aa4887395a0ab34c608e715e37c7906b19a1bc6a8e716e2aca10cd2c432c698ab15e3a4608578f22b45c8911be5a8748b11aa38cbf)
closed_68_4)

set_option maxHeartbeats 8000000 in
private theorem closed_68_6 : ClosedState 68 238 (0x400000000000100000000000000000, 0x2000000000000051990000000000000000000000000) :=
(br 110
(k 6 16 0x2fc578c105f8d64d88f0d5126518698c123430c7194e0c534c9f16e0ea164628991364185e88112227c4992e1a63049d0d3284588e9)
closed_68_5)

set_option maxHeartbeats 8000000 in
private theorem closed_68_7 : ClosedState 68 238 (0x400000000000100000000000000000, 0x2000000000000051980000000000000000000000000) :=
(br 100
(k 7 26 0x334598c51be13639c4c8a118a5787704999a04c3b8df12e3148d016e3099a5984706e2f4388f61bc37c4b9061322f46288312e37c3d93e0e625c26ccd11a538ad0df0e204c218ad2fc24c7386d1aa2fc6f8f20f2304749621be5c8c30b30a73343086f17237c4f87b17a1ac3b8c51862bc910cd17a37c5396a0b3244388811862d4950508c13346f93a374558e3)
closed_68_6)

set_option maxHeartbeats 8000000 in
private theorem closed_68_8 : ClosedState 68 238 (0x400000000000100000000000000000, 0x2000000000000051900000000000000000000000000) :=
(br 103
(k 6 25 0x25c3699227c3f8c515236c518b504f98230c398a70d61e45a8a31260692d44b8bd0aa29c3d8850c2568830fe3143a4a50ad2cc738e31ba698951323545c8bf)
closed_68_7)

set_option maxHeartbeats 8000000 in
private theorem closed_68_9 : ClosedState 68 238 (0x400000000000100000000000000000, 0x2000000000000051100000000000000000000000000) :=
(br 107
(k 6 22 0x74817cd32c43089114e2844d8c314a324668578c919a5986f8c916a26c3e8a113e3a452902162334648731361445291e1422c45a8cd25c34c6193a09109632c589a637cad1723746d8cf)
closed_68_8)

set_option maxHeartbeats 8000000 in
private theorem closed_68_10 : ClosedState 68 238 (0x400000000000100000000000000000, 0x2000000000000051000000000000000000000000000) :=
(br 104
(k 7 28 0x1561f42b8611521fc3787b1421ac5e89b17229c4e88511a1d428ccb1aa3a46d8608e714e2fc4c8830b2284748b70fe1362bca50b72c4628d73342443187319a39c2c8d51521564d87f0d229c428b111e638dd0bf24c648e3)
closed_68_9)

set_option maxHeartbeats 8000000 in
private theorem closed_68_11 : ClosedState 68 238 (0x200000000000100000000000000000, 0x20000000000004353c4108000000000000000000000) :=
(br 82
(k 6 11 0x1b61be588e91ae1fc36c9909517e2ecc9126122254649aa0c7354618bf1ae2ec6d9420db18e508e71261dc31cc91aa2dcad)
(k 8 22 0x35c304cb0bf3244c8b506a99639c5f98e0c116e35c851ce6d86b86b9b625c6394217e36c4e89f10a1be608cb1ae5682546b9aa25c6f8c91fc31c568a91b64881ae4f8e911a2644d8b52746d8a11ec5187486a8b50fa3a4cb0b535c35c608f6264518970f212a638bf1b65386f85a8b7354518751ae16a6583f0be25c54827cd52843247b0b71746d8648db1be6086d8df1ae5692609310a3386f9821b631cb51ae0be1d4358d70ca21c638bf1e43044987909a1746d8c71ec24c5a8e918e2fc8b05b0f20f42387316a2fc638db29c37c4992e1be2cc408d70d23247f06099639c4d8db12e22c990cb1aa518658e71ae2fc5a8931b6508338791b63048d0e718e3a46b86f8d71b64c885126354ad2c431c3887f1461bc4d86d8e915a6f84687915226c4c9ce0f26b8a72ec29c748c10d615a2fc7499628c3a87f1ce36c31c5386312e2cc749620ad32c910e72ecc3))

set_option maxHeartbeats 8000000 in
private theorem closed_68_12 : ClosedState 68 238 (0x200000000000100000000000000000, 0x20000000000004353c4100000000000000000000000) :=
(br 87
(k 6 13 0x598d713a166408a317e648c114e1be324748499ae28c26c7493e1963a48117658835cb11825084a8a115a4b8ab)
closed_68_11)

set_option maxHeartbeats 8000000 in
private theorem closed_68_13 : ClosedState 68 238 (0x200000000000100000000000000000, 0x20000000000004353c0100000000000000000000000) :=
(br 98
(k 7 17 0x39c648d70c22b4748af0ee1ae5a8578930f631c6a96e1362d43e8b11663a46a9461262dc4a8af13a2cc3f86a9461ec609561ce18e5691a1562dc528c71622bc1d9421be2bc468c7166324bb0638b73546489315e2d45d92e16e25cc3)
closed_68_12)

set_option maxHeartbeats 8000000 in
private theorem closed_68_14 : ClosedState 68 238 (0x200000000000100000000000000000, 0x20000000000004343c0100000000000000000000000) :=
(br 108
(k 7 24 0x2dc2788a0ac3c8750bf2442dc6d8a51ae4d85a8a90ea25c3e8c91b6254528d721c3d8748d729c5d8a30bf14e2546b8c91b63f89305b8e914e4e8951ae4f8438931461c43f8c51761ec32c9f1d22944a95a0c31ae27c490ea2ec648db2343a4568bf1923546d9321ae17e4c8b513a14c4683b1b65085f8b518a558e7)
closed_68_13)

set_option maxHeartbeats 8000000 in
private theorem closed_68_15 : ClosedState 68 238 (0x200000000000100000000000000000, 0x20000000000004303c0100000000000000000000000) :=
(br 110
(k 7 24 0x37c51962354618c732c2c4931220e9254528c318e5785a8631be3b84a8711be31c7910a16236c498c725c31c578931be568b70ad1862dc3193e14e31c5895215a2a45a9b214e2dc2387d136294548c115a2646d93a13a2646d8d91622d45294218e36c498d50b52543f85493e2b425c529621966f865942408588b50fe25c4d8a91b231cc50ad1822c45487d0c6314528db14231c8d)
closed_68_14)

set_option maxHeartbeats 8000000 in
private theorem closed_68_16 : ClosedState 68 238 (0x200000000000100000000000000000, 0x20000000000004303c0000000000000000000000000) :=
(br 92
(k 6 18 0x6c96e1f46286c8cb1266b8ab1921ae1f45188b186364488bb15626c9f0c31ce5385b8c525c3647395e1b66384c85f1566f83e8c718a264dd0df1922bc4b8d709b1be35c9f14e374b1)
closed_68_15)

set_option maxHeartbeats 8000000 in
private theorem closed_68_17 : ClosedState 68 238 (0x200000000000100000000000000000, 0x2000000000000430380000000000000000000000000) :=
(br 102
(k 7 25 0x1b20be4087d1ae0c51dcad0b718a2ec7f09e1ec2fc950da16e6d85b89b1ae468a31820c92dc5f8f217636c930dd1ce50897186354354568db1ba284518c317e4f8348a519235c3789f11a30c5f87496a0951e4d52cc2641a8e70fa26c598d729c36c618a512e2d46a8a71322ecb10588d629c4c8c51ae254b9)
closed_68_16)

set_option maxHeartbeats 8000000 in
private theorem closed_68_18 : ClosedState 68 238 (0x200000000000100000000000000000, 0x2000000000000430280000000000000000000000000) :=
(br 104
(k 7 18 0x428a1182314738b31d23543747398e1922946a84b166364339260cd2cc6d8c717e538508d914e39c498b50df1aa31c9119217e5195615637c638c92e412a5f8a718e374bb0c119a1ac3d88114621c748bf1421ce5993e146124608770e72cc3c8871762fc3289514a244508a71b231caf)
closed_68_17)

set_option maxHeartbeats 8000000 in
private theorem closed_68_19 : ClosedState 68 238 (0x200000000000100000000000000000, 0x2000000000000430200000000000000000000000000) :=
(br 103
(k 7 20 0x1465f8b91ae6c84c8db12e1ac3182a44c97e2e4b70d72ac4f8d1146428608b91324d8e705b88129c6b9260a73046889309e1d44e8b710e30c6c95e37c1ae7383a8e914635c850df24c5794a0b50ee2282b0f2304518930be2a45588115e39c4694214a37c518b50ce25c428a1186344c505197611c2bc8714a16c628578f2214318a917239cb1)
closed_68_18)

set_option maxHeartbeats 8000000 in
private theorem closed_68_20 : ClosedState 68 238 (0x200000000000100000000000000000, 0x2000000000000430000000000000000000000000000) :=
(br 105
(k 7 24 0xdd19630c5c8910b926c2547f0ba28c6d8cf18a19617c4f8cf2c45584a87f0a22ac538dd18633c8111a284284658e72642a43f895186314588639022344c8e91423045589f2b42e46e8cb1ce2b46295e0d531c6e8871322145b8af0b929c2dccf1d2284a51a20da36c4889f15e5984f8b31823a43f8cb1ce1ecd7)
closed_68_19)

set_option maxHeartbeats 8000000 in
private theorem closed_68_21 : ClosedState 68 238 (0x100000000000100000000000000000, 0x2000000000000617ac10040a0000000000000000000) :=
(br 93
(k 6 16 0x63897186186478910c72ac394638e705e0cc3286b1f42946486596a2447b0c328c1ce324c71ca294294cb2842a4529021ca57864966344344bf)
(k 8 24 0x21c3d98e3942946494205291e728c732c3945a96230c08f32c519ca18a3245a98e1ec6a8658e71526191a0c331c7393213a2a4158830f632c398ee1922841f8a91c61ca618728ba20c394a513239ca705a8a918611e4584710e3144198e5b811e659ca3447395616230c6a8a71c623c6287b0c339481054996214618b11a24b831ca70d616c6486915213c4e8ab18a1dc4b8d111e39c3949916e1ca658b11f41c67297a18a13a17a628e30da28c5089718e354588b33945b8d12fc1c6728b716a254538488e306e1e44e8c914e658970c915232c5b86514e458638c316a1b44a8e31961f44b9620b532c6487296214c7b09d1dc2dc178610ee29c3d8a91c630ca108b122214348e31021745089d2cc274bf08b0be2dc3e8951422c43b881156134538bf1ce4c830ce52f4af))

set_option maxHeartbeats 8000000 in
private theorem closed_68_22 : ClosedState 68 238 (0x100000000000100000000000000000, 0x2000000000000617ac1004020000000000000000000) :=
(br 79
(k 4 7 0xe505f8be638538c51866a8af0d523439cb1)
closed_68_21)

set_option maxHeartbeats 8000000 in
private theorem closed_68_23 : ClosedState 68 238 (0x100000000000100000000000000000, 0x2000000000000617ac1004000000000000000000000) :=
(br 77
(k 0 0 0x0)
closed_68_22)

set_option maxHeartbeats 8000000 in
private theorem closed_68_24 : ClosedState 68 238 (0x100000000000100000000000000000, 0x2000000000000607ac1004000000000000000000000) :=
(br 112
(k 0 0 0x0)
closed_68_23)

set_option maxHeartbeats 8000000 in
private theorem closed_68_25 : ClosedState 68 238 (0x100000000000100000000000000000, 0x2000000000000607a81004000000000000000000000) :=
(br 102
(k 7 20 0x16e31c3d8991ca2fc708d10fa1d42dc4d93e3141f4738c71aa2a4a30c71ce254518a10f63443a86d2ec18a27c9d1aa3946890a1923545f8d118a4885b8bd07e254708c91aa23c728a318a5283789b19231c728d516e598638af1765a8e3)
closed_68_24)

set_option maxHeartbeats 8000000 in
private theorem closed_68_26 : ClosedState 68 238 (0x100000000000100000000000000000, 0x2000000000000607881004000000000000000000000) :=
(br 105
(k 6 15 0x1a22043d8cd17611e1f44688b0d65285792a3146a82948f1aa4883544f98a39c5d8d12ac15e17cc714a27c4086b1363846a9621aa4b82d4a718a2bc4b8cd1a2428e5)
closed_68_25)

set_option maxHeartbeats 8000000 in
private theorem closed_68_27 : ClosedState 68 238 (0x100000000000100000000000000000, 0x2000000000000607881000000000000000000000000) :=
(br 86
(k 6 19 0x18c618b11ce1ac4687d0c22745489f18a1ec30c508d50c52ac3d89d12e728e10e11c62cc3d8c533414e638850d6314578e10f625c668e534c1a6668a715230c5e8c71ca38cbb08311e17c7188d1aa254538c91221ecb5)
closed_68_26)

set_option maxHeartbeats 8000000 in
private theorem closed_68_28 : ClosedState 68 238 (0x100000000000100000000000000000, 0x2000000000000607880000000000000000000000000) :=
(br 96
(k 7 21 0xc71762bc308cd18a1862ec358a3204378a91a613a4d85789b152588668c71c23e85791a04098a2b4e12fc31c458ab13e0fc3b8850f626c598bf29c334618c939418e2bcc9166334698a91362fca106697630c5886f14e234bd0559ce2fc518650da2ec4a88d1a6394d10d3186394598af18a2c4b5)
closed_68_27)

set_option maxHeartbeats 8000000 in
private theorem closed_68_29 : ClosedState 68 238 (0x100000000000100000000000000000, 0x2000000000000607800000000000000000000000000) :=
(br 103
(k 8 24 0x4d08a17c284549761024f87913a11a304688e2136354a30bd19a648508bb1025285e8cd1363048b0d329c2944d8cd1a639c850c31a629c518c920c2f4428bf14e394970bb1861dc4e87d10625c5f88d14e4c8394c119a2640eca90c92744b85297614e4295a1422144c8bd1ce5884b88d1a62a42685087b29c618e50bd1923944290622c588668b11ca5195e0af394669661ca2bc4e88d0d52a45182f49b162324c114e4a8668d311e2845f8b31a25b8e3)
closed_68_28)

set_option maxHeartbeats 8000000 in
private theorem closed_68_30 : ClosedState 68 238 (0x100000000000100000000000000000, 0x2000000000000607000000000000000000000000000) :=
(br 107
(k 6 20 0x9d16a1d4328d10e6254598af0bd0d218c3789f26c4085794221c468b117e1a22c44b85d10e2044a8ad1322ac5788d0c21443d9a62946a8e3)
closed_68_29)

set_option maxHeartbeats 8000000 in
private theorem closed_68_31 : ClosedState 68 238 (0x100000000000100000000000000000, 0x2000000000000606000000000000000000000000000) :=
(br 108
(k 7 22 0x728ab13a28c4887705e8f24785a9763142743b8c310220cb71a61ae30c6d0cb0b52dc6283b09e3443d8c11ca3e84e8d318220c438ab0e23946293e1862ac218510b62943e8d309e1dc6283144927c8d09f0e6394368972646384d8950c234c488830ee274728c73542d43087b11a2746a89914631c7294209b2dc5d99a14e2643e87712e21c5488d0d62544887b1822ac628e517a568e7)
closed_68_30)

set_option maxHeartbeats 8000000 in
private theorem closed_68_32 : ClosedState 68 238 (0x100000000000100000000000000000, 0x2000000000000604000000000000000000000000000) :=
(br 109
(k 5 15 0x196384568a50c7214718c917e33c324699761b232c698cf1c24886a8cf28c598468a91a6608d7)
closed_68_31)

set_option maxHeartbeats 8000000 in
private theorem closed_68_33 : ClosedState 68 238 (0x100000000000100000000000000000, 0x2000000000000600000000000000000000000000000) :=
(br 110
(k 7 26 0x33c6c8d70d91ca5286908b29c2947b142186568578d72544e8cd0c117e1c48d0bf1864c86098a17e314870bf19e4d8728d72c4364b506189918a6c99608a0ac648ad142274659020c513a284518ad364668e51624f8e116e17e6d8d5)
closed_68_32)

set_option maxHeartbeats 8000000 in
private theorem closed_68_34 : ClosedState 68 238 (0x80000000000100000000000000000, 0x2000000000000708cc5000000000000000000000000) :=
(br 90
(k 6 18 0x2a4688a51462ec2945b8691f432c870bb1c6558698d11462ecb30ad16e32c8d0569a631c388a50963748105d9a64c823ccb3943943888513211c5288f14664832cc71ca5883446496e5e8568990ce28c1d8e5166508db)
(k 8 27 0xe306b11636cb71461163a87d0b708b2f42a87d23c658d10cb2a42dc930851ba2a4658d12542f49f0b715a36c5e8a919658816c6717a274518dd196468568c30fa2344e8a92cc7082b4c70be2f45c8a51b630c2e43a8b11c22f4a90a90c62c4708d122c408dd0c917a384598c329c32c638b11923445c8a71ba418618b917a3843886f27432c850cb1922e47f1320a932c708991a224c6e8c71f42a46187d1a20d11249d0cb1923f89928c18e5193e1b6509ca0b932c196729322f45b8a11ba5d85e85c94a20c6d87918631c548550cb2045085e93e0b92dc8d12a0c71425e8a72b415a5e8fa1262b49909f1322a4658c315a4283a89538c729a60c72b465834cad1961cc7f12226c2e8850d32dc5d8549461222a44988d12a2c43a8833444c8708bd27cab09b0b73444a8dd13a2a4708568650de1cc344990688b63e88d13e254589ca38c5d8688a518e30c548ad34c34c708e52acaf))

set_option maxHeartbeats 8000000 in
private theorem closed_68_35 : ClosedState 68 238 (0x80000000000100000000000000000, 0x2000000000000708cc4000000000000000000000000) :=
(br 96
(k 8 23 0xfa588a310e2ac538618e11b4374568c314621ca9030ccb192384ad14e4185387f10e20c3686f1462acaf0c71921b4708e51061bc579021ba5d8488bb14e324bd0750da394278bb08e324398a717a154488af25432c4a8bd15e4f830c950de2acb70a91562444a86b1461f41486516e2f4579a208f1d4568c317a2ec5b8731222144a9a6186214418ab13e21c578071921845e8d31764c8318830c21c41f8dd16e1dc538729021c22dc9515e13229c9f2e4152658a70fa164378d11321325d84c9722445b86897a34c9d0791921843588115a31c2b468926274394991a62e45196a1ba22c568c308331c6486493e274a1)
closed_68_34)

set_option maxHeartbeats 8000000 in
private theorem closed_68_36 : ClosedState 68 238 (0x80000000000100000000000000000, 0x20000000000007084c4000000000000000000000000) :=
(br 107
(k 6 24 0x30c568b13042b499196204308551c6384162608fe23c3e8264c115638c850bd1562cc5893e1a64e88d0d32bc5285d9461822bc3e8a313a26c2888d1422945696a1626e8db)
closed_68_35)

set_option maxHeartbeats 8000000 in
private theorem closed_68_37 : ClosedState 68 238 (0x80000000000100000000000000000, 0x20000000000007084c0000000000000000000000000) :=
(br 98
(k 7 20 0x708b106395a32ce50862945d87288f1e431cb3061996294599521dc498b91920e52b4af0e30b12ac3087907e26c428b30e52344e8b91322ec508772d42b47089d0c72cc5e8b90ee488d11ae16223c3c8af1ae3844882e8ad0f2498b51721ae5d87093a2846886b8bb264c1)
closed_68_36)

set_option maxHeartbeats 8000000 in
private theorem closed_68_38 : ClosedState 68 238 (0x80000000000100000000000000000, 0x2000000000000708480000000000000000000000000) :=
(br 102
(k 7 26 0x1a624c628b11762bc3589f05d982508510e631c728811ba3444684c8d728c2c45d8d72144d8638c315a5b8728588d61f43b8a10b21444c8ad17a6486489318a2c4428ad14e2a47292216e24c648c71ba2b4538a91ca4a8478b918a17c568d71ba5a8e3)
closed_68_37)

set_option maxHeartbeats 8000000 in
private theorem closed_68_39 : ClosedState 68 238 (0x80000000000100000000000000000, 0x2000000000000700480000000000000000000000000) :=
(br 111
(k 7 24 0x162294cb1a619634c9f17a2b46689d1ba31c2ec639461721545696618e4082f8bd13e31c518d319a418728c50e218c668dd13a28c4f88322c34c5d92617a34c9505d98a31c6e8cd1a64d834c589762cc5c96e1262a47289f16e2ec4189b132558af1b613a2e4e1)
closed_68_38)

set_option maxHeartbeats 8000000 in
private theorem closed_68_40 : ClosedState 68 238 (0x80000000000100000000000000000, 0x2000000000000700400000000000000000000000000) :=
(br 103
(k 6 25 0x30c698b31c64089d0361cc3c8e105a2f45889b13e15a274528e52146b86f8e123c4586988f29c1865694234434c324a10e3334344a718635c6f9461a63943b8a71ae30c689560d337c518d70f22c4bb)
closed_68_39)

set_option maxHeartbeats 8000000 in
private theorem closed_68_41 : ClosedState 68 238 (0x80000000000100000000000000000, 0x2000000000000700000000000000000000000000000) :=
(br 106
(k 6 26 0x2e45982cc490be1c4418810ea21c5288b12633cd3142314658dd0911022f45888b0df2ac508dd0e65486993a2dc14e698ab1421e4628dd1be6082acdf1ba1ac538db0cf182698cb2142acd119235c29ccd)
closed_68_40)

set_option maxHeartbeats 8000000 in
private theorem closed_68_42 : ClosedState 68 238 (0x40000000000100000000000000000, 0x20000000000007841cc218100000000000000000000) :=
(br 90
(k 6 21 0x619b224c2f8c911e186568710d7254438df064926598bf0d92a430ccb0e31925385585919235c8b0cb1be354438b9294164498b90de4c822ccb0de3644b8871c65e8db)
(k 8 25 0x6a8e11ae2cc29c568970ea384719861b238c538708d93545997e12628c354318b32e43845497e1b2718570d51d47d06d9aa2b44b83c9865e83849f11e1142f84f0de1ae5f8a314e0ea1c8870bf1ae6a86192e1fc3486d97a1c21fc4b8d50c62a4538fa6082e4d917a164478ad0bd36c4a8e3156408618a7182354c90db0912ac518610bd1b64e83e8531aa35ca91061ae5684b8a70fa2445f8c922c0e22f4a71061f4548a30ce22c478d729412e29c911521fc6488f0ca35cb30ab1922fc4989d07e19c528871ae4a9961c63846a8c90ab1665c85591e2f42ac8315a36cdf0558390ca2cc3e8931b635ccb12e10c5684f06b8b330c5f98235436c608a90861845f8b31c65e825cc31b61fc6c8d714a2746a9c20b330c708bd1c61f4c90db37c8d0bd11a38464824ca315a38cc30bd15a23c538a310a1f4468a51925986d88f17a2cc648e11be6082f4c30fa28c4a8d91c62946488f32c99))

set_option maxHeartbeats 8000000 in
private theorem closed_68_43 : ClosedState 68 238 (0x40000000000100000000000000000, 0x20000000000007841cc018100000000000000000000) :=
(br 93
(k 7 19 0x132384bd1261e432836cad16a3e8384ad14e608c90ea0c324cb906492651835c932ac384718711820bc3d86f0b918c598db1921926f90a1921b65e84d13a21c518e111a5285388d16a1ec388e32fc658648e315a32c32ca50f2274388c11864a8648df1b62ac9f)
closed_68_42)

set_option maxHeartbeats 8000000 in
private theorem closed_68_44 : ClosedState 68 238 (0x40000000000100000000000000000, 0x20000000000007841cc018000000000000000000000) :=
(br 80
(k 7 19 0x1c616a37cd510636c29c6b9563641b65a8ab1be608a30cb182468730ab0a72441787f1521566b86593a5f832cab1b6428498db1562fcbb0204bb1c65e8d51b64c8438e311a04c4c88317637c114418552acc90c91be2f45d8ad27c2fc17e318e332c218d90df3244188d13e15a2fc4689f2ec6d94a0499aa5f89d106264568d91b635ce1)
closed_68_43)

set_option maxHeartbeats 8000000 in
private theorem closed_68_45 : ClosedState 68 238 (0x40000000000100000000000000000, 0x20000000000007841cc010000000000000000000000) :=
(br 87
(k 6 17 0x709ae1c62fc2687d30c2c8750c31ae24c950c31ae2fca90cb21c38c6b8e12ac2ccb90df32435c7089127c172458b310e1724f83b15a38ca30c916a2fc5489f1c2508d9)
closed_68_44)

set_option maxHeartbeats 8000000 in
private theorem closed_68_46 : ClosedState 68 238 (0x40000000000100000000000000000, 0x20000000000007841c4010000000000000000000000) :=
(br 99
(k 6 18 0x284a538c5f89f1aa1aa648710f630c6d86d9560e230c910cb1b630cc10ad19659830ca315a3045e8db17e5c82fcc91b64a8e1)
closed_68_45)

set_option maxHeartbeats 8000000 in
private theorem closed_68_47 : ClosedState 68 238 (0x40000000000100000000000000000, 0x20000000000007841c4000000000000000000000000) :=
(br 88
(k 7 17 0xdb0bf15624cb914e28c4b8384ad14629c609ae1c229c638db3543846f90e1be2e45f8950de18c719220a724c6f99217631c438c91b650835cb918e2fc648538bf2844a94a1ae31c648ab08a1ec324a114a1fc418a717a244af0ab1b65a8354951b62f4a9)
closed_68_46)

set_option maxHeartbeats 8000000 in
private theorem closed_68_48 : ClosedState 68 238 (0x40000000000100000000000000000, 0x20000000000007841c0000000000000000000000000) :=
(br 98
(k 7 21 0x32c5e8790862d43d8ad17e1462ec558cb17a2b47d05a8a31566490e1562d48f14231c156648d92bc17c5f8af2542bc5e8d90de31c7197215a708578c717e384b118209715a658bf1be31c708c11624885e89117227c5f8df162304a9)
closed_68_47)

set_option maxHeartbeats 8000000 in
private theorem closed_68_49 : ClosedState 68 238 (0x40000000000100000000000000000, 0x20000000000007801c0000000000000000000000000) :=
(br 110
(k 7 24 0x18237c6b85c8bf0fa24c6b8c128c324950d915e3f88d0a32c4568db0e317e22c6f92e1b61ac48861126438648bd2842fc6d93e1b6408c50db1ae2fc830db1162bc7194e0bf38c6d96a1be36c9d04c9922144387f102314c7)
closed_68_48)

set_option maxHeartbeats 8000000 in
private theorem closed_68_50 : ClosedState 68 238 (0x40000000000100000000000000000, 0x2000000000000780180000000000000000000000000) :=
(br 102
(k 6 14 0x1b63744a830cc124c1865f8db2144c8618931ba5686d9721b6588af1ae1861fc5c857952234588bf2cc628e3)
closed_68_49)

set_option maxHeartbeats 8000000 in
private theorem closed_68_51 : ClosedState 68 238 (0x40000000000100000000000000000, 0x2000000000000780100000000000000000000000000) :=
(br 103
(k 6 22 0x618c111620c6e8df1b6264628648dd28430c9f0dd2142646b95e2b436ccd0c11ae548870d717e52836cd71ba264648ab1be2946291e15a3145f8c9182334b108514a35c268651be1a42d8bb1b62c4b30bf16235cd5)
closed_68_50)

set_option maxHeartbeats 8000000 in
private theorem closed_68_52 : ClosedState 68 238 (0x40000000000100000000000000000, 0x2000000000000780000000000000000000000000000) :=
(br 104
(k 7 26 0x31c6e8d719e19c2c48f1021fc7086f8c127c324a30dd1c24a8358d719e2ec4189f11e1844a95e1c224c4786113e374638d521c2bc910d72a4354708d72941746e8bb29c37c678a9274192518c11c2598678b311e2bc4a8811ba5a8528d71c22cc608dd234384c519a15e658d9)
closed_68_51)

set_option maxHeartbeats 8000000 in
private theorem closed_68_53 : ClosedState 68 238 (0x20000000000100000000000000000, 0x20000000000007d0280038000000000000000000000) :=
(br 107
(k 6 18 0xbd3646a8c90df1b24e86f8fa1562f47909d2543a89714e12a21c3c89d2ec2f4648d12143649115a2e4618db)
(k 8 24 0x6e8bf10e3544587112a3143545b8a11322543a94a6c8314498870da36c6c936294458c331c16e648d516a1b4628dd1964282dcc70c73646e8d5244364638c314a274418db12a3743748d2a43745f86b11629c5082dc528b5364c91863546d8a90ea0d5364639222ac7d05b8c91ba28c1e89510224c6a90e2d432c408db1462ac7d1160a716e31cd917e528658bb1163145390a17c1426c8dd2445495a0a51b620c498c316e3246288731cb905d8a93646a8c716a30c6586711637432ca50c72842dc6597e24c294338871421649905d1962846a8bb1ba2a4ad12a1925c97a05697e31c6c97a374438bb15226c5a88114617232c388a31362ec5a95616a3747508711a28c3a859136374990dd1222645587516a3e86e8cb214478658dd25c1965e8d92846a9be05a9063c85b9462545e8db17219c648a70b531c3745c8db1924584a8a319216e6385b8c721c6d8dd244d1))

set_option maxHeartbeats 8000000 in
private theorem closed_68_54 : ClosedState 68 238 (0x20000000000100000000000000000, 0x20000000000007c0280038000000000000000000000) :=
(br 112
(k 2 2 0x2f4d9)
closed_68_53)

set_option maxHeartbeats 8000000 in
private theorem closed_68_55 : ClosedState 68 238 (0x20000000000100000000000000000, 0x20000000000007c0280030000000000000000000000) :=
(br 87
(k 5 9 0x374df04d97a6386f9462045082dcdf18e29453861344708d9)
closed_68_54)

set_option maxHeartbeats 8000000 in
private theorem closed_68_56 : ClosedState 68 238 (0x20000000000100000000000000000, 0x20000000000007c0280020000000000000000000000) :=
(br 88
(k 5 19 0xbd15a2a44888b14a374408b516e3444288f15616a5185f8dd2642ec5e94225cdf)
closed_68_55)

set_option maxHeartbeats 8000000 in
private theorem closed_68_57 : ClosedState 68 238 (0x20000000000100000000000000000, 0x20000000000007c0280000000000000000000000000) :=
(br 89
(k 5 19 0x6f8c72fc5c8d11622a44d8a71ae28c6a86f95a1be2e46895e1a24385e9762546d8e1)
closed_68_56)

set_option maxHeartbeats 8000000 in
private theorem closed_68_58 : ClosedState 68 238 (0x20000000000100000000000000000, 0x20000000000007c0200000000000000000000000000) :=
(br 103
(k 4 14 0x1362a42d8711162743485b9462643e8ab1662b4df)
closed_68_57)

set_option maxHeartbeats 8000000 in
private theorem closed_68_59 : ClosedState 68 238 (0x20000000000100000000000000000, 0x20000000000007c0000000000000000000000000000) :=
(br 105
(k 7 25 0x18a37c6a8910f213c37c950d51346e8d10b9294418528df1ba2e44c8672dc2e48d11e16e2ac5c89510e29c6b88d2a43441d8751ae364af0dd3842bc478a318a5984a8b71c2374bb03389537c4086b0ea20c5d81f09e29c708c51ae18a4c9620911765b8810ce1d44a8990da2c4548b31723546296a1763144b8b11522cc6c8e114e508528b531c21c5889b15e2cc3f8a115637ccf)
closed_68_58)

set_option maxHeartbeats 8000000 in
private theorem closed_68_60 : ClosedState 68 238 (0x10000000000100000000000000000, 0x20000000000007e4144010100000000000000000000) :=
(br 82
(k 6 13 0x364658751b614e3645c89b1b65e8af05c9be6782e4df26415e214cf1b63646589f1922acad0b91662f46589913636cb704f8cf1242f8b714e2144c9aa1022744f8af1b633cd7)
(k 8 25 0x19e37cc11722485f0870ee17c6188119627c9d0d918626c608fa06f926678d93543645d8df0ee172578cb1d41822e4d70661e43d8750ae3243b8bf1aa30c6590a19e0ec338970e220c5c8c317e10c2e46c97610632c618c92142e4d52b435c608df0d710c24cbf254364a70df0ee30429ccb0d90920942c8671162bc9f0df19232c4f8d52b45f86c8c11f4bd0ad19615a1d43d88512a264679be30c6b9b617e29c5d8af0c32b437cdb19e48833c7513e32c4287714e1be4185588713a29c950cf17a3546589f09637cad0c11be2f4bf0cf2442f44287315a244db1ae5484f8b90bf196558cf1b63246185f92a21c539660b917a3244f89b37c4781a4bd15a2a4bb13230c33cd514e32cb706c95a1b2608cb16e22c35c6f93e2f46d86f8d526c3c88709313e264388870ca1b46b8df1b64a85e8bb18212c6d89b12a35ca90ad17a36c4a96612a1f43f85f1261dc6d8d7234d3))

set_option maxHeartbeats 8000000 in
private theorem closed_68_61 : ClosedState 68 238 (0x10000000000100000000000000000, 0x20000000000007e4144010000000000000000000000) :=
(br 80
(k 6 18 0x6a86d97a0df2f46a96e264428c315e1a65686d91a0d537cab0174ad34ccf06f8f236ca50d60db37cc91b21b26b8bf)
closed_68_60)

set_option maxHeartbeats 8000000 in
private theorem closed_68_62 : ClosedState 68 238 (0x10000000000100000000000000000, 0x20000000000007e4144000000000000000000000000) :=
(br 88
(k 6 18 0x6a8bd0cf17a2bc509a61fc4782543b8d52fc698870fa27c5b9be2ec2844189117a27c3d88f1820f46d8a71aa21cad0db12a2f4498bb0ba4682dc6a9be5c8678bb35c1422bc428a912a698db1aa35ca5)
closed_68_61)

set_option maxHeartbeats 8000000 in
private theorem closed_68_63 : ClosedState 68 238 (0x10000000000100000000000000000, 0x20000000000007e4140000000000000000000000000) :=
(br 98
(k 6 21 0x27c5c8bd0f61644d8850c12dc2f8608d92bc3046c8f209f16e608d91aa3f82dcc11b24882bc3c8b7304b304c8bb304bf0831322dc6b8c3192568a514217e2b4cf0b31ae58887)
closed_68_62)

set_option maxHeartbeats 8000000 in
private theorem closed_68_64 : ClosedState 68 238 (0x10000000000100000000000000000, 0x20000000000007e4100000000000000000000000000) :=
(br 102
(k 7 20 0x324951b22a45e94e152508bf05399e16e528a90a1244438d92b42dc3b8ad1be2fc8f10217a2fc6185b8bd1e41292e15a284528b711e2046c9320d515a618a913636c6993a04199e568b71362fc5e8c31b25785785b9521e4328831862f46f8d511e1d4c10a114a2646a91a09b33c548af12224c478271862f4468c10db2b44c9621021f45e8c314e2346c9760a524c4d8791422c42c8ad186364c5)
closed_68_63)

set_option maxHeartbeats 8000000 in
private theorem closed_68_65 : ClosedState 68 238 (0x10000000000100000000000000000, 0x20000000000007e4000000000000000000000000000) :=
(br 104
(k 6 19 0x13a2445f89313e2343a8db03d1ae5486b93617a5086a8d72ac2146a8fe0ea214b137c2cc6b8b114a69836c6b89f1966f8d3254628cd)
closed_68_64)

set_option maxHeartbeats 8000000 in
private theorem closed_68_66 : ClosedState 68 238 (0x10000000000100000000000000000, 0x20000000000007e0000000000000000000000000000) :=
(br 110
(k 5 12 0x6097a3446d8b113e0b734c6d8d72a419e5b8cb1322c4478bd182578a70cd1a6568b9)
closed_68_65)

set_option maxHeartbeats 8000000 in
private theorem closed_68_67 : ClosedState 68 238 (0x8000000000100000000000000000, 0x20000000000007f2280024000000000000000000000) :=
(br 85
(k 6 17 0xc716a4985515e2741ae3c97a1222d47f132688b90458af17a689760b5344518971aa31c4c9620c71ae6893e17a2ec5287314627c6389b1aa2c45788528431c529b20850fa5f89b16a274508c7176294b7)
(k 8 31 0x32cd71ba1d44a93e26c4c84f9461c44085b0d92842087b0ee0e46a8c719a192354bf10e25c35c6a8bf2a43243388d1222645f8d712a314b509f11a1b25286c90232c4a97208b2fc6389315218a3241488111a17e4387518e3443f8731ae658b506485711a658430e6354689425e813a374c9172254c51523444088d17a1d46c95e1a22d4324810c515c18c490ee23422c689461b4314c719a35414a3745f91617c338cd1aa5c8688a325c1643e89b11e334508d527c32c8512a19228c2b8952445485f89b11e4c82a4509962bcbd2c43645e87d14a1942f8a10284c518e18c4389f3246c9361a2364af11a0d126c5c8770ae1f4b112a2a45a86e9261a22a44a87b1461f44985f14a314bf2dc31431c528812842d88715e2a44184d8922fc488d70da2e42e4b5146374bb))

set_option maxHeartbeats 8000000 in
private theorem closed_68_68 : ClosedState 68 238 (0x8000000000100000000000000000, 0x20000000000007f2280020000000000000000000000) :=
(br 86
(k 5 15 0x1923746385b0be2545e8b10dd2ec2e46c95e2a43649f1ae27435cab)
closed_68_67)

set_option maxHeartbeats 8000000 in
private theorem closed_68_69 : ClosedState 68 238 (0x8000000000100000000000000000, 0x20000000000007f2280000000000000000000000000) :=
(br 89
(k 5 12 0x35c0a532ca11725e8cd15a31c5f8284d518a2fc4d8ad2c42fc548c71ae558b7)
closed_68_68)

set_option maxHeartbeats 8000000 in
private theorem closed_68_70 : ClosedState 68 238 (0x8000000000100000000000000000, 0x20000000000007f2200000000000000000000000000) :=
(br 103
(k 5 18 0x688bd0ca1f45488f1aa2944c8b912a172458528a926c2e49f05c9a2374bb15a15a2e45d8992cc364ab)
closed_68_69)

set_option maxHeartbeats 8000000 in
private theorem closed_68_71 : ClosedState 68 238 (0x8000000000100000000000000000, 0x20000000000007f2000000000000000000000000000) :=
(br 105
(k 6 19 0xdd0d72bc3748d1362cc4b8411461e44a86e9222e4438628d12c412e204508b11725e8dd2b41965e89b132294569561ba5b83c8cd10e3744d8933542b4cf)
closed_68_70)

set_option maxHeartbeats 8000000 in
private theorem closed_68_72 : ClosedState 68 238 (0x8000000000100000000000000000, 0x20000000000007f0000000000000000000000000000) :=
(br 109
(k 6 20 0x3c8c91a22dc4189510e2744886c97e2644985b95614a5d86c98e33c2dc3788d0f22445188309231c4c89d08e2ec5f8ab2b410a24c678973345f8992cc2fc5d9521422accb)
closed_68_71)

set_option maxHeartbeats 8000000 in
private theorem closed_68_73 : ClosedState 68 238 (0x100000000000000000, 0x20000000000007f0000000000000000000000000000) :=
(br 111
closed_68_72
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed_68 : ClosedState 68 238 (0x100000000000000000, 0x2000000000000000000000000000000000000000000) :=
(br 118
(br 114
(k 8 26 0x18e5c8c9166384931b232c2e463902196578df0578c13447b17a1a224c3d8711c229c408d517e3649f1061be32cc50af17a3543d8e118a32c348831a2364910d10d11d43886713a17c5f8c919a3647092a1962043489917a25c538d71a224c6c8cd1c25086f8d518a3446c8d72a432c5e8d719a1fc478710d22344f8a91a23647094a14a2e44886f13a264538d51b237c628c72b42e4628c91222a4528cd182344418c717a5886c8cb1522f4b50b9146204638a919a324709861923045a8a51ae30ccf)
(br 112
(k 7 25 0x192214748508bf1021c43e8c50ea3446199a3643346c94e2e44a85f8c912a3347f0cd1b25283a4af18632c4a8a72742bc6686b12a1fc348d11921cc4e8a718632c6c8cf24427c478a716e2fc74883186568b10a519e2144a8d916e548dd04796e6d83a49716e598d7)
(br 108
(k 8 25 0x264638df1d223c2ac8d1462b41ba6086711e174358df1d23d89f0e218e2fc8119627426c608dd11e2f4748fa0cf1241e4678ea1ec638658fa2745e8df2e42fc5b8bd1922d44e99a19627c5c8971d214e6684313a2b46e8cf2442646a8ad16a274258dd19e324950991823345b8910e22f44288f1ba274d10748930e21ec6884b0de20c6713a54819cbf182156488a70c11ec2886b1023345489d10623c5a8ad1ba3a4679420832dc63831c792ac4986b0fa2846a8a915a2e45a89d1ba5285e89712620c4d8790e2204358cb15627c2d46394a1424883a92a698e7)
closed_68_10)))
(br 117
(br 113
(k 7 20 0x16e1a25a8c71860c72dc6f8cf1ae364910df2ec2dc6f8e12fc0fa628d91762fc6f8b528c18a518df2c417e5b99232c2c46f8d715e17e528a10ea2a4408c71c21b26287093a10e31cc910a1b22846f9561be314a30b715e364658df24c37c6388b2d4ad)
(br 112
(k 8 28 0x8112a3643689d1163746086e93e33c6986e8d512a34ca70cf14e27c4986b1a61747b0d518a374678fa11627c9b0cb1aa304790cd2fc18a26cb715a2bc3e8cb1aa374850bf19e1f46c8ad1761ba4e95217e354569be13e364678cd17e5086a8c115a284618cd2c413c6586512a37c6785d19a2743d89b1ba34c5891a12a2b4628490fe244428b115226c6c94a18a3544a8d31161be588c117e5985d8ad1be32c6e8af1865c8628cd17e648538b916e24c648ad1b22ecab)
closed_68_20))
(br 116
closed_68_33
(br 115
closed_68_41
(br 114
closed_68_52
(br 113
closed_68_59
(br 112
closed_68_66
closed_68_73)))))))
end Case68
namespace Case69
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 69 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 69 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 69 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 69 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 69 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_69_0 : ClosedState 69 238 (0x400000000000200000000000000000, 0x10000000000001559500a9000000000000000000000) :=
(br 99
(k 6 19 0x2645a8811261ac5d8e70e72c415a588b930c4d85c8c31f4418cf0b928c6a828ce717237c6a8cf30433c6089b1aa53828c4d9ce3544a88317233c619221a6264488e714a304ab)
(k 8 24 0x304cf1b607387f294bb19e628810aa21c19e26c438751ce608d325c34c4b8872b434c608870ad18a488f61b62eca70cb12e1a45389b1ce38c568db27c15a6997e1a62b44c8910821542884b10e26c2ec9f17e29c3d9620ad34c2a89512228438cbf19e3e86d9aa17e1d4488a71062645d8e30a715a438718fe1623d89f37c0b12b43789f16a38c3a8e71b6698cf0314df0f22c46d94a2043886d19e39cbb0a11623543288519e3e86f94e49839c438191221444c89b12a36ce30c533c39c7b0da0e721c4889b3046a9460db30416a698e7106518d51be2fcab06d8de3141a83b1461944d89d0f629c7189715a0bf32c518d5156146408658f22b4df1265c8354df16a2943a81be5694236c3f8b924c34cb10b91223e8354df1622d4a30d516a428e70df15a34c528b519e36cbb0df27c3543a8bf1461fc4f8e72acc3))

set_option maxHeartbeats 8000000 in
private theorem closed_69_1 : ClosedState 69 238 (0x400000000000200000000000000000, 0x10000000000000559500a9000000000000000000000) :=
(br 116
(k 7 24 0x5a8c513e658d519e36c6087f0f6184488bb0db2b44784289129c33c6a8cb1725086988f1963146a8fa1a6284478b918225c6a9620a114e33c629a6244830d319e1bc3a8ad1723546d9360ad34c638b119633cc30c51aa3045c9461322c45d8c118e354ab)
closed_69_0)

set_option maxHeartbeats 8000000 in
private theorem closed_69_2 : ClosedState 69 238 (0x400000000000200000000000000000, 0x1000000000000055950089000000000000000000000) :=
(br 89
(k 5 18 0xc11722443f86a8f629c2e8a31c62ac5f88712a39c678d3097156214738bf3142e4c7)
closed_69_1)

set_option maxHeartbeats 8000000 in
private theorem closed_69_3 : ClosedState 69 238 (0x400000000000200000000000000000, 0x1000000000000051950089000000000000000000000) :=
(br 110
(k 5 13 0x10a26c388770b220c488e714214626c5998227c588e9)
closed_69_2)

set_option maxHeartbeats 8000000 in
private theorem closed_69_4 : ClosedState 69 238 (0x400000000000200000000000000000, 0x1000000000000051950081000000000000000000000) :=
(br 87
(k 6 16 0x156608df1420ab3047f1361426d87189119636cb912617236c3d85714a2ec2e8731964c832cc11be4f8e918619636cb503c89928c4d8b30b23a4dd0dd1062d4558c31aa3a45f85c99626cc7)
closed_69_3)

set_option maxHeartbeats 8000000 in
private theorem closed_69_5 : ClosedState 69 238 (0x400000000000200000000000000000, 0x1000000000000051950080000000000000000000000) :=
(br 84
(k 5 18 0x28c5689717e2cc508c31b63a43a4cf14a3743149334c39c6e9820dd304af0dd2e42ccd5)
closed_69_4)

set_option maxHeartbeats 8000000 in
private theorem closed_69_6 : ClosedState 69 238 (0x400000000000200000000000000000, 0x1000000000000051950000000000000000000000000) :=
(br 91
(k 5 17 0x1a4599823a43747496218e3c8a313e37c2ec6d95a24c628748db0f2558bf0bb2642646d8e92bc304a9)
closed_69_5)

set_option maxHeartbeats 8000000 in
private theorem closed_69_7 : ClosedState 69 238 (0x400000000000200000000000000000, 0x1000000000000051150000000000000000000000000) :=
(br 107
(k 6 18 0x1d21f44b88f0d224c5b8bb14a32c508508e937c6286f8d315614c438a30da2cc4289116e374990d31be25c6e8a51224f8628bb2bc678db)
closed_69_6)

set_option maxHeartbeats 8000000 in
private theorem closed_69_8 : ClosedState 69 238 (0x400000000000200000000000000000, 0x1000000000000051140000000000000000000000000) :=
(br 100
(k 7 26 0x2c4719a61946186993a2545d8b50ea29c4887393e35c17e2ecdf24c37cb705d9be1766986f8a91d4488f61b4558e90e715a2d44f8ab16e37cc10df1d24c86f8a11861d24d88117e2a45a8e72bc34c2b4c117e30c5b9661be5c8328ab16239cdd)
closed_69_7)

set_option maxHeartbeats 8000000 in
private theorem closed_69_9 : ClosedState 69 238 (0x400000000000200000000000000000, 0x1000000000000051040000000000000000000000000) :=
(br 104
(k 6 19 0x106559ce0b21d4c715a2e4498b11d236c374bb0a31362ecbf1521062e43e87398e2144d89f14a29c548931b630c5d95e1ce2fc870c735c14e35473982508c9)
closed_69_8)

set_option maxHeartbeats 8000000 in
private theorem closed_69_10 : ClosedState 69 238 (0x400000000000200000000000000000, 0x1000000000000050040000000000000000000000000) :=
(br 108
(k 8 28 0xd31321aa3889d0ee17e588528b90c61dc4c8dd1fc3748f0f61a60b43b85d10a1ec3286f1661d4568dd25c2944c87b1ba5d8a70b31a61d45d99e0b910e6a85d0aa0b43786710a2646e8e914a34c34c7b0bf1ba5d8748bf29c6f9260dd2ec5c8bf10e0fc6786e932196568c11be4f81625292e2cc4384119e2744c8c10e23a4288912dc15a3744d97e518588970c61cc3c89b1aa2946f8a716e1aa2946f8cf27c374bb0b1284609060f22fc2fc8712a37c5886f8cf1665c84293e1ba21ca32ac2fc528910ce2144a8ad0f62e46e9a217e2dc5289b0b92cc2fca10dd2447486e97627ca90b70ea1544289d0b71f4408b11761a41dc6093616e29c4a8772441cc4889b176204a91ba648e7)
closed_69_9)

set_option maxHeartbeats 8000000 in
private theorem closed_69_11 : ClosedState 69 238 (0x400000000000200000000000000000, 0x1000000000000040040000000000000000000000000) :=
(br 112
(k 7 28 0x3144784092e2dc17c3687318a24c4b8ee29c6786c93e0ad32c4c8c921c10e6c9460cf3646088516e5482e474982364af07d14e2e4548c51461647902dcc12146c85f1662bc368a30d92e49b0d918232c3687704a3242a8fe0ad1921f4c11b233c3690628427c5d96a09b14629c4c8c9364950851b22745a8cf0b52ec4f893142558b10b71922c4dd17e3446b8db)
closed_69_10)

set_option maxHeartbeats 8000000 in
private theorem closed_69_12 : ClosedState 69 238 (0x200000000000200000000000000000, 0x1000000000000515e440b1800000000000000000000) :=
(br 82
(k 7 19 0x1b667972344304e70f628426833c5e8c93445086f09a5782f4db1a239c344499921ac508af31c36c1387d11e1bc338470862846387312e37c810d119e1fc2485b0d618c3e8a11364486f9c619e5a831cd117238c738cf30c33c9d)
(k 8 23 0x678650821543487313a2644b87d0ad2bc4f86883c97a194738a310233c182688df1f44b89f0e65f8c305689f11a274bd1861dc448e732c2743e8af08e1c4618ab13e2244689738c0d227c558930fa5e86f1862bcc709d0b21143447509215c33c7918632c2a832cbd37c2385e93e25c344af09738c639060cf32c608a30ea2b42fcd10ad1a22ac8309a27c32c7398e36cb505697a264558639a227415e5e87f13a24c618b51ac6d85e8c71e41b65e8cb13e2d4a32e41ce2fcad1821a44386b126274238688f61bc65824cad13e6f84e8b512a36c559721a22d47d0cb13a36c8d0e71122643588d12a1d4a305f9b63446395e6484e87196a2b42d4659ce1ce578658df19e36c5c98e18e2d4738e33248f0ad03e89910637c4f95a1bc438730ca32c518e317e274c90bf0c931c4f8970c72bcbd1821122644f86b0de38c6d96a15e31c6d8a31123044e8b52e49b))

set_option maxHeartbeats 8000000 in
private theorem closed_69_13 : ClosedState 69 238 (0x200000000000200000000000000000, 0x1000000000000515e440a1800000000000000000000) :=
(br 88
(k 7 17 0x6f93612c468a109b12e23c348bf2bc3f8658c115a37c990529c639cc309511e304528f619630c678c122438c5e8e713625c4f96a09937c418b511a30c5287d15e33cc702f8790da2b45e89b32c718c32e42d44188117e26c368e33241f4930b51321a4378b914230ca3)
closed_69_12)

set_option maxHeartbeats 8000000 in
private theorem closed_69_14 : ClosedState 69 238 (0x200000000000200000000000000000, 0x1000000000000515c440a1800000000000000000000) :=
(br 105
(k 6 24 0xe70e710612c4d97a114378bf0f636c4c8770638db2f4a11561ce4a88712638c39c7194a30c4485e8c319238cb10cb1b65c8cf)
closed_69_13)

set_option maxHeartbeats 8000000 in
private theorem closed_69_15 : ClosedState 69 238 (0x200000000000200000000000000000, 0x1000000000000415c440a1800000000000000000000) :=
(br 116
(k 6 15 0x10e6784698e17a3d8638cf25c31c508d10fe3044e8fa18e3c88915619e498679463242f44688718e5785e8d116220ca5)
closed_69_14)

set_option maxHeartbeats 8000000 in
private theorem closed_69_16 : ClosedState 69 238 (0x200000000000200000000000000000, 0x1000000000000415c440a1000000000000000000000) :=
(br 83
(k 7 18 0x37c4487b17218237c9f06f9062247197e2c41a22e4df31c25c5f8b50d2274448e708631c4f88d32c3445f8cb18e578db0db1a21c4558591022745a8cb1c6478738691b617c438950fa38c588b917e518659a617a2d41487b0ee0bc2688f1a234c4485a94a1fc438c115e2ace9)
closed_69_15)

set_option maxHeartbeats 8000000 in
private theorem closed_69_17 : ClosedState 69 238 (0x200000000000200000000000000000, 0x1000000000000415c400a1000000000000000000000) :=
(br 98
(k 7 21 0x1be1c65680915e39c3a8718d62e42c8678e317a5883b8e323414a678c705e16c318b918625c7382e4bd1ce30cdf20c38cc108315a4e8738b117a2e4609363a434c4a8e31ce6482c4618c937c558e30cf304810b11461dc258ad1d23247191e0c124c738c914621c2d8771423a4b506087114a6787d0fe23c4e8b517a39ca7)
closed_69_16)

set_option maxHeartbeats 8000000 in
private theorem closed_69_18 : ClosedState 69 238 (0x200000000000200000000000000000, 0x1000000000000415c400a0000000000000000000000) :=
(br 84
(k 7 19 0x2b47398217e27c739962e4274831a204a99e30c6897e4c82d4bf1ce478479d218219e4e86585e11c32c5911e1ac2f4e917236c4194e0db17c3c8ad1a24d8c509f19e2b4e302e4479d2678e71b65282f47199e30c4b8e918a294738932c424c318871822ac6889914a1ac3a8e318a648d3)
closed_69_17)

set_option maxHeartbeats 8000000 in
private theorem closed_69_19 : ClosedState 69 238 (0x200000000000200000000000000000, 0x10000000000004154400a0000000000000000000000) :=
(br 107
(k 7 19 0x23cab0af324658bf14e36c738678e71b627c5698226c1824a89f20c4b8e905695e32c738e31b629c8d0e71262ac5f8c911a084478d31d24e826c5398237c4b8db1d21be6489d18e528738314c128c298658c61dc4d8a51d231c6d96a0af36c990518e73146d89912e1f44e8bf1962d4a1)
closed_69_18)

set_option maxHeartbeats 8000000 in
private theorem closed_69_20 : ClosedState 69 238 (0x200000000000200000000000000000, 0x10000000000004144400a0000000000000000000000) :=
(br 108
(k 6 18 0x344750ca1bc588c30cb33c4f832cbf13e30c2290e1724a85e8db172538e90bd0ca25cc91262946b8568e9186628e7)
closed_69_19)

set_option maxHeartbeats 8000000 in
private theorem closed_69_21 : ClosedState 69 238 (0x200000000000200000000000000000, 0x1000000000000414440080000000000000000000000) :=
(br 89
(k 7 19 0xe32d46c8c50c52bc528df17a26c37ce70629be294438e31b23047489b1325886c8ab132294278b51ce478738d71d22943e8810da38c4a89928c37c5e8e71363645197e0e915c1f84f0be1dc5f86b0bd26c308658fa294478b111a6485388714a2647488d18e39cd10c114e2c443853132224528e309635ca903394632cd3)
closed_69_20)

set_option maxHeartbeats 8000000 in
private theorem closed_69_22 : ClosedState 69 238 (0x100000000000200000000000000000, 0x10000000000006443c0080000000000000000000000) :=
(br 108
(k 6 14 0xbb1720d714a4f97a20c3547f196314284a709118621cab0a11ae4785c8b309a174568a50f62ac6d8cb25c588e7)
(k 8 31 0xe71ae2844f89d0bd28c1865e9121d427cb10d715a2343b8a11625287189d16a4b8931b615e28c6d8d72a438c6d8450ae224498651f42bcc50529ae2443b8a918a538578c914e314ab0c91c6314314e112e274588ab2cc5c85c84e8a10ca1c43985311235c4189f1625a816c328d219c1386d0d6244308550a620c448b11466283b883112314658a108d2c4af0c91ae4784f8d71222c4ad1b616a1344985d0c92bc2a8c109f2b4a704f96a274588c51ce16a298ad11e29c3b8db1923f82848d13e23c288890ea2743d8b10b617c6d86118a20cd50499ae38c4e84b1822c45c8db1f4354578db09d324990498cb2d46d8a711e1f4588e71aa4b8568af0fe27c4889914215c35c7d1aa6185989d1ae324568598c91fc324a72ac7098e09f14e39cc104b9722245089316623c3e8a715a36c6a8ab1921fc7098e14a39c5e8ad30cbb))

set_option maxHeartbeats 8000000 in
private theorem closed_69_23 : ClosedState 69 238 (0x100000000000200000000000000000, 0x10000000000006443c0000000000000000000000000) :=
(br 91
(k 6 21 0xab0d728c6d85597225c438b112639cd90b51920da478770fe1344984b10e2e4628db15e30c3148d1462ac3e98e13a1ce1744e9b2598e1)
closed_69_22)

set_option maxHeartbeats 8000000 in
private theorem closed_69_24 : ClosedState 69 238 (0x100000000000200000000000000000, 0x10000000000006442c0000000000000000000000000) :=
(br 104
(k 6 24 0x8516a2ec538a91462444685394a16e498ad0fa05385f35c5d9824f82cc509b24c8568d72ac35c7b0d921c5889d09f17a1ec518ab15224ce71c63246a8e1)
closed_69_23)

set_option maxHeartbeats 8000000 in
private theorem closed_69_25 : ClosedState 69 238 (0x100000000000200000000000000000, 0x10000000000006440c0000000000000000000000000) :=
(br 105
(k 7 21 0x6389f2d45d8a716e0f4478e71422a42dc8d0c716e364b905b8d51862ecd90f62e45a8a11ce2a4a50619aa27c638e725c3643789f14a32c4b8c31ce4284f8e11ce2846387b0fe264ad0c716e2242f8b91aa2b44b8e11525885288d1c22c43285f0f62b4d10d51b63143789f132214354c315a31c5895614e11c3d85f08a1dc4b8cb1b2264d7)
closed_69_24)

set_option maxHeartbeats 8000000 in
private theorem closed_69_26 : ClosedState 69 238 (0x100000000000200000000000000000, 0x10000000000006040c0000000000000000000000000) :=
(br 114
(k 8 29 0x11a1f42d86517a314af1262b43d8449423545a87188329c18e578c91fc6c83f8d52942846a8a516a30c870b527c6886189f14e1f4638ad1a2354bb0bb0d22b4548b113e31c5291e1aa294618d913e20c438ad1623449706a8a90ac228c511e17c398851623446c8a126c2343083f17638c2686d18e2b42f8a511e14a3f8410c91862648316236430c971365984d8b32e431c598a71262f4548e30f62844f8d528c25c6c8d11662e44f85c97a28c2e47d17629c5496e0a530c638c907a1d46a88d1262e42e88f1b22cc4b86494e18e5b8bb0d527cab)
closed_69_25)

set_option maxHeartbeats 8000000 in
private theorem closed_69_27 : ClosedState 69 238 (0x100000000000200000000000000000, 0x1000000000000604040000000000000000000000000) :=
(br 103
(k 7 23 0xb10b12844c8588d10b61bc4c8be1862cc378a313e1cc219060a13942ecd32940a534cb11ca3e8638a51a24b8cb16e11239c378bb16632caf07288d1a21587915e28c589521ca4986994e17621c5886b14a25c348b70c724c3189f15232c4197236c5e8e30971b6294498c714e2e4c10db14e294d7)
closed_69_26)

set_option maxHeartbeats 8000000 in
private theorem closed_69_28 : ClosedState 69 238 (0x100000000000200000000000000000, 0x1000000000000600040000000000000000000000000) :=
(br 110
(k 7 21 0xe51722dc3648f0f21b23949f0294589866c8e519e3f8cb16a1b25784c8a516a27c548b91923d86b8c917a4b87294e2cc2cc4e8d91222e4538a93040a533ce509a1d43c89d13227c5a8cb1ae364870e517a2dc658d71b2498728d92ac35cdb0af12e708d5)
closed_69_27)

set_option maxHeartbeats 8000000 in
private theorem closed_69_29 : ClosedState 69 238 (0x80000000000200000000000000000, 0x10000000000007087c00b0000000000000000000000) :=
(br 87
(k 6 18 0x30cc714e36c728538db32436c648b219238c8d156314394468e32a4314729c20e530c518a71c63844a8dd20c3049f0c514e3944a8ab11a38c970314e11ba6097635c27c9b)
(k 8 24 0x3742b36cbd17e31c709ca1e45a8638a30529ca648890f22044182fce52a44f8e11c66581064d8551222243a8cb0f628c28c8d142638478e139426c6294a568478631ba2743a8bf1c214e5e87310614e2fc6495231431c628a921c21c28871112174358b50f2324538850e62f49f0c7284c105b192184378e1146374548658c918a2d49f1ca0b50fe6585b0e612c308810f61c43a8951ca3746d8c91466392615a1243c89f0cb1c623c6e8e13045e86589f2a4970a316a244428ad1ba0e4248970de1d43d87910e1cc3b89517a6b82f43787112a284529823941c26598e16a2845e92e17a2fc830528bd1ae609520c510e1c44a98231c728d724c6d8dd2ec2a43d89317e35c3887919625c4e8bb05e9062ec3287190a294274d71261d4648dd304304648db18a50826c5f9ca1e45089d0cb3046b9460c917a154428a131c7191e6182d4628a514e608db0e12b42a4c31ae38cab))

set_option maxHeartbeats 8000000 in
private theorem closed_69_30 : ClosedState 69 238 (0x80000000000200000000000000000, 0x10000000000007087c00a0000000000000000000000) :=
(br 88
(k 6 22 0x12625c438af31cc314e2a45a89b1ca11e5584d1c227c29ce31760972b4a10618e13049d0c71863248d0ab37431c3f89d0ce2b44187517618a4389f10230c648a7136374cb)
closed_69_29)

set_option maxHeartbeats 8000000 in
private theorem closed_69_31 : ClosedState 69 238 (0x80000000000200000000000000000, 0x10000000000007087c0080000000000000000000000) :=
(br 89
(k 6 14 0x394618a913a1d4ad0e518e2c46e86191e204709960b132c3946495a2fc408bd20c53831cad2ac2d4a10e10e13943c8e316a518d7)
closed_69_30)

set_option maxHeartbeats 8000000 in
private theorem closed_69_32 : ClosedState 69 238 (0x80000000000200000000000000000, 0x10000000000007087c0000000000000000000000000) :=
(br 91
(k 7 22 0x5913e2fc539823944d8690e132c394638d724c6188d0e11ba394b106098e2c44883d0aa144538b512613c658bf0ce384c90b512224c5289d2b426c408ad0b23945d8e11ae578394bd36c32c6484998e36c9705d98235c488db2ac23c708dd0b1394558d70da274b3)
closed_69_31)

set_option maxHeartbeats 8000000 in
private theorem closed_69_33 : ClosedState 69 238 (0x80000000000200000000000000000, 0x10000000000007007c0000000000000000000000000) :=
(br 111
(k 7 25 0x2488516e29c728cb18a17a30c629423845f8629221c232c638f20dd2c4728e1204176588b71c2448831b609b2c4408831122446d8a717e384ad0bb1ba384658fe1b64387092615a2dc638bd0a6374a50ad1c22fc5e9461ca2fc6d8e12ac384af0e51b63849f)
closed_69_32)

set_option maxHeartbeats 8000000 in
private theorem closed_69_34 : ClosedState 69 238 (0x80000000000200000000000000000, 0x1000000000000700740000000000000000000000000) :=
(br 103
(k 2 3 0x3846f8a1)
closed_69_33)

set_option maxHeartbeats 8000000 in
private theorem closed_69_35 : ClosedState 69 238 (0x80000000000200000000000000000, 0x1000000000000700640000000000000000000000000) :=
(br 104
(k 6 20 0x478a51821c45b8394b7035982394931d45889d1422a4284478f61623745089d1522d4b305b9ca4685f8a515e20c4a8b511a2cc5895638431ccf0b311a3845a90e2f46b8db)
closed_69_34)

set_option maxHeartbeats 8000000 in
private theorem closed_69_36 : ClosedState 69 238 (0x80000000000200000000000000000, 0x1000000000000700440000000000000000000000000) :=
(br 105
(k 7 23 0x9514635cb719638c5d8db05b8b5344718cb27c538468c714a17c2989f1b6204538e32ac2f431cb707e17c5d8e314e32cb30cb14a1d4688ab1ae2545e9520cb3246892e1921a2324b715638c2f8cb2142cc658db1ae4385d8bd1b64d8c30bd0fe5081844187b13628c3a8a92f4658c90e22144689714e24cad08914a6785189515a1ac1588319e6f8e5)
closed_69_35)

set_option maxHeartbeats 8000000 in
private theorem closed_69_37 : ClosedState 69 238 (0x80000000000200000000000000000, 0x1000000000000700040000000000000000000000000) :=
(br 106
(k 6 19 0x5d8608d21e45286f11a2bc2ecb11362dc2ec9f18a1be33c6d91207f13a3846b8dd304a90509be598ad1961362445d88d0f61c4498ab0ba21c318770fe25c678db102698d1)
closed_69_36)

set_option maxHeartbeats 8000000 in
private theorem closed_69_38 : ClosedState 69 238 (0x40000000000200000000000000000, 0x10000000000007841d00f0000000000000000000000) :=
(br 85
(k 6 22 0x6d8a906d9aa2fc3a8772e42c86a8b91524986d14638c4385c8bf1ae4f85d95a06f9726a8fe234384c70bf0b223c4389129c2ec6d8d714e4b8549861c62b4c50e315a2843d8e10da1cc4889714e23cd9)
(k 8 20 0x2f44d8659863646a8618a30ca254638811aa0c738c6595a6b81b65789b10e1a4499961dc6c94217a35c528d91365382846d9ae3549f0c33142343b8951aa1944389313e29c6287d06594a2b43888d0d231c4f893136314a12ec1aa2f44c88515e6d8711520ec498c71765c88f0e30991c621c4d8691266589f1be3646286f8d92f438c628950e226c5d98618637c5086b11e1645e8d92e49705c9b60812e4e31522946588f0b925c2e4658e311a2843a97635c37c568a51b60c63146f9961724b8d730c6c90611a31c5389b15235c628d90cb17237c4b89b0b23147188d1ae6185c9aa2ec354508bb1c64f97e03d9aa5f85918a2644186d9721aa518870db2541aa5f8db1fc1aa5f8db23c2f4479b20d5284d70d711224c4f8bd2ece1))

set_option maxHeartbeats 8000000 in
private theorem closed_69_39 : ClosedState 69 238 (0x40000000000200000000000000000, 0x10000000000007841d00b0000000000000000000000) :=
(br 90
(k 6 19 0xa62a4538710c632c5e89312a26c438719861864f827cd518a5c8658d529435c61956172384628c31c64b84789f1c235c468bd172134568c509e2d8db)
closed_69_38)

set_option maxHeartbeats 8000000 in
private theorem closed_69_40 : ClosedState 69 238 (0x40000000000200000000000000000, 0x10000000000007841d0030000000000000000000000) :=
(br 91
(k 7 18 0x6295e194264cb17a1cc3d8d51520d5384619721c2172384a90023f8658b91c24985c8c52ac30c559b21c22a430cb90fe1964a8658d924c4686c9565f8708db1366f85488d1263546f8bb1365382fc619722f4468ab1521b62a44f8823643845114e354a3)
closed_69_39)

set_option maxHeartbeats 8000000 in
private theorem closed_69_41 : ClosedState 69 238 (0x40000000000200000000000000000, 0x10000000000007841d0020000000000000000000000) :=
(br 88
(k 6 21 0x1263641c66f9721be5e86f95a3145086f91a2646382fce320431c830e31c2518708d91fc3847190e2945486f9360b93544688915a31c708a10b22f4bb09717e3644696e17638cb5)
closed_69_40)

set_option maxHeartbeats 8000000 in
private theorem closed_69_42 : ClosedState 69 238 (0x40000000000200000000000000000, 0x10000000000007841d0000000000000000000000000) :=
(br 89
(k 6 22 0x12a0cb2445484d09626c8d0ba2ec448bf14a0c314a658ad1c65a8b90bb10e0d42e89515a2342092e1be2b45c9062c47088f14e13231c5c8df162384b70ad18e2dcab)
closed_69_41)

set_option maxHeartbeats 8000000 in
private theorem closed_69_43 : ClosedState 69 238 (0x40000000000200000000000000000, 0x10000000000007841c0000000000000000000000000) :=
(br 100
(k 7 28 0x194408c50c52ec4382d0ae0741784911a30c428771c61965488314617e38c9f0cb29428c618750c31dc37c8706517a4f89114a38cb905c8e31c25198e10a1442583d0be1dc278750de194398a70b21c44b8a512238c6587b1524782a4cb0509965f8851222ec2f89917223c638e109e4a8254cb1462e45e8bb1c223c5f9660bb17e6f89318e2cc4a96208f32cb50c307e384ab)
closed_69_42)

set_option maxHeartbeats 8000000 in
private theorem closed_69_44 : ClosedState 69 238 (0x40000000000200000000000000000, 0x10000000000007801c0000000000000000000000000) :=
(br 110
(k 6 19 0x5487d14a26c5c94637c6b8a70df2ac4086391a0b928c6f8d720c4b8518931563644189b14e588638c92cc2345389b2fc5a82fc559722c4b7)
closed_69_43)

set_option maxHeartbeats 8000000 in
private theorem closed_69_45 : ClosedState 69 238 (0x40000000000200000000000000000, 0x1000000000000780140000000000000000000000000) :=
(br 103
(k 6 23 0x478610e2548d51961144085b10627c4b8df17635c6d86e8db1ae5282bccb17e3746b8db2d436c870db314638658a30b61c4438931563546e8a91b2508558d51b2314b1)
closed_69_44)

set_option maxHeartbeats 8000000 in
private theorem closed_69_46 : ClosedState 69 238 (0x40000000000200000000000000000, 0x1000000000000780040000000000000000000000000) :=
(br 104
(k 7 23 0xe10bb18e5c87109b11e20c6785d0b61d4b10d721c5a88d1ba2945982e4bb16a14c2d8c71421ac528a910637cad0af0fe1ecb70b11be2a45c8dd16e2d4930931aa2845d94e0509366e8cf1ae3845a8ad11e2949f08d1c2354a30df0df28c4f8a711a294548b51ba6485b9b20732345787d14a124378b917631c678c90c928cc3)
closed_69_45)

set_option maxHeartbeats 8000000 in
private theorem closed_69_47 : ClosedState 69 238 (0x10000000000200000000000000000, 0x10000000000007c4150042000000000000000000000) :=
(br 94
(k 6 21 0x2ec3d88f0df2b44d86d0ee1f46d8d30df2dc34cbf09b12a36c628d913a4886f8d324c364a905c9be364af0d312621c6296238c2dc6f98208934c6c8bb1c623c5b8c115e4f86f8a91062b43c8890f61144f86d122314a1)
(k 8 27 0x32cd917e37c08714e658db364698571ae37c4d95a20c4783d8790ea3146d89b17e17e36ca315224c7197217e1aa518d910623c4e8911ae14620c3789b0ae3546c93e18a2fc7195a37cc105c883314548ad1c61c6428658ea26433c9311e19627c679be364af06c9aa19e4385708e19e5385915a17e508af14637c33c578e32e438c6798a588678e31462e42c48311a3042c87515e1aa1ecad1021b2628314751024b83785f10237c6297e1b225c578df24c1ec658ad0821640085d0921e42a8a3172314872cc0d521c930df1a6428811ae2643289b0d723c24cc10d527c3546f8ad1661b46089b1321e4970ad2bc26c3c8b91aa6296e0af12e568730ce21c5f8418ee17c172629961fc35ca90d92cc5388f06b9824887d0c5274314891a60b93046599e37c19e608cb1a61946f92612632c378d908a1342f8e313629c3e88f1be4f85687711237c4f89313a588314c11a637c678a72dcbb))

set_option maxHeartbeats 8000000 in
private theorem closed_69_48 : ClosedState 69 238 (0x10000000000200000000000000000, 0x10000000000007c0150042000000000000000000000) :=
(br 110
(k 4 13 0x2dc4f97a2cc718cf34c6d88714e2c45c8af)
closed_69_47)

set_option maxHeartbeats 8000000 in
private theorem closed_69_49 : ClosedState 69 238 (0x10000000000200000000000000000, 0x10000000000007c0150040000000000000000000000) :=
(br 85
(k 6 18 0x608bb0b12e42c8bd0bb0ce5f86a95a1fc408258e31aa2e42c8bf29c2ec608bf1aa4f86f9b60db37c6a90e17e518438d91b625c7195e1be2ec6789515221c57899146354b705d9be6b8dd)
closed_69_48)

set_option maxHeartbeats 8000000 in
private theorem closed_69_50 : ClosedState 69 238 (0x10000000000200000000000000000, 0x10000000000007c0150000000000000000000000000) :=
(br 90
(k 5 12 0x27c3d8d51ba2f4d304997e608374d31825b81265f982628509ae1c6578db)
closed_69_49)

set_option maxHeartbeats 8000000 in
private theorem closed_69_51 : ClosedState 69 238 (0x10000000000200000000000000000, 0x10000000000007c0140000000000000000000000000) :=
(br 100
(k 6 17 0x1ae37c3689f17e28c5484f9822dc3046f8bf1263146c86f10e32cbb1a61a62ec5b86994e28c8f0c51b2154b30539a6304b51721b2558dd)
closed_69_50)

set_option maxHeartbeats 8000000 in
private theorem closed_69_52 : ClosedState 69 238 (0x10000000000200000000000000000, 0x10000000000007c0040000000000000000000000000) :=
(br 104
(k 6 25 0x37c698890c21d44e8e31ba23c5c8698e32c44188519e17e34c6e8e31ae33c871b627c33c9915209f15635cdf2ec13a33cdf26c37cad04a9be354a31660a11722c46b8ad37caf)
closed_69_51)

set_option maxHeartbeats 8000000 in
private theorem closed_69_53 : ClosedState 69 238 (0x8000000000200000000000000000, 0x10000000000007d20f4288080000000000000000000) :=
(br 86
(k 6 15 0x18e2c45982f43597e294639c61844089709335c6989b0bd0fa31c5889d1a610c4988313226cd10d728435cc3)
(k 8 27 0x30c13a244b30d21443285914a1bc4c86311e16638c2c92e254b90d928c44830c6a83d05a1dc4c86911e294378592e46b8d32841ae2282f94218c3c8d91465586b8a512a19c4c86b8b920c358810b924435c5889112a388a11461d45397a1b22844a8d717a1dc5886b8e31662acc31fc1aa618590dd25c30c851b24983d8d314617c718d50c310a3544a8831221bc2f43d07e0e32f46a9321aa518592e43545389524c6b8718d90b929c3c9565f85c8e306b8dd274a31061d42e49517e0a116261956638588850ea15629cbd0ee2744c8591222e46c8558890aa2743b8291b21d4638d72fc2fc588b90ae1f4218dd1323548d0a716231c3b8571aa5186a8e314e419a217e344518409563743646e87195628cb90a70e32ac3f8670e2186244b90e336424c618432042fc750b928c2fc6892e5e8718a30b91fc558751ba6390e0518b33746a8a11ae618d31c61cc418a718e2241ba589a22949b))

set_option maxHeartbeats 8000000 in
private theorem closed_69_54 : ClosedState 69 238 (0x8000000000200000000000000000, 0x10000000000007d20f4088080000000000000000000) :=
(br 93
(k 6 17 0xb11a21ae20c5397a2fc2c4770689ae2fc698c32b4162688810fa1946389b17e4483542f87714e1ac378bf214b90b11a630c5c9421622fc6a96616252818e5e8690a21ecd70ca1f44288d14a30c6a8bf166498dd)
closed_69_53)

set_option maxHeartbeats 8000000 in
private theorem closed_69_55 : ClosedState 69 238 (0x8000000000200000000000000000, 0x10000000000007d20f4088000000000000000000000) :=
(br 79
(k 5 14 0x58861942234498a30d22b46c8a50c310e28c448a512e164638ad0d238c689721c6374bb)
closed_69_54)

set_option maxHeartbeats 8000000 in
private theorem closed_69_56 : ClosedState 69 238 (0x8000000000200000000000000000, 0x10000000000007d20f4080000000000000000000000) :=
(br 87
(k 6 23 0xd116212c2c88d1322e44087d0a30fa448750992b4618358d120c2e43d8812cc4d8a11ba0c31c65f8d70d73445087d0bf2e41d4831ba558688c327c52820cd51a235c598bf0fa26c508a51ba5d8d9)
closed_69_55)

set_option maxHeartbeats 8000000 in
private theorem closed_69_57 : ClosedState 69 238 (0x8000000000200000000000000000, 0x10000000000007d20f4000000000000000000000000) :=
(br 91
(k 6 17 0x35c419b2184348ad1a617e35cd11121ba498618d125c4a85f85992221c5185114a5e8688d90d921c17a68972144528dd0fa25cab0d116263831cd11ba5d835cd11b2374af)
closed_69_56)

set_option maxHeartbeats 8000000 in
private theorem closed_69_58 : ClosedState 69 238 (0x8000000000200000000000000000, 0x10000000000007d20f0000000000000000000000000) :=
(br 98
(k 7 28 0x3f8965e8d912a2946b8530c6274358d52443882e4bd2c430c8113610626c8509d1ae3646a89b11234c428a52842fc598b125c6385c85d0e21aa4089b0c631c870bd2b430c6a88508631c5f97617a2944d8bf1ae5b82ccc31a625c5f8619762dc6387124c2844b8d31261d44c8830e24f85089b17624c568bf1ae364af)
closed_69_57)

set_option maxHeartbeats 8000000 in
private theorem closed_69_59 : ClosedState 69 238 (0x8000000000200000000000000000, 0x10000000000007d20e0000000000000000000000000) :=
(br 100
(k 7 22 0x2742b8b10d229427c409461846986c8a314a5087b04d8a33146b87b0be448b90571dc15e3b8b71ba2c4338d734416e6c8a118a17c529221b25386297e0d10ea518d318a284438892f43745c8b11ae28c0f8a505a25c5f85f8e62f4c708118e1646b8a50ee2bc5f8bd0f629c6e8d323c214348d116e1d43b8c714e23419c7b17a244698510be2fc2245c95e2946e97615e2dc398d918613a28c5e8a5142628bf08113a68830c689ae2fcc70bf2ec93)
closed_69_58)

set_option maxHeartbeats 8000000 in
private theorem closed_69_60 : ClosedState 69 238 (0x8000000000200000000000000000, 0x10000000000007d20c0000000000000000000000000) :=
(br 101
(k 7 19 0x12a6e8c5192588d70c929438c8d0d912a5386e9761c62ec6489f1121924e87194a5c85d8951c615c398c31ae29c5297a0c32e46b8d30c527c6e90605e8f6508b91b23146188d2cc1425c8d716626c6e98e1860d72844888718e29c5186511a38cbd0d21f4284c50c31761ccc924c1925c8a70d31922344497a2cc970c904892a194648712f44b8891261ec6987514e5f82c4508b3374628c317e35c6489f176364af)
closed_69_59)

set_option maxHeartbeats 8000000 in
private theorem closed_69_61 : ClosedState 69 238 (0x8000000000200000000000000000, 0x10000000000007d2040000000000000000000000000) :=
(br 103
(k 6 19 0x578d917a2241387716e34c528b916625c498670d31862e48706890a2f4344af1262dc4a8c31ba5d85c8af10a31c498210f62ec478d31362949f0b91026282f4b91ba38ccb)
closed_69_60)

set_option maxHeartbeats 8000000 in
private theorem closed_69_62 : ClosedState 69 238 (0x8000000000200000000000000000, 0x10000000000007d0040000000000000000000000000) :=
(br 109
(k 7 25 0xd516e5f8d30e62042888f18a30c5d89f13228c678628b71765281f44c89b18a6489508e28c5b8bb17e244618d12b42ec478d913e16c3e86911a2442b87f0d62544387913a28c698c31aa29ca10c532c15a2644d8cb102284358bb0e23442d992364af0a50f2204448991422b4ab)
closed_69_61)

set_option maxHeartbeats 8000000 in
private theorem closed_69 : ClosedState 69 238 (0x200000000000000000, 0x1000000000000000000000000000000000000000000) :=
(br 102
(k 0 0 0x0)
(br 118
(br 114
(k 7 23 0xcb1262044f8e135c5b8d919e1c25f86889914a2b47f1aa0c32bc658ad0cb1bc4d87719e31c6a8d917e418354b917632c5b8cf1a24b8498bf06e16c3687f10a2444d8a91723846c8cf106344a10254d52e4708d916e31c619561722ac5b86911e33c488a91966285d8b31b2538384931b2284428971061a22e49b12229426cbb2c412630ccb15a354558970cf09e2d96a0b937cc9)
closed_69_11)
(br 117
(br 112
(k 7 25 0xc1254cf1be34c5e87b1c62c46e8608b127c408588ab1fc3548f0cb1c634c6a94e19e3549b0df1aa304699661be254558c10ea33c5997e0ad32c6f8659321e4558d31ba354354b321c34c568bf1c63646a9461be2fc568e319e2646c95e1522e44a8cf0de23c5f89b15e2646f8ad2dc19e498a10a32bc6a8338831625988113a364274a70fa15e1e47190e2f4c50b7166364628bf3243045b85311a2a4358b91c625c6a87511e264568a11622fcb5)
(br 106
(k 8 26 0xba37c608d712a1bc528609261ec344790d71821d43195e3741d2508ad1322945798e0f22b46b8970ea1426390618a698418750023746989d20435c294c715634c4e91e1661bc698691ba39cb709711e2cc568b7126374698d72a420c638811ba274738b7182538578a71062a49b0b31ae31c508810ce1b43e8dd15e21c539961022a4508990be304538dd1be1be6388f0c72bc32c7b2c423c3a8771023445587b16e0933a46b98e186528a71625a82c4c713a2a44387b11e2ac284b51ce0a9034b718210e24c448e929c9f0ad1d22845986f0f62544685b93e2044189916239cd9)
(br 110
(k 8 25 0x7488d0ca1e42c4a31b630c5283f88d1562f4438ee13a2946f8d10ca28c6d94e186294558d11ec37c890951b6344970db166294658c313225c388a11121ec558d92bc1ec3b8891b630c6896a1863447497212a36cc70950f21ac688d90e63a45a86f8e929c588a10d116230c970c32bc830c714a36c9b0c717a25c228350b2284438e91b22d45587b15e16a518db1864f85e8470f214c6185e95e36c2bc7b1b214e5187716625cbf04c87f1022acbd14a2cc38889172344d309d1661fc528a31d232c32ca70bf3648f05a93e2cc528c12dc2fc558b50ca284598b114a26c4f8b916e34ca9)
(br 91
(k 7 25 0x4489915a2e4328e92bc2b4629b22ac4982044a98a6486b8ad1b22e4648f61923646792e2d46183c89b0d22ac5a8ad192478324678d7364bf0b51322346499639c1ae204398a3364658b518224c6f8e729c234568b912e39c6f8e916a28c32cc927c364498cb0f22b42fc468b527c648971ae548294b91926982fcd91922344a8cb1ce37c518d32cc126648991962947483a40d2d4558b318a2bcc7)
closed_69_21))))
(br 116
closed_69_28
(br 115
closed_69_37
(br 114
closed_69_46
(br 112
closed_69_52
(br 111
closed_69_62
(k 8 27 0x18a6c8b916217230c2f85d16a374bb0a21b425c6e90e1fc3648f17a2b43649f09d1921f45e8dd16a1b2628628c91ba478314d91822d47f0629b24f8db1865f8658c10dd21c548d511e1723e94e0c914e1ba438813646d8d528c0a72fc5e8c5364ab06a88717e2b45488f1362f4c11b257836cb514e23c618bd1b26885d8d914a2ac488b117a28c1f44c89111a25c4a8b52fc618891ba5985f8770d223c628d11963544d8c312e6782e4d51ba28c5287d10629c368c91622d44886597e18a2fc7f0d533c3644a87f1963248f0c514a1cc10e6295226c6488f11a29c6793e344d30558b315e518ad1aa6b82e46d8a51362cc688bd18a6086486f16a5685684997a1c4648d70da4684f86097a1bc6d8771ae418608d711e538d30c917e1445689b17a29c6d9460b91824c89b18a34c2b4a514623c6d87717629ccb0db1ae3444186893e21c598c32bc344cf31ce3)))))))))
end Case69
namespace Case70
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 70 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 70 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 70 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 70 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 70 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_70_0 : ClosedState 70 238 (0x400000000000400000000000000000, 0x800000000000055926012000000000000000000000) :=
(br 92
(k 5 10 0x3a43a4a11821be4b82bccd26c3346f8d52cc4986f94a33c33c5684b0ee37cc7)
(k 8 24 0xe31ce1944389f1361dc4984c8e333419e568df14636cb51aa09f2243686f17e2ec718d50bf36c6790218e34c71881166274578d50bb14a6795209719a36c850db2bc33c6d96a37cc109710233c2448310e2743186b1822bc24c408912a4204bf13219e2fc6f8e32ec1ce698cd126182578bb0cd176539660b539c953242b4538d509b1123046d96a18e34c608ea24c1125789315a29c679920d52bc950af0ee2445a88914624ca904899a5b83046495e24c7d0cd1522dc6a8cf1b63045a94a748718cf10e2cc318ad0b2214378e906a98237c9b0fe36c3044288716629cd312a1c63a4244db12a34caf0d32fc13660859066104358df166354238890df2dc7484299e1bc5f8748da254a506988a24c1267497e164318b312a29c6f8d513221ccd0e90772b42b8950de35424ccd0bf36c6790217638c38caf0861bc498e91b634c2b8bf19a548698bb39ca1))

set_option maxHeartbeats 8000000 in
private theorem closed_70_1 : ClosedState 70 238 (0x400000000000400000000000000000, 0x800000000000055924012000000000000000000000) :=
(br 97
(k 7 26 0x5784b0d61d44f8551462fc430b21bc538711360af284568e7146428791760671766694a0d51be508810de2dc738711762945185b27436c3c8a315e29c910df1b63f840891176638e90a91022446d96a33c31c5387f1ce36cb9)
closed_70_0)

set_option maxHeartbeats 8000000 in
private theorem closed_70_2 : ClosedState 70 238 (0x400000000000400000000000000000, 0x800000000000051924012000000000000000000000) :=
(br 110
(k 4 11 0x166284679a62e428c569821464e85099239c618e9)
closed_70_1)

set_option maxHeartbeats 8000000 in
private theorem closed_70_3 : ClosedState 70 238 (0x400000000000400000000000000000, 0x800000000000051924002000000000000000000000) :=
(br 88
(k 6 18 0x334698df10a13a2fc990931f42dc528870fe20c498ad17e1be698631325086f8570ca4d8c104389b34c649d21a637c6689b28c37c638e91b65c8dd)
closed_70_2)

set_option maxHeartbeats 8000000 in
private theorem closed_70_4 : ClosedState 70 238 (0x400000000000400000000000000000, 0x800000000000051924000000000000000000000000) :=
(br 85
(k 6 16 0xd31322cc6e9821e4304870b725434c6e9d2182518af0c115e21c4a8cf1c66a826c599824f84488313239c4a8a31b65a8c30db1ba354b9)
closed_70_3)

set_option maxHeartbeats 8000000 in
private theorem closed_70_5 : ClosedState 70 238 (0x400000000000400000000000000000, 0x800000000000051920000000000000000000000000) :=
(br 98
(k 7 22 0x2eca50b63245987b14e36c5b869956176428810771ce4b82ccd30f20149119e374156294d313217c238891d233c3489f1021ba598790fa608b908512639c668e91b65a834c6515621c5a86918233ca30e91562846088316e2e47395e1c62ccd5)
closed_70_4)

set_option maxHeartbeats 8000000 in
private theorem closed_70_6 : ClosedState 70 238 (0x400000000000400000000000000000, 0x800000000000051120000000000000000000000000) :=
(br 107
(k 6 22 0xcd1ce1ecd312e374598c30891663f8871721d25285c93e14630c5c9562546d85a8db1725786f96e1be30ca10db20c1a6558b91b6628cf)
closed_70_5)

set_option maxHeartbeats 8000000 in
private theorem closed_70_7 : ClosedState 70 238 (0x400000000000400000000000000000, 0x800000000000051100000000000000000000000000) :=
(br 101
(k 7 26 0x5a8751aa1ac0c8a51861cc6705c9be31c791021be30c749221f437c9713e36c31c6a9460df2e44887d0e628c618e91b65785c88315e24c408d51562246d8e91461be328638df1465893a28431c990b91aa5985c86389938c4088913a2cc588b51be6085896e1c6628578bf1be2d4bb)
closed_70_6)

set_option maxHeartbeats 8000000 in
private theorem closed_70_8 : ClosedState 70 238 (0x400000000000400000000000000000, 0x800000000000051000000000000000000000000000) :=
(br 104
(k 5 19 0x10a284cd1962ec568c30529825581dccd1822949d17210a1e4448a31b62e4a910e35c718d51263246e8e7)
closed_70_7)

set_option maxHeartbeats 8000000 in
private theorem closed_70_9 : ClosedState 70 238 (0x400000000000400000000000000000, 0x800000000000050000000000000000000000000000) :=
(br 108
(k 8 27 0xe92e4648ad08e15a4884b0fe1364385f8c230433c538bf28424c508570d62046e8b91d23347d0539a64c88304d97e34c4b8c72c43a4418df17e548568e91822c4b50ad172374508e91be528698bf13224434cc11d24f826c6e98e2e45a8c914233c950c718227c4c87b19e374669761822d44d8d51be5182b43a92e2645885112a1ec418b51d26585d8dd1466884d84d0b224c2488917225c538b106634431c8714234c6785896a2542fc439461321147485d27c3a4a5176558e7)
closed_70_8)

set_option maxHeartbeats 8000000 in
private theorem closed_70_10 : ClosedState 70 238 (0x400000000000400000000000000000, 0x800000000000040000000000000000000000000000) :=
(br 112
(k 7 29 0xbb152254438891262e44d87b1d2344588bf18633417624c438cf1242f8cd2942e4b51460d118a5d8c31962fc850371461ec499021b22944985f1522d45c8bf19a196448d125c2e46c8571d22246793a1b2508518bb17e2d46195636c1d2668c113e17e4c89114620c508790ab26c5c8d92bc156324c12cc6b8dd)
closed_70_9)

set_option maxHeartbeats 8000000 in
private theorem closed_70_11 : ClosedState 70 238 (0x400000000000400000000000000000, 0x800000000000000000000000000000000000000000) :=
(br 114
(k 8 25 0x24c384ad17626c6a8a506395a3045d89d1dc26c488c11661dc850449823846b8c32ac304528d519a3f8658d11ae2b43386d1aa15c8119e29c5f8df09d1be33c448931ae3345f8851c25085092a142384af05f99633cd90af19a4c85d8ab142264488b712a2fc6c8df2c419624c619121c44382f95a2544c8cf2d41866f8d513221c6c8e119e3044a8b3324274508e10920ec648d5072364678c116220430ca31ae5484c87f0de1e4538d1162334648bf16e33cc5)
closed_70_10)

set_option maxHeartbeats 8000000 in
private theorem closed_70_12 : ClosedState 70 238 (0x200000000000400000000000000000, 0x800000000000430a9d038400000000000000000000) :=
(br 91
(k 6 29 0x960f43283f0aa15c3786108e39c3993a2445a8db0ba264548658fe1ec4b8df17628c5584589b0f21c46e9aa1aa5086d95a1ce2d45c8e91be36c95)
(k 8 25 0x6894e26c6a89f1ba32c1b26886b0c637c4089b196374bb0991761bc3d8650c636c6f8a312e22c238e730c1965e8730ba26c5d8dd0e730c6d97213218c688689ce14c6d8689be23c458659723e85e8b90c21ec238df0451ac2e8d50dd1aa5d8971fc2ec4e8851ba27c658d91aa5085e8d114630c6a9d206897a518618cd11e7489d0e926c27c4b88f136264459aa5586e8e704611c4086b19a28c508e91aa2ac890dd0d50a620c138cb0d127c6c8dd2f43544c8dd2ac2ace90de36c2ac6d8e92e49506f8b91ce4f89917613e36c4585b12e1bc2387d07e23c118530c62047912a2ac748dd0e71b63a46e8ab12e1dcbd12254836cbd0dd1be5d86e8811aa51837cbd20c3748f1861be2eca10bb2a41be5e90a1ec738890dd13230c739965686f8cb1aa067344910ba2b44c8611b2274748c310a36cb5))

set_option maxHeartbeats 8000000 in
private theorem closed_70_13 : ClosedState 70 238 (0x200000000000400000000000000000, 0x800000000000430a9d038000000000000000000000) :=
(br 82
(k 5 12 0x3188f1be344364738fa24408f374689862dce907e10623ca90d11b65a87499a116344a1)
closed_70_12)

set_option maxHeartbeats 8000000 in
private theorem closed_70_14 : ClosedState 70 238 (0x200000000000400000000000000000, 0x800000000000430a9d018000000000000000000000) :=
(br 89
(k 7 18 0x5b8dd0d5186374d114229448830c6a8b7274cd0cb14225c6f8fe0cd274891520d519a4e8a512225c368e70ae2a47907919a2a46e8a51f42145088908a13c548991ce1e4ab06688932c73855142374528a91064a8738dd2ec1e44e8910e72d4428ab1be5e86a8b70b61a4268910c2294558891be3749b)
closed_70_13)

set_option maxHeartbeats 8000000 in
private theorem closed_70_15 : ClosedState 70 238 (0x200000000000400000000000000000, 0x800000000000430a9c018000000000000000000000) :=
(br 96
(k 5 16 0x5989f1521e44a8e917236c2dca50fa26c5a8bd15a19a658df)
closed_70_14)

set_option maxHeartbeats 8000000 in
private theorem closed_70_16 : ClosedState 70 238 (0x200000000000400000000000000000, 0x800000000000430a8c018000000000000000000000) :=
(br 100
(k 6 16 0x1ce36c36c9f0db2e45288f04d9be3546093a3a4668b70b919a2dcbb0490ea3345b8e91ce364910d113e23c2387d16a154488a512a1bc318d91ce5485b8cd17a2ecb3)
closed_70_15)

set_option maxHeartbeats 8000000 in
private theorem closed_70_17 : ClosedState 70 238 (0x200000000000400000000000000000, 0x800000000000430a8c010000000000000000000000) :=
(br 87
(k 6 17 0xbb14e264749aa2e43f86d8e715a6482ec539aa324831820bb354609660321143c8df1922745d8ab1062444c8b912e2ccbd0c9166528d9)
closed_70_16)

set_option maxHeartbeats 8000000 in
private theorem closed_70_18 : ClosedState 70 238 (0x200000000000400000000000000000, 0x800000000000430a8c000000000000000000000000) :=
(br 88
(k 7 18 0x30c5e8850d6364374cb0bb15e2f4e70dd2a439cc90af1b236c648dd2541ce648d917a3746192e1b63a4568dd1861ac7391218623c4e89110a28c4485d14211c528e91925986f86e87d1862f4cb06112a11c448832cca707399628ccd0db1d25a8c1)
closed_70_17)

set_option maxHeartbeats 8000000 in
private theorem closed_70_19 : ClosedState 70 238 (0x200000000000400000000000000000, 0x800000000000430a88000000000000000000000000) :=
(br 98
(k 7 23 0x748b30d22144d87488f2ac364a30771b25785796e1d4294668e716605c4d8b70be374910748d53642cc6c95e1d43d8971fc294b90cd22c3445c8dd1ce1aa5988b2f4204458b90af2f42c85793a1b45d8971a2364c906c9aa334318dd1661ac1b22986f1161043b97a3243a4b91a24a85e8dd19a50883057897112364d51ce3245b87b106344ad0e915a28c6e8c319a588588d91925a8748d11aa2bcc1)
closed_70_18)

set_option maxHeartbeats 8000000 in
private theorem closed_70_20 : ClosedState 70 238 (0x200000000000400000000000000000, 0x800000000000430288000000000000000000000000) :=
(br 107
(k 7 20 0x668750fe0fc4789f1be2bc6a86a8cd1b63049d0d521406f14a3f9823343e8cb1be5086d922364264538af06620c4487d16a364528630e23344b8cb2e43346d8b90f21ec428a31425583c83911e1a44089b0b21ac5a8a716e2e43e8911b26283b8b72b420429c950658fe508b313a214b1)
closed_70_19)

set_option maxHeartbeats 8000000 in
private theorem closed_70_21 : ClosedState 70 238 (0x200000000000400000000000000000, 0x800000000000430280000000000000000000000000) :=
(br 99
(k 7 23 0x19c2f44a8dd0ba4585c8d71ba5384190225c4d8508bd0fe13cab099136354b70748ce4486a8e93140ea29cd518a2e45e95e16e3146e96618a738314599aa2dc658e716a2648f0a7172618618a711225c3a86f8d613c37839c6723c238e918a35c39caf1220df22cb32c439c348c31aa1864894a1d22e439c891062944f88f1622d4c90cb1aa0b43a8ab1ce3143189b17a2645b8c91ba5d8a9)
closed_70_20)

set_option maxHeartbeats 8000000 in
private theorem closed_70_22 : ClosedState 70 238 (0x100000000000400000000000000000, 0x800000000000617281115400000000000000000000) :=
(br 100
(k 6 14 0x13a2f4538e332ce519a28c19a4a9661ca408658e3214394658530d229c6a8e3244618488c315e16c5a88b13215e538728c3254c7)
(k 8 29 0x629ca0cb0fc4c86b10a284288690cb2cc498e33341c6668d109a29c23c511122a82644f8e33346889314e2f4ab04e8bd16e2cc2d8570de11c3486d11e28439c890ca38ccd0ab1421941f84d1c6344e520413a38ccd0e315e394bf14e23c5984c8e514e23c5e86d1c6628fe1662ac428a116e144368688c53945386f1ce2bc7192205f11239ccd1262aca30438e71c6668f60d108e1a43a86f0e2284498910f638ccd08114626c498991a2728fa1ca6a82ac7286517e24cc50fe2842bc669aa1662dc8104098a478738d519a3d86a8fa142538e331c1362243b899334298a10e5344224bd0e61f46a8579ce1ec638e314e4a8d70c50ba38c518334791ce598718ea2643d89d1aa1ca334688e31aa4887305b99a4f8d70711aa1d46b89f14e23c2bc718fa2244a98e09131c6685313635c5e8cb214b505e8b51a2728c714239cc3))

set_option maxHeartbeats 8000000 in
private theorem closed_70_23 : ClosedState 70 238 (0x100000000000400000000000000000, 0x800000000000607281115400000000000000000000) :=
(br 112
(k 4 8 0xbf11e2d4438d512a38ccd)
closed_70_22)

set_option maxHeartbeats 8000000 in
private theorem closed_70_24 : ClosedState 70 238 (0x100000000000400000000000000000, 0x800000000000607281115000000000000000000000) :=
(br 82
(k 5 18 0x6488f0fa28c6889d142354669ca1ec498e10728c92cc618479961ccb50274cb334b70cb3146b8e7)
closed_70_23)

set_option maxHeartbeats 8000000 in
private theorem closed_70_25 : ClosedState 70 238 (0x100000000000400000000000000000, 0x800000000000607281105000000000000000000000) :=
(br 88
(k 6 21 0x458458b60cc558890ea1b44884707a314278d70489ce3e8bf0bf26426c4c8d116e2fce50c70fe2443e8a5186214b50648ab3946b8b528c5e8e1)
closed_70_24)

set_option maxHeartbeats 8000000 in
private theorem closed_70_26 : ClosedState 70 238 (0x100000000000400000000000000000, 0x800000000000603281105000000000000000000000) :=
(br 110
(k 6 23 0x1961b42b87512a1f4288611122646483b0e228c488a117e1ec2f4458b319a24444895142324e51aa30c6b8e1)
closed_70_25)

set_option maxHeartbeats 8000000 in
private theorem closed_70_27 : ClosedState 70 238 (0x100000000000400000000000000000, 0x800000000000603280105000000000000000000000) :=
(br 96
(k 7 24 0x1c2598a31c6394309261944e8c910e1ba2fc579621c2638588dd1ca4487092a19a374728a11923e8324af07e1cc2a88913a28c378871ca5a8d11ae1ae5e8638e51023245988715e384c30d710224c628cd17e31c4393e19a314648e11c65286e8911163844487293627c618af0e53346887294a2f4ab)
closed_70_26)

set_option maxHeartbeats 8000000 in
private theorem closed_70_28 : ClosedState 70 238 (0x100000000000400000000000000000, 0x800000000000603280101000000000000000000000) :=
(br 86
(k 6 17 0x1a238c628ab1ba1c62846e8af39435c4387518a2fc718408a727c328b112a638c91ce0e51c6578e718e224438d712a29c478718c9214394d10d127cb50dd17e708578c51c63749b)
closed_70_27)

set_option maxHeartbeats 8000000 in
private theorem closed_70_29 : ClosedState 70 238 (0x100000000000400000000000000000, 0x800000000000603280100000000000000000000000) :=
(br 84
(k 7 26 0x2547388f33419a559ca22c1ca6597a19a394a10af24c42891073996214588e1204718718870f60ec3b8bf0de174498658ea2144c8658fe1ce1bc4c8871424a8e131c394a70cd28c11229cc717a38cd50e50b612c5189316238c708e71aa5281fc5b99629c6a8e318e5a8294689ca31c739861ce2d42d87b126254708d117e5685589317a294728d11866082ace51822145089d12a2b4488e11aa6e8d7)
closed_70_28)

set_option maxHeartbeats 8000000 in
private theorem closed_70_30 : ClosedState 70 238 (0x100000000000400000000000000000, 0x800000000000603280000000000000000000000000) :=
(br 92
(k 6 19 0x314718b30c531c538638732d46a8d70cd18a408638e318a4a84989d17e21c408a71c635c6a952374314ab0e31ae608638932b45287197a1ae588e1)
closed_70_29)

set_option maxHeartbeats 8000000 in
private theorem closed_70_31 : ClosedState 70 238 (0x100000000000400000000000000000, 0x800000000000603200000000000000000000000000) :=
(br 103
(k 6 17 0x1922a46a8578a91aa2c4e51c63041ba2c4e52fc3045f8dd2e40bf214e51420bc388b7172324a513e1a22a45f8e52b41bc608e530c22c528bf1866b8e70851465e8a7)
closed_70_30)

set_option maxHeartbeats 8000000 in
private theorem closed_70_32 : ClosedState 70 238 (0x100000000000400000000000000000, 0x800000000000603000000000000000000000000000) :=
(br 105
(k 8 25 0x1523846885318235c2bc770932fc3f86895a15a2bc5a8ab1c24f85594e1ae38435ca90b614c3b8a71d42bc5f85315a2d4c50d718a1d4738cd0ee384578d5214294708af14e354548031ce2ac9109318a21c5585f19a35c5f8c72e41142e8a50a218e3e8690ee1fc548d119a3848b0c7122184738750c72243886395a5083a87113e16c358ab1162d4668e71ae384990bf1821a4708d71024d85f8850c6134688891721ac5a85f0c72b4488e10872942b48b136588528b917e1343a85f13e2d43887313231c2fc5a8d72c44596e08118e5c8c10a71362fc4f95a116304509522bc448b116e678e5)
closed_70_31)

set_option maxHeartbeats 8000000 in
private theorem closed_70_33 : ClosedState 70 238 (0x80000000000400000000000000000, 0x800000000000700fc4100000000000000000000000) :=
(br 90
(k 6 21 0x659ca31c528af17e384388709be17e31ca90e326411e6390a21c25c458e11c65886f8b70de5d8638af1be1bc598a51c62ec890bf2f40b3132488b10e2224cb1c238c9d14617e4f8db)
(k 8 21 0x2643946f8c32b44a85d87716624c4b8c30ad15623ccb2a40a932c28c99106729921be30c5387315632c5d90a08b122648339522fc3e8df31c116639c60e53242c8b715632c378950df36c719021ca37c31ca910215c5986f94e1ec1be2dcc71b63946e97638ca10c306f97a23c5998e214658729920df22c338851ca2ac6d8dd2847196217a30c6488f0f6284568b11c6374e10c31be0ce394c701d4cb10e284558b13946e9520df2f46e97638c1862f4e51be19c3b87d0be38c638c91e4709121b61866e8598bb18e374a90dd1965886d8f617a708e3274186728c908b28c638870bf1ba32443952274708b71c6528384c70d629c4a85d14a1be5086f90a2046d8708a93249f0e10c91c2418671322ec448548e131c558b116e27c36c9513a38caf))

set_option maxHeartbeats 8000000 in
private theorem closed_70_34 : ClosedState 70 238 (0x80000000000400000000000000000, 0x800000000000700fc4000000000000000000000000) :=
(br 92
(k 4 15 0x1222c4528b515a2044a88915e2ec5089f14e374df)
closed_70_33)

set_option maxHeartbeats 8000000 in
private theorem closed_70_35 : ClosedState 70 238 (0x80000000000400000000000000000, 0x800000000000700f44000000000000000000000000) :=
(br 103
(k 6 15 0x1c631c7086517a1c23247b17e1c25d85a9561be31c4e8e5214458a705698e394a10c91ca30c4e8b51162fc5194a0e52b4b1)
closed_70_34)

set_option maxHeartbeats 8000000 in
private theorem closed_70_36 : ClosedState 70 238 (0x80000000000400000000000000000, 0x800000000000700f40000000000000000000000000) :=
(br 98
(k 5 13 0x1962b4678ab11e2fce50cb1222cc7098e0e51562c4cb15a4483845898e3946d96a27c578b9)
closed_70_35)

set_option maxHeartbeats 8000000 in
private theorem closed_70_37 : ClosedState 70 238 (0x80000000000400000000000000000, 0x800000000000700740000000000000000000000000) :=
(br 107
(k 0 0 0x0)
closed_70_36)

set_option maxHeartbeats 8000000 in
private theorem closed_70_38 : ClosedState 70 238 (0x80000000000400000000000000000, 0x800000000000700700000000000000000000000000) :=
(br 102
(k 7 20 0x6486716e2645e84c95618e3d8538970ba2246e8e51922dcb117609932c538bd1462849d04c8a732c648a313a2845d8bd1be488658bb2e428c4986f13a18c810cb1622ec850a72bc0c724ccb1722ecb51ae09916a30c58996628e3)
closed_70_37)

set_option maxHeartbeats 8000000 in
private theorem closed_70_39 : ClosedState 70 238 (0x80000000000400000000000000000, 0x800000000000700600000000000000000000000000) :=
(br 104
(k 6 19 0x29c2645b8b12ac448d71421c4428870cb13a2c45087d1c2334e517a1962945c8732d419a5b92233c16e7284499a244439462fc628db)
closed_70_38)

set_option maxHeartbeats 8000000 in
private theorem closed_70_40 : ClosedState 70 238 (0x80000000000400000000000000000, 0x800000000000700400000000000000000000000000) :=
(br 105
(k 7 27 0xdf19a2ec2f45984d12a05c338cf0ba204890e224c718668a119e24c6d8bb1c65c8324b72d4438648e31a22d4910df2bc2bc448b512636c5b8ab28c1921ac518cd2dc438cf1be36c4190a172324a50bd1665485d8a104e174388a91c61d46d85d8e32e4649320b52dc668bd13238cd70bd1be2144b8a512a2dc5489114e22c498448912e43a8710892844c95a1022245e8a10ad0ec288a915e2ac4b87b0ee1c645887126638e5)
closed_70_39)

set_option maxHeartbeats 8000000 in
private theorem closed_70_41 : ClosedState 70 238 (0x80000000000400000000000000000, 0x800000000000700000000000000000000000000000) :=
(br 106
(k 7 29 0x91172164238730f2294358931161d44f8e10cd2242f46e8a72a42a46595619643855887096374358e123c37ca10831162245586b14221c3789f16e32cb306d9a6648648bb13e3345e8870462846e93216622c5589f142334408e11ba32c6490a09134cad0e1116284cf1ae08734c6f8cd0962046488f0e227c2649515a22c558d72bc628d1)
closed_70_40)

set_option maxHeartbeats 8000000 in
private theorem closed_70_42 : ClosedState 70 238 (0x40000000000400000000000000000, 0x80000000000079015e000000000000000000000000) :=
(br 89
(k 6 17 0xb1116244568bb106294428a315e264214cf0c11be244578b51c635ca914e0dd2c49d03c8b11be274dd0b22b4678830bd2644a8a72dc2dccb)
(k 8 28 0x609ae294548831626d810e5e93622c6f8a7152294578b11b250838c5e8931b66588f1b22c46086d96a37cad04b8d92f4608658db2946f86d96a3e82b4871261ae354c109e37c4c8b51b62c4950db1aa38c4d8931321aa579760bd2846b90215238c2789d10628c5d8991b61aa2bca11821b63c8b110a37cb709d1ae36c32c1c95e2144d88f0ca13c5d829ccb1764486d92a196518528bb1ae36cad1b22c432cc12ac0a91c6658b11825b8af1b21ae558bb0b70f225c9514a5f86d8b716228c4288b0c118c3049b0a50fa3645a8632fc4c8518b11ae5486b93a37ccf0cf16211c488a109a1a4448550f224c35ca914e19e3f86d8ee20433c8f0c10fe22c538d72ac33c8714a38c5688309b13220c508a515a38c6790a27424c548b117a2844188b13a2b46796e37cdd))

set_option maxHeartbeats 8000000 in
private theorem closed_70_43 : ClosedState 70 238 (0x40000000000400000000000000000, 0x80000000000079015c000000000000000000000000) :=
(br 97
(k 7 24 0xa30be2441988b0d626c5a87514e37c16a304cb0be5985999e0a932c4d89119e4e86d8331be17c1e89b11633c8309116633cbf0830f22d45688b122304679021ae4283587d0fe0744d8d718211c598cf29432c498a317a29c6d8d92bc1e46c8db17e4a8658cf15a1944a88b14625c5787d060892438d72ac166658db1825b8bb)
closed_70_42)

set_option maxHeartbeats 8000000 in
private theorem closed_70_44 : ClosedState 70 238 (0x40000000000400000000000000000, 0x800000000000790154000000000000000000000000) :=
(br 99
(k 6 19 0x6a8731061bca11122cc3288116230438c7d0d71aa2ac5d8c117a2c4ad0a12dc6785b89b0d22044492a2646185f8d71322f4dd)
closed_70_43)

set_option maxHeartbeats 8000000 in
private theorem closed_70_45 : ClosedState 70 238 (0x40000000000400000000000000000, 0x800000000000790144000000000000000000000000) :=
(br 100
(k 6 18 0x6e8a91023547187189329c4b86e9762d46786795e31c1be6e89322c31c679320970e62bc9310622c718dd19e2647d0a31822fc4b8bb196598658718b3196548b518e2646a8bb2542cc30489146254578bb10231cc3)
closed_70_44)

set_option maxHeartbeats 8000000 in
private theorem closed_70_46 : ClosedState 70 238 (0x40000000000400000000000000000, 0x800000000000780144000000000000000000000000) :=
(br 112
(k 7 20 0x6d8c310e2cc5d8609560c32546d8fe2a42cc6095a1362b4518df1f41f46c88f1b6418182498db15a248750be20c8914a354186568c11aa3646f8570be2548106098636c528df1aa2fc910c31664e86d9320ee37c378873242fca1)
closed_70_45)

set_option maxHeartbeats 8000000 in
private theorem closed_70_47 : ClosedState 70 238 (0x40000000000400000000000000000, 0x800000000000780140000000000000000000000000) :=
(br 98
(k 7 22 0x2dc26cc11461ba38c608bf1161fc6c8e128426c6e92a1c25885b8c10f21245388b12e3645d8c71461f4ab0dd1c6448378ab32c32c6d96a05a996438dd1c2284588a717e6485e8d91923845f85b9621c218cc7116488708b718e38c508ab2b432c5b8691c22fc6c95e13a29c5d8490fe2fc5788116e36c4a8851162b432cab12226cc301c8590da2646e8c726c4e88b12e2245a8af19230ccf)
closed_70_46)

set_option maxHeartbeats 8000000 in
private theorem closed_70_48 : ClosedState 70 238 (0x40000000000400000000000000000, 0x800000000000780100000000000000000000000000) :=
(br 102
(k 7 21 0x2fca109918220c2c8872dc3e8488a11c2304ab14e1325783c8991c258832ca11b625c348af16e0dc4e87f0be498708c10cb182558c730c30c578a722436c508691123547094a1123547089914e294588c11ae5486a8cb0bf1c261831cc31265b92a37435c659661ba648e3)
closed_70_47)

set_option maxHeartbeats 8000000 in
private theorem closed_70_49 : ClosedState 70 238 (0x40000000000400000000000000000, 0x800000000000780000000000000000000000000000) :=
(br 104
(k 7 19 0x1ae3843846796a3641ae6796216e6e8608ad1462d4709021c235c8909b14632ca50b51962a4498a3176538538cb1764e81525b90a38439889146274608cb2cc1cc4086b10e35c4a82d17633c6c86b8f228c7082d86f14a33c9d30c28c708a516617c538c31162c430c8112a374c90a513a26c3987d10236437cc11ba33c910a315a2dc6088f16a364648a73142c46b8a114e1dc3e8891ba384cd)
closed_70_48)

set_option maxHeartbeats 8000000 in
private theorem closed_70_50 : ClosedState 70 238 (0x20000000000400000000000000000, 0x8000000000007c003c000000000000000000000000) :=
(br 96
(k 7 19 0x1062cc2dc5987f1b6498650fa16c6c86c8bf21c6888f05b9aa2fc6c8e12bc2fccf0579aa36c679521b62a42bc8f1362ec278b310e364588d12b42bc708ad17633cbd0cf1b62644a8a91b22e45f8d30da1c44e8bd176508df)
(k 8 27 0xd71ba5b8d50ea1ac4188f1c22c42e45f88f24c678a10d11aa1a43445b9721ba3447f0d11ae3545090e1662e4890b92b42e48317e6f812a22c6b972284308a7076274438ad3543c88914a3844787d1561be2c4b72bc6d82ac498971b629c6e89f0aa204bf1a6354d90dd13e3845887095e1a6508ad13236c6b8d92a437c708d515a2fc37c6a9721be34c419361c233c950cf2a44c8970d53646d96a1b2384698558d311e1e45a87b10e36cd506a97236c730db17e2d49106d9aa4b85f93e1aa2fcb30af1b22d4318bf1424a84389f1be4d8b71ba5d86b824c4487b1665f8cf37c7086f8d92bc5b84f8d116e264598cf2143642dcdf0e61b26b89f0d11563c88b1b4508344509be27c558af1fc5d8569ba1be2844589919e35ca90489be3644d8e11761be4a88b2d4bd))

set_option maxHeartbeats 8000000 in
private theorem closed_70_51 : ClosedState 70 238 (0x20000000000400000000000000000, 0x8000000000007c0038000000000000000000000000) :=
(br 98
(k 6 13 0x2ec6e8ab1ae6a86c95a33c5b8b10ad19e2c44385f94220c5b9821823544f8e11662dc6b94a16e27c6b8dd2e41f42b8851622ac698d119e2e4b5)
closed_70_50)

set_option maxHeartbeats 8000000 in
private theorem closed_70_52 : ClosedState 70 238 (0x20000000000400000000000000000, 0x8000000000007c0030000000000000000000000000) :=
(br 99
(k 7 21 0x608bf13a182578d312217e22c5386f97225c208af1a60ec4893e1d4678b508b1a63043a89110a2745a93217e1ac4991215a1f4578bf116244608cf0be2d44c97a17a1225c96e1a62d434cb90662646789d0ca29c408970ba3646b95216a2f44189716e5d8e1)
closed_70_51)

set_option maxHeartbeats 8000000 in
private theorem closed_70_53 : ClosedState 70 238 (0x20000000000400000000000000000, 0x8000000000007c0020000000000000000000000000) :=
(br 100
(k 7 20 0x5389315a36c628d910e16a478bf16e1b24b8378b717e5d86990a1824589f0a516a2243385914e1c4438b90a12b4458d90ae1b45f98e17e2dc6792209d26c628d917e1f45a8930a12443a8b919e344bd1ba0d52846c8dd16e18e2444597a36ca9)
closed_70_52)

set_option maxHeartbeats 8000000 in
private theorem closed_70_54 : ClosedState 70 238 (0x20000000000400000000000000000, 0x8000000000007c0000000000000000000000000000) :=
(br 101
(k 7 24 0x2b46a9b2304172284b137c688930df12a1e4688650ea3245e93e1be2fca50a11922fca70c91ba478528d51764b8ab0df1b2224588bb12a2b46d88f14e548528a9046164478db1563546c95e182628b709b18a1825687b0ea1a43989311e2242d8711761b4358d916e37c4b8568bf2945485b95e29cc7)
closed_70_53)

set_option maxHeartbeats 8000000 in
private theorem closed_70_55 : ClosedState 70 238 (0x10000000000400000000000000000, 0x8000000000007e4462002000000000000000000000) :=
(br 94
(k 6 14 0x973046f86088112e568550fa192428b5067096214439a236c37c4088f0be3446d92a0b337c6c9721be23c6d89112a508c5)
(k 8 23 0x608df33c36cd71521b633cbf0b119e3646f8db049294ad06092617c6d8ad0bb1ae4f84e95e20c2646b88312c17ca509933c35cb110e6286b85f0da25c4e8931b60791ae6098a18a2ec36caf0da5f90216235c5f8b514a314d10c50f61dc4c8870be0cc3a8a91a218a5f8db0df1a258820c438a5162248751b6569121b21262fc478d30ea0f42a88314625c2b8df3044085b0d21a236c6f96a0ae204c52540de5d86c9b6264364750d727436c631a224c2ec5f8d71b620c4c99e08b3046c8bf26c2fc4a8870de23c6b8d112636cb106b982629720df24c4a88b1b61ec548c115a15a4286f97e1822b4890490be478b93241b2568a91221a623caf13a15a6f8678d118a588b90d315e33c3d8d1294a10ad0df27c4185f0de2c44e8d101ecbf0821e4518b11066098a21c37ca50af1262042e86f1a22fc588c533c4a8c90df2e41be3b8a5284b3))

set_option maxHeartbeats 8000000 in
private theorem closed_70_56 : ClosedState 70 238 (0x10000000000400000000000000000, 0x8000000000007e4460002000000000000000000000) :=
(br 97
(k 5 19 0x608ea0cc2f88518a2642e8b91b62bc2e4629021b6204a30a316a4a8a11663245f8d1)
closed_70_55)

set_option maxHeartbeats 8000000 in
private theorem closed_70_57 : ClosedState 70 238 (0x10000000000400000000000000000, 0x8000000000007e4440002000000000000000000000) :=
(br 101
(k 7 24 0x18237c9f1b62e46c82f8db0f24b8288650be2a46496620c27c5d895152458770b312e3d86f8c521c5181824f98a1f43d81d14a488ad0529be5086c9860bd12e2ecdf23c3f86f8bb2fc17621cc526436c568791461fc4c8bf186364af05c9b236cd7)
closed_70_56)

set_option maxHeartbeats 8000000 in
private theorem closed_70_58 : ClosedState 70 238 (0x10000000000400000000000000000, 0x8000000000007e4440000000000000000000000000) :=
(br 85
(k 5 10 0xbf3042b44e9b22d42fc5d93e19e2ec5a8af17e6186c9962cc688d7)
closed_70_57)

set_option maxHeartbeats 8000000 in
private theorem closed_70_59 : ClosedState 70 238 (0x10000000000400000000000000000, 0x8000000000007e4400000000000000000000000000) :=
(br 102
(k 7 23 0x3042f4cb1222243d85d1323643e8871be1b236c6f94a18a518448df11e408d316a2a46885e8c31a25f86f8b511e3646d8c30fa2f4950df14632c618bf18a1b6578a928430c338d916a21c688bb17e5586d8a91461d46186716a364c9)
closed_70_58)

set_option maxHeartbeats 8000000 in
private theorem closed_70_60 : ClosedState 70 238 (0x10000000000400000000000000000, 0x8000000000007e4000000000000000000000000000) :=
(br 106
(k 6 19 0x19633c498c30a91be4f84f91635c32c618d728435c6f9361ae4e8508a515232c850599be30c8f0cf1be4886f8c32641966c95a18224cd30b915a35c688d32d4558cd)
closed_70_59)

set_option maxHeartbeats 8000000 in
private theorem closed_70_61 : ClosedState 70 238 (0x10000000000400000000000000000, 0x8000000000007e0000000000000000000000000000) :=
(br 110
(k 4 7 0x1a61ae6086995a0931b66997a2c4558b9)
closed_70_60)

set_option maxHeartbeats 8000000 in
private theorem closed_70_62 : ClosedState 70 238 (0x8000000000400000000000000000, 0x8000000000007f228020c000000000000000000000) :=
(br 91
(k 6 15 0x142688c313a2fc5986892e1662a44389d1222fc4b9621a25c85c8b32245286892a1925a8588450fa1ac3a89f12a2d45298e1722ccbd)
(k 8 22 0x3446a8d91ba28c364518991aa324c71122fc22c3588718e2fc6589911e254b90cb1021a43b87f13229c2fc668993446a8d712619a518658a31724a8668b918e224348d5284bd0bf0d92f43386313231c6e87f1061dc3649f1aa0d92f43485d0f231c3389f1aa3246e9721724084e89f1061d44a89319a3246a8d72a4c306c8c732c618511021ac3648f0528a722c638fa0649ba30c8b18e518990459963249b0c6172334518571b229cbd06c9721c43a8a51361f4648a72fc13a5f8cd1ba1fc3988110a364649a20c33744088f17a31c5f8a50d11865c92a12a1444c8530862e4268970ee2f4890c317e214528952a4b10639ba20c448991aa26c6b8508cb10220c4c98624c374588d7196548910b1132194518d519a1e42b97a2fcb30d50d52f42f8c714a29c598618618f214c5295221c4c83449327c31c9517217229c588cb214b5))

set_option maxHeartbeats 8000000 in
private theorem closed_70_63 : ClosedState 70 238 (0x8000000000400000000000000000, 0x8000000000007f228000c000000000000000000000) :=
(br 93
(k 5 15 0x284529922543189917e2c46188316e2f43245e89113627c288b314a354618b722c518dd)
closed_70_62)

set_option maxHeartbeats 8000000 in
private theorem closed_70_64 : ClosedState 70 238 (0x8000000000400000000000000000, 0x8000000000007f2280008000000000000000000000) :=
(br 86
(k 6 16 0x648c71721845a8bb1a226c3444d8631266e86e8792a4324688dd2046b85d9121a2508498dd1ae5286b8c71522d4b3)
closed_70_63)

set_option maxHeartbeats 8000000 in
private theorem closed_70_65 : ClosedState 70 238 (0x8000000000400000000000000000, 0x8000000000007f2280000000000000000000000000) :=
(br 87
(k 5 22 0x3246a89508e2643a88716a16c288c313e28c4e89b1421f45884f9962dc6b8d9)
closed_70_64)

set_option maxHeartbeats 8000000 in
private theorem closed_70_66 : ClosedState 70 238 (0x8000000000400000000000000000, 0x8000000000007f2200000000000000000000000000) :=
(br 103
(k 6 15 0x16a124408ad12a13e5c83d9862ec5786c8bd1a21dc408af1761fc3c89322c13e31c688dd32461936152374b30af13a31c458b9166254b70b315216ca5)
closed_70_65)

set_option maxHeartbeats 8000000 in
private theorem closed_70_67 : ClosedState 70 238 (0x8000000000400000000000000000, 0x8000000000007f2000000000000000000000000000) :=
(br 105
(k 6 16 0xd51ba35c6686491e1425c86e9661ae2241285111e254688a11463346a97a1ba4c8448510e22845d8d72bc1a25e8d7132294bf0bd1922bc1187519a1f4508990862ec448a5166204b1)
closed_70_66)

set_option maxHeartbeats 8000000 in
private theorem closed_70_68 : ClosedState 70 238 (0x8000000000400000000000000000, 0x8000000000007f0000000000000000000000000000) :=
(br 109
(k 6 23 0xb115e3243346892e06513664893132144588d10f628c488a11a64e8830a919a34c4c89f1464485089f0fa0b44b8d919a528648d12046a85088917e294bb16e1b2344cf01e4cf142224278a91021944c992344ad)
closed_70_67)

set_option maxHeartbeats 8000000 in
private theorem closed_70_69 : ClosedState 70 238 (0x400000000000000000, 0x8000000000007f0000000000000000000000000000) :=
(br 111
closed_70_68
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed_70 : ClosedState 70 238 (0x400000000000000000, 0x800000000000000000000000000000000000000000) :=
(br 118
closed_70_11
(br 117
(br 113
(k 7 26 0x18a35c6785091e1fc4084d9161bc688ab0cf18e4281bcbd1e4708d912e1762f49f14e13e2f45d8c52542c45386f11e2ec558e11b2578b30c51b2344a51a60c72e46296e0ea2b4c10d313e2f4608b11a2364c90670f222c588af0fa25c5388f182364cb)
(br 112
(k 7 22 0x6f8d319a3544d88f166364628598a31b21ec668df1962e4970608bd146628431a62cc4b8990ba1d44e8bb1963646f95e19222c6087f1221d45488113a374418d311e28c568af0bd2849f0c133c2b4678bb0ea25c4c8b9162334c30d919e274668a3176558628cd1be2c4b5)
(br 105
(k 7 27 0x1723744c8db182204298ab04b97a3f8e91422146889f0d51925184f8c91aa2dc910dd1b639c689061a2528354648fe5986d9361921726384910a25c5995e16627c4d8af1722b46d9120c925c5c8e918e26c2188914a2cc6e8830d6214488a1182344c50e71723a4cf0c50b620c678db1021aa5489f1a212a3a4a529c27c5b8c11666b85e85e8a52bc6d8228a525c3146d8bd2142f46d8f23242f4a91422ccb1)
(br 103
(k 8 29 0xd71b622c4d8538570de1dc408e708e25c3289d13e5e8428d714660826c3889d2f47b0fe17a35c4e86714611c4489f0df25c2e8810fe39c6c95e15e1744e8d720c1d228cbd1b20e717c711120ac3f8d71824a84d897146214738a72c417a5388b0f62745887392a25c6c8991b65a8738831be1c45a87f15e2244789729427c7498614a26c428d10d61b4618b511217422cc11ce628608db1b230c539561d230436c4194a2ac4e87d0c52f44f9421461e44d8d113a23cbb0e915626c528c531c2ec7488f0be2d4618691122546c8c7102284588d72a42944b88f0721c45089913a3a4328df0d72a46387b1762d4b7)
closed_70_21))))
(br 116
(br 109
(k 5 17 0x378d31c232c578cf17a3644f8508e119e5686c8d322433c6c94a1a66a85e9ba38c6b8c9)
(br 108
(k 8 25 0x374c313a32c588c10ee18632ca51a62ac17a6b8cb162394558c522c498b90d71ca2d46190e10a1bc4488713634c5a8bd1ae22c498a3172538618b51822243087117a2e45584e8a532c2e4658fa0d730ca327c18a29c8b0ea2042f8d11563942accb2441ba27c3f8a71726b8d32840a51e4c31262544e8a11726a835ccb08e2d4698890ea1f4508871a23946a9321ae5486a8e52b4374cd0a7042144278651121ac2f86912221c518c117227c658c5156334334991aa0a734c5c95a638e7)
closed_70_32))
(br 115
closed_70_41
(br 114
closed_70_49
(br 113
closed_70_54
(br 112
closed_70_61
closed_70_69)))))))
end Case70
namespace Case71
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 71 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 71 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 71 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 71 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 71 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_71_0 : ClosedState 71 238 (0x400000000000800000000000000000, 0x400000000000071129294000000000000000000000) :=
(br 98
(k 5 16 0x1ae28c308831ce3546487114229c334850b91924b87496a2ac678dd)
(k 8 31 0x5a8bd08e2740e8690ee25c2b8870648b512621ccd3a46d86d91639c5295e1d26b8991ba33c1d236c8910e324678610aa1c45488b0bd25c3a4a51ce374d305c9be1d234ccd0ca1d25e8e71aa3e8508711ae14c4c8df19e2d46d9061ba3544188b1724a824cb509636c1be50916324284830fa16a33c5292a0b937c6993a142224648931b6578748df1fc37ccd1ce6182043887f0ee114258550d21f42e986374698971ce16c34ca919e36c5e90a0cf1ae648db0d51be36c459863a45e93e19a18c3788717a27c738d31ba33c2e46f8951ae548830b925c6a9460db2e46488519e354398511d219a698668d319e618dd29c1726f8d317a3246e8e90d70e21846a8cf1b62d4970b91ba3a4458750bd1fc308410e930c738cf1aa519560e9106668c9156374738d30cd17a34c6d92e0cd2e44489f1ba3a46a94633c10625ccd1a6374678c92a4b3))

set_option maxHeartbeats 8000000 in
private theorem closed_71_1 : ClosedState 71 238 (0x400000000000800000000000000000, 0x400000000000051129294000000000000000000000) :=
(br 113
(k 5 16 0xc90fa224518b31161461ec458b32047387113217a5486f9061be4f8698dd21c628db)
closed_71_0)

set_option maxHeartbeats 8000000 in
private theorem closed_71_2 : ClosedState 71 238 (0x400000000000800000000000000000, 0x400000000000051129290000000000000000000000) :=
(br 86
(k 5 16 0x324738c3116294748b51ba35c448649421525e89714e1ecd3)
closed_71_1)

set_option maxHeartbeats 8000000 in
private theorem closed_71_3 : ClosedState 71 238 (0x400000000000800000000000000000, 0x400000000000051129280000000000000000000000) :=
(br 88
(k 6 15 0xcd10e24c1566f8d52d44187f1520d51e43388b1724d8738b51c64b837cdb13e20c248a91aa38ca306f98636c9d1ae294568e9)
closed_71_2)

set_option maxHeartbeats 8000000 in
private theorem closed_71_4 : ClosedState 71 238 (0x400000000000800000000000000000, 0x400000000000051129200000000000000000000000) :=
(br 91
(k 5 16 0x4d8711aa2543d86d14a20c738d716229c2c497132314cd)
closed_71_3)

set_option maxHeartbeats 8000000 in
private theorem closed_71_5 : ClosedState 71 238 (0x400000000000800000000000000000, 0x400000000000051129000000000000000000000000) :=
(br 93
(k 7 23 0x748618cf2d43886795216a33c931ae2dc6d8748850e617c418990a629c6186116a1b47199a19a25c6f8d71b62a47d09527c38c6f8d726c2dc4b8831b638c4f89b2c42743c94609734cad08115638cc50d30ce25c7189b15a598dd)
closed_71_4)

set_option maxHeartbeats 8000000 in
private theorem closed_71_6 : ClosedState 71 238 (0x400000000000800000000000000000, 0x400000000000051128000000000000000000000000) :=
(br 96
(k 8 29 0xcd0ea1c4448790fa19a4c84494e1123185d8de14c738428e714e698dd0d3166438648dd2ac184718db1126287185597639c6e8ee1b66786d8ab11233ca30cf1c6314518af19a408214c90de16e6686310219e438a31ba2ac9b0d31ce33c4d94a0e620c3088908212c3787718a22c738a70f22ec518db2b426c5586114a20c5b8c517618a598a31b60bd324ad27c38c558db0d228c5289b2c421c2b8a11061dc28cad0e727c588a50d326cb50db1561e43489b14a33c4f8ad1ce5c8df)
closed_71_5)

set_option maxHeartbeats 8000000 in
private theorem closed_71_7 : ClosedState 71 238 (0x400000000000800000000000000000, 0x400000000000051120000000000000000000000000) :=
(br 99
(k 7 21 0x28ca91a63a43e8ad12a2bc4582f4528b534c6686f10a22c4a8972042cc990b51865c85189b16a1fc4588513a2944089915e224598b717237cc107392a2e4668931823a4b10b919e30c388cd1625383a4b11722d44b8950e622c4d8cd14a6b8718a91ae264bb)
closed_71_6)

set_option maxHeartbeats 8000000 in
private theorem closed_71_8 : ClosedState 71 238 (0x400000000000800000000000000000, 0x400000000000051100000000000000000000000000) :=
(br 101
(k 7 24 0x408df1d234c24c558d71723a4b509b1a65e8738d31423a4348af0ee35c7f0c117a2d48306b9a61a4629320b937c7b0b517228c748e722c1d2698df1ae5282d45087f37c718d71d224cb10891d217239cb131c16238cdf0e91ce6392a12636c578a513234c9d0328d716a6f9861be39c698bd1d24f86989f1862944a8e91ce5986d99e2dc2bc5b8c70e2274598d313e3a4bb)
closed_71_7)

set_option maxHeartbeats 8000000 in
private theorem closed_71_9 : ClosedState 71 238 (0x400000000000800000000000000000, 0x400000000000051000000000000000000000000000) :=
(br 104
(k 5 15 0xc70e73044f86394e0bb304ab17218e568c506298231ca307398231ca90659ce4385097a3a46a8dd)
closed_71_8)

set_option maxHeartbeats 8000000 in
private theorem closed_71_10 : ClosedState 71 238 (0x400000000000800000000000000000, 0x400000000000050000000000000000000000000000) :=
(br 108
(k 7 25 0x5a89b14a1cc638b31aa0d33a4518bb25c26c6e8f614a3748b13a13e658b10cf1ba60833cd31ba2f4608571aa2c4638f20a527c5d8cb0f631c4b87d162354830e91262f44a8ad18e2cc2c8731523548716e3446f84389b1123441a87312e2146a8b714a2c44a8df2842844489f16a1c42e8b310a2544b8b111628c4c8bb1ba33cab0a117a2ac598bb0d23743d8b116e31c6f94e0ce2743c8bd16229c508b5176668e7)
closed_71_9)

set_option maxHeartbeats 8000000 in
private theorem closed_71_11 : ClosedState 71 238 (0x400000000000800000000000000000, 0x400000000000040000000000000000000000000000) :=
(br 112
(k 6 24 0x2dccd1b220c558b10d91e43649b11633c4f8c90b12ec3a4658fe1964282f4d92b4196428a51061ec578b7132334599820b73345d8e917a2946c8830d92b4970c32d433460897136518649ba2e4688d7)
closed_71_10)

set_option maxHeartbeats 8000000 in
private theorem closed_71_12 : ClosedState 71 238 (0x200000000000800000000000000000, 0x4000000000004302b9880000000000000000000000) :=
(br 89
(k 6 17 0x11a274364cd1a228c6f87492212e13c518f22a4334db1321aa3a4b10db1ba314bb06e8991763c8671a2438334d51023446e8a30da2343b85d1b62c46f93e1a2354459ce1ba354458a510e364af)
(k 8 24 0x6a8d72ec6e8df0518d535c6f8dd1d2628234bb15a3d85d8ad1fc1aa3c86d0e6154748691061fc508df1a24b8628df1ba344b90b91ba13c488cd146314438e91065a8628ad10e344318690de2ac669861723146189110e1b6518b51a2354a505687b0e21a44e8b51363a4c51b62e4669160df19a5d8b913a0d1284c316a4c8558df1723346b8db0e91322d4669b216a37c6d8cd24ca701e4bb17c508b51162b46d8911722946b95218a30c2f8d514e2e4418db0db26436cbb0b51be284568831164f8870bb2a4b10d118a2ac61837c7929c15230cc516a3448b19a1723449f39c0df314811b62b4298930b23744c85d17228c738830db1724586d8932943146a89907a3744e8e929c1b629cc31762ac4d8991ce2e4d10d51322945890e364af))

set_option maxHeartbeats 8000000 in
private theorem closed_71_13 : ClosedState 71 238 (0x200000000000800000000000000000, 0x4000000000004302b9800000000000000000000000) :=
(br 91
(k 7 22 0x6c8db2745786a8f230c3342b8a508a30c8115a18a4286d92e0d714a6d972102244508ad0c61fc6a8bb1b25588b08137435ca90e91ba314668b90c230c9309d1165a82e4499ae3744d8bb1b630c9f1ce1d21aa6287f0ea374618b914a2347386c9b65384e8a50961b25384d0c21fc498571aa0c302e4e89127c738db15259899)
closed_71_12)

set_option maxHeartbeats 8000000 in
private theorem closed_71_14 : ClosedState 71 238 (0x200000000000800000000000000000, 0x4000000000004302b9000000000000000000000000) :=
(br 95
(k 6 17 0x851ce2d44b8b30f635c6c839cd91d2374b70d114a19c578d70f622ca10d91ce558748c30b2204528e71ae5686d8d71be39c568fe15a2cc529460b330c6e89b13235c5a99a1b635c668dd2ec3a46c8d710a2d4b1)
closed_71_13)

set_option maxHeartbeats 8000000 in
private theorem closed_71_15 : ClosedState 71 238 (0x200000000000800000000000000000, 0x4000000000004302b8000000000000000000000000) :=
(br 96
(k 7 26 0x6b85f0a61bc5a8ad10624c738c31a229c3447f0d114e578ab1323743e86b9361b635ca90dd19a35c810d116a28c668d72fc17e688b916a2b46689311a18c4d8810db2ac518c327c35c618db2c4186668d11462c46d89915e598df)
closed_71_14)

set_option maxHeartbeats 8000000 in
private theorem closed_71_16 : ClosedState 71 238 (0x200000000000800000000000000000, 0x4000000000004302a8000000000000000000000000) :=
(br 100
(k 7 20 0xdb1be3a4408830de35c26c5d9321365287116a1ae628578e70ee1944f8d714a1b43889916a3344e9161165482ec6292e27c6a9660a92745d85798a22c4b8b313239cb70af10a3545a8b31522444f95610a2c4578e71661b4408bb2fc2b4548b71ce24c598ab13637cc1)
closed_71_15)

set_option maxHeartbeats 8000000 in
private theorem closed_71_17 : ClosedState 71 238 (0x200000000000800000000000000000, 0x4000000000004302a0000000000000000000000000) :=
(br 99
(k 7 20 0x588ce1ce2d43a46a8812c43e9161ce3d8b710e0db2b45c8d711639caf0409922d46a8d726c20c7398a0ea2e4588a11be2d45b86d24c2d45c8ad16e2346193e136688618c510e3a46488d0c52bc4c8d12cc264748c92fc18a1f43286f0fe12467116172578991a225ca70bf0fa5d8a9)
closed_71_16)

set_option maxHeartbeats 8000000 in
private theorem closed_71_18 : ClosedState 71 238 (0x200000000000800000000000000000, 0x400000000000430280000000000000000000000000) :=
(br 101
(k 7 22 0xd90acb71d219c6f89918619458837cb113a2ec6e8fa142438b512e0d727cc91820fe3645a89715e37c588bb2cc37c5a8b11ae5485489f39c2c4738a916a1ce2d46f96621c3a9260cd2cc548d90e23a45a89714626412c2c87b2c439cc30a924c30caf29c2c45a82f15e1ac5d8a71322a4c7)
closed_71_17)

set_option maxHeartbeats 8000000 in
private theorem closed_71_19 : ClosedState 71 238 (0x200000000000800000000000000000, 0x400000000000430200000000000000000000000000) :=
(br 103
(k 8 24 0x284d1073996214528d70fe36cb90b930c4083a4a11b232c428e713e5885c8b10e62049907d0be39c4688b17235c4296a1322e46d89f08b18c588c30a528c3c8df3043445f8e719636c6f8f618618c3b86f1b626c518a50ba3a46b8b121c37c518811ae32c2e4c10e730c114a51d25383045a9962943b87f0ba2046f8db1ae3a46c92614a32c6f8b511a29c4c8658a72c44b8d72a435c6f9761be2d4738d110e26c5d85515263829c8d10a2fc738b51ae5584c8690da204508528d63a417ca918e2ec4b88b0f632c5a85a95610a2d49308d29cb70d714e304738df0a326c3b8a916e31cc5)
closed_71_18)

set_option maxHeartbeats 8000000 in
private theorem closed_71_20 : ClosedState 71 238 (0x200000000000800000000000000000, 0x400000000000430000000000000000000000000000) :=
(br 105
(k 6 21 0x14239c5c88d10a2dc4f8cf1521ce2b46d9822641a25289921c558c90b91b63246e95e32c2046d8ad1a2498d70d10ce2ac7486910235c6386b952264578cb29c324d50c11aa324b3)
closed_71_19)

set_option maxHeartbeats 8000000 in
private theorem closed_71_21 : ClosedState 71 238 (0x200000000000800000000000000000, 0x400000000000420000000000000000000000000000) :=
(br 112
(k 6 15 0x29c598df14a19a5b8b514237417c608df1422dc4d8bb27c33c4e8cd22c364ad0d519a33c608a12c45c86797e1662fcc9)
closed_71_20)

set_option maxHeartbeats 8000000 in
private theorem closed_71_22 : ClosedState 71 238 (0x100000000000800000000000000000, 0x400000000000680b8a800000000000000000000000) :=
(br 83
(k 6 22 0x5a8710c222c518a91122446a87315a1ba5d8354469ca6482d4e538c4f87d06c8c9034b71421023743e86915a3146a8971b6528658410e227c5988718a1e4648d511a24c7187d2ac5c8e1)
(k 8 22 0x17a0a51c2234628b919ccb0e520432c6d8530f62b46a9061b22d4518db24c5884d8791121f4518d90e62c4728b517a3849f0d918a37418a339962f46a8911b628c3e8e12ac364418364b312627cb51622b47084d8e511a6690e0c50d60dd2f4498831667286d1c209b2f4b50e516a274598e127c26c7712212e17c4388316a6c86c96236c0d2dc192068339961ec598314b324c314648911262c4ab1c222c1922495a28c18a0697a3546d8d92bc19619c6a8ad2f419a4d8e124c558669b21ec3946a88b2bc4a8db0384558b52244a86d034b704a95e2dc558fe374bb0658ab16e3144d89309b28c314830fe1924089f166729c61b219a374bb1161fc5186c95e3547194200d2dc5c8530f636c6c8529260ee224628db1b23743d9561964d85b8b91ca4086d8d91ba468870cd284568a31c61962dcb11aa2eca9))

set_option maxHeartbeats 8000000 in
private theorem closed_71_23 : ClosedState 71 238 (0x100000000000800000000000000000, 0x400000000000680b82800000000000000000000000) :=
(br 99
(k 7 17 0xaf15a1965a87d0c91fc0f6578cb1621f45c91a08d2cc5887f15e36c718b50fa354930b71b62c4718b916a548718b50661a4568451162c422cd528411a578cb1261ec5c84a942538334b91aa2445a8669422246d8e327c6c8e1)
closed_71_22)

set_option maxHeartbeats 8000000 in
private theorem closed_71_24 : ClosedState 71 238 (0x100000000000800000000000000000, 0x400000000000600b82800000000000000000000000) :=
(br 115
(k 7 21 0xad18a15a498b10cd2346a82c4c719a578324491ec2c44d8c50da15c498d51f4196588e31923547f17a0c5334ab0af1aa2ac5c8bd2a42dc6488b19a2f45c9061c624c468bd156354a30568a931c6689b1c61d45c87721c2e43c8bd1462cc718d51564f82dc5a8a931c66942294538e1)
closed_71_23)

set_option maxHeartbeats 8000000 in
private theorem closed_71_25 : ClosedState 71 238 (0x100000000000800000000000000000, 0x400000000000600b82000000000000000000000000) :=
(br 95
(k 7 23 0x15e0ab3345198a38c658a50da1bc48826cc52741e813a1cccd1220696e1662b45289b13a38c9705b9ca5c8b10fa09d3942d88914626c578ab0bd3144389715a2c43e9520fa2a4bb1b61262344f8cb162384c70af1762a46d8b7284284e7)
closed_71_24)

set_option maxHeartbeats 8000000 in
private theorem closed_71_26 : ClosedState 71 238 (0x100000000000800000000000000000, 0x400000000000600b80000000000000000000000000) :=
(br 97
(k 6 19 0x3c82f0e22ec5a85506e8d51e4951221d4438b70d511a508b11666c84887d12a364338579c6638648e339c5f8e1)
closed_71_25)

set_option maxHeartbeats 8000000 in
private theorem closed_71_27 : ClosedState 71 238 (0x100000000000800000000000000000, 0x400000000000600b00000000000000000000000000) :=
(br 103
(k 6 23 0x468b11aa638e517e20c528dd06f28c4b8ad0bb30c4487913e1f4394528b316e28c3e91618e548e30ad39c538bd)
closed_71_26)

set_option maxHeartbeats 8000000 in
private theorem closed_71_28 : ClosedState 71 238 (0x100000000000800000000000000000, 0x400000000000600a00000000000000000000000000) :=
(br 104
(k 4 10 0x3641b4448d516e244e517e384718e7)
closed_71_27)

set_option maxHeartbeats 8000000 in
private theorem closed_71_29 : ClosedState 71 238 (0x100000000000800000000000000000, 0x400000000000600800000000000000000000000000) :=
(br 105
(k 7 21 0x2b4708d50c71422dc950ad24c658658e12d43543e86510233c568930f632ca507393e2546790e16e1dc7091a186518678a10ee2b4659521c236c6c8b71965786787717636c638e11aa5f85a85a952364658e726c1ce4d8bf16e32c488bb16a31c31c5d8db29c3e8ad0d522c39c9712a2945197209f112384bb0da294cd0a51aa2ec2ec5c8cb1025389f1b6558e5)
closed_71_28)

set_option maxHeartbeats 8000000 in
private theorem closed_71_30 : ClosedState 71 238 (0x100000000000800000000000000000, 0x400000000000600000000000000000000000000000) :=
(br 107
(k 7 26 0xb536430c3d94212c3b8cb0ce1b22dc930931a62dc4e8fe37431c6487717227c328d528c738208c31221ac3b85109e15c3d88713e2b45c8d52c42b4588d51ce34c970d32fc34cd10d117e2c48905b89d1966c8d30ca1a46a86198e3248b05b8b5364699362ac24c6a88b0f226c5b889156364af1c61726d8cf)
closed_71_29)

set_option maxHeartbeats 8000000 in
private theorem closed_71_31 : ClosedState 71 238 (0x80000000000800000000000000000, 0x400000000000700d8e820000000000000000000000) :=
(br 87
(k 5 12 0xdb324698a90db29c2acc111638c38c698db1924d86d946162708df)
(k 8 29 0x7284f9961962c4248c91fc2c4a907f1923844f8f614637c7d09f1621c43d8a11924181d4518e132c698a51422242f49b06593e254992ac1ca34ca30a30c2214648fe1ca4186591625c3d8951be6d837c328e114a3744f9960e116a374cb1be608b90b91ca6987b0fa3243a8db24c1626086585709a194388691be2442887d12a558830df1ca528dd0cd1fc3d8a115236c3046d97a09f3046687b152124468db12e2845e9921822f42e86110a2446f8db28c37c4887b14a2c4498c113e324b90cb384a70c10c22646482844497a324729a61a63e8870d31ca1fc4388b132548649261ca668b50db26cad0e51c2264448b10ba3346487717a1f4468728f61c212c6e83d192418699422b4394708dd26c3344a8e52ac3944589736c156324c111a2d4698890ee2b4932dc2c45e8ad14621c4989912e284324358a312a2d4268770de1d44f88b156224d31b6374e3))

set_option maxHeartbeats 8000000 in
private theorem closed_71_32 : ClosedState 71 238 (0x80000000000800000000000000000, 0x400000000000700d8e800000000000000000000000) :=
(br 89
(k 6 22 0x394ad0e52dc3487292a23436c7b1561925389f0fa3846e87290a38c3245c9521ca37c558e11ba658930dd1965a8728410aa2d42f8791be1bc348a916232c7191617a3241ca3a97227c5a8e328c37caf)
closed_71_31)

set_option maxHeartbeats 8000000 in
private theorem closed_71_33 : ClosedState 71 238 (0x80000000000800000000000000000, 0x400000000000700d8c800000000000000000000000) :=
(br 97
(k 6 21 0xdf2f45c87d19226c328dd16e294608ad1462143346e8b91623246588514636ca710e19a2841a88d0ee28c698891963744c9561a637c6695e0db37cb31c215e1fce3)
closed_71_32)

set_option maxHeartbeats 8000000 in
private theorem closed_71_34 : ClosedState 71 238 (0x80000000000800000000000000000, 0x400000000000700d84800000000000000000000000) :=
(br 99
(k 8 27 0xc92dc284bd08b28c34c6d8911c61bc668b710a21c728b12b438c698892d4324718a3196244588db25c34c6592a30417c3887f12a36c4f8cd1623e8284e31b62c4658e510e334830b71462242885b1ca2d4658b10fa468718911ec1ec4689f16a1fc6d8890de3345289516232ca905899638c648a3182498648650f636c7289511a2945895e1b6324378cd11a28c5786488d15e334951261ecc30cb1b6284df0b519222c368911362bc7187d1be598e1)
closed_71_33)

set_option maxHeartbeats 8000000 in
private theorem closed_71_35 : ClosedState 71 238 (0x80000000000800000000000000000, 0x400000000000700d84000000000000000000000000) :=
(br 95
(k 6 17 0x8b0ea38c5a8708c91fc4c86d8572a4384658931b65c85287119222c4f8b91ba2a44389915637cc10548c931c708931b6568384e519236cb71860e331ca1)
closed_71_34)

set_option maxHeartbeats 8000000 in
private theorem closed_71_36 : ClosedState 71 238 (0x80000000000800000000000000000, 0x400000000000700d80000000000000000000000000) :=
(br 98
(k 7 27 0xb318e1ac428598d21b41c63390e1d4728891560df36c7d19a1c42cc144a91c6658c90e51be31c588711c621c648a120c1b6558b318e38c5091a0b132c598e317a3247293e1965c8658df1b615a37ca90e31fc648b924c2e45994e1c6264448b10f22d432c6687924c488b91be6086f94a1ca3246f872952166488b52fc2cc2289b126334c30df182324af)
closed_71_35)

set_option maxHeartbeats 8000000 in
private theorem closed_71_37 : ClosedState 71 238 (0x80000000000800000000000000000, 0x400000000000700c80000000000000000000000000) :=
(br 104
(k 7 22 0xe52dc698b30f2294558394b71362ac3c8fe1963d8911b62f44c817ccb2a40b50acb722c14a698e51965181fc4f99622c518dd17a244c108b15228cbf06d13e1ec458671462a43e8c10a92fc598e131c2dc608729322ac438b31b634caf09f11a2c4548871722bc598ab17a53824c528a7304c5)
closed_71_36)

set_option maxHeartbeats 8000000 in
private theorem closed_71_38 : ClosedState 71 238 (0x80000000000800000000000000000, 0x400000000000700c00000000000000000000000000) :=
(br 103
(k 6 19 0xb11ca2d426ca313e2646f8bf0b51322c4cb0c71be4a8588e51961965a92e1be2b47b0c316a16a5185f0b22544f8bf0f21ec588b91325082c45f1c6314729560a3394639a214a2d4598c31c632c6f9161be538e1)
closed_71_37)

set_option maxHeartbeats 8000000 in
private theorem closed_71_39 : ClosedState 71 238 (0x80000000000800000000000000000, 0x400000000000700800000000000000000000000000) :=
(br 106
(k 7 29 0xea17c158c90d61c45684f0c2074678a510629c4389334c6e86f8b32a44f8698c91661e41b669936374850db16620c428a1096374970a91ba27c358a11b6458468c92dc5f85989b1162dc6e95e33433c5988b10e2fc4989f14a708d1)
closed_71_38)

set_option maxHeartbeats 8000000 in
private theorem closed_71_40 : ClosedState 71 238 (0x80000000000800000000000000000, 0x400000000000700000000000000000000000000000) :=
(br 107
(k 6 29 0x14a1645b8791322c46182acd11361ec3b8711061a43c87d0ca21c4b87f19630c4c89315a698d51ba3345f8a319e36c718e1)
closed_71_39)

set_option maxHeartbeats 8000000 in
private theorem closed_71_41 : ClosedState 71 238 (0x40000000000800000000000000000, 0x4000000000007801b8000000000000000000000000) :=
(br 98
(k 6 20 0x2dcdd1b626c1b25b93a1945d8df17222438c6d9520e3214cd06e8e3214870852c4374bd0bd0e32fc4a8b51063648d0bf28c334ad0bb1b2578558cd1762bca7)
(k 8 26 0x1226e8d508912618c588450f62743f8871aa2444d8b336c3c8971be5e8951ae02f8af384d717a37c3a8dd0e22d435ca913e1324989b1665c86e8bd12621c2f89112e10636c468dd12e6b89b1c637cc10538711be27ce116a3546d86b8d513e36c6f9721c24586b92a1ae15a708c114e558568a71ae384448b32bc4d8dd2ec2b44288d0e321c2d49b0e60e1354931b21aa2444a8d92ac1566a8db2a4598166254c13846c8db27c4e836cd518227c589720499361945e8a7304719ba5b83543a9262044f8531462f43c8b31b226c6e82489b1ae374c112e07e2046e8c112627c4a86f96235c384b512e5c86e90618238c6f8e12443546c93a182528608df1ae5485e8831261fc4a83d0ca2c45a8a911a274718d92dcbf0e11122fc5486d8f61a45787714a254568dd0bf17a5983c88315224c4687517e2cc488b11ae5586d8ab1021d44389927c3746b94e38ccd))

set_option maxHeartbeats 8000000 in
private theorem closed_71_42 : ClosedState 71 238 (0x40000000000800000000000000000, 0x4000000000007801a8000000000000000000000000) :=
(br 100
(k 6 18 0xdf2e44a88d1ba244718b512e264668708bf2cc2e46e8b316a1c471916166548a70e31ba2cc458970b629cab0bf11a2a4388a71665785f8df11a2744a8a7122264c5)
closed_71_41)

set_option maxHeartbeats 8000000 in
private theorem closed_71_43 : ClosedState 71 238 (0x40000000000800000000000000000, 0x4000000000007801a0000000000000000000000000) :=
(br 99
(k 6 23 0x1721ac4f86107e388550f638c5e8bb1362fc4682e4a3314314870fe11a35cad0db25438c6d8c517a608b30b31c65b8e1)
closed_71_42)

set_option maxHeartbeats 8000000 in
private theorem closed_71_44 : ClosedState 71 238 (0x40000000000800000000000000000, 0x400000000000780180000000000000000000000000) :=
(br 101
(k 6 20 0x1662a4538770f62bc288891c615e6486490e17a5a8719063645f8a50a918a2246f8bf16a254648af14a28cab0e317a2d45b8a711228c6386497e498578b510e20c348bf2ec2acd7)
closed_71_43)

set_option maxHeartbeats 8000000 in
private theorem closed_71_45 : ClosedState 71 238 (0x40000000000800000000000000000, 0x400000000000780100000000000000000000000000) :=
(br 103
(k 6 20 0x1cc6e8df08a36c4c86118a2c4156608991624d86c8b122c3746b9521522745f8d91622d4b304d99621422c451ae17c17ca91122c4a50d716a3149f06e89b1ae2f90e1ba5b86c9aa1ae568c7)
closed_71_44)

set_option maxHeartbeats 8000000 in
private theorem closed_71_46 : ClosedState 71 238 (0x40000000000800000000000000000, 0x400000000000780000000000000000000000000000) :=
(br 104
(k 7 25 0x3b97626c3d87f15222c6c8ad1822944888112a374214568b91ba4f8678dd2cc2cc3588b19e1d4308b11aa104378250da2ec488b51b21ec3f96e15a1947098e28c538708831521fc258a515a15c2b4bb0ee184538b712a16e5a8a31362cc6c95e15e628cb)
closed_71_45)

set_option maxHeartbeats 8000000 in
private theorem closed_71_47 : ClosedState 71 238 (0x20000000000800000000000000000, 0x4000000000007c0036000000000000000000000000) :=
(br 96
(k 6 20 0x4896e33c3644188b0ea25c3d8b318e1c4bf17609333c5e95a1362fc6984117613c318d91061cca11b61b625468897142364af09515a2f45790e16a2f46d8cf10222c3a8a31662b44396215e538678b117a548df)
(k 8 22 0x34c4a8730ca1dc3889b0de27c2bcdf1421ae24c4b8d315e36c7098e33c6e8488bb0dd2b4498568d127c3746792a36cb30d50d92b43546e9761a234c830d52442e8c70ad1ba4c86e99e1c2344950ad18e1dc468991b25496a0d7364328c71c21b234c3e8c719e5a85d8e125c468dd0d30ca1a43886119e3546e88d11220c6d9a20d734c9506b9a62743287d102374a71661ba2b44086b1b626c638e11764f8992dc16a374d90951766f82dcd91be24c4e8ad20c16a6c8df28c384c719e0de1c44a89f1763846e94218e2d4508df1361ba2e89913a33ca92f437c5a86c8d72bc548971062b4538b71b633cb103644d2b46f8ab0fa1c45188312a27435c7096212a598418951be5a8cf12e14616c1584f0e61ec498890ee2344b8b319e6e8db05a93a34c4c8ad1ba204558db2dcbf))

set_option maxHeartbeats 8000000 in
private theorem closed_71_48 : ClosedState 71 238 (0x20000000000800000000000000000, 0x4000000000007c0034000000000000000000000000) :=
(br 97
(k 5 20 0xbd1021dc4d8930e61ec508af12e35c588b337c638d11c216a31c6d8cf1be608708d51ba538bf)
closed_71_47)

set_option maxHeartbeats 8000000 in
private theorem closed_71_49 : ClosedState 71 238 (0x20000000000800000000000000000, 0x4000000000007c0030000000000000000000000000) :=
(br 98
(k 5 17 0x18e6b8851ba25435c6c86b09e25c5d8ab19e2545b8b51ba5f86390e10e26c568cf304588c3)
closed_71_48)

set_option maxHeartbeats 8000000 in
private theorem closed_71_50 : ClosedState 71 238 (0x20000000000800000000000000000, 0x4000000000007c0020000000000000000000000000) :=
(br 100
(k 6 20 0xd327431c7312e1f434c9511a17c6784e8bb1aa518931620950fa6787510a608498751aa2ac3689514e33cb505098e3546b8ab0fa56830cc70ee458508bb18e5f8488691562fc3787d2f4628dd)
closed_71_49)

set_option maxHeartbeats 8000000 in
private theorem closed_71_51 : ClosedState 71 238 (0x20000000000800000000000000000, 0x4000000000007c0000000000000000000000000000) :=
(br 101
(k 6 22 0xbd37c638d91a23385b9a61dc3e8971b633c2f4c10d332431c6c855182628648dd1221b4388d11b22dc950c719e37c468951a6548244bf1925886e89f18e3148b0dd29c37c3f8971923446e8c530c31caf)
closed_71_50)

set_option maxHeartbeats 8000000 in
private theorem closed_71_52 : ClosedState 71 238 (0x10000000000800000000000000000, 0x4000000000007e1400000000000000000000000000) :=
(br 102
(k 6 20 0x37cdb04a10c698b51822fc184bb10e10228c69859106578ad0ad1ec12e204398670ee21cbd1b62846f8a50f61f45691217a2b43d8a51461dc5d8931a61fc4393a3744c8224c30f62b4a70df1321ec608ad16e2ecb1)
(k 8 24 0xa117a344658c91b6264518d70cb1423445f89919217e324b90cb16625c3d89113234c6b8c920c156688cf13a438558bf1022cc344911065e9be0b937c698ad1662f44f97616636c5189319e6e8274cb10a18c5687b08b0925c86795624c418b31ba13e5e827c568851ae25ccf17a528df3042cc688851462ec2e49315603c1f86f90e2045286995a1666e88b0df14a274488dd1b65e86f84d0c24185c8ad1ae374c10b317e154c32bc1a26f8d310a26417cbb15a22c1ec6097e18217c6497a25c34c5f897172508dd2d419e2f46085f12627c3084f12a324d310e2646b8b50ad10a20c2786113e324658dd2ec618db0d31ba2d4af1725b832c508c937c5b86496a1be5e8b915a1662b4890ad30c37c5c8712ec2ec5e8c30b21c43f8cb142578a31ba53817e4289315e2f4558833042544888d13a27c5089b0ee1ec598a737c37ca50d728c37c5f8a72d4b1))

set_option maxHeartbeats 8000000 in
private theorem closed_71_53 : ClosedState 71 238 (0x10000000000800000000000000000, 0x4000000000007e1000000000000000000000000000) :=
(br 106
(k 6 16 0x24c1666f8d31fc6b8cf0b31cc4f84f94e2c42848b0c20cf37c698a714a2c4850a710a3743086d1021fc6b8d113233c9105e8b337c6993a15a2fc368771022c4cd)
closed_71_52)

set_option maxHeartbeats 8000000 in
private theorem closed_71_54 : ClosedState 71 238 (0x10000000000800000000000000000, 0x4000000000007e0000000000000000000000000000) :=
(br 108
(k 6 19 0x1862945988b19e1ec448a71be36c4c8679561aa5086a8df2c427c4b8df14e2c43888d1b65e837c6589529c3b8811aa26c6d99a14a36c6695a07d1426b8b317a2144988714e2b4558cd2d42f42f4a7196334bb)
closed_71_53)

set_option maxHeartbeats 8000000 in
private theorem closed_71_55 : ClosedState 71 238 (0x8000000000800000000000000000, 0x4000000000007f0b0080a000000000000000000000) :=
(br 93
(k 5 13 0x751421726186a98e2c45e81ec6399220c288db0ca33c598d522c518dd)
(k 8 23 0x1b22245084319a1ec4984f09228c3f8c910612e31c678cd1aa618850658b21f432c8108a18a6186d92e23432c7f0c325436c991b2588324448b1314638590589864a8cf0cb214468d52d40db26c5287d0921dcc50ae2244a8831ba3546c86596219636c910cb334a90a51aa196354c318e28c328cf16a07730c9906599a2646c92e23436c6589f0de2346a8a52c43345a8cf2a46e9660a53142c86711231c4e88d0c33245a8628d627c6e89909513e32c258590de1fc6e9420cb2cccd09112e254598dd16a3346a9460952842485f19a33c6e90e196549720832e43a8c902b9420c43284121c30c3b8750fe25c678c9244338cd10a0ee5286585718a19c2986b2c4548438a119a1944a8c719e4c8439120c932c618990ee2249309318621c418912d46a8d90830f61dc1d84d1b233c5188d0da15c5286516a264498d52ccbd0cf13217a548b908210e588d5027ca119e65883126354c90d936ca7))

set_option maxHeartbeats 8000000 in
private theorem closed_71_56 : ClosedState 71 238 (0x8000000000800000000000000000, 0x4000000000007f0a0080a000000000000000000000) :=
(br 104
(k 5 13 0x588dd122264498bd172172538831aa2ec284638b117a458db)
closed_71_55)

set_option maxHeartbeats 8000000 in
private theorem closed_71_57 : ClosedState 71 238 (0x8000000000800000000000000000, 0x4000000000007f0a00808000000000000000000000) :=
(br 85
(k 7 16 0xd10d1172334cb0d91ba598688d526c3646889b1aa196344a1146588658cd1aa214b503c9a2364668d521c2c46584f0a63445a8930ca086448b314a22c6c97a11621c3e8931461ac678db1ba5d8588cb12a194668d5132284c3)
closed_71_56)

set_option maxHeartbeats 8000000 in
private theorem closed_71_58 : ClosedState 71 238 (0x8000000000800000000000000000, 0x4000000000007f0a00800000000000000000000000) :=
(br 87
(k 6 16 0x6e8649962144b8d11523544c89305f08a264498d11ba5d86e8a90b2194238551323449b0448833446e8cb2ac102274c936c3746d9660b13146e8b31b6618d9)
closed_71_57)

set_option maxHeartbeats 8000000 in
private theorem closed_71_59 : ClosedState 71 238 (0x8000000000800000000000000000, 0x4000000000007f0a00000000000000000000000000) :=
(br 95
(k 7 18 0x1920c92146c9b61062642e8a3192618cb0b114a3d86d8d517a32c6492618a24cb50c31923646d90e1b624c518690f2264950bd2bc2c43d8890fe2643e86592a20c2bc8b0d22445188d344334a90d10b1254344c70e62d4668378c9186518a51525c86d8a9166244518b5196324bb0cd1aa2a45c8d911226c528930d928c2c43c88519a2246c916194112688b12ec6d85e8d52ccab)
closed_71_58)

set_option maxHeartbeats 8000000 in
private theorem closed_71_60 : ClosedState 71 238 (0x8000000000800000000000000000, 0x4000000000007f0800000000000000000000000000) :=
(br 105
(k 6 16 0x14e428691261765788914a1862246797a20c4d8448bb32c6e82ecb915636c488dd2cc3749f0428952f45389f1ba36cd10931b6344bf)
closed_71_59)

set_option maxHeartbeats 8000000 in
private theorem closed_71_61 : ClosedState 71 238 (0x8000000000800000000000000000, 0x4000000000007f0000000000000000000000000000) :=
(br 107
(k 6 25 0xbb30c5f89912e2346c86312a3744f879102334698a70c914e254b506498a234428530b21f4208511022644189b16a2744a8911461966e89717e5286495e1422d4d103a8a111627cd11ba334ab)
closed_71_60)

set_option maxHeartbeats 8000000 in
private theorem closed_71_62 : ClosedState 71 238 (0x800000000000000000, 0x4000000000007f0000000000000000000000000000) :=
(br 111
closed_71_61
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed_71 : ClosedState 71 238 (0x800000000000000000, 0x400000000000000000000000000000000000000000) :=
(br 118
(br 114
(k 7 24 0x70946264d710625c4d89f16a2f4668c119e3546c8df0e112e5986a8df324334598c116a3246c8df29c3447086d1022cc4f89519e3246089b0e22d45389715e37cbb0cd0a217c378430ea1ec4a88b0e625c4e8ad1aa33c5d8af1523646896e176628578951362dc688d732c3046f8d510e20c6789b1b22dc658608b9294324438b92ccab)
closed_71_11)
(br 117
(br 113
(k 7 21 0x708d11764e88315e1f41748512632c2dcc114e0df17e5a94621c6985d9ae18228c4f8df19609f29c7d0be14221c6b89a22c37c5789f17e2346b90211a4b8b32c42d4638d72a4214608a316a1825898a18e1a24f8b715e3846095a13a2342987d0b61c44b8c71a622c5d8c117e32cc9)
closed_71_21)
(br 116
closed_71_30
(br 115
closed_71_40
(br 114
closed_71_46
(br 113
closed_71_51
(br 112
closed_71_54
closed_71_62)))))))
end Case71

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro p hlo hhi r hrp h3 h16 hx
  have hp : p = 69 ∨ p = 70 ∨ p = 71 ∨ p = 72 := by omega
  rcases hp with rfl | rfl | rfl | rfl
  · exact solve_one 68 (by decide) (by simpa [Nat.shiftLeft_eq] using Case68.closed_68) r hrp h3 h16 hx
  · exact solve_one 69 (by decide) (by simpa [Nat.shiftLeft_eq] using Case69.closed_69) r hrp h3 h16 hx
  · exact solve_one 70 (by decide) (by simpa [Nat.shiftLeft_eq] using Case70.closed_70) r hrp h3 h16 hx
  · exact solve_one 71 (by decide) (by simpa [Nat.shiftLeft_eq] using Case71.closed_71) r hrp h3 h16 hx

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3.result
