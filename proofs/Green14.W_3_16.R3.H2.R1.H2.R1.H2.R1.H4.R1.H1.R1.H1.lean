import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
import Mathlib

-- Proof of Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H4.R1.H1.R1.H1
-- Credit: @GusEllerm

/-
Branching certificates for `Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H4.R1.H1.R1.H1` (single unequal reflection pair at `p ∈ [53, 56]`).
Lane-parallel bitmask unit-propagation engine with mirror folding adapted from merged
`Green14.W_3_16.R3.H2.R1.H2.R1.H1` by @bigdegenenergy / Michael Siebert.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1

def F0 (P0 : Nat) : Nat :=
  match P0 with
  | 52 => 0x3ffffffffffffdffffffffffffffffffffffffffffffffefffffffffffff
  | 53 => 0x3ffffffffffffeffffffffffffffffffffffffffffffffdfffffffffffff
  | 54 => 0x3fffffffffffff7fffffffffffffffffffffffffffffffbfffffffffffff
  | 55 => 0x3fffffffffffffbfffffffffffffffffffffffffffffff7fffffffffffff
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





namespace Case52
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 52 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 52 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 52 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 52 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 52 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_52_0 : ClosedState 52 238 (0x100200000000010000000000000, 0x20000000000000000004000000000000000000000000000) :=
(br 94
(k 6 16 0x758e91be34c7087093e1c25689b14e12a2dc748e11aa29cab0e12c4618748cd1a629ca10e92d42bc5388932429cd7)
(k 8 39 0xa41f87705a2bc388ad0a212c384430e126c2c4b50569ca3c85c8b31bc1266f97e3a415c2586315a26c418b51d24a8d30d31ae3d8d90bf1061446c87b1d22cc379321a621c2686f10617c910b90da14c2884b09e104488a916a1bc5987f1a61ec7303a87b37c748d922407a184548e11060b44886f15a1d45a9be3a46c95608f3846988913220c4a8d91564682345a9be3a45f93e1be2ac6c8e92dc2e4288d530c2145794e36c24c5f8e90f22246d8c313e2346c8b31362a45c9d61522ac588af18634c6d8b714e26c749921321eced0930ca324558eb1662d4708a91b2638728e911e2c44f8ed152264638b91c2658748830be1f4468c91ca31c5f8d70a72ac548eb0eb30c769421723ac6399a08f0fa768e509a1ec498911b22cc7487517234c5f8d71aa1ae354a71521b6568ab1be32cc1))

set_option maxHeartbeats 8000000 in
private theorem closed_52_1 : ClosedState 52 238 (0x200000000010000000000000, 0x20000000000000000005179400000000000000000000000) :=
(br 106
(k 8 25 0xd72c42585d1d2274598e30ee1d218caf1d61622644e87d0ba1dc728eb1c41c4598ab11e12c7386d0c22147592e15625c2e8950da1f4748790e535c738db1665c85c8df1ae3a4810fe13236c5c8e523417e698e51b637c4685913a20c2e4ab0bf1ac2fc991d62bc5994a1723a47588f132172578bf0d3274468b329c2bc3a49310e36c5f8b10af2946b95a1ce34c578df16235c3f8a512e2ac498ad0d31be11cbf2440e7234308ab254388731d62043f87193a29c5c8d715a548428931662b44889717e35c5896a1d23ac548e31be2341c6429722d46b85795a36c3ac9330c0712bce31b639c3f88b1d629cb7)
(k 8 26 0x6f8a30ea1e44b89b12623c749722dc768458c31263a44d8971d604c3a8e313a708910619be36ca90e91da0449ca708ed14a29c749860af37cbf0749b62fca10f61be548971360893948711e5686d8851122dc478670ee24c488a91562bc4d8e51c20ed37cbf0e52b44a8738ed20c3b49710e588728394e31121ecc310e3a4528a71ce5a84c8ad1d21fc538ed2cc3946f8e30e3284328811562444389516629c3d88b0ab294738eb10636c0c328c569ca3acb90ed18629c4d88b0a22245987b1ce5a9ae17e1cc468b71ae37c7084496a2cc2845a9061da7387490e0f639ca915636c588748970fe2c4558810b62bc5994a394d3))

set_option maxHeartbeats 8000000 in
private theorem closed_52_2 : ClosedState 52 238 (0x200000000010000000000000, 0x20000000000000000004179400000000000000000000000) :=
(br 108
(k 6 15 0x3a47189f1522cc3786191e1d238c4d8b3152568e10ad16a34c468991062a43d8b73b43ac5c8c31c25883b4ad1aa5f8d70ad1aa518e7)
closed_52_1)

set_option maxHeartbeats 8000000 in
private theorem closed_52_3 : ClosedState 52 238 (0x200000000010000000000000, 0x20000000000000000004178400000000000000000000000) :=
(br 96
(k 7 26 0xe506d9c614c518892343a8871321ec2b4930b917e4f83849310a2bc6c9561c236cb70749c24585b93a13a194448e90a21e43e9ce16e394a10e729c11a264ed17e3844d88716e6982645c8bf36c408a31b22dc4d87f14e39ca50e110621c5b88f0f626c518a114e34ca902b4e5384768d30fa3643a8b715227c5288715e39cb10bf1562e43f8e71522dc39ca715e6a8384991162845689b14a2c4298a71a63643d8709ce6b8df)
closed_52_2)

set_option maxHeartbeats 8000000 in
private theorem closed_52_4 : ClosedState 52 238 (0x200000000010000000000000, 0x20000000000000000004178000000000000000000000000) :=
(br 94
(k 8 31 0x2dc328e7112364384698e51821a6148270f620c6f8db0d530c3a95a2c43f8d7063152354388c304e12c4084d0f636c738752442b45b8811ce4d839ce31b63544786309630c398618db1c438cb7264354478b71a636c9d0e516e2345687b0d638c6f8711021b634c419321be588408db30c479421822844087511e37c4c94e1c63847384c9aa29c4787f10a364b30df1ca2743e8711021d4438d514e3845996a15a2cc418b51621f4198810f62ac618a70c3224428a11b24b8618d91c637c6a9461b2354478a30ca39429cb513a0e129cad0f2204364991422dc6d9d21860ce6986a9661aa6b8ad10e0df39cb11b2204364e92541d26c82e98239429c7115e274398a30ea1863b86c92a2cc6f84d9a625ca50718de2dc2dc6c9822ac538651422542e8a516239c9f0d90991fc528971022343c8910ee114588df15227c4d8a11c6384eb)
closed_52_3)

set_option maxHeartbeats 8000000 in
private theorem closed_52_5 : ClosedState 52 238 (0x200000000010000000000000, 0x20000000000000000004170000000000000000000000000) :=
(br 99
(k 7 30 0x1be2543e89b16a3b44c8870ce2cc3a88f0e21724687f214498910619722b44b8b312235ca10e339c36c738ed29428c448a50f61243389312e264598db172588738b11c64f87495613a54838cdf1ca36c394a311a2a44e89913e23c4b8a72f415a748d71ca2945988d1526a86a8ab1d22547389f14e2f47186a91a26ceb0e31ce6c8e1)
closed_52_4)

set_option maxHeartbeats 8000000 in
private theorem closed_52_6 : ClosedState 52 238 (0x200000000010000000000000, 0x20000000000000000004160000000000000000000000000) :=
(br 100
(k 8 26 0x10a4e8d307692a5a8731c22246f87693629c354709462442146c95610a4f87288912a354930e91221cc6c8ab13e3944495e10626c488ab12a29c3a4b513e24c7592e1d226c3d84d15e2344f8891be608db1621ca3b46f8db10e354bf0e917e2a4698df1361d4a50709ca37c5289713e29c578db1363acb90df16227c758e512a36c468871361ac0c86f8e90b4488a914a2ac6a8a71b2384c70e518e1ca5889f0df2e45582dced1be608a51b61b65f94213638c518ab1222546c8eb18e37c508a705a96e418af14a34c3a4db0b725cbd)
closed_52_5)

set_option maxHeartbeats 8000000 in
private theorem closed_52_7 : ClosedState 52 238 (0x1400000000010000000000000, 0x20000000000000000008180200000000000000000000000) :=
(br 102
(k 5 23 0x36c428d510621c7588d0f210c6b8a71921664b8af0eb264528911121ce4f85b9ca3a4718e1)
(k 8 27 0x6d8eb1061e46c8e11ca1b64887b2cc458e71d228c1a6768e71d614c7286d9461a62446e9561a64e87b0973244588d1d25082cced0da3941d8a313a1da5091e1422ac698e926c2ac5b87314636c5988f1063646a95e0ed28c228511161045789d1b2234588e50f63546d89b1c2638598971ce3b43788d0f21b6374b70eb2bc374c711626c990749c23647387396e16e3b89914231c9f06c8b71d63c8c729c34c6d8a31621da3a88b1c226c3aca70db2bca90dd1b631c648af14e39c2084690634cd70ed1663844287f0d31562cc8311a2442689f1ca144538e91ae3743a4af0ed1ba384578d72a43b4db16256839c5a94610e2dc9b0a323c4288d0b5244398770de3a46a8e10e92bc2845b96622c39c990e71d24e8eb38c29c768e91c63646d88b1361b65586d95e1a636cb70d927c2dc558db2a43784d8e535ca5))

set_option maxHeartbeats 8000000 in
private theorem closed_52_8 : ClosedState 52 238 (0x1400000000010000000000000, 0x20000000000000000008100200000000000000000000000) :=
(br 103
(k 6 23 0x3a43a43b88514a3ac9b1021cc5a8990f22bc668db1ae364234408391b628c6c8d30d32a46b95a1422b49f0d72c41927686f0ee22c4c8b113e3648f08b13636c8907188a5b8d5)
closed_52_7)

set_option maxHeartbeats 8000000 in
private theorem closed_52_9 : ClosedState 52 238 (0x1400000000010000000000000, 0x20000000000000000000100200000000000000000000000) :=
(br 111
(k 0 0 0x0)
closed_52_8)

set_option maxHeartbeats 8000000 in
private theorem closed_52_10 : ClosedState 52 238 (0x400000000010000000000000, 0x20000000000000000400bdb240401000000000000000000) :=
(br 111
(k 7 23 0x384718ab1463ac7387516e1b22e42885f8c60dc428af0d628c718b725440838cb91d62dc8d0d912a204268e70ea164830e512a39c5483d1462343b8831c40ab2e45b8e306e25c6c8512fc6a88d1ce4482c4bf1c2568354d910a25c398e51fc2b46c93228415c588d511e39c5b8bf1b2628e9)
(k 8 22 0x1d238c670e91c64588112a3846a8b33642cc5c8e90fa2fc458c50b71d21fc388e326ce50db0e52cc7188b0e63143d8832643146e8364af3845588712a1543747097e1dc5393e1d236c364af0be22c4f96206e9c63a4d91ca1ca588f217e29c4689916217e458749362ac971ce2842fc3846a9ca2bc3b89f0e61ca6286c8e138c1d221c709b255836c990c2384399621c63848b2740db284e51b21b25588f0599b25f8e30b917e568790e92c43946c87f1661ac3c88d10e2c49f12e1ca738d528c1ba29ce910e1ba14e388731721dc990f21ba25c5991a38c38cc513a1ba508e71c215e20c234970fe11c4385d0ea3843e8d91ba6a86e8d917e0be3e8590e62cc458e1204eb0728d917e5b82684514e21c478e717220cad12e11e4d8719321e43b87f1460b717e6c9563ac3ac558d93541366d8e30d52ac5f8af31428c578bf2c4a9))

set_option maxHeartbeats 8000000 in
private theorem closed_52_11 : ClosedState 52 238 (0x400000000010000000000000, 0x20000000000000000400bdb240400000000000000000000) :=
(br 72
(k 7 22 0x1c21c26a8810f639c394738e11aa20c548970f6284bf0e11cc4c8770fe1ce5885f9361c2598728891aa1ce4c8e11066d86f8d515620c549d61d63849f08116623c418598db2c44f8990eb2a42dcd53143147089713e2acdd)
closed_52_10)

set_option maxHeartbeats 8000000 in
private theorem closed_52_12 : ClosedState 52 238 (0x400000000010000000000000, 0x20000000000000000000bdb240400000000000000000000) :=
(br 118
(k 5 14 0xe1106374508709521c4728a30d91ba4889b13a2c4738db)
closed_52_11)

set_option maxHeartbeats 8000000 in
private theorem closed_52_13 : ClosedState 52 238 (0x400000000010000000000000, 0x20000000000000000000bd9240400000000000000000000) :=
(br 97
(k 7 22 0xd90ab1723a4569be1be3f81aa3c9b237c5c85910e4b86c8df2343a4628b916218c4687110221c5991608b2c4749ce36c7281162c4b937c6a8e31ba1243d8db2643949b1420e537c6a8c513629c9d0729722b4538ed1ce36c0a2314df28436c991aa518394e917223c4c89d0c528c538a11c64f8284df1b21fc3647198a2c46d8af0db234538ad0e3354a90df18a1d4548a113e28c468ab12e37491)
closed_52_12)

set_option maxHeartbeats 8000000 in
private theorem closed_52_14 : ClosedState 52 238 (0x400000000010000000000000, 0x20000000000000000000bd9240000000000000000000000) :=
(br 82
(k 7 15 0x27ce91da374718990ab116314749be2842cc5f8df3943743587b1422fc970c31661561c44889b186628729b651836ce51be364af0df0f61fc4f8b31861b236caf0d913629c598c32ac3b8c527425c5c8dd1b238c6286e95e1ba488a11661be3149d1363b4eb06c9461ec6f85f8b918a558970db1324d8558fe3ac1b6314a330ca9)
closed_52_13)

set_option maxHeartbeats 8000000 in
private theorem closed_52_15 : ClosedState 52 238 (0x400000000010000000000000, 0x20000000000000000000bd9200000000000000000000000) :=
(br 90
(k 7 22 0xe91422042e87f10e1c63a4831521b25287d0af394758ed13e17e354a30eb1d22bc7689f29c29c6f8e116239cab0dd2cc28c5f8df16e4a88b0ed1d24d8728d91c22cc25c7d0d92546e86e95626c3a48d0509d24f8a914622cc3)
closed_52_14)

set_option maxHeartbeats 8000000 in
private theorem closed_52_16 : ClosedState 52 238 (0x400000000010000000000000, 0x200000000000000000009d9200000000000000000000000) :=
(br 105
(k 8 23 0x1666a8df03d8be1d4618491da568738db2343e836c6a8be55839cad26c2b4619320ea1e41a8550ca1dc4a84b1d63846d9421aa2ac6d8af2c43b44c8c313637cc50508c537c8b03a9ce3146f8970e71423188f0c52ac568508db30c25c990d61da5886d95e354a30c515e18c358b113623c4695215a37c628dd1b25f8374ad1be2ac458c50ed2bc2b4b31d628c5f8a9294244428df0e62bc6e86d17e1ba528a30f20db39c99152364b70951b22fc588ed14626c3b47511a5a8e5)
closed_52_15)

set_option maxHeartbeats 8000000 in
private theorem closed_52_17 : ClosedState 52 238 (0x400000000010000000000000, 0x200000000000000000001d9200000000000000000000000) :=
(br 107
(k 7 23 0xe91061cc6f88d0f21ac4a8a50a22b4308748d91c65785089d17e25443881166458729360d938c4e87494a2fc3287f1ba2e4258b31424f82f8dd16636ca701165286f38c749be558748ad1aa374538ed18a214558c32c42bc5f89f12a17c4588310a1cc538811565a86f88312a3146e8ab0f6204768db1aa2bc5a86c96227c911ce0ab1be2f87d0962545f88d1361be458b51ca364d3)
closed_52_16)

set_option maxHeartbeats 8000000 in
private theorem closed_52_18 : ClosedState 52 238 (0x800000000010000000000000, 0x20000000000000000009d54608000800000000000000000) :=
(br 105
(k 7 19 0x631da528b10de26c5386e96a22c1ba33c852cc2c4768e92642943d8911c63046d9421da548e10ed1b60db214a91c61da5088b2343a4708cb28c2d4528dd25417c5086f0ce2dc5a86b1063741427692628c538951961ba54858932568e5)
(k 8 27 0x76996728eb07290a24c5c86f1da39c4a8cb37433c428711da0e33ac990ed1c63a89b0ed14a1dc2e8670e21bc3d87313639c719421645c8a70f21fc4f8759462cc7096a0a524c3848503949333c428e31f4458870f63ac5a84f9ce13e408830db1c6384cb07099e32c9b04d99e36c458b50b527c5b8710f639ca10e31123a43e8470e32e44f8b70eb2143a4ab0e328c24c711362047393a08d1c26784f13e26c3f883264384b314e09b3942885710e1641c8491963ac3889117239c5a89911229c6d9ba6081b63844c84712a1b44f90a1b6508b5106244b71460e11ca27c598712145087b1ce2046e88330419e29437877116728eb16a1c44d89f12e1ec5c8e11b66586e86310619c2e89914228c4689d172539521c216622c749ca29c768db0e93ac10e2744c8e90fe3b4eb32c1d2758e52843747089513a32c6d9562e4b10e90b62043789d1621fc388b314e3747387095236cad))

set_option maxHeartbeats 8000000 in
private theorem closed_52_19 : ClosedState 52 238 (0x800000000010000000000000, 0x20000000000000000009d54608000000000000000000000) :=
(br 71
(k 6 20 0x708951561bc4983d1661cc518a917215225c498a30f62544c8b91c26581245b9ca39c658a107213c3a8eb16220c4589d16660832c729827182ac59875394448e319e3acdd05c9c2374ad0e314232c5488b1d2394d3)
closed_52_18)

set_option maxHeartbeats 8000000 in
private theorem closed_52_20 : ClosedState 52 238 (0x800000000010000000000000, 0x20000000000000000009d54600000000000000000000000) :=
(br 87
(k 5 15 0x568950dd2644d89d16a22438c7694622c3745a89914e294c10e91c2588769521d638c709561b65c8e5)
closed_52_19)

set_option maxHeartbeats 8000000 in
private theorem closed_52_21 : ClosedState 52 238 (0x800000000010000000000000, 0x20000000000000000009954600000000000000000000000) :=
(br 106
(k 7 22 0x394930ea144338e10659ca4b88714e1ca32c950538b50f61e4658cf384769160f2294568dd1d233c910749ca508db0d31b660834c8b19e3b4990e51a64e813a3f8b73946d9561a6578748ed19e2d4b30750fa2645b8a11ba478e7)
closed_52_20)

set_option maxHeartbeats 8000000 in
private theorem closed_52_22 : ClosedState 52 238 (0x800000000010000000000000, 0x20000000000000000009154600000000000000000000000) :=
(br 107
(k 6 19 0x384374498ab1aa09c5084f13a142458cf16638ce51ce3ac354748b313e1663a4c12c433c5c86f0e10522e49f10625439c9b2d42cc7495a1ca38cd3)
closed_52_21)

set_option maxHeartbeats 8000000 in
private theorem closed_52_23 : ClosedState 52 238 (0x800000000010000000000000, 0x20000000000000000008154600000000000000000000000) :=
(br 108
(k 8 27 0x33c5c8db13e19e164468db1c627c378dd32c1964e8b52142dc768830ba0d4338dd29c3b45a93634c3944d8dd30432c5b86706a1f43886b10636c4584b8ee374608e31d43b44d8590d61c46e85118229c2e85b92e1d4b10b10962346d8cf2442dc2a86590a34c32ca71822443b4b11364c8388ed1062643589b0c636c6e95219633c6e8c11ca1ca1bc9b0e62e4588658990e2374a92ac0d632c6d8c116a718ed1625687187314e244448ad0b21ac2b86f1562044683189d33c759461162d4678ab18226c5896612e2c45a8790ca2b42e89919e2146d8b935416e2c42b0f219e5588905b9c6568d523c304518d31c66b8e7)
closed_52_22)

set_option maxHeartbeats 8000000 in
private theorem closed_52_24 : ClosedState 52 238 (0x800000000010000000000000, 0x20000000000000000000154600000000000000000000000) :=
(br 111
(k 8 24 0xa51b634c2e8e51462dc294659523ac3845c8cb1ca3acb10e11162bc3982d13a3546d8de1b61f47582e4852dc4186b1a628c718f616e38c3796a0e136c768a526c1b6588e31da364468a513a2d42c88315e394379121963845b8d513622c758db39c1b6708d911a2944e8e30de1ac910e31ce4c839cd91aa3941a8510fa294364cb17215e0a4288791361fc6d85b1b232cb10f61aa39ca70d938c759561323b47186a8e12245586d9162dc930e11122a43b8970fe28c418b515e04e4c8d31262947686c962568e90d935c3846586511a26c35857152364294e712e1ec3b8d31d635c4e8931c63a48f)
closed_52_23)

set_option maxHeartbeats 8000000 in
private theorem closed_52_25 : ClosedState 52 238 (0x800000000010000000000000, 0x20000000000000000000150600000000000000000000000) :=
(br 98
(k 7 27 0xb53849310a36c4e88919e3546b8e715a1c63a46d94a1ce55824ce11d2588244e119e4f89b0e723c6e82cc5a8773841a88f09e20c518a51563546b95e1c6508a70991b62c4538ad19e294578a11aa26c488529d26985888f0a2134388cf1ba2447384893e254458b716a38c0f4a113a3b4e502390a2bc358a110e274568a71ce35c6d9521c62dc4887f0b52cc568d314e2a4558d51b639cd90d515e1dc548d90db2744d8b71ce3945a88f1123a4df)
closed_52_24)

set_option maxHeartbeats 8000000 in
private theorem closed_52_26 : ClosedState 52 238 (0x1000000000010000000000000, 0x200000000000000000089f0e05580800000000000000000) :=
(br 87
(k 6 17 0x1c226c5186d922204558708db31c41841891354374b10d50d62c44494e1d224c518771ba13c208d514e2c4384c71362ac2c47d106628d9)
(k 8 21 0x16e204718e11a60c51723747696e384990dd0d916a5987f1a60e9214c513a4d85b8db1ba384748b90fe3c82e4709b2518384851b220c2f88b1a628c6d86e932354ab05c9aa3143d8e9081132354709ba34c3acdb24c1aa224b311616436cb90961d2558e11461e47286c8d513a2d4698b31123b4b71bc166498851161d4258831b61ba6992e16634c378ed0ed36c2d46996e16a26c972c438c728dd15622c758c539c16e768931561c23b4e51aa374738598b713a13c6a8e7314910b10a212c2f8c51ba3546d83a47d1ba558e507196a2ac6e8db2446c87289110638c628d92343546d87d22c3b4718db1564c8718990ae144468931ca1bc6d8d5166518769361ca3746d972384c70e30ed1ba5b85d0963a449897156264458d50d51ba39c910ed1ba12c3a8590e22ac739621da3746a86e92222c388791b22747398a1ba3b46a8b131ca7))

set_option maxHeartbeats 8000000 in
private theorem closed_52_27 : ClosedState 52 238 (0x1000000000010000000000000, 0x200000000000000000089f0e05580000000000000000000) :=
(br 71
(k 6 14 0x1ca28c758428eb1da6e8a71b222c418364e51d66289107296e7186e8ed1467385189b102234498e1156698738af172384c7)
closed_52_26)

set_option maxHeartbeats 8000000 in
private theorem closed_52_28 : ClosedState 52 238 (0x1000000000010000000000000, 0x200000000000000000089f0e05500000000000000000000) :=
(br 79
(k 5 17 0xc51b20ea2642f8b12cc398b711e1b25c8ab13a39c39ca70729664b87098e3ac274db)
closed_52_27)

set_option maxHeartbeats 8000000 in
private theorem closed_52_29 : ClosedState 52 238 (0x1000000000010000000000000, 0x200000000000000000089f0e05400000000000000000000) :=
(br 80
(k 7 19 0xe51ba1322dced06d9aa374468a3122598b50ed16a39c729d20ed36c748a30d61947393a15e3ac4e8e51ce28c5a9c61c65387b09126c47825ced1563a4538b71ce38c498a30e32d4d30e51c622c738d31da1a6538af0e326cc50e31d222c478e731c36c9f)
closed_52_28)

set_option maxHeartbeats 8000000 in
private theorem closed_52_30 : ClosedState 52 238 (0x1000000000010000000000000, 0x200000000000000000089f0e05000000000000000000000) :=
(br 82
(k 6 13 0x39c768769a62841d26c8d529c3d89305b9422e4769b61c639c6a8d31b623c7698a1423146a8e517236c558ed31c36c738e92c431c6d93e0e3284478a718a364af)
closed_52_29)

set_option maxHeartbeats 8000000 in
private theorem closed_52_31 : ClosedState 52 238 (0x1000000000010000000000000, 0x200000000000000000089f0e04000000000000000000000) :=
(br 84
(k 7 16 0x3ac7188313a21c738768dd34c21c6e8d328439c4988d142354a30b11da284328e336c36ca50559421c6478a512639c4e98a0b139c6d8b90ee2ac468739423546e8e131c36c5089b1d63849f0ed0f61644d8ab12627c708dd1623146395e1c63543f85d15e2dc638dd13a27ca7)
closed_52_30)

set_option maxHeartbeats 8000000 in
private theorem closed_52_32 : ClosedState 52 238 (0x1000000000010000000000000, 0x200000000000000000089f0e00000000000000000000000) :=
(br 86
(k 7 20 0x769661da3a8830b3314384e30738ed1d4198c510238c4d98e12626c488570d6384478831c628c6c86398a4687687518e4f8738e113e2acb90dd36c31c738e31b61da6289f2841ac518e312629c738738d311a748718db13e3a4a129431c4f8db1063146c95e1c623c498771ce29c36cc71061ce438c50e134ca9)
closed_52_31)

set_option maxHeartbeats 8000000 in
private theorem closed_52_33 : ClosedState 52 238 (0x1000000000010000000000000, 0x200000000000000000081f0e00000000000000000000000) :=
(br 107
(k 7 33 0x8311218c208310a23ac3b8790ea2e49f10e1c24683649f1b436473922394598db10a3746a8458e11bc6984f89d166374b106d9463ac698b31623746a9320b33744f88318a4d839cb1172264398d30de538758e118a20c6a8b914e364af0b91ba39c4191e1d63a4738c713e1bc4786d91a26c6e84c8e713a2346d09f394264a72842bc6989d142314408e72b418a5187118e3946d8a11d62643a4a71362bc3a4b109b2b4a5)
closed_52_32)

set_option maxHeartbeats 8000000 in
private theorem closed_52_34 : ClosedState 52 238 (0x1000000000010000000000000, 0x200000000000000000081e0e00000000000000000000000) :=
(br 100
(k 7 22 0x38c548ed1a60d92dc558e926c498e109b0e31ce768d318e47838ce71b228c4e8a918e2ac7494e18e34c478730761b4558dd0d926c26ca91261a631cb51461a6468e12b41d27686b1462dc7588b0da2b43988f1b25785389716a134368e513a23c548eb1362bca50af116364d708b1a635cdb0e114e39c7689b27c1163a4c71aa374728ed15e0ed38c6988b18e1542f94e35c5b87393e2a4a1)
closed_52_33)

set_option maxHeartbeats 8000000 in
private theorem closed_52_35 : ClosedState 52 238 (0x100000000000010000000000000, 0x20000000000000000701063f00c10000000000000000000) :=
(br 70
(k 6 16 0x9f2d4368cf05507a2246b8e119e4d85a8f223c4a8ab06796a16a598a11561566995a126254358e116a2b42b87f13e37c374cf1ae548db0d33141ba33cdf1ca34cc9)
(k 8 22 0xcf37c6a8e71c234c26c4984d91e1aa3842689508221c4991620c699620b116a38c38ca11c20b26286537c6a86f8d518a1e47192634c1ca6a9220d52c47192a21c3843e8871a638c8f2bc1626f8d511216416a6f93e1623a86f9220c70da3843f8751ba6f93638c4786f99e3246295615631c3b85918a0e119c910e221c4d8a10df23c7282acdf2bc4586a887116394cf1a635ca90678ab37c6388f1ca38469870952126194678a11a62bcc907196a31c578d51ca4a86e8e51c25895a1aa1a635c7295a11e4f86a8d32c41ba568d521415a638d3314b305a87524c4a89118a2045088f1aa394394478411ce1ba5a9361ca26c3a90e136678268611123143a8e71aa5586a8e519e458588091121ac1b89f1362ac628811aa33c719661ca37c5589f10e22ca92dc162224df16e39c548dd1aa35cdb))

set_option maxHeartbeats 8000000 in
private theorem closed_52_36 : ClosedState 52 238 (0x100000000000010000000000000, 0x20000000000000000701063f00c00000000000000000000) :=
(br 76
(k 6 16 0x6f9622346e8b30f6126568a10e51ae3f8284e52dc2ac1d8710b61943e86719e2dc6d8b30f6578e30ab12a2143888f1522c4718af1c263887)
closed_52_35)

set_option maxHeartbeats 8000000 in
private theorem closed_52_37 : ClosedState 52 238 (0x100000000000010000000000000, 0x20000000000000000701063f00800000000000000000000) :=
(br 82
(k 5 9 0xc73541ba728e31365682c4d32dc39cc504d9ca4c8db)
closed_52_36)

set_option maxHeartbeats 8000000 in
private theorem closed_52_38 : ClosedState 52 238 (0x100000000000010000000000000, 0x20000000000000000701063f00000000000000000000000) :=
(br 83
(k 6 21 0x6f8698718e622c6a8912dc6b8db1922943d88f1621ba2443d8d51ae22c3f883284598c504896e738990d30ea26c4c8c90e635ca907712a264558a114a244588d3152314c70e30fe2244889918a31caf)
closed_52_37)

set_option maxHeartbeats 8000000 in
private theorem closed_52_39 : ClosedState 52 238 (0x100000000000010000000000000, 0x20000000000000000701063e00000000000000000000000) :=
(br 92
(k 7 22 0xe50e51be3842c95e1dc678324df1c633c4389f0ea4589b11a2ac6e8e714a16e5982bcdf1ca2944389b12639cb506f95e3947089b0ee2345a8c915a2947392a15638c3a8c91ba39c528b511a368384558b137c7289b16e29c738f21ca37c558a513635ca90c91ae1ec588cf1ba264598931c2638db)
closed_52_38)

set_option maxHeartbeats 8000000 in
private theorem closed_52_40 : ClosedState 52 238 (0x100000000000010000000000000, 0x20000000000000000501063e00000000000000000000000) :=
(br 117
(k 7 21 0x14e33837ca71e43d8db0628f2548324629be4d86a8c92ac18e3c8da18e3e86f99e1aa1b42d87d22c528448ab0b222c5389f1b633c5c8e30d52545295e2cc354648fe172314488af0fe374528b323c1666a90e15e20c5a89f11a33c5994234c2cc5587d07a1fc6e8790b32bc99)
closed_52_39)

set_option maxHeartbeats 8000000 in
private theorem closed_52_41 : ClosedState 52 238 (0x100000000000010000000000000, 0x20000000000000000501061e00000000000000000000000) :=
(br 97
(k 6 24 0xc71c21cc2cc9111a29431c9510216631c61192314e51b6374718eb1aa16e0f469916172294758d518e324698db1ae548ab0eb18a1743e88f18e34c2b4a71c21d64c8c9156578354af33c1d66a8ad16e508b1)
closed_52_40)

set_option maxHeartbeats 8000000 in
private theorem closed_52_42 : ClosedState 52 238 (0x100000000000010000000000000, 0x20000000000000000401061e00000000000000000000000) :=
(br 116
(k 7 23 0x3a87d11e2b43f8b113e394618728eb28434c728b61ec3ac8711216a5b83f8870f6354758c31b44d87593216634c478e10f6354618529563ac5389b08d3248b06998a2dc728c91aa2d47919e1862d4738d71a61a63aca50d322c7088919e428e3)
closed_52_41)

set_option maxHeartbeats 8000000 in
private theorem closed_52_43 : ClosedState 52 238 (0x100000000000010000000000000, 0x20000000000000000400061e00000000000000000000000) :=
(br 108
(k 6 16 0x1863946f8dd18e1d23e8d70c71ca30c4c9663ac6786b8ab1d6374a90cf18e38c468dd2b42dc678d71ba37cb90ad16e34c4a8df1562e46396210a38c6988711a254568ab1d62e4678a91ba5a8e7)
closed_52_42)

set_option maxHeartbeats 8000000 in
private theorem closed_52_44 : ClosedState 52 238 (0x100000000000010000000000000, 0x20000000000000000000061e00000000000000000000000) :=
(br 118
(k 5 19 0x1c215a20c31cc316226c5b8a10c3204629ca3746c8638e11ae44830ce51b2468a71c636c738e9)
closed_52_43)

set_option maxHeartbeats 8000000 in
private theorem closed_52_45 : ClosedState 52 238 (0x100000000000010000000000000, 0x20000000000000000000041e00000000000000000000000) :=
(br 101
(k 7 21 0x1be19c728c314a254738d513e2e4648728b71862c42c87319213c4c8cf13e23c394a10e526c364a50e534ca91da1ce374568990dd27c4787292a3646f8729363b4708e31726386f8d315a13c738db0e72a4448991d23546194e10e2546f8930dd26c538d315a234748738e911a2b4b318e2e4b5)
closed_52_44)

set_option maxHeartbeats 8000000 in
private theorem closed_52_46 : ClosedState 52 238 (0x100000000000010000000000000, 0x20000000000000000000001e00000000000000000000000) :=
(br 102
(k 7 24 0x2645489115a3946f8c50dd1021f44386313237c398911ca2d46293e31c6b83944186b112194398b12146c8c70fa32c2944f91a35c6d9661d22cc699421a62945994e1ca3b4638a10f234c6c8dd30c708418d31c22245385f1663645a95e19639c6d8ed2e4718eb)
closed_52_45)

set_option maxHeartbeats 8000000 in
private theorem closed_52_47 : ClosedState 52 238 (0x40000000000010000000000000, 0x20000000000000000020b11e48c00000000000000000000) :=
(br 89
(k 7 27 0x588ad0a60721546a8db16e0cc238972741965892618c0cb134e52a43947589d096364438ba1ec0e51b62887516265922204378e90e53b43b44b87693e24c6e8e51625c82445b9d23ac588b915236c7698a1d2354cf0c31da1da498631d21dc629121ca2e4408e91ba32c6298e07913a354e91ca3ac1d6748c317232cc50531ca3ac308c32447691a10a32c758cf1aa2a45689728c3ac7484d1523b4a1)
(k 8 23 0x9513a19c3f87310633c6e8708c32643b8df1b610a204728971ce3ac6a8db2c4364478930db30c738e92b436c4b88f1c22641b20695a2c4748df32c32c39c768e52c4748e131c30c568cf13a31c30c991b217c31c618ad23c4a8ed3142b4638c5186122194418930fa23c4a8e71321ce3acb10be25c6d8c71be2b4cb27c364748eb132314498ed0db31c1be4f8c512e18a4e8ad09d2646d9965c8758990970fa264cb10e354418ed0cb36c6f86d8d51da37c6c8c71ba24cb91c2468658c71c219636c708671aa21c7388f2b43a46d9721963ac7098a1b6354658e118a27cc30d52444a84e8db234769421c232c4c8379862242e4e70e72843847691a3a42c47096e33c2c4970cf1b6758d51be5181ca5b8b132c6e83844b93a638768ea23432cb90cb27c384a104b8ea23c4c88d1ca144e70db196196508910d6394589861ca2e46e8ed186628498c333c36c619be28ca9))

set_option maxHeartbeats 8000000 in
private theorem closed_52_48 : ClosedState 52 238 (0x40000000000010000000000000, 0x20000000000000000020b11e08c00000000000000000000) :=
(br 90
(k 6 17 0x9114219e498950be1dc7686f8eb1da4f83ac6728c738b91d21523145c8a31aa658658e11aa3b48d06193e354679661663a46a8e11964b8c7)
closed_52_47)

set_option maxHeartbeats 8000000 in
private theorem closed_52_49 : ClosedState 52 238 (0x40000000000010000000000000, 0x20000000000000000020b11e08800000000000000000000) :=
(br 82
(k 8 24 0x1b61da1ec6d8770de374b30dd1da1bc6187908e308950ea09511e374b70ea3946193e37c3b4b10c324c24ca90971ba1d24e8571261c43a8b11be658728ed26432ca30991021fc4787b1d256836cd909f24c388571962c4548a31860ee0fc2e89311e2242f871052184378a914636c9d1322b4c50dd1663a44c8d50de394548c333c2b4678cb16236c6298e1be32c638e50cb1be224419621ec3f8ed1d21da599421d219e598ed0b31623b4a112e31cb5)
closed_52_48)

set_option maxHeartbeats 8000000 in
private theorem closed_52_50 : ClosedState 52 238 (0x40000000000010000000000000, 0x20000000000000000020b11e08000000000000000000000) :=
(br 83
(k 8 22 0x1c239c364738b91be1cc4888d096768d515a0b73843d8eb11a1ac288971aa1d43b8e72545a85b8c30d62d4468738eb0ea37c5a92a354cb0e716e3746f87391a2445c8a32a417239cb715a37c1d4568c31326593e0b11861545a885146354449d63b4b30ed1963744f8b5152384c707696e32c3b4210ae0eb2dc518cb30c4f8ad1ce13a548c731428c658df18e1da448518b32c43b4b50cb314314548ed384a106f9963ac4484b0f6354618374eb2cc4f86f0d52d45089718e20ca5)
closed_52_49)

set_option maxHeartbeats 8000000 in
private theorem closed_52_51 : ClosedState 52 238 (0x40000000000010000000000000, 0x20000000000000000020b11e00000000000000000000000) :=
(br 87
(k 7 20 0x768e51862146d8b713213224c4e88f16625c6e86f0e22dce90599d225c3f8931724483a4b318636c428991aa4682046d8f61e4218e51da23c4988d0933a4619c21b638436ca115a33c36cb31aa294a30711022e4358e12d430c6e8a9172294598e531436c5c88107296e628b515225c2f87d13e354b10708b93b46e8ad0c2254468a50e2538d9)
closed_52_50)

set_option maxHeartbeats 8000000 in
private theorem closed_52_52 : ClosedState 52 238 (0x40000000000010000000000000, 0x20000000000000000020911e00000000000000000000000) :=
(br 105
(k 6 16 0x3b46e8cf15a3544c8c50cf15a314b10569c23b46a8b12a4658578b715a478748d515a1ec6e88f1962a4a50951622a4738cb16a3145294e0a12bc5b8db1c22d46a8a7234598e5)
closed_52_51)

set_option maxHeartbeats 8000000 in
private theorem closed_52_53 : ClosedState 52 238 (0x40000000000010000000000000, 0x20000000000000000020111e00000000000000000000000) :=
(br 107
(k 6 22 0x2c4628590de23c488890f62143aca31a617276872932364738698c518e1bc418d911a3747394e37c3ac4c8ed1ca36ca50e5166568628b91aa2b47396a1ca36caf06d946354cf)
closed_52_52)

set_option maxHeartbeats 8000000 in
private theorem closed_52_54 : ClosedState 52 238 (0x40000000000010000000000000, 0x20000000000000000020101e00000000000000000000000) :=
(br 100
(k 8 23 0x11e15e618851ca3a4708738ed15e19c618851b6394748e124c33c7487d1da34c950df1ca3a46994a1ae33c9107b162384b50e71d23846b8b128c384338df12e1cc408678e124c748a30e7244b70a11ba31c738e11a61ce518e91222145a8b72346c8388a90b62bc6f8c71ae144254a312e1b45a8d511a34c354639621863b46b9221be3544b88f0de39c69942294a70e916e1da4a88d0ed2bc6e8d516a164728db2e41ce498a31863745789114e19e3c89d1ca4f83647696e35ceb)
closed_52_53)

set_option maxHeartbeats 8000000 in
private theorem closed_52_55 : ClosedState 52 238 (0x40000000000010000000000000, 0x20000000000000000000101e00000000000000000000000) :=
(br 113
(k 0 0 0x0)
closed_52_54)

set_option maxHeartbeats 8000000 in
private theorem closed_52_56 : ClosedState 52 238 (0x10000000000010000000000000, 0x200000000000000000069c9e08580000000000000000000) :=
(br 92
(k 6 16 0x37c428870ce3a47589516e14e3b45a92e26c6587295638c5686f91a0b71c625c850df32c3d85b1262b4394b11da29c9d)
(k 8 22 0x364718c50fa3a45a89526c6a83e89111e3ac3a8411d24e8d30d91a62d46f8e12a4b70b5152354368950c51c23a44a93a16e37c8f32c1bc749ca1ca34c6c8df1963144685107e1da2246c8cb06634c7093a17c479861ce38c4e89511e3941c21ec9d11223cc31aa5186586f8e90ed2745186c8f221c698cb2dc3b8c312a3943946187313a11c408ed2d4970ed0ee1965a8d509d1aa628931be3a4a70eb0b634c6a8731d21d6478930df29c1aa6f94612a2d4970df1d230c6d0e91d61cc3c8d3274729620a913a0c46988b1d21c4759c62c44a85482f09e2c4298d30e23a4479961ca3ac6a8d308a2c4c508f30c4d8e10e31d223ca72ac3646a8850f6144308e111223c368699561dc1ce699860791a6069960cb3646993a0719b234ca71aa518768670da1dc4483f0a21c45592e1ce5889309718634c329be3a4ad))

set_option maxHeartbeats 8000000 in
private theorem closed_52_57 : ClosedState 52 238 (0x10000000000010000000000000, 0x200000000000000000061c9e08580000000000000000000) :=
(br 107
(k 6 12 0xd316a384768df1b21a621c4e88f1be3b4a70d91862c46a82f8e329c5c9461be3b4539261b229c448ed172418748eb1c62ac498871aa488558871d21bc3e8ed0ed2d48b)
closed_52_56)

set_option maxHeartbeats 8000000 in
private theorem closed_52_58 : ClosedState 52 238 (0x10000000000010000000000000, 0x200000000000000000041c9e08580000000000000000000) :=
(br 109
(k 5 8 0x18a3546b86a9561be39cad17218638c5592e12e39c5689d1122e4b1)
closed_52_57)

set_option maxHeartbeats 8000000 in
private theorem closed_52_59 : ClosedState 52 238 (0x10000000000010000000000000, 0x200000000000000000001c9e08580000000000000000000) :=
(br 110
(k 5 17 0xd91ae32c368790a92442a48d1562542dc7692e21c748e11b62e4738e5)
closed_52_58)

set_option maxHeartbeats 8000000 in
private theorem closed_52_60 : ClosedState 52 238 (0x10000000000010000000000000, 0x200000000000000000001c9e08500000000000000000000) :=
(br 79
(k 6 18 0xdf1c23b424c538e7196174a91b621c3b47389b2c41c26f95a15a518d70e713629c458871b635c768dd2e419624c368d71226f98a0590ae24c549be618ab0eb17226c7689718639cb505f11e2a46e8eb1ce38ce5)
closed_52_59)

set_option maxHeartbeats 8000000 in
private theorem closed_52_61 : ClosedState 52 238 (0x10000000000010000000000000, 0x200000000000000000001c9e08400000000000000000000) :=
(br 80
(k 7 16 0xdf0e51ba548c31aa3b409d2a4df29c4486185f0de39c6a8ed14e6283745c8e91c2154df2dc18a3a4df2b418a2dc538d51ba6f8e510639cb10539da38c658951b61cc5b8b11ca314d30e51a6558d70e51062544b8b91ce2dc568db1ae2c49f)
closed_52_60)

set_option maxHeartbeats 8000000 in
private theorem closed_52_62 : ClosedState 52 238 (0x10000000000010000000000000, 0x200000000000000000001c9e08000000000000000000000) :=
(br 82
(k 8 26 0x6f8dd12223c7486f8cb126144970e30ee2247493a1be5c8eb0e51721742785f10626c4e81b1b2254118eb1d238c6a9461ca39c748970be1646a96a1721c44589b16a354478931b65586f8b535c22c4d8e70d62e4468c31ba1be4786b8df24435c618e31b61bc9d1aa2acc5024c8b0ee1b45a8db37c37ce527c36c5c8e30d62546a8911863a4738c529c1b66f8a311a314478e91ce3546195a0e31965388f1ca25c6f87b34c1726f8e714e12c4486318a374488ab1ae24c6a8db1d230ca1)
closed_52_61)

set_option maxHeartbeats 8000000 in
private theorem closed_52_63 : ClosedState 52 238 (0x10000000000010000000000000, 0x200000000000000000001c9e00000000000000000000000) :=
(br 87
(k 7 27 0x14209b24c6e8a11d27686b1563ac588368931da3545598a2443b44880b0c21ac3b87312621c508b91561b48b0c52a41726f8dd10e2845593e1ca0fcc30729da3ac4583ac368ed3a46a98a27c5491a0b937c748d51565a8314df16e18c2185f09e1ec4e89f0da30c3b8911aa518d309f07e1cc458b118a6b8758e51ae52834ced1523a4a705488d11216c539be3a4ad04e9be35c3d89f076284408b109f2a46987310e2ac5c8c31ba6d8d9)
closed_52_62)

set_option maxHeartbeats 8000000 in
private theorem closed_52_64 : ClosedState 52 238 (0x10000000000010000000000000, 0x200000000000000000001c1e00000000000000000000000) :=
(br 99
(k 7 19 0x14236c4a8e31d21c434c6d95e1d238c5282d0e62bc418b129c1aa274e915238c3a4a712a2944b91a1ae4f834ce71d2234398a51c629c5789f2b4162748e712a2b4558eb13e5a835c851262843988b12e1d4468eb1d26f82b4e31122bc4e89314e3ac6d8df26c1d238c4e8eb1b626c8512627c3a44a8e52843a45689b1864685695e5c8438d712a2ac618e73641862e4df1aa2bc728871566e8e1)
closed_52_63)

set_option maxHeartbeats 8000000 in
private theorem closed_52_65 : ClosedState 52 238 (0x10000000000010000000000000, 0x20000000000000000000141e00000000000000000000000) :=
(br 103
(k 7 24 0xcb1b22241c66592e0cb18a6f9260b734ca11b62e44f8e70ad1be36c6c86b08a254378e131c748e50d91a6394628c72ac394698b71b2588d7087162364728e916e39c628ab1ae51836c749be3943a47292631c5585694634c6b8d92bc39c7286513e2dc6f8730b22ac378b10b1054418c515e2e4718c71a62346b8ed2d434c4b8db0aa32c628dd13a254728ab0e51625186e9521be578b51ae3a4a5)
closed_52_64)

set_option maxHeartbeats 8000000 in
private theorem closed_52_66 : ClosedState 52 238 (0x80000000000010000000000000, 0x20000000000000000001951e51000000000000000000000) :=
(br 79
(k 5 13 0x9b3acb90e91c2638e7156214598ed1ca28c1726f8e11c6394c50e510a39c628a115e31ca5)
(k 8 23 0xc71d2374708698e51ba264b712e18a2ac698e1274758394758c51ba5b8e71d20d32b4c71aa22ca10768993146a9461a61ac4789d1ce28c7284a8a33ac6a8e929434c3941b88d1364489d0e714a5186a942204709661aa18c3c8a31ca1a63946a8792841787189b2547586a8e131415a698e52cc314758e12743ac4e8d52943a46a98e13a2ac3f8b718e2143988b1aa1c23d8a51463ac9909915618c4589511a184728831022941c24496e1e47592e578698df1d22cc728c70e71562746e8af0f63849903595a254a10e525c758748ed1aa5198611a3a4568710ee30c4d8759561fc6e83a98a1be1d2528e10fe1bc6e8f22846a8708e9204354708ad2bc3a4618a51363845698e0af3ac709b63b4599720ed2b4358e714636c6e8568c31b6728e11a63ac870eb1be2ac37ce71c63b4628db1663941ca4e95a0a1116728df2946a86f8e31662ac758d528ccb))

set_option maxHeartbeats 8000000 in
private theorem closed_52_67 : ClosedState 52 238 (0x80000000000010000000000000, 0x20000000000000000001951e50000000000000000000000) :=
(br 84
(k 6 15 0x7086a8b71c6698df0e12ac6e8e50508d53b44c8df17238c4b9861da3747298a1ca2cca50619ca0ce1ec7192a25c4c8b711e294cb1d61c6314428ed1ca2949f0e51962cc508b712e354a3)
closed_52_66)

set_option maxHeartbeats 8000000 in
private theorem closed_52_68 : ClosedState 52 238 (0x80000000000010000000000000, 0x20000000000000000001951e40000000000000000000000) :=
(br 88
(k 7 20 0x284a53a46a87716636c628428b31ce2ace50319ca34c628ab1c21fc34c8714a1e4af0c515e2944b8db132384c70559ca2bc708d3274384b906989b3a4eb0568c515e34c268871843187713a384384950708c25989b1ba618758c50e91d65086d95e2ac6189d1aa5181164e8953accb0c51c21c2758b327c314438750f623c4d8cb1d631c4f89714630ca9)
closed_52_67)

set_option maxHeartbeats 8000000 in
private theorem closed_52_69 : ClosedState 52 238 (0x80000000000010000000000000, 0x20000000000000000001951e00000000000000000000000) :=
(br 90
(k 7 22 0xd31ba2bc619c62646a88718e3942cc718dd2a4354769721c63b4eb09915a1e4378e718e1f4598af1ba18e6a8b90fe0ed2b44a8a32a47294218615c3d8c51aa3b4738dd0e51d622c558751ba4c8339462e4cb04c99628c408890de234768a918e2b43b4b915e374970a3196374a50eb1c6254458a30eb196628df14a5b8618eb1664f8638c515e30c32ca512e28c4f89d16e34cb1)
closed_52_68)

set_option maxHeartbeats 8000000 in
private theorem closed_52_70 : ClosedState 52 238 (0x80000000000010000000000000, 0x20000000000000000001151e00000000000000000000000) :=
(br 107
(k 5 14 0xc51862cc4e8ad1d2374428729622e46a87286a8e92c4af0589961bc468af1aa274568b31da5a8e1)
closed_52_69)

set_option maxHeartbeats 8000000 in
private theorem closed_52_71 : ClosedState 52 238 (0x80000000000010000000000000, 0x20000000000000000000151e00000000000000000000000) :=
(br 108
(k 7 29 0x2cc5c8b132c6a8618b31ae2548b0e60b52544e8de1163c8850d63741ae588c31ba478394cb1fc6f85a9061063945892e09532c6f86b9523945a93e1da35c6e8eb2342cc990d716a274468971be354769460be1444188b0ca2cc3589f0ae2d44c89d11a28c759560f22e45888d1563946f95a186354479121d6394588ed1665b8234ad16a6985c88d12a6d8558991721ac588db1c2638e7)
closed_52_70)

set_option maxHeartbeats 8000000 in
private theorem closed_52_72 : ClosedState 52 238 (0x20000000000010000000000000, 0x200000000000000000101d1f85080000000000000000000) :=
(br 88
(k 7 23 0x7f364768930d92ac2f86f1121b23b4910ed37c1b2338791a65386c9861ce1dc6f8790ea1ce448730b216c4a8830de3642d4c31324587689d0ee1d4438891ae478758d712234cb30df1a62cc6a98a06d1ae3384787518a37c5086f22c18a369a62cc6a8558d514234c9d31c3143787318e2cc4e8d51b22aca30d91863744a88f0df1ba23c911262cc628d308f2743145098e28ca50df1da20c518a1186374db)
(k 8 24 0x72897166618db14e2646b8c70438d31ae558eb16631c3a47711239c6d9ba3b418e758e50de3b46c8758f2204699aa0a31322346c85f1aa38c4795622c6b8e70e70b628ca70d91464886e8a31a6598df1da6283b4639323ac6a8d91ba15c09b3a4728771ae4c8d51b44a84d8750e61043d87398e34c3b4d50ee1ac4489524c13a3ace51ae2cc6a8dd30c1ce728b31ba364368831ae408618771ae17c498ed3143943889d0be1ca7387489a18e62895102468698dd1663ac418d91f43743f85712619c408d30fa1d46a8d72ac20c3f8630ea1f46e8ab37c314558e7166354a30df126354a72d434c37c910ee26c718e70912ac3c823ce930c30c7688f39435c3d8e91263745396a0c3394538df25c34c729aa11e3146f8790ea39c5389b12634c9d0479ca364698d518a1bc499660913146a8e51662744c8ed16a25c6998e18624c268791321d46989d1ce2d4598d528ca5))

set_option maxHeartbeats 8000000 in
private theorem closed_52_73 : ClosedState 52 238 (0x20000000000010000000000000, 0x200000000000000000101d1f05080000000000000000000) :=
(br 91
(k 6 18 0x394d51da39c244458a12d44d8738a116a538748e71425588f1ba13a23c5589314e2843787b1663b46a8dd3147182d4e51d64a8698dd0d62545a94a0d33a4738ed18a58899)
closed_52_72)

set_option maxHeartbeats 8000000 in
private theorem closed_52_74 : ClosedState 52 238 (0x20000000000010000000000000, 0x200000000000000000101d1f05000000000000000000000) :=
(br 79
(k 7 26 0x3645086c85312620c0287710e244328950de314768d72c4718db0eb2dc37c759862cc3ac528df0dd16e588db0df30c9d06285617c3c8d71ce284ab0e31da2dc990eb1ae1ce2846b9621d235c7395638c38c6c94a638558e31d61e4739461da31c97)
closed_52_73)

set_option maxHeartbeats 8000000 in
private theorem closed_52_75 : ClosedState 52 238 (0x20000000000010000000000000, 0x200000000000000000101d1f04000000000000000000000) :=
(br 84
(k 7 26 0x4e8a2728d5142618751c611a17c3b87909e274ab0da23c2443ace52dc13a618eb1b24c86a94e1d63e8728d51d6364538952d4394d30d51ce2d43d8930ea34c6189d29438c278910da2846a94626c30c358a114e2dcdb0e71aa1bc3f88f1a63646d8c316e58839cab0da1744a8a116a2c4598d31aa29cc50eb0fe1ac6d89b142364718b50e7234c70629621ac5189114a30c468db12e2843c87f16e4f8d7)
closed_52_74)

set_option maxHeartbeats 8000000 in
private theorem closed_52_76 : ClosedState 52 238 (0x20000000000010000000000000, 0x200000000000000000101d1f00000000000000000000000) :=
(br 86
(k 7 27 0xed1262d46e9a61da3c86993a1b4408a71c620c6d82d4ab13a0dc2c84f0e2264328811c63b42087f0e612ce50559ca2cca50db1c63747398e0686c8b50db2cc508e514a354a303a8e31ba31c0d0ab28c9507289d0f21ec288a718e314e71b61cc7189b1b2548768e72c410e26c538dd1ce24c0d0a11ca5185b35c099034518db1ae1dc378a5156729861b22749f)
closed_52_75)

set_option maxHeartbeats 8000000 in
private theorem closed_52_77 : ClosedState 52 238 (0x20000000000010000000000000, 0x200000000000000000101d1e00000000000000000000000) :=
(br 92
(k 8 29 0x6b8b310e1ac2286f98a36c738628a10ce20c478870361ac3f8db1ce5182f88b18a448738c51d43147386f9460e4618da18a234768a316636cc70c71b61ac628a31ce224364b306730c9d09f18a36c6b8ed2643ac6c8c70de3149b06c9da39c39c7693a1da748992941be4586712a3b4508e738c38c4e8738ed3ac599261be1d25288f136234358670ed39c3f8c31121d649876946264364b325c08b12e769d235c598c310617c6f8e70ce5a8718e718a1f44b8b31b21646d8a318e26c4788b1ae54838cdf18a5586c8eb2dc6a818e3c89d18625ced1c639cad)
closed_52_76)

set_option maxHeartbeats 8000000 in
private theorem closed_52_78 : ClosedState 52 238 (0x20000000000010000000000000, 0x200000000000000000001d1e00000000000000000000000) :=
(br 112
(k 6 22 0x768910de1d43687311e2346a8354b3172758db05c9b23ac6a9461b24c86192e39c6f86d8e71ae3546e9560d9274ad0769d65b8d30df14e1fc3c89d1222b46d8b70e727c4c8d31ae548e9)
closed_52_77)

set_option maxHeartbeats 8000000 in
private theorem closed_52_79 : ClosedState 52 238 (0x8000000000010000000000000, 0x200000000000000000505f1e00100000000000000000000) :=
(br 98
(k 6 14 0xdf1c63a42e8b30e9244538a909f1c61546c8a91662ac990a314e2544d8d71ba468578b91ae47839cdf1c6264698a71665282389f1b629c4d88f14a234518d31ae2bcad0558b30fa738af1ae2b45489914e36cb1)
(k 8 32 0x228870b20bc218571be38c991ae2042e46e87106a1642e8751da34c6b93615a3a46b96612c4786c94625c0ed1a6568a31ae4d91a0c311a2043795a1f44b8d70db1865c92a0e935c6e9261ba2cc5188d1361c6618d32743a4698e31b2358749d60e31865686994635c468eb2a43b435c619d225c758d92440dd19cb913a2145485c8c31ae568971061b2374af0d928c9f06c95e19c6d8971a6274758932941b23a46b8d32b42283a4d913a4c8af1462cc498a51523acab0a30fa1d4578ab0e91b25c86995a1da34c9d13e2246d85694a1d66f9621be2643d8e30e23a4488d714a27c358b11563acb50748f619c2b4748932444489b0ea2ac3f8a513e37c6e8db1d61563ac598831b62a4b139c3a41d23ace70f616c378990fa1dc438a316634c3989f02a2e45396226c1c67496a244558af1b635c8b))

set_option maxHeartbeats 8000000 in
private theorem closed_52_80 : ClosedState 52 238 (0x8000000000010000000000000, 0x200000000000000000505f1e00000000000000000000000) :=
(br 80
(k 7 21 0x1f4599ce35c4e87714626469838c4c8d30ea2cce91be5a89b0e916a17c3f84b11626c578a32e43a4a70c314e2947188927c3a46f88b0fe0f44e88718646827ce92441021344f8c31ae7495a2ac34cdd0a315e1c65689114e6285c8d71d6374a9)
closed_52_79)

set_option maxHeartbeats 8000000 in
private theorem closed_52_81 : ClosedState 52 238 (0x8000000000010000000000000, 0x200000000000000000501f1e00000000000000000000000) :=
(br 106
(k 7 18 0x14e2c49d0dd1d4468630d3186598830b311a1bc398df1da374990b12bc2648f0319d23ac358b111e164910db294568619b215e2044485d13237c6e8d71b6364c50d715a548588df14e0fa2c4b312e294568758b12ac30c9d0931d6488c5152374a1)
closed_52_80)

set_option maxHeartbeats 8000000 in
private theorem closed_52_82 : ClosedState 52 238 (0x8000000000010000000000000, 0x200000000000000000101f1e00000000000000000000000) :=
(br 114
(k 6 17 0x1fc468dd1323b45989b0618dd1ae3b4ad24438c6191611a528ab0991c6628e704c89b38c518930fe2746e8e7156508738b313236c4e89114a35c7696216223c3e8ed14a6a8eb)
closed_52_81)

set_option maxHeartbeats 8000000 in
private theorem closed_52_83 : ClosedState 52 238 (0x8000000000010000000000000, 0x200000000000000000001f1e00000000000000000000000) :=
(br 112
(k 0 0 0x0)
closed_52_82)

set_option maxHeartbeats 8000000 in
private theorem closed_52_84 : ClosedState 52 238 (0x4000000000010000000000000, 0x200000000000000004c01f9e05180000000000000000000) :=
(br 111
(k 6 16 0x5b9b236c698850c31b634c6a9621d63545b8fe1ae1946a91214a2bc4183f0ca36c378d720438836ca51022dc930dd1aa2bc8f09310a364990d51865c86b8991725a8e9)
(k 8 22 0x3842e4d728c408d504a96e3746d9661c628c6d8d511235cab0b710e36c518d708b1aa5c8e20e112a5b8d71ba3a86e9060d7364990eb26c1ba7592608b3ac1d66a88d0c22242e86b10238c518d73644c91e1d61c26c8810ca2ac2ac278db166618d711e3746a82dc6d9b21dc9d29c08f3a44a85f0ca20c718591ae2646d82dce911e1842b86507a2cc2c8991b62746b94e6c83a4eb24ca506b8d508922c3e86a92a214384b31021aa529d6364af0a30a32344987d1b63a45283ace91462cc6a94e1d2364af34c2944488f09d30c3745788106614e2ccc30ea186478891c2748598c3264384278951361bc4188d2dc34c5b8d91c235c6d9aa48830c6995e35c6e82bceb2041d25792a2cc3785d11e2ac1a65786f11e4289916e36cb10709d22ac364b71020a73a45b9221d66b86b9321d65886c8e938cb5))

set_option maxHeartbeats 8000000 in
private theorem closed_52_85 : ClosedState 52 238 (0x4000000000010000000000000, 0x200000000000000000c01f9e05180000000000000000000) :=
(br 118
(k 5 14 0x37c9315e2245989110a3545b86d91a204718698e31725a8e1)
closed_52_84)

set_option maxHeartbeats 8000000 in
private theorem closed_52_86 : ClosedState 52 238 (0x4000000000010000000000000, 0x200000000000000000c01f9e05100000000000000000000) :=
(br 79
(k 5 9 0x186518e90e21d2598b71726c8618dd1261c44d8ed1623a4df)
closed_52_85)

set_option maxHeartbeats 8000000 in
private theorem closed_52_87 : ClosedState 52 238 (0x4000000000010000000000000, 0x200000000000000000c01f9e05000000000000000000000) :=
(br 80
(k 7 19 0xe13ac6f8db1aa3b43b46d8d51ba5b85c88d0c60f44588f1da36c6d0e11aa18c9d1362941ba759561d61d45888f08e20c528af1561be489861ae12c3f8b91161d44c86f10e20c4d8ed1ba5a8a70a51b62ac759a61d67189f)
closed_52_86)

set_option maxHeartbeats 8000000 in
private theorem closed_52_88 : ClosedState 52 238 (0x4000000000010000000000000, 0x200000000000000000c01f9e04000000000000000000000) :=
(br 84
(k 6 14 0xa30df2e47186f8eb1140b91e4df30c4e8ab1aa1ba34c6d88714e3b4a10ed1be578698b315638cb50df18629c6d9b20e330c378a110229c578871624f8d7)
closed_52_87)

set_option maxHeartbeats 8000000 in
private theorem closed_52_89 : ClosedState 52 238 (0x4000000000010000000000000, 0x200000000000000000c01f9e00000000000000000000000) :=
(br 86
(k 5 16 0xdf16a2cc5b89f10219c3a4af0d72746a88711e38c708748df0fa2445a8d33643646f8d71b630ca9)
closed_52_88)

set_option maxHeartbeats 8000000 in
private theorem closed_52_90 : ClosedState 52 238 (0x4000000000010000000000000, 0x200000000000000000801f9e00000000000000000000000) :=
(br 114
(k 7 25 0x2149b0e123438ca30e122c2146c88b0ba36c1f88d1ba2ac950d91c24f87095e1c236c750e22a46f86d89d1c22e4990e322438cad0b91323648f1da1be36c619220e328c568911ba2645a8af1162246f8ed284214458430ca3b4448769462b45488f156588eb)
closed_52_89)

set_option maxHeartbeats 8000000 in
private theorem closed_52_91 : ClosedState 52 238 (0x4000000000010000000000000, 0x200000000000000000001f9e00000000000000000000000) :=
(br 115
(k 6 19 0x5887514222c758a511e35c3945c8e11ae3ac9b14e3543acb30d515a5585996a1aa2645a89311e2e48d13e3a4718ed)
closed_52_90)

set_option maxHeartbeats 8000000 in
private theorem closed_52_92 : ClosedState 52 238 (0x10000000000000, 0x20000000000000000000ffde00000000000000000000000) :=
(br 97
(k 8 28 0x10a24c739c63b47588d11e1d43c8dd1b65c87289f1163b44087b1663ac3f93a0a512a36cdd2bc538911461465581fc598ed394759c205b8fa26c4f89d1da7290e3a437c4f8a510621c5389115e3a4a102d873122728df0e126437cdb0f6294508e90df2bc36c7387b1122bc529460b31127290e23c5395a1be36c4886e92a1dc508891063a45385c8e925c294408e928c5587095e21c2e47491658815e728eb38c6e8728f227c37c308eb24c468749c21be568498e11665c8228ad0f61c44089d15627c498b90e611c468e12543a4709da1da2645689716e27c5994228c5887590e22cb509d1d629476839c769c636cb90769be5a86f8db24437c9b0a116a4f8a30739be5585995e1361dc4c88316a1ecad14e2c4a90528b50c61ec388ab1023b8470be39417c1588b14625c358570a21649b08127c2c46f92a24437c8d10e2a46d8748b910e36ca71661ba478729c239cd9)
(k 6 16 0x6e9be36c5b8758df1ba1fca50dd1c23e85b8dd1d44386f8dd2243a43b8b11ba4088d0e11d24a87488d3b45a85b88316a598e7))

set_option maxHeartbeats 8000000 in
private theorem closed_52_93 : ClosedState 52 238 (0x10000000000000, 0x200000000000000000007fde00000000000000000000000) :=
(br 107
(k 7 21 0xe90589ca3ac4a88113e294a3166146398518c60eb14a518fe2343947587b1d2234378f20a31c22ace52b46e83843f8db28c718ab11e2bc3c86f12a204468dd2141d6508852d427c3d8e90e6224d90df1720713944787b1222ac538db0ee3b46f8e928c122294559ca37c6e8e914e2ccad1420748fa6c8850e62ac508df1c25a86c962618e7)
closed_52_92)

set_option maxHeartbeats 8000000 in
private theorem closed_52_94 : ClosedState 52 238 (0x10000000000000, 0x200000000000000000003fde00000000000000000000000) :=
(br 106
(k 8 17 0x38c7487714e558d703788b38c6b89914e3b4af0f215629c6b95239c6d8b31b21ce394758768ad1064887292a29c3ac438e112236c729160ed284469521ce38cb90e515a374768e30a92e4930eb0ea20c398db1721c6548a52ac38c758d92bcb70a713221c448eb0e314e2c4759561ca5b82bc749ca568d90eb2cc2c4d72d41da758df12e36c6c8dd12a1da2546d94a1b64c86c8ed14a4e86f8eb1262744c8d92bc1d27594e12a2842c8598ea19c188d917229c5a85d1ae548548b90ba29c529562b4c3)
closed_52_93)

set_option maxHeartbeats 8000000 in
private theorem closed_52_95 : ClosedState 52 238 (0x10000000000000, 0x200000000000000000001fde00000000000000000000000) :=
(br 105
(k 8 22 0xd51d237c6e8354e91d6384508df30c7681b64a9aa374558578ce1fc4886e94a204b31ae16629c7489114a738374b710226c6d8d71ce3b4619521c22dc468971ae1aa2243c8811c22bc6b8dd2cc3b4709461f42dc709521be384a10953a4ad0b30b32b4548a10fa294769620e32bc458b70ce09538c9310e0e32bc5b91a2ac21c6a8d72a43647d1361ae354a30ab1aa538769623a43a46e8ed294244548ed10e3a46b9ce0e339c708a71aa1d46e96615a28c708b716229c749425a8e5)
closed_52_94)

set_option maxHeartbeats 8000000 in
private theorem closed_52 : ClosedState 52 238 (0x10000000000000, 0x20000000000000000000000000000000000000000000000) :=
(br 93
(br 110
(k 0 0 0x0)
(br 104
closed_52_0
(br 102
(k 8 29 0x5b8891b639c6b87f1a62642245b94a1263a45e8d50ed1b64b84d13a2944c8710d61d45895e06f3a46d8bd16239c9f09313227c3047489f2943a4bd1b61cc5884c9465085989f15e234a70b71d63544f8db30c1d22645e8a71aa25c6b8db274c70ed14e06c398a30da3ac588a513e186428bd11236cc90448610a224c5986314630c3a4a12745789908d1262945e8c31922dc738a734c9516a08f1667495a1d61c4638e91ae1843f8af16a5c8468d51ce1b43b8b71320e92746093e2545699614e28c3688d1962645885b95a2d4e10708ad1222cce91122644a8b514e1d235ca117227c384c92fc718d9)
(br 101
(k 8 26 0x16a31c398a72643b48d1be2041d25a89511e1243086d11a35c6f8eb24c7287686f1b21dc468571261ce5c8970e731c5194a12a6a83b4c70ed2645f8a71d6354478d32743ac3588f0fa2646b8a11b25481e44b8c71362d46c9da354438e317e2e44e95a18e2543987716622c318711be354548d31120c739c6a96a1ce528769461aa5f8d904e8c73b4ad2c43b43f88d1be1ac538a11c62b42b4d50d525c3acbf0de23c749221b23a4718eb12a3b45088f0e72c434c738d5294548992dc274738df11a3a4e10759622846f88f0d931c5b8a71223843645c8b714a5493e1da2b44989f0a91c23b49d11a1ae2b42e8a911a24c488d312e2fc3b94a09d39c6c89f17e588df3043944386b14e38c6c8d505a384698e916e13a37cb50d52e4c9)
closed_52_6))))
(br 94
(br 104
(k 8 30 0x409be354748d9192314718dd0c912a3143a8711ba5f8488dd0e65b86a9661b24386f8e109117e508370fa1cc598870961647491e1d66788513e36c2dc6488f142384678c526c22c3f8871d61043987192a324448db13627c5b8d919e1f4af06c96e314398af19e36c3a48513e5283c8871aa214398b311e36c3acaf1ba314448e729c36c4d8cf1921843b8d71be2ac1dc438cf11e2bc7914e1fc1fca11aa27c7495a15a1846a8871c235c678d91662ac2dc9b0951445f8558da12a1d46c88711a35c568f223c4f8a51ba39cb90df1b22cc568d514e1ae5787916e3742346e8cf244628e713e4c82c87515a2842bce113226c598cf1ae1fc6c8dd1d21d233cb510e27c739623b437c748e33342b4748d519e1cc6698614a33c6b8e70f21f4538e915626c478758e914a2ac5993e1a6364ad1be334c1)
(br 96
closed_52_9
(br 100
(k 8 32 0xe31da2841e85511237c738dd1723942a46d1d236c3a4728c510e2e46c95e3ac36c768cf142384448e31ce2fc6c8b726c38c748eb1b61be5f8ed1ca3846993a11618c378850f6224728dd1b63a4718b9142364a50739361ec288a10ee154228890da2144e8df1163a4758759721d2528e50eb2fc6e92e13633c458b71b24a86d99a15a4f8738eb18a1d23147594a19a3acbf0e925c38c4e9361c64385f9721d2334af09519e6c86c8e72b4a307396e37c3885b98a29437c8913e394578718e51b2314448250f21ecbf19a374679221a63ac6f89d1b238c37c8b19a2446d8e51c2374c705b9b23ac364af12e27c478a11a61ba0fc9118e558718ed1d26b822c6c9c226c2586b1422546285f0da23c2fca318e35c558db0fa27c528e91ce334a707196e2bc768d31023ac558e118e37c3a4a71ae16e4f87199e394b5)
(br 102
(k 7 23 0x1aa18e508631be2246c88f1ca2d47486d96e3842e47495e162224678911c2354258db30c33c6a8e70e623c6c8c71be38439c6d9862645792a1423a4488eb27c1e43389d15e354708610d53ac5a89f16e5387689f11a30c5a8af19e5986c9ae38c3ac598811723a45b8e11c65f8768cf17e3a4378a911e2846385b93e38c538b51ae2bc6f94a1da3845f8cf08f096738a51ae394d3)
(br 103
(k 8 23 0x598ad1a61b6578598e30f634c790d91a6518a11d20e325439c418db28c438ed1b27586f88f14630c7387594234c6c84b1da3746a98e10a3ac378b91662bc4a88916e4d8698a11d21e436c749461c4598dd0dd1b6578b72942b44d8d309a284364a30e918634ca50e92dc364ed1ba1a612c768dd1b26392e14239c6389710e30c4c8c514a1d2518d91da2cc6993a1a6314578dd1b626c438628ad28c364b31861d23ac9d1125886c8eb1362245c8c52fc2fc6c8c311628c5b8630e22045084b0ce2c4578d51ba38ca90a318e2dc698d510e2044b8d915e30c598dd1da5a8d706c95a1ec3189b1da12c2a4618e91da518a516a3149f)
(br 99
(k 7 27 0x1ce3d8db18a698448991223647198621c5c8851ca37438c8d0718811ca568d611a3944a8811b22e44b0738e328c8b0619c63947393e1a62243588b1ca2e42587f0e72744a8dd28428c5489f0f6214578d91a6588a7030cad39cab0d31566b8eb05c9863143d8a50b139c758ad0b11ae558a71da6f83b4b108218c3588714612c4f8ab1323744892e1a630c568db1ca364d50df1aa29c4f88318635c7689b1c65a8e1)
closed_52_17))))))
(br 95
(br 104
(k 8 25 0x2943a4c10f22cc6282cc528d324c9116a0e132ca919e3646e8458a939c4f8132609ce364eb07398234c5889f0f21d4238e110e1965a85b8931a6134458e119e488739523544d8d718a50832cdf1a62045a8db1ba39c528eb1aa4a86e8eb0c62344a8c50ce34c6d8cb1aa1d66f8b10dd1ce314a929c32c608dd1ce35c4989913e294b9065899364ed0d718a3845a87097221c24cd51da364af0cb1b23b4408c118a2cc368891421964a8b915e3846f8d73343ac588dd1722844f8ed19633cc9)
(br 100
(k 8 27 0x659ca3ac6c8559161b43ac8f0cf13e468738cf26c568758e52c4498b90b71523b43d8ad0da24c5c8851b63ac9705b8fa3847289f15236c588eb1166082b4d910a24c728cb0963046d8438cf2344d8b92742ac6d89b1d6144a50db1c224c728b915a23cdf0559ca3ac6f8b713a1dc6c8871ce3746792208b1c6728b711237c548d906f1366786f93a13a5c8ad28c37c548e11122e4498ab0e3304488a312a39c4f94e1be2b4518e119e39c33ca914a2c4384738dd19e488a710e6286d8a906591a2a4558c113e2c4708c53944d8ad1da2dca10c11be314558db0f639c568b91ba254d50eb1be364508b135c0b91643e88f37c6a8ab18221c6b8eb1462b46c95e1c22b45287091a37c548728ed284384a715e3546b8dd1b238ccd)
(br 102
(k 8 28 0x33c728911c218c468eb0ea1a64e87111235c4c82d9da1ba34c678510822cc7682dc529d2384810408913a48f1ae394c505b9d634c2b49910e394468a31aa2bc950699da3946787492628c4389d1323043883b4e91c24686a92a244578d70a33144794219e2843b4930fe224b50ad1823747288f1ae2dca90e137c354768d314a314608a911a374a7054946394679720f637c758751d228c608ad172374cb0628b311a304438510c620c3d899142748cb0aa2a4518eb16a29c7693e0dd3ac6f8d51da6c8e3)
closed_52_25)))
(br 96
(br 111
(k 0 0 0x0)
(br 104
(k 8 28 0x11e6b8e911a354598930a12dc718eb0d718e3c8739ba1ae1ba5388f0d731c599220b3394768b905624c3e8c70d639c718eb2641d2418570a2244628e516e24c4d88d0e728429c5b8592d4768739723ac126749661ce4c8c727c2d44d86d0de1f4638a51ba3545c9561aa16e5a86d11e1f4628d914a35caf0eb1ba2bc6b8d336c394758b51aa36c718e90e91c6508d90eb2accf0db16e2945c88f1561ec5787298a39c39ca71a631c6b95218e23c7286c99e27c6b8728ed1ae3145a9422bc374719661da548579b6568538d714a244768599b61f4578991c6314cd0cf15639c6388f0ca13c4486393e1ca498b31ba34c66827c669ce5487194e36ccb)
(br 102
(k 8 30 0x4798a10c298751ce3245c8ed1aa3a41b6498811d21143d8d515234c7696635c24c5c8e90a216c4686b1aa324598cf28c24c728370f216c428eb1aa35c83076966324518d50e214c708e919e2e47392e1aa3b46b8b328433c4b87394620c5c95a1121c42d82f0be11c3086f0d61d4438dd16e2e4628830db0ea194358dd2cc5888f1aa28c6b95e0ed2cc478a119239c6b86d8d72343b49d0d62b46a8e11d23746792216e2245c8430d625c578d71ca3ac384cf2641ca7685716223c628a11922b46787295239c4c93e1123547589f1261a6628739222644b8b915a374578d7166538518d70de324568e91a618a5b8991aa29ca51c612623c5087393e274468eb0e7142374911c21c24b8a714a38ccb)
(br 103
(k 8 26 0x4b0c61bc438e311e2dc548e50db1c64b8ab0a528c708728db1c264821cd30fa394638ab03290e394c90e31bc34c1ec9b08215c548550a623c458c70de4b8648e51d2528768c92dca10ad13628c6d8e90ed1d221c728650fe1dc7594222c394c52243844b8db1d22843b4a50e13145193e11238436c7095a3145295e0e12145786f0e127c7588713a2dcb10e318a31c4389d11225c4789f15e3b4708b12643b43c88b0de2644f8e51d63142a8ab0a62945896a0ed27c3588712e12c4288f1522b4408ab1322245a8b715e384b90768b9284708c90e127c324a51d61d626c9d0e12ac5a8b132c22c378b51461d25287109b0de1dc2a8e11124686291e2e44e8c908b21cd704f9c22345a8a31b63245b87098e34c5589936435cd5)
(br 101
(k 8 27 0x28431c728eb1ae2845688d1b6518b30d71660cc6f1c21c2314718e72e43b4718eb1222cc5a8e722c384738b9116478418eb18a374479020b518a31ce71423ac6e8e116636c930ad1023ac5a8d71ba4d8708c51262b44d8b504998e3b45c8e11327383f9023ac6993a1b63142b8c71462643788f1362745c8e12ac1ca2d44c9ce3844789d1722844d85c9c622c6d92e1ce1ae5185712e3845984f1222ac4e8c50c509e21c4889d204568eb0db24c4d8a127c0fe244518eb39c6e86e95625c5a94e08b13e31c4e8c539c718a11b63ac4d8d72a439c6b8ab1ba14e6289309d15a3b49f1660c539c698d731c2747691e36c3146b9525886b8dd0d71ca4784f13627435ca70e525c4f9921da18e4d8811221cc6987d0ed23c3b8970ed27c4986b9522ac35c4f9920e71b4638911421cc0686f0aa25ca716a09f39c7693a1da2d4698932c4a5)
closed_52_34)))))
(br 104
closed_52_46
(br 102
closed_52_55
(br 100
closed_52_65
(br 103
closed_52_71
(br 101
closed_52_78
(br 99
closed_52_83
(br 98
closed_52_91
closed_52_95)))))))))))
end Case52
namespace Case53
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 53 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 53 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 53 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 53 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 53 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_53_0 : ClosedState 53 238 (0x100000000020000000000000, 0x100000000000000000033e1a00000000000000000000000) :=
(br 107
(k 6 16 0x478ed3940c5274b711a14c418630de29c3387f1da75829c769d63947092e0c91623b4eb1ca384538b32bc214b5)
(k 8 29 0x728eb14209c2a8811da3a43ac39c338872bc448ed1c21d65b88d0df1ce2f4ad0bd08621c3e88913a3b4970eb26c748951c6294c906f96e1dc4889913e1da1dc7289b09a21448893112518e914a1d67188d3143ac38cc511a2b4a9039cc53ac6f83a4df3245288529c16e728df2ac0e7162629be3941da729920a33246e8530d21fc4389312a2847195e2a4b304e89b324588750e6234418eb15a1ec1a88111e1ca3249513e16e3741888d1623acc50e51363b4790791362743a88d1d63b4911c210a3745889113e1be629460e337c7588313e22c4d8a52842743a89f1022445088d10e324b30418790ca254518ad04a3b41d8431c6284df1ba384bd14e0573943c88f11a3144c8dd1c226c539560eb2141da6f9421be5586f04e9be5e88d12626c538ad2a4c30e11c62ac468931d604f9426f8a315a23c7087b156214c314a29cb5))

set_option maxHeartbeats 8000000 in
private theorem closed_53_1 : ClosedState 53 238 (0x100000000020000000000000, 0x100000000000000000023e1a00000000000000000000000) :=
(br 108
(k 7 21 0x7518a3845088317a3b43b4708a3106314df1d216235c2685d17a1d2528871522843e8751da598708a71423a4769261d21d2214b314639435c771d61d2528c525c1ba2f4df1ca3a4ab0c314e374759361d22145587f1da5a835cc31563b4890749be568e7)
closed_53_0)

set_option maxHeartbeats 8000000 in
private theorem closed_53_2 : ClosedState 53 238 (0x100000000020000000000000, 0x100000000000000000003e1a00000000000000000000000) :=
(br 109
(k 6 16 0x2f4708e72dc568a70eb1ca3c88d15616e748758d72a46186485e95e15e324770f229c8b0e713e3a4d90e51d22a4648e71ae628ed)
closed_53_1)

set_option maxHeartbeats 8000000 in
private theorem closed_53_3 : ClosedState 53 238 (0x100000000020000000000000, 0x100000000000000000002e1a00000000000000000000000) :=
(br 104
(k 7 25 0x718950c22043295e1d46c84a89936c468dd0c31163946d93e2c4394d70df0db2bc308b11ae478891ce1ca1ca4c8728df144468890ea30c6d8d72dc768648d91063847685e98639c5b8b128c1be758dd1ce2dc618758c315a518d71da5385b8e51ba3b46b9520a737c6c8c32ac16e28c648c31ae728d92cc38c6b8e510e24c7589f1b639cb5)
closed_53_2)

set_option maxHeartbeats 8000000 in
private theorem closed_53_4 : ClosedState 53 238 (0x100000000020000000000000, 0x100000000000000000000e1a00000000000000000000000) :=
(br 105
(k 8 26 0x2ac2d8eb09a374244739a20ba3746b97a0be408c90d1192264718ea1be1d43287f15a2f4758992c43ac3f881156374790b10ce224408df0e215c6b9461ae08939c6e9463245887392a1ce4b9660eb2f45685f0bd23c4b9161ba38c9b1b61621b6374bd15635cc30b11d61ce3acb704630c2dc7391e2644d87d1b62aca705e9d638c6b95219235c2f8a90ea23453899166374558e31b6628758e31623244b8a718a2047394a1ae39ce90e91ce6c8738d115636c718d71865a8e5)
closed_53_3)

set_option maxHeartbeats 8000000 in
private theorem closed_53_5 : ClosedState 53 238 (0x100000000020000000000000, 0x10000000000000000000061a00000000000000000000000) :=
(br 103
(k 8 25 0x10627c7484187d17a1625389b1a21d24f82108d12a6d8751ae758c90e11361d65e89905b9d63848b1ba1d63846e8e7162538a12bc37cb30df13e39c3a8d11d635c588a13642146f8e71022c43a49b0ba1fc3e8bd0c91d24b85894a1ce2f4ad112136578739663646e9a61b22543f8851a63746489714a35c4f9561ce3a4528d712e25429c4f916234388991422cc558e1192364930b71be1be578930df25c4f8e115636c6b89931434c498a514e1242a837136254558e11ba284688d730c7685688b15630c698d91da36cb5)
closed_53_4)

set_option maxHeartbeats 8000000 in
private theorem closed_53_6 : ClosedState 53 238 (0x100000000020000000000000, 0x10000000000000000000021a00000000000000000000000) :=
(br 102
(k 7 19 0x1be15e2cc6e8df28c37c8f1ca0ed24c469d23ac2bc499ae1ce0fc3e8e915e3142cc468b126c4488f1ae3acb70b707637c4188f0c2244738d11d64a8728d70ae1ec4c8a713e37c688d90ea2c4ab06f93e35c368e5093102374729661da37ca70e52ac3947692a648648b318a3746b8e51d2698394598691625b9b60eb2dc7489f0ea2d46c8df156678e3)
closed_53_5)

set_option maxHeartbeats 8000000 in
private theorem closed_53_7 : ClosedState 53 238 (0x200000000020000000000000, 0x100000000000000000046f1900000000000000000000000) :=
(br 108
(k 6 20 0x3511a0543289b29c228751c615a628b11da18a598870529d22b4b510618a3a4568a71da518618e131c6b8e7)
(k 8 30 0x22c4e87916e2d43b8951361945188d38c7097a0e12f43b89539410e18621ce50b228c4681938c7b06d0c21ec258a31c2394488d739c394a514e16e37c518251c630c3c88114e2b4a10d7136204548bd1c2758638df14223c4d85d0df2d4538e51c2768708b513a3ac5487b116244408a514e2b4990851ce37c2148f08511e2046188926c518950e731c264910e31ce394769421c65487394a1ce35cab314284384b71621c231ceb0d72f44c92e0c310213c3e8912843845092e3ac384bd14a2c49f0b11523b47287098a25c4f8a107098a4d891062859384508a91be38cad0df1ca25c3287f1d65e86f94e264af023c8d14e1c4ad0eb13a2041b83d0a61dc398c310e2bc6b88515623cbd1be2a4588e31da14a31c5485d11e35cc50b111e2246b8ed1c64b89f36c36c3888b18e1be5388d10e16239c991523b43b46d8a53144f9660c313e174438ad38c598eb0bd36c5289b1da384e9))

set_option maxHeartbeats 8000000 in
private theorem closed_53_8 : ClosedState 53 238 (0x200000000020000000000000, 0x100000000000000000046e1900000000000000000000000) :=
(br 100
(k 7 27 0xe513211c268db1d2142398870a11dc258690fa26c708eb1b21c25387489911a2dc4f8a70d236c9709b1421f47589713236c6c97a1be2344b8bd13629c6c8eb1c2638508a918a2645b8bd12e1f4ab0c51863b44c88315226c638a70fa4a8718ab1d24884d86511214c3d8851522344f8c72942dc7589113a2945e889136364af0e32c43a47288d15e31cb3)
closed_53_7)

set_option maxHeartbeats 8000000 in
private theorem closed_53_9 : ClosedState 53 238 (0x200000000020000000000000, 0x100000000000000000042e1900000000000000000000000) :=
(br 106
(k 7 20 0x5e8568d213e3e86d9660e236cc513215226c950961d65384284132422c9109114e1946b8c918a5785788d1ca36c5e8471ae1d6598d90fa4185a87f18a31c4d87912235c314e31b64b85785913211c628711b61b2618a90c53244286d96626c5a87598e5285e8af18a35cab0630ee11c628db14e2ac648c711626c4f87d14a25c3896e0ad3acb108b0ce12c538bd1223a4e7)
closed_53_8)

set_option maxHeartbeats 8000000 in
private theorem closed_53_10 : ClosedState 53 238 (0x200000000020000000000000, 0x10000000000000000004261900000000000000000000000) :=
(br 103
(k 7 25 0x738d71d62dc768731b623c208e915a16c39ca314212c3a4568e511e12c6b8ed30c30c748b11d61e46c8d71bc1da2cc6b9ca31c588eb17a1ce6a94a1ca3545b8890de35c5e8b11d631c769361da36c758c31be264478d927c21c6b8ad08d2f43acb70e91d64d92e1d61e46a8c31b2578394c30e635c6d84c94a1ae5786c92e1424f9561d63647688b11a1343889f1ce37c3c9c21da3842bc9b1622dcc9)
closed_53_9)

set_option maxHeartbeats 8000000 in
private theorem closed_53_11 : ClosedState 53 238 (0x200000000020000000000000, 0x10000000000000000004221900000000000000000000000) :=
(br 102
(k 6 21 0x8f11a29c3b44c8812dc3889714a2c44d8ab1ae3146d8749423849d0768e71ae5b8d514e254628a12bc1364e8af1aa29c629662d4718d9)
closed_53_10)

set_option maxHeartbeats 8000000 in
private theorem closed_53_12 : ClosedState 53 238 (0x200000000020000000000000, 0x10000000000000000004201900000000000000000000000) :=
(br 101
(k 8 30 0x7089d0a213c3987910235c384a70fe1bc4a8e50d92645189f1be1d2384911c63ac3846b9521ce35c39ca70ba21c4a86d0c50c62a49f0e728c598b52943ac4f89118e13e548a31c637c6b97a1d62a4488c712a29c6f85713e314718a32841ae068a31661ca628a11b238c5a95a18a2844889d1c62a46f89f1b25786f8eb0eb254748b70df2bc6c9921b22845a8bd14612a2949f0d92b4cf0af14a39c488568f21ce4187189125c638b51ca0793acbd1ae33cd50264e71c23a45093a2bc718d716a364cd)
closed_53_11)

set_option maxHeartbeats 8000000 in
private theorem closed_53_13 : ClosedState 53 238 (0x200000000020000000000000, 0x10000000000000000004200900000000000000000000000) :=
(br 96
(k 8 27 0xaf0e236ced23c408911ce3a44487d0cd1021cc2c89d10a1da7487f1223949b0af0fe22c4889d06a21c4b8751ce4f8a50114cd192768e502f9b6324a50fe26c5e89f16e1e4739421c6394950a111e204588bd28c3844d8871d22944a9520228993b4cd17a394a707710e1a44c88d0ea2545e8e51622a4719661c21dc3e8c910e38c6d8e73642844b8630fe26c3e8ab1d23645395a17a384588450a62943d8791663346d87396e28c6c9ae095264708bd14e1e4598811ca234768a111e364668c90a112a4f8a932c26c6b8708f21241f8bd12a1c44f8731322347687091e14a334388b717a23c5794232c3b46b8cd28c6c8ab15a6787384b1ca13e26cb70d71ce4b88114a29c548ab19e6a8df)
closed_53_12)

set_option maxHeartbeats 8000000 in
private theorem closed_53_14 : ClosedState 53 238 (0x400000000020000000000000, 0x10000000000000000008fa2b00000000000000000000000) :=
(br 89
(k 6 19 0x5b8418e5304394ad0f21ec3aca111639c1ca648eb25c3b4a31c61264e8739222ac5a81f49f15a6c8758e31b25888d)
(k 8 25 0xe939c3c8b50db0dd1da234e52dc2dc648c11122545a9360dd1827289b1d65683a43996e1fc4d8550922d47593e1ca718478ad1c621c468ed16a29c54821cad1521525289d14e394c90db25438ca10c13744b8718dd1022543e8971da498718c927c1f4549d6384c70e71d2394288991263ac14a728ad13e154759ba1ce3744586310224c7288f14e1c624c539421ba5689f0e62544698e2d4a30c91c225c4689f13624c548498db0c61cc548c91c2638e91c6558394768e33743d8729c21c2374830dd25c36c4c8a31363b4718c73ac4e8758610ca1ec5a88912a26c768c10fa2744c93e1b63acc90dd1c238cab2bc2bc7186e8a115a3b4748e71c238ceb0eb1da384c72c408f13a539b627c6e8ab1622044b87098e1ba769b21b224c4a86e8993043787d1161ec4e8a10d9394364eb0768e3304728630c21bc1f8eb1321ec499920c131c8d0569c632428c389821bc4c8e51d6738b50d938491))

set_option maxHeartbeats 8000000 in
private theorem closed_53_15 : ClosedState 53 238 (0x400000000020000000000000, 0x100000000000000000087a2b00000000000000000000000) :=
(br 107
(k 6 19 0x3a4448af0e91ba2cc448ed0c23247193e0a23643092e2441b2748e318e21c338af1da36c7293611638c638851022444b8b31ca36c8d1262ac3646e8ab18e24c598e32c40e522ce31d2184648dd1561f43195a2dc27ce7)
closed_53_14)

set_option maxHeartbeats 8000000 in
private theorem closed_53_16 : ClosedState 53 238 (0x400000000020000000000000, 0x100000000000000000007a2b00000000000000000000000) :=
(br 111
(k 5 16 0x758a1122384588b31323641062cc768653646b8a91462bc2088f1425587092a1c2738e9)
closed_53_15)

set_option maxHeartbeats 8000000 in
private theorem closed_53_17 : ClosedState 53 238 (0x400000000020000000000000, 0x100000000000000000007a2300000000000000000000000) :=
(br 95
(k 8 28 0xdf1d22344386d96e1b65a8748db2a46b86d8711ba2dc468591d229c3487b1ae5686e8d71f42b47487d16a2dc890db152364af0e70f63a4990d729435c6c8db2cc3649b0e91ba36c930749d626c5b92e0eb2b46d89d11a3a43e8d709d2cc4d87492e2d4448932c40fa29cad1be39c7289b31c3945a8eb1521d24b88910e1d4568569662943d8c716e4f81b2389be29c6e8b71521f44d8a51b639c7495614637c3646e95a25c5289f0c71ce374ab2442dc518e91522ac598e52840e623c558eb37ce1)
closed_53_16)

set_option maxHeartbeats 8000000 in
private theorem closed_53_18 : ClosedState 53 238 (0x400000000020000000000000, 0x100000000000000000006a2300000000000000000000000) :=
(br 104
(k 7 23 0x6d8d70fa39c3d8e10df10e1b47086516e5786d8aa2cc10e6f95637439c5b8e315e1f46d8b306624c558df3041563a4df1b639c8f0559be3a4718b31d65083ac3e86611c6e8c116e39c990eb15e38c5b8991262c46488f1ba2cc558e127c1c66f8eb1ce2646488f10a3a49d0e71ae448558e73b42ccd906b8e7304568dd1c23246f92209516a758e714e1546f88f162364768718c912239c3e9562dca30df1b23ac146758ab29c4f8db1ba2dcbf)
closed_53_17)

set_option maxHeartbeats 8000000 in
private theorem closed_53_19 : ClosedState 53 238 (0x400000000020000000000000, 0x100000000000000000002a2300000000000000000000000) :=
(br 106
(k 7 18 0x7489f1ae38c1ca6b93623c29c748932544287291236c688154df1123a46d9560499c226ce51ae39c558d11b65b8728910d229c5888f1be2ac7098e1ca37c688b716a39c6e8ad14e36cbf0611c61d4408771361d64f87b16a394394b718e2fc5595e1d236cd90eb1be2ac2587512a0a13ac9715e1d64d8d915a2fc7388916e36cb3)
closed_53_18)

set_option maxHeartbeats 8000000 in
private theorem closed_53_20 : ClosedState 53 238 (0x400000000020000000000000, 0x100000000000000000000a2300000000000000000000000) :=
(br 105
(k 8 25 0x1d61ec738d12b439c75879192364768dd0e71ba4a9661663546f8c91ae3b46c8b12bc6d81ec4488d1aa1746e8d917cab0d71da3546d8b115e638738dd1c23b4418db0db2bc648c723c3b46088d1c23ac39c6d992134354608ad1b2598599624d81d6324e72b46f8b11a2458228d111e2443c87718e35c558ed09537c459261be2c46e8971b21fc4d88f15e11636c9326424c6f8650ae23c39cd11822c43b49b075162638339563246a9460ed3043b4a3106354708db2d436c39c7092a22c5a86d96628c6b8709262646496e1922dc384ad13228c458b511a2ac588d72a4162708eb0fa1265681d1322dc4d8d71523746c97e05f39c7588315e1e46c8ed0ed3042e8c91c21da548b50e12dc3b4b317e528e5)
closed_53_19)

set_option maxHeartbeats 8000000 in
private theorem closed_53_21 : ClosedState 53 238 (0x800000000020000000000000, 0x100000000000000000107e9708800000000000000000000) :=
(br 85
(k 6 16 0xc538cad06e9d2728e703a8851da39cd91d2394df0374991866c8df1ca3a45288d0d9314394a11025186f8a30e51d4468691b6284a90ad18a26c528852dc37cd7)
(k 8 24 0x1866c8771d20db2146c92e1b630c3888316e5686f8b70db2d4364ad1d21946b9521b24c8568b71d2518428d91324083b4851ec0a33649910236c2146c8990a235c6d9526e86f8650ae1546e86e95235c38c9d1463a4c50d90ee3a45687b15235c2146c9621b24085b8c51cc6e8d21323746187d14635c3744c9b24d8314718d718626c6d9b24f81ae429d65283a46e90a1ba314d916e3ace50ed1ba394718e939c15a2c4258d718639c6d9b211636cdf0e71ba3149b1d2394529261b214a3788b16a11a3945a9c61143ac6c82d1c66e8718b11b625c438a53143d85b9321d26f8749ce0e33ac6c8df0eb28c74986478364759ba274364548ad30c3d8749be26c5a84289b1d6364e50dd1ca22c5a89714a628719ce4883b4569b628c4886d8ed30c73836cad1ce4f8a50739b26287b16e394a1))

set_option maxHeartbeats 8000000 in
private theorem closed_53_22 : ClosedState 53 238 (0x800000000020000000000000, 0x100000000000000000107e9700800000000000000000000) :=
(br 87
(k 5 14 0x6d8eb1362ac4e8ed1422046286d9522c43b4990e51da2844889d18a4b8d9)
closed_53_21)

set_option maxHeartbeats 8000000 in
private theorem closed_53_23 : ClosedState 53 238 (0x800000000020000000000000, 0x100000000000000000107e8700800000000000000000000) :=
(br 96
(k 7 21 0x36cb108a14c518911d23943e8991ce374374588e51c65b8738e91324f8739421b6528378791222d43f8971462844589914a3ac9b0eb1d21f4368a31361fc2989908a294728d72a43745088913e2c44887d1461fc5688d14a3644c8e72ac3ac738e31b2578df)
closed_53_22)

set_option maxHeartbeats 8000000 in
private theorem closed_53_24 : ClosedState 53 238 (0x800000000020000000000000, 0x100000000000000000107e0700800000000000000000000) :=
(br 99
(k 7 18 0xfa3b4548d71d61ca3b4a51b61222a4448af1b238cc50e71b63b49b0e91821824d86d1ca3b4529261ca3747691614a3a4768a91b24b8df0e91b63ac2f8af18a2244888b2c4182738ed16236cb506d98a2d4738c111637c3a4b106d8925491e1d239c488dd13638c758b116a16a608a50e91346d8a927c1ce718731d6154408d913e28c728c51162bc4d8a91562c4a1)
closed_53_23)

set_option maxHeartbeats 8000000 in
private theorem closed_53_25 : ClosedState 53 238 (0x800000000020000000000000, 0x100000000000000000107e0700000000000000000000000) :=
(br 83
(k 7 19 0x6c8be2dc4589d0fa1d46f8b51422a4314549b61d25687498e1ba3b44387d1422dc629620e9374739821d63a43e86518231c9f02745f364748c71221d437cb10b21ba4c8a10f61ce37cc12ac1ca628d90fa21c768a11b62b4c3)
closed_53_24)

set_option maxHeartbeats 8000000 in
private theorem closed_53_26 : ClosedState 53 238 (0x800000000020000000000000, 0x100000000000000000007e0700000000000000000000000) :=
(br 112
(k 6 14 0x728c516a38c3b46f9d61ae3aca90df15215a538ed1ae1be3987f1c63ac970df1d62a4448e324437c738e523c39c5888911a1ce3e85d15a2ac408a91be608e9)
closed_53_25)

set_option maxHeartbeats 8000000 in
private theorem closed_53_27 : ClosedState 53 238 (0x800000000020000000000000, 0x100000000000000000007a0700000000000000000000000) :=
(br 102
(k 7 23 0xed16e26c5183b0da144708eb0eb1da598a91b21b224c4c8e130c3a44c8c51523647693a1b24f8394e91463146189d12e3ac3a4b313e364a10eb13e2845488d1b237c5a94e0ed3a46e8e131c2dc3b8a91862846c8e12ac6b8af08910e214488591422947589d1ae2646f8a713e608e3)
closed_53_26)

set_option maxHeartbeats 8000000 in
private theorem closed_53_28 : ClosedState 53 238 (0x800000000020000000000000, 0x100000000000000000006a0700000000000000000000000) :=
(br 104
(k 7 25 0x18a1da558790eb1dc368d70e92243a8a907523c37cc70ed096244368c51363a4738eb15223c9d0df22c5a85184d0ea31c478b52843ac6b8b50ea2a4638712cc37c3646f89d0a220c6516a39c37cc71661d46b8e924c2ac708ed18e4f8749620eb37cdb0e91da1d46b9861ce3a4628cd1da19437cab1622d46394e3742646e88b1d627c508790fe23c5486d1662bc668891ae2345a8df1b66082d4e719a37cb7)
closed_53_27)

set_option maxHeartbeats 8000000 in
private theorem closed_53_29 : ClosedState 53 238 (0x800000000020000000000000, 0x100000000000000000004a0700000000000000000000000) :=
(br 105
(k 7 24 0x1d2428d916a304758d71c21be578d114638c6e8748b518222c718dd15e37c930c51b2304588e11d24c8768e910e3847594e1d2374910c516631c6c8a31ba5686e8d716a314c308508b24c3ac731b63a4b70d91361fc748ad18e214548db1be478688a718a23c6e8e33341527487194623c608ad18e15a598b516e528e5)
closed_53_28)

set_option maxHeartbeats 8000000 in
private theorem closed_53_30 : ClosedState 53 238 (0x800000000020000000000000, 0x100000000000000000000a0700000000000000000000000) :=
(br 106
(k 8 30 0x24c578dd18a0d46c8892c4364738c31d21fc42889264708768df04e1443d8d31661b44d87f0be36cb506c9da384748e727c3847395a1a6374738d90d92b44f8e92441ce6c8c71d2384a10d10da2d4508ad1b61ec4c89f186374a70930e62cc618e91b63846288915a2844f9561c22d4598d31b637cc10e718634c7494a1c239c768ad1ae314b70509262041e85f0da0fc2585d08631c428890de0d4288d71561ec47863106294748a71be2bc769ca0c33b4638b51be2cc558a71a6394608e116e35ccd)
closed_53_29)

set_option maxHeartbeats 8000000 in
private theorem closed_53_31 : ClosedState 53 238 (0x1000000000020000000000000, 0x1000000000000000000abe0f00000000000000000000000) :=
(br 106
(k 6 20 0x1b43e9d638c38ca11ca1fc29c9f1da1d638c579360e32bc910e514e3747392e0ed26c7596a2343b48909f11a2bc5387d0453b45a8e32cc6c84f8dd31c394719c20c916a2c4489da39c31c9f11a2945785d152384ab)
(k 8 23 0x738ed0729ce24c38c3689d2c43e8871021bc394950e51c62744a8a31624d85887512a38c771420b138c7296a1ce5288d2dc38c3088116e394528748ad32412625ce319217c728b72846e87488d1da3742c85f0e3284589460dd324528e92a4294768911160b42887d15a11c4485912a2d49b1c263826c588ed3843a47098e2b49f0dd03e8ad1463a4c939c3c89d1362dc4c8eb10a2d4a706e8e91ce2c4c711e2d4468a51923843b43b8e71465b86e8932843689907398e4f8749525582d4528ad3843747098e2843847b0873b44c838c9116e2b4589361ce4f8970e729c31ca90ed1521a43687914227c528eb3243245889f152284ab2bc3a44087f1522c47589514625c394498eb16e648324dd1d2638152728e9374648ed1325586f0e52b43e8758ed274578e316a27cb307715620c3987119215a2ac498371d21cc5a90e1b44e8638ad29c4c88111e1da31c9f1163743a4891c239cd9))

set_option maxHeartbeats 8000000 in
private theorem closed_53_32 : ClosedState 53 238 (0x1000000000020000000000000, 0x1000000000000000000a3e0f00000000000000000000000) :=
(br 107
(k 7 18 0x5f27c588951ba1fc408708e728c28c738da13e2cceb0e705f15a4f8251ca2142e89d0ae5387389711a2544486f1ca1367590e1b239c4789718e1d65189d294364c90e714e31c3788711a384729061666a8598d51c21dc268d918e5781c8830f22ccb7)
closed_53_31)

set_option maxHeartbeats 8000000 in
private theorem closed_53_33 : ClosedState 53 238 (0x1000000000020000000000000, 0x100000000000000000083e0f00000000000000000000000) :=
(br 109
(k 6 20 0x5b8d70dd1dc7185b9322c435ca50991b44e8930eb1ae4f86b8dd31c38c6e91e16622c4695a0fe3244c8b72ac7684a8470de1a46b8eb10e2cc6e8991921ec3b49f1262b4638b1156578d9)
closed_53_32)

set_option maxHeartbeats 8000000 in
private theorem closed_53_34 : ClosedState 53 238 (0x1000000000020000000000000, 0x100000000000000000081e0f00000000000000000000000) :=
(br 105
(k 7 20 0x76946254e71b226c4c8731c23742c4748dd2b45488506f0f638c468871aa2946e8991c22a4970d508e1644c8a31122a4568dd1c21c64b92612a1d42f8c71262c439cad0752a4a709303a1fc2c86d0ae23c5285d082264648d5152214519560dd2146c8ad2cc146718dd0b21b4598991622ac39cb514a35c2cca72dc31c6488d16e354db)
closed_53_33)

set_option maxHeartbeats 8000000 in
private theorem closed_53_35 : ClosedState 53 238 (0x1000000000020000000000000, 0x100000000000000000080e0f00000000000000000000000) :=
(br 104
(k 7 19 0x2dc7294218e4a8d30d528c6c8e90b31d239c930e51ce3b4458911ba4782dce50b235c4893616e26c738391a61a46b8e929c4e8758d31ae3743e9522b42bc6e8d31ae6d86d8b30b313638c578db2dc2bca913a1da538d926439c5385d1223b45787b0e725439c9908d2a46389d15a1ae6d93e15a3a46987494e1ce4789f0ed16a578a91ba354ab)
closed_53_34)

set_option maxHeartbeats 8000000 in
private theorem closed_53_36 : ClosedState 53 238 (0x1000000000020000000000000, 0x100000000000000000080a0f00000000000000000000000) :=
(br 102
(k 7 19 0x931d628c7088d14a1a6768e907296e234698e91da35c519662443943b4b313a294548d3162264488a31ae4d8728eb1da1da698a513226c6b8b329c1d2598e114e39cab0ed0c634c748990ab39c549a238c36c5589b12a354598e114638caf0ed1661d4298db10e15c528a914e2bc4c89b0b316e2644d9a22ac7489127c3b4758b31363a4a1)
closed_53_35)

set_option maxHeartbeats 8000000 in
private theorem closed_53_37 : ClosedState 53 238 (0x1000000000020000000000000, 0x10000000000000000008020f00000000000000000000000) :=
(br 103
(k 8 23 0xd71c61c64d8528d31922645889523c3b4719160c91da509d204a992334a114a35c7484296234c971c21361d222ca51a61ec428e312e2245b8811aa4985b8a51ca3546b8ed28c3946b8db2d4284748719461ec5a8b11aa384c70e91ae3b49f095142264448930e326c638718e61c6334a31023246a95e1b634c709b212a2943b8931623346a89915e1da5086a96a23c3b47488b0ca1dc5892e1d26386693e5383246694220436c8f0ed27c6c8d30e62c4428b514e28cab0af10a29c698749262842bc6115628c5a8d91ca36cad09b1c61043887d1b61365688f0b527c638d50eb264284a71b22acd1)
closed_53_36)

set_option maxHeartbeats 8000000 in
private theorem closed_53_38 : ClosedState 53 238 (0x200000000000020000000000000, 0x10000000000000000040161fc0000000000000000000000) :=
(br 89
(k 6 21 0xde1b65785f0ee3ac3f88d0229aa438e71222042bc468ed32437c6e9561aa638d702f87f214b10df02b354548c729c16236cc51926786a8831221cc53889156324468cf1da2c4a506788939c6e95a1ce3b4d9)
(k 8 25 0x1aa0ee31c678891da37c4c95e384718db09315e35c768e30af1b6648c30c310238c4984d1063a43e8d528c7086a99e15e354378cf1c2324c72c410a7488313238c758e119237c8d0cf36415e1244c86d1b21e42e88d12e628cf13619e2bcb10ea1ba5186c87f10e7186a98e3847383548d11e2bc679925280be6a98a33c418750d516c3c8a31ae3b44b8df1ce0ed2bc738c33243b46791e364254628d91d218cc706198a16c4c81d0ca26c478d91c239c648c70ea5294e0ed3a43a47688115e1b4318a5192638dd0768e918e62859122234478a51ba3546494637c37c748d91aa3143a47690e6187486312e2944786d19e37ca71ce5586284a92639c324748b118a678e106f8631aa678c52bc3a4739b20eb1d4248a30b214c2245892a1d647833cc91b24d87f116638dd2b431c3a4ab15e0e93b4c30af186324a709315e374ad1ae384a9))

set_option maxHeartbeats 8000000 in
private theorem closed_53_39 : ClosedState 53 238 (0x200000000000020000000000000, 0x10000000000000000040161f80000000000000000000000) :=
(br 90
(k 7 20 0x29c7682c49331c6b8711861d2254398691b211c9b09b14e528af0639d23d8e31563143847188d156314419321da3844685f09a26c1867691e144418e914a3545394611e31c6b8af2b428c568c71d27386a8871062c4538c51da31ccf0d50ea314678d71462a4418a70e2598db)
closed_53_38)

set_option maxHeartbeats 8000000 in
private theorem closed_53_40 : ClosedState 53 238 (0x200000000000020000000000000, 0x10000000000000000040161f00000000000000000000000) :=
(br 91
(k 7 26 0x1c4b51d625c6a8db0c211a5185d15e1fc3a8cf1ae1ae588850d730c35cdd1be1c22c43c8b51ce35cad06e8a912a2c4af11a22c738e91862d43c94a1d2294758e71b64c86e8d71aa2b46795616237c2c49510e10c2347b0b233c4c8ab1c26486a8ad1b639c588cf19226439ca51be2aca70dd15a1c4528b11b637cb3)
closed_53_39)

set_option maxHeartbeats 8000000 in
private theorem closed_53_41 : ClosedState 53 238 (0x200000000000020000000000000, 0x10000000000000000040061f00000000000000000000000) :=
(br 104
(k 7 23 0x38c758b518631c36c8f1123a44682d4e31d22242c88b0ae36c3a8270be1ec648c715a5b8dd0c71d6374a90c511a1fc1e85915a23c408c31222d46c8dd18e324ab0850fe1ec758871b620c3a88112231c649ce16a224758e711e1fc618e916e15a6386f8b718e588a928c1d64988515e0744587519239c5b8db16237ca70458b71ae468af1ba2b4b3)
closed_53_40)

set_option maxHeartbeats 8000000 in
private theorem closed_53_42 : ClosedState 53 238 (0x200000000000020000000000000, 0x10000000000000000040021f00000000000000000000000) :=
(br 102
(k 6 18 0x748c916e36c558991aa2c42c46d92633c33c2c4df16a264749361aa384678b51ae3b4a70e115635c6a8a71a21b4a9099374374c50dd1c22c4628ab1aa29c6494a0df214578a71562d46a8d10d2598e3)
closed_53_41)

set_option maxHeartbeats 8000000 in
private theorem closed_53_43 : ClosedState 53 238 (0x200000000000020000000000000, 0x10000000000000000040001f00000000000000000000000) :=
(br 101
(k 7 20 0xd938c738ed1d215628c578d716e3545996a3842bcd10fe1ce384688932b4758768af15a374718eb1c22dc990ad1ce354488991665383acad16a3a4528af14638c6b9521a238ccd0dd1ae29c4589109114e35c5492633429c9912e3545698a15a28c2a8670ee2dc478a91c235c578eb1a2648df)
closed_53_42)

set_option maxHeartbeats 8000000 in
private theorem closed_53_44 : ClosedState 53 238 (0x200000000000020000000000000, 0x10000000000000000000001f00000000000000000000000) :=
(br 114
(k 0 0 0x0)
closed_53_43)

set_option maxHeartbeats 8000000 in
private theorem closed_53_45 : ClosedState 53 238 (0x80000000000020000000000000, 0x10000000000000000700223f00400080000000000000000) :=
(br 90
(k 5 16 0x38c364af093106394328732cc4c88b0e51b2508cd13e25439cb10e331c538db)
(k 8 23 0x1aa37c628e11921aa4c8892bc214718d11ca2546b8c92cc2843e872932224648448e65b82acdf1aa15e5b85b8ee284930739be1ce728730ba35c498951aa09937cc92b41be4291a1be0e137c7295a15e394b70e51c2468d71a24b85b8df18a1be4d8ad15635c718850e71c62843e8790c92b4559a2354a306a8d719228c598e3334b109319a284518810da3946a8b31a235c739b21a23646a8e519236c3149319a25438c8d16225c7098e1c239c6b89518a1a25b88d1c61ca37cb30d131c6c86c8e72c4669160c93946c8648b7162638e31c237c8f0568df1c20742c8751c62846b8952bc478d50e51aa384c718a18a458b10e71562b4d90d111a164628d70fa22c6c8b11aa5186d8ab1422c46c8d71a2598738e518a38ccd27c2c415a6f8d92bc384c71162841ce648b128c428c50a31ae6686f8db11619c6b9661c25b82bc559be688668df1a22b4d50d91ce1ce668d727ca7))

set_option maxHeartbeats 8000000 in
private theorem closed_53_46 : ClosedState 53 238 (0x80000000000020000000000000, 0x10000000000000000700223f00400000000000000000000) :=
(br 67
(k 6 14 0x648991420ce394ad0991aa1be6882b1123946495e1846c8738611aa22c4c8739b238cb30af116364598e7192538668e11c6588728e716236cb5)
closed_53_45)

set_option maxHeartbeats 8000000 in
private theorem closed_53_47 : ClosedState 53 238 (0x80000000000020000000000000, 0x10000000000000000700223f00000000000000000000000) :=
(br 82
(k 4 6 0xcd0cd2dc2c4598e131c518b5)
closed_53_46)

set_option maxHeartbeats 8000000 in
private theorem closed_53_48 : ClosedState 53 238 (0x80000000000020000000000000, 0x10000000000000000600223f00000000000000000000000) :=
(br 116
(k 4 12 0x3946686388d1a2294b71ce1ca568e316235c6d8a7)
closed_53_47)

set_option maxHeartbeats 8000000 in
private theorem closed_53_49 : ClosedState 53 238 (0x80000000000020000000000000, 0x10000000000000000400223f00000000000000000000000) :=
(br 117
(k 7 24 0xd70c63344a8e91ce37c6d8588e729c398588e919a408588a71c64f8931c21dc2844a8df12631c7095e0c51ce588d119a3f8d90df0e63a46893215e2c46b88f07227c398e91c624c639360791a239c4d9463a4890e90b129c6c8d721c3144c8b51c62bc5088f1ae31c6d8e92dc3844d85894e1cc628c712639c3a4669462d4a5)
closed_53_48)

set_option maxHeartbeats 8000000 in
private theorem closed_53_50 : ClosedState 53 238 (0x80000000000020000000000000, 0x10000000000000000000223f00000000000000000000000) :=
(br 118
(k 3 7 0x1926c8e318e36c708e9)
closed_53_49)

set_option maxHeartbeats 8000000 in
private theorem closed_53_51 : ClosedState 53 238 (0x80000000000020000000000000, 0x10000000000000000000203f00000000000000000000000) :=
(br 101
(k 6 16 0x4a95e2ac5b9ca3ac768d91be14236439c7583280237c5b8f61d6538db1da5a8758df1b227c5a8d528c1ca364438630e629c4985912a35c3c81a1ca518e32b41322d4648e9394a5)
closed_53_50)

set_option maxHeartbeats 8000000 in
private theorem closed_53_52 : ClosedState 53 238 (0x80000000000020000000000000, 0x10000000000000000000201f00000000000000000000000) :=
(br 97
(k 7 25 0xdf22c638d111a1d44f8871121a25083d1d60c212c4f85d0ce1d42a8ab1ce1f4768dd1be354a308b1ca31c930df1d2568758e71ba38c6a8df0dd2645595e29c708d70e71aa6c87489514a374568c52c41962944a8ad112728eb10e27c378d718e354768e31625a86a8df162264528b51d61d64f89b1ca38ccd)
closed_53_51)

set_option maxHeartbeats 8000000 in
private theorem closed_53_53 : ClosedState 53 238 (0x20000000000020000000000000, 0x10000000000000000020391f0d700000000000000000000) :=
(br 76
(k 6 27 0x1b2314388690821342e88d1221ec408768ee2543c87504396a3ac7696636c6e86f14e0e70ac7f1c22ac2cc9f0e114e3ac728dd3343345a88b0b220c4388f1c2374758db13e618b7)
(k 8 27 0x709ba3b47286d8751ce394cd1ae19a1f4438e70d225c448d7314314c30e13543a43747493a1d44b87d1ae39c768d51b621c448748ed1ce21c388dd11236cc52cc1d231c950c52ac2785f0c20f4368ed1b623c70836c4a99a3147093e1f46e82543d8591ce7584710e0ec3687d11236c628ab18624c638751da4e8628410be23c4186509a3b4728e713a3a43e92e5b82346c99a1d62dc384cd10e39c9d0e113c3987585916e39c19a6c91a1c42b8931ae36c4a9861661d661922122314729aa0a63543e86d1d635c970eb1c2274c7063922254e929c1ce24ce908d2443f8df04692212c3085d0ae37cc50ee0e512e254e71a43e8739661da278488eb1ec3ac811ae1d431c769563643c8a70639262ac6c99a0c71ce25c539d2204b70951061c42285d11e2245b8eb1d23b46b9861222ac6c9aa36cb5))

set_option maxHeartbeats 8000000 in
private theorem closed_53_54 : ClosedState 53 238 (0x20000000000020000000000000, 0x10000000000000000020391f0d600000000000000000000) :=
(br 80
(k 6 17 0x12e3845b8ed1ca1ca3b4d507908227c5988d1323a41586512e2dca70dd22c14e668ed1be618618b711637cc50e90e92cc3989d18a37c354c316e3ac6d96a1aa27c2c8c51ca1d2538ab1be384c7)
closed_53_53)

set_option maxHeartbeats 8000000 in
private theorem closed_53_55 : ClosedState 53 238 (0x20000000000020000000000000, 0x10000000000000000020391f0d200000000000000000000) :=
(br 82
(k 7 21 0x23c6b9d2384448570a620c438d51da2cc2645987110e1ce5385d1423546b88f394186478728d529c3a85316620c6b99a0470c61c4448a11ae748ed1ce3844a93e1da314198450d214c6a8831ae27c5092e12e2cc7d0e91325b85987118635c930c30e522c3a8a10f629c4987d1661b2668b72d4234458a716a3346b8b7142384c7)
closed_53_54)

set_option maxHeartbeats 8000000 in
private theorem closed_53_56 : ClosedState 53 238 (0x20000000000020000000000000, 0x10000000000000000020391f0c200000000000000000000) :=
(br 84
(k 7 25 0x1ec0f64e8930ae1343a88f1b6558d91be17c4f99a244448eb0db2d436cb3019a59881156728a21342f85914e36c508e911227c758b530c2ac5085f1662244b89f3143943f8b30b21c2538c53543944987d11e3144f94a0cd16a748eb1c2638d7)
closed_53_55)

set_option maxHeartbeats 8000000 in
private theorem closed_53_57 : ClosedState 53 238 (0x20000000000020000000000000, 0x10000000000000000020391f04200000000000000000000) :=
(br 87
(k 7 22 0x1be508a51ca36c2ac628e12a43846d93a08f2a4638c512a35c6e863106668708b71ae3b46d8cd27c3b47286f1b6374c30e51ae3b4629661ca36cb5076942334388d7186374629aa09d1da708c510e1c46b8d509e1bc308b512a2247286d9664b8768c31ba3849106d9ca334438b7264152708a518a22c408b5122254728d50e530c638d729c254508d512e1f46b8e11da758d9)
closed_53_56)

set_option maxHeartbeats 8000000 in
private theorem closed_53_58 : ClosedState 53 238 (0x20000000000020000000000000, 0x10000000000000000020391f04000000000000000000000) :=
(br 81
(k 6 19 0x1ba6c8df12e35c768eb0d92d4668a10e51b23b4b30771da37c3689719a35c708a5166628364c318a1c4268750ca22c408510da25c5a8e7166538728e119a35ca90558513746b8ed1c2638d5)
closed_53_57)

set_option maxHeartbeats 8000000 in
private theorem closed_53_59 : ClosedState 53 238 (0x20000000000020000000000000, 0x10000000000000000020391f00000000000000000000000) :=
(br 86
(k 7 27 0x970722243787f0ae21c398d51562dce518e12236ca10c32a41b625c6a9ca578791ba1f44f8d71c21ba30c4887d11a2646b8e71c27581a1ca39c708b51d65181c2069aa29c628a90ba3945a8db16631cd90284e51b21e40d0d928c4f89316e35ca5)
closed_53_58)

set_option maxHeartbeats 8000000 in
private theorem closed_53_60 : ClosedState 53 238 (0x20000000000020000000000000, 0x10000000000000000000391f00000000000000000000000) :=
(br 113
(k 6 17 0x314ab18637c2344b8e918a23ca90e61f45b86e8fe3b46386f8a91221fc4f87d18e3b46c95e3ac15e2dc638a91163147581a5685288b1d62646a8ed18a518e7)
closed_53_59)

set_option maxHeartbeats 8000000 in
private theorem closed_53_61 : ClosedState 53 238 (0x20000000000020000000000000, 0x10000000000000000000291f00000000000000000000000) :=
(br 104
(k 7 24 0x1fc438dd0b21a4618b70ae36c718ed1ca19a394368c31c637c3349f0be36c2549d2bc448d51261ba384668590d238cc70c7364394738d913227c6d8af0e719c498d52cc2dc728b31123544989f11e31ca90ed1be33471889126384738d9166354a30e51ce2ac6f8c71261325b8d51521ca578739463a4a70e51ba3644f87d1c256839c5b9ca334558c71aa2bc6f8a91b236cb5)
closed_53_60)

set_option maxHeartbeats 8000000 in
private theorem closed_53_62 : ClosedState 53 238 (0x20000000000020000000000000, 0x10000000000000000000281f00000000000000000000000) :=
(br 100
(k 7 24 0x186314a306294a4583794e35c6a8791262cc23c3c8b32343e8eb15a27c35c748e311e1ca2ac2e8ad3143e84713e3ac971b60e5314468931aa27c758db1c235ca90e51461644984708a1dc568e107298a5387b0fa36c5489f1d64e82ac549ca5082247189d3acb704e9ca688314559ca3ac4e8d1062882508d91b6374af0dd0b23645388b12e21c2f8d108f24c388570e6152468e11ae3acdf)
closed_53_61)

set_option maxHeartbeats 8000000 in
private theorem closed_53_63 : ClosedState 53 238 (0x2000000000020000000000000, 0x10000000000000000111ea1f42a80000000000000000000) :=
(br 71
(k 6 16 0xdf16e374448490b71be3747199a23437c6686714a254719920a51743c83106636c4484a99a234c512234416e314739d65682244d89314a134e71da2bc4089d12238c688769be234c7)
(k 8 21 0x2dc6f8ed1b61c6294950ee0cd2dc2ccdf18e25437ced2c419a5b8df14a6487285999a31c2d85b8df3244086f9d65484486486214a2e87719a1d6548648a5394630cd0df2c43887b1ce2244e90e14a3741ba6f8b72c4438cd0df3243d9320df324528e50e314a66838cdf2a437c2b8652c49b0738db37c37cc919a2a419a738e331ca1037c993943f8851d60eb374b118e21c3e8a10df14a2544e9922a437c3e85d1524d95a0e5192374df15a4887283b11228437c4e9922441ce5b8df3343b4eb02dcc91ca3ac3d9ce3b45498e4684a8cd0ba184528eb08b0ee294931061622547b1c63242cc9d0e33941623243b9be5486f8eb1ca5685b8df1ca578668db1c6508568eb16620c528af244394568911d64698a0dd19a2547196e1d65683989d1d6468569220cd2dc569361ca3acc50b7284d1))

set_option maxHeartbeats 8000000 in
private theorem closed_53_64 : ClosedState 53 238 (0x2000000000020000000000000, 0x10000000000000000111ea1f42a00000000000000000000) :=
(br 79
(k 6 15 0x38c768e51a22a4930cd1523444c887122578770df3245288f0df11626c5485f11e2347595a1d638ca10e31d63946e98e0df3244c8a11a238cc5)
closed_53_63)

set_option maxHeartbeats 8000000 in
private theorem closed_53_65 : ClosedState 53 238 (0x2000000000020000000000000, 0x10000000000000000111ea1f42200000000000000000000) :=
(br 83
(k 5 15 0x3941d6669261fc3b8e712a2a4648a11b65b8294e52b43b46d8a91ba4d8c7)
closed_53_64)

set_option maxHeartbeats 8000000 in
private theorem closed_53_66 : ClosedState 53 238 (0x2000000000020000000000000, 0x10000000000000000101ea1f42200000000000000000000) :=
(br 112
(k 5 18 0x508e32dc3ac5b8630ee27c3286f0862c44a89b192164538db1a25688d)
closed_53_65)

set_option maxHeartbeats 8000000 in
private theorem closed_53_67 : ClosedState 53 238 (0x2000000000020000000000000, 0x10000000000000000001ea1f42200000000000000000000) :=
(br 116
(k 5 19 0x528e3394448731161c45887d1d63748514226c4789f09539c708ed)
closed_53_66)

set_option maxHeartbeats 8000000 in
private theorem closed_53_68 : ClosedState 53 238 (0x2000000000020000000000000, 0x10000000000000000001ea1f42000000000000000000000) :=
(br 81
(k 6 12 0x1be39c758669da13a2b4588eb384508a906e90a284738ed3a43b4638e11ca2645b8a91d268837c469d61ca4e8449421d2478a93143b4708eb15a2345486914a1c26287098e3a49f)
closed_53_67)

set_option maxHeartbeats 8000000 in
private theorem closed_53_69 : ClosedState 53 238 (0x2000000000020000000000000, 0x10000000000000000001ea1f40000000000000000000000) :=
(br 85
(k 6 20 0xdf18e19c538c90e52446e8990e51924e8a113e2347088f0851ce2845689913e518d10a31be38ccd07294637c6e84e98e578728a3162324508a51a23745798a1be3a44689118e344a9)
closed_53_68)

set_option maxHeartbeats 8000000 in
private theorem closed_53_70 : ClosedState 53 238 (0x2000000000020000000000000, 0x10000000000000000001ea1f00000000000000000000000) :=
(br 90
(k 7 20 0x3ac37ced11a21c748708ed132224528551165087087b2bc384ad0758df2dc328a9116224728af11e2347498a14a4f8748a118e3ac4389d2cc16e3a44787f38c4588d15a2cc4f871112294639361c21ec528e33342b4598c514a5586289d136224528ed1d2518db)
closed_53_69)

set_option maxHeartbeats 8000000 in
private theorem closed_53_71 : ClosedState 53 238 (0x2000000000020000000000000, 0x100000000000000000016a1f00000000000000000000000) :=
(br 107
(k 6 18 0x3446387d1da1cc6e88d1b6384448a524c1be648d113629c6e90a15a748b116a1622d44f89b11229c628e11ca518e7)
closed_53_70)

set_option maxHeartbeats 8000000 in
private theorem closed_53_72 : ClosedState 53 238 (0x2000000000020000000000000, 0x100000000000000000006a1f00000000000000000000000) :=
(br 108
(k 7 27 0xc528c188d11521cc6d8e50e5192448710f61e4668529261be214688c719a5887284d9be334378d12743a4b30b31d2508eb0eb0a9142748b31b6334a709d18e35c598cd1d6438294dd11a24c688b10f6284638670f23ac668db08118e35c588db29c4391e0a5142748df08b1023aca30ee1d25993e13e2cc6889d18e37c6e8a119a5586b8c512636c6696a13e1cc478ab1d6708e7)
closed_53_71)

set_option maxHeartbeats 8000000 in
private theorem closed_53_73 : ClosedState 53 238 (0x2000000000020000000000000, 0x100000000000000000002a1f00000000000000000000000) :=
(br 106
(k 8 25 0x748db0c237c768d10d10ea35c6e8ed1b637c8b1c608b13e38c2a9421a22b49314a31c37c9b1ae5486f92a15a1d2758db1ae3742d8950f237c628e619219c7187713621c628951ae23c6e90a1be23c528872642842686914a31c748711121f447899102184568b71c636c6b96a1be3ac688430ce324118ad1ba23c2546490a1ba628c70931ec4c87196a5787589513636c768b729c2bc638a7192224628d12ac70815c5488718e508af10a0af3b4950ed1d6538991563847199a0a93a4598df1261d4668e119236cd9)
closed_53_72)

set_option maxHeartbeats 8000000 in
private theorem closed_53_74 : ClosedState 53 238 (0x400000000000020000000000000, 0x100000000000000000002a3f00000000000000000000000) :=
(br 102
(k 6 17 0x7493e3944c85b1ce35c3a4ab14a3ac234648b50da25c3b4a51622a46b9661da1bc548ab1ca4a8e116e0e119c728ed1d62dc7394e1b2578e3)
(k 8 24 0x6f827cdf1ae648d114a2ac324db0ab39438c3ac4683b14a4b8374e10d24585495631438c6d1da344648771ce36c6b8b12dc3446488f1be27c2685b1da26c468c51ba2b41a2568851622ac6289b284156324672a42a46496e1b62ac298b712e164628a91da528e131c1161d44b85312a29c4c9d627c548ed0eb14a1944f8df1ba498758c52b41be3745b8c53244a8970963949b0eb12a12c3287310639c4b8e51366b84d8b71162a4768c531c37c728c52ac7195e08d0fe27c254af1423b4eb1be16237c508b7136314578751da6382c4419d63b47494a2b46d9660b70e5344528670ea164930c7116294a10f226c0d23848b3a46b87590a1a22dc891da1ca558e303ac0d2dc638e914e244388d72b44c8394d10e214c4f8b114e31c6b8ed1325783a8e31ae2bc6f87f14a27c5396636cb50e91da38c6f8b10649423144b9661665a84f9d621c458e11ce394d9))

set_option maxHeartbeats 8000000 in
private theorem closed_53_75 : ClosedState 53 238 (0x100000000000020000000000000, 0x100000000000000000026a3f00000000000000000000000) :=
(br 91
(k 7 24 0x6f8e51ba1d4394990aa1bc35c5a90e1622d47187911a3b46b86f0aa17c4a936132538cd0cd1523d86691219a37c4a88f0ea2a46e8e91123b4ab1921ca3a4498df1c66284288f0fe39c748b5112508668df0f616c548c50cd2ac458951ca29ca30c91be3742a88b0e71be3b45193627c718c511e394c70559be31c3d887152394458992b4093264669ca31c378ad0c726c4f8a30e2324508c51c635cb3)
(k 8 25 0x4d8e31422643c8d91d6518df0e31be3ac438c70ea0df31c9f2d435c639520e316a204df1d2364768769461be3844998e588254579be1be4786f8ed1ce4f86f8e728c548d71220e31066f8e709a5a8578d90ce39c7098e558718eb1ae3a435c6f98a31c4c8850e11c631c6b962568364df19a31c4488511e384758ed1ce6e86f89914231c31ca90df2c4468951c613e374718c712a1d4ad1c23a47686f9ae2acc904e88f16a6f8cd1d639c748d70729923b4c70e719a6e824cdf1d23b4738b52aca70e90de15c39c8b112234308eb16a27439ca10759d2538dd0e61fc1d6748990e64f8cd1521ce5586c9620eb3a4568a91b22bcc50dd15e7186498e1d63942987f1b231c568e316215e628b519a1ce4f8a928cb3))

set_option maxHeartbeats 8000000 in
private theorem closed_53_76 : ClosedState 53 238 (0x100000000000020000000000000, 0x100000000000000000006a3f00000000000000000000000) :=
(br 109
(k 4 10 0x18a334df16e1d6538dd0c516e374ad0eb2cc718d9)
closed_53_75)

set_option maxHeartbeats 8000000 in
private theorem closed_53_77 : ClosedState 53 238 (0x10000000000020000000000000, 0x100000000000000000007e3f00000000000000000000000) :=
(br 91
(k 7 22 0x224931ba2c43287d1ce2644787b1da38c2c4518810820d21f43798a0947493a1d6254128a316235ca90dd1ce2645687688b314588950e24b8384548d71623b4931ce4f824c2a87d11a2c44f8e91c26f9421da26c6e843112264388811ce1be588a115257815c499ce37c718e90e92744f84d8ad2547098e1d60742e87d18a3a4768a91ba598274df29c3a4ab)
(k 8 24 0x39c0c8628e61dc25cb10e22244a8e31c23a46e86289b12219c758ad05f0f63844b8e5132234749be39ca302b46537c728eb1ce0dd37cc51022249f1da10a3644b8b11063a46d8ed35c1b638c9b0a235c748748db15a35cb112218c35c6e9523947098e08f1c26f8e71d21ce5687393e3b439cb114a1b26b86c8a11c26387092a538728550c628c3e8e11da35c35ca913255814623cc51b6294369161d636c528e727c39c519021dc7287b1221ca4c86b9521be394628d729c09f36c6e9be508ed06f89714e6d8dd1520d42e88914627c37c4f8891ba628ed26c5582b48b14e35c758a931c6c95e1d63b46c8d70da36c3e8ad142294364af1ba15e3ac308a91da7283a48b1362bc388d9152374528e51ae6386c86f0f22a4528c71ae2546d8b10fa538394e91322a4ab0ad27cb3))

set_option maxHeartbeats 8000000 in
private theorem closed_53_78 : ClosedState 53 238 (0x20000000000000, 0x100000000000000000007f3f00000000000000000000000) :=
(br 99
(k 8 25 0x21c759c61744a8811b635c498718ee1ca4d84f92216e2d44d89712a5083a45b88122c3389513a1fc3a8e51ae5986d8e50662cc298d712652824c478d718a7486f86913a1745687116e294b30eb2243a44e8311122dc830c536cb10d71d65485a8598d73145b89b14a2a44f8a12ac36c758c51562cc5495e1d636c6b9ba0d71ce588a91ba26c719da1d22c4308df0ee18c2c4b70ea1ce5089b1da254548971ba5182c4930ee26c6e8a913a1562c4b315e294508a329c0dd26c6b8b114a3b4738ce6c8e1)
(k 8 25 0xdf1d62d438caf1b61c458824c4288f1c61d63849713a1c4468991da3941ba708df16226ca12dc6c81f44e96e2b4478df0e12c44f8a90ca2347694604325c5b8a11da528910eb1ba5383a4eb0e2244768d914a14a2649b0a528c4f87b15a2d416e75912234b30ed0930ed14c6e8b10da2d43289d0e2708b3152364af0b31d238ce70739ca2cc3946c96a1ce5287d12a2a4518af16255824cb71be2245a8e71c20b73ac7095a0b73ac6c95e2c4364758b511a17c568911062243288f16207194a6c93e37ca31da2acd70b71361a42f88f0a624c6c8ab16215a528dd1d23b437c568ed2a4598d736cc5))

set_option maxHeartbeats 8000000 in
private theorem closed_53_79 : ClosedState 53 238 (0x20000000000000, 0x100000000000000000007e3f00000000000000000000000) :=
(br 100
closed_53_77
closed_53_78)

set_option maxHeartbeats 8000000 in
private theorem closed_53_80 : ClosedState 53 238 (0x20000000000000, 0x100000000000000000007a3f00000000000000000000000) :=
(br 102
(k 8 28 0x64893087192284c70ee13a4f8eb12e3743c8e53a42844888d1ba3a4df2cc1666f8e92a41be234b320c1661fc5485f0e2214438971ba6f9623844c83b4588758ed18c3685711e1da398a50e220c6e90a1623a47088f1362243889503c9d23b46f98a1cc4e88504098a27c748ed3ac930eb2641c2498850860ed26c3d92a1d63b43d8b12ccc92dc2dc374769662a44d86f98e1666494e1623844787510a3245383844b9262146d96e26410a2949b1b21ca2148d0ae25c388990ea284538b13143249f2ac314588a71be2cc6c8ab1da31c6d96a0e903a254648ce274728eb0b129c768dd39c1d636cb71be0792dc6f8d926c5286f8b71925386d96a25c418e70e72ac448e535c3a4648a50de284478c51ce14c2ccb514e26439cab0a11ce4b8e109314239ceb15237ca30314e116231c548e71ae37435c559925b8588e128c4a8b31b2578e3)
closed_53_79)

set_option maxHeartbeats 8000000 in
private theorem closed_53 : ClosedState 53 238 (0x20000000000000, 0x10000000000000000000000000000000000000000000000) :=
(br 92
(br 93
(k 8 37 0x304728e736c5a81c87737c488478bf1b6394d312a1a64d8394db284384568e90be23c4183d0ba054128350fa2143d8a71561b43b89f12a2d47292e1a6528608df2cc628748e736434c608d91c237c5487093a1e45787492a09222c3c8b5294508ad32c364738df18a32ca30851b2314658d315e1ec719ae1b629c708d918a35c2b4a51363a4eb0cb12a1842c8e90e22d42e88311e2fc698811662ac6b8db1b238ccd0cd1322544d8af1ce37c38cd3166588428a51960e4378af08b25c3ac6d93216a35c951560a5384c10e728434ce90d33343a43a88512a2b49b0e91ce5999e19625c1c8b31622843d8e91b63344d84d95e29437ccf1561c23a4a71a664839cdf15a1be3b8910df2a45586f87f11e34c951920fa37ca30e729c4f8458e31ce274538db284384cf1b2618dd)
(br 95
(k 8 29 0x3b4739b2394394e10fa3747187b05b9ca1ca768e122c3946c8710e62b4748e70f6274718e1196498729420a536c6e8d91ca384738b73042b43286f19628c7487495239c910d911a1c2609360e71826c94e196384428c31221bc5387b13e26c6d96a1b63946c95e1c64c87189d0922dc738e51c214e384618e51da2dc8b0e71461743d8ab2442f45491e08522c558e1264749be0e137c568931222d4748e513e364428658e11263a4bd0e129c4d86f96e2949706c8b737c498851123a44f8db14a5887686d1c20ac1788307a2446e8c116e2d47389f34438c5b87112e30c688b114a3045a89b10229c548e91b23946d9a61ca3847185887d1c24b87296a2bc6d8d135c2143846b8b7304618bd1ba364768d116a2647399e1da3446f84996e32c578d70751b2558769321ba5383b4e92845a8cf1c634ccd)
(br 96
(k 8 28 0x1c63843947187d15e2743c88719a5b8a30e32441dc3f88b10e24c810931d64f88d1d21d21021b43e8a91ba2dccd106224688730fe254578b51c6598708a32b43a4668d12ac38c5688d11e194118e91da11a4389936c13e738db19a25c498951c62b436caf0ed2ac708a9166284cb0db0f2184758971d23945189f15a1fc4989b2942942947912225c4e84515a374748e135c35c728b3156274368931b62b46e8e73643a46c8e71c61fc598b51b635cd30af1461fc4b8a915a2646b8a50fa26c5586b96e1ae668748e734ca70e913e224568749261c23b49b0e12bc6884d9322ac3b45a8d11ae2b4a716e1b66986b99a678df)
(br 101
(k 8 28 0x9119221c254708c9284208648931863a44c88f16e134738891da758648758750fe2444497a3140f66f8eb1d2508759862dc9d0df2cc1da7585e8cf13a6f8c30ee2dc791560ab37c5e8550ea1645989311e384748b72a46b8314df1d61fc5b8d719e3245986f8ed2744c95e09d37c758749521da508af19e5a81522f40d3acad14a36c1da4f8e10ea36c6b8cf16a30c4482d0b518a5584f8cf186598678c524421c5a8d7294569b21b23b45b8e716a1bc5e8c3192688324df1b21d6364910eb2f42bc7395a29439cb515235c7094618a39c5a8d71d223c4987f16e3ac3acbd0d12b46c85e94a6986289d1a61d62ac930fe35c3a4758d71a2314b70d1264508af1b638ccd)
closed_53_6))))
(br 93
(br 110
(k 0 0 0x0)
(br 105
(k 8 29 0x3645791e2245887d1ae22c39c5a8c11aa38c9b0af1aa2343188319e488738d71da1ec74873982244558791924a8334e71b22d4458af1c253835cd91ce33c578e125c11a364d51c22d4178c319a304768b119e1aa4d8c92942544b88918236cb30b719a38c598af32c0c12546b88b16a244378a51360cc4b8cf39c2e87915e23c588c91b236c708cb2f41da578cb14e36c5988d17a35c6095219e204538a516e37c558d50d93a43d8b50d93043a4a91962ccad0ad0d516a4785a8f633c6686794a35c7197e1c637c4d8af19a224568d7186628e5)
(br 95
(k 8 24 0x738e91d63645687392218a39caf0e728439c7089729c204718751b2394738df142608628e918e37c768af1ca3d8718c11423ac6c88115220c7689714e2743d8e9264304568a91d63b47489116a264a50e70e21a46c8791821b4148910fa37c5486c932384478709ae2bcab0d91ae2d4708971da2944d9621ce31c748e51c23149f06095a274518e70f6204478b51ca1ce304a515e37ccb0c10c12644187f14e2bc558d91ae2d47199a1d21f45388310a2945a8e519a132558cb1be2c4d5045982384478738a52645a85a9461da3d8cd1aa1aa418768e11ce5587095a32ccf)
closed_53_13)))
(br 94
(br 97
(k 8 30 0xdf1d21be568dd0db13c1326f8d31023b46d8e52bc2644a9661be3a46d96a35c37c56820cdf2cc37cd719e48833c409be394870fa1be2b45a87b0e23947688f16236c930e915a4d8a70539d237cd90ad15e0ec498db0fa29c678e51b2374c70b11d23944d8db1b21ca488e718e4680ac458ed0e61744788112a31c5a8d30ca6f93a08316a1dc3e89b38c6c8bf11a29c6d8ad1a635c63952035c712744789537c568e90e91ae548d31ce294ab0ed1be33c738e91ca14a394d914e19e4d86796211a39cc70e72743b4698e91ce5587496a518699a21be364748dd1b6344d505a91620c1d84b156244394a309131c528d127c1ce2cc45891126354569be1c6638739460ab37c6395227c748a71b62fc6894215a3a4558d51b226c4e8e33842d46f8e30df19e488769661fc2444c93a1d2468ab1ae36c538294e51be548678ed28c2944895a27c6e8e11a2354cb)
(br 101
(k 8 25 0x27c718ad3ac328891b623c6e83f8e11da2cc3848911a0953ac3f93e6086083709a194678ed0e5294478b325c5b829ceb1ca2945986d9824e83ac871d21ca528b30e51e46d96a1c2558d105919211a344971ca3b43f88b0de15c558b31c66f86f8dd112394394a516a1be648410c91c23ac468de1ba4780cceb27c2244f92e264568cf2443ac4c8b714e164394970e51fc748748a5274558df1a22b46d97e0ce1844b8c10fe2347286e8e52b4374b31a21d64f86f9562745287596a3b4a30539d637c388890e638c748db1462dc728728df2fc2fcb511e15638c4f8eb15a4887294a548558891b63745b8e315a1d62dc9f14e2a45286e946384c70e51be31c749ae1ba31c6b8ed16a1da5284d0a6204458911661223f8a311e3445f876932324728df34c27c5b88d1c62ac5f87d1ca1ca488a710e2543ac448871ca2fc4a89114e4b87596a2cc6b8db1a233cd5)
(br 103
(k 8 23 0x1b237c398e709922c7484187d1ce758759261043aca10df2cc6e86886f8e939c6c8ed1823246e8d528c37c6c95a16628c6b9621ce3245a8a10d91d2518ad11e1ae6086b8872c437cb71a24b874859162124568d11c622c6b8850e618224c769d636c598d526c26c3289715a36c648d51123746b8d92bc39c418890a224c3b8731aa2d46d8af0f22c4758dd1162dc6f9a6182284538698ed26c2f88716e37c6e88b0e62145a8af1b6354758739626386384b98228c718688f22b43acaf1922246b8991da2cc3acd927c1da7587116a224738dd16634c6489f0ed1b63acc70eb1d2518d716e528748d716639c7189b1a23746d88b0419d63646e9462b45b8931a6294bf)
closed_53_20)))
(br 95
(br 101
(k 8 29 0x10e194538c71d639c728688db1865a8e90eb2a43a4688f616a3e8e10e91c2364910b51b6384a103509a204508911b22d40e8eb0ca668e30db1be334709820ed36c748cd0fa344970d91d630c748e1116244718971421c66687b06c93a334af1521ce5a93234c36c708df1d21f4688348e51221649d09d16a4784e9862044c8cd1a638c930991c6344dd0a91ba3442b86e89115230ccd1261b6608971c6284708ed27c39c6d8dd1422bc758811c230c30ca912e1b238c6e93e1ec2d49313234cad0549ca3347587d1a621c708ed0ed1a24b8334eb27c4c8dd15a38c6d96e0a11da728e314e3743a49f0a131c065274e92a4608ad2942645a8a70c63843987292636c7185915a1ca528e9186374cf063942364488a71c234c6e8e71b62b4d5)
(br 103
(k 8 26 0x528238b71d2294a10ee1ec1ca509261aa478758f21d62dce31b637434cc50eb1d24f86c8dd18a4b8728eb26c24c2388d0ba1bc768e316e26c6e8e918a104990d91d616a5289b1863746b9623842d45b8dd1aa314d10e91a63147085093627c3849709316e4c8e30d920c6e99a1b23ac528b11aa3143ac708a13343acb516e53831466946354428d716e1cc528db1c62c47095616e38c698b51b228c278748e316e394930771b64b89906f0fa2645b8db22438c7587d10a458459361b2588e10d91a66a85b89b11228c718e51426684c8e127c354d109f1a222c588d91aa5386c8db2acc109f1663146b8d51b628c5a8d91ce38cad)
closed_53_30))
(br 96
(br 111
(k 0 0 0x0)
(br 101
(k 8 25 0xe11ae374638eb1c62b4438728ed2d46d8688e516a31c4188d0f236c7095615a1fc4788b0f23746388d0729ce5a8e1244374708d90da344478eb1a636c9d07295636c6b9660b51ca7388915a35c708db1a24b8468e13243446b8dd166204638e125436c568e11b235c4a8e31925786b8ed10e3244c84f12e24c4a8e713a244384c71a24f8648ad0aa24c2b86d11e22c5989d12a3446e8eb0db2d46389f2842b46989711a2d44e8930e731c6b87691e1ca4a83b4e31922bc5a9421da4f94a1661f44a88f0e722c3f89d18e2d4688a115e3ac3ac9f29c24c2c86f13e344698eb1c229c6b9521ce28c758d31ba1ce4787d1ae1a24b8950e52844884f94e2bc528e11c66684f8a304623c1c8871ae22c508eb0ad0fa2bc0b8931c6324970ad1c64a8b514e344cf)
closed_53_37))
(br 105
closed_53_44
(br 103
closed_53_52
(br 101
closed_53_62
(br 97
closed_53_73
(br 106
closed_53_74
(br 104
closed_53_76
closed_53_80)))))))))))
end Case53
namespace Case54
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 54 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 54 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 54 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 54 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 54 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_54_0 : ClosedState 54 238 (0x100000000040000000000000, 0x80000000000000000017e3245000000000000000000000) :=
(br 95
(k 7 24 0x1ec489be3747488b1360459ca2246b0f63a47686f94e1cc4d8970821a44087f28c70822c7094638cc907094626c4387b0ea2dc7491e1d2384a1022ce528c4789f17a2dc3a8a7136234509561be2bc4e88713e12c5587510639c488b71364a8558ed13a39c3589b1d2528db)
(k 8 21 0xa31661e4768e915e1cc4b8e33946f86e8db1d22bc394a30db2841ca5192e38c468a73142cc6289f1d23b43746f97a38c468970fe1d2588db31c39436ce30db3a42cc3f87110214c3489b11a15c3784d1d26e8e72141be5e8e713e0f23a47106f97a39c8312e16e5088f06e97a518588890a62644e88f1463e8851da7582bcb107598a5b87311a274478e913237ce10e91d639c718db0df0661d46e88b11a3ac4e8db10a38c4515e1ce16c3e8b11163ac768db1e43ac718db1d21be4e87192e3745998e384c90e91be3842cc708e91b662836c7297a31c709461be3a437ca710e18e4c8e11666494a10a2444488114a1ca2f4b71c23244c8df2ac3843d87713621c1788d1b6274718b31d21b620c468b31da384c704789f2844299239c95))

set_option maxHeartbeats 8000000 in
private theorem closed_54_1 : ClosedState 54 238 (0x100000000040000000000000, 0x80000000000000000017e3244000000000000000000000) :=
(br 84
(k 6 14 0x2fc4d8db0dd3a42fc6d9c21be3846d94618e27c5186b10a2544887515e2ac6d98a0db1565e8e70e61be5188310e2144d8e129437cb3)
closed_54_0)

set_option maxHeartbeats 8000000 in
private theorem closed_54_2 : ClosedState 54 238 (0x100000000040000000000000, 0x80000000000000000017e3240000000000000000000000) :=
(br 86
(k 6 13 0x15e38c5589f14e2dc6f8384428830761dc739be5f86f8b11b63945b8eb12a25cc70c71d62547388712e384a50c73a419c458e11b629c4f8af08b1e44e88f12a648738e31c22f4a9)
closed_54_1)

set_option maxHeartbeats 8000000 in
private theorem closed_54_3 : ClosedState 54 238 (0x100000000040000000000000, 0x80000000000000000017e3200000000000000000000000) :=
(br 90
(k 5 10 0x739d21d638c539921d23747098e28429c6394a2a45f8db)
closed_54_2)

set_option maxHeartbeats 8000000 in
private theorem closed_54_4 : ClosedState 54 238 (0x100000000040000000000000, 0x80000000000000000017e3000000000000000000000000) :=
(br 93
(k 6 17 0x738db1d22d41426f8e93244886d8df0fa2d4a312a1ca4e8970df1b63847198a0c937c7486d9462744b86f1c2314a50df3ac3a47095a0df15a718c90fa2cc4b88b0e21fc758e12c44d8dd)
closed_54_3)

set_option maxHeartbeats 8000000 in
private theorem closed_54_5 : ClosedState 54 238 (0x100000000040000000000000, 0x80000000000000000017a3000000000000000000000000) :=
(br 102
(k 6 18 0x728e90c91d2738c70df1d2394628eb1b65087689b1d231c3a4a10963745a88f0f63ac990b71be5583b46d9423ac5b9621b61cc728b71563a46497a0c73a4648a31522d4568dd2fc718bb)
closed_54_4)

set_option maxHeartbeats 8000000 in
private theorem closed_54_6 : ClosedState 54 238 (0x100000000040000000000000, 0x8000000000000000001783000000000000000000000000) :=
(br 101
(k 8 29 0x1da7586710e37c3b4738971361d65b8452744186f8eb224708458e11c662837c7093a38c458d61be1da4e8c50fe384710df1c622ca509d1d631c5b97a0e925c4487f1063844c8bd16e3e83c8a51c62643a8530eb18e2549f0eb2dc4d94220439c5b8e90de1f4708758df1d25e86f94a314a90ed17a26c1986714a1a42b8590de2a4628c7116254508e128c1c26f88b12226c4c95e1c63ac1be6392a3145786f94a2dcb109d14217c3e87f1022c4578950f223c458e92ec39c7183ac972f422ca30ea2c4508af32412a294df2ac0bd12e068a31ce758bb2b4384db0eb12e254358e71b638c628bb3343a4668530c61ac3d8671922ec568a30ed2043e8a914a284418af15636cb5)
closed_54_5)

set_option maxHeartbeats 8000000 in
private theorem closed_54_7 : ClosedState 54 238 (0x100000000040000000000000, 0x8000000000000000001782000000000000000000000000) :=
(br 96
(k 7 19 0x1c61ce38cb7142234374ab0e918a384b31b61ce38c708b711e4c87293e0f23844d88313e578728e31b62945397e13a39c2fca50db28c5589f05f9c24c8a71ba5d86e89905639c4e85f9c61ac538b72440bf36c791c239c748871764a8508b71ce2ac758738ea234748bb12a2fc4c8e33343941389b12a3ac4e8e313e2946d95a0bb1c2314e711a36c2449f0de26c548ad0c52bc26cb50db334384ab142658df)
closed_54_6)

set_option maxHeartbeats 8000000 in
private theorem closed_54_8 : ClosedState 54 238 (0x100000000040000000000000, 0x8000000000000000000782000000000000000000000000) :=
(br 108
(k 8 23 0x658e10cb2b44d8e91b61b61be5e8811da224a70bd1d23b45a8ad0ee1d47089b1ba4e8759620df32c538db17a2ac568e10fe1d47594a394314708ed15626c428751ca21c548b50ee59826c831d61d427cc510e214588ab0a532c5488913a2b4b706e8df16229c6d87f10a294568b31c23398e1c236c628dd1d62ac3a86f94a3945b83398e5085588b13636c728b31d20db1c23398e156384748e52c4950cb1b62742d8ad14e3846e8b71be60810e5e9be3045b8db2fc29c668bf1ba5d8e7)
closed_54_7)

set_option maxHeartbeats 8000000 in
private theorem closed_54_9 : ClosedState 54 238 (0x200000000040000000000000, 0x8000000000000000005176500000000000000000000000) :=
(br 106
(k 7 20 0x26c5f9323ac4183f9ae13618c6d8e30fe22c790e91c636c810df2443ac6f8e50ee2444586315a204578ab136528558d70e654837c728db1c61584a8f224c4089b23439c2f8db1ae274408a911a26c6f8e31666086f87715620c458af15235cb109315e0cc3189b0e620c468a50e2304538e71161f45896e17e20c468e733c394b5)
(k 8 30 0x8d17e37cc10e71da2cc4e87711e2346f9c21b6418eb06f9822644e85f1221ec7587514e5584d8b31d22746f9260bf1d22cc3d8870c22644182113a22c738a71466d8750fe24c4d8eb1c2528338a71be264394ab0ee3ac304748e1116528758f626c438932b41da2343c89d112194718751ca5f8a116626c284ad1d624c238872c43a45692e14a39c718df2dc3b4950709c624c298390ad0fa05c458bf16e4c8730a5142518384e525c1c2728f22543f8871d61323845586f1c61cc408870fe2bc5b9621d61fc890eb1be488758ed2cc538db1ce1c239c238950e128c4e89116e2cc588811be609ae05f9c25488b12a25c518ed0e93946b86b9b61421ec4389516622c4f8bf2c42c42986310222c5b88715e36c6b86b91e1ae5485d093274768951463a42bc548ed16e508df304304518db1be5699e0db394b5))

set_option maxHeartbeats 8000000 in
private theorem closed_54_10 : ClosedState 54 238 (0x200000000040000000000000, 0x8000000000000000005156500000000000000000000000) :=
(br 101
(k 7 22 0x5b8e92a42f87b11e22c4d8a712e35c508ed0e9394438e307687f0fa0cc258d70de738cf13638c5088111a07f13a738a124c39c9f1be608608e510e24c4d8e31d6568768df15e38c5b9620ed14a33c418891ce7296a0ad1ce254eb1ca38cd5)
closed_54_9)

set_option maxHeartbeats 8000000 in
private theorem closed_54_11 : ClosedState 54 238 (0x200000000040000000000000, 0x8000000000000000005156100000000000000000000000) :=
(br 94
(k 7 20 0x738a515a3944989d13e234558df0c11c63ac538df0f61ca5688709716e26c6f94a6585488316e2bc468791be38c558930ab2b43947d0e7244659aa1c632cb109f14237cb30528e71c6384e52d428c568d51223042a4a51d21ec5888f15e214db0c11ca37c3e8770738fe1ec5b87710638ca10e532c39c5b8db166538971262ac394b113a2d4d7)
closed_54_10)

set_option maxHeartbeats 8000000 in
private theorem closed_54_12 : ClosedState 54 238 (0x200000000040000000000000, 0x8000000000000000005116100000000000000000000000) :=
(br 102
(k 6 22 0x3a44d8b115a2cc6d88d1421ce3b45b83b1623844f0ed1c22dc6b91e27c39c931562fc3b4739321d2678d50e925439ccb1c6124c1)
closed_54_11)

set_option maxHeartbeats 8000000 in
private theorem closed_54_13 : ClosedState 54 238 (0x200000000040000000000000, 0x8000000000000000004116100000000000000000000000) :=
(br 108
(k 6 20 0x568cb10e38c6d8ab13e29c5b8719ae2543b45b89510e2ac6b9520e13b46b94a1c25e8e91aa1d23b4558bd17e38c4a8db19e3846b96a3ac738cd)
closed_54_12)

set_option maxHeartbeats 8000000 in
private theorem closed_54_14 : ClosedState 54 238 (0x200000000040000000000000, 0x8000000000000000004106100000000000000000000000) :=
(br 100
(k 7 25 0xed27c850bf2bc3b4718db1d25086f92220c5986f83f12215c7488110e2a4931d61be36c7497a1422bc3b4b315215c7506d9825586f85f17a2cc3a86f156244448e929c37c708e928c28c7492e1be3847494a17e3b43e8db0ae294358751462cc7589312e58815c539826683b4c114637c7499e1c62a4678ed1d225c950e519a5a8294df1c61be5e86f1162744c8eb12e2d4748e132c2ac5a87d1be3a4d508714a354718bd1d6334d9)
closed_54_13)

set_option maxHeartbeats 8000000 in
private theorem closed_54_15 : ClosedState 54 238 (0x200000000040000000000000, 0x8000000000000000004102100000000000000000000000) :=
(br 98
(k 8 27 0x719aa1d65b8ed15a1f46f8850e710a37c5e9361c61c46f86110a1f4768d51b65186d8a31ae5486f8a31562143e8ad11e35c890db1ce3545483f0e738c9d0538751563b4e7136608608df1463b43e8a90f6354cb0d51ce224378ab0861847289d12e2f4af0a917a1843aca31aa5284088d14a1f46b89d0ae0ee3b4719460de579c21d639c6a8a9112146708cb0519827683712e37c910df15e2a42b8ed0eb39c1d45094a1e44588d0af19637cc1156498758e11ce6c8718eb122224418448d51c66b8df0cb24c35cd925414a6c8e511221c548e713a29c328708b71da394c1146182488df11e2ac9f027cc1146708a91aa21c5387b1b61d6528950eb364b30cb1be2a43849f0df24437c931421c23aca30cb25437ca514e2ac598759aa36c6c9920e11c67285b9b236c5196a0e11da124598e3304cd)
closed_54_14)

set_option maxHeartbeats 8000000 in
private theorem closed_54_16 : ClosedState 54 238 (0x400000000040000000000000, 0x8000000000000000001f66300000000000000000000000) :=
(br 111
(k 6 21 0x558590ea31c398811da23c508c90a1102244548c91c2568850931c62ac508250ca1fc428531023b4398e515239c890c91da224990384712fcaf05597e3ac509621d6598e9)
(k 8 25 0x3ac7910629c318871121d6468e71461664c8a90eb1c4558758b30ea2ac3f887204394759423b4099394759463a476839ce529c1d27295e2acc90b71921ec4e89f1c21ba324ab0478a7146768e32bc3844f86914e2345587f16a2844586f1062bc4e9666083aca30e31c224c4f8b31ca608b72443943f8dd0eb2a43ac990c629c5b95a1122ac568e926c2a4394850e51ec394a51062cc1d6394ad2444e8af07595a3a4338e71662849910e0ea1fc374851061ce538e911e2743d8af14a14e568ab1525182a4dd1ca234488ab106274c11da6d838c388871060f44d84c992394ad0bf11e20c3a8a90fa5188d1261d6538324ad11a29c5495625c2b4518570962ac4d8a7284142324a3274768b50b52dc7098e1b61da1e44e9ca27c7588514e182568758c61ca3ac428672cc3a4970e31da438ab0e131cb1))

set_option maxHeartbeats 8000000 in
private theorem closed_54_17 : ClosedState 54 238 (0x400000000040000000000000, 0x8000000000000000001f46300000000000000000000000) :=
(br 101
(k 8 27 0x21c21c758a711e1e4638a325c3ac6e8e314612c4d84511223c318671da3e8db0c710e3b46d90614e1cc7188710623c448db16e37812e4586f05e1d47489b14e7586716e224298ed13a4f831ceb1c6548ab1c21d62844789f16e3b4558971c2488448dd0ea11c418ab1da36c488a913e3847198209113a28ce513e3ac6e9920e33945a89b10e14c6089f15228c2b8830ca2ac7094a0dd12e758a51122ac608609362a4648e11b629cad01bc4189121c5a8a13ac3889d1122ac748671b63b46396209113a508c710e15631c890a52a43f8a71623acdf)
closed_54_16)

set_option maxHeartbeats 8000000 in
private theorem closed_54_18 : ClosedState 54 238 (0x400000000040000000000000, 0x8000000000000000001f06300000000000000000000000) :=
(br 102
(k 7 18 0x748630e617c638728c11be708eb0610eb14e4f88111e18c6384f8e51d4708df32c3b4738c91261c2658871523ac910e1192558658e12c42a44188d1121bc398e50d2324439b609b304468a512e2c45b8df2cc2cc648eb15631c3a4a10e11d64886f9325f8e3)
closed_54_17)

set_option maxHeartbeats 8000000 in
private theorem closed_54_19 : ClosedState 54 238 (0x400000000040000000000000, 0x8000000000000000001d06300000000000000000000000) :=
(br 105
(k 8 22 0x1ce3584f1c21d62c4278e11ba4f8708708671145589b1822140c88f08939cad04f92e39c32c6e9123843b44b0e72644687b0ee31c7909f0f23b4589661963044d86f0f62cc358e71b65a8568770de3846599209b166608cb33427c3c8ed1962cc7087699a324a50708f2214498384ad1ac27cb50f6234598c119a5b8708768f21bc6587b10a1ac2ac6512e2c4568991926f827c499c23b4648b11b65785b8df0e620c6382313e294668b515e2a44d8dd1b65f8e5)
closed_54_18)

set_option maxHeartbeats 8000000 in
private theorem closed_54_20 : ClosedState 54 238 (0x400000000040000000000000, 0x8000000000000000001506300000000000000000000000) :=
(br 107
(k 7 21 0xb70fe2045a8bf18e334648e514a36c22c53871132194438b71b63343948d1921144f8c71ba65836ce51ce2bc648df3041a66f8e71ca1a66095a063996768e515e588558ad13e18c5f8b111a13c3087f0df1324487d18e1be264a11ce324e309d0fe0bc568dd16236ce9)
closed_54_19)

set_option maxHeartbeats 8000000 in
private theorem closed_54_21 : ClosedState 54 238 (0x400000000040000000000000, 0x8000000000000000001406300000000000000000000000) :=
(br 104
(k 7 19 0xcd0d7304708c91d2214182668c91d21d25f94a1c238c768e923c6d85b88f1b624c9905b99a3a42787597e384478db26c438758d31da4e81aceb19a17c648931da304478e913a38c5b94613a1121dc4e92221c6487114623c4c8851d26f86f8e113a36c6e8d31923b4cb0eb1ba1f44c8459223046d89b166384658a31d223cad0e11c61e44489110e28c384ab0df27437cbf1163244d8991da5787689b1961d4508b51b634c5f8e11d2374b1)
closed_54_20)

set_option maxHeartbeats 8000000 in
private theorem closed_54_22 : ClosedState 54 238 (0x400000000040000000000000, 0x8000000000000000000406300000000000000000000000) :=
(br 108
(k 8 26 0xbe204768689a614c7183a4b716222c598d31bc1c63e8d11e435c588ed1a6328df0ed1363a47199a1822cc3c8810ca3345289113a37c830b713e334710d30d621c718d71ca37c8911a3846e8eb0b309626c1587510638420c890d627c6e8c11d65581164896e2ac1486b1062044d8d31a23ac6e97e1d22dc35c9d1be23c4c8a5136334448448dd2fca70a71ca2fcdb0b31ba6482fc670aa3a46e85b8bf2143083d1222d4668d70e65483747093e3945b8df1323ac6d8558b31d636cbf0dd29c29cc90708ce548439123a4ad0e31ae3743b4ab16236c64885122384c7)
closed_54_21)

set_option maxHeartbeats 8000000 in
private theorem closed_54_23 : ClosedState 54 238 (0x800000000040000000000000, 0x80000000000000000015d2700000000000000000000000) :=
(br 107
(k 6 19 0x738eb1d2102294388770e62345b86f16a39470962146274298e91a6204738af1be22cc10e920c2b43187112620c3e88b1be438758e51c224c4287f1be20c5a9120df384528e71d6558709b610a28c448e91b631cdd)
(k 8 28 0xeb1c61ec4989b156394588971c215a2c44d8c70e12643ac8510e0630e62cc759624488d1061da548738eb15621c3d8950a620c5189b14e2a49111e3a4df0e316e1642e86f0fe144598ad1d21ce1b82b10a2247585b91e15a5588d0b10b61d475879112234568b325424c248690b23a44488d15a4f89915208524c9b1be6087288711a3a4588af15625438c911261d62c4498e32b43a4248590a61c426cab1462442a84591a2647382ccb12543a459952152569826e83b4df1d20df0e65795221c3a4a50af2043a49f0af274738758df15639c5895a23c4583a4eb2847181dc6f1160ac4f86b0fe0a4528b11be609b60a93a4608df1c22d43a46b0db24438c5786f12a0e4708911be374930c11062446f94e0c12c46e8a914e3ac528df1d22ccb711614e0ec3587f1c2254548df1662dc6e95a394d3))

set_option maxHeartbeats 8000000 in
private theorem closed_54_24 : ClosedState 54 238 (0x800000000040000000000000, 0x8000000000000000001552700000000000000000000000) :=
(br 103
(k 7 18 0x1d25890a24c4d8e11ce36c4782245996e3a4a10b71d2538a30254b51623a4eb2643ac6d8e71da2d4a50eb16a38c6d84292a1364583ac4514a36c2d89b2843ac748e527c394758e30e12548f08512626c7088d14a27c990a51d2538498d31ae4e84e8e91ca27c4c8d728cc10768e90aa1f47b13a1da3849b1ba2d4448b30c61cc518d72a42a42f88311229c3a8630ee2544389d14635c718b51b639cad)
closed_54_23)

set_option maxHeartbeats 8000000 in
private theorem closed_54_25 : ClosedState 54 238 (0x800000000040000000000000, 0x8000000000000000001152700000000000000000000000) :=
(br 106
(k 7 19 0x1ca37c578d31ba1d22cc428df1ce29c7093236c37c5789714e2247292a1d21fc5389908e224728931a64e8738e11b6568708db2d434c40895132384728b523c394cf0e91ca2cca507292639c5996e05a8b33849313a294538d715e21c6f8dd1ce36cc10df1ca26c6b8b31b639c2cc6d98212a7084e8c72643d8728c12bc528b711e2b4ab)
closed_54_24)

set_option maxHeartbeats 8000000 in
private theorem closed_54_26 : ClosedState 54 238 (0x800000000040000000000000, 0x8000000000000000001052700000000000000000000000) :=
(br 104
(k 7 24 0x3f966154468d70ce1e46f83ac5d11237c6a87590e1946b8e111a558b11521ce3ac2983525439c9d0759ce24cb509334c37c5487d12a1c4698d716a3746d8ee1d62044687716e19c698550eb1a64a84996235c6a8ab29406a174ab13639c4587716a2cc698db1c2578578e715234cc70e916e234708d30e91ce528d71362bc639421be3845987b0eb204258670e131c448e90eb0be528738a52a45a86f96e0e73accf1aa51828caf1ce24ced)
closed_54_25)

set_option maxHeartbeats 8000000 in
private theorem closed_54_27 : ClosedState 54 238 (0x800000000040000000000000, 0x8000000000000000001012700000000000000000000000) :=
(br 102
(k 7 24 0x24c7288d1a63a45288f15a2cc294758e52042945a8eb26c214699321c20cf34c708ad08e1ec4a90a1d4298df146264c10b51323b49f0cf244548d10a3166112678910e92a42ccad0a530414a678e527c6b88f2842a47098e1a63b4a70e12ac29c728631da6a8e3)
closed_54_26)

set_option maxHeartbeats 8000000 in
private theorem closed_54_28 : ClosedState 54 238 (0x800000000040000000000000, 0x8000000000000000001002700000000000000000000000) :=
(br 100
(k 7 25 0xe738c598771422446e8b11ca04f98222c268a1394678d71b63ace114a31c14c458c11b625c8d19a2a4224678c61d639c678e11524c8ed0931da394df0ad18e2444a88113e16c458a91563044c8a314a3ac6b93a0e33046f89919e1c6668a9073942264a329c3946f8db1622ac29c4c8dd1be5189d1ae57829cab1322443d8b319a6a813a2f9be374758e71da33cd1)
closed_54_27)

set_option maxHeartbeats 8000000 in
private theorem closed_54_29 : ClosedState 54 238 (0x800000000040000000000000, 0x8000000000000000000002700000000000000000000000) :=
(br 108
(k 8 31 0xfa1ca4788b0ea0b72747709f2241425b8fe20c13a394b71a23886b8d124c38c598cf1121d47305b9d638c871da116224508ca3743040b4b30ed1d6588769a64c838cc12342346e8571d620c598a11a6344679221da4d8cd03b102194318890d21c46e89b106244098771321ac2ccb110e3347590a0c617c408690ba19c358cd136394488dd0d31d626c990cd2844694e0e52dc6087316623c669561322cc6b87f0752c43988511a29cdf04689914e608df3241824e88519e6d85b8ab14e11c6488d166214678911ba2d4668d70e65486d8c90ca214238dd1321be1ac488db29c548649620b118cb716634c6795a0dd2b4478db10a244c702447d11e1945987f16a1744496e33c4c8cd18e3246f8db15a6a8e7)
closed_54_28)

set_option maxHeartbeats 8000000 in
private theorem closed_54_30 : ClosedState 54 238 (0x1000000000040000000000000, 0x800000000000000000acd2f01000000000000000000000) :=
(br 101
(k 7 23 0x2646e8831a62d44e88b12a738e11da26c68829c4c8dd13a34c688b539c709261a62547089314e2b42e89d0d116ca50a316a17c4987d0b61bc4e8d31c2374538d9132558738e112638c698d914e374c50689da374458eb11e38c8d0a712a3747086f0f23944d8830ed2ac468e30ed34c910a71ba5086e8ab1062d43b4d11b25785584d0c624c328e315a14e6285a92a2943788315e5886c8d30fe2444988d1c218a5186b0de1da528ad15e2849f)
(k 8 29 0xa70de38444875936364dd0364b7394758768f222c3f88f0962743588714627c6514a0fe16c2f873076274528a31d624c258a71c416e728a3126294588eb09629c3f8fa0e12144988f14a2746c98a0b7384518771262946e92216e374950234709ba498e508e2445185b13a3b46c9d21c21361dc598559ba20ced11e254528b116e364af0dd1323b44a8e91d67384d8c51b229ce30e51da3a43948d12a1ca3a4739b21fc718758ed1ce38cc513e5082bc6c8650f21ec74887142394629c63ac3acab16227c3146c8e52ccad0e713624c718a10a72543d85a86f0ed264478550fe24c4a84f1624f88d0489c627cb71c2374374b30dd2ac3b46c88d13624c4a8b31ba2ac7198a1ba39cad34c12a38cb71d61f42e89d1d228c568769ca2cc1d6164a313a15c378b31ba1ac698ad2ac1365b8b31c63ac3f8952642843b4ab0ed0b24c8690f62cc6c8ad2bcd1))

set_option maxHeartbeats 8000000 in
private theorem closed_54_31 : ClosedState 54 238 (0x1000000000040000000000000, 0x800000000000000000acd2f00000000000000000000000) :=
(br 84
(k 6 13 0x26c3a4dd18a2cc4387390623c3b45b8e93443a4738e32842cc4395a27c13a738e311a2846886b1626582f8ad1262ac598d11c62dc658e11ba034d3)
closed_54_30)

set_option maxHeartbeats 8000000 in
private theorem closed_54_32 : ClosedState 54 238 (0x1000000000040000000000000, 0x8000000000000000008cd2f00000000000000000000000) :=
(br 109
(k 5 13 0x11e374a10e5214688cb1b227c7187487b0d627c4a8ad0e238c468b11a2364af)
closed_54_31)

set_option maxHeartbeats 8000000 in
private theorem closed_54_33 : ClosedState 54 238 (0x1000000000040000000000000, 0x80000000000000000084d2f00000000000000000000000) :=
(br 107
(k 7 23 0x7482d0fe1343c8e51d64f85390e234388308b50fe39c628710f63aca50758d91c23149f1ba234b10b511e294739321ce3ac7488915a29c388dd1a64e8db06d8e514e658e728c28c738890a3314728db0e22344192212a1fc3b8410e20ec1c8430d6234708b11ba314518790e720cb70cb1d61fc3ac8f0e91ca3648d07493e488ad0e21dc4e8739461b25b9421d239c628cb1c22dc3a4b11b25783a4a115a2d4578db2cc364698b31d236cd1)
closed_54_32)

set_option maxHeartbeats 8000000 in
private theorem closed_54_34 : ClosedState 54 238 (0x1000000000040000000000000, 0x8000000000000000008452f00000000000000000000000) :=
(br 103
(k 8 24 0xe1136528e50933147181627594e2944d92a36c4785385508e32c298db18a3949f0b113e3146b9520cb18a7594609b2144991a1b6394990cb18a38c5188d1d235c9d0d72dc768498690fa1bc718db2d435c659a21d238c538951362dc6887d18a5786d88f1462545b8a914e0b23445295e14a3a45389927ca10790e52d44d88912629c7487294236cad0ed1c22b4468d11b6284d905f056114378691021ec318930ed21c358b51b236c36c8f1c21b2568748a710e2b4a91c62dcd3)
closed_54_33)

set_option maxHeartbeats 8000000 in
private theorem closed_54_35 : ClosedState 54 238 (0x1000000000040000000000000, 0x8000000000000000008412f00000000000000000000000) :=
(br 102
(k 8 20 0xa5214498dd1c210a1ca498a51a62a43796e3447383149316e26c3d8ad12a374598a529c3a45981f0aa1d2488950b314e2dc7398a28c568db0ed1b65493e1da3a4598a71ba394688e728436c508a913e1d4538d31a239cab0931a63745389b1d6294688e132c26c3b4d30be10c568a3166374758ab1b61b64f8cb2c428c538831ce34c5b8d116614a509ae13e39c7684d0a71da548728ed2c43d8ab14a1da508d71a24c85b83b0ba11c3586f0a621c6b8a714636c3149f12a284548e9132678e3)
closed_54_34)

set_option maxHeartbeats 8000000 in
private theorem closed_54_36 : ClosedState 54 238 (0x1000000000040000000000000, 0x8000000000000000008402f00000000000000000000000) :=
(br 100
(k 8 29 0x2b41286794a3947387199a538e105694e24c739963ac418d309a36c2e8538cf1120ec4288b1d636c6b852996478749da09216c428891622b47588b1b635c6593e13e32c8d0e51da3841d8831161ec668d71d2234679221963ac768931063a46d8d32743b4738d30b6234458d71d636c991ba15a27c678e911a334728e10d72746e827ccb1ce33c9928c3b46b8d915a36c6e8a32cc1a627ca719614e678b313a36c6b833ca7132518dd28405b334e71263ac428cb1662c4708db1423746b9520891c22c44f9da3ac408a50d624c658a315236c6e9561d239c4f8d70ed264568a515236c4686b9422ac588cf196364af)
closed_54_35)

set_option maxHeartbeats 8000000 in
private theorem closed_54_37 : ClosedState 54 238 (0x1000000000000040000000000000, 0x8000000000000000080417f20000000000000000000000) :=
(br 107
(k 7 23 0x1261dc538dd19e32c4a9621d46f88310e23c32c5b8dd27c3744a88f1a24c8e51c21d23acb50d116e3ac428e11ba3946694216e32c0f86110a20c7286889f2d44c8e12940ca284528e92dc6993a1a62943c8831961c46888519a45889)
(k 8 27 0xe31da3c86f8ed2742b86e8fe36c334a70e6394708d30df1ca528658cd1d62744486b1a224c3747506b1264c88114a1f4254689ca0dd0ac7f04f9d2508e11c636cb511613616c458670cb21c36c8f1121cc32c850cb1d4508930e534c748a503740d32c6994e07093655873112374538e337cad04a8a11da1dc669be1941386b0a238c25466922214528e90cd20c708931a63ac34c718a514209c388811d61aca71ca588658b519a5482d4b10e6214338d31ca374538ed1b63444588d1be67816a658e914a3c88b19a2143389d19e1d2418749be3b4344679ca11e2b41e44e87f16a658a90e21746f8cd1d6394ab0718990ae528711221ec558cf15a394d30e915a394768cf1d65096e0cb2b45b8cd0a91bc5288106f1523a4408db14a5388302944c8ce6f8ed1062a4ab09f2c4156338d31621443747111e33c3748114a468e30d31ba344528ab16e1a24a8b119e50885122384c7))

set_option maxHeartbeats 8000000 in
private theorem closed_54_38 : ClosedState 54 238 (0x1000000000000040000000000000, 0x8000000000000000080417f00000000000000000000000) :=
(br 89
(k 7 26 0x33412c3b94a26c3e85b93e1844783a4a521c5383b8d11c4398850d726472835ce92d43442943287f1a25b89910a22c308a70e21cca11563b44a8d30cd1ae678748e51565686b8cf1da14c3b89b156344c70ed1d635ca90478df33ce1)
closed_54_37)

set_option maxHeartbeats 8000000 in
private theorem closed_54_39 : ClosedState 54 238 (0x1000000000000040000000000000, 0x8000000000000000080407f00000000000000000000000) :=
(br 100
(k 6 14 0x156658df04e8cf32c6f871952538a10df162528758e31c234c458dd2b436c678831ba284558e112635c5889110a638b3)
closed_54_38)

set_option maxHeartbeats 8000000 in
private theorem closed_54_40 : ClosedState 54 238 (0x1000000000000040000000000000, 0x8000000000000000080403f00000000000000000000000) :=
(br 98
(k 7 19 0x1ba2d49f1c236c27c8b1be3246b86f83d0f22346888f1d234c37ca11921ae548db2942d46e8850e224c2885b11e1ec508cd1ae538eb0c91a236c728c72ac35c6689112622c748748cd29c418851be3443a8418cd294638758751065585288314e508e52dc3ac6886f96e2a44a8650fa2ac638d31c2324b3)
closed_54_39)

set_option maxHeartbeats 8000000 in
private theorem closed_54_41 : ClosedState 54 238 (0x1000000000000040000000000000, 0x8000000000000000080003f00000000000000000000000) :=
(br 106
(k 7 21 0x16633c728e11be32c1a6598cb25432c9d0cf244648e30e510e22c668cb1363ac398c91c656832cb519a324890e1192294c71b619e32c8d09d196548568470ae204268750ba1a6448a906a2cc388cf162394418c71da334b70c91c234cc5)
closed_54_40)

set_option maxHeartbeats 8000000 in
private theorem closed_54_42 : ClosedState 54 238 (0x1000000000000040000000000000, 0x8000000000000000000003f00000000000000000000000) :=
(br 115
(k 0 0 0x0)
closed_54_41)

set_option maxHeartbeats 8000000 in
private theorem closed_54_43 : ClosedState 54 238 (0x400000000000040000000000000, 0x8000000000000000003053f40000000000000000000000) :=
(br 89
(k 6 18 0xc50ee2a45b8ab19e39c698588cf0fe438588a70fa1fc4286718a3a46792a0e734c748ea1a623c679323b46f87387592a294468e910e264638f21a6568388e91a25785889919e344d7)
(k 8 25 0x1da38c6e8d31ce33c418d10e51d634c628e719e568658e5294394758c51da538384b704e19c32cc50d321c3ac911c629432c9b0eb106538cf0cb234768732a4748df07489533c6588b08d394394698df11e24c738cf2946895e0933a4488751da3446e84e89b0b229c3b8690b623c4886719e1f4728a51a25685689d1ba2944892e37c7098e0e531c3e8951c238c759321da1c41da38ce532c6386b11e31431ca50eb34434c718d12bc32ce10d318a1cc3f86318e548df1325583b4cb16e3943b46889d1c2638658d32a43947694e37c3a4688cb2bc384cf0e11d634c990af1a6394709565882944c8c71a2578971d62ac0eb1a6539d22443a87b0c6344558891c62a46798a394708748830be33c2e8631c224c768a51a2588cb21431c628630b2224748971963843ac638e92b44389d0c720431c7d0fe3745b8728eb1d23845b962264d7))

set_option maxHeartbeats 8000000 in
private theorem closed_54_44 : ClosedState 54 238 (0x400000000000040000000000000, 0x8000000000000000003053f00000000000000000000000) :=
(br 90
(k 7 18 0x688eb1da31c2dc558d10e9214b10931c6408710eb1ba1cc768c71c63a43f9121c6394d30d1384196728e11da38c748af18e3c8748c70e638c6e89b0e234c7095a1563b4438b114a1c4729321d23ac718611da2c46e9521da38ccf0499d629425ca70ce33c699661d615c3e8cb1121e4728cf11e0de4c8e11022dcd7)
closed_54_43)

set_option maxHeartbeats 8000000 in
private theorem closed_54_45 : ClosedState 54 238 (0x400000000000040000000000000, 0x8000000000000000001053f00000000000000000000000) :=
(br 109
(k 5 14 0x1ce32c728d70f22644a8d108f12a3146896620431ca50e52b4718e9)
closed_54_44)

set_option maxHeartbeats 8000000 in
private theorem closed_54_46 : ClosedState 54 238 (0x400000000000040000000000000, 0x8000000000000000001043f00000000000000000000000) :=
(br 100
(k 7 17 0x1be538930ee3945a8ed1d23446b8628d119635c3b95e1ca3ac628d30ba3447687295e36cab0d312a344558a51d635c3e8db26434c628891622ac528db1c6568dd0db10a264528890c22a42e8eb1a61b62b45491e2341a23a922374c70e71d629c4687d1b63b4b3)
closed_54_45)

set_option maxHeartbeats 8000000 in
private theorem closed_54_47 : ClosedState 54 238 (0x400000000000040000000000000, 0x8000000000000000001003f00000000000000000000000) :=
(br 102
(k 5 14 0xe91ca33c408eb1c2428e71da1662c4728ed0e23aca718e0a92ac738ad32c5b8e3)
closed_54_46)

set_option maxHeartbeats 8000000 in
private theorem closed_54_48 : ClosedState 54 238 (0x100000000000040000000000000, 0x8000000000000000603c47f22000000000000000000000) :=
(br 84
(k 5 15 0xe10c912a21c4888314623c588dd16e6f8b51d211e3846e9a60cb31c6988d15e17c5b86913226ca5)
(k 8 25 0x18e658e91be498394cb18e3849b09b39c1c209c6f87b0ae18ca10ce2743b8c90c934c37c931161ca4a8e72bc374648e10c72c4428728710d216c3e8790c624c6486713a254af1ce4c8748cf0e510624c748d32b46f91e1ba22c478e90e934c3b8991ce438708648e11be194af11e2541ec6388f19e568459ce3a4438b528c0dd2c4749421bc7385a8e31d24d87b0ee16226c578f223c1be418e311e39438c699261dcad0b511e388589161c632c2388313639c950e51c61e43f88b264136508b528cb70950a110a3844a8e3196274338872c4478b50b71ca39c6e8c934c8d0e51ce31c4a8c91ba384679221c6384394ad0ea26c748698af0fa2045196a1c222c4d88f16a39c7489328431c4c8770ea26c568e11d26786791a1d21c2678728ea1d23949d1c6588578e711e15c3a47509a264568cf2dca5))

set_option maxHeartbeats 8000000 in
private theorem closed_54_49 : ClosedState 54 238 (0x100000000000040000000000000, 0x8000000000000000603c47f20000000000000000000000) :=
(br 85
(k 6 20 0x478e716a2dc579964a859073996438991c61ce2d4a3116294468d306f96e488638a30f62946988f2b42b4638e1065254168730ea0c737c990439be4d88d106588c9)
closed_54_48)

set_option maxHeartbeats 8000000 in
private theorem closed_54_50 : ClosedState 54 238 (0x100000000000040000000000000, 0x8000000000000000603c47f00000000000000000000000) :=
(br 89
(k 6 18 0x5b8c939c70839cb71d228c4189d15a2c4528e1192728568830fe33c358810e9234648190e62a4508a31ba5a8639561c2394d30ad03a2643887093624c4e88f1121a4548d30fe284af)
closed_54_49)

set_option maxHeartbeats 8000000 in
private theorem closed_54_51 : ClosedState 54 238 (0x100000000000040000000000000, 0x8000000000000000403c47f00000000000000000000000) :=
(br 117
(k 5 13 0x18e2d43886f8cf2044688910a34c738a31661666e8e9)
closed_54_50)

set_option maxHeartbeats 8000000 in
private theorem closed_54_52 : ClosedState 54 238 (0x100000000000040000000000000, 0x8000000000000000403c43f00000000000000000000000) :=
(br 98
(k 7 23 0x2bcc91c238c3b8709261a44887596634c438e91ce1663a8a90af1a6324718752c424c698df07295e24cc91223ac548e728415e568e92941d6678e71d23946f8af23c37c5792a15a558718a51565b85b8e31422c44a8ab12634c8d)
closed_54_51)

set_option maxHeartbeats 8000000 in
private theorem closed_54_53 : ClosedState 54 238 (0x100000000000040000000000000, 0x8000000000000000401c43f00000000000000000000000) :=
(br 109
(k 4 8 0x3ac428c91a61a617c4a95e22c528e3)
closed_54_52)

set_option maxHeartbeats 8000000 in
private theorem closed_54_54 : ClosedState 54 238 (0x100000000000040000000000000, 0x8000000000000000001c43f00000000000000000000000) :=
(br 118
(k 5 15 0x16e3742c8cb0ba0f4238ab162384384e51b638c648e9)
closed_54_53)

set_option maxHeartbeats 8000000 in
private theorem closed_54_55 : ClosedState 54 238 (0x100000000000040000000000000, 0x8000000000000000001c03f00000000000000000000000) :=
(br 102
(k 7 20 0x1ba31c3485305b99637c3b88d264738a914215a488c51d21d21cc728dd1c236c890c72d426c548a31c236ca50dd34c75831ccb132106738ad0f63ac628870c234c21cb114a384ab0728e9214508911120ec5a8a30fa2a4558eb1b6598e3)
closed_54_54)

set_option maxHeartbeats 8000000 in
private theorem closed_54_56 : ClosedState 54 238 (0x100000000000040000000000000, 0x8000000000000000001403f00000000000000000000000) :=
(br 107
(k 7 23 0x1be23c31c628af25437c8704a8c537c4596e20c768e519a39c3347294a1fc1566f84b1ce3b43f8b710622c728cd284334719321da394638c92c44485b8df2347482dca51d21446396a16e2b4638890fe2d4648e92cc6d8cf)
closed_54_55)

set_option maxHeartbeats 8000000 in
private theorem closed_54_57 : ClosedState 54 238 (0x40000000000040000000000000, 0x8000000000000000021513f00000000000000000000000) :=
(br 85
(k 6 16 0xd339ca914a2cc728b71ae06714637ccb152488a710a1ca21c5a8a31525886b8659ca28c548e728439c99024c491e4eb0a90be2343d8b116a3ace1)
(k 8 25 0x5a8c716e2446786f1461c44a92639c16a184728290e6498950a21c4448e72342347694216a2dcdd1320568b7124793ac6f83c9520ce1e4748851da23c3ace516a234e10b319e19e4d8768f61ac438b70e210a3a4398872046e8991c22a4729a61ca19e598598ed16e4083acb30ae0bc1388f12e1ac728e12843a4678771362b44b8e116e628a70e119e5a8c70699265494a18a394408dd16625c7583ac8533c1be3acb31a63842c8ed1f41d6598d31da4f8708631da29c3749f1ca5085b96a2a4374698eb264639620810ae19c9b14617c2cc6f06522437c5192225c4a834c851d47283d91e1661443a8291d63946e93e1be468870728ed21439462942528314a12a4639b60638ce5b87f15a28c6f8708ad18e2dca50e71ca1ec698a115231c6f8a529c3a4628dd14e31c6d96a3ac1ba28c639be3acb132c34c728a71da2cc3ac9711e31c6f8519221ca3b47394236c32c2cca11be3b46d94a264d7))

set_option maxHeartbeats 8000000 in
private theorem closed_54_58 : ClosedState 54 238 (0x40000000000040000000000000, 0x8000000000000000021503f00000000000000000000000) :=
(br 100
(k 6 20 0x6787124c738c70c21ac708db0672844285189337c488a90db152698708a91ae3ac6d8290c22146994a39437c519621ae3b4398d314a3945994e1c2394ab)
closed_54_57)

set_option maxHeartbeats 8000000 in
private theorem closed_54_59 : ClosedState 54 238 (0x40000000000040000000000000, 0x8000000000000000001503f00000000000000000000000) :=
(br 113
(k 0 0 0x0)
closed_54_58)

set_option maxHeartbeats 8000000 in
private theorem closed_54_60 : ClosedState 54 238 (0x10000000000040000000000000, 0x8000000000000000401743f02000000000000000000000) :=
(br 117
(k 6 19 0xd725c638f20738e2569160c71b6568ee2941966b8f620c2a47191e31439c6f94624436c6291a3844e86b8b51b639c4a88d1462447093e1d259885)
(k 8 31 0x679be36c2d8610e2204488d71d20a11d26d8e507611c4f91a39c6e8c511620c3a44e89f1ae3146e88b09e1844894619e1ec6b8750a2274932bc7183a46d95e32c32c718831d222ca10fa24c18a6f93e35cb109312228c6b8518d72c46590a2541b66f8e50c51ca39c6b95e19639c850450be24c248e91ce194679425286b8e91ca162468749c639c6e98e0af29c518e310a35c6e89d0de0e42046d82910e31c518a51621f427c578a318e508dd1d26f8cb2b41b618c518930ee23c53825ce532c39ca51ae5786f8e9196569320db2b4228a519e2c44189313208a1e43288115a28c3e89314219e488831ba6f8d72a422c338af19e2b4588d714e29429c4784b0f633c3e9ca36c629660c716635c2586f0f61f42789d08239ce915a07d19e39c3484f0922bc53853394cb0658a51ce728c71ae4c8a914636cb50df13233c1ae294519be548b51ba3a4e1))

set_option maxHeartbeats 8000000 in
private theorem closed_54_61 : ClosedState 54 238 (0x10000000000040000000000000, 0x8000000000000000401543f02000000000000000000000) :=
(br 105
(k 7 18 0xcb1be18a39caf1b619e39ca10cb1be3ac4794a3845a8658df15e10c288a516a35c6294e2cc638628970b21cc3486f10a29c588739423846587b2b418a39ccb0e72b42587b1423846d88d22c1ce5692a1d627c708e70f64c8e5)
closed_54_60)

set_option maxHeartbeats 8000000 in
private theorem closed_54_62 : ClosedState 54 238 (0x10000000000040000000000000, 0x8000000000000000401543f00000000000000000000000) :=
(br 85
(k 6 16 0x314e532c568d71ba20c6d8659520cb394628db1ae528af18e1ca2d4a313215a23c1f8a913231c598db3ac394e1)
closed_54_61)

set_option maxHeartbeats 8000000 in
private theorem closed_54_63 : ClosedState 54 238 (0x10000000000040000000000000, 0x8000000000000000001543f00000000000000000000000) :=
(br 118
(k 3 4 0xa71626f8e9)
closed_54_62)

set_option maxHeartbeats 8000000 in
private theorem closed_54_64 : ClosedState 54 238 (0x4000000000040000000000000, 0x8000000000000000003f53f00000000000000000000000) :=
(br 85
(k 5 15 0x2dce50ea718cb0eb2744f826c739c632c5189713e29cad18e2bc31cb1166196548a5)
(k 8 27 0x1d2126658771ba27c708728638e532c3c8eb0c711e32c218850d222c6789d24c3884d88f10e25c7d0ee37c7689f2dc374738ed1c237c678632bc1c20a63a4e511e39c458790c624caf19e4881ca27ce111a26cb71be0893946e8df1c2658e32842d42d85715e1944e8579421c2638df0e116a6594616e33c2dc6913619e5787592227c6f8498af1f4384c70df11618c518ed19e38ccb2c42c4758970b133c4e89f0fe1d2738631423b4a707196e1d42985f14618e23c4393e1dc498cf0a325c6f8758c712e588728b51c2658a72b437c3a8ed10a2bc4587b11e21c384c712a28c538384e92d4568cf0852c4b30709262bc478cb0cf0b225c4193a22c538870930e22044d8e139c748ed07594639c748b71967182dceb13629c308ed15e37ca12941d24987513638c38c6e8eb33c37c748e32c45186f8e92944f8748cf15e284718b132ca9))

set_option maxHeartbeats 8000000 in
private theorem closed_54_65 : ClosedState 54 238 (0x4000000000040000000000000, 0x8000000000000000001f53f00000000000000000000000) :=
(br 109
(k 5 15 0x394638a7162374658ed14623c528728a32ac15633c6e9ca37ca10df1ce5481e4589ca468e9)
closed_54_64)

set_option maxHeartbeats 8000000 in
private theorem closed_54_66 : ClosedState 54 238 (0x4000000000040000000000000, 0x8000000000000000001d53f00000000000000000000000) :=
(br 105
(k 6 20 0x3a46387b1ba2cc4582c4df1d24f88d15638c1846f89715e2a42c86b1d229ccb06d90e2c43c86b12a234758e919e48825463883284758e90d621c284758e91c43a47911a1da15c759221da548cf15e2cc5594a19e568e5)
closed_54_65)

set_option maxHeartbeats 8000000 in
private theorem closed_54_67 : ClosedState 54 238 (0x4000000000040000000000000, 0x8000000000000000001553f00000000000000000000000) :=
(br 107
(k 6 22 0x2dca10a524c4385914e39c31cad08b12a1dca30e71f4449d62bc658dd1da1d65884a8831ce3b4678c7244374758e334c34c3ac890622043f8e72d46d8e1)
closed_54_66)

set_option maxHeartbeats 8000000 in
private theorem closed_54_68 : ClosedState 54 238 (0x40000000000000, 0x80000000000000000017d7f00000000000000000000000) :=
(br 101
(k 8 29 0xaf2444c8e916e1d2758730638731ae28cdf1d636ca1038c498910ee20c871326e8711b614c328ed1420759266e8e31d23b44892a09537caf06f8e30f61043e8a11566e84f1b65386f8ed31c2344a8dd15e6b8b72c41d631c8b15e13a3ac6e8468b720c298ab0e62bc3392a1d64986b0e929c3ac7d0769d6518758b70be0f4518670ea35c0c8451023b4a11b65a839c7698e29c558db25c21c238e71ae36c558eb39419c508a314e1f45591e1ae146578991ce15639ca713a3a42844687d15e2ac5196a2dc37c7496227ca507598e1d65a8a515e28c5589f1b635c6f95204c8e33947587198e1d43f81a1d6518db0b71b638c4d87f1165087593e2c4154a51525681f4738951266f8eb16e3b4e1)
(k 7 23 0xe137c7587596a2c4152518b71c63ac39ce91be1c639c59875936294ad0dd35c3747389b1c61ba6b8738ad1fc4b8738ad23c529420e21ec538ed0fa3ac3a8ad10235c528870e927c3a4831323741ae459562a46d96a0e935c6d8af16a1ae508a50e92b44f8b71be3ac45962384c7))

set_option maxHeartbeats 8000000 in
private theorem closed_54_69 : ClosedState 54 238 (0x40000000000000, 0x8000000000000000001757f00000000000000000000000) :=
(br 103
(k 8 24 0xe51421fc768d718e384dd0b305b9be708871ce3a4a50df29c758758759062bc638438ea1c64687694e1e428ca508935c4f8b31b65a83ace91da2947089f0eb2d4598d72a43a46587710628c508b31b62dc5489b04a8b337ce10970d224c4d87f1ce32c3c8a318e3a4a51ae56838ca31d20845b87f0e21f44a85790e18c3947593a1dc12a759960cb3aca70659d654832ceb1ca6b835c5388b16a7593e0a13a46d8a7196528ad1661d22b45998e384b1)
closed_54_68)

set_option maxHeartbeats 8000000 in
private theorem closed_54_70 : ClosedState 54 238 (0x40000000000000, 0x8000000000000000001557f00000000000000000000000) :=
(br 105
(k 8 25 0xc716e3843a4658911361d4428df16e2bc7096223c0af1d6748dd13e1a4508e31c26389114e26c428cb2a41d25b87099616e458a7156528748b710a2445588913232cd71ce1d63a45388f1be39c7095a11211c578588589261c44689b1021dc4385d3b4738ab05794a2ac9f1c61d20a711e3b4e91ce6389f25413e748990d61bc7385116e6b87b0e337423c6b8dd38429cad2d41622dc4a8b53846e88511e29c738a51da5981da7489f2a4358709620b7166508610d621c498af14e26c7694a2d46f8e70df16e2cc588850a508a24c2f8590f61545488f3a43c8b52b4cf05899e3b4548c710e22c558e71ba6d8e5)
closed_54_69)

set_option maxHeartbeats 8000000 in
private theorem closed_54_71 : ClosedState 54 238 (0x40000000000000, 0x8000000000000000001553f00000000000000000000000) :=
(br 98
closed_54_67
closed_54_70)

set_option maxHeartbeats 8000000 in
private theorem closed_54 : ClosedState 54 238 (0x40000000000000, 0x8000000000000000000000000000000000000000000000) :=
(br 97
(k 0 0 0x0)
(br 92
(br 103
(k 8 36 0x1a64d8dd0851161dc3e8c51ba26c378891aa1cca70ce2644b87498e2dc36c598e11aa1dcb113a0c73a45b89d1ce1d2274b31025086f8d31b6578398d52a42cc3f8b115e1dc348db152438458b713a16e588891aa2a44d8af16621c951da1622cc768d50e62a44a8e11a639c6d9b22d437c6c8a90e639c4d8eb1b66884a85d0d615c408a91c21143e8d115e3543ac771b23143acb114236c768b532c3746d8e91c23b4c90df1ce26c758791163a46586f0d52045882bcdf1d64c8a11b60f222ca50eb25c5a89d192374bb0cb1d21cc3c89b0eb2ec208a11022cc3e8af19225c6d8d90a52c43a4a71da1be548c50df31c5a93e1a63a434c9b1621dc384a916a364364db1961d24f84b8b52ecad0e914e18a2d49f12a0eb36c991a22b4578e10e92ec5b8df1aa608768e91a23844d8748ed136384a11ce324bf04f8d3204588eb12a31c5082cce91d64d8bf1b62ec2fc6a887304cd)
(br 104
(k 8 31 0xd31c65584b1c21d4428db1961562343a8db1c2324951320952bc9d02ac5f37c6d9063041063846d95e32c6f1ba3ac668e70ad1c22c4298c11ba4d86e8e31c236c6a96a0be39c3a8ad1163547691e1ce728728df0be21c264e719a3043347695615e5a8658db1d639cbd1aa518354df1c23b44d8cd0561aa518b51ce5f85f8a30be22c588e31aa384568e529422c4188f1aa39438c9b17e1121d45588b254394a30ad12a5881ca4d88a2b4558e32646585194a5b83ac851b237c4e8af1962c45188f1da1be5f8b51c2638708e70e2214488ad0e723c638b71d616e528a31da354609521b63346c89d13228c4587118e1f4528bd0f62c4648e1156354b308b19617c3a8870bf1c22b46596226c5987b12236c758d919a374bb)
(br 105
(k 8 31 0x38c5f29c3d8e90e32ac37c870e71d23546696e2542c4790e31b623c438811921844583b0ae1ec268fa0a737c188490fa22c3f8e919223c970a71c61c42688f10e4d86f88b19a6586d8b314e6084685f08e2441788f0d62cc3a87396e22c38c6d99a1ce608718fa1be22ccb2247586d8e909a154658cd1be2cc6498a0ea39c748c91163ac4794a0892cc3a46d94e25c558610d632c6287d14a38ca915a0e317c5695e1ce3a4628ab1962b46d8af2d41c6488ad19a2dc599ba1d239c6e9b216a2a42f88111a294628a715e26c718c9166374c70b11b623c3d8758e71e43e88b1ba2dc39c758b11be1d44595a3241926f95e0ad39c628af26c1927598e1b65487388916236ccd0c52946c97a0af38c748a116a23c5486b14a2f46e8cd1b25f8e5)
(br 106
(k 8 31 0x1ca5d8831225f88f0ce334388e91c629c6d8c50fe25c37c8d1361d2598668a739c3945986f9761a4448ee0ab0c21c4468c517c3c8b32bc39c7088d15e1b62cc790e725422c6d97e37cc10db14a224468e118a3a45d8e73641c6558bf0f6364748b30ae2ec6d96a0c625c5f8470e21fc738951363845595a1be6e81ec378c51c64a85d8f225c768cd16a176488dd1d229c38cad2a412e38c21827162334e51c239c598a918a374b70af0d91c22a49b0961c6488b10e925c668718db2ac37c770ab1f437ca70db2cc2cc6d932374bd0cd1ce2ec5a8bd1c6324cb)
closed_54_8))))
(br 93
(br 110
(k 0 0 0x0)
(br 104
(k 8 28 0x2a4e11d61ae1bc708be1ec37c728ea1ca4584712a1c22bc911da15e608354af1665f8728eb1da4d82fc709262bc9d06a8e124c429461da2bc138bf1be35ca10ed18236c4887310e2546a91a0e115e728df1aa2fc3848d1b63b4b10eb1ae6c8588910ed35c438891aa19e4696e15e3942388d1462244e89b0de3845987d1b236cc50eb1be2bc45837ceb2445b8ed1b21d6384ad1821ae6295609b3946c8c50e63845f8db1462acb50731d63146a89d1da2ac3947695e1ca3b4679622d4458b332417c5b88d0fa08c258491163a45189b1422c44e84d1922645a8d91ae36c5997a1921bc5b8410ae33c5685b10e2d4608d51b22f4709960ed304cd)
closed_54_15))
(br 94
(br 106
(k 8 24 0xc51ba394668b51be21c6c8e11d21ca384738df1b25f8748db1ba2fc3187b106334a70b117e31c6c8c510e3a4538e51b65684e8eb1061fc3887b10a29c6d8b519a598749ae1b61fc158eb10e0ea4e8a91ae1a6224ad02b2fcab0b31b22acaf0d91362743888714e2ac598e719a3146b96e1ba29c7486997e21c598df0eb2ac3947595a1ca5b8d70b72749307296e234318af15a21c6b8ab1ce3ac6f87089d1be234588d724c3885b9523744c8cd2441be3ac930be23c3e88515a35c7388115e2646e8db1d22dcd10eb1c239c688d71b639419a758e529c6c85b9361ba35ca915e37cc10df16a3a44d87d15a1ca37c9110a2a44c8dd1c23146c9c61d6374588871ca35c668ab1b61d6374588c51a62ac910e526c3146d8b72743aca71c6344cb)
(br 98
(k 7 21 0xab1ca36c658a90e71b62044b8eb162384c70e11ca1e4498eb2441c2658e90fe38c758ab0ee4e8728911d61d6648a91da5185189713e3b4558cb1c236ca515e1ca28c7487f1565b83ac651020bc208c71062b43b8891622dc738af1d26f8588dd1c22dc6d9660eb37c578ed1ce6886f8b314a22c638d115a3ac4d88d1b6394d30d318e32c4e88b1ce29c718ab1b66b85b8eb1d236c648df16634c2dcd111e384d9)
closed_54_22))
(br 95
closed_54_29
(br 96
(br 111
(k 0 0 0x0)
(br 106
(k 7 19 0x2dc738538e72543c88b1ba2c43a86e8e70b71ce4a8792443b47388b1625583a8b71b238cc51a236c3b46c8b70ea36c698e12cc2dc7689b07a34c719521922ac4d8c51622cc6c95e1ce394628e11b66b8728d733c39c39c5992a384648a919e38ccd)
closed_54_36))
(br 108
closed_54_42
(br 106
closed_54_47
(br 104
closed_54_56
(br 102
closed_54_59
(br 100
closed_54_63
closed_54_71)))))))))))
end Case54
namespace Case55
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 55 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 55 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 55 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 55 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 55 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_55_0 : ClosedState 55 238 (0x10080000000080000000000000, 0x4000000000000000000008000000000000000000000000) :=
(br 106
(k 5 18 0xd30d91223c8d718a17c3088f14e19a4f8b104d9b24e8c30cb16234c539522d427c6c8a92bc688bf)
(k 8 27 0x32c628830f61d45e8b3116214408d714213a23c2789913e3a470841196234769d633c32c708cf14e35ca90eb12215c6b8bf1521ec5e8a10fa33c708e937c3ac4e8a10eb1d26f8a913e1ec468758ed38c364cf25c32c678e31ae5886c8bd0f61dc6b88315a264428671162a44f96a39c35c4788916a25c658e31ce3844a8a71d2618738590d61d4598e11be2f4678ab1322a4758c334c3ac6c8811c229c678870e6144328b50cf1a43d8d31ce38c3147192e2a42f4738c52cc2749f0e32c4274c328c37c698a30822ac718cf14230c659a21d617a364c510a37c2f49f0e60c526c4194629c468d30bd2645487499e19e658559a21d23b44e942196344679625d82f4468cf3144f8d713234c658a30ea2b4588d11ce30c548d92bc3b4448791be1ec708cf1761ce3984e9460bd3a4ab15e1ce618a91b234c39c6794e2b42b4b308f35ccd))

set_option maxHeartbeats 8000000 in
private theorem closed_55_1 : ClosedState 55 238 (0x20080000000080000000000000, 0x4000000000000000000018000000000000000000000000) :=
(br 93
(k 6 19 0xd91ca3a4708911a623c364cd0cd18a538728e91c65e8668d311a38c5e8e727c364398fe2c4758759421d23aca919e19e68899)
(k 8 28 0x1da2b430ce51c23ac3ac748a50a523c4087b1c235c6d85391a1ac4b99a0b235c4f87d0ea25c2187b0d63a4708db1c63f8728cd1d2384448a51b2578728d915a39c469a21b23b46d8891a25981ca3640d2b4d30cd1b61e4708a51863acb90e91ca1ec5c89514a1dc4f8d3166384394618e91b21cc4a94e3ac6b95219a3944a8e11063a43f86d9020645c8890be1b2394af0ad1ca2bc731a61b23b4448af11e1f42f87b1a619c748811c62e4910cd35c394578d71aa549561c63a4708b91a60f4738eb1da2946897e1c639c768a92c438c6b8e91c225c688b91d629c6d8ed14a67833ce51d630c5f8871362e44f8d71622946894226411e2ace91b20ec1e84f1da35c708db12e354448b31721ca508e319e2645898a1a63944783d1562843949713621c768c50e515222c3f8cd1724888112a2944c8e315a33cbd))

set_option maxHeartbeats 8000000 in
private theorem closed_55_2 : ClosedState 55 238 (0x80000000080000000000000, 0x4000000000000000001f3a200000000000000000000000) :=
(br 102
(k 7 20 0x328a313a0745589914a394678e10c620c1e45291212e1344a87f19e274318890f22cc4689f2f42145e8df0c536c67883166166314ab1dc132708ed1822245988d1521a45c94e1d63a44e8ed39c26c3b8691122a4608e71321e47087098a294af0db0f25a85988912229c5289917239cad)
(k 8 26 0x1c27283b4e51362cc5e8e31b6608df0b91c23946f8384df2f4518ed14a264bf0ed1b62fc6f8a10e71be36c5f9ca4180fe5e9b6538428768a51be608170db1c227c3b87d0e622c4b883112294768c12f4538758ed23c489521d6748728b91d64681d63b4a90ea1cc418891b62cc850a51c2508214eb29c284a30709424b8e30df2f420c3a8db1822fcb933c21421c488ed172728811122cc1c2429be38c7396207297e678710ea27c4b8a910e22c4d8ab1ce3a46d96a0df1421c4528911123a45385119e234b911e20471836cbf1421f49d0b91b62044789d1662247192e19e37c768b306626c718e93ac142728eb1c62f4529561d238cb53142440e12f4768c51b66f97e2347386294e26c36cb50384df2fcb909118a5287092a5686d8e10e51be5c86f8e520c36c8b0e50f22745a8df26c36ceb1d22b43847585b0fa18c528851123a4558b51622b4c50e339caf))

set_option maxHeartbeats 8000000 in
private theorem closed_55_3 : ClosedState 55 238 (0x80000000080000000000000, 0x4000000000000000000f3a200000000000000000000000) :=
(br 108
(k 7 25 0x10e10a5585d11e27c728c50fa5f8ed07597e598558e91b63a84887b10e36c6f8ad1da3b82ac5997e5083b46d8bf2f43b8df15a4d85f838cbf17a2ac5f0fe044438db1d6518748c510a2847594a1da2cc749520f62846d89b17a418758e916621c328ad1ca28c4d8770bf20c769160eb314768831d26686f8e517a2d43d8cd33c2fc3289f10a1445e8ab1663b45087514a36c6f98204e89138cbf19e588e7)
closed_55_2)

set_option maxHeartbeats 8000000 in
private theorem closed_55_4 : ClosedState 55 238 (0x80000000080000000000000, 0x400000000000000000073a200000000000000000000000) :=
(br 107
(k 7 22 0xe317a1f43a83ac811c662850838c7926c26c8710a20c1e48b0ea304739b21b62141587912a384398e323c3043387511a2544c8c517a1f4738e11b638ca70d910a2bc6099e05e9b23c8c111a254458751063a4738cf1b65986f9563b40db3ac7908a20c3e8e71da668ad0cd0762045e8390c61d4598254eb3043ac9f1d22b4528e117e5c839cd91c22d4b1)
closed_55_3)

set_option maxHeartbeats 8000000 in
private theorem closed_55_5 : ClosedState 55 238 (0x80000000080000000000000, 0x400000000000000000033a200000000000000000000000) :=
(br 106
(k 7 21 0x6687b0e61ce1ce3289520c384bd11a1c23f87294e38c3647394a06089d3946d9b22f4528e72fc2cc708790f62442f8729362c45f8a50ee22cb90bd2ac364cf0d912e2344a9520a538c6787513e334548b117e22c6d96a19e2c4718b535c6285987918a2d4558e11da35ceb07284d1362b45a8cf0ee718cd13a1643c8c51ae3ac548e7162364af)
closed_55_4)

set_option maxHeartbeats 8000000 in
private theorem closed_55_6 : ClosedState 55 238 (0x80000000080000000000000, 0x400000000000000000013a200000000000000000000000) :=
(br 105
(k 7 25 0x2a4468590fa36c7494e2fc718df0d71322546f97206d972738df1c22a4750b922c38c398871d63a44c8a92241524299e1ce6a86d95e1c627c548cf1b65a82646d9ce2fc708cf2f437c5a8cd1d235c538c117a5586a8751c21ce354b311e2a4458db1d21726792e0d53846d88d13237c5c85792e588738e11ae2d4398ab0e22a45895a1d2214568e717a6c8e5)
closed_55_5)

set_option maxHeartbeats 8000000 in
private theorem closed_55_7 : ClosedState 55 238 (0x80000000080000000000000, 0x400000000000000000003a200000000000000000000000) :=
(br 104
(k 7 29 0x34c2089b0b62444387f1d2264538db1da234e31ce33434c890ea0821d45a8e729422c698251b62c4468a70f21b22947313226c628e91da478e50698ed13228ce71ca38c6c8738ed1c65289b0d3234578df3043b44089916a28c738e909b394a104c9ca38c6f8e914a678738e91da5f82b4698cf1be1d45f9b22844c8c11da2bcab06b88518a6c8e71b6304669660c10ca17c4d9ce38c5788b1ca2ac2acdf17e294679721ce35c6287716636cd5)
closed_55_6)

set_option maxHeartbeats 8000000 in
private theorem closed_55_8 : ClosedState 55 238 (0x80000000080000000000000, 0x4000000000000000000038200000000000000000000000) :=
(br 97
(k 8 24 0x16237c5f82e8b11ce38c3588f274768738db0fa254768e1284394718b111223c7592e13a2fc3d85113e3ac588ed28c7487394a1b63b46f8e92a436c7196a0b51d2718e11ca2a46c8db2bc3048d0ed15236c578b31b2294cd0df14a2bc5a8e11ca568538ad17e384769aa0db384758e91ce37c729a61ca27c508db1161be6088f11229c758508eb274548589a61ca384970e526c384ad14a2346a9721d23945c8db1da38c6a9a21ce2cc3e87915a2d4468e11be2e4718ed1aa36cd7)
closed_55_7)

set_option maxHeartbeats 8000000 in
private theorem closed_55_9 : ClosedState 55 238 (0x100000000080000000000000, 0x4000000000000000002fe0080000000000000000000000) :=
(br 94
(k 7 25 0xab0ea104448810fa2647089d1ca39c1c23944c89d1466f8750a22045087d1d25f8718c52440d6384df1ca568558bf0fa1d4448e113a1cc458ed1d654838c5f9ba4987593e25c4d88d0508bf37c70897156204518a91122344f8a51ba618a702ac589be1f44c8a7102384bf1d63144f89512e2344889b2bc37cb3)
(k 8 23 0x718af1163a4758b31da15e39c468e11ca6e89113e37c1d6748749be1be2cc9f1761ca488708bb28c37caf31424c528bb06f9c64f85d91a2b44285d94e3743a4a315e2a4588e131c38c6388f1ce1ac37c6088f14a20c6389328437c6088f21c5186f8c10fe27c479022b4538750738eb37c6396226c468728ed14224c7187b16229ce10ed13e2741f8510d22944d88d0ea384b30df0ba234538ad1022ac3a8b510a26c608ed18e6e9860e337c3a88913a3a4768718ed1c26386389d16a214a306098e39c9304c9be31c498a116a254418a31ca2ac448912bc3047094e0ab394639ba26c394638a11122744d8ab1da3049f0570f61ac3f87915a2444e86706a1dc528c71da2844f88f12626c6e9620e307e2acdf1462a44488111a23c4f89b142294538dd30cbf))

set_option maxHeartbeats 8000000 in
private theorem closed_55_10 : ClosedState 55 238 (0x100000000080000000000000, 0x4000000000000000000fe0080000000000000000000000) :=
(br 109
(k 6 19 0x3ac7283ac458a915e2aca315a0e728ca12f43acc313e204748b317e1ca28c618b315e6085f8b10b61f4618e11d66381fc5e8a7176518e9314284ed)
closed_55_9)

set_option maxHeartbeats 8000000 in
private theorem closed_55_11 : ClosedState 55 238 (0x100000000080000000000000, 0x40000000000000000007e0080000000000000000000000) :=
(br 107
(k 7 28 0x11e1d23b46e8e131c3b86b12a2647187688518e4b8568f206195a728eb09331c538952442b4890e927c12e30c468e10f2498e620c408428c72d43f8708eb3043a4618e316a5f8568509821dc4885d16a3ac6e9761822641e85f17e384558ed36c3047095e1b6374768792cc5e8c5)
closed_55_10)

set_option maxHeartbeats 8000000 in
private theorem closed_55_12 : ClosedState 55 238 (0x100000000080000000000000, 0x40000000000000000003e0080000000000000000000000) :=
(br 106
(k 7 23 0x458850b22447188318a25c768428530ee2b46b8e91321be4b86b8fe2944d8ed0f2728dd09f1ae54838cdf1ae2cc4d8bf1022b43d8c51ba39caf0ab1663a46b8851021e45f96a05a92635ce51c62bc6e8ed1ce37cc10d72342145f9b61be184428e115a1d46b8891b6618a7)
closed_55_11)

set_option maxHeartbeats 8000000 in
private theorem closed_55_13 : ClosedState 55 238 (0x100000000080000000000000, 0x40000000000000000001e0080000000000000000000000) :=
(br 105
(k 7 20 0x1aa1aa718a31323a46b8748e31ae5387f0e31ba35cc50e337c2ac6b8992cc11a738df15a3146b8dd2ec24c7181b1d61fc4d9160d529c4c84794626c558eb15e22c609b60c537c6d8eb1ae2b4b10d512a2a46b8b130c30c6e8e31b6638748770f21b4518851aa29c4889b16a2a4618dd1b65f8758e70fe1ac3a87391a0811d62443b9ce3149b15e24c6e8738db2a42b46f8d51ba618bf0e718a374b31ae5e8e5)
closed_55_12)

set_option maxHeartbeats 8000000 in
private theorem closed_55_14 : ClosedState 55 238 (0x100000000080000000000000, 0x40000000000000000000e0080000000000000000000000) :=
(br 104
(k 8 27 0x7090a1ae1ba35cc724c24c518df2c46a8718991ae394428c70e51be5889d0d7384af07098e2ac1c26f8e32bc3a8b521c2c46a9ce16235c728c71ba1dc478e734c06b13a2d4af37c6e8e71da34c6b97e1a639c6a887106154708851d6468608ad1da35c638b10ad34c3b4a30b12bc6a8bf29c3ac6b8bf1a66d8568910fa20c398eb1160f42b8a30831ae5286912a2047084889511e34c4e8a721c3ac8d1622ac718bf1aa36cc306e9d63b4728ad17e30c9b0ab10e1c4638a30ee2fc4e8588ab2646087298627c3d89116a36c7588d14e1d64d8dd2ec28c6d8831ae17c4f8bb1c2354b3)
closed_55_13)

set_option maxHeartbeats 8000000 in
private theorem closed_55_15 : ClosedState 55 238 (0x100000000080000000000000, 0x4000000000000000000060080000000000000000000000) :=
(br 103
(k 8 24 0xe71d6234126458ce0845089b0ea093136758811da354739d23743c8748df11239c4d90e0eb3a49718608b1d625ce934c12e748d31361e43a8d6126214638a708e34c409820a537c7589d0f21d46988d1822ac3a47387711230c4083d1a64b8609421d2638b51ba5d86a9620be1243a8b31da6b8418b117626c608c31ae6886a88506a1fc3488313a2243a8d712a39c768d116a5f812e748671ce758b30f22c4438c31ba1d4698bf0eb2a4508ed1ae5e85d8af16626c6b8a71622ac638e11da314db)
closed_55_14)

set_option maxHeartbeats 8000000 in
private theorem closed_55_16 : ClosedState 55 238 (0x200000000080000000000000, 0x4000000000000000004be1180000000000000000000000) :=
(br 97
(k 6 19 0x528e71da748df1623842c4e30892d46d81ce389c6384538971b227c528db2f43945094624c18e4586910e3ac3e8d91b625c388851c229c8f0df1da39c728a526c2f4790db1ce2848d0e11924e8728bd1d2384ad)
(k 8 26 0x1263a437c768e90e92a447874922204718eb1c2638748e518e224368b117e234518a910638c31c468e50fa2fc4f8a9284598a53240bf31ce90c92cc718810fa4386f8e311a3b4738e536c1d62cc7687d1ca6f83ace11c62841d6299922d4438db28c1d66f8a313a3949b0a31925298a0e51d66486908a39c5a8758e321c388b110a2441d2738911d6324c714a1fc1da519c24b8738e90fe19c4c87497e204718e10749426489b14a538324388891b62447497e21c3a4a516a38c37c638e3284538eb06d946629560a12fc498e91b61d2384ab0e12941b64294e26cad0e514e25c3e8e110a2a4478ab06f98a3843e8e90709ca538b33242ac649b62c4bd0728bd1c66d85d14a1d2648830eb1ce38ca70c92ac70839cdf1ca3ac508ab314af0eb022ce93b46294a26c3b4650ed14238c6294e21c418db17e0e10c227cc51da2fc5389b10e36ca30a51c2638b51ce324d9))

set_option maxHeartbeats 8000000 in
private theorem closed_55_17 : ClosedState 55 238 (0x200000000080000000000000, 0x4000000000000000004be0180000000000000000000000) :=
(br 96
(k 6 24 0x408b111a2443f8270ba3b44289911e1d226c9309b25c2f4768e536c36c5185713a25c018271022447484b13e26c558a910a23cc30bf224528284ed10e2f4739b20e73644e8a517a394a70d913e3b44d89914e598df)
closed_55_16)

set_option maxHeartbeats 8000000 in
private theorem closed_55_18 : ClosedState 55 238 (0x200000000080000000000000, 0x40000000000000000043e0180000000000000000000000) :=
(br 107
(k 7 21 0x628eb2ac2b8c318e38c418a728430c37cc711e1cc418b50b12243f8912140df2b4709ca22c38477136224488768e13147587924c29438cab09629c42897162204bd0e118a1e4398771262c45e8eb1c65786f8e31063acbf0e31da3acb31ce3646d84d8e11862b43848f0bd13630c478ad25c588811be2ccc1)
closed_55_17)

set_option maxHeartbeats 8000000 in
private theorem closed_55_19 : ClosedState 55 238 (0x200000000080000000000000, 0x40000000000000000041e0180000000000000000000000) :=
(br 105
(k 6 18 0x364588af17e35c304931863846f8598c12b43a47696a0549ce608d915a2d45f8e129c182768e713e224708af25c39c4f8b516612c3e8d91b65e8768ad1c63a4ab0df314648e5)
closed_55_18)

set_option maxHeartbeats 8000000 in
private theorem closed_55_20 : ClosedState 55 238 (0x200000000080000000000000, 0x40000000000000000040e0180000000000000000000000) :=
(br 104
(k 8 30 0xd7284e50f20f43386b8ab1a4708518e12144886489107a19c4189911e3ac3acbf0e612c9d08f1da35c759361c43141e8710ce2fc638690ed2144d8eb27c24c3c8fe1922fc6b8e11562748b0bf13e214708d72c41ca6f8e92d41166f8eb1ca1a47484b21c468558b51c212c3885d18e568748d72cc3ac6b9b61ca3ac4d94e0ab162499a619236c758ab13e29caf0bf1ae6c85685709e12c4f87114e324488e91d62344d8d31b236c5798617e36c768ab1be2bcc1)
closed_55_19)

set_option maxHeartbeats 8000000 in
private theorem closed_55_21 : ClosedState 55 238 (0x200000000080000000000000, 0x4000000000000000004060180000000000000000000000) :=
(br 103
(k 7 20 0x37ce11421d27287b09d14a25cc90f213a6888d1620eb284498e71da518738b31a23246196a1926d8344a31be558588b534c3ac6889b11e21c358db0a32ac598d31162c47097e3642bc508d910a0d4448d117e0e52fc7488b112364931b621c294a30ed14a2fc6893a34c6f9820a5186609ae18225c3188d16236c758871a61664d8a91b235cbd)
closed_55_20)

set_option maxHeartbeats 8000000 in
private theorem closed_55_22 : ClosedState 55 238 (0x200000000080000000000000, 0x4000000000000000004020180000000000000000000000) :=
(br 102
(k 7 28 0xa71262643488d11e13235c539da2042245394a3247084c8e710628c218d733c1d2294519da35c678f60c13b4db0fe0a114e4e98e1ce214478eb1b63b4c30e11865587685b14a25c508c31b631c3d8c91462ac3f93e0fa2f4648db19e1fc539660c13b4758771d21424f8509561fc7085b3445a8609a60e108a748a71a235c738db2bc628408b31a62d4688a718e30c6b8db2b4718d9)
closed_55_21)

set_option maxHeartbeats 8000000 in
private theorem closed_55_23 : ClosedState 55 238 (0x200000000080000000000000, 0x4000000000000000004000180000000000000000000000) :=
(br 101
(k 8 27 0xda37c3b46b0be1ec6b87f1d62cc7488f15e0e9294548c111a508708a911a538d90ed1ce38c758a90da23c6f8a118e2bc9f0c71c235c7392e14a3b43c88912e3045f8df1ca4986f8e534c0913b46c81a1ca4389b1263845495a18e394598d31c61024d8df0e11ce488a90ed1c24988f0e31ca2bc48942628394e71be3644f8eb162284394c528c35c7389f1462b4758c71b238ccd0d31ca2347087292e3a46687493e38c7587585d11e2a4608cd29c5897a1ca1f46f8a51462a4588b30e9264394a115e1cc758bf1b2648728c715a2cc609a20e92945e8c90fe37c548e11d61ce768bf1a2364cf)
closed_55_22)

set_option maxHeartbeats 8000000 in
private theorem closed_55_24 : ClosedState 55 238 (0x200000000080000000000000, 0x4000000000000000000000180000000000000000000000) :=
(br 110
(k 0 0 0x0)
closed_55_23)

set_option maxHeartbeats 8000000 in
private theorem closed_55_25 : ClosedState 55 238 (0x400000000080000000000000, 0x40000000000000000026e2380000000000000000000000) :=
(br 107
(k 6 22 0x6f8ad142718ed0a2374428e90b33643985996a0d922c5092e1d2408728b329c3949b0749be5586f8af3145886f8ab13e48825c528833a46f8e530429ce7)
(k 8 23 0x18226ce51da2c4418e91d60dd14a728eb1da304e306e8e118229c4388110a2445a8ed1c6759560ee3147489f1c22344089b13a18a6489107d1367188916a2a4af02944b87713e518c11c226c2989d0ce214768c91ce38c629d6224b30518b30ee264588750d239c56861122254508e5314748e11566f8438ab0ab146314649be224718559362d44f85a8ad374548a708b3ac7284e9d2234d90df1d2146628ad0ad1c627c910e118a1042588d0fa2249506294627c568e92641ec398a91d63a46e86b1025283ac711c2204488c9132578628dd11a12c408a51124384a8c51122045486b1d24e83a4df1c2374629561be23c7387d0c928c3ac9911a27c4e9660a311e1cc599be3943e8e10d63a46e870882498a104a8b30f6314df15a5889b0749ca3aca709314226cb50ab11619c214871661cc588750df20c728b5136204538eb364bf))

set_option maxHeartbeats 8000000 in
private theorem closed_55_26 : ClosedState 55 238 (0x400000000080000000000000, 0x40000000000000000022e2380000000000000000000000) :=
(br 106
(k 7 26 0x951062144489918a2746b8df1ce598971d22046e8748831b238caf0d72a42ccb50eb1b239c6b9361be478e50e915e3846f86f92a3744e9261b25682bc738a91063a4eb1ca5387487f1b2314408b515e254568a71ba1ecbf05f1c61f4448850ea244358b117e35c244548b12bc5a8c114e2b4ab)
closed_55_25)

set_option maxHeartbeats 8000000 in
private theorem closed_55_27 : ClosedState 55 238 (0x400000000080000000000000, 0x40000000000000000022e0380000000000000000000000) :=
(br 97
(k 8 31 0x2c43884b0ee2047388337c448e11b23a47283a45f9b2538608e51ce3849b1461be5686c91a1b2384608e511a4886f9421b23a4a90749be3647296a1422c4568ed15629c739ae1be2b46087d10a384538a91462c49307f13617c538771da20c5688111e24c508ab1465286b88b10624c4a8870ee214768631361fc5287196a2244696613a0ec588550fe2a4438510fa35c488b51ca24c5292e0b53a4364c10b325c548ad10628c5093e06f92a718e10ca1f4568e511225c518a71d21fc468a914a364af0d712e2344088516a23c558304e9364418931662b4768e33742d44084911a24c3c8690fa20c7089b1ae2241d26c8df25c548a715a374d5)
closed_55_26)

set_option maxHeartbeats 8000000 in
private theorem closed_55_28 : ClosedState 55 238 (0x400000000080000000000000, 0x40000000000000000002e0380000000000000000000000) :=
(br 109
(k 7 25 0x6287b08f244338871aa24c258891c215a3549b0fa0ea23c6e94e1dc3acab0728565082a4e51d65885083f0f62b4348b11022a4488d918a2ac6a9460519ca2f88b1262846493215a3a4518670ea29c39887192274558d92bc3acb31ae1ca618558eb11635c35c5995e1844c89d152608ed)
closed_55_27)

set_option maxHeartbeats 8000000 in
private theorem closed_55_29 : ClosedState 55 238 (0x400000000080000000000000, 0x40000000000000000002a0380000000000000000000000) :=
(br 102
(k 6 21 0x20ce73046f8d516a294c31462646489313e3ac558e915e1d61867688d16a2bc498c92cc364d70728d7304408d51563ac648d91c26d8e3)
closed_55_28)

set_option maxHeartbeats 8000000 in
private theorem closed_55_30 : ClosedState 55 238 (0x400000000080000000000000, 0x4000000000000000000280380000000000000000000000) :=
(br 101
(k 8 24 0x1d620c7088f0f21da2cc4987d12a29c4788b1ba3847598218638c6e8eb1b620c769461d635c9f0499ca3ac4a87599223c294e91c21d63b49f0e530c970c9314384ab0a11d61064a8890470da21c408ab35c3a8c50a3324709be1c23a4538c31462b46d8e51ae54830cdf14e1566084111620c5689f11e3b45487518a26c6d8d72c430c3885f1c21ec4a87d15a1444d86f8fe1ca26c6192e2a437cb11323ac4687593e31437c759924886b8610fe1e44c8330c628c758ab1be0c636cc3075156538b30951d24f8e3334114394930ce1d43e8871d61ec4d86195227c558811c229c24cb10eb26408a728eb3a46e8ad1b65f812e2549f10e758db1ca224548ab18638c568bf18a374d5)
closed_55_29)

set_option maxHeartbeats 8000000 in
private theorem closed_55_31 : ClosedState 55 238 (0x800000000080000000000000, 0x4000000000000000003aa1780000000000000000000000) :=
(br 106
(k 6 25 0x1563b44d87f14a728550ce0d4258c51d239c24c42889274478648d11c263837cb11a21e4598c70be20c4e84b1da3144d8e706a458728c906a3a4398c50ba5783945f29c26c458b31623847393e15e3848115a3745a8c3)
(k 8 24 0xe2284588728b111629c738911922bce30df15a314ab15214231c488990629ca39c4c8df15a6494606295a28ce32042b4518df16229cb50639c637c388a1162324b30ed1422aceb0c51ca15e2cc7695624c719c20e737c728eb0df2ac4488126c1c21c2728991da2cca315a2d47593e046891314e709629c498ab0a9394768eb14a384e905698e37c3582112216a2a4a30e20df324e51362ac39ceb1023a4324e123c0e61dc738ad37c748890df324468708e5192234911421d2528749361be498408eb14a5181ec599be5a8324df15a3a44491e1ca3ac548b515a4f9861d62ac3847398e1563a49d0e11ce458558e121c0c72acdf1d24484e9660e93ac709421be3a828c4e9d65286f8e71d62748f0749d63849f16a1be5886394e30c7688d3440a511a748e3394758518b529c438931622b47687598e344dd))

set_option maxHeartbeats 8000000 in
private theorem closed_55_32 : ClosedState 55 238 (0x800000000080000000000000, 0x4000000000000000003aa0780000000000000000000000) :=
(br 96
(k 7 22 0x748738811663ace10b11c2638b50e5244374598910aa1fc449320e7384548b51123ac6e91e11a204398ad15223c2a8728fe3ac5a94616231ca70389ba2b43c8891d6558538871d62d49b0e11d229c588eb27c1ce3f8a911a4183e88727439c4f8ab2841427194a05f1d21d42586939c6e8ab0eb1d2538758b50ae2543e85513226c468ab294579a215622c638891a23747387393e21c2aca71666a8df)
closed_55_31)

set_option maxHeartbeats 8000000 in
private theorem closed_55_33 : ClosedState 55 238 (0x800000000080000000000000, 0x4000000000000000001aa0780000000000000000000000) :=
(br 109
(k 6 15 0x498d10548ea4e83a91e26c384548eb1ba3444d9161ce24c628e10b11dc6892215a3549f06a9be3acc3091152384558b313624c6895e284718354549163446f98210e1dc8d)
closed_55_32)

set_option maxHeartbeats 8000000 in
private theorem closed_55_34 : ClosedState 55 238 (0x800000000080000000000000, 0x4000000000000000000aa0780000000000000000000000) :=
(br 108
(k 7 27 0x24458875106224468c5091214478c70ce1c66d86d8ab1da22c488c51cc3b4a10ed3944086f8d130437c6d88f0fa20c408d10e31da558711822146e90e0ab2b44e8df18a344b30db2d43146d9aa1be274298a3192204488b51aa36c9b08d1ba1165685310a2c45a8a91da15a558a11b63042d49b1664f82f8a10e62cc5888110e2344788916a3546e9861463b4508558ba3143889110a30c6d94e116758e7)
closed_55_33)

set_option maxHeartbeats 8000000 in
private theorem closed_55_35 : ClosedState 55 238 (0x800000000080000000000000, 0x40000000000000000002a0780000000000000000000000) :=
(br 107
(k 7 23 0xc518e1dc4787f10a38cdf16639c748db1d62c43848d0c710e24c7388513e234748d12946e8738e91ba2c4568df1c26086f8b31b6314759361c238c468dd1623ace50d515a344738c51b65a839cc11be6c8568e71c23a46a8d11b6374c3)
closed_55_34)

set_option maxHeartbeats 8000000 in
private theorem closed_55_36 : ClosedState 55 238 (0x800000000080000000000000, 0x4000000000000000000220780000000000000000000000) :=
(br 103
(k 7 17 0xb5354748d113a284152748d516a5286c94e2ac628990a91161a44c83c93a38c4a8930e31d6344ab0eb1323a4688a70d238c4d8e7284598c51aa5184d8d1132648db04590a24c1c8e309b1c6508b51a23643a4728d928c258718e929c3945295636cc1)
closed_55_35)

set_option maxHeartbeats 8000000 in
private theorem closed_55_37 : ClosedState 55 238 (0x800000000080000000000000, 0x4000000000000000000020780000000000000000000000) :=
(br 105
(k 7 22 0x304374571c23a46d8314af26c6882d4c11be3a44d8dd24c1da4289318e12c6d89b1c22546e8e327c2bc4987f1823ac6f8d11c25184a8d11b63a4628e129c27c578931161c4708769621e46f95a1be314759221da6c8244af1262146c8dd16a6a8708ad1b236c6f8459aa3a45491e15229c6a8db1a235c588d930c3046a8b318a0e1214a91361aa588eb186678e5)
closed_55_36)

set_option maxHeartbeats 8000000 in
private theorem closed_55_38 : ClosedState 55 238 (0x800000000080000000000000, 0x4000000000000000000000780000000000000000000000) :=
(br 101
(k 8 27 0xab394708cf2a4438ed1a20d11d4950769ca344891c62046e8eb0678ab3946f8db1ba3447599224c1d6579320cf136234518ab12631ce51a2384758ed28431c528ed0fe28437c491b62a46787511a374b10b11ba31c358ed0ed2842a4cf22c22c638e918621c708a1102264588eb1a23748f0950ea0f4708a5152344558dd0dd2bc3748d0d11322ac5491e1ba0e4b11b61ca4486e88d22c3949b0eb1b6508df30433c33c5f1022246d8d116231c6f8ed3641ba758d10eb304748e11b23b49f0db0d21dc4a8591ce2a4408450a628c3e8ab1921ec4f8931ba264708c32b4374768ad14e394d30ed1ca254648af1c234c6e8e7186344d5)
closed_55_37)

set_option maxHeartbeats 8000000 in
private theorem closed_55_39 : ClosedState 55 238 (0x1000000000080000000000000, 0x40000000000000000038a0f80000000000000000000000) :=
(br 105
(k 7 24 0x3742547584b0b21ba4c88d0d2354749462cc3745992e1cc4d81da439ce31c2f8591aa0ed0f4cd1362cca70e12b45886e8d51c639c24c588a728c6396a10226c6a8dd1c22c4c303a8810b25389913624c4688f146254388c718625c588b31c24f8669560c719a538b31c66881ce7694e2ac4989511e2b4368a30e91da4f89b0e22346a8e1186488df)
(k 8 27 0x1ca3ac4589f10e294508a930c4c829c8514224c589561a41526e8ad1d21ba2a47494e2444d8a12bc76812e498ed0fa2a4759ba1da668768f620c4782b4dd19a558c313e1c2578790ed19a538b1112264b30e91da39cb505689312a23c4b9ce05295e23c4e8a11627389b1666188d1323ac728ed38c19a3b4b31ce2d46e87d0ea244708448ed2ac728e309315e2143285915629453889152374c33543745684d0d2142668911d227c234e51da19a3744e8ed146354e70e314230c3e8b313e1a43d8891362ac5695e688df0469c63444c8dd0ed1d2598710c328c264af0dd1ca558748e51860bc3b89d1463747392615630c748e315e1c45a89329c08d38cad12a394132508e71da438a313a2aca51620b13b4729aa1ce2ac598e91aa548748d527c3b45289f1522344c8951623948f1c237cc7))

set_option maxHeartbeats 8000000 in
private theorem closed_55_40 : ClosedState 55 238 (0x1000000000080000000000000, 0x4000000000000000003880f80000000000000000000000) :=
(br 101
(k 7 23 0xed14a1c65688d1a21ce478951d60a539ca71121322545389311a6382486d0fe2545189114e24c758cd2840fe24c4a9ce25c4689b1122846691615a6e87289519a2947185391e284459860a51327388915a30c5093e3840e6134638ad0ca12c758e139c619520d33b46e8e12ac38c708eb2bc27c4783d1ba29c4d87d14a3b4368ab1a62a45787398e588df0dd0cd30c588ab1be344b3)
closed_55_39)

set_option maxHeartbeats 8000000 in
private theorem closed_55_41 : ClosedState 55 238 (0x1000000000080000000000000, 0x4000000000000000002880f80000000000000000000000) :=
(br 108
(k 7 18 0x658b31d2344394468b330c4e87494a1ba31cab0e51c62d44e8e11664983688112a3946189316638c870e31a631c418b313a3b44289129c18e748cb12a3847293e1562444a8e913e0cc4986910229c4d91222c38c728dd1da508638c33546f8e7)
closed_55_40)

set_option maxHeartbeats 8000000 in
private theorem closed_55_42 : ClosedState 55 238 (0x1000000000080000000000000, 0x4000000000000000000880f80000000000000000000000) :=
(br 109
(k 7 24 0xe51a63b43b46e8751ca3b87f03b99a3949f07d0ca1cc4e88f0f62ac308cb1ca4b8669161ca3b4990b311e234558971121943e87110622c758e519643810e559da3944c8d32443ac588a11a6618d10dd3541ba728e931c7181d4b31963347195e1aa6c8df)
closed_55_41)

set_option maxHeartbeats 8000000 in
private theorem closed_55_43 : ClosedState 55 238 (0x1000000000080000000000000, 0x4000000000000000000080f80000000000000000000000) :=
(br 107
(k 8 28 0x394658dd1ce3841b4b107293e26c4086b15a1c43288f18e384738b129411e394658ad0ae4f8a50f63746187f136538728e91ce30c8703993e3946888f0f6384458cb186428698792540e91a25285631c196158c730c1f8e70d31a22f87291e21c7090625c2c45a8a114a39c488871023444593213632c588e11b257825ce92cc27c5987f11a3a4418a514222ceb0b30e221c2d8830d22447289b1c231c618dd3540ea528d5166668df0af08a25c188590e2374658b3186394668d518e344db)
closed_55_42)

set_option maxHeartbeats 8000000 in
private theorem closed_55_44 : ClosedState 55 238 (0x1000000000080000000000000, 0x4000000000000000000000f80000000000000000000000) :=
(br 103
(k 7 21 0x7188d1aa394528718b111a3949510a3b4448b515631c38c8f0e91aa3b45a94e0ed14a748ab16a3ac2c8cd2843a4719b60a11d25284b1022bc558c70ba38c6a8db3446f8588db36415624c4a8c30ca2a4e51d62c46c8e11c637c6d99614a1ec5887116a30c2a88907495e4b85291e21c6c8a719a36cd7)
closed_55_43)

set_option maxHeartbeats 8000000 in
private theorem closed_55_45 : ClosedState 55 238 (0x2000000000080000000000000, 0x4000000000000000012f01f84080000000000000000000) :=
(br 101
(k 7 17 0xb11921b233c910dd12a1e4598e91b25789714219e2ac5085f0fe204278891662c4739523ac2c4758911662bc548a11da4682e8cf1da374529261ce3241b24591e17c4686795e21c32497102244758a11563b4a30b31522944b85991e1ca558af14638ccd)
(k 8 23 0x38c4288b1ce3ac6c82ccdd16a3ac6389710a21c548ed2c42a4770e71d60b42f8771b2508588a912e33c911926f8648731663b46e8eb10236422c5a88316638c7694a1ca3a8488811d63b46e88b23467819e4694e20c7695219e3b4a11ce7483a4a113a3645886f8cd0fa2743c8b112a38cb30cd39c22c2888114e234769ba2949b06c8b522c4e8650a21da758970d919c388748ed1cc4286c88513a6e87914e234498e719216a0b47389113a38c37cc914a63838c558b337ccd23c1da254dd1ce2847484b8e72a43b46f89315e2045096a19e3947389b0c21fc5789d1621e43d891294364338571d62a4509561da2c46e98e1da6686e89513a37c4d8a91222c45a893324a3))

set_option maxHeartbeats 8000000 in
private theorem closed_55_46 : ClosedState 55 238 (0x2000000000080000000000000, 0x4000000000000000012f01f84000000000000000000000) :=
(br 79
(k 6 15 0x3b4719be1ba394719d21d25086c8671d625c558a7112234408e91da658a908f1c6294c70c713a32449875152394a3)
closed_55_45)

set_option maxHeartbeats 8000000 in
private theorem closed_55_47 : ClosedState 55 238 (0x2000000000080000000000000, 0x4000000000000000012f01f80000000000000000000000) :=
(br 86
(k 6 22 0x6389d1da1d25486f85a19c3e87493e24c288e50e529c528a319a0ed1ce374c91d24d86691e1d24886f8af16a3a46389f146234a10e91ca558374df10624cb105781a2a4768e71ba324cb)
closed_55_46)

set_option maxHeartbeats 8000000 in
private theorem closed_55_48 : ClosedState 55 238 (0x2000000000080000000000000, 0x4000000000000000002f01f80000000000000000000000) :=
(br 112
(k 5 14 0x8f1563ac508e70cf1da658b10e52b43b4810cd162364af0cb1ca3644e92e1ca3ac6c8a127c718e9)
closed_55_47)

set_option maxHeartbeats 8000000 in
private theorem closed_55_49 : ClosedState 55 238 (0x2000000000080000000000000, 0x4000000000000000002b01f80000000000000000000000) :=
(br 106
(k 8 23 0x18e3b43249f0ea33c19ca70eb24c398af1c613e6f8668c91b22d43588b0ea33c4991a19a1749d0a71262bc1f8650a237c7589f2a42cc6e8e31e43b4458e31be14e33ca92541d2324668a70d631c8515e5583acaf0fa3b44e88d11637c7187921c1664f8ab08a29c37c5592a1d25485799a1664392e1d63b4648e332c1b21c4b511625c4e8511022ac6584f8cf196548a726c1b24a86b0ca18c3b89b102164468751063a4718cf38431c6688f12626cad)
closed_55_48)

set_option maxHeartbeats 8000000 in
private theorem closed_55_50 : ClosedState 55 238 (0x2000000000080000000000000, 0x4000000000000000002a01f80000000000000000000000) :=
(br 104
(k 7 26 0x1da3744e86118e164a50e51ba568394c9106374950e61aa384790851261f4709221d63546e89d1c2468384c71a4354568c70ea2047190e334294518d532c558244eb23c3944e9361d63a4769420e93ac568cd196598728eb14a1f4488569421d638c65956324af0cd18e6c82bc5094a274338e115638c638dd1aa1accf0ed15a364b1)
closed_55_49)

set_option maxHeartbeats 8000000 in
private theorem closed_55_51 : ClosedState 55 238 (0x2000000000080000000000000, 0x4000000000000000000a01f80000000000000000000000) :=
(br 109
(k 6 15 0xc919a3944b84b8c915a408e30eb224438768e519a488598b115e38c53942364142668df15a1ec6c8e71ca344769461be2b4448731961ec32466966548568df1ca334708e331c29cd5)
closed_55_50)

set_option maxHeartbeats 8000000 in
private theorem closed_55_52 : ClosedState 55 238 (0x2000000000080000000000000, 0x4000000000000000000201f80000000000000000000000) :=
(br 107
(k 6 19 0xed15a20c6a87312e2343f8e31c236c448e506498e364728d11c636c910e518e2ac5987f19238c748dd106528cf0ad19625cb10a112e1cc558cf1ca354588c91b65a8e7)
closed_55_51)

set_option maxHeartbeats 8000000 in
private theorem closed_55_53 : ClosedState 55 238 (0x2000000000080000000000000, 0x4000000000000000000001f80000000000000000000000) :=
(br 105
(k 7 18 0xdf2146a8891d62bc738579d231c4786a8931b21fc6f8b11c24a8dd0af11e35c498b10ed39c388dd1be3845595a1d2354548cf1462b4638af1262c46d96a1d22bc4b8db12a384758df1ba2d46c93e10a374d10db1a22a4558cf1ba668e5)
closed_55_52)

set_option maxHeartbeats 8000000 in
private theorem closed_55_54 : ClosedState 55 238 (0x2000000000000080000000000000, 0x400000000000000000080bf80000000000000000000000) :=
(br 106
(k 6 21 0x861ac4787f0e215c4989b0649be588d114e234658ad1ca38c394668c90e62646f8ed18a5588b1d21926c8dd)
(k 8 25 0x2a45f0739be3b46e8ea1dc5386f95a0b337ccb06f8ea17c6590624437c759421962a4508e928c0fa2f837cc91d42cca311a24465832cdf1d65095e196234748d113a20c7689121c37c7589d112384748751ba32c768d322c1be658c915a26c518652ac7185488913226c478871ce72837499162146468931d23943aca10a122c718ed33c26c4986e8b31be548d30df2246785586d1be154448b310a33ca110e1ca3845091e0549c2394ad27426c708d320c2a46f8d328c1926f8e527c1462ccad3442846491a08113a224ad24437ced1d638ccd0df1961844888119a19a24c6495a2743345989d1c2394479463a41ba2f87513a33437c811223b4a90a319a34c6791614e32c488a309d22c768cd10e1ba549421a63345084c93a20c5188b1da204ab3140c92b46295614c3349b112234314a10cb21c4287089b28c3147f0c520c1226294e27c678811a63a4718e71d6344d9))

set_option maxHeartbeats 8000000 in
private theorem closed_55_55 : ClosedState 55 238 (0x2000000000000080000000000000, 0x4000000000000000000803f80000000000000000000000) :=
(br 99
(k 6 18 0xdd24c658911b23346f84510218a37c4c87d13e25c6e95a192578cf11e3ac314b10af1a623c648eb29c39c588eb1923741923a95a1ce374a319a548e1)
closed_55_54)

set_option maxHeartbeats 8000000 in
private theorem closed_55_56 : ClosedState 55 238 (0x2000000000000080000000000000, 0x4000000000000000000003f80000000000000000000000) :=
(br 107
(k 5 15 0x19a3246e89118a31c678668a72144f8629023446a8890dd1aa598ed)
closed_55_55)

set_option maxHeartbeats 8000000 in
private theorem closed_55_57 : ClosedState 55 238 (0x800000000000080000000000000, 0x4000000000000000002083fc0000000000000000000000) :=
(br 89
(k 6 17 0x6a98e3ac4c8d31361da668668a11fc334af0eb1a63b4668d53243b44c8df1a6254830c91a63b4398551d238c9f0cd1c63b47494a1a6334d10e91d6538354eb1ce374b102e8cb2946489b0e62c44f8771a639cd9)
(k 8 27 0xe51c6384ad0748ce126698a51b21d22b45d1ca3747094e1d23f8891320d31ca568e927c3a4568588e314c2b4871ba2344c8e511239831ced1021fc6c89f1ba324748e132c32c9b1be069996589d60d331c708e500d32c4489b12238c8b07498e23c2e86d1c6284528df1c23943b4708c91ca6589b0d11be31c718e11ca4f8eb2ac37c34cad0eb1c64d8cb04d8eb15a38c4c8911da528d322c31c75956384c50639ca34c758e31be3a422c689921d63246889f15a384c51b2578699ce1be38c2146c8d122c468e519634c384698eb192244538e31d2364af1ce4186384c8d315a498910cb25c3e8569921dc3f8851061ce578eb0e51d6558e3334254748e30eb1be558ad1ca224438e71c225c314cb0e91c232c758ad1ca4f89b0e51f4314648fe2046e8628330ea27c3d87d1222046589b1c2374b10ad334d5))

set_option maxHeartbeats 8000000 in
private theorem closed_55_58 : ClosedState 55 238 (0x800000000000080000000000000, 0x4000000000000000002083f80000000000000000000000) :=
(br 90
(k 6 17 0xe710a1a2578324d11da4a8a113e1a23b4c70e91ec2bcab0e918e3ac7694a0b33444182d0e625c3a87b1323b4648fe3942bc768a113e394558eb29c1a26a962142344738b13143a4d9)
closed_55_57)

set_option maxHeartbeats 8000000 in
private theorem closed_55_59 : ClosedState 55 238 (0x800000000000080000000000000, 0x4000000000000000002003f80000000000000000000000) :=
(br 103
(k 5 16 0x972c4408cd14a29c6e8c91d221c708d91da1b22c4b30e51d6558b5)
closed_55_58)

set_option maxHeartbeats 8000000 in
private theorem closed_55_60 : ClosedState 55 238 (0x200000000000080000000000000, 0x4000000000000000042943fc0000000000000000000000) :=
(br 108
(k 6 19 0xab1aa5688b10a17c6285592220c4d8dd09b234498e10c518e3e8cf0cf2c438c588ed16626c4a88f1c24f8e7)
(k 8 26 0x3487913232c648ed0970fa234e3314354e9038c7698a588a7224314578610b226c538890a216c238811d23847593e1ec32c3a8851aa234408e122c7386a8951d2234708ed2a43143b4991261ce3683b497102458b11c20ed25c9f1be18a4487392a3a4ad0c50ed21c308810ed0c264876861102418738af0b626c518570c2548b10af1922c46f9961dc3547694e3843b46a8791c238c6f8f61da3144d8a70a21e4758e727cb305f12a1d43b8e71621623142f87d1ce4382c4ed18a354a30d516239c930931ce3a48b1c61ce648748c91d62543a88b1624f8e131c1aa7388511232c768e912624431c408912b4708df23c1da354cb1261747487498a18a428950c922c10a26cc509e1945986d1d62546f93e1d25683245689f3146f8d528c2c4648ed31c354a90d51922c44a8df1c6579561aa37c4489311e2a4758ed1d239ccf0991023843c8ab13e224468a306a8be22c6788f15e548768932b4dd))

set_option maxHeartbeats 8000000 in
private theorem closed_55_61 : ClosedState 55 238 (0x200000000000080000000000000, 0x4000000000000000042943f80000000000000000000000) :=
(br 90
(k 7 21 0x1c63744c8a918a1c620c4a8289b21f4629261c43747695620415a738931566384c8e918a3246c95e1c6598cf09b1021943b86b1061ec2c8710fa254568c51261da558e91aa5187188119e1da558b3146538498ed1222ac5987494e1d26c8499462549f076946354b1)
closed_55_60)

set_option maxHeartbeats 8000000 in
private theorem closed_55_62 : ClosedState 55 238 (0x200000000000080000000000000, 0x4000000000000000042903f80000000000000000000000) :=
(br 102
(k 5 18 0x33c479523b43a4890ca1cc6a87f15a29c658df0ed2cc374c50dd1022cc6493e1d2558e3)
closed_55_61)

set_option maxHeartbeats 8000000 in
private theorem closed_55_63 : ClosedState 55 238 (0x200000000000080000000000000, 0x4000000000000000042803f80000000000000000000000) :=
(br 104
(k 6 14 0x1662d4738e91c232c2bc6f8ab1b23a4498c7196568568dd2342b4748e1196478629221d2324718c719a32c5694e0cb10a314df1c22cc538b518e364b1)
closed_55_62)

set_option maxHeartbeats 8000000 in
private theorem closed_55_64 : ClosedState 55 238 (0x200000000000080000000000000, 0x4000000000000000002803f80000000000000000000000) :=
(br 114
(k 0 0 0x0)
closed_55_63)

set_option maxHeartbeats 8000000 in
private theorem closed_55_65 : ClosedState 55 238 (0x80000000000080000000000000, 0x4000000000000000003a03f80000000000000000000000) :=
(br 101
(k 6 23 0x1e4628c913216c7095e1ca37c64879102518871ce2cc28c930df1dc3148f1aa3b47486f8e322c156728df10239c708871d23449709516619c4b87094a3142a8a31021c24988f1163547495229c758b1)
(k 8 26 0x8338c648648e326c458871ce214728e137c192718e711e1645288d081136254498590f63943184d1161847595e31c3ac728a118e1ec5a8991c6628851da5184b88910e39c4588d10a31c758e33a437c7189d1363a438ccd10a3b4b30af1423343288d0ee24c7686f8ed2cc428e90e91da324c70df384759520759466686e8e331c3a4a50e91ac38c5b0e9152074438510e2274528dd1c64d8ed0eb2d47094e0dd1c66f8648631021d4728a911e1644282f18e2947694629cab0af16a2a43a4a712626c738ab1ca384629aa0f62647088d16617c6a8690648b316a519423742cc8f0b32242647585f13a3846e87922c3a8418c90a62643b88f1ba314598e11d61d4a50c91c23543a8a51ba5581be628e52bc3a87f0a62ac2488f0721c46e88b1664d8518a505217c3888913a1062c89b1c21d48702a946354a71d2688314348a70759424b8751ba2ac638a928c39c558e135439cb30e3324b1))

set_option maxHeartbeats 8000000 in
private theorem closed_55_66 : ClosedState 55 238 (0x80000000000080000000000000, 0x4000000000000000002a03f80000000000000000000000) :=
(br 108
(k 6 19 0xa32a4758e11da2d46a88b1a22746f8658730ca37c448d11d6558930588ce638588791563b4648770aa3445188513a37c5a9663343ac4b8ab16220c6694e1d6508e7)
closed_55_65)

set_option maxHeartbeats 8000000 in
private theorem closed_55_67 : ClosedState 55 238 (0x20000000000080000000000000, 0x4000000000000000402b83f90000000000000000000000) :=
(br 106
(k 6 19 0x5788b0c620c708c521c2b87b19a1b23345393e39c6e8eb0eb1ca384a906c8a90f64a8ad18a39c418890a725c3148b14a5982949f15a3946698e0e52b43985712a18c458e11c6374638a524c1522bc649ca384ab)
(k 8 20 0x6e8e10cd12e2644d8831420e3324a31c21f4438dd0e112e28c1ce478c7394a73147582542a8eb1b26487f0748ce638e11025487087487f3346f8e51c626c3a46f8e3132244548e127c1326e8e118a518eb0759d237c628dd3246c95e0d93342686914a38471887142264408c90953743a46c8e314228c218691521ec4c8dd314364448951c22a46493e19a3947188910221c508910d2374a70488873a46f8e131cab07284894e25c3087d1c21ba384d90e33140d0e51b2184638c528c3843c8811423348b0e726c3949307087b0be29c2285b0c21dc0d0e128c498971124f8a91925685486e9d61f4528c51be27c37c508c71d24b86e8fe18a324759462b41d26e99a1926c8708dd2acb3))

set_option maxHeartbeats 8000000 in
private theorem closed_55_68 : ClosedState 55 238 (0x20000000000080000000000000, 0x4000000000000000402a83f90000000000000000000000) :=
(br 104
(k 6 18 0xe106692a24c4f8e310628c7088937c468c91ca39c748b31aa14a29c4c8e51aa3244d86f8e522437c9f166364af)
closed_55_67)

set_option maxHeartbeats 8000000 in
private theorem closed_55_69 : ClosedState 55 238 (0x20000000000080000000000000, 0x4000000000000000402a83f80000000000000000000000) :=
(br 88
(k 7 20 0xd92442946a8911b22548b0f62cc498c515a3441662b44d89f374628691023446a94611a26c478e314a324688ad13e29c629421b2374ab03a8790aa28c3484916615cdf15a1d67388d1421cc648fe10e1143b8c90ea29427c4a9ba1846a8831220dd37cc50951aa3148b0fe2346c95e0a71a23388b15e1d4518ad1aa3645598e0e73ac990c9166354518af1b22aca9)
closed_55_68)

set_option maxHeartbeats 8000000 in
private theorem closed_55_70 : ClosedState 55 238 (0x20000000000080000000000000, 0x4000000000000000002a83f80000000000000000000000) :=
(br 118
(k 5 22 0x1b2558930f622c4f8e91a21944188d18a52899166156708a30c523c122559362c418a728b11c2508e7)
closed_55_69)

set_option maxHeartbeats 8000000 in
private theorem closed_55_71 : ClosedState 55 238 (0x80000000000000, 0x4000000000000000003fa3f80000000000000000000000) :=
(br 102
(k 6 19 0x39c528dd13a3942a45a9d23147082844d99220c528a718a384af1d618a244384af16a558e30408c515e144758578eb1424f8770eb2242586e8511ec27c4993625ce90ed2a41da7488f0f228c548c71ba648ab14e38cb3)
(k 8 27 0x37c14a3b4749be3843849716a1be4f874912598e30758ed38c548b310a234539461be2cc3b8a513e1d43e8950490ea6e8b51622845495e0eb3a45a8ad132294579560ed24c758e10fa2846e8758ed2ac0470b62544c891156384c51ca3a49309b10619c318710ca2544c8911c23a455942204384a910a5188d1ce0e91ce7294e08b0d618420853146394c513e1be588470ee1d26e86e89d26c5487494229c5595e0e11da759666481ce718990ea5a8e50394ad16a7194a1dc588568274e915a11c528718e627c5896a14c4c8e51be64827c498810fa7486713214c3d86b12a3ac628b12bc1ce2847587f1262243485f1be458670e31263acaf14a1ce2645298a27437cb10b11ec3e9660e33247489318a25c5894615a28c4b89d12a27c488b118a3aca70ad1d2548749560488b52b4e31ca2cc548e93b42b4168af0ee174468e70ea2244987d06b0c237c5494629c769ba384c7))

set_option maxHeartbeats 8000000 in
private theorem closed_55_72 : ClosedState 55 238 (0x80000000000000, 0x4000000000000000003ea3f80000000000000000000000) :=
(br 104
(k 8 26 0xdd31c478e10384c71ca5086310624c6e8ed1c619cb11220c928c638e131438c6f8e10da374870df22438ccd1d60df2c44488719a3945296a234748e70768dd1d66394e1921ac2549b0c23847186e8ee2d4448638e31c21644885d1d64388f14a29c668e90e3314769560709be31cb10e127c728a50df224758708eb2ac16a394df18e294568ab0ee64827c558b51d6384df1c64d8709ce06b32439881156294638ad1c24c8728e11c6668758e71125395e1c62b46e8638af1ce24c9913a1ce6287b19a2ac448e9020ccd1ce748c915e2646e8ad1c64f85789f11a274668dd29c1ba758c71ce1a48f162384b3)
closed_55_71)

set_option maxHeartbeats 8000000 in
private theorem closed_55_73 : ClosedState 55 238 (0x80000000000000, 0x4000000000000000003aa3f80000000000000000000000) :=
(br 106
(k 8 23 0x6889b12a3b4648e32cc728ad0629d6394a70498853ac728911c22c46f9561521843a8b10df0eb27c2e8350ee2644e86914e648ad1ca0490be2644a9d622c5889315a6886f95638caf03a8890f23949309b11a0fc3a879122194af0b31cc3947592e1ca3ac8b075966428b11da3743ac348dd1222c47694e204568539521522c455879192204458ad1da4f96a10a13a394539262a45586b1da0ab1922485f2942cc2d8510ca3b472883156458458a51224b81925389d1122cce92346e86e87513222c268a51622ac9f15a0e915a4585f09e1ac6e89f0ea2a44e8b1156578234af1a225c448990fa1746f8dd3147098e04a9d63b46f90a39c568811ca31c2ccaf1c238ccd)
closed_55_72)

set_option maxHeartbeats 8000000 in
private theorem closed_55_74 : ClosedState 55 238 (0x80000000000000, 0x4000000000000000002aa3f80000000000000000000000) :=
(br 108
(k 7 27 0x1c6568eb1921aa2b43c8510e61a43a8ab18a2044b8e11921aa25c708c91dc15a6686912e438e32cc38c3a4c51223847693e0973144088515223c4f8e91da354a30598ab1ba4e8791da5a83b4c92c43247194e2341be3b43d8ab1d238c588e119cc7071956294518911362245a8eb1d23b4469a21aa728e7)
closed_55_73)

set_option maxHeartbeats 8000000 in
private theorem closed_55 : ClosedState 55 238 (0x80000000000000, 0x4000000000000000000000000000000000000000000000) :=
(br 91
(br 99
(k 8 31 0xaf102718cf1325a87510a36c18a7195a3343ac6d8ad1dc6f8ed0ed0f622c5d94a2c42b46d8e519a618728b128c6886289919e20c728a31d250838c6736413e3ac669ce2146f8d119e2bc4c86f89d28437cad1b2648678bb16a3ac568db162284649520e93245d8cf1321c43187d1d6394548b51422b46d8c52ac3ac548cf0d919e648739a23346196619238c4686112a1f4678a91162ac758e913228c618b11ca36cd30af1862043887594a1f43f88d13a27c628db1ca6a8478951421da688af11227c698739b22ac6a8b315236c6f9821d6254588c313a0fc698b31463a44b8678eb2843a4a915a3346897211621c578570ea10c3587f12a394688d31d61c61d4528ad19a5c8739621d6598758d315a294a9089106254598a91d234c4b9561d650899176658e1)
(br 100
closed_55_0
(br 101
closed_55_1
(br 93
(k 8 21 0xe3304e11be4d838ce11be36c830579b650885038c65186608db23c36ca70579b6384a90db1c25686d9563ac1167487f0e2204438e315a1ec428db1862d4739b21ce384718ad0e326c2d45e8ad22c17a609323b43048f1563acd709f1322a45e8ad1c211a2f4c116215a4b8e534c35c748890ed2844e8bd1be28c3b47493634ccf0e71ae1cc7589d1b61a4274a314e14e2646d93e1326986d9862d43a4890e12b46c99a1a62345a88919a16c1c8cf14626c6f8b10ed1cc4c8e50e91be3946788d284394af0e51da2d49f1866887588d11227c5a89b1be1be394a113228c6d8cd0db1c64e8364eb1be20c4589913a528538991b6334ab0791c2364af089344c5)
closed_55_8))))
(br 92
(br 101
(k 8 32 0x2ac738a50ca1564f8298e308612c4f94220c70813e6f92a24c388890ae26c748e11ce264478771da7582848b0f21da7587513226c708e728c598628e10eb2f44d8e917e1d4a90e307e294768bf0ed24427c3a8fe1d2508971462cc548e131c6d8768a51462546386d1c22a4448ab16636c6f9820df294638970da2841f85f11e38c629760fa3845d8c535c1566f8eb1d239c5f8c734c0ce2545187f1562cc931322ec638c11ae3ac6d8e333425c738cd0a61ce518a91562c45e8e11a635c5d8bf2b42b46d8ab1ae1ec4d8cd1523845d8c50e325c5995e1d639c4b8e11d21d4528450d21ae548c117e1be5d8ed1b66786687d0da2244988d0ea294568e31da31c7086f8db1c2578bf16633c5d9a20d339c5788b1b62946b8e11da33c689aa1623b412e6f97a224498e111a3ac558a5136344568d51ae36cc3)
(br 102
(k 8 31 0x254e71761d64f8ab0e71a61a43e85f15a688e51ae1ae76827c2a8613b45a8d715620436875106224628bb0f22146e8730fe28c578d11a6598608c50be15c3387f13e2bc728ad36c1a64c8b31566f82cce91be2bc4b8a718235c6d8eb1262743a4a909b1664a8ab33c14c388651062b4408df1121d45d89f16a12c538e518a374688af1ae33c6d98e0ab33c728ed0ab27c3e8ad0ab29c6d9aa1ce33c36c9b1122343b4679661ce698e51ae2bc224930d529c3ac7393e5e8e3)
closed_55_15))
(br 93
closed_55_24
(br 94
(br 103
(k 8 26 0x3c8af0d91da2bc288991ec748538970921f4498390f221c6c8ed3ac548a51ba1863a44b89314a21c428790ea2a4478811ba35c6c91614e6682bc539d23b4518931be264478d51c6608294eb1c612c6b86b8e3334274930ea32419a748eb132204af1522cc478ed1aa4d8768dd166224668eb182364d30eb10a274478630d239c6a8759361dc598a911234cb10e31a61c6518970d526c5489911e294768c91ae374c50a31d229c588d50eb26c528c92fc0bf1ce518e911a7587499a1d43aca913614e38cc119223c768dd2841a6518cd1d629c448d917e19a508b1192314db0519d637c528bf1861862fca918a26c608b11663b46a8d71b6374cb)
(br 105
(k 8 32 0x182384588608d50961843488b1be17c3b8571323846c8c5162598db0b11b63b4708c126c12e569921ba254318db2bc1ce3a8850ed1624b87d12a18c578511ba0e71d4c1192354a307312e2c4488dd0b11da758d91c20926093e1d6354608af1c236c738d72a437c628770b21f4648ad1ba2a44d8db1aa3646095615a304358911c236c0911d4db28c36c4d9521b66a8df0891b6354ab23c2c4608609523844287b0ad35422cab1ae2642646a8d71e43b47091e2442ac709be4981ba2498228c6487515e3543e8931b65a8488df1ae36c588970c11aa4d86b9521ae374ab1b238415a768e127c579861823545989f0fe18c648991ae24c398af1c21e46f8ab3342ac2ac628ad1462444d8c13b46a8dd1d60c1166768eb27c5486e89723c708c919a6586e8db1221ba6189f11e1d636c9b0dd24c658b51b25f8e5)
closed_55_30))
(br 95
closed_55_38
(br 96
closed_55_44
(br 97
closed_55_53
(br 109
closed_55_56
(br 107
closed_55_59
(br 105
closed_55_64
(br 103
closed_55_66
(br 101
closed_55_70
closed_55_74))))))))))))
end Case55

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro p hlo hhi r hrp h3 h16 hx
  have hp : p = 53 ∨ p = 54 ∨ p = 55 ∨ p = 56 := by omega
  rcases hp with rfl | rfl | rfl | rfl
  · exact solve_one 52 (by decide) (by simpa [Nat.shiftLeft_eq] using Case52.closed_52) r hrp h3 h16 hx
  · exact solve_one 53 (by decide) (by simpa [Nat.shiftLeft_eq] using Case53.closed_53) r hrp h3 h16 hx
  · exact solve_one 54 (by decide) (by simpa [Nat.shiftLeft_eq] using Case54.closed_54) r hrp h3 h16 hx
  · exact solve_one 55 (by decide) (by simpa [Nat.shiftLeft_eq] using Case55.closed_55) r hrp h3 h16 hx

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1.result
