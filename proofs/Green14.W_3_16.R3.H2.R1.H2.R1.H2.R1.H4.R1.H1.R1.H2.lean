import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
import Mathlib

-- Proof of Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H4.R1.H1.R1.H2
-- Credit: @GusEllerm

/-
Branching certificates for `Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H4.R1.H1.R1.H2` (single unequal reflection pair at `p ∈ [57, 60]`).
Lane-parallel bitmask unit-propagation engine with mirror folding adapted from merged
`Green14.W_3_16.R3.H2.R1.H2.R1.H1` by @bigdegenenergy / Michael Siebert.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2

def F0 (P0 : Nat) : Nat :=
  match P0 with
  | 56 => 0x3fffffffffffffdffffffffffffffffffffffffffffffeffffffffffffff
  | 57 => 0x3fffffffffffffeffffffffffffffffffffffffffffffdffffffffffffff
  | 58 => 0x3ffffffffffffff7fffffffffffffffffffffffffffffbffffffffffffff
  | 59 => 0x3ffffffffffffffbfffffffffffffffffffffffffffff7ffffffffffffff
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





namespace Case56
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 56 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 56 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 56 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 56 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 56 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_56_0 : ClosedState 56 238 (0x80000000100000000000000, 0x2000000000000000014a12100000000000000000000000) :=
(br 95
(k 7 23 0x1223b44087510a3146d82b4438b31da6c9d618a7287b0c524c1c66c8b114a3a49710614a5186c8e91b65e86d96a39c4d8d50d51b621c758a313639cc10569d63644a8970ee28c3e8911ca548738ed1aa2444d8e93443b4688c51462545587b0d92a4608d516a2b4cd)
(k 8 26 0x6789b1620ed36c4189113e38ca50568c7176718a714a21c3b88313e2c47687d122394c50db2d42b4558b51d63144188912e5781c62ec5698a33ceb10e36c588ed1ca31c3e9b23541d66a87593e31c418db0db2a47182a4ed1c63aca51621aa314af0db2d41f4d93043a4628638d51c655831c9b14a508cf1b21b65a97a1c63046a8590eb36c38c810e32c44b8a11ca0c131ca30c111e2c45789715a1a44290624c095034b13a44c9ce1ca2d45685f1b61ce36caf1aa0a339c6d9820b139cc70639ce3a4a51da1aa548e316633cd10468ed12e1f44e8e70345187f1062d46789914a1da758ad0c536c3b4728af0c22d47396215a39c629b20f621c7285707e2ec74873912688738b11a22946787d29c0a513a33c0d1463b4e91b6344bd0768e51b233c0d146548d50451ca1643c8431222ac278af0ed1564b839136294688769521ce344a3304cd))

set_option maxHeartbeats 8000000 in
private theorem closed_56_1 : ClosedState 56 238 (0x80000000100000000000000, 0x2000000000000000014a02100000000000000000000000) :=
(br 100
(k 8 26 0xee224ed0c21cc4087b1ce1da758d50e31b229c39c911561ce4b9821ce3a41f86308e21c268ab126264598d917a27c6a98e1b21f43d8650b22b4288811aa2ac748bd18e25ccd0eb1b22f4318b30cd3a44394612a2043b8ab1221f40489f1462f44589919a2fc5395211211c358a90ca2fc568950ea354638871663a44f8a32c43045589f09a164408611523ac3a8d515a3645396a0cd16a7487b1d62b46a8c1152364af07398e688718c71361cc5188d1622f45a8cd1a23a4cf0569d62ac5988f12221c4f86b16229c4c8d11aa2fc768cf3140c1364ed1ce28c548b115e3a4a1)
closed_56_0)

set_option maxHeartbeats 8000000 in
private theorem closed_56_2 : ClosedState 56 238 (0x80000000100000000000000, 0x2000000000000000014802100000000000000000000000) :=
(br 105
(k 7 22 0x344c939c3c8d91aa1ce27c3b8a30c621c6c8ab1b6608b31621b64287395a192364568ab13236c6a96a1d22b4cf0c91b22b4588b52841a22a4e912a2ac568c716638c758d50e316220cc10d118e2cc7193e5282d4e71b633c748a510e344569761ce344588db33438c568b51aa5f8e5)
closed_56_1)

set_option maxHeartbeats 8000000 in
private theorem closed_56_3 : ClosedState 56 238 (0x80000000100000000000000, 0x2000000000000000014002100000000000000000000000) :=
(br 107
(k 7 26 0x1d6339323143ac930bd1a23c8831c61d63f8758c52bc38c3e8e928c58838cb10759264e87b0eb1162c46787b10e518e736438c488e90fa1d64a8b510e33c3587b14615e5883ace31562f44590a1c65f8d13243646287b14e2144886f14a2ac6485916a0da2988313639c568771b62f4a10d91d609c3186f0e61f47188d14a2f46d8ad1a2598d50e70e728c599821c616c568c90f628c558eb166162608cd34c274ed)
closed_56_2)

set_option maxHeartbeats 8000000 in
private theorem closed_56_4 : ClosedState 56 238 (0x80000000100000000000000, 0x2000000000000000010002100000000000000000000000) :=
(br 110
(k 7 24 0xe519e1421d45a89b1d65181ca509a638c8d14a1ca438791d21c65e8748eb22434c7597e39c5887389916222c2d48f17e2a43c87b17a38cd10eb1d22bc3d8b510627c6398a3b41a27399235422c3b88d17e3145a8a11a6224578970b2354408e71a21ca1cc689362c44e8728c917e2cc50946608748eb33434cd7)
closed_56_3)

set_option maxHeartbeats 8000000 in
private theorem closed_56_5 : ClosedState 56 238 (0x80000000100000000000000, 0x2000000000000000000002100000000000000000000000) :=
(br 112
(k 8 27 0xcd1a638c1d8e50f628c628718d33ac34c6686513e394758c52bc20c7486912a27c3a8931c63ac38c8510e29c6b90239c38c698ed37438c768e511e07c4d8650c52fc408b51ce4b838cc506e1343c82f03e27c5886517e23c408a71b63b43d8e722415e1fc4999a35cab0a117e3b4588ad1b6394b31aa1261fc758691221ac4187910a34c118cd0bf25c34cb51ba0d524c768771c64d8738d32946b8498eb1ba3b4a30c51ae578ab3041a638caf10a1f4498e51da1944d8ab0831021bc558d31461f47198214a3346996239c6e976042942698951262ac4c8e30ad19a4b88f10226c6a8c11da1265d8a716635ccf05786917e668e50f638c39476982284738d50cd254598dd2f41824988514239c6b8cf17a34cc9)
closed_56_4)

set_option maxHeartbeats 8000000 in
private theorem closed_56_6 : ClosedState 56 238 (0x100000000100000000000000, 0x2000000000000000001afc480000000000000000000000) :=
(br 116
(k 4 14 0x6a8210aa2645485f11e3744e8b1106234768eb)
(k 8 28 0x39cc11ca1865f9aa1ca2ec598e33444386a8c337439c5f8bb0c11866e8971425186e8e317e2ec4b8d50619ca5295a0d5394990284e317e374739aa21c3046e93e28c3e89911a274af0af1ce22438c7710e1441aa5791628c768518bb28439c5094e176374b30fe1ce29c518d107e3745990210e1aa408690c63448507187b0f22fcd5294df05d9361ca4b8730be1764788310e1fc39cb513a294186728c11da518af0768923c87b076982354b314e0af3446a8a71666f861942374e102bcbf1861e4438e11026f8a316a1be3b49f0df374384718dd10e598719521c24d9561c61943a86892e39c3543693e0bf37ca70d124c3447911e16c7084b85b0ee2ac4086b0f62844f8e31ce374bb0579be3e86894a1c23943787511e2345384b0a62b42d8270ae1dc4b8670d639c7190a1fc394708bb1ba4e88304b8e1354b308328c10e39cdf30cb10a30c61ba3c8a914a24c718411c23b4eb))

set_option maxHeartbeats 8000000 in
private theorem closed_56_7 : ClosedState 56 238 (0x100000000100000000000000, 0x2000000000000000000afc480000000000000000000000) :=
(br 108
(k 7 22 0x559da3745a8e5142304bf10a3ac3b4728c33841825f8e11be40824c6197e384750c30562043e89f16a3842fc751d6468709061862fc1d8890d22d4418ad1c26a818cdf15a1f46e8751c23541aa6f93e394419623a427c7288b10e0b43b89d0f21ec548e110628c4886a8ea0851aa6f8e52c42d4ab2cc2fc6e9761da688e7)
closed_56_6)

set_option maxHeartbeats 8000000 in
private theorem closed_56_8 : ClosedState 56 238 (0x100000000100000000000000, 0x20000000000000000008fc480000000000000000000000) :=
(br 105
(k 6 18 0x354e31862145486d08f1d4758ad1ba1ce5a8a31a21a238ca50d11aa5985f9b20bb14a21c618d137c748d915a588e5)
closed_56_7)

set_option maxHeartbeats 8000000 in
private theorem closed_56_9 : ClosedState 56 238 (0x100000000100000000000000, 0x20000000000000000008dc480000000000000000000000) :=
(br 101
(k 7 21 0x1d63b439c4088b0aa1dc3f88937c1fc3b88b1763c83b4e728c34c7194a1be2847589703622c4d8b52a439c769a216a21c3b8ad08e2944c8e31a261821cdf1a63a47188b0ca1d43f9620e734cd50ed1aa2fc5888716a1d4519561aa2ec4e8b52bc3b47496609f1462c4ed156154418b51a612e27ce91863acd90eb1b23b4518bf1aa3a4e1)
closed_56_8)

set_option maxHeartbeats 8000000 in
private theorem closed_56_10 : ClosedState 56 238 (0x100000000100000000000000, 0x20000000000000000000dc480000000000000000000000) :=
(br 107
(k 7 20 0x1261ca508691ba1ca4286993a0dd3945a8a517e142428611565186987b1ba0bc358851121fc6a88f1464885a8bf344418344599ca34caf14e0c629c5a8b31023a4448d117e6c87088f1a22945f8a315e20c698a71d2608718ed3ac3b4cb)
closed_56_9)

set_option maxHeartbeats 8000000 in
private theorem closed_56_11 : ClosedState 56 238 (0x100000000100000000000000, 0x200000000000000000005c480000000000000000000000) :=
(br 103
(k 8 27 0x1be22c658d107516a35439c708f222c32c9d2ec6e86f88314224c528e721c768e90eb0ea1a423877132294598d11ce32c408c31360d62046c8c32ec3ac7f1da2d426cab12e4f87489f1561d23acbb0bb2d43acd10e929c598dd2a41aa6c96214a2c4458531861fc39c970ce364508a91be2ac758b5166374d30cb186274588410ba24c5d89b0e734c3b4a90471be4b95a1d63b4688d51ba6b8528758e927c3a4bb06a9262385d92e30c2948716a3843b4ad1ae37cc1)
closed_56_10)

set_option maxHeartbeats 8000000 in
private theorem closed_56_12 : ClosedState 56 238 (0x100000000100000000000000, 0x200000000000000000001c480000000000000000000000) :=
(br 102
(k 7 25 0x1da16c478731063ac698bb0ed204428931ba2a47285495e2b46b85d9aa13a344cb0a71766c8548d92ac35c6589315634c72962156204548ed1a228c6989737c26c588d9152354538c112e2d4218df1563ac4e8d71ba678e3)
closed_56_11)

set_option maxHeartbeats 8000000 in
private theorem closed_56_13 : ClosedState 56 238 (0x100000000100000000000000, 0x200000000000000000001c080000000000000000000000) :=
(br 94
(k 8 23 0x1861561ec6886894e394508cb14a3b4749be1be2044d8671262cc658d114e3a4a30d139c1ba7285190a32c3a8e71aa2343547f24414e6f8c30ea19ce10659be1c272829c3988f0ce1d4528851ac3f8cb2fc7493a0d530c6e8a313e274478bf0df294398931961f45388715a548738dd3ac1be5f8d51261f44d8eb0eb3443ac9113a1d64c87593e2cc4795e1be354598b11da374394a31061da4f87694e38437c3e91a1ca4e8eb1a23a4d90619ca364748ab1966b83488f10221c6c8b31863443ac6c93e1ce568b11da35ccf0cb1d63b4748e50cb26c738588ed28c5786c99e38ccd)
closed_56_12)

set_option maxHeartbeats 8000000 in
private theorem closed_56_14 : ClosedState 56 238 (0x200000000100000000000000, 0x20000000000000000051cc180000000000000000000000) :=
(br 105
(k 7 24 0x4b8488630ee36c5885f11a32c719aa27c354769521323d8768e715623c4f86f0e62a45f8df3044487696616235423875096174658df042184488b313e30c4c8608d52a45588915e5286a8ab17e254618a1106224598db2d42d4e10df1c22cc5a8890bf1ec578ab1aa568e5)
(k 8 25 0x768e71c2394498e90490be2843d8729ce38c4589f11e2a437c3d8b31022b45396a1c21be5287093a2244584396a2a44197a0e737cb132c10224c438a72f47083ac769c25689704d8ad1ce6f9622d4529860a73941e44e8a70ea1343287b0c239ceb1162444c8579be1d61e4528cb0d623c4d8b313e548e309920c23c538a513a234318771062fc719562d41322ccdf1ca588264eb1c65686f88d16a2b4499866a83e85f1161424f8590a12cc3086f14e0e72949911e38c488718b30de39caf1d63a429c739521aa3f8759121d639ca30d51c63acc30a921c186538770fe204498e911e1d6578548af2942a4871662444297a6d8728738124e50ea214931462744887392e17e5587f0e5156569c222c1363b8971ce1ca718571b623cc30af1c211c4b87513a3a4738bf2942fc870529b639ca90e5254538718bd152194468b315e2ac739aa37cc1))

set_option maxHeartbeats 8000000 in
private theorem closed_56_15 : ClosedState 56 238 (0x200000000100000000000000, 0x200000000000000000514c180000000000000000000000) :=
(br 103
(k 7 24 0x1d2738659d61fc468ed1522c430c5296a2cc3ac548b32842a45a8b31421fc248df1ca2c4d30769ca2c49702a4d31ca264ed0d61b45a87310e224588df17a354ad0588a139c769561d66d826ca51a611c3d85d11a104368bd1b61cc438c311225425c6995a274558b11be354c10d318224c214738be0ee27c768ea3ace1)
closed_56_14)

set_option maxHeartbeats 8000000 in
private theorem closed_56_16 : ClosedState 56 238 (0x200000000100000000000000, 0x200000000000000000504c180000000000000000000000) :=
(br 104
(k 7 17 0x1ca37c37c769d61d6348348911362346d8c32f43847486f1b6448a711632c1d6384328be22caf05389f3ac6183315a2c4768cb1364a8728cb1b6384b50d513a254588e116a1d2538a313e22c7697e17a2bcc10df16a394d3)
closed_56_15)

set_option maxHeartbeats 8000000 in
private theorem closed_56_17 : ClosedState 56 238 (0x200000000100000000000000, 0x200000000000000000404c180000000000000000000000) :=
(br 108
(k 6 27 0x5a85d1062043187b13233c7688b1621aa5f8851c636c548698ed04d2fc7193e22421cab09f1622d4e10769d6384a30d330419e758e12f42fc718ed29c344c30c314e508e7)
closed_56_16)

set_option maxHeartbeats 8000000 in
private theorem closed_56_18 : ClosedState 56 238 (0x200000000100000000000000, 0x200000000000000000400c180000000000000000000000) :=
(br 102
(k 7 25 0x9b3a4618748ed1324a83b49309e1ec3785b14a3543b9021ce30c5586f132508cb0fe2d410e528cb0ea26c2f8b51c2304d30c32b429c5f8cb0e9204418a51c22b4af0e91ce29c568c3224142769620e129c3e88d09a20c274758610ca214558de2044987f0c31aa578a50d5264588cb0609ce3aca116a5e8608d314a2c4708b50f63545699e17a21c5f8af1961ec588b534408f304ed1d621c568d536c718d9)
closed_56_17)

set_option maxHeartbeats 8000000 in
private theorem closed_56_19 : ClosedState 56 238 (0x200000000100000000000000, 0x2000000000000000004008180000000000000000000000) :=
(br 98
(k 8 29 0x4b88714e708d51b639c448739322a4558a311e38c4e8354d91ce758738990f6274548eb15a23c7692604f9c2608eb1aa264549220429c23a88b1b2394af0e5112364718539c2264bd06c9aa3947192a15e508738568ea1ec558bf17a2a46d8a11122744a899294364488a114a6585f8ed1222646d88b1961d6508a31ca6f81964887d1561e4608a1152768e51aa2bc719a61c23946c8ed18236c078af1a6688708ab1b639cb50769822741b85115e2842c8991d6132568b51a6254478ab023cc13b4db1c6364cd)
closed_56_18)

set_option maxHeartbeats 8000000 in
private theorem closed_56_20 : ClosedState 56 238 (0x200000000100000000000000, 0x2000000000000000004000180000000000000000000000) :=
(br 99
(k 7 27 0x23cb10c6244678748df19e4c8d50fe2b45982cc9d2945387397a26c3b4671ca38c1be738cd19e3a4478971c62b4394a514e2cca10b511e26c538e50e92847193e0bd1da738b52a43a4548671aa2b4ab0cd1ce6d837ce71b628c4b8951ca3547198a34417a314df1aa1045989911e26c5286a8e32b46d8ed3ac6c8e1)
closed_56_19)

set_option maxHeartbeats 8000000 in
private theorem closed_56_21 : ClosedState 56 238 (0x200000000100000000000000, 0x2000000000000000000000180000000000000000000000) :=
(br 110
(k 0 0 0x0)
closed_56_20)

set_option maxHeartbeats 8000000 in
private theorem closed_56_22 : ClosedState 56 238 (0x400000000100000000000000, 0x20000000000000000098dc381000000000000000000000) :=
(br 96
(k 7 20 0x8f11a1dc2888907628c3b47390e1d23ac7195e16623c2a8eb1063b4db0759ba38c708e725426c718c33543b46a8e73442bc7189b1a225438ca31c239c2bcd52441ca618611d236c4187f1561c27588715a28c458d124c1d6708d111e244588ed1ce28c4593e18623c768e714626c9d0c31aa2c4568a311e21c4d87d16a2cc418ab1da394a70ed1ca39c718c313e29c3d9421da2ac7089f0e11b65787594e21ca5)
(k 8 23 0xdb354658709861b632c810e91aa2fc69146264738708e71e436c408991ce3e8578b31ce2649f0e9374e506a8e929c3a4610f61aa438e119638c3445f8111963843d8511ce20c7193a13a1bc438831662bc318ab1ce3846a8dd1e417c458af0d21f46a8dd1c64c8658dd0e91664a8d50e61d44183a8cb2744f87b1c63f83c8e31b6344933ac1d6518718e511e2d43ac4397e20c558db32c1ca658e315e1d6688771322d4d503a9d6394dd0b50be20c428e31123446e8db15e7086a9ce4881ec558db32c7485f1c635438c338a30961744a883244598728cb1b43c8e101fc459967593e0d5394a70e51d639c6d96a1ca3acdd11e30ca10e917e0e93acd10f227c718c30eb10230c689ba1d250823c438a3394cb1565286e87711636c4d8759ce2fc1c27298629c27c538b1264384468dd2246a87587d13e1d43f8990be22c3c8e31aa26caf026caf1ba354eb344ad030ccb394ed))

set_option maxHeartbeats 8000000 in
private theorem closed_56_23 : ClosedState 56 238 (0x400000000100000000000000, 0x20000000000000000098dc380000000000000000000000) :=
(br 84
(k 6 14 0xa336c7189117e728749d615e30c718831d626c4f9821da2fc870ed24c3aca70e31ba30cd50729b63ac4f89b0ee29c418e30eb3544395a1ca3ac1ec6d97e1aa4f85f8ea2942fc9d1562c4cb)
closed_56_22)

set_option maxHeartbeats 8000000 in
private theorem closed_56_24 : ClosedState 56 238 (0x400000000100000000000000, 0x20000000000000000090dc380000000000000000000000) :=
(br 107
(k 6 16 0x30c529d239c22ca71022b430ca11ba2cc142608d517e2c47189315a37436c7190a1b6658618e31662fc8b0991aa304458890a511c508dd1da4886d95e728ab)
closed_56_23)

set_option maxHeartbeats 8000000 in
private theorem closed_56_25 : ClosedState 56 238 (0x400000000100000000000000, 0x20000000000000000010dc380000000000000000000000) :=
(br 111
(k 8 23 0x28c548eb1aa5086a8e724430c9d0bf1664c8a70e720c35c658e510638c8b0c316218c7188723430c6a8b31d635c810770ca28c7286b8bf19628c438e50ca618a70824983587510629c7688116221c738a31523acad0568b130c538b51963ac8505a8d7116354911021443288d1321cc438b11ce4481ccbf1aa1744887515a1843ac631123b4144759962346b8e30a11563ac338810fe498488e328c9505f92a2b4728891ae29c598812bc1a44384e91239c418af0b32b4e1079050922658af15228c728ad14e38435c9d1d639ca506a8e12fc408d70aa38c264690ea2b448848946688e9)
closed_56_24)

set_option maxHeartbeats 8000000 in
private theorem closed_56_26 : ClosedState 56 238 (0x400000000100000000000000, 0x20000000000000000010cc380000000000000000000000) :=
(br 100
(k 7 22 0x39c7287294e14e2cc558eb1c63443b8da1ca488a50e714e21c558dd28c2cc7589b14a2ac6d9261d236c759021d65f85f8e11a23745395a0eb36c7288917e3443acad10627c6e95e1d64c8304e5166374718db136384a10e515e2fc394a71261ca6586d96a548ed1ae1a2112408a90d6394508b51da3a4df)
closed_56_25)

set_option maxHeartbeats 8000000 in
private theorem closed_56_27 : ClosedState 56 238 (0x400000000100000000000000, 0x200000000000000000108c380000000000000000000000) :=
(br 102
(k 8 24 0x196384a70a71fc39c9d14a1962346a92a3447689b1b61a41443985f1a236c768df0fe2445a8e50db294c30e10e62d46d8a51d237c890e11d2394758ed1ae36c448608ed1be619261ce30c158890fe204348e51a236c248d712626c608cb2c43546f8930ee3b4749321da39c688cb0ed3ac3b4418ab1d62344a89b1a2608a51d237ca30db1963944486594a244394930ee29c518769821aa6f8d72a41a230c7f1ca384354a71560eb1e49d14613a4d8709121d226451881156274659261be548d72fc3544a8a31d2578758ed1463a4578e51ce648e3)
closed_56_26)

set_option maxHeartbeats 8000000 in
private theorem closed_56_28 : ClosedState 56 238 (0x400000000100000000000000, 0x200000000000000000100c380000000000000000000000) :=
(br 103
(k 7 23 0x16a458670668562d45898238c16235c2b2742746f94a1c635ca90b519a3c8338a51a21d42c8d51c61bc548b11ae6583c88b1021be738c30d12d45486719a1be3349d1620a73a471982518618e31ae498254608e73ac5293e0f23043a87715238c6b89f32426c618a71aa1d23acc10eb19630c4a8a72745887396a5086f95a2cc146284428c13ac6b8c919a6d8324e323c768dd)
closed_56_27)

set_option maxHeartbeats 8000000 in
private theorem closed_56_29 : ClosedState 56 238 (0x800000000100000000000000, 0x2000000000000000000b41780000000000000000000000) :=
(br 108
(k 7 22 0xb10aa6e8651ca29c4483518a1ba2346f8ed18a55875966162132314dd1122ac658eb14e4f82b4c91621ba32c6293e224558df2a437c548890b21fc4e87515a2ac5392212237c629aa1660fa2cce514e2ac758790e6374588d530c1da568890ed2ac328b313e30c3b4d521c15a718d51da21c2a8c3152314a10ed0ee2a4728a710a21c6a8c52d41ba518d50d5284438a91964784289d1d623c618c51aa6d8e7)
(k 8 33 0xa30f22542888f0ea2cc3f89b1da27c6f8e71d611629c448e11560eb32c6f9221d6478719462044c83949f1da2244789910e4b84495e2ccc9027cc91d2384e51d65086593a1be13a748cb1c208514a384e5284478991920c91d2728df106264910658893946f8991664b87690e166579aa1be1d6708ed0df28c5089f12e1da6589d0a11c6488d52b41561ac4e85911a294768770ea1ec3f88b1c66f8e51423a415e6f8fa21c394b31861be36c7199232c0e1214df2b437c748c315a194971062644f9621d604532c3286311e3ace510e20c458971661ca37c6d9921ca508ad0db3b43949f0749be394b12a43ac5987915a1da548a70ed22c3789f0e51666a87296236cb504d9ca1ca7483a4e51d6548b11da354dd03e8e71d26f8719ca0e937c7286f9924886f95e23c5086f8ed28c36cb51ba2acc5))

set_option maxHeartbeats 8000000 in
private theorem closed_56_30 : ClosedState 56 238 (0x800000000100000000000000, 0x2000000000000000000341780000000000000000000000) :=
(br 107
(k 5 15 0xe51c62b4428a51ce36c758758df1c6648871d2374588c50c318a2044c88716a374358eb1ce2c4d9)
closed_56_29)

set_option maxHeartbeats 8000000 in
private theorem closed_56_31 : ClosedState 56 238 (0x800000000100000000000000, 0x2000000000000000000340780000000000000000000000) :=
(br 96
(k 8 29 0x2bc3f9b639c2cc568853843748919235c1b6314af23c36c4f1d60b32147187715e39c950e91c64b86d8aa394095036398853843e8e30da22c648db1ba25cb100782b0f2134358e90ea234588ad384378eb11636c9f0e716620c4a88b13e224648738de374a306d98a14c3794a166374588db2d4126708c91b66a86e8c910e39c6b8b336418a6d8e71ae2cc518e90fa18a6a8c92843ac708d514a28c6c8e71925586b83b1063246e8af0e5254518b51163ac9b0d51ae234314db11e2c47586a9561ae38c6d94a26c9d0739923545589b1d63a47194e1ca3ac5987392a2845688712e0e52c4c91361925186293e29c4e8831ae548df)
closed_56_30)

set_option maxHeartbeats 8000000 in
private theorem closed_56_32 : ClosedState 56 238 (0x800000000100000000000000, 0x2000000000000000000140780000000000000000000000) :=
(br 105
(k 7 20 0x294b11362cc758e11221c6578748dd16a3b86287b14a38c4d8c312a3846a9261262bcdb08512638c24ca51462b46e8eb1be608708b5116264488dd0dd314718748dd1da518db18613c7593e1b63ac7486d9823845a9421422945a91e15a284478911863546d9b214222c5185093e2443f8731362c4378931be1dc6a8e91c26586e8691662944c8af1b623c758d7196548e5)
closed_56_31)

set_option maxHeartbeats 8000000 in
private theorem closed_56_33 : ClosedState 56 238 (0x800000000100000000000000, 0x2000000000000000000040780000000000000000000000) :=
(br 104
(k 8 22 0x12615e3146589b3842b8d91ce3ac3544c8db16234c9d1d20eb3a4658d51ae528ed07b14a3ac3acb51a622c6b9520eb3a46a9661aa6e8748d711a3b46a9861d62cc6b84f1c230c769921d232c458b527c3844a8c91122cc3587498a1d64f8b50e732c39ca909d30c768739b25184a8891022941a8c90c62a4748790991aa4e8b51623b46294e0db27c3ac8911e2343c8951ae3744d8a30519ce24c4d88d1a6528a90519ce3ac6d95e12628c6a94e37cc1)
closed_56_32)

set_option maxHeartbeats 8000000 in
private theorem closed_56_34 : ClosedState 56 238 (0x800000000100000000000000, 0x2000000000000000000000780000000000000000000000) :=
(br 102
(k 8 23 0xa532cd115e35c6a8e50af1e430c6a8dd1ca2bc398d32544884c8ed2a41a63943c8e112e768a9284478428eb12a2845784a8652a4698d72743846a8ed13a1cc728768e52845494e1ae3747098a14a12c4488714e2546e8d53042944889b1ca1ca304a114e32c29c9513a30c418d724c354368811525681526281907e07c0e835086144428d50b226ce91d6384ab07598624c6a8a11562b4628d71ba6c8608df1122b46c8c31ba28c30ca911e3ac6a8ab1ae648e3)
closed_56_33)

set_option maxHeartbeats 8000000 in
private theorem closed_56_35 : ClosedState 56 238 (0x1000000000100000000000000, 0x200000000000000001b9c2f80000000000000000000000) :=
(br 110
(k 6 16 0x31c728b10de1cc5a8e71aa3ac214578e7146284568eb2ac16628c559da3a4728b11d6468568eb12a354588e72742cc768c7314354d306498e34c4a8c511a394910c91ce3948f)
(k 8 23 0x768e30c63a42f94e2345a89b1d627c598850e72bc2bc599421c625c4d94a2ac3b4728c91c624c378af11e27c3948d16a1ce2bc4d8b316a508738ed15227c5594a0f622c518af14a26c9531c2944a88915e2ac598eb3142a43f8af18e12631ca10639423a8e51c61d638cc50c510e3948d0738c510e4f86d11a31c3987f0ee25c729121d61cc458971ce26c588e52543b4b53541d2718e716a27c5585989314638c638af14a2d44a88f13e2ac4d9921da39c4a8e335439c5595a1ce629221ce29c4f8a31621ce3b47494a23c758ab1664e86a8951c61bc5581da6492e21c5589f1d2738738d51c6314348b31dc39c368a913e2b4930771c62544686d1263147586293e2ac314ad0c51ce518b32841da4f8ad1361ac5587d0de2cc6a8c72d41d22b44487d3b43b4c51aa1bc314a324427c4a86d07a1da5087f1362ac4b8770e62cc448204ed2d44689123cd3))

set_option maxHeartbeats 8000000 in
private theorem closed_56_36 : ClosedState 56 238 (0x1000000000100000000000000, 0x20000000000000000199c2f80000000000000000000000) :=
(br 109
(k 6 17 0x1aa0eb284ab0f624c728769461d64a8a90d527c638638dd2c42ac7595a18a31c7694a38c354718b132438c648a50c9234af)
closed_56_35)

set_option maxHeartbeats 8000000 in
private theorem closed_56_37 : ClosedState 56 238 (0x1000000000100000000000000, 0x20000000000000000199c0f80000000000000000000000) :=
(br 97
(k 6 20 0x3781d4e31aa578891ca2344f87193a1d63a47289f0b609c4689d2942a4b10fe23c5a8a30a72b46987187f15e3ac588d311e6d85788513a39cdd083136274538d31c637491)
closed_56_36)

set_option maxHeartbeats 8000000 in
private theorem closed_56_38 : ClosedState 56 238 (0x1000000000100000000000000, 0x20000000000000000191c0f80000000000000000000000) :=
(br 107
(k 6 13 0x2142d46187b18e324a10469b6324af15a1021bc6a8b3186374b11ce1ce30c4d8eb13a538748eb18636c418811ce528354eb1b634cc5)
closed_56_37)

set_option maxHeartbeats 8000000 in
private theorem closed_56_39 : ClosedState 56 238 (0x1000000000100000000000000, 0x20000000000000000181c0f80000000000000000000000) :=
(br 108
(k 6 20 0x284c318e3547684796238c628db0ed16a2542c8d710220c35c8b18a38c6d9460db1da519121864e8648c524c3b44489d18a1a4588c727c2c4718ed19253831c831b631451893186558728db1c6568e7)
closed_56_38)

set_option maxHeartbeats 8000000 in
private theorem closed_56_40 : ClosedState 56 238 (0x1000000000100000000000000, 0x20000000000000000081c0f80000000000000000000000) :=
(br 112
(k 7 26 0x9f1ce35c71830ce725c3f8850e71ae1ce5187d122418eb0b31461c6628850963ac699261262149b0d329428c488450b21942786f12e1743c82f0d638c38cad10a3ac38c7589f2944d8d71ba364af0af1ca2cc7187d13a3ac698dd23c35cc90e71b2558ed)
closed_56_39)

set_option maxHeartbeats 8000000 in
private theorem closed_56_41 : ClosedState 56 238 (0x1000000000100000000000000, 0x2000000000000000008140f80000000000000000000000) :=
(br 103
(k 7 28 0x498650649b63b43484f1c61ca4b87295231c519421d236c298811c63b85485d08e25c5193e18e27c6d8eb254142768e308e1cc4987710e3944a95a2c43ac768a113e2c4a70d312e3acc50498ed0ee2f8e52242847689722c25c528d32741da324a11162a45889b15a558284ed1923946d96a15a29c558db11e2044488b13a1dc4a86f1626c8728eb1b6074528c508e6b8728d73543546b8d91ca2d4558d315a618428d911e2ac4986b9923ace1)
closed_56_40)

set_option maxHeartbeats 8000000 in
private theorem closed_56_42 : ClosedState 56 238 (0x1000000000100000000000000, 0x2000000000000000008040f80000000000000000000000) :=
(br 104
(k 7 18 0x1a639c6b8418e31aa35c6794a19e3a43f8691262d4a70a71aa1fc678d72a4126528db2b435c468cf1b228c6d88f1a66183ac419ce1e42588f18622c568c711a33c6d93e1ae2cc4f8db14638c618891b25785a8d715e4d8ed0b31b631cdd)
closed_56_41)

set_option maxHeartbeats 8000000 in
private theorem closed_56_43 : ClosedState 56 238 (0x1000000000100000000000000, 0x2000000000000000008000f80000000000000000000000) :=
(br 102
(k 7 20 0xe111e374768e50e11ae4b84285713a3947392a12e1ae5187d1da508d50eb14a394678d51c2618748e11ce3b46792219e35c488c31062b4758ed26c3ac708e912e39c6a8c32ac28c648510ea186478690722843b8ab0e7314318d70eb2744d8ed29c1123144a9ce384748d71b6578618af1ce688e3)
closed_56_42)

set_option maxHeartbeats 8000000 in
private theorem closed_56_44 : ClosedState 56 238 (0x1000000000100000000000000, 0x2000000000000000000000f80000000000000000000000) :=
(br 111
(k 0 0 0x0)
closed_56_43)

set_option maxHeartbeats 8000000 in
private theorem closed_56_45 : ClosedState 56 238 (0x2000000000100000000000000, 0x2000000000000000001141f80000000000000000000000) :=
(br 105
(k 6 19 0x3a45689f1be2ac1d2508e733c6d8e11aa3743f86e8ad0ce284478ab192428990dd2bc374970ed1ce498569ae0a53b4708af1be3246d8971ae588e5)
(k 8 26 0x13a1344084f0ba264d50f638c738ed3ac0a127c4a88711a33c348771026a9be2441be3ac328871d229cd51c25787f1461661bc678eb3941ce2a43c8e30fe25ce51d63544f8a312623c508ab2943941985d14639c378950758ed22c5099626c6f8728df0de1ac3c8992cc2f87299e2945583b4eb354ad0449663b43f8ab0e61da4087b11e3843b49512e0e1394af0fa2845183a86f1062347688911623c7593a19625c4486f33c3ac5187f13a2bc3a94a5a8598384e51be5685f12e354678e30df284538729461c23f832ce5294478e91ce6b83b44f9ca37c568d51ae3842544c8ad13e25c6b84d2d41be409461ca5280ace51be166498a313e284af11e2acc90558b51923a4df2c412e1dc5a8b31aa20c5688512239c648e91ae6f8eb032c9d37c7585d1462947493e3b4dd0e51da20c7085492235c2d8a311a0cb15a3844488d3947311e3ac6e83ac750be284718ed1925286f962354db))

set_option maxHeartbeats 8000000 in
private theorem closed_56_46 : ClosedState 56 238 (0x2000000000100000000000000, 0x2000000000000000001101f80000000000000000000000) :=
(br 102
(k 7 19 0x39c768498af3846f8b10a91da4d8708cf1ce518738a92ac29c518990ce2b4578b12843b4b50ed2941ce4c8ab1aa37c508e1162658eb0ed0fe37c759b615236c768df15633c911c612a294738cb1921b66a8971562647191e1da274738991ca14e2c4cb0e51da528769222d46f8ab23438cdd)
closed_56_45)

set_option maxHeartbeats 8000000 in
private theorem closed_56_47 : ClosedState 56 238 (0x2000000000100000000000000, 0x2000000000000000000101f80000000000000000000000) :=
(br 108
(k 7 25 0x1ae0de3ac70865274268d51d21963a43f8dd2d41ae4e91e08a154058e12241ba4e8b527c3a44787f13e37c458dd25417c1e85d1be374448911e41965a8671223748d08d11e384ab1a612e204598d51566486a88f1d62244a8e524c37c3584d10e2d47488f1d622c6782ccd51be4f86b91a2ac6994210a1443e86b166284478931a633c709620ae33c758931562c46489529c354db04a996354548db1ba668e7)
closed_56_46)

set_option maxHeartbeats 8000000 in
private theorem closed_56_48 : ClosedState 56 238 (0x2000000000100000000000000, 0x2000000000000000000001f80000000000000000000000) :=
(br 104
(k 7 24 0x758758d522c4a8e31ba1ba488499321ca3c87591a1da4386e8e623c678cb1c21d615c6a88f0e5196538e314a2449d0eb1da518758e10d5274538a3122294648a91b623c4a8e32bc588758ed1c6374cd06795a6b8748eb1ba698598eb19a374d9)
closed_56_47)

set_option maxHeartbeats 8000000 in
private theorem closed_56_49 : ClosedState 56 238 (0x10000000000000100000000000000, 0x2000000000000000400013f80000000000000000000000) :=
(br 117
(k 5 26 0x1663641687b12e1bc2184f0b2264518a70da1e4418a11be24c478cd32c698e319e0a728c6a98a13a314b5)
(k 8 29 0x6d9be09b1321844086d95621c6a889334ad11e3a437c6988311e3a41fc338a50f221c1843c8830d626cd112e264448e9334738d7126578e305099e23c718dd1ce35c4f8af1be1be2bc6d8751c62b4850d1126274478dd15e35c7f0d11c635c699463a4b104a9562c42685f1061ec4386512e1d44089112638c738a31ae6c83385889f0fe20c478951e41e46a8d725c73832c3c99a37c9d0b106239c6b89713a508811222bc518e31d253824c659be23c6d8950509aa1b42e8ab0aa17c3b8df0ca24c719b21be3a86c87321c4886c8a111e0cc3a88d20c1744a90225c518569ba34434c448970ba194688e310e1e44888f1261546c95e0cf1b2354df12a2bc518e3162538e92cc3643346c95e1463c8334518951266586310e3446e92e1b2334a70cb15e4286c8a713e2c4a11aa33c7398a19a374738d718a3641ba518972541b2698df2cc3a46b94e2ac6d96a1a223c528d71aa24c37c9b19a2cce5))

set_option maxHeartbeats 8000000 in
private theorem closed_56_50 : ClosedState 56 238 (0x10000000000000100000000000000, 0x2000000000000000000013f80000000000000000000000) :=
(br 118
(k 4 12 0x1b223c558a719e26c588e91ba2d4668db)
closed_56_49)

set_option maxHeartbeats 8000000 in
private theorem closed_56_51 : ClosedState 56 238 (0x10000000000000100000000000000, 0x2000000000000000000003f80000000000000000000000) :=
(br 100
(k 6 16 0x528cf19a2242d49f1d239c728eb0d91d6314a312614e33c698ed1ca598538610d6224498cf1b6478758d31664d833ccd16a3ac768d7146558dd)
closed_56_50)

set_option maxHeartbeats 8000000 in
private theorem closed_56_52 : ClosedState 56 238 (0x1000000000000100000000000000, 0x2000000000000000090043f80000000000000000000000) :=
(br 109
(k 4 8 0xa7324748d11c63946a8eb)
(k 8 25 0x488df0dd1d6658ed0dd33c0cb314768cf2ac8d0fa18a508678c52b472832c6731c6a8678e512e1ccb106795a19e1d43685b1be548811d63b4314768eb19e498851062c46a8568cf2cc33c769560ab19cc70670c72ac0e8531ca2c4679421da3146a89310a20c3488b0c62346e8b105e38c7d3241be768e51aa32c394a30c62344483b4cb19e7588f1d231c3b4dd0c914e23c448450c210c458a91d63a4ab21c33c478748931c63144889f254508dd1121aa31c7d04b8933b4ad1ca6983a4b318e1bc6f88719238c3a4a10c919e458eb1ba224629ae0f627c5986b142074328ed0e621c2cc679a616632cd50dd1dc13e6990a19614c318650fe314358510de35c3b8411e4354368770fe314768d322433c4a8611d61bc6295a0768aa6794e1d229c7689f1a628c8d0d32c4394768831d6314519921d63b434c871525596a1663ac628cb1a61d64982b4cf21c32c8d11228c28c7496a3b4d1))

set_option maxHeartbeats 8000000 in
private theorem closed_56_53 : ClosedState 56 238 (0x1000000000000100000000000000, 0x2000000000000000090003f80000000000000000000000) :=
(br 102
(k 5 17 0xcb264ab10e354468c516a23c5485593a3b46b8678ab1d632ca70ed2c4718d1)
closed_56_52)

set_option maxHeartbeats 8000000 in
private theorem closed_56_54 : ClosedState 56 238 (0x1000000000000100000000000000, 0x2000000000000000010003f80000000000000000000000) :=
(br 115
(k 0 0 0x0)
closed_56_53)

set_option maxHeartbeats 8000000 in
private theorem closed_56_55 : ClosedState 56 238 (0x100000000000100000000000000, 0x2000000000000000011243f80000000000000000000000) :=
(br 110
(k 5 14 0x2d49b0ad1aa20c870c716a22c4488d1224f8a51521965988f1b6166758ed)
(k 8 32 0x18e628e91b60e539c3687f13e38c6d87d1be20cb10c91aa1ce638e919e548648911521d6448770e729c4e86487712a144d50e71aa628831c6578638728cf18e7390e1aa31c649661ca1aa39c678c73ac718c90e72a41ce5193627c31c5187f19217c4f92a5286a8df1d21162bcb308b1d43b87393a1d239ca50e91ce2c43688f13a2949b0eb1be5186f8e92546d96a0d51be3142585d0da204930aa1944581f12221c4488f1061dc5a8cf1362cc39458932294738e91b66b8728b10ee3546b8df13614e2445288313637c3b8950d236cb50e71ae3145190e1163a46d8a518a4f8498c92cc8d027cdf18e264259922745987596a1c6348771ca21c6787587b132468b10e51be264d70eb1c636c2f8cf0ee0e33ac7295e27ca52b435c739da192192448d512621c5986f1321ca2cc6d9462b463823cb50de3243e86d1062b4a515e1be1bc648ad15e4a89f1c61661bc3e86913e36c5687b1aa2947191a3b4cb))

set_option maxHeartbeats 8000000 in
private theorem closed_56_56 : ClosedState 56 238 (0x100000000000100000000000000, 0x2000000000000000011043f80000000000000000000000) :=
(br 105
(k 6 19 0x6b96231c738b50e3224458911d236c27c8f0f63ac6e8588d72a432cb30639022346289505e14c2f8550fe374a50eb1be568e5)
closed_56_55)

set_option maxHeartbeats 8000000 in
private theorem closed_56_57 : ClosedState 56 238 (0x100000000000100000000000000, 0x2000000000000000011003f80000000000000000000000) :=
(br 102
(k 5 11 0x39c7289914a1b66586d8d71be1ec8d1d234c394658db2bc718dd)
closed_56_56)

set_option maxHeartbeats 8000000 in
private theorem closed_56_58 : ClosedState 56 238 (0x40000000000100000000000000, 0x2000000000000000631103f80800000000000000000000) :=
(br 100
(k 6 18 0x1ce18c528991ae3747485499e1b41d24d92e21434c6d92a39419e568a11ca3a46b92615a374548470be18c478951d235c638af12e214a31561b63745a91a1ca33c91)
(k 8 24 0x18a2bc318df1ba20c314e919e2c4698678628d710e31c5088319e34ce71d25587290a0af0ca2b46e8790d62d46f8a10fe658d519e4a832ce91ce3145286f0e93946b8d32741ae558d323c18e658d30f617c6786b8a115e6286515a1ae528850e71ca589261ce19c3588f1d22146b8e50e512e18c2686b10a2b46b95e2d4639360b133c218391ae31c428af12a274628e912e5183949b1962743d8c714620c6e86f8fe184378d71a6354438af06e9ca37ca90d525432c638d52acdb06a8dd32c3f8b51be0d228c3b8dd1aa1fcdb09d1b63946f8790fe2d4c51ae21c6792213a1ca2947395e06912228c529d235c6d8e531431c7913225c6e832ce71ca588588db34c36cd51be1ce3a44a8db2d48d0c516239434c4889b19e7486b9b625c89))

set_option maxHeartbeats 8000000 in
private theorem closed_56_59 : ClosedState 56 238 (0x40000000000100000000000000, 0x2000000000000000631103f80000000000000000000000) :=
(br 83
(k 5 15 0x1361ce2944c8739621fc394a132c4286b8c92ac39ccf0e51364486496a20c4e887)
closed_56_58)

set_option maxHeartbeats 8000000 in
private theorem closed_56_60 : ClosedState 56 238 (0x40000000000100000000000000, 0x2000000000000000611103f80000000000000000000000) :=
(br 113
(k 0 0 0x0)
closed_56_59)

set_option maxHeartbeats 8000000 in
private theorem closed_56_61 : ClosedState 56 238 (0x40000000000100000000000000, 0x2000000000000000411103f80000000000000000000000) :=
(br 117
(k 4 10 0x628951322b46d8c91ba354658e3)
closed_56_60)

set_option maxHeartbeats 8000000 in
private theorem closed_56_62 : ClosedState 56 238 (0x40000000000100000000000000, 0x2000000000000000011103f80000000000000000000000) :=
(br 118
(k 4 13 0x1366f86d8c528c3e89112e3a44e8c71aa29c728e3)
closed_56_61)

set_option maxHeartbeats 8000000 in
private theorem closed_56_63 : ClosedState 56 238 (0x4000000000100000000000000, 0x2000000000000000053943fc0800000000000000000000) :=
(br 87
(k 7 21 0x598748d512a1fc4e8a51221ec2c893106758a908d0ae1946e8890f61ac639a61922ccdf06996229434cc91662049f0d30be1144e8750f621c2a8ab12a204478a51dc1d24f8b114a254408ab18e22c4688f12e354cb0df1a6324a10cb0d62746389528c34c6387b0c637c368790a61dc4f8a316632cad)
(k 8 23 0x6f11a214871c633c6e87493e0fe2ac4b9323241aa6589311a1243d8dd1f432c558c911a17c5985b0fe1a46794a10a24c9534c1522ccd51d224c768e31ce33ceb0d51da24c3b8cf14a374354b11ce1ec418f210a17c4c8e71d621c2cca90f2116204438d324c3ac951d26f82a4e90dd27c3f81fce913e498df19e2c42c44689723c32c5892a1625298e09334c4188b1d61d25988f0ed1d22cc418930762644688f1ba658e70b331c679221d62cc488758e9294294749960eb3745295634c9d0cb0cb10a5586a8c9294358791322c43ac438b11ce6384f86b1021dc7388b1aa31c759be274a10ab12237c598990872c43a4a50499da4688f0df1da2cc5899e0cf24c4c8410c22cc749920ed34c6f86d11e234679961566389d0eb19237c3b8c7122509461be34c3e8d51661a63c80f2769a62cca50ed28c468ab0589ce638e30d318e20c468410a62142e8df14638c769d61d624c598a319e488758d3274ad))

set_option maxHeartbeats 8000000 in
private theorem closed_56_64 : ClosedState 56 238 (0x4000000000100000000000000, 0x2000000000000000053943f80800000000000000000000) :=
(br 90
(k 6 15 0xc71be658eb15633c2ac679921d6374b30eb28c39c6795a18e3c8748650ae2b44c87b12228c648cf16669834cb11222ac738c912e5783a4cb1d639c6993a0d33b46f8e71463aca1)
closed_56_63)

set_option maxHeartbeats 8000000 in
private theorem closed_56_65 : ClosedState 56 238 (0x4000000000100000000000000, 0x2000000000000000013943f80800000000000000000000) :=
(br 114
(k 5 15 0xcb1d2264568a90f6374718718dd1f43a49118e274678228c713a738eb)
closed_56_64)

set_option maxHeartbeats 8000000 in
private theorem closed_56_66 : ClosedState 56 238 (0x4000000000100000000000000, 0x2000000000000000013943f80000000000000000000000) :=
(br 83
(k 5 14 0xe932ce518e1fc4a8ed1662746a89319e16639c679d60753aca5)
closed_56_65)

set_option maxHeartbeats 8000000 in
private theorem closed_56_67 : ClosedState 56 238 (0x4000000000100000000000000, 0x2000000000000000013143f80000000000000000000000) :=
(br 107
(k 6 15 0x6f1a6264ab0fe244678df1961ce2846f87f2d4142758ed13237c4887f0df29434cb128c3545898e1d634c9d0459d6354588c91ce57855883132324a7)
closed_56_66)

set_option maxHeartbeats 8000000 in
private theorem closed_56_68 : ClosedState 56 238 (0x4000000000100000000000000, 0x2000000000000000011143f80000000000000000000000) :=
(br 109
(k 6 18 0x2c4648a11aa374438cf14e0d534c73956126324678a72544686993a0dd2a4910df2cc1562c4d328c28ca50e51be2cc518c7156568d7)
closed_56_67)

set_option maxHeartbeats 8000000 in
private theorem closed_56_69 : ClosedState 56 238 (0x100000000000000, 0x2000000000000000017bc7f80000000000000000000000) :=
(br 100
(k 8 27 0x16a6387b1661ca1642887b1ac2d4599020b50f618c7595e4581d45289b3a45d0c70f63ac3b88514a2a82242c87714a1942988311e21c7591a0e729c550c61ec6d0b327c2cc4286d11623c288910c61546a92a0af1161bce51d624c4d99638c3a46a8950d61ec4f86316632c4d9620eb12a31c719ce174a90579aa32c7195606a9962cce51d638c418b11f43a47387395215e1f4278e30f62a44986393e39ce51565082acc70eb294518738611ac39ca11622ccad1da0ed284378910ca2d4568a318e3a4df)
(k 8 22 0xa11d6274438a31be2ac738ed12a13a2ac4c9d20e73a4768a51d65481167387f1aa748ed146294599621d60b30f226c639d61f4408ed0f638c738ad3541c639c4d8ed1667289d12627c4194a23c7482b4739aa3a4034990fa2943ac9f1462cca90ed2ac6f85486d0fe354508990f61bc6f8a314e2ccb132c0e6274cb0759421dc3787590a6a8ed0c620c5782ccd504c98e2cc728af32c0926592a18e508658fe1d63946594e1aa32c7d0cb1322743e85b0c60bc2c8ea29431ca90ed14a419d21aa19c528790c715e2943a8d532c4e8749421aa1bc298e7264318830f6394b10e728cb5))

set_option maxHeartbeats 8000000 in
private theorem closed_56_70 : ClosedState 56 238 (0x100000000000000, 0x2000000000000000017b47f80000000000000000000000) :=
(br 103
(k 6 13 0xcb1d21ca588b30df1da558891d614e2a46a8e50c62b45985994220c7696a1be394598e918e1d226cb10e52841f4528650e629c4d87916231ca915638cc9)
closed_56_69)

set_option maxHeartbeats 8000000 in
private theorem closed_56_71 : ClosedState 56 238 (0x100000000000000, 0x2000000000000000017947f80000000000000000000000) :=
(br 105
(k 8 20 0x678c70ed1be32c738af3240d523c7698e11e5588514a2cc1f8498891c65785f0c933c3b49f2a41922cc4f85993231c448df3b43586f15e2ac6a81d4c913e32c6a88907e18c3686b2a44982cc639da1b442893156354448df33cad0ed1aa3a43546498e0df3247494218e28c418750d6224578b31aa3a4a50c91664687695a0d518e7499e58832c579d2196738590e710219c3a9120ed31cad1221da354cf0a91ce33c3b8a315e1eca10e9156264548650ee28c4f87b11e324951665a8e5)
closed_56_70)

set_option maxHeartbeats 8000000 in
private theorem closed_56_72 : ClosedState 56 238 (0x100000000000000, 0x2000000000000000017147f80000000000000000000000) :=
(br 107
(k 7 20 0x1d65589d15e1ec7387f0fa3945082acc71ca2745a86f0be19443895132204739aa38c09334ced1aa1dc3ac6387513a508af1ce29c7195a0871d6728b515639c7494a05789d3a46a98e02131c2f89b12e698699321bc07d31ce928c12a699122b4598a514e394718e72c42246a8c715a194224851962c47184b9a616638c7d0ed14e10a638ab0763544992a15e24c718c72443b4498a71be4c86f94218e37c568e3294c90eb1da324cf)
closed_56_71)

set_option maxHeartbeats 8000000 in
private theorem closed_56_73 : ClosedState 56 238 (0x100000000000000, 0x2000000000000000015147f80000000000000000000000) :=
(br 109
(k 7 24 0x1be2a4598af10e35c7480fe354e914a558ad1c639cc71d615635c7599e09b2b4538630ee21c2385b1d22845588f1ae1d63a46b8e731c31c288870c623c748d51ae428cb12a18e39c658d714e23c748a1156458b30e714e23c658a51662ac6b95215a718cf3241ce648c711e1623c88512a1544488b1061ec598911463ac76876952394d3)
closed_56_72)

set_option maxHeartbeats 8000000 in
private theorem closed_56_74 : ClosedState 56 238 (0x100000000000000, 0x2000000000000000011147f80000000000000000000000) :=
(br 110
(k 8 25 0x1be3a45981f4df166588910a6254718ab3246d8192729426786d8cf15643836cc90b333c33c7513a428324df20c6b86489f0f6136578d7224768348770d62ac678768992d4488d50fe2bc448db1ca35cd306f99e394648ed06f9425888912239c6a8ab23419233c5a8691222747385088716a244678c928c468b31060b32c4648fe35cdf1a61be2d4891d236ccb0d31da2445a8648e32a46d8e52b41be648ed0ad34c448e70d51b65a8698890aa36c4789f0ce16c459963a48108b0a21ec678af1aa1a4378df0e519e5087d16a34c37c6593225c354568a116a34c9f0b516634c72902224768648db0fa2ac6b8992a4c70db1421aa4a86d88a1e431c6d95a2a42cc548fe0a131c5987f1963a48114a25c518639123b4eb)
closed_56_73)

set_option maxHeartbeats 8000000 in
private theorem closed_56 : ClosedState 56 238 (0x100000000000000, 0x2000000000000000000000000000000000000000000000) :=
(br 91
(br 97
(k 8 26 0x3d8a307b384478b511a22c418b109514a2444c8731522fc7299a19a39c588390ea1fc4088b11a2fc9705f99a1d43d88b13e28c5a93a0a9334719261d623c6d8951ca6986d8e105e244358a912629c4e8ed28425c408e33246a84d85f1061d45387714a2a47589f1aa28c6d88716a34c39ca1116234c10499ca3ac4689d1da22c418b11925986a8c11c63a4d10739822d46d9ae1b63a4688d70d11ae498354eb1d2508bb1621ae538cd19239cd90b31620bc2186b1c63b4688d319a6e8344e51ce374758728eb264508871ae1d6478738eb294588729361ca568739061ca2cce11aa152344729a6324b9)
(br 92
(k 8 34 0xe90a10c21bc4388513a14c488b10ca1e42f4b30bd22c3f87d15a38c5f89739431c5185113216c508b310e22c748b11ca6986889b1462fc6487f0d12f4cd0e30f628c3a85b16627c638930e5344a914e1ba274738cd3ac2f4418cd1422243d8a71d639cd90ad17a3346c9561d23645e8dd19a3ac508718eb17a4e87b0d928c3ac6c95e23cd71aa19a29c4589b13e31c758d90e728c3c8871560f26a8d717e6086b8d11ce2c45087713e31c5e94a1d61ac2245889b334334749522ac3acd7192304568d11aa678748370822cc4f88910a3547189710e2c41ace50e913e2c4448e528c4c8748d91662f44593a1ca374458eb31c678758c72942245899a62812e608c53947585994620c538c91d235ce1)
closed_56_5))
(br 92
(br 98
(k 8 28 0x1e4488871ae3a4304749d62c44c8cb0af116164348810ee2c43e89f10e2646a8e937c13e2cc2f8eb16a2a4479d23746b8970d72c4528a719e384c70e91d62943a4bd14e31c718e11ae4e8758af0ae17c478970de164488bd1921625989f0ea31c5388513a304748e10eb0be37c3a94a5186389715e28c558b11263ac718719ae33c33cc916a698748a116a34c4b8e11ae3ac6e87495639cd90708ed28c748e31d6728738cf1ae3b4518dd08126434cb10b12ac718e533432c638931b21fc578cd132244758df1161f46984f8af3545588f146374bb)
(br 99
(k 8 27 0xe51d6344768718bb2344d84696608d3a4a10e91ca27c810729d21f4448bb10627c6890e1fc5a8dd15e214548728e317628c6695a04e91a344ed35c394758d716a37c538e31d21ae3948f0e92ccc90758772b4658ed11a25c5a89d1be28c5d94a1da2847288f04e2647486b91a1a23a4970de1a21bc3a8b31ec32c6f94a1ae538ad0ed1a23e8af13e2ec419621ae2c4748b51663946e9a61d2234438ed0fe26c568a71621d26699e19e344518b315e37c6b8dd1da6083b49311a1ae5089112e1a63f86795a1da3a4a70cb27c448bb3641be648cf1ba3643d8b10a11c6658a51ae29c7588f1da5e8e1)
(br 100
(k 7 25 0xa139430c708b31a2518a70a31664885193e17e24c708e913e2ccbd1da0ed2fc3a88f1661da2845888316623c5f9863a48b0529be658e30748e31867282fce514e3e88910a0d6528b3196344970ed14e3a4708892341c228cdf2b408537c6e91639c3a8a111e234598cb2bc3a4688ed1ce32c3a8a32d44d8ab1ae1c635c6f8ed3ac38c729a613638c728bd33433458883156344598d71da3a4498bd1c2374cf)
closed_56_13)))
(br 93
closed_56_21
(br 94
(br 98
(k 8 25 0x6c8758d929c7089f0eb38c4487287b1c221cbf1663443a46483711e2c4688dd15227c368d92bc3ac9306c95638c7087f17e36c3d8931164a8374d91ca22c990689d638c5f899152394588871da36ca30bf1662c4768e51d2364739be1d623c6d8e11aa27c768e71ba488738a713e364688e11260925980d11e1ce384911ca28c6d8992741666f8e91c6384738a713a3b44f8dd15636ca50df32c344718db15632c489ae15e2ac7588b162196364910e339c478a70cb24c6f8a312a156528991c263838cc70f22c46e87192a2643b87594a3247087294e1d6518bf0e31ca3849f11e50824c4e8a918e29ceb1ce1ce4588911e2cc658ed16227c6a8db1ae374cf)
(br 99
(k 8 30 0x26c6b8e330438c4d9460c12a4238911122bc318ab1ca35c6e9921824984d8c923c39c6e93e08b182738609ae1c64f8a504e17c4088f1ba5086492a07d38c738a31ba1b44488f1564687694e2d422c3e8ed1527583aca115214c238dd11236c558ed16a29c528951ae6585289f15238c38ca112a29c38ca313a3b45a8931924c8768e71c6668758ad1b629c3f82f16a264479aa08b1322a4e31da2d46a8dd1b63accf0cb11a2b45089911627c6a8e519e28c578a72c438c3d8811aa39c588588e328c3b8cf1926f82aced1be29c668e31ae2c4478d51b66c8e1)
(br 108
(k 8 22 0x768e904e20c1b8eb0fa3846a8e30ab19e30c6f86b11638c6896639437c478dd1ca354679220cf374768b31c636c6889d12237ca30dd1da2d4728e91c61fc6f8db19a4c86a88b0d22c4268991ca3a4374c3182116448ed19e4f86f8cd1622d47288d13e224608e9186538678ab1be3a46d8c314e548558870b21946d8eb1a23740aca319a1be5388116a5f837c671ca2cc3e86d132174538db0db14e5f85f9aa1d6548cf2b42cc6d8851be2a45a88b1463ac6e8438df14e5f8cd1ca38cc90a71662fc728911c620c668c91ba33cd7)
closed_56_28)))
(br 95
closed_56_34
(br 96
closed_56_44
(br 97
closed_56_48
(br 112
closed_56_51
(br 108
closed_56_54
(br 104
closed_56_57
(br 102
closed_56_62
(br 98
closed_56_68
closed_56_74))))))))))))
end Case56
namespace Case57
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 57 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 57 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 57 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 57 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 57 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_57_0 : ClosedState 57 238 (0x40000000200000000000000, 0x100000000000000000a886a80000000000000000000000) :=
(br 99
(k 7 27 0x931aa4487d1ba26c5586e86595a1ec3b88f1aa1c44f87f1364c8b306a9d239ca11023443a47389f0ee1bc4787f0e92341e87d0e9284418a72c42545687507e1444984d14e0f4408ab324528648d338c5e86106f1da06c3488317a26c6e8ab1a2324598569c6488284499d23b4b90e303a0b42387d1da294558ad17a3446a8dd25c3a4648931a2354378810d21f4558b317a2546e887162294768073ac548e1)
(k 8 21 0x3844189f2bc538d93044686c8eb1ce688910d90d91c2608a913229c589561ce1ba384739a22ac258750e11b2418890fe2345496609139c688830599ba39c4988111a1dc508951da7586887f16225c539b208b3ac6c952658748eb0e71b2768364a738cc90d91c2374598eb1da1da6595a0c11d23b4930af1664f87b0ed126508e10ea3743e8608710ea3749b0e91921d448881166374cb04898232c5797a1c62f4b10e11d2224768c91621d23787d0e9162384648b327c3a49b29c2243588b0ce24c4a8b11ba558304ed166384304a70fa2acad34c2cc718d91122445882b4768dd3ac6c9961b229c598e334c14e384569d63b4ab354384418ad15621c748719d61666c86a8d915a3a44a8468af21c508ab34cb9))

set_option maxHeartbeats 8000000 in
private theorem closed_57_1 : ClosedState 57 238 (0x40000000200000000000000, 0x100000000000000000a806a80000000000000000000000) :=
(br 103
(k 6 25 0x1d64a8c938c768870ea20c288758ed29c2d8710d91da39ccb04f9d6364d10609d6458738ed196528738cb2ac364a90d92cc5c86c8830e22ac6595a31c15a768e310622c388e734c38cd50a3196354dd)
closed_57_0)

set_option maxHeartbeats 8000000 in
private theorem closed_57_2 : ClosedState 57 238 (0x40000000200000000000000, 0x100000000000000000a006a80000000000000000000000) :=
(br 107
(k 7 17 0xd30658ad1d2699da196304648ad2cc0e72242c8693accf0cf1d22cc769721663a8678fe19210432cab1363a43a49f29c3a4758991ce324d905193e10434c8b10614c3b8d51ce2ac769c20d93a4738eb0d615c6988114e2ac4b875912354b10cf14e19e25871162324408ab1662e4708d534414e27ce91da2e4308b31d625c196158fe26c488d11c263825ce90d3274538811da2ac6585593631cbd)
closed_57_1)

set_option maxHeartbeats 8000000 in
private theorem closed_57_3 : ClosedState 57 238 (0x40000000200000000000000, 0x1000000000000000002006a80000000000000000000000) :=
(br 111
(k 7 26 0x374658eb0bd1d62744688f1362943b8990d639cb10fe3846a8758a31362cc6e8344af2ac3f8a51ce4f8708991aa1ec1e86717a18c4990e1ce32c5089f10e16c248a30b22647092a0e32bc5e8cb14a26c3b8b31122643f8e120c7686a8b31da2f4659ae0b333c708e3146354b90cf1263b44d8cb0cf29c588a532419e648d72b4748c7)
closed_57_2)

set_option maxHeartbeats 8000000 in
private theorem closed_57_4 : ClosedState 57 238 (0x40000000200000000000000, 0x1000000000000000002004a80000000000000000000000) :=
(br 97
(k 8 27 0x15e32c3286792223c3587f02e2142c87712a3b47486f8e92f43b4930e925c1d474895106244528a313e50837c831223ac749c61da37438caf19e21c4a8a517a37cc703b467916758c72a43a4758418dd38c5289714224437ca31262a4639620b31c6578d51d61744a8971da7080b8e110a2a47189119e31cb90b11663b4638cf35c284598ab12a24c2787f12e33c758a91966c86c8ab13e31c208951323845e8679821da31cd70ed1dc384a11622e4d3)
closed_57_3)

set_option maxHeartbeats 8000000 in
private theorem closed_57_5 : ClosedState 57 238 (0x40000000200000000000000, 0x1000000000000000002004880000000000000000000000) :=
(br 93
(k 6 20 0xe71a2384598ad102324768e31aa15a678ab0ed19e618b119cd30e719232c498950d526c528b115a284768e30ed30c749be2a4638dd)
closed_57_4)

set_option maxHeartbeats 8000000 in
private theorem closed_57_6 : ClosedState 57 238 (0x40000000200000000000000, 0x1000000000000000002004080000000000000000000000) :=
(br 95
(k 7 22 0xa53746188917a0c317a759961ba6787f1262343acd90d910e1b44b8a51061644f8dd3b4374508931662f46c89d12a4d81ba459d6364a90cf39c32c568ed1a6204588a931c38c768a30e2214478e72e4186769aa0d3354608ad0e217429c951661fc738b91523b45e9c20508ce698c72ec384588831722f4618d535c2245c8ed1c62c439cbb0fe31cdf)
closed_57_5)

set_option maxHeartbeats 8000000 in
private theorem closed_57_7 : ClosedState 57 238 (0x880000000200000000000000, 0x1000000000000000008a04440000000000000000000000) :=
(br 96
(k 6 16 0x738e319220438c790b323c2cc6c9361ba588758e722c3ac7299e1d66d8758db0ea548758db27c52838c931424b8b9)
(k 8 33 0x658851da5485b0da196374599021e4378c31b6364274598cf24419e548570f21b4358811ba234ad0e91ba394710cb10a2246d8ad1b23f832c758d91b633ca90ea2b46191e08a0b4388811221e46188b1ba4b86d9aa1d63b46d8d51ec3b44686d1021e4618d512e1c41687b07a3743588f1f4364558e91ba2b4768cf1aa5381b633ceb2146594a0cb334528db1b24d86a88d0d93943949b11e1b432ca71d21dc529421ca738758cd1d239c6e8ad14a2347693e1b23b44689d1d2284738d528c274729c6081364718cf16620c2847d0ed2a43344e92e1d64f87591e2346e9920e73646d86b1d229c428a913a33c4386c99a2b47187b112234528c92e433c358679361c4748810e532c738668d510232cc31ba1b22b4e324c394548390ce27c478a111a3244b86b1862e43f8ad10a21c448e914a36cb1))

set_option maxHeartbeats 8000000 in
private theorem closed_57_8 : ClosedState 57 238 (0x880000000200000000000000, 0x1000000000000000008804440000000000000000000000) :=
(br 105
(k 4 11 0xad1622e4668e90e31624f8a11b236c6a8e5)
closed_57_7)

set_option maxHeartbeats 8000000 in
private theorem closed_57_9 : ClosedState 57 238 (0x880000000200000000000000, 0x1000000000000000008004440000000000000000000000) :=
(br 107
(k 4 9 0xeb172334678d91821b2588499361d63649f)
closed_57_8)

set_option maxHeartbeats 8000000 in
private theorem closed_57_10 : ClosedState 57 238 (0x880000000200000000000000, 0x1000000000000000000004440000000000000000000000) :=
(br 111
(k 4 14 0x3246d8eb1da2ac3649b0fe34c7289319a39c748d7)
closed_57_9)

set_option maxHeartbeats 8000000 in
private theorem closed_57_11 : ClosedState 57 238 (0x880000000200000000000000, 0x1000000000000000000004040000000000000000000000) :=
(br 94
(k 6 25 0x19a2e44d8010962444386c8831161a4168db15637436c6e8e21dc3d8e710e38c450cd1563c87195a35c122728d724c4289f142294698df)
closed_57_10)

set_option maxHeartbeats 8000000 in
private theorem closed_57_12 : ClosedState 57 238 (0x80000000200000000000000, 0x1000000000000000200eb7b40800000000000000000000) :=
(br 113
(k 5 17 0x2bcbd0821446d8ad152214408729321dc498b11223644e8e7)
(k 8 24 0x364468dd0f62cc508771ce2744886d8e71ca374c70b308a264408e90ae2ac36c598e51222649b0da0d93b47b10a0c71ca068e2152518dd1ce668428d91ce3a4374a50e71d4378790dd1664085b0b31da3d8638dd14a4d8294d918e2cc549421521e4348811662243a88d0fe374ab0c71ca2847488914a5184789b0cd1dc3c8810ce364af0cd2f439cdb3443a4368850fe15c5189912e2a46e8e70b32f45087289111e2a4518598fe166468e934439c7488d1ba2f4c727c334378739b208a4d85f0f21a233454891146364749ca1ec394294c70d21ec3e8db2846e86e88b066104268690de1d44289121c4e9621da39c728dd1422f42f43a8e511a374419a2142344518830da2bc318bd1dc374870689ca3f86e8b30ca3b49f13a3a4df0e71ba1ce22c448870ee3a4518af156244d11021ce2c46e99a37c5e89d24c1ca2a4cd17a284284ed13221c6e8930729b65587f122274ad))

set_option maxHeartbeats 8000000 in
private theorem closed_57_13 : ClosedState 57 238 (0x80000000200000000000000, 0x1000000000000000200e97b40800000000000000000000) :=
(br 101
(k 7 22 0x2946c86c8db1ca668458db1c613c3d85f112408448ed1b21a42f8811c63b8668a51da39c9d0752b41ca36ccd1ce344578810122243e8ad1ac162274cd18c0e9114cd1a22b4334af1b23f86c88d1622747289121c3445688714a5981523445991a6687394a3b43345292214a3b49d09d21c569560d1334dd0a91a236c558a518e224718dd2f41363443f89718e728dd28439c688a91ba1ce1a4588dd33439c8910249899)
closed_57_12)

set_option maxHeartbeats 8000000 in
private theorem closed_57_14 : ClosedState 57 238 (0x80000000200000000000000, 0x1000000000000000200e97940800000000000000000000) :=
(br 93
(k 6 17 0x1ce38cbd126264768e90af3443689d0578e719ccb1521963a4a510e0e71d25e8991da2743e8e515a5586d8ad1a232c6386d086668dd)
closed_57_13)

set_option maxHeartbeats 8000000 in
private theorem closed_57_15 : ClosedState 57 238 (0x80000000200000000000000, 0x1000000000000000200e97940000000000000000000000) :=
(br 83
(k 6 21 0xcd2ac348851ce1d21fc30865102378a50ea1d26f86888114a37c6e9361ba334bb0fa2b44e8738e91a22f4498b30fa12c1d89d10221c328a11ba264cb0e92a432c738892c4718688b31c6364a3)
closed_57_14)

set_option maxHeartbeats 8000000 in
private theorem closed_57_16 : ClosedState 57 238 (0x80000000200000000000000, 0x1000000000000000000e97940000000000000000000000) :=
(br 117
(k 6 23 0x364cd1ba31c3a4910ca1664387f152196378658cd25c32ca10dd1b23a4ab0db1ec6f86e9761963346c9260dd334638a927c3a43a88515237ca714639c718ed)
closed_57_15)

set_option maxHeartbeats 8000000 in
private theorem closed_57_17 : ClosedState 57 238 (0x80000000200000000000000, 0x1000000000000000000e17940000000000000000000000) :=
(br 103
(k 6 17 0x334529d21a4768ab1d615a548728af1526e87d1b21b22f4528dd32c2bcd10df1d6718758d923c26c528cd1022246f8d91c6598668711061ac3a49b1c6344328ed15a2aca7)
closed_57_16)

set_option maxHeartbeats 8000000 in
private theorem closed_57_18 : ClosedState 57 238 (0x80000000200000000000000, 0x1000000000000000000c17940000000000000000000000) :=
(br 105
(k 7 27 0x6e83b11a39c638748cb1b21743486d1ba214ab0de11a57831ca51c43e85e92e1d239c6d8bd0da2aca10cd1ba4c8b10bd1624986c8330b213c6d8b11ba37c3b87d0e72cc9f15a3ac3a4758bd1ce488748ad33c3446c87b12223c638cf1ce3ace30e91ba244669761ce3a43a8b11c61f4678ad1d6538e5)
closed_57_17)

set_option maxHeartbeats 8000000 in
private theorem closed_57_19 : ClosedState 57 238 (0x80000000200000000000000, 0x1000000000000000000c07940000000000000000000000) :=
(br 100
(k 8 28 0x2ac678d922422cad10a2343b41da3395a234990d91dc37c6c8cf1f43886f8d928437c748cd1d63644998e1be3a46c90619e488334ed19e4786e9521be1a44187d0ea2a4638dd2ec3a4b10a11ba1ec34893132214758d9152518758530de1f46c8bb0c23b46e9c619e37c4e8a10cf244588a30ea3a4a70468d625c4883f16214c2e8cd142264538eb39c39c508cf15e194488ab1523a4718ed3443646e9961da2a4568911462046e86399a1da6786c94e344b30e314e2b4678ab0f221c588bb19a37cd30e71322746e8af0e331c6f871962284374d10e320c2747194e1c62b4d30991ba518758ed2cc9f)
closed_57_18)

set_option maxHeartbeats 8000000 in
private theorem closed_57_20 : ClosedState 57 238 (0x100000000200000000000000, 0x1000000000000000020e07ac0000000000000000000000) :=
(br 103
(k 7 23 0x6f8e908d3ac3e825c5286b37c7492a1ce2943a8950bd31c3685527c1d65e8e118c64810a759d24d8b31b6116408384df2bc3f86d95a3b408520c4a8ad37cd902749b3a46c8df10e2bc6486d18e2cc6d99a0738e22344d9d22b4768d91c249811a7588115a31ce91b2344708b32a416629cdf15a294548c91da36cab)
(k 8 20 0x1ce20c5087128c6f87910a2a4568b11ca3ac558e9027ca137c5586f86d15a1d45595e2144a8b33241ca5686310e3a4708ed0ad0862846495e1d63947f16609d26ce736c3b427c749be1c22cc6d8f61fc3947695a1d413e6f8a90e23a45990e1da36c8d0df1d236ccd0ed19a26c8910a0ab0da20cdf1d63a4a712639cd905e8cd1d62ac4f8851b2234df072946768429620e1192519ce2445282ac669be39c768c90ea294a71661ce3ac709b61da549a20cd1a2498851b223429ca10b120c214758ad0ea1d64686f93e2546886894a1d25399226c324b30c91da578bd0a90de20c3f9b6384c7))

set_option maxHeartbeats 8000000 in
private theorem closed_57_21 : ClosedState 57 238 (0x100000000200000000000000, 0x1000000000000000020e072c0000000000000000000000) :=
(br 95
(k 7 24 0xa72ac4b88d1623943d9be31c7485599a2844d89513a18e284748748ed29c2986f1222a44d8a513a224a30df162478748ed1461ec3789d14a2c49f0df324364db0db39c04b0ce1ac8b11e1fc7387292e29c2e8c937c518811423a44d8751262a4768db384364cf)
closed_57_20)

set_option maxHeartbeats 8000000 in
private theorem closed_57_22 : ClosedState 57 238 (0x100000000200000000000000, 0x1000000000000000020e070c0000000000000000000000) :=
(br 93
(k 7 18 0x10e204df1d2648711ce3343f8ad1b6192558a90ad1525786d9661d63a44e8748eb13a4c89f0520dc458b308b31c6d87488f11a378bf1521d65599e19e2ac3a8b31523346d9a207a33c358ad17e126648a50689be2b45295629c3f8b30bf2043c8a91d23ace1)
closed_57_21)

set_option maxHeartbeats 8000000 in
private theorem closed_57_23 : ClosedState 57 238 (0x100000000200000000000000, 0x1000000000000000020c070c0000000000000000000000) :=
(br 105
(k 7 27 0x3a46f87510e2543f86f0df1161dc4387d12a3448f06d0de2ac3f8971b23ac4883b0ce1943b8890fa53814a679d2498a10529ce3246d87d1a25d86896219e23c538d11622cc6d99a17629c4987d1223ac4b8b126412a2ecdf2bc1626f97a19e324578d917a568648a10f61dc4d87d17a36c324950de21c448b315e344c708b12a31c6d8cd1b25f8e5)
closed_57_22)

set_option maxHeartbeats 8000000 in
private theorem closed_57_24 : ClosedState 57 238 (0x100000000200000000000000, 0x10000000000000000208070c0000000000000000000000) :=
(br 106
(k 8 26 0x36cd91ce334478830e71c43f88d0d21363b8df0e71be4f89915605f2ac698d92bc3647485b11e26ccf0af1ce324318990ea1ec4887911e1ce3f87391a1f434c7288126c4f976176334378df16223c2c45595e0b117c228911023244d8d32642ac7d2140cf34c4c88b3a45787f1ce1ca3b89f1921f47687492e1da33c4f8e73649307685f2ac6c89f1061ec478e71d22fc394c912e24ca10850d326c568930d319e5786f942538738d91be2ac5087715e27c538bb19e1fc4b9661422144c86f1260f2738a71d2708748e714e2bc568ab13e3945d95208a1742888919e1e4478750c22445488d1c224c768b31ce36cd1)
closed_57_23)

set_option maxHeartbeats 8000000 in
private theorem closed_57_25 : ClosedState 57 238 (0x100000000200000000000000, 0x10000000000000000200070c0000000000000000000000) :=
(br 107
(k 7 25 0x7688119a244388c724c31c850ed2bc3b48d0e936c3b4729561d25e84a8c710a1d25e8691b62bc3f8de07f11a498af10e2f4264ab1924f8748c919a28c768bd1562243188110e34ca70a32cc3a4469061d6334cf1a20d1394749aa1d26c8518d5156274568c919e36c688af3841aa1f4e51d22344f8cf1b2334648db2fc0e124c579ca36c5187b19e244428cd1d62745985698e29cbb)
closed_57_24)

set_option maxHeartbeats 8000000 in
private theorem closed_57_26 : ClosedState 57 238 (0x100000000200000000000000, 0x10000000000000000000070c0000000000000000000000) :=
(br 113
(k 8 25 0x394e915a3ac699261d21ac649421423e8db0ad1fc418324418a10fe638d70fa24c6990a39c37c738c91ae2b434cbf06f97e4e94e18e36c649da10a29c508ed35434c468a518e2b47588b1da4d8588210ea20c4f8551ae1fc5686f8fa1be4e86a94e214638db1ce5784f8c71aa35c698c913a26c6d8a51da688e10d512a3b4358871b62ec468d10d51b6428e71c2244b309913e1643289d0ee1be3f8851d63442fc6b95e1f435c9514a26c37c831422cc3a8e91da39c7097a1aa394768e917a35ca9)
closed_57_25)

set_option maxHeartbeats 8000000 in
private theorem closed_57_27 : ClosedState 57 238 (0x200000000200000000000000, 0x1000000000000000026c4e1c0000000000000000000000) :=
(br 100
(k 7 23 0x1f9261d23b88118215c4a88312233c438a50d11d63a43787d14a16c4e93613628c378911d6384cb0e51da598608eb2a43ac438850ca3b46f97e19623c6889113e2cc5f8a92842847489b0a620c34887112344488950a12fc5494e10e27c598d119e2943449317e2743a95e14e284528a91a233c344af10e558658eb12615c4f8911562a4b10e119621c558d112a394d3)
(k 8 22 0x6f8952f4768e51ce23c5483b45694a3aca10bd2c43f83a4a11c22b4af0528772b44488f1ca24c7383b4528871ca254e714226c579962346f9821d23ac768790e117c468bd12229c3b47b1661fc608274e12bc234598cb2c4549a21be1f43f8af10a254468ed0df3044093e03287514e5e8a911a244378ed1826895617a39c2f46f9821e4488738de23c3b8870ad1d2708b11a21c23a4768e727c2b43288f1421e4128891a2538748ed1321e4588ad2ac1ce3b4672bc729a60fe1ac598cb12a3b47287911a39c1a232ceb2f410a4d8cb30456826c498cb1a21e44e9c2394748e72bc0a537ce11d60cc2c8791463b47389517a418708e51d639c4a8ed2ac2944787111a1e4438ed1d23043b8e71ca6999e1d237c708709561be438791d614a4e8304851ce32ccf07099e4786f8e111e2547289d0721e4930a50f6588589421be3b4578951ca698384699822a43488511a3ac508b127cbf))

set_option maxHeartbeats 8000000 in
private theorem closed_57_28 : ClosedState 57 238 (0x200000000200000000000000, 0x1000000000000000026c0e1c0000000000000000000000) :=
(br 102
(k 7 24 0x691320fc4483b086124698cb2f4124518871a64a8a107724c328ad0da2043a4518831a21f47089b14e1b4ed0e11da2646589b11a164588ad0ee1b47591e1362947687b11e2c4438a727c3b4b30579d22644686f14a29c558d313e2ccc90e91c22b43688f11232c4a8b319220cbf08512a1c24c8e71461bc3686997a2cccf)
closed_57_27)

set_option maxHeartbeats 8000000 in
private theorem closed_57_29 : ClosedState 57 238 (0x200000000200000000000000, 0x1000000000000000024c0e1c0000000000000000000000) :=
(br 109
(k 6 17 0x1da498850c11d62a4a10fe1f45e82ac5f885304af1be17a698e70eb182588608e914239c6f93e1663a4699921da2b4cd0df19a3b4608d3344284578eb11e2cce5)
closed_57_28)

set_option maxHeartbeats 8000000 in
private theorem closed_57_30 : ClosedState 57 238 (0x200000000200000000000000, 0x1000000000000000024c061c0000000000000000000000) :=
(br 99
(k 6 17 0x589ca3a43a4c90c9344344cf0e71d24f84889914e2b46797a1d26d84c8b317e33c648d10d124c4088f15a36c748ed3ac344648e92a4668e1)
closed_57_29)

set_option maxHeartbeats 8000000 in
private theorem closed_57_31 : ClosedState 57 238 (0x200000000200000000000000, 0x10000000000000000248061c0000000000000000000000) :=
(br 106
(k 7 21 0x244759260ce578850d31fc3acdf09911a3ac4e88b0da2443f9ce1a62b44c8af192334a70e51be3245397e17e10c6d88f1922349f0ad2cc344cf0459223ac468ad19a63833cd31be2bc368a707a394568eb13a2345985691e214638749924d84687f15e334688d318e2b4679961d65482542c86b0c61f44c8d339c648db1a22346789b16637cc1)
closed_57_30)

set_option maxHeartbeats 8000000 in
private theorem closed_57_32 : ClosedState 57 238 (0x200000000200000000000000, 0x10000000000000000240061c0000000000000000000000) :=
(br 107
(k 7 23 0x1d6274768911360ab2b4738de1ce438668ed15e1b43c9261fc428cf0891a633ce105592a0943087510e34c3f87d13629c598911da33c669a20d1394758b31ce0924a87f09523c42875996588678738de1ec688d314e37cc10cf1ce354588e51561c2498eb19a5f84e9b61d628c598ed19636c7088319a638558af1621f44e8a7136334658e50e524c428cf1b6344bd)
closed_57_31)

set_option maxHeartbeats 8000000 in
private theorem closed_57_33 : ClosedState 57 238 (0x200000000200000000000000, 0x10000000000000000040061c0000000000000000000000) :=
(br 113
(k 6 20 0x8d0ca184538751363944c87692a37c39c9d13e354698d71d617e35c728af1b62a43889f14239cb109f10e3a46d9920ad35c508c11963ac4e8af13e3a4bd0ad1ae34ce1)
closed_57_32)

set_option maxHeartbeats 8000000 in
private theorem closed_57_34 : ClosedState 57 238 (0x200000000200000000000000, 0x10000000000000000040041c0000000000000000000000) :=
(br 97
(k 8 34 0x2f4990ce2bc308850f231c208931461d23d8691da2444687d15215c37cc10c736c4f8738ed1221842385710a1d45489f1d231c519421da31cd11d61da2b4738d327436c3a87b10a2444c8a913a184518871a6344b10eb1d23b4578851be304588db23c2bc3b84307234c3f88317a24c4885593e23c758cf16239ce10a315a31c4a8ed3342f40b8a31ca3ac608759a219c3448f0759a23849f0cd2843d8911da1ca384c71525385389d0c22644085918e27c3482d1be182508910e123c37c7f1d63b46d9c61622f4728470c61fc688ab13228c39c708ed29c718df1b66b8748691be35c468eb0eb24c6d89f0eb1f4668748eb29cd5)
closed_57_33)

set_option maxHeartbeats 8000000 in
private theorem closed_57_35 : ClosedState 57 238 (0x200000000200000000000000, 0x10000000000000000000041c0000000000000000000000) :=
(br 110
(k 0 0 0x0)
closed_57_34)

set_option maxHeartbeats 8000000 in
private theorem closed_57_36 : ClosedState 57 238 (0x400000000200000000000000, 0x100000000000000002888c3c0000000000000000000000) :=
(br 101
(k 7 19 0xe513a2cc4c84595a1da4b8224e52943944e8971da518439622541ec2b8c11861ca3c8dd16228c5694e1da558d10e51c225474857156184518eb16229c30c9914a344cd0749ca274688c114e1344c8b11d622c518ad1b62249b0e50ce2944b8e111220c488ad16228c308ab1d6548748c30c31ec4d8a30fa22452824ce51d64889510e20c6e829ceb2c422cad15636cbf02ac5092e768dd0ea1fc668d1162394d3)
(k 8 24 0x758de39c4d885112254708ed09713e0930ee214dd1da39ceb2ac374a70284c13ac448e512e29c3c88d11639cb30499ba27c6d8748a7394548a130c1b66e8e915a294378b30ed29c4b88d10615a4089f13608d36c768e93944a89d2bc39c618931da244990e91023ac3a4ab1b62cccd0e915a26c70829c4a88f3a4709861f46d8cd16619a2aced1326c8758ed1b23047486d90e2643b4c30d92c4498254769562845287f1262c46e93e0b33ac428c319a1d651893136186478b129c708334ed1c2579a215a254318db0ee1da36c73895284708d10ed0fe1d4458e11421826893e1e41ac4a8911b622c4b88d0f24986087912a36cab0e709e364688e11b62acc31622bc668e534c3ac488a113e2944b8950e929c5787f12626c3a49d0eb28c14a7499a0e12b4d30ad364bf))

set_option maxHeartbeats 8000000 in
private theorem closed_57_37 : ClosedState 57 238 (0x400000000200000000000000, 0x100000000000000002880c3c0000000000000000000000) :=
(br 103
(k 7 25 0xa714a27c5f9d61e44488f1da39c619d20bf19c3c89b13a5186c91a0459d2759261d23b4738c31ac1466c9ba1ba578b30cd1b26d8d30e92b41244587105e0f42588711230c6c88d1521e45789d0ed1a63ac4a8a71b24f8991466082644689d11639c4386513e758af186374d104e8831462fceb186374cb)
closed_57_36)

set_option maxHeartbeats 8000000 in
private theorem closed_57_38 : ClosedState 57 238 (0x400000000200000000000000, 0x100000000000000002800c3c0000000000000000000000) :=
(br 107
(k 6 20 0x34c728d92c43e8ed1b633c34c7293a2143a44188b0fa4f8748e71a2538728d31b25786d8b312e33c7393624c558cd0ab1361846e8b11d2254679960c33944d8c115e3a4558cf2b43a4bf)
closed_57_37)

set_option maxHeartbeats 8000000 in
private theorem closed_57_39 : ClosedState 57 238 (0x400000000200000000000000, 0x100000000000000002000c3c0000000000000000000000) :=
(br 111
(k 8 25 0x87284528ed1ca2fc758668bf24c1ce588871262fc768eb2ac1da338871ce3345f8b10be3ac950ed196428224589a6394248eb1fc38424cbf0be334348e71c412a32cb11263b4c30cb1d61a43f8ed1a630c830cb12e34c4089319a214418eb2341a67384b0e2204458a71d64c8668ed17e39c759460708de24cbf1da5682245988314a5f8a30a2204538ed1325784c8b31a62b4cf0ab15e1fc538e519a2fc3587110e6b8558971020ec2888311e234448cf15a2647685594a1b43f8a3364156708d70b23345384a8c623c35caf1d62646c8a319e688e9)
closed_57_38)

set_option maxHeartbeats 8000000 in
private theorem closed_57_40 : ClosedState 57 238 (0x400000000200000000000000, 0x100000000000000000000c3c0000000000000000000000) :=
(br 113
(k 8 25 0x27c679d61e4728dd0dd28c3ac4a88f1f42fc6f9423047686f8e513e284c30850aa09c268c11162cc6785f0fa3b46e8ee3a4186728eb17e37c7694a1ba244374b30dd1dc478e910a30c5f8fe14a1be5f8e92743ac6f8670c2234478568a32fc27c7f1621f4748dd20c0f26f8e51d21fc6088d1da33c308d12bc3ace10e51da3ac678e12a43747586f12a3841c8a50b22a4418c111a3446f9b219e2bc7693639c1861346f0df17e4983906f8de2fc9513a26c418e71d233cd7)
closed_57_39)

set_option maxHeartbeats 8000000 in
private theorem closed_57_41 : ClosedState 57 238 (0x400000000200000000000000, 0x10000000000000000000043c0000000000000000000000) :=
(br 99
(k 7 23 0x1d63b4ad1be23439c5492e1be364b112627c37ccd0df1b2618a10ed3744c8769461d630ce50db1ba3ac1120695a2341be498d3124588a90e53342445492e0aa25c768d319a4c87294619a3b4950cd1be529961d62fc5489f15a364768c31ba5386d89135c34c6e8711562c4538d71b25785f88b0d212c3e88308e2bc6c8510be35c1c87592630c768e738c37c5686e91a23c698e7186678e1)
closed_57_40)

set_option maxHeartbeats 8000000 in
private theorem closed_57_42 : ClosedState 57 238 (0x800000000200000000000000, 0x1000000000000000038a057c0000000000000000000000) :=
(br 103
(k 6 23 0xe91b21a43d8cb1262b44389f1aa1d64a86d0eb1d23b49d1ce1e439c7699223c2b45385119a3246e8411da4b88d0759522942187911a2546a8c926c364b30d522c3acdb)
(k 8 25 0x558638394cb18e298791da7489511629ca90e92c41ce3ac588db32cc90e90a61523ac6d94a152538ed37432c748659ca4983a44a9ca1da374eb18e4b8748769d61e43e8932b40c71bc459ca1f43246587d1ce758499ba4783a4ad1da2349f0dd1d20ab3247487510226c4e87494a2544f87d1da728eb28c2b44087f13a224508db1d659822c769561f4196459621d43b4588c92345086d10225c3746586d0ea4386e87d1222845893e24c3c88f1b639cd90e90e93946c8831b61142986909b0fe4889d0649ca1a4368b11b622c3895615e568748e50d2538324e52543a46d8d912a25c768ad27c0a13b4d921c1b2769660fa478dd1ce6a826ce90d529c598294e92a4568768e927c6e8539b214e354cb0284e93b4658d924c4799a09d1ce3ac31895394568758ed3343c8dd1621f419a658e71426c86c9b62cc1b6114599d639c7489523c3946c9260cd3ac768e51b24f8668d9354c3))

set_option maxHeartbeats 8000000 in
private theorem closed_57_43 : ClosedState 57 238 (0x800000000200000000000000, 0x1000000000000000028a057c0000000000000000000000) :=
(br 112
(k 7 27 0x3accb0b61b44087f14239c768e51aa1ca618558811863b4728ee1e43ac408e71aa1fc7690e1aa598538b31c43b4598d51565187292610e30c598650ee17c394930cb33c970d526c354548ad27c3ac668a123c7487295e1aa588db)
closed_57_42)

set_option maxHeartbeats 8000000 in
private theorem closed_57_44 : ClosedState 57 238 (0x800000000200000000000000, 0x1000000000000000008a057c0000000000000000000000) :=
(br 113
(k 6 21 0x1962b4438451d22947587598615a598db0d92bc32c568c31f43947498e07a1e47494e28c364648fe384678728e9274738ed)
closed_57_43)

set_option maxHeartbeats 8000000 in
private theorem closed_57_45 : ClosedState 57 238 (0x800000000200000000000000, 0x1000000000000000008a047c0000000000000000000000) :=
(br 96
(k 8 25 0x3d1c62bc758ad1b621439c8b0e914e3ac2688311621c738558ee1d439ccb0db294a90db116234268570de3a4388b10ee39c9d03a9960fc4686d94a3943792a07714a6d8e71ca0fe658729ba478648dd1d21d46d92e19222c4a93614e324548e928c39c548ad10a22c39c950ad23c4b8eb13632ce10e51c636cb30db1ca1bc4d82a4e53845988d0e125c568a71464f84d88d1161f43a88513e36c739b207d294548390a7224558e115a2743847292e1d23949f10e3646d8428e122ccf013c3f89724c298831b2728871ce2cc5789d1ba36cd5)
closed_57_44)

set_option maxHeartbeats 8000000 in
private theorem closed_57_46 : ClosedState 57 238 (0x800000000200000000000000, 0x10000000000000000088047c0000000000000000000000) :=
(br 105
(k 7 17 0x678dd1661dc6c8e30b12343746c8e327c768608dd1221743387496231c758b32943b4748b10ee31c4587699636c709420fe284528e311a3b4950e91623ac6c8e31da28438c7692a538768dd1c2364af0cf1da14a4088d1961c4598e33343b45285293e2443548b0ee374478d919e618e5)
closed_57_45)

set_option maxHeartbeats 8000000 in
private theorem closed_57_47 : ClosedState 57 238 (0x800000000200000000000000, 0x10000000000000000080047c0000000000000000000000) :=
(br 107
(k 6 18 0x1b64f89707d1123a4b11ce0d31c26088b12e31c7292a0e51b25892628c254738e51b2578e308d1a64e8709921262bc4e8a319233c6a95a1aa3ac748531462744695615a618cd)
closed_57_46)

set_option maxHeartbeats 8000000 in
private theorem closed_57_48 : ClosedState 57 238 (0x800000000200000000000000, 0x10000000000000000000047c0000000000000000000000) :=
(br 111
(k 7 27 0x618cb11231c599621dc298831ae234768c91c6364364649361b23e8e50c91b63849319a1b61646b86b1062cc718d91da1f43f8d31861c61ac6d926334ad07095a364668d528c30c658ed1b22b43f86c92628c668d71d6558e70b119232c638e51ce2aca50b11a624c4e8e31b22b4768c918e538e9)
closed_57_47)

set_option maxHeartbeats 8000000 in
private theorem closed_57_49 : ClosedState 57 238 (0x1000000000200000000000000, 0x1000000000000000008f84fc0080000000000000000000) :=
(br 115
(k 7 22 0x32c7189914e15c618588610c62a47512e1ba29c1e8930a92c47d0ba1c638876899162384518e30e2488e90a310e3a43085d0f23b4a50a71964284c85714a3a46194219238c324518fa1c4268e912214e428f61522c42e8e9274324eb043893192374cb1421c4558e11d21623786e9864582c45b1d21fc7586d1922847284192e244950b119213c4285d1da384518769122641f4970c920c558539d2254af)
(k 8 22 0x3b44d88b13a2a4588a71c63ac6e9961263748f03243e996728a70e215c4288b13a374758770c9294749421da38c4587110a2c4748dd364196728729ba0e532cad1b21b23d8711c60853b4a113a5985887711632c1666e8eb3947687694a38c648d936c364558831522642b8a51261d4538eb1d214e2cc568590ea214dd14238cc302cc8d30c6488f12e1863e8811222c44d8e11d64a8648a31121da1fc4486f14632cdd1061d41c66d95a1921d43f88923c538c30dd38436c719261c24c82e94a1525887192a364af))

set_option maxHeartbeats 8000000 in
private theorem closed_57_50 : ClosedState 57 238 (0x1000000000200000000000000, 0x1000000000000000008f84fc0000000000000000000000) :=
(br 79
(k 5 15 0x1c22145588d1323b4478c913629c3b4578990f21942689b142234b31623ac7389d)
closed_57_49)

set_option maxHeartbeats 8000000 in
private theorem closed_57_51 : ClosedState 57 238 (0x1000000000200000000000000, 0x1000000000000000008b84fc0000000000000000000000) :=
(br 106
(k 6 17 0x1562346e8db0ea1b63b44d93e1e4408d91c21560b4378970ee1a44a87d1621d46c8e11c636cb30e312a37473893162364af0eb1c22ac2e87d14e374c3)
closed_57_50)

set_option maxHeartbeats 8000000 in
private theorem closed_57_52 : ClosedState 57 238 (0x1000000000200000000000000, 0x1000000000000000008984fc0000000000000000000000) :=
(br 105
(k 6 18 0xab1d21f4708c914a20c29ce70e924c71821c5286119625c3e9da374499421662446e91e0fe2cc4692a10a24c648951aa6d8324ed1b22545395a06d8be124ed0e23844a89327c3546e89f1b6618b1)
closed_57_51)

set_option maxHeartbeats 8000000 in
private theorem closed_57_53 : ClosedState 57 238 (0x1000000000200000000000000, 0x1000000000000000008884fc0000000000000000000000) :=
(br 104
(k 7 19 0x768ab0da1aa5188d136374728c30558de1945389d0d612c4a8e3186374cb1b636414a658dd1b6254218910f622c4d8e31864786a9660a739cd30768ab39c7288d1322444d8a316630c6d93e0a339c6a8b3142364658e318636caf)
closed_57_52)

set_option maxHeartbeats 8000000 in
private theorem closed_57_54 : ClosedState 57 238 (0x1000000000200000000000000, 0x1000000000000000008084fc0000000000000000000000) :=
(br 107
(k 7 21 0x11a588c91c228c288db03a91a3747488909a15c2e88330c27c4a88f10e3ac991aa39c4e84f8c3214364738951d60f42cc630e21ce3644c98628c39ccb1921ce4b94e1ce30c6d89f22c214658a326c274458b312e254618892b436c738a7132324708d515a2cc6c95e10a254578d51663946c88d13636cd1)
closed_57_53)

set_option maxHeartbeats 8000000 in
private theorem closed_57_55 : ClosedState 57 238 (0x1000000000200000000000000, 0x1000000000000000008004fc0000000000000000000000) :=
(br 103
(k 7 22 0x1d238c324ad13a1364487592a1d64783b4c91d21dc3284b1ca2ac7092e1d63a46d8ed28c4384b82d10a3b45594e0be124d70951ae458708a51d225c4a8d70a529c5193e1ae174348591923843849f1562944c95e13e35c578e5196688254cb15e3842bcad0e124c4389d0d722c3ac8f1c661835c538ab15a2f88b0e127c6d9b21363b43487d0c21042e8651923643b87694e224478871c636cd30ed1ca35cd5)
closed_57_54)

set_option maxHeartbeats 8000000 in
private theorem closed_57_56 : ClosedState 57 238 (0x1000000000200000000000000, 0x1000000000000000000004fc0000000000000000000000) :=
(br 111
(k 0 0 0x0)
closed_57_55)

set_option maxHeartbeats 8000000 in
private theorem closed_57_57 : ClosedState 57 238 (0x2000000000200000000000000, 0x1000000000000000072a05fc0000000000000000000000) :=
(br 79
(k 6 18 0x3549d214578390de24c344cd0fe2444a8ed1b20af3544c95211e37c6c9421d22b46789d15231ca50cd12633c3b8710c62846c8a50fe2744a8ed29c3ac668a11b2254528911da344b3)
(k 8 22 0x2a4769d61523747586710e3b4cd0cd1d6374a30ed1d21ba3b4cb0eb1dc8f0cd1ba2cc3a8911024b8758cd1662b4738ed33c1ba758ed15e6884c89512223c15e2a4e92c43a47694e2943a4970e9284408d10ed1d22c46e946638152759623b45788f0cd33c3745789931c3acd112a498668468a131c3a4688ad1bc3346390a08331c438cb15622c4a8cf2243b47486f196344558eb29c1d6668810f21c4658951ec2bc2bca90be114318511a22043c8590e24c8dd0eb15e3a8638ed1a22546e8cf1f41d2538dd1661d46892e0cd1da2b4eb12a2bc4c8751ba25c9d0d118e2142286f0eb29c6791e1d6499aa19e14c428cd0ea284438758151221e42884101225c4683112a33c8f0fa24c6a8b30e90c72945094e1fc739b20cb2c46a8870ee23c578cf08719a4c85893a1ce32c310d928c4987392a19a3ac830dd2b4334ed0fe3a4df))

set_option maxHeartbeats 8000000 in
private theorem closed_57_58 : ClosedState 57 238 (0x2000000000200000000000000, 0x1000000000000000072805fc0000000000000000000000) :=
(br 105
(k 6 21 0xed184891d62143c8a71561c4ad06895e27c4787b11618c388d908224c9512e1da438771be1da2243d8ab0ea37c6c8970ee508508931be334990cf244588e7)
closed_57_57)

set_option maxHeartbeats 8000000 in
private theorem closed_57_59 : ClosedState 57 238 (0x2000000000200000000000000, 0x1000000000000000070805fc0000000000000000000000) :=
(br 109
(k 6 18 0x3ac6f8ed12225437c451ce2846c850916196548738ed1ba254b30df20c3b49f18e354528768df19a23c358a91aa31c3b4950dd2c4ad)
closed_57_58)

set_option maxHeartbeats 8000000 in
private theorem closed_57_60 : ClosedState 57 238 (0x2000000000200000000000000, 0x1000000000000000060805fc0000000000000000000000) :=
(br 112
(k 6 17 0xed19a3443b4ab017c4494e3b46799a4a84a8ad1dc156354cd1d6518658d5364364688ed1f45886c8b11a2354930d31b26d8568ed2cc34c538d90fe23c4887914636c748d11da4f8e7)
closed_57_59)

set_option maxHeartbeats 8000000 in
private theorem closed_57_61 : ClosedState 57 238 (0x2000000000200000000000000, 0x1000000000000000020805fc0000000000000000000000) :=
(br 114
(k 8 27 0x738cf2a4668d110e28c3299631c6d8748ab0e21e41c8591b639c770668a532cb30e927c344970ea0cd32c6c9221f41fc768c715633c7495a0d61fc408370a618c3c87d1460e44f87511219e568c719a4c8748170ee21c738c7166152224598b21e42d8ed08219e688810549964887d0ea1a24b8db20c364598d13842443b8d913227c738e10890ee27cad18e1f4768549465386c8d115a498668d112a1fc1881fc539965486599e0b43789f0a924c21c768cf1c25693a1d26f8eb)
closed_57_60)

set_option maxHeartbeats 8000000 in
private theorem closed_57_62 : ClosedState 57 238 (0x2000000000200000000000000, 0x1000000000000000020005fc0000000000000000000000) :=
(br 107
(k 5 16 0x27c4c8df2b44b8d519e3a46387f1a22cc6c83e8ad13a374598d32c4738db)
closed_57_61)

set_option maxHeartbeats 8000000 in
private theorem closed_57_63 : ClosedState 57 238 (0x2000000000200000000000000, 0x1000000000000000000005fc0000000000000000000000) :=
(br 113
(k 5 15 0x1d62c43ac7b0df32c3545889314e384a112231c3f8a91d236c1f44e9ca1d2528e7)
closed_57_62)

set_option maxHeartbeats 8000000 in
private theorem closed_57_64 : ClosedState 57 238 (0x8000000000200000000000000, 0x1000000000000000030a87fc0000000000000000000000) :=
(br 109
(k 5 13 0x152658d51620ce394ad12a28c39caf0ad29432c589be25c74826cad1be32c748dd1aa3348b)
(k 8 24 0x338990992cc548768dd24c508eb32c2ac508559ba1a4328e510a5182ac671ca3ac3a88120c294a70729ba56819a3399628c408ad2c40d128ce51d639cc90dd0ea26c3e89911e2343d8cd0eb2846c83acab13623c6c95a0eb19cb30ad156344b1354354588991ba21c298631061ac528e70b23244488d15a1ce598ed37c4b8738d50fa26c37c5388f162294739a21aa3acdd1da1ba39c2346a962658cd22c1da374549561564586f11a2b45280dd0f4a31aa7299224c1926896239c6c95e0cd0fe3b4ab0be3ac2e8658b124c2a4a10b11ce324508851ca354318931b25782bca91da4785795a1563ac4a8810af24c3a8b11b2104738911ca14c568f611a3646a8c9162394a30c91563b42a8a91b23aca712e1d623c3a8931620fc378e711a3b4658cd22ce90d51d21d25887f1ca1f4394748cd162324ad0ad1ca5186c8b12bc3a4758b1192538950459be28c728af15223c739a22949f))

set_option maxHeartbeats 8000000 in
private theorem closed_57_65 : ClosedState 57 238 (0x8000000000200000000000000, 0x1000000000000000020a87fc0000000000000000000000) :=
(br 112
(k 0 0 0x0)
closed_57_64)

set_option maxHeartbeats 8000000 in
private theorem closed_57_66 : ClosedState 57 238 (0x20000000000200000000000000, 0x1000000000000000420a8ffc0000000000000000000000) :=
(br 86
(k 6 25 0x2cc4483d0b2068a30d21e44586a9421443b88d0c63ac438709ba264384a50e111a2643c8632ac2bcc90cd1ba4989b1621522546c8b1192374a7)
(k 8 22 0x23ce504b8e914a728d90e73843086f1a228439c528e537c3944690e1b66e8728e91ba1be6894e0a9394c92ac75836ce712a18c3a86d07737c5182a47929c2ac748ce12a438254df1d6334a10e91ce529621ce37c3846c8f23ac0ea39c9d37437c350ca21c3ac4b8d11121ec4386f06a194408cd2342ac6e99219a4a86e8711562c4408d92643744389528437c6e86f8e527437c71142529661ce1b23a4468951261b4488a9132588971c211a21c508dd1b2598db19a4583ac669661ca3844895612e508439161a2588394ab16222c70926142384558e5192538648b11b222c469362046e9aa0d13943688716237c394558d1324394669161ca3a4a70e5192598344cd10e7086689d0c21dc538650d621c4588d12a2c4a50a513629c448673743845388d1ca1ba648688dd2944a9460ab1a2729aa364af))

set_option maxHeartbeats 8000000 in
private theorem closed_57_67 : ClosedState 57 238 (0x20000000000200000000000000, 0x1000000000000000020a8ffc0000000000000000000000) :=
(br 118
(k 6 15 0x1b2578b30e52843844b8951ec348db1be0b33946f8d9294384598d923c15e5089112a4d8748d91b645872926146568e7)
closed_57_66)

set_option maxHeartbeats 8000000 in
private theorem closed_57_68 : ClosedState 57 238 (0x200000000000000, 0x1000000000000000020aaffc0000000000000000000000) :=
(br 104
(k 7 22 0x648e12bc4f8dd37c1ce668df1622a4a31aa0df0fe21c298611023745489313a28cb11923b4ab0d513a3b46686f9562a46e8a529c29c6d8e71aa2a4468739362948f1d23ac488d90d51222644f8af1420d539ca7156364528cd102374b3)
(k 8 23 0x509c22c41f43c8a9112568d51b221cdb1d22645384a8a71ca28c759ce0ad12a2244f8dd12639c6a8e91e4df0a112626c4b8650ee2545188309910e7089f1b61f4528a71ce3946c9da0579da6d8eb1aa2843c8e515a0429b63747937c3ac3c891152394ab0670f22b4558b1364b30db1aa21c6e8e51da39c3545685b0ea1e4448db12e1c44087699a244528dd1ca598738759b62842ccb114a1d64993e0eb1b2599461d235436c4d8a90d24786693a0db3347294227c4187d14a2b43347296628c6c95e08b0f62244d8cd214438410ce25c3a8830ca2946e8e51b20b13944e8ad1b2354a30d9384749be1ce294568d91623543289d1223844a8738e52cc39c7293e1ca548ab29cc9))

set_option maxHeartbeats 8000000 in
private theorem closed_57_69 : ClosedState 57 238 (0x200000000000000, 0x1000000000000000020a8ffc0000000000000000000000) :=
(br 101
closed_57_67
closed_57_68)

set_option maxHeartbeats 8000000 in
private theorem closed_57_70 : ClosedState 57 238 (0x200000000000000, 0x1000000000000000020a87fc0000000000000000000000) :=
(br 99
closed_57_65
closed_57_69)

set_option maxHeartbeats 8000000 in
private theorem closed_57 : ClosedState 57 238 (0x200000000000000, 0x1000000000000000000000000000000000000000000000) :=
(br 98
(k 0 0 0x0)
(br 90
(br 109
(k 0 0 0x0)
(br 91
(k 8 25 0x2946e82bc6e98e3accb17a1d24186395228c688548d11561f44e8811766483c9b20d92bc1ac748bd1e44c8a90f6204488bb0ce3ac4e8dd38c3647588310a2c47187d176344a70ab1761ac4185914e32439c3b1621d2324498ab31c39ce31ba2f437471932698244649d638c698b11766a8738dd17a344528d90f21a24188706b10e699821961a2538a5112374698c71163545d99e09f3444e8c916226c758810fe32c2c46894e13a3a44097a1d639c7b15613a29ca319e2ec6a9ae0cf38c4586c9522ec638af1a65685786b1423545687f0fa234498a91b21b2658c11ae14a3546e9c6618688a111226c344a70c933c5583089f20c528bd0e31ba324bb0fe3a4738c737c1b2758e30d925c33c910cf2744987f0dd3046b88d1ce1b24d8d51be2f4bf)
closed_57_6))
(br 91
(br 95
closed_57_11
(br 96
(k 8 29 0xa11ce0a339c3c88d14a688bb0e53544e8769b62cc408a91c61c6214478a113a39cc31621aa1d44e8b111611c2089f166204468931322f4448ab1a24b839c8f10e1a42c8d50d618c4f8bd1562843a8688e325c588811122646c95e0b114e0f4e5186344458a911e354438851da6e820c598d13943589f1462bc7186892e2ec3448910a29c4589d1623749b0d1126264538411ce04c4e8728e727c578d92e436c768e71c6758598d11b62f4738469762e4618dd34c39c508810ea2cc4788d1621ce4b8dd0dd28c3b4990ed2a45d86c8e72bc39c9f1a6648768a719225c528b933c1864f8db0ee2cc6c8390eb204488b11460e717c991922ec6e88b0f233c5e89b15e6b8df)
(br 97
(k 8 31 0x38c374768e32944886e8ee20c334b3085204438db0cd2bc3a8df0599ce2bc6d8e325c38c7493e19a27c4088b1222bc3b88f2647287488919a548a10589ba284a30b3364364578a5146284588e91c6688768a91d62846f8e31b225c729261d239c728eb1b66983749310a3b44e8e71622846c86e8cd1a2528759a65386e8b119a24c5387f10e264488d32b41f4428e713a36c3645d11a3ac39c718832943946c8ea1c64c8930e51c636c7593e3443ac8f0df34c538ad2e41d6508d915e19a5489314e374698b91a22ec719aa1be2b46987b06a26446883172172518d51b66b82bc668972a44788916239c6e87293a17c2087494e21c488e30cd2941d60695a2843546e8cd15a498ed13235ccb)
(br 107
(k 8 26 0xb31c62f4698d91a21ce344428ed17a33c9111a1bc37c758d91d44186f8eb1ce1ac368d310a3b4418cf0eb234ab0d11061c46e8e91b23c8668e7192344598830fa374558ed2643346f89d17a0f2378ed11617a344b30eb33c6e936132658758d91a234c4c91e1da38c5e8d311e1d4668cf2b43b46888311e1e4678e31ba5d8344bd15a3343d8cb1d23246c8cf2bc324688e33543446e8811d6354418488d314e3446e86f106264579922f46c93e13a324738cb19a2cc2cc910f61c6538811aa1ce3549f0af26c39cbb15a374b10d91be2344d8830f239c33caf0d927c5d8ab1d63b46a9461a227c578e31d26d8668bd132344408830f21c634c7b099234334b10bd1bc478759b61c65786c93e1d6568d50eb1222bcab0e928cb9)
(br 106
(k 8 28 0xad19a1344586d1ba3b44d912364648710ed1ce324910e52c4364388db2043b4328db0e234c6e8b121c13a7288911e16c568b31ce3ac358871ba324639420c932c698d92bc3b4578e71ba31c39cb10eb1b234c870c73249305915e1d43888f11a2743c8ed1ba0eb034c90758b25989127c3ac2f8430c21e4498c71da2bc5886c9061d6488758ed32421c488790ae204498c7284388dd0ed27ca90dd1a67187687d10626c318b11c6324394d30e528432458966538638890d636c738d319a324388a92ac1c636c5689b0ac068b30e31dc738478b32c439c728db15a234548ea224558c90e71c6498728e728434ca72e42ac648e71ba38cd10ab0e232c688dd172678bb)
(br 92
(k 8 39 0xbd1c61842b8690fe2143886b0dc4388f1621745682114a1e44c8b312e2344e83949b1b6214488b10d66687b0e33ac6f86d9a62243ac36c8d0ea2146f8668f6294748b11c673814a4f8df364364728bd34c3e86f0f62644b8c728438ca70e70bd34c3d8eb14e17a3c8a115217a458850fa224569260e7364368b11be1ce668930f21d26387394a3ac4c87d28c39c38cd313222c448a11be2c46c95e15e2f4478611a62344889914e38c6f8738af1b61dc2f8d917a518c70e31223943a8c71b64f86c94a2a43949334419a7487b10a2444c8a71123ac568df1a2558698e919a2bc218e714e38c1f44786318e2844c8df27c688689462ac5999217a20c6d88119a1d23342d86f26c3ac750a63643a4a71522ac3ac931922b43e8af1a22cccf)
closed_57_19))))))
(br 92
(br 96
(k 7 25 0x186244328790e71464a8bb0fa3a43b49f10e1dc508db0d12144688b0e11262947397e1862ec4f8851a239c53826ce514e36cbf35417e748591d621c6189f1322ec6d8d11aa3b4cf035493132738ed13e1dc468a10fa2b46d88719e578768851d226c708d11ce6c86a8791461ca5d86c92a204428db13a598678db1422946c86d97e2b439cbb1a22ccd306c8ea124578a70af2b434cbf1466b8df)
(br 97
(k 8 24 0x3842e8851222c447872976274394bd1d60e52f44287281535c3a89d12656820c709ca3ac739321c22f47394e33c35c3acad1322ec6d93e1ca55831ca328435c428e718e6c8b31c60e52ac588850ee0fe1245586119e31c719323ac508458e50ee5d8729461462545d91e12a28c7293a1c63b47293e1ca1bc3288706a3b4338cf2b4df05e8d91561bc1f87715a3b4df11e1ec408e714a33c6d8a90e11da35c4894615a4f86c94e284bf0eb1ce21c488bb14e204638d71b63446c8e534c19e2ecdf09f364538ad1a61c64c8d11ae384d5)
closed_57_26))
(br 93
closed_57_35
(br 94
closed_57_41
(br 95
closed_57_48
(br 96
closed_57_56
(br 97
closed_57_63
(br 113
(k 8 26 0x4789f364458eb1da37c678d71aa1fc1363388b13236c6e8790fe3b46b9520d9324508eb1ba5383b46f95a29ca513a39c22cd11a61aa344508970769962b4a513a36c738a91b2578e10d31ce1be28c708d11aa5086f9022346b89112a1be28c758911da3844a94a2b46d96603a8850fa689be28c648ad0d10439be364469ba2b44988f132244698c932c418a91b639cb10a71ae36c4589f0ee24c4b8cb132384e904d87d1aa1e44a87b1265085f1b63644789115a15e26c6c8c923431c648fe2644b8b113a3ac6e8df1ae2cce5)
(br 107
(k 8 21 0x3b4679923347286f8e519a33c478a3136354468911d23ac4f95a1be39c4a8d513e1c4728e12bc3347388d1323544d8e91c232cb10c91a66c8658e70e72c432ca705899639c6f12a162334870fe3544f8c90e72bc678738cf364b30cd1b215a6486a8a72142b47294615a32c668591461f44887f1b215a748d52c424c588d31b24f82c4e91da3943e8d92bc7098e0af3546f8ab0b121c418e719a2445389b11e3b4748d911a2cc679a21ce32c468d10952bc334850c923cdb)
(br 105
(k 8 25 0x3b46a8711ba569b23ac3b8931d218e1d26a8a51ba3b46c95e0a52bc6f90e1b23b44c8e91ba1d2384c71163ac9f1b60ee25c2a8650ce10c4689f1b221c4a8eb09f14a384c71265084f8d91da36c6a8e92ac7389106c95a3846f8db0c70e23646d95e1da31c6d8e712a508910ed2acc903b47081a568911263a42b4ab1aa39c649961b60db37c6a9661c43e815e5289333cad0e915a1f43288f096374508568f621c1b93e39c36cab13232ccd0e119a3544a87f13225c3b46f8671023acab1263a424c678e71123a4658d92bc0da678ed1b222c488ab1aa3a46595a1d23ac678a114a3846498e1662b4498911b231c748eb27ca70d51d21e43e8930e91be65811a639d23247590e18e6d85689f3843245288715a32c7099a244b10df1b61664788b1262344f8dd0f23a4758588e913e3ac6e8c92ac4887388f15e3346f94e688e5)
(br 103
(k 8 22 0x3a4c911a39c9b1b62545288b102384324528630ca36c4e9a21021a25286111636c4a99636415c3249b0dd1b23847b19a39c4488b11a1da4f8638a5192689563ac0c937c668d92bc768891d63a437c7488514a638a30eb1ba294749a20a51926393e19a3646890e538708c923c3a4428690fa1466c85115627c2bcd114e22c758e10348ab116364329ca29c4b8e91d6658892a419639c4e9ca364708c90df1ac438394cb2541ba7286712a144308ed13a37c408d928c28c6f9361926d86f93e1be6696615e394768c71d22643d8769b2192478469661ca3a4479520650ea64824ccd3a44787d18e2cc769360832bc4f89b1da2cc479c210a19c4385105212c388b311e20c4985b1da3945193a15e24c5186d10a31c768709b223c3244d9523a4a70708791ca6685f0ea558068a314e26ccb2b42cc4a85b0ea24c658a913627c708e50a91ca344ab0b31a2468810df2242bc4689b2b4d5)
closed_57_70)))))))))))))
end Case57
namespace Case58
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 58 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 58 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 58 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 58 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 58 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_58_0 : ClosedState 58 238 (0x100000040000000400000000000000, 0x800000000000000022008100000000000000000000000) :=
(br 107
(k 5 14 0x8d13222c3d8b10d92cc17c7d13e35427cad1221a25084f88b13a0bc698631365b8c3)
(k 8 27 0x3645b8bd0d23246e8eb0891d66187b1c220c2dc26c890931bc2d8d11d63e85e9621d629c850b713e3b4708d51a229c970b714e344628ed2a43645e89f1da3846e8a71263946494a1263b4cd0a70d22a4468931da17a3947694a3342a43e8cd1a221c9732c314688690de214588a911a3b42b8dd1aa3346192219a29c6988908b1a629c7d15228c708a50a71ec294619ca374bb0ed17626c5287b13e1e4618911c23149908912218c498cb1da1141da6994e1f43d8e51d63743b4bd1862a47085e946354a106496e20c7688705e15c488d10e62644587b1d627c6e8d51c234c9d08f10a2245386911a15c488c51ba1264f8c918616c4c87288f18629c970d928c508658dd1aa4e8e12cc136344b30e615c5488914e3b429c769761f44e8c90f63846e8c30d32847595a1a6324458dd1863944b8b113a36429ced17a3acc1))

set_option maxHeartbeats 8000000 in
private theorem closed_58_1 : ClosedState 58 238 (0x100000040000000400000000000000, 0x800000000000000022000100000000000000000000000) :=
(br 99
(k 5 14 0x3042b8cb0a711e498609662745686089d0da11c378ad2845d85388f1622ec7d0d32a425c698c92dc668e1)
closed_58_0)

set_option maxHeartbeats 8000000 in
private theorem closed_58_2 : ClosedState 58 238 (0x100000040000000400000000000000, 0x800000000000000002000100000000000000000000000) :=
(br 113
(k 4 13 0x30ce518e3044289d0c320c528a317a2c4688c5)
closed_58_1)

set_option maxHeartbeats 8000000 in
private theorem closed_58_3 : ClosedState 58 238 (0x40000000400000000000000, 0x800000000000000172000100000000000000000000000) :=
(br 110
(k 7 22 0x1126888b17a2046087592218c6382dc528a33acbf0678a337c7905b9d637c528910f24f8588c713e4c85f89f354768758ed1822c4c30518cf3b4d30d10fe30c6585d17e29c608689561ecad0c113a1e4408d315a08120c569322843d8a536430c768791b22fc3d86d1361a64f8a7314598678c313e314598c715e34ccd)
(k 8 26 0xbe31ceb1763541924489114e33c639da19e126768af2b419e5e86a8c917a2c44187111a37ceb15e3b41623b4cf2643ac7695a334cb0cb19e2dc4c86f0eb2c43d89f17e2ec619ae0ad15231c6b9d62bc4d8a71763b4a104f8bd1aa758ed1be6082c4648d73ac4f8ed17e1da5d85d8cf1da24c5389b13e2fc579420cf37c669961ae6098a091192448710fa3344088f0ee2fc6389d15a27c6b8a110a3146a8bb14e17a29c48827112304528cf0bd1264f8bf0cf284669d668811233c811361745e8711762446489f0da2946588711a31427c5698211e29c6086d0b62144c8a915e509da6980b71ae0693a758ed0f61da4987694a304558d10758ed2743c8d10de2145d8d30f6304ad0eb1da2143d8990b21cc4d8bb1a6304618d70eb18652942314549b217a18c2e88d14a20c518bf13231c4f8bb15a314b3))

set_option maxHeartbeats 8000000 in
private theorem closed_58_4 : ClosedState 58 238 (0x40000000400000000000000, 0x800000000000000162000100000000000000000000000) :=
(br 112
(k 7 26 0x7684089717e24c668871d6628d314e10a1342e86d15e2c46a8bd0b11fc5496e18618c6a8ed1b2568759921d61fc0f8570ca14c3b873106324548cd1a6354568d91ae3e8bb09f14e3ac5d8d31264e8569be0eb3147689d1aa27c2dcb114e37c2fca90c32f469942192304668a91b23b4a50bb1a629c6c8c50d930c528c92cc34cdd0dd1aa37cd1)
closed_58_3)

set_option maxHeartbeats 8000000 in
private theorem closed_58_5 : ClosedState 58 238 (0x40000000400000000000000, 0x800000000000000142000100000000000000000000000) :=
(br 113
(k 7 22 0x374528f22fc4088d19e31cdf0c71be29c7687d17e608d91c20dd2fc3d8ab19e4c8d50d9182344758e11ba1ec1ba5f8d519e4c867956568758e11b2304598a510a1da5586f8eb1825e89b1aa5182f45f9be28c28c9d0df294418c12c4182638eb1b2354769921aa2cc6e8588931ba518a51321ec3747693631c6c9a618e3645f8d30ca2b4708dd2ec37c6987712e31c568a7166384758d92a43847589b19233c618d31da374c5)
closed_58_4)

set_option maxHeartbeats 8000000 in
private theorem closed_58_6 : ClosedState 58 238 (0x40000000400000000000000, 0x800000000000000102000100000000000000000000000) :=
(br 114
(k 8 25 0xdf17e3647198a1be3044b8ed30c30c708a514e2ac4589b19635c7d0d91861563e8a511632c539121b2548d50ed2f415e448c30c3304709261962043e85f0921c45482d91624c5f86b93a23c3c86194a6781da33c9332c718df082204378c51b229414a65906136588529821c633ca91ae5085086197a5d8708c511e1c46786c95e234558c11221c232c991be1c2548629865b85e8930c130c4d8618c52ec478af15633c9f06b97627c538b71823646589b0e1294d11d61861864485d11e26436855982324324711c23445d86f89927cb30c11661664c88f1222f4458b713e3acdd)
closed_58_5)

set_option maxHeartbeats 8000000 in
private theorem closed_58_7 : ClosedState 58 238 (0x40000000400000000000000, 0x800000000000000002000100000000000000000000000) :=
(br 116
closed_58_2
closed_58_6)

set_option maxHeartbeats 8000000 in
private theorem closed_58_8 : ClosedState 58 238 (0x80000000400000000000000, 0x800000000000000158200640000000000000000000000) :=
(br 103
(k 6 23 0x27435cb912e2044988913632c4a9d63b4364c70f60952e48d0d91da5487594e0b93acc50769b26486c89d152324a31aa374588d1)
(k 8 28 0xe72fc118510d618c3b85916620c6d8b910218a5786a8b31223149f0e71ba4e89515230c6b83b4d11b628ca51621da2cc6a8a91ae64822cd71961ac318c302844f8850d66b8ad2e4db1121ae548a710e28c528bf09d3744b8c91361922e44888d0913545388512e304518c31ba628ed3ac3b43ac7693a1b4688730b20bf3ac768d12b45c85c8e20b93ac770d5102448930659d63b4a90fa19636c990ed1d65287598a0bf132769061da1f46a9460860d4418471661dc1f8990ba2a4378c50ed274274a1146204c905f9d6618294ed30413a1743688f142314eb35c588e73641aa374688ed106568910358811ba3446a91224c438611b26481a23395a4c83ac8b1020f42086113217c3e84b1062845792a2743aca90871ba2a44c8d112a608738ed1262045981d0da254548d528c39c4e86b18228c7594a0cb39cb10eb2e43ac738950e62e4528b10a620c608a30fa2649f0e736cc7))

set_option maxHeartbeats 8000000 in
private theorem closed_58_9 : ClosedState 58 238 (0x80000000400000000000000, 0x800000000000000158000640000000000000000000000) :=
(br 105
(k 7 26 0xad0648d12b46d92e3044c8a90a11323446d1221b63043c891192468569261b236caf0fa19c43831c608d139c758c92543acd71063743446385d13236c3e89112e2cc5788327c3246a9460d139c7594a09f11a2e4e7126134548ad0fa264658739921923b86494236c5188329c678b1)
closed_58_8)

set_option maxHeartbeats 8000000 in
private theorem closed_58_10 : ClosedState 58 238 (0x80000000400000000000000, 0x800000000000000150000640000000000000000000000) :=
(br 111
(k 7 21 0x588768d930c6288314a06d364759ae0db14a364c51d639c6e8831ae4086c8d72ac3145892a1d63747385f11a1cc4388512a20c558971fc3b44e8b110a224558e72442cc768d72a41ba4d8c30fa0bc348eb1da234518971221da418a918e648a7057992294558a91b6364cf1a6102244328c518e33c458671b22a46b8ab12a36cd10b118a344bf)
closed_58_9)

set_option maxHeartbeats 8000000 in
private theorem closed_58_11 : ClosedState 58 238 (0x80000000400000000000000, 0x800000000000000140000640000000000000000000000) :=
(br 112
(k 8 31 0xeb2b46f95217c152678fe1843ac6490a35c528790df1a6368dd18a0cb10622ccf18a3acaf0548cb33c308eb18a1fc970df1b6294548c51ec33c910d31d63746293e0a534c6f9621d63244a8c526c3146e8c91be36c4094606594a3246e9a637cb31ce1be3ac538810f228c6b8e718a5f833ceb2e43146b861136214458a90ca0ec408971723243e8b317e39c930eb1a66182c4d31d63144d8699221c43e8d717e2e4739aa1d620c698a912a354498c31661665c87d192294738df3042cced)
closed_58_10)

set_option maxHeartbeats 8000000 in
private theorem closed_58_12 : ClosedState 58 238 (0x80000000400000000000000, 0x800000000000000100000640000000000000000000000) :=
(br 114
(k 8 29 0x508951322cc688639ce1ce31cb10c712632c85182196288658951ce558a30739b2304558d1204344cf0cb1fc19631c589422fc830cf2a4284558951662a4408598be1b2608608fe264638e71f46d8588d92bc36c508579563644e8e71820d9354bf0bf2a43e9720b926c288931662a43d8ed17e4f84889b1322c42c4b913e36c6898a07b0ca5088b126172738b31b62bce10e11821ac4f8850de234628d105f9721ec6c89726c22c5f8db1523148315e3b44e9863ac2fc738ab142384678d137c20455859876274478eb1ce5384188b0c211631c9b1be33c5587b17e1f42fca718a182408558a71361cc4589923c578638bf18a2849f13a3acdd)
closed_58_11)

set_option maxHeartbeats 8000000 in
private theorem closed_58_13 : ClosedState 58 238 (0x80000000400000000000000, 0x800000000000000000000640000000000000000000000) :=
(br 116
(k 8 25 0x1f46886f13e32c284618eb3946d8d707d1d6528dd1da2fc4a8cf0c90de204448b112236c678831562946c8ed28c05c8ae6b9b21f46d8ed1461bc5f85f9621ca28c4d86f0fa6786c90e19e2fc810cb13e5286b8b1254364ab1924e8528931b627c5f8b11a24b82fccf1a22ac418a50c218c3e8451863646d8ed0ed14a2047293a17e588d72a40cf284a50d11522548d0de19e3e8a306e1264b8cb1b236c729a612a394758931b627c324468d32744b841952192598ab1123647698e3842743e8d30da294538a31c22e4e7)
closed_58_12)

set_option maxHeartbeats 8000000 in
private theorem closed_58_14 : ClosedState 58 238 (0x100000000400000000000000, 0x800000000000000051c07ac1100000000000000000000) :=
(br 113
(k 6 20 0x34c758c70d31a2374870c21f4374831620d13ac3987b14a26c298610de264738dd27c538698c91ba408ab1b62cc748ed)
(k 8 23 0x3ac36c5e9ce3b4ad04c99e19e3246e8cd3ac769d21d25983b4649d60e939c758ed1b61f41b99a1d2598d12541d6738cf15a1545e8ed1a221ccb0e91563ac6d8328771ba1544286d8cd29c3d8ad0eb39c39c9b2f43344c8953243344a87d1da659460ed2bc3246d87b10e23c1e87f21436c6f0af1cc36c890e91da1ec6687f1364987697a1da374810e9122114408bd03a1fc3d8891b64a8578bd1364f83248515e28c5e8cd2c412a748db0fe2f4518891363b4cb0ad1966886e8c912a32c448b10a61fc689666382b45887f1da374738a33aca50334cf18e2c4e90bd32c2f43784d116334328d10e931c448cb2b439c478af1c43a46d8f619e3347485518e498738338c72f4a30ad3742c4668dd2640da2345e9ce598758c9162344458870db3345992a0a719e758e916232c598e7294d3))

set_option maxHeartbeats 8000000 in
private theorem closed_58_15 : ClosedState 58 238 (0x100000000400000000000000, 0x800000000000000051c07ac1000000000000000000000) :=
(br 80
(k 6 19 0xe9132204588b315e2545e8dd1c632cd30a31963a43888312638c6e9d627c2c4a50cf1962744386f16638c5e8a30d3324408648e31944d8dd0e929c5287493e638ed)
closed_58_14)

set_option maxHeartbeats 8000000 in
private theorem closed_58_16 : ClosedState 58 238 (0x100000000400000000000000, 0x800000000000000051c07ac0000000000000000000000) :=
(br 84
(k 6 19 0x5e831ce31ce6585e9d22ac3a4638db1c6668698cd0e6254358a110617c4d87f156518719660e9334ed0eb1a65283ac1383d0da2746689518e748cb0d22944f88915e2ac7699e1963b4d1)
closed_58_15)

set_option maxHeartbeats 8000000 in
private theorem closed_58_17 : ClosedState 58 238 (0x100000000400000000000000, 0x800000000000000051407ac0000000000000000000000) :=
(br 107
(k 7 24 0x3b43b46695e1cc5588707327c378431c619a4c831cad1841cce91ba1d24881327595e4a8d10eb18e3c83ac769963f8668590f223c218811a20e929c6898e1fc6590a0ed19ca50669da2644f8a71662543f93a04396224cc7166344719a604891a7486d89f18e38ceb1ba3b4a1)
closed_58_16)

set_option maxHeartbeats 8000000 in
private theorem closed_58_18 : ClosedState 58 238 (0x100000000400000000000000, 0x8000000000000000514072c0000000000000000000000) :=
(br 95
(k 5 14 0x1022445188b17a374478b112a26c1da659a228432c3f87312a2bc4288f17a33c558d71c6668e7)
closed_58_17)

set_option maxHeartbeats 8000000 in
private theorem closed_58_19 : ClosedState 58 238 (0x100000000400000000000000, 0x8000000000000000514070c0000000000000000000000) :=
(br 93
(k 5 14 0x2bc498cf2b438ce91422cc648669161d2698648d32941a6749ce1ce518dd)
closed_58_18)

set_option maxHeartbeats 8000000 in
private theorem closed_58_20 : ClosedState 58 238 (0x100000000400000000000000, 0x8000000000000000514060c0000000000000000000000) :=
(br 96
(k 8 23 0xed11a1dc3f88f11620c6d8539661a629c910b328c3b46d98e0aa31c6988319a65834c3b86b1d229c319ce374598d118e4087389311e154688a718e4f8298450c2204698b30fa22c518e918e4a8698931c62cc258731d63743b46e8b312a5182bce7334538832641a26d8dd35c1526d89319a29c3f88f0e21f46b8991ce3746888b2fc36c718dd1da39c2549f0d71ce5f9421ba38cbb0c714235c748398c729c1f87f1d634c36ca317622c7694a1b6224688a9196294ab)
closed_58_19)

set_option maxHeartbeats 8000000 in
private theorem closed_58_21 : ClosedState 58 238 (0x100000000400000000000000, 0x8000000000000000514040c0000000000000000000000) :=
(br 97
(k 5 13 0x1ba5686e9822ac2a46e9461ae4f88b07f11e4a8cf17a2cc768bf)
closed_58_20)

set_option maxHeartbeats 8000000 in
private theorem closed_58_22 : ClosedState 58 238 (0x100000000400000000000000, 0x8000000000000000514000c0000000000000000000000) :=
(br 98
(k 7 22 0x1d6748cb1461ce3085194a284678950c91fc6d8811323b424c408e70fe1c42c8a71322247586d92a33ccd0db1461742c8cb10634c738a70ab204374990db2844a87394a60833c6e8e93349f07399a2ac7487b1421dc4d8a517a34c34ca71d633c419521966b8698d738c264c307198228cbb)
closed_58_21)

set_option maxHeartbeats 8000000 in
private theorem closed_58_23 : ClosedState 58 238 (0x100000000400000000000000, 0x8000000000000000510000c0000000000000000000000) :=
(br 106
(k 7 30 0x1ec2bc599321c44187d11a0ac408dd0d319e478891363a42bc2bccf0d21f4718c51cc6b83f88d0921344793e08f34c668cf2442bc6587b13e36c2bcb31063c86691613222c5588f1922344d879102314368910fa38c4f8831ae374bb0cd1661e43a4b111235c718db196428264578e334c930598cd39c718e92f45f8c30579a63344f8ed19638c558850ed1ce598c51861a62bcbd1ae548d10851262ec738d31a21f46e8bf18635cc10ed1ce35ca1)
closed_58_22)

set_option maxHeartbeats 8000000 in
private theorem closed_58_24 : ClosedState 58 238 (0x100000000400000000000000, 0x8000000000000000500000c0000000000000000000000) :=
(br 108
(k 7 20 0x6d85f90a15432c6d85531c31cb10d11d236c6385d25436c6790218e2142b8610a61546d9461d23ac930679da3a46d9aa30c6986a8bf2ec3b46394a1aa5986a8dd17e608678bf0a6294688c335c35c618ed0fe33c6a8bf1561da609421ae628e7)
closed_58_23)

set_option maxHeartbeats 8000000 in
private theorem closed_58_25 : ClosedState 58 238 (0x100000000400000000000000, 0x8000000000000000400000c0000000000000000000000) :=
(br 112
(k 6 19 0xcf1b2374768a71ae5686c8dd28c28c950d719e28ca90c314e5e8b30eb1b21b4378b317a294628a332c5f8e71d21463a43c8891ba22c5988d1062fc6b86b92a30c6c9820933645f8d71ce6a8d1)
closed_58_24)

set_option maxHeartbeats 8000000 in
private theorem closed_58_26 : ClosedState 58 238 (0x200000000400000000000000, 0x8000000000000001447001c0000000000000000000000) :=
(br 103
(k 7 27 0xd925c738c708e21c19a5690a15a3985891a1c23f86189519c2b4af0de15a5584a8ab1d65489f0e71ec294770ad14619c890e7284364668e11261ec2388712a1dc364a11ce5f8d70b118e24c3b87b12a13a618ab0961cc4383908e1c4468bf11227c8f11610a21c2289f11a39cdf06f9ce5e8c9)
(k 8 29 0x39c2188f15e194398930da26c4385d14a22441877166204568bf07598a3343b87d0c52044e8a71660c51666091209b1ce27cc514e2cc4494a1ce4385984b0ba22c268a711230c2bc990d23b4ad085116234438991262cc3e9061ce549c20c33041866090a2743d830cc120c558ad38c0ed3ac718e12b414a7389d16630cc135c1da6b87d11a28c4d89f2841d66b839cc13843d8ab13e1746688d06b9823aca5146284b107195a17e518470ee1a46b86b98215c5887b10e2ac1c25685703628c3b8871121a4558b1294618cd1ce6c83b4d913a2444488b13e3ac588e71c263839ce11c630c7688f0408eb2bc1d84912222cc51466f82545989f14a2a45387f1566086715a2043d8df1d60df39c7098e1be5086391e24c37c598a31c627c53893186628758e3364bd0ed1d621c558c511e284314e3071946638b10c337cc9))

set_option maxHeartbeats 8000000 in
private theorem closed_58_27 : ClosedState 58 238 (0x200000000400000000000000, 0x8000000000000001446001c0000000000000000000000) :=
(br 104
(k 5 12 0xab0c7284ad1be2243accf07690a24ce10a11b2588769821be304478c31b233cbd0459be648b3)
closed_58_26)

set_option maxHeartbeats 8000000 in
private theorem closed_58_28 : ClosedState 58 238 (0x200000000400000000000000, 0x8000000000000001444001c0000000000000000000000) :=
(br 105
(k 7 22 0x2bc6c8d711225c608691c61c6384870631c621c6f8e12343b47191e18a3b82bc6c8c33b4448e31ec488d113e0df3043e8b115a344a10ad1825482646b8e3304e70599ce2c43f8c91a227c3c89b19a23c628d92f408d3b4ad0e7304688bd24c2b46f87717a39c438b1152334cf)
closed_58_27)

set_option maxHeartbeats 8000000 in
private theorem closed_58_29 : ClosedState 58 238 (0x200000000400000000000000, 0x8000000000000001440001c0000000000000000000000) :=
(br 106
(k 7 29 0x8f1b237c2e8548e218c418c319a0d91d64a92e11a2cc6c8df3042f8d70c521418a38c6b8cd2544193215e1b45e8d9152334699021c634c5993a10e35c409621ce3ac6b8c313a234458831f438c418d7162304ab09518a26c408eb19a30c4693e12a1c45489f1c62ac910b31ae30c9306187712a264549d6364668b10ae1d65588b1a65687399e09339cbf05e8df3ac5f8cf1ae6887589b17e2cc548d913a6382bcc50ee1f46c8d118e2ccc9)
closed_58_28)

set_option maxHeartbeats 8000000 in
private theorem closed_58_30 : ClosedState 58 238 (0x200000000400000000000000, 0x8000000000000001040001c0000000000000000000000) :=
(br 114
(k 7 19 0xb30c91c25289f1562fc28ca10c9204478e30e31922cc708d72c424c4c8b316223c7689f15639c6f9821be3047688f13a29c639a21862ac648a115e37c478e308f26cc51d61a22fc608ab11a38c4f8eb35438c3487d14a22c2f88f1661be648930c5284588c71361ce4e8811d6354bd)
closed_58_29)

set_option maxHeartbeats 8000000 in
private theorem closed_58_31 : ClosedState 58 238 (0x200000000400000000000000, 0x8000000000000000040001c0000000000000000000000) :=
(br 116
(k 8 23 0x24c1da4e90a17e194631121ec738c70cd07a1cc4489b1ca3ac9909b1ce3348b0e511210c6488b0ce2047d0eb1ce334d904e99a3646486329433c738ed30c17e688a50e230c768d918e39ca10c729c23c4b8d10de24c4587694a30c4486790e1ec538ab2b42b45f9c61a230c738e31922ac344930ed0ee2fc538fa1a24e8688c3284c10c11ca3246c8cd03248922c7289526c28c5287115629c850d115639c5288b27433c528e7186508254c31927185395a5e86a8ed18e3ac5587694633c31cbf14a244a909d0fa264274688e20ec228a91662b42688b0ce12e768609261865188714a324539c209b3544c8ed12e21c5289f18229c3b8d11c2394d3)
closed_58_30)

set_option maxHeartbeats 8000000 in
private theorem closed_58_32 : ClosedState 58 238 (0x200000000400000000000000, 0x8000000000000000000001c0000000000000000000000) :=
(br 110
(k 0 0 0x0)
closed_58_31)

set_option maxHeartbeats 8000000 in
private theorem closed_58_33 : ClosedState 58 238 (0x400000000400000000000000, 0x8000000000000001651133c0000000000000000000000) :=
(br 98
(k 6 18 0x6989315639c678db0e716612c4288114227c708cf1b66a8a70588a71aa758ed28c36c738b31da33c9117e23c1422c4679a63ac3ac831da21c478bf1526f8294599a633c6a8db1c22a4cb)
(k 8 24 0x488ad1525f9be33437ce11da2cc0952fc738c70a61a4df1465888f02444d8e11022485913a20c549d63b46f8ab07693e24c790df2cc588890498ed3acad32c3ac668b31062c4528a90548c71da7595a384658669126d83accb1ce36c37cad0cb1be548639462cc3d8708891261ec4786f14e5f85f8e12c43ac7393e26ca101e4548bf08a28c4a86332c3b8a515e31c6688d1be7585f8a71be738891da678284ad1223ac6586f0cb2a4578e10ed15e244709261da6381fc448a51da244cb11a1cc6788f1ce4f86589f0ae2bc6387f11e37c39ca128c3b8384ad11e2443f8771964286f8af1463844992a1ce2544086f0ee2bc2bc6f9c2598679621da33c7399a0f623c678c736cd307090639c4486f9660eb32c7395234c2243c86f0e221c708a91662fcad0b32bc15e1b4638ab3ac478b317e4987399e36cd5))

set_option maxHeartbeats 8000000 in
private theorem closed_58_34 : ClosedState 58 238 (0x400000000400000000000000, 0x8000000000000001651113c0000000000000000000000) :=
(br 97
(k 5 16 0xf62cc2f85f9520e4679be3b41da6f94226c37c488850ae1dc4b8c50fe27c498cd162698569b638436cd5)
closed_58_33)

set_option maxHeartbeats 8000000 in
private theorem closed_58_35 : ClosedState 58 238 (0x400000000400000000000000, 0x8000000000000001650113c0000000000000000000000) :=
(br 104
(k 6 23 0x1aa32c598c30e634c3d87090a2b44588f08910e1042a84b0b21443b86d0f63544288f122384508ad13a314699be1be678ed)
closed_58_34)

set_option maxHeartbeats 8000000 in
private theorem closed_58_36 : ClosedState 58 238 (0x400000000400000000000000, 0x8000000000000001610113c0000000000000000000000) :=
(br 110
(k 7 22 0x708cb18a4f88d0d61dc6a8c311e3b46d8388bf1b629c768b31861fc4795e22c6783e8bf1a651828c459d6588ab0a315e1f46285111a09c3c8690a32545f8811622ac478c31da33c910eb11e3b46786d14e354a103888d14e758ed1c2638e7)
closed_58_35)

set_option maxHeartbeats 8000000 in
private theorem closed_58_37 : ClosedState 58 238 (0x400000000400000000000000, 0x8000000000000001410113c0000000000000000000000) :=
(br 113
(k 7 25 0x12a33cdf1862cc398610fa3b44d8e11aa1be3ac478bf0fa2c467873244328294df15a11c338ed1563846a87b2141866f94232c1be3b44f8aa354428af1861947f0ab1621944789b0d62fc708c314a4e84e8b313e2c4428670ee354769461d66286f8910ce26c12865162234398890fa2bc2bcad19e384a90df14a2bc5f82b4af1f4288890f624c768e131c738dd)
closed_58_36)

set_option maxHeartbeats 8000000 in
private theorem closed_58_38 : ClosedState 58 238 (0x400000000400000000000000, 0x8000000000000001410103c0000000000000000000000) :=
(br 96
(k 8 28 0xdd0db1aa334ab0d31663d82cc4528c3846688d1460d4588d52bc30c738ab1e449834cb31ce4f8eb0b11ce14c6689f1661ce3c87b1064a86d8550da224398850d21844589716612e7088313e3b4438791625683f8c31c224c4e8cd29436ca905695e3b4738a338c1f46e86e92a224374911563345889d1b638ccb0ad12224c468e314a0f4418af12a2c44f8d51b6384c70dd1da1ac2986e96624c2687392a1e41c88d10638c39c6e98e1da388738ed2a4618619aa1964f8618c71d636ca52841cc448c31262bc388971da196518a10f62cc418c729c1d64f89110a3546d8b318632c718ed19a688df)
closed_58_37)

set_option maxHeartbeats 8000000 in
private theorem closed_58_39 : ClosedState 58 238 (0x400000000400000000000000, 0x8000000000000001410003c0000000000000000000000) :=
(br 100
(k 7 28 0x11e22c328810e206c4395a3042bced11224c3b86998e3347081d6698e11ce22c6395a4d86f8c1136538668eb12e34c768910de3144d92a1b64e8738af0a2254758630a73346089d12651837cd31c229c498c114636ca11561c222c73887146598314df1b63accb0df14e6883b4c11466e8638eb1da374e3)
closed_58_38)

set_option maxHeartbeats 8000000 in
private theorem closed_58_40 : ClosedState 58 238 (0x400000000400000000000000, 0x8000000000000001400003c0000000000000000000000) :=
(br 108
(k 7 22 0xcf0eb156568568c91c43e86791236c45836c871223344d87d04e1be3285712e2046a97e17e3acd10c719e26c7596238437c388911060d45f8a30ab25c648d12cc36c689860f638c6a8db1c23acc50c518e33c6d8b134c3b4718558d12b436881186314589ba0d314a768e31c237cc1)
closed_58_39)

set_option maxHeartbeats 8000000 in
private theorem closed_58_41 : ClosedState 58 238 (0x400000000400000000000000, 0x8000000000000001000003c0000000000000000000000) :=
(br 114
(k 7 27 0x1b65389d0db194408670b31fc4b8af18e17e518609923b4658608cb17e23c518c904e2bc93136079182619c612630c7089b1ce0a63d8c717e19c518af1c63e86d8e3196384c506198238c9f0658bf1ec2a8690ae3147187f0fa39c4d8810e20bc63838c7b29432cc10e71925189f1b6508628e31422044b85714626cb109319a274548df162304718af1b66a8eb0c51b66c8588538b3304408a513e364758bf1c6314dd)
closed_58_40)

set_option maxHeartbeats 8000000 in
private theorem closed_58_42 : ClosedState 58 238 (0x800000000400000000000000, 0x800000000000000011d807c0000000000000000000000) :=
(br 102
(k 6 17 0x528b618a4c8711461b42b8e50c11d66e8af1be0e226ced0fe2a421c4f8c70c72644d87b11e28c568eb166558578e5126618e3)
(k 8 26 0x748e713e608db13a0db1563945189f116608a71ce2748d0dd15a0eb36c6590a28c278e21b63743e94a1ca768374c70a6244458db2cc1b6608ed1ca4b83b4ad1261a4468c606d98e3943d88110a144538a312e294c11da3f8758c10ee25c7487f1da4c85389f0b21144c8a315e2ac7587499636c238631da5089b0db106264518a70a51322ac418a33a44d8b31da1567295218e1426587587f18e3e8631523a43ac3187f15225c358852644d9620af36c718ad1da162728e71d26f85885712a394538e91c61ca528579221d24c82c4df2744d89f0e525c38ca114624cc30db1ca38c36cc11d21b6548729422bc39c508a91122bca50df1624a8618e327c1d27294e15e6e8748e50e530c4a89f0e529c394a9142488748a712e2849b0c31be26c4f8e910a1d2468a7122518748a108a0f44489f11e2545387d1162bc518e724cc5))

set_option maxHeartbeats 8000000 in
private theorem closed_58_43 : ClosedState 58 238 (0x800000000400000000000000, 0x8000000000000000115807c0000000000000000000000) :=
(br 107
(k 5 9 0x3a475830c852c4578758e52846d8728e70e63a46f98231438ccd)
closed_58_42)

set_option maxHeartbeats 8000000 in
private theorem closed_58_44 : ClosedState 58 238 (0x800000000400000000000000, 0x8000000000000000105807c0000000000000000000000) :=
(br 108
(k 6 23 0x3b42b8cb18e1cc6695618e518559222cc728811521965887198225c6b83b4ad18214c478a30e615a3e89b1ae498568c11021cc4d8a9146244299423141d64e8c515a6d82ac5d09d18a728a119a23c6d8eb1ba618e7)
closed_58_43)

set_option maxHeartbeats 8000000 in
private theorem closed_58_45 : ClosedState 58 238 (0x800000000400000000000000, 0x8000000000000000105007c0000000000000000000000) :=
(br 103
(k 7 20 0xbe114298390aa24c7689f15a28c5389b1ba1b23ac3f8c308e1544a89b15a4c8568cb1462545389b28473830ce51d62ac3f8991b62b4a518a04d8f2748cb1163643649907928c568759563146b9521d630c6c8ad18a38ccd)
closed_58_44)

set_option maxHeartbeats 8000000 in
private theorem closed_58_46 : ClosedState 58 238 (0x800000000400000000000000, 0x8000000000000000104007c0000000000000000000000) :=
(br 104
(k 8 27 0x39c19a4c8a90ba17c3c8ed112558870739823a44489b10e4886092a1963a4368558a21c46086f0964e86c87111639c6091a36c22c254c10e731c7689127c39c3046588731c388db1b23a4930638ce1d64e86d12224c3f8c10c727c6d8dd29414a608cb1d23646391e1ce598638d919a6b824454982334768d73146181ce29cab1ae608cb0f630c748c528414a4e88d0de29c738db1ae3146e88b33c588658d911a36c2ac4c8a718e4e8cd0e23143b8eb1ae3a4df)
closed_58_45)

set_option maxHeartbeats 8000000 in
private theorem closed_58_47 : ClosedState 58 238 (0x800000000400000000000000, 0x8000000000000000100007c0000000000000000000000) :=
(br 106
(k 6 17 0x10e768e70db15639c689be14236cc70d92c47485099e27c3a4588cf10a27c4488b1be2546b9ca1ca24c4d8b31b2578588d91423a4688c515e33c910db15a2bc6c89f162344cb0d916632ccd1ba1ca37cc1)
closed_58_46)

set_option maxHeartbeats 8000000 in
private theorem closed_58_48 : ClosedState 58 238 (0x800000000400000000000000, 0x8000000000000000000007c0000000000000000000000) :=
(br 112
(k 7 22 0x37c668531321ca4a86d11a1dc37c668e52a4768e71a219a32c5486f12a344738db2044f85499e1be2b4769d61023ac768c51aa518728eb1861dc508af11a588618c51a22046a96638c2b4e90a30ad38c368890f21bc6b8e50712c46a86a8e52cc39ca90931664a86288d15a35c4a8991624f8eb19637cc1)
closed_58_47)

set_option maxHeartbeats 8000000 in
private theorem closed_58_49 : ClosedState 58 238 (0x1000000000400000000000000, 0x80000000000000007950cfc0000000000000000000000) :=
(br 107
(k 6 24 0x3a4630f6374a710627429c458c91fc3b8710de06d1d6538972241c85518613e4c8791b63345984f8c31b6468428db166488748e70fe2cc278c9086374658891d65085387b15a2ccaf)
(k 8 27 0x6d836cab0a63ac518d32c436c368811a6478334e92cc0fe0fc2e8771161ac3d8a30a23ace71562cc748850cd34ca708b0b31d266829ccd1ba3c8d216636c990539ce2b41c8510d63244388d0b123c2a8971a62ac598db32c24c2c86b1d228c5581522f89514e738eb1d2668c327c3a4830cd0b1374348771b62b4408ab11a32c4f883166578738d31961b65188308f19628c4187b25c2cc5788d0f620c890dd29c3346e8f20e73246690219a39c478739021645393e0cb39c6982d10618c4589f1b6568578e72a4334e93b40c939ced0e215c4287711a23c498cd13e2cc3b4db12a1b6374e91860db1d2214ed1ba699221460319a6768dd29c36c748539ba1ccb30f22a41da36cdd2bc618830e71a6194418e91862bcad0dd12a29ccb13e1664994205892a738db0de2643c85511618c3f8ab15232c32c5687d0fe244548e919a768768cb284a5))

set_option maxHeartbeats 8000000 in
private theorem closed_58_50 : ClosedState 58 238 (0x1000000000400000000000000, 0x80000000000000003950cfc0000000000000000000000) :=
(br 114
(k 7 18 0xe732c598dd1d230c3b4c90c336c3b4658550e636c3b48d25c30c648fe14e1c448873066134348ed23c32c738a11ba36c478912540ed17ccd1864f8748ed1b6528538b31963346e9ae0a3192738d718640836c851ce588eb)
closed_58_49)

set_option maxHeartbeats 8000000 in
private theorem closed_58_51 : ClosedState 58 238 (0x1000000000400000000000000, 0x800000000000000039504fc0000000000000000000000) :=
(br 99
(k 7 19 0x374d30be1f4428e514e0fe488b31da1ba4684195614e648598e919229c2e88113e4985383f0ba1fc378cb1ae27c4b88f1ce5087389314229c598ab19636c648d72a439c768ab1422044a89f0de2a4468a716232c6b8db2bc394648972643943f8af13224c538ab1b635ca5)
closed_58_50)

set_option maxHeartbeats 8000000 in
private theorem closed_58_52 : ClosedState 58 238 (0x1000000000400000000000000, 0x800000000000000039404fc0000000000000000000000) :=
(br 104
(k 7 21 0xcd1ca234598658930a21ac398e51662844693e0ed29c5991630c24c2587d0e62a44e89f0e530c5988b2643b46e8ad0fa30c8f1b61260cc3887d09a2742f87b11634c408ad1d620c748db25434c3e88f12a2b43188b1d630c32c558c32846d8932940be2249f0fe264728cd0da2cc4688b0f22b4358db35c2cc5088d0e71ae3485990a1ca528cd1da36c910e515a2543e88f116132488b309635cc7)
closed_58_51)

set_option maxHeartbeats 8000000 in
private theorem closed_58_53 : ClosedState 58 238 (0x1000000000400000000000000, 0x800000000000000019404fc0000000000000000000000) :=
(br 113
(k 7 21 0x10e488831ca36c648b11d21ce34c9d0e71b64c88d05093a39c538e524c28c3b4a111a3946d91e07d13a738a52540f2324e718e20c478e5204688142438c931c2686312a2746d88f08e2c4468731a224cad1661d2274c31d612e1cc518951ce1dc408b11d630caf)
closed_58_52)

set_option maxHeartbeats 8000000 in
private theorem closed_58_54 : ClosedState 58 238 (0x1000000000400000000000000, 0x800000000000000019400fc0000000000000000000000) :=
(br 98
(k 8 30 0x28c758d31c62cc34c468e31ca20c5886125c3ac810b324c39c718d31da4c8658510f22644982f1b61ec418b323c1443b46590e22c1b8ad1460544682f0761643f8930e723c588830e21ec7293e16222c2f8931021ec4c8cb29c36c698e3166688658e71c63ac6888f0cb12e498ab0e328c6d8329321463c94a1d23943c8eb2541da6982d0ca23c728e708d1a6658669021ce528950b3344910769a63ac7387394e1da39c6d8eb294a10e7196578758af11234c34ca11966e8528830f22443d8d11ba36cd7)
closed_58_53)

set_option maxHeartbeats 8000000 in
private theorem closed_58_55 : ClosedState 58 238 (0x1000000000400000000000000, 0x800000000000000019000fc0000000000000000000000) :=
(br 106
(k 6 14 0x3446d8ab0c71ba25c6b8eb15e15e31ca913e5082bced2cc618599a60932bc3e8e51a23246d8d31667186b8d316627c408d11ba38cc5)
closed_58_54)

set_option maxHeartbeats 8000000 in
private theorem closed_58_56 : ClosedState 58 238 (0x1000000000400000000000000, 0x800000000000000018000fc0000000000000000000000) :=
(br 108
(k 6 16 0x2cc748c90ed1ae438931162346e8890a528c1bc458d11b6314344a513a1ccab0c71a62cc4a8771ba2ac368931b6314ad06e8d7234458d32c46a86e88f1aa618e7)
closed_58_55)

set_option maxHeartbeats 8000000 in
private theorem closed_58_57 : ClosedState 58 238 (0x1000000000400000000000000, 0x800000000000000008000fc0000000000000000000000) :=
(br 112
(k 7 21 0x1ce3b4cb1d22c4668d51ca30c718d307192639c628ed0ed32c698ad10a4b8314b315a1cc4e8951d6394618d51ce2a4588d327c13e2c44098a374398ad18624c598e30c31ce38c970e31da548d92bc22c4e89519620c698c312e364729ae0c52bc518710fe08c2f8d71623ac548d90cb24c28c738731262a49f13a1f4728e91a6528c9)
closed_58_56)

set_option maxHeartbeats 8000000 in
private theorem closed_58_58 : ClosedState 58 238 (0x1000000000400000000000000, 0x800000000000000000000fc0000000000000000000000) :=
(br 111
(k 0 0 0x0)
closed_58_57)

set_option maxHeartbeats 8000000 in
private theorem closed_58_59 : ClosedState 58 238 (0x2000000000400000000000000, 0x800000000000000141001fc0000000000000000000000) :=
(br 112
(k 5 12 0x2843b95a1d625c629460c52b4518ed204648668b11a2428d71c6354598e7)
(k 8 26 0x3b43b4a90548cd3b4d3033c950ce29c7599a1dc990dd2441d6568a310a27c3b8a92940ad294468951a637c4891e15c548a71061dc4c88736c4b86f88314a33c1b67395a14e318991a614c4287712a5882c4df1ba2ac39ceb15e29c1d65694a1d65182b4eb1ba2649307392e374529b61ba29c5288912e22c578cf2444a86e8db234c50739b61be2b435893106224678a315e29c468ab152254c513a10a37ced12227ca10e715215c4389311215a37cdb0df1dc334971221be4c8a506f9b63149f14e284b31c619a2442b8951a60c537c9704685f1ba7693a29c334930dd28c39ca515638cc90334eb1da569a20eb1022ac3795e0eb2bc498511123743d91615a3444388918a2cc3d8670de1042c8f21be3ac971b60ed2bccd0df1d6112284ed09f204498d11ba4282bc7b1562144388d0de27c2b88111624c2d8eb1a2374334ad27418a2ccdf26c37c648db34cd506a8dd192314df162294678d11b639cd7))

set_option maxHeartbeats 8000000 in
private theorem closed_58_60 : ClosedState 58 238 (0x2000000000400000000000000, 0x800000000000000041001fc0000000000000000000000) :=
(br 116
(k 6 17 0xa10e7294354558a516239c850d51422ac738f237434c768c51aa518950d525c1ba428a119e488d7166324708e3)
closed_58_59)

set_option maxHeartbeats 8000000 in
private theorem closed_58_61 : ClosedState 58 238 (0x2000000000400000000000000, 0x800000000000000040001fc0000000000000000000000) :=
(br 108
(k 6 18 0x37c748c51b63244e817cdd19a4d8d71a605f3a4758791521ac4d87f19236c4e8cd2943ac931c23541626f89d19a598e7)
closed_58_60)

set_option maxHeartbeats 8000000 in
private theorem closed_58_62 : ClosedState 58 238 (0x2000000000400000000000000, 0x800000000000000000001fc0000000000000000000000) :=
(br 114
(k 6 15 0x1ce548c937c2a42889f1563b4a30719be28c408e12141ce6f8a3274528d709b364688428d911a344598cf3a4758cd)
closed_58_61)

set_option maxHeartbeats 8000000 in
private theorem closed_58_63 : ClosedState 58 238 (0x4000000000400000000000000, 0x800000000000000165503fc0000000000000000000000) :=
(br 89
(k 6 16 0x34c3243f9221a439c791362942b8698df2bc498568d313632c5899a0cd3b48d0659a639c5889b27c15e32ced254558e1)
(k 8 25 0xd31d61d6578690ca1d64d8ab10e04d9d6458d335c3d8770eb2c46d8214698711525786492e284438b11ce1ec768db37c0c67586b8e719e648a70de1c43b8ed12636c8f0328c919e6f8769a636c37c698c91124b89314e23c559961522246b89b10215c2a88f1262ac2bc6984714e2ac769d60cb2245286b03e15c3787710635c698511b61ec559623e8204498af14e658699b61ec2b8cf24437c37ccb19226c6992a1be34c2b88f1564c8648ab0ba2641944d8cb2942c87695a1da5487b0fa1d6588770eb2843b4a70a536ca307395634c6d8ed0cb25c7584c8cb0d229c8f0cb2443ac769462242b46595e1b64a99a19628c3e8b10f21466d87b13235c739c20d31da678870ae23c6d87d1c21d633c768ab1ae23c6d95a264658768e11d66691a0cf37c2c46b9a6204558448931da668589463849f))

set_option maxHeartbeats 8000000 in
private theorem closed_58_64 : ClosedState 58 238 (0x4000000000400000000000000, 0x800000000000000165403fc0000000000000000000000) :=
(br 104
(k 4 8 0xcf3ac598d71b63b4708e7)
closed_58_63)

set_option maxHeartbeats 8000000 in
private theorem closed_58_65 : ClosedState 58 238 (0x4000000000400000000000000, 0x800000000000000165003fc0000000000000000000000) :=
(br 106
(k 6 13 0xab22c2bc679361564b8cb1b61621943d8cf19636cd30eb1923b4678d11b632c5591a15234c990df1a61f4688ab2cc7089f)
closed_58_64)

set_option maxHeartbeats 8000000 in
private theorem closed_58_66 : ClosedState 58 238 (0x4000000000400000000000000, 0x800000000000000161003fc0000000000000000000000) :=
(br 110
(k 5 19 0x33c588cd0f23b4648e10b11922949b1322043ac768cf19a478db12623432ca70e127c24c6490a196598ab)
closed_58_65)

set_option maxHeartbeats 8000000 in
private theorem closed_58_67 : ClosedState 58 238 (0x4000000000400000000000000, 0x800000000000000141003fc0000000000000000000000) :=
(br 113
(k 5 14 0xed15a7589f1aa09b34c759521f459832c3f9a61e43789915a528dd1023446b8e7)
closed_58_66)

set_option maxHeartbeats 8000000 in
private theorem closed_58_68 : ClosedState 58 238 (0x4000000000400000000000000, 0x800000000000000041003fc0000000000000000000000) :=
(br 116
(k 6 20 0x7588f0ca2543c87594a2045387b0cd1f4648dd0eb2446d8769521b634c528c913e354a31ce0f232c688dd2cc708e3)
closed_58_67)

set_option maxHeartbeats 8000000 in
private theorem closed_58_69 : ClosedState 58 238 (0x4000000000400000000000000, 0x800000000000000040003fc0000000000000000000000) :=
(br 108
(k 5 16 0x38c2f92e34438c8f1222844688b0ad3ac354a31b61667086d8b33a46b8e7)
closed_58_68)

set_option maxHeartbeats 8000000 in
private theorem closed_58_70 : ClosedState 58 238 (0x4000000000400000000000000, 0x800000000000000000003fc0000000000000000000000) :=
(br 114
(k 6 21 0x20caf32c6d8d90d917c668990ab19e17c668ed132364a90548e732c9b0db1062346687112a1a43b8dd1323644d8fa3441526594e3840cf324658a71360ac3287b1da364af0fa384a30a927c2ace909b1ba718eb)
closed_58_69)

set_option maxHeartbeats 8000000 in
private theorem closed_58_71 : ClosedState 58 238 (0x40000000000000400000000000000, 0x800000000000000100007fc0000000000000000000000) :=
(br 113
(k 5 13 0xa50d6364548950a51921ec638fa37c4c89f1623746b8b3)
(k 8 25 0x1b62c4298344cb1be598658df19e3442ac578390cb31c4594e3985885791a29c3289513a3b4678ab19a31cc90b11923446390219633c578ed136344589060c932c33ce718e196688648d118e408dd19a448334418d71da33c6d9964989f03c87f13a24c6d8c71a2659423ac32432c3746d0de254348e718e1942988d2bc374b112e19232ca71361b65989f1da3aca3033cc919a658df0cb19e5786691219633c3286b08a3243788b2ac32c830cb1a23b49b039cab32c8106d9662244094e11217c2e8b119e3b44d94608919e26ccb1da3443b8791ce5089f1d635ca90598af14233c4d8a51ae144769960ab1ce6599a0739523b4cb19a448931ba31c688458dd14e07c1b8a1126204558558d2274669923ac7d0c915e37c4087913233c588324ab224688324cb1a235ca913e3acd50599922c46b8d519a2bce10a10b32145188111e2946e8658dd2ac448db1c239cd9))

set_option maxHeartbeats 8000000 in
private theorem closed_58_72 : ClosedState 58 238 (0x400000000000000, 0x800000000000000155547fc0000000000000000000000) :=
(br 100
(k 8 27 0x2bcad1be10e34c719b620c15e568cb0f637c488a31342b47384d0d338c6394e0d339c758df0cb15a6d8631c439c650cb1b62b40784708a18c718a72241dc658db0cb0d339ca51c615a2244187313628c7187398e1943386f2344e8a933c196578a90ad2743283f0e613a458b10e22243188f1d638c4884783f1122443b87192e17c4d8cf39c7d0e312222c758630548db19e29c6995a739020c73ac538cf24c14e2a43e89b0be0fce713a28c438cf25437c638830f634c2bca71264c86f8718e72c431ca70e71be36ca51220d339c6f8cb0d333c398832a40be2b4db2bc499421161e44c883122284678df35c1c6759560d30fa24ce72cc33c328d713a38c4784796622437caf07b13a35c7190a2644a81ce6995a37c8b1262aced)
(k 7 18 0x1943f88d12633cd30a236c6f89b10e38c1ce698cf284538658e70e61be18c2893e1a62346d8fe196478970cb08212a258590361be448650d31f44790e0d623c3e8d322c21c4c8df1c636cad06b8af14e37c469964d8538d719e528568db14e418678670b20cc4b85b1061fc5686d0cb27c528d70c636ca10df28cb1))

set_option maxHeartbeats 8000000 in
private theorem closed_58_73 : ClosedState 58 238 (0x400000000000000, 0x800000000000000155507fc0000000000000000000000) :=
(br 102
(k 7 19 0x992c4638ad39c418d70ad36c36c7594a2bc156658db2540b118e659ce35c6d95209736c6b9660df36ced0db1d626c598ed0ed1b64a9920df3b4398870ad39c3b4991d64482c43b89d0da27c3d89518e2146b8df39c418871523accf05692a21c204679521da5286494e32c2a4990c91b64686d962698e3)
closed_58_72)

set_option maxHeartbeats 8000000 in
private theorem closed_58_74 : ClosedState 58 238 (0x400000000000000, 0x800000000000000151507fc0000000000000000000000) :=
(br 110
(k 8 23 0xeb0ee35c738db0759421be4c8b30f635c768e731c2b4358771ae36cd30e31ae32c8504385b0b220c4a8d70ce34c498db32c768c71e431c3d8ed1ae34c9105699636c758698b331c768912042ac8b02cc4e9be34c498ad32c7687f1d636c6b94a1b63ac7199a0d32b4238710ad2343d8831be38c6b8ed2241b622cc70b21f44885f11e35c658a51663b4718ab3242ac1e49d10e214528770e222c4088f1da2846985091235ccf0a51661a4568550ca39c2cc9d0eb1f46d8758db1c66683e88712a38c6d8b332438c598c920c12a324df1d6508ab19e0c937c758a11c636c6790235cb1)
closed_58_73)

set_option maxHeartbeats 8000000 in
private theorem closed_58_75 : ClosedState 58 238 (0x400000000000000, 0x800000000000000151407fc0000000000000000000000) :=
(br 104
(k 7 25 0x3ac24cdd1223b41be31c4c893112658911ae38c648ed11a23cab035887214498cb1a623434c658dd2847686991e568669b61d61d6638d30461da39ca114a22437cab1ae5481ec6e99a2843289510e23c298c70890ac428739160dd2649d0da1be6486f9b6294418e306f9c6698738a718e324698d72a4b10e31ce2ac468891361b46488b15235c4c893106244b304288737c448d71ce36c5288b1d62c4cf)
closed_58_74)

set_option maxHeartbeats 8000000 in
private theorem closed_58_76 : ClosedState 58 238 (0x400000000000000, 0x800000000000000151007fc0000000000000000000000) :=
(br 106
(k 7 19 0x3b46d98e21c468951c632c478e704b88b1322843c84c91239ceb1da38c6d95a1da37c7195e1be5986f8599a22245689f0eb31c6b9520df22c6b89f12e1d66386f9220ab1666f8eb13e15c3688b1964286495e1d637c6887b13235ca92c42ac408eb15a2c439c7695215248835cab2643ac891c6668718ed14224c6599e19e2b44b8dd12632c638eb19209939cdb0fa2443acb10e318e324588cf2a4d3)
closed_58_75)

set_option maxHeartbeats 8000000 in
private theorem closed_58_77 : ClosedState 58 238 (0x400000000000000, 0x800000000000000150007fc0000000000000000000000) :=
(br 108
(k 8 29 0xdf1ba4a8c70e233c17865192164668771b638c1e48912618e324a311e3ac4584b8ed0ed33c4783b47188f19cc70c719e3b46591212636c768cf28c034638db1c633cd52b41d63b4c919a0eb1da648cd2747187194618e5595219e36c718d50678d519cc70f223c758d12841be3344799636c32c4b8ed2b45483b46731c508812941aa658a31562a42a86590a25c254d10cb29433ca118e58832c4c8933b4719a635c0c91846585f1aa174358cd3b4718d71a218e1f42a81f0ae20c588ab0da1745289d0de344488d71be50864946598e7)
closed_58_76)

set_option maxHeartbeats 8000000 in
private theorem closed_58 : ClosedState 58 238 (0x400000000000000, 0x800000000000000000000000000000000000000000000) :=
(br 90
(br 109
(k 0 0 0x0)
(br 92
(k 8 24 0x34c9314e3746b9d219a2ac6b9da1da6c8748ed2a435c769d61da61824c5d8d31527486c9da3aca10d71d21943b4930ee204698a31aa1da508a932c3ac658d333c3b435cd90e61dc678bb1a64e830cd71ba27c5d87311624c698890ae26c6786799628c5494a19e3746987714232c548b31122947598e1ae204518d51562cc1da498ca1d24e87b0fa2ec438cb19e0f6528c518634cc90679d6688688d51a62cc578638af2b43d8a50fe204344579062ec548ab18a30c6e9c606f14e31c6e88b0b233c149da0ad31ce3186214478d11ae5f85f8d91762a46a8c316621c528dd1d229c648eb1a27084f8c31ae20c598bb0b31363c89d1d21264782eca11b230c4d94a1aa30461956182448749521aa688749923ace5)
closed_58_7))
(br 91
(br 93
(k 8 33 0xed05715a314228c33646f8a70d20d93b47b1521cc488769823245187591227414a768c325c4686499e0c13b4448c334414a768eb192638122408c712a2ac648a91b211c349d66a86a93e18a5e8d31621be33c698c91323b4578151521a62a4448eb2b43e87594e1a6438608d2192304678d71fc3b4c30d724c3146093e14e5186b962708508af0f637c678b117a29c4789d1aa2ac759ca0e1304728df0709824488d17a28c224c70e125c558d51263ac769ce18e3b4688d31b239c728e10e11925e87594e1c2528538e12a4294870a51ca31c73956748dd)
(br 94
(k 8 26 0x7086d87912a24c548c934c768768e112a2cc3f8e73043b4638ab1262e4910ed1ce1fc3288d1564b836ce70ca324a30e10e725c2c8ab12221c5c8a915e6a839cc10ba28c4289114a2a45c8ed27c1ce608b919234c9d0e11da658cf0244d339c769a229c5f8c50c916634c678c515611634cd137c3845c9361b639c608470f21aa2a49107920463839c6a9b631cb918a11a1e4408a13746f86d95e728768c51362e46d8e50d11b65f8728ed2a436cd50bf1f42e4710ab17e518cf0b919e36c9d04d9da33cc918e34c324c1364152728d91561b24e89712a324678d11c239ce9)
closed_58_13))
(br 92
(br 114
(k 8 27 0xbf0b31ae1ac711da19a38c6e8d72ac1da498f21aa518c107920c3746b8b318e3047f05597e3a46b9b21463a4a50e31ba3046c8bf1ae0de24ced2842cc718ed2f4354718a51ae2cc3544c8ed3046c8e91f42f46689510a2c4328791666d8718d515e24c304b31ae548498ed0b62845e8a513e3643e8db08e2a46b93a1ae2bc598db0712644e88138413e608a315613e3c8609661c235c4d10a2745f8bd1da6186089913e23c668bd1d23846e8711da2bcc51d61ba2cc768d51621ac558c51d638c618e132428c608bf0c527c2f8a113a2f4588eb19a7384986d11e2cc7189f12a204748c909f30c508b11ce2ac1f45788f314758dd2ec1da374c11aa3ac4d89d19a39cd1)
closed_58_25)
(br 93
closed_58_32
(br 94
(br 116
(k 7 23 0x29c5289f1aa374e51d61d630c298ab15a458728c51c62ac508811b629c6a9461d66488f0a718a2ac718cb152354618a11e43ac950eb0c61964d8759522ac618619aa2c44f92e344234728bf14a224688e3334708e71da15630c718a30c320430ca10e3254588e1126374758ed1b66086589519225c7086f146354768c11ce36c3444686f2fc3aca111e1ec718519ca4e826c6a98636cd9)
closed_58_41)
(br 95
closed_58_48
(br 96
closed_58_58
(br 97
closed_58_62
(br 98
closed_58_70
(br 116
(k 8 28 0x758d50c931c3ac810cb2142644d8eb1a2668498d90c72346e8668cf18e20c448d3214ad04d9d631c4086d1b624432c679a60cb31c6e8871b6254698cf2346886485d156204688cb214b10d71b226c6686392a1ae4e8668f20d1334638710d7274810c719a3444a9220932146a8971da4f8db1ba59822cc70de34431cd316635ce70699622cc34c4c8d71262ccc71ce3244894216633c5887d13e0b133c768cb34c558e72943343e89b1da374588eb1b61d6678a51a63646a9461d6374598e729c04695624cc707e34c7599622c438d119e12e32c5596229431c7d0cd14a3ac8313628c6d8ed15a2842b4a71ae548699c215229c4885b196264598e138c1362544e96631c3889f1aa38c4c8b10c71624288310228c3787d1b21a2528a10730f627c4d8a11a2538dd097192678589523ace5)
(br 114
closed_58_71
(br 112
(k 8 28 0x9b07b29c3783709e20c368811d6114458ed1ae0cb25c53834ccb20c12e3991220432c6490a1925286590e3ac6e86c93635cad0cb1be26c44829ccd1a637c6e84d2b46b86d8a91ae1cc6994a3ac2a4830ed1b61dc4d8a51fc33c4e8eb0361946d8330f23b4810e2244498d92bc1ae578950cf1925687d1063ac6e91a0911a61fc418892bc6484088505e104448dd29c1b6658f235c768d9126254a106c8ed2b45485494a25ca30eb0571021fc6b8a511215a1be5287f0aa3ac4688b0e60b46b99e5789b1263b49f09b19a688e704f8cf034669aa38c34c4f8dd1ae244538eb19a2bc35c6890a15e29c6691636436ca32c4344438551c61c44a86f93e36c2b4dd0d92bc2b4698951ba38c689020df3546e8af20c2b46a84a8ad32c718db1a24489309d1ba1fc498b11c636c6c8d129413e6f8d329c7686c8d3324b3)
closed_58_77))))))))))))
end Case58
namespace Case59
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 59 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 59 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 59 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 59 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 59 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_59_0 : ClosedState 59 238 (0x400000000000000800000000000000, 0x4000000000000000510a1200000000000000000000000) :=
(br 105
(k 7 22 0x1465a89f0e63340d7204639463a4398df0c2448911b61ec1c631ca31d2548518df2f417a6f8e9284628628314bd17e6f8a91d231c7392e04298a7482d87110e38c6394630c318e70af1ec2c8db17a284ab0df32416a4983719237c5086292e1b43d89115239c6d8cd22c1d2548850cd21c4f8c31ae2ac6485491638c1c65196a4782f4a91121fcdd)
(k 8 24 0x1be27c688669d22444a831c6726c6e8b51c613e4187485a9ae2c4548cd22c37c688e928415245837c670df22c3f8dd24c1c6354df284688e71d22f4c301a45e89f3a4cd1a238c5a8749be18e2e48d0cd16a35c508d119237c4690617a3246890e264354a50e91a23348b09f122324748d130caf0830de374638d111a27c4c8ad17a0459926f8c71a2498e70d530c7494e1c63745a8d706b91619c738d130c334e90c71be3a466881186344af1aa5186884d99a3a4348e31be19a30ca317a18e38c4895e0e3324850e91a22646491a35c38c7393a1be344ad0cd3541be648d1186354a70619be508dd2dc3a45b8d510625c5a8a11ba39c7198a0628cd22c339be1944685e8d12bc5c8e31ce3a4db06a8c30c224c3f87316a2044c8a71362945e8dd31cab036c931862e4579be31c5489f142344748578851be16c638811c6668498af1ce27c38c8115a30ca30d12acbf))

set_option maxHeartbeats 8000000 in
private theorem closed_59_1 : ClosedState 59 238 (0x400000000000000800000000000000, 0x4000000000000000510a1000000000000000000000000) :=
(br 93
(k 7 22 0x450d31b6314e311a35c38c3486d19a2442388d1063d87194e2fc688ab08b1a26386f8c516a17c368ab24c1ae5b93a19a7382445a93a39c718df1b6314a312e0971262dccd1a62a46389f13636ce9066942314748a913631c4a89d15630c7394a0d11d26387494e254ad)
closed_59_0)

set_option maxHeartbeats 8000000 in
private theorem closed_59_2 : ClosedState 59 238 (0x400000000000000800000000000000, 0x4000000000000000510a0000000000000000000000000) :=
(br 96
(k 8 33 0x1d2374a71062ac628d50539ce71838c910ba1a41088906e1345a89d0ae354558850be368518ab0ae18c5a84b1221ac5389f1aa38c7f05f1aa2ac358c72642f4db11a1563546d8e32bc28c334a70d22646a8e30e73142acaf1b61627488d1f4354348991ba3a46d86f19a4582f4d31061c4438c716a164518b1116354719360d50ac228e71ba17c3f86f0da22c748db12e14e5e8ab28427c4d8c729416c638911621ac738dd146264374bd0ab29c36c9f1c65b85787310a22c5b8738dd28c4f86e93616e5095208936c588b70861a4458a91c61cc4d8b518e28c408c506d8564f8dd23c36c628970d639c6e8a30dd1aa4589b0991c63f8e918e1d252874952274b90db13e3144d95a1421ac378e914e27c2f8851c619a38cb713a18a3e8b10d326c5486990208a478a315a5d8df)
closed_59_1)

set_option maxHeartbeats 8000000 in
private theorem closed_59_3 : ClosedState 59 238 (0x400000000000000800000000000000, 0x400000000000000051080000000000000000000000000) :=
(br 101
(k 8 22 0x2c4c71be0643e8731b633831cb91b65788f0c71be1ac4789515a38c7f0c725c37c418d712e2bc6d91626418a6f8db0fa26c2e45913e25c911d217e688558e92dc2b4688bf1ae2d47497607a1fc4185912a23c4c8e90e634416a639762046a86395a14a2d4ab07398e5b93a16a224578730c513e20c749321ac2c84c90226c3788b1222ec3d84c89139c4b88f0fe6982f8491c61646d8971061ce2d44b9220e738c6d9161bc4d8c7020c8739c5c86b13e528204e72b42044c8d3274294bb11a37cc1)
closed_59_2)

set_option maxHeartbeats 8000000 in
private theorem closed_59_4 : ClosedState 59 238 (0x400000000000000800000000000000, 0x400000000000000051000000000000000000000000000) :=
(br 103
(k 7 25 0xe934c568c10a9182468549421a6448db0a918e368608a918e38c34c9f0da36c970d331434c7f10618e5589905f15631ca517e2dc284278810e62245e849132354718b718e2ac6e8bf18a428698c31ba2fc5b8c71aa20c739161d238c648d32743a4950b932c30c498610da1242d89d16e17c398831562fc648d31ce5d8d7)
closed_59_3)

set_option maxHeartbeats 8000000 in
private theorem closed_59_5 : ClosedState 59 238 (0x400000000000000800000000000000, 0x400000000000000050000000000000000000000000000) :=
(br 108
(k 7 22 0xdf19c4e86392e344608a31ba33c4585899a0de25c6e8cf1825386790613a5b8419320ce274678dd0dd22c4c8b71063343445c89f07a29c4087119a3746390e5f85f8cb08e0d45b85c91623c448a50c72544b8992ac25c5589b19a5d8668891561ec4184e8ab21c488559362546a8dd3241562c4490be22c5f8cf12e374649a61960d42386991e24c358b112e3245d89b172294548cd1aa5a8e7)
closed_59_4)

set_option maxHeartbeats 8000000 in
private theorem closed_59_6 : ClosedState 59 238 (0x200000000000000800000000000000, 0x4000000000000004302abe01800000000000000000000) :=
(br 92
(k 6 23 0x5b99236427c6d8610ca24c1c8ab146144648ad35c348578e713a4c8970de1a2458364d72d427cdf1ba16e5284789b3140ba24c4e9ae294a1)
(k 8 28 0x4983919a1ac5a98a264748651b62246f8c911a39c6e82b44586d2dc2dcdb1ba39c6f8c526c688648d11b61a2668dd1aa51835cc51ce36c468d11923f8568e71ba3243649b1a21b25190216e1bc2988316a3a4368c51aa4286d8cd2841926d8d118a4b86288d13620c738668c92042243c87b0de6b86489b1ce6d86a8d11923f8dd04298a36c6e942558738d71921aa5a86f92216a4c824cd51be314749121aa23439c498e92243646a98a37cb70ab0da37c418e91a2428668c51aa518628a31362342286f0ae2043588316a3246894a16e39c6f9b60c92dc5584998a17c738d721c3447385f14a37c6d8b7284234508a51b6344dd2cc0d5334b30db2d436c6a9562543d87f14639c6b8598d11ce36cc904e966364448451ba28c3f8ad12a2843a8db1d25b93e18a3444186890e1b65586a8d122c6e8648992941ae628c91a23f85d1121a24b86e8d127c3246b966364af))

set_option maxHeartbeats 8000000 in
private theorem closed_59_7 : ClosedState 59 238 (0x200000000000000800000000000000, 0x4000000000000004302abc01800000000000000000000) :=
(br 93
(k 7 18 0x1ae1923c84f88f192578db19a19a1a47386311e27c9d0de1be2b48306915e3644f8db1924082dc811b6508324750f2074668450de2dc398a11b639c4491a18a344970628e73546d8c91d2528748d518a15a3146895e2e44b8a51ce4d86b8e71be31437c6294a364b3)
closed_59_6)

set_option maxHeartbeats 8000000 in
private theorem closed_59_8 : ClosedState 59 238 (0x200000000000000800000000000000, 0x4000000000000004302ab801800000000000000000000) :=
(br 94
(k 8 23 0x36c688c50d11362ec7494a15e36c910db23439c950db1bc14c3487310624c5d8c50de4085d9420d12bc9d06d95e39c508e90ca2749906895e37c628e71266a82744195e24c738689763c8cd0c51ce344204af0c51e45c8628de2843449d2ac19225c288a51560e45c8752bc314df07536c6690a1423443589303618a518db14a32436c85156334b309b13236c358bb0f232426c630e72b42a87312615e324509be438518b33741bc4987497639c3387b09b2b4648a327c3546f8a3116264418951ba36cb5)
closed_59_7)

set_option maxHeartbeats 8000000 in
private theorem closed_59_9 : ClosedState 59 238 (0x200000000000000800000000000000, 0x4000000000000004302ab800800000000000000000000) :=
(br 84
(k 5 16 0x17639c6888719210c5a88b12a2944c8b70e718a37468966224488d7)
closed_59_8)

set_option maxHeartbeats 8000000 in
private theorem closed_59_10 : ClosedState 59 238 (0x200000000000000800000000000000, 0x4000000000000004302ab800000000000000000000000) :=
(br 83
(k 7 22 0xe92f45a86d10a364448811321d21845a86d1121aa4e881132364b31221b21e44c8dd0ea3a44696e0d63345b8730ca1844489b0621d44a8fe2a42f4749be0cd3546f9ce19a2546f8ab1a21265a8bd1523a46c93e1be3a4558890fe2d44c9720b22246c8791d225c5486a9662e43647f1be5d85b8e71be6d85e8df04e214218410ea2dc628dd19a3646a9461b618a354a313a21c6e8628d518436cb91b2224af)
closed_59_9)

set_option maxHeartbeats 8000000 in
private theorem closed_59_11 : ClosedState 59 238 (0x200000000000000800000000000000, 0x4000000000000004302ab000000000000000000000000) :=
(br 95
(k 8 25 0xc90b7192548590d92b46e8db05496e344ab0d90aa21c418750ca2ac738db1a24f86c8e716a2b4549321ce3444186b1ba36c5689915248822c689b239ca30d91ce538738a70d215c7b0e70ca37c548ad1b63247f0a73a42d4518dd08e18c378811321246d8ab1521ec3a49f15a0db39c538a91fc6497a1ba344518d70b73242647b099224950e717a36c6f8a90a72d45187515a3242cc8929436c528bd1921fc6892e1563344a8b71b612a36cbd0f61ae5186894a508324d11d235c344db1b2374af0db15a2a4398a10ea2545589f1ae39cbb)
closed_59_10)

set_option maxHeartbeats 8000000 in
private theorem closed_59_12 : ClosedState 59 238 (0x200000000000000800000000000000, 0x4000000000000004302aa000000000000000000000000) :=
(br 96
(k 7 22 0x6d89514a5089d1063a4738a91ba26c4985b8e713229451895204448d50d711a36c508e90fe24c4d8a927c3746d97a1b63746a8bd0de20c5289f102224af0cd0e727c5e89b0f22943f8a315e3a44c8b91525384985b9422d44286b9021aa418bd1b61b64c86694e1ae36caf1525986d89d1d2334538af1ce5f8df)
closed_59_11)

set_option maxHeartbeats 8000000 in
private theorem closed_59_13 : ClosedState 59 238 (0x200000000000000800000000000000, 0x4000000000000004302a8000000000000000000000000) :=
(br 97
(k 7 27 0x569aa2cc6c86c85d10a1a2508750f21aa5183f0de1a25f94a1b63646891a1b64c86c8db2d43647b0dd18a344970579a215c830570de2fc5686a942558364a517e0142f8890dd2cc2b4ab1062644b8db1be3f86f8b51aa3649f0529b66086a8871b62dc374a313e3043d94e1be548688db15a37cb91ce16625c688ad1ce18a6f88b0b31a22b4d524c15a578d917220c3d86a92e18c4485794224c364a51ce2a4bb)
closed_59_12)

set_option maxHeartbeats 8000000 in
private theorem closed_59_14 : ClosedState 59 238 (0x100000000000000800000000000000, 0x400000000000000603b38380000000000000000000000) :=
(br 89
(k 6 15 0xcd394378e318625c394328870de26c931aa19a26c3f8dd17e2447195e1ba314718629262bc4489113a608668c32842946a9461ca314a70dd18a708e7)
(k 8 21 0xc310a3544e8e506093622c6e8e533c334890ad156384628de19a2c4628dd1ca418738668a933c2f8678ab1844588918a3747b05e9ca1cc448e119e718106728cd33c6182c4951ba3e88915a19e1fc448370d22ac588dd3042244e8f6314af07199a1c6728a51ba438728e113a374578c323c1ca334548e312a2f44799e30ca10354e3394668e70e533c1ca6194a384588dd27c3142c45087b394708588a113a17caf0e118a2bc2184f3043946689919e418e307298a2c4678a11821343946b1c23f82c4af19e2f47092e39cbf0b113230c718d51ce33c910718e511a39ccf1aa374488718b11ba33c3e8e50de5f92617e3944d8dd0e530c448588e32bc4386194217e30ce71aa518718a51ce27c418ab18a15e3146e88d15624c2a88b15a2846a9ca384a7))

set_option maxHeartbeats 8000000 in
private theorem closed_59_15 : ClosedState 59 238 (0x100000000000000800000000000000, 0x400000000000000603b28380000000000000000000000) :=
(br 100
(k 5 13 0x728cd1322342bc6689b16215e4b8a30ae19e489660e52cc5e8e311621c6a8a324c16638ce529c738e1)
closed_59_14)

set_option maxHeartbeats 8000000 in
private theorem closed_59_16 : ClosedState 59 238 (0x100000000000000800000000000000, 0x400000000000000603b28280000000000000000000000) :=
(br 92
(k 4 9 0x5f8751462544f8c51c617e728e7)
closed_59_15)

set_option maxHeartbeats 8000000 in
private theorem closed_59_17 : ClosedState 59 238 (0x100000000000000800000000000000, 0x400000000000000601b28280000000000000000000000) :=
(br 109
(k 3 7 0x2f4318b11062cc4f897)
closed_59_16)

set_option maxHeartbeats 8000000 in
private theorem closed_59_18 : ClosedState 59 238 (0x100000000000000800000000000000, 0x400000000000000601b28080000000000000000000000) :=
(br 93
(k 7 24 0x21c738671ca3546189f0fa19a3946191e19a38c890610c91aa6192a24c528718890fa18c6688f12a508728f61c2294318e31423247f0649ca304a70e519a568678a5192384738a72cc6d833cc119a488608db1925c83e97e0e119e26c2e89317228c358a7304a9)
closed_59_17)

set_option maxHeartbeats 8000000 in
private theorem closed_59_19 : ClosedState 59 238 (0x100000000000000800000000000000, 0x400000000000000601b20080000000000000000000000) :=
(br 99
(k 8 30 0xb11ce0679426485f1822c43a8730b339c4487b23413a4586307a1cc711460de478234c325415a619761862bc738c10e72cc309561661aa2348b1c63247f1b61623542f8db1c63e8648649ce36c3a8690c628c5692e2fc668324af15a0b43e8cd0f636c1fcab1220c922c3d8b11222acb312e2fc7193211e1f46a8db156116358e31821ec4b8729061325f8a324c2446185695e1923f84518206a922648830ba1a43f895182224a10fa1425d8bf14638ca708319a33c71871126264538ab17619a5195208d33c6487d1ca2644b8951461ec5d8a91b629c2c46495a5c8e1)
closed_59_18)

set_option maxHeartbeats 8000000 in
private theorem closed_59_20 : ClosedState 59 238 (0x100000000000000800000000000000, 0x400000000000000601b00080000000000000000000000) :=
(br 101
(k 7 25 0x9517e23417e234a91924e86308a0c33944a863126324a50971923a8e11ba0be15c2c8e313224c7098a0a91567294e15e30c2e8391c2254678dd18a4186686f14a23c678668fe15cb31ce1320de14c5787f1c6548450c61a4458b314e384c70639ca438890c719e3944b8a70de1ec2f8af10e38c649761562643f88b18625c5389d1ce2ec6786910e374649360931761fc4b8e33349f1721ce2445c84517e588db)
closed_59_19)

set_option maxHeartbeats 8000000 in
private theorem closed_59_21 : ClosedState 59 238 (0x100000000000000800000000000000, 0x400000000000000601b00000000000000000000000000) :=
(br 91
(k 7 28 0xe711a14a23c218891c232c224c5166374cd1b638c31c3f86695621c3a8a507d14a384a31b65d8c309510628c2d8c315e2ec718cf244132638bb0be28c718cf18a3749304883d132184618e131ca10cd04621c3e85d062104388610421d44c8bb1c6384498bd0cd20c6e85e946284619520cb1762bc6e89b3349f0af19e27430c6b0fa24c518db1c2588548cf17a384bf08f07e1f4718531065c8a7)
closed_59_20)

set_option maxHeartbeats 8000000 in
private theorem closed_59_22 : ClosedState 59 238 (0x100000000000000800000000000000, 0x400000000000000601a00000000000000000000000000) :=
(br 104
(k 7 22 0x728d51c233c648bd14e19a384bb0cf1ec14a4f8cf1923e829cbb12a384398c328449830ce519a45853952224478728bb1aa324679221ca324538d528c0b332c5e99a5b8156528b711215c3c8871662845d8e118a6697e07518a1ecab13a738e3)
closed_59_21)

set_option maxHeartbeats 8000000 in
private theorem closed_59_23 : ClosedState 59 238 (0x100000000000000800000000000000, 0x400000000000000601800000000000000000000000000) :=
(br 105
(k 7 26 0x5d9aa0fc418a316e3846683e8cd24c354a70be1fc6d8cf0e12845884c8cb16217c458c72e4334c107d15e33c9117e1523544586f0e217c678531b62443485b0fe304588bf1363846691a0fa1ec4488711a2e42a8578fe334418c117e6283c88719e1d45f8538911322c46a87f1562bc1d91a284658e119a4281d4739822ac4c86507e1fc518b119623c4b8db1862dc7093e18a688e5)
closed_59_22)

set_option maxHeartbeats 8000000 in
private theorem closed_59_24 : ClosedState 59 238 (0x80200000000000800000000000000, 0x400000000000000740c80000000000000000000000000) :=
(br 97
(k 5 21 0x284a32f44a8c10be0544984d0a222c258ab0ce20c5d8a910e2dc648a7)
(k 8 28 0x6688906e12c408790be5e8cb1c61b6648648cb1c64f8448e30b22dc38c9f18e36ca30bd1b613c6384b0be378648b51962646d8b909617c7b0db1a22e46692603f97a2d4719462549b07f13224c4d8db11232c91028c7512227cbd1c624c6d8c91a22e4970649960fc6084b12e24423c931321bc5e8b912a548224bd11e17a4b82d07e2ac4086d93e17c658651c6598658a90f21c46686f05615c4d86092e24c6d8b91665d82ecbd19a6f85e8bb07e1943887b12618c658db1a2176598c91c64184d8cb1662ec3d85f1c62ac4b8a914224c258df19a4584787b1722ec418810bb2cc4b85f19219a3a86f9161b6488c70b924c5491a1922a44b83b1220cc6d88d1be1be3346494222c6885d8cd1a23586f96619a324a31361965594e0b51921ac8f0b212c2a45f10233428c6693616a3049f09f1b6334ab0e320c468df0cb1c65d8688cd22c87))

set_option maxHeartbeats 8000000 in
private theorem closed_59_25 : ClosedState 59 238 (0x80200000000000800000000000000, 0x400000000000000740c00000000000000000000000000) :=
(br 103
(k 0 0 0x0)
closed_59_24)

set_option maxHeartbeats 8000000 in
private theorem closed_59_26 : ClosedState 59 238 (0x80200000000000800000000000000, 0x400000000000000700c00000000000000000000000000) :=
(br 114
(k 0 0 0x0)
closed_59_25)

set_option maxHeartbeats 8000000 in
private theorem closed_59_27 : ClosedState 59 238 (0x80000000000000800000000000000, 0x400000000000000700fd03a0280002000000000000000) :=
(br 83
(k 6 16 0x1960f26f8658dd0fe30c5e86117e20c6f9821b62943987f1ba37c5f92227412e658c3122374a912a12a20c4988b156448e3)
(k 8 24 0x5a8a90c72c43c8ad1ba498638df17e394394a90be384384870f2458708730c61e45887d2541d4318950f23747091e10e4c85a87d1ba2c4448729321ac708fe658a117a0a532c5a86f09d1422a4438810e2638e11ba71839458996314448e30de37c2b4c71420c715a2843998237c5f8c523c394548e317e1d44c8df21c709861ca2a46f8e112a1cc7187198e374508b117a0e32c4708e530c9706299609732c709ca1c4508bd0cb0e2384c70e137c1ca498c71be22c9d0cb18e718718bd12a08cbf20c1fc4a8bd1122644188d0c71ba32c8b12e21c719b61c218e1f46e8a117e30c709ca0c71ca658e11b65a82b49314a174368dd07523c3748b1423142c4650e12f4c10b103a0dc568930a21b4358e125c4c8e32ac186628e518e27470832cc718a558e304c99636c7196a2f49b))

set_option maxHeartbeats 8000000 in
private theorem closed_59_28 : ClosedState 59 238 (0x80000000000000800000000000000, 0x400000000000000700fd03a0280000000000000000000) :=
(br 61
(k 7 22 0x1f4478c31c21ac608df0ba284384608810ce5f8bd10e18c18e618cb0d62d45906f98a3945089d20c394990c508e1644a88f0c621c6e9221c24d85489710226c468a11ba2f47086b16a264ab08b12e254e306510e2741583114a26c308c11562547194e1be29cdb)
closed_59_27)

set_option maxHeartbeats 8000000 in
private theorem closed_59_29 : ClosedState 59 238 (0x80000000000000800000000000000, 0x400000000000000700fd03a0080000000000000000000) :=
(br 81
(k 7 19 0x658ad1161cc4789b1ba1422fc7098e1421266388711e244a90c31522fc4e97a07d3045e8a513632c6e9c61322f42a45e98238c508fe1ba1744d88f15a2f4970394bd1ba4d8931be38c659b617a38c7084c8bd142608bf20c17a30c709ba37c6589b12236c7194e1be4486387b0ca284618728c61745e8608e125c6d88913238cab0df15a36cb5)
closed_59_28)

set_option maxHeartbeats 8000000 in
private theorem closed_59_30 : ClosedState 59 238 (0x80000000000000800000000000000, 0x400000000000000700fd0380080000000000000000000) :=
(br 89
(k 7 28 0x2682908b18e2f8670e51ec398210aa1be1b4288551bc3583086d21c2e86e9422044889904c9ca37c468810ca3746396a1ca24c4c8a11ba5f82a4589961bc398551c22fc9d0588c337cc50df1ca3745a8912f42c44386d1c222c398270932ac4b85d132314328bf17a284830b51322744086b1421741486f10e2f4619121ba2f4db0619be2b4708931422746e8c71322d49b1c617a36c2a470996244449461962a44e8db146224488ab1c6314a7)
closed_59_29)

set_option maxHeartbeats 8000000 in
private theorem closed_59_31 : ClosedState 59 238 (0x80000000000000800000000000000, 0x400000000000000700fd0280080000000000000000000) :=
(br 92
(k 6 18 0x30c258b50ea24c468cb14a31437c7b13625428cdb0e52c428c6589d12a4b86f94e0bd37c728c30e525c4e96613a2fce3)
closed_59_30)

set_option maxHeartbeats 8000000 in
private theorem closed_59_32 : ClosedState 59 238 (0x80000000000000800000000000000, 0x400000000000000700fd0080080000000000000000000) :=
(br 93
(k 7 25 0x5c8e11b66f89d1960cb14cb10cb0d60a46d8b321c32ca51260a52fc3185f0521744489d0fa194488a31c62c438c7b1422f46f98218237c638e330c37c658b11b62e45187514e1be314bd1c61be2c4529863f86087d0fe194488a118e38c588db25c24c588971861f45e93618624c2392a18a2344a8b11c636cab)
closed_59_31)

set_option maxHeartbeats 8000000 in
private theorem closed_59_33 : ClosedState 59 238 (0x80000000000000800000000000000, 0x400000000000000700fd0080000000000000000000000) :=
(br 79
(k 6 21 0x6f9962545e8728438ea1ac3687f0e612e198790b21524c88f17a2d4508df30432c4c88d136558608dd16a2f44e87d11a284628990b22ccbf0e536c1ba37c6d8ea518e3)
closed_59_32)

set_option maxHeartbeats 8000000 in
private theorem closed_59_34 : ClosedState 59 238 (0x80000000000000800000000000000, 0x400000000000000700fd0000000000000000000000000) :=
(br 91
(k 7 18 0xc736c588e319638436cb507083931c5e8bf1b64585918612a29c6e8bf17220c2c8bd13e2844e8911be6086f8e10b92cc6d89f0c10e6498c30df2d4a30448e1146638c30e13042f47b0e124c6d97617629c5689517e2cc658db1c655899)
closed_59_33)

set_option maxHeartbeats 8000000 in
private theorem closed_59_35 : ClosedState 59 238 (0x80000000000000800000000000000, 0x400000000000000700fc0000000000000000000000000) :=
(br 100
(k 6 22 0xce16e19c288911ba14c388bd1c64585694a2545f8479261ba2b49b08b25c708388c30c22a43e8910f21542989712a2845c89f10220c6e86198e2c4e50e518e22c588a51363845e89f1c62dc5196a0c32b4db)
closed_59_34)

set_option maxHeartbeats 8000000 in
private theorem closed_59_36 : ClosedState 59 238 (0x80000000000000800000000000000, 0x400000000000000700f80000000000000000000000000) :=
(br 102
(k 7 26 0x25c18c5e8a112a1543a95621c6386083708e182558c70548da4b92615631c6b02d49332c5e8a60c7136274629963982ac588c70de6591a0ab136658951422d4378bd27c1222643786b16a23c4f85932c7b0933746482c4cb0ea2344e89f07a21c4d8910de3741186b17a2846494e1962c44f87f11a29c6e906156304b70c722431c4e86b16a2245389f10e5182849d18229c2c4890fe3145a9761526f8e3)
closed_59_35)

set_option maxHeartbeats 8000000 in
private theorem closed_59_37 : ClosedState 59 238 (0x40000000000000800000000000000, 0x4000000000000007805f8200000000000000000000000) :=
(br 97
(k 7 27 0x35c7185e8ad0c21ac549661644d86d8d72d417a609c20ad17238c9320c2f4751b21721ae418bd0d63848507193e1442f86b95220c308d910a3846f0db1024687198a1063643e87311a45837c7196a2a4418c515a2047b0831361825c88b18a1ec6c8db25c1726f97e1be2646d88d12e1043788318a364af0419822b4468bf2941c6608ad2541bc5e8a50b914a5f84d8db1ae4b8af18a518568db1c63045489111a3145f94e0c1364578a51ae38cab)
(k 8 24 0x6d9ae14c37c9f0df1f454836cbd13a254528d91fc1824f8910f629436cbd1621ae5489d2845686f9c218237c548ad18a398628629b614c708b91be1be314ad13a35ca30e30a32f44087b1c23646295e1ae1ae6086115e1b66f8b513a364568e121c36c528991ba2b45a8e115e37c6b9060e11ba6d836cb91c6628d915235c8b0c113a294548831b23146f91a1c23042589d17220c548b51be4986294e14a29c4d8e115e38c6b9561723743086d96a22c2c8d90c11be3e86e8f62bc528578d928c37cad1c216a4385c95220c4286b93a29c37c8d156598608bd11637c37c6097229437c6e926274468911b202d88f304dd14a3846b9561ba418314539c22f4718dd27c13e608a51622f4458df2ccbf))

set_option maxHeartbeats 8000000 in
private theorem closed_59_38 : ClosedState 59 238 (0x40000000000000800000000000000, 0x4000000000000007805f8000000000000000000000000) :=
(br 93
(k 7 22 0x478e309b2f4578750fa2944587b12a18a2bcab06297a4b8294df1822b4830ab15e2046f88f12a4685e93a1ae26c5e86f94a508508a516236cb50c11b638c5a8df29c35c5a8b91be2345297e0c12f4578850c12ac5f8a11b62749f0df1621844588d14a3845f9661c230c398791be2fc5088b12e1c25589d17225493)
closed_59_37)

set_option maxHeartbeats 8000000 in
private theorem closed_59_39 : ClosedState 59 238 (0x40000000000000800000000000000, 0x4000000000000007805e8000000000000000000000000) :=
(br 100
(k 6 20 0x2fca117222c5485715e1cc598dd16217e30c4088d0be25c398619162443c87512620c20cdd37c2844687b15e2cc990c31324a86f8711662647091e0a12fc5c8dd2ac154e3)
closed_59_38)

set_option maxHeartbeats 8000000 in
private theorem closed_59_40 : ClosedState 59 238 (0x40000000000000800000000000000, 0x4000000000000007801e8000000000000000000000000) :=
(br 106
(k 8 29 0x1b61743686b11a29c5a87509a184588570b92ec2848314a3844e80f4538e12845e8510a120c1725094a2ec4e93e1761b44e8bd11a2445886f14e384850e31761ac3a89911a1bcc90c9059162324a11ec1d47187109e1bc5889d0f6294488610a63846492a1922c4308691c22d435c5d92614e3990e1c62f45a8e123c2e45a8bd1925786d8c117627c5789d12a234304a11c25586d8b91322443f8af1c25682e49315e284588589561ec4385c90a1c636c8f1c2458d9)
closed_59_39)

set_option maxHeartbeats 8000000 in
private theorem closed_59_41 : ClosedState 59 238 (0x40000000000000800000000000000, 0x4000000000000007801e0000000000000000000000000) :=
(br 99
(k 6 17 0xdb0b91b63749b0a62c46486494e2ac26c538b30bd3245c89d11e498bf04d98235436cab09d24c5688f1923f8568d71ba0de6091a1622345d8a51924a86a8ad1b64c8718c90ad2bc2349317a618e1)
closed_59_40)

set_option maxHeartbeats 8000000 in
private theorem closed_59_42 : ClosedState 59 238 (0x40000000000000800000000000000, 0x4000000000000007801c0000000000000000000000000) :=
(br 101
(k 7 24 0x2f8d51b635c30c6d9821b63c8398d916a2043d8570a620c6b8ab2b42b43a88b0d21244188d0e631436cb52642ac718df1ae498718ab1be354529461aa25c3a89318a2646b8ab2541822945598635ca90c315a37c4686312a3f86188d12a1ac2f8df3242a44a89116a324468a314a4782d42b9861f42685d0ea364528c90ad2ac479661925d86f8810e22a44c8c514a4e86b8ab31c1566489d12e2942686b0ea2ec608b518e37cbf)
closed_59_41)

set_option maxHeartbeats 8000000 in
private theorem closed_59_43 : ClosedState 59 238 (0x40000000000000800000000000000, 0x400000000000000780180000000000000000000000000) :=
(br 102
(k 6 16 0x1b62b41644695615a2ac7d1ba19636cb30c1196196559261962647f15218e32c951c23241ba608cb12a5f86493e196628e3)
closed_59_42)

set_option maxHeartbeats 8000000 in
private theorem closed_59_44 : ClosedState 59 238 (0x40000000000000800000000000000, 0x400000000000000780100000000000000000000000000) :=
(br 103
(k 7 20 0x334588d91ba37c2acad18e26415632c6b8cd2a44c8d92cc1aa588d91324184c8d918232c6b9260cd1ae548d91ba37c4c93a1822acbb09d176234638cd1626484d8991622b4608bb25c35c6c8df1924f86a8dd28432c2786b09a24c4f8a11761ec598cd1ba5f82aca918235c5688d1361ac4c88710627c5d9860c61ac478cb15e1564185791a2fc2a4c313e274c5)
closed_59_43)

set_option maxHeartbeats 8000000 in
private theorem closed_59_45 : ClosedState 59 238 (0x20000000000000800000000000000, 0x4000000000000007c2039300000000000000000000000) :=
(br 83
(k 6 15 0x1c22c4374bf14a1be354b51560ab2d4d10cf0e61b42c8dd0e128c4e87d1aa5b8698dd1aa3f8678d52cc33ca90dd1a21b25987d1563543f8a91364f8c3)
(k 8 26 0x1aa498bf0d51ba30cdf06e8632dc3a8cf10e1ba2f49f1c2204508c30df2fcaf0698c337c374bf20c34c2444c9be1462dc2e9062846190a0cf34c6f8bd18617a5f8fe1aa344970d312e204499622ac34c6a86a95e34437c910a11fc37c6a90a1322c46892e2ac374932cc0fa518d5166344c50c50de2cc1acbf10e34c428830ea3546e8e10dd2ac13a23c3886f1065b8d31be374b112a6c8374bf19e35c348d11362f42544c88519e0f45705f946628d506b946354ab0bf19e2ac708dd1fc37c6c8d11c2354589061aa6186c95e458374d91be25c5f8b1186528518df17a1464589114a19e5986f96e30c6c8d72a428c364558dd2dc1ba5f8c5204688750b720c3646989518a264731360bf3647f12e08f34c6c8bf2bc528699420dd11e5b8a50fe25c4c90a244364a906e946598bd1861a228c418a517e264df0b7354b5))

set_option maxHeartbeats 8000000 in
private theorem closed_59_46 : ClosedState 59 238 (0x20000000000000800000000000000, 0x4000000000000007c2039200000000000000000000000) :=
(br 92
(k 6 22 0x15e354910af2144186994229c3d8ab0af1562c42c88314e3445f92e1ae27c488971aa3985f8df0ba022358dd1fc528344df1a64e82fc6e8d51066f8d322c4d84b8a113e618c50c31a63146b9522544986f8d5106254b5)
closed_59_45)

set_option maxHeartbeats 8000000 in
private theorem closed_59_47 : ClosedState 59 238 (0x20000000000000800000000000000, 0x4000000000000007c2038200000000000000000000000) :=
(br 96
(k 7 29 0xc51c2498d90438fa1c42889b0c61ac328911a6254b71aa1d40a53144a97e418698b50fa5383499e19e3844190a19e4b8136628cf24c7f0cf2bc0952dcb519e1943488718a1d44d8a312e2bc8f1660d51063842e8872bc4987f19e6186a8c50f62fc378d313a33ca10752a41aa3787f15e2fcb902ccc32bc5b89d1621ec518a119e5e8df)
closed_59_46)

set_option maxHeartbeats 8000000 in
private theorem closed_59_48 : ClosedState 59 238 (0x20000000000000800000000000000, 0x4000000000000007c0038200000000000000000000000) :=
(br 109
(k 4 10 0x618d50de23c598830fe3646b8dd)
closed_59_47)

set_option maxHeartbeats 8000000 in
private theorem closed_59_49 : ClosedState 59 238 (0x20000000000000800000000000000, 0x4000000000000007c0038000000000000000000000000) :=
(br 93
(k 6 18 0x8f13a6a86f1c22246f8a10df1721bc538c530c34c6f93e1aa5586a89d12a304364c51061aa2d47f12230c4f8df2dc2dc7089b0ce3542e88f16a1fc4e8a31422cc5589f18a5e8db)
closed_59_48)

set_option maxHeartbeats 8000000 in
private theorem closed_59_50 : ClosedState 59 238 (0x20000000000000800000000000000, 0x4000000000000007c0030000000000000000000000000) :=
(br 99
(k 6 16 0x578d71b23441a2528c31ae508518d91a22e4930b90d630c6d96a2ec3445093a20c264a916e17e37c388a307114a24c4e9421425d97a33c698e1)
closed_59_49)

set_option maxHeartbeats 8000000 in
private theorem closed_59_51 : ClosedState 59 238 (0x20000000000000800000000000000, 0x4000000000000007c0020000000000000000000000000) :=
(br 100
(k 7 22 0x5896e2ac6e9b223c508b91762fc6d8698d929c688c319e1a234c348b91ae6386a94a18e34c618a51ae54829cd91a62444189517619c428a30ea23c238c318e2e46d96a18e5e86b8bf14e4b81ba329b234c638891a229c8b)
closed_59_50)

set_option maxHeartbeats 8000000 in
private theorem closed_59_52 : ClosedState 59 238 (0x20000000000000800000000000000, 0x4000000000000007c0000000000000000000000000000) :=
(br 101
(k 7 23 0x3641be4389b0a22ac791262e44a86c8dd1622fc528c31be4883646f90e26c3e8511cc678648fe1722ac698d119233c970a508e1c46d8ab0fe2544d8d11aa518588af1861446a8671b61aa5c8cf0fe20c8b0c923c4c86795214a37cc10439a622c3389516220c608b711e33c618dd3143245f8df2ec344c7)
closed_59_51)

set_option maxHeartbeats 8000000 in
private theorem closed_59_53 : ClosedState 59 238 (0x10000000000000800000000000000, 0x4000000000000007e0012e80000000000000000000000) :=
(br 89
(k 6 16 0x7516234c50881156344548dd0d9152438528d310e22c4d8d92bc37c698db1ba3449704199e36c508d51623746994e0d534c6d96a31437cc1)
(k 8 30 0x568cd32c1ae6c94615a6d83049713e35c750cb1561342f8671ba294518db1aa3d8930ad1b235c9b0971ae3046e90619a43835cd919e4582b4658790ce08c428a50f62344484f33c2086b10628c4f8871ba35ca91a2146698df0388d737c1b6658cf0462344499a196518468d720c344d30cd1a66e88f06f15627c6e8d11ae4d836ccd1a63f84489b3046c95e0cf364498678d734c4188910a1ba578a51b637cb104e8d31a237c338a93346a86f96224c4a8d728437c688d50cd12a498a90d925c528dd15636cb50658a31aa1b44485125c3487d0a50ca25c6793e3446e8518d71b25786d8fe28415e678d726c25c678cd12a36c8b06c94a498668d712a354b110e14636cb531437c668629b219a2b4518d532c49837c658a31021bcad0f20845888314224c6e9521966986293e1a65a85888b1ba3545a8db2aca7))

set_option maxHeartbeats 8000000 in
private theorem closed_59_54 : ClosedState 59 238 (0x10000000000000800000000000000, 0x4000000000000007e0012e00000000000000000000000) :=
(br 91
(k 7 16 0x32c4c887146196698d70cd15235c5587106299a4095e1b65a8628af0f2294558571aa60834cdb19e3042186d1ba2d48f08111e2946a8691b64f8374d328413c4587f1aa27c6588714623c588b51ae498668751ba3544f8a718a1a49b0a70721b45189b0f222c4f8b114234c6b9be1be34c6a8c1156314b3)
closed_59_53)

set_option maxHeartbeats 8000000 in
private theorem closed_59_55 : ClosedState 59 238 (0x10000000000000800000000000000, 0x4000000000000007e0002e00000000000000000000000) :=
(br 100
(k 6 25 0x3643646f8811b65680a21cccf19a24c4a94e28c528ab08e35ca90d920c42837ca913e2ac6d9421b61cc1c8a110a28c4f85f26c37c8b0cd2346984e8a515636c6996a16a4785a8a31ae34c4589f11e5b8698b716a598dd)
closed_59_54)

set_option maxHeartbeats 8000000 in
private theorem closed_59_56 : ClosedState 59 238 (0x10000000000000800000000000000, 0x4000000000000007e0002c00000000000000000000000) :=
(br 93
(k 7 22 0x548de0ad1bc6591a1f4196678a31522cc8108f1520ea4487d13617c458a316632c871620e435c6f9260c133c578b31b237c6594a18225c6593e06c99a568d72ac32c669921be5a84d88b1a63041d8d70ad23c5587116a28c2d49313e5b86c87914626c458d11ae21c4987d16e10a5a84d93e6286f8d319217c448b7156334a7)
closed_59_55)

set_option maxHeartbeats 8000000 in
private theorem closed_59_57 : ClosedState 59 238 (0x10000000000000800000000000000, 0x4000000000000007e0002800000000000000000000000) :=
(br 94
(k 6 19 0x15e27c3546f9663344d86f14a2a4538830bb21456825c598ad0de344df2842ec668c11361c4578ad1aa5b8dd0cd2ac27c5b92a16e6d8c5)
closed_59_56)

set_option maxHeartbeats 8000000 in
private theorem closed_59_58 : ClosedState 59 238 (0x10000000000000800000000000000, 0x4000000000000007e0002000000000000000000000000) :=
(br 95
(k 8 21 0x658a11462ec388390e6204344518df142378ab0cd1a637c5a94e1be6d833c890de1d44088b15635c5a8db21c36c688df14e1b65a9261a6304498b52c40c12d46b926284658ad1b64f8668791422a43288115a2d451834cb51464f8751b637cb709305a194568a116a344578a316236cc50ad0d32dc2aca913e15a4b8c52f42ec498991461c42f8cf0da35c6d8d10892545089f324304628628ad14236cb50ad1425786f8d317a4b8a30df16a548d1156324b3)
closed_59_57)

set_option maxHeartbeats 8000000 in
private theorem closed_59_59 : ClosedState 59 238 (0x10000000000000800000000000000, 0x4000000000000007e0000000000000000000000000000) :=
(br 97
(k 6 16 0xb1364598bf1a2284578b71921b234c588db2d42dcbb15a0cf26c2d8ab146114278810fa2b4578cb0ad2cc2ec6b92e6086089b0972cc438a718a36cbd)
closed_59_58)

set_option maxHeartbeats 8000000 in
private theorem closed_59_60 : ClosedState 59 238 (0x8000000000000800000000000000, 0x4000000000000007f0a02e80000000000000000000000) :=
(br 99
(k 6 17 0x9d11a374364528470fa234418dd2b4598cb09719a5188f1620b1274b50c92e4364658d11b64382c4c91662e4a1)
(k 8 27 0x1963744089f1061b627c3888111e2246a86a9a228c6e8c51b2578374c91062bc3c85f10e1925387d1462446695208533c4e86f1ba21c2388910206c99e2246e9924687d0ae0aa2746e8d124c488c50cd18a5183649b0721bc2b89114e13c428a308e1f42d88d0c62bc408dd2944595a1ba1343246e93e1cc578a910a25c2f88911a1c42a4870cd22c1185111e3144c86c95a588658a91122bc6c86712225c4c81963c897334db0cd28c374830af3543346789912e2bc6c8d51b65396604992e3546687918a21c449b61ec688a913a1a2354a30a91ba538538dd1525994214e2946a8628b311220c478d519e2b4549ba284428d112e3247f06894613e3987f14e17c358d5068992498c51422cc4189915a36cb50cb0c60dd2c44f9661cc354a310214627ca509f1a232c6489920c1ba2c4d91963f8678d5192344324a329c2c4658c90ca438679521062646795a1aa5a86a8c9284b9))

set_option maxHeartbeats 8000000 in
private theorem closed_59_61 : ClosedState 59 238 (0x8000000000000800000000000000, 0x4000000000000007f0a02e00000000000000000000000) :=
(br 91
(k 6 16 0xa719a27cd11662c414a3c9b61fc488a90d11926c85889f0fa1d4548c51b236c5288d2bc146688b912229c5487d1121fc4f8a516636ca10db2d43446c8c90a933c93)
closed_59_60)

set_option maxHeartbeats 8000000 in
private theorem closed_59_62 : ClosedState 59 238 (0x8000000000000800000000000000, 0x4000000000000007f0a00e00000000000000000000000) :=
(br 97
(k 7 19 0x2c42c49b03a2d41622287924426c8309b21c2b8408c71b6354a30c52b43145893206d96628cc51ba364648ad24c162628790e613c6a8b50ae244468c715a2cca10db1ba3245c8d927c1663c8b511a31c648dd1061924996e1b6364af0b317227c4c897162284518d916e0ec2b8c92a42b4cf)
closed_59_61)

set_option maxHeartbeats 8000000 in
private theorem closed_59_63 : ClosedState 59 238 (0x8000000000000800000000000000, 0x4000000000000007f0800e00000000000000000000000) :=
(br 105
(k 6 23 0x19a354288630d6204619623741963746a98a4886d90e196458cf11e324688618c91a233cb90dd1a24686e8c51a2508508cd1924c85786a8b93246686d9461a44f88313632c6894e24c224598c30ea374b7)
closed_59_62)

set_option maxHeartbeats 8000000 in
private theorem closed_59_64 : ClosedState 59 238 (0x8000000000000800000000000000, 0x4000000000000007f0000e00000000000000000000000) :=
(br 107
(k 6 16 0x2cc568d118e2341925b93a19230c599422641b4418991a6428cb1121a632c648731a24f8d511e0d93245b95e192344b5)
closed_59_63)

set_option maxHeartbeats 8000000 in
private theorem closed_59_65 : ClosedState 59 238 (0x8000000000000800000000000000, 0x4000000000000007f0000c00000000000000000000000) :=
(br 93
(k 6 18 0x1723146988d2bc3f89119631c528619262cc3144086b18631c5c87d1622cca115a1aa6b85788515220c568cb0ea2cca70cb1ae194508db1625a8a3)
closed_59_64)

set_option maxHeartbeats 8000000 in
private theorem closed_59_66 : ClosedState 59 238 (0x8000000000000800000000000000, 0x4000000000000007f0000800000000000000000000000) :=
(br 94
(k 8 27 0xc512233c418c30d124c5d8488d712633c5d9661a23a85d8d30d21bc4c86b0f21c42b8d51862cc5c8870e6508648971a22e4ad0b90b330c3a8c91fc3244b87b04a174178830ea2cc358bb1aa51825c629720ac3f8af1461cc354810ce1ec358710c3284438ad11a2745d9620f22741d88f0ce14c358b11223246b9521ae274628b91a61a62e4a10d128c5996e17228c588891aa638588d13341925c8cf1263346a8b31622eca70c316620c548b11765a85d8a70ae2bc5483b16a334a5)
closed_59_65)

set_option maxHeartbeats 8000000 in
private theorem closed_59_67 : ClosedState 59 238 (0x8000000000000800000000000000, 0x4000000000000007f0000000000000000000000000000) :=
(br 95
(k 7 18 0x31c21c398832f45a8d91622ec69814e458af2e42f87516a34c668d71ec628b304487304e18c3d99223c5a8b31962ec6992619232c548b318a5284e8d90c61d43587d0e6294598b118a35cb70c90b123c3f862926244658d3166344db05e9721cc1143e8c925c314a307324cc3)
closed_59_66)

set_option maxHeartbeats 8000000 in
private theorem closed_59_68 : ClosedState 59 238 (0x800000000000000, 0x4000000000000007f0000000000000000000000000000) :=
(br 111
closed_59_67
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed_59 : ClosedState 59 238 (0x800000000000000, 0x400000000000000000000000000000000000000000000) :=
(br 118
(br 114
(k 8 32 0x638a5172458490be174368d50e63243245790a1964e830cb51923f8b11b233c26c7089908e35c678d90d61fc8d0d519e3246c8e113a4185a8c317231c588e11b2498618810b62944a8af13e32c358cf2ec33c5d8af1c2344970d51962344189b1ae2c4638bb1c25586f8cb13622c7089d1261925d86792e172558fa1a23545a8e113233c5c8ab28432cbf0d917e2e44d88515e1a22e47f1be1c22acb11521724c8d528c32c558a31b22d45c8e11be6086f8cb17e2ac5c8708fe2346798a1aa3046389910e2c45f8df15a27c37c638d124c618d929c24ccd0cd18a26c608d718e28cbd)
(br 112
(k 8 31 0x196608cd0d21cc548d910e22c364951463445f85d8d12ac2fc6689b16e1b22eca91a232c5190a19a2ec4289314619c6888723c2dc668bf22428c568cf0d622c368cd1522fc6892e36c3144f8ab0da2ec528a906d1761948310e19a2ec5491a1524d8d92bc3345d86d12619c348a90fa28c4386f1b233c4a85d95a2c49d0a30db3344a8931b212e294629762a4810d908e3446687488919e2b8691262c46d8cb12a2fc458608cf3147f0d915a17e5489b0bf22c4189f1a26486c8cf13e2c4578e91b6538a10d914a304558951b65a81bc508b510229c4e84f12e668b115a3146497a374618d7)
closed_59_5))
(br 117
(br 113
(k 7 21 0xb71861fc598bf14e17e5289718e3446f8608df2d42fc5982f10e37c688a715e34c6b88511e5186c8871461be428a91a633c6b92218a35c578d91a22d4488a90c51825b8972540af2dcd714a2d44b8a718e37cb905b98a254bb0df17e1e433c9918e18e33ca1172146428a90b91fc344b31562ec708c52f42e46b8d917a4f826c6388917e254b70da1d4528bd1a2648cb)
(br 112
(k 8 21 0xaf1be28c6c8548d919a5686a8dd15a5b84f8d50ca1346f8a31ba3d8c90d919e15c33caf0cd2ac870cf23c2bc6c94a19a29c438491be3242747b11e2944b8a31b2498518c92cc2cc6e96a15a5e8196668a92546f8b515a2cc5e97e17e33c5b8b51661665289914637ca106312a1a44b8a709528c498d517a2cc354518ad12a438b51b26282dcc519218a2b4891b224c678a917e33432c9d1565d8628b317e2146c8c119e16632c8d0cf2843d8a713234cc3)
(br 105
(k 7 25 0x3046a8e929c6e8d117a20c2345e9521aa408a10831aa29c990db17a1146e8d11862dc8506f0fe374678bd142488374bd1aa29ca309921c29c6a88705e30c2e4c710218a688891422dcaf0638dd2346a91e06d97a518c119e3a46a8c50b61e46385490e4d86d87f16e224538c515631c6a96618a6b85b8af1462244a8a71a21ec438971863a46b93e1322a4608d710a29c6797e1ba354cb0b717a264658d51ae36cc9)
(br 103
(k 8 41 0x1a25e8630e91320fc3986710618c328c1234208690609b63a4a513a1b4408470ba1d236c6892e1fc548c50e91824a85399a15e448314af35c35c748a919a224b70a719a20cab0d11ae5d8688df18a35c4e8539161445586316e2a45d86d19a3d8748db0528a913a7497a1fc6b8bb2fc17236c5d96e6c8e709b07e224608bd0f62ac2ac348cd0ca5b8d924c254428c50bf2945b89715e39ca10df03d182538ab1022546687f1423646b93e16e0b9284450f235c35cc11561ec4d89f1be24c7385c98a4782f4bf0ba254348db19a18c5b8470bd13a3347b11237c2f45f8be1be4f8749362ec2f44c9061b46c8d70c117a4985f8c11ae27c6f8bb23c3445e89f15e334498831b6508e721c3a4608510f6224408991be2a46c88717e39c629860db1365c8e71a22ec558a931c3645c85c89b0c229c6089f0f24e8c31be39ccb)
(br 101
(k 8 27 0x3293e364268e72dc6e86c95e1b22ec6b87f2242c8df1161123646e8af1d25382249d08e3643349110e37cb318e08913622c3c873106324738d718e0695a1763642746c96626c378a71be408748d71ce548568a91b23a45789f0c21fc6f92e15237c6e8e71ae29c374b318e5a82d46c8871ba5b8bb1ce3242c86f0c922c4b8af1be31cbf0a916a1b42284d1be35c738c709f19239c6c96625c57881176478748bf10e23c3789b1023344a8a718e2dc990d91ba354569860e7324618dd15a1cc668831aa5184e8df1922ec3788912e364568a3136192458b5186264b903188f10e264619ce2d4598df1ae374c1)
(br 99
(k 8 21 0x738e91861a44c84a86b16a30c448e71ba508339221921d4448bf12a36c6b8dd116578738df14217c6e8831ae5987385b10a2bc6e88708a2544c8e91b65b84581907212c3d88716a1a45b8c30c92cc6d94a17e3243787b1b635c284e90d22cc8f08711e13c3d85d12e1fc6d8d712a3a43546e96e49836cc91aa374598ab1ae2044c8af0af2349b0d70de1ec3689b14a37c6888912637461972116254258870ae1ac3d869126284578ab1aa3745a97a1aa3a437c749261d2618b329c1be498bd16e2846b8b31ce5d8a9)
closed_59_13))))))
(br 116
(br 108
(k 8 26 0x2e46d8c509d08a22c6d8b92ac32c6290a1bc688374c31b6518c10d71463045889713618a428d51b63949f0d515636c47893182344a509d14a24c6d8d521c3546b8c1224568589321ae5486b8c118a34c6a8db20c354568b91ae28c4198e0be22c3d8491362e46d88915a31c374a9146304a70c51060b46886510e35c538c71865985c89d10e1f46b8571263444d8c71a65b830c4a8d3354538c72ec1944989915a3545986285f1321f46a89315a4f8599361663d84e8b320c44859891112688dd176668e7)
(br 107
(k 7 22 0xe713a34c570d62dc4c8af02dcaf2c45c8cb1ce224378992542dc4f8b305f3046d8fe0c331c4f8db2842c45989714639c9309d0b24584589312e27457899136568509ba32422c3e8b106230cd51c634426c4e89515a30ccf056916284bd)
closed_59_23))
(br 115
(br 107
(k 7 24 0x7199a34c16e66932132418870c5166468a105d8ce4486a8cb1a233c498891623f86691617633c7192217634c9d12a23c4f8ad1ba3842544c82dcbb20c438910c61ac6688118a32c6986593e1a630c7b15a23cc117e16e2f44c8c10f61a64e89717e2cc568c52d434c498bb1c6518db)
(br 106
(k 7 24 0x18a608df2ec6786087d112384678750c124c3589d1fc6582788312618c608610e22dc448cf0f221c659a60f229c448870de2342d8dd1b632c5b8d30f63148b0931ba27c708df1b632c628a10a117a5c92e1a62245099a2b4304708cf2643044f8db16e2f42c8c51962245689b1c2558698ab1162947089f1ba2b46291e1a62643d86d1b61324d8870e62240e8629163845089d1562b45b96619a648d1)
(br 105
closed_59_26
(br 104
(k 7 27 0x2744685f17e3242fca913220c3c86f11e26c4f8b919e384cb05c8bf124508c914a2ac5a9460b532c4c8bf1923f8324a32440cb2cce529c2745a9160a31926396e2f40f22d4638a332c4c8bd07f2dc4886114e374448e5334628db)
(br 103
(k 6 20 0x3842c45c8a117a4e8a517e1ca2f45097613a398c919a1765585c8b112e1742f8590ca284558cd17e2ec648fe19237cc707295a32c6f8b91c22fc8f0e51422646487319a438668c915630c47912142458e3)
closed_59_36)))))
(br 114
(br 104
(k 8 23 0x384af16632c6c837caf1b2354659061663646591a37432c1c8d91be1ec6e89b1c235ca90f21ba3848f0c927437c6a972186324638ad1aa18e5c8d91ba4986589b2d41d4438a50d717c6e93e1aa3242b4930a218c4a82c8931e46586a96a19233c8d13e30cbb06489b2bc548e11ae2d4468bb284384578598fe0b9324708d6192498599521c24587094223c6c8d528c32c6f89d1aa0de578a915a0ec1a8510f61e4638dd142186518bb29c2ec6f88f314384cd)
closed_59_44)
(br 113
closed_59_52
(br 112
closed_59_59
closed_59_68)))))))
end Case59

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro p hlo hhi r hrp h3 h16 hx
  have hp : p = 57 ∨ p = 58 ∨ p = 59 ∨ p = 60 := by omega
  rcases hp with rfl | rfl | rfl | rfl
  · exact solve_one 56 (by decide) (by simpa [Nat.shiftLeft_eq] using Case56.closed_56) r hrp h3 h16 hx
  · exact solve_one 57 (by decide) (by simpa [Nat.shiftLeft_eq] using Case57.closed_57) r hrp h3 h16 hx
  · exact solve_one 58 (by decide) (by simpa [Nat.shiftLeft_eq] using Case58.closed_58) r hrp h3 h16 hx
  · exact solve_one 59 (by decide) (by simpa [Nat.shiftLeft_eq] using Case59.closed_59) r hrp h3 h16 hx

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2.result
