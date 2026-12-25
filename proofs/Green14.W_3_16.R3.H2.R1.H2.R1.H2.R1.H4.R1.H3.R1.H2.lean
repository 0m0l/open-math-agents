import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
import Mathlib

-- Proof of Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H2
-- Credit: @GusEllerm

/-
Branching certificates for `Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H2` (single unequal reflection pair at `p ∈ [79, 84]`).
Lane-parallel bitmask unit-propagation engine with mirror folding adapted from merged
`Green14.W_3_16.R3.H2.R1.H2.R1.H1` by @bigdegenenergy / Michael Siebert.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2

def F0 (P0 : Nat) : Nat :=
  match P0 with
  | 78 => 0x3fffffffffffffffffff7fffffffffffffffffffbfffffffffffffffffff
  | 79 => 0x3fffffffffffffffffffbfffffffffffffffffff7fffffffffffffffffff
  | 80 => 0x3fffffffffffffffffffdffffffffffffffffffeffffffffffffffffffff
  | 81 => 0x3fffffffffffffffffffeffffffffffffffffffdffffffffffffffffffff
  | 82 => 0x3ffffffffffffffffffff7fffffffffffffffffbffffffffffffffffffff
  | 83 => 0x3ffffffffffffffffffffbfffffffffffffffff7ffffffffffffffffffff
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





namespace Case78
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 78 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 78 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 78 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 78 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 78 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_78_0 : ClosedState 78 238 (0x400000000040000000000000000000, 0x800000000002a201442800000000000000000000) :=
(br 100
(k 6 14 0x3344b8e505e354448d70284e90fa1ac4999a364af1a219a394c30579aa2dcbf06e96e3a45f8d51ae58822cd92b4394b9)
(k 8 25 0x6e8d124c4283712220c738e10e10469726c8731aa20c508e532c3346c88110a15c4789118e2a4568991ba2546a8e72cc334364a11ca1965c8658e62541722c4d91d2568468e91aa5187496639cbf0448b31962443887b0ea2345f9ca15c458e70d13346a8498e71ca548dd1426185c8e10ad1326c86c8e5284384790de0c32b4891022346e8a31ce3a4cf0cb1c21265987297e37432cc30e533c7394a0e92fc738b30f610c3a89515a2a432c7394216247856873112244508e5196618728a933c30c678e717e528748b128c6e96e1a23844a87b11a33c738b70e916e254688e13341022cccd1c2488688e130c394588c3294548dd2ec3347384289314239c5995a2342e4599320a1394891062945b8dd1d26b83445f0ea35c738e108f12a39c598931862946a8d7334334bb06a87d12a35c358d1334a10d51965b8334a3196384b91ba364af))

set_option maxHeartbeats 8000000 in
private theorem closed_78_1 : ClosedState 78 238 (0x400000000040000000000000000000, 0x800000000002a201442000000000000000000000) :=
(br 83
(k 6 15 0x6c8bf1162045d89519e5186b8c312e20c6e95a39c1122e46e883264738c3344648a1066986324d50c31422ec368d51ba2ccb7)
closed_78_0)

set_option maxHeartbeats 8000000 in
private theorem closed_78_2 : ClosedState 78 238 (0x400000000040000000000000000000, 0x800000000002a201440000000000000000000000) :=
(br 85
(k 6 15 0x2fcd91c22ec3a4970d92546b8e50e53241ba5b8cb116508638d917e25c126248a321c6e8e52c432c578bb30c324458c312e2bcd505d96e35c6e8811c225ca709718e354b3)
closed_78_1)

set_option maxHeartbeats 8000000 in
private theorem closed_78_3 : ClosedState 78 238 (0x400000000040000000000000000000, 0x800000000002a201400000000000000000000000) :=
(br 90
(k 7 26 0x19e2245c8590de31c14a659d23744888b0931061dc368890b217c458911ba3a4a112a39c6b8730e91ba35cbb1c20c732c6c8bf1ca3846e8d72c433c6b8a1162374709860bf364a30c72bc126658e90e630cd50a30b23946a8731163845d8932ac3946c9921162ec5088d156354a7)
closed_78_2)

set_option maxHeartbeats 8000000 in
private theorem closed_78_4 : ClosedState 78 238 (0x400000000040000000000000000000, 0x800000000002a201000000000000000000000000) :=
(br 94
(k 6 14 0x6c8b30e639c678c71860c3394638e132c6686c8af344364598e516e334a30d91422ccab0cd1ca364708e72c4364638cf1ae30ca9)
closed_78_3)

set_option maxHeartbeats 8000000 in
private theorem closed_78_5 : ClosedState 78 238 (0x400000000040000000000000000000, 0x800000000002a200000000000000000000000000) :=
(br 96
(k 7 17 0x1b2384438cf0ab14e6481acab1665b85a8e128c5882dcb3334738708b3102264518ab14e20c738b11ba5d8a50c71ce2f46a8a51d26882c45189939c708d119e19e5d8a11666582d4cf18e39c588bb1a22cc6e95a16631c748e112e33c33cad1a21665488919a294b9)
closed_78_4)

set_option maxHeartbeats 8000000 in
private theorem closed_78_6 : ClosedState 78 238 (0x400000000040000000000000000000, 0x8000000000028200000000000000000000000000) :=
(br 109
(k 6 26 0x791ae2046a88d0b3284284578fa1c4708931a26686b8a50fa2346897616e458579221824182dccd2541122cccd182518528bb2ac182668a52e4568cb16229c738bf)
closed_78_5)

set_option maxHeartbeats 8000000 in
private theorem closed_78_7 : ClosedState 78 238 (0x400000000040000000000000000000, 0x8000000000020200000000000000000000000000) :=
(br 111
(k 7 20 0x2f4598cb2846c8bf0a12343248914608916e35cbd19235491132294324b518e36c364518ab1322dc528db2c430c5a8a512e17e4588f1321cc3d8b30b32342cca115e146538c92e4172618b31123645b8d717e294588db2a42c45184b8c7166264408a71462445091620c5a8891b6568e9)
closed_78_6)

set_option maxHeartbeats 8000000 in
private theorem closed_78_8 : ClosedState 78 238 (0x400000000040000000000000000000, 0x8000000000000200000000000000000000000000) :=
(br 113
(k 7 22 0xad31ce713236c488244c12846a88f12a3446f86f8c730c37c5f8a12c4284738c119236c7d0df18e5c8648c71863546f8b916223c4c9521be31c5b8bb1b6344af08311e24c428b71722bc648d12f417e6f95618e13c6a8d11b6528dd)
closed_78_7)

set_option maxHeartbeats 8000000 in
private theorem closed_78_9 : ClosedState 78 238 (0x200000000040000000000000000000, 0x8000000000422210e18400000000000000000000) :=
(br 107
(k 6 19 0xe729c5c8950be1f46f8930b70d91ce5388b0c21f46f89327c438739121e416e608b92144c83d9423541266a8e716e5982f8991be27c538e916a558ad)
(k 8 21 0x16e2d4688c119a2546f89f1c22e4468e708d17239c6e9363a427c708871d21946186b10220c4688f1ba2d4cb07910e1c2508e71be27c254b533c2b45a8d52641be658d50d22044c8d111a20c6e85b88b0fa20c2b8dd1aa3444393e39c6286f8cf1ce31437986548354a91b239c6786689f0da22c3f8691ba364b90fa38433c6a8cd1a21ecc312a13e2544489917233c20ccd1be6085b8c11c23544a8a931432c6c8830d63845c96a538688668d11ba3544388926c6c89f1c237c6186a93210e3844a96a1ba3046786698a37c6894e558688e90da1c44486693e3646f8b50c51a2234910d51f4334a106b16a3a46c9963841aa374b71be1f4418c311a2ac19c6f1c227c790c11060bc2e8e91aa2ac398a11b22d49506090a3643e8911ba0c33346a8b532c354e111e1022ac708dd1e46f94e0c517c458b714230c689ce1d24c86e86b2a4b3))

set_option maxHeartbeats 8000000 in
private theorem closed_78_10 : ClosedState 78 238 (0x200000000040000000000000000000, 0x8000000000422210e10400000000000000000000) :=
(br 87
(k 6 25 0x214498951aa3a43d86b1ce6289f1a21f4508ad1860ee478870ea264708dd19613e254748d719659835c5f0ea538d9)
closed_78_9)

set_option maxHeartbeats 8000000 in
private theorem closed_78_11 : ClosedState 78 238 (0x200000000040000000000000000000, 0x8000000000422210c10400000000000000000000) :=
(br 93
(k 7 18 0x12a29c3449f0cd19e3448d0b930c26c468a72047084985d1062245c8e131430c4c8711d218c4f87d0d2224538e12ac2bc4982d11232c6685110e2e4418c31c22acad0b71d230c689421d22646886f10235c7096617239c378e9076314508a71562cc618e11ae548dd)
closed_78_10)

set_option maxHeartbeats 8000000 in
private theorem closed_78_12 : ClosedState 78 238 (0x200000000040000000000000000000, 0x8000000000420210c10400000000000000000000) :=
(br 109
(k 6 17 0xd71ce5b8c10b7284488e91ba2b44986b89f1ba39c689021ae578950d72ac35c7489b1221bc4789915e2ec688e72cc538df)
closed_78_11)

set_option maxHeartbeats 8000000 in
private theorem closed_78_13 : ClosedState 78 238 (0x200000000040000000000000000000, 0x8000000000420210c10000000000000000000000) :=
(br 82
(k 7 16 0x628d512633c708b91be30c1d4418cf17212c6d8f23a41d2354c516a30c358e11ba3446d9661b626c6886894e0b311e6c98a21c678930db30470831334204678db19a184448b30fa22c498df1722d4d70cd19e30c408dd2ec2dc3a88f1ae3746d8d9166344af)
closed_78_12)

set_option maxHeartbeats 8000000 in
private theorem closed_78_14 : ClosedState 78 238 (0x200000000040000000000000000000, 0x8000000000420210c00000000000000000000000) :=
(br 88
(k 7 25 0x3346c99615c368e11aa13227c6a9be1aa39c9b1760df32c5d92a0c31ce3346a9163645d94236c37c618dd19a5983a8831363346c8db1aa2ec4f90213e32c850668ce15c708db0de1fc6e91a1aa37cc10871aa7484f85b11615c3f88711e26c708e91b62ec6e9521ba36c738d517621c6f94a1be2e4618d91b6578548d910a27c4584511e294668e11826783e89935c30c6788d14a3a46b89b1b236cb5)
closed_78_13)

set_option maxHeartbeats 8000000 in
private theorem closed_78_15 : ClosedState 78 238 (0x200000000040000000000000000000, 0x8000000000420210800000000000000000000000) :=
(br 94
(k 7 24 0x2346f8b533c348e11a2354738708d127c32c850f21fc4c8d90e71a2204658df0a61fc6c96636c2cc6f8cb10e20c678791322e46d8d929c1a43f8910c627c13879106364748db2ac33c658d51c2284558e92a41a44c8b31b632c4a86594e2a4709761be354548d91d262829cc11be3145d8e92941a224c4c8631622f87509929c598a51c2364af)
closed_78_14)

set_option maxHeartbeats 8000000 in
private theorem closed_78_16 : ClosedState 78 238 (0x200000000040000000000000000000, 0x8000000000420210000000000000000000000000) :=
(br 95
(k 8 23 0x254738d11321e43e8910cf1b63988f1be3a41be2dcdb2b42141b8d71363041788f0e62b4cd0951ce344678cd28433c739961ce344418811321f46d8df29c2646c8ad1062cc6d96a19636c7486f88b19654874942099114b51b25e8678b50ae1fc3e8ab14e39c6f8a915a344c305f1d235c1fc6f95a0cb37c5a9861be17c7909510a2f4748db1ae509621b61ac598b517a18c6f8750bd1e43e85e8df1b6538c31625281dc449be3a46b8cb15a364af0cb14e36c568a91ae39cbb)
closed_78_15)

set_option maxHeartbeats 8000000 in
private theorem closed_78_17 : ClosedState 78 238 (0x200000000040000000000000000000, 0x8000000000420200000000000000000000000000) :=
(br 100
(k 7 24 0xdb0de3646b8771322545b8e109b12a5d8a50db1c235ca917a16e1dc4888f0de18c4d8cd1762945e97e13e2fc5d8d53442fc668b71b20bc608db0c62a4708d72ac1a22f87515a23c658d716e364af03546893620caf17a1745c8871ae294458851262d45686d1b22545588f152384c5)
closed_78_16)

set_option maxHeartbeats 8000000 in
private theorem closed_78_18 : ClosedState 78 238 (0x200000000040000000000000000000, 0x8000000000400200000000000000000000000000) :=
(br 113
(k 7 23 0x4696e33c4a82e4b72b4448a904c96e428678f22f4508d10d90de1fc4c8d11be2d45e95611e3e8c31c21be344618cf17a4f85e8931ae588508711ae1fc558df17a324bf0df17e2f4a506889517e35cdf15a384618a516e364af0b51b23846b8b929c3245e8bf13230cbb)
closed_78_17)

set_option maxHeartbeats 8000000 in
private theorem closed_78_19 : ClosedState 78 238 (0x100000000040000000000000000000, 0x8000000000605a01144000000000000000000000) :=
(br 89
(k 6 16 0x2644d8971623543d84b8b11aa558729061964a86598a39c2c44c88511e1fc678d531c354388951622dca10e717632c678992bc6d8e1)
(k 8 24 0x1c6668870cd2344f87312222c2e8db1c22f4689561c226c7284a95636cbb06690a39c394bd1aa51831c9918a2446d85e95626c658970cd344156628bb1a23e8638fe17a26c738bb1aa5197e0bf1966686688110a15c4a88f1061f4738e131c334bb09925c71838ccd2f46d8638c5324af0739763546383e97e32c438831c21aa578db28439c438db12a3843445f86591a314708e3334458bb0d51c67295207d39c558d511e28c4b8c917e2642fce51c2588368af1ce2ec314950ae1dc718db18e19a31cab04d98a2645f90e19a458750cd18e518578991c61f4438cb18a648729621ca508224cd1b62ec729525b85e8a906493623c659421f43f8bf13220c588588a119222cb702dc9b0d20ec298831326695e1922644798e1522bc8d0af17e32c5893e17a3343e88b0e52c4324b717e27ca31c66783446586b10e27cbf1c633c33c658991a27288b0bf1aa324458a92ec58832ccd2dc32cc51b639ca5))

set_option maxHeartbeats 8000000 in
private theorem closed_78_20 : ClosedState 78 238 (0x100000000040000000000000000000, 0x8000000000605a01044000000000000000000000) :=
(br 92
(k 7 20 0xc717632c458830cd24439c3b8e326431c7b16236c5e86489b3943946383f1ce21c3d8830e525c3c8b11c636c9f08514222c7d0cd11626c4c88d0cd33c738db2cc3347289b17a36c3c8c91ce254c509f1622f43087d04e2fc2a8db17639ca314a08d33c738db18a2945e8e51c6548e1)
closed_78_19)

set_option maxHeartbeats 8000000 in
private theorem closed_78_21 : ClosedState 78 238 (0x100000000040000000000000000000, 0x8000000000601a01044000000000000000000000) :=
(br 110
(k 5 18 0x19e668e51661d44189f14615e394a112218a33cb9162196528ab15222c6a8db)
closed_78_20)

set_option maxHeartbeats 8000000 in
private theorem closed_78_22 : ClosedState 78 238 (0x100000000040000000000000000000, 0x8000000000601a01040000000000000000000000) :=
(br 86
(k 6 17 0x7199a31c4c8910cd314334b30a91c6264cf0f63443349f07b3940e3334648c7214ab0c91ca588428a11b62a4588cf1ce5f8dd07090a39cb9)
closed_78_21)

set_option maxHeartbeats 8000000 in
private theorem closed_78_23 : ClosedState 78 238 (0x100000000040000000000000000000, 0x8000000000601a01000000000000000000000000) :=
(br 90
(k 5 17 0x478b3132659ca1962343f8570fa20c4f8c931c6a8738e32845782343f98e394b117a28c708db)
closed_78_22)

set_option maxHeartbeats 8000000 in
private theorem closed_78_24 : ClosedState 78 238 (0x100000000040000000000000000000, 0x8000000000601a00000000000000000000000000) :=
(br 96
(k 6 14 0x18e3747089b0c72cc2c4bf0e11b64f831c852ac36c6e9761ce6884b9921022c4648328c7192468d133c19a38cbf1561ac5d8871620ee678db1922d4a50e71a226c3887f16a2944a88315636cbd)
closed_78_23)

set_option maxHeartbeats 8000000 in
private theorem closed_78_25 : ClosedState 78 238 (0x100000000040000000000000000000, 0x8000000000601200000000000000000000000000) :=
(br 107
(k 5 18 0xb112a2cc4f8811ba1d4114db14a2e42d4458831b63044f8b91022344398e2fc718c91562b44c8b7)
closed_78_24)

set_option maxHeartbeats 8000000 in
private theorem closed_78_26 : ClosedState 78 238 (0x100000000040000000000000000000, 0x8000000000600200000000000000000000000000) :=
(br 108
(k 7 23 0x11a5288f1621fc728b512e0ca25cb31ae1ae4d84d97a19a6a8db0db1ae4386b94614a3145e89119a1bc5a89b0b522426c8714636cb70b712e35ca908712e3942dccb1a2374ab0c51ba6085b8e510e2346a8db28425c6e8e5162568e7)
closed_78_25)

set_option maxHeartbeats 8000000 in
private theorem closed_78_27 : ClosedState 78 238 (0x80000000040000000000000000000, 0x8000000000700740000000000000000000000000) :=
(br 96
(k 7 20 0x31c31c628ad09e658dd1c20c72b44c89f1724387b1ae18a35c6e9761ba35c7194e2dc384568cb14e35cc30e3284186384c717627c5c8b528c31c708d70d728c6584f9721c6538c32941f4618e11ae1ba5d8910ba294378831c61c238cad2c42546b89f1762645b8971521a43a8870c31161fc5a86f16e508a314e5e8df)
(k 8 23 0xe12cc33c4d8951b6384b50df07298a2ec5f1b61d46e9720b932c7f1c61ca3846e8c728c31caf0b919e36c628e31321d436c6295e2ccbf0b917628c578e31ba6182485f0ea1c2428e317219e5185c8cb30c31c6d8c322c28c598c31961d46797e5686f8bf19e27c4a8e329c1964889917e37c618db0e52e4518a715e1b65d96e18e18a6f87f10633c37c5a85f10636c7295a2ec31c6196e374a10628c71c26589b1c636c4287297229c314af0c72dc172658991b62dcbb1ba1c62e4c329437c728c71161f47086399e18e4f86e8cf2d42ec618c729437caf1c6588142618e137c2cc5c8db0db29c4194618e3946185514e2d49b06d98e394538731322cc5c8bf1be5b831cdf2c4bd0509662344486f94e1dc258730e515a2e44488d17e29ccb0cb27c1ca658db2942d8e31761966386f97a2c47088b1ba548d7))

set_option maxHeartbeats 8000000 in
private theorem closed_78_28 : ClosedState 78 238 (0x80000000040000000000000000000, 0x8000000000700700000000000000000000000000) :=
(br 102
(k 6 17 0x9f19e394618af18e2545385c8e52445e85890235c508538570e21945b8b11022846e8d717a60862899162304438af14e1cc508891ae2f46e8b92a42346e8a715a35c40863996518e3)
closed_78_27)

set_option maxHeartbeats 8000000 in
private theorem closed_78_29 : ClosedState 78 238 (0x80000000040000000000000000000, 0x8000000000700600000000000000000000000000) :=
(br 104
(k 6 18 0x334af28c6586596a2543a828cc72fc458c50931322e4518731ba0fc3d88b3042bc678c51ca53824ccb11629c628e115e254a90c128418e21c5a8cf32cb10b52f4598db)
closed_78_28)

set_option maxHeartbeats 8000000 in
private theorem closed_78_30 : ClosedState 78 238 (0x80000000040000000000000000000, 0x8000000000700200000000000000000000000000) :=
(br 106
(k 6 17 0x2c4df1822445084f8d72a437c890c11be2fc4d88929c3f8dd0c12dc6584c8a93345685d95e1be314548e1196528d1)
closed_78_29)

set_option maxHeartbeats 8000000 in
private theorem closed_78_31 : ClosedState 78 238 (0x20000000040000000000000000000, 0x8000000000780281800000000000000000000000) :=
(br 88
(k 6 15 0x728dd2dc344a306e9b23e88b0d1284214519be1be5c8708d72f417a6f9861a24182dcd91ca37ca50831ba35c5d9521b23245d8a110622cad)
(k 8 24 0xe528c1ae6289b1c22444b8d52ac354b50d91ae344a70628b528c6a86a94e27c38885294354df1b61362043b87f122234428710d9122354ab14e2646d8d70e51ba324a306d8ab364a51be5b8294e50d71323146e8a524c508d11c2618324b714635c418ad0ad2846f8e131c1866a8509be2341dc6c8a52dc314ad1b631c6b8e12a41862ac5188911a2944f8a915a2dcdf18e36c6b8e11b257812249885394688b50df29c214a91b628437caf0af31c709721ae26c568a70e22a4318c515630c4f891172264578dd1c25d835cb71aa30c6888b1be28c224328c9106254238d91461cc458d12d42dc628c3192344a50df1a21226189f146364308bb2bc708728df15e26c708bb18e2dc648d72a41126f8b70d72a44d8771c227c6a8bb1465582acdf1ca1bc628830df31c20ca91722ec648e1284bd))

set_option maxHeartbeats 8000000 in
private theorem closed_78_32 : ClosedState 78 238 (0x20000000040000000000000000000, 0x8000000000780281000000000000000000000000) :=
(br 95
(k 7 22 0xb137c1c46b96e3644487d0589be3c87f0630ea0ac2d8351861bc4f87d264324ad0e52046d86f8d92bc204648931b6638a10b71ca31c5a8c31421bc5e98a1b23945e8a11921025b8b515e518728df1621dc3e8af07631c408c519236ca50df17a27c5887716e1be394a50e50f45788d13236c6c956142364a70ad18a264bb)
closed_78_31)

set_option maxHeartbeats 8000000 in
private theorem closed_78_33 : ClosedState 78 238 (0x20000000040000000000000000000, 0x8000000000780280000000000000000000000000) :=
(br 96
(k 6 19 0x3242f86d1a223c618950c32f45084a952384628708b716a354a30c51c22e42f86f2ec5885c82f0ea20c3984b162324508db12a2ecbf0c714a2fc5c8bb1a25384a8c514e568df)
closed_78_32)

set_option maxHeartbeats 8000000 in
private theorem closed_78_34 : ClosedState 78 238 (0x20000000040000000000000000000, 0x8000000000780200000000000000000000000000) :=
(br 103
(k 6 19 0x2d8a709537c4c88518a31c374448b715629c628850fe264a313e1be618608ba0c909e1e4419361cc558df2b42b44f8bd1ba184af1c22c45f8d7)
closed_78_33)

set_option maxHeartbeats 8000000 in
private theorem closed_78_35 : ClosedState 78 238 (0x10000000040000000000000000000, 0x80000000007a0201400000000000000000000000) :=
(br 93
(k 5 14 0x688c31563144f9ca33453946089172428af16228c19e429562d4ad1962cc548dd)
(k 8 26 0x254254408ab19a648d51ca0a10e2174324d933c4088b1a237c6a8e52b46b86d8d719e6289106485b116678db0ad0df2ac2f8db112658152679964f8d712219e628658df1521d4378631b625c2b942354a70cd1aa314a30ab0a710e658a30ea1b236c911a2394a50cf3744786e87f0d224c478a30ea2344d8679420cf3346f95a0892b42b43a8651ba5486f0821c4528a11b61a45194e35c628911b25786f8d513e2544784a89f33c6286785d1b652827ccb28c6e8d11ca598658650f62cc6d8c51ca35c35c6f9461be5783387519e35c4494e26c32c3d8db11e35c7295a374b90cb0728d72e4a3136354344628cf1aa568658e514615c4b8d1132354ab0cd2bc19e6c8e52ccc30d91aa35c6786b8cf29433ca91ba19a35c6795e1ae619621260f65c8950ad3143149f0d9166538728a70663145784b0fe18ca11621aa6888b1ba36cb5))

set_option maxHeartbeats 8000000 in
private theorem closed_78_36 : ClosedState 78 238 (0x10000000040000000000000000000, 0x80000000007a0201000000000000000000000000) :=
(br 94
(k 7 25 0x1262444a86b0ea394394b31922ac2acd913636c6286f90e2143346c83d0ea3943d8c90a221c6d87298a1ca5994e1dc5d86593e2bc2044b82f08e1dc4385f14e3245d8db2d432c6f89318a3446d94a0af37c6d8bb2c41666f8cb1365c86d86d94e3945889f1362eca9)
closed_78_35)

set_option maxHeartbeats 8000000 in
private theorem closed_78_37 : ClosedState 78 238 (0x10000000040000000000000000000, 0x80000000007a0200000000000000000000000000) :=
(br 96
(k 7 24 0x11a1bc448c9186354548cd0ae25c498991ba32c12632ccf1ae30c4f8dd2ec15a678dd1aa558b30cd1aa51835c9f15a25c4287b12a3343e8d50fe3746798a1ae5a84f86b146324478d71b22c43a87b16a1f46a94a1ba35cb90bb0da2c45a8771b22a45287b0e65e8df)
closed_78_36)

set_option maxHeartbeats 8000000 in
private theorem closed_78_38 : ClosedState 78 238 (0x8000000040000000000000000000, 0x80000000007b0200194000000000000000000000) :=
(br 84
(k 7 22 0x6d8d11242f8750db2844a8688cf29c1925782d11e15e4f8791b217c4989511a2246888332c374b30cb166374138531063542f94a1a2254438d52ac3645597a13632c5582ac45224538b30be5f82f83315633c2b87d1b22844b89510e1bc3a8bf13e618d7)
(k 8 31 0x32c4b88d1ca26c6386f19e618dd2cc0679221f48b0ea17c6386f30c238831662246a9460c3126184358570e631cbd0de1f4468911361d4448d91aa1aa598e50ee2146e94234431420c359a21d46589511a2cc3246194235c6c95e186324688890d128c3246898a1a24d8d70cf2543543a8951ca3146b8dd2843446598e5a8418dd19e1f432c3487d1ca3546e94627c318911322cc6b8d929c07532cd10d12642646c95e0bc4283449115e30c6c8b32f4264328690f624c2b9463543645e94e39432c5e8b31863647294235cab0c909b314368890e61dc638d110e2d42d4688d52444a8e50c332c12a244bd0d226c428991aa1cc598d7186394ab0639a23646494e5f8488e5196344598c51461925088d03687b3246c95e6d8598db18e2fc5e822cc906e1e45f8dd0be1ec578b33143744c95635c192458db1662f45588d364a5))

set_option maxHeartbeats 8000000 in
private theorem closed_78_39 : ClosedState 78 238 (0x8000000040000000000000000000, 0x80000000007b0200114000000000000000000000) :=
(br 91
(k 6 20 0x2042089317a35c3d86189b36435c598dd0d22343b8bd28424c610c519233c9113e2d45f8ab12a3946d835c559b2528558b31b65385f8d70f636ca9)
closed_78_38)

set_option maxHeartbeats 8000000 in
private theorem closed_78_40 : ClosedState 78 238 (0x8000000040000000000000000000, 0x80000000007b0200110000000000000000000000) :=
(br 86
(k 7 18 0xc90af36c6b8ab13622c3a836cc931c30c558b51ba394599421b62cca30ee0c530c5f8dd2441026499e2540fa648ab1322bc238db3442cc648cf1ba6c8648ab1ba364488bf0c92dc36ca30e61f4728d729c0dd26cc91a21f4508db1662dc618bf11235ca9)
closed_78_39)

set_option maxHeartbeats 8000000 in
private theorem closed_78_41 : ClosedState 78 238 (0x8000000040000000000000000000, 0x80000000007b0200100000000000000000000000) :=
(br 88
(k 7 24 0x1962f46888508b1863e8d50950d22a46597e39412c4387d14215c458790aa2146a8bf1ca558354bf1ba32cb30af1421ec3e8351562cc658e536c32c6e85f0ce1dc7286311e1ec598659b6488688ab0ee3941d8db2642f46887295623c6c8c31b6354a306e9a22546187b1923945f8db2d42fc4a8e51b65b8478db0ae25c4a8d91aa2cc5b93e0c921c6198e1ba2cc5f94a1a231c5f8db12230c3446c8dd28434464946394ad)
closed_78_40)

set_option maxHeartbeats 8000000 in
private theorem closed_78_42 : ClosedState 78 238 (0x8000000040000000000000000000, 0x80000000007b0200000000000000000000000000) :=
(br 92
(k 7 21 0x27c6c87b0be2cc2645e8d119e1749103a3945f879063986324688cb13e374729620bf1865892a1921a44a86e9861165f946166374678d92bc3646185d1ca2445f88d19e2bcb70c90c92c46c8e52840cf2348b0be25c5087b0d2264648a30dd1925b94e19e3446e96a1922dc678531ba1c44b85d17e0c623c59962394a50b319633c5b85f8e530ca90d917e264618a90c633cad)
closed_78_41)

set_option maxHeartbeats 8000000 in
private theorem closed_78_43 : ClosedState 78 238 (0x40000000040000000000000000000, 0x80000000007b8200510000000000000000000000) :=
(br 84
(k 6 18 0x19e558471b63244788d14e17c448688c3294cb06f1a233c508dd2b4192658ad3646a81ba0699a30c378a11b2354b70649961665b89f07d1366c8a718a5f8d7)
(k 8 29 0x16e35c35cd904995a2dcc30618cd1325b8618cf2cc2448d1b60912dc618590da254679562240972d45581509920c0d2b42244c98e1dc5d9961961b65688f1ba31c32ccd0ee1965982cc4c9961bc3a8bb1ba36cb729c0fe33c5d8c730c6e89f12a2243d9a20cf18a334cb1123746c86e94e31c4a8d104181a568771ae5084c89b1a23142b4629861ba5b8ab28c16a21c2e86d0be1ec268771b2184638830e2658068db1b2568890de27c478851ae2ec4c84489929c689aa1461863144186519e2ac2585d0d62346582111e35cd90e62546682accb1b21dc2f8c519e4886a94e27c638bb1665f86889f1563146188517e31c1588d0618be1ec678d50ea5182accb1461ec6a8d111e27c6394e17e33c438ab18a25c379423346e9920c319e658d513e34447833ccb2cc4d8659b23746b8598dd19e32c478bf1aa5185d8d936ca5))

set_option maxHeartbeats 8000000 in
private theorem closed_78_44 : ClosedState 78 238 (0x40000000040000000000000000000, 0x80000000007b8200500000000000000000000000) :=
(br 88
(k 5 13 0x1ba2644786b95a1ae4286b98e13235cb30dd19a6886e8d728c6486a94a1925f86a8d11b635ca9)
closed_78_43)

set_option maxHeartbeats 8000000 in
private theorem closed_78_45 : ClosedState 78 238 (0x40000000040000000000000000000, 0x80000000007b8200400000000000000000000000) :=
(br 92
(k 6 21 0x1766b8d1166618590de334478dd12e1dc3743f8db2c44d8bf0db2dc6281d4a332435c6494206d8d1186428d91ba5194a16e2b4a9)
closed_78_44)

set_option maxHeartbeats 8000000 in
private theorem closed_78_46 : ClosedState 78 238 (0x40000000040000000000000000000, 0x80000000007b8200000000000000000000000000) :=
(br 94
(k 6 13 0x36c448a513e0971222fccb30c3546d8d72a4588b90931121cc668a71521bc5f8b9284364598cb14a30c2e8770f6354a30b90ee23c5f98a172314c9)
closed_78_45)

set_option maxHeartbeats 8000000 in
private theorem closed_78_47 : ClosedState 78 238 (0x40000000000000000000, 0x80000000007b8200000000000000000000000000) :=
(br 114
closed_78_46
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed_78 : ClosedState 78 238 (0x40000000000000000000, 0x8000000000000000000000000000000000000000) :=
(br 105
(k 0 0 0x0)
(br 118
closed_78_8
(br 117
closed_78_18
(br 116
closed_78_26
(br 115
closed_78_30
(br 113
closed_78_34
(br 112
closed_78_37
(br 111
closed_78_42
closed_78_47))))))))
end Case78
namespace Case79
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 79 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 79 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 79 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 79 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 79 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_79_0 : ClosedState 79 238 (0x400000000080000000000000000000, 0x4000000000049000000000000000000000000000) :=
(br 102
(k 8 30 0x608bd1061ac6888712a2643f8731a6578b50da1366d86d88d1063442c8932a436c970d31d223c498a90da2140089712a3d834cc11d2528b112235426c6d87d12225c3d8b113239c304a31523146a8932dc2f4438af06095e468930db20c3e87496e2442445e84b08a3546d92e5986d88f1361d23e8a31ce264588951a25d85b8450da194588bb0b21cc4a8a917a2646985992225c5a8b91aa6481d2498a513225462902054318871922dc6a8a91a25f82ccb71aa6186883c9822e4478930d32c46286093208a5d8b517e538e3)
(k 8 28 0x15635c498e91ba33c264478191361cc498cf2f4408c90970e2254468931ba1fc4d8659463a4ad0ad1462447496a1ba2b43c8bd12a2bc5d8e716a5286286488b12625c6295a39c438e30dd264528af17635ca90911162ec498a908b11e518ab10e2543a4af192618428931c626c5a8a500206c418cf1965f8db0bd03216c388bf1c631432c8712a26c548b502d4432fc458970fe528db176324b10cf1862fc5d8db16638c648e729cd30851ce0d331432c971161bc3f8cf19446833c6d996438790628ab3846d86b1ce578bd0e60d332c708cf1b63a4a50e72d4548428bd15e32c529361a6384678db15226c5d8c523c234d10e91362042b8a90ba1e4438b51163446d95a10a3847399210e2ac3589b192214748991b65982f4578893846888d1b625c628b32dc39c33c4d8b51e4568b329cc10d114e25c5a8c519e2b436ca51663a4b90af18a2c46488b1ce2dc5388115233cd5))

set_option maxHeartbeats 8000000 in
private theorem closed_79_1 : ClosedState 79 238 (0x400000000080000000000000000000, 0x4000000000048000000000000000000000000000) :=
(br 108
(k 7 23 0x15a698d511e384678b513228c1224c9561962c4608e912e0d46a9061963548b0609a6384588bd1725384d97637426c1a86d16a34c418a30e62145d86f0b92ac6797e0ad2fc698dd1d223c5d8678bb2d42fca71063849305d8ce22ca90bb1262d45c8dd1522f4a519a1962f44d85897e1ec4c88f0e2304b70bf156598e7)
closed_79_0)

set_option maxHeartbeats 8000000 in
private theorem closed_79_2 : ClosedState 79 238 (0x400000000080000000000000000000, 0x4000000000040000000000000000000000000000) :=
(br 111
(k 6 21 0x4c8b311a24c4487910a35c6489b14e1b6568648d32c436c588e32dc2cc6d8b718a35ca509b1622dc5c87b12210c6d9521865d86d8a51725a8658d317630c6a8b52ac578e9)
closed_79_1)

set_option maxHeartbeats 8000000 in
private theorem closed_79_3 : ClosedState 79 238 (0x400000000080000000000000000000, 0x4000000000000000000000000000000000000000) :=
(br 114
(k 7 28 0x1161fc5a89318a1be4b8831c20a32e48912a1ec4d88f102334608d519e1ae30c850cf186528678c116a3846b95a364334648c10c32b4678851b2294b30c118a354578d11b230cb70c918226c7088b1021dc6c8c516a3546f94e1c23146485b9522cc528cd19e5f833c449aa3846c8c116630c6b8df2ac2dc3a8711be33c3e89714630c5289b0c91e4598b51262fcbb)
closed_79_2)

set_option maxHeartbeats 8000000 in
private theorem closed_79_4 : ClosedState 79 238 (0x200000000080000000000000000000, 0x4000000000430310428200000000000000000000) :=
(br 96
(k 5 14 0x678db0c230c851261fc35c5b893284658e70d735436c9505399635c5a8731d224c6a8cd1b6588df)
(k 8 25 0x1d4e710e1b46b85498e3641526599e3a439c730d518e2a44a90619e6d8970e9374b10d919e39c4a8850ee36cb50e716a1846f8650de31c3d8dd0c71ce5882d4e91966b8950b125cb9037c749623542f8631122a4c719e1c4468db0df2e46e8588a919e659420d72d45c85d0fe36c6e8791023647489d2ac14e6a86d12e26c4488f0de2845c8db1be1d4408e90b11d2354c719e374bb0cf172254254a70d52244288712e0fa508771560ce5a8dd1b666832cd90e71b629ccd0ea2e439c6a8bb1fc35c738bb1b63d89512e31c6f8638db2d41aa3c8672846e86d8df1ba35ca92dc1d24e89719a31c508d712a2d4334748dd2dc7397e11e2246e89119621c32c5c9063346d86e8db1b233c748cd29c081274d91b63a46e8cd2fcc30508db31c30c6d12a1b21646e96e1b231ca90f616e3f8930cd26c5c818e5b8870fa3746181a658df1ae1161fc638df2c4ad))

set_option maxHeartbeats 8000000 in
private theorem closed_79_5 : ClosedState 79 238 (0x200000000080000000000000000000, 0x4000000000430210428200000000000000000000) :=
(br 104
(k 5 14 0x39c30c6e8df1b6428c717624c1ce33cc11862fc448771ba36c639021be234950b505224c4a8dd106508ad)
closed_79_4)

set_option maxHeartbeats 8000000 in
private theorem closed_79_6 : ClosedState 79 238 (0x200000000080000000000000000000, 0x4000000000430210428000000000000000000000) :=
(br 81
(k 5 21 0x950f2374348df1ce3a4488870ea1fc498db1762e46586599a1ce32cc116e16a2b46e8df1b6588d5)
closed_79_5)

set_option maxHeartbeats 8000000 in
private theorem closed_79_7 : ClosedState 79 238 (0x200000000080000000000000000000, 0x4000000000430210420000000000000000000000) :=
(br 87
(k 6 21 0x1821dc3785908a20c498811be2b42e4c714219e4888718637418cd509b1ce36c6a86a9822846b8c710a25cb10cf18636c748dd2ec688d9)
closed_79_6)

set_option maxHeartbeats 8000000 in
private theorem closed_79_8 : ClosedState 79 238 (0x200000000080000000000000000000, 0x4000000000430210400000000000000000000000) :=
(br 89
(k 7 24 0x1aa25c6b84692a1ae538db0d71966084a8e20170424e89110236c6091e1b635cab06d99a35c7d0b70ba234388ab0be508e71be1ae2343b8df1421c4408951ce36cb505d1b632c6b8e721c364488df1ce36c9b09b1b639c6f96212a1e4538e91b63344e88d2ec26c618b51b62c47387d2fc1d24e8b51b62844385d12a2ac5f8b11366e8588df16a39c6a94619a2fc6e8e73443743489710e2044489112a26c3e8e71b2344af)
closed_79_7)

set_option maxHeartbeats 8000000 in
private theorem closed_79_9 : ClosedState 79 238 (0x200000000080000000000000000000, 0x4000000000430210000000000000000000000000) :=
(br 94
(k 7 22 0x9b33c3086f10e3544e833ce91aa538b11261d26e86a8b513a26c348d91ce344b30539aa3a44d8931a2374679761aa488678689d221c4897e0fe22c4e8b119e1d2538bf1366586a8cb1722447395219a1043487711a374588b51a23a45f87499e5083a4a71a21cc198a112a24c5986d14632c469820c13447488b0721d4588dd172364af06310e2ec5f8e719e1cc348a931c24c748d91722bc68895182374ad)
closed_79_8)

set_option maxHeartbeats 8000000 in
private theorem closed_79_10 : ClosedState 79 238 (0x200000000080000000000000000000, 0x4000000000430200000000000000000000000000) :=
(br 100
(k 6 19 0x32c598d713a1b65a8a31aa1624a88d1221663546b95e2e419a39c892dc24c578911ce1bc4689517e638228c71aa2545b9760d6254738b317e6885b8d51ce32c488c71ae5483889b16a558568c119639cbd)
closed_79_9)

set_option maxHeartbeats 8000000 in
private theorem closed_79_11 : ClosedState 79 238 (0x200000000080000000000000000000, 0x4000000000430000000000000000000000000000) :=
(br 105
(k 6 18 0x638cb1ce34431c738cf2f42f4af0bd2441a239cbd1965189510e2fc6b8c908519232c5e86f15236c6796217a2c45f8dd2cc31c6d8e91925b8c307d18e33c468e91a22fca7)
closed_79_10)

set_option maxHeartbeats 8000000 in
private theorem closed_79_12 : ClosedState 79 238 (0x200000000080000000000000000000, 0x4000000000420000000000000000000000000000) :=
(br 112
(k 7 28 0x930fe25c1f84913634c6f8a911a33c5885e9161ec1966e8df19e4188f16a3042d46a902324254bf0538bb2f46c95613a2ac6c95a16a2fc5698617e1265987f1562b45e8b12843546e8ad1765b8588ad12a364a30c114637c568d91622dcaf)
closed_79_11)

set_option maxHeartbeats 8000000 in
private theorem closed_79_13 : ClosedState 79 238 (0x200000000080000000000000000000, 0x4000000000400000000000000000000000000000) :=
(br 113
(k 6 20 0x3f97a32c3988f1c23646b89d0d717e384ad0cb0f61dc4b8851ae364a11be12a2fc678d31ae2f46488b2c435c6f95212a5d831cc915a384b70b70c23445d8a11be2ac589721c23645f86f9625382dc9d30c37cb3)
closed_79_12)

set_option maxHeartbeats 8000000 in
private theorem closed_79_14 : ClosedState 79 238 (0x100000000080000000000000000000, 0x40000000006160001d8200000000000000000000) :=
(br 99
(k 6 15 0xa1083334438711b239c6986a8cb314678930a11b21a46b94e38c364668c50da23c4e87f10a1ec6795a11a35cc10c107619c6986b1222ec678e512e38cc3)
(k 8 21 0x364438371ca1744984d8991ce598d71a61a619a5d81e4cd2cc6c8831ae5083345d8e52fc3f8b31c635ca50e70bf3544d8d719e5386a8e719a458728d519e1e43346917e2144e86694a1ca3f89711a20c6c84d9ae5e82d86f1062fc6b8d31223443946c88f0ca38c2d88311635ca506b94a2ec7f0bb1a24b8b30bd234658cf30c3346189119621c5f89b11e11c3888d0e5364394d30850e62344d8cb1c63544e8bf2f46b95619a2f4558e3136364394d317e1ec538458d530c6b95a08324c3b8d91ca26c33c458d7284448610bf12e5985d8b315a6186b8c30fe0da5088909222c1cccf16653814e3f9ae3644d8711a22344986b9421d4728cd2f417a538bf1a62ec669ce1b22f44688b18634cab3042fc598d918622c4687119629c3f8931a619a34ca51ce17e29c368b31b22343288b0fe394c10cd11e0cc6187f0fa1ec72922354c5))

set_option maxHeartbeats 8000000 in
private theorem closed_79_15 : ClosedState 79 238 (0x100000000080000000000000000000, 0x40000000006060001d8200000000000000000000) :=
(br 112
(k 3 6 0x314568a517a608d3)
closed_79_14)

set_option maxHeartbeats 8000000 in
private theorem closed_79_16 : ClosedState 79 238 (0x100000000080000000000000000000, 0x40000000006060001d0200000000000000000000) :=
(br 87
(k 6 18 0x4c8cb18e234718b308314230c639aa2446b8931c213631c31c6b8d52842886113a22c718509ca1ec708698e530cad0d71ce33430982126304738c70d23846a8e531438c6a8ad0cd20c4e8c51ae5e8d9)
closed_79_15)

set_option maxHeartbeats 8000000 in
private theorem closed_79_17 : ClosedState 79 238 (0x100000000080000000000000000000, 0x40000000006060001d0000000000000000000000) :=
(br 81
(k 6 15 0x18e22c1a6234bf1c26087f1ca126214718e51c262873966166578608e118a618d70c515639c5d8b33643946c8428790de618af1825e8d5)
closed_79_16)

set_option maxHeartbeats 8000000 in
private theorem closed_79_18 : ClosedState 79 238 (0x100000000080000000000000000000, 0x40000000006060001c0000000000000000000000) :=
(br 88
(k 6 20 0x1ce34c6287d13635c708638d724c33c628d72946a87091e2cc2ccd90d318a6586b8d92f435c658e113a25c6a8bd1b2578578d51b239c3b8631c22cc658bd28423c628b317a3846a89728c688e3)
closed_79_17)

set_option maxHeartbeats 8000000 in
private theorem closed_79_19 : ClosedState 79 238 (0x100000000080000000000000000000, 0x4000000000606000180000000000000000000000) :=
(br 90
(k 7 18 0x1b2394d518225c4e8638d31ae39c6191e18e3944995a1aa598699c21ae3645986515a26c708e520c1ca598d3176688708b31b2344728c331424c6a8e71b22f4688bb1a66686983f17a304618971ae1766c94a1a2334438831a635c6a94618e3544789d12e2f46c8d11462946b962126314638e11aa18e568e51a214a3846a88d2cca7)
closed_79_18)

set_option maxHeartbeats 8000000 in
private theorem closed_79_20 : ClosedState 79 238 (0x100000000080000000000000000000, 0x4000000000606000100000000000000000000000) :=
(br 91
(k 7 21 0xd718a38c468e717e30c708d31a23343643c8471a220c538c31222fc3a8e11a64485e8e717e394718b51a24b84e8e317a22c5d8d11125184b88d1ae3445a8bf0e21d47383b0bf34c7086517a23c7194a17e3446b8a318a26c6183c91a224708e72cc23c3e8570ca264378cb0ee2fc708af11a2f4728b328434c4b8d1166194508930d62244d8e11c62fc628e72c423c2e8751a61a6588d914228c618e51c238cc7)
closed_79_19)

set_option maxHeartbeats 8000000 in
private theorem closed_79_21 : ClosedState 79 238 (0x100000000080000000000000000000, 0x4000000000606000000000000000000000000000) :=
(br 92
(k 7 21 0x668b71b21b25e86687310e39c7193a1962ec1b8cd01e23c7d0d92342646588d1ce598234b71ce2ccc505e96e2cc5d8e5294334cf0b735c588478bf12633c418b10cd25c6b8d931c31c678d71aa5386688d132314638d713a21c35c3d94a39cb50cd1363945a8b318a2746c8e73042d44b86f19a2f45f8bb1ce354a30d9196244518e31ae2ec388972ac334638d91c6394ad)
closed_79_20)

set_option maxHeartbeats 8000000 in
private theorem closed_79_22 : ClosedState 79 238 (0x100000000080000000000000000000, 0x4000000000604000000000000000000000000000) :=
(br 109
(k 5 17 0xc71622ec558cb072364528970d92e45689b0b11b25786396e162354528b928c708d3)
closed_79_21)

set_option maxHeartbeats 8000000 in
private theorem closed_79_23 : ClosedState 79 238 (0x100000000080000000000000000000, 0x4000000000600000000000000000000000000000) :=
(br 110
(k 7 24 0x5b93a1e4448b915a2643d8598cd394538d91861862f45287b14e2ccb50668e52945c8b52443645e92e196508498c31b22f4af1621ca2fc5c88b2ac2c44d8b935c2243f89313a35c488411622cc5787b16a21c669463546d8e1)
closed_79_22)

set_option maxHeartbeats 8000000 in
private theorem closed_79_24 : ClosedState 79 238 (0x80000000080000000000000000000, 0x4000000000700a01008000000000000000000000) :=
(br 85
(k 6 13 0xdf1aa1aa4483349518a4c86a95220416231ccd1ba3846a99606718e224cb344384688891ca354a31661c2344b50e51aa6d8e3)
(k 8 27 0xcb334459a236c6a8e11920cd37c49881192588cf0cf1be23c6e8e51b65c8728cd2841726f8e52943845286f9721ec3e8791ca36c2e4a70cd2846e9761ca37c588cd08b14229cbb14a344c5045893344318730b22ec6d8c911a1be20ca11ba384c71c60b105225c2888d1aa658e11922942c88510e1be6d8e313222c31c718b11c2374bb0c728424c5d84112e29c438d11c636cb91ca548354bb1c23943d88b192314678b906496e3549b1621ca23ca714a344bd0c70b21e4508a91a23144c8d52fc37c7284c8e12ec12e6f96226c678bd0bb29c438c517e2045088f1a238cb30708e51322ecb71be17633c708dd136588688c719e22ca10df16e2fc3588f07e204438e5192528a91721be598db2d438c708c91ca344478cf0c919e38c4c89d1a25f85f96a18e334728bb2f41a2728df16a5984c8bd12e1e4238870c624c3a87f1521845d8df19623c6e9721ba2cc689b6354a3))

set_option maxHeartbeats 8000000 in
private theorem closed_79_25 : ClosedState 79 238 (0x80000000080000000000000000000, 0x4000000000700a01000000000000000000000000) :=
(br 87
(k 6 18 0x1a231c3a87d12a5b8d517637c6e8638d11926d84a8d10be3143a83f1025286d8d12a4314e106f96236c6e8e11a2558318750fa234308ab1b63547094638c18a3a85f1c6204b3)
closed_79_24)

set_option maxHeartbeats 8000000 in
private theorem closed_79_26 : ClosedState 79 238 (0x80000000080000000000000000000, 0x4000000000700a00000000000000000000000000) :=
(br 96
(k 7 21 0xc514e6a8b11c25d85889912e254358a732c0a7274cb1523946690e0c52ec7086d16e5f8c903894e2fc4587518a214438b923c32c1b85f1c223c4a8731ca3245b94a09e0e46a88b13a5185b8bf14612c528c511e688688a32f418a054cb1922541e8b71a2384c71420993145d8e514e2243882f91e134638bd0bd19a688688c71aa20c3f88f19a5095618e3245888510e2ac628b91425a8354c51322e4518c91a2578df)
closed_79_25)

set_option maxHeartbeats 8000000 in
private theorem closed_79_27 : ClosedState 79 238 (0x80000000080000000000000000000, 0x4000000000700800000000000000000000000000) :=
(br 105
(k 6 22 0x1a20c12f447942204224ab16a31c32c870669962f4a30951462342f87916a2ec6594a2bc4d86590a0bb2f45a96636c648658a9182192408931361925294e152234509c633c6f8e5)
closed_79_26)

set_option maxHeartbeats 8000000 in
private theorem closed_79_28 : ClosedState 79 238 (0x80000000080000000000000000000, 0x4000000000700000000000000000000000000000) :=
(br 107
(k 5 18 0x32c5385d0ee21c3c89d17a28c2cc3c88b12e26c558a315e32c498e316a698d516233c6d8dd)
closed_79_27)

set_option maxHeartbeats 8000000 in
private theorem closed_79_29 : ClosedState 79 238 (0x40000000080000000000000000000, 0x40000000007801d0020000000000000000000000) :=
(br 95
(k 7 24 0xbd0aa0c4638d71c2254288831122745a8384b73145d87710a1c23145188318e2245c8d73041261ec3a9aa214348c10de2243b89517212635c6518e3145e8bb1c6508a50e11aa3747194e18220c4889d1b22e46e8c51c65587084e8b92dc528b51ae38cc30691022dc3a83b0f626c528c11c235ca9)
(k 8 25 0x6d9721363e85a8631c21447f06b9b24085a84d1c6274479061ae458870db16e38ca115216e5685b8d92bc5288910a16a2844b8e12f424c578d91c235c5e86b8e12b45a8a530c1ae2e4c31ba1c4708b711e38c38c6197a354a305b9b224c6a8851422f436ca50db1ae548a30d72b46f9820d915e2f4508dd1c25b86195a21c478a30ad224608df3140992e4618870d623c831ae15e56871093304448a51aa2845e8e131c38c6d8d70e131c6086d8e314a106609861c230cc529c1be618c515a2543d8891b23846a86194e1be314a10d51ae2a4db0db3043047098e55838cbd10a2e44985d11e37c638db1aa2ac3146d96a28436c6f8bd1c25287089b14236c5295e374bb))

set_option maxHeartbeats 8000000 in
private theorem closed_79_30 : ClosedState 79 238 (0x40000000080000000000000000000, 0x40000000007801c0020000000000000000000000) :=
(br 100
(k 6 14 0x2ac5d8e118a1be508708c32945e8c10bf1c6274618991162ec708df18a5383148517a29c718d51c224c37ca12a4314b50c517630caf)
closed_79_29)

set_option maxHeartbeats 8000000 in
private theorem closed_79_31 : ClosedState 79 238 (0x40000000080000000000000000000, 0x40000000007801c0000000000000000000000000) :=
(br 89
(k 7 22 0xdf11e3742d46e8d72b41b64c85d0861243d8911c63746c95e1864188507515e23c428df22430ca50bd28c3846185b09a1745686b0f62746f8851b6374b70dd2ec30c304e11061746b86317638c5186514a374bf0d71b62ec608b51ba5385f8950ea1746f8dd1b635cab0c11462ecc9)
closed_79_30)

set_option maxHeartbeats 8000000 in
private theorem closed_79_32 : ClosedState 79 238 (0x40000000080000000000000000000, 0x4000000000780180000000000000000000000000) :=
(br 102
(k 6 14 0x16e6d8bf18a374648990c530c3746a94e1822dc4787713629c6e96618636c5995e13630cbd0ad152374378d50fe528e3)
closed_79_31)

set_option maxHeartbeats 8000000 in
private theorem closed_79_33 : ClosedState 79 238 (0x40000000080000000000000000000, 0x4000000000780100000000000000000000000000) :=
(br 103
(k 6 16 0x18237c4c87111e26c5d8bf1162941825f8d72a4648c70a91922b42e87111e628324c115a2945d88b1aa364a10af1b6324b5)
closed_79_32)

set_option maxHeartbeats 8000000 in
private theorem closed_79_34 : ClosedState 79 238 (0x40000000080000000000000000000, 0x4000000000780000000000000000000000000000) :=
(br 104
(k 7 21 0xcf16a6f8c108b19e384ad172374214508c70fa21c5789d14e19c3887b1122e46e8c91c252829457986668568c11ba324b30ad16a3342f8bb1863146385118223c498b31be5b8638df19e20c5488915a1865287097623c598c116e2e4a3)
closed_79_33)

set_option maxHeartbeats 8000000 in
private theorem closed_79_35 : ClosedState 79 238 (0x20000000080000000000000000000, 0x40000000007c0000a00000000000000000000000) :=
(br 92
(k 5 14 0xc90c2264508910aa1bc4b89d1a20562b4528a716631c6a9be24c628d7)
(k 8 26 0xdd0ea1dc408db1aa344678df06f8d115a6b8711b6354638e12dc4b85b8cf18a31c6b9521be658364b710e37c6e8d51261521c46a98a1be31cad0d91be658d12941aa6f8db1023846c95e1c22044588f19e264314438d719e549a61b23146a88f1c236c34ccf0df26419cbd2840d33644a9ae1be688751161946e8bd0bd20c548870b711e2544c8bd32c34c8118a1be568cf0bd18a364a11b6588568b713a2944b8a11ae16e23c638cf34c6a8dd324122658850f233c648658c91521dc8713635c4683c9422b46a81e4d31be4586e95e2f46d8e10658c53746f9b25583544c89116e2a4df17a3146d8e130c32c428d719e38434c708dd2dc3f8708d12941b2589421f46a89d19236c324698d71ba548648d114a37c4c8a10ea1f44e8e131c6194e1aa214558dd18a1ae2447f0d51ae4b86a8c52942acbd1a230c2f46c8e11a2244af0bd18a33c6b8d528c37c6b94e36cb3))

set_option maxHeartbeats 8000000 in
private theorem closed_79_36 : ClosedState 79 238 (0x20000000080000000000000000000, 0x40000000007c0000800000000000000000000000) :=
(br 93
(k 5 14 0x30cc71be2ac4b8628bd0f2508d91a61be578e116218a2e4488b11c236cb30c91c2518dd)
closed_79_35)

set_option maxHeartbeats 8000000 in
private theorem closed_79_37 : ClosedState 79 238 (0x20000000080000000000000000000, 0x40000000007c0000000000000000000000000000) :=
(br 95
(k 6 28 0x2dc6d8dd18e6c8d31321a4438cb0dd1a6338970c71a63c85e8dd24416e6c8d328c528750629b25986294225432cb91923842746e9762ac31c698e129c618cf)
closed_79_36)

set_option maxHeartbeats 8000000 in
private theorem closed_79_38 : ClosedState 79 238 (0x10000000080000000000000000000, 0x40000000007e0000c00000000000000000000000) :=
(br 93
(k 6 16 0xea1bc408c312e32c5a8608d919221cc509b16a37ca50c528c3e867962136194478b51be5b8618df29c558dd)
(k 8 31 0x5a8d70cb16a5689b0dd15a3242789516a21c6c8972cc1be548d30a109a17c3488910222c3587305a1e4688d733c6e8b50468d7196678b5152418930cb1be1e46e8679421c4348590fe1842a89116a3442f8932cc35c9b1b25786886d8b30e617c368911061ac458932bc548688fa2046b8d928c35c578a11520b43288f10222c518b51ba324ab0294af344678ad0d7284598931ba588294cf05299e364af1463243a8528f225c35ca91322ac598df3043646b8df16a1be2d4609661be558dd35417c3a8d30b5284568991a236c3646d8d12bc354a31926184489312a2c44c8a30e22cc5a8d50619ae22c508d51662b4d9192344438dd31415a658c31a61d46a8a112224c528b105f1b61be5087512620420889186324b30df1aa5a85a98a15a2c45a8a10de1cc6d8d72a46e94e166374458af1b637c1be5992e09534c6b8c11b6528599461be5488118a354b7))

set_option maxHeartbeats 8000000 in
private theorem closed_79_39 : ClosedState 79 238 (0x10000000080000000000000000000, 0x40000000007e0000800000000000000000000000) :=
(br 94
(k 5 11 0x1a63041ecaf02ec8f1ba698c10c926c528d514e314b7)
closed_79_38)

set_option maxHeartbeats 8000000 in
private theorem closed_79_40 : ClosedState 79 238 (0x10000000080000000000000000000, 0x40000000007e0000000000000000000000000000) :=
(br 95
(k 5 12 0x19e498cb0de1e46b82c4931662b4678db34c18a498cb16a5d8a71561a6518d5)
closed_79_39)

set_option maxHeartbeats 8000000 in
private theorem closed_79_41 : ClosedState 79 238 (0x8000000080000000000000000000, 0x40000000007f00002a0000000000000000000000) :=
(br 83
(k 6 22 0x1a21dc3d88b0c22445c8b10b5234498a50fa3546d8354689266486a8c91a224c374990ea1dc5a8db2842746e8d5172548374ab10e12c358710ca2742987d1b6294498a11921d4468cf1526586e8d935c344d3)
(k 8 23 0x628cf19a1921946387719e528850f21ec6a89b13219221c518d51361e4668dd1ae548db0c91b21961e4a90e62644a942344092648d711222c22c730d131c668990c32846c8284db19e1e46e8d7294ad0c312a26c448cf1a2116498d711a3542a46d8cf1aa52868942364af068926214344af1421ec528db2d40cf314668d118e658679b21bc3d8d515a2d44c84c8d52bc364a10cb19e5297215e3643445c8d91862245483f32c6a8d71b61a23346a8c3172364a10688db10635c992b4ab0688d52ac428c50cd1223646e88b32c528c90a136c3b8658cd1b6294648d518a22c9b0659161d46287d1b63544b8cd28c18a4d88513a1b43b8db0c91726586a8c528c36ca51b2578558cb1462446c8cd2a43246d96a0c92843b8a31b2569621b63446e8374c529447865956156344448a52c4d3))

set_option maxHeartbeats 8000000 in
private theorem closed_79_42 : ClosedState 79 238 (0x8000000080000000000000000000, 0x40000000007f0000280000000000000000000000) :=
(br 89
(k 6 17 0xc3214578931ae1ae6c8698d91ae4b86c94619e36c449961b2354ab1ba1ae2943287b15617446875076224658d31ba508508cf2e426c6986d15a3146e86e8cb284b10cf1061846a86e9421946b8d316a36ca7)
closed_79_41)

set_option maxHeartbeats 8000000 in
private theorem closed_79_43 : ClosedState 79 238 (0x8000000080000000000000000000, 0x40000000007f0000200000000000000000000000) :=
(br 91
(k 6 20 0x688c73243e8951a61b434497186244328a51b615e1dc628c72c418e6887716a15c3286d12a30c6b8a51b65086296609d35c6d8c71626c86e8d10ca324a70c9186244538a11a25c8668d918635ca9)
closed_79_42)

set_option maxHeartbeats 8000000 in
private theorem closed_79_44 : ClosedState 79 238 (0x8000000080000000000000000000, 0x40000000007f0000000000000000000000000000) :=
(br 93
(k 6 19 0xc90ae194368a915e314618cf1aa1421943586f1aa5c86494a1721923548b12a26c6994e18a5b8b30c718636cab0a12d4518dd)
closed_79_43)

set_option maxHeartbeats 8000000 in
private theorem closed_79_45 : ClosedState 79 238 (0x80000000000000000000, 0x40000000007f0000000000000000000000000000) :=
(br 111
closed_79_44
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed_79_46 : ClosedState 79 238 (0x80000000000000000000, 0x40000000007e0000000000000000000000000000) :=
(br 112
closed_79_40
closed_79_45)

set_option maxHeartbeats 8000000 in
private theorem closed_79 : ClosedState 79 238 (0x80000000000000000000, 0x4000000000000000000000000000000000000000) :=
(br 118
closed_79_3
(br 117
closed_79_13
(br 116
closed_79_23
(br 115
closed_79_28
(br 114
closed_79_34
(br 113
closed_79_37
closed_79_46))))))
end Case79
namespace Case80
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 80 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 80 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 80 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 80 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 80 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_80_0 : ClosedState 80 238 (0x400000000100000000000000000000, 0x2000000000051140950000000000000000000000) :=
(br 87
(k 7 24 0x254488b330c2b8b70b21be4386512e38c658db0c91be354c10d51be3a4790e91a66e8324c11be458354c11be34cab0648d5304698fe1922ec748db19634c990d51be5287489518634c6d94e35c324408a91823746a86495629cc5)
(k 8 24 0x1be1be6a8db19629434c4388f0f22244e88319e1763f86f8cf324658db1c6122738d52b41926f96e1be1be2cc5d99238c6a8b725c1221e4ad1262ac618cf0ee2542cc408891ae324568b71326f8e91b65e8dd05d99219238c8d1122f43782b497176214cf1aa0d53247396e36c354698bd0da20c6d8cf1ce2ecab0679762b45e8871062ac3a8db23c3747902b0f21bc6a87711222c6d87f19e38c990699062ec148611221ce38cad0ea0bb13c7b1d25285588d11236ccb1be6086a8648699562643d8df3044b86f19e2243c8e91261be5b8c31b635c39c6197a1d26e94e1922ac5e8890ab1763c85b16e25c2949110a33c6a8dd1ce0cb294348e70832ec428739222dc6e8df3041a6488871ae214a73141866f80942085d176214ad34c1a6618dd1e46d8699d211a39c6a8cf19237cc10c11ba5b812e5687934c678b71b61cc3f8e92f434c5d98a35ca9))

set_option maxHeartbeats 8000000 in
private theorem closed_80_1 : ClosedState 80 238 (0x400000000100000000000000000000, 0x2000000000051140910000000000000000000000) :=
(br 90
(k 7 19 0xbd10e3a44985e8bb26c10e698cf32c33c438bb1ce3744d8771c652821cd32046a8df0749a637ca90d319e20438c679522ec34c77116294c30cb19e4a8d70cb12225c5288311617c4d8d70fe314af0d31c63045e8cf176538db)
closed_80_0)

set_option maxHeartbeats 8000000 in
private theorem closed_80_2 : ClosedState 80 238 (0x400000000100000000000000000000, 0x2000000000051140810000000000000000000000) :=
(br 92
(k 5 16 0xdd13633c748b311e1fc6a86a8f229c36ca512e0b51aa4888f12e29c578b318a324749be24c6b8e7)
closed_80_1)

set_option maxHeartbeats 8000000 in
private theorem closed_80_3 : ClosedState 80 238 (0x400000000100000000000000000000, 0x2000000000051140800000000000000000000000) :=
(br 88
(k 6 24 0x698770b636c6486518a1e434c7f10a1a6568d50619a64489b0439a630ca50d310e2e49709b1865e8e90d310e26c30ca512e3546d96a19225c5c88d10a30ca716e39c6e8d7)
closed_80_2)

set_option maxHeartbeats 8000000 in
private theorem closed_80_4 : ClosedState 80 238 (0x400000000100000000000000000000, 0x2000000000051140000000000000000000000000) :=
(br 95
(k 4 9 0x3a46284b8b52b41ec850c506c3a4a9166254d3)
closed_80_3)

set_option maxHeartbeats 8000000 in
private theorem closed_80_5 : ClosedState 80 238 (0x400000000100000000000000000000, 0x2000000000041140000000000000000000000000) :=
(br 112
(k 0 0 0x0)
closed_80_4)

set_option maxHeartbeats 8000000 in
private theorem closed_80_6 : ClosedState 80 238 (0x400000000100000000000000000000, 0x2000000000041100000000000000000000000000) :=
(br 102
(k 7 19 0x2743c8611ce34c4086996a0b537c9b0d319236c85132384748bb04d889152748a71ae25c4a8b91b65783546d88a24c6189b1ae2f46f8d32cc234548971aa2cc6d8538af2e439c8f0f22646f9821b623c6189b1ae186588771c22bc6084992e5286089115e2a4448e7172384c50e913a2ec4986194a25c5c89b152314bf)
closed_80_5)

set_option maxHeartbeats 8000000 in
private theorem closed_80_7 : ClosedState 80 238 (0x400000000100000000000000000000, 0x2000000000041000000000000000000000000000) :=
(br 104
(k 6 23 0x2ac248559221f43f88f17a1d4738a51963a4c10739823346194e19a458608e7274568738e1186548dd1aa24c718c9)
closed_80_6)

set_option maxHeartbeats 8000000 in
private theorem closed_80_8 : ClosedState 80 238 (0x400000000100000000000000000000, 0x2000000000040000000000000000000000000000) :=
(br 108
(k 8 28 0x3a44988305e2745d8f61f4468748cf2444b8df0bb334478890ab11225c9b1aa1d2354448df2947083e8398ce1e44888711a23c608471aa1a6528709322243846993a3a46e8df2b42ec6f8cd2c46883e8a51aa20c398b310e24c538cf1be1b4688e92dc2cc438cf15626c0f8458ba334538bb1a61cc4685d95a5f8358811be2346a8831762444d8891a23342ec9509b10c7088f1d2374a90930e62042e8951062c44d8a919a384b501e41a8426a8df156304304a716a2946e8e11d25c8e7)
closed_80_7)

set_option maxHeartbeats 8000000 in
private theorem closed_80_9 : ClosedState 80 238 (0x400000000100000000000000000000, 0x2000000000000000000000000000000000000000) :=
(br 114
(k 7 20 0x1a257871112314668bf1263643243c8df1ae33c628bb1b25585288719a35cb10d51be364a7093136314b51c21322ec588d11c25b86c8a516a33c4c8c919a37c689820930d26a8c11be35cb90d50f22344189b1022d43b8c518237c6b95212621c6a8cf1823146f8731523446c8e116e5682d4cb192384bd)
closed_80_8)

set_option maxHeartbeats 8000000 in
private theorem closed_80_10 : ClosedState 80 238 (0x200000000100000000000000000000, 0x2000000000414460410000000000000000000000) :=
(br 98
(k 7 23 0x3041641f8651822543f86f16a22c4186935c618e70cf0d217c358890c63446c8e711630c4891a1ae39cbb0e331c35caf0569ae364688c319e2541986b15e39c811a637c4b8738c71121dc6f89312e30c678871a234c7185b8d3304a5)
(k 8 22 0x17e11e38c4084d10624c698b3344338971b20678d32fc9d1be254b71ae0db176344419d21c4498ab1be38c6c86712e2dcad0b71be3a4a31ce0951666d8cf1561ae2dc478630e64e8a31c620c618d31261ae568718fa39c688df3042fc3c86b08e19c458951ce35c2fc749b624c3045799e2dc4b8d91660b7364bb18e37ca50c711620c688cf06797e5b8850d13044986c8cf27c7486088312a364749661322cc5b8c31b237ca30bf12219c418e92946b8db2d40db23ccf1be38c6389516e1766b87d0d71be3a46187d19e2d47393e0cf19c970f224c6c82dccf17619c4b8930fa1ec718c70cf2d46f8d92940f26789f1b236c8b0a51c6698608d31b230c718df2ac16e6b8df19e57836cd728cb9))

set_option maxHeartbeats 8000000 in
private theorem closed_80_11 : ClosedState 80 238 (0x200000000100000000000000000000, 0x2000000000410460410000000000000000000000) :=
(br 110
(k 5 14 0x18231c6886713e2e4518931223143445994a3a4448d9)
closed_80_10)

set_option maxHeartbeats 8000000 in
private theorem closed_80_12 : ClosedState 80 238 (0x200000000100000000000000000000, 0x2000000000410460400000000000000000000000) :=
(br 88
(k 7 24 0x1b66f84a8473a4318d708f0d639c5d8af06a1943e83f08e2246b98e1ce35c871261be36c6b8bb1263647195a0a530c458c71ae2644a86f2fc18e6f8e91b235c498748fe21cb30639be3646788b15a35c5f88527c2fc4a8b91b62cc719a61be36c698cf28c31c6d8e91ae2fcb50d7126254718d31461be35cb519e628dd)
closed_80_11)

set_option maxHeartbeats 8000000 in
private theorem closed_80_13 : ClosedState 80 238 (0x200000000100000000000000000000, 0x2000000000410460000000000000000000000000) :=
(br 94
(k 7 22 0x314688e733c498dd1be518a50dd18a34497036ce728c6f96614637c628e30c624cb10931061ac438e30e333c3188b1623d8738971321ec4887f0d63446e87190e1ce374a30e31ce374b11b6568418a312a2e43487b1be2cc7195627428c488ab076274378db0e25f85288b12619c6e9d21ba3a43486b1b621c558e31be5485187b1521f46d8e92d439c558831c62cc6f9820d13043787d1622e45d8e90ca2d45f85f92e38c374c71222cc9f)
closed_80_12)

set_option maxHeartbeats 8000000 in
private theorem closed_80_14 : ClosedState 80 238 (0x200000000100000000000000000000, 0x2000000000410440000000000000000000000000) :=
(br 101
(k 8 25 0xdf2546e8a312634cb10931d25c8cf0af1ba3d83f8df16220c698e91ba2ec1f8b31024f88f0e91ba17a37c6e8750e2244358690ba1cc671462cc3d91a1be1fc418451a62349d11230c0fe588a311238c3d89f1a633c6197e12618e4f8890d22ec1f88f1662044689d1865485e8df1ba608518931be1c43589113a1d43688f18625c23c5f8dd2041062c4cf1ba4c8891662e4548e918e5a8254639622d4d705e8b1034518a90a925c468af18230c4e8d716a568568dd0b531c4b88d0de1fc5c8d7166264b7)
closed_80_13)

set_option maxHeartbeats 8000000 in
private theorem closed_80_15 : ClosedState 80 238 (0x200000000100000000000000000000, 0x2000000000410400000000000000000000000000) :=
(br 102
(k 7 21 0x688e71762746b8678d12042fc950fa1d25985d8b328c6e8db0a51661f4568bb1fc2eccb0d71663748d0c317e2543f8db15a39c678cb1764f85687f11228c4c8cf2c42fc678710d2104738d1176274468b10d12946d97a176274498a311e2d46c8db1ae5c86786b186344c50d718a2344a83f8bb28c5c89f10e2f4598931b61f4ab)
closed_80_14)

set_option maxHeartbeats 8000000 in
private theorem closed_80_16 : ClosedState 80 238 (0x200000000100000000000000000000, 0x2000000000410000000000000000000000000000) :=
(br 106
(k 8 29 0x1162d8dd31c4e89313e1043444c89d2bc2987b1ce37c6b89519a2c46c8498b119a254b30d919a2246387b1ba39c6f8b12942b4408b10be27c388dd1ae5a85792215a2444a8d916235c6398a09730c4f8dd1ae31ca90b306a274748c51a21ecbd06b88919a598c51a2374738df3041fc2c8691221cc3a8d715e31c31c5e96a13e4486387b13e30ca91626582a4ad10e3146c8230d21dc408d70a916a3649f04e88e46895182122528e71665b82cc871ce22c1c88911a1fc6b8cd11e27c488ad13218a5785996e31cab)
closed_80_15)

set_option maxHeartbeats 8000000 in
private theorem closed_80_17 : ClosedState 80 238 (0x200000000100000000000000000000, 0x2000000000400000000000000000000000000000) :=
(br 112
(k 6 16 0x33c6c8dd19a15a354ab1461b233caf0bf2cc6f86796e093354668bf1c65a837c951465c83787716a3744b8cd1a62fc7197a15e244678b910638c668458e328c6c8bd31438c4c88519e2e43e88f17a37c5a8d919a528b1)
closed_80_16)

set_option maxHeartbeats 8000000 in
private theorem closed_80_18 : ClosedState 80 238 (0x100000000100000000000000000000, 0x2000000000605041000000000000000000000000) :=
(br 87
(k 7 21 0x658c317e35c1ca4c8951866a8b31222743787906a8e331c728a71465a832ce526c1362fc6596229cd31c236c30c6787b136384698db2b41146384b11e2fc6d89b1c21e46b9520b1204678a70cf3944d89d1b664831cb50de204618911521e4648db1ae384b70589a63541a8690e235c378b71223846d8e316632c7293e1a6254bb)
(k 8 25 0xd70d533c498b719623c30c9f07e1fc5f8678de39c718688cf18e2c44c8830bf21410a6893e1ce4587b11226c659a638431c24c9510e2cc4c87f0d31a21ac3d8b91862cc9f0c71c23543d8698d11aa2cc9f29c294708d713226c31c9f0de19c13e6994e5b96a0b91661fc5f86f1c616e5a88910235c22c488bf3547098e34c9d05c8d312a2445f8e331c738e11a22d46a94613a35c308e317233c3888b12635422ca7132384c91b61a233c4d89317e274408c91460d32d4678e72dc324c31b6294bb17a16e32c3f8cf0d51724d86490a1ec4586490621c4489f05e9925385c8b72446885e8f21aa5a86a8b91062d44f8cf10e2344a8d1162529ca16a1d44e82f1c638439cd30d333c34c738c71c25f85a9361ca5e8468b517a6186387f1c239cd50d336c6b95203b1ae1d4588e313227c6798e18e26c7388b1522447087b09a2d46889334c33ca50c72ec648db17a394ad))

set_option maxHeartbeats 8000000 in
private theorem closed_80_19 : ClosedState 80 238 (0x100000000100000000000000000000, 0x2000000000605040000000000000000000000000) :=
(br 96
(k 8 21 0xca38ccf1261d41525f8e315a394870f22545988316a17e33cc70bf19e538d70c71c67386b8a719e34c5d83714626c5a98615a1b44581316636c5d8d713a26cc90d71861d44487717638c6d8cf192394bd0cf07230c1e87110624c458b916a1cc72834cb51ca538bb0c32f42145a8b917e2ece70bf0726393e1a61345c88d10e254728bf0ee36c0bf3446b94e1c4328b915a1dc358e51b64f8cf0e519e1bcbb0731c62ec6d8e519e5e94a0b538c6b88313632433ca70d72a45d86793e2fcaf)
closed_80_18)

set_option maxHeartbeats 8000000 in
private theorem closed_80_20 : ClosedState 80 238 (0x100000000100000000000000000000, 0x2000000000605000000000000000000000000000) :=
(br 102
(k 7 19 0x26c6a8bf0bf146448d11c22641924d8c717e3544a8c11c234caf09b1263943d8c1192384378d118e568354a91c239c8f09918e39c649760fe23c5f8d51ca5e8548af10226c4e8e132c17e568bb1223044686f18e39c5c88f0bb2f46593e18e2bc3f8d11c2354b50c712232c4081514633c418d113a2fc6a9661a6394394678bb27c608bd1921c46a8b511e384a5)
closed_80_19)

set_option maxHeartbeats 8000000 in
private theorem closed_80_21 : ClosedState 80 238 (0x100000000100000000000000000000, 0x2000000000604000000000000000000000000000) :=
(br 108
(k 7 24 0xcd0de3046188d116244448a50669663f85a9a22ec31c668bb23c2ec638c111a1765286b8a51865993e34c2945a8a9116538db0448c313e2eca50e22a46d89b0ca2cc3e88117231cb70db16e354a305a96e36c9d04f9662ec698c72b435c5189b13a1ec598c31aa2e4458ad2c4728e7)
closed_80_20)

set_option maxHeartbeats 8000000 in
private theorem closed_80_22 : ClosedState 80 238 (0x100000000100000000000000000000, 0x2000000000600000000000000000000000000000) :=
(br 110
(k 6 20 0xe516e1ca2dc5a93a0b73946688f28c3345189d1c218c5989511e29caf0e52144887293e1ca334a91822b46b8609b215e6d8d5)
closed_80_21)

set_option maxHeartbeats 8000000 in
private theorem closed_80_23 : ClosedState 80 238 (0x80000000100000000000000000000, 0x2000000000700d41000000000000000000000000) :=
(br 84
(k 6 18 0xe51b62cc374b916a224368c71c22fc34c5a8db1c2394ad12a37c2e4648a70e61443b88317e224718c730c37c6e9761be22c648e514e6289f0e518a374ab)
(k 8 25 0x3946f85e8c91ca6986f98606f9725e8d31922645990e1b6374649161be4786e8c91ca30c8906f9723843d8dd10a30ca7028ce509534c3c8972f4708c91fc718618751c60b734c6d8a71c65e8dd2ec2f46e8891860ec5b8df1763947098e0bb1ca5199e09736c4388b18e22437c6396629c3e8e11ba324678e32c41ca5b8df0dd2ec0d32dcbd1622ecc719e38c9f0df0d32e47285c8fe31c438cf1c2374648e32942f46e82f4449be588b30f6264708c319e38c51956033c67324c71a62643247f0d325c3d8618c90f6458911b63843846d9ca1b630c238450fe33c5587b0b21ac3e8871ca384a30dd2747195a1a6374678e304d9a6374a31161a6568e51c236cb50e115a2544f8bb1722dc4c8c31b65f87287093a1ec4888d17e27c478a518e38c5a8bb15629cc5))

set_option maxHeartbeats 8000000 in
private theorem closed_80_24 : ClosedState 80 238 (0x80000000100000000000000000000, 0x2000000000700d40000000000000000000000000) :=
(br 96
(k 7 24 0x7f17a5385d87729451839172174378b50be2fc728518b718663831ce317e34c9d1161c62e43f8390de2542c8bf19222c7295222431c4489d12e34c618a50ee2d42f8e52b4394548c713a6e86e8c71062a44c8bf2ac3945c89d11629cc509917a31c5f86994a2d45c88b1924f8df)
closed_80_23)

set_option maxHeartbeats 8000000 in
private theorem closed_80_25 : ClosedState 80 238 (0x80000000100000000000000000000, 0x2000000000700d00000000000000000000000000) :=
(br 102
(k 6 23 0xbd304a719e264478df0fe2442e4bb09d26c448c518e1225486093e3942644d88318e558548ab2045885e8a91022c4b50b1186274518d3112244728a9182568dd)
closed_80_24)

set_option maxHeartbeats 8000000 in
private theorem closed_80_26 : ClosedState 80 238 (0x80000000100000000000000000000, 0x2000000000700c00000000000000000000000000) :=
(br 104
(k 6 30 0x1ac648850ba29c2488d1622242b8cd0f22443e8668b120c244668f61bc4c8c51ca16e4d8698e52d431cbf166274438e119e1923945f8c70e52dc5587d16a518608b3192384a9)
closed_80_25)

set_option maxHeartbeats 8000000 in
private theorem closed_80_27 : ClosedState 80 238 (0x80000000100000000000000000000, 0x2000000000700800000000000000000000000000) :=
(br 106
(k 5 14 0x27c548bd2ac2a43c88711627c4d8db18a6f8c919a2dc568cf)
closed_80_26)

set_option maxHeartbeats 8000000 in
private theorem closed_80_28 : ClosedState 80 238 (0x80000000100000000000000000000, 0x2000000000700000000000000000000000000000) :=
(br 107
(k 5 19 0x2dcbb1a2608cd0cd13a4185d92a2046e8ab0619822c4a711a2444f8a316636c708e3)
closed_80_27)

set_option maxHeartbeats 8000000 in
private theorem closed_80_29 : ClosedState 80 238 (0x40000000100000000000000000000, 0x20000000007800c0801000000000000000000000) :=
(br 101
(k 6 14 0x1b65e8af1aa3442bc4c96e16a3145e8c111a36c9112a0b72446d93a38c2ec3e89513a264208d10d12bc6a9920871224689912e3445389b1762d46f8bd294244578c7146254608c90c10fe31ca71be35cab)
(k 8 21 0x18a38c38cb50fa1a2314a71b613a1b26a8991be344468dd2dc1a2354b70da22c6c8d711236c7193e1c23646b9561be3546c87d0df1bc6e84386f1ba6b85b92216e4e86b8610d61dc458b50de38c930d51be24c3e8811ae5586d8830f21f44383b11619c6f86f9564f9721be20c4e87b15a0b135c6295e1f45b8d10e623435cab14e1a24f8dd2ec1a24f87d1ba26c4288918a2347186a8e328c35cbb0d729c5686a8bb1b6558df304172344b715a22c5d8e30dd27c374a712a1aa5586a8d12c47098e0e3304408890f622c4c8b116a36c6f8e106a93e25c588df2e437c37c539b61c44d89f18e5d8dd06089935cd1294126374bb14e274398971362dc36c9118a1be708719461b635c639721c63745c8c727c2ec708db0c65297a0bb18e688e318a21c6e82ecd11ba20c6a95e1f44885d8931c65c8578bb27c344a50d52ac3747197a1c6608559b2384c9))

set_option maxHeartbeats 8000000 in
private theorem closed_80_30 : ClosedState 80 238 (0x40000000100000000000000000000, 0x20000000007800c0800000000000000000000000) :=
(br 84
(k 7 18 0xc90e128c6886492a21c6c88b15a20c6a8cb0cb182374648772ac354688bd18236c9f0a31362543a87108a21c4189d116364499721c62e42f8db1b23447095e1c236c4288d10e364488950e237c688cb0e12bc3749f2dc3546589b1ba3645c8e31b65a8d7)
closed_80_29)

set_option maxHeartbeats 8000000 in
private theorem closed_80_31 : ClosedState 80 238 (0x40000000100000000000000000000, 0x20000000007800c0000000000000000000000000) :=
(br 95
(k 7 22 0x2741c86b0f62f43c8bb13638c5383e89515616c228af13a2d4448c714e2f4648813546587098a0c91f43888d1362d43787b1723146b8e33043846b9520b93545586917a324448c51520c13245e8b50f231c628a91b2538bb1c64f81ccd51820fc2389d0fe3143d8950e11aa5186c94e18a364ab15232c468b12dc2ac3b8911121cc5d8c917a32c4a88d15e2c4a5)
closed_80_30)

set_option maxHeartbeats 8000000 in
private theorem closed_80_32 : ClosedState 80 238 (0x40000000100000000000000000000, 0x2000000000780080000000000000000000000000) :=
(br 102
(k 6 21 0x6a8658a21a44b84095e254538c511227c638991ba3442ac6a8db2947086597e1c26486d8e12c4314498c91365c84f8b9192294bd)
closed_80_31)

set_option maxHeartbeats 8000000 in
private theorem closed_80_33 : ClosedState 80 238 (0x40000000100000000000000000000, 0x2000000000780000000000000000000000000000) :=
(br 103
(k 7 23 0x1ac2c4418d91a2578518d91ba4387706895e0dc438610e21ec2c8791aa32c9b126274638c104d96232c608d92ac32c3e8dd1b224c388c115621cc90c51366684588910a16c3c87f1362ac408b11aa36c5a8cd12a374a50448d9304588c914a334bf0d91a22d46d93e15e224468cd1aa2b46c8931463744d8b509b27c458870c9344a9)
closed_80_32)

set_option maxHeartbeats 8000000 in
private theorem closed_80_34 : ClosedState 80 238 (0x10000000100000000000000000000, 0x20000000007c0000580000000000000000000000) :=
(br 90
(k 6 17 0x3144e8750f63646e8d71aa146354578d726428c6a8e330c4f8698e31b25686989f1062746189112a598689be13e17c498731b22546b9521be528db)
(k 8 23 0x17e314718d50d90d923c3149b18619630c6993a3447184b94635436c771ae5685693e1a66e86687f11219634c9d1ae27c33c8f1c63546e94e13a1e46187310228c4986d1b23447189f1ae3745f9561361aa33c6b9b222c688d30d529c4f8bf1ba314b105f1122fc718dd0f6314314830cd1962fc678c53444586d93219a374719461a6538314a32c45582b4d327c6b8d92bc32c5586714e3646b8c91aa24c489be1ae2b432cab1ba33c688669a619a34c2e8d718a3646f95e38c1a6668af1be364b129407737cd31aa24c558750df32c418950d315a45897192374618d117e1a62343b89b0fe38c688bf0aa30c678d92bc3246a8bf1a2519660cd37c6e8d314e10232ccf1c61b62343b8df1ba57832ccf1b65f86f8772ac37cd10e31be6a81dcad1be2ac718d114e3746a93e35ca9))

set_option maxHeartbeats 8000000 in
private theorem closed_80_35 : ClosedState 80 238 (0x10000000100000000000000000000, 0x20000000007c0000500000000000000000000000) :=
(br 91
(k 6 24 0x34c6f93e0c4498951861943386d1ba25c488c906e9a65985699e32c5489b06e9a637c6b88f12230caf0dd1522bc619462ac628d5)
closed_80_34)

set_option maxHeartbeats 8000000 in
private theorem closed_80_36 : ClosedState 80 238 (0x10000000100000000000000000000, 0x20000000007c0000400000000000000000000000) :=
(br 92
(k 6 19 0x37c258cb1e43386f94e0a31926f8c522c1466f8b72cc30c6b92e26c4984b8d70ea26c9d19e19e32c258851461ec4d8a710636c6b9521b25786f96a2fc6e8e3)
closed_80_35)

set_option maxHeartbeats 8000000 in
private theorem closed_80_37 : ClosedState 80 238 (0x10000000100000000000000000000, 0x20000000007c0000000000000000000000000000) :=
(br 94
(k 7 21 0x2ccdf10636c4d8bf1a60b337c5f9621f4568dd0931621dc4a93e0d31be2ac3b9122745f8db2a42b46f99209d30c5585119237c548dd13e36ca70df14e3744f8d31b65a8698df1922ac6d96e0b137cb90b313e1e4558b71360c4538ad1922e4358db294628e3)
closed_80_36)

set_option maxHeartbeats 8000000 in
private theorem closed_80_38 : ClosedState 80 238 (0x8000000100000000000000000000, 0x20000000007d20000c5000000000000000000000) :=
(br 94
(k 7 17 0x1460c52c4c31263346885c87b34c448750c31a611a38ca30162243f8d51a2334911ae1c628c3a8d512212c3f86a972224638d32ac2645c94e0ae24c448751ae38c35c911a628cb30ab1ae29c598c31c6314bb0c50d21bc448cd32432c648691562cc5387118e0cc3b8b90d738ca5)
(k 8 21 0x35c4c89519625c668d310235438c6e8688c919a31ccb0fe26c6983747918e628d50cd0ee26c478d918a31c6a8c927cb10d912a32c7186e8cd13e1ac3888f18e3246c8d52c44894e062916648771a6192658e32243643f8588670da34c719360c73446b99a09b3446c86599a35c9f1aa244354c32ac30c648d10d122c3449b05928c3284b13218a344d511a35c344ab0d51923149f0cb192538d92bc186588671aa38c6e8324c51aa51891061916254718d327430c7198e1c65386a9b21aa2c46487b0f2374538d910e3349f0dd1a6244408cd19638cab2e411e334698e32c4288990cb1623243b98a14e3647195e1a6324910c71c6364ab0e30e327c6a8d91565c94a0e32e44d8dd1ae1ae30ccd0d51563f8374b919a528890e314a48838c79126294468dd1ae4f85c9961c6374d31461ae579660d1324638d7186244324b914e2ac718b3146374bb))

set_option maxHeartbeats 8000000 in
private theorem closed_80_39 : ClosedState 80 238 (0x8000000100000000000000000000, 0x20000000007d20000c4000000000000000000000) :=
(br 84
(k 6 19 0x2bcc90af27c374a71721fc4a8a30f209b1961ecc51c62e4378850fa2545d8a330c2e4658d1176558b30b92f438c5c83b17a1dc2c8c314e1f4448b32442f46a8c318a668d7)
closed_80_38)

set_option maxHeartbeats 8000000 in
private theorem closed_80_40 : ClosedState 80 238 (0x8000000100000000000000000000, 0x20000000007d20000c0000000000000000000000) :=
(br 86
(k 6 19 0x639ba35c2c46e9a21a24686c8ea15c598e30c927418a25cc919a2cc719462443446b85f14a38cab0d134c38ca906c8d13245995e1ba5d8599861ae38c688688b1186558689922a4bd)
closed_80_39)

set_option maxHeartbeats 8000000 in
private theorem closed_80_41 : ClosedState 80 238 (0x8000000100000000000000000000, 0x20000000007d2000080000000000000000000000) :=
(br 90
(k 7 25 0x7197a18e4e85f0ee1a44486195235c3889b0e328c628dd0d10fa14c2885f19a38c6e89b1aa5886e8bd0be538990e3146374b306f1861643e8d72141aa588c318a17c3d871912264598d72bc354669721a22c49f0b11725287195a1ba314bb)
closed_80_40)

set_option maxHeartbeats 8000000 in
private theorem closed_80_42 : ClosedState 80 238 (0x8000000100000000000000000000, 0x20000000007d2000000000000000000000000000) :=
(br 91
(k 7 26 0x688af0de2d43c85b1b235c35c6e9461f435cc30c91ba344970d124c488638dd2ec35c7f0c70fa2444b8d918635c9f0d72a44a8d31661663646997217634c5c8b32f42ec6994a1ba2cc698b90d12c4528851b253826cd117235cab)
closed_80_41)

set_option maxHeartbeats 8000000 in
private theorem closed_80_43 : ClosedState 80 238 (0x8000000100000000000000000000, 0x20000000007d0000000000000000000000000000) :=
(br 109
(k 6 19 0x12e21c54877126648cd0f2244618d31563541aa669662ec5b86a92a13a3646a94e0933245b8bb1223343c8ab1122cca5)
closed_80_42)

set_option maxHeartbeats 8000000 in
private theorem closed_80_44 : ClosedState 80 238 (0x100000000000000000000, 0x20000000007d0000000000000000000000000000) :=
(br 111
closed_80_43
(k 8 26 0x1822044486b0f21bc6d88d1aa3741ba648d518e32c6087f1b654834c6c9524f831c6e88f13e33c609925686e97618a2745487719e1b24f8bb14e354ab0c111a3546c95e1761dc418af1b62ac6a9ae1b231c698cf0d527c498dd0d32acb308718232c648910d333c5586293e36c364a70c12bcbf06798219e6a8ab1962fc6298612e27c408890fe1bc3b8a71562cc15a36cc12fc618d70c50c52fc3e88116629c4f8c31ae6386e8b31aa36c6b8bf1b25794a0ad3646986594a3146d8c32c419e6086e8cf28c3e8ad0dd2bc688d91aa1a2354a70578dd28cb10b117e5286a8c5186548db2d42943388316230c6489f0951f4558a910a29c4889d15e2cc1866096a36c6e8d71aa5c8608cf0ce28c5f8678bf2d45c8d11aa2ac588dd2f4e3))

set_option maxHeartbeats 8000000 in
private theorem closed_80 : ClosedState 80 238 (0x100000000000000000000, 0x2000000000000000000000000000000000000000) :=
(br 118
closed_80_9
(br 117
closed_80_17
(br 116
closed_80_22
(br 115
closed_80_28
(br 114
closed_80_33
(br 112
closed_80_37
closed_80_44))))))
end Case80
namespace Case81
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 81 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 81 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 81 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 81 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 81 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_81_0 : ClosedState 81 238 (0x400000000200000000000000000000, 0x100000000005150090a000000000000000000000) :=
(br 101
(k 6 19 0x8912e304488731c61fc6d8e70408b534c6d8731c6568738d32742b4738d72cc6785a97617a2446b98e16a2ec628c1122468304ad16a224588db26c4a8c3)
(k 8 25 0x17636c6b8a71ba1d2598831ce38c19e2246e9ce2543c87711637c5d8d712636cad0ad0e63744d8871be35c7489710636cb506d95a37c4c8930f237437c4b0ad25c122698e32cc37c9d14e3a4bd04b0be1cc748dd14e2043586d0fe08731c5995222439c990f22ec4d8cf0cf1b65a88d3041a65a8bb12238c6e8b310621c334bd0b517673833cbd1ce6093e1d238c6d8a70f626c378871162ec23c5a8d727c2f46f8e31b6568dd2c43746b8e90dd1d25e8790d72a42a4719260c13346e9620e7304748551762143c8751be33c970608733346e8d727cb70698df2b44e8698891b629c6e9621b633cb519a1161cc5a8bb1123a43f8db19a37c6b9520b131c4e8dd2dc15a2a4d31be3349f30c2d4678b71be24438c5a92e23438cad0792ec4186794e3a434cb317a304c5))

set_option maxHeartbeats 8000000 in
private theorem closed_81_1 : ClosedState 81 238 (0x400000000200000000000000000000, 0x100000000004150090a000000000000000000000) :=
(br 112
(k 4 13 0x568c52ec6188b15229c3d8b31b62dc6b8dd)
closed_81_0)

set_option maxHeartbeats 8000000 in
private theorem closed_81_2 : ClosedState 81 238 (0x400000000200000000000000000000, 0x1000000000041500908000000000000000000000) :=
(br 85
(k 7 21 0x1621be6b8751061fc5d8699ce3744886d86e91e33c629821a637c6d89110638c6b832cd3314870c116238c6f9161ce3d8698df17636c6e92a1827486b8cf1ba34c9d0d31be2546d8c51d25e834cb118220c1589911639c678df12a2f4c70c118a5b84e87913e1d4438e719e35c6588916a618e1)
closed_81_1)

set_option maxHeartbeats 8000000 in
private theorem closed_81_3 : ClosedState 81 238 (0x400000000200000000000000000000, 0x1000000000041500900000000000000000000000) :=
(br 87
(k 6 19 0x3a46e8910f626c6d88d11635c04a91a409d2668668dd2cc2ac6e8db2643a45586117a2446d93e39c38c6e96e3841321ac539ba39c5e8e311a36c4f8cd30430c3e8951c2658558c114e10c0e86d0f235c4789317a37cc5)
closed_81_2)

set_option maxHeartbeats 8000000 in
private theorem closed_81_4 : ClosedState 81 238 (0x400000000200000000000000000000, 0x1000000000041500800000000000000000000000) :=
(br 92
(k 7 22 0x39ccd1ba31c4c88b0cd27c498cb0cd1fc6f86f98619a31c658db1ae4a86d8cb2d41ce668c726c36c6389316a30c6f8951ae5484888113632c738db2b432c748b3314182668e719619a5a88f18a37c970c31d236c6e89719a5886f8db1ba558e1)
closed_81_3)

set_option maxHeartbeats 8000000 in
private theorem closed_81_5 : ClosedState 81 238 (0x400000000200000000000000000000, 0x1000000000041500000000000000000000000000) :=
(br 95
(k 6 20 0x718e916631c448b713639c6e834c851ce548e10e7204176668dd16a33c718e127c374698e12b434c6f8cd1c26184c8d32740e9334812bc384cb0cb1ce264709721ba314ab)
closed_81_4)

set_option maxHeartbeats 8000000 in
private theorem closed_81_6 : ClosedState 81 238 (0x400000000200000000000000000000, 0x1000000000041400000000000000000000000000) :=
(br 104
(k 6 18 0xce2e47389309630c588e10b718e2645888d1ce2f45c99a19a20c3f87b12229c4f8db11e26c658e12ec2f44f8a719a1bc3e89d17636c658e911a31cc10cd31430c5f8609722347095218e568e3)
closed_81_5)

set_option maxHeartbeats 8000000 in
private theorem closed_81_7 : ClosedState 81 238 (0x400000000200000000000000000000, 0x1000000000040400000000000000000000000000) :=
(br 108
(k 6 19 0x6e8e119633c31c8711616a548b30dd2e42e46e93e19e448708b924c688df0951321dc7083316a2ec6e88b19e5585c89f156344638bb0fe2cc4d97e1365b85f8cb1a22c45e8b71ba4b8e7)
closed_81_6)

set_option maxHeartbeats 8000000 in
private theorem closed_81_8 : ClosedState 81 238 (0x400000000200000000000000000000, 0x1000000000000400000000000000000000000000) :=
(br 114
(k 7 22 0x1be5c86295633c6c84c8f61b2344619121724e8628d91a23847f11e18a5385f90617237c5387b19e27c871362cc4b8d70689262144e8390f61e44084111232c6c8b319e37c418c52b41c26c8cb30420c468e11a22dc608c51ae5485687f11620c4489b1563046c8c51522dc6f9621722bcbd)
closed_81_7)

set_option maxHeartbeats 8000000 in
private theorem closed_81_9 : ClosedState 81 238 (0x200000000200000000000000000000, 0x1000000000414422014080000000000000000000) :=
(br 92
(k 6 15 0x3f8c91be2ac2f86f8bb16e4c85e8df29c6b8458db1ce3448f0751ae2545b88311e37c6c95e1be3a47d06d9ae2f4698d911e508b50a733435c4c8a71d2344738cd0fa2acc1)
(k 8 25 0x3c87d13634c0f25e8851a6294739a21ce33c749b206797a6f8871a63a46d91623c33c6f8950a71a22fc3a8e30d126c5988310e1be528911a65e8d92bc6b86f8e91ae21c7388f1a638cc90cf1c60e92f46795e2ec478d71b2498738952dc17a6f8649d23645387490a25c718598e312e214468e91b25b8448d308238c6899e62833c689ce1d44a8e31be3a44288f0e71b23a4bf15e35c5b85b98a5086f8d311a214748b70b73146b85b8af0e6264c92ac3a47187196e31433c870b718a35ca10b71c6344ab0e919e2dc3a4a11c6458851be3646d96a0de1ec4688712639c5b8d718a17e5289b1061d2598db11e17a538c91c666867863192224328751a62dc33c870ee35c35cb30b517a1d4a705b95e628648a51a239c6792619239c8f0c51ae2f47386796e5086b8a511e20cdb0cf16a314ab0931021f4738d11662f43a8db11e2ac718c9334c1))

set_option maxHeartbeats 8000000 in
private theorem closed_81_10 : ClosedState 81 238 (0x200000000200000000000000000000, 0x1000000000404422014080000000000000000000) :=
(br 112
(k 4 12 0x2dc6f8ab1764988511a2cc2fcaf0cd284698d9)
closed_81_9)

set_option maxHeartbeats 8000000 in
private theorem closed_81_11 : ClosedState 81 238 (0x200000000200000000000000000000, 0x1000000000404422014000000000000000000000) :=
(br 79
(k 6 18 0xcf0c92bc458751022247385e9662fc6d8344e93346b86b8db1662ac7487710e334c10931923a4598db2d43342288b08218c498bb0ea37c748b52dc6c86b8db0ea5c8e1)
closed_81_10)

set_option maxHeartbeats 8000000 in
private theorem closed_81_12 : ClosedState 81 238 (0x200000000200000000000000000000, 0x1000000000404422010000000000000000000000) :=
(br 86
(k 7 22 0x19218a37cab1a62e4688c10bb33418a35c7194a1923f8498b21744686b8f61925c8e110612c3846490e578608d31023344688b0ea224478e11ae4f85e8bb2fc2ac5d88f10e254498a517218c4689b1a2384d90d11c637c3288711212c468d715e5086f8d72d4136698c939c2e44f8cd1ce37cdb)
closed_81_11)

set_option maxHeartbeats 8000000 in
private theorem closed_81_13 : ClosedState 81 238 (0x200000000200000000000000000000, 0x1000000000404422000000000000000000000000) :=
(br 88
(k 7 17 0x668df2f42ec930cd1ae37c9f08f1022cc4f87b1b61bc6690a1c633c528651ae1ae4f85d1b65786f8af1763346b9721be334e10e912e23c5c88b0de37c6d8e128435cd90cf1c637c6b9320bd3046c8e11c61345c8df29c2f4508e91b224c4d8e11be36cb5)
closed_81_12)

set_option maxHeartbeats 8000000 in
private theorem closed_81_14 : ClosedState 81 238 (0x200000000200000000000000000000, 0x1000000000404420000000000000000000000000) :=
(br 97
(k 6 20 0x8b102384608d313e2b4448b90523346d8771322dc688e703446995a33caf0d22146c8e91ce2e44b8b516e2646694a1a25f83b8db17e334a7)
closed_81_13)

set_option maxHeartbeats 8000000 in
private theorem closed_81_15 : ClosedState 81 238 (0x200000000200000000000000000000, 0x1000000000404400000000000000000000000000) :=
(br 101
(k 7 20 0xbd0e710238c458d71be3849f0d72c4324488770e234c4b89912a38c891361621d44789108e14c6989b0ee384739720d32f45d8cd1c238c7395a364384378e714e5f86b8b30ea2fc7094215a3645386512a578608a716226c6b8df1ce364cf0b314e2c44b82b11a26c6f8d915a2e4b50e719a2b4c3)
closed_81_14)

set_option maxHeartbeats 8000000 in
private theorem closed_81_16 : ClosedState 81 238 (0x200000000200000000000000000000, 0x1000000000400400000000000000000000000000) :=
(br 110
(k 7 22 0x2c46d84d8cb1b2578698a521c2f45f0a51964786d8bd11a23ca70db2d46f8e119a0a72f4668cb15a3845a8df1b24a8538db19a23c5c8df1b24186c90a18634c5689b1be4b8528c32fc1165e8b91862d46d8b11be3849f0bd16a34c668c11d236c4d8770b127c6f88514a2fcb30b3162234478df1b25082345697a30c4c8bf1c2558b7)
closed_81_15)

set_option maxHeartbeats 8000000 in
private theorem closed_81_17 : ClosedState 81 238 (0x100000000200000000000000000000, 0x1000000000607c00170080000000000000000000) :=
(br 87
(k 6 18 0x18a668a718239c368cf1361dc458b71c238c3347094239429c458c31ce3345b8771062146289b3243143b88f17e39c698951c238c9d0cd1863946284f0c238cbd)
(k 8 24 0x126548d113617e2ec5b8e11a25387385f0d224c4d8e10e1334a104a8c32a46089b0d118e668e12342fc4d8450ee1946188d04a34c5b8a71c63f85d8c112e24c3b8c71c21ec7187921c12a538b70e712a4d8370ca1843048d186344c90c31c238c648c721406f19e6494230c3b88f17e2dc30c689527286888909a3246788f10a2fc2786994e1822a4e520c30c648b71c23348b0c70d12ec3f8250fa2dc4785b97e384418d32741ce1dcd119e22c4489d0d223c718e50cf214648648e12ec3246788f30ca50d111e34c618c71921925b8e51c614a3346897e0c72149d2ac29c458538ee1945b85d86d16e1fc3b82b2743048310a16e194498d125c1a21f4cd1925585d8cf1ce23c7194a2a45f8e51865e80cd294bf16e31c930e32144d8719520c724c4294e2f4c5))

set_option maxHeartbeats 8000000 in
private theorem closed_81_18 : ClosedState 81 238 (0x100000000200000000000000000000, 0x1000000000603c00170080000000000000000000) :=
(br 110
(k 4 11 0xcd17e2445485b94a2345585e92a304618e1)
closed_81_17)

set_option maxHeartbeats 8000000 in
private theorem closed_81_19 : ClosedState 81 238 (0x100000000200000000000000000000, 0x1000000000603c00170000000000000000000000) :=
(br 79
(k 6 14 0x31c11a5f8e13043f8e511617e23c488d31c6394ab0850fe1a4718e51c26284e8c511a394b706899a3047297a17a33c708c51022dcc30e32bc334dd)
closed_81_18)

set_option maxHeartbeats 8000000 in
private theorem closed_81_20 : ClosedState 81 238 (0x100000000200000000000000000000, 0x1000000000603c00160000000000000000000000) :=
(br 88
(k 6 17 0x11a23c718c30fa1ca1e8e119e1c234c718cf2bc394dd0678d32bc9b06995e2146893a18a274478e319e25c6e93e1ca5e8398d10e52dc3b89310a1ca2746995e1ec478551ba1ac718e117a30ca1)
closed_81_19)

set_option maxHeartbeats 8000000 in
private theorem closed_81_21 : ClosedState 81 238 (0x100000000200000000000000000000, 0x1000000000603c00140000000000000000000000) :=
(br 89
(k 6 19 0xcd26c4889d18a384608708e71a2408648fe15e4a8638710ea1a4608951c2508628e11ce33ca70cf1c26e8708cd1ca5b87392e0c5334308bb0f21944b8271ba3945b8e719e4f8728e11825881bc5d90a528e3)
closed_81_20)

set_option maxHeartbeats 8000000 in
private theorem closed_81_22 : ClosedState 81 238 (0x100000000200000000000000000000, 0x1000000000603c00100000000000000000000000) :=
(br 90
(k 5 11 0x2cc548bb3343446e8e73044e8718b3294588609a61a6374c308f182344528af0f625c6e8528dd2cc9f)
closed_81_21)

set_option maxHeartbeats 8000000 in
private theorem closed_81_23 : ClosedState 81 238 (0x100000000200000000000000000000, 0x1000000000603c00000000000000000000000000) :=
(br 92
(k 6 17 0xc7324708a90e125c23ca70fa374394538e12dc69831ccd0fa23c810dd1ce384bf0dd1922cc6294a18a324538e72f41ca5b8bb1c23146995618a2cc738c727c16e374e51c234cb1)
closed_81_22)

set_option maxHeartbeats 8000000 in
private theorem closed_81_24 : ClosedState 81 238 (0x100000000200000000000000000000, 0x1000000000603400000000000000000000000000) :=
(br 107
(k 6 18 0xc72cc4186b08d29c4385a90a1622dcb912e2fc29c931ce0b92742d4b11ce224618b327c2e4ab1ba33c528e3)
closed_81_23)

set_option maxHeartbeats 8000000 in
private theorem closed_81_25 : ClosedState 81 238 (0x100000000200000000000000000000, 0x1000000000602400000000000000000000000000) :=
(br 108
(k 7 25 0x14a2d4dd1822f4728970be2ac4488f10221cc31723446284e8b51621fc2087309a1bc558c51863444496e1723046288d12e2d4388e50609865e8851621ec5593e18a6386e8c12ec2d45887f1a23945c8bb1ba50819c6298624c2087710622c268b729c16e2840a81b0ea2042082f1a223c7293a2545d8c714e598e7)
closed_81_24)

set_option maxHeartbeats 8000000 in
private theorem closed_81_26 : ClosedState 81 238 (0x100000000200000000000000000000, 0x1000000000600400000000000000000000000000) :=
(br 109
(k 5 13 0xda2bc3149d0d727c7086294a2cc5d8a119e1b22845d97a1666e8b1)
closed_81_25)

set_option maxHeartbeats 8000000 in
private theorem closed_81_27 : ClosedState 81 238 (0x80000000200000000000000000000, 0x1000000000700c80220800000000000000000000) :=
(br 87
(k 6 16 0xd1324478bf15a1e46f8b51b61be34c4587511e3847293610e2ac709061ca36c568b71063846f8dd2e41a24d89313a20c4799a17e324618ad19a264709821c2304698b91b61f49f0294e116e608db1ba34ce3)
(k 8 26 0xe51c226c4995a1a631c6f8dd1ca384a906395a2e47b10615a394a10cb0d61ec418a1136334648d31fc0e52a46387b0d22241f84f11e3a8a119a244c10e51523746087b1be3347089b22c244438ad1021a61743587109e2643f9822e4418e129432c478e11521ec418cd142264ab0ad0d629413c35873122294c117220c1c24788b1263f89b142264bf09917e1fc6689b0d628432c5f8c71c2294ab3443247289b17e1ca4c86497215a2fc548b91be528dd0508fe55855906244304d12f42e4568708c33046686f8c11a25e8d32742fc6f8e11ba2744b8ab15a5a87289b11217a688b50c71ca558a50c1384b704797a0ee20c5c89b0fe24c4e89912e284e51a21ca698638d12dc6f9b618224c2a8d30d32a4448b51322ac4285a92e1925b86993a3846d8dd38c0931a2528e516e6086499a2d42d4708dd1b6394ab0d338c2dc608d32f4384688a916a2647197e0f636c728111be23c6e8bd2e49f))

set_option maxHeartbeats 8000000 in
private theorem closed_81_28 : ClosedState 81 238 (0x80000000200000000000000000000, 0x1000000000700c80220000000000000000000000) :=
(br 83
(k 7 20 0x1ca34cad19226c398af1061ec6f8b90698ea22cc113a18232c4788911a244cd0ad0f226c4b88b1122144e8db1ba384579c60d3116394c11be508374e510a2444e8ad1be2e44d86b2fc36cb70c116e2fcd10d119a37c418c91362dcbd)
closed_81_27)

set_option maxHeartbeats 8000000 in
private theorem closed_81_29 : ClosedState 81 238 (0x80000000200000000000000000000, 0x1000000000700c80200000000000000000000000) :=
(br 89
(k 7 22 0x136639923747195a37c5f8911c22f47288307299238c7095e36c34c9d1a21be3946e8e11c6264b7030856114378791c22a44488f1be21c5a8a11ba274b90b71c2374a70e511e1a46d8811c23746f86d96a11a4e84e8dd2645c9961a62f4688bf16a38c9f)
closed_81_28)

set_option maxHeartbeats 8000000 in
private theorem closed_81_30 : ClosedState 81 238 (0x80000000200000000000000000000, 0x1000000000700c80000000000000000000000000) :=
(br 93
(k 6 15 0x658db0cd1b65c84c9262943f8e11561c631cbf0db1722fc6694218e37ca907516e334328a130431c448a91262946d9861c63846f8cb17e538dd)
closed_81_29)

set_option maxHeartbeats 8000000 in
private theorem closed_81_31 : ClosedState 81 238 (0x80000000200000000000000000000, 0x1000000000700c00000000000000000000000000) :=
(br 103
(k 6 19 0x5793632c718718d32d44788b13e16a5287195631c4685a9a21a623c618d12f43446986588f3244f8e32cc5f819a698c313a38c5a95a22c5f8ab1ca344a10659325d8668bd142344a7)
closed_81_30)

set_option maxHeartbeats 8000000 in
private theorem closed_81_32 : ClosedState 81 238 (0x80000000200000000000000000000, 0x1000000000700400000000000000000000000000) :=
(br 107
(k 4 8 0x1a6334498a717633c6d8e3)
closed_81_31)

set_option maxHeartbeats 8000000 in
private theorem closed_81_33 : ClosedState 81 238 (0x40000000200000000000000000000, 0x1000000000780502080800000000000000000000) :=
(br 94
(k 6 16 0x18e36c9b2845c85c8fa2b46e8d90cb2fc26c5c8d91622b46e92e1b6374a50b91b65986f8cb14a2cc6c93a1b6374568811362c4718d92bc2b4288bf1763049f)
(k 8 22 0x1ba5286b0ca1e4588db0dd17238c6d9362ac4e86e8649622e4df0678891b2324498dd10231cc10bb0ba2742d88512638c6f87718e5885d8d712e2046f9724c8468dd1be2fc6c8872cc2cc6c8e31b635c2fc649be32c8b0d90df2e4374b318e3042646e9c63e83d8ab05c9be4589d16221c528b31b22146d9c21be30433c7189b1b665893064996374718db1c21923746f8cf2ac6c9421be5c8d72a41ae4289d1122cc6c87f1c633c33c6c8e31f433ca119631c2e47091619e5495a0c136c4e88f1be32c5f8e30bf3243245c956192548608df2c436c5f99e2b4c50c907218c558e318e1325d8e117e19e36c6b817086194639821b236c708ad1ae38ca90e31926293e0df2843e88919e32c18e718e1294384659321be588498ab32436c558d71c63849f0cb1362e47098a364af))

set_option maxHeartbeats 8000000 in
private theorem closed_81_34 : ClosedState 81 238 (0x40000000200000000000000000000, 0x1000000000780500080800000000000000000000) :=
(br 97
(k 6 19 0x1be5c8c12a4448cf11a35c5d86b8bf27c2e4c910a182658608db17a33c5f86c99627c2fcc92942e46c8cb14a32435cbb1c24e86f8cb2ac2e4708db0e127c6f8c519e2ac4e86d94a5685c8c91b6384c70e1132364af)
closed_81_33)

set_option maxHeartbeats 8000000 in
private theorem closed_81_35 : ClosedState 81 238 (0x40000000200000000000000000000, 0x1000000000780500080000000000000000000000) :=
(br 83
(k 6 14 0xdd1ae196638bf1c219637c598e1324324bb0bd17e3749d0d713638c5f9821c635c7095a136384568d91522fc6098a0731822f8490ea1f4628314cb0fa4e8e10e12b4578db0e131cc3)
closed_81_34)

set_option maxHeartbeats 8000000 in
private theorem closed_81_36 : ClosedState 81 238 (0x40000000200000000000000000000, 0x1000000000780500000000000000000000000000) :=
(br 91
(k 7 20 0x638d90c10fa37c359721ec498dd1c6182204428df2fc26c9505111a37c6789d1622e4638951b65986f8db38436c7088711a3748b0d91422ec2a88d16636c7094e13a234314bf0e6182539861c22fc5e8b31b220c384a116233c6e8e32a42e46388513a2a4458650a237c5e8bb1b638c6e8608e12cc9f05f9c238c6289d19e1723a8c711a558558e1186364af)
closed_81_35)

set_option maxHeartbeats 8000000 in
private theorem closed_81_37 : ClosedState 81 238 (0x40000000200000000000000000000, 0x1000000000780400000000000000000000000000) :=
(br 104
(k 7 22 0x639262bc4d87f05c9c24388111223c1922f9063644685d8c719233c4d8811b258837cc911a3848b0bb07b0de5788718e1e43e8d91262b470942192234418550f62c44488111e538618e1172548468e12cc3645d8930ca2543588b11a314638c314e2ccb706c93629c3f88917231c478b3304192458e10be2dc478b31824f8658730c90344389f0721ec5888f18226c6c8b918e384a5)
closed_81_36)

set_option maxHeartbeats 8000000 in
private theorem closed_81_38 : ClosedState 81 238 (0x20000000200000000000000000000, 0x10000000007c0400602000000000000000000000) :=
(br 79
(k 6 16 0x384b706c96e6288f0df2cc1be688e12bc5685b9ba0b7364528ad18e2043c8e12fc21c4a8df15e12c3f8c71b62b43c8811a2658cf0d31b235c708dd2a42dc6583d0da2546e8bf15a1ccc9)
(k 8 22 0x1626886912e244498b337c6d8d71b20dd2c46886e8cf1a226c6c96a36c2444a95e274b70d131c1423446796a31c6d9820e12dc688d31260d12dc6095e2cc3a83446c89d2dcb10b11b65a8df1ba52823c679a60f43687510e1fc6d8df18e3646b9521b63846c8c71be2c4528891ae374ad06e9a631c4e8891ae1ba6c8830d31c235c6e96e2bc528df2fc1c2528d111633c6985f8cf2d424c6c92e1945985b90a0d92fc698cf1d44d84d8d71c25084c8e121c33c6b95a19e2b46b95223c34c6796262831c9310a16e34c9d13616e6c8378d10e2154628d7106568638d312a1ec0b8471b21b4378b10e624c6b8a70ee344a11ba182528638c52fcc9029cdd2c45f8678c92844c8971362a46d8c10af19e1f4688a1152568c706995e364608ad1923444c86997e2a4a50cf314cb))

set_option maxHeartbeats 8000000 in
private theorem closed_81_39 : ClosedState 81 238 (0x20000000200000000000000000000, 0x10000000007c0400600000000000000000000000) :=
(br 85
(k 6 19 0x374cb15a438850ee2fc628d71921be314d90d91ba4c837c6e9a6364970c918a18a6c8ad102344a51c207f11e628dd0cb33c314a110222c708d72a41be688c519234cb50c91ba1f4628cf13235c37cbf1c25b8db)
closed_81_38)

set_option maxHeartbeats 8000000 in
private theorem closed_81_40 : ClosedState 81 238 (0x20000000200000000000000000000, 0x10000000007c0400400000000000000000000000) :=
(br 93
(k 5 11 0x1c2608db0d71b65685698e1823145b93a2c42b4cb0d927c6e8df)
closed_81_39)

set_option maxHeartbeats 8000000 in
private theorem closed_81_41 : ClosedState 81 238 (0x20000000200000000000000000000, 0x10000000007c0400000000000000000000000000) :=
(br 94
(k 7 20 0x37431cbf0f6264374b713a2bc498cf0b737c33cc10b726c688648d91762fc6e96a12219c2c87913a1d4688c50c52ec5689f19616e314a916a1dc3e9560cb192638df17e2d46e94216a2bc508930ee304628cf2c42844c82f1822dc438bb13e1245885f18a374b3)
closed_81_40)

set_option maxHeartbeats 8000000 in
private theorem closed_81_42 : ClosedState 81 238 (0x8000000200000000000000000000, 0x10000000007f0c00a60800000000000000000000) :=
(br 87
(k 6 20 0x4e88f18a18a5e87714a24c324688b712633c628c327c4a8590ca264468588c50ca3744e97218a2ac5b8c31ba1943a89528418a648b914a568628dd0ee164238651322544693636c6c8d3)
(k 8 22 0xf8951b61b4028391b231c33c9f13a1dc3d87d0931025b822cdd14a1b46d8c712e334698811a21cc1ba658d914a2dc6d93a12e3346993e264b106e8f25483646e996196364b10639962649d14a36c5b9560da2244685b0fa25c6d8cd1a61ec6c8dd0c70b61f4488971a6374b712a19a3746c8992ac549421b6204688730c71863146d93a33c498314931b24f8a907708e1643e8dd2944a8ab1065683346e93e1b432cc30cb2ac398324c50fa3746c9421ba30c5b8d32744a8509322b43745b8830f62645594a0f25497216e3144b86891e1d4344cb0d317225c2b89919a186638b7284344258cd0fe0bc638b70ea20cab0cb2941723c9521962646886998a2a4b10b90da30c628a50ee31c3a8a10c52c46c8a92b4bd))

set_option maxHeartbeats 8000000 in
private theorem closed_81_43 : ClosedState 81 238 (0x8000000200000000000000000000, 0x10000000007f0c00a20800000000000000000000) :=
(br 90
(k 5 18 0x344cb1261644f8951861ec6e89914a12a4d8b91422b432c618c92a4668db)
closed_81_42)

set_option maxHeartbeats 8000000 in
private theorem closed_81_44 : ClosedState 81 238 (0x8000000200000000000000000000, 0x10000000007f0400a20800000000000000000000) :=
(br 107
(k 5 19 0x13a3644a8911362346e8c316a1864c8a110e204638ad15625c668d3)
closed_81_43)

set_option maxHeartbeats 8000000 in
private theorem closed_81_45 : ClosedState 81 238 (0x8000000200000000000000000000, 0x10000000007f0400a20000000000000000000000) :=
(br 83
(k 5 15 0x19e5786896e36c36c6e9421ba5a87d17a0d933c6d8dd2b423cb10d71ba6389719a1a26982f4699a2374b9)
closed_81_44)

set_option maxHeartbeats 8000000 in
private theorem closed_81_46 : ClosedState 81 238 (0x8000000200000000000000000000, 0x10000000007f0400a00000000000000000000000) :=
(br 89
(k 6 18 0x18a33c3c88d17237418a658d92c44b8a90d9172538991b61b65086c95a18a33c6686d1425e86b8db2bc2f46d96a19a34c4486d19e314578b50c236c9f)
closed_81_45)

set_option maxHeartbeats 8000000 in
private theorem closed_81_47 : ClosedState 81 238 (0x8000000200000000000000000000, 0x10000000007f0400200000000000000000000000) :=
(br 95
(k 7 20 0x5b8bd0fa30c668d31ae1443d8970fe29c13a29c4b97a1f42e8511321644786d19a5c85e96a2a41725e8a913635c5b94a192234398b512a3342085b11235c5295a1a6264b30cb1a26381264a9a232c3a8d918e294568c31ae334ab)
closed_81_46)

set_option maxHeartbeats 8000000 in
private theorem closed_81_48 : ClosedState 81 238 (0x8000000200000000000000000000, 0x10000000007f0400000000000000000000000000) :=
(br 93
(k 0 0 0x0)
closed_81_47)

set_option maxHeartbeats 8000000 in
private theorem closed_81_49 : ClosedState 81 238 (0x200000000000000000000, 0x10000000007f0400000000000000000000000000) :=
(br 111
closed_81_48
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed_81_50 : ClosedState 81 238 (0x200000000000000000000, 0x10000000007e0400000000000000000000000000) :=
(br 112
(k 8 23 0x2d46b8db06f99a1ec428d91923746b9561b6374b90d31ae5886f8dd2ec3344b89b1a615c388b512a364c10d130c2d4698b10dd2ec6d8d10cb2042c4c11864f86f8d719624436c658d7284568c30b10f21cc348c31264f8b90d126c608d92bc2945687b1862e4364af10a2c46d88719a1b230c6d92e324688378bb0f6264438b51623246193e6285687d16a33432c3b8db3143146b8c32e435c659521be1cc5c89926c6e86f88f1ba35cb103c92e17c548dd2ec6994e07516a6f8c90cb31421c5a8dd25c2b4811a214a2745c88b13620c4887913e1a44685d0da154608d918a578658db12a3744b94216a3245d8d312a374a72cc304304a917634c6e8628db25c1b64294a0dd24c9f0b918a30c408dd2bc374a10db1ae1ecab1665b86886896a34c4683911e12a568c10931a25d8ab13e35c578c50bb2ccbf)
closed_81_49)

set_option maxHeartbeats 8000000 in
private theorem closed_81 : ClosedState 81 238 (0x200000000000000000000, 0x1000000000000000000000000000000000000000) :=
(br 106
(k 0 0 0x0)
(br 118
closed_81_8
(br 117
closed_81_16
(br 116
closed_81_26
(br 115
closed_81_32
(br 114
closed_81_37
(br 113
closed_81_41
closed_81_50)))))))
end Case81
namespace Case82
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 82 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 82 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 82 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 82 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 82 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_82_0 : ClosedState 82 238 (0x400000000400000000000000000000, 0x800000000051040000000000000000000000000) :=
(br 96
(k 7 23 0x1c6438af39c5b8db1aa1c62343d88f0ea39c658d328434c558db3143487386f0fe3545b87110a2f4638f2344678e90831b63447495219e32c639721b634c0e87f0ea1bc408b7152274298e919e5d8508b51562e4689361a620c748c51522ec3787b1aa3446d8b70cb2bc9f04b9a638c738c70823a44589f1723446d95a1c62dc4d88d12e2d4748d51b6588df)
(k 8 30 0x4b8f26587f17e3a4628cf1362cc458e30d621c2fcdd0b323c3a49505f95a3a4c31561962cc438bf0da4c8698ab1161b6508970ee0bf34c7f13623c32c6292a15a5c8658d52344f8b71d26f86f86f97e1a6598c316e548d705e8d51ae6f8d32742dc628990912cc5f8cb0df25c34c6f8770fa1ac5b8c328437c9f1ae36caf0659a637c37cbf10e17e4d86f8e320c34ca911e35c7487489127c4b8db2d419e698df0a10ee32cc51ce12e5a89b15227432c628bf1b62144e8e91525987493e1022a4af1ba5d82447399637c6a85c8811aa2a4bf0ab10e4c8b712a33c34c6583b13225c6a8bf19e5685497663832c5a8d51222ecdf0670a91767386512e37c5f8d531c37c37cb910e3543f8831b64e8e90df15a3a4448498e91124f85f16a30c6389b176698dd2c42ac738b111624c5489b08e12a47869172214718c31ae2b4d1))

set_option maxHeartbeats 8000000 in
private theorem closed_82_1 : ClosedState 82 238 (0x400000000400000000000000000000, 0x800000000051000000000000000000000000000) :=
(br 102
(k 7 20 0x6896e37c6a89136c3f86d8bd2cc638344af17a23cc30670f24d8749261662bc5e8c334c2dc5e8b51aa31c489321d237c5e8db0d51b6598411862bc4b8d71a25085b89712620c4c87513634c5a86d18631cbb09315e244508bb1323446998a15224c6996217634c7486d8af2846f8d518a608e3)
closed_82_0)

set_option maxHeartbeats 8000000 in
private theorem closed_82_2 : ClosedState 82 238 (0x400000000400000000000000000000, 0x800000000050000000000000000000000000000) :=
(br 108
(k 6 16 0x498d31aa1bc688cd1520bd12a698931523349f0b92cc26c5896e166354488891be334468b92843a4438439422744b84c92a0cc3b86391a2e4ab0169a62ac5c96a1a63a44f8c70d22d4558cd2ec6e8e7)
closed_82_1)

set_option maxHeartbeats 8000000 in
private theorem closed_82_3 : ClosedState 82 238 (0x400000000400000000000000000000, 0x800000000040000000000000000000000000000) :=
(br 112
(k 6 19 0x5c8a10ab364688b30608991266689f1221b46c95e1fc16e668e915a2ac658d92142dc5995233c1d2608cd136264498d90b71f42f8a91662acbb0d919a33c5d8b32741fcb10db2d46b8dd)
closed_82_2)

set_option maxHeartbeats 8000000 in
private theorem closed_82_4 : ClosedState 82 238 (0x400000000400000000000000000000, 0x800000000000000000000000000000000000000) :=
(br 114
(k 7 24 0x32c709422a4688384a12bc3c8890af1f44a89d18e2f45c8df06799637c6b8951c22e43845c8fa2144e88b18e558d908319e598659861c22bc458d916630c9f0b917a1ec4488f08233c4c8c1142364708b30c320c6a8df2b43844289513a37c4c8b30f631c578c32ec2a45988312e31c5d97e17e31cb1)
closed_82_3)

set_option maxHeartbeats 8000000 in
private theorem closed_82_5 : ClosedState 82 238 (0x200000000400000000000000000000, 0x800000000430208504100000000000000000000) :=
(br 96
(k 6 16 0x6b8db0db1ae5b89b19a28c5882fc851ce3c8678e90ee538c51aa1aa498498739623545b88d25436cc902c49535c738d10cf29c6a8c917e578df)
(k 8 23 0x668dd1b623435c6d8e91ba5d86c8d51ba5186d8cd1ba4d86f8d51d21123786f8663747d0629b24086c9320b1364498dd1be4b8354cd1361cc4b8991761e44e8dd1be36ca70b31ae29c850db1d23746b9520931b237c6e96635c6d96a0991ae2d44d8bb14636cd90dd214364970d72a44a96e17635c518db16e2d4649ce0c92147386d96a3742cc7d12e28c4a86d94e2c4bf0cd1ba16a3346d8d53642447712610629c198751b63349713211e354a30972a41ba4297e39cc30b51ce24c5b87712a37c2fc588d72a42dc6f98a6786a8cd1ce2fc2d4cf0cf10e3744e8e712a2fc4d8db19a539a20c9124738b106f98a2cc6a8c31b63744c91617e4a839cd51b62fc810619aa37c648d71262144c92e33c3546486910e33c6d89517e274d10478d73146e96e364af))

set_option maxHeartbeats 8000000 in
private theorem closed_82_6 : ClosedState 82 238 (0x200000000400000000000000000000, 0x800000000430208504000000000000000000000) :=
(br 80
(k 6 15 0xd716e2bc3e86a8db30c3d8668dd2ec3544488312630c668d91be2ecc50c339c2645a8e733c2bc4a8c319a688748b71b65f833c5f9b63446a8c51be24cc1)
closed_82_5)

set_option maxHeartbeats 8000000 in
private theorem closed_82_7 : ClosedState 82 238 (0x200000000400000000000000000000, 0x800000000430208500000000000000000000000) :=
(br 86
(k 7 22 0x254668910b63643348908a1fc7486b97620435c9914218a6a8648431ae2546c95e192428dd0d718a2842388d11237c738dd2dc36c5b97e1162c4428c50fe39c6698616230c3b87f1362fc6f9820c918a284428472bc6e8cd10e26cd1)
closed_82_6)

set_option maxHeartbeats 8000000 in
private theorem closed_82_8 : ClosedState 82 238 (0x200000000400000000000000000000, 0x800000000430208400000000000000000000000) :=
(br 92
(k 6 20 0x33c75092344458d91261fc6486f9763745186f8cf1ce588748c31b2344970df2b43146c96e2a46b84c8a31b62dc6f8771924a82645899e35c4b8b70ce2d43d8d91be374a1)
closed_82_7)

set_option maxHeartbeats 8000000 in
private theorem closed_82_9 : ClosedState 82 238 (0x200000000400000000000000000000, 0x800000000430208000000000000000000000000) :=
(br 94
(k 7 19 0x4e87d1b222c6d8bb11414e348970aa21c668d91e44d86892612e24c6c8d11765683b8410d63645a8830c624c6792204c95a2fcdb1be33c344a713a17e3f86f1b25786f8d11ce2440a8410fa274248a71d2364c50830fa2545f8c91b236c6696614e1e4498911461fc388c51b22ccdd0bb0ce314598df1ba304a10db1ce274538518f21f4498d91ba284b90e91b62e44d8c11b2374a9)
closed_82_8)

set_option maxHeartbeats 8000000 in
private theorem closed_82_10 : ClosedState 82 238 (0x200000000400000000000000000000, 0x800000000430200000000000000000000000000) :=
(br 99
(k 7 24 0x2b4588930ee14c3a8b513633c6d8d110e35c35c6d89b2e41726f8d51222243f84f1a25386f8b90ee2dc950db12a354990b114e3144988b19e1d46d8d72bc126458af08a1ac468953243246888712235c4a966166344738992fc19e39c4a8a122c3384b0f624c2986b18a29c5797a1aa30c5886f1662fc648871322e46b8db16e5d8a9)
closed_82_9)

set_option maxHeartbeats 8000000 in
private theorem closed_82_11 : ClosedState 82 238 (0x200000000400000000000000000000, 0x800000000430000000000000000000000000000) :=
(br 105
(k 7 23 0x9718e354b11ce23c24c7394619e4888710a374548751a21ce648738b91922a44486712e2346e9362641e4258650d2204548910c63242e4c71322146e8a11a25e86888f1aa11a638b111233caf0d116230c6e8cf2fc33cb70e711e3444387f18e2544c8af0e72dc5f94e08b3146888110a264478bf14e224588a116e374b3)
closed_82_10)

set_option maxHeartbeats 8000000 in
private theorem closed_82_12 : ClosedState 82 238 (0x200000000400000000000000000000, 0x800000000420000000000000000000000000000) :=
(br 112
(k 6 17 0x4286f97a13234c5c8b725c2e45b8951ba5486e8ad1a625c548892044684a9461463745689911234c678a71be2c4af19223c6c83744916e5985b96a18a34c6787515a334588bd1b237ca1)
closed_82_11)

set_option maxHeartbeats 8000000 in
private theorem closed_82_13 : ClosedState 82 238 (0x200000000400000000000000000000, 0x800000000400000000000000000000000000000) :=
(br 113
(k 6 16 0x3246c8c510634c35c6f946204608e10c11a631c4a8b50d237c3b96e1be4e8d10df1ae34c6c8d1162578698df16a3245b97e18234c638bf10e344a705896a314c3)
closed_82_12)

set_option maxHeartbeats 8000000 in
private theorem closed_82_14 : ClosedState 82 238 (0x100000000400000000000000000000, 0x800000000602801051000000000000000000000) :=
(br 91
(k 6 22 0xcd12a29c3488d0fe0b3334791c22e4388bd0fa1b24b825ccd17233c6993a17e384699461961e46c88f14e1d4708d327c618e70990ce1f4538e72ec29c678bb1b25081324e9966e8e3)
(k 8 23 0x39433ca71162546c8214c312e2fcad0ad1ec2843587b102254458cb1b23e85f9263247383b8c30d929c3d8cb0a7284498e7192374bb0728c92b41ca6a8e71f44787111a374364cb17e204364cd0cd344ab0dd1ce708344678bf214658cd126354334d90d920437466976384b30dd19a25c2fc6695a19a2fc679a23847393e1a63646e8e50e52643d86992a1b2598cb1ce1ca4f8e12e41ba30ce519a20c6885d8dd102344d90a718632c5f95639cbd0558ad3346a8d310e1223546e871102538699a232c30c6d0cd22c3d86993e2e45e8c91c239cc505f8bd13e1923f88711a254598ad394e30ab1961ec648d511e1bc718cf0bd394458d91ba17e2143788b19e3746a9662e4708678d51ba3244597639c6993a0cf394498c504997e698d910e39c374648bf2ec7085f8d32e4364b31c6354a3))

set_option maxHeartbeats 8000000 in
private theorem closed_82_15 : ClosedState 82 238 (0x100000000400000000000000000000, 0x800000000602801050000000000000000000000) :=
(br 84
(k 7 24 0x3446286513212cab11621c7385f9a618a4a89312e18a518d51c217e394b90c51b23847397a1ca6e85f86d12e254468e11a234c6e96e1ca3345e8711a26785b8cf17e1cc6e97607f394738d302b33c5d8d50d525c5b9860cb394e3)
closed_82_14)

set_option maxHeartbeats 8000000 in
private theorem closed_82_16 : ClosedState 82 238 (0x100000000400000000000000000000, 0x800000000602801040000000000000000000000) :=
(br 88
(k 5 14 0x17e498cb34c7282b4d31ca428b30689ca33c628d528c3945b9b21ca34c9d0d90be21c9f0e5284708e7)
closed_82_15)

set_option maxHeartbeats 8000000 in
private theorem closed_82_17 : ClosedState 82 238 (0x100000000400000000000000000000, 0x800000000602801000000000000000000000000) :=
(br 90
(k 7 20 0x738d31b22c4cb1aa1965d8699461cc3787f1c61ce2643483b1460a434c9d09d234708e32dc38c5e8e530c32cdd06191e3449f0588d923c6e8e51aa38ca103c8d511e668e513a32c648c31ba264718e12cc39c6483f12e1d4418990de384718cb1ba5c8438e10d21cc1f87d0d327c3787f17a2ec6c84587b1c2324b91ba25c7186e8e32dca7)
closed_82_16)

set_option maxHeartbeats 8000000 in
private theorem closed_82_18 : ClosedState 82 238 (0x100000000400000000000000000000, 0x800000000602800000000000000000000000000) :=
(br 96
(k 7 25 0x1b44097e14c7286f12a39c688b91c238c19e5f8b11c6314729460d11ce1e4bf0d61dc3788d1c24f86797622c39c718b11c22ec6993a0d11ce5f8971ca5585898636439c668a90fe27c728d12f42f4728e30e517e6886c98a1864a85e99e5382f4a719e2341e8851461344e8ab176334709920e7344648c319e2ec668648cd2f430c9509a18c6c94214625c728c311a2c4b5)
closed_82_17)

set_option maxHeartbeats 8000000 in
private theorem closed_82_19 : ClosedState 82 238 (0x100000000400000000000000000000, 0x800000000602000000000000000000000000000) :=
(br 107
(k 6 21 0xcf0e229c408630bd2845f8b912a2c44e8a30b713a2cc3f8bd10213a4589110e07d27c8d0bd2246885b8b32644a82f9462c4498e7364718ab)
closed_82_18)

set_option maxHeartbeats 8000000 in
private theorem closed_82_20 : ClosedState 82 238 (0x100000000400000000000000000000, 0x800000000600000000000000000000000000000) :=
(br 109
(k 5 17 0x354d90bf2443d8810b725c3044b93a23c4f8a30c52a4588b31ae374708e3)
closed_82_19)

set_option maxHeartbeats 8000000 in
private theorem closed_82_21 : ClosedState 82 238 (0x80000000400000000000000000000, 0x800000000700886014100000000000000000000) :=
(br 83
(k 6 15 0x2ac3e8e620c358871c61a215c418e319637c729a61062248f0698913046f926384224718d32bc2ec6a8771b637c7097215e36c6887b1122e4c90c119237cbd)
(k 8 27 0xe10490a9224388d305214c358ab1be1be5a88d0b515223c8b32c6e82d4cb0be1e4298d315e31c8106f92223c4684d10e2642d4398e527416a6888d0721643487913237c6e8bb24cbf08d1563846e9c61ca1c260855889204578d307623c458709c637c83063982244708dd0c13946f92a16a2ac1e8830a61ac3c88b1be2ec698951c24d822ccb0fe37c7289b12a37421c2c8a307e1ac4d97e2bc7193e1a232c408830d12645189b17e3746f8698dd1824e96e1c631c384689361824a8df17e1c2418608830da28c4e8a91ba2fc7193e5e85b8931be20c718d136c2ec5487917a1ba37c9f1b61be5b88d09b1c236c95070982498e30e317a699720bf38c688750d6254448448e51a24184789f0be20c3d8911121ac6887d17e234930e51a64c85f9361a65c86895e36c709920c120c6989911a3746588917223c708c90e119232ca90cb17e558264bb1ba2fcaf0ab344d5))

set_option maxHeartbeats 8000000 in
private theorem closed_82_22 : ClosedState 82 238 (0x80000000400000000000000000000, 0x800000000700806014100000000000000000000) :=
(br 103
(k 5 17 0x1766f8d32e45f8e519228c6384985f17e5a88b1021a25586a8ab2bc32495085116274a708b176344bd)
closed_82_21)

set_option maxHeartbeats 8000000 in
private theorem closed_82_23 : ClosedState 82 238 (0x80000000400000000000000000000, 0x800000000700806014000000000000000000000) :=
(br 80
(k 6 22 0x18e698ab0f22645f86f0ee1ac728bb304156224d318e2044686b17e26cb70479a66f8cf1aa3845c8dd0d11022fc4c8df1ba2e4678e51c25a86f9b60d3304e3)
closed_82_22)

set_option maxHeartbeats 8000000 in
private theorem closed_82_24 : ClosedState 82 238 (0x80000000400000000000000000000, 0x800000000700806010000000000000000000000) :=
(br 86
(k 6 19 0x4d97a394d31c2374658931b62fc33c6d9460e51be5e916354648648cf1c257826c3387711a224c910e2fc378b715637c488cb1ca63833c649a6394638871aa2fca11c614e32c698930c72ac5088b17237cc1)
closed_82_23)

set_option maxHeartbeats 8000000 in
private theorem closed_82_25 : ClosedState 82 238 (0x80000000400000000000000000000, 0x800000000700806000000000000000000000000) :=
(br 88
(k 6 20 0x19233c708d116a2746e86893e1e44286889d07e20c648bb1aa33ccb0d11b620c8107091220cb70d119e2dc308b50fa36c498c926c37ca70e51a21fc6497216e354a10df2b429c5d8cb13a37c5a9821962bce3)
closed_82_24)

set_option maxHeartbeats 8000000 in
private theorem closed_82_26 : ClosedState 82 238 (0x80000000400000000000000000000, 0x800000000700804000000000000000000000000) :=
(br 97
(k 7 18 0x3045b8591721a6394ad07f15a2bc990731122645c8db23c2b4cf196172468588b92742ec638cf28c5f8658371b631c5d8d317254832cc12ac2644e8e317e29c5c8e507336c38ca91565e8608751c60dc6786395a176538bf1b6508dd)
closed_82_25)

set_option maxHeartbeats 8000000 in
private theorem closed_82_27 : ClosedState 82 238 (0x80000000400000000000000000000, 0x800000000700800000000000000000000000000) :=
(br 98
(k 6 19 0x37c6887f0bf14227c688df304308a71c22ec3046389d2442fc678d1196244498ad1c64c86f89912623c348bd0d62c44d8db1c65c8718cb1622fca90c11962345686d11623c3f8bd13633c7195617637caf0c1354618c9)
closed_82_26)

set_option maxHeartbeats 8000000 in
private theorem closed_82_28 : ClosedState 82 238 (0x80000000400000000000000000000, 0x800000000700000000000000000000000000000) :=
(br 107
(k 4 14 0x2ec658e113e244438b517e2b4518951a22c4c1)
closed_82_27)

set_option maxHeartbeats 8000000 in
private theorem closed_82_29 : ClosedState 82 238 (0x40000000400000000000000000000, 0x800000000780102100000000000000000000000) :=
(br 86
(k 6 15 0x709b633c2ec7088f20c2c8e30e319e658d70e119a32c719321c2304658d528c38c6d8cd1c2598708db2f46c8718df1ae6e8668e11ae37c9f)
(k 8 30 0xdf32c5788d224408d71ba2fc21873136334ab19e26433c718678dd1be558791360ab1c65388d13633cbf1ae2645a9421921cc6b87f19a2644d92a36c19e658db19a26c5f8e32cc324598d72c42046b8db07a29c3e86d9421a4354950c92ac6e9761aa32c6b86911e26c3e8991c633c6d98e1963244c8730d220c6d81ec6a8c72846d8fa162284648db2ec5385f8c71b6558df3043246b8c119a2cc6d9c219222459864976176708708db3049f08515e264708ab0fa2044b8951960cf32cc11aa518598e304a889122559961963e832cab0d621c3d8b11aa38c9d0cb26c374bf07190a32c6a9460cf32cb51c236c2c46a8e11c636cc10e117e418708e327c6b9520db30436ca30dd2fc4e8890e31821545a9961c66f97a18236c558c91aa32c36c6b92a12a5986b9422c4d9))

set_option maxHeartbeats 8000000 in
private theorem closed_82_30 : ClosedState 82 238 (0x40000000400000000000000000000, 0x800000000780102000000000000000000000000) :=
(br 92
(k 6 18 0x36c6b87916a2cc214bb1ba27c214df0d72f435c7192e0db1c2518df2743545587513a35c5a97e1c62fcc909b1762ac2c8dd1be176648bd09b2fca10dd0ea21c718b31c23646b8db2c43046d8d71c26387087f18e37cad)
closed_82_29)

set_option maxHeartbeats 8000000 in
private theorem closed_82_31 : ClosedState 82 238 (0x40000000400000000000000000000, 0x800000000780100000000000000000000000000) :=
(br 97
(k 7 22 0x2246b06622c718d9192144378cd32c2e46c8db0be1146489115632c6698206f32c608db0fa4682fc579963045c92a1964e89f06b9722fc2f4cb0d727c648af0d7196558648cb274a30d711a2ac6d8b31326382cca919a3044088318e35ccf0b519e3244a97618232c4683b13a204638b31ae0ce6c85f97a1ac4f8bb1b6538068850ce2f4378c71ae304248cf0db25432cab1461fc35cb90db27cad)
closed_82_30)

set_option maxHeartbeats 8000000 in
private theorem closed_82_32 : ClosedState 82 238 (0x40000000400000000000000000000, 0x800000000780000000000000000000000000000) :=
(br 104
(k 7 25 0x731023342d86f15e22c33c991466187b11e254588d50d72e46384c8cf1521f4348950be244588b91aa64832cc31723249d0c1152244338710f621c478b919a4f8618b316220c438d715a0d44f89b1825386588b1aa2c46c89b2d418e6583512a2444689f18226c588ad0f63346c8d7284708dd)
closed_82_31)

set_option maxHeartbeats 8000000 in
private theorem closed_82_33 : ClosedState 82 238 (0x20000000400000000000000000000, 0x8000000007c0002800000000000000000000000) :=
(br 94
(k 6 18 0x2dc709b231c2dc9d04f9b231c6b8c51361c4a90d13041ba6c8c72645c812c498991b2184d70ea1cc2e87714631c5a8b937c1226b8dd0d6344608b91c24a86f8c732c31c5c8d119220c628ab1ba27ca1)
(k 8 24 0x2b46e8df0df1b2374b718e18e36c3b89512e2dc428d11a62447093e15a37c318390c222c3e8750d127c498db18e364af0ad12622c538af12a3545c8698d51724f8db2cc18e6c8e11726b85788b11227c688d31be374658d528c3646a86e9a63846d8d70ad28c5795616e2e46385909e32c6986c9562846e89f1aa1b25685c8ab1ba5998a18e314418e11821b65c8d327432c5c8df1322cc4e8751ba36c638c50af1ba1ac6c8e11224f8d72a437c358b310e20c6986998a18a4b8b91ae1b234c629421a63046893a36cb104b8c51aa29c6b9b21ec6d8c11723444f84e8a30e6244698b931c34c6c87718e35ca9324224558dd1a20fc1c2578770fe1d4498d912e374a3166264548d51be31c3046a992162344a117236cb5))

set_option maxHeartbeats 8000000 in
private theorem closed_82_34 : ClosedState 82 238 (0x20000000400000000000000000000, 0x8000000007c0002000000000000000000000000) :=
(br 95
(k 6 15 0x31c488dd15e1fc2b46e93216e4e86491235c6f8244df14232cbd0bd1be374578d71925186f9560c518e3c96618e274448af1462cc3f84b1062346f85097236cb5)
closed_82_33)

set_option maxHeartbeats 8000000 in
private theorem closed_82_35 : ClosedState 82 238 (0x20000000400000000000000000000, 0x8000000007c0000000000000000000000000000) :=
(br 97
(k 5 19 0xaf16e264308750c629c6489d1622e46d8608db31c558bf1ae32c628dd)
closed_82_34)

set_option maxHeartbeats 8000000 in
private theorem closed_82_36 : ClosedState 82 238 (0x10000000400000000000000000000, 0x8000000007e4002440100000000000000000000) :=
(br 104
(k 4 9 0x224cd0fe2c4af18a354678d7)
(k 8 26 0x1b2558a30761be1c43787f10e33c9d0ee334194cb1220b92343b8cd20437c6691219e1be2e4ab112264408871961bc488a31ae5687b05c98232c35c811b222419e6095a1f4488c91be5d8518771361466b85f1b633c364ad0fa1143d98a0668ce5687f0fa2446288113a1ae33c6f8ad32c3643c87d0be1fc6f9765386f8d935437c678cd0f21ec4e86f9921ac518871b61be32cbb12235ca90851961361943e8531be2b4bb0d72a45196e12623c518a70f62546c9a61b215a6b8390f23246a8cf1a637c35ca91b62dc26c538b71be1e46c9764f8678d704c8cb33c6086f0f636cad0df1822b4418d31b64f8a3126093304668810f6628628930f636ca711e364af06c95a24c364d70cf25437cb915e1be3346c94e1b6628539aa588658df0df1dc6d8a90c50ea36c4787f2745182c4493541be6c8cb2b4364628bb12636ca716e0cb37c6c9560d32b4498a713a36c628d92bcb3))

set_option maxHeartbeats 8000000 in
private theorem closed_82_37 : ClosedState 82 238 (0x10000000400000000000000000000, 0x8000000007e4002440000000000000000000000) :=
(br 80
(k 6 15 0xdf2e45b8d319e3343646f8db2b437c6b8b719633cab0b91b223c628d51ae5882e46a9be2dc6796634416e32c6d99e27c33cb10f635c4786b9a219e558b318a364af)
closed_82_36)

set_option maxHeartbeats 8000000 in
private theorem closed_82_38 : ClosedState 82 238 (0x10000000400000000000000000000, 0x8000000007e4002400000000000000000000000) :=
(br 90
(k 5 11 0x37cb913e3446986c94e1be5989116e1be34c5b89912e508db)
closed_82_37)

set_option maxHeartbeats 8000000 in
private theorem closed_82_39 : ClosedState 82 238 (0x10000000400000000000000000000, 0x8000000007e4002000000000000000000000000) :=
(br 94
(k 7 16 0x1562dc578db0cb1922ec3e94e15e37c37ca70ea5683647516e4b8a90d9176274608971a64d8538b712e26c649721b61442585f16626c698931823243b92a344192698bb15e29c2f85d96e1dc9f18a13e3243c8b714e2ac5c86b18a36ca1)
closed_82_38)

set_option maxHeartbeats 8000000 in
private theorem closed_82_40 : ClosedState 82 238 (0x400000000000000000000, 0x8000000007f4002000000000000000000000000) :=
(br 92
(k 7 21 0x19219225c2887f1b2588b719e20c354b31121621f44a8b71aa518324478971aa458671a64c85e8d929c1aa418bb2ac14e5e8d52fc324ad0d50e633c324bb166192538ad16e4f82f4cb0e23645b86596233c308a71a62cc2993a17e2dc658cf176548b5)
(k 8 22 0x19633c6c85994e2046b84988114e33c3997a19e3543e8d72ac1565e87d10233c6486494e6986d8c50bd1b2518c70ee1f45f86287d1a62f4378bf3244686c83b096234458470fa1fc3188117a538d72b433c408991aa2ac25c5f88f0fa11c3885136c6c95e1aa2f4658cf15626c1a45e8fe28c3788d1ae324bb0b315e25c19e22463992568d90cb35c9f0599b63543785714e1f4478950bb18a5786c9ae1aa5582ecc9166658d3073122334638ab0d32ccbd2840cd26cdb1a61f45f8af1ae18a5088d2dc36426c428831463545d87b1266489f16e2f4324910c9196668d72a42cc6c8638d927c3e8630fe34c5b8c512a16618c2c8770a61b46388d12a364cb0cb1b2518bb0792a4314bf06998a29c5f8db11a2dc6c95e16e4e962196324678730fa2bc3b8c713235c4f8b11422fc5b86497636cb5))

set_option maxHeartbeats 8000000 in
private theorem closed_82_41 : ClosedState 82 238 (0x400000000000000000000, 0x8000000007e4002000000000000000000000000) :=
(br 112
closed_82_39
closed_82_40)

set_option maxHeartbeats 8000000 in
private theorem closed_82_42 : ClosedState 82 238 (0x400000000000000000000, 0x8000000007e0002000000000000000000000000) :=
(br 110
(k 8 26 0x314df32c678a910a21c478d11ae34c37c708a90d6154348d714222c4289919e324b30499be3846994636c1924e8890fe24469895152192628970cb12a1a43f8410d622c668db27c3846d96235434c6788b0c61dc598db284af06f96234c3846f8d72a44c862942344b70df1121fc2c47083d0c21fc488d52bc4b8d11b653834cdf1c255832cd1059893334b11461ac4486f94e36c438d50a72bcad0334b115a26c478991ae2ac629be6c82c4df1c236cb506787b146354338ab1a62b4649be384b9032c5b89f0f2699c25e8bf)
closed_82_41)

set_option maxHeartbeats 8000000 in
private theorem closed_82_43 : ClosedState 82 238 (0x400000000000000000000, 0x8000000007e0000000000000000000000000000) :=
(br 97
(k 0 0 0x0)
closed_82_42)

set_option maxHeartbeats 8000000 in
private theorem closed_82 : ClosedState 82 238 (0x400000000000000000000, 0x800000000000000000000000000000000000000) :=
(br 118
closed_82_4
(br 117
closed_82_13
(br 116
closed_82_20
(br 115
closed_82_28
(br 114
closed_82_32
(br 113
closed_82_35
closed_82_43))))))
end Case82
namespace Case83
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 83 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 83 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 83 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 83 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 83 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_83_0 : ClosedState 83 238 (0x400000000800000000000000000000, 0x400000000055008400000000000000000000000) :=
(br 90
(k 6 19 0x33c24c718511ae2bc4889b17e6986a99a19e4a89d0d31aa334a10d71c65881dcd319a3545f93e1a6558558c92ec6f8db)
(k 8 24 0x10e6f8a31c6224618e90114a3334d10e922c08a669ce36c19a2fc731120c43b88d122264748d135437c6d8e91a6344930df1a2558668df0df2843c8910a21b4344891b63547496e1463a4578669221dc5f8e712e3444087b1aa6283546f88a24c37c7915630c748db2e40912bcc916e28c618d10e33345d8b926c30c6f8b31b634c558c50e22fc408d11d21a2324bb27c1726f8d316e264628951ce30c448d10a21ec6a95a15a678558851021643d8e91a238c5d8508e73241aa598d3224324438b323c3a4718d12bc18a1593218a334790d528c2ec3585b10a3144387916638c6683c93219a3b8890e728cb70a11d228ccf0c91761a45b86f1a22ac439360e719a3c8c51aa2cc9f0e70ee2ecad1be608648d31ae24c628b718618634c7199a1264d82acdf19a4b8718b91be518e70e316e28c4d982344b1))

set_option maxHeartbeats 8000000 in
private theorem closed_83_1 : ClosedState 83 238 (0x400000000800000000000000000000, 0x400000000055008000000000000000000000000) :=
(br 94
(k 5 16 0x6f9561dc6889313e2b44d86f94630c37c6095e1825a8e909b33c628db)
closed_83_0)

set_option maxHeartbeats 8000000 in
private theorem closed_83_2 : ClosedState 83 238 (0x400000000800000000000000000000, 0x400000000051008000000000000000000000000) :=
(br 110
(k 4 11 0x598e716e112244749462c44d8b916a354688ad)
closed_83_1)

set_option maxHeartbeats 8000000 in
private theorem closed_83_3 : ClosedState 83 238 (0x400000000800000000000000000000, 0x400000000051000000000000000000000000000) :=
(br 99
(k 6 16 0x468df1aa3a45685c93610226c5d96a2543446a88b19a488374a316638c468911d22ec9918210a678609a61d2304488cf1be558668991563546f8b518234cb10c3172374bd)
closed_83_2)

set_option maxHeartbeats 8000000 in
private theorem closed_83_4 : ClosedState 83 238 (0x400000000800000000000000000000, 0x400000000050000000000000000000000000000) :=
(br 108
(k 7 21 0xcf18e2482e4ab1622544d85115a27c428d31d2458568710ad21c418b1136498cd0b519a31c6e91e19e234668b916237c5f94213233c4388f08724c7489728c2f44a8a31d214c6689d10a25c338c713e5985688919a1ec188c105e9122445693627c21ca116223c518e92dc2dc638dd19a5d8e7)
closed_83_3)

set_option maxHeartbeats 8000000 in
private theorem closed_83_5 : ClosedState 83 238 (0x400000000800000000000000000000, 0x400000000040000000000000000000000000000) :=
(br 112
(k 4 11 0x14625ccd1b22cc4f8cf1ae36c6e8e9)
closed_83_4)

set_option maxHeartbeats 8000000 in
private theorem closed_83_6 : ClosedState 83 238 (0x400000000800000000000000000000, 0x400000000000000000000000000000000000000) :=
(br 114
(k 7 19 0x3546f8c10d71c2558344af1ae438910e12d4344668c71ae314518e122c1826893636424c4c8d11b2284468bf1463544e8df2dc3844b8c718235c5b89b1a25d86f8c716e5685f8e11b22246b8ad0fe21c6f93e112324689861b22741485309e24c638c310a25c468991162ec578d71be28cb3)
closed_83_5)

set_option maxHeartbeats 8000000 in
private theorem closed_83_7 : ClosedState 83 238 (0x200000000800000000000000000000, 0x400000000422a0b818400000000000000000000) :=
(br 92
(k 5 15 0x738c51a226c4b87f1123746c8748df1a2334bd1c22ec518910e91462ec99)
(k 8 30 0xd90b71aa4e8334488d92cc1f88716a0a49f0cb26c2cc7d1be19a3746c9262ac738750668e214c738dd102364bd05e99639c308dd11a14c7b0384b73341f89b0e21d4458df15639c37cbd1e417a4f8912a414c378650e6124448e116e11a2dc7b0d519c6f87f0ea2ac6e97606e8e12ccb71aa1d44d8a93143643143790e1f44f85d97a1aa2f44f8fe1962f47b3a43343749d09e1fc3286e976364628e920c0f2384748d92dc3e85d83a20c2488b0ea1fc5585b8d51c2668328d53147391e1d21943688f11a2244d8a90ea32c7385e99a19a3646290637c3f86e8cd2ec970e90d63846286119a1e44e88311227c4686291e3647386295667837c6797a23c628e715216a6a87f0bd2ec3a45589309a21c6e966334d107497625c708dd1560be2ac6c8cb2cc3746596e4c86e8c5102214448b70cb33c738678bd3443846799a354a3))

set_option maxHeartbeats 8000000 in
private theorem closed_83_8 : ClosedState 83 238 (0x200000000800000000000000000000, 0x400000000422a0a818400000000000000000000) :=
(br 96
(k 5 15 0xd50b71ce2ac5493e1fc39c629061ec2046a9461ba4787505916a3746699611e3545b8b32645c8df)
closed_83_7)

set_option maxHeartbeats 8000000 in
private theorem closed_83_9 : ClosedState 83 238 (0x200000000800000000000000000000, 0x400000000422a08818400000000000000000000) :=
(br 97
(k 6 19 0x771ba204689562743e8930f633c738b905993a2646e8e92dc1dca30668912cc518cf32c3346a8b71ce1d4749821960a42787d0e21943b83f1763a4688871061d4708cf1724f827cd51ce33ca9)
closed_83_8)

set_option maxHeartbeats 8000000 in
private theorem closed_83_10 : ClosedState 83 238 (0x200000000800000000000000000000, 0x400000000422a08818000000000000000000000) :=
(br 82
(k 6 16 0xdd364428629361f4738df0df2f45c8b50cd3442546689124c374970b91a221c628b519a2dc3149533c364688770b32dc3c8930f633c7398616e2e4738d51be20cc1)
closed_83_9)

set_option maxHeartbeats 8000000 in
private theorem closed_83_11 : ClosedState 83 238 (0x200000000800000000000000000000, 0x400000000422a08018000000000000000000000) :=
(br 95
(k 7 23 0x7533ca90d637c738d11ba1b25e87b09918226c378590f6224708fe1be3046e8d12ac2ac738d120433c4e8891be3747d0339162444287d16e3844a8cd1a24f86e8e72ec7486e8d919a2646789110a19c3786520c344208dd16e3645d8e128c2245b8d90cf17a4e8e12d436468986196264748c31ba2f46f87f1a24b8608df16a2dca5)
closed_83_10)

set_option maxHeartbeats 8000000 in
private theorem closed_83_12 : ClosedState 83 238 (0x200000000800000000000000000000, 0x400000000420a08018000000000000000000000) :=
(br 109
(k 6 16 0xcf1ba748df0df11a264a912a17e33c5c9161ce55839cd91d25b8678bf1a22f4a50e71b2478970bd2cc6186192616e1044b88f12a2cc498c31be374a3)
closed_83_11)

set_option maxHeartbeats 8000000 in
private theorem closed_83_13 : ClosedState 83 238 (0x200000000800000000000000000000, 0x400000000420a08010000000000000000000000) :=
(br 87
(k 7 23 0xc33546f8d10fe0ea4387b17e36c2ccdd0db1325e85e8c51a2418890c313236c3e88f10611c5f8893a41a2248df1b6458344bd186354629260d12f47089117e3a4618e71ba354a304c9a2354468bb0ea37c4e861126384448dd26c30c738bf1aa37cc108d13236c7489508a2243a8e71c21b65289d33c374cb09117636c36ca31ce5c8d9)
closed_83_12)

set_option maxHeartbeats 8000000 in
private theorem closed_83_14 : ClosedState 83 238 (0x200000000800000000000000000000, 0x400000000420a08000000000000000000000000) :=
(br 88
(k 7 23 0x18a6a8cd1ba152374439961ba618374cb23417c4586708e1d4468e119a448438c31ec354990c328c1826e8cb1863646a8e72bc39c418cd1c2678314a30fe4b83c8e10e733c4b8cd1822a46c9361aa2cc428d911a26ca502f46a8cf21c479965a8438a316a1ec4a8bd1aa2bc4c8e137c37cb90cf36c364598e10e133c6686110a2d46f8b91b64f821ccb17a2145789f0fe3846f8db0f220c6c897186294bf)
closed_83_13)

set_option maxHeartbeats 8000000 in
private theorem closed_83_15 : ClosedState 83 238 (0x200000000800000000000000000000, 0x400000000420a00000000000000000000000000) :=
(br 99
(k 6 20 0x36c6e86b12a2942648f03a1fc1f4b319c19e499160be22c3a8831b62c45c8cf2bc36cbd0db26c354588bd27c3a4bf0dd112264749961ba3445c8c52ec548e1)
closed_83_14)

set_option maxHeartbeats 8000000 in
private theorem closed_83_16 : ClosedState 83 238 (0x200000000800000000000000000000, 0x400000000420800000000000000000000000000) :=
(br 105
(k 6 21 0x2d87912236c408e70d518e39ca910e23c688588db2cc7089908f1a22bc3f8e11662646394a0b3354708db1a21bc7392a1ce1d4c117e32c384548d52dc3a4708b127c3445986d12230c5b8b919e36cab)
closed_83_15)

set_option maxHeartbeats 8000000 in
private theorem closed_83_17 : ClosedState 83 238 (0x200000000800000000000000000000, 0x400000000420000000000000000000000000000) :=
(br 107
(k 7 25 0x16226c3485b0fe18a3e85892223c2c46c95e15e4e8588b71b24381594a2646685b89d11a2d4528cd1ce59815845132418598cf15e20c4d8a51d24986589914a334970e931c364bb0b52ac5c834cb110621c4486596624c5583649d1825c93e15e6d8df)
closed_83_16)

set_option maxHeartbeats 8000000 in
private theorem closed_83_18 : ClosedState 83 238 (0x200000000800000000000000000000, 0x400000000400000000000000000000000000000) :=
(br 113
(k 6 17 0x589be1fc698b31ae2dc558c70d72e45d8d91c21a22e4578bb1c24e8c30b71721be5889316631c708d11b2528344a312a1f4598ab12e3845c8bf1b231cb5)
closed_83_17)

set_option maxHeartbeats 8000000 in
private theorem closed_83_19 : ClosedState 83 238 (0x100000000800000000000000000000, 0x400000000601008000000000000000000000000) :=
(br 96
(k 7 21 0x30c2fc9309333c5e85e8cf28c4a8c91ae1921924b8831261a43b8bf17a35caf0cf1ae28c8b0c317e394648af1ae34ca10bd374324618d719e4886b8e51a65a8618bf08b33c30c9517634c5a94a1ba35c719720d324c7398a18a26c2b87110e18c5d8491ca2d43943b8d724434c5f8e52846185f8f21ae678b927c17e688e51a610a6285f8bd27c649561c6314688a3176324b3)
(k 8 28 0x1562944a88111239c5b8718cb394708698e50fa1b4658bf1c21ca354a50619ca3d8e30e52b46d9760a534c7291e324394648729964582fcd10c316e2fc628d5394738e106a8ad34cbb1b64886985289b394498830d32b46d85e8ad1b63844d97e344971ba33c34c7287390e2fc5d88f0e52dc6d84798a374a902fca519e22c6d87713232c709a61a22a46a8dd16e729420d53946989317a1ec6d8354d31ca39c8f0e53743c88b1961361e44389311623c658e11ce628314e51a64182ece53246782ec5f9ca34ca12bc6b833c708d134c324719ca0c9394bb18a354a30618af06a27c5b8e3132374e52cc224718c9122112438e11aa1ec4b86a8bb0e6384498d71c652838c5d8c9394b306a9ca34caf1ba1ae2ecad0b331435c6884918a24c348ad136374374b727c6d96a0db1421cc5d8870ea1aa2ec5f9362ac4c8a51462d46b8c534cb9))

set_option maxHeartbeats 8000000 in
private theorem closed_83_20 : ClosedState 83 238 (0x100000000800000000000000000000, 0x400000000601000000000000000000000000000) :=
(br 99
(k 7 27 0x35c15e648691c62243e8d31ae46822cc923c4b8648fe36c3546b9521ec2a4990a91ae4a823caf10a568578489262844a8a90f635c6d96a1b634c6786b8ad19e468991465c85a8db1925d85d88d1ca304bf08f172264408b5166394c50d71b6658428bb1aa30c6086097e182348e315a32c6d93e182314698d7192558e1)
closed_83_19)

set_option maxHeartbeats 8000000 in
private theorem closed_83_21 : ClosedState 83 238 (0x100000000800000000000000000000, 0x400000000600000000000000000000000000000) :=
(br 108
(k 7 30 0x18a3588917a304a50e22541ac2b871122254609561dc6d8c71760a517c990d71ec35c870d7182314438771b63948b0a51864b86b897186598698c520c3746b8c724c304698bb19636c498c51ba5a830c5d94a3145e85e95615c5a8932dc2dc6b8b51662ec638d312e374b90b50bb17c418b91a635c458790b52dc6d93618e254468608f622c6d86b1ba394a105e8c530c5d8db18e1345b8b328c18e3788f1ae374a90bb18e568e7)
closed_83_20)

set_option maxHeartbeats 8000000 in
private theorem closed_83_22 : ClosedState 83 238 (0x80000000800000000000000000000, 0x400000000700184808000000000000000000000) :=
(br 100
(k 6 18 0x18634c6d88b0a91624b88112228c304e50d50aa1ec19881116224519660c138c6d8b1166354a10cd2dc708b90e52f434c668b717a2cc7293e1462f4489361ca30ca5)
(k 8 25 0x35438c528d312e3546e8931562b4c10dd19a3c82246b8d311a1f43c8db1ba5d92237c7086990207f116658df1763744d88116e384e50609ca37c6a91e11620c4d8e11b6394668d71c6588608e31c23946e8ab1b637c37c6d8e31ae588d527c1c6608dd1aa1b634cb710e394588811c219a619421862c44f8589c637c708708d52ec6d8dd1ae548186158791ca374c11aa37c2ec6f86692a3746b8db2ac3946f95a1be334b70e11ba2c46b93e1ba37c7094a1ca4d97a1ba08f32ce50ee0d4358728e6214394e10e51ec4d86093a182508830d71c6668df0e11ba334bb09d19a5b84e8971361e4408df19a5e8d528c2a45b86f1461be5085e8db0d24e8910dd2ec428951c635c6986f8a91766a85e8a11622046993e598438e11aa1aa508770d623c11a698df1061a4619661aa2dc910e325c4086f97a17a2ec9b0bb1b6528b10b324c26c718db27cb9))

set_option maxHeartbeats 8000000 in
private theorem closed_83_23 : ClosedState 83 238 (0x80000000800000000000000000000, 0x400000000700084808000000000000000000000) :=
(br 104
(k 6 25 0x1623944488310218c648b911a1e432c8510e1722c48f0ae36c32c438d72a4488a10851963743985d0a623c408d70de27cb317a1664e85c8bd26c13a598b91923045e94611e20c60893122558d5)
closed_83_22)

set_option maxHeartbeats 8000000 in
private theorem closed_83_24 : ClosedState 83 238 (0x80000000800000000000000000000, 0x400000000700084800000000000000000000000) :=
(br 87
(k 6 21 0x1f4e311a36c728dd1c2244304a316637c698468e3182384b90d71c237c9d0d32043349b02a4c33046f9620b32a45c88f162304d506f982374708d51a6528698cd1ca648528b1192354d1)
closed_83_23)

set_option maxHeartbeats 8000000 in
private theorem closed_83_25 : ClosedState 83 238 (0x80000000800000000000000000000, 0x400000000700084000000000000000000000000) :=
(br 95
(k 6 14 0x1b6374728729921b65c8c30e526c3245c8ad28c3946a93a19238c6d8e127c3247097a196204708a312a1446086093e244648dd2a4394718db1765085c87f15228cd1)
closed_83_24)

set_option maxHeartbeats 8000000 in
private theorem closed_83_26 : ClosedState 83 238 (0x80000000800000000000000000000, 0x400000000700080000000000000000000000000) :=
(br 98
(k 6 24 0x6185f0722f44589d17e2ec3887b142344709ca3046a86188317e3246d88f12e3445795235c348b90b10e22ec6b8b933432c4d8d71862bc5c8c91c23446d8bf24c394708bb0fe2e4688d71564f8b3)
closed_83_25)

set_option maxHeartbeats 8000000 in
private theorem closed_83_27 : ClosedState 83 238 (0x80000000800000000000000000000, 0x400000000700000000000000000000000000000) :=
(br 103
(k 6 26 0x34c4b9021dc4688b1663145e89516233434c408e13246b8c31c623c2e4628bd16230c4594a1a64f86f95632c34c7193a28434c668bd1be354658e328c5f8d1)
closed_83_26)

set_option maxHeartbeats 8000000 in
private theorem closed_83_28 : ClosedState 83 238 (0x40000000800000000000000000000, 0x400000000780106000000000000000000000000) :=
(br 91
(k 7 19 0x1c21cc3a8df1ba1ba3849b11a36c2b4ab06e8f22a4cd0bd1c636c709661563547189b06a164318cd1661ac5e88f1b66586a8a919a27c598df1ba36c9d0e12641e44c8b11be3046c8db1ba5086e8e12ec3746c8931521344588d1662c4388db1c2354a3)
(k 8 28 0x2f4cb1b238c6a8e10af2a4438658e11cc4886c8e31b6528132568931222a45a9963543c8851c23e8034cb2041b6658df1b25989d1ba20c32c7199a3241ae294cb0718d51b66595e20c6e88519a244192658db1c6548770f219635c718db2d44e8d92841122b45e9962cc6e8df304244588810ca364648c10e11be508db1ba558508d71b63744e8b1166166648658db192558e131c32c608dd0e331c388bd1c23349b0c71be2d44087710a3044d8dd1b233435c719561be598db27c1ae6d8e11963241326b8af0e638c648ab0f220c63942304598648e127c4d8dd2ec32c2c42e8831c62bc930961e46c8dd1821c63f89b0718fa22c588791c2324ab0c113631c6c8e31ba4f832c4d8fa27c9d0d533432ca91be5f8284bd1b22045f8718df32438c6b8dd2c47085e8e3162384648d72a42fc6b89b3041b66e8cb1c635c7095a354a3))

set_option maxHeartbeats 8000000 in
private theorem closed_83_29 : ClosedState 83 238 (0x40000000800000000000000000000, 0x400000000780104000000000000000000000000) :=
(br 97
(k 7 20 0x334718db1b21661bc4188d1ae5482a4cb2742cc3048311a244358db294152658c119a6483287d1924089f0cb2fc3043e86b0cb21c4f8c71ae558e101d19a38432881066124638db14a1965586b93a5684c8370c62a4648611221345f8468c92042b4a51c625c3a8831b2578708bd0ee36c2688d15e27c408e31925d83045f0921d43e8db18e38435c6593a1c25686395e5184e8bf0e236c71891176304b7)
closed_83_28)

set_option maxHeartbeats 8000000 in
private theorem closed_83_30 : ClosedState 83 238 (0x40000000800000000000000000000, 0x400000000780100000000000000000000000000) :=
(br 98
(k 7 20 0xd92dc578bd1963742ec4b8cb264638708ad0da364588970fa32c579461962c46d91e0db1ec6e9520b11365b9821966685b8709b21dc418af15a2ec4d8610b7264668a912236cc30d918655830c9d11e1843888b08a284488ab17e2bc1a8e1152144408b13243346c8bf15230c1d8ab1ba3249f)
closed_83_29)

set_option maxHeartbeats 8000000 in
private theorem closed_83_31 : ClosedState 83 238 (0x40000000800000000000000000000, 0x400000000780000000000000000000000000000) :=
(br 104
(k 7 19 0x284dd2dc638cd1961dc4e8d510a35c32ca509d14a6484f8810ea3243b8c715a21c6b8599260b32146594a6186b8cd162184324930c930caf0c31ba1ba5b88b18e2c4579361922745688d1122cc418b71aa5186198a19230cbb)
closed_83_30)

set_option maxHeartbeats 8000000 in
private theorem closed_83_32 : ClosedState 83 238 (0x20000000800000000000000000000, 0x4000000007c0003000000000000000000000000) :=
(br 95
(k 6 14 0x2d46e8db1c21b25b8648dd29437c5b93a33c34c4a8a51ba1f4678e126434c708bb27c2e4708dd2ac508648e128c2b4cb)
(k 8 22 0x33c36cd50e11b22a4831ba1aa36cb50db1ae3746c92606a99e578d91ae24c5a8db26c37c699a20df2145a8698fa1b4468d51ba16a3846a8dd1064986c9361ba4e96e1ae34436c9b0ea3744395605b9a26f8d90fa354ad0699be28c368650df2d45488305a9a2384b71b21a22bcd71561b2568db2c43546e8ad13624c5a8af0ea22c35cab0ad1ba588e11b65c8344d31c22b4368a906210c3e8db1ba3544e88b1361ba5d8b927c3843b85f0de3746a85c93e2b435cb10f225c688b50791562d49d1b61be3746c8d72bca50a515e16a5687d1060a12e46c8d327c678e131c3646d86117235c4e89f1761d4458c711e16a588a90fa2842dc678a110e354699461aa528973240432b4d91be34c3e86e91633c34ca30d32a4364ab0c925c374a10d517636c468ad152364af03a8ad374698d11aa25c6494a31ccb))

set_option maxHeartbeats 8000000 in
private theorem closed_83_33 : ClosedState 83 238 (0x20000000800000000000000000000, 0x4000000007c0002000000000000000000000000) :=
(br 96
(k 7 20 0x2bccf14a1fc6c8851aa20c18e528a30e2214418d51925086a9322ec2fc698a51aa4e85791e10e1fc578a517618c378d12b431c568751325484a89b1aa2944187d10a3445d96e15a21cb9059192364478851060f43a8a3196264548ad2c4598df)
closed_83_32)

set_option maxHeartbeats 8000000 in
private theorem closed_83_34 : ClosedState 83 238 (0x20000000800000000000000000000, 0x4000000007c0000000000000000000000000000) :=
(br 97
(k 5 17 0x6a8c73045d86393e2cc4d89319e12a3548f0c72bc588bf15632c6e8e1)
closed_83_33)

set_option maxHeartbeats 8000000 in
private theorem closed_83_35 : ClosedState 83 238 (0x10000000800000000000000000000, 0x4000000007e0000a00000000000000000000000) :=
(br 87
(k 6 19 0x34ccf2b42cc8314624c5c87f16a35c45867962374628cd0d30cb33433ca11722c46b9521be5e8458db1622246e8b917a4d8d9)
(k 8 27 0x4b85914a1546986f18623c4586f8fe2046b95a09b0ca2046190a32c498c90f21fc4896e19a6a8568d91ae30c5b98a18a3646194219630c5b8c527c0cd1be3395a24c3286c9361b26186692e35c37c9d07b0ee508669162046a86f93e224ab06a8cf34c3c86f8cd1b224c6a8d72843348b18a5886a86f8c914a1d43e9421845b88910a2b46c89b18a27c6d97a0d333c6c89f0d31f4418df0f20c933c6a8cd274274668d52842f87f1b625c1be658db2f433cb11ae548308d912a24c5e86c8670822042c8c922c1b25292219e3e83b8510fa1d4398d511636c3f8d3274254890d913a36c648d32a44b8c318a598dd0d915a1a64e8bd18a25c6e8db2d419e6f8d715a1043a86f92e1664e8bd16e2244c89b1b61b635ca91ba30cb90cd186186568c918a19a3749d05692e374cb1a612e2dc6e966354a3))

set_option maxHeartbeats 8000000 in
private theorem closed_83_36 : ClosedState 83 238 (0x10000000800000000000000000000, 0x4000000007e0000800000000000000000000000) :=
(br 93
(k 6 20 0xd31b232c3b89119237c668c50df1ae26c5c8d92943349d0d3116224668c325c36430c971be5e8568c516e5a81e4970be5186b8b72a437c3b8892cc2dc6f8388df2949f0d919a558dd)
closed_83_35)

set_option maxHeartbeats 8000000 in
private theorem closed_83_37 : ClosedState 83 238 (0x10000000800000000000000000000, 0x4000000007e0000000000000000000000000000) :=
(br 95
(k 6 22 0x19e1dc2f8690d6244508cb0fe24c15a679a62bc6d8df0a91b6114678d30e21e4971022e4518408d315a2545c8db2d44f86d8cd2ac2ac4489f18a334bb)
closed_83_36)

set_option maxHeartbeats 8000000 in
private theorem closed_83_38 : ClosedState 83 238 (0x8000000800000000000000000000, 0x4000000007f0000a80000000000000000000000) :=
(br 105
(k 5 16 0x33c518a50c62bc4186915a2ac4d8cb12619236c6793e2546b8d1)
(k 8 25 0x35cd11b609217c508730ea1fc258cd0fa35c6d9960c732c4989514619e3d8a110a36cb506c863192658d508f18e21c6a9562446d8970db2643446a8db28c0ce254cb1b225c3b8b50b23246d8d526c1b218ccb1b65296207d1ae27443875324344cd0364cf1a2648db28c4886796a1fc6e84c8d91164f819e31cc936c2385910a204488d71ba52868962568344c91aa37425cb108211e6d8a107d1b62d8658cf1b64886799a35ca90d719219a4986d1322a43b86896219a1a4ab106364568658ad156364a51aa5e82385b0d222c498730e2204478bd1a235c344a30689924186787b1b65a86d8bd29458821c68992508658ad1162c44089310623c6b8fa3546e8d92bc35c488679b22a46a86a8711223645e96219e2645a8d71aa4f8db2cc162244b310e2b42bcd10d51f44c8c90c710e25c6e8d528c3546c9421aa548b50679663449f0dd1b25285e8d110e3745a8a52acb9))

set_option maxHeartbeats 8000000 in
private theorem closed_83_39 : ClosedState 83 238 (0x8000000800000000000000000000, 0x4000000007f0000a00000000000000000000000) :=
(br 91
(k 6 21 0xcf08216c3486d19a244698698d92ac6e828cbd2e433c558d31ba4e87d0d72a44a86c94a1ba588679661ae2f45c85c992294344b116a5086e8a513a3245c8a91b24f8db)
closed_83_38)

set_option maxHeartbeats 8000000 in
private theorem closed_83_40 : ClosedState 83 238 (0x8000000800000000000000000000, 0x4000000007f0000800000000000000000000000) :=
(br 93
(k 6 22 0x1a25787710e0f4358a114a2042e4b30ea254658d708314a5e85e8710fa2046d9561a25b8ad0d526c3246d8d12d4518dd)
closed_83_39)

set_option maxHeartbeats 8000000 in
private theorem closed_83_41 : ClosedState 83 238 (0x8000000800000000000000000000, 0x4000000007f0000000000000000000000000000) :=
(br 95
(k 6 20 0xc91a23544287f1222c4638cd1b21cc3e85e8c72b45b8518d31aa244428cd1b25c84c8bd1965286d8d12d428c2d8cb1221f44d8b519a2c4a90a51b61ac3a8c72ec1b4568db096354528588d92e44c87d17631cab)
closed_83_40)

set_option maxHeartbeats 8000000 in
private theorem closed_83_42 : ClosedState 83 238 (0x800000000000000000000, 0x4000000007f0000000000000000000000000000) :=
(br 111
closed_83_41
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed_83_43 : ClosedState 83 238 (0x800000000000000000000, 0x4000000007e0000000000000000000000000000) :=
(br 112
closed_83_37
closed_83_42)

set_option maxHeartbeats 8000000 in
private theorem closed_83 : ClosedState 83 238 (0x800000000000000000000, 0x400000000000000000000000000000000000000) :=
(br 118
closed_83_6
(br 117
closed_83_18
(br 116
closed_83_21
(br 115
closed_83_27
(br 114
closed_83_31
(br 113
closed_83_34
closed_83_43))))))
end Case83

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro p hlo hhi r hrp h3 h16 hx
  have hp : p = 79 ∨ p = 80 ∨ p = 81 ∨ p = 82 ∨ p = 83 ∨ p = 84 := by omega
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact solve_one 78 (by decide) (by simpa [Nat.shiftLeft_eq] using Case78.closed_78) r hrp h3 h16 hx
  · exact solve_one 79 (by decide) (by simpa [Nat.shiftLeft_eq] using Case79.closed_79) r hrp h3 h16 hx
  · exact solve_one 80 (by decide) (by simpa [Nat.shiftLeft_eq] using Case80.closed_80) r hrp h3 h16 hx
  · exact solve_one 81 (by decide) (by simpa [Nat.shiftLeft_eq] using Case81.closed_81) r hrp h3 h16 hx
  · exact solve_one 82 (by decide) (by simpa [Nat.shiftLeft_eq] using Case82.closed_82) r hrp h3 h16 hx
  · exact solve_one 83 (by decide) (by simpa [Nat.shiftLeft_eq] using Case83.closed_83) r hrp h3 h16 hx

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2.result
