import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Proof of Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2
-- Credit: @GusEllerm

/-
Branching certificates for `Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2` (single unequal reflection pair at `p ∈ [65, 68]`).
Lane-parallel bitmask unit-propagation engine with mirror folding adapted from merged
`Green14.W_3_16.R3.H2.R1.H2.R1.H1` by @bigdegenenergy / Michael Siebert.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2

def F0 (P0 : Nat) : Nat :=
  match P0 with
  | 64 => 0x3fffffffffffffffdffffffffffffffffffffffffffeffffffffffffffff
  | 65 => 0x3fffffffffffffffeffffffffffffffffffffffffffdffffffffffffffff
  | 66 => 0x3ffffffffffffffff7fffffffffffffffffffffffffbffffffffffffffff
  | 67 => 0x3ffffffffffffffffbfffffffffffffffffffffffff7ffffffffffffffff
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





namespace Case64
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 64 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 64 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 64 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 64 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 64 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_64_0 : ClosedState 64 238 (0x400000000000010000000000000000, 0x2000000000000005a944410100000000000000000000) :=
(br 101
(k 7 25 0xab1362e4718cf0e6608d917e182364a30d91e43645f92e35434c6c95e1b23d85f8e71a6458578e91a62ac9d0749b24684b89d0fa28c6789511a39cb31262ec2e45d8bf2b41ce2b4d319e3645c8d51222545d88d2d412e608bb15e2545a8770f624c718e9172478c3)
(k 8 24 0x1aa3a4126568e917e1c4d31c61a63645f8b32a4122569ce15a1d46a89b12638c4384d9ce2fcc70d31b2264738b91c6354a30ad1322e4678dd1aa1ce34cc722c1d21d43d8dd18e264a714a2e43b8738cf0ee5688904c8d539ca316619e3a4518b32341122b4d319239c9f0e71aa3a46e8c71e4c10648b314a428930b33642786494e25474879146354618b90e915a6391e18e28c5c8d50d91aa31c6497e0e9364698c12cc29c598b939c970448b30f233c649823a46184112638c518bf172558748d50e930434c9f15619431c699121aa5186a8e726434c9d14a25431cb91b22fcaf06790a39c2fce31aa3641ac398b91aa518af0ad24c618610cf186488224d31861d4638e72ac1562446c89217c7192a5a8698529361e45f87114e1d233c8f12a38c568568ee30c5586c94631c3643e8ab18e498748cf0da1ec538ab14623c6392e0d32b45196a374bb))

set_option maxHeartbeats 8000000 in
private theorem closed_64_1 : ClosedState 64 238 (0x400000000000010000000000000000, 0x2000000000000005a944410000000000000000000000) :=
(br 80
(k 6 19 0x10a568e90ee224538ab15e38c4b8cb34c2fc5c85f8f22144a8650de2343549b14a2ec2788911e374d91ce0e907e234d30bf3647386996654834cad1aa38c538b918632c1865f95e254b5)
closed_64_0)

set_option maxHeartbeats 8000000 in
private theorem closed_64_2 : ClosedState 64 238 (0x400000000000010000000000000000, 0x2000000000000005a944400000000000000000000000) :=
(br 88
(k 7 21 0xe32ec748910d922c294790d3274558d509121c6e8698e313e2acb50dd16a354c106c97e2ec608ab11e4b8304d317e3546194e09734c891ce14e5c86a8d931c1c6214d318e25c5d8b91b21865a8d528c3a44f8e3112274738dd16a354a9)
closed_64_1)

set_option maxHeartbeats 8000000 in
private theorem closed_64_3 : ClosedState 64 238 (0x400000000000010000000000000000, 0x2000000000000005a844400000000000000000000000) :=
(br 104
(k 6 26 0x932fc5583d0ea2c43489b11e1bc2e46e9b2214738e31823a4364518c71e4364a10d92345686a87385b0de12c6a84313a1343d88513617c398e3304348a512a2b4468d91d2488c30a514e4f8c9)
closed_64_2)

set_option maxHeartbeats 8000000 in
private theorem closed_64_4 : ClosedState 64 238 (0x400000000000010000000000000000, 0x2000000000000005a844000000000000000000000000) :=
(br 94
(k 7 20 0x609361c44c8b90d3172364a30f2374748d10569a6618518d31864e81d4c1172344648e92ac39c688dd1865882c4d324c508398671461824b84c9ce27450893186598284569a633ccb05f0ea15c488c319624c5096a1a2364af)
closed_64_3)

set_option maxHeartbeats 8000000 in
private theorem closed_64_5 : ClosedState 64 238 (0x400000000000010000000000000000, 0x2000000000000005a840000000000000000000000000) :=
(br 98
(k 4 10 0x344718cf15a2a4598e9176374c1)
closed_64_4)

set_option maxHeartbeats 8000000 in
private theorem closed_64_6 : ClosedState 64 238 (0x400000000000010000000000000000, 0x2000000000000005a800000000000000000000000000) :=
(br 102
(k 8 25 0xc73a4364648f61c45f82bce92543b8e70e734c1a612c608d12f47487b11a224358bf28c09a254379d21dc488d12141ce608410ee1f4648851462446c8951a22fc9f05c8bf0ac2f8c71522446c9321a63c82cce91461e44289d12e34c930e918231c31c6b0931923d89910a2546c87923c15e274428d311e26c4486f1a22a45e8933a4a10529d21bc3b8a10e21824783b14618c3a49313231c6c9761761843c8a11ce344c50c118a31c5c8d11b239cb105c9465a85f8711226a8e3)
closed_64_5)

set_option maxHeartbeats 8000000 in
private theorem closed_64_7 : ClosedState 64 238 (0x400000000000010000000000000000, 0x2000000000000005a000000000000000000000000000) :=
(br 107
(k 6 23 0x15a0dc6e8b30b61444d89114e21c5888d1d21261dc5586d1362946e8bd31c2ac1d96a284192698c722c688c519a172144568951322cc7386114e22c6589f16a1624d9461a62ac518b31361a6498c71ba5d8cf)
closed_64_6)

set_option maxHeartbeats 8000000 in
private theorem closed_64_8 : ClosedState 64 238 (0x400000000000010000000000000000, 0x20000000000000058000000000000000000000000000) :=
(br 109
(k 5 13 0x5f8b310e22c398cf34c35c4b8d111a668c31aa2b4658e3)
closed_64_7)

set_option maxHeartbeats 8000000 in
private theorem closed_64_9 : ClosedState 64 238 (0x400000000000010000000000000000, 0x20000000000000050000000000000000000000000000) :=
(br 111
(k 8 29 0x126648cb2843c8d51b236c36c65871152364b30fa1d4324c30c922c30ca318e14a354638cb2c47182a45898634c3689714636c668cb17a31c6c8d721c234548a114a354578e31925c8428bd152364528d51ae488478a318e334468a5136354578891b615e428d72542e4718d51b2224528a918e36c9908714a25c6980b0e62cc6b8c7126264578db2ac18665885142164578bd1521cc6489319a186334a311a35c6d96a19234c498589562445789b16a538558b5126324548db1462bc598d72ec2ec6186193a1e46488916a28c638b110e254538b917a38cad0cb14a2e4598598330f64b8b11aa628e9)
closed_64_8)

set_option maxHeartbeats 8000000 in
private theorem closed_64_10 : ClosedState 64 238 (0x200000000000010000000000000000, 0x200000000000004342e1450000000000000000000000) :=
(br 98
(k 8 21 0x192578a50f231c3a46a8470da37c910d514a4d8930354af1be30c5f1164e8748ba18e548638591be1fc388891523244995a16631cbb0e71926b81387f0a61a4208d91121744e85f1ae1ce35cad15224c7706a8d11065288b0d51dc548930ea35ca704e88f3641dc6c95e25c2742d8971864986b8d51c424cad18e1ae234a72dc18e498af18622c3f8e712e2ecab0c915e31c5b8ab0ee2b44b8619264286c8b31922ac418749263446386a9be1aa4292a1ae0ec3488308315a31ca51a221435c6a92a24ca1)
(k 8 22 0x6f88d15e26c12a639a23646185b8991b6344618d71be29ce70e713e3a4638a71f43a41326c9ae2346f86b89f1f4538c317639c9d0d109129c328750ba1b45d8950fa26c4f8d91ae39c39c5388f2dc449aa1ce35c3447393a2646a85f94e23c8b0e71a21cc498c71be3543546c95e36c37cab176508688c90e722c3c84687f08a264af1422745b8890d52546b8bb09b1863446b9d22fc18e578d70ee2ac344a112a2dc5f93e1922fc5b8471ce4295a19237c6a85f95a39c3e8ab0b73a4488c71ae5486a8bb0f220c548e70d12545f8df0d917e7483449517e20c7388b1b62ec6f94235c1a26a8db1d235c738bf2b4a5))

set_option maxHeartbeats 8000000 in
private theorem closed_64_11 : ClosedState 64 238 (0x200000000000010000000000000000, 0x200000000000004342e1440000000000000000000000) :=
(br 88
(k 7 17 0x1ae31c6c8bb12a2843a46a8931663e8748e737c39c8b0c7116354428950c65684597e1d22fc5285f95a24c6a8d71764485d8bf0fe1d2448d92bc0ea738bb10a20c318af17e1b64489d152364749861d23546388315a0ec6b86b8b32546198a15e354a30e71ae30ca7)
closed_64_10)

set_option maxHeartbeats 8000000 in
private theorem closed_64_12 : ClosedState 64 238 (0x200000000000010000000000000000, 0x200000000000004342e1400000000000000000000000) :=
(br 90
(k 6 20 0x6b9921926f8a311e25c508d917e18a3644996e2a4618548c318e4c84986f1a26a86a8b70b73142788f1322fc618a918e4886890a18a35c6c8bf29c30c688d52943546f8a70c628c418851b2274528c317e588db)
closed_64_11)

set_option maxHeartbeats 8000000 in
private theorem closed_64_13 : ClosedState 64 238 (0x200000000000010000000000000000, 0x200000000000004342e1000000000000000000000000) :=
(br 94
(k 8 26 0xa31d229c2a8921d4418e712e37c3a4398a71b22f8a50579a22742a85d1061bc528d91663c84a89714e22c428e71be558748a71b26281e4a31be3146c9221be314314ab11a548468b30c61dc6d9761d22fc6c85f15222c528a71f436c3f8df19220c2387918a2ec3e8ab1523a43986497e56839c2c95a37c628a931c344488830fa2b46c8571ce31cd50749be2a46286b08e22c6d89b18e1a2538638a71f4599260de18c4d89316636c7487495e1d23e8a317618e568bf1b25882cc5f9b637c628629a21be3146894a3a46a9420a31926f87d0c60c4378b110a25c6a8c711620c5f8991b236cb5)
closed_64_12)

set_option maxHeartbeats 8000000 in
private theorem closed_64_14 : ClosedState 64 238 (0x200000000000010000000000000000, 0x200000000000004342a1000000000000000000000000) :=
(br 102
(k 7 27 0x228691762746d86305e15c4a8d52dc738bd0750fe24c5e8bb25c3a47d1a20610fa598e71a220c3a8d527c2742f8750fe3446d8e71ae354890c91b6344ad0e91aa314a10648b31aa3396a16e16e488571361cc3589f112324568bb2fc0db1e4b71d23640584b0d227c5088315a3545f8bb23c18a5b8e91122b4258570e61c46a89512e20c5e8bf0db2d46894a0ad2fc5b8970fa2d46a8d711e4c86a96217a24c3588f1ae2cc418b11aa324a3)
closed_64_13)

set_option maxHeartbeats 8000000 in
private theorem closed_64_15 : ClosedState 64 238 (0x200000000000010000000000000000, 0x20000000000000434221000000000000000000000000) :=
(br 103
(k 7 22 0x5e9be0ea224478a519a26c5594624c28ca112a35c2346889b13a748749b61fc1a26f85d1320e46d8a10ee18c748d92bc3a4c30af27c35ca90a91b635c3788b1863346c8a718a39cb10e911e2544d8d72ec3a46689511226c628930e929cb7)
closed_64_14)

set_option maxHeartbeats 8000000 in
private theorem closed_64_16 : ClosedState 64 238 (0x200000000000010000000000000000, 0x20000000000000434220000000000000000000000000) :=
(br 96
(k 8 28 0x6b8cf11a2645e8cd0d71d25886310613429c950cf24c1d4a31921ae598598cf1dc324679561d22a4648b114e28c4497e1ce29c6a8fa1563346895a1aa27c678e911a1d4568c91622ccaf0d516635c2746794e1f42cc953141e42287d0b62c45483317e2b46a86795e5286b8e717e1ce588750451941661b90a1925586798a1ce56873863264114a50ee354b50a71461a44c8290da0d42686511218c558a519e1ae628628f22bc4686b9525b8428931622cc3e8bf19222c4c8af23c2cc748ad1ce618df)
closed_64_15)

set_option maxHeartbeats 8000000 in
private theorem closed_64_17 : ClosedState 64 238 (0x100000000000010000000000000000, 0x20000000000000645117410000000000000000000000) :=
(br 91
(k 5 12 0xcb334670cd18e3c82cccd23433caf1421664e833ccd176274a90932fc538d7)
(k 8 24 0x6112a27ccf034cb90d24d8a10c628c708a72ec34c708e72fc6d8678e717e2ec33ca50d3274294db2a40d52ec5c93e12c318a91b61a6678e71f41aa6984a8a114e3845497620c294bf23c34c308254cd2746d9560cd176678730e12144e8538c62fc3d87388713a1a6378bf0a212c478430f6548548d51c2508db2b4152384538d507e11ca119639c8906d8cd34c8d1ae38c39c4989519a1524c829ca91aa35c850668ce2747389f1a65084a8ad2e42ac538d71c62b44a85389f2e48d1c2638698cd18e1c45f8db0c70e22746d8bf2a47188706a92a2a46d8bf1c65d86d8e317647838c9d1a636c639561b6708678e31c24187088712a38c33cbb11e2ac5191213620c718c70e236c488e127c6586a8830be26c3d86d0d52b4478e11b61aa36c9f1c615a5d9425782345299a31c4c8ab10632c4b8910e229c6b8db1ce384b3))

set_option maxHeartbeats 8000000 in
private theorem closed_64_18 : ClosedState 64 238 (0x100000000000010000000000000000, 0x20000000000000645115410000000000000000000000) :=
(br 97
(k 6 27 0x5d8698e119e38c228711cc3a85913e39c31c790c713c5f8670ad21431c7f1461ce5589707912e38c7387b1061f4558bf2a413e6994a14a488b70e1234598cb)
closed_64_17)

set_option maxHeartbeats 8000000 in
private theorem closed_64_19 : ClosedState 64 238 (0x100000000000010000000000000000, 0x20000000000000645105410000000000000000000000) :=
(br 100
(k 6 17 0x31c5d89b0e2234334308ad1ce1b4b30a11ce5b8c30d517223c718cf2442ec6690a19a14e638c31aa51831c932ac284368a71b62ec6a95e12a2b48305999a31c970950578de5087d1321b4568831c24e8d7)
closed_64_18)

set_option maxHeartbeats 8000000 in
private theorem closed_64_20 : ClosedState 64 238 (0x100000000000010000000000000000, 0x20000000000000645005410000000000000000000000) :=
(br 104
(k 5 25 0x27443956294368b3146224508950d22444287d1c22b42fcd312623c618c919e3546b8e3)
closed_64_19)

set_option maxHeartbeats 8000000 in
private theorem closed_64_21 : ClosedState 64 238 (0x100000000000010000000000000000, 0x20000000000000645005400000000000000000000000) :=
(br 88
(k 6 25 0xe719221c4f88f036224238710e6124368ad0ea15e23c3e91a1ec5c88515228c5f8d51ae08731c618cf12e2445485f94a1fc518528c727c688d70a519e2bc8d15619e5c89b196698e3)
closed_64_20)

set_option maxHeartbeats 8000000 in
private theorem closed_64_22 : ClosedState 64 238 (0x100000000000010000000000000000, 0x20000000000000645005000000000000000000000000) :=
(br 94
(k 6 21 0xbe0e42a8b91ce284338cb1561a43688f0b711a18c6785724c518508ab0c23f8d504a92e1b4558cf0ea354bb0cf0d2354468cb214274449a216e2ec67889294cd)
closed_64_21)

set_option maxHeartbeats 8000000 in
private theorem closed_64_23 : ClosedState 64 238 (0x100000000000010000000000000000, 0x20000000000000645004000000000000000000000000) :=
(br 96
(k 8 23 0x14e738bf1a20e4558b30538732144387f1763844893e30c1c24284510e29c6486512a5784a8c915e27c7098e1ce19a578bf1a21cc4d9121c227c298c31560ec368d31a22fc8d09b19a324324e31c22ec7d0e710e2ac6493a10e28c538551761344e89f1a230c6989733c17e738ab1c233c46870926548324c717e38c3989b15e33c3689f16628c469620739a61fc9f1623246788d1366b86b8bf15209d14e4f8a91c630c4a8b139c4b94a1ce2fc638e111a2ac5289f19e35cb90cf1921443683b0d61cc688d715a1fc428bb14a2bc5382b8a30e620c751262c4bd)
closed_64_22)

set_option maxHeartbeats 8000000 in
private theorem closed_64_24 : ClosedState 64 238 (0x100000000000010000000000000000, 0x20000000000000645000000000000000000000000000) :=
(br 98
(k 7 24 0x3042a89907399a31c7917e1821c2468b714a23c4d8711323f8334e727418e4992a03c99a4989510623c538b714a344708638e113e254c124406f2cc7399a31c708e312a4285b89b1ce6584f86513a20c1387d0c6224308ab11e2544d8cb0cd2dcaf162196274378990ba1e4528910ea29c5f95235424cdb1722f4618c9)
closed_64_23)

set_option maxHeartbeats 8000000 in
private theorem closed_64_25 : ClosedState 64 238 (0x100000000000010000000000000000, 0x20000000000000644000000000000000000000000000) :=
(br 108
(k 8 28 0x7912e34c538d719629425c438a719a23c9518e17435c698c71aa3346904d99a2284c85b08a2a4508f61aa31c3e86710e1cc278cb16e6185e8a50d2174668cb16e30c7f0cb17226c538d710634c9f0c331431c2a8d3172314668cb14a428428990fe21c6d8a916e314669260a12dc628c3344314668cb136184618d117a1f418e35c672a48d0628db1e4698629861ec638a92441ae2945e8ce51826cb71b6284698c52743345087512635c4789512e31c3d8990a11ae4e89b1865985087f07624c6988309d25c31c9f0b326c6a8b917a58827c5e89b13a234d71262ec5c8c318a608e7)
closed_64_24)

set_option maxHeartbeats 8000000 in
private theorem closed_64_26 : ClosedState 64 238 (0x80000000000010000000000000000, 0x20000000000000720ed0018080000000000000000000) :=
(br 96
(k 7 19 0xd10ba3845394631432c4e8971ba2b45395205a97e688ad1463845485918e4984585f0c224c4b83d18e3843286f20c1a2394752e421c6285197e1ba5586b16a394990a913a31c6e98612628c0b88b05a3445386f18e4482fc419a22243b89d18631c5296e0e12b47289714e2dc5189d1a22444c8b52f42645b8c71c22f431c4b90618e528911724a8df)
(k 8 22 0x1ca688df1c229c394cb0629ca1c2508a519636cc31ba0df3846d8dd12e32c688c71e41b630c659ca2fc6f9061be1be708ad1961c42d89125416e688e10e137cb30688c5394374709be1ba25c6897a2fc990db13237c6585b1461545b8729a21ca4a8458a32cc53830c6589237cdd0df384890628a716e31c709be3445f9260df10622c4c95615c1d8658db10e22c9d14e3842744b8910ae36c318ab234498658e11b64485f8cb2b437cb31ba1ca3846e9421b628cc72a41c26f8b71461c4508bd1ca26437c728e117a31ca90bd0be31c8914a36cb50214c31ba344e51be1ec37cb31961be3c8a70df1ba508c50df20c36c5f8e11ba2cc659521ca37c6287f0cb2a4538dd244468950a30ce2444d8cb1a24b87296a24cb9))

set_option maxHeartbeats 8000000 in
private theorem closed_64_27 : ClosedState 64 238 (0x80000000000010000000000000000, 0x20000000000000720ec0018080000000000000000000) :=
(br 100
(k 6 15 0xd117e254708e514e18e394539821ca31c790c71ca2e4910c71c23746295211a17c930ad15217c468bf126598638e518a5a82b45f9164d8db)
closed_64_26)

set_option maxHeartbeats 8000000 in
private theorem closed_64_28 : ClosedState 64 238 (0x80000000000010000000000000000, 0x20000000000000720cc0018080000000000000000000) :=
(br 105
(k 7 23 0x37cdb15a09718e5e8c91fc31c6d8d62ac608830a30fe22c5484f0ee17c288a1224658d112615a538498a7152344608c90ca4886f90e19621c4d8a719236c6f8fa1421f4558d112629c5992a14620c6f87910e31c4d86d1962a45c94a1823242f8ad19637c850ad1261e44386d07e174638c91b65a85c8ab0ee1744a8791061843d86714a34463897126468e5)
closed_64_27)

set_option maxHeartbeats 8000000 in
private theorem closed_64_29 : ClosedState 64 238 (0x80000000000010000000000000000, 0x20000000000000720cc0018000000000000000000000) :=
(br 79
(k 6 16 0x2e44d8991b6728930b71465a8a915617e2745590a314194628c707a2d4384a515221c384ab192608728a91c2214a709514a274cb04398232c5588d13226c508e516a698b3)
closed_64_28)

set_option maxHeartbeats 8000000 in
private theorem closed_64_30 : ClosedState 64 238 (0x80000000000010000000000000000, 0x20000000000000720cc0010000000000000000000000) :=
(br 87
(k 7 19 0x9915230c394549c236c1a2639921c23248d13e13a2ac238a5224698344c108e1142e88d0e12b43146113a34c8306995a174328550ea2a44e8c51c230cb30b31b6394950d3166314708e529c1c26092e1462b4608a713e3145485f9b6234b90d337c34c688e50920ec5386512e274628df15622c4f9361323946d88d14a384b7)
closed_64_29)

set_option maxHeartbeats 8000000 in
private theorem closed_64_31 : ClosedState 64 238 (0x80000000000010000000000000000, 0x200000000000007208c0010000000000000000000000) :=
(br 106
(k 6 21 0x498a71c220c568c90b632c1c2324a7196548610ce14e36c970cb23429c851421824586295e344384bf0e11165b89f)
closed_64_30)

set_option maxHeartbeats 8000000 in
private theorem closed_64_32 : ClosedState 64 238 (0x80000000000010000000000000000, 0x200000000000007208c0000000000000000000000000) :=
(br 88
(k 7 22 0xc530c658a512a26c6d8a716e1b622c649ca3543949d0fa16630c36c6196e37cc70dd196344ab0df1722444e8d50d526c5595e27c49832cad13e254428750de2bc5b83b1ba18632c7d13a294728d51be608658df0ae2746e89f1aa18a498c70df2cca9059849172244df0c20ac3187d15229c4189b1ba36c728d50831aa608d12f42a44987d0df17c2e89d12a2f4318e515e25c6486590a27c5b8a514236cb5)
closed_64_31)

set_option maxHeartbeats 8000000 in
private theorem closed_64_33 : ClosedState 64 238 (0x80000000000010000000000000000, 0x200000000000007200c0000000000000000000000000) :=
(br 107
(k 5 19 0x2dc708b515a2fc6e89d17a28c3044b87f14632c2d49f10a0be308710f21d4304871361f4d3126284588db)
closed_64_32)

set_option maxHeartbeats 8000000 in
private theorem closed_64_34 : ClosedState 64 238 (0x80000000000010000000000000000, 0x20000000000000720080000000000000000000000000) :=
(br 102
(k 8 27 0x254cb344728c112e15c3489d16e2e41ac4a89d20c518dd1260a31262745b9962d4348d31ca4f8df04e89f07216c518c11a6244378691be394cb1ba35ca90b91223943149b0ae1f46f86b95216e419621ae314728df1ba4485c8d32846382c45b89332c6b8c510a1263c8891722846f8950c527c638d32343446b8470be37c3687d17220c37cb10c22242dc9b18e394bd0bd0ea2a47287b1a6648699aa132394558970ca21c6289d1a62a44189511a354af)
closed_64_33)

set_option maxHeartbeats 8000000 in
private theorem closed_64_35 : ClosedState 64 238 (0x80000000000010000000000000000, 0x20000000000000720000000000000000000000000000) :=
(br 103
(k 7 18 0x354d31421423847d0d125c2b45090e1a64f86f8e110e27c578d50af2b4990d324c2bc9516a35c668658c32c434cb30569a637c388a10ce32c5a8b310625c5889f1a2334b90991721864b8d716a2c46a8d12f41461eccd10e16426caf0c627c4989516a314588d11ca384c9)
closed_64_34)

set_option maxHeartbeats 8000000 in
private theorem closed_64_36 : ClosedState 64 238 (0x40000000000010000000000000000, 0x20000000000000794158d00000000000000000000000) :=
(br 88
(k 5 14 0x244528cf06d96e418c10db224548a31aa18a538ad0a735c35c438a315633c568df27433cd9)
(k 8 27 0x5689d13625c1562145189712a2b4388770f229c438d52944789f1365d84b96e0bb1c65098a0e31aa2dc678832843549714e26c196114a12ac6295e09933c6a8e316e1944f8c510e1c4298ab1b65a82dc3199638c2b46d91210c3c89b14615a5287183709a28c3894e15e37c518bb1362244a87d33c4286f956234c307713e2dc3a8a70aa1f46d85385507214c358710fa1342b86314627c9b06513e29c6295e18a438578c333c6a88f0cb1aa33c8d1322d43544f8711b6528d72a40fa36c6a8a31322a44d8a532c718a110a254468c51ae6c809e4e8a511a0fc6a8970992bc5485f0ab37ccb0ae23c4f82bcc315a3544689d38c30c528990ea27c4a88f1362744b8d518a6d8558cb2146c8cf1ae4882345d9960ac29871106354538b71c61ae27c538d50e25a8618fa1aa448a906b8be1247195a31433c5b95637cc1))

set_option maxHeartbeats 8000000 in
private theorem closed_64_37 : ClosedState 64 238 (0x40000000000010000000000000000, 0x20000000000000794158c00000000000000000000000) :=
(br 92
(k 6 17 0x5593e1aa304518ab1f46f86a96a0a116a7195e23c37c4f89b15e23c6d97613e628034d518a37c5b8c11861be4293218637cad0d91c62ec559ae1b24484188f12225c558a309616c3287915a21c5287f1b235cb1)
closed_64_36)

set_option maxHeartbeats 8000000 in
private theorem closed_64_38 : ClosedState 64 238 (0x40000000000010000000000000000, 0x20000000000000794158800000000000000000000000) :=
(br 94
(k 6 14 0xbe2b46d8d70d91b65789114a18635c7916e18636c538d72d436cb10bb13a2c43c8b70db2d42986d946314a11520d525c5084c9b623c448ad15e35cb9)
closed_64_37)

set_option maxHeartbeats 8000000 in
private theorem closed_64_39 : ClosedState 64 238 (0x40000000000010000000000000000, 0x20000000000000794158000000000000000000000000) :=
(br 95
(k 6 18 0x6c8750d532c5588f12a1565888d0ae04712a1ecd51c623c38cb50fe2345596e14e32c6b90a2a426c5898a1b232c3d8570b2314358a5156488558c52bc3646587b18a5e82f4cb16e254558c50a52142dc9f0b72e4c3)
closed_64_38)

set_option maxHeartbeats 8000000 in
private theorem closed_64_40 : ClosedState 64 238 (0x40000000000010000000000000000, 0x20000000000000790158000000000000000000000000) :=
(br 110
(k 5 16 0x5f972558e319e4286c93219e2fcb70e31b25086c93a2244a89f1b62b436cbd)
closed_64_39)

set_option maxHeartbeats 8000000 in
private theorem closed_64_41 : ClosedState 64 238 (0x40000000000010000000000000000, 0x20000000000000790148000000000000000000000000) :=
(br 100
(k 6 21 0x628dd19e6c86185f1b22743a86111a164358450ee2645d8c51be354850e31be2ec628cf1ba27c559421aa578314df1c62fc618618e32144a8791ba2acb90bf176374bd)
closed_64_40)

set_option maxHeartbeats 8000000 in
private theorem closed_64_42 : ClosedState 64 238 (0x40000000000010000000000000000, 0x20000000000000790108000000000000000000000000) :=
(br 102
(k 6 22 0x2dc38895182314cb10a2bc588a519e15632c6295a0db2a4a10bf2e46b8284578510ea3146099635c4d89f1f433c5c9320cb16e6d879132304bd1ba224648e3)
closed_64_41)

set_option maxHeartbeats 8000000 in
private theorem closed_64_43 : ClosedState 64 238 (0x40000000000010000000000000000, 0x20000000000000790008000000000000000000000000) :=
(br 104
(k 7 22 0x9b15e254364458df1ba2345687712a3146b9423342d4348731b2374a50cb29c35c5a8cd27c32c8909b27426c418850862b44a89d0c63542a83314e294668d72c40d920c6e96e35cb90830fa27c3b88f14e32c6a8a511a5181dc8d13220c20ca710e2bcc308913a2c4508630ce1946787913e2545a8c51aa374c9)
closed_64_42)

set_option maxHeartbeats 8000000 in
private theorem closed_64_44 : ClosedState 64 238 (0x40000000000010000000000000000, 0x20000000000000790000000000000000000000000000) :=
(br 99
(k 6 16 0x20c57838c991ae2f46a9421ae354719461765286a97e0e31a2508d71ba5382eca1106314668bf1b6588418dd30422451956162304558d71ba4681a25c8e328c608d517e21c6e8ab176234c909d14a2f4568db11a2acc3)
closed_64_43)

set_option maxHeartbeats 8000000 in
private theorem closed_64_45 : ClosedState 64 238 (0x40000000000010000000000000000, 0x20000000000000780000000000000000000000000000) :=
(br 112
(k 7 20 0x1822b46a8df0df1ae2e4a31222a443830ca321435c8b05c9ae36c8f17a0970ca618d51ae538618d71b6558618991461c44888511a1d4538ab1522846c8c52bc66822cd519a314608950af30c30c569321723e8a30a127c20c668c12a45586a8c329c6f96e1aa28c4688f0262542e8771923146086190a334214ab0d7192548628c929c30c9115e5f8618b718a3045189714a146314b913220c4f8af08f2343145389f2fcbb)
closed_64_44)

set_option maxHeartbeats 8000000 in
private theorem closed_64_46 : ClosedState 64 238 (0x20000000000010000000000000000, 0x200000000000007c8020000000000000000000000000) :=
(br 96
(k 7 25 0x34c6885109a3843c84a8ee23c458c509e16a3147505c95e1fc5984d0e61b42f8d11b226c278d311a23c9118e2743846989315223c3a8d528c17234c468c5354bb0c516e0e4468b30ea1bc368a717615c438c711620c698a515e14a5c97e0e12bc5a8b317621c628932b42d4518d333c33c218d310e13c2d8a30da31c6188509323c5d8bf1160a724cad1526485784d0da0b41f85b1923644987517e2ec5688d18a2ccb1)
(k 8 24 0xd518e1a6428d11260a13244c8db176568649221762a4538911a635c8d0ad254708dd0d918e23c708dd2dc5586c8a11a62a4708d51ba2aca50b714622c4a8e11aa344568fa1422b44289517634c468ab1c23746d9661a62243d87d1ba2b4384c70a3122528569321ba598538d52842dc951b65a86a836cc72b444863926254598b71c25c834c638d928c5b8518b71b62b49d14a2acbf0d515a0e11e44e97618e4381e4d91843e85d8e10862844d8da23c31c6719215a458dd0dd1ae5486390a2e42644989511e19c5988b1762a4688c91725a8ab31409d2dcc730c1aa6999e1c21aa698791861a631cb50d311e3e8b715618e5c8bf1b62ec6c95e0a72d46b88910e294598bb0428b314a1e45d8d111e6c96e30c628dd1b62b4b1))

set_option maxHeartbeats 8000000 in
private theorem closed_64_47 : ClosedState 64 238 (0x20000000000010000000000000000, 0x200000000000007c8000000000000000000000000000) :=
(br 101
(k 5 19 0x1aa2bc3f8b917e14a2e4549161522ac5c9221ba5d8a113228c4a89315a17e6088f0d9314618cf)
closed_64_46)

set_option maxHeartbeats 8000000 in
private theorem closed_64_48 : ClosedState 64 238 (0x20000000000010000000000000000, 0x200000000000007c0000000000000000000000000000) :=
(br 111
(k 7 17 0x578bb1ba2746b8a51322cc6c8688d912a2945d96e0b71121dc4685d12a688d51765a82acdd0a71561f4d113a15c3b8b51522b4598b71765885d8dd09e33c4d8ab16e2c4658b3152618538438da184448a91961941f454922264528b51aa1624a8ad2e4234418d914635cc7)
closed_64_47)

set_option maxHeartbeats 8000000 in
private theorem closed_64_49 : ClosedState 64 238 (0x10000000000010000000000000000, 0x200000000000007e4544000000000000000000000000) :=
(br 95
(k 5 19 0x498ab11227cbb1b621c36c9715e1823a8c308914625cb30f2254488a71961a65e8b7)
(k 8 23 0x498cf0b52844386f99636c37cab0ab2ec1b634c5d8cf37c3a8c91822d4b30cf166174418b50b3192558950df21c4786993e1a64c834ccf2946d95a19e24c6989515620c6b88516a2ec4f8678ab0f6528658cf1925694e1821761c44384312e24c6d8a114e2acd708715a1d43d8d71b26f85992a1be2ec599924481cca71b628434ccb0df116174538972cc32c5386912e5d8698cf2442b41d8a104e2242e85709e11c8d05395a22c468770aa25c8311e24c19e568df304558658a718251836cd32d46c95e0db1926f8c112e1be598cb2dc2ec3487b14635c15c348851464a86f96a1d437c608d72b42945a8b71ae24c538952646d8c92e40ea2b45d87b097234418d333c5188516a3245b8db30c1be598d30559be6589109722c5481ec438a72bc548911965682b4df2843e8db0df2dc364538c91262344b8c32e4bd))

set_option maxHeartbeats 8000000 in
private theorem closed_64_50 : ClosedState 64 238 (0x10000000000010000000000000000, 0x200000000000007e4540000000000000000000000000) :=
(br 98
(k 7 25 0x27cc11b2104358b91ae2546485a8b9264538a10650bf1641c8a70fe10c3787b16e2e44186d25c6185b8f205d97e608cb12a2dc358c91ae4881864887b1ae4f8a712e1e45086f1924e817e4b976254488990da3244e8cb214304ad17a07b13e2dc65982364af07f1220745387d0be2f45786c9122645682f93a1eca50ad33c438db)
closed_64_49)

set_option maxHeartbeats 8000000 in
private theorem closed_64_51 : ClosedState 64 238 (0x10000000000010000000000000000, 0x200000000000007e4500000000000000000000000000) :=
(br 102
(k 7 25 0x17a2a46c8b719e1b6568751462ec3645d8911523f89d10e0bd176658cf25c19e398d30761944b8710d22dc218a310e23c418b518224c5d8d917a5786f85e89513a658d91764685e8bb2fc0a533c6d95a23c4989717a2542ecbf1b24482549715e2dc678db0f2364c5)
closed_64_50)

set_option maxHeartbeats 8000000 in
private theorem closed_64_52 : ClosedState 64 238 (0x10000000000010000000000000000, 0x200000000000007e4400000000000000000000000000) :=
(br 104
(k 6 18 0xad0d737c5c8790da0ac1e8a30d31be2cc3f8c91b65a8698cf27437c7505c8b537c6992a1a61d4658c321435c679220ad1566f93231434c5f99a13e2d46d88311a2e43a8c519e35ca5)
closed_64_51)

set_option maxHeartbeats 8000000 in
private theorem closed_64_53 : ClosedState 64 238 (0x10000000000010000000000000000, 0x200000000000007e4000000000000000000000000000) :=
(br 106
(k 6 18 0x5c8bd0661ac438cb0d72a45a86792234c568a519a12e34c8f0bd18a5b8628d12fc20c678b917e30c5b8c529c1862d4d91ae2fc9f)
closed_64_52)

set_option maxHeartbeats 8000000 in
private theorem closed_64_54 : ClosedState 64 238 (0x10000000000010000000000000000, 0x200000000000007e0000000000000000000000000000) :=
(br 110
(k 5 13 0xc115a1a6274678971b6598b713e1a63044f8b71ae548ab0db2d4538b9)
closed_64_53)

set_option maxHeartbeats 8000000 in
private theorem closed_64_55 : ClosedState 64 238 (0x8000000000010000000000000000, 0x200000000000007f2220008000000000000000000000) :=
(br 97
(k 7 24 0x458cf16a2ec338750ee254990629326486e8e22344b87b0bd2746c8a30dd26c1922ecc51362b4a10ad19e2744886a97615ca90b91ba25c4d8250be0fa638a312a2745496218a2ec374b11b225c4986e93620c2c8a312a2a4b70b90dd2c44686113616c218930832a4638d90c525c508cf2cc33cab)
(k 8 25 0x689ae334518912f43e8dd0449921164d8770f228c3e8d7026cc51ba6493a06293a648d10ae2342d867284364a712a5b8678678190fa334368890d128c468dd324ad0648931aa31cd10f63146b8dd1325a833c6a9922d4488c51ae5486e94a17a2343446c94e1c46e8d515217a568a114a05e94633c8b26428c9518a14e3648516a5c8538dd16e1642b8670cd1aa3a8910a31f4528b90d11364782e4a121c284890a12b46286697a2a44289516a58814e6894233c498b706712629c5a8892f424c418751421945384115a264d714a5582b8a90de2ac3887513623463897162224568b514228c6b9661262f42f48718e35c5881425c9922dc6a8d719e458a3156374bb))

set_option maxHeartbeats 8000000 in
private theorem closed_64_56 : ClosedState 64 238 (0x8000000000010000000000000000, 0x200000000000007f2200008000000000000000000000) :=
(br 101
(k 7 22 0xae1644586b12e33c5186297a19e3f8598cf29c374669260b114c018cd0a21fc2b86b14629c498cf2543344b8c30f233cab0dd12a3146796a35c1566b8b50ca1bc4a89d0ea26c4b8c30b13143346294a5085a8dd1361d46b8a30a220c3b8cf1b24381e42c90e1243289313629c268570ee364d10bd16a2ac4e8971262cc418a91ae28c6c91219a2c43e8a90f2294558cf0c52543648716a0b11e4d108b224b906b97a374bb)
closed_64_55)

set_option maxHeartbeats 8000000 in
private theorem closed_64_57 : ClosedState 64 238 (0x8000000000010000000000000000, 0x200000000000007f2000008000000000000000000000) :=
(br 105
(k 7 20 0xcd0fa374678679462643a8d513619233c5e9761aa3749510a234324438991ba2aca10cf19226c35cbb1ba568688ab29c2f46a8dd2942e45188511a1b45086b99a1143a8a7132374b305f0da2f43a8d512a1aa4486892e1dc5988d14a58835467972374c3)
closed_64_56)

set_option maxHeartbeats 8000000 in
private theorem closed_64_58 : ClosedState 64 238 (0x8000000000010000000000000000, 0x200000000000007f0000008000000000000000000000) :=
(br 109
(k 7 19 0x3146c8c311e1624888510e35423cc9126264678bb18e09918a1f4c91422dc5188d12a2ec488c32b410e2246c88526c518ad16e2ec488c32a433c4c8d518e2444e87b15228c5d94a1965585b8a515a24c5483b11e1bc678418990de294c513a2ecb3)
closed_64_57)

set_option maxHeartbeats 8000000 in
private theorem closed_64_59 : ClosedState 64 238 (0x8000000000010000000000000000, 0x200000000000007f0000000000000000000000000000) :=
(br 87
(k 7 25 0x1aa34c558953443a88d1422ec28c2b87d11e12c2e87712a2ac5e88d176588a916e156324891860db10a648bd17634c4495a0bb0ac2f8950da05a2ecb110e1465b86a8cf1e4558678bb2b4549720ee2343d8751422c46a8c31b65a84485f1721b43d8650b215c5387719e36ccb0a11a226c4a8b517632c5c8688cb1865898a1962a45b8a311a2d4558db294598d9)
closed_64_58)

set_option maxHeartbeats 8000000 in
private theorem closed_64_60 : ClosedState 64 238 (0x10000000000000000, 0x200000000000007f0000000000000000000000000000) :=
(br 111
closed_64_59
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed_64 : ClosedState 64 238 (0x10000000000000000, 0x20000000000000000000000000000000000000000000) :=
(br 118
(br 114
(k 8 27 0x264cb1362e4608e10731c23d8531be32453864956142294559761561a4528c917a3346a8c71e431c6b96215622c658991aa5a8558e11ae12e508450d23444a8c714e2e4588d519a448688a71aa19c3b8c71be3248d0d519a35c638691323447093a36432c348d919a2d4708c52fc2ac608751361ec4c8d71be1ae588bb14e2f46a9461821e4668bf1aa3649f0bb0ca354608b91be31c468b518a27cad07095e35c5f9521be28c5f8b917a2ec708ad15227c5a86591229cc30c91422a46c85a916224518c518635ccf)
(br 112
(k 7 27 0x3a46d8bf19a03d9d2304cd172344658b30da364af03446299a578cb17e428658d90d63c86c8cd22c3346c91e2ac3047486f09e114398c91522743b8ab11e364349760c53046c8971a2154458870f22fc6d8a927c19e2ccc12b4304b505687d3046c8cf1b6344669220b33646692a1b22fc748cd0fa2545c8871a236c23caf0872cca314e374618d7)
closed_64_9))
(br 117
(br 113
(k 7 28 0x15a6b85d0d2264598af12234415a628d118e3c8df16a384678a71a63042d4528ad1561bc488e11b234c6b94612628c698e119e508608a50de2346c8d318a35c639061be618568ab2fc19e6085b1222b4688a51662fc698d71b21666292a1a230c598cf27c2843b8831460dc3f88f1222cc2b8af13e30c638df2ec23c3086f0fa2346c8c117e15a4589b1a60fa2ac5f93e3442d4a31761462b4893242b4678b50cf3046f8d92c437ccb)
(br 112
(k 7 21 0x678a916a30c48862976374568c90c915a2ec598911865b8508cd1ba2b48f0dd1661765b8c915a4f8668dd17a37c5d9561662ec5e8ab0bd374354c51161aa4188f16a5385689d15625c218a90de30c698b30b316e488d907529c6f8bb1923f85e88518223c5a8971b2528538d91aa518628ad0ba2dc4c8a312613e4e88517a2ac6c95e14e2f4bf)
(br 110
(k 8 26 0x548bd3a46985e8b312e1bc428d31aa2a47909e186558c111631c304748c71665f85f8d11be2cca50c31b25a85e8c116a20c3789718e34c5982ccbd154528bf1b24a83a44518e2344989d2246d84d88513a3046f88d1b623c5f8688bd294448b5196568638b319636c478b51122346289d1b23a4a10d51523445584991e26c3882d1b23a43a46a9121a45085f99613a2d4b327c1aa4b8651222544e8d91d236c2cc3a86d18a2444b8391b62f47f1521be5a829c4d9964f87497e0df22c890df2b41bc5f982588748db11a3045887d12e24c2c4c533424c3189911632c5a8d51be19c3a8ad18e1aa334568c716a2a49f0e9284b7)
(br 105
(k 8 28 0x2ac0792f464946304559ce1cc388c71d23544784c88f1aa3a4608bf2b42ac518fa1b63249f19635c354478d70f22fca70c717a25c558d71b6498568cb1262fc4f8771562cc6b95217a36c6388d136354538b30e925c6485e95e588608b11520ac4c8cb0e935431c6a95a4485689f17e1a2638db13223c6a8a715235c8b06395a29c5f8e730c36c688e709a25c3b8711322145588916632c5788f28430c518bf17a22c3c83f1522c47485f9421aa4489b166528142528a71862bce91ce2accf)
(br 101
(k 8 28 0x1d2588970ee1c4618a907d1ae3348b0e91d43346b8e72dc6785b8e90ee14c2eccf0d530c5393a162274748d91ae448739321ae3542889705e28c678750ee1123a45996e20c4c92a0e708e458550c2174468c31aa2dc488771663346c89d1061c42c4950cf264b50590ea1945d87d19a3a43a46693e2545186f1ce5f828c950da22c4e89b17e33433c4a93e2cc6188f0b118639cb511a6082c44996622c2c8390da1bc478511062543a8cf0e226c4b8bb1ae6f825c6f9261aa618990b118625ccf0d51624f8548b52dca10619aa15c478891662645f8e91823646f95e1521fc2987111a30c508b70c6244668a315e1646b8bb12a2645a95a1d22745d89b12e1624584d8c6264198a11aa334598bf11a2b4bd)
closed_64_16)))))
(br 116
(br 110
(k 7 20 0x728e11963646b8c10bf16e304558e50e633c8d0e51ae364678cb214394498d91962dc9b0d91562dc679860921d4668a51c232c5b9120fe3347295a17e30c678bd05e1fc4389b1962e46496204b926608b714a1bc4c8c91ae29c618cf2cc32c668d718238459867906264488ad1924e8314cb1ca3643a8ad16635c588c31c24f85b873192334598cb2846a8db)
(br 114
(k 8 27 0x5599a30c5f9961121c44d8d52bc38c2d8370ca31c4f8831462fc6a8d11f45382fcaf19e38c6a8d124426c2f8891863444889d1c628c648d519e468354af2c416e2282b0f226c3f88716233c6a8658c319e4689d04513a33c7d0e228ca909f146354538b1152344678cb21431c678c31522c4718c930425cd90679862ac6083f12a1b23e86c93e23c4389d1a2354668b1294314638c90cb2bc528e31b24c82dc9b0a61e44c88510e254528cb19a16e33c448a71c62fc6595e16e548578b727c6c9421421a4438531c630c6088f0c231c558c916e5d84b879186224358d51761363487d18212e6c85f94a09d32c6a9422c46497a15e3445087b1822c4558bd1765684b8bb13e38c6a8a317e1763e8a914a244608d91562b4b9)
closed_64_25))
(br 115
(br 113
(k 7 29 0x62996324618608a90f61c4c71a6136192238590c21c45f8c51863a830cc127434c9f16e1462fc569320b714e608649a62642e8a31f46783085d1725786489f0821e4388990af1d4518cf196428638c90fa16c4589d14a33c911662ac324518b313233c698699721dc5b88915629428c3d8fa5a8314c71a6468608850ce2644f8ad17e32c6792a1a63145a89514e27c618b31562e4a104c97e254548b90c6274458c515a7085796235c6d8dd)
closed_64_35)
(br 114
closed_64_45
(br 113
closed_64_48
(br 112
closed_64_54
closed_64_60)))))))
end Case64
namespace Case65
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 65 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 65 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 65 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 65 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 65 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_65_0 : ClosedState 65 238 (0x400000000000020000000000000000, 0x1000000000000005a84a468000000000000000000000) :=
(br 96
(k 7 22 0xd50d510e28ce70d11c62c4a505f2343a8588e7146698264e71b2234558b71aa4f84f8b114e2dc6a8d125c1d4238d50aa2ec4e8ab0ba27c4699215628c538d11ce25c2eca51ec2443b8a716e3644e86b1aa284468970ea324890b713e2241f87305a144378910f6194658a50fe344558bb1464d8688b71922344489b1aa5485087389718c32875116324324a91121c65289f0ee344ad0539b2284e9)
(k 8 25 0xc532c7487319e3743746795a2344c8679421621a41e8530ce26c398cf09713656889122196458748b20fe1cc9f1321224694a1463d89509932433ce711e1563746486e8cf22c4b89b1aa34c34c6e96216e33c4c84311a344274cb1d234c7d0e916e2249303c96e34ca112a23c33c5b8d512e4f8244508d51621dcb70fe24c3589513e2346994a39cd906997e32414a23cd92dc34c8d15a24c1ba698d90e63449f1c61924d87f1aa548698d90b10da144518bf0c62b46892e1b26784e8d111e19c738c524c558738a908e1fc4b8910ca1cc24cad15633c4e94a374bb))

set_option maxHeartbeats 8000000 in
private theorem closed_65_1 : ClosedState 65 238 (0x400000000000020000000000000000, 0x1000000000000005a84a460000000000000000000000) :=
(br 87
(k 5 13 0x739a23a4718cb3046986991a24c344a50cb1a624c718dd27c284738d11566a8d9)
closed_65_0)

set_option maxHeartbeats 8000000 in
private theorem closed_65_2 : ClosedState 65 238 (0x400000000000020000000000000000, 0x1000000000000005a84a440000000000000000000000) :=
(br 89
(k 7 21 0x32c518e70d33146a85d8c5146608738d31822dc6295207511a33c629a6304ad13a1fc122254d3224498328c508e23c1985d1462ec5389d1822246a92e3a434c658d51b25786c8b71ce3146a8e92fc19e699ba1a62bc268bf19e374398e91b24f82b42787f0aa1b4508a934c6c88f1d25282744a89f14a6c8d51ba39cab)
closed_65_1)

set_option maxHeartbeats 8000000 in
private theorem closed_65_3 : ClosedState 65 238 (0x400000000000020000000000000000, 0x1000000000000005a84a040000000000000000000000) :=
(br 94
(k 6 21 0x1921598232c748b707a21c32c7919e2b40d6698e91b21b25986d1ba4b86c8ab07a1d24b86d15a518254d9196374679221b239c6993a1b258867861162374c50ad1624981ac3a8a50f22c4629a6364a90d91a6578e3)
closed_65_2)

set_option maxHeartbeats 8000000 in
private theorem closed_65_4 : ClosedState 65 238 (0x400000000000020000000000000000, 0x1000000000000005a848040000000000000000000000) :=
(br 97
(k 4 8 0x4895a3a458887152324d3)
closed_65_3)

set_option maxHeartbeats 8000000 in
private theorem closed_65_5 : ClosedState 65 238 (0x400000000000020000000000000000, 0x1000000000000005a840040000000000000000000000) :=
(br 99
(k 7 23 0x3a4678d91261c634c448cb0d62cc6785939c538599ba3545f85488917e3049b1220d52444d8bd0e61f4678e71ba5586e8d313639c6c8bf2bc3a46989b196196568b717a4a8698e31d22acc30971ba34c5f91619e2744b8e90ca2b44c8d51864787487f1b21f4478970b72b4538a30f62644887395622c6a83e8d92fcb10ad1c6374bb)
closed_65_4)

set_option maxHeartbeats 8000000 in
private theorem closed_65_6 : ClosedState 65 238 (0x400000000000020000000000000000, 0x1000000000000005a840000000000000000000000000) :=
(br 90
(k 7 23 0x4c98e196678c51c61c6478588691222b4538c519230c449d21d24d8a906798e4b86994627c6e832cd3192374748e32f433c4e8891ba26c49897152324d906788f196264438dd1362c43b8e334c6c94219e30c648e32ac26c6e89f1262f4358c512e23c3c8ab14238c308d92bc314658a112e15e1645f0fe1e4638e315a2acc108f10e2c43f88915e27c3788d1362fc558d90ee38ca5)
closed_65_5)

set_option maxHeartbeats 8000000 in
private theorem closed_65_7 : ClosedState 65 238 (0x400000000000020000000000000000, 0x1000000000000005a800000000000000000000000000) :=
(br 102
(k 7 22 0x5f8a71862546889f0e626c6984d94a25c1ec698c323c3a4bd0579aa3a44989b0c32944c8971b2508344b71aa34cb10539a61c44e8b11a239c4c88f0f22dc6a9821121ac3a89913e254378748c1274248b11a6162478c71aa518508591122dc1485f0e6144618a91462346986a94a31c5f96618228c638738c72642649517e16e528b31b25d8748c113221c518bd1621e4548d518648831ce91462c46c8bb1865a8e3)
closed_65_6)

set_option maxHeartbeats 8000000 in
private theorem closed_65_8 : ClosedState 65 238 (0x400000000000020000000000000000, 0x10000000000000058800000000000000000000000000) :=
(br 109
(k 6 18 0x18218221c7494217e294619660a5284738c51cc264618e71fc5586993a18234c8b0608e914e5092228c6a8950618510ee1bc6994224ccd13616e304568e91565e8cb)
closed_65_7)

set_option maxHeartbeats 8000000 in
private theorem closed_65_9 : ClosedState 65 238 (0x400000000000020000000000000000, 0x10000000000000050800000000000000000000000000) :=
(br 111
(k 7 22 0x4b8bf3642c8d30cd0b234c4f8a312e2cc4e91212a3f87191a36c618668c31c625c248a713636c698d52442fc668af2a427c448db26432c6d96a2ec23c3e86b0e62f45a8a71222dc5d9920d3136498bd2b412232c6d8b315c5788f19221c518b716a628e9)
closed_65_8)

set_option maxHeartbeats 8000000 in
private theorem closed_65_10 : ClosedState 65 238 (0x400000000000020000000000000000, 0x10000000000000050000000000000000000000000000) :=
(br 107
(k 6 25 0xaf09e1443b8e7186184314649122943d82dcbd15e3a4528c52445d89b1b62846886f99a1a2468698cd2741566f8d311e30c528a119a36cb50911422ec5a8cd1b6344970cd16e39c74946374638cf)
closed_65_9)

set_option maxHeartbeats 8000000 in
private theorem closed_65_11 : ClosedState 65 238 (0x200000000000020000000000000000, 0x10000000000000435c60228200000000000000000000) :=
(br 80
(k 5 9 0xc116a31436c558c70db2b4628912f433c688d30ce244608b52942b44f87b12634cb1)
(k 8 29 0xdb19218a344649ce29c1be6d8c91563145685d1ec30c30cdf14e2445e8f22547487386f8e92f4328850a92b43d89b11e24436cb50d11be2d4950ba1a26497e0568ab2f4738810e21bc2386d0ba2d4749161723246718a1ec39c8f0d624c1d26f94e30c5498e0e92e41085d0d61e4688b517e2ac2d47b11e30c4987f11a39c2fc9518a67837c930bf2f42f46f89118e6d8648db18e31431cad1a27386f8e918e6790e0bf344638930921dc648c51322443a8cf09117e538294931ce438db34c33c3d8e712617a2d4a70e719e324c50fe0a53a4568c92e46d8d125c1a64e8931161ac5c86994e31c5a84e8a71ce6d85e92e33c16a4289317239cdf0bd1923f84998616a1a4678bd0fe21ce927c17a36c6989518e2d4618c918a748c114e39c324698930be2fc5e89b1b61b64c95a1362d44788714e2a49f0db1261bc618a72e4b1))

set_option maxHeartbeats 8000000 in
private theorem closed_65_12 : ClosedState 65 238 (0x200000000000020000000000000000, 0x10000000000000435c60228000000000000000000000) :=
(br 81
(k 6 26 0x628a733cbd0821dc4a85e86d1b64b85d08a18a6f8c910e1cc4c8d10db1be5a8ab0972e437c688db2b4608608ad192344bf0db23c33c6d8bd39c39c5c8e91be36c648b117e4f83a4208ab33c738b9182344a1)
closed_65_11)

set_option maxHeartbeats 8000000 in
private theorem closed_65_13 : ClosedState 65 238 (0x200000000000020000000000000000, 0x10000000000000435c60220000000000000000000000) :=
(br 87
(k 7 21 0x678bd05f0a61d45586737c3f8c70c708e1dc4e89f1a2244ad10e1a2608628d33a433c1b8470ca23c4f8e91a231c8b0e9254508c306b14223c738c11725882883510e1d43188d1262543b8550f22142989d19e37c5e94a1222c4698c71d239ca70529a22c4748a717a5f8204739be34c388a10f2184478c314e2c42b4e917e34497)
closed_65_12)

set_option maxHeartbeats 8000000 in
private theorem closed_65_14 : ClosedState 65 238 (0x200000000000020000000000000000, 0x10000000000000435c60200000000000000000000000) :=
(br 89
(k 6 16 0x4e89318621c7487398a18a39cab09f1ce314950db2d418a2f4a3182468a914229430c4c89314e2345289f1b63a4df0c11be2f44a8a11d257874871122264538a115234cc7)
closed_65_13)

set_option maxHeartbeats 8000000 in
private theorem closed_65_15 : ClosedState 65 238 (0x200000000000020000000000000000, 0x10000000000000435860200000000000000000000000) :=
(br 106
(k 7 18 0x17a0e9124b31a61e4618c10a917a29c870c117a31ca11ce1a22ac4c84996637c9505993a29c488d30a731c1664e9be204730e726c2a45e87512a3449704c8a913a748c10f24585388118e3a45e8a110e25c4a87527c1022a46998e39c4a89d10e24c688698c730c5295a0ba27c458c10e61641987b12631c568568961844789914e284b1)
closed_65_14)

set_option maxHeartbeats 8000000 in
private theorem closed_65_16 : ClosedState 65 238 (0x200000000000020000000000000000, 0x10000000000000435060200000000000000000000000) :=
(br 107
(k 6 21 0x851ce2fc6f8e908e2bc4d8710c11923f8a31a629c4386492214e528cf06795e39cc50e71d22946d8d319e2cc539260c51fc5a893284304388629421e45189914a25cb9)
closed_65_15)

set_option maxHeartbeats 8000000 in
private theorem closed_65_17 : ClosedState 65 238 (0x200000000000020000000000000000, 0x10000000000000435060000000000000000000000000) :=
(br 93
(k 7 15 0x1ce24c5e86d8d10fe5982f9be1be5783a8bf29c6b86b8a51b61e44e8c92e415e6f8a711e2acc50b912a3246d8c51a24b8234628d128ca10499aa37c578b916236c5f95a14224c378db19e39c33ca516225cc30b90ee26c6a8a71ae1bc628b317e324c7)
closed_65_16)

set_option maxHeartbeats 8000000 in
private theorem closed_65_18 : ClosedState 65 238 (0x200000000000020000000000000000, 0x10000000000000435040000000000000000000000000) :=
(br 101
(k 8 22 0x7393a2f4678be1243548b0e91622cc6993e13e2444389917630c7489d19e5088f0c71a6354750e71aa1ec4986717627c2086910e244951ae37c1245d8548d22843a8b10df13e25c3591609d33c6393230c6b97218633c748b912a25c5d8d31be5782fce717a2845c8c315e37c6b98205d16637c4a93e2ec3387311e304618b1122186578588951863d89b1ae46827c698df2f4468e71aa518354d30f22747389917218e39cb117621c2984f8b130c39c8d06381a304438b1186508af0bb28cad08b1522f4498a110e1b4598c70bd1324a84e8c31ec468b91d235c4d8a30ee2b4b5)
closed_65_17)

set_option maxHeartbeats 8000000 in
private theorem closed_65_19 : ClosedState 65 238 (0x200000000000020000000000000000, 0x10000000000000435000000000000000000000000000) :=
(br 102
(k 7 27 0x688750b6124658d703893a5d86b1b61a435cb90bd1e4344a10d12945686892e15a32c6b89514625c5d8db0c23f82e49b27c2ec5e8b90de07c608a51b6498d511e1b6344c30678db19cb50db0ee1846a86915630c5288116a3444d8d7122468738bd09225c618d50d527c4988f16a35ca70a30d2194608a50be23c508ad1762045a8c31b6354b10c31961945185d1561fc488bf13a2945e8951763546b8688b511e35c8d16229cb3)
closed_65_18)

set_option maxHeartbeats 8000000 in
private theorem closed_65_20 : ClosedState 65 238 (0x100000000000020000000000000000, 0x100000000000006178605e0000000000000000000000) :=
(br 87
(k 7 20 0xb62143989b18a3944485692e18639c7196227438c728d321c274378c312a29c7199e13a39c2e8cf1622b47b0c314e1ec6789b32433c638331c62fc738d528c354538649ca254698728d32c4a107195a2c44a8770ca1b44d8c5304304568c50e518a648cf14e458728e71823244789d12a55834cb11aa2b4508971863049f)
(k 8 20 0x14a34ce70e710a324718c31ca3449703b9a638c638471ca324930c315a1c4688c91c639c9b09b15218e248471860cc718e51923e82fc6390a24c488a91ce254244e3132344ab02f8c312a1ccc713212626c2f863162264689ca1ca31c6a9a63247f0688c93941d4d306495a2fc3e8711a66385f8c314a26c36887192628699ce0c717e428e71a62a4648991fca70e718e29c31c931c6254cf0ab18a3943a8991aa2a44b89d06d14e274c70e718a2c43b9a61ca31ccf0cf18e3247d1224587389314e2a45f87b0bf34c7289113a4787289b0c70ee39c729a618e53810a5f8771ce698e518e1ac4583a8d10fe3946394e6083946390a618638d51621743f8e3132274689564f833c4b8bf0e6428698cf192738648cf29c3946388105211c4b8cf1621626987f27c6a94611619c4e87d12238c5389312a34c3d8d10a73941a6588d51ce518a90e51921ec4a88713a28c4d9821aa3946087b27ca1))

set_option maxHeartbeats 8000000 in
private theorem closed_65_21 : ClosedState 65 238 (0x100000000000020000000000000000, 0x100000000000006178205e0000000000000000000000) :=
(br 102
(k 6 13 0x14630434c3193e1f4738678bf26c25c4d89f0de39c518a91fc33c548e718e4987384d14a2744289f0de558254728c72045f8530d21f4608512bc2943e8d31ca478e3)
closed_65_20)

set_option maxHeartbeats 8000000 in
private theorem closed_65_22 : ClosedState 65 238 (0x100000000000020000000000000000, 0x100000000000006078205e0000000000000000000000) :=
(br 112
(k 4 7 0x344d30af126738e314e15e628c9)
closed_65_21)

set_option maxHeartbeats 8000000 in
private theorem closed_65_23 : ClosedState 65 238 (0x100000000000020000000000000000, 0x100000000000006078205c0000000000000000000000) :=
(br 89
(k 5 17 0x689ca3146082f8c91fc4a89d12e22c2d86094218a578e71aa12a30472986156668e1)
closed_65_22)

set_option maxHeartbeats 8000000 in
private theorem closed_65_24 : ClosedState 65 238 (0x100000000000020000000000000000, 0x10000000000000607820540000000000000000000000) :=
(br 91
(k 6 18 0x8f19e394a11ce1ca3e8cd0a914e38c2f8d10ea33c509260e131c6688112e244548d118628c2f8e3254628629361ca31c708c514a26cab0e718a38466866952578c9)
closed_65_23)

set_option maxHeartbeats 8000000 in
private theorem closed_65_25 : ClosedState 65 238 (0x100000000000020000000000000000, 0x10000000000000607820440000000000000000000000) :=
(br 92
(k 6 23 0xe512a334368911aa1ca31cbf0e519a2187113a1ec47825ce513a4f8638b722c5582846496e2746a88b0e2598668ab0fa2fc2386113e2946a94631438c6a9521c6738a70cd1c639c628ab14a608e1)
closed_65_24)

set_option maxHeartbeats 8000000 in
private theorem closed_65_26 : ClosedState 65 238 (0x100000000000020000000000000000, 0x10000000000000607800440000000000000000000000) :=
(br 101
(k 8 25 0x528630be26c2a45b93225467821ca518e4e824ccd0ba23c3e87f1322742f88709d344719561a639c4a96218e2744c8870b626cb90ab1a6394c50e512617c5887f1722744a8c519e4882c45c98e3345b8d10a226c3f85b27c21c639660cf394c30d33842ac288c312e2fc2ac5f8c3394718e122431c4f8891c23443d8870ba2c4618b313a33ca107d0be16c378e31322cc4885119e25c618e50e5284708b919a458728b70da13a448a11c618a4a8698e521c458970cd27c708b318633caf)
closed_65_25)

set_option maxHeartbeats 8000000 in
private theorem closed_65_27 : ClosedState 65 238 (0x100000000000020000000000000000, 0x10000000000000607800400000000000000000000000) :=
(br 90
(k 8 26 0x7f0c517c5484510a1c630c3f8451121a43787513a638698e325426c6988f14a4986993218e274448691361bc4c8c321c126638c3324324628e530470823ccb1c61a4508c91c23d8508c51ca5684d8c112e1cc328711122546589d15a1ca508d30f60b72c42e87114224c6086921c7095e18e34c528d115221c7287196e538284d31ca3444e8af10a26c9f0e518e2bc2bc488651a26489913a2944f8c31c259823c5698e2cc4f8e52e43442b8b912e31c5788912238ccd0b11922545b87312e294a3)
closed_65_26)

set_option maxHeartbeats 8000000 in
private theorem closed_65_28 : ClosedState 65 238 (0x100000000000020000000000000000, 0x10000000000000607800000000000000000000000000) :=
(br 94
(k 5 21 0x29c4e89315628c27c528b509a18c308498ab2fc1d8a31ce2dc578e10b71c24484e99e2846a8c11c6668c5)
closed_65_27)

set_option maxHeartbeats 8000000 in
private theorem closed_65_29 : ClosedState 65 238 (0x100000000000020000000000000000, 0x10000000000000607000000000000000000000000000) :=
(br 107
(k 6 28 0x15e19228c3587d0fe244248bf2147389d13602127c6487513628c3d8e7166274a11322043249504a9823448716e14239c8f12632c3044e97213a528e30c33545581944e8565e8cf)
closed_65_28)

set_option maxHeartbeats 8000000 in
private theorem closed_65_30 : ClosedState 65 238 (0x100000000000020000000000000000, 0x10000000000000603000000000000000000000000000) :=
(br 110
(k 7 26 0x4d9ca3345a8b310a3843348b0e51dc394990e527c0b12bce519a384970e523c33c910b112e1cc518911c23144d88f1923f818a5f8c9394ab0cd1222c4708cb18a498a905999a4a8728710de3846289d1962cc810e529c324ad17a30c6a8d7)
closed_65_29)

set_option maxHeartbeats 8000000 in
private theorem closed_65_31 : ClosedState 65 238 (0x80000000000020000000000000000, 0x10000000000000720b41088000000000000000000000) :=
(br 81
(k 6 14 0x658c71b618453897124458cf06d8dd2ec3483f0fe1ec478cf2841522cc5f9ca2f4c91c21421c4408cf1ba1ac228991c2558d5)
(k 8 29 0x1361be3543e87b1961a43948d14a1acbb13e1263145d9562c41762e4490be6d8384df2541362a45f0921b43584f1621bc4f8db1964286f85588914a33c589ca1722c44e84d36c4f8fe09f17c248d517636c5892e28437c728c318a538708990ee204498a116236c29c9d10e10c6586d92e1c2548d52b408d32c5c9ca2ec6786f8ab19636c33c7d2144f89d1021be394394b110e2ec708a925c384378cb1aa568a112a5981763845f37cbd0659be394dd0658b11c27285e9be1123746a8cb13a2f4db22c1b66f8e50df1ca2642f8610e22944f86511a628458951c22346e8b132c438c3142478264cb0e229c6a89f1563146d88117a22c19e5c8a91ba3146d9760e52a46d9665f8548a10e214c4d86d8e51ba6585e8db1862848f0cb2fc2cc5884f0d216c7290237c7098e07113633c5495a394c9))

set_option maxHeartbeats 8000000 in
private theorem closed_65_32 : ClosedState 65 238 (0x80000000000020000000000000000, 0x10000000000000720b41008000000000000000000000) :=
(br 91
(k 6 17 0x3842b47f15629c498890e61c4508b11320e530c658c725c528708cb0f61844b89312a374bb0dd1722fc709460be23c4989f1ba28c4d8bd1c2648d5)
closed_65_31)

set_option maxHeartbeats 8000000 in
private theorem closed_65_33 : ClosedState 65 238 (0x80000000000020000000000000000, 0x10000000000000720b40008000000000000000000000) :=
(br 96
(k 7 15 0x3244383d1ca30c2ac6a86d13a508324c313e354951763842c4518c315223c558e10c31625284089510e3e9961c228c4589d0e52c45086497a1c22f46492a1c25284594e568508d513e2dc4e8a72e40f43c86f10e3546487114e11e458549322dcbf0a9162196558e117210e5d8a114e628df)
closed_65_32)

set_option maxHeartbeats 8000000 in
private theorem closed_65_34 : ClosedState 65 238 (0x80000000000020000000000000000, 0x10000000000000720a40008000000000000000000000) :=
(br 104
(k 6 22 0x32c5285f15618c3e8a110a354328c509d17227c648a70661fc6e8a519e2845885b9161962cc8f0c124c264318cf26c32c870c91823e8c51c2728db)
closed_65_33)

set_option maxHeartbeats 8000000 in
private theorem closed_65_35 : ClosedState 65 238 (0x80000000000020000000000000000, 0x10000000000000720a40000000000000000000000000) :=
(br 87
(k 7 30 0x1be38437c7286d2e42986b10a1c22e83d91a2244e8670c92b4528730e51be6187116206195a728df22c2e46a8df1a2608588e50ce1b44f86b10a18c1687313a2e4678d51923f86f92a0a2394618c50fa2cc5382f8f61c24b88713a5d86f8a9102234648e52fc2cc709ba1be4d86e8c51822fc689561562c44a8dd12626c7098e09b3943c89d042374388611be3845587d182354a30c918e2246e88d1563545d8e11861a2518a515a37cb7)
closed_65_34)

set_option maxHeartbeats 8000000 in
private theorem closed_65_36 : ClosedState 65 238 (0x80000000000020000000000000000, 0x10000000000000720a00000000000000000000000000) :=
(br 102
(k 7 23 0x16e31c588370e61622a4c310e2bc2e49b1be0a22dc72858986184368df15e3f88914213226c7719e29c6a82e88119e1dc358df1aa2644a84c8a912a37c9316e12630c6a94e55832cb10d62644a8711423542c4b9112468638cf28c12a4e8c10fe2bc6e8a72ec25c228791aa2ac4088f0be1824a8c716e2e46f97a1361f4368a908617c318c110e29c508770589963045187712a2dc53956374d1)
closed_65_35)

set_option maxHeartbeats 8000000 in
private theorem closed_65_37 : ClosedState 65 238 (0x80000000000020000000000000000, 0x10000000000000720800000000000000000000000000) :=
(br 105
(k 8 26 0x6d8c90ee2146a8811be0e4668990ad26c1844587f1b62dca313e17a6084f8d513628c328c71824481363f8cf2f4648c12945486a8db19e30c3048114a26c4b8df29c234528d516e31c930511be33c668990d526c1086b1b60f2538972ec2a463996064952538c719e26c6586697637c6190e08b3544c87b16e2142f86491e37c2f49713e21c2246a95a31c659660c914a5b8c11961f4548cd0b329c4987910e6886a83919e2ec4f8890d52cc27c598d528c4d8c71be578e5)
closed_65_36)

set_option maxHeartbeats 8000000 in
private theorem closed_65_38 : ClosedState 65 238 (0x80000000000020000000000000000, 0x10000000000000700800000000000000000000000000) :=
(br 113
(k 7 27 0x608a9172254288c5162204258c919636c36c5b95a29c15a608e117a254588db1f42ecbf03087d0be1bc7098e29c6187316225c5d8db17e43832c5b8a113a6391a16e28c5f8cb13a3145494a33c32c5b8e127c152304c91766986489f0d6254678bf11a32c628970c12843f8c316e142568a70cb2c4708db23c29c3c87f14a2e4568db19e384699260ad16230c5d89517e608b92bc558dd)
closed_65_37)

set_option maxHeartbeats 8000000 in
private theorem closed_65_39 : ClosedState 65 238 (0x80000000000020000000000000000, 0x10000000000000700000000000000000000000000000) :=
(br 107
(k 7 28 0x1b8c30d61bc4484911a3445f86d14a13c27c5e8c30fa1b4528e1092314498cb1fc678ab0d1182668e30cd23c33c5f8ab19630c4f8d31c64286094e19a29c4086092a27c708e32842ec4d8e31a64e85d8e31aa5184f8cb14634c7089319e344718a725c14a608cd1a62dc7195e2cc6d8dd)
closed_65_38)

set_option maxHeartbeats 8000000 in
private theorem closed_65_40 : ClosedState 65 238 (0x40000000000020000000000000000, 0x10000000000000795098838200000000000000000000) :=
(br 98
(k 6 18 0x12e5a996214348d11c61f446986284448619561863445395223c23cb90ad1b637c3488f0fa2347f0ab10e3043e89711e37c9f)
(k 8 23 0x1b60a9304658a50e62043b8df30c1ae6586b9865586f84e8a71b6558931aa2346b9c60db0ee16c368991a229c6b84d3044e94208932c35c539820ba2344e8d738c1c66094a37c7f07194224c6186d1be3449706d86d1561944098237c9f0cb14e1fc468e30e31421fc6a8d129436c659321b64b8df2b41966186b9821b43586510217c1966192e1dc508ad13e29c438db1a25a81ae5590a19a17c3b86d28438c3f9261c635c8713a1865686889b25c214df2e40b9214c31a20db2ac4b89b3540a235cc31b6658a719a458688e30d71a238c9310225c6591e12632c568730ad1fc32c850db29c36cb51be126548d10b918636c658ea0a932c688b922c2046a93e1b632c9906d1a22b41d8a706a9364f87f284b704e9ae38c468df0df1aa528559722d438c6a93621c4b8cb0cb23c344508ab09d2e4448cb24c3447189911e284ad0d111e2ac6a8db2dcbb))

set_option maxHeartbeats 8000000 in
private theorem closed_65_41 : ClosedState 65 238 (0x40000000000020000000000000000, 0x10000000000000795018838200000000000000000000) :=
(br 103
(k 5 13 0x6d8334972b4628344cb2d45588905d94a334449421ae30c8d0cd1ae4986d90e19624c628ab23c334b7)
closed_65_40)

set_option maxHeartbeats 8000000 in
private theorem closed_65_42 : ClosedState 65 238 (0x40000000000020000000000000000, 0x10000000000000795018838000000000000000000000) :=
(br 81
(k 5 11 0x678992945c8d10c51725b85b95229c196528b935c4f8d5)
closed_65_41)

set_option maxHeartbeats 8000000 in
private theorem closed_65_43 : ClosedState 65 238 (0x40000000000020000000000000000, 0x10000000000000795018830000000000000000000000) :=
(br 87
(k 7 22 0x354344a916e2ac15a658d514229ce30e31a233c9b0c31c65a86589b0b627c1483b0be1cc348cf1a213438cb70688565a8c51fc3449306a9a238cd70d11ae2944997617638c8f0ab1a235c5a8a117621c629721ae294718ad11a354a3)
closed_65_42)

set_option maxHeartbeats 8000000 in
private theorem closed_65_44 : ClosedState 65 238 (0x40000000000020000000000000000, 0x10000000000000795018030000000000000000000000) :=
(br 95
(k 6 17 0x579aa35cb919a172618790a711a3346089b244164668df1721f46b9520e330c6b8c11aa3d832cc32d430c6586f17637c578b524c38c6193e23c38cc505592632c5489118a5b8cf)
closed_65_43)

set_option maxHeartbeats 8000000 in
private theorem closed_65_45 : ClosedState 65 238 (0x40000000000020000000000000000, 0x10000000000000795010030000000000000000000000) :=
(br 99
(k 6 21 0x11230c468cd1961cc3488115e38c628719420cb304508d528c38cb702d8e628c718c32b4274568bf2e435c6688d16e30c35c9315e4385c8d717e354bb0c11722fc6a91e1962e4668c3264284cf)
closed_65_44)

set_option maxHeartbeats 8000000 in
private theorem closed_65_46 : ClosedState 65 238 (0x40000000000020000000000000000, 0x10000000000000791010030000000000000000000000) :=
(br 110
(k 5 16 0x1a2498a110a1a238c8b11a224488cf13231c6b8db06b97236ca30c71c6568af)
closed_65_45)

set_option maxHeartbeats 8000000 in
private theorem closed_65_47 : ClosedState 65 238 (0x40000000000020000000000000000, 0x10000000000000791010020000000000000000000000) :=
(br 88
(k 7 22 0x6d942374668ab0c22b42ac8d09d11a374669a219a2ac8506e97628c558c716e458558ad10e3446388f31428c568b718e3f88906896e2ac6394e16e1ec378cd18e2ac6e8cf0c624c4888d11229caf1c61c636ca506d8d12dcb50d516e5f82d49119a1844c8731762945687f136194408a330438c628bf136354a9)
closed_65_46)

set_option maxHeartbeats 8000000 in
private theorem closed_65_48 : ClosedState 65 238 (0x40000000000020000000000000000, 0x10000000000000791010000000000000000000000000) :=
(br 89
(k 8 28 0xd7122344cb1be0d72a4488ae1563e85b08d15660832cc31a25a82346f9864c8cf09914a37cdb0cf23c33c4e88f1b637c19e488a52645495a0fa2b40082d08623c678db21c13a618a70ee0743584d0da174478df15a344970d716a2946893e1a26e8528dd28c3445487f0ae19c2f8c314e1ec3a8c11be33c6d89909927c2e8a32dc2142e88f13e37435cab14a37cb90468b916a618ab1ba35c678cd22c33c518971be27c6e8b92bc33c6d89711a3446e9761562446097e0c33044c8dd172638528b90ce2446d84514e2ac548bf18231cb1)
closed_65_47)

set_option maxHeartbeats 8000000 in
private theorem closed_65_49 : ClosedState 65 238 (0x40000000000020000000000000000, 0x10000000000000791000000000000000000000000000) :=
(br 100
(k 7 22 0x3446f90a0bf28c308dd2bc38c6a9422443186a98e2ac3446f8bf18a5386a8df19e3447d0d51be5486a8d118a37c9f05d8a714a6f8a118e45838ca71a22ec5f87d13a2ac478a919e2e4930c51c62c4458bb1a24b8138972cc1465086894a31c6a85c9262a4479320970be2ec3d9be61830cdf2d417c4c85d0d22ec2385f91a2d45886511e37cc1)
closed_65_48)

set_option maxHeartbeats 8000000 in
private theorem closed_65_50 : ClosedState 65 238 (0x40000000000020000000000000000, 0x10000000000000790000000000000000000000000000) :=
(br 108
(k 7 26 0x3146e88b0f632c4d89914a36c3e8d514235c32c6d8a51923f85f8c11aa36c9f0cb1ae2fcb50ab192264cf0d716a1ec538411823546d8a523c29c0e88b12218c4d8d514a36c971a216a3244b88f13e354688cf1ba2a46b90e19e3746b8db24c26c4b83107621c228a315211c478cf1a2354508658e3142428719262644f8a711636c3f96e16e354688cf2c406e2a4d514a2c4558d11ae3744e8b518a5c8648d71723445a88713e29cb3)
closed_65_49)

set_option maxHeartbeats 8000000 in
private theorem closed_65_51 : ClosedState 65 238 (0x20000000000020000000000000000, 0x100000000000007c8808000000000000000000000000) :=
(br 95
(k 7 30 0x1a6528b10a21d43d86b11e18c4488d1b61bc488ab0dd28c4586708d0ce18c398d32746786c893122294678db2d4568568b51ba34c629760b222c568cb1b633c648fe1a61cc678870fa5382dcd91261a4438cb14a2b46493e2e413e274458b1364bd0d31b2578c3)
(k 8 35 0xd5186304588c516a1821ba6a8cb1a24b84b8c30de3247f04e98a528688618d305217c448751ba5a86097a2346c95e06195e2944d86f1921f4478e10c134cd51623446286c9ba438648d307219c398791521ec4086907e28c5d8d91a21b26a8a50ee22436452873146354bd0bd32c364698a517a3247f0d914a2c46198a3742c4628a51a2374488cb2341f40be648c52d4688791c225c2d4af1962946185d1ba4d96e0dd2bc3b823c6c96a3546e96e2843f8cb1921aa274c317a4982d44d8cb11a2c41e8e118a2944e9b25582bc628b7304b9032cdd14a284708d536432c648dd34c2f46596234434caf0d31b226c6296e2e46193e1c20f2384b70d33543246a94a16e354930649823a8dd1561b24f94e07095e6095a0a10f2184278771023144589f1aa6999e1762ac5689f14e182214518bb15a5b8e119e374db))

set_option maxHeartbeats 8000000 in
private theorem closed_65_52 : ClosedState 65 238 (0x20000000000020000000000000000, 0x100000000000007c8800000000000000000000000000) :=
(br 99
(k 7 26 0x1722143d86b196134610a6224628bb17e5e89d1a61423145c96a1f45785b8af10e1f4c30c129c2745393e36c324298bf0c91fc1e89f092214448a31b629c4d8bb13a11c6285e8c9284324b52b430c628d310a2dc5a87b1b6678608ad1b61dc4086f0c32bc448a306495a4f8cb18a18a4b8d319e458e1)
closed_65_51)

set_option maxHeartbeats 8000000 in
private theorem closed_65_53 : ClosedState 65 238 (0x20000000000020000000000000000, 0x100000000000007c8000000000000000000000000000) :=
(br 107
(k 5 17 0x5298a29c578bb15636c34c4284d11e234364af1c229c528ab17e2e4618db2dc678d5)
closed_65_52)

set_option maxHeartbeats 8000000 in
private theorem closed_65_54 : ClosedState 65 238 (0x20000000000020000000000000000, 0x100000000000007c0000000000000000000000000000) :=
(br 111
(k 7 24 0x2bc254b70fe364658c717e1561d4348d918e32c5185590e2dc468cf15e19e458730911dc28c7f2f4374bb0bf29c2ac6187113e2ec4688f14e28c3e8d71ba5483d8ab0961f45187713607c4287514e2ec638bf2d42d43985d0fe2a46586192e1dc6385f94e11a2bc870bd2746e8d102b18e4f97216e2443a85f8d9172558a712626c698b51aa5282acbd15e124268791021cc5188b17613c2e4c714e2744989f0b526c24cdd14a2a4ad)
closed_65_53)

set_option maxHeartbeats 8000000 in
private theorem closed_65_55 : ClosedState 65 238 (0x10000000000020000000000000000, 0x100000000000007e0007018000000000000000000000) :=
(br 94
(k 6 19 0x1a6214658910ab22c568db1ba28421c559521cc6686f96a1b6334558ee0df2dc6e89314a1ec6c8b90df2b4478b525c2b46d94e192334538971b2374bb0cd1a64d82b4498d934c9f)
(k 8 22 0x33c6d87713e21c6b8c91ba34c6a86f86f9b621c6589f0c23244886995214a5196e1aa334548c91ba364a706e9a628c4d8791aa37c970d10671a62dc6e8a70ca134658d13344683246890a6f88715256832cdf0d51be6c85591a15625c518a71b63f89b1922840f26f8b71ae54854926374b90cb146344538518b915a6f8538871923446e95219633c8b0c91a233c910df0d327c3b8a90d312c488c914e6c86f8510b22e43284f12617c4788114e3746892e5986c8d312a194668d116622c5086d15a2dc4b8dd1b65a822cdf0cf364388cb0d929435c770d30f20fc3990e156408528851b22043a92619e4888f0ca2d46686b8a30e21f4648b515623cb70d90ee334a70cb0ee1b4548b910e2d4478a32b42b42f84f0b229c3f877126344368cd25c1a621c6c94a1d45a8a71923444b966374bb))

set_option maxHeartbeats 8000000 in
private theorem closed_65_56 : ClosedState 65 238 (0x10000000000020000000000000000, 0x100000000000007e0007010000000000000000000000) :=
(br 87
(k 7 22 0xea10e2a46895a22c34c910cb2344786894216e22c548cb0ea1147f0a91a24d82ecdf2e46e8668a5172344930bb0e22442288f1422e4458dd29c5182485f11609c3a88f1261fc508a314e1e45c8971ba5982dcd314e2ac6e8b92f414e6996a19e6b85287f0f21845a86b1262ac298a3136374548b717a4f8d9)
closed_65_55)

set_option maxHeartbeats 8000000 in
private theorem closed_65_57 : ClosedState 65 238 (0x10000000000020000000000000000, 0x100000000000007e0007000000000000000000000000) :=
(br 88
(k 6 19 0xd3284428d933c478364cf29c116679660cf166354d32dc5c8354d328c2b4428b90e6344bb10e1aa33c911521a65e8dd06e96e5785b8bb1ba36cb5)
closed_65_56)

set_option maxHeartbeats 8000000 in
private theorem closed_65_58 : ClosedState 65 238 (0x10000000000020000000000000000, 0x100000000000007e0006000000000000000000000000) :=
(br 96
(k 6 18 0x1ae2dc4885d19a16e4b8a30e21ec3e88f0cb2bc5885b8d52cc5a8668a319212c3187b16a2c4ad0d71b25c8df)
closed_65_57)

set_option maxHeartbeats 8000000 in
private theorem closed_65_59 : ClosedState 65 238 (0x10000000000020000000000000000, 0x100000000000007e0004000000000000000000000000) :=
(br 97
(k 6 15 0x2546886d8d13346488d1ae2d42445a97a12e2f4689963045c834cad1822dc6b8b52ec3045b8db0f62e45a9620d12b45a8cd17a24c17a33cad29caf0d512e2dcb3)
closed_65_58)

set_option maxHeartbeats 8000000 in
private theorem closed_65_60 : ClosedState 65 238 (0x10000000000020000000000000000, 0x100000000000007e0000000000000000000000000000) :=
(br 98
(k 6 22 0xfe6c8c116e25c5e85c91a1b25785b96611a2bcb514e05a2244d8590ca264388bd16e2d4538b312e3249f0c12b4438b118633c688dd)
closed_65_59)

set_option maxHeartbeats 8000000 in
private theorem closed_65_61 : ClosedState 65 238 (0x8000000000020000000000000000, 0x100000000000007f2202204000000000000000000000) :=
(br 91
(k 7 18 0xbf1ae3448b19a1ae2945f93617e1f46b8a529c5a8dd1521b22f4258b51ae374ab0689922f4558750961ac468a91ae2946e8d92bc3444b889156214668cf1ba4984d8a31ae364528a912e2d44993e1b23144f87d0d61d44a8ab31c3144b8dd11a1ac548d713e184b3)
(k 8 23 0x3e8d72a4488951121cc458cb01d49d0961fc498490d2224548cd0ae31c6b99655814e689562a4364a306a1dc3989511a10e6597e0d53642c85118e28c6688f1960a719e3c88b0d20f41a86710a3744c8d52acb90cf19635c5f86c94e528688cf13e35c6387711a264648a50ab196428bf2d414e1465c88d0b21341c8a51321ec6497e33c31c679961721bc648fe2d46b84585f19a33c6c8d711a2643a87f16a1ac951aa11233c5389524cbd09f19e2e4518648fe35c5f8658d72f433c8b0d71921c41c85b0f62f44887711e2fca53141a2314c90c924c4a8a51962d4136648cb204344ab0c923c3146584b0b235c528d528c3546497219e3544a8410ea1446e8a51964588d17a0d122c2487514a35c3e8dd29c6c95e1aa35c19a5c9121d45f8a918a3744b86c95e15e25c528891aa1846b8b527cb3))

set_option maxHeartbeats 8000000 in
private theorem closed_65_62 : ClosedState 65 238 (0x8000000000020000000000000000, 0x100000000000007f2202004000000000000000000000) :=
(br 93
(k 6 24 0x2f826c5290a32c5e8cf0a24583188b0e6224298810de1f43b8870ea294628cb17a35caf0b92cc2646b8bd29c15e5c85786d0de21c3a9a21ac538bd2ac2ac628d72dc3245c8d12d4518dd)
closed_65_61)

set_option maxHeartbeats 8000000 in
private theorem closed_65_63 : ClosedState 65 238 (0x8000000000020000000000000000, 0x100000000000007f2200004000000000000000000000) :=
(br 97
(k 7 24 0xb92f4638671aa1bc678cd08518e35c7f0fa24c264770b918e2ac870911ba3349713e1d412a488cf0ce35c5e8870ea2fcc50bf26c09222c679221d4810c50d52744086712235ca90c51ba5d8638bb18a24c2f8771ba1c4c907315623c5d89519e354598dd1965785a8d7152334b7)
closed_65_62)

set_option maxHeartbeats 8000000 in
private theorem closed_65_64 : ClosedState 65 238 (0x8000000000020000000000000000, 0x100000000000007f2000004000000000000000000000) :=
(br 105
(k 6 14 0x1ba3545f8d111e1e46685e8c528c6585f94a18a374990d116e21c51879062184478cd1862649f0bd19a2044c8d70e23546e96619e344a7)
closed_65_63)

set_option maxHeartbeats 8000000 in
private theorem closed_65_65 : ClosedState 65 238 (0x8000000000020000000000000000, 0x100000000000007f2000000000000000000000000000) :=
(br 86
(k 7 19 0x24c428b90dd1862e4c909b1a24b8c708522c18e648dd13221c8d0cf34c448bb06e9264a8bf14607713622cc91a61d46e89507727c4488d1862fcaf0648b512e4d88517e1fc448bb1a631cc50cf0e23742086114631c4f8ab176234b30409a62a45c86398624c2eca71662acbd09b1762fc488951662044685b156334a5)
closed_65_64)

set_option maxHeartbeats 8000000 in
private theorem closed_65_66 : ClosedState 65 238 (0x8000000000020000000000000000, 0x100000000000007f0000000000000000000000000000) :=
(br 109
(k 7 16 0x126234448bf324618cd2b45186285b19a1f44f8811463546c94a17e15c2c87d0d6254698c318e5b86a8c92ec3245f8590ea3444388f12234c5d8b7146538528bf0de30c538b72cc2fccb0d513233c3e8530c72244f8871762dc4a8a31022b4ab)
closed_65_65)

set_option maxHeartbeats 8000000 in
private theorem closed_65_67 : ClosedState 65 238 (0x20000000000000000, 0x100000000000007f0000000000000000000000000000) :=
(br 111
closed_65_66
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed_65 : ClosedState 65 238 (0x20000000000000000, 0x10000000000000000000000000000000000000000000) :=
(br 118
(br 114
(k 8 30 0x18219624ca10cb15e488668af122384538fa35c55826ca11c23346b8f23246186a8c12244f8df0df1ae30ca90ab14210c3987f12e364708670ab3046f94a0c11ec338971b22dc498df19a0c10fc6495235cb30b7186142558b30ca334709161be32c6b9321be3844c8a913e3646496a1b2324cf0b719a3245491e19637c3b8571260b43e85f0e62943f8971322cc6a88f19a344548d72742dc6f8990c93042647b0ab186528b32ec2d45489f16e294668af2fc2ac578c91be2fc548cf31433c688ab15e2244c89d12e35ca30991c263830ccb1662ec608d11c2284458658cf1be2ec4b94a28c6a8c72b43446a8c71122b4628c116a324488d917e294b1)
(br 112
(k 7 26 0x2ec3b88f1a2234678ce19a3c87f13627c748c515a16e2642b8751221fc2087b166174358ad11e334648e930436467895142344748cd22c2ec4987314229c678d913e1b2598871a24b85d89312e26c4f8b72a43043a47b1361d426c6297a30c498a716621c3045591a1d24f8d92bc27c558c91b230cb50ab13e3a45989715a29c3d8b116e26ca30b736c6b8dd)
closed_65_10))
(br 117
(br 113
(k 7 20 0x3144b8b11422047088f06899e5a86384711e1dc4b88712634c618d932c4e8c10a313e2e44986718e30c438618b92443f8a914a6f86f9ae1622e46b8d918631c7088729c32c578df1862746b97610e18c4089f14631c3f8d31ae324608d90e25f85e8b50bd37c468b91c2558528d11922fc3449f09f2144e87b12623c508bb0d12ac5a8b11c2314ad)
(br 112
(k 7 25 0xcf1561165388110e1dc488a91aa37414a2446724c33c950bd284698508b9116364af0af2b42bc6796215e2c4568ab1ba354538a91fc2c4c108112a2f4318d91ba33cc50af12229c5d8c518237c5596616625c538df2d43145998612a2a432ca10e22043583d1822d4468ad1561fc618a719e19e4d8608ad2bc33cdf1464f8c9)
(br 110
(k 8 28 0x8f0861744a8471a62345684f8c332c638d51522443d8ab0751665e89709d13230c668ad1a619c4789115625c6f8d11fc2a4568750ba1a43f8910a623c4e8c31a236c37c6d9662ac668e924c2ac5e8950ca1fc5089312e344d90db1aa2ac5e8b31a64385e8b318636c4e87496a16a4389111a334a70e91563446d87497e34c4b86389d21c9b06c97a2cc3589111e2b45a89b1d21e43d8bf14e3346a8df28c0a72cc8b09a0e45f89b13a1e4438a91aa5882f4538ea124588a10a122c4d88f1b25784c8b117a2bc5189b1b23a4668c72e437c5986b1622bc6c88d14234cc5)
(br 108
(k 7 21 0x2946d87497a19626cb902742b33c749621164a85a8bd19e4b8528bd2ec3c85c8749622f4234a31ec3a4478b503a1b43c8bb12a5586b95217e2f46b9661d2244598ab17a28c870538b31ae748cb12a1d24384592e28c6d8bf27c2ac5988713e2ec3c8a91b65083a4b31766a86a9261b6648458a71561dc7481d1a2628e7)
closed_65_19))))
(br 116
(br 109
(k 6 23 0x18e30431c8b0ee2245089f1021cc438ad1723145f86b94e26c2f46a8c528c6784a8a114627c679a618a31c6996e2cc6e8e1)
(br 108
(k 8 26 0x669661f4588d30398cb162114348650ee1f46694a5b8e50cd2e46285c8b10d72946696a37431c6b8b728c35c6386296e1965c8e50d72cc668d507f126394770dd1ae5193e13a19a5284d0b63941e84512e374508710b31ec6986993e3548706e99635c4b8cd18e354890b711225c518d31622746a9360ba23c2083d10a394448b1136274628b90c527c6e95618e1f44d8b11ca6085a8b30d61dc3d8a912e2e4268c71462ac728c51ba5382f8b914a06b8a24589b06e1c43683d1022d4b712a2c4628cd1aa5e8e7)
closed_65_30))
(br 115
closed_65_39
(br 114
(br 112
(k 8 21 0x3046f8db14e3142844585d1b637cb70df2b437c8905096e36c4b8d11be488608db2c435c5a8d92bc3646b90e1b6468588ad16e3046d8d923c13e5b8d71621d46c8db24c29cc90a315635c608770c615a5289b14e25c2d8b713216e1bc7d16a19235c304990c61dc4b86516e498792ec1a25d8df1b65982647d13e0a4648870e62ac4b8a718a1dc6d8911a210a5682b4599822ac8d1020b32b44295e618568890e625c578590f21ac468a91022946a877142344cd)
closed_65_50)
(br 113
closed_65_54
(br 112
closed_65_60
closed_65_67)))))))
end Case65
namespace Case66
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 66 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 66 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 66 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 66 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 66 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_66_0 : ClosedState 66 238 (0x400000000000040000000000000000, 0x800000000000007a92a494400000000000000000000) :=
(br 84
(k 6 16 0x1b22244d86e9261465989d14239c478c90d9354354748930ee4682eca31aa4f8af0fe13e33c6e8c91aa26cc1)
(k 8 27 0x354304e90d210c6989f1321cc678c51ce5986a8e9136538668d913e26c3d8c91ce5f8648c101e39c6a8cf0763145f956156314278e91925a8698bf1aa1922ac739b2154669161aa1a62d4e92541b2748ab122314678e70d91ce33ca12ec1d25a8ab0e71565086698a30426c739763c8748c1166182458698f2354739ba0c919e608530d20c9304e718a2cc27c4d99a18a39c508ab1ba5d8fa1b239c368bb0f23146a9461d21a63348911a3541d24d8d3284628698551aa558648ab2fc3045f86d1223744c8431ce34cb30e919a4582ace92543346e9760cd3a4738bb1ba2ac7906e9d21ce314c11f43a46287716a26c4a8e71121e43e88b09e154a70cd1362446a9465786c86684f0a22bc6e87d16a608951aa19a34c348b51763741a8c53242e91e11216a748668b33643e8678c52ec6e88f0d9354354408710f623462992498508bb1321f4678e70e7304478ab1ba2bc2cc930bf1b224c6e99234c9d))

set_option maxHeartbeats 8000000 in
private theorem closed_66_1 : ClosedState 66 238 (0x400000000000040000000000000000, 0x800000000000007292a494400000000000000000000) :=
(br 111
(k 5 13 0xab14e2ec508509022443649516a1562d4790b517e548498ab274468e9)
closed_66_0)

set_option maxHeartbeats 8000000 in
private theorem closed_66_2 : ClosedState 66 238 (0x400000000000040000000000000000, 0x800000000000005292a494400000000000000000000) :=
(br 113
(k 5 10 0xaf1ba1924a8738c11762cc9119e09134ca30a319e3e8698df27c32493)
closed_66_1)

set_option maxHeartbeats 8000000 in
private theorem closed_66_3 : ClosedState 66 238 (0x400000000000040000000000000000, 0x800000000000005292a494000000000000000000000) :=
(br 82
(k 6 16 0x1561ec6e8af0bf1ba698911161d234c6e8ab1b25988f19e17e2d44b88b13613c6687b15e0ee2fcbb11e508678d311e2bc7d0cd13e3a4c10d539c27ce3)
closed_66_2)

set_option maxHeartbeats 8000000 in
private theorem closed_66_4 : ClosedState 66 238 (0x400000000000040000000000000000, 0x800000000000005292a414000000000000000000000) :=
(br 91
(k 7 25 0xe706b2cc3b8df13a2ac3686c8e71be5d86089d166478508e729c678bf0a131439c4687511e2fc6f8c527c11a1c4629924986c9161ce3345f85b1163146793218a718558df11a3144782b13a0c43585b1422ec7188b1e43344d8bf19e2cc9504e9b25186f8cd11239c598bf19e38ca50739922844586d1222644a8a31c657838cc914a2bc49895146548dd)
closed_66_3)

set_option maxHeartbeats 8000000 in
private theorem closed_66_5 : ClosedState 66 238 (0x400000000000040000000000000000, 0x8000000000000052928414000000000000000000000) :=
(br 97
(k 7 19 0x3a4698670fe1a63a4458cd17e1c4b50e929437c770649be34c354cd1661aa5294215e1fc4987313e1dc2f8e32a43a4bb0df0ca38c4a8770df2ec6e8f613e1d43489d0de194598ab1ba3a48d0334892d46a94639c16638cc91ba5b8284450d626c088b30e92943d8dd16e28c669220e3334a7)
closed_66_4)

set_option maxHeartbeats 8000000 in
private theorem closed_66_6 : ClosedState 66 238 (0x400000000000040000000000000000, 0x8000000000000052920414000000000000000000000) :=
(br 99
(k 6 15 0x1762fcd91d21163e89d1ce38c2fc748b52a43a4c309d28c1aa28c911d22945f95e1ba5b88f0dd16a2bc458b717e39c95)
closed_66_5)

set_option maxHeartbeats 8000000 in
private theorem closed_66_7 : ClosedState 66 238 (0x400000000000040000000000000000, 0x8000000000000052920404000000000000000000000) :=
(br 88
(k 7 20 0x8112e698559be26438c6c9822ec468499521ec364538a914637cb718e176738698cd1ce4e8538ab1a638c6f98618634cbf09119a39cd50df1ce3343d8c30bb2dc629421861ec4e86f1ce31c488bb17e24c6a8c12940972042b865156698d519231ce9)
closed_66_6)

set_option maxHeartbeats 8000000 in
private theorem closed_66_8 : ClosedState 66 238 (0x400000000000040000000000000000, 0x8000000000000052920004000000000000000000000) :=
(br 94
(k 7 22 0x478359661e4718df1261b237c699562043d86c89f1a62a4498810821445a8ab0aa1c49b19e31c2dc718cf1ba26c950d90d22046787b0ca3344d86995251812e4d99a33ce90a91123a4c309b15630ca70c915623c1d87914633c748e33141be618c118e3644f8e91a6314b1)
closed_66_7)

set_option maxHeartbeats 8000000 in
private theorem closed_66_9 : ClosedState 66 238 (0x400000000000040000000000000000, 0x8000000000000052820004000000000000000000000) :=
(br 104
(k 6 20 0x374608a314e1ec4086d1122bc718c70951163044e9ce1863a4a914a35439cc506698639cb10b11ce2dc4d8c30af294548c51ba354719421823743f89f13224c518a7102354748e31ce468c9)
closed_66_8)

set_option maxHeartbeats 8000000 in
private theorem closed_66_10 : ClosedState 66 238 (0x400000000000040000000000000000, 0x8000000000000052820000000000000000000000000) :=
(br 86
(k 8 26 0x13a2843d84f1821046e84b9661d218c5084f1822cc208471f43a46e97e2a408e27cd90bf1866f8dd2dc1766c8d11863a4c70931864485088f1123a46087d15224c618748ca104d30c916e30c5f92a11e31c5d88d08b16e23c6c8972843d869912304b10b718e37c618d10f2374bd0b718619c548bb18e3444a8dd24430c3d85117a344a70bf09b284548b316e29c4a8c733c374e30d917a24c5388b162344719461262f4688e309a1dc5098a0d311e548cf0ae38c288b118225c4d8718c316625c518fa29c5b8c517e7384d8bb0ea1245088911637461867926324374489c637cb5)
closed_66_9)

set_option maxHeartbeats 8000000 in
private theorem closed_66_11 : ClosedState 66 238 (0x200000000000040000000000000000, 0x80000000000004b0e23054100000000000000000000) :=
(br 98
(k 6 17 0x7497a3343a8c915e1363b88f0539d25588919e0cd26c648d911e254b70df1ec3a45786b1b21b43d88318e33c8d07495e25c2bc6786912e2f87d08e2ac3a8b900e1dc368b719a364a3)
(k 8 24 0x1a2334a71361f46489f1225e8748df0e91be2543d8910fa324bd1b25f83a4a71be4b86d1ba1921d2324bf1ba1b4679560bf3a46f96631c13629c688c918e748648c737c3686899e4082fc648cd1a27485e9be17e37c538d12043a46f8d133c6394a0c92cc36cbd1b22ac488670db1a2678c70da468324df23c17a324688f251829c490be1e44889716637c0912f4490be2ccd111210e6486884713e1946490231c3a86497e3741a22f8750924186489919e558374df14e344418cf18e5285991a1a24795e0db3340ab2743687312228cbf1666c89318e37c31cdd0dd192468af2dc18e748749be23c6e8364db1ba324b702f4e919a678df18e4b86e8c92ac2645b92a0f25185188f18e3745b88912a2ac33c4188f15631c8d2bcb9))

set_option maxHeartbeats 8000000 in
private theorem closed_66_12 : ClosedState 66 238 (0x200000000000040000000000000000, 0x8000000000000430e23054100000000000000000000) :=
(br 115
(k 5 8 0xdf0cd2dc3145993a1be408d10b919a518638b7152528bf)
closed_66_11)

set_option maxHeartbeats 8000000 in
private theorem closed_66_13 : ClosedState 66 238 (0x200000000000040000000000000000, 0x8000000000000430e23054000000000000000000000) :=
(br 80
(k 5 15 0x13a688891b6364b30f61c4548df16e18e2e46691e12a39c6697e1b2344748cd17e528c5)
closed_66_12)

set_option maxHeartbeats 8000000 in
private theorem closed_66_14 : ClosedState 66 238 (0x200000000000040000000000000000, 0x8000000000000430e23050000000000000000000000) :=
(br 86
(k 7 21 0x1b62dc6e85489719a37c7497e1ec558748dd19a448c708117e5787d0df16e5c8911420df36c638639a21b4408e929417231caf0ce3a46c8871ba2fc548790d125c26c5f8c71f43449f1565e86c8ab16e31c8d027cbd344648dd1562fca30df15631c5b8a119a1b4448a931437c5b8bf172334e7)
closed_66_13)

set_option maxHeartbeats 8000000 in
private theorem closed_66_15 : ClosedState 66 238 (0x200000000000040000000000000000, 0x8000000000000430e23010000000000000000000000) :=
(br 90
(k 5 14 0x1a233c468a517e20c6e8b90c91a44c8b317a13e748db)
closed_66_14)

set_option maxHeartbeats 8000000 in
private theorem closed_66_16 : ClosedState 66 238 (0x200000000000040000000000000000, 0x8000000000000430e22010000000000000000000000) :=
(br 96
(k 7 25 0x4e8b533c668a71ce374bf0992cc374ab0db20c4789b0dd24c5c8c50db152344750b317e2d43d8ab19e1bc4a93e0db374678e72bc56827c538d124c3a8ad1322fc578e706e86e5a9021d239cc909b1322bc568db0f620c688c916a4686d8d115e1dc748a719e528558db1ba1f4648b312a2b4bd)
closed_66_15)

set_option maxHeartbeats 8000000 in
private theorem closed_66_17 : ClosedState 66 238 (0x200000000000040000000000000000, 0x8000000000000430e20010000000000000000000000) :=
(br 97
(k 7 20 0x1d237c37cc50a71a24b86e8c51f4738cd0628913646f8dd15e264548e72dc638628e71ba4484c8bf1ec3a45f8a90f639c6394a13e364a30c517e568688ad1be4986c8a312e19c738df13231cb916a1ba2dc3b8b91ce2a4c1)
closed_66_16)

set_option maxHeartbeats 8000000 in
private theorem closed_66_18 : ClosedState 66 238 (0x200000000000040000000000000000, 0x8000000000000430c20010000000000000000000000) :=
(br 105
(k 7 20 0x1826791a39c33c7495e24c1724696e1f44a8dd0dd20461868942224374990dd11a2dc538c506e9465789b112598608e9172324a50a51ba36c4f8cf1822544c8ab2f41a24b86889313e294618dd1d25788f1522545b8e7112568538e915a374bf)
closed_66_17)

set_option maxHeartbeats 8000000 in
private theorem closed_66_19 : ClosedState 66 238 (0x200000000000040000000000000000, 0x8000000000000430c20000000000000000000000000) :=
(br 88
(k 7 19 0xbd0f20b53a4970bf2bc3a4df0df39c29c738b518233c329021be304648e92cc304698e918e6286f8db1d24683245f9be304328cf126478738af12629c608b530c1d25f8b30ce304738cf18634c9d0628e71866099a18e2fc698cf11a1b44188f0f627c628b519a50831cdf1d224c668c32e46c8628871661b44f8c3192364528b519a518338bf1a630c4089319a27c5186997a364ad)
closed_66_18)

set_option maxHeartbeats 8000000 in
private theorem closed_66_20 : ClosedState 66 238 (0x200000000000040000000000000000, 0x8000000000000430820000000000000000000000000) :=
(br 106
(k 8 27 0xe918a1dc698344748be1243a8dd2bc3749b1563042a469883136538649ce09217c3a8dd13631c579321524382acc715234c6f89b1ce3742a4c517a18a439220bd374538870ca304738c91664f83245f1ec244198d31823e8638d111a314970688c7124a50ab1a23a46f8c318e5a83c86b0be3745a8a513230c698970d13a4539121263a429c4f9121ec3c8990ca0df13e2496620c3148f13a5882f4b30e223c588c31ce668628911062f44c893136324588b51ce6c82f87d1ba1be4f8d10870ee1e4608b1106344498991be27caf0d11823246289f2041c44489f10637c6892e3646692a0c72bc4f8d91661cc7382d1222246687d0d1294314b116a1ce27cc10c52aca1)
closed_66_19)

set_option maxHeartbeats 8000000 in
private theorem closed_66_21 : ClosedState 66 238 (0x100000000000040000000000000000, 0x80000000000006542e0d00400000000000000000000) :=
(br 109
(k 4 11 0x354538a9162204598ad11a3644d8c5)
(k 8 24 0xa718225c6184a86098e1c44d8c915628c6c8fe1a2314718e71322ac608c91f41265a8ab18a18e738a3166166688e327c1ae638910aa39c2acc10c73248d0d70e31ae27c458670da28c628d51921cc2a8ab10e264c72bc35c39c6b8c931c4c8a30e73644b8951aa0e718a608ab136354af2043142d46b93e0c717c458fa28c6483246b98e124af0c91aa35c689021ae3448d0c538cb10c11661bc688c915e4e831ce71a23644e8af12626c6b95213221c468d508d1aa598639c62741326395e0fe1cc4c8891aa21c2d87715e26c5986b9a238c9f0b51b21b45988d0aa1fc4e85b1c6344b10d70e7364578e320411a2745798e38cc928424c3e8c91662244e87713e2ac38c738810ea2a43e8c508e1862ac8d13e29cc70e736435c3246198e14c4d8d11b2508324c712a38c6c89313a25c6889f2c4ad039c9f29c1c84b0de07927cb31922a44a8e313a20439cab1261423245a8fe244578c10af2b4bb))

set_option maxHeartbeats 8000000 in
private theorem closed_66_22 : ClosedState 66 238 (0x100000000000040000000000000000, 0x80000000000006442e0d00400000000000000000000) :=
(br 112
(k 4 13 0x2547f15e1d46488d0de1dc4d89313a314c1)
closed_66_21)

set_option maxHeartbeats 8000000 in
private theorem closed_66_23 : ClosedState 66 238 (0x100000000000040000000000000000, 0x80000000000006442e0d00000000000000000000000) :=
(br 82
(k 6 17 0x1ce6c8e11263245d8890bb2743b8811621ae39c5d8d5112274468710c33443b8b127c6d86c9660e71ae6c86887f0c6234438770d63245d9820fc6d8e1284568e3)
closed_66_22)

set_option maxHeartbeats 8000000 in
private theorem closed_66_24 : ClosedState 66 238 (0x100000000000040000000000000000, 0x80000000000006442e0c00000000000000000000000) :=
(br 92
(k 6 19 0x8d1aa39c5d89b13a13a3b87394a28c4a8970e71aa548ab09d35c31c9309d132384558fa3245886d8d914a2c45589b1c239cad)
closed_66_23)

set_option maxHeartbeats 8000000 in
private theorem closed_66_25 : ClosedState 66 238 (0x100000000000040000000000000000, 0x80000000000006442e0800000000000000000000000) :=
(br 94
(k 7 18 0x35c5391638c588ab13a13a354558db3643a82ac7094e36cbb0c31b62ac6b90228c64835cd90e11ae6086a96a28c498571623449706b8973046c95a09b1566c89d15e2ec3a8a3162314688e327c1566c8a91461cc3b8d11b6324708e3294364b9)
closed_66_24)

set_option maxHeartbeats 8000000 in
private theorem closed_66_26 : ClosedState 66 238 (0x100000000000040000000000000000, 0x80000000000006442e0000000000000000000000000) :=
(br 95
(k 7 27 0x1c23545286a9762ac3489913e18c2ec650ee1aa4e89b091152628608c522431c608a51f413a6394635c31c608c51461f4558492bc35c4d8d51324186a8a517235c930e710624c5289f1ae56831c930661241e86d1222bc328710a626c4e8d70fa27c970e12c41ce638c12cc5e8c3)
closed_66_25)

set_option maxHeartbeats 8000000 in
private theorem closed_66_27 : ClosedState 66 238 (0x100000000000040000000000000000, 0x80000000000006442a0000000000000000000000000) :=
(br 102
(k 7 20 0x13639c628d103043c926364268d12cc738d527c16a5990619225c3e8d513228c418b52bc7086a89f1a25e84c89f09f17a4985d0af2cc3b8831462e4bf0990772f4708d517e364890d517e384688e7284384398ab0c21dc4a88316a2e4448c90fa3446c8e72b42645f8c112e344648ad1c2528e3)
closed_66_26)

set_option maxHeartbeats 8000000 in
private theorem closed_66_28 : ClosedState 66 238 (0x100000000000040000000000000000, 0x8000000000000644220000000000000000000000000) :=
(br 103
(k 7 26 0x3048117a1724589f14a2fc378990fe1ce568d10a51022742e86713e1d46a94220c2fc8d09729c2b47398e17a304528bf1a23e86394638c334598690521ce25cad0cd2844e86690619a5195e19a26c418af14e2b46a8e322429c608330d218c4e87d10636c264b91aa1ce354a11c64a8578c10c62945f8a31a25882944d8a717a608c716228c3889312a344719521a229c5e8b91362fcd7)
closed_66_27)

set_option maxHeartbeats 8000000 in
private theorem closed_66_29 : ClosedState 66 238 (0x100000000000040000000000000000, 0x8000000000000644020000000000000000000000000) :=
(br 105
(k 8 27 0x17e2845889110618c518c308d17e498379161e41e45a8fa2543f8539023343349f0b939c688538d51622fc708a919a5285f8a70da20c3487f0c627c588a307a14a354a90a736c7399e16228c2a895132334708c51864485f8cf13e39c6892e1262845c8e70aa0ec6189519a3446c8b509722c3845891217e33ca90a7314ad0448da2b4248810522c43885687628c4388b0ca2343b87f0fa24c5f8b912a6b8588a71ce2b46b89b0e22a42848719a2fc628e11b657822c498af3146b8b915a364528e7182334ab)
closed_66_28)

set_option maxHeartbeats 8000000 in
private theorem closed_66_30 : ClosedState 66 238 (0x100000000000040000000000000000, 0x8000000000000604020000000000000000000000000) :=
(br 114
(k 8 22 0x19a26c5d8ab18a30c2ac9f19e1666c8528d9146274668d51c6508528cd14226c6a8991923f8648cd156408648c51c631c508cf2341423e8c519a30cbf09f19a284284bf19e488598e31322e43e8bf19e1365d85c9463644f8d124c314638d51a22ec368a117e1563e8a312622c3049b29c344678a11022245c8d912a2646a8932a430c638a110238c628bb1b22e4ad0cf18a2fc6685383b2842ac488a1324284810c92ec2a4668b32642ec598c526caf0a918a344678548c52bc4c8d917e588648bb0f224c4f87f14e17e30c8119a186608ad162364bd)
closed_66_29)

set_option maxHeartbeats 8000000 in
private theorem closed_66_31 : ClosedState 66 238 (0x80000000000040000000000000000, 0x8000000000000702fe0040000000000000000000000) :=
(br 88
(k 6 24 0x6106a2943a85b0fe21c358ab112394539821c2638a10830ae1f47195a1c238cc50e518e408608df25c5986f8e51765c831c549862cc198a510215c628b909a2bc729921863045593217637c9f)
(k 8 23 0x30c384a10e12a41ba5f92a2cc3747092238c152618b30d626c7190209d3946f8b315237437c6e8a713a5f8911c65c87092e1c22a46e8bf12238c9908f0af0e22fc3d88f384508dd18e186458ad0e116e2fc5d94a11e18c448992ac374870991ca2e4449220ad38c5f8ab0e21944a86f0d6408284e3132204558b915a374970c3132294438dd16e2fc9d08f29cc1071883304448c313637c0d44495223c3782a4e529c37cb30df2e42b48d05d9be304278ab1524c84d8e11124898a1c61c660838c308c331cad1723845f8c50e52cc30c5681b08e18c25879182244709120b3394990518af186384c72dc394398fa25c38c238ad17225c708bf2541c22cc751422940785905623c3388317e2549b324374598c91c60e53245d89d28c38c6094a29c9f))

set_option maxHeartbeats 8000000 in
private theorem closed_66_32 : ClosedState 66 238 (0x80000000000040000000000000000, 0x8000000000000702fe0000000000000000000000000) :=
(br 90
(k 6 18 0xbf0d61c46f8a113e23c3c86395a26c38cb91523242ecc50df15e2e4338ab13e2546e8c92cc2ac628c9172264338dd1824486f8c918a588a3)
closed_66_31)

set_option maxHeartbeats 8000000 in
private theorem closed_66_33 : ClosedState 66 238 (0x80000000000040000000000000000, 0x8000000000000702fa0000000000000000000000000) :=
(br 102
(k 5 14 0x4d8b91921924a88712e2d46f85d89b1924f88d102374518e3)
closed_66_32)

set_option maxHeartbeats 8000000 in
private theorem closed_66_34 : ClosedState 66 238 (0x80000000000040000000000000000, 0x8000000000000702f20000000000000000000000000) :=
(br 103
(k 5 12 0xad0b11c6448a711e2944d8bf1163846f829c569be334b9)
closed_66_33)

set_option maxHeartbeats 8000000 in
private theorem closed_66_35 : ClosedState 66 238 (0x80000000000040000000000000000, 0x8000000000000702e20000000000000000000000000) :=
(br 104
(k 6 23 0x64832449116284438a50fe1e44f88f11a2a4e50e63845a8cd28c2cc488890ea3746388b162284648a50a32d43f96e25416e7289d0f22bc488a929c628c1)
closed_66_34)

set_option maxHeartbeats 8000000 in
private theorem closed_66_36 : ClosedState 66 238 (0x80000000000040000000000000000, 0x8000000000000700e20000000000000000000000000) :=
(br 109
(k 6 16 0x4398a6f8731ba0b3314638a314a568831c62dc5c8950a513638c5b8dd26431c578a712e1f44a89f1c612cb10dd224648d1)
closed_66_35)

set_option maxHeartbeats 8000000 in
private theorem closed_66_37 : ClosedState 66 238 (0x80000000000040000000000000000, 0x8000000000000700c20000000000000000000000000) :=
(br 105
(k 7 26 0x2e4234b719e37c38c679660ec3986694e27c2dc3887b10237c678e319a5082bc5991a4189b0b722c1be5c8f20cd1a25b8df2542dc688b31b65a8648fa0b32dc6f89f2242dc668a12ac2cc7189f1063346493211e26c558a719e2e4a504099e2cc3e88314a324ad0a315a15a538831a254813e2f94e38c318c91122b44c8ab304618e5)
closed_66_36)

set_option maxHeartbeats 8000000 in
private theorem closed_66_38 : ClosedState 66 238 (0x80000000000040000000000000000, 0x8000000000000700820000000000000000000000000) :=
(br 106
(k 7 21 0x2ec579be304304708cf0da418a51ba1be314408cf27c2ec3587510e11c4e8af18a36c409161722bc8f0629765486f91232427ccd0cf19a2fc2c8a50da2243a89b18a162319561b633c528ab192304549a61b629c4786b19a27c4e8ab1423846e8c918a4686d89f12a0f62549b11e2243e8ab1162c44e85c92e162538870c92345086f952598d1)
closed_66_37)

set_option maxHeartbeats 8000000 in
private theorem closed_66_39 : ClosedState 66 238 (0x80000000000040000000000000000, 0x8000000000000700020000000000000000000000000) :=
(br 107
(k 6 19 0xd2608af1221d4408990cd15628c790cf2741766092a182204689621aa294588ab2244f8578911122ac4c8cd34c2c4ad1863746d8e3)
closed_66_38)

set_option maxHeartbeats 8000000 in
private theorem closed_66_40 : ClosedState 66 238 (0x40000000000040000000000000000, 0x80000000000007804f1830000000000000000000000) :=
(br 94
(k 7 20 0x1be18a36c8d132294718518b711a38c7905c98649822c5d8c33844695a1fc2e46d9ae14e30c4c88f0fe4483c8bb1463e87098e15a24c2886111231c438690be14c468990f22046c8c51ae6e86e88f16e31c6289b27c1b6568df1b22dc2e89f0f626c91)
(k 8 22 0x6b9723444f82e4d724c344af0bb1a237437cb90ce1eca10c71c63a8a918a1a228c298c70ab1843142e4db13e344a10d2156578688c6408548c51a2538638c51ba0a114a518df1a25c86b8dd2bc549321b620c3a8d10dd13e1f4328791b618e4189d17638c990dd2b4548a72dc38c6f85597215a6b8538de1c44a831c9914e38c4587b12a1bc6f8ad24c38c6895e618628e30a71c65b8dd1322b4d90528b928c6f86f92613c294a70df2ac4485c8df1fc294af0df1564586294213a2ac6c8db18a284ad0df2a45b82acc31b61b4688711322246f8d72541945488b0da3443a84b1560bc3c8a51be35c35cbb2042dc8f384274718dd156364528a90e1156294c31ae186384c72341a2568df0ad0e31f4258b914e26c2188912a1ec6c9861b629c638d13142e4568811b21bc508a711e2acb70c338491))

set_option maxHeartbeats 8000000 in
private theorem closed_66_41 : ClosedState 66 238 (0x40000000000040000000000000000, 0x80000000000007804f0830000000000000000000000) :=
(br 96
(k 7 18 0x9916e3646e83644196e1dc3f85d26c55850891136374558fa1565386b87511a364559860d935c5b8db1761743488f18a2ac9f0a11ae3749509911e38c538ad13e36c55926156374890d72f42ac5b8930ba16e3f86b91e2f4569c20db2dc538c315635ca9)
closed_66_40)

set_option maxHeartbeats 8000000 in
private theorem closed_66_42 : ClosedState 66 238 (0x40000000000040000000000000000, 0x80000000000007804f0820000000000000000000000) :=
(br 88
(k 7 18 0x38c6f88d0e11be2ec718db2843485b89514a2ac6f8e32bc1c61fcaf0ab14a45865096448708db1c6498688c51c2538258790f637c4e85f1c64c8a90688bb2b47187f0a32643a9ae1c22dc719220e12b46f8a32f438c5b9b21c22acc1)
closed_66_41)

set_option maxHeartbeats 8000000 in
private theorem closed_66_43 : ClosedState 66 238 (0x40000000000040000000000000000, 0x80000000000007804f0800000000000000000000000) :=
(br 89
(k 6 20 0x688990c32344e8bd14a37c0c22a43f8ab10631c2589d0f65b8df1c66e8608ab18631c4489d162364ad1b61563046d93e1a2234a30dd2ec30c1689108e2ec588db254234af)
closed_66_42)

set_option maxHeartbeats 8000000 in
private theorem closed_66_44 : ClosedState 66 238 (0x40000000000040000000000000000, 0x80000000000007804f0000000000000000000000000) :=
(br 95
(k 7 21 0x2bcc313a24c2e4559b229c5e8a51060ab186458831363145d87b11a29c498a51ae6f8162499c26086f88b0ae1fc548c31621ec384a111a194478364b90f65e89d2dc1b224c3e89b122314ab17a28c448790b631c3d84d12a2bc529ba18235c5e87b14a194638dd1764f86e8d917a2c4b3)
closed_66_43)

set_option maxHeartbeats 8000000 in
private theorem closed_66_45 : ClosedState 66 238 (0x40000000000040000000000000000, 0x80000000000007804e0000000000000000000000000) :=
(br 100
(k 7 25 0xbd1c25c8dd18a1c25f8d9061946388670bd13237c3b89d2043747b0459be3e8910df1c224c629520dd2ec338bf2841165c8df152284870df1422ec288611222a43888d10e3143d8628bf2046e95e14a3146e88112216c258bd0f624c5d8bf27c1c210c388890f62a44c89f18a374a325417e5196618a2fc4a851102384314df1222a46e8b323c3146f883122254598d92c4254708b916231c5089f15e374ab0a538c2646e8bf152384c1)
closed_66_44)

set_option maxHeartbeats 8000000 in
private theorem closed_66_46 : ClosedState 66 238 (0x40000000000040000000000000000, 0x80000000000007804a0000000000000000000000000) :=
(br 102
(k 7 23 0x609b62fc388374c11b62b42487f15635c4e9263146885688d1b65785992a0e124c578c51ba35c689121b62ac7094220416e124af14224c6e8bf2e42046e8d72642dc598d11ae2acb10b317e2e4378a71122c46b8991861443c89f2f4648e3)
closed_66_45)

set_option maxHeartbeats 8000000 in
private theorem closed_66_47 : ClosedState 66 238 (0x40000000000040000000000000000, 0x8000000000000780420000000000000000000000000) :=
(br 103
(k 7 27 0x528578350ba19c3d9062042846e94618c558b10dd2742c4b313e2542dc518a12a42c43b87b1be438578a10aa2ac7d05094a5688f1b215a6b81ba418d728c568df0e21f4318a911e364599121b235c5d92614235c6c8933042c45088114a264cd0d916235c4d8bb0d930428495126334bf)
closed_66_46)

set_option maxHeartbeats 8000000 in
private theorem closed_66_48 : ClosedState 66 238 (0x40000000000040000000000000000, 0x8000000000000780020000000000000000000000000) :=
(br 106
(k 8 24 0x3846f956508d911e1c4688468df1a2498284ab1263449d06b956548558c919e364951322043644c89307a1c45484b1ae2346691621c718db0e317e4f824c4f9821e4548b91b236c438df26c3246888d15617e26c6088719237c4f8ab11a33c6d926294bb0df1ae38c6d8bb18e234bd0e117a27c2888d10e334548bb1a236c7194e08b3445087511e2ac5f85489114235c4c81f2e46685d9c60d122c488811321dc3f86b14221c678cd1c64a89b13e2f4af)
closed_66_47)

set_option maxHeartbeats 8000000 in
private theorem closed_66_49 : ClosedState 66 238 (0x20000000000040000000000000000, 0x80000000000007c2031004000000000000000000000) :=
(br 99
(k 5 10 0x9d17a1b2418c516a0d137c8b14633c16e5e8b5172578e1)
(k 8 24 0xd716224c558d90dd2741122acd92944686b87d0c6234328950d24f96e03992a274529a22ac2dce10dd14a2a4870689a6518698fe1be4087511629c4695e1426a86c87d0ba2844b88b0ce1ba518d51121ba4a8354d31be5796609334c6c89904a8b134c6c96e25c358a511a1fc364688cf1f46f8348b31c23745586b0c21fc4588d12e578679220d928c6f942354b506e88b2d42d44191a2c408a6c8d51121e45887d2ac3d84584b0da19c468710722443588915633c589ae13e33c5b8a30ba24c3488f12a3449d1c20b73646f86c89f1a26b86b93a384a52f416a2ac4c8970b62a42e8a111e2cc408b11222dcdf30c37c528d70df2bc6e8831422d43a8d50b5132274588d71022cc37cbd254709720b22643d85a92a1864487f1722445786f8d927c508a31662746e9760e136434cb51522ac478bb1420d534c8716216a3846e88b1a23547d17230cc5))

set_option maxHeartbeats 8000000 in
private theorem closed_66_50 : ClosedState 66 238 (0x20000000000040000000000000000, 0x80000000000007c2031000000000000000000000000) :=
(br 86
(k 6 16 0x3388b13a20c194418ab1f43c89f18e1c2578b30d11c21cc3d88318e528384419a22ec6794237433c6396a0c737c5d8d713a254498b51c25c8c5)
closed_66_49)

set_option maxHeartbeats 8000000 in
private theorem closed_66_51 : ClosedState 66 238 (0x20000000000040000000000000000, 0x80000000000007c2030000000000000000000000000) :=
(br 96
(k 7 22 0x328d90d210c3a8b91263143d87f11a34c5390631c31c438d31862dc4a8e1244234708d112a1944c88b2f44e85e8e116629cad0b533c3644b88d18a34c4c8b313a2f434ccf15a58830c3f89d17a234d51c22dc568c5142364bb)
closed_66_50)

set_option maxHeartbeats 8000000 in
private theorem closed_66_52 : ClosedState 66 238 (0x20000000000040000000000000000, 0x80000000000007c2020000000000000000000000000) :=
(br 100
(k 6 17 0x34c1b234cb71aa3e89f0274b7364bd0d3294498d10bd12e5a8c305b93a1546b8b531c2dc5c8bd1ba468638d722c1565b88f10224c5085b14a21c4587d16235c6289f2b416a5b8a114a2546a8b11162b4c1)
closed_66_51)

set_option maxHeartbeats 8000000 in
private theorem closed_66_53 : ClosedState 66 238 (0x20000000000040000000000000000, 0x80000000000007c0020000000000000000000000000) :=
(br 109
(k 5 11 0x384678d7176142568528ad1a2384af0d71a233c910af142254b90b9354598dd)
closed_66_52)

set_option maxHeartbeats 8000000 in
private theorem closed_66_54 : ClosedState 66 238 (0x10000000000040000000000000000, 0x80000000000007e4427000000000000000000000000) :=
(br 94
(k 7 22 0x1922a43e8db1a616e4d8d90b712636c548810df2fc4d89729c3246d8d90df12e20ca71765682fc6d94e2342282f0e220c4b89b11e17c36c8914a1f4498c92e42ec4483f17226c3a9a215637c1b84b0df1cc438d11b62e42f92a274112254688bb37c568911a624cb1)
(k 8 25 0xdf0d31ae1624984312e1be508751725b86c86d0f22aca306c8df33c698b114626c6b9520b20cf1043689b1b61f44786f12e6c8d706f99a2dca1146142364d3152568588d70cd36c5488709e1b43f8a311e2e445836c418b910e678d314622c6b95a578172679be34c198568991be2545b99a3648105b99a37c4988f10228c6b86f9b62bc3a86f88715e3345589514635cad0579be34cb12fc19e1d4258831ae284df0d90ae23c3084f10634c6b8b1156568a319a4682a44097e294668d71b233c910d912a25c468ad0ae2e4558df0fe2bc6d96a15a1b235c5a9162946681ae549be334af06b9be4c8790d719a5386f8cd0d21c45396e17e35c5b8a70ee1e4218d92045189113a5d8518ab17e224478b916e14a2d45b9766486786b8a510626c5a95e24c488d30568b92bc811460b937c698cf23c4482c4af14633ca10cd254d1))

set_option maxHeartbeats 8000000 in
private theorem closed_66_55 : ClosedState 66 238 (0x10000000000040000000000000000, 0x80000000000007e4425000000000000000000000000) :=
(br 97
(k 4 11 0x2f44088d1422d46487b1a22e46b8d9)
closed_66_54)

set_option maxHeartbeats 8000000 in
private theorem closed_66_56 : ClosedState 66 238 (0x10000000000040000000000000000, 0x80000000000007e4424000000000000000000000000) :=
(br 96
(k 6 19 0x17a5b8d716219e3645e95a2044687506c95a2ec5e93a1ae364a51560d71025d8d319e264970cf16e3f8528ab1a61fc6c92611a2ac5697e0bf33c5b8d72a42fc33cad0e22f46195e10235c4a8b714a364b90d717a364b5)
closed_66_55)

set_option maxHeartbeats 8000000 in
private theorem closed_66_57 : ClosedState 66 238 (0x10000000000040000000000000000, 0x80000000000007e4420000000000000000000000000) :=
(br 98
(k 6 15 0x364668a319210e24c4a8bb17a1dc9d15e16e448d105699a678b105c88d24c328570669262e4af0f61764885f9622745688316a364c1)
closed_66_56)

set_option maxHeartbeats 8000000 in
private theorem closed_66_58 : ClosedState 66 238 (0x10000000000040000000000000000, 0x80000000000007e4020000000000000000000000000) :=
(br 106
(k 7 22 0x5f8b924c418791ae3344e8d909319e3646b9621362e4608d91a65e8588ea13a3345e89b0fe25c6c90e14e4086c96a3441e4588d11ae548418ab19a4685f8951a233c910b51a22a46f8ab13a2346b86b8bf2c4a10b9162528c5)
closed_66_57)

set_option maxHeartbeats 8000000 in
private theorem closed_66_59 : ClosedState 66 238 (0x10000000000040000000000000000, 0x80000000000007e0020000000000000000000000000) :=
(br 110
(k 5 13 0xa3152204468d11923046b86b8c52dc344ad03c8d112636cd32f4558b9)
closed_66_58)

set_option maxHeartbeats 8000000 in
private theorem closed_66_60 : ClosedState 66 238 (0x8000000000040000000000000000, 0x80000000000007f2220010000008000000000000000) :=
(br 95
(k 6 24 0x1444d8590be31c6a86b3646486d12a1ec548771721ae3244b89518a11c3b89b1c424c668d713231c548b70f626c8d14e2942b4448a916e598b50b92bc2e4628a91ae5d891)
(k 8 26 0x4986d11217c6c86e87d186364b70dd186578328730ee3646387d0da508324c712a364d706b96e1a25783106611c6c9020a10ae5b86d15e3648d19e14211c468d719e6a88f0c91864c8648cf0de1ac4387d14230c5b8d70b654835c6a89b1064585b88115a30caf0d52a42d8cf1ba5d86c9561aa3743446195e35c638cf1562ecb50c31762bc508a91562dc568d92e41a21446788318a4587118e1a2498c30c918620c6c8cf264264bb0569863645b8cf19235ca90d72ac5a97a0c51862f4558cf1aa2e43448d1e4cd0810f62844d8ab176374678d50dd1925c94a2440d522cb91b2204258d713e2843a8678cd0f21a43689d0ea284b71522d43e86a95e15235c50976244a70cd0558cd1e4b90b626c6e8a115e15a498890dd19e354a90a12d44c86e8cf27c1e44f94e31c3546e976244b3))

set_option maxHeartbeats 8000000 in
private theorem closed_66_61 : ClosedState 66 238 (0x8000000000040000000000000000, 0x80000000000007f2220010000000000000000000000) :=
(br 63
(k 0 0 0x0)
closed_66_60)

set_option maxHeartbeats 8000000 in
private theorem closed_66_62 : ClosedState 66 238 (0x8000000000040000000000000000, 0x80000000000007f2020010000000000000000000000) :=
(br 105
(k 6 21 0x2f4688890c21d44188f15633c6e8d50649a22ac678d52bc0ea1dcbd1aa324811362642644d8af13e33c8d0b92fc33c5f89f294344a704897a26c388af17e2046e89914e5986889b16629ca1)
closed_66_61)

set_option maxHeartbeats 8000000 in
private theorem closed_66_63 : ClosedState 66 238 (0x8000000000040000000000000000, 0x80000000000007f2020000000000000000000000000) :=
(br 88
(k 7 28 0x13a2b4364618790be5f84e8621723d88d061972478a10d329c2e45f8ad2cc34c7f05e9722846c9321b23e8364d533431cd10c312a3345c8d1314284638d91a22fcc903145f8ab2f4598c934c9104b17234c668910c32b42f8451a22545396e1a22dc4884b192448458b3294284598d51b22ac9f05f97a204468b7096114538d112a27c5295e1422bc4089f0de2ac2d8a50fe2b4598bd1222dc619760c517a5f8d51922ec538d12a42ecb5)
closed_66_62)

set_option maxHeartbeats 8000000 in
private theorem closed_66_64 : ClosedState 66 238 (0x8000000000040000000000000000, 0x80000000000007f0020000000000000000000000000) :=
(br 109
(k 7 20 0xbf16e3444487d12a33c478d514e1922744b8d32044885394226429c5086d10233c4889929431434c5b9421ec2989113231c538691a25883446a9165d8488a512e2845f89301dc398f234ccd204538bb2cc224528b316e2ec689520bf10e23c498791a62ec3d89b1a2648b716633caf)
closed_66_63)

set_option maxHeartbeats 8000000 in
private theorem closed_66_65 : ClosedState 66 238 (0x40000000000000000, 0x80000000000007f0020000000000000000000000000) :=
(br 111
closed_66_64
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed_66 : ClosedState 66 238 (0x40000000000000000, 0x8000000000000000000000000000000000000000000) :=
(br 101
(k 0 0 0x0)
(br 118
(br 114
(k 7 29 0x6f8b7274368810c329c628ab0ee22c4a8448952bc30c6b84b17e2f4a308918e4c8668c91563145e8fa1122ac9f0d11be3244c8c71fc17e4e88f1ae54854936294344d51b21a22946f899152354648d918a46837cc31562c4708991b2488648a51ae2246289114e3846c8b70f23344d87089b2a4a109917614c688a518e224548d519a6086c87b18e3144c8691ae67819e5497e2344c8c91822f4b30bd0ae24c468cf1822946c8a118a2ccad)
(br 112
(k 6 24 0x1d2264538c51122f45a87d1222546d8b11862dc3699a15e2dc548731922045686f13a2645a98204b96e17c3699a3046891e2ac6c85d87b156224508a70ba254628db17e678668bb15a19a5b84d8f21f4588d92946e8d7)
(br 107
(k 7 24 0x559923a45e86192628c2ac4d88b2bc3247f0df0ea1fc4d8a712e28c7b0e91a64e8e71ba31c6886f99a2ec31c1dc9d0aa13e2245a89229c558e719a5884489d1ce1ec518bb162374990ad1be2647494a0ea34c668d1234192668df1223745596e0c937c6689b1ba3a4a105b99a6d8cf)
(br 109
(k 7 21 0xe639c2dc398912843345b8f23a47185985311e1443d8a71c6014518d11ce57837ccd18a39c588d10e91e46a8e3204142668e70a734c748a92342bc538d51a22cc9315a14224c4f8cd11e2244c8a91aa2cc688e72942dc2685b0ca314738af2fc314cf05b889126244cd1522b4678bf1aa4d818cd30e2344538c515a3a45483714a26cbd)
closed_66_10))))
(br 117
(br 113
(k 7 22 0x182678b719225c2dcc30b137c6385c8c91626b8538fa1922d45086312e37c3e8c31a202c698e123c11e5b8df2442546f8b11422948706296e37c5a9561be35c5c86d0ae2545a8c1162384ad0689be384478ab0fa31c3848d1821c25695e15e1a43e8870962e43288d1322a4648ab1b23846297a0c92b4698b71563645e8c327c34c6489716223c568810b1284528d71323845b8a70da2d46c94617a27c6f8c716a304b3)
(br 112
(k 7 23 0x37c5c86d0ee2244c8911ba2d4628c119218a1ba3144d9265b8538bd34c3145b8ab1924088f0b72b4204569861b2518678b714a2b433c891ba2743e8b51a637ca10df1865886f8bd15a2d4558c114623c648811865f8698cf10e30c40893172264588ab1462fcaf)
(br 107
(k 7 27 0x2fc5a8c10a52bc364a30cf24436c890591b24e86d8fa1b63889914e2847386d06d96e28c3c86d1d2304811561823a43e8a717239c4c96207b16a39cc11721f4508c91b215e5892a19e274588950c91dc3e8a30f22845590e34c304508911a628c34cb10e91f43045f8e91624e85f9122ac6d8c915e4f8ad0b91a61722b4b719236c931be14e26c6f8c916a6385a8b1132334d5)
closed_66_20)))
(br 116
(br 110
(k 7 31 0x1bc9313222c388570ee26c3e8951061cc4b872946274648d70bd364364c30bd16624c188c91322fc398970a633430c812943146792215635ca90d715230cad0e517e1c4488c918a2ac618cd2bc33c6b8c91862945187513226c569120629866c8e51662746693e1b2304728a92845a84b8b336c6a8e1)
closed_66_30)
(br 115
closed_66_39
(br 114
closed_66_48
(br 113
closed_66_53
(br 112
closed_66_59
closed_66_65))))))))
end Case66
namespace Case67
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 67 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 67 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 67 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 67 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 67 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_67_0 : ClosedState 67 238 (0x400000000000080000000000000000, 0x400000000000005298a4a4200000000000000000000) :=
(br 113
(k 6 18 0x27ccb1ce698d517213e6f834c4528416213c308910ce2fcd31be418790b926c37c6a89b1922a47f0629a6354ab1ba1822e4af0df24c37c608e712a1ec4c85c8c11fc6e94e1962843a8931aa374558c515e37c8f)
(k 8 26 0x2bc3a85f0da2d44f8b912e304628713346e8d91221821823a49734c7386c8b90d31b22e4af0d51fc508c10d91722546a93e1b234c608f2658658651aa1963549f19a39c7d032c4b94a1f44686b1322a44885b0ee1bc4a9a62e43d8d51ba334b104f9721e46c86f132334648d31022d46a8a91d26f86c8dd1021bc738c908115e1ac658790de37cd323c1966f8cd05c8ca6c830869102364548b511e2bc208771ce698699ba4986984b9961962c48f0d92e413e374d330434c2886311a1ac2a86511e304588f61d2304cd0e937c334e726c39c5c8930b923c588608b927c4a8dd0f635434c608c90e22346a8b93a43a45c8c11ce34c9b29c12a6c85d0e219403cd30f2324208324d31726282b9261b24187d0d914a3a43c8c5172478699420ea20c4b8dd1924d8324d32c4538d504d8b132c6a8d337c3644087711a27c528c51ba3a4bf09339cab))

set_option maxHeartbeats 8000000 in
private theorem closed_67_1 : ClosedState 67 238 (0x400000000000080000000000000000, 0x400000000000005298a4a4000000000000000000000) :=
(br 81
(k 6 15 0x39c4d88d0df1223649f0b91ec6e8658830de1ec468a73147486e8d319623c6c95e1a6374748af13a1be3a88d0f6364418911ce558608e71ba718d5)
closed_67_0)

set_option maxHeartbeats 8000000 in
private theorem closed_67_2 : ClosedState 67 238 (0x400000000000080000000000000000, 0x400000000000005298a4a0000000000000000000000) :=
(br 86
(k 6 22 0x2e4bf196234588971061d44d8dd0f638c548c10cb1363249f1461963044d8e314e174588a31f4628a511e146738e9)
closed_67_1)

set_option maxHeartbeats 8000000 in
private theorem closed_67_3 : ClosedState 67 238 (0x400000000000080000000000000000, 0x400000000000005298a480000000000000000000000) :=
(br 89
(k 7 22 0x1ac4d897172748c11aa668991c634c2e4348550921cc4c8c11a62fcd90668c13a46288d1ba1ec5f9061a63048f0698452bc6c93e39c3546685311a314718e71a6374a70d318a3542e8bf1065582e4629824882acd91a665834c6695e364738cb11e22c4d8d528c18232cd91ba314ad)
closed_67_2)

set_option maxHeartbeats 8000000 in
private theorem closed_67_4 : ClosedState 67 238 (0x400000000000080000000000000000, 0x400000000000005298a080000000000000000000000) :=
(br 94
(k 5 12 0x364608dd2cc718cb0ab37c1be3392a0cd1b237cc10f22544d8c529c32cb50e727437c4089119a364af)
closed_67_3)

set_option maxHeartbeats 8000000 in
private theorem closed_67_5 : ClosedState 67 238 (0x400000000000080000000000000000, 0x4000000000000052982080000000000000000000000) :=
(br 99
(k 7 21 0x738dd0fa1462a43b8831c61ac7391a19a154658d31822a4990459723a47f0e71264e86e92a1322fc458e910239cad0e723c304748cd1a6364af01265c996748df13639c4786095e2046e8cd2d41ce2fcad12a34c498b519a5286e86b12a2d46697a1822743f8771161943a8af0d62f44a8831ba2d4910b916a34c528cd1ce588608e90812bc518739222ccab)
closed_67_4)

set_option maxHeartbeats 8000000 in
private theorem closed_67_6 : ClosedState 67 238 (0x400000000000080000000000000000, 0x4000000000000052982000000000000000000000000) :=
(br 91
(k 7 29 0xec4c88b0821c43b88f14a3045389d0a91d4368e93646e8b11c632c6386c8e318e4886389111a32c6a86d17e38cab0dd18e1ac6597a0c7374a318a25426c3987b12a3144c8bf11a2c4cd0a916238c638cd1d26f838cc11d23343d87513a3246f8a1196364af)
closed_67_5)

set_option maxHeartbeats 8000000 in
private theorem closed_67_7 : ClosedState 67 238 (0x400000000000080000000000000000, 0x4000000000000052980000000000000000000000000) :=
(br 97
(k 7 28 0x2dc4d8711c605f284498cb11a1c4408650e62e4478cd0aa2b4df1ce0ee234738cb1c6578334d50be11c468b10aa29c5c8f21be204718b931c334598e31923f8e90d510206c318710ea22c588cb1725a820c589be2b44d8cb16a5e8638e92ac1721dc5e8811566f8c715a10c578b5244334738b91561e45b8a715e2d4748d528c1726f8cd1462fc538b51d217c9f07516a334d3)
closed_67_6)

set_option maxHeartbeats 8000000 in
private theorem closed_67_8 : ClosedState 67 238 (0x400000000000080000000000000000, 0x4000000000000052900000000000000000000000000) :=
(br 103
(k 7 23 0x398b31162044f89511a3545e87b11e374739b231c32c738c31522cc2e87913e1546a8731ba3247f0e728c748e31360ee2342a87f15231c5a8b71aa28cc10a90ea30c5a8c71462cc6e8e734c3a4458590c134c6386112a354a5)
closed_67_7)

set_option maxHeartbeats 8000000 in
private theorem closed_67_9 : ClosedState 67 238 (0x400000000000080000000000000000, 0x4000000000000050900000000000000000000000000) :=
(br 109
(k 7 25 0x5f8df1863542dca10a31dc5385c92a1be4c8609063a4738d307b1be3a46989915239c518d523c34c608b70562fc628e92cc334608d517e3a45393e18a1f4738bf13a3546f9561962845b8bf15e3a4314ab25c3545c9361be2bc338e717e34c748990b92544e8c31aa4084c8a919a30c598af0a2498578a905995e26c628773344c8b913a24c738bf2942ac668b31462e45487b13630c738af2f41726099e14a2dc3d86f11e20ce3)
closed_67_8)

set_option maxHeartbeats 8000000 in
private theorem closed_67_10 : ClosedState 67 238 (0x200000000000080000000000000000, 0x4000000000000430ab8090000000000000000000000) :=
(br 87
(k 7 22 0xa512a24cd51322246e8bf0dd1fc374c10c51647385289936c3146a94617e30c73889176314b30518d51221e4378551821ac490ea20c5f8688bf1326f86e8d11325697a18a3543186b132174688bf166164738c322c354618bb3a4314448c31b63449706897a2fc618e917639c3741b11236c1c85112e5586f8db1ba4f8d9)
(k 8 22 0xd113e29cbf0e6254548549b67485388b14a264689aa1aa7382cce908b1222a4688e93542d45f91239c509560689aa3a49d0d517e294790d125c264688bd0c62743783319c3a4498890de25c6d8e72ac39c6d8fe374bb0338792cc5f8749560d119a6a8db17e1d4558911ba5d91e0db39c27c8b106214478791d237466868956354a30d517e374344ab10a1a224c6a86e9765e8e70831762946a946568354b30d52ac5f87b10639c27c5999a17e4c86e93617a36c6a8f21ce4784f8d51b65186a94a2b4c10a90ee3645f86f0d51743f8db1ce14239c830c11aa498688e717e4e85f95a1ce5d9860dd1a2538a91ce3545d86a9221ec5689d0de1ce528599121fc5088b03a4ab14a2eca725416630cd514a4b86a8a92f4c505e8e70fe15c268730f6224bf1aa30c6e8c50d528c3148f13e17e2ac3c88f13e2646e94e36c2244c9763a4df))

set_option maxHeartbeats 8000000 in
private theorem closed_67_11 : ClosedState 67 238 (0x200000000000080000000000000000, 0x4000000000000430ab8080000000000000000000000) :=
(br 88
(k 6 20 0x354548c50c5112264738911525987516a18a6f8314d513228c8f0cd18a508628f62b47489d17e30c11c508e912a274478bf11239c4f87f1865786a8c317e374bb)
closed_67_10)

set_option maxHeartbeats 8000000 in
private theorem closed_67_12 : ClosedState 67 238 (0x200000000000080000000000000000, 0x4000000000000430aa8080000000000000000000000) :=
(br 100
(k 6 14 0x1be2b44a8d50ea3a425cc50d52ac36c3b8bd1b2578578bf1be5d8738af1b2354a30e717637c578bf2c4314598d9152254910e717e274568af17a37c9f)
closed_67_11)

set_option maxHeartbeats 8000000 in
private theorem closed_67_13 : ClosedState 67 238 (0x200000000000080000000000000000, 0x4000000000000430aa8000000000000000000000000) :=
(br 91
(k 7 26 0xa50ee5f9b619c2e8cd0f6164294668fe1d24a8b312231429cd50c524c2844987f1b24b8668bf11e2d4428912ac182668d91aa518628d526c2cc5f99218a2543385f0fe5d85f9ba1ba36c629be0653545f8c31221ec2e8cd11e26c152068c62545d8a5132374ad06498a36c6f8e91ba364af)
closed_67_12)

set_option maxHeartbeats 8000000 in
private theorem closed_67_14 : ClosedState 67 238 (0x200000000000080000000000000000, 0x4000000000000430aa0000000000000000000000000) :=
(br 99
(k 6 19 0x558ce0d2374508e922c5787d12634416a6f86495a1dc9b18a2941be738bf1d2588b3057992314748b50da3448f0db1ba5b85a8d130c39c5e8c516e3246d8dd1d25d8a9)
closed_67_13)

set_option maxHeartbeats 8000000 in
private theorem closed_67_15 : ClosedState 67 238 (0x200000000000080000000000000000, 0x4000000000000430a80000000000000000000000000) :=
(br 101
(k 8 21 0x3241be5e9261bc37cb108b1aa518c10690e22246a8911763643d94e39c1ac568d517e1c46088317a1d437c5d94629c9f0971b22ec4c85e94e1ba1dcc11e4264c30bf186324e909d0ea1ac298971aa20c388c31922b45d8d92bc16a538af1aa244518d91ce0fe4f8c32cc39c7486f96224c598af1761bcc70c70b11d4608c916630c8f06396a30c4e85e97e1c43a86a8fe1ba3e8619be1622cca30c72b437c6193e23c609420e93645a86b1263245d85f0de31c364af11e30c508dd166264b7)
closed_67_14)

set_option maxHeartbeats 8000000 in
private theorem closed_67_16 : ClosedState 67 238 (0x200000000000080000000000000000, 0x4000000000000430280000000000000000000000000) :=
(br 107
(k 7 24 0x2cc2ccb70fa0fa518a11261b61fcbb07f25c308b11961326a82dcc113a1f44b8d91764a8ad0350e60b43b83d09a1845187d19639c6a84f19a2b48b1be1420e4348b11ce628629360be16c2883f10a13c378911d23346c89d1762645b89b11e37c6d94e0c12944e8610f21b4648d51222844a8df18a41829c4d982364568d51922fc6f93e15a2743d885176244448e910637c4f8a70a72cc4d956162314c7)
closed_67_15)

set_option maxHeartbeats 8000000 in
private theorem closed_67_17 : ClosedState 67 238 (0x200000000000080000000000000000, 0x4000000000000430200000000000000000000000000) :=
(br 103
(k 8 31 0x608d719629c3e89f0f218c388930bf1fc3648905f8cb3049b12e1963a49917639c2ec4f8691b239cbd0bd19a3046d8e91ae5183c84d9321c42b8a31121fc7394a07928c3189f0d22547490637c334528a31161ce2249910a3044f8db2d41be5e8bf1d22142945f96a6883a86b8a516a5b8df1763a48f05f90a364688bb0852944b8b50fe24c5e8d72a42f45185b13a164218791263644188f0bd27c3b8e71a22241dc688831ce5285e952508658e91a229c668e730c26c2544d932304518b519a29c4488518617a5485491e18639ca10c11d22a4a52c43a4548db31c18c6888318637c5e8931ce0ea2c4a716e364af)
closed_67_16)

set_option maxHeartbeats 8000000 in
private theorem closed_67_18 : ClosedState 67 238 (0x100000000000080000000000000000, 0x40000000000006078111c0800000000000000000000) :=
(br 81
(k 6 16 0x344bb11a0a923cc70e720c38c7098a11a384738cf1c6578738e11022c44b9660de618688e515e1a43f8270723344287712638c334b30f6508d5)
(k 8 25 0x26c9d2ec568571ce1b46890a1a42acc50e71764f85f91a23c176344852cc7199a09d176334479ce1dc388cb1c263832ce71c25885589f0521fc4785f19e1ce2ac668a9294344850e72344a8558c312a25c4c869136589a605885f354688cb18a6985698e3348b0a90bf18a698ad04d0ea184378731561dc5488f1a22b4bb0bb32c34c9509712a2a45699e1441442e8cf10a1a45998e38c9304c8e11a625c6a99a124678b11c60449022ac378930ee33ccd1c65d8314810ba38c5d87127c384588f61c2598698c532c15a638cd22caf0af15a22c668d10e21ec5d8790cd23c334d50bb26c4f83c8ad1aa3448113a1964b8b10d12942744d8b11661dc5290619e22c388c516226c68861906294a90cd152499ca0cf31c4d8370f218e1a25987112a20c478e70e66686895a16234c9d08d12a20c4995235433c418b313e22c388699621ec6595e38c27c4589314a31c718cb394a1))

set_option maxHeartbeats 8000000 in
private theorem closed_67_19 : ClosedState 67 238 (0x100000000000080000000000000000, 0x40000000000006078111c0000000000000000000000) :=
(br 83
(k 5 13 0x39c314688cf2944788d12a26430ca10c51aa579a61962946a8d114272862877176354a3)
closed_67_18)

set_option maxHeartbeats 8000000 in
private theorem closed_67_20 : ClosedState 67 238 (0x100000000000080000000000000000, 0x4000000000000607811180000000000000000000000) :=
(br 90
(k 7 21 0x16634c6689b11e11e5687b0ea3846186692e1a6384688cb20c314a30d32741c2638d32c41a22e93e196154348cd1c21ec378588b31263848313a19a4b89f2bc2bc588d113e6a86588d162354e50cb1a21547286f0fe11e5994a08d34c32ce50d32bc2ec9f1362b4a7)
closed_67_19)

set_option maxHeartbeats 8000000 in
private theorem closed_67_21 : ClosedState 67 238 (0x100000000000080000000000000000, 0x4000000000000607811100000000000000000000000) :=
(br 91
(k 7 21 0x2cc93334334c70cd22c254d30a51fc518c30c3394468a90679a6384628e52c414a6589b1c225c2e8cd0d21bcb502a962204378c307a1845d8cd1323843c87f19622c1627288919a384c506588f2c43c87113222c7096a578294cb15e28c3f86396234c9d0a92fc33c4d8e50cf1a62a4af14a2cca1)
closed_67_20)

set_option maxHeartbeats 8000000 in
private theorem closed_67_22 : ClosedState 67 238 (0x100000000000080000000000000000, 0x4000000000000607811000000000000000000000000) :=
(br 92
(k 7 25 0x274cd18e1c469834c9d1dc34cb10d32545284d8852340da234c719a1a44d8a52dc7186396619e34c528430e21844d8471c63348b0cd1a66285f8b718a31c790cd11a34c588531ec314588bb17e38c659561a62dc22835106254288c70ab234458c51c65484d8e318a2144b86f0da2c44e8a5176728698e518e2c44f89d28c39c5987b14209c2987512620c4a89715228c528e52d416a28c5b8bb1566994e1ce204588e514a27c538ab1c6568e1)
closed_67_21)

set_option maxHeartbeats 8000000 in
private theorem closed_67_23 : ClosedState 67 238 (0x100000000000080000000000000000, 0x4000000000000607801000000000000000000000000) :=
(br 100
(k 7 27 0x4a98624c3a84b13a2ac2346284306228c3c86113a2943d8a70af2045089316233c6a8b93944b817c589ca31c378ad2d412e38c588c5394234c71562b42b4a11722748b04589319e639320b512a6396e0c33946389d0be2e4528cf2ec4d8e1)
closed_67_22)

set_option maxHeartbeats 8000000 in
private theorem closed_67_24 : ClosedState 67 238 (0x100000000000080000000000000000, 0x4000000000000607800000000000000000000000000) :=
(br 96
(k 8 24 0x1d4458a70a934c29c738c617e358e30bf1ce38cc50f619e26ca306290a39c698a327c39c668e31563948306290a39c6993a31c09b33c668e518e38c8523444833c8d1c624c3a89d15a20c538e71161a6528732842ec6989718e4a8558e718e1a45f96218e598638e71622b4418b313e2343a9861860ec558830d2274458e7324186568cd18a2ac4685399219a314830cd25c4f86296218a29c4692a19e32453942578394c91ce1ac538a30ea1cc508469a6294b5)
closed_67_23)

set_option maxHeartbeats 8000000 in
private theorem closed_67_25 : ClosedState 67 238 (0x100000000000080000000000000000, 0x4000000000000607000000000000000000000000000) :=
(br 107
(k 6 22 0xbf2c4d31421bc598ad0a615c6184a89b1ce2747f12632412a6094e13a34c8b05f90a678569c63442c46794a2645b8d5)
closed_67_24)

set_option maxHeartbeats 8000000 in
private theorem closed_67_26 : ClosedState 67 238 (0x100000000000080000000000000000, 0x4000000000000606000000000000000000000000000) :=
(br 108
(k 7 26 0xe51a22cc3b8c30ae0b51443988f10216c4e8a118634c3393e182448970c32ac5d82d46d13a1fc348e51762e43b8c32dc23c4f86d31c35c728ab16e1ca5989712a31c8308f18e2746b9521ae2949303796e27c5a8691561d44a8c711a2eccd07714e35c4d8b31524c85289f0ae1a44c8a90fe25c498a1106274729aa18e2e4468e514e568e7)
closed_67_25)

set_option maxHeartbeats 8000000 in
private theorem closed_67_27 : ClosedState 67 238 (0x100000000000080000000000000000, 0x4000000000000604000000000000000000000000000) :=
(br 109
(k 6 19 0x1523645284e9321b23f8538a521431c7091614a4b8cf19238c6b8498891061b44a89d1b225c3f8c91a66086989313238c658c914a364a11aa1a63646a93e2cc17e528c91a65d8548e11b22fcaf)
closed_67_26)

set_option maxHeartbeats 8000000 in
private theorem closed_67_28 : ClosedState 67 238 (0x80000000000080000000000000000, 0x4000000000000726f0082a000000000000000000000) :=
(br 93
(k 6 17 0x851361f43f8971160b132c6f92628c2e47098633426c708cb264294668bd132314830f606396a384cb17233c5e92216237c4c8bd3042e4708cb11a244458df29c31ca9)
(k 8 25 0xc919a394324930e617a314a70ee18a479862445a829c5697a224468990bd18e2b44c99225c5a9460a128c39831162678284498590d62344c8bd0ca2e4628df19e182398638df23c37c9730c15a5388d07e1143e8991be519061ca2f4628df11e31c2346f8991721cc4b8850ce1fc488c728c5a8f60b9162394c31920c45a8589be4d833c5f0921d4394ad16231c3045a8b10722e46f86b186478728df1463e8608b91464182f87518e0b42492e02f992728c71622b4418b92342e47b1326586f8cf0ee20c648a31522d4e105e8750a2394c316a244314728c932c538568b5146284538bd08e1b4628df304144338a109e12c128411be3147b1521967085899e3348b0a30df0d633c4c8e114e324cb1424f829c708b932c3f832ce519226c5395a1c23a8c50cb18a60899152284a5))

set_option maxHeartbeats 8000000 in
private theorem closed_67_29 : ClosedState 67 238 (0x80000000000080000000000000000, 0x4000000000000722f0082a000000000000000000000) :=
(br 110
(k 4 13 0x31c5888d1be23c5c86493e25c32c8319a2645e8e1)
closed_67_28)

set_option maxHeartbeats 8000000 in
private theorem closed_67_30 : ClosedState 67 238 (0x80000000000080000000000000000, 0x4000000000000702f0082a000000000000000000000) :=
(br 113
(k 6 23 0x618a10ee174628cb3045c8bb1322944d83393e0ce304538c31923f8810bb0de264539461821ec618a90ee28c539161822645c9221821f4548a31062c4970528b114631c5398230c2692633c708dd)
closed_67_29)

set_option maxHeartbeats 8000000 in
private theorem closed_67_31 : ClosedState 67 238 (0x80000000000080000000000000000, 0x4000000000000702f00822000000000000000000000) :=
(br 87
(k 6 19 0x2a418228cc914a4084b0c12c44e8b91c21c24b87096a37c4c8588e133c324618e119e3748b0b927c37cbb0b91c2374e3)
closed_67_30)

set_option maxHeartbeats 8000000 in
private theorem closed_67_32 : ClosedState 67 238 (0x80000000000080000000000000000, 0x4000000000000702f00022000000000000000000000) :=
(br 95
(k 6 26 0xc10921a4568470fa214388719761263247f16a18c708df0e32644d8b909910a2e44d8e116a32c810c11322e4408dd20c32c5c93a1c2324a90df2f43045e8a91c24f82a4df30c2444e8a916a508cf)
closed_67_31)

set_option maxHeartbeats 8000000 in
private theorem closed_67_33 : ClosedState 67 238 (0x80000000000080000000000000000, 0x4000000000000702f00020000000000000000000000) :=
(br 85
(k 7 21 0x7289f0726088d17637c32ce111e20c18e658df1c24484498a2a424c1d85111e20c6288d0b21f46f8851763845496218237c548c730c1865889f0b228c2e88d17a6689b0c113623c428df0622243f8a3152244528bf2842c4548c51462d4448cd11a578e3)
closed_67_32)

set_option maxHeartbeats 8000000 in
private theorem closed_67_34 : ClosedState 67 238 (0x80000000000080000000000000000, 0x4000000000000702f00000000000000000000000000) :=
(br 89
(k 7 26 0x1ba3843844789b3943844087d0ca0b43586f1363745e96a33c368b907295a32c8509119226c248730c21d45c8f629c1ca569521ba2d4a108b1c21c2728b528c718658dd19e1ecbb13e0e119e568a713e25c6e8c50d62e4718611765781226395a5f899)
closed_67_33)

set_option maxHeartbeats 8000000 in
private theorem closed_67_35 : ClosedState 67 238 (0x80000000000080000000000000000, 0x4000000000000702b00000000000000000000000000) :=
(br 106
(k 5 22 0x548e117e1dc5e88d18a194448990de12c4089715a18a3346f8a92846e82ecdf26c2fc679262cc648cb)
closed_67_34)

set_option maxHeartbeats 8000000 in
private theorem closed_67_36 : ClosedState 67 238 (0x80000000000080000000000000000, 0x4000000000000700b00000000000000000000000000) :=
(br 109
(k 6 22 0xa308927417c8307297a30c5f8a71ba4d8408ab18a3e88f0d52943d89f0c51865081be558be1b4448bb1861cc6386914a548548c52142845492e0d537c9916638c142729721be578c9)
closed_67_35)

set_option maxHeartbeats 8000000 in
private theorem closed_67_37 : ClosedState 67 238 (0x80000000000080000000000000000, 0x4000000000000700a00000000000000000000000000) :=
(br 104
(k 6 17 0x728a518e2a4708ab11a0a31242f86393a2343946d0ea27c708b932c4c82cc538cf02223ca32bc26c638ab166234709163146a8db)
closed_67_36)

set_option maxHeartbeats 8000000 in
private theorem closed_67_38 : ClosedState 67 238 (0x80000000000080000000000000000, 0x4000000000000700800000000000000000000000000) :=
(br 105
(k 7 25 0x5c8711061dc658d518214e5d85c8be1c629c850e3234304468991aa548678bb294176538e327c32c5c92e31c31c9b07198236c5c87f0c12944487b13637c668cf2842946a8db2ac102648b913223c5d85f1962243489f18e38c559661022bc6689b0da2944f8cf10a3042e8c719236cb506d13e1fc5089319e38c6f8cd22c1922a4668ea214c30cb14e20c598751221ac6d88d19a688e5)
closed_67_37)

set_option maxHeartbeats 8000000 in
private theorem closed_67_39 : ClosedState 67 238 (0x80000000000080000000000000000, 0x4000000000000700000000000000000000000000000) :=
(br 107
(k 6 26 0xc10da1864e82f89919a418bf15a1ec528a11ba22c42830cbd10232c971222ac478a319e14e28c9f11a2cc688e30d134c6d8e1)
closed_67_38)

set_option maxHeartbeats 8000000 in
private theorem closed_67_40 : ClosedState 67 238 (0x40000000000080000000000000000, 0x40000000000007815b0068000000000000000000000) :=
(br 82
(k 6 14 0x1b6608dd1c223c1b62b4a120c3844b8831762ac3b8731ba5c835cc12a438c6e96222c36c468a91c20b91f4459ae20c449461c236c9d)
(k 8 23 0x18e718d71be24c3886b8db1c61c636c9f18a274408ab0d22543d9860e317a35cc11be4d8204c11be2b48306b98231c628718dd2f40c135c5e8c51e45598651838cb912218c668db17a24c2f84d9422a424c5090630c374408e315630ca32dc1866088f1061dc288db1422ac6f8618d738ca70bd1ae07a3345b89b0ae6d8c312a186568a90c518e2846d8c138c30cdf23438c6f8b715a1ec618539561426b8cd22c1726b86b0a11be35ce30509be4585c84d0da27c629462b4468608dd2f4970d70e329c4d86696e1ae5486b93a1822ac8318e588618ab10624c4a85e92e1a4388b111a2dc182618b91624d86b8bd162458a70c51362e49f1ba5d81865c96e1c42f4ad04289b2e43b8791562b44687114e2a4a30c3146274668c51cc2f43288b19a1fc810d714614424cbb0ee478668770e228c6288b0ce1fc588df1ae3d837cbd12635c971061b637c6b92227ce1))

set_option maxHeartbeats 8000000 in
private theorem closed_67_41 : ClosedState 67 238 (0x40000000000080000000000000000, 0x40000000000007815b0060000000000000000000000) :=
(br 87
(k 7 17 0x11a3141bc629521c63f8619121c6538810b91b62ace10629c23d85c8e128c1c2628dd14e38cb10b91621ec37ce10e128c830e3284172708b11c64b87089108a36c178a119a4f8638db29436c38cbd12627c3d8a5162374bb)
closed_67_40)

set_option maxHeartbeats 8000000 in
private theorem closed_67_42 : ClosedState 67 238 (0x40000000000080000000000000000, 0x40000000000007815b0040000000000000000000000) :=
(br 89
(k 7 20 0x8d17a5b8e315a6e8c31ae0dd3045484a8bd2e4568d71f4156608b717a6d817a6198238c5488f22438c2b8630c2224488c31b62549714a0c130c3e93e3841862c46b8e124c8305e96e304a7036cbd374638831c235ca30db1ba384bb0dd18636caf)
closed_67_41)

set_option maxHeartbeats 8000000 in
private theorem closed_67_43 : ClosedState 67 238 (0x40000000000080000000000000000, 0x40000000000007815a0040000000000000000000000) :=
(br 100
(k 6 16 0x11623c2f8b31ba2247186198217a244708dd37c18237c852c42cca91061c6498498e315225c6289f156294a10c10e23147084d1162446f94e09337c6188d14e2ccaf)
closed_67_42)

set_option maxHeartbeats 8000000 in
private theorem closed_67_44 : ClosedState 67 238 (0x40000000000080000000000000000, 0x40000000000007815a0000000000000000000000000) :=
(br 90
(k 5 12 0x9317a3744d8b111a31416e628dd17257860966284528db)
closed_67_43)

set_option maxHeartbeats 8000000 in
private theorem closed_67_45 : ClosedState 67 238 (0x40000000000080000000000000000, 0x4000000000000781580000000000000000000000000) :=
(br 101
(k 8 23 0x29c5185a98626c30c9d0e20be29cdb0c135c2f46487318a508830c91123142d4a70ba36c6f8d72ac38c4e8ee0aa314448831560c4388731b635c3b8bb1ec568648e314629c568d70f6458558a11ae4a8558bd31c2b45a84d18a1dc4a87b1162042b45910636c37c6d95631c910c916a26c418db18e1c46b91e11608c4d8831ae28c5a86311e2745d94a1862d4408c515620c3288f0c928c3247f18e36caf0c31222343d8ab0ee2ec5688f0e62945789511628c639660ab14e1e47188f2446d8bd0732844a8569261ac2d47d0fe2bc458b318e2ecb7)
closed_67_44)

set_option maxHeartbeats 8000000 in
private theorem closed_67_46 : ClosedState 67 238 (0x40000000000080000000000000000, 0x4000000000000781480000000000000000000000000) :=
(br 104
(k 7 24 0x638cd0f222cc32b43986d13637c3d8b718a16e40837ce127453824cad16e26c578e119a2742bcdf2c427c3b9ba0af37c890618e111e3742b8d72148d0b71ba5a84e8891061ec488cd1ae27ca10ad29430c4e87d16a294cb)
closed_67_45)

set_option maxHeartbeats 8000000 in
private theorem closed_67_47 : ClosedState 67 238 (0x40000000000080000000000000000, 0x4000000000000781080000000000000000000000000) :=
(br 106
(k 7 20 0xdb15a32c718668e312e224609561b6334718f637c2ac6d8e12d45d86f8bb16a3049b0e313637c5a8d72a432c6d8bb1022244a88f0fe3845a8a92942ec308b518229c6f8a12c42dc659a21262a46b8e317616e688df0df2c4669161be3445486b9621fc708cb17a4285d8971162b4708df16a4f82f4e31762c4688b52bc37c5d8b112a234c9)
closed_67_46)

set_option maxHeartbeats 8000000 in
private theorem closed_67_48 : ClosedState 67 238 (0x40000000000080000000000000000, 0x4000000000000780080000000000000000000000000) :=
(br 108
(k 7 19 0x1b625c4e8e11aa1b625c718dd27c4a86d94218635c6a95219230c5488b13e3846e9560cb38cad0db2d427c608bd1ba2b4b90c918238c6e8ad1aa498374c117a3845a91e1722a45a8e11aa324478dd20c0fa608cb15a2d45488f1461962b497106384b30b91662a4608ad0de2845e8d50d51865a88311e24c7196e14a35cd1)
closed_67_47)

set_option maxHeartbeats 8000000 in
private theorem closed_67_49 : ClosedState 67 238 (0x40000000000080000000000000000, 0x4000000000000780000000000000000000000000000) :=
(br 103
(k 6 16 0x8317c5b8b51ba22c6f8db059166224a50d11b2578cd0c319a26c378d72a41824d8af13e1445a8891ba2946c94214a638428af18e3344d86a94258832c5f1422a4c9)
closed_67_48)

set_option maxHeartbeats 8000000 in
private theorem closed_67_50 : ClosedState 67 238 (0x20000000000080000000000000000, 0x40000000000007c8082000000000000000000000000) :=
(br 96
(k 7 22 0x36c3186f1961d43f8c91b21b632430875116364d50db16e6383e85b97e0bc278cb0a520c408950ea18c5986d1aa2ec5c98a176324368a72a424c378631222e42384512a2a45395a15a29c6991e17e31c658a11722b4518d92bc31c6a8af0e62646597a16e3143d88309e25c4c8bb15e2f4b1)
(k 8 24 0x688c911e3744c96e204458b30a5192374b90911720f4538d71665585989914e4f85b91a0fe2344a88f1922e45394206495a5b87d0b728c4187711e1925389f142204344479ae2541ae5b8d313e598e103c96e264478371ba15c374a31061d4708d52f4d906c97a17a3b86c86715a1ccb71721b234ca70fe36c6b9521a63645e8ad1c216e2b48312218a15a208de2e4314b31461aa4f86b92e1a627c5c95636c6e9761a635c568548b928434cc90ee19234c5c8d720c19c910d30cb2dc4c91a0d71723397a0ce34c6b8b924c34c6b9661925d8648b91b62ec5e916384c70b90ee3743a8831c21c2364bd19231418a568f215a498971b612a5b86c8bd2cc2446b88112e34c6287d0a236c648e11fc1966994a15a32c5e8b90d636c3d9421b25583646981a5397e0dd16632c5f8a117227c689a617236c698e131c53818e6994a2b46a8bd28c6c95e0850a62a44f897156264468a10d728c578bb34cb1))

set_option maxHeartbeats 8000000 in
private theorem closed_67_51 : ClosedState 67 238 (0x20000000000080000000000000000, 0x40000000000007c8080000000000000000000000000) :=
(br 97
(k 5 15 0xc91b61dc5d8733046386a8851522e43297a2c4558cb1c23445f8c5)
closed_67_50)

set_option maxHeartbeats 8000000 in
private theorem closed_67_52 : ClosedState 67 238 (0x20000000000080000000000000000, 0x40000000000007c8000000000000000000000000000) :=
(br 103
(k 6 22 0xbd17e1fc304a10de15a538810d324c448648d328c0c2638d520c6d8dd0e116e20c3e87711236c6e8bd2bc182698ad17a374b10d31aa458428a11462a4638e125c618cb0bf0da23c4d8c3254688d7)
closed_67_51)

set_option maxHeartbeats 8000000 in
private theorem closed_67_53 : ClosedState 67 238 (0x20000000000080000000000000000, 0x40000000000007c0000000000000000000000000000) :=
(br 111
(k 8 24 0xbd06b97a32cab0d11a6418cf1ba1f43445e8ab142364af02f42d922558a712a2bc678631a61ac4d8a31761f46e96e1562dc970d91ae548578ab0ae2142387713e1ba5389912e2dc2343e9a61ec549621322ec5586b8831762ac6797a1fc5b8cb0fa618658ab0fa29c208dd15e15e5685d1321845e8264d31dc6185e8c30c21dc8313e2a4509721ae30c5c8cf31c2bc5889711a2dc41830cb90de2244989116e16c4c92a1ec478d706c8b12f45c95629c2acbb09934cbf)
closed_67_52)

set_option maxHeartbeats 8000000 in
private theorem closed_67_54 : ClosedState 67 238 (0x10000000000080000000000000000, 0x40000000000007e1000020000000000000000000000) :=
(br 87
(k 7 30 0x15a37c198750ad176538b50df24c3785f95614c3084d14a36c37cb91ba32c274658bb23414e32c6d9be3348b18a1fc1be6886114e3146e946116344528dd18a58830c6d99a37cb70cb1a22945884d0ee234518dd18a4189109714a374d30b906624c334a71062c448851176344528d32a437c698dd19a29c2244c89714a2045c8cb2b4334c30d120c5888d33c3746888b152194468ad17a3149f)
(k 8 29 0x3444f98614632c468c919e1fc32c6892e27cbb0bb22c6f8dd030ccd1be428cb2b434c3c8c50d32ec3f8ad0ce36c3348b04999a34c6a92e1ba5184b8d31ae1ec6d9be5b83144099a1f44688f19635c6f8db19208b2b4539763444f97e19e354668ad0be234528731a21be5d8bf13e35ca90688950d333c6a90a19a498830df13a33c4d91627c628dd2c41a26a8a511e2ec2f8c318a2544b89f1ba36cb50344679161ec258c91962d4df2e413a2444a8450ba1bc3b8750e22042b8d511a344df14a2b437cbb0cd1be2b4378b90df25c3d8e60ad13a19cdf19a4582e4df176548688a50f630cb50ad1162e46a96236c4f8c51ba5e85f84f89537c5a86f9761764b85d8b512e548b914a35c1266f8cd22c37c6a9461be35c5d96e0d112a6f9961be2f4db192374ab))

set_option maxHeartbeats 8000000 in
private theorem closed_67_55 : ClosedState 67 238 (0x10000000000080000000000000000, 0x40000000000007e1000000000000000000000000000) :=
(br 89
(k 4 8 0xcb1aa2dc6d8951362c4d3)
closed_67_54)

set_option maxHeartbeats 8000000 in
private theorem closed_67_56 : ClosedState 67 238 (0x10000000000080000000000000000, 0x40000000000007e0000000000000000000000000000) :=
(br 108
(k 6 16 0x14a3346f8d517a2d4324528cd1362f45d88f16a5686b8a514e1c4518678bb2b45a8931365c827c4489b37c4687714a2d437c8f0f6324618cb146558658cf1462e44d875126244548970cf2b4b3)
closed_67_55)

set_option maxHeartbeats 8000000 in
private theorem closed_67_57 : ClosedState 67 238 (0x8000000000080000000000000000, 0x40000000000007f268020a080000000000000000000) :=
(br 88
(k 6 14 0x8b1ac6e87705b972488a916a0c32f46297e0b21cc6e992192314668a31322a42f8d123c284890458991860ac3387f2849b0c30c63445c87713a1b44d8bf0a131c398c932c32c32c7d086324368951522fca7)
(k 8 28 0x3098a2fc2dc5f9b2344568688c311c3646891a0d131c668c51dc4485f8710fa11c548c512e18e2e8569121522b49b11a6486486197a134388bf1523d83149309d17a1ec568d718e6184919a16e6c8d120c1926285917a1d43f88d1523446689728c364518991a21fc2d8a118a398136638b718a649ba0c30e21e463867012084bd0a61bc288619322042b87f0ba314448cd03b8832f4a31ba324324638590ce254668dd1b25097218a3645f84087b11a2fc449723446e91e1522044c8b9192126428dd2d40648be4e98a3644b89b12a13a1443d89b12a4587f0ea35c08117cc50a226c468952843246b85e8b5314288771362549318e1f4688dd32c3446b87d15a2145f8b512a1924d8cb126374a7))

set_option maxHeartbeats 8000000 in
private theorem closed_67_58 : ClosedState 67 238 (0x8000000000080000000000000000, 0x40000000000007f268020a000000000000000000000) :=
(br 79
(k 6 21 0xb118a1144689718e658430ea2644d8830e635c1ba6895a334548a30b936420c4d88f08631c6b8ad1921641a8cd30c30cb5)
closed_67_57)

set_option maxHeartbeats 8000000 in
private theorem closed_67_59 : ClosedState 67 238 (0x8000000000080000000000000000, 0x40000000000007f2680208000000000000000000000) :=
(br 85
(k 7 20 0x224bd13a144518c716a374419a21a227c6b85732c6187d0cb12a2043089f116374b915207f19a688dd1b22a45a93618612a5c868912144208619362a4b10d91863346e8d723c172688bd19a2546b8d929c26c5c85d1961121e87118e13a288ad186186344b10d91a2478a90fa35cbf)
closed_67_58)

set_option maxHeartbeats 8000000 in
private theorem closed_67_60 : ClosedState 67 238 (0x8000000000080000000000000000, 0x40000000000007f2680008000000000000000000000) :=
(br 93
(k 4 9 0x2dc6b8ab17a30c5c85f83d99224c5585122c518dd)
closed_67_59)

set_option maxHeartbeats 8000000 in
private theorem closed_67_61 : ClosedState 67 238 (0x8000000000080000000000000000, 0x40000000000007f2280008000000000000000000000) :=
(br 106
(k 6 16 0x13e24c16c378830fa2fc5a9863746889116217a5d82c485126284539163342fc4484b1362c417c7b11e27c5a8cd14e558d9)
closed_67_60)

set_option maxHeartbeats 8000000 in
private theorem closed_67_62 : ClosedState 67 238 (0x8000000000080000000000000000, 0x40000000000007f2280000000000000000000000000) :=
(br 87
(k 7 17 0xc50f21ec6486487908a234cb15a0bf1d4bb14e1720d4538d51a2144354bb22c254418a73743445a85118a3745488924c1142c8a711e264408d111a24c344bd0ca30c6a9461aa24c4784d0722245087510230c658dd2ac344344b1152284618ab11a5b8d9)
closed_67_61)

set_option maxHeartbeats 8000000 in
private theorem closed_67_63 : ClosedState 67 238 (0x8000000000080000000000000000, 0x40000000000007f2200000000000000000000000000) :=
(br 103
(k 6 15 0x6e8d11321ac5c8648dd2ec3b85c91e11e6185d8dd24c2e46894e14627c5d8bd1863645c89512e24ccb065992334689361a26a8518b70a22045d89313231c4d8771aa3348b)
closed_67_62)

set_option maxHeartbeats 8000000 in
private theorem closed_67_64 : ClosedState 67 238 (0x8000000000080000000000000000, 0x40000000000007f2000000000000000000000000000) :=
(br 105
(k 6 20 0x4287311e35c3688d19a29c4f84f8cb25c4a853942224498d11ba14e3445c8bb1925786b8c31963746a9561922ec448dd2dc334cf)
closed_67_63)

set_option maxHeartbeats 8000000 in
private theorem closed_67_65 : ClosedState 67 238 (0x8000000000080000000000000000, 0x40000000000007f0000000000000000000000000000) :=
(br 109
(k 6 17 0x5488d0f62744489f18e32c688bf1aa1aa538cf053186154408cf1323442286512a2846c95e1423643a8a70fa2bcb709315e2a4408cf2ec334ab)
closed_67_64)

set_option maxHeartbeats 8000000 in
private theorem closed_67_66 : ClosedState 67 238 (0x80000000000000000, 0x40000000000007f0000000000000000000000000000) :=
(br 111
closed_67_65
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed_67 : ClosedState 67 238 (0x80000000000000000, 0x4000000000000000000000000000000000000000000) :=
(br 118
(br 114
(k 8 23 0x2f46f8b526c668571521cc648e10e130c30c810df2e4384689ae1962d45c8df1924786b8cb16e09b2e4c31022a4458a70f63046a9461be2c45a8951ae2e46185c8fa1ae2c4811c21965184a91e314649561be4f85589511a1965087d0d52d4324971722f4498658fe11a518d92bc07d2ac6889d0d623c4a8630f62f4cb16a27c548cd1c235c588b92942bc618b914a3345b8bd1c26386489713e36452864893186558d717238420c5591e14a35cad08d16e5184694e598568b316a30c518c716e35ccf)
(br 112
(k 6 18 0x5f8db18a30c538a53346c82f4d92cc64829c4589713e2e435879364cf06199a364678b31923448f0d91d24d825c5f8c30a26696e04a9966c9562c46b8dd)
(br 107
(k 6 18 0x568911be3146684e8911322e4669461be3f84e8ad3a4738dd0cd18a374d30b919a34cb30479be6484d87b0d61fc5288d1561b432ce91ba34c418e71a24b85e8e71723a46893e16e6d8cf)
(br 104
(k 7 26 0xcb1d236431c991160c72fc5c8e712622ca50b91cc364a11ba0d9294638dd2dc364364b71ec30c5b91a08b18e6c8c31ce2c4ab0d91563747f0659b2568bd0791062345b8ab0fe518738cd10618c35875186488db07b27c538c50e7099334478d92bc6a8e3)
closed_67_9))))
(br 117
(br 113
(k 8 29 0xd313632c5e8c70d23844b8568bf16e25c7f0ad12a34c608d726434c4b8952246785e8cf1ae54831cbd1b225c658fa17a2b4679461ae314528c115225cb10ad1626f86f8bd14a3846987d0ad28c6c8a9196428708630b22c46588517a0ce638df0bd1fc3a85715233c910c51a62fc304678fe37c488a91b25084c8b114632c698e119e37c8f0bf12a1f45e96618a2f46f8b10ea5d832cbd17e35c698951421fc6f8bb1664f8698cb1663045b88f0c117a3f8bb17e364af1860b7254428af07211c448791522cc3e8590fe23c4d88314627c658bb18637ca70a50be2cc4c89f19e29c41895186314698d934418a2dcad152224578970fa18a508d30bd15e34c6f8d7214708c316629cab)
(br 112
(k 7 24 0x1dc3d8531ba17a658490f220c32c7f13228c618d90bd1b230c9705b8ad17a628d92bc5f88f0cb1aa2d4648bf1b230cb30b718a2646c82dc5f92a5985e9ba16e3c84c8bf2bc669161662fc6e9a617a2c4618b50c32b45f89b07d2cc6e8830b53243748b0dd28c3745e95e34c9f0cb12a1f4338bf1a637c4f8b133c2b45b87d1b234c6a8bd06a94e4f85e92e2d4418a51665485f8c31922a43f8d915a15a4e8648bf224518af176374ab)
(br 105
(k 7 21 0x3447486394a30c6a85f9521666286589914a2fc790d118a30c3785f11e24c3a8cb1aa5186d8d51f4314598b714a39c6087d19636c688bf29c1bc5f8cb13236c5385f1524583e8dd0ba558738cb32431c599ae0d5314648db0dd2cc5f8c719635c9b0cb1ba2fc598c927c3143a46a9261d2578b3142264658c32c439ccf)
closed_67_17)))
(br 116
(br 110
(k 7 30 0x19a2d8e12dc4c8c912a124558579661b43d8358c91fc33c9b14e05299e728cd22c3946688d1722aca30c513628c3945799e3842b8ab2144f8cb1ae3643946c8d72245685b8e51721044f8ad2d41263f87715e28c648d7112274628b519a364c10a50de1fc5689516a3044589b1c227c6b8d925c1266689b092114378730da224538b113e33cbf0c51666d8d5)
closed_67_27)
(br 115
closed_67_39
(br 114
closed_67_49
(br 113
closed_67_53
(br 112
closed_67_56
closed_67_66)))))))
end Case67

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro p hlo hhi r hrp h3 h16 hx
  have hp : p = 65 ∨ p = 66 ∨ p = 67 ∨ p = 68 := by omega
  rcases hp with rfl | rfl | rfl | rfl
  · exact solve_one 64 (by decide) (by simpa [Nat.shiftLeft_eq] using Case64.closed_64) r hrp h3 h16 hx
  · exact solve_one 65 (by decide) (by simpa [Nat.shiftLeft_eq] using Case65.closed_65) r hrp h3 h16 hx
  · exact solve_one 66 (by decide) (by simpa [Nat.shiftLeft_eq] using Case66.closed_66) r hrp h3 h16 hx
  · exact solve_one 67 (by decide) (by simpa [Nat.shiftLeft_eq] using Case67.closed_67) r hrp h3 h16 hx

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2.result
