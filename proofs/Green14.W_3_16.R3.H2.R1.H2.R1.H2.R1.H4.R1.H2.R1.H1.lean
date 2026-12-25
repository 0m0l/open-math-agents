import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Proof of Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1
-- Credit: @GusEllerm

/-
Branching certificates for `Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1` (single unequal reflection pair at `p ∈ [61, 64]`).
Lane-parallel bitmask unit-propagation engine with mirror folding adapted from merged
`Green14.W_3_16.R3.H2.R1.H2.R1.H1` by @bigdegenenergy / Michael Siebert.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1

def F0 (P0 : Nat) : Nat :=
  match P0 with
  | 60 => 0x3ffffffffffffffdffffffffffffffffffffffffffffefffffffffffffff
  | 61 => 0x3ffffffffffffffeffffffffffffffffffffffffffffdfffffffffffffff
  | 62 => 0x3fffffffffffffff7fffffffffffffffffffffffffffbfffffffffffffff
  | 63 => 0x3fffffffffffffffbfffffffffffffffffffffffffff7fffffffffffffff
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





namespace Case60
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 60 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 60 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 60 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 60 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 60 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_60_0 : ClosedState 60 238 (0x400000000000001000000000000000, 0x200000000000000049448100000000000000000000000) :=
(br 96
(k 8 22 0xc51d23446e8718d10dd2642b94e0c506a184749a2384ab0e11ba5886e8de14e3446e90a1a23849f0e31765686e8e11d21ac4386f0e25a8204e71c62c4568b517a21c709961962ac7088518a678748dd14627c688e70c6314678ad0c219e5a86f1621c26591215a3a4388d11ba33c8d0cf19638c568b511e20c708b11a24d8478ad1a21bc418c536c36c558a71a23747386d9321ce25cbd28432c558590e23a4196718cf1d2508e716219638c7395a1c64d86593e528708d11ba27c6d826c449c238c6d8d11925786e8e32f4374a106e9a238ca70e12c4b7)
(k 8 23 0x738c507492639c970b138c1ce5193235c6e8c30931ce38ca512a0b13146b89b1ce33cab0e91ce2c42fc9912a30c558dd1c6508548731ae30c3a4a51ba39c718990cf156374c50dd25433cdb0a712e5090a13620c5684b0761fc4686f14e18a358970fa27c6d8b10c316a498e32241b4748d70d626c374bb186186448ab0fa25c6d91e0e72b4c90558b128c5697a1ce28c3a86b0c21444d8bb0161a4268591022b44b8588ad156508518b11422b45291214a748e332cd3))

set_option maxHeartbeats 8000000 in
private theorem closed_60_1 : ClosedState 60 238 (0x400000000000001000000000000000, 0x200000000000000049448000000000000000000000000) :=
(br 92
(k 4 11 0x9f146384748a10e229c688dd1ce15636ca5)
closed_60_0)

set_option maxHeartbeats 8000000 in
private theorem closed_60_2 : ClosedState 60 238 (0x400000000000001000000000000000, 0x200000000000000049408000000000000000000000000) :=
(br 102
(k 7 23 0x284218b51a6224648bd1a2748588e11b61d21c4428e125c4a86d0af30c628bd1a235cb70e91c22044a8af17a28436c831ae5282f9321d24882fc689d2186344b714e2649f1ce1b6384488430a61342a8750b2344428c913e29c408b11322f4628e71d2608e3)
closed_60_1)

set_option maxHeartbeats 8000000 in
private theorem closed_60_3 : ClosedState 60 238 (0x400000000000001000000000000000, 0x200000000000000049008000000000000000000000000) :=
(br 106
(k 6 21 0x16e1d42b86b0c62c42e8b50de27c448b918a39c688db06d9861222e4e913239c588c119238ccd12632c678dd)
closed_60_2)

set_option maxHeartbeats 8000000 in
private theorem closed_60_4 : ClosedState 60 238 (0x400000000000001000000000000000, 0x200000000000000048008000000000000000000000000) :=
(br 108
(k 8 26 0x2d4708830ba2b4588dd14e1a62b48b1921d415a528cf1ba5d85d8ad1ba2c46a8811924b87489f1022546a8749723849b0950572345d8a50c11a64389717a55833cad14e3842ac9b0dd2546a8cb214304358e912e21c2ec7115632c588559363548f0ad18233c3288112a3847483b172354a10831623546e86b14e34c9d0e917a34c5a86795a294508c922468833cad1aa1fc538870e626c5c88113a13a33c37942224558d12fc3a42fc5511e29c398338a71724d86790e1d22ec810d513e458d1192498cd0890ca0bc3889f0fa3542b8bd11e1b4658e91a214a1b4428bb12e5584d8b112e344bf08f1aa2ac4485d1622fca108b132144218e91a221c5086713e4986593a5b8e7)
closed_60_3)

set_option maxHeartbeats 8000000 in
private theorem closed_60_5 : ClosedState 60 238 (0x400000000000001000000000000000, 0x200000000000000040008000000000000000000000000) :=
(br 111
(k 8 23 0xdb0a11862dc648e324c1d46b8d318638c9b15a2c41b66a85108e334718551a64389109b12221c6d8ad0732dc578c520c2f4628d7186354a30ad18a2946b8b719a3248b0b110e2944586f1261f43988313236c5b8bf2ac17a7186b1623546d85a9562346b8c91fc19c3a8571262946b8830b12244a88d0fa22c578db32c0e65f8ad116334528bd12a12a658a1102354d90cd1aa22c218530fa28c354b10b11fc418a918a324284588db0ea2bc548c91aa314891b2478718c308b24c488cb1b216a558af27c2fc698cd1c61cc408ad16a36c6494e13e0ce2f8ad066234156658c32444785917a162508d50a513e2b44391629c628c919a5c8e9)
closed_60_4)

set_option maxHeartbeats 8000000 in
private theorem closed_60_6 : ClosedState 60 238 (0x400000000000001000000000000000, 0x200000000000000000008000000000000000000000000) :=
(br 114
(k 8 25 0x559be2dc208d519a16e418558c11c22dc9f0bf2a43346f93606a97e20c4b88714e6c8c519a3846f94218a408708cd136204508c12146886f9ae0668e1304b71be324910df26426c5a87513a264628d7146678ad0c91423649509b1562342b88915a35c5e86b92628c4c8d132c0d22e49b11a2245683910a27c1d4d91323345e8a91622fc7094a0ad19e344d7182156528a30e216a28c9b0ab2545384993e2dc628609c22fcbb0d111a26c408ab16a2942448317e29c5d8cd1c22dcc3)
closed_60_5)

set_option maxHeartbeats 8000000 in
private theorem closed_60_7 : ClosedState 60 238 (0x200000000000001000000000000000, 0x2000000000000004a2b89d07004000000000000000000) :=
(br 102
(k 7 21 0xe91963544686b2cc70819c9d0621844485b0e23746284e91a1b24d8e109e1543696e09b1925986588f0aa3546486509e1bc3696e18a318a11c2408598891d221c498b11865286586d0c32444d87b10e2c44987514a1f4278711123844194e18a2dc41871192384748a525c2dc99)
(k 8 25 0x1d24e8b11920bb3546e9b21be3144785f1920be2846590a1aa5b8589ba598748649661543a8b11b23743d91a0589aa2dcb30ea1ba6c8c91963a49708515e3846f8971d216e24cc526c0af3146e9660fc618d528c1aa244368e92dc2b83b09a2344d85f0ba32c6484e8c524c354448a11965d83145d9aa374d90e1196214468c925c77006c7095e1dc6c8970af1b2384bb1262845898a28c1622845798a384749be1c24f84e82d0821dc3a85b05e234318cb1c22446c9ba4083746a996186384c50ee3a46c83142596259832cb1146408b704d8b11463844388f12e629924582c4d518a37c37cc91364182ecc319226c658b726426427cc30ee20c708e90911763844287509e24c5187d1162c4418973146f88929c1862143688b106274709aa1c22644688b166374b71be1aa5186c88512628c509d20df31474897324a5))

set_option maxHeartbeats 8000000 in
private theorem closed_60_8 : ClosedState 60 238 (0x200000000000001000000000000000, 0x2000000000000004a0b89d07004000000000000000000) :=
(br 109
(k 4 5 0x19a19a5b8a30df20c3348b)
closed_60_7)

set_option maxHeartbeats 8000000 in
private theorem closed_60_9 : ClosedState 60 238 (0x200000000000001000000000000000, 0x2000000000000004a0b89d07000000000000000000000) :=
(br 74
(k 7 17 0x1d25b8599c20ea28c4998a1f4334368631c24684b89f15e32c550c537c2dc6a8cd22c354668b712e3a42186f8c614c3e94a0e90be294459666c83146f96e3d8669062646d8628658410c63842f96e2643a8771b236c529920b7354628a30c6284538d90be374bb)
closed_60_8)

set_option maxHeartbeats 8000000 in
private theorem closed_60_10 : ClosedState 60 238 (0x200000000000001000000000000000, 0x2000000000000004a0b89d03000000000000000000000) :=
(br 86
(k 6 15 0xdb2dc6f8c51d216227c6d9862bc20c4882d16e3744285b8e9294178cd1324082c40d32c3146d8e91861f436c8d0a6224658b11ba5d86c89f1be4a85d8c513e354a3)
closed_60_9)

set_option maxHeartbeats 8000000 in
private theorem closed_60_11 : ClosedState 60 238 (0x200000000000001000000000000000, 0x2000000000000004a0b89c03000000000000000000000) :=
(br 92
(k 7 18 0x1b23147086c8e922c4286e8df1dc4a83b895176648508851262ec3b8d920c2dc9706e96e37c418e112a1bc258bb1263244b94a26c658db0cb1623645d8dd05e1be528e92b41b236cb70c220c448ad0e214c508751ba2c43e89718a29ccd)
closed_60_10)

set_option maxHeartbeats 8000000 in
private theorem closed_60_12 : ClosedState 60 238 (0x200000000000001000000000000000, 0x2000000000000004a0b88c03000000000000000000000) :=
(br 96
(k 6 17 0xdb0db2dc324870f62e43345091e18a418598a315e4d8ad0d51923849f19610623c6488d15a32c618db2c42dc578d50ea28c5689f1624087089b1723a45686f294354990e918627c5c88314a538df)
closed_60_11)

set_option maxHeartbeats 8000000 in
private theorem closed_60_13 : ClosedState 60 238 (0x200000000000001000000000000000, 0x200000000000000420b88c03000000000000000000000) :=
(br 115
(k 7 20 0x3246f8c311a35423ccb19a1be4f8668df18636c6294e18632c6d8a722429c588db2741646d92a1922bc4f89311230c538db12a2744d9661aa3146694219225c66895142314568c11f436ca304a9662843d8a31b6488589321b630c4c8a11465282f875066294618a114e314bb)
closed_60_12)

set_option maxHeartbeats 8000000 in
private theorem closed_60_14 : ClosedState 60 238 (0x200000000000001000000000000000, 0x200000000000000420b88c02000000000000000000000) :=
(br 84
(k 7 21 0x6e83f0ea1bc4e8991c22cc2cc3d8e112e374b10cb1ba538db0d521c21c5b8db0ea29cc30db1be3846e89519222c7d06f966374a50c310e1dc4a8890ea29cc507d14e3846d93616e36c618c118a5682dccb1b60b43e86314224c708dd18a5c8658d53a427c378871d229c5b8db15a254618a51c2374bb)
closed_60_13)

set_option maxHeartbeats 8000000 in
private theorem closed_60_15 : ClosedState 60 238 (0x200000000000001000000000000000, 0x200000000000000420b88c00000000000000000000000) :=
(br 85
(k 7 25 0x3244d8711061ecc513236c738234c51b66086c93e19227c4c8fa21c39c890c9244334629421b60bc428950ee2245086f15e5c84a843122304508831ce1644488713e5687397630c18a36c5985b2dc4f86917624c508c315e4e8a91461b2708df)
closed_60_14)

set_option maxHeartbeats 8000000 in
private theorem closed_60_16 : ClosedState 60 238 (0x200000000000001000000000000000, 0x200000000000000420b88800000000000000000000000) :=
(br 94
(k 8 25 0xa3106578314af14625c931c227c3846e9761be2eca90c51962ec5489f21c558498651aa2b45086b156384548fa39c32c6e87710228c7389f0c619232c8d10a2ac358df2cc196548df3043746285096620c7089f126196549621ba27c45875106314748a90cb2ec558e71be5386a8bb0ae2545786715a0cc7387711637c649321d22342c8670ea11c3588312627c6586f9662c44c86f9ce29c9d0c51ba21c5088512e18c358c11c21be5989d1d22a4a50ab11a1d4578b104e19c528e714e374569720e927c2585d0e925c4588307a2c44c8ad0ea21c528749723246e9b218a2cc348270ea11c2e8cb0160944f8b10a22346e83f132146738738fa18a37cad15636427c739724887086594e2644b86589e24ccd)
closed_60_15)

set_option maxHeartbeats 8000000 in
private theorem closed_60_17 : ClosedState 60 238 (0x100000000000001000000000000000, 0x200000000000000607a2a1c0100000000000000000000) :=
(br 89
(k 6 15 0x668bb1ca1ca4c8e317e19a628a30cd22c7086294e1ca334a50cd0c227c5f8990d238c709561ca33c5287f1c24e8e7)
(k 8 26 0x5f85f9361f42fc8d0d619e548558d125c368891aa1ec478e11c60ab2145e8991a2728314448531921445e8e11c66695e0c91367297606897e38ccd1ca15e26c691924380c26695e2f44b8729762fc688558bb1aa2fc7d18a4982ec5f9ca5383243a8971122545489b1aa729460cf2344b85489b1ec34826c611c2344810812fc344649560cf324558bf1ca2f41d87729c38c3b9460e70a225c688c22ac5f877176498648e1146194468ea1ce2a4558d112a29c7298a15229c5686518a2ac5d90e6082344d8cf0ee314709823348b0688bb1562b4468770d6608cd1ca33c910cd136234334af1c21a226c438911ca2ac668e130438c7295a4f8608548bd334718371ca17e314498fa22c3945d9120c61dc4487d1462744088b33c324628cd10a568728bb1c2314a70d517e234718cd27ca5))

set_option maxHeartbeats 8000000 in
private theorem closed_60_18 : ClosedState 60 238 (0x100000000000001000000000000000, 0x200000000000000607a281c0100000000000000000000) :=
(br 97
(k 6 20 0x7197e25c689ca39c708538d12ec4a8728c111218c328fa1ca468384c12bc30468916244568394d11c24f84b8bf122314a50e52cc478d5)
closed_60_17)

set_option maxHeartbeats 8000000 in
private theorem closed_60_19 : ClosedState 60 238 (0x100000000000001000000000000000, 0x200000000000000603a281c0100000000000000000000) :=
(br 110
(k 5 11 0x1322f4678628cd2cc4e85e885152274810cd22c4f8598af30c6a8e1)
closed_60_18)

set_option maxHeartbeats 8000000 in
private theorem closed_60_20 : ClosedState 60 238 (0x100000000000001000000000000000, 0x200000000000000603a281c0000000000000000000000) :=
(br 80
(k 6 15 0x728729022b43444d07629c4a8c315e23c26c19e4c97e0ec478731ce2b46899a384334b30c137433c6a8dd19a384a5)
closed_60_19)

set_option maxHeartbeats 8000000 in
private theorem closed_60_21 : ClosedState 60 238 (0x100000000000001000000000000000, 0x200000000000000603a28180000000000000000000000) :=
(br 90
(k 6 15 0x608710931c22eca70bb1ca5e8850e51823147090e1c23449f0e12bc09124c6a8c52cc7199a19a4c8669ba1ba6182ec619ca3046694a14e2eca9)
closed_60_20)

set_option maxHeartbeats 8000000 in
private theorem closed_60_22 : ClosedState 60 238 (0x100000000000001000000000000000, 0x200000000000000603a08180000000000000000000000) :=
(br 101
(k 7 22 0x394718cf1922ec3945d8c926c3682ac4799a1b45d8cf1ce4e8324e51c23a8630e719e24c538bb2943945d9220e7136294cd27c11a294e530c14a7290e22c2944d8e118650830c468d115223ce522439466966374095274cd2bc14e23ce50b33345785295230cb5)
closed_60_21)

set_option maxHeartbeats 8000000 in
private theorem closed_60_23 : ClosedState 60 238 (0x100000000000001000000000000000, 0x200000000000000603a08100000000000000000000000) :=
(br 91
(k 7 23 0x2ec688e306e99a3b82509718c4887196a1a23688b0ea1ca3747198a0d1334891461ba1c43346e91a1741a8571922444087292a38c38cc516a1d45193a1ca264394ab0d624c138d10c519225c688bb204518a726c618374e50891ba668e127c24c6285e8a91227285f0ee344448c32fc0a910227c488dd1124e8c5334a509d18a2ac4884b10e26c448e51c2324458a32cc394a1)
closed_60_22)

set_option maxHeartbeats 8000000 in
private theorem closed_60_24 : ClosedState 60 238 (0x100000000000001000000000000000, 0x200000000000000603a08000000000000000000000000) :=
(br 92
(k 7 17 0x4f8e730472833cc11ca5486e96a19e468548bf16a6686488f13e33c468cd1f43244687d16a3849d0a51aa3244687d16a22c4f8e52b42d4468b314a204488e1254394bd18a1ca2ec5f8e117a5585e8c509317a7287714222c538e12dc334cb)
closed_60_23)

set_option maxHeartbeats 8000000 in
private theorem closed_60_25 : ClosedState 60 238 (0x100000000000001000000000000000, 0x200000000000000603808000000000000000000000000) :=
(br 105
(k 7 21 0x1f4668d116e29423ca710e2ac618990d119a3f8538d12b42d45b8cd0f6264528e1136124398d52345f87386d0be234658cd15617e689021a24285a8ad0ca1b4558cd27c2dc528bf1aa5185282d0f62243b85d1021a42946b0e723c2a4a708b17e468a333c11a1fca717e2a4688ad19a628e5)
closed_60_24)

set_option maxHeartbeats 8000000 in
private theorem closed_60_26 : ClosedState 60 238 (0x100000000000001000000000000000, 0x200000000000000603008000000000000000000000000) :=
(br 107
(k 5 17 0x33c6889f0761ac6488b14a2046e87514612a598b90c334c6a8e3)
closed_60_25)

set_option maxHeartbeats 8000000 in
private theorem closed_60_27 : ClosedState 60 238 (0x100000000000001000000000000000, 0x200000000000000602008000000000000000000000000) :=
(br 108
(k 8 25 0x1a630c6e8b90e51ae37434c5296a2145c86927c1a44c8d312e1545c8951aa2686b8b31361d45391609f34c6587f1ba16a6186a9161ec2a8992342cc728cb1763744b86923c1762cc4a8611426a8e51ba568598b53343746589507a3940ecc31360cb2d4618dd2344c85515a15a478cd1f4204d10cd132344568d31aa394910c31a65586b87d12a18c4d8d51022b4508dd1a64e835c698a72d44b8ad1762ac688cd224166528e51421d4398a711e26c5582d89b0aa0dc618330e223c7d11624c688598d133427cbb08f1863444d8730c25a8669125b83f8b70fa0ec2b87515a3942348f102224328dd1a2354c50d11722dc5d8a518a3743744c8711a22e48b13a16e2e4ab15a334bd0bd0d21dc598ad1762e42eca51261f4688ab18a608e7)
closed_60_26)

set_option maxHeartbeats 8000000 in
private theorem closed_60_28 : ClosedState 60 238 (0x80000000000001000000000000000, 0x200000000000000700758000000000000000000000000) :=
(br 96
(k 8 23 0x3746b8bd0cb20c3a82bc6d0dd2ec2a8d717a2449506e8bd1d4a70378af38c6e8d71c41ba24c318511dc24cb10c23e82c4cb1462f4618d723c5585888315e38c2f8ab1ae568558a712638cc50cb1c20cc4187715e22c568a30e11d4374bb12a2f42c4d70ab314890578a715a718e511e1bc6b8cb1ba4281865d8c535c2583d0fa23c538e51ba2aca10a317a2ac5286d10a2845696a176156628a10e229c498dd15a294bf0bd176196528b51022ac7285d97e29c388931424f8708a516a18c448951962445689f14e5c8df)
(k 8 33 0x23c2b86705224c4b8b90e20b32a437cb90ba29c238671461c47088f30c1c26f8dd13219cbf0df2bc4d8728df136568618af17e26c498fa0db17223cc317e0c3204e115e3f8394cb15e384910e12ac29c6f8bf0cb3745c8e12945885c8e51622345389715e1ec5199e13207b13629c478be25cc31220850ca1f4378830f66f9661be2b4750da1be498ab15e33c5c88d14a384c507d0be23c3887f1563844d8384e530c5787299e0cc30c7098a448314658a312a2fc678e137c8b0374a31967297614617e548394db2b43e88919e2ec2b44586102623c2f8bb2c45985d8bf19e5c8dd2842ec19c2644689b17c4799619e518628932a4428dd0709be394810e51765282f8cf18a558628e12c4458db2d41ba6f8e517e2bc9f0df15a1be2b4598f62541c26f93a2445285087b17e4c86e8fe33c2cc679460e13947d17627c558678b11162acb52f46b8e3))

set_option maxHeartbeats 8000000 in
private theorem closed_60_29 : ClosedState 60 238 (0x80000000000001000000000000000, 0x200000000000000700358000000000000000000000000) :=
(br 106
(k 6 20 0xdf136182374851121be4f8b30599be1365d86d0fe1c44189713e2046e9161be4985f87f1421a44a89f19e478608df13e2846e8971ae54822c6298237c478811ba5786f8e119e22c548af18a52836cdf234568cb)
closed_60_28)

set_option maxHeartbeats 8000000 in
private theorem closed_60_30 : ClosedState 60 238 (0x80000000000001000000000000000, 0x200000000000000700348000000000000000000000000) :=
(br 100
(k 7 27 0x718cb2c4238331461142e86d09e0e45f84789a18c4089517a37417a539122d414e478bd27c6a8991c216a2cc32c7092a24c3e8519122944f81f4c117e2f4708b329c408b10a711e2c42c87b12a3744089f19e1c4970c117e2a4830cb2145c8c53944d8db)
closed_60_29)

set_option maxHeartbeats 8000000 in
private theorem closed_60_31 : ClosedState 60 238 (0x80000000000001000000000000000, 0x200000000000000700308000000000000000000000000) :=
(br 102
(k 7 29 0x548990c22c4e50ce37c5783a87d0a22ac4194e1622643387512e14c7f0589961346f8ab12e20c930589964e8c505899610c4e8ad1ba37c770c31b429c558590e6234728af27c0b2254cb15a2bc629022e430c4a8b926c304a10b11364485589518a488d706f98618c3386913a264728911ae2e4bd19e0af3044d86710a3745e88d0e6648658a92d46a8e3)
closed_60_30)

set_option maxHeartbeats 8000000 in
private theorem closed_60_32 : ClosedState 60 238 (0x80000000000001000000000000000, 0x200000000000000700208000000000000000000000000) :=
(br 104
(k 7 26 0xa91121644789f1061ec5c86f1c265824c548ea1b41a8cd1061f44c8af1021645a8d70ca1c4629820c51361d4328953345389311233c7088f1ae55835cc1244334bd06b982508538cb0b9394a31aa17228c4f85116a5f8db)
closed_60_31)

set_option maxHeartbeats 8000000 in
private theorem closed_60_33 : ClosedState 60 238 (0x80000000000001000000000000000, 0x200000000000000700008000000000000000000000000) :=
(br 105
(k 8 26 0x17a09e568df1322546b8d50c91fc548cb0378770ce23c6f88d2cc2e8cf1461c44189f1c63348909513e33c6a9260cb2d4648bd344095354b336c0b32042e97a2d44487d10a1d44789112a264388a91b638c689420ad3245587316624c508db1be38ca70a31920fc298b515a33c36c4782f0f64d8a112e17a25c7f09b1a236ca70a314e33c932e41526a8cb0fe0ea4c89f156284538e32ec28c5687515232c648e30bd27c538b92942b44c8930ba2146b8511be1c44d8bb1b6618e5)
closed_60_32)

set_option maxHeartbeats 8000000 in
private theorem closed_60_34 : ClosedState 60 238 (0x40000000000001000000000000000, 0x2000000000000007805bca00000000000000000000000) :=
(br 94
(k 6 18 0x6b8dd1322945a8a914e3843049f0b30df2242f8dd2443e8a30c30fa37c538d912e5688f0dd1c2334b70c3204384a10a31be35cb9)
(k 8 23 0x71982126364b71021b638c6b95637c3644e8d70c12ac3b8a31c637cc30478db3846b86f0d71c42f8b31c628c6f8519ba4282dce112638c6e8d71be4a86d86d8cd12a618e11661ec588df1ba52835c6190a364ad09311e1c419a598a31c66e8a515a37c6b9520ca1c46f8ad1c62dc6e8cd0c11ae5493e1821c236c5189f1ba2cc850fe0d7304d91be38c890d713e2b46e8cd13a3845b8df2841866d85314610a284599c21c608c5992a234498719ba37c6b86b8a31be2946e8e3224284538df16e3846e9221862dc718d73647d038cc116e6c86b9422245882ccc31b2498a710e3746d96a1b21c25b85112213a23c6686d13e2244886f1d45084e85f1362cc6d8cd0ae1dc850b73743644f8dd1ae40835cc10e2384448b31ba5286d9621ae568708dd1b623c5696a37cb9))

set_option maxHeartbeats 8000000 in
private theorem closed_60_35 : ClosedState 60 238 (0x40000000000001000000000000000, 0x2000000000000007805bc200000000000000000000000) :=
(br 95
(k 7 23 0xcd2dc3787194e18c5587f0f626c7084e90a23c30c6e89519a5c8df030c599be2dc910ca374708970561f4428a70f61fc5197a1862e4478dd0f616e5e89b20437c708ab10a2e44b88310226cb10dd1865287087097217c6189d1062ac3748111e1c24f86e96226ca90b30d607c3f8a51c21be6185b11e2545486093e1865c89b2d4384a1)
closed_60_34)

set_option maxHeartbeats 8000000 in
private theorem closed_60_36 : ClosedState 60 238 (0x40000000000001000000000000000, 0x2000000000000007805b8200000000000000000000000) :=
(br 98
(k 7 20 0x1c2418b90508832dc5f93617e558cd06c96e2fce308518238c5f8ab11e518890559822dc5191a1c22046688911a3646e8e32541b2384b70ae194718771561846688930c2146c8b51562245c8fa1b63843784f0fa334448b911a374588c3244364304a712a2d4388a10b71c65186e8b71c6589321726f82ac718db1ba428a11725485888d1be2244b8c11463647195a186384718b70fa2444c88f15a374bd)
closed_60_35)

set_option maxHeartbeats 8000000 in
private theorem closed_60_37 : ClosedState 60 238 (0x40000000000001000000000000000, 0x2000000000000007805b8000000000000000000000000) :=
(br 93
(k 6 22 0xb10de1146087089d1462c45b97a36c35c6d8ad0c20742e8b111a23c770e12945a86d8770d217c384d716a20c7d1360d7264538b71c626c629422cc36c628c116a2b4b91261ae2ac528b311a24c9513e1c25f8dd)
closed_60_36)

set_option maxHeartbeats 8000000 in
private theorem closed_60_38 : ClosedState 60 238 (0x40000000000001000000000000000, 0x2000000000000007801b8000000000000000000000000) :=
(br 106
(k 7 27 0x3645e8e316a1c64f8df17e0e32843b82d0da174388990de37c6d85f8db0de5c9361b635c8f09d0da1dc348b109e1cc5e88f12e1bc4c8e31be35c6d92613e35c708371322f47189b13a1b65a8df0e12fc7d0610ca1ec2987313237c5f8e11b24a8718db22416a4d8e321c5686b9521b62fca50bd1b23848d09b1b238c6d90a17236c7188d15a2f42e49f0a62dcbb)
closed_60_37)

set_option maxHeartbeats 8000000 in
private theorem closed_60_39 : ClosedState 60 238 (0x40000000000001000000000000000, 0x2000000000000007801a8000000000000000000000000) :=
(br 100
(k 6 14 0x6f8538df0d64486f8fa2645d8e10df31427cb50bb18a2644f8b512e3647092a0cd2fc718c52ac3045389916a164388dd2cc1be428bd1262ccb9)
closed_60_38)

set_option maxHeartbeats 8000000 in
private theorem closed_60_40 : ClosedState 60 238 (0x40000000000001000000000000000, 0x200000000000000780188000000000000000000000000) :=
(br 101
(k 8 24 0x28cc308a18c4e84b88f13a3347191a1c44984e86121c26c4789d1324882b46698659836cc30ad2ac408b312628c3a88f0ca538718fa0b330c7189b0ca23c3887d0a635ca905598635cdf0c31b65a830c569c6334598631be13c3a89d2940de25c4e9862ac6c8751c62d438c910fa1ae529120d71326187d0be1666687511e38cbd0ad3541ae25c5197a1a4538db15a1b64089912a38c35c6695612237c5a8831aa3345694a50838c4b8d91421425a8bd0ea2b42b2dc2d43a85d12e3045988f0be2f44c8df32424c5b8718b7284bb)
closed_60_39)

set_option maxHeartbeats 8000000 in
private theorem closed_60_41 : ClosedState 60 238 (0x40000000000001000000000000000, 0x200000000000000780108000000000000000000000000) :=
(br 103
(k 7 19 0x658d70d720c6c8ab0df1ae598468d71ba3986c9121ae4983a8ad1ae5483242f8db2cc518dd1563e82b4548d717c870993343346b8db1322ec589361ae224588c91ba364970d716a4f8498ab0ea3645889f16a2744b8b319a374bf0b51b22ec6e8890db13632ca50cd14a5585a8d92fc4f8a92843045189d15a37c448b5192374c5)
closed_60_40)

set_option maxHeartbeats 8000000 in
private theorem closed_60_42 : ClosedState 60 238 (0x20000000000001000000000000000, 0x2000000000000007c003f000000000000000000000000) :=
(br 95
(k 7 26 0xb519c992dc678458dd0b22f43883b19e568568f610e2cc678e12242d43487319e4984687d19e384ab0d31be5182acd91c25386f8a71c23a828cbd16234c538b50d324c3a9062946d86c95e0d92dc6d8ad204384678db2542945187312a204678db1a64e87092e17a50821c69897364708a327c28cbb)
(k 8 25 0x29c5587d37c6b8cf0ee2446d9620e11aa33c589a62ac488db1ae364b30dd29437c468dd0d90de2343f8698d927c6f87b0ee1b4a50698d7294468b30ce1443e9221c22cc8112626c5586993a29c1b26b8dd2641aa6b8970fa2947088513a2cc4c8db254b707515e22c588699062ac6d8d72a4344364b70dd214448a71062ac364b114a22cad0146579a26f89b1b21ba3846c96e1a233c910679a6458679322946a86a89509e224598a713233c3d88b2b419e6e8d52a46d96a1a6224558b11c229c1c25b96a2444a8a113e28c6e9761be3644f8651321b25b86c8df1b43d8384d92ec37c831461b25a84187092a3444f8ea1be1ba5a8488ea3f8344af1462ec5b93a0df35c2a81b0fe1d43b8b51c23443e89f1465582d4678af0561cc519be49822cd91be2ac4e84b0f61dc5a8a32941566f9520d1146354df284bd))

set_option maxHeartbeats 8000000 in
private theorem closed_60_43 : ClosedState 60 238 (0x20000000000001000000000000000, 0x2000000000000007c003d000000000000000000000000) :=
(br 97
(k 5 14 0xb11ba27c3287d16a07313e6a8b52542c4598a12441665e8fe26c1c4bf16e2acdf)
closed_60_42)

set_option maxHeartbeats 8000000 in
private theorem closed_60_44 : ClosedState 60 238 (0x20000000000001000000000000000, 0x2000000000000007c0039000000000000000000000000) :=
(br 98
(k 6 18 0x588bf14a33ca31aa1aa2acd90d91a633c268930be2c45596a1aa4586c8b50a21d4558b12cc17e6c9021aa4386984d106224428951422d44e8bf146374bb06a9a64d8ad06e9a6548c3)
closed_60_43)

set_option maxHeartbeats 8000000 in
private theorem closed_60_45 : ClosedState 60 238 (0x20000000000001000000000000000, 0x2000000000000007c0038000000000000000000000000) :=
(br 96
(k 7 24 0x5788517a2ec4c8650db2cc588354af0b12dc3586910e0b42e8811b6418438db0a228c3689924c3d8d917e1b22cc4c8650ea28c6a8db2d43845885a96e35421497152628354af1262643285d1b21fc438c326c2fc438e11623144d99e1322a43a84f18619e4d8b30761ec628d90a51b65f8bb2842845b8cf1b6234628d90ea688678d914a30ca70bd14a2d46c8a7162568df)
closed_60_44)

set_option maxHeartbeats 8000000 in
private theorem closed_60_46 : ClosedState 60 238 (0x20000000000001000000000000000, 0x2000000000000007c0028000000000000000000000000) :=
(br 100
(k 7 21 0x1b4458dd3646984e84b11213c568db1562a4458dd1f42dc568db1ba468d10d31222a46a88d2d46786c9260b734c9f05a95a28c5d87115236c3e8a529c16e6c97a0588ab2dc469b25f85688516a2945e8a30761d46d8bb11616e33ca712e2a4c1)
closed_60_45)

set_option maxHeartbeats 8000000 in
private theorem closed_60_47 : ClosedState 60 238 (0x20000000000001000000000000000, 0x2000000000000007c0008000000000000000000000000) :=
(br 101
(k 7 22 0x7d21c53962344dd37c6c8c912e34c55837c6c8d33746a8c3156528a90b11ba2bc688671020a2488db1862acb7022c0d364ad0619be364950d126433c6f98215a2bc2b8c91a2304548990d625c558b723414a22cdf2f4284538971a6374bb)
closed_60_46)

set_option maxHeartbeats 8000000 in
private theorem closed_60_48 : ClosedState 60 238 (0x8000000000001000000000000000, 0x2000000000000007e000e9a4000000000000000000000) :=
(br 85
(k 7 21 0xa3072244384b504e2646d8af1120d132ca11ae0af122688e104e334bd0cf1964286884104e2143e8710a226c408a91c2334248db21c196294bd34c1ae21c7097a458334cb15e16a2e8850e2284368d327c3444c8cf1a636c5e94e1323844287b0d328c344b50e12a43442b8e12246d8688bd1b6384a72c42142887509621c528890ca36c4c8a112633cd9)
(k 8 25 0x15e11235c4107e09b33c6a8d219a3e86b8710d61a41e8cd20c35ca51ba1ba35c930af1542bc6b8b51ba4c87092a1a2384344b515235c6a89328c11a5788910621c2a8951aa334518a536c3846d8c91fc2bc5189b0b519a658dd1ae4082a46699e1a44a8a513e12a7087f0a936c3446e8e128ca70cb19e3846d9221a235c708d522c19a688a51062a46b86b8d12246a8e10cb1c24a87f0cf244294578d528cbd0d10cb2d44884311624c12249873152334688750e129c198991aa28cbd1b65087086b0ee214378991923546b8cf34c6c82986b1ba1a43e86591623c32c688b51523844d8570d2354a30cb36c32c7f06e88e1f4198cd0c61c44d8e129c10e1d46a8a73446d8cd13e5085a8a519a354548688c936c810539a22846590a14a354d306e88b1b6659220d13544e8dd264344478d51c2324d90cd1a6384578d52f4b1))

set_option maxHeartbeats 8000000 in
private theorem closed_60_49 : ClosedState 60 238 (0x8000000000001000000000000000, 0x2000000000000007e000e984000000000000000000000) :=
(br 89
(k 7 17 0xca2ac354830cd1b65a86989b1562d4850db29c3646a9260b1334418d91f41ac668850933546c9421aa20c378b51c24f8218d31b227c6a9ae0e127c4991a19e36c990d528c3545e8d92bc334a909316a2a4678991ae34cdd)
closed_60_48)

set_option maxHeartbeats 8000000 in
private theorem closed_60_50 : ClosedState 60 238 (0x8000000000001000000000000000, 0x2000000000000007e000e980000000000000000000000) :=
(br 86
(k 6 17 0xd11a635c4f87f1ba20c518698d133c334890518d33248d0d925414a22c6b86d1123746c9925783746b99a364b30db2d434c6c8d11562845897a1923746d8b317a334a9)
closed_60_49)

set_option maxHeartbeats 8000000 in
private theorem closed_60_51 : ClosedState 60 238 (0x8000000000001000000000000000, 0x2000000000000007e000e900000000000000000000000) :=
(br 91
(k 7 20 0x1b63445486e9461b43e8e10dd29c224329361b64e86d8cd15235c4e9560e12f4910589ba2246687d0ae194368a912226c528e10fe4f815c538a91ba688e113a36c6b942085334708bd1ae598528ad13a1f45084d96627c538b11926c82246e9a21ba698a10fa364598b524c36c578a10a624c3689f1a627495)
closed_60_50)

set_option maxHeartbeats 8000000 in
private theorem closed_60_52 : ClosedState 60 238 (0x8000000000001000000000000000, 0x2000000000000007e000e800000000000000000000000) :=
(br 92
(k 8 26 0x374529161bc3389d19e34c2585d08910e2b43483f1ba518384d119e2c428c7095e1b4338d92042f42c87b13a3648308708a1ac6c86732c32c5e8c919e3f83245894e234698670fe32c8f0bd16e15c338cf24432c5284395a33cab0dd19e59820cd11922cc678cb33429c3289d0d12dc5986e94a33c9f0af1022f4488d319e344708c93542f4678d515a334a908d1c23243488110a1843b8dd1aa2944f8a92d4384458571023644e8b70be27c468469522b43845b89f294384d51a64a87088719a37423838465962528b71222d43b8d50cb27ca1)
closed_60_51)

set_option maxHeartbeats 8000000 in
private theorem closed_60_53 : ClosedState 60 238 (0x8000000000001000000000000000, 0x2000000000000007e000a800000000000000000000000) :=
(br 98
(k 7 21 0x17a0db334930f628412635ca522c2486b90e0d126c811aa3743245e91e1f433c668dd214126648db2d43345a8811ba324b10a11aa0943b84b1ba2d42495e1b61f4298891ba2c43a8d51462bc5e96636436c418b31ba24c36c7f15e19245895146344b70c919e1ac348d90b31ba5b85d0c92c44088f05894634ca10c91a6438a919a2d4b9)
closed_60_52)

set_option maxHeartbeats 8000000 in
private theorem closed_60_54 : ClosedState 60 238 (0x8000000000001000000000000000, 0x2000000000000007e000a000000000000000000000000) :=
(br 95
(k 8 26 0x15e114418710da17c6c8651361922f49d11a0d32744589b2141b236caf24c2243687b1723445e8e12dc2dc3445e93a3a8cd0bd1a6528648db0ea2c4528bd0d122c4987d1c2538708db2d42442f8cd1aa1cc708b70e12d4384b925418a2587719a29c5785f08e234708950fa22c5a9321c2548578d90d10a618c138510d219c4a87314e24cbd132384528db0750d2264528732742e4708db2a422c688670ea17c6d9625586d8a51a621c4c82e4bd2ac4a8a916a334ad0bd11222c2c87d1c223c55875152354a30bd16e1cc4e88915a152428cd0d53644c8930e12acb3)
closed_60_53)

set_option maxHeartbeats 8000000 in
private theorem closed_60_55 : ClosedState 60 238 (0x10000000000001000000000000000, 0x2000000000000007e8008000000000000000000000000) :=
(br 96
(k 7 21 0x2242ccc31461aa3f86e8d716220c6c91e1ba5b8c91361ae3747106597a3743f8b71ae4a86a8fa1ba4286e9722ac1343d8c91b21f4588711562646599e1961d44a8d9172234398d50f62f4a505799e32ccd01cccf176428af2fc1062ec5985714a28caf0bf214176429323346c8dd3142e4618b31b2294558c91ba2f4b5)
(k 8 25 0xcf1ba2bc508b11720d91a6658891222c44b89b2cc14a374d32dc3646989d30c1b62c45d9a6364b518a0db142658b712a3143746d0d91a65285b8c51b234c81052996468618d124436c538dd0da294298ab1323449706d96e4482dccb1a629c4489b2a4648cf33433c6589712a1b25289d13e3742c4a9132234408c310a2e45a8c51a235cd50b516616a3887d1061bc558bb13e1ec588d914e3145c8af0d30cb25c3d89f1aa2445c8b315e314b70cd1a627c4b8dd0fa254578d918a2e43b94a19a374588b313e1f45386f16e294558c51721aca105389732c428211aa27427ca511a2c4578871ba2e4a92f41a66a85d0c52dc3a8a719e11e33c5a92a1bc2845e8951221a42887313e29c378772043145a88f1620f4850679a6598db04b8b32dca90a11524488d1562bc518c91762e4bf))

set_option maxHeartbeats 8000000 in
private theorem closed_60_56 : ClosedState 60 238 (0x1000000000000000, 0x2000000000000007e8008000000000000000000000000) :=
(br 112
closed_60_55
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed_60 : ClosedState 60 238 (0x1000000000000000, 0x200000000000000000000000000000000000000000000) :=
(br 99
(k 0 0 0x0)
(br 118
closed_60_6
(br 117
(br 113
(k 7 21 0xbf14a18a3e83d0da2bc4d8a709f10a2bc5f89d2dc6f87097a1b2324cb0a71a629425483136204628e122c2dc658df0cf18a5e8d31c24682dcd916233c4088b19637c21cbd26432433cbd1362ec598d718a5484389b1962543a8671ae31437cb70d716e5485789f17e37c9d0a92ec37c6b9325682fccf14a2b4628c916e2cc6f98217a1441c8470ca1d4468991362ac5385e8ad22c4985e90e224648c51a6364d10c108537c4f8bb196344c3)
(br 107
(k 8 25 0x3344d8608ad15e28c4a82f1aa6289f0b711637c4c8c12cc6583787b06a0a41b861192264458b30d61f4658951ce6c839c6087b13621cc51aa27c5985585e334658d92242bc5189311212a6f8669661663e8ad1d20c22cc4493a528578e719a1ac428df13232c6c91a04d9825789313a334438771ce20c4787d13e32c6c8ab33c354668ab1922645692e11a314678a30be2744b88f15e2b42bc9f192588214298c508a1bc2f88f14232cb709a2c46787d0b11562bc4a91a2b433c4f9821824185194a3344b8712e439c5982b4632644489505198a354b715633c6d8b92ec2cc658b71ce3a4d3)
(br 103
(k 8 29 0x1a22e43a4a11960a72f47388719a3847d06a1b432cc10de23c4d8db0a71c226c6f9020d12f4608db1ce4c8658bd2c43844d8b11ce5f84c8d10f61bc388e919a24c4d85890229c5f93a09f1965e8b91421b47087098208b1825e8f62fc9506d9322e44a89d12625c6c9560c639c4d8e112636c4a9761d2174498711b2344738df22429c748a113236c2086911e26c368bb1562fc4b84d1121d4589461be14e518971a26282bcb918a1d26f8e70ba254708608fa25c4c89d0b910a2bc348530ee09c1c86f12e2744c8c10f6314bd0c1172588bb1b24686d8e10748ee5c89b0e9224738bb0bb234518bf162304a50cb18217e5e88102613c32c5511625c4685589706e22c3888d2542fca518a18232cb10a512a5d95217e3a4558e111e39cd3)
(br 105
(k 7 21 0x3446d8dd1aa27c5b89310230c528a113232c3146189f1962dca71c21921b46d8dd0d220c4889910215c478a71c227c508a51965986a8d112627c4c8b31723847397a0629aa324970fa2844f8a511a2646d8c317229cb10b11b629cbf)
(br 104
(k 8 26 0x17a578bf0c52ac328e70c917e39c7b0e72e439c531b63640df3245f19a1d46c8a11b6418608e91b639c9305789f324608cd17e39c9b0930d615e39cc91823a45f8830c51044085110a0be4d8db28c1924a8ad1b61d44f8810fa364748cd22c39c8f0cd1ce468738c111a2f46d8af1464c8358db17e0d44488d1d21d236ca30cd17a4c94e07d122264bd0de15c6d88f15e314568b91b25d84e8ad0bf14e4c8a311624c5c98609930c5f8d914237c5e9ba13224c4188f0fa2346f86f1ce3a445889182374d50930d6214748b915a36c4d8dd18a17e39c6294e30c508d50a12eca90299aa37c5f89f0aa1f4428db136334568a30bb1b64c8d90cd22c6e82ac530761a46c8dd2f487)
(br 95
(k 7 20 0x36cad1be32454826c4c9b237c7493a1f4738c10e91ba16e6c8670d64486d8591b2324438dd1521b4b105b8c1214578490da284738c9294244458531062044f8d913a2647394e192374bb0a505e14c3e8711d22ec538b31364b8539461b639c3b8a114627c5589d16e37c950b138412a6f8ad13e28c508e92f42b41323393a16c3689511213c608bd1c212a2f4a712e1eccd)
closed_60_16))))))
(br 116
(br 109
(k 6 23 0x1a64285194e2941a62e48d11e458e11521762a4930bb2642ac5c8851c22a47d0d517e2ec558e1244354a115e2b434ccf0bf224598c91c60952343f8650ae1d44488717228c558971523145f8b31b2608cb0b337428cd7)
closed_60_27)
(br 115
closed_60_33
(br 114
(br 104
(k 7 25 0x1c235cb116a12c6c8c112a3541a4468d516a384bb1962dc56833c5a9363845d8d71b24384d99a16a364398a911a17c6f8c51823347d06c9623846f8d50ee5c8658a32246e86b8851b2224608b90fe1f46e8a324c132354b719e488608b715a334518b91263749f0d71061d4498d91462dc5c89f0d21064086b8c61dc27c9918a0d470986087132314c31622845a8dd1122eca70a71221a4588931323544a8bb1ba314c9)
closed_60_41)
(br 113
closed_60_47
(br 111
(br 97
(k 8 26 0x2cc5a8670ea1943e8cd0fe36c9905e9323648d0b12041b62488b0ce1663a86519a21c910b103a966354bf1064e8d30bd10a3744e95a1b236c6688d1a6374b70d51ba5186e8db1b25786e8d513a364950810aa1f4378cd162364568db06b92636c588812cc5b8d32843544a86f1422d42387d1b635c328cd2a435c35ca11521946d8cd0d91ba4a99610e2c45982706e1fc3387515a2643e86514235cab0d515235c5a8a111620c4c8751a62b49f06e92219c5986e8fa1a46588d1562145f8a916a3544a82a4bd1aa374599060b12f4ad0d927cb9)
closed_60_54)
closed_60_56))))))))
end Case60
namespace Case61
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 61 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 61 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 61 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 61 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 61 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_61_0 : ClosedState 61 238 (0x400000000000002000000000000000, 0x1000000000000000a46a6a02000000000000000000000) :=
(br 91
(k 8 29 0x97364638e10da174364cd0ad1bc298df0c91a2588e508f15215c2085d1621945685b0ce224638cd0c91a2364af0d637c830c919a14c6f8670ee31c2f87124c4e8578e128c3043687112e2b4728df1b228c9f0d119a458648a90a216c3786914631c668890e124c2987093e37c37ca113a598599ae0af13620c3b8691662c4cd1be6d826ccd12231c548d114237c6b8669662b4a50d119a21c2d8db15e1dc418a513a35c2c8c70c92cc5691a1ca37c6388d1424a8608851423845188b10e2c44a8d711a36c6f86493a2b4a7)
(k 8 25 0x334708708e5132334d719206399a748c10d129c1d26692e1ac5e8750669d231c709022e4334990669d2498e52bc1322e46b8630ea578328891a24986f1ca2f456870952518324e511a334588630da3045090a0ce3044b8e13641ae748c11c21b21946b8731c2274a70e10ce0d42a8d719a4384689928c364bd1ca1ca35c5184b102274468630de31cad10a59826c5988312635ccd15a29c5e9b61c23946087299212629c51869166428a90570de3a4d916236c6691617a2e4588871521d44885c8cd22c324631ca35c418851b63a4df0394c92cc538c719a28c468469be36c2846b8c920c364638c92f49506099a3941ca5e8471d224c3382b0cd20c6d9662a41ca448db1723344b8930cd3a44188b2bc6c84a8831d22cc578db1ae6f93e0db2b4418931be3a4508990e911e20c1d887132134428bd1b62b4728e12cc142608df2bca5))

set_option maxHeartbeats 8000000 in
private theorem closed_61_1 : ClosedState 61 238 (0x400000000000002000000000000000, 0x1000000000000000a46a6a00000000000000000000000) :=
(br 85
(k 7 16 0x5e87518e35cdf1d20da4f8c10d71923944f88d162284478d11c2418608851422e43a89119235c728df1b25786c8c712a2c4708b91ae4c86f8e9294364728c70e50ca2344a9062947086494e35c6f96e0953645e8af0fe2144b871162394708d70d72e4a3)
closed_61_0)

set_option maxHeartbeats 8000000 in
private theorem closed_61_2 : ClosedState 61 238 (0x400000000000002000000000000000, 0x1000000000000000a46a6800000000000000000000000) :=
(br 93
(k 7 23 0x9905a104418cd0ad1ca31c4a94a304304b302c8993348d0831b62045888d1322cc910cd1fc5482dca11b62344886b0ee13a418df2bc344c90c7166234568af1b6538668c103e1847284b11a2442b8811921c42982d0c631c6892e095334638b30a6304528a91b62b4e904e99a2b4598c105220ca30e518e28c3b8711d22bc6f8a511a5585986f0ce23c498a90e237c6d8a512e4f8d9)
closed_61_1)

set_option maxHeartbeats 8000000 in
private theorem closed_61_3 : ClosedState 61 238 (0x400000000000002000000000000000, 0x1000000000000000a46a4800000000000000000000000) :=
(br 97
(k 7 23 0x1be1c24e84318e0b71be6396213a394950669661dc258b11362b4448c72a4384a31761c23946b8e636c37c588db19a31c8b0a72bc3946d8e12f4748748e51c228c4d8728c92bc6d891116408588e91923847295616e164268bd0e635c3a8db1661c43348b1563a435c6d8e92ec4089b15a478668c70762543888313a204548ab0ee2bc5e8e91ca52831c4a9be2b4498a91c236cb9)
closed_61_2)

set_option maxHeartbeats 8000000 in
private theorem closed_61_4 : ClosedState 61 238 (0x400000000000002000000000000000, 0x1000000000000000a4684800000000000000000000000) :=
(br 101
(k 8 23 0x1ae31c37cb90de264748d90b92ac156638c31dc408d10ab1be31c5c8d72941b22e4df23c2b4e10d11061844e84512236c468c31d23846c95e1b22e43b88711e36c6b8c31be294569360da15c728ad1061a47087495e36c6892e0e51a2364672dc2745288913231c688e11723a493057112264378a10ca20c6c88111e344528db16e35c4d8932c43945c8970661a4488e91c23645b8b122c294308b10be22c478b708624c688ad17a4f8284589ae37c4f88d12e244748af1a2364bb)
closed_61_3)

set_option maxHeartbeats 8000000 in
private theorem closed_61_5 : ClosedState 61 238 (0x400000000000002000000000000000, 0x1000000000000000a4484800000000000000000000000) :=
(br 105
(k 8 20 0xb3156304638558bb1664a82ace91ae2546d8bb1663248d0b311e31c4a8c31564385e8c31d22ec6594a15e1d4528d71962f43f93e18617a244831922cc6586093e5685588d0da3045e8af14236c970a11922245686f0aa2f4488c31021d25283a8a125c2b49f2a417c1584a95a32c8506d1562543b85f057214288c314a14a548c71be36c6691617a27c458db12e2ec658710d710223c618e92b431c8d1b249830cbd10a24c6b8488c12b42f497156518e5)
closed_61_4)

set_option maxHeartbeats 8000000 in
private theorem closed_61_6 : ClosedState 61 238 (0x200000000000002000000000000000, 0x100000000000000582311e08600000000000000000000) :=
(br 86
(k 7 27 0x35c4e86590a17c38c9511a19436470972134308570d61c63c8334671fc364468670be1dc358e117215c3f936244548991ba25c1965b8dd24c58807e0691619c3b98e19a31c7190618e618364b71c215c4983f15220c588c318e6288f)
(k 8 25 0x38c6a85b99618c6e8b90d51fc638990d91121fc3488713613a4787912632c3e8971aa31c2dcb90d92842d49935c32c32ccf10a25c3f88f18a1ae1f4468d91be374a10c524c1aa6589b1c64e86b89d1363646e9721963544488719e6396219e7084b8c514e364328851322e46e8c71c218cc30d506596e6c81d0fe37c4c8b112a2ac19cc71c22a4679220a730c558e11b22846787718a18a21ce311a1c6354950254cf32c6a8c718a5884c8d535c8306792a1cc3184a92e0da4d833c7096e1644b8831322847706c96e354ab0ab16e4786e98638ccd06a87d0de3745085d1ae65835cb1152638510ee3845586c8cf2d437c31cb105a1143287915226c3885d1563645a8dd2e404e87a159aa364658671361a45a87112e38c6f8c72dc1722c4539962ac678e33349f))

set_option maxHeartbeats 8000000 in
private theorem closed_61_7 : ClosedState 61 238 (0x200000000000002000000000000000, 0x100000000000000582311c08600000000000000000000) :=
(br 93
(k 6 19 0x364d711e1dc7186f196234548284548ad19a1596e33c33c6b8ad25c3542f8cb19e2c43e8990de2e4670d71aa3f86c8791c62e4a70cf27c354629be1721f4568d518a638dd)
closed_61_6)

set_option maxHeartbeats 8000000 in
private theorem closed_61_8 : ClosedState 61 238 (0x200000000000002000000000000000, 0x100000000000000482311c08600000000000000000000) :=
(br 116
(k 7 19 0xdd1ae08b1248f0a63345d867912254116588c31aa3345d8a921c2e4790cf19a3743f8bb25c31c668dd19e35c930530ee3746188912a2ec3747910e33ca70b514e1e4448dd27c16a3389d13e29c830cb1ae29c5c89f0f21dc9b15618e628ad)
closed_61_7)

set_option maxHeartbeats 8000000 in
private theorem closed_61_9 : ClosedState 61 238 (0x200000000000002000000000000000, 0x100000000000000482311c08400000000000000000000) :=
(br 81
(k 6 16 0x38c5c8e91c235c318718be27c3b85c8b114e1344d8991d2234708f2126364508e10c627c4c8b90e31be2d4b122c6e8459861ba30cad09f1c6668d5)
closed_61_8)

set_option maxHeartbeats 8000000 in
private theorem closed_61_10 : ClosedState 61 238 (0x200000000000002000000000000000, 0x100000000000000482311c08000000000000000000000) :=
(br 82
(k 6 19 0x1ae20c5a8e11aa1dc1ae2245c926518c310a3742e46195a2642349119a0d51be628b114e14c398dd2542dc3b8c31aa1c4488e131c244a90589ae354538a913a30c668dd2ec35ce9)
closed_61_9)

set_option maxHeartbeats 8000000 in
private theorem closed_61_11 : ClosedState 61 238 (0x200000000000002000000000000000, 0x100000000000000482311c00000000000000000000000) :=
(br 87
(k 7 20 0x1ae33c19e2145f31c708588d70c6174388dd18e3548b05d0e220c488990c62146e8d528c2c4559721ae3746a835c588be22c6e98e3f82e48b24c14635c3c98a31cb70cb1ae2644995a0922844388514618c6f8b71062647094a0a73149d06a98a5d837cb11c23746a8b718e18e5686a9764f8d9)
closed_61_10)

set_option maxHeartbeats 8000000 in
private theorem closed_61_12 : ClosedState 61 238 (0x200000000000002000000000000000, 0x100000000000000482311800000000000000000000000) :=
(br 94
(k 8 25 0x31c538628e62645486797612a318248ca0a719c7d12e0ce18c2e8ee3845c86289b1be2e4218631aa518708d91aa5784889b16225c578c70fa2ec5186f8da354930d50ca1444b8e10d2254398a327c3545d8a918a364539d20c51d23389d10e38c518d91760be364af12e3f83c86d10e18c6c8e30fa2a47089f17212a2e4a30ee1c44c84f95e13e639161be1a47085910a1f4718b90d528c4895612e2ec558d91c23142f8571262544c8771222bc7495a09f1c6658350d235422c7d11a3a42a45d8830ce3a44686b33c4c86295a2aca10e319e32c4884a9261c25086590a3a4b507198a384a5)
closed_61_11)

set_option maxHeartbeats 8000000 in
private theorem closed_61_13 : ClosedState 61 238 (0x200000000000002000000000000000, 0x100000000000000482311000000000000000000000000) :=
(br 95
(k 7 27 0x196588e119e3746f86e9862443886f0718ce4186591e19e668398831c61c49f0cf1e4558568a91221c46694218e33ce903c9623746697615a384668ab11e1c4718bb0de37c7f0668991522eccb1be2ac7494e14e30c568bb1d2374a30c31ba2a46f8e929416a29c3889f152658df0da38455822ccb2b4488a11463a4528518e91521cc7f2f433c5e85e99635c5283326c2f4708ab14230c6b8bb2bc2a44f8df1c6294618dd0f235c388911422b4b7)
closed_61_12)

set_option maxHeartbeats 8000000 in
private theorem closed_61_14 : ClosedState 61 238 (0x200000000000002000000000000000, 0x100000000000000482310000000000000000000000000) :=
(br 96
(k 7 23 0x3145889314a30c7086b8773343188312a2e42c4e31521d23146b94e126384718c314e3f8dd08f0f212c1385b11624c398e31ba30c5496e1421c44d86f0fa2d4478a90fe20c748a51ae2b46e8b12fc1623a4c51721f4528ad1ba1462b4771062fcaf0cf19a558428a11c224c5b8af1724f8678ab14e5e8df)
closed_61_13)

set_option maxHeartbeats 8000000 in
private theorem closed_61_15 : ClosedState 61 238 (0x100000000000002000000000000000, 0x100000000000000646092e18000000000000000000000) :=
(br 89
(k 7 25 0x6f3346289d09a184658631123442e93e2341546290e092478344cd2ac3348b0cd1b22544386d0c21342082919617c478c506a99a558fe0c5364a71c639c24c4582712a14c448630ee28c538831ae3543346b956364264870ab1fcc715a0b53644d8d10b535c66895146608e1)
(k 8 23 0x6998e558e70d505e08d24c559ce1e41ce638b9274a90c63846887389b146384c50cb12a3346c8d11ae28c7f039096174478a31ce144298e11a218e628d521c32c298e71a23346b91618a39c4789b0b20cd32c738d72e47093e0c513e334d30ee35ca504e972384519c61ce314718658e131c31c708a31f43346a8a325c12e14ccb1aa23c911ae13635c488e120c1fc498e127c38ca52d41963644a84d146344d31c2334718d70cb1ae5a9122b4096548731163143687f1a235c468698d71dc438d91360d115a6b8c518e22c668e127c38463956224c10c11062a45a8628cb27c35ca31aa39c2ac6b9a21c6528e129c1ce2944888f146354d70ee384498ad13a2a4698cd19638ca1))

set_option maxHeartbeats 8000000 in
private theorem closed_61_16 : ClosedState 61 238 (0x100000000000002000000000000000, 0x100000000000000646092618000000000000000000000) :=
(br 95
(k 7 24 0x126244d11c238c146688c71ce468650e618e3c831c4923c568334d12846a8699321c6448608d321c1a2668d318c14a698d50661d4718530a227c2a80f10e2b4c50a51ae3544c8d30d232c478d10c628c508cd1fc4d8638d529c3143c8811361b4698659322b4708b914e284a90ad0ee35c6a88f0d23447192e063982498a11ce264b3)
closed_61_15)

set_option maxHeartbeats 8000000 in
private theorem closed_61_17 : ClosedState 61 238 (0x100000000000002000000000000000, 0x100000000000000606092618000000000000000000000) :=
(br 114
(k 6 13 0x1f4538c52ac5a89932c2fc518a919a2b4609421962d46a891152498d91a215626c518c71c62645f9660cb2d4558c71423348b)
closed_61_16)

set_option maxHeartbeats 8000000 in
private theorem closed_61_18 : ClosedState 61 238 (0x100000000000002000000000000000, 0x100000000000000606092610000000000000000000000) :=
(br 87
(k 7 20 0xd50fe23c34c6598a26c7085a8d71aa26c3682909a4f8628431dc3344089911232c4f8e12cc34c668631ae24c24cb50ee4185f8cd3943948709d0a635c6994219a3945f86d1a6224148a11c222c43863926548728c7196384a715a0773846b8449062ac308a710e1f466870952284c105499a3945f8d31ae4b8d9)
closed_61_17)

set_option maxHeartbeats 8000000 in
private theorem closed_61_19 : ClosedState 61 238 (0x100000000000002000000000000000, 0x100000000000000606092410000000000000000000000) :=
(br 93
(k 7 24 0x6683349913e1746a8a70d51f42e44f18c4786689f112698e50d31ca5f8334991a623c4f8e52042044a8cd0e6194508410de2fc3687716622c5194a1aa55831c6a96a334698bf11e2ac34c5f94a3f86a8b52445683f9820de144448a70fe0fc5186d17e284568c12a42fc6a9a219a1f46587312a1e42884d14223c368530d32fc3b8a91a22b4334c11ca498508a914e32c728ad182364af)
closed_61_18)

set_option maxHeartbeats 8000000 in
private theorem closed_61_20 : ClosedState 61 238 (0x100000000000002000000000000000, 0x100000000000000606092010000000000000000000000) :=
(br 94
(k 6 23 0x4e89710217c4f87911628c629ca116344d91762b47384a8a50fa1ac518bb1b20942084d15620c3449b0ee24c468a91ca38cc106f14e294394cb11e28c6a8bb1ce38cb50c51b2578e1)
closed_61_19)

set_option maxHeartbeats 8000000 in
private theorem closed_61_21 : ClosedState 61 238 (0x100000000000002000000000000000, 0x100000000000000606090010000000000000000000000) :=
(br 97
(k 8 24 0x5495e3847187f0de35c6c8e70e515e1e47397a17a4786c8611c22647509718e2a47d0971ce354698c71521fc950638d5364738d71c22648d0e12d41564487d11a2a41c8a3132458ad07f0a225c2988111626c268ab14634c6c8538531f4468e10bd2bc2bc708d72d4c106a9b238c738d3284394698a115a29c0fe719822346b94a19620c508a518a38c708e71b22fcb30c50ae31c6b8639062842fcb315a166608e10c7204910e71a62b4728e311e244bb)
closed_61_20)

set_option maxHeartbeats 8000000 in
private theorem closed_61_22 : ClosedState 61 238 (0x100000000000002000000000000000, 0x100000000000000606080010000000000000000000000) :=
(br 100
(k 7 20 0x728e70bb2d42e86d13a23c2ec8113619a2ec6889b1c22047396620c3948708113a354738bd176578668e52ac5685988909e16c4e88d1c2334558bb30416a3e8ad16639c5188d11e354c30479ca334738d11562e4608d513a2ec910cd1ca2d43e871926264488bb1862b46892e13a30cd7)
closed_61_21)

set_option maxHeartbeats 8000000 in
private theorem closed_61_23 : ClosedState 61 238 (0x100000000000002000000000000000, 0x100000000000000606000010000000000000000000000) :=
(br 103
(k 7 22 0x6f1a22ec3246a8d12642ec9d0a615e3e86312a15e448c309312a2ec5f9522b45e8618a117e1a43e84d0fe0ec4e86310e3244f8d130424c738cd22c2845f9c60ee2fc8d0c314222c5794e1ce334c70d50d5234478c711627c354891ca6985685f11a254d7)
closed_61_22)

set_option maxHeartbeats 8000000 in
private theorem closed_61_24 : ClosedState 61 238 (0x100000000000002000000000000000, 0x100000000000000604000010000000000000000000000) :=
(br 109
(k 6 18 0x17e2e46589b1b234c678a91c22b4364bd0d318e20434c831221dc338931822b4438cb1c2628c90d315228c6789714e32495062982528b3)
closed_61_23)

set_option maxHeartbeats 8000000 in
private theorem closed_61_25 : ClosedState 61 238 (0x80000000000002000000000000000, 0x1000000000000007005d4108800000000000000000000) :=
(br 96
(k 7 22 0xe32b45a8e11ca2ac6e8990dd21c384728dd28c4f87294214a28c5089513e264bf0bf156204328dd13e39438ca314235830c3b87912a2144b9c627c4c8bf20c1c64a8dd17e284b70c71ca488d707192a35c4f8e10e32b4488a11a64e84c86993a2dc2b85d1162a44f87d1563945f8dd2ec18e718e516e2744889f14625c168ad1a6374384a9176498df)
(k 8 19 0xd31ba71897204478df1c21c634c5a9460ad38c6d8e52cc16a34ce31b64686d8831ae34c9d10e18e2046d8d31ae07d1a636cb52cc518e12443942944b87f14627c708e31ba35c6d96a234558bf264196728dd1b61ba638930d31ca568728e318e1563a8e10df18e498852cc4e86587514a36c4398654836cd31863847286d9460db2745596638c30c718c71e438c8313e15a3946f8e11a6548698489ca21c4f8430a22fc3989715238c992f41462544c9a638c5a8e117e35c6e8e5284152698d713228c718b510a21c728c71b60b71be5e9061be394bf06996a658729261be35c698db0df2f472966374bb))

set_option maxHeartbeats 8000000 in
private theorem closed_61_26 : ClosedState 61 238 (0x80000000000002000000000000000, 0x1000000000000007005d0108800000000000000000000) :=
(br 98
(k 7 25 0x1ca6595221c4c86b14a1d44f8bf1c215a3847f0e51be31c709161322a45e8bf18e3847904c8a932c4b84b0f22fc709221527184c8e510e27c708db2d4196548971323943c97635c2944c89d1c21042986312e394328a90d714a5d89111e37cc10df1361c65686f1c22d46590a1c22fc6b8e30419766094218632c4c8d71c6558384c723437c488cb10e174418bd07636c5d89f132384b3)
closed_61_25)

set_option maxHeartbeats 8000000 in
private theorem closed_61_27 : ClosedState 61 238 (0x80000000000002000000000000000, 0x1000000000000007005d0100800000000000000000000) :=
(br 87
(k 6 19 0xdb2b43e86b16a304152708db204394990e12ac384a30e12dc4e89f0c10f227c6e85d12e10c308a313a4189b0709522644889b10220c5185a8db2742e89f2cc6b8728dd2ec36cd3)
closed_61_26)

set_option maxHeartbeats 8000000 in
private theorem closed_61_28 : ClosedState 61 238 (0x80000000000002000000000000000, 0x1000000000000007005d0100000000000000000000000) :=
(br 83
(k 6 14 0xe30c3182374659ca35c1e4718dd1965d8df1b618638c374bb1961826295217e304718d718a498718bd1821c2498d728c374508bd1b638c6b8c52cc3046f8db11a35caf)
closed_61_27)

set_option maxHeartbeats 8000000 in
private theorem closed_61_29 : ClosedState 61 238 (0x80000000000002000000000000000, 0x1000000000000007005d0000000000000000000000000) :=
(br 92
(k 7 23 0x6f8538e33043747713e1c65f8810bb24c37c708bf07624c4e8fe1c22cca30c516627c6e96a1c62ec3c88d25c27c5989d2bc2cc8f04e89f37ccb1360e31665d8a334c34cdb0bb0fe18c6d8af1462fc4e8c11ba488718d32b438c698ad1b62bc4889b1965b838cd317627c658df25414e384df1a61a63f8ad0db2544d89913e38cbd)
closed_61_28)

set_option maxHeartbeats 8000000 in
private theorem closed_61_30 : ClosedState 61 238 (0x80000000000002000000000000000, 0x1000000000000007004d0000000000000000000000000) :=
(br 104
(k 7 20 0x5586b12a29c3787f17e234478db1ba384cb08118a2a4728990d62441ccab0ca274698851ae6081a45f8933048b0698831ae6094219631c6d89b1ca374598a1091234538bf2dc2cc528c107e18c6d88316e2ac3b8870fe0a51245b9362845394614634c4389913623c5f8cb1ba384b90b70fa0fa608631b62e4708bf18a264bd)
closed_61_29)

set_option maxHeartbeats 8000000 in
private theorem closed_61_31 : ClosedState 61 238 (0x80000000000002000000000000000, 0x1000000000000007004c0000000000000000000000000) :=
(br 100
(k 7 20 0x2fc46952658ad0729962b4498e11021a6598d122c2b46590a2f43945e88110a4b82cc499964886987197a1343a89111a2b4618930e529ca313611e5c8b706994626c394a70f22dcaf0479863844983b12e2bc4f8bd16e1523944f8af17e51827ca7152394a1132244698dd3043943988d17a22c578ad1363845c8a31a636cb5)
closed_61_30)

set_option maxHeartbeats 8000000 in
private theorem closed_61_32 : ClosedState 61 238 (0x80000000000002000000000000000, 0x100000000000000700480000000000000000000000000) :=
(br 102
(k 7 25 0x172658dd1862b45488f1a6186608c90d116e3045c88329c34c770a728418229cd11ca2a4328a11a65584c8d121c26c538c928c6f832ca915e1ac4f8a71463242d89b04f8ea3e8648ee174408b71be498508d116e254698ab15e4685c8c1146324910568b732c6198e2d46b8658b916a1dc488a111a31c578dd1ae5d8e3)
closed_61_31)

set_option maxHeartbeats 8000000 in
private theorem closed_61_33 : ClosedState 61 238 (0x80000000000002000000000000000, 0x100000000000000700400000000000000000000000000) :=
(br 103
(k 7 22 0x1422ace50de2fc5a8bd1ae38c1ca2f4ad34c1c4428e50fe3347186496a2fc5584c98635ca30cb22c1c66991a0b53242d88d11e35c458c51c634c9314e1462b44185d0ea29c4288d13a2d4558d310e3146b88b1865786597631c708df)
closed_61_32)

set_option maxHeartbeats 8000000 in
private theorem closed_61_34 : ClosedState 61 238 (0x40000000000002000000000000000, 0x100000000000000790558800400000000000000000000) :=
(br 101
(k 8 25 0x5b85f0a229c3c88f0710fa20c678db2743a8e30e32f42ac3c8b715a194378a717a1564e8db2a41b2618b50c636c478751ae2bc2f8551fc0be618af0661cc3f85914e3645e8630de1f46b89b11e38c9909111e314578ab0db20c3a85a93238c8905d0ea1bc448d713223c3e8c51c64a8678b516e21c488a91c64585486317a25c6b883112264538950bd38ca102f98622c4a8db1ae1ae398571c629c4488f16e49819e5a92235c3e8771b615a36c830ad2ac5b86b8cf254b30af16e38cbb)
(k 8 29 0x3046289d1520c41984309a12c428d90820d7304314df15a418628991be38c5b0a11263645692e19e2c4718df15436c628df19e4886f8e319e314730cf1b62b46b8fa18a37c6d8a916a4384184d0b61744e88113e21c228ad0fa29c6f8e318a5184d8a918237cab0a1152214284678fa1d44f89312a2446d96e1ae4586c95e19e37c7186796e14e37c718b728c35c8b15e59837cd70c52bc498b31463046e9760550c61fc6f89b16a6b8c50608a735c6294236cbd04c8df12233c6c8c510236cb506f8aa244438a91e437c9d15628c1326b8c51b62acad0ad1b62a4518ab12a33c6f0d91b638c548c529c38c4e89916a24c6f8cf2ec2f4628db1221344e8df10222c558951b24b8498d716a2cc6d87711233c568871024186d95e1b220c498651221bc578ad2dcc3))

set_option maxHeartbeats 8000000 in
private theorem closed_61_35 : ClosedState 61 238 (0x40000000000002000000000000000, 0x100000000000000790558800000000000000000000000) :=
(br 82
(k 6 23 0x12e2745799628cc30cb2ac4a86b8e31560e42b88f0fe5689f0ad16632cbb07114e1cc1c84f0c621c3f8b509223c4d88113e2ec5489515637cc10bb07199627cbd0ee2b457899284588dd)
closed_61_34)

set_option maxHeartbeats 8000000 in
private theorem closed_61_36 : ClosedState 61 238 (0x40000000000002000000000000000, 0x100000000000000790558000000000000000000000000) :=
(br 95
(k 6 13 0xdf0a92dc2cc7f14629c6190a1c62c46b8c324c57822c589c62a4538971025e8598c315e33c910e318a2445288b15e29c548bd28433c5086309a2ec718a515e2accb)
closed_61_35)

set_option maxHeartbeats 8000000 in
private theorem closed_61_37 : ClosedState 61 238 (0x40000000000002000000000000000, 0x100000000000000790550000000000000000000000000) :=
(br 99
(k 5 15 0x35c20c5689f19e38cc113a314558cb11e2fc304448910e22646d94a1ae588bd)
closed_61_36)

set_option maxHeartbeats 8000000 in
private theorem closed_61_38 : ClosedState 61 238 (0x40000000000002000000000000000, 0x100000000000000790150000000000000000000000000) :=
(br 106
(k 6 16 0x27c6c8578bf16e2c46c9422ac0e332ca11622ec5789d1b22d4870bf1221c46f8c71622044f8cf132364890bb1322c43f8d91564a8db0bb16236ca508714e1bc4e8a51be2f4488cf1322c4a9)
closed_61_37)

set_option maxHeartbeats 8000000 in
private theorem closed_61_39 : ClosedState 61 238 (0x40000000000002000000000000000, 0x100000000000000780150000000000000000000000000) :=
(br 112
(k 8 25 0xbf13e498d91b6314618628bf1aa51862982182354830db2c41f42a85318637c6d8a718a5b86d8bf2a41265b8c313a37c508db1aa4286b8db17a2dc428df1aa4086095a1322dc6f95e1b6528618c118a2b42bcb114a4486f8d717e2c44489d186364ab0bf1863145786196a1542acb114a17e6085f84d1be2146d9262b47f09716e2ac6a8910e62c4528d721c2fc5a8a917a3646d8c512e2648b0db16e16e3f86b92616e5f91e0b53045889d1be1b630cbd09d1dc37caf1521862bc7f15a28c458a5156364b3)
closed_61_38)

set_option maxHeartbeats 8000000 in
private theorem closed_61_40 : ClosedState 61 238 (0x40000000000002000000000000000, 0x100000000000000780140000000000000000000000000) :=
(br 100
(k 7 23 0xee364578d506a9c628ca712e0a13745f9be19e2741e89732c32c6f91e17e2a42b86514617c2a88513a3046c8b11c64983e8e325432c6f86510217e5186f93e17e3788f156458990bf1ba5d8254cb1c6294388af1be27c4189918233cb50558cf32c518bf1822ecb30b31762d4578bf12e0fc2a83d10228c6c97a1822846f86b0ea20c4e89914a3645a88738432c708b31c61f4608d91be0fa2547193a2ecc3)
closed_61_39)

set_option maxHeartbeats 8000000 in
private theorem closed_61_41 : ClosedState 61 238 (0x40000000000002000000000000000, 0x100000000000000780100000000000000000000000000) :=
(br 102
(k 7 19 0x9b2bca91ae15233c5b96627c384bf0e116c3845f8dd2244b8378a71e416e7087514a304c309f1ba33cc90709822746d8af15a35c224b10e12a43846d8fe27c14e60992498408a51aa4a82b4c319e3746b9320ea2ac4a8ad0fa2cc498c70d529c6b89911e658648871262c4448e11ba508e3)
closed_61_40)

set_option maxHeartbeats 8000000 in
private theorem closed_61_42 : ClosedState 61 238 (0x40000000000002000000000000000, 0x100000000000000780000000000000000000000000000) :=
(br 104
(k 7 22 0x41976364608b70bb1b2154af0d71764f85887f15e2a44793631c33c5b9221aa4386e8d51f4244c514627428c629c215e374538a915a2dc7091618e26c488af1c25986b8991c26686a9961c22cc6e8cb2942c45d89513e0a4328a919e1ac4089111629c6e8b314a384c9)
closed_61_41)

set_option maxHeartbeats 8000000 in
private theorem closed_61_43 : ClosedState 61 238 (0x20000000000002000000000000000, 0x1000000000000007c002a800000000000000000000000) :=
(br 93
(k 6 16 0x16e6c8df11629c6d8ad35c4e8c116a1ae37cd30d518236c628d713a2c4568c92e41726a8a31822c46d8b71922d4970c917a4f8dd)
(k 8 25 0x18a4289311e2843a8e11021ba1ba568871aa36c709b216e16c2dc4b11e1cc1aa698d90fc1d8ab0622345386c95a3843f8db2a4156234428871c21344789712a184c51a24586e8a51ae26c34c7d09a2347086f0b22b46793207d0b21ac3a89511a23c4188b1522644f8ab1c26c9621462dc6a8d70ad18a6c86c9521f41aa698b719e4a8a71621a6234568dd22c1a66c91e24c6d9660d5192374d32e4374364b70fe26c4b8a514e1262141d88913622c529922e42acd51b65a81ae5b8a30fa2a4398c511e3844c88d1aa2d42dc6a8b51c2418b10ea6c97a09514a26c698971b6498850c91b61e83144b96e28c6d9061c25e8751a219e294a10851b620c4783f0d22f45887521c2d47095a19234cd916612e24c3a8850b61bc168411322946894e14e5c9821aa35c6c8d10558b335cbd0bd16e3745488911a16c4d8cf1fc4782f4b721c2f48b0d125c344b10bd1aa34cb90d52d4df))

set_option maxHeartbeats 8000000 in
private theorem closed_61_44 : ClosedState 61 238 (0x20000000000002000000000000000, 0x1000000000000007c002a000000000000000000000000) :=
(br 95
(k 6 17 0x648b714e1ac598b924c314a10608b719e3744f9260b5304a11ae2e42dc5c8fe22cd305c8d7284bb15614a126698a71ae3245d8891062aca317a0b912a2d4518b72f4df)
closed_61_43)

set_option maxHeartbeats 8000000 in
private theorem closed_61_45 : ClosedState 61 238 (0x20000000000002000000000000000, 0x1000000000000007c0028000000000000000000000000) :=
(br 97
(k 7 21 0x3743b84b12633c6b9be1be608608f21be3245c9361be29c678b11925486f9661be3046785d0d22c4870a719e35c4e8fe1822d46d8d52dc5f8248348d50ea264b5083274428ab0c62a42e8b90559be2ec7f0fa26cbd14a224708c5)
closed_61_44)

set_option maxHeartbeats 8000000 in
private theorem closed_61_46 : ClosedState 61 238 (0x20000000000002000000000000000, 0x1000000000000007c0020000000000000000000000000) :=
(br 99
(k 6 19 0x6b9263646f8b710e0a5172498d927c5485c90a2b435c498d92345e836cb91a61a64f86b8de23c538ad20c678b50b52ec172498bd1be2ecbf0db1ae618e1)
closed_61_45)

set_option maxHeartbeats 8000000 in
private theorem closed_61_47 : ClosedState 61 238 (0x20000000000002000000000000000, 0x1000000000000007c0000000000000000000000000000) :=
(br 101
(k 7 19 0x5f8931321dc5c8c51122b46d8b118633c3545282d11a29c5889518623c678df0df2e46d9521be2a437cb911e30c5f8c91fc34c6a8d918a23c3c8cf18619e548ad1b64582a4419be5e84a88f14e2b45f8df17a374bb0b717e2f4218730d21c42e86b1522ec5681764c9722944f91636c3b8a71a2364c7)
closed_61_46)

set_option maxHeartbeats 8000000 in
private theorem closed_61_48 : ClosedState 61 238 (0x10000000000002000000000000000, 0x1000000000000007e0007580000000000000000000000) :=
(br 90
(k 4 12 0x13e6f8cd15a34c6c86c8a735c468ab0cd2c46e8db)
(k 8 25 0x13a688cd11e14c3446d88d1421be4d8ee19a458dd2bc6486f8508931a24b8324cf1260d4770fa0c937c9b1ba548d90db06799a34c268891ba2fcaf0d122c34c458bf1fc6c8c911e1923746b936568578ad1921746588f1ba35c2f90e0dd2bc168471ae2b4478bf1b24f86684695e2a4498c91be1142b8d71b236c830bf1b25186f86d95e35c3346595a284a50458db1522241e87f10228c348d71b25783a8570e622c3e87f11e204518d72b40d6678970d21f4498891ba35c9b14a27c3346f97e538509aa0d732c6a87d1462fc3882fcdf2241966890e27c538ad1920a914222c4189f11a25ccf1be6c8dd2ac3346e863146174498db0a11462ac850cf15628ca71ae36435c5f95a07915e67906294b10c90a51ba5489d0aa14a3c85d0df13c6786f8bf354152698df20c5583c8c915a6c86f9620d534c6c8db1ba194248b121c34c6f8bf1aa5186f8d91462c46e8c929cb3))

set_option maxHeartbeats 8000000 in
private theorem closed_61_49 : ClosedState 61 238 (0x10000000000002000000000000000, 0x1000000000000007e0007500000000000000000000000) :=
(br 91
(k 6 22 0x214658d311e1bc6a8d716a2843886d95e11e2a46d14a28c4f8910df2c42a42e86b1462bc668710ae2d45888f1aa4986f8db0f2294478d50565986f8a50ce2cc518dd1aa4d833cdf19a5582a4d31be2d4668ab14a35497)
closed_61_48)

set_option maxHeartbeats 8000000 in
private theorem closed_61_50 : ClosedState 61 238 (0x10000000000002000000000000000, 0x1000000000000007e0007400000000000000000000000) :=
(br 92
(k 6 21 0x29c2c96228c8b1522ac598cb0ce14e418b71926f8558db15a354d90d926c4985f8d71a24b86c8db2d44c8dd)
closed_61_49)

set_option maxHeartbeats 8000000 in
private theorem closed_61_51 : ClosedState 61 238 (0x10000000000002000000000000000, 0x1000000000000007e0007000000000000000000000000) :=
(br 94
(k 7 20 0x1661662fc538ab0a720cdf1b60df29c368771262746486f89d2aca905b8ab0aa1c4df21c37ca515a26c16e6985c9be21c36ca515620caf0df0f23444e8871222a4730b916e2b46889d25c34cd90449a63649f05f8df14a2cc2e8c924c4b89d1b22ac6d96a0ab0de15c3b8b50d6164489be36cb1)
closed_61_50)

set_option maxHeartbeats 8000000 in
private theorem closed_61_52 : ClosedState 61 238 (0x10000000000002000000000000000, 0x1000000000000007e0006000000000000000000000000) :=
(br 96
(k 6 22 0x19e154388c91a624c3a8b50931361d49f09f28c2fcab04599e4b8b70851262bc55889102668dd0ad17e3245b8dd2a4418a51662e45e8df)
closed_61_51)

set_option maxHeartbeats 8000000 in
private theorem closed_61_53 : ClosedState 61 238 (0x10000000000002000000000000000, 0x1000000000000007e0004000000000000000000000000) :=
(br 97
(k 6 13 0x6a9b234c568698cd1b236caf0d72e45a835ccb15a3f86a94619a2f4c10db0ee28c5a8bf2c42b4b70679b22dc648ad17e36cb3)
closed_61_52)

set_option maxHeartbeats 8000000 in
private theorem closed_61_54 : ClosedState 61 238 (0x10000000000002000000000000000, 0x1000000000000007e0000000000000000000000000000) :=
(br 98
(k 6 20 0x33c931ae2044f85d13a2b4388b514625c4c84096620c528b90cb14e0d43787f0f2244568451662f4368891aa1ae4f8c1364688dd)
closed_61_53)

set_option maxHeartbeats 8000000 in
private theorem closed_61_55 : ClosedState 61 238 (0x8000000000002000000000000000, 0x1000000000000007f220ca20400000000000000000000) :=
(br 94
(k 7 26 0x1160a2214348411b21fc368752ac6a832cab20c3248f0b91221a4648d125c35c4e8de2a43246886b0ea2345496e33c364af0d717239817c9d1163546c8d70ca164578cf0ea6186b8c31dc254678d51a2498688691523545c85c9561cc24cc328419230c548832e4678d528c19e2accb186354b50d114e2bc448b5152354b1)
(k 8 25 0xdd0f2204498a10362342889119a21c1a21043888d1aa2846e88f3244388b1ae19e3746a93e09f324a31b2578334548d732c6a9561fc0a73446b8f24a8374d10d61f4458d91ae2ac3f82346b9a2508a90509a2324a70d727c4e8952dc14232cd90cd2a4c304a99623c358490b206e8cd1d4671aa4d86590e324408648d52742ac668c910e5489709523412e6e9860ea3547710a0cb1cc1284b0b225c4786b0d526c3b88d1b25784a86595215c6c8368d527c3e8364cb1a2354ab29c21c688a712e3346a9462dc2dc5187311619c2b88506a1dc408951aa2ac892c41965489f0ab29c5189d16e35c19a6592a24c5096a05b9a23548b102144358344b11023346a9460d528ca10d51424f8588d52ac1e42283f0a2224344b710e2742ac850cd17c468e60d52ac8f0c91626586c8a110a234478a916e32c648fe0d53445885f13a234518b7254354649862d4b9))

set_option maxHeartbeats 8000000 in
private theorem closed_61_56 : ClosedState 61 238 (0x8000000000002000000000000000, 0x1000000000000007f2208a20400000000000000000000) :=
(br 98
(k 6 17 0xdd2a46c8d70af28435c8f0d11964e865054986344870d927c4586784b1ba5b86a94614225c328591aa27c6e8b72e42e4659621725a85c8a316223c4d89719e3547f)
closed_61_55)

set_option maxHeartbeats 8000000 in
private theorem closed_61_57 : ClosedState 61 238 (0x8000000000002000000000000000, 0x1000000000000007f2200a20400000000000000000000) :=
(br 99
(k 5 11 0x18a2f4670538d72ac5b8c53444e85b8c32e43448f16a1a21bc6c88d186354b1)
closed_61_56)

set_option maxHeartbeats 8000000 in
private theorem closed_61_58 : ClosedState 61 238 (0x8000000000002000000000000000, 0x1000000000000007f2200a20000000000000000000000) :=
(br 82
(k 6 16 0x1e4228d70d724c5a8c710625c4e82a49f1ba6487f0649965c8d516e2ac0c908a6591218c4b8af0661dc348a316e31cbd)
closed_61_57)

set_option maxHeartbeats 8000000 in
private theorem closed_61_59 : ClosedState 61 238 (0x8000000000002000000000000000, 0x1000000000000007f2200a00000000000000000000000) :=
(br 89
(k 7 18 0x6c8678d5334458d718a18a1725e885152294668cf1ae4886e8c717a31453833156224678612dc1ae6186a9561d42586f11232c6e8a516e1725e8af2843146a8dd26c354678a928c1b42b8d511229c548a314a2dc30cdd136314b10d518a20c498cb05e1965385313a1ba558d70d72bc364a316a33c9f)
closed_61_58)

set_option maxHeartbeats 8000000 in
private theorem closed_61_60 : ClosedState 61 238 (0x8000000000002000000000000000, 0x1000000000000007f2200800000000000000000000000) :=
(br 93
(k 6 21 0x11e224678873446586b98a18a35c8312a19e5b82a46786f344619561563546494a31c344b10d51920fc528c51422acb90529922ac6a8c527c2546b86a89522c284af29c354588b918a5986a8bd1ae24c528b12d4518dd)
closed_61_59)

set_option maxHeartbeats 8000000 in
private theorem closed_61_61 : ClosedState 61 238 (0x8000000000002000000000000000, 0x1000000000000007f2000800000000000000000000000) :=
(br 105
(k 7 17 0x911420cc3446e8cf23435c8f0af21c4a87919a1a2324678dd1ae518d505d8af0ce1ac5c97a1f4618cd1ba354679561960cc4788d1023345b8c91ba528558cd14235c5b8dd0cd33cb30c519e32c649361a22bc5d88719233c35c649462ac9f)
closed_61_60)

set_option maxHeartbeats 8000000 in
private theorem closed_61_62 : ClosedState 61 238 (0x8000000000002000000000000000, 0x1000000000000007f0000800000000000000000000000) :=
(br 109
(k 6 20 0x186548a313a33c5b8d50c52c41a2648d92bc5282c43486517626c4385f3246a89305a0ec518cf1a220c638b729c32c6a8770da34c4287d0522944e8bb19e2bcb3)
closed_61_61)

set_option maxHeartbeats 8000000 in
private theorem closed_61_63 : ClosedState 61 238 (0x8000000000002000000000000000, 0x1000000000000007f0000000000000000000000000000) :=
(br 95
(k 7 20 0x18a3542545e8cb0be2446196234c4d83145f0921d46b8bd19634ca50114af1243a85f1062f46195218a344b70c52d4354688af15225c698450c32dc2eca516a5c8cd0d119235c61873176354a30b91a226c518b519a35cc70b712a2a4688b90d528c294bb18e538448330a630c088830ea32c398a519a31c35463946172538b71ae5586a8891562dc5e88d14634c6689318e35cb3)
closed_61_62)

set_option maxHeartbeats 8000000 in
private theorem closed_61_64 : ClosedState 61 238 (0x2000000000000000, 0x1000000000000007f0000000000000000000000000000) :=
(br 111
closed_61_63
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed_61 : ClosedState 61 238 (0x2000000000000000, 0x100000000000000000000000000000000000000000000) :=
(br 118
(br 115
(k 7 29 0x9b18625c478992b4658830ee21c498e318e2dc688cd1b60234b318e6995a54838c6d95a3344d88316e344a317229c6a8354a311631c618b714a20c5395e1a6558bf0a12ec6e8c50d314e2ec4f8850bb244638d11ba28c578ab0ab1422ec688a32642ec518a7192134688ab20c27c638d1294628629021463745295a2e4c1)
(br 113
(k 7 23 0xd317227c408891063744a8c90699425486e9761762a48b0d326437c8518e2b4324698a527414a2844e88715225cdf2c4688db05091a25c358991b633c5d8c91a229c5b89b052942418b11be6084389b28c37c4d8a318e324bd)
(br 110
(k 7 28 0xa1156264c10a61dc648648cf244364b90d719233c8918a14240850877136324629523445f8608c708a12c1b8cf1462cc628d121434c6c8c725c2146c93e1922e4598bf12e17e5486c93e458698d923c34c6c8c714635c5992612627c4b88f1063a4224c91b22fcaf1620ae1b4688a90c1112638a712633c6288313e2fc6b8b12dc2bcc314a11e2b45c8b318a708d5)
(br 106
(k 8 29 0xaf13a508d11ca0ec3589b1961b4638db0b316e1846391a14232c950af14231ca50e51a237cab0e51d23346d8df1923f82cc6d81a4c84089318626c658d11b65c84d8b919631cd906d9be3a4728d919a4581acb31261cc468d11d231c448509862942949b0de18e4087497219a4595219a1943348715226cb10d91d222c3787499210c448728e92ac4d8810c92c44c8df1b61562bcb924419a748cb1b21d25c8ab1ca344970db13a24c728c71a21a2458a906f9863446d92a1b62acb112e32c6c90a19a2045888f10e1c4498a51b62fc728d910625c1b21596e32c5493e31430ccf)
(br 103
(k 8 26 0x2cc4b8930b33245d88b0d63946b8569b61ae7485b8771d2314508d723435c648c11b63a48912a1661a4509321c24182b4d31ae5e86b94e28c3244b8db1822f43887708e20c348e11b24f8cb0c91a635c6295607334c728e12fc0a21ac3692e2145b89518e3945587293e2fc31c8314629c6b8e119636c9b0cb0c216c4184112a23c168730d21b4458d70c9274324c10d9234538991d228c638db17e17e2ccd321c31c34c5d9d217a5188711e2cc3588b15629c6b8cb1ca384c3)
(br 98
(k 7 21 0x384578d10d1162284708ca37c6b88f0bd15c3847285114623c6b9320df1525288f15e344709260d33045b8a32241be394651125f8699d2152294318c117e14c749020bf37c728d325415c568db1122fc5488f102304708e92cc34c5f8851122bc6b8951322cc708b116e32c8d02b08a32c2f8bd0fe3945f8851622ccab0579ca304a70e91ae36cb9)
(br 95
(k 8 25 0x9b3a46f8d13347286f95210231cb11c21be3a4499720a92945c8e20e91cca70db1622a4658c71a63946892e1d2154334d10e234c348e116229c6190e1c236c618d119a2a48b0cd162394638951a25d86f99218e32c6d8c9162394538bb20c0b9334709d21a2658d3152214649321c221c2a8c70b61c41e8831a2264468bb1923a4ab0e115221c55895132324b30cb27c264468e90cd2042a89510a2a43789b1861cc698e116627c2e4971563945d94614230c398c71d236c7095a0cd1923287310e29c558ad1a232cb7)
closed_61_5)))))))
(br 117
(br 115
(k 8 28 0x29c388d30fe4a88718a0d23046993a2bc35c4e8cf17637c6994217a3545d84b12e2ac4a8c50ee34ca918615e36c5d8a70e62a46191a13a2ec6b8cf1b64c86f8d518a234548c31a652834cc11aa314850d31a2304208271be18c6d8bb13e30c428d71aa5181fc490be2845788f11a37c6289f2e437c5d8d513a18c4a8470ee23c6b8c515234c5c8cf244638518d314223c6089d1ae568688db14637c638cf0a23549305397a35c578db1be31c5f89f14a07928cb905f2b49b0478d733c608a918e3145c8931b65a86f8c31b634c6396e11e35c438991162d4678ad1862fc698c732c2e43e8c3136264678b50ba24c468d118235ccd06b11623c4989513e354438c116a32c5f8b719a2a4c9)
(br 109
(k 8 25 0x2146f8911762485f12a29c2bc4297231c5482bce91825e84a8bd1762a46e89b19210c609621be1e46088f15e33c698dd1ae498ad14a2742f46b8c91721bc478a913a2b4698dd0d714a6389f0ad2fc324df22c1242fc8b0af21c4c8cf1ae3449706789b11a20c4897a35c608270de1046f8b10b125c4389f06b892428a515a374a303a4a72f4d90bb1a227c678690fe2c4cd09315e29c5185910e34c6f8d9172618294b915a30c388731462244387f0b633c5385309a1a45f8a912e34c638bb1be364b7)
(br 105
(k 7 20 0x7190a1a2324af19618e3546e8a92dc1a2578851523045b8dd15a32c890719964587489916e508e10e91aa2dc3b8c11c23447186b91e2bc5692617e18a20ca30d232c6a8a912226c2fca511631c4c8c11c2324bd0bd15e20c4787715621c608a312a184688e31ae324748bf27c1fc708a917e618418bd17e384cf)
(br 100
(k 7 26 0x4a93a364668e12dc27cb90d92b435cb118220c5286c9462bc5f85b91a37c37c4f86516a2dc708d919a458718951b25585f8cd13e15a588df25c7489904b9962ac578df1d22fc6c97a17a1bc388971261cc468591061544a8ab16a364488991622fc528d52a42345b8ab1aa3a4bb0df132114448590e612c3288b17e2544f86f8d524c2fca91362945688d1c63a4d1)
(br 104
(k 7 27 0x1c61a41d8851162a4358c10b210a38c678c11465385e8e21323548305d90e1ac3b86f11a20c4c8cf244304518e319e3f84187d11218caf05d9422bc2e88b0ee38c6091e15e2f42e93617a3a4719262e46c85c95a37412a29c4e8e91362bc0687705e18c488a110a5e93e19e38c4f98e17a2a4468a113a23c6e8e929438ccd0cd13226c2f87d0e21443785d14a23c1c8c719e374bf)
closed_61_14)))))
(br 116
(br 88
(k 7 26 0x1ae1f4374a905f1ba18c268db234364ad0d712e2a45597a2fc4f85e8d717e4c84d8a924c3642989932c2a4678e512e36c4a8ad1ba2fc7f0c710e32c5798a1222fc6b96615617c3f89d0c623c4b8ad17a4586b8dd0dd2cc568bd1322fc6288f30c394e30d918231431c8711628c35c9d13e3546d8e31ca5a8498e5324394d10e51b22cc418531862b46586917e508728c51ae5284d89918a36c718c917e14cb90c515a2f43189d1ba294e1)
(br 110
(k 7 25 0xc3364728cf0af17e5185b1221b24c8cd0619b233c8d08d13230c669663843045f8b33142bc198a31c232c668e519e3247f0e51b2304870e515e2644a8a31c23246b8b32ac29c6c92e1ca528a90c3112154708a5192394678cd152458598e514e384b50cd1523145f97219a3645385312e22c6b8a30a12d4568e127c2a46b8c91666d8d5)
closed_61_24))
(br 115
(br 106
(k 7 31 0xaa698df09b16e2ac9110e1a652832cbb18a1e82f89f2142e42886b0d221c3781515632c2449514a2145b86d87a1be328fe22c5386990233c2f4e11421a64e85d8df1c22cc538cf24c6e85c8812bc1965d87315623c5088714e2044c83387510e598698cb2546e95235c29c3e86b0ee204698650f221c6f88f1ae33c5099a19a648d1)
closed_61_33)
(br 114
closed_61_42
(br 113
closed_61_47
(br 112
closed_61_54
closed_61_64)))))))
end Case61
namespace Case62
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 62 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 62 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 62 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 62 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 62 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_62_0 : ClosedState 62 238 (0x400000000000004000000000000000, 0x80000000000000068465100000000000000000000000) :=
(br 89
(k 6 28 0xea20433c8b0aa19e228330d219e2188f1462745e8c712a6c8e71ae1b239cbb0569b27088d13e29c33c6b94a2246e84d8e130c558db)
(k 8 25 0x16e3a4709b20e931c6c86c96e1865f8cf12e4286c8c724c31c6c86797e384ad0708dd1d26c86e9763448d08519e488a70e10679522dcd914e17e5d8678c72b46b93227c1ba638d92bc3842a44789f1d22b4678e13646b91215232424c5d8a9132568649220cf27c3789313242826cc7224d30569a62fc6e8c31767385d8930bb25c13a6c96e29c708dd05d8cf364374d32a411a3744c9b234c871a239c364af18635ca1007a519a2638d3142384ab06c96e12a0b44088f11227c238ab1ae344619d217e30c6b8cf18e39c2ec991123442395a384a506e9b21ae2fc7098e18e3648d0c71b23247085f2b4438439a60c7364429221a623c9f0dd1a235c699320b71262ecc739c34c8906994a21c618d71c239c448dd2843a44c8dd1c239c4795618e2ac6e94e5885187113e1b234c9b1a216e33c639221a6558a10d31b2588638630e224c198b71ae2c4688e92b4708c314e5e8db))

set_option maxHeartbeats 8000000 in
private theorem closed_62_1 : ClosedState 62 238 (0x400000000000004000000000000000, 0x80000000000000068464100000000000000000000000) :=
(br 96
(k 8 22 0xa31ba1924e8648bd2a43a8e10c92ec468d1156156418db0e119e28c3a8c712220c6c88d15636cb708f1a22143b9321a61dc1924d99e16e5e8db1161a6324ab077264689420dd2ac2d8750e925c408bd1220853245b9363446388d10628c6c95e1a633c748d10d12647089d11e0ae26c378e108222c688d92b46394a14620c558771b619e36c5489d1ba2f4208771565086c95e14631cad21c2445d8d314a23c2ec639061ba1643b90e2b4649ce1c22dc648dd10e39c4c87394a2f4b10dd0ab1063a8cf0cf2dc4d8711763a44586990a1ba25c458830e21e4438cf2842647388718e578699625386489110631c4b8ab1b62b4468891c229cb3)
closed_62_0)

set_option maxHeartbeats 8000000 in
private theorem closed_62_2 : ClosedState 62 238 (0x400000000000004000000000000000, 0x80000000000000068444100000000000000000000000) :=
(br 101
(k 7 20 0x2b4738d111e17634c568cf1464c8479620e13646993a2543648d1560bb39c708cf12e344558b111a26c4598218257825c439a61bc138470ce3a43a89516e33c6b8e128434c608d71622b44991218225c25cad0b7284448cf24413a708ab15e35c7396605295a1b4338ab1426987104e11c438951662dc688e11d25e8db)
closed_62_1)

set_option maxHeartbeats 8000000 in
private theorem closed_62_3 : ClosedState 62 238 (0x400000000000004000000000000000, 0x80000000000000068444000000000000000000000000) :=
(br 92
(k 7 31 0x678a51a23a4d90c218c4486f1ba23c638a30e90c73642a88f196498688e11cc364bd1220bf3649f0e126409732c679b231c3991a1c2304a707512227c679661b2578708bf1a22445e86f2543646e87719650870891146374b10d11c22ccd70d12ac21cdb0e11ba618c9)
closed_62_2)

set_option maxHeartbeats 8000000 in
private theorem closed_62_4 : ClosedState 62 238 (0x400000000000004000000000000000, 0x80000000000000068440000000000000000000000000) :=
(br 98
(k 6 18 0x12e324568851b6244348d71ba6982286d17615e4883b0b2204428b10791d2528518bb264708b714e1ba599820dd3046995219636cb9)
closed_62_3)

set_option maxHeartbeats 8000000 in
private theorem closed_62_5 : ClosedState 62 238 (0x400000000000004000000000000000, 0x80000000000000068400000000000000000000000000) :=
(br 102
(k 8 28 0xa33144d8710e11d22ecc719235c3146d85d06a17c398a31c22dc328d723c39c28c9909635c4785497a1a4648630de3645b8519223842dcdb22434c388571b23a46d89b12a428638d113217628c638e723c31c832c439c688e10f235c6d8a91061a2588d31b24e828c4d98235c4a8d90be31c688698db2747090e0d931c2f89b1d22346984d0af18e3647091218e5e8c51b64983a4af1b61d25b86d0db1e44e87118e234438930db314688d725c11e4d89117625c588db1062546893e0bb23c4385913e1465b89d12a31c7094e1d22144c88708e20c3385d94e2746884b8852bc548951c23646b8b10e65086b8990b124c538a11923a46c97206911a26cc113e254182158932dc4185e89f244638d90c12a45082dc69274b30b11c21662745d8e12dc488a117a1c4c3)
closed_62_4)

set_option maxHeartbeats 8000000 in
private theorem closed_62_6 : ClosedState 62 238 (0x400000000000004000000000000000, 0x80000000000000068000000000000000000000000000) :=
(br 106
(k 7 23 0x1b2344608ab0b60f231c568a11564d83c8c71a2274730bf1564587489d192538b90b91a23a4970b71423446491a0da264638cf0d22945c89d2cc618db12a39c18636c468c91722c4a112e2044c8771ce3a4cd0dd1ce334748811b61b231cb115a3444c8b919e4882944d8cd1666c8e727c3746089111e3245989f12a39c688c31b618236c5899a4284e89511a2b45899616e2ccc5)
closed_62_5)

set_option maxHeartbeats 8000000 in
private theorem closed_62_7 : ClosedState 62 238 (0x200000000000004000000000000000, 0x800000000000004302b1d41000000000000000000000) :=
(br 82
(k 6 20 0x15e254d71b631c22c639be1141b239cc523c2986f132354314a70db2cc6e8568dd132354538b330c354850c71ce314348d91ba3544a9a21be4e85389313a14c588d11b635ce9)
(k 8 21 0x2ec6389b1b6738ce1aa37c638f22bc344598dd1aa5186d9ae1b61762bcd11461b47b13e0cd264334d51ae1b44f90a0d515629c791ba2bc6d8c71a24a829c4086f15624c6e8d71366a8df0499aa37c378811ce618448c314e2ccc527437c518d7126354334c50a321c3d8738c531c28c368db1be35c850df1320d46d84b2542cc4e8a31ae4f9621a23746b8e71b66c8354751ae36c688671b227c374b119a458628bb12a16c578970cd264428c71b611e4e8638d52c46b9d20cd35c6f85f1ba34435c589aa1623a46d8d72142c44585f15e3446b93e0df1ba5995605d9be588d51a27386b86b9620ce73897176194c72842bc4885b1762146c8e718e36c2ec618c511e2bc354e72046f85d8c318e1ce6d85b1be364b10748db174738891aa1cc258d7264ad))

set_option maxHeartbeats 8000000 in
private theorem closed_62_8 : ClosedState 62 238 (0x200000000000004000000000000000, 0x800000000000004302b1d01000000000000000000000) :=
(br 90
(k 6 14 0x931b210e35c7493a1265386c89d13627c6e8df2c4488628d118e7386890a19a3446e8ab1664a8354b30de1c4368951622b46e8d728437c6a8e91ae528db)
closed_62_7)

set_option maxHeartbeats 8000000 in
private theorem closed_62_9 : ClosedState 62 238 (0x200000000000004000000000000000, 0x800000000000004302b1d00000000000000000000000) :=
(br 84
(k 4 10 0xdb0dd36455830cdf39c4f8ad1422446b8c7)
closed_62_8)

set_option maxHeartbeats 8000000 in
private theorem closed_62_10 : ClosedState 62 238 (0x200000000000004000000000000000, 0x800000000000004302b1c00000000000000000000000) :=
(br 92
(k 6 18 0x35c5388515628c6686c8da1bc4c8df0c518637c6e98e28435c970d91b65a86c8cd17630c378ab1be2bc5089727c13e6b8df15614c950d72a4234d1)
closed_62_9)

set_option maxHeartbeats 8000000 in
private theorem closed_62_11 : ClosedState 62 238 (0x200000000000004000000000000000, 0x800000000000004302b1800000000000000000000000) :=
(br 94
(k 8 29 0xb325c3f8dd0d636c4d8ce1ba344af0cd1ba39ca70d11aa3644d93e1b22cc668c51024586a8d124c29c738631b222c3346e8d9234328f21b4438748c51aa3347386a8f25886889f0e23545586d1ce3d8688e71cc344578dd0d53646d8b10e6428738d51b236c379221d225c538d919a3549906a9562444b8811b236c738388f21b64c95a0d2638458db1d21bc3549f0f6244354ad0d51b6588c7284374354ab0f631c188b11b239c6d8e92d42cc5787b18e214748a70e92d4a50af12e31c5389f0ca344528c51b25c86d8bb1ce31ca9)
closed_62_10)

set_option maxHeartbeats 8000000 in
private theorem closed_62_12 : ClosedState 62 238 (0x200000000000004000000000000000, 0x80000000000000430231800000000000000000000000) :=
(br 103
(k 6 15 0x35c5887f186334e90619d228c9913a0d73a4a916a1d26f8579a213a1b42f86893e28c3c8810e72c4458a91b22648f0df146334ab09d19a2c45488f15631c9b)
closed_62_11)

set_option maxHeartbeats 8000000 in
private theorem closed_62_13 : ClosedState 62 238 (0x200000000000004000000000000000, 0x80000000000000430231000000000000000000000000) :=
(br 95
(k 7 18 0x2c47484e99e2ac688688df15a2045489b2947383647114a2bc408470e627c588ab1162b46397a15a37c638a9116344678bd2d42a45a8c31161cc438ab11e2cc638d13742c4318470f2274638b30e639c678d71521be5a89f25428c3887f10e244558bb13a2c45a8c71be39ca7)
closed_62_12)

set_option maxHeartbeats 8000000 in
private theorem closed_62_14 : ClosedState 62 238 (0x200000000000004000000000000000, 0x80000000000000430230000000000000000000000000) :=
(br 96
(k 7 20 0x598cf0db19e438750cf28c33c6e8d51665386e8db1ec1b65e9321aa618628b31a236c6e90a0be29c5995e1863446d8cf11a478538c51aa528598c51d2344678db2d42bc619ce0e71524386f19e3a45794211e2f43f8871ce568668cf1d236c3597215e12c4e8a10a12d4738ad1665f8df)
closed_62_13)

set_option maxHeartbeats 8000000 in
private theorem closed_62_15 : ClosedState 62 238 (0x200000000000004000000000000000, 0x80000000000000430210000000000000000000000000) :=
(br 101
(k 8 28 0x1aa39c668dd1be28c1626789519a3746a8d92d45d833cb11e42ec3c90e0bb1ba589121be1d25a86b0e6224668bb14e4e82346f9622d41c86a93a1cc478d90e23346e96619a2d46f87513a3744389719e5084a8410d614c408d512e2ec3c82b08a1d21485d0c22445a85899e0de2ec2c90e1164d87b2f43745e8a30e227c228bb0e92742d46e91e37c7397e1162744a8a70062843789f17626c3c86b0b52f4598911ae5482a45e86b19e254790a72749904f895132588d92bc2fc398bd082334318550870c64c8e71122a426c548f22bc5088d1be2ccc102f40d1462bc6691635c5d899182114548b51ce5682c4950ea14c4b86691612e5e8ad146364498b5112304b9)
closed_62_14)

set_option maxHeartbeats 8000000 in
private theorem closed_62_16 : ClosedState 62 238 (0x100000000000004000000000000000, 0x80000000000000644051300000000000000000000000) :=
(br 108
(k 7 21 0xd316e36c658be10634c6a88a0b22d45887b0c226c314811aa36c9f0d52843549109d18a2d46a89711e4484e8d512e23c4a8db18a2f4488f21aa6386b8570e236c508910ee194638b11524686b8d31962c46a8c518e4c8638b71462644b8db24c31cad08116a688e7)
(k 8 25 0x29c4786a88f0d2468710962c42c4568e318a4589d0a71d4354538ad09a448738c31062144e8b10ea314358bf1ae548db0629621d45f88d1262a42687114e5584e8af08636c6293215239c970cf152314558c32dc39c4e87111a16c558991b61065486f14e25c518d718a4a8e10e71aa17e0e43a89713e26c3d8e12b431c4d8b71c2354890ad16e458d70ad05e15c368d51363843296232c6285789b1ce32c478911322dcab0c5132284548ab1c235c738cb21439c629a21a22c4408431421ec4d8e11aa4a8314bf1aa254678b114221432ca91c239c5b862956529a61a60e3234548a71ae384c70ea0e711a0d47098e4f86985315228c1e875106064178af136344650932b411e63986162384718c31422b47b0c725c0e331c618c52dc539120e31c2638d327431c5888f1c2274618d11c66a82a4689a6528cb1b65a8bd))

set_option maxHeartbeats 8000000 in
private theorem closed_62_17 : ClosedState 62 238 (0x100000000000004000000000000000, 0x80000000000000644051200000000000000000000000) :=
(br 92
(k 7 20 0x3888f34c2344f89511e24cc70c71e433c3585511e32c1583d22c3643195a16e5286a8a512a3146c90a1b227c4a8b70964b836cd518a5586b97a0cf14a2b4d31562f4628651ae364a90d71b223c5f8d32743644f8951561bc368bd1aa518274a110a718638a70ce25c2a85391a23c658c51c628c548951b65a8e1)
closed_62_16)

set_option maxHeartbeats 8000000 in
private theorem closed_62_18 : ClosedState 62 238 (0x100000000000004000000000000000, 0x80000000000000644051000000000000000000000000) :=
(br 93
(k 6 19 0x17a1dc8f132284428e714a3443646988f122344d50d32ac4e8699021ce384c70c71863844987b142344ad0d30ca24c4084b13623c7086995a5f86c95e18e34cdb0508a534c638d90d527c34c99196384b9)
closed_62_17)

set_option maxHeartbeats 8000000 in
private theorem closed_62_19 : ClosedState 62 238 (0x100000000000004000000000000000, 0x80000000000000644050000000000000000000000000) :=
(br 96
(k 8 28 0xdb136254138771ce214688c5146718931a615e31c388e304e39c4d9621ce20c6c8db2f436c890bd10634c738271122b4628d11b65487393a1a630c7506199e1943a89d1b236c718b518a528628931a626c678a50e72f4810af1ce34c638db14a344970638d32c44b8bd136344ab0a33842b44b87194a33c4e8a90e714a5085090a224578b10c526cbf0e71a60bc458750d23145a8718c52945585297a538578bd1863646d8d12ec18e6983b0f62043a8a312a2d4418e31b62ec558d91c2314b9)
closed_62_18)

set_option maxHeartbeats 8000000 in
private theorem closed_62_20 : ClosedState 62 238 (0x100000000000004000000000000000, 0x80000000000000644010000000000000000000000000) :=
(br 102
(k 8 29 0x12e344990ae1063444883d0ca408a115a34c348471521b46c84a84b0de15c4b8470ba24c6c8ad1ec638b51c21021a44e8c71c2478a305b99631c5688f2e423c548ad106364498c51a611e5c8511462d4638e11d42546587109a26c4086115218c6c8991723445097a1a6254708791426a828c5c98a3443d8a91b21fc5b8c70d33547091a1a625c578c51463445e84b89d1024d9121c26082f4950f620c568930d21ac5b8a31122e43a89f18e17c3f8d31aa678e3)
closed_62_19)

set_option maxHeartbeats 8000000 in
private theorem closed_62_21 : ClosedState 62 238 (0x100000000000004000000000000000, 0x80000000000000644000000000000000000000000000) :=
(br 100
(k 6 23 0x19a678a718636c2bcbb156176488224408db26c4c8711864b8578e7214304a517217629c6d96a19a4585390616a36c4c8e127419e6696e19e718b118a32c688d7)
closed_62_20)

set_option maxHeartbeats 8000000 in
private theorem closed_62_22 : ClosedState 62 238 (0x100000000000004000000000000000, 0x80000000000000640000000000000000000000000000) :=
(br 110
(k 6 18 0x668d91ae1b25189b05a89b364c30450be22c708b91523d832cd923416a2a45c8bd18a1bc509b25286c9261b22f49709712630c589022ac2c4c11b629c5f8d5)
closed_62_21)

set_option maxHeartbeats 8000000 in
private theorem closed_62_23 : ClosedState 62 238 (0x80000000000004000000000000000, 0x80000000000000720791400000000000000000000000) :=
(br 88
(k 7 18 0x668e11ae4f8c31b6374374950db1862ec708dd2a4334708951b6294850cd18a488374df2cc2441a85d03a2dc5989513e17c6b90219a37c598db274254c70a51ae1ae448e118a196408c70cb274578db2d43842dc9d0891365a8db2842cc7089d14e36c4989b1ae32cad)
(k 8 24 0x6d87b0dd32c2a8a311a21c4f88f1662fc3347289f3141ca2fc6f87932c4686194e28c32c6d8ab18a2fcb31763746b95231c2a46289d12a18a3f86290a26c478b718635c6e9c219a31418a728df3842644688f19a30c438712a43346292631cad0708c52a44b8dd18e2745789b16e3346b8db2d425c5989f11a2dc578728a516e2bc9917e0cb37c7288d1863746395228c538528950da27c498b71ba314e10db2d46b8568b516e28c4999a408598af11e27c2a4750e628c358bb00e1344d8dd06629c668b70df0ea28c5b89b1ba658d70c719a35cb505d8a518e729b64482d4478750d63744a86d32c37c598210d615c3f86d15e2fc3c88931432c6d8351ba468c714612a2a45199a19a37c638751ba5d85a96e1be3145a8bb0d61fc4a87110a23c4d8dd3846b92219a30c7087094a2fc35c668db2d4a1))

set_option maxHeartbeats 8000000 in
private theorem closed_62_24 : ClosedState 62 238 (0x80000000000004000000000000000, 0x80000000000000720791000000000000000000000000) :=
(br 94
(k 5 9 0xc719a244bb1c25b8728bf14a1e46b8b312e568728991ba2cca3)
closed_62_23)

set_option maxHeartbeats 8000000 in
private theorem closed_62_25 : ClosedState 62 238 (0x80000000000004000000000000000, 0x80000000000000720790000000000000000000000000) :=
(br 96
(k 8 26 0x19629c3286b07a1c4708374a928c498a50cb186384518dd2741dc3747b09621c5189d2fc314708a91865686291e1322ec668ab14e1e429c628ba194349122bc0f4518651863744986b15e408618e131c32c638e11462ec910770a62bc2a4990a2384398910a71864089d0fe1ac5d8dd2c429c5d8c72dc334478a70ba204528cb0dd0fe588c71224a8224dd1062ec5389919a18e384952f43845f8a50f61cc628af12e2f45196a0c7146244418e51765e85f15a2743187f1320cc5a8a517e508df)
closed_62_24)

set_option maxHeartbeats 8000000 in
private theorem closed_62_26 : ClosedState 62 238 (0x80000000000004000000000000000, 0x80000000000000720690000000000000000000000000) :=
(br 104
(k 7 22 0x19a2746389b1c239416a608cb0e6394930b51c2394810729964389f0c12bc32c850c119a448334b517e19a6385f8f6304334418932aca304798228c668851123944a8e1244394639661462cc4e89f1c2394a116219a5e82d4cb0e528c4987912213c2f87118a1ec478bf2346b8db)
closed_62_25)

set_option maxHeartbeats 8000000 in
private theorem closed_62_27 : ClosedState 62 238 (0x80000000000004000000000000000, 0x80000000000000720290000000000000000000000000) :=
(br 106
(k 6 18 0x304408db1be2847084c97a1ba37c668bd0ce29cb10cd14232c9f0db314384658f21be3348911e19a2845f8e11823746590a0a11c26f9663445689b)
closed_62_26)

set_option maxHeartbeats 8000000 in
private theorem closed_62_28 : ClosedState 62 238 (0x80000000000004000000000000000, 0x80000000000000720210000000000000000000000000) :=
(br 103
(k 6 19 0x689ca3841c22493a18e2b42d8a31d4448af12e1c24086891a1c24a8b50e5284538d71aa33432c6a8af2c4334bd)
closed_62_27)

set_option maxHeartbeats 8000000 in
private theorem closed_62_29 : ClosedState 62 238 (0x80000000000004000000000000000, 0x80000000000000720010000000000000000000000000) :=
(br 105
(k 7 23 0x579a22ec4c8d51b614e35c6d92a0c12546b865102294114830be23c6a8a32f42ec6a8f21822bc5d8bd2a416e4a8d11462044c8cb15235c578df2445682547708218c538910e22a43c85e94636c408ad10e37ca109112e1843887b11e36c508a315e2b49b0db2142ec5e8d70bb2545589f1422144d8af15a36cb50508770be20c2987b15228cbd10e2d4498db15e1826898e0a72044d85e8b52844289f1be678e5)
closed_62_28)

set_option maxHeartbeats 8000000 in
private theorem closed_62_30 : ClosedState 62 238 (0x80000000000004000000000000000, 0x80000000000000720000000000000000000000000000) :=
(br 100
(k 7 22 0x1ca34c448cf0da374709960a734cad1aa1ca2f4708af17e608678bd136214488af0ce25c3287111a2a4728dd0e627c6a99a02f996304e519a26c688e113e34c6d96a19a32c548b31b6588538b115e2ccb70e519a23c3b89512e3745889b16e36cc3)
closed_62_29)

set_option maxHeartbeats 8000000 in
private theorem closed_62_31 : ClosedState 62 238 (0x80000000000004000000000000000, 0x80000000000000700000000000000000000000000000) :=
(br 113
(k 7 29 0x9912e1dc1d82517a28c3c8c5304638ab04198234c2f4c90d30e4539520bf3044c89f284304ad0569824e81465f8ad14e608d319e408699121a6468518bf13232c5684f1522044e88d15633c910bf1962442e8d313e33c5e92a35c578b30698c117e5b8bd14a1e4518a119e1a64a8b30af16e408569522ac23c5587923431c970c7314b508311e13c568c313a314e10b713a2d4618af2c46d8dd)
closed_62_30)

set_option maxHeartbeats 8000000 in
private theorem closed_62_32 : ClosedState 62 238 (0x40000000000004000000000000000, 0x800000000000007841dd600000000000000000000000) :=
(br 92
(k 7 22 0x37cc32146c8d713e1b24084f8d7254488590d71c25f85f93a1be274a10c310e384710619c2284328ab1be354a30558d71c636cd51d43846a8610a218c258b515a2ac930e30fe1742c8ad15628c970d90d92fc3789512225c6f8c30ea2a44f88713a38cb70d72bc35cb30d51b627c5085192a1b65984996e2bc99)
(k 8 27 0x658708659b21867196a36c2fc6b8db1c6364a105f0ee26c3c87113a2fc618871c235ca90548d932c2ac6197e35c37ce113e408364378f617c7189f0ba1b4468b312e2bc659460a11522d4418930d2068d70e130c518d92b42fc5589115e2cc718718ba36c6590a186196568508b521c6d8e129405094a2fccb1ae718c30c3244498970c32d430c751b61962b4d91c24487186c8b71c42e86d10a1fc384510ab164308790bf1b632c550be0cb2fc650d235c6f824ca10b21c46f8d71c62ac6d96a0a11b65a8ab1c235c870a11ae3843485910e1b46f8db20438c4d8db13a20c5f94e10e1d44085d13e37c708db2241b65a8ab1c24682d4ab17e528488d711a0cc218771b21fc308e10b722c4086713e20c6d8a52b4d50408971c2618a50b72bc2dc429661c2364891be35499))

set_option maxHeartbeats 8000000 in
private theorem closed_62_33 : ClosedState 62 238 (0x40000000000004000000000000000, 0x800000000000007841dd400000000000000000000000) :=
(br 93
(k 6 18 0x6b85b0b937c2f8a317e1d437c9f09715a27cd51022bc3d86d8c30df1663849313e1ae5788d2644d8cb0ad0a71ae6d87512e28c3989f0e226c5f94214230c950c31aa384b7)
closed_62_32)

set_option maxHeartbeats 8000000 in
private theorem closed_62_34 : ClosedState 62 238 (0x40000000000004000000000000000, 0x800000000000007841dd000000000000000000000000) :=
(br 94
(k 7 19 0xdb3542585a88d2dc538791521ae3986a8db14e38c750e32842dc6a89316638c6b9721c25287098610a2a46c8a50f22849906b9b230c9706d96e3544b8a704230c5284b9322448106b9422045487f14e25c25c871321e4598ad0ad294cb0c3172354a308d1861e4428771362dc4383b1463545a89313e384bb)
closed_62_33)

set_option maxHeartbeats 8000000 in
private theorem closed_62_35 : ClosedState 62 238 (0x40000000000004000000000000000, 0x800000000000007841dc000000000000000000000000) :=
(br 96
(k 7 22 0x1fc2e9c235438ca51422e41943d87507e17c438a512e354508db2d436ccb02cc933843b88d0f6294718cb2fc2fc5987b18632cab0e11962e48107507096e25cb30c61dc508cb1b62e45582696a4886187f17a18c2f8a119624436c5f96a4487087f1b232c7184b96a204ad0ad16e30ca70e11722845386d90a548df)
closed_62_34)

set_option maxHeartbeats 8000000 in
private theorem closed_62_36 : ClosedState 62 238 (0x40000000000004000000000000000, 0x800000000000007841d8000000000000000000000000) :=
(br 98
(k 6 16 0x3647085e8ad20425c608e32643647093e37c1c26c8850c62f45a92216e38c4d83717e17e38ca310e37c6d93a2a40bd17cc316a2fc3791232c2a46c95e0e3214658af2ac1c25b8a309a18c5d8711c6304558af16a37cb9)
closed_62_35)

set_option maxHeartbeats 8000000 in
private theorem closed_62_37 : ClosedState 62 238 (0x40000000000004000000000000000, 0x800000000000007841d0000000000000000000000000) :=
(br 99
(k 6 20 0x1ae2b43887712a26c528d50bb2843546d94e2ac4485b8d512a2644d84d244628c10d52f43045d8b92fc1322dce317e24c558d517630c8d0d7172598e1)
closed_62_36)

set_option maxHeartbeats 8000000 in
private theorem closed_62_38 : ClosedState 62 238 (0x40000000000004000000000000000, 0x800000000000007801d0000000000000000000000000) :=
(br 110
(k 7 24 0xb72345a8911021e45e8db152254629822bc4585089310626c578c712a274a31be35c2f4488a10ae2046b8e31be5c82f4b317e1bc628950be22c4187b09a15c4e8511c637c508d70df244850c136418e3786908a2dc38c971062cc578d91ae2e46f9321be28c8905e94637ca5)
closed_62_37)

set_option maxHeartbeats 8000000 in
private theorem closed_62_39 : ClosedState 62 238 (0x40000000000004000000000000000, 0x80000000000000780190000000000000000000000000) :=
(br 102
(k 7 22 0x18636c508d70c132c3847709d1aa2dc7f0bd1b630c970db16e3846189d14e4d8638b714e30c7091a0e12346a8c32ac0a2538bd1d432cc509b14238455902186224af0708a11ec448c317a35c609521c21244c8c50ce1643488712e30c3a87f1522bc2f92a3742dc5e8a71861fc448c711a26c6b9660b72cc6a8991ae5c8618c51324f8e3)
closed_62_38)

set_option maxHeartbeats 8000000 in
private theorem closed_62_40 : ClosedState 62 238 (0x40000000000004000000000000000, 0x80000000000000780110000000000000000000000000) :=
(br 103
(k 7 20 0x6d8ad12e1ae5186b8ea1664f8568a913e22c558af1ba36cb50a929426c5597e19a3646d8f21ae498d504d8a915e658d917e196528cd2842dc6f8b31aa4685f8811423548905794a2cc6e8a91862346f88919a3546c93209b16a658bf09e2dc4c8a311236c668d51b237c61982182284c7)
closed_62_39)

set_option maxHeartbeats 8000000 in
private theorem closed_62_41 : ClosedState 62 238 (0x40000000000004000000000000000, 0x80000000000000780010000000000000000000000000) :=
(br 104
(k 7 22 0x28c658cf1361cc6c8c114a19633c751ba1ae384498991ba598678dd1c2638418608c724c2685d0832945484e8c721c384a30e1254c30e11aa36430ca31ba37c4d91614232c5a90218e3546b8b5166374b90b31aa31c708bb182364658dd224354608830be3746f8cf244099196508d733c3889112a30c5d8d91be2e44995e166384cd0990ea204498df14231c708519662d45d8cd1364f8c5)
closed_62_40)

set_option maxHeartbeats 8000000 in
private theorem closed_62_42 : ClosedState 62 238 (0x20000000000004000000000000000, 0x800000000000007c0034c00000000000000000000000) :=
(br 92
(k 6 17 0x6b8df10e36c850c710a2ac6e8751b6304af0df1ba3546d8d72845a83546b88a17c9505b8db2bc6b8a516a3545595a1a63444388514e194558dd1861ec08a6f9162b4418b31b6588e1)
(k 8 25 0x36c6c8d10951be5086d8df29440833cc11a21646d91a35c33ca70a735437cdd1c21b223c5485b1c23544b88512a30433c911b6598638d91663846a9121aa2046389d0d926c4a86b8e119e4885289518241897097224468678c71b2578df1ba5b820cd11c23642f8851b61423643689b13228c418df1ae384a511229c5b8d52b40dd34c3585b1be36433cd10da5185b95a14a1e45691626c59833cad234638d50e11423746792225c33ca90b719e37c6c8d12546d96a0df1ba4286f87513e578579020af3046e92226c19e608df284448598cf18e1ac6a8751b65a83a952384c30344b528c468871662dc568a914e1e46d8e12ac3646f8d10b735c19e698df21c3648d0d137435c6e8951a63046793205190e688e11b235c619421a637ca70d91be59837c678d32bc37c6790a36433c6e9461865086794e5a837cd113229c5983f1ae30c890d32ac3646095a36cb1))

set_option maxHeartbeats 8000000 in
private theorem closed_62_43 : ClosedState 62 238 (0x20000000000004000000000000000, 0x800000000000007c0034400000000000000000000000) :=
(br 95
(k 6 17 0x8705231c31cc11c234c2dc6796a20c538951be2bc1d45a8711be2dca50a115e27c5b8e12e4618294a316e6e8ab)
closed_62_42)

set_option maxHeartbeats 8000000 in
private theorem closed_62_44 : ClosedState 62 238 (0x20000000000004000000000000000, 0x800000000000007c0034000000000000000000000000) :=
(br 94
(k 7 16 0x5686e9b21dc6786b8e131c30c6e8ea1ba4c86c8e11ba31ca50c11aa2dc9514605b92222cd910e33c6187b1c25f8244af17e23c4d86c92a2a436468946354b50294c131c6a8d70de374709420bf1ae6c88714233cb10b71ae5c8ab)
closed_62_43)

set_option maxHeartbeats 8000000 in
private theorem closed_62_45 : ClosedState 62 238 (0x20000000000004000000000000000, 0x800000000000007c0030000000000000000000000000) :=
(br 98
(k 6 23 0xa51822b47085f94613e2dc8312a25c689b211626c708a32f435c4f8971d4478709663741c2374599b24086990a2ac26c5e88f15a3746b95210a5c8428bd2c434c4d8b91625a8c3)
closed_62_44)

set_option maxHeartbeats 8000000 in
private theorem closed_62_46 : ClosedState 62 238 (0x20000000000004000000000000000, 0x800000000000007c0020000000000000000000000000) :=
(br 100
(k 6 21 0x2b46d8dd1620d32dca91721b45a8cf17a19e2d8ab11623c1b25b92e10a3645e88b1ba33c910d52842842d8a90ea2c4298850da23c5e88b14a2b46d9820d3284a708b17a35c2985b15618c628dd11e5f8c3)
closed_62_45)

set_option maxHeartbeats 8000000 in
private theorem closed_62_47 : ClosedState 62 238 (0x20000000000004000000000000000, 0x800000000000007c0000000000000000000000000000) :=
(br 101
(k 7 26 0xd90e61fc3c86c8d128c60828cdd17e5086f90626c548db19e1b6364ad05f9b237c41841146224288d313e2a4608711b61ec4b88f19e458911aa1be3646e8990d11b25188b0df1b2324791222a46a92a1a63743f8a713e2044886515223c4c88d12a33cb7027c97152528990ea2b46d8d1192354b906c8971724f88f10e234608dd16e628bd)
closed_62_46)

set_option maxHeartbeats 8000000 in
private theorem closed_62_48 : ClosedState 62 238 (0x10000000000004000000000000000, 0x800000000000007e0007e00000000000000000000000) :=
(br 92
(k 6 22 0x6a8730ca1ac8b0ce1bc4687f1661ae3a85b8a31ae4a86c8da2941626f8d908b2cc5b86514e3c8658cf126508c90b30ea1fc498a31ae4e8db0689be3645b8890b72b4538db1ae548538b31b65a8dd)
(k 8 26 0x13e234428d112a1b45288310e22c4d8d70338d91aa4f89b19a0d332ca70cf19a26c6f8c91fc32c830d519a26c6b90e23c29c648cb21434ca52b46e86a8df14e0fc2e8ad12217c3d8850cf23c5284789f1be448a90a11b21b66685f0b21ec5490621c3348b11a374b10d51ae518930678e61842c87f16236c478310f612436881152344438a3069152196428990da23c448450ca354498a537c6e9560d3214658531be2944a89f1921be548711020d3294548811ba354a10df0ee3746a8c92ac33c6d9321be1fc3a89f1aa284930d31be2a4679221a6354a31365b822c4e87902e12c4399e17c3a8910568d91b6678b11aa6f89b1920df2b4528831221e453895136114589521be468a31ba344b30d70d91be478c90d919a2dc6f90225434c9d11a2a42a43b8d911a2746494a126558dd16636cb5))

set_option maxHeartbeats 8000000 in
private theorem closed_62_49 : ClosedState 62 238 (0x10000000000004000000000000000, 0x800000000000007e0007c00000000000000000000000) :=
(br 93
(k 6 17 0xd10de21c5a8a51b2274668a716e1c40d72b4cb1262d43888d1b2324810d127c2144995608b37c6c8a72e4598dd)
closed_62_48)

set_option maxHeartbeats 8000000 in
private theorem closed_62_50 : ClosedState 62 238 (0x10000000000004000000000000000, 0x800000000000007e0007800000000000000000000000) :=
(br 94
(k 6 17 0x6d96a1b458834c6d2243c8530e619642823cd31b6488698b11ba5d8354d32b45986a9b219a26c588d92a41ba698d912a2ac5087714e528b9)
closed_62_49)

set_option maxHeartbeats 8000000 in
private theorem closed_62_51 : ClosedState 62 238 (0x10000000000004000000000000000, 0x800000000000007e0007000000000000000000000000) :=
(br 95
(k 7 20 0x2c4df1a60d42b86f8d31963241a8572141622acdf15233c950cf1a21a64a8c917219e458da27c5e86791e1be34c678d50df2e47908913e33c5e8a91cc4086889f1522042f8cf2443446a94605589322c5486d37c699762cc14e2c4d31be254548bb1662e4b5)
closed_62_50)

set_option maxHeartbeats 8000000 in
private theorem closed_62_52 : ClosedState 62 238 (0x10000000000004000000000000000, 0x800000000000007e0006000000000000000000000000) :=
(br 96
(k 6 23 0xb715607333c3886911a2ecbf0ea20c408d91ba32c374a302547733c5b8dd2a419232ccf1ba4e85f8830ae3245d8d51fc2fc5b9660ee32c5e8752b4324588d516e2ec5e94a17e32c5d87b16e1946e9721665a8df)
closed_62_51)

set_option maxHeartbeats 8000000 in
private theorem closed_62_53 : ClosedState 62 238 (0x10000000000004000000000000000, 0x800000000000007e0004000000000000000000000000) :=
(br 97
(k 5 15 0x5a8ce16a2cc7913a1b24f84e9022ac2c4a30cf29c4c8d10cd2ec2dc669821825e8bf)
closed_62_52)

set_option maxHeartbeats 8000000 in
private theorem closed_62_54 : ClosedState 62 238 (0x10000000000004000000000000000, 0x800000000000007e0000000000000000000000000000) :=
(br 98
(k 6 20 0x28c6185d8b31ae30c9f0f22b4649b23040a3136499825f8850c110a2e4b510e29c588d11b637417c3687f13628c6d8d9186304cd)
closed_62_53)

set_option maxHeartbeats 8000000 in
private theorem closed_62_55 : ClosedState 62 238 (0x8000000000004000000000000000, 0x800000000000007f0220a00000000000000000000000) :=
(br 88
(k 8 27 0x5089f192344b908e31c1462dc6b0ae18c3689f16a31c9d08b1860743d8e21a22e46684718a4085912a0b930c6891e192448d50b711e30c629b61b63448d0851aa36c910dd2a436c578dd1b23549903c88909a3545c9a230c6684b0b6214638911b6558264d51b6324a706a94228c628991222346e86e94e19a5486e95619a2446293e598648db12a1bc0e86d10a14c6a89f18e1b6324a114e2d4a50c918631c66843166192468571561b64885c93229cad)
(k 8 25 0x1721a20973248b112334488a31b256830cc936c13a2246288f19e374c917228c22cd71b2578314678b91a23744919a35ca906d8d10d724c5c992374a10a11ae27c688c718a374478911463a86d8831b21b63745c8d119e24c4789119a364c914635c810ad0c92046789515e1b25c85698e4684c8a1192344d50334d51ae12c2d8a31066c8cf0c31724c82e4c318e28c668290761343786d1ba5088111a2b4364af11218a35c6e9520ce214678af36cb302e4689aa374a10d1214344af19219e324a912a36cb509d0cf172374c90b607515a33cd9126214309661b23744987f0d216c5a88d1125086198e36c4a96e0dd3146d8af0a633c36cd51ae062926458750e2354368a90f63745c8d93243242d8db2d436c648470f65094a1b6294458ad0e609d36caf18e2e46e8a30c92dc6b89529c2e46e8911521b62e46e9422d4498890a72b4284d10a52bcab))

set_option maxHeartbeats 8000000 in
private theorem closed_62_56 : ClosedState 62 238 (0x8000000000004000000000000000, 0x800000000000007f0220800000000000000000000000) :=
(br 93
(k 6 20 0x2946a8db1a2234638344c91b63544c9062ac4982bcb918a4a89115a0b9324a10d535c5b8354c915635ca71662d4518dd)
closed_62_55)

set_option maxHeartbeats 8000000 in
private theorem closed_62_57 : ClosedState 62 238 (0x8000000000004000000000000000, 0x800000000000007f0200800000000000000000000000) :=
(br 101
(k 8 23 0x3643146794a2546884b8d72a4344548f228c3448719a1023344787b12a58822cc91063444a8b115228c669720e62044a8d10a23746b91a1b62e4678dd1ae598528a91ae234348b90f62cc668c51b65a8678a91a22d46d87312e35c648fe0a53246e8811ae538648a71022a44b8b31b633c9106d98a3346e8d124c056648930dd2cc548649222e424c5a8b929421ca32841e41589712621c3449d14e11c528db0f6558688dd0de1b4228650ea35c6c8c513a2a44986492225c6d8ab1664485288116624c538831ae374bb)
closed_62_56)

set_option maxHeartbeats 8000000 in
private theorem closed_62_58 : ClosedState 62 238 (0x8000000000004000000000000000, 0x800000000000007f0000800000000000000000000000) :=
(br 105
(k 6 20 0x7506622c4088912a32c518cf1ba3543c8cd0af19a5386e8d12ac374b70d11562ec6295a0b9324658dd2843145d8d512633c408ab1ba18a518b7294224658c51aa11232c6a902294b1)
closed_62_57)

set_option maxHeartbeats 8000000 in
private theorem closed_62_59 : ClosedState 62 238 (0x8000000000004000000000000000, 0x800000000000007f0000000000000000000000000000) :=
(br 95
(k 6 19 0x18a3448b0d63540e2619661aa3d8648a915a2146a9222ec5a8c70389161d4568b518e588628b511a31c488d72546986494a18a5b8a7049889344638a515a2cc5b8c32ac0ac2289317629c518d316a294cb)
closed_62_58)

set_option maxHeartbeats 8000000 in
private theorem closed_62_60 : ClosedState 62 238 (0x4000000000000000, 0x800000000000007f0000000000000000000000000000) :=
(br 111
closed_62_59
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed_62 : ClosedState 62 238 (0x4000000000000000, 0x80000000000000000000000000000000000000000000) :=
(br 118
(br 114
(k 8 34 0x518ad24c268670ee2346c8bf0c23246f8811aa33c6582f9222942145d8a51023645f8d519e4f8708bf12a3244f8cf1aa2948b0a315a38430c6894a1a24f9061722cc4988b1aa2945d8d125c344324990a61924286112232c6c95e0e124c658d919e32432cb30cb1a2578d521c14a5d8af10221c428d51b233c5f8b91c2508648cf14220c4e89717632c284a50c92cc324870a5234518c71c2558708d92dc17e658530ba1c44f8d718e2ec708d11861a22848515e28c498b319e4d8354ab1920c92ac679422b42ec708851aa2646c8c7294688b906c936324598a315a2e46390e37cc10c31a2324528c10f237c304a10b32242cc9d1ae5486085790a204508d51ae6686f8d513628c136558cd304384ad0a11be438af08527ca70c314632c3645c92e1825384d8cb24c384a11922bc6397a156304708b9132344244688c91c2448a915a334c5)
(br 113
(k 8 29 0x13a214488771022a4678678e219e2e88b1462bc09719e438650ee18c378610e6214488a33046e9a630c6f82ac509be23c548c916e28c328c11ce374b10a11be56837ccb19e2fc538af186324890cb17e25c6e8e70b72a4558af2343045b8bf19e3546f9321be5980be6588534c7388f1ba3545b8b317e6281bc4e8c31aa254438351122a4569be314648dd2e42bcd10c92f40a914a608af12e1cc4e8b319e738c31722fc4c86f0e7234698d131c2945b88f1a20b4378b119e20cdb)
(br 111
(k 8 28 0xd90c91721e42b88f16e2cc538d31ae3346384122c578db1121b234c34c6491215e6d86d91a30c810d917e324668d716e20ca90c3172204378d717e34c950649b22146186c92a2a4910c318e2fc4488d10e34cb10bf1ae34c6497619230c4386195a16c468af0cd22c2ccb91a6186588bb2843645c8b10d52842c4509a635ca50588a52e4368810de12c398bb0f2314418911a62842848912636c6b9961422fc6588708e25c4e8af18e2943a8db1a62ec4189316e558e9)
closed_62_6)))
(br 117
(br 113
(k 7 26 0x518608a321c1583f0e23646389f1be18e6888f0609423647b18614a2c46b8d92742c44e8df1a2294638d71b24286098a1ae3146385290a23c5795a1b24d85088f12e29c638d118a0bc2c8d915a5a8578d718e2b46792216a3145395618222c688af15634c628c71c25c8518b10b21943a89516a134708c106f1365786889f1fc5c8ab18a5e82fcad182648438a711a1ec388411521a45c89719211c4d8890bf2b46c89111e34ccb)
(br 112
(k 7 21 0x498dd2c45e8c906099e3244d8bd1ba5484395a17e324668ad2ac2b45589d1be33c378c906597a2ac5892a4f8538bd17e2b4810df15633c8d0bf17a2c4a10d928c2446f8bf1922746096614624c2fca1152234648ad1b2334b50d319e304568d9192528588a315a2d45e8a71ba5c8558b917e374bb0a114e2c45c8bf15a2ec669861aa374c5)
(br 105
(k 8 24 0x2bc2bc648d12b4354931d2224314648db1d23046e9360c51a236c9718e3c826c4c8c10b21bc6e97a354a30bd1a236c5c8c914645831cad1b6374518571163546491e14626c6d8e9112354738c111e4283a85f11623ca919635c1aa628e71ae32c688c721c1ce5e8a91b63a4448951aa3241925798a04c6b9221b635c738cb182538568bd1aa126638a511617a518c10d521cb10a510a15c4b8871522f47399e11e32c5482d10e29c6b8c90bd19e5889527c374578cf10e31c7389914a5085689f1ae31c3988b11e32c438529021ec688c10e21a24a8a7122374bf)
(br 100
(k 7 20 0x11a578738d736c6c899182354368cb0d70d736c5886d13a32c6c8cd22c15a2947395e688498e715e1c46288d1a218a458a52cc19a598cb25437c6b95218a354348cb1a22546c86f90e2a4bb0db06a12c468951322a45d8d11223646597a1aa37c568971ae1c436cb51221be688688b51b64685a92a1965e8459524f86b8df1a22945e8710923647397e18a112598bb1521cc688478d527c5f9560db22c6b8bb12a3442d46b93e2f4b9)
closed_62_15))))
(br 116
(br 114
(k 8 26 0x6589919233c688c1126152304830cf2b46c86789917a3045692e12e284468cd0c619c2487b18233c891aa0c938c6a94e06e38c468bd09129c298a11aa304114a90832b46c8d120430c658cf1aa12e5688d1022a44a94a37429425c811ba304328d50c51ba4d8678d520c4997e18a2d4648ad1c64e86786190624c5f8c50712044e8d10bf2946c8b527c26c4b8ad112244324a70a7234408718c3112244a90cb294458228c919657893062996234528d52542b46a8cd27c6e95610a284458890ca24c578a717a3145585e92e2044189d0bd27c6c8e31aa5186684517a1e43a87f1b23745084897e234678a90cf19a4a8c30dd1865184b89916a3649313e12e458a70bf1c62a45388b2acb70c318219430c811461865a89312a2bc3548b1562dc568dd2ec2ec4e8dd10a3045f85f9522b45a8d92e4264538711161dc3f86691a28c678b71c6304618ad0bf2e42849d176254c7)
closed_62_22)
(br 115
closed_62_31
(br 114
(br 100
(k 8 25 0x2bc408730da2ec328a50e12846e9be1562fcd50df1e41cc4389d16a12c348c50ca354718bf1566582e4a113a1a45d8971a22bc618578ea1c230c950b921c558d90f2498578bf18a38c618651ba46825ccb15e2ec4f86709311627c4088d1c625c578bb284388c51c237c6194e1be14a658b50f21c6539520f630c30ca510a1744a8791522346283d89318a658d91ba4c8538dd1be608658658d125c2e8950e62ac5c8d913e374b30871c62ec6286910a15c6c8dd1660ca498b50ee2bc4f8b92f46682d4348871a2658df126334608bf0b3234cf)
closed_62_41)
(br 113
closed_62_47
(br 112
closed_62_54
closed_62_60)))))))
end Case62
namespace Case63
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 63 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 63 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 63 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 63 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 63 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_63_0 : ClosedState 63 238 (0x400000000000008000000000000000, 0x40000000000000059454928800000000000000000000) :=
(br 80
(k 6 20 0x19c7397616c4286d0ee22c5588734c10a699b60971262acd32f42f421c5d936224458410d62644e8ab16a36ccb0db1962f4429d234433c5687b1c6344378930ce3a4438a9196468950529a6588d7)
(k 8 29 0x10606c5d84e96a1c42ec910c62b43a8cf0b51ae548689363743749914a2f43998e0dd12232c6195a26c24ce90ee35c3685296233cd30658990e62945e893136374c71a61966890e0e9122698250a239c34cbb19633c548d125c0ca3744c87319e6993e0b134ca304787b1ba698411a22ec3686e91632c32c790d321c374990d127c15a738e91ba25c548d128c6781327399626c748dd2d4c102c4d318e2443b8970a22645a8951ae2f8490d328c0e84f8c332c689120bb34c618cf19635cdb06e8c710628c3a8a91322d4ad1a235c6d8c30c31222947b10e1e44a88906b96a30ccb23431c658bb1322244286794624c388608f625c6d8d11ba34c2b4a513e14a30c6e8d321c32c8d38c34c6e8d11ce24c52831c5f26c31c790de23c618e30dd1c65a87519e1a63a4619461c6374bb0831a225c5a8bb27c1363b8e71962644e87536c31c698a51a2274518c121c39c498a310e36c718d322cab))

set_option maxHeartbeats 8000000 in
private theorem closed_63_1 : ClosedState 63 238 (0x400000000000008000000000000000, 0x40000000000000059454928000000000000000000000) :=
(br 83
(k 5 12 0x344ad10e36c588dd17a0ea6082ece722c31c619c61ae2b44f8871b65a8588bd16a35ca1)
closed_63_0)

set_option maxHeartbeats 8000000 in
private theorem closed_63_2 : ClosedState 63 238 (0x400000000000008000000000000000, 0x40000000000000059454920000000000000000000000) :=
(br 87
(k 6 15 0x1a622c468db15238c528d10c71d227c718db11a294439821a638c528dd2ec304558591362247189f1763445187b1a630ccb0428cb1a229c7198234ca1)
closed_63_1)

set_option maxHeartbeats 8000000 in
private theorem closed_63_3 : ClosedState 63 238 (0x400000000000008000000000000000, 0x40000000000000059454820000000000000000000000) :=
(br 92
(k 5 13 0x32c6d8ab0e625c6786d91e19e4d86794210e36c9914a29c32c568cf1162245e8dd0cb304c7)
closed_63_2)

set_option maxHeartbeats 8000000 in
private theorem closed_63_4 : ClosedState 63 238 (0x400000000000008000000000000000, 0x40000000000000059450820000000000000000000000) :=
(br 98
(k 6 21 0x19e14a0943385b0c2214378e31563744f8498a121c1ac5888b19e488d734c7386b88f15638c6e976182374a712a0e934c6b95e1b628cb9)
closed_63_3)

set_option maxHeartbeats 8000000 in
private theorem closed_63_5 : ClosedState 63 238 (0x400000000000008000000000000000, 0x40000000000000059050820000000000000000000000) :=
(br 106
(k 5 10 0xdb1721a23c89f1ba26c27ca919e1d23446e8c112663895)
closed_63_4)

set_option maxHeartbeats 8000000 in
private theorem closed_63_6 : ClosedState 63 238 (0x400000000000008000000000000000, 0x40000000000000059050800000000000000000000000) :=
(br 89
(k 6 19 0x609a60dc2e8bb1d21a65789319636c6a8b90cb1262e46a89b25c6b83388514a2544b8d512635c5c9420d33046e89f18a24c718b92ac354398b91ae3744f94e0c512a224509a621c498a70e23745c8e32f43a4c3)
closed_63_5)

set_option maxHeartbeats 8000000 in
private theorem closed_63_7 : ClosedState 63 238 (0x400000000000008000000000000000, 0x40000000000000059050000000000000000000000000) :=
(br 95
(k 6 16 0x1b46d8991c621cd318e2e431c890d326c618af04489b14a639a22a431c248850e9294628a91122e4618b52c434cb3)
closed_63_6)

set_option maxHeartbeats 8000000 in
private theorem closed_63_8 : ClosedState 63 238 (0x400000000000008000000000000000, 0x40000000000000059010000000000000000000000000) :=
(br 102
(k 7 25 0x1d236c23c6a94629c36c970d10d12fc7389714e36c7b03a4a11b61344a8651ae1cc4517a17c5188918a34cb30a7244344749361aa2f44b89d18a35c5f8991ce5c834c5788516a3144b9d228c6d9261b62243c8b51262e4738a31a22a4538c527c1a623c4c9d228cbb0698db28cb10a91a2618e3)
closed_63_7)

set_option maxHeartbeats 8000000 in
private theorem closed_63_9 : ClosedState 63 238 (0x400000000000008000000000000000, 0x40000000000000058010000000000000000000000000) :=
(br 108
(k 8 28 0x1a45a8698c71a2528698b116a1b8698d10ce0c42e87713a208890f6254508731961425f8d50bb196142588951aa2245f8b526c668678c72443746989b1421b45289516a334870d31962fc498cf0a51e42fc9b1ba3348b0d317631c2486511e1ec6e89119a5382d4cb0d522c4d83c86a2c4568951261ec6684698e29c398a51ba5c85c8d514a1cc438dd16a3349f0559722d45d88719e374a30ab19a2742f87312a174658910731565284b8cd2e4518a713e598568a31d25e8e7)
closed_63_8)

set_option maxHeartbeats 8000000 in
private theorem closed_63_10 : ClosedState 63 238 (0x400000000000008000000000000000, 0x40000000000000050010000000000000000000000000) :=
(br 111
(k 8 25 0xb51b62a47184d8db18a2a46a94216a2f4a706d8f61d4468e313e24c518bf15235c658d92cc3346589b1ae2d47191e0d32844c89516a35ca509917a284478c50e6354598a512e5c832c5a88f1262843a8991b63c8d32ac2e45585711e14c3b8cb13e20c4d8b312638c528d31ae3348b0519722445a8db18a26c668558b51364788512e34c5288d1525886289f1b61cc598ab16a38cbb0e31561d44187719a2cc428d30e6172478bb0b92d46b98617a0644b87310a24c6a8b51b2638508d314e2244f86998a25c38ca315230c3144989f186598b917a568e9)
closed_63_9)

set_option maxHeartbeats 8000000 in
private theorem closed_63_11 : ClosedState 63 238 (0x400000000000008000000000000000, 0x40000000000000040010000000000000000000000000) :=
(br 112
(k 7 22 0x6c8bb15a2c430cb515222c5c8668bf1724a86c8bf16a2c4558d121c6d8274cd1b2578274509b2598668bb1a226c588cf244334890b91a233ca518a0cb3649f0d9156314598db1d2538578850de32c458578cb0e22e4750af2943a49d0af12e32c679221725a8b13046e8d7)
closed_63_10)

set_option maxHeartbeats 8000000 in
private theorem closed_63_12 : ClosedState 63 238 (0x200000000000008000000000000000, 0x40000000000000438c158a3000000000000000000000) :=
(br 83
(k 6 25 0xdd0690de1f46e8a518e5e85e8dd1ec2f487086244264cb0dd3643989d0518e9374c30c7186344830dd23c30ccd08f14a5885197225c294d30cb17a344e70950e634c668e7056274334c31762e49f)
(k 8 22 0x1620bd19a2b44a8d91d2658db27c4c89714a17a2b4358db0be134162659420e24986f0ad26c688a531c1623646d97a146568cd0b119c4e8d114a4186d8cb1dc2546589b14a364448cd33c1f4418410d21d46d8a515a374bb056996294678db1a20ea1545889d11a3a43d86f0e9194388872f41d2158912ec498638d11ba4d8658950d628c5d88d19e29468906364af0ad1961b66389f0e21ba5d8a11263346c86599e2944b9720dd2bc4987519e224388b91963644b8db19a1964383a8a52743349f0871f4c30cb18e18e5e89512e36c33ca309918636c4b8c714634c831421962f4518cd22c4f8d10a31965d85695e17a31c658cd19e2ec578c31ece706195a33c33c7b17632c196678ad15e588d90e91b66e86d99a15a31c668d139c8f))

set_option maxHeartbeats 8000000 in
private theorem closed_63_13 : ClosedState 63 238 (0x200000000000008000000000000000, 0x40000000000000438c158a1000000000000000000000) :=
(br 85
(k 5 12 0x31c6e8344ad0dd1a2468931d2478418710f631c7497a27c1ce31cad1d24d89d10e0bd3a4a7)
closed_63_12)

set_option maxHeartbeats 8000000 in
private theorem closed_63_14 : ClosedState 63 238 (0x200000000000008000000000000000, 0x40000000000000438c118a1000000000000000000000) :=
(br 98
(k 6 16 0x5e8d2748ad0e917a488619b21562ec4985d18e4789b1ce0c715e748ad1ce4088912e17a39c3d8a711e334b11422e40be24c38916254cf)
closed_63_13)

set_option maxHeartbeats 8000000 in
private theorem closed_63_15 : ClosedState 63 238 (0x200000000000008000000000000000, 0x400000000000004388118a1000000000000000000000) :=
(br 106
(k 8 25 0x39c5e94e2ec0be6988308e1d4738d1132578cb0748ee1cc6586f1ce4d8d913a1361f46c8d318a2e86c8d1196458578d318a274208590ae1bc458cb1b24a8388d91361644c8911ec4b8638bb1361f4378d924c2ec3a8930e625c4d8631a62746287111631c4c95617629c3084312e22c528c51a614e32c698c52bc2f4ab21c2ac5d99a17a32c6c8bb08a3344a8a71ce18c9f0750b22643585691e2944b8e71563346c8c528431c5388712e2644f8d91a233489)
closed_63_14)

set_option maxHeartbeats 8000000 in
private theorem closed_63_16 : ClosedState 63 238 (0x200000000000008000000000000000, 0x400000000000004388118a0000000000000000000000) :=
(br 84
(k 5 15 0x4a9ce354cb1223746d8a515a1966185c89f10e314cf1a22ec4b8c7)
closed_63_15)

set_option maxHeartbeats 8000000 in
private theorem closed_63_17 : ClosedState 63 238 (0x200000000000008000000000000000, 0x40000000000000438811820000000000000000000000) :=
(br 91
(k 7 21 0x6793a264cb1ba0e919a158228ce33c37887314568ab12625c32c749421aa518518cd2e4738658ad1aa19e314b912e34c2f92a05693a159521d22e4638891862a4318d90ea09d0acd51a64f8db0d91961ac3a8991d20fc478e71ba1d24f8d31722ac5486e97636ca7)
closed_63_16)

set_option maxHeartbeats 8000000 in
private theorem closed_63_18 : ClosedState 63 238 (0x200000000000008000000000000000, 0x40000000000000438810820000000000000000000000) :=
(br 96
(k 7 21 0x2e4cf1b62f42f4dd0bd0d624c508b915a39c5295e09515a2bccb19e30c388b91d236c9f1a22ac344558991462e4588db20c36c678b123c17a4088b152274528831a627c5c87129c34c658650b233c5c89911e3445288315e4d84688f14a1d44e8ad10639cc50dd18a1ac68855112294d50d319e36cb70cf14a1742085392a3a439c9f0e7196418d50e2344468689421ec478db17230c4f)
closed_63_17)

set_option maxHeartbeats 8000000 in
private theorem closed_63_19 : ClosedState 63 238 (0x200000000000008000000000000000, 0x40000000000000438010820000000000000000000000) :=
(br 107
(k 8 25 0x19e36c5b8b90fa264658bb15e0a330410caf1b62ec5c92a19e1f4468cd3642846d85311e16c3e875132154528cd22c2e4448731ce2c43e89927414e608cb1b22dce909511a3143648b1323a47705d96e3a46792218a6986d8cf16e2846c8bb21c1bc508a51d22c4698db24c3a4458db26c314d50c11d236c738a11761764c86d94e2444d8d30c524c6a90618a354378631721842e84d10e1b4458bb14e26c6d8a531c4b86a8db12e3645c8a10d51b25b8608e929c9f)
closed_63_18)

set_option maxHeartbeats 8000000 in
private theorem closed_63_20 : ClosedState 63 238 (0x200000000000008000000000000000, 0x40000000000000430010820000000000000000000000) :=
(br 111
(k 7 24 0xa3294738d5314468cf1322e4658c308d19635c6a90618633c6391e1725386186191628c4889f14220431cad0911464489b2c430cdb0ad34439c628770ea14c32c830921464986589e3544885c9565e86d0e62a432c5e8b11862643786891e2045384c93635c4482f45f0ea18c2089b10e24c628a114a35c6a8622dc6e8db2ec4b8e9)
closed_63_19)

set_option maxHeartbeats 8000000 in
private theorem closed_63_21 : ClosedState 63 238 (0x100000000000008000000000000000, 0x400000000000006540f02a0000000000000000000000) :=
(br 109
(k 6 18 0x364698990af26c4a8638d517a17a4782129c508638af21431c8715235c7186b8bd156254628630fa34c7198218a3546b9461823146986d0ee1825f9061822a49713e17e2f4b1)
(k 8 26 0x9f30c278830de1cc4e8d115a35417cd31ce09217c17ca70fa30c629820d329c558c315a354688d921c17c24827c6b9b26191a0c113a26cd718a34c558a70d339c1e8d522c1a230c529ae314458e72c41b43788117a2ac688e71aa5182c46c8d11aa6b8e72d41a62f849116364af035c4b85116a618e7364344d323c30453827132204358931aa2f4a10588c510a354d315a1cc4b8d717a5f82d4c317e344e30d117e3146b95218a20c6c8e306994214c578e324c4b8498b11ce1ac4796a12638c3784d1a62b4738f612a2846b88d1b22d4870bf11a1745487712a0ac41891162364990a916216c3488713234c468ad1b2618248b50d91a638ca127c08a6a89917e0bc548e30e22d46b8c10450e24f94e0de2043b8c311a24c3884d14e558498711ae13a588991a615a6a86a91e2ac2aca722cc7))

set_option maxHeartbeats 8000000 in
private theorem closed_63_22 : ClosedState 63 238 (0x100000000000008000000000000000, 0x400000000000006440f02a0000000000000000000000) :=
(br 112
(k 5 20 0x4895e25c5187d136114388630f2234618b514a2745589f116254354d3)
closed_63_21)

set_option maxHeartbeats 8000000 in
private theorem closed_63_23 : ClosedState 63 238 (0x100000000000008000000000000000, 0x400000000000006440f0220000000000000000000000) :=
(br 91
(k 7 24 0x6c8d30294739b20691e2344a8610d31ce5886c8d328c1a64e95e1b2408c51c221c364398b530c5f89315236c7182844e9ce364718c511a1ce4087190e22c548db1c2638274b11c6384348931461bc4f89917e2a45e8d125c2f4738af1b63144e887102384548e317e31cab)
closed_63_22)

set_option maxHeartbeats 8000000 in
private theorem closed_63_24 : ClosedState 63 238 (0x100000000000008000000000000000, 0x400000000000006440f0020000000000000000000000) :=
(br 93
(k 7 27 0xb53646985a95a214548e30bd3041a66a8ab09a18c338850961bc548c31a2384608fa1a627c388bd1561f46c95e182364698ee14e384718d116a39c9116e36c15a6a8af17a2dc6d8e31524786a8e71a62dc950bd1ce38ca10d910238c6d8d528c1b2538951821bc708ad0b72f4518a92942946a8db2fc354488a912a2b4c7)
closed_63_23)

set_option maxHeartbeats 8000000 in
private theorem closed_63_25 : ClosedState 63 238 (0x100000000000008000000000000000, 0x400000000000006440d0020000000000000000000000) :=
(br 101
(k 6 20 0x18e3642dc950921f4688810c70fa244618812346d8ab05a98e3649d0d927c15e35cc71b24582c44189f31ca117e0fa25cbb1c62f4708d3)
closed_63_24)

set_option maxHeartbeats 8000000 in
private theorem closed_63_26 : ClosedState 63 238 (0x100000000000008000000000000000, 0x400000000000006440d0000000000000000000000000) :=
(br 89
(k 7 25 0x2346284896a214354ad0d70c718a578770f60a42f8b615a618314d92943646a8c718a30c830d525431c508c11a24e8618e30ca478688c51864d835cd928c31c688a32fc354538d11362fc6192e0c7364609561b2304b10628c3364b709d0ee2544b9c236c31c488e310229c22c5d14625c708c11b65d86b8af1b62ec4f8ab1c2344cb)
closed_63_25)

set_option maxHeartbeats 8000000 in
private theorem closed_63_27 : ClosedState 63 238 (0x100000000000008000000000000000, 0x40000000000000644090000000000000000000000000) :=
(br 102
(k 8 31 0x952ec308d90bd23c508b71261b43646895a1aa5485f85f0f22844a8d515a24c5d8d32942944a8ad1a22fc7b04a97639c6c90e0a21ac278e110e1b4568d31762fc9b02ac9d0c61dcbd0a22b4688bb25c2ec6c96a1a21b43d82d142294438d515a4f8508d10d227c6a8d31c22a45d94613a354438d917625c688770bb23c21c4b9362fc2345286f0d62544e8d12dcb302fc8d2041a89110e15c3e86f0e212c4c86108e2d4048ad1ce1264d89f0d21b42dc5912a3846983c89d10211c5689f10e1bc368e11a6528a3152628e3)
closed_63_26)

set_option maxHeartbeats 8000000 in
private theorem closed_63_28 : ClosedState 63 238 (0x100000000000008000000000000000, 0x40000000000000644010000000000000000000000000) :=
(br 103
(k 7 28 0x9b1845f86312e134388d118e38c2fcc10a91424a85f93a0d51321dc6113a31c318e31825784d8e327c38c6a9461ce618618bf1a24186186f1522044e8d1294304618831a63348b0bf18e34c2f86b0b62543b89f0c715e3e8c31163444c91a36c1a65085f0c6124458c31462a44b85094a09734cbf13239c6896219a1c4468c3162344b30a914a2cc5f8b11b63448f0a31523345d88112e0f42a8db1c6344b70af1622945f8c31a26b8cb)
closed_63_27)

set_option maxHeartbeats 8000000 in
private theorem closed_63_29 : ClosedState 63 238 (0x100000000000008000000000000000, 0x40000000000000640010000000000000000000000000) :=
(br 110
(k 7 21 0x19e668d91ae19a384a30c31bc364b50b719e4b8b30b30c633c578530e6314548f62ac4d86b8b30d932c2cc7b1622ac4d8e127c3644c8411ae28c4989b16243835cd929c12425c4a8610de264528d93342b8ab1ae33c708a920411635c308811626c97a2b42ac4e8c51263844b87d1526085e8b11666d8d5)
closed_63_28)

set_option maxHeartbeats 8000000 in
private theorem closed_63_30 : ClosedState 63 238 (0x80000000000008000000000000000, 0x40000000000000722b9c808000000000000000000000) :=
(br 97
(k 6 21 0x5c8770c21cc4b8650c61d45387d1363341be5887b15a20c538cd25428c6f8e50f63344d97a17a2c4668992ac2f4588c119643815a4c8e1172729261ba5d85c8c11962ac5d9521ba32c728a919a458a5)
(k 8 22 0xb71722c46e8d532c5089b04786d1021ac5c9965a837ccb102214508731362d47293e13e2547285f0da3546f8a7136162478b53345e8728bd0c22846088f14a1c25b8d528c3844d8bd1aa1ca6585a9322447b0658dd1c2728a119a2446a8bd05399a3045a85f11232c408a91c2284b10cb264ab09b09b2c44e89114a3544c8728b1172264cb1c24382c463152384728a512237c5085e8df2dc37cd50518a932c5b93a3348b0df19a0ad156658e1394328478ad2c44389b0e11f416a6087b1023749513e1be2b41e89b20c528d50a90da304288dd0aa27c7089b1223549d09d12a27cb908113a334398191322ac3689107237c518d52dc9303e8830ee0e4488b111208c328b714e2f4c11be1be2f4709161aa3047b16a1aa558a11ba334bb))

set_option maxHeartbeats 8000000 in
private theorem closed_63_31 : ClosedState 63 238 (0x80000000000008000000000000000, 0x40000000000000722b98808000000000000000000000) :=
(br 98
(k 6 16 0x22c668e1162294539863544f8c10df14a30c5e899142334bb06f97217c5e86513a418608d51762a45e8a5106558668771522946a91e1be2acb50cd11e2c45587092227493)
closed_63_30)

set_option maxHeartbeats 8000000 in
private theorem closed_63_32 : ClosedState 63 238 (0x80000000000008000000000000000, 0x40000000000000722398808000000000000000000000) :=
(br 107
(k 5 14 0x314c12ec668cb14e23c5b8c306318645829c6289d3046690624c5182c4e113228c9f)
closed_63_31)

set_option maxHeartbeats 8000000 in
private theorem closed_63_33 : ClosedState 63 238 (0x80000000000008000000000000000, 0x40000000000000720398808000000000000000000000) :=
(br 109
(k 7 25 0x6f8d51561be214751ba2f46582f4e51be5185c8dd17a264a906f93232c5c86f85a15c1c8450971742886f0bd1d44289a1be1d45d8cb1aa4386f9221be2f4308531ba224358d52041967293a0bd3946f96e14e1bc658b71ba2e47b0bd1ba2a4368b71962748b0e52543949f0df15223c6a8bb09d20c4f88b12a498d7)
closed_63_32)

set_option maxHeartbeats 8000000 in
private theorem closed_63_34 : ClosedState 63 238 (0x80000000000008000000000000000, 0x40000000000000720398008000000000000000000000) :=
(br 95
(k 6 20 0x4a8608ab29c3689d14a3545e89b1221962a48f13224c2446f98a1ca508708a313a32c548bd2d437cdb05c9be32c4e90e35c22c4989b09325422c608d71423d8608f220c2e4629320ee384ab0c128cbb)
closed_63_33)

set_option maxHeartbeats 8000000 in
private theorem closed_63_35 : ClosedState 63 238 (0x80000000000008000000000000000, 0x40000000000000720298008000000000000000000000) :=
(br 104
(k 6 17 0x334cb1222947088f1ca1961cc4d8cd17a538b70a517a29c2dccd1c25582ac6b98232c5b8f616a1b44588114a3846b8ab24c384528b717a2743d89b14e5186689921c2acd504d1522745a8511ae5f8db)
closed_63_34)

set_option maxHeartbeats 8000000 in
private theorem closed_63_36 : ClosedState 63 238 (0x80000000000008000000000000000, 0x40000000000000720298000000000000000000000000) :=
(br 87
(k 7 19 0x17e518d51822b4548729c219a6b85c8c129c6282b4e519a354314c114e18c8306b8a5344708c510e2b4728cd22c13e609621c235c3687d15a2946a89d2dc334448a51c23945b8dd2ac4882546b88910e27c158254751e4489823345886b96e374bb0ad0822ac6089d0ba2fc408e1146618db)
closed_63_35)

set_option maxHeartbeats 8000000 in
private theorem closed_63_37 : ClosedState 63 238 (0x80000000000008000000000000000, 0x40000000000000720218000000000000000000000000) :=
(br 103
(k 6 23 0x61877176186384930c606f9725d8811c24a87d13e32c4e87b0cd1864388b16a2fc26c658b53946b8659621be3945887d1ae2d45d92e28c162729a21be2e4568bf1c224c518d518a30c6b91e15a35462895172384a1)
closed_63_36)

set_option maxHeartbeats 8000000 in
private theorem closed_63_38 : ClosedState 63 238 (0x80000000000008000000000000000, 0x40000000000000720018000000000000000000000000) :=
(br 105
(k 8 27 0xdb26c568a70db25c5188509b1462b47b0bd2ac2f45b86f0f609b2f4bb08e1ac2c8651562646085b8991dc6b9221b64985389319a408cb05197a1d46b8cb344156344bd16e35c28c8118632c368cd22c3444488115622c6f8db27c2dc4a87b14627c308331822e44d86d8b92642dca710222c569420c237c488850bd1e42f45d1021b4688a312617a26c9f1725284f8ab14222c528911a24385d88b156284518870c619c4986f0fa1ec4b89f33c3545189107a1f4428630da27c6d88f1ae344528ad0db1a253883186578e5)
closed_63_37)

set_option maxHeartbeats 8000000 in
private theorem closed_63_39 : ClosedState 63 238 (0x80000000000008000000000000000, 0x40000000000000720010000000000000000000000000) :=
(br 99
(k 7 26 0x58986244498950931dc2285d0c312632c8f093186198498c31f430c7289b29432c750b71be374618db122398558c60ad1b6618b71222d43189b2f45f85889d0fa244438c317a2b43784f1b63745a952196394568dd0ad1ba2a4bd15e2fc4d8df20c36c6f8630b2628418a90a932c5e8b727c2f4658d113e1942f8871b626c578e534c34c5288516222c5a8c51be1bc408631522fca10d133c214548dd16a5d8e1)
closed_63_38)

set_option maxHeartbeats 8000000 in
private theorem closed_63_40 : ClosedState 63 238 (0x40000000000008000000000000000, 0x4000000000000079015c998000000000000000000000) :=
(br 89
(k 6 21 0x274358db112234c31ba1ba38c6d97a1ec428ad0e327c17c4499e19635c4b8b519e4382a4dd28c32c569b219e478608df1ba33c6c9361b230ca505499623c4d8a31be1546e9161962b45a8971123046e8db0aa21495)
(k 8 26 0x970cb35c3c8d90a91ae25c6c8db13e1d42a87d0ce214c30690e6184428370d725c26ca30a9132224cb0ea1047187d30417a6184f15211c658cf10a3644e8ee0972f4348cf18238c428631b2498618a137c29c24c338851321f420861182204288df19e618e32341c65e9ba1422246186a8cf35c718a713e3746d96a0cb11a29c3b8df0d21cc2145f0a21acc31b63546c8cf146374830c30c333c304831aa284ad056986374678d50cf1be1946c8dd0cb2d46d9361ba498a12ac0e3132428d930c6a8cf1ba1ae3743187b142144338892f430cad1be52835c5097a2d438ccb0c31b6374770e324c36cd5156186568618cb3648b0dd106234398a71ae29435c538bd0d72d4418df1c6294c115a4781166598635c428db14237427c6b8db2d495))

set_option maxHeartbeats 8000000 in
private theorem closed_63_41 : ClosedState 63 238 (0x40000000000008000000000000000, 0x4000000000000079015c918000000000000000000000) :=
(br 91
(k 5 12 0xa7304719ba30c15a2a4c30fa2accb0dd22c4a8609b61c6478569aa19636ca1)
closed_63_40)

set_option maxHeartbeats 8000000 in
private theorem closed_63_42 : ClosedState 63 238 (0x40000000000008000000000000000, 0x4000000000000079015c818000000000000000000000) :=
(br 92
(k 7 18 0x1821ba518810e63646a89b0db1365e86c8e31ba35c870d724c27c5086f09a2f4438dd22c56828cd71b226c4e8ad1aa4b86d8c11863646e9561823644e8bd2cc13e418dd17a2846a86a8de1c64b8950c32645688b0e32acb70458ab30c5689516e374df0bd12e2d46b89915a26c8f)
closed_63_41)

set_option maxHeartbeats 8000000 in
private theorem closed_63_43 : ClosedState 63 238 (0x40000000000008000000000000000, 0x4000000000000079011c818000000000000000000000) :=
(br 102
(k 6 21 0x132184339961d44387714a33c6e8b311235c5086d87714a27c5997a19e35c4f8951ba2cc930b31122b46a8d723c4d86d8811422b4ab0dd1ae5c8e3)
closed_63_42)

set_option maxHeartbeats 8000000 in
private theorem closed_63_44 : ClosedState 63 238 (0x40000000000008000000000000000, 0x4000000000000079011c810000000000000000000000) :=
(br 87
(k 7 17 0x18633c528448b92cc7186b8e31724985696a1b638c8f05c9464d8678c320c1165c8b51266a86785b1321863d8871662244181596a1aa2047193623ccb0e31b63346184c9961724186d9425b81e84d0ba28c3e88919e30c658230b90ca5a86a8b526c5287b1ba558d9)
closed_63_43)

set_option maxHeartbeats 8000000 in
private theorem closed_63_45 : ClosedState 63 238 (0x40000000000008000000000000000, 0x4000000000000079011c010000000000000000000000) :=
(br 95
(k 7 21 0x4d8d517a22c6b86a8931c635c349423343543488d19e3c8618ab1c64082acd91c62f4890f623c3647188f11629c3649b2d46f85e88905599637c6798635ca90bd1522744b8931362846b84d9aa23c30c6f956334b90d518633ca50891aa1d46b8b519638c6f98217235c6a86196e2946692a0a930c6785b9562944a88917a5983d8549862545a8b3126364af)
closed_63_44)

set_option maxHeartbeats 8000000 in
private theorem closed_63_46 : ClosedState 63 238 (0x40000000000008000000000000000, 0x40000000000000790118010000000000000000000000) :=
(br 98
(k 7 19 0x6c9c65b8df1361f42dc871461be33c558db3042e44789d0de3746c85b8c138c830a3142304438cd29c16e6c8c11c61b23e87112a37cbf0e32b428c6086b11e33417cb715a2844385f9c64685f8c30ba3645387d0a21845b8db10a23c4686c92e27c568dd2f4364af)
closed_63_45)

set_option maxHeartbeats 8000000 in
private theorem closed_63_47 : ClosedState 63 238 (0x40000000000008000000000000000, 0x40000000000000790118000000000000000000000000) :=
(br 88
(k 6 19 0xa718a518b736c2f46c8d72e436c890b91ae29c2e8bd11a17c2d90a2fc548cd10e1b22f45f8d72cc5585e8931b620cc115a14622c6c94a1ba36cdf)
closed_63_46)

set_option maxHeartbeats 8000000 in
private theorem closed_63_48 : ClosedState 63 238 (0x40000000000008000000000000000, 0x40000000000000790110000000000000000000000000) :=
(br 99
(k 6 19 0x608d51ae1cc448609722545b8ad1860dd214578a113641815e568b738c678d518a3748d0b923c374508718c33044788d24c588528c31625582646a95e35c6d89d17a224cb0e314a2ac588cf1965985886b9822e4bf)
closed_63_47)

set_option maxHeartbeats 8000000 in
private theorem closed_63_49 : ClosedState 63 238 (0x40000000000008000000000000000, 0x40000000000000790010000000000000000000000000) :=
(br 104
(k 7 23 0x410fa234c116e254c30f62246f8c71ae28435c508d91be23c3d9360fa32c5093a0cf30c638a11ae438d5042986284458390c22a44e8711121ec478d91463546e94a1162dc438df12632c4d96a0a116a2b4398811a43e8a711e2243d8410d729433ca313630c6c95e11e28c208ad0f615a5289d12631c6b96219e30c2e88b15e2246c8d716a2942949d0dd27c4d8b114631cb30690ea27c528990f6204448dd16235ccd)
closed_63_48)

set_option maxHeartbeats 8000000 in
private theorem closed_63_50 : ClosedState 63 238 (0x40000000000008000000000000000, 0x40000000000000780010000000000000000000000000) :=
(br 112
(k 7 24 0x8d15a1dc278a5152344668891aa37c35c6f96215630cb50db19a30c830db19a4785c8d11aa37c930c32cc0ab354a104a134468770cd1be2ac9316630cbf0689be35c4088f15a364668db22c2fc618d10b32b4548a51b25785a93e05a9aa508598cd24c5885590a126478af09337cb70ab1722d45b8630f635c6188d13e2b44487914a37cc109d15a1ec2285c90e172578bf10626c5888918227cc5)
closed_63_49)

set_option maxHeartbeats 8000000 in
private theorem closed_63_51 : ClosedState 63 238 (0x20000000000008000000000000000, 0x400000000000007c0032800000000000000000000000) :=
(br 94
(k 6 17 0x10e22c4e8bb09d1123145d9ae374548a30f60d716e6c8df0e6528af13631c364528730fa26c578c72d42ac6a8b51663441e4a528437c2e89f0d635cb905a98e194168550de1c43b8d517637cc1)
(k 8 24 0x354b306993a1ac598cf1c25b86c8f60d52843687b136374870d91a6538698d913a1b43449f14e1ec6e85b8ab14203c208251261ec6a96626c3a94a1b24c8344b731c31c8b1520c73644088315233cad0c70c722c5486393618e4c8db2d418e5b8ad1c209713e6c8791aa33c3689b28c364428dd10e31cb30d723c5486e96a62834cb71aa2b44f8db1c25c86a8488b91c25685a8e11a65b82b4d928c3846a8b927c364af1ba5d84886d0ba33c428c71722b41644c8b71aa15a33c9121c6d83c8e11721ac5b8cf11e0ea184568a51aa5182dc8d21c6d95e1463545694e15a5d982142344568850ad2243448d0559a22cc9119e2a46a8991761aa33c638bb2d4294548bb18e3548305d9aa33c688c71b24786c916142214488831562d46e86b15222c528ad2e4df))

set_option maxHeartbeats 8000000 in
private theorem closed_63_52 : ClosedState 63 238 (0x20000000000008000000000000000, 0x400000000000007c0032000000000000000000000000) :=
(br 95
(k 7 19 0x7d3146c8910a12e42ece11b634c6b8df0d917237c3286b1b635c6988d0d31ecb71061b21ec5d8430ca34c478831be2b4a30a116a3846d94e0c71a65083d146244448b51662dc6b8df29410e6c8b91b6384ab09d15a294af0c70c60c44e8b7132314244870df2941726f8f618a5986f9ae284284b52f415a608c51ae2d4cf)
closed_63_51)

set_option maxHeartbeats 8000000 in
private theorem closed_63_53 : ClosedState 63 238 (0x20000000000008000000000000000, 0x400000000000007c0030000000000000000000000000) :=
(br 97
(k 6 21 0xc710a25c4789b1ae6f8b710217a4f8cf1a21be6085b8ab13e144308671022242f8cf1a2438e10c116e3844f8dd2ec1764294e16a31c4f8bb1122ac708cf1ba21caf0df2fc628db)
closed_63_52)

set_option maxHeartbeats 8000000 in
private theorem closed_63_54 : ClosedState 63 238 (0x20000000000008000000000000000, 0x400000000000007c0010000000000000000000000000) :=
(br 101
(k 6 20 0x688990df234458c706c8c71423442d8ab0e6068a310222c6795a1aa2b49317e0df1465f89b176374bd0ad17a608558df1aa548638810aa1d4298ab15e3546987d0ee2a43586996e24c4b8c11b65c8c3)
closed_63_53)

set_option maxHeartbeats 8000000 in
private theorem closed_63_55 : ClosedState 63 238 (0x10000000000008000000000000000, 0x400000000000007e0017800000000000000000000000) :=
(br 93
(k 6 18 0xad2142a4498ea1bc5a85a96632c538448cf27c29c448d716a408578851522d43e8d7126364a51460d310e568a70be1e4588b51ae1f44f8a91465b8688cd15e5586992e0df14a678d71965c8dd)
(k 8 31 0x688dd1b207311a6c8d31ba334cb11e0a12b42f86911a2444182f0b21dc3a8930a10f2204238410ee1ec2c89105e1843a89327c4d86589513a448db1ba344548698df1462a44086312636c6e8d125c095364d51ba344488a921cb309b0f22a4598870ad22c3649f1ba36cab06695a2cc418a50ee27c6d89b1ba538678cd14a1543d88514629c5589f15234433c871ba24cb11ae03a89d1a2678b3146568a919635c4586694e19629c5988b152438659562c4498d92bc14e1ec2687111e35c3187310617c5689537c6c8af16636cb50d315237c6b8831ba15237ccf0cd36c22c5a8a72ac4b833cad10617c1985d0ea36c4a8a512e23cb30d528c33c668ad10e35c5a8a911e22c6e96219635c6a8d31622d49306e9a632c548a71b62046a93e19a36c5488116a28c4985495a5796e1b22ac5b8a30a32cc548b504692a28c8b0ea36c5786f89519625c3c8b322456835cd927415a6c8d529c37cb1136374b9))

set_option maxHeartbeats 8000000 in
private theorem closed_63_56 : ClosedState 63 238 (0x10000000000008000000000000000, 0x400000000000007e0017000000000000000000000000) :=
(br 95
(k 6 15 0x14236c6f8ab17228c37ca90db19e4886995a126598428d72ec24c509621be334548bb15a2e45b87b10a36c5896a1be3344a8971723546d94e089334698771722ac498b11b635caf)
closed_63_55)

set_option maxHeartbeats 8000000 in
private theorem closed_63_57 : ClosedState 63 238 (0x10000000000008000000000000000, 0x400000000000007e0016000000000000000000000000) :=
(br 96
(k 6 18 0x354518b31ae1ae374bb1060cf2546b8bb22c35c6e8ea0cf32c7906b8dd1dcb10d71ec374679221722ac598bf1121e4b70d51561c4178b71662b45d93e05f33c5b8d7294234528ad1462cc6e95e1665a8df)
closed_63_56)

set_option maxHeartbeats 8000000 in
private theorem closed_63_58 : ClosedState 63 238 (0x10000000000008000000000000000, 0x400000000000007e0014000000000000000000000000) :=
(br 97
(k 6 12 0x5f8d10cf1ae6583387d1a25686590619e558b30d730433c2a8a717e334af0568ea4f85d8db166364b50c11662e4b7)
closed_63_57)

set_option maxHeartbeats 8000000 in
private theorem closed_63_59 : ClosedState 63 238 (0x10000000000008000000000000000, 0x400000000000007e0010000000000000000000000000) :=
(br 98
(k 6 20 0x9d364668a50de25c3c8b317e0dd334b706199a364ad1aa17233c2786108618c4b89f1462944e8d50bf1aa2e49b15a1aa2b4b30d51f4418dd3042044484f12e2dc15e489822144d8c3172374bb)
closed_63_58)

set_option maxHeartbeats 8000000 in
private theorem closed_63_60 : ClosedState 63 238 (0x8000000000008000000000000000, 0x400000000000007f20b0000000000000000000000000) :=
(br 97
(k 7 19 0x17621c4a87b0be0ad2e4bd1260c516a6e93627c1765c906334374b71ae2fc136374d325c35c6e8a313225c2e88304886b2f4428b5176374b923c25c5c8b515220c3e865132334ab0d91262f44f88d16a3742f43388313e5c87310a25c6b9661ba364c7)
(k 8 25 0x29c548d11ae284669aa374568518d10da1cc3d86b10e35c14a69942122344479763542ec5294e2a4bd0730963546985691213434c669161aa5187d13e2a40ea354d115227c5097614e2b4811ba5581566c9a22f4344a30dd2ec4784488f12a508a518a5884489b15224c4f8a11562b4588589ba1ba539660d50e226c588950e620c5389f344598dd10a264628d706897a24c568b31322845f8c51ba5d96a17a2943e86b15235c374bb122254498c50668d7344528c51762a439885204294699420bf364588dd152224509660d11ba6992e0bf106688dd14225c3e86b1665596e11610a34c6a85506e17c5b97a17a528458bf1dc4f8a90d528c398950dd2645085e8d513e0ac3786b19a374c50dd18a478374d90ee0a42b8c50b61cc4688512e4186e8a71aa20c558a513e2a433891142598428dd2ec1766a8c52d4b90284498d7344598b922c5d8508b90f42786d10a25c5a8190e6364c7))

set_option maxHeartbeats 8000000 in
private theorem closed_63_61 : ClosedState 63 238 (0x8000000000008000000000000000, 0x400000000000007f2090000000000000000000000000) :=
(br 101
(k 7 19 0x4f88912a26c5f88f17231cb110635c5e82e4b117a4885c84f8b918e588d72842245186f13635c6987d0ca1cc5f895172364870b114227c2b8b910e28c6e86b1b21cc6986e8b517a538b318e5585e92e0c72f46e89f24c2542c89f10e1345586b12e35cc3)
closed_63_60)

set_option maxHeartbeats 8000000 in
private theorem closed_63_62 : ClosedState 63 238 (0x8000000000008000000000000000, 0x400000000000007f2010000000000000000000000000) :=
(br 103
(k 6 21 0x1526a8990aa1a43e84b19c3c86c88634c438890d918e154428d31121d4518bb102374ab0d31ec24c4c8c30ea31c2d8c510221c5d8770aa3348b0d326c3742cc8118e1746291e25c2d4d10b51522e4cb)
closed_63_61)

set_option maxHeartbeats 8000000 in
private theorem closed_63_63 : ClosedState 63 238 (0x8000000000008000000000000000, 0x400000000000007f0010000000000000000000000000) :=
(br 109
(k 6 18 0x1e432cb110e27c4488b10631c6c868946354354bb19e2ac2146c96e16e2ec658d52842fc6887b1462dc548b129c21449849885314558d50d5284518cb14e33cb3)
closed_63_62)

set_option maxHeartbeats 8000000 in
private theorem closed_63_64 : ClosedState 63 238 (0x8000000000000000, 0x400000000000007f0010000000000000000000000000) :=
(br 111
closed_63_63
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem closed_63_65 : ClosedState 63 238 (0x8000000000000000, 0x400000000000007e0010000000000000000000000000) :=
(br 112
closed_63_59
closed_63_64)

set_option maxHeartbeats 8000000 in
private theorem closed_63 : ClosedState 63 238 (0x8000000000000000, 0x40000000000000000000000000000000000000000000) :=
(br 100
(k 0 0 0x0)
(br 118
(br 114
(k 7 25 0x18e2c45f8e10e123c6c86793637c1526189b18e29c6b8e63543846194a18628c688e10f61042a8a714a35c5886598e37c870ad14a28c448b11c2344970a5186384ab0bf1be35c63889196598708559b22cc478c71ae5c8418c71662e4548a31122c4688df1c26085c9321962843088911e29c348b11822944d8b310a31c6c97a334364708d1182182598d51be214364ab19a4f85a89911a2842846890e2ac32cbf1b2384af0e118233cc5)
closed_63_11)
(br 117
(br 113
(k 8 28 0x19e154a106894a33caf1b235c304518a52dc3146789d08e26c698d70de16c68912182314508d119e4382fcd91a233c9109d1222bc698d12ac344678c7264314c31be14a2b4638c52e4658528df172244558e119e2746b8d918a32c7d0af1823646887512220c708cf156468970871be3445194e17e2844c8b915e37c5389709e1943b86d18635cbb0cf1ae3846c89d0ad1c25b8971462ec6993e18a25c538a518e35c6f9521ae37cb30518d127c398a90638ce488771763045789d156364264508730ee5f86f966314bd)
(br 112
(k 8 24 0x13a2b4698dd16623433c8f0dd2ec28c4988907234c678871b25787b0ad1b233c598cd22c2b4458d91123344893616628c498b71764f85b8d51665589708b1b233c6189f156418658c31b23344f8ab12e34c5194e1b22b44e8dd09f1ba2344e96625c6985b89f08e25c258d329c950dd19a33c6089111e29cb105899e2bc558c312e29c6e9721966f833cc513e364598ab0cf2bc5c8df162508438b116620c4b8911722b45d8df2a42845889112e1bc2989b11e1ec408a31a62b45d8af1862ccbf)
(br 95
(k 8 28 0x1521cc6989b14a608df05493a26ce91ae07490e34ccb0d32846d96212a2948109b1523a4910711ae36c738739821ec6988123c2944585f1a62246b8811b63b8688c719e2c4388551ae36c830e71520ac3787b0e21dc168830b22647494e2ec3442387711236c7495e1ce3a4529461d226436c7714232c148a9102152638658d126c2646395e18e3e86f92234c36c749625e8970b11821cc418a30f62245d8d31d2568568e736439c5e86315217a3b8890bd2bc5d8a111e3645187b19e1be569561b62544488b14637c37cbd1b22acb30cb14e1ec228891b22cc4b8df1b639cc30618b312217c558db14223c379b23a45287b12e28c698951be39c5696e1d221c328d716e1d25988911e1ec32c4c92a284224598b628c5686d12e2eccd)
(br 89
(k 8 25 0x344448334a71362244b8a31a63449f0d128432c318d31423a44596217a6d86085386d14a2f4451a23342546e8be1166c90e1ae32c4a86312e4983a4cd17a13c4d92212621c4a8a31b225c698db1421424888914a1bcb70d512a2c4668dd0ee2344e86a96e2444498a16229c608db08d2dc4b8d31a23548f0931b205c4489116e3742448714225c6984f1b6558498910a61dc6582f11e26c268d11ba638498ab13e2dc638d51ae36c748730da25cdf0b11aa36c6f87712235ca90cb1ae36c538a118e3a4478d12ec2446287710212a3142e8d52f44e88d1960d11249f0d1284448d92bc19c2c49d15e2243349f1561c4438a91b61f4608549be25cc3)
closed_63_20))))
(br 116
(br 114
(k 8 24 0x16e2d4538cb1861861e4248731962a4e30c316a38c568d11ba3d89d0cf1862d45b8dd27c33c6a8e328c35430cad18a2d44e8d91ba418718b51061a4208d51a228c6791e0ad30c6588f0cd2dc4e8691ba354ab0c312a1f42887b03a21c498dd19e28c4f8ab15a344718d525c38c4e8d516a25429cd911e374a50cb11e33c6e8cd16e16e4e82d46925c294950cb19a578a313638cb30ab1c62f46a8408a12943d8468a9142578628b723c334930d519a4b8b32fc17e2945189f12e30ccf14e2cc5a8e318a2ac5e8dd30414a678c11522dc578ab1b22d45e8c517e5886a8b112a38c5987d1062dc628851561c62544c98618a5f88f13a32cc7)
closed_63_29)
(br 115
(br 113
(k 7 26 0x14a284076638e119e2d42f95a30c4c86389b0ea274708f628c0af304871462ec8511e08f3044c8c310e1944d8ad24c2ec618c117e5b830c5b982224548bb1421865289b14633c8315635c284d305f9822dc568b51222f4629720bf15a608bb32c314418a11522e47089d17635c9707098e34c9f07d17e0be5c89707a23c558a113e35c568e129c6d8dd)
closed_63_39)
(br 114
closed_63_50
(br 113
closed_63_54
closed_63_65)))))))
end Case63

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro p hlo hhi r hrp h3 h16 hx
  have hp : p = 61 ∨ p = 62 ∨ p = 63 ∨ p = 64 := by omega
  rcases hp with rfl | rfl | rfl | rfl
  · exact solve_one 60 (by decide) (by simpa [Nat.shiftLeft_eq] using Case60.closed_60) r hrp h3 h16 hx
  · exact solve_one 61 (by decide) (by simpa [Nat.shiftLeft_eq] using Case61.closed_61) r hrp h3 h16 hx
  · exact solve_one 62 (by decide) (by simpa [Nat.shiftLeft_eq] using Case62.closed_62) r hrp h3 h16 hx
  · exact solve_one 63 (by decide) (by simpa [Nat.shiftLeft_eq] using Case63.closed_63) r hrp h3 h16 hx

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1.result
