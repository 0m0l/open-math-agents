import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Proof of Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2
-- Credit: @GusEllerm

/-
Branching certificate for Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2 (single unequal reflection pair at p ∈ [9, 10]).
Lane-parallel bitmask unit-propagation engine with mirror folding adapted from merged
Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2

def F0 (P0 : Nat) : Nat :=
  match P0 with
  | 8 => 0x3fdffffffffffffffffffffffffffffffffffffffffffffffffffffffeff
  | 9 => 0x3feffffffffffffffffffffffffffffffffffffffffffffffffffffffdff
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
  · have hall : ∀ y : Fin 238, (0x3fdffffffffffffffffffffffffffffffffffffffffffffffffffffffeff : Nat).testBit y.val = true → y.val ≠ 8 ∧ y.val ≠ 229 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · have hall : ∀ y : Fin 238, (0x3feffffffffffffffffffffffffffffffffffffffffffffffffffffffdff : Nat).testBit y.val = true → y.val ≠ 9 ∧ y.val ≠ 228 := by decide +kernel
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




namespace Case8
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 8 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 8 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 8 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 8 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 8 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_8_0 : ClosedState 8 238 (0x5000000000000000000000000000100, 0x2000000000000000000000000000000000000000000000000000000000) :=
(br 88
(k 7 22 0x6a9214a4a08a720a0a68f25499615e6486598e18e528b921a1fa2146a9351524a86f8829524f8225752d42e44a8d71aa434990b90931724a8a92025049d063895176314df1aa508cd09d0f22ccbd04f9963f45392d2323145e98217a254ad)
(k 8 19 0x1662242eca91a26a823c8e9220ea4a85991236cc9089192404688d721a46812d1ac490ea6888921a4c8324869120b3324869263446d96a19e2d44f9211a26684f8bb1b633c968a91a22fc24cb51864e86a91119a324828928d51922649506593a3453d3043542fc949351e41fa3c90920e4887106d94e548c90792642648493a26a6097a09f16d2545489b1a688888932324244668bb19e9a86f97a5c86a8639764143555510a2aa4154d19a20a6086a9926286d9711be3043045e97e0fd2f4628d119a4685e8bf1a24c86d8c54143452912512a6a94218a3248e8638bf2a43548520a14e2fc8f0c5284434549322f45a826a4a8bf1d464905304304b70cf1be34c628c92e436cc32941a6544591520a9325012ba08b3248087f0649365545f94a2e4bd0558bf2f4951121522946498a23a4046293a334ad))
set_option maxHeartbeats 8000000 in
private theorem closed_8_1 : ClosedState 8 238 (0x4100000000000000000000000000100, 0x2000000000000000000000000001000000000410000000000000000000) :=
(br 86
(k 6 15 0xe309a414679291aa408305091f2315350d326a304950c712e50466992096a2a4696a21a274719722c430c989c226230cbd)
(k 8 19 0x19a212354669422624e44485f942334c10a10d1474478c919e354669221ae32c6a87199a23c2451d2a417e384c11aa166454679221aa6689a9051aa548cb192428142638a91a2aa8598911524984b8af4943849f2d4304448af09b14e4b55516a19a4b4930c116a4f9191c23546498a0ea22c4c4c51311521523148f1923547c99a18a3e4455732d4c491921a4147091a21a3846889b17e3543344f8bf32c929052124e826d0924238c2129a8cb1c62ec5f952212b287c93a24a2d49f252314b9066aa21823346a91220419a508fe0cd284a328a19a4e88d082982334a90bb20a5a8c51725e80c26a9764446892918e2d435c9a8b34944545391a33c434688a73242a45b8b5252274b91c6192608668d52425e8e1254324498f918a2ac2a44a8b529a31427511252384c71a22e4b1))
set_option maxHeartbeats 8000000 in
private theorem closed_8_2 : ClosedState 8 238 (0x4100000000000000000000000000100, 0x2000000000000000000000000001000000000400000000000000000000) :=
(br 76
(k 5 14 0x9b13a2dc548d118a2f46a8f91491c69899a424708b1)
closed_8_1)
set_option maxHeartbeats 8000000 in
private theorem closed_8_3 : ClosedState 8 238 (0x4100000000000000000000000000100, 0x2000000000000000000000000001000000000000000000000000000000) :=
(br 82
(k 5 11 0xa91124343f89f34c4c45f9051c2484699821a633c4295a314648b1)
closed_8_2)
set_option maxHeartbeats 8000000 in
private theorem closed_8_4 : ClosedState 8 238 (0x4000001000000000000000000000100, 0x2000000000000000000000000001100554000100000000000000000000) :=
(br 92
(k 6 17 0x12e2b49c89d38424c8c9f2554b28d30e31a69a8ed0bf2724844f9961da29c4f91e23a2747689f2641964245f9262645b89f1ca484950d31c2528fd)
(k 8 21 0x988b507553428c7287c9963e8638e117a4487ca4227254c9894d4f427c638931763e44e97e2223944452101fca690e3aa12474a702123aa6a3944e9261c65b8a90b72ec32c9f17a4a8fd07119623c538bb0d32548ea0a15512638cbf1c2224374a71ae9682a4dd0a95342428c9312f449853a5a302484968dd2ba3e8fd18e1c238cb50bb1269286e8e1165524828e327432c708d727cb10c71c20a2204458e12f4718e516a14638c3e4bd20aaa83e91118e474ab0f92c4ad06f97e3942a45e9152a2474908e525434c5f9114f4254444932c44445d8bf1ca3f4a70d32b48294a0f22d27c8bb1261c23745d8bd28c4e4d709517a484a488934c6f92214624414a2d511394374729624f42c5050e32f432c4f8bd1ca2125b8af25416a588d713a2f4890a92fc558fd2642c425c6e8fa2724f48f14e1ba32c89023cf9554888b514e3746995a27a34c58891264ed))
set_option maxHeartbeats 8000000 in
private theorem closed_8_5 : ClosedState 8 238 (0x4000001000000000000000000000100, 0x2000000000000000000000000001100554000000000000000000000000) :=
(br 80
(k 5 15 0x26a2f50920a1a6225211052a44f8c71da1c65688b1be3747284c91d1ae3e539)
closed_8_4)
set_option maxHeartbeats 8000000 in
private theorem closed_8_6 : ClosedState 8 238 (0x4000000000000000000000000000100, 0x2000000000000000000000000001100555110000000000000000000000) :=
(br 80
(k 7 15 0x4e4db1be5e8e123a18e599051010db2048a8951412945a8e31ca848394df1ba5d82cd3910a2645d8e51c26782f4fd4d42ec568a514e36c6b91d166384c30484bd34c6d8e513217e9c8b31c2414618dd49410d12e4a4ad34ced)
(k 8 21 0xbf32c579ca374638d71112622045388930c848ed024c46939176658bf1ba4546b8ed2a4166848fd22a244768dd1ae33c890768934242ec8e96e374f91053848096a24a46436c7096a34c374a92741866f84a9051661f24493d34c8080ca6596a504708dd3949907c97e35c6e91920206f186404a91222645d9ca434374888e327c414e12941b65a8e51c218e2247c8e14444748096e1ca37c4c89d18e2a4c30e54340912a2504869c64646598e769050cf0ed19e5a8a71ca8487090123209b3b4d31c65295a252424ae81364145a9314242510940416a414d31c63e8bf1012ec91069a9a2fc34c6b8dd1c6569211be548478d708b464598e31763c84247295a1a65b8fd224374e10df1123e4519411ae4e8224d30f24847c92a0599ca425011095840926990d186a08e3264bd))
set_option maxHeartbeats 8000000 in
private theorem closed_8_7 : ClosedState 8 238 (0x4000000000000000000000000000100, 0x2000000000000000000000000001100555100000000000000000000000) :=
(br 88
(k 6 14 0x4048c9fa39432c7288f2024649498e3845e90d10d19630c21c850e5574a286d8cb274ad0c30e11b64e8b522a0e537c5b8ed2ec598dd2847c905)
closed_8_6)
set_option maxHeartbeats 8000000 in
private theorem closed_8_8 : ClosedState 8 238 (0x4000000000000000000000000000100, 0x2000000000000000000000000001100555000000000000000000000000) :=
(br 92
(k 7 18 0x4245988c8cf13e204518d337c186678e51f25689489f1ca4c86f8d316a2b4cb061a722b48891d24280827cdf1ca5886f87c9a624436cbf16227c65a4a0a9166698e117e3943f5211f2374679421be15a3f45b9a6162385450b120294839484a021be3f9711ba274a313e3e4bd0df1a62ec5e8888772a48081c8b117a5246e8e34f4a50588e13f4728db0b31b62dca48a534c4746d97a4a8ed)
closed_8_7)
set_option maxHeartbeats 8000000 in
private theorem closed_8_9 : ClosedState 8 238 (0x4000000000000000000000000000100, 0x2000000000000000000000000001100554000000000000000000000000) :=
(br 96
closed_8_5
closed_8_8)
set_option maxHeartbeats 8000000 in
private theorem closed_8_10 : ClosedState 8 238 (0x4000000000000000000000000000100, 0x2000000000000000000000000001100550000000000000000000000000) :=
(br 98
(k 8 23 0xcb1561964b9510df4f4a49351ca5484d8a713e0cb2a4971260e52a47c986408e111117635c948e31c224c8911120a3e42a4828e12243c8558a926a499820d726a548e12025043f5190889fa598931f2588608a9252504304a720a0ea24cb14b4222609da2ba23a8a8fd0df20222c37d492a457836c7d93124cbb232528464e50e131c8d02b480ac2604a89525247c856955176414449824e8568791c23043f4bb05488917a7e8c71c2949220e5136294589860b11b66fa5232c708c11c63b4558d726432c5a8b311125c6094907f1fa1369e9761be9688d1da5c8404ad1fa16a584991822e43f4bb0809be618618e32c4a1)
closed_8_9)
set_option maxHeartbeats 8000000 in
private theorem closed_8_11 : ClosedState 8 238 (0x401000000000000000000000000100, 0x2000000000000000000000000004004000040000000000000000000000) :=
(br 80
(k 6 16 0x5d8d308d1aa3444a8df2941925b9092443446f9363346146a8a50e9504669661252ec7290d192568e1056992334a90d326a384b107292524c398cd1363443445baaa8e86a89d1d237cb9)
(k 8 24 0x544be85687a0569162eca48ca6443943d0bd162289c2166126698748e52429894a04a8e927ca4a122ac5693617a4548685289b17a2c5311e42c43989b09b2b5450b7354384868d31822ac9290e082354539411121362cc6789710d2646a95a0678ce568d525426cb132426c34c9919e1324489c889132568638ab102aaa3a0df3241024397d4743c85f9561c2528d32742f48a89b1622648682f88b34c2ac678953246a8528d525c4347d0cf384910bf24a2c43a49b1761363d85faaa3242c44e8a5166485491c26684d44a89217c27c6797e09217c5f92121a9888a9213347491a12226c5d88a92133421c5b97e6881f42e88a94aa291d14514a2fd550e952421c498cf234688b10a52ac2acbd13125424c9499a19a21a4b88d274b90b912e434708b309495a5644a8fd32420463981474474639a21c2295210c92c42ece91392f4a9))
set_option maxHeartbeats 8000000 in
private theorem closed_8_12 : ClosedState 8 238 (0x401000000000000000000000000100, 0x2000000000000000000000000004004000000000000000000000000000) :=
(br 90
(k 5 14 0x4445c8cf12e13e9889314629c5482957d19a5d8e119510e174bf15a1c23a4478971362eca1)
closed_8_11)
set_option maxHeartbeats 8000000 in
private theorem closed_8_13 : ClosedState 8 238 (0x400001000000000000000000000100, 0x2000000000000000000000000004005500000000000000000000000000) :=
(br 80
(k 7 19 0xa08bb294468991921d2264668c5192578648bb33c34c668bb4d45152916e19a2cc4a5410f21662dc912f42f467925192548494c91b64348493a2aa3148690132c132528cd1924d45b9ca08a234578cb2821c64e97237c3a47c9012822f4b5)
(k 8 22 0x678bb1b627c9c85e9221b62444d8c52ac38c848e52943e49c8d321c17a26cb30bb16427c893842145291a13d2f4314808592145f44689b224cd0b72621f29c8894b44f45184052d2cc1a64295a2f4868b286512e2f45d90d10ea08708cd3322f48691229ce90cb1014b4122295851364f5310c50e22245691a1d238ccd1e44943e82cc9726229c679252aa3947e97a26a2ac9295e648908f90bd1d2314d30cb2942b4928e95543349b0db18a558e11925883a49119e2ac3a56918a1a631479aaa1d25283a44f9a63e4678e51b46d8628db2bc4346989b25a518e12d413e314639a638c32c478892d44686fa5a1ca708928cf32434c7c99a0f2234988b51c258932084a8a27c9c97a1a6294850b318a578528e115e8a9522024c4488cf1112025a8df05495a4c4749c217a384c91a61d26693a075272405110a3112968cd1d2394b9))
set_option maxHeartbeats 8000000 in
private theorem closed_8_14 : ClosedState 8 238 (0x400000000000000000000000000100, 0x2000000000000000000000000004005501115100001000000000000000) :=
(br 100
(k 7 13 0x2bc1fa5e8af1d24886f96a1ca3f4244a0971262968465411565a9121560f64c49116a1be3848905d99a7484f8891c21a4c521423238cb71124c4868669d24e8384559122621849d0e52cc8696126413e1dc5e99a424728b525437c37c9d0fd2651d14513a2cc678991c20b3334e918a38c8d)
(k 8 18 0x37c294469c24643845991911a448204709252944a44489f14a2dc8d3a424a5344a9593a45f8c31a64e83a46d90a488e309f16e24a1ac499d238c9933406530a5b4619a6448828659264c8911c21112944d84d91a3844c8a692629ce90708a73a44889955430c5fa7a1322445d86589124226ce91c227c7192a196869012d424a32ce11a625a09713e6b87512a335091ca44827cd31b6212578cd264718868c32022247086f9f21b6a092212d334e92f419628c599c20e225a9489312e294869a614a414708e51092d4669320b534cf90d31094b4424850cd28c5a9d20cb384988669d21965d8db1c6468529391021b659857a422127490d244c5))
set_option maxHeartbeats 8000000 in
private theorem closed_8_15 : ClosedState 8 238 (0x400000000000000000000000000100, 0x2000000000000000000000000004005501115100000000000000000000) :=
(br 60
(k 6 14 0x679f25a87e8f921a648324fd21232c72912244112255093a48081b44b8a5212a09191f236c40481122668348cd1091b62045d8c911a224334e924c9698a1561021a5091863e43e5111d25e915)
closed_8_14)
set_option maxHeartbeats 8000000 in
private theorem closed_8_16 : ClosedState 8 238 (0x400000000000000000000000000100, 0x2000000000000000000000000004005501115000000000000000000000) :=
(br 80
(k 7 15 0x5388928a6f8d305b9fa35c7495e1d237c24cb33344b4e102ec4e99a748b74748883343c92656484897192192444891c633cc506189114a6f82cca29be32d092f44d4378bb18a19a34ca0965112474931f21be5942795146432c6b8e31d25e90d1c2404b51112aa2dc708348c925c448a50c9434294678e126ce5)
closed_8_15)
set_option maxHeartbeats 8000000 in
private theorem closed_8_17 : ClosedState 8 238 (0x400000000000000000000000000100, 0x2000000000000000000000000004005501114000000000000000000000) :=
(br 84
(k 7 18 0x2125342dc808e333438c849921fa425210891c63349105099a34c71a320509015844899a28c908e32348686192120238d3d0464854747194d12a284b503d8a13345a90117616e3146da3a434618494cd234e90d3146464748db0cd1a65097a1d24a47c87ca3233c90a2a13916e669c219219a3248696672905)
closed_8_16)
set_option maxHeartbeats 8000000 in
private theorem closed_8_18 : ClosedState 8 238 (0x400000000000000000000000000100, 0x2000000000000000000000000004005501110000000000000000000000) :=
(br 86
(k 7 20 0x3d8e90e2848f91fa0fd1d4748e318ea08699224041d231c8522c2124146488b1d236c850db2f4a90a51864152109e919424828db1c69c81165d8c9232224549451f27e85d4a299e19e6488f23a30cd31091fa5e94221245511067901112428cb1f22025096a0cb2c2848255091d23e4439162a4488678f92d46d9323842f4659210cb1ae3845b9427287089120238c37c7c90120a508509051c2548678872fc6488a9d234c9d)
closed_8_17)
set_option maxHeartbeats 8000000 in
private theorem closed_8_19 : ClosedState 8 238 (0x400000000000000000000000000100, 0x2000000000000000000000000004005501100000000000000000000000) :=
(br 88
(k 8 24 0x4447e86f911111484428910c32d4a51211222d49c88738c1be2d4668bb24a528920cd1c6338f60df242338795343346d8fd0e34954508b9190fa16a674cb202848ca9fa9887e9454d4554828668df2dc3f4829562124a8db2741351e4849fa0f242539109274a297a08517a7e8d32b40a5214488b512e849d2092494988cd17620c15a4e9114e42722944489269a2a1a6464828849d212635d210e33248e9523843244a8c515626c314a317a7285d87e8cd2742ec79121222404850669763246ba8a22237c6d9a61924447c8853142827e8d32b41925d9ca2225a8e110928a5e8e92843f4448e515534c519610b719a385151091be31c708914c499)
closed_8_18)
set_option maxHeartbeats 8000000 in
private theorem closed_8_20 : ClosedState 8 238 (0x400000000000000000000000000100, 0x2000000000000000000000000004005501000000000000000000000000) :=
(br 92
(k 8 21 0x1be2f4394c70d71c22d5390bd244324415312922f4638718e521c37cc54b432c7e94a18e1566f84889b22a618c91e44e47e84f99643438486a2a3249507e8210b5664391361c226d151468e8e90629be544748e12a48083a4b30914e4a48e30e95048099a1862347c87497e1fa948db21a12226d2d2841fa514cb06922c71888a321428e89308b222385392021be578a49013349d0e91b62ac6189b0fd2f4628e129c1567e911119454454379112324c4808cd4e4748e12c44544448b0ce5a4a28e512217a5189d15236cad)
closed_8_19)
set_option maxHeartbeats 8000000 in
private theorem closed_8_21 : ClosedState 8 238 (0x1000400000000000000000000000100, 0x2000000000000000000000000004400101000000000000000000000000) :=
(br 80
(k 6 10 0x6e8948cd1143649489496e49827d152922746caba1b22c4950b71862b46590516631ca90548f630cc509d1be454bd)
(k 8 23 0x31c6c8c51520e23645491a2122a43894a2124e827471152364bb0948e92943a95917a18a428418e92a44949d1e4314908b50c52f45490e0b72cc628a9196648549c20b5374989250b52327485ea529e84e84e9d2314274928c521c5285b8933248909d18a18a449ae1292229e8c517618a29c5a875234828909050f24e8a50bea7a364c91ba3e8848549ba1c22cc6e8fa1c26289e97d1523747e91258832c648fe15c359210b70b7164a08e936432c6c8ac9923746295213632c4393d2f4314709625684b54915629c448a90e12c4628908a920a748d90e918a2c4988bd4a43745e9212b42cc3887910e698629090c54a4a50931a629c629294942b44f88d1a61f46b9924a89a8448a51928a8b517618e2dc6493e2b232495070a125486e8c51a6254418ad2f46c9220b316a2c4708a719c1f4618bd26a4e8254d915a274588bd1e4cd0a71922a44a8578c713a3a4bd08b4a42247096236499))
set_option maxHeartbeats 8000000 in
private theorem closed_8_22 : ClosedState 8 238 (0x1000400000000000000000000000100, 0x2000000000000000000000000004400100000000000000000000000000) :=
(br 96
(k 5 12 0x18a4292d17a15ea487090518aa09351ba26a384628dd1ae2bcb10c52942cc628dd17a508fd)
closed_8_21)
set_option maxHeartbeats 8000000 in
private theorem closed_8_23 : ClosedState 8 238 (0x1000400000000000000000000000100, 0x2000000000000000000000000004400000000000000000000000000000) :=
(br 104
(k 6 17 0x13a2144c8a10dd14e488564af13a3c89085e9562bd551491326486e891132324350e926221cb5155294564988c92b4548458dd0fe3f45d8b3234608548c91264a8598a71d255489)
closed_8_22)
set_option maxHeartbeats 8000000 in
private theorem closed_8_24 : ClosedState 8 238 (0x1000000000000000000000000000100, 0x2000000000000000000000000004400555440000000000000000000000) :=
(br 86
(k 7 19 0x5c8db4b4494618dd1c26584746589929a5b8e112e374d90dd1be1ba38c7096e4646d93e0ea364658e12143846d8d91764d88c8df1f231c5f8e12943748a8c32842650507e8e12fc6b8c70d712a3748a99630cb111d17241430cb11c222d090618bb28436c6390a36430c9095e74832c84a4a454748c31b625c2e48a93e2026f8709ba35ca9)
(k 8 17 0x16649429c44433cb718636c6c8638cf3a47091a12e26c4c86d22a24c414d90c736c8507d1a61d2658df0cf1be4c8e11c64a89a8c7374b90434b735c30c790cb254908928e115630cd90618b94f44a9ba1ba809090b91ba24a35c4fa1a4c4909d20f92dc40535071a4a989194749d13d0b736c6784356523237c9910538c24a6b8bf0cf274d911d38420c478b911a384599ba5084e8bb1a610d2325f88d12a6c9151151c25c84a89d0db2fce909911a2e4709ba414a90c713523a30c4446390a6f90d0e91151d26f87e9722ec37c538a932c2a4cf1c2364950db26a4344646798e17233cd71193a48d0a32aa4b43a51d1724644b9ba1366547c8e107f1362a4239092325f84a89f17230c429be1b230cdd20a4e9621664840bb404df2c46b91911d116254598db37437c37ca10df594268932e41ae3e4b73643645f86e9761195950d2124144145f96209d12eb29591ae2ec698d91ba2c4b93a4a5))
set_option maxHeartbeats 8000000 in
private theorem closed_8_25 : ClosedState 8 238 (0x1000000000000000000000000000100, 0x2000000000000000000000000004400555400000000000000000000000) :=
(br 90
(k 6 14 0x7c91619c15644a524d4a48d90a72220b91ae4640d3649d0b91ae1d45195527a1b22a44c97e17e0b43a86f22a50a1a17e254c68591f246428d0d13e2a46396210e1428e8d71053a43a4b31c25288887716642901)
closed_8_24)
set_option maxHeartbeats 8000000 in
private theorem closed_8_26 : ClosedState 8 238 (0x1000000000000000000000000000100, 0x2000000000000000000000000004400555000000000000000000000000) :=
(br 94
(k 8 23 0xaa89512e6e91d21a38c0f23e8c7172146a384f9411c24b93532c2bc588e12622fcdf1b204d87d1c5111fa34c5c8dd1c21562fcd90d936c34c4689b1c237cb10c7484ad0cb1be13e5c9310b92b4808659763646e9520cb1c23f4971561ba539010ee9483888d32a2547e8870871ba1dc7e95a31c910dd20219e6f8d92940b12aa6e8bf19e518df0cf12e65831d0d3e46c87188717e2bca28fd1ba5682c4c728a21425ca51ba29cb926415e2fc5490a4f46e8d907123a36c6e92129c214548ea1768883c82f2423646e92e14e4a83f8971b22eca53a42c425c84a1a1fc12e51c468d332c7493e37c10927c588991f2888fd4543f4e111508b1ba4f8e920237cad10d21231c434a5474a10df0ee21c2543897e10e2e46d8e927a4c42890a0df1d47c8b91365284a8b92025393a0e91f23846e9151b6a88748d9274b5)
closed_8_25)
set_option maxHeartbeats 8000000 in
private theorem closed_8_27 : ClosedState 8 238 (0x1000000000000000000000000000100, 0x2000000000000000000000000004400554000000000000000000000000) :=
(br 96
(k 8 19 0x6d87523a1ba3e4868650dd2f4374af21c434468af17a428aa85199e2c40fa868dd2bc5982c4cf1ba36c698e12fc2fc378d327c950a90e92f40cf5552b1d22cc951f21c63749d2129a8808e90dd1b68e88f2ca17e33d3d0b31c63a4a72d41d2868dd2e432c4045897e2f43e4aa8c32bcad0cf09f2c44d89d21213253880a528282a4dd21a0cb10a5488d2f433c7c91115a27c264bf254265051e41328e8d70d716a4f8808cf1f257832c9f1b6374bd2847e821a6b8db172374948e121438c931a11322cc4990d28438caf2dc2dc5f8bd14914e30ca099e3846b8df1621be35cad17918629c8e88329238c708fd4b4a5)
closed_8_26)
set_option maxHeartbeats 8000000 in
private theorem closed_8_28 : ClosedState 8 238 (0x101000000000000000000000000100, 0x2000000000000000000000000005400000004000000000000000000000) :=
(br 88
(k 5 13 0x18e4244f8508c71ca428d51ba16e34cb51861ba5481fc6e88a1a6a494a18e30c7291a2f4124c1)
(k 8 22 0x2cc658b914a1213545b9150a5414728c512a478d114910a20435c951821aa508524790d239442c7f11e2543294a18a5c8ba0d111e528b30608cb2944aa0a16e394810b51420d42a9aa1e8574349112d4394851aa314354950d5072a7a3545d0d12546294a0c520c5a9724646d11114e2ac30c5a8d71725289337414e3746b883214a08811b62e44645d9012942e4b70d7254bd0cb16a29c928ab0629ba23ca506e8a2294418c524a5e88a9aa4481e4c50792d42f49b1a26682f4a518635c5c8cd1ba548628b51b63545e8a320a2a22d46d8a119a415250cb2ac689092741a65a835c672dc808a715224a504538dd2ac5989297a4549904a8e52cc6e85b8c341427a4fd251823946186e98a5289291526431cd5115334910b914e18a2d48289913127ccb2022f472827cb288f314549054646a86e99a17235c618d54548d))
set_option maxHeartbeats 8000000 in
private theorem closed_8_29 : ClosedState 8 238 (0x101000000000000000000000000100, 0x2000000000000000000000000005400000000000000000000000000000) :=
(br 86
(k 5 13 0x2546d9aa2945e86397214a264a7091314728cd1212a42944a8b5136598dd)
closed_8_28)
set_option maxHeartbeats 8000000 in
private theorem closed_8_30 : ClosedState 8 238 (0x100000000000000000000000000100, 0x2000000000000000000000000005401145440000000000000000000000) :=
(br 86
(k 6 16 0x30c4c88b12a36c9a89682948122a47453a1a23a4149f2a22550912d0a5285211ba10d2bc528c314e374909ca11511a544708e5214b90909aa10225453a1a2fc4c88aa0221a1026a89923a414c32a411a4b551132274c9)
(k 8 20 0x25a17e7294213219e2fce524234c910a12241864a40d1b4d51ae384394dd0848e508e9ca244a11ae374d50ab1aa2ec6b8dd282648e121425a22cd5262474828e1071a5a2ac948b723a1128c9113948d05992116e7284698e25a698e1254324709090e11a6968698e12ec15e638dd1ca9291d274244c48639ca21a35472905264a08e10d517e1fc4f90d1ca698849865884296d27a33c2649a84faa225cd50da21a2ec23d0925421a3e467116468dd0394a12225b9510de1964c8b98cf20a469092747097205f88f1ba324a70cb1921bc8d11d1fc21464a322c421a618b9264e50499aa2e45887093e394d3294196384c713110d142618891c26a8638e11a64e88497e1112623543da5a30c5f8e12346b823cd329414a4151d1aa2347197217e30c828e10bf1ae6996237419630caf1223743745797e11d19e658b11c6374a511d2746a8b9394a9))
set_option maxHeartbeats 8000000 in
private theorem closed_8_31 : ClosedState 8 238 (0x100000000000000000000000000100, 0x2000000000000000000000000005401145400000000000000000000000) :=
(br 90
(k 8 22 0x5087510e0e34b5190cb1f2a48538d7494186728c7234284468b320a9e829c4b9ca31c31d2d3242bc698d70f91ca6a87299227c9d2721aa1ad44464a2a27c8289b0c338c4b42bcc720a27cb3264424e11ba0e55344e88713e35c23c4fa2a11a538dd2e434c6b8d51ba15e538c9172568728c70c91ae4c822a4488d21c488d72dc7c8dd1a6384950a88a7222384c71a6428494af11a2746488f10928a23c708dd1924a9491ca3e434d3d2c42c42e4709191b44685095a35c32ce51ba54830ce521217235d3d0e54a47c85c8891ba5487296252901)
closed_8_30)
set_option maxHeartbeats 8000000 in
private theorem closed_8_32 : ClosedState 8 238 (0x100000000000000000000000000100, 0x2000000000000000000000000005401145000000000000000000000000) :=
(br 94
(k 5 10 0x30c6a9110d517e30c9b0dd1864b88e9721c62fc5493d1ba5289095a2c4e5)
closed_8_31)
set_option maxHeartbeats 8000000 in
private theorem closed_8_33 : ClosedState 8 238 (0x100000000000000000000000000100, 0x2000000000000000000000000005401144000000000000000000000000) :=
(br 96
(k 8 21 0x851ca3247c8dd2522845686b8bd20c3943e4bd192186568395293749b02a8d717e6786e9312f4638f91922c43e4db2341b66e8e313e1866390d22c33c2fc6495a374a48648bb1ba5e88aa629a88a88d07c99e36c6395e4c46e8bf1ae548a284348d1ae25c548bd1bc20a8685d97a324a72b22449504b8a295a968dd12a2fce10d722a2842b53521a848698e117a35c35d3d0d32fc6e93a04110eb68c91195144b4429225246d8e12121a63844d9621ae2f47089b27c2f49d2d41ae29c5689b1c6438810cf24c35c8e8c723416a4688b2829e86da62384b90c917e404459090e519222ca71ae2a22a4bd119212404b50bd1ae4e88e956384a5)
closed_8_32)
set_option maxHeartbeats 8000000 in
private theorem closed_8_34 : ClosedState 8 238 (0x100000000000000000000000000100, 0x2000000000000000000000000005401140000000000000000000000000) :=
(br 98
(k 8 21 0x1ba468850ab1e4374990e32c4192558dd2242d54d3942bc5747292d2ac5aa1208732c57885088a5a2fc8d4540612bce5204454394b51151e431ca31a65c8444718a33941ca468832626383a87f34c5e92a0dd39412a154cb25a3e4b521211131c848e52e49d06e901172428234851462d45c89f524969820e52026e8499723541343c8b9424648729864882fc6995e2442fc9aa322d45c8dd2a411d24c65a125282f49690242434d5908f2aa2fca714a36c5444087b18236ca90af2746495a1464a4308e310a374e1)
closed_8_33)
set_option maxHeartbeats 8000000 in
private theorem closed_8_35 : ClosedState 8 238 (0x10000000000000000000000010140, 0x2000000000000000000000000015500000050000000000000000000000) :=
(br 84
(k 6 16 0x2cc4288d12a3f45a4cf0e524a608699ba21a1ca948dd1b69187e8c124237469a7e1ca3f4678b9252304aa9aa35c5285b93f10e29c5f8a52465e8b493f202668508891221b45292927e334d9)
(k 8 20 0x29c808d916615e484829ca10d2b4598e53244147288f19e508809292e415a2e4e50fa15a3a8b728a3f4c10cb0b73043645196608a5c84999e628a684f8c512118abb94d304534b30e5182988b90b93f48d056a322e46c8c123a17262862a1a4c4990569451428088933418a948ab29a2525c9a21fa19a534648e53645382f89715a1b5010b715a20a60a1a16e435290c1166628558cb344950728fd2b437cb90ad172888888ad48437c6b95620a2545c8ab12e4446f98234c9c93a24a4d4c286c8bb4c45c94506699637c9d11e15a4444d8950fa23cc12f437c3046caa25d4848608b912a365450b31823f853945212364850e51fa2f4a10e53343646690d1092f4910d931437ca68b3186468458e534437c6993a6a82cc6d90d4244586899a28cdd0bd0da2ec2f47293a1ae34c98921222394d90cd0da0da6c8bd404a5))
set_option maxHeartbeats 8000000 in
private theorem closed_8_36 : ClosedState 8 238 (0x10000000000000000000000010140, 0x2000000000000000000000000005500000050000000000000000000000) :=
(br 124
(k 5 12 0x8b13a2f45785e8dd0ea1fc4e88f4845c86a92512e608a3125172344848bd2941aa5088720a11ca9)
closed_8_35)
set_option maxHeartbeats 8000000 in
private theorem closed_8_37 : ClosedState 8 238 (0x10000000000000000000000010140, 0x2000000000000000000000000005500000040000000000000000000000) :=
(br 88
(k 6 14 0x2e5051952141825f9213942148686c9224a83946c95a9a834c8510548466a4a1211b2368d11ca36ca511d14a33c6b8f92a44f4868cd14a4e85d97a0b726a669ba2126a8b487512a2946a8a124a29cfd)
closed_8_36)
set_option maxHeartbeats 8000000 in
private theorem closed_8_38 : ClosedState 8 238 (0x10000000000000000000000010140, 0x2000000000000000000000000005500000000000000000000000000000) :=
(br 90
(k 6 17 0xcd1a229a588ba94d48472862992192468db0ad1aa404d90dd192608908a31c6374699012743946d8c9264214808dd2e43646d8bd2942f4c48a120a3649c95213a28cb48993f43f46b9291b64e495)
closed_8_37)
set_option maxHeartbeats 8000000 in
private theorem closed_8_39 : ClosedState 8 238 (0x10000000000000000000000000010140, 0x2000000000000000000000000005510000100000000000000000000000) :=
(br 86
(k 6 14 0x23a3546b8e52d21b22246792220a364a511d2bc22cc10c121a2fc5e8c512d3546b94213e6884a8db14e1cc4596a1b23446a8fd374454398b51822a4c9)
(k 8 20 0x448484948a3224589191ae6286b8bf2121f49d06c8c33147287d26418a33cc913928a6b92a07d32444458a3a2acbd062a125044a89d1ae2f496931192344d508b1b212a969391311624e9ba1a217e4e86c8e52c44144e92d2f417a8287d2549c9fa0af2125b8b11ca1a6608bd0d51a6394c90bd1928c8608c92325d8588c33744246e89917a3f43f5194748692218a25c374d30c10e23144c9ca0e68a82f472982488d91ae1ca364488d12326a8948c71862f4df2725082fc948892729685b8c5364324868b72f44851510d16e4a84e4dd09a3944a94236c4049c8953443945891d2722ec5e90d12a344639fa5a8698d917a374638328951a22644653b2442546e865a62728638df16a3946282f1d4324618e51ba2124c93122e8e83652535c394608d936c2229d95f22e5c46b962528508648aa1f4394d30c92946b83487d14a6e8354a11b2294b50dd1923945a9221ba2d4bd0a53f4a9))
set_option maxHeartbeats 8000000 in
private theorem closed_8_40 : ClosedState 8 238 (0x10000000000000000000000000010140, 0x2000000000000000000000000005510000000000000000000000000000) :=
(br 92
(k 7 15 0x4883d394354729a614aa285e8dd0e64b4fd0cb31c29c4da420bd2dc6f9a115a4e8698e50e63f44e94218e36c4e8990c74ec949822423044e98a0ab4b436d3b2d4192728a11be2ec264b52545548497d2d24646e8b514e35ca9)
closed_8_39)
set_option maxHeartbeats 8000000 in
private theorem closed_8_41 : ClosedState 8 238 (0x40000000000000000000000000010140, 0x2000000000000000000000000015510000140000000000000000000000) :=
(br 84
(k 5 14 0x1194a4488c919e224c291d13a4144746b94a1663649c9ba0c95246c9192526a8cd)
(k 8 19 0xcf18e2fc6285799215e2ac5f93934418a3746895e5682fc5699234c32cdd0a33442fc4c8d13946a9120d54b4a491123418a2fc9490d1ba499220dd192315111a64e82ac5b93a314618374c52621b44e9221864686e9412b46a9b21111aa24c4689f16e244d10d73648092a10d22a394909921ca888910e542441465931364a50469a2394494dd1aa196648911b218a5288a945464b108b068a5a498a714a15a614869324a4659190c3364294349112124149d135222344b109114a6444ea6228a3649892a4e4bd0cb14a09f1e4ba91a20227c9b0a524c24c6c922354222558b718a4a9390ad17e4a4688b1224a28498ab146514bd33436c8c8b30a51ae4446e9152524086b8dd13e45459919074374b89620b7204588b30a5074d90529452048a93d334324598c31266a86c8d72724a85b94934432c4146198a2545686996e5e86489324a2c49c8d1394a1))
set_option maxHeartbeats 8000000 in
private theorem closed_8_42 : ClosedState 8 238 (0x40000000000000000000000000010140, 0x2000000000000000000000000015510000100000000000000000000000) :=
(br 90
(k 5 17 0x658a11762dc9693114a29c9e86593a1caa08928c313e468db0c328236c990cf252284b297a28c28c95)
closed_8_41)
set_option maxHeartbeats 8000000 in
private theorem closed_8_43 : ClosedState 8 238 (0x40000000000000000000000000010140, 0x2000000000000000000000000015510000000000000000000000000000) :=
(br 92
(k 6 17 0x156449aa1b22a8448d923436465a7a15a2ac5489f0943646892e2ea8a85489913e6289a89f2d4484559ca1322c45e8d925434c5b93a28c2f46c8ab294464928d92124e4a1)
closed_8_42)
set_option maxHeartbeats 8000000 in
private theorem closed_8_44 : ClosedState 8 238 (0x40000000000000000000000010140, 0x2000000000000000000000000055510000000000000000000000000000) :=
(br 88
(k 5 13 0x19a2ac488d91ae10512c6e9692cc314b90cd32468939242146508a5)
(k 8 23 0x14e11a9489511d2821254910228cc10e217a3744686d0e216e4e86b8c32044a8c53641ba6548d0c321a8e9052a44a430c609291566c83748b2a48096a1ba0d2554d919e4c48903a9822dc5e89289317a8e8a32e43744646292913a33ccb29a2e427445a62182444852726486d8a911d1566486c97235cd50c93443448c830c453146e86aa0a434910bd25a2e41b65e8b90e628c68a0a31c6482f4c12726190d0cf1b65a93217217226cc118a30c404658bd23254886919262488c908d122325351321ae374d1061982448d53342245b8731a22826089904b996344c917215e2a48283e99a282354b936c24a6a8c51a23746490d1ae6c939284196345190cf1ae36ca908b17e5344a8a114e344c90559964481ccc12645c8609113646a8dd2942d46688910129c3446d8cd1ba598344b31866b8539320ee2648294a11a25cbd098aaa2846e9b21565c8b8951354ad))
set_option maxHeartbeats 8000000 in
private theorem closed_8_45 : ClosedState 8 238 (0x10140, 0x2000000000000000000000000055510000000000000000000000000000) :=
(br 114
closed_8_44
(k 0 0 0x0))
set_option maxHeartbeats 8000000 in
private theorem closed_8_46 : ClosedState 8 238 (0x10140, 0x2000000000000000000000000015510000000000000000000000000000) :=
(br 126
closed_8_43
closed_8_45)
set_option maxHeartbeats 8000000 in
private theorem closed_8_47 : ClosedState 8 238 (0x10140, 0x2000000000000000000000000005510000000000000000000000000000) :=
(br 124
closed_8_40
closed_8_46)
set_option maxHeartbeats 8000000 in
private theorem closed_8_48 : ClosedState 8 238 (0x40000000000000000000000000140, 0x2000000000000000000000000005504154410100000000000000010000) :=
(br 90
(k 6 15 0x451c28c8578e12e43846aaaa1c2a485f9191964487093e1c6384618cb494364708531ae30c3548c9124a4ad0619964146c9521c22dc7c92a145152224608ca1bd0d0d52da4142746f9862b44f89499e4c901)
(k 8 19 0x8092506199640982129156434cb06a91a24d2d1c22222bcbf1ae54835cc1102444274e109aa0a2a465a321964052921435c6a85645990a24c7e982274679220d72a4408c11c24a870863a021c64a8cf04a95636cb3088a36222408911b68c94a1aa36c828808d71c22cd2d1211f225c384bf52424c9d0d5202529720c319e5f8d71c2186234709413042525f8e11ae548194c3122435310c125423221c8290a5046a972172222618b3294d902cce13046f84c4529352528c895292888194bf1fa3e4638b93543049499e448608c713e0e3574388fd2e4468cf0a51c64145c9861b63f4e12649c87188c8c74a42bcd713120a65832cc117220a98a4208b4647191218e2ec708c117219635d192942cc6ba1a2222a47088935432c9d0b91c26c86d915172384414528b91c28c90d264ad))
set_option maxHeartbeats 8000000 in
private theorem closed_8_49 : ClosedState 8 238 (0x40000000000000000000000000140, 0x2000000000000000000000000005504154010100000000000000010000) :=
(br 94
(k 6 15 0x5a8a71f42c8af0e31523851913e17e1966193d2248084597217e5284486a89b1ae5c91125c3e44f9791262e46d93220a2bc7090108b196a295a23238c4d8ad2022e44f45c9014144f4448b947491)
closed_8_48)
set_option maxHeartbeats 8000000 in
private theorem closed_8_50 : ClosedState 8 238 (0x40000000000000000000000000140, 0x2000000000000000000000000005500154010100000000000000010000) :=
(br 110
(k 7 16 0x1722a45056b2021b26088089922a4685b8c72743046d8cf244304950a31825e85c89120a2ac6c8989825683045597e2cc4c86c8db2342e4bd0b9274578ad214364609312043045191217e5446d8b317a5a85e859972474a5)
closed_8_49)
set_option maxHeartbeats 8000000 in
private theorem closed_8_51 : ClosedState 8 238 (0x40000000000000000000000000140, 0x2000000000000000000000000005500154010000000000000000010000) :=
(br 80
(k 7 17 0xd51c65648a84989f1823f46792d26c38cdd04c8972f4568c135c41438d551ba33c6d88b1361f25e94a13d36ca89492821fa6a9720a932c719012d435c4d89f15e524404b91ba5d85e86a96e2bce1272182514568e319e19e5a8a316e6c86085c9aa4444e4b719e294bf)
closed_8_50)
set_option maxHeartbeats 8000000 in
private theorem closed_8_52 : ClosedState 8 238 (0x40000000000000000000000000140, 0x2000000000000000000000000005500154000000000000000000010000) :=
(br 88
(k 7 15 0xab1311ba8e86c96e4042dc448db35435c928db1ba908968931ba364374b70d535cb922a1b62026a8c72642cc8ea1a0b920a3a8b72141f26e8b92f4364719250e65687e8d519e31c708bf0e11b25b87c8d9132404b517a4e4a1)
closed_8_51)
set_option maxHeartbeats 8000000 in
private theorem closed_8_53 : ClosedState 8 238 (0x40000000000000000000000000140, 0x2000000000000000000000000005500150000000000000000000010000) :=
(br 98
(k 7 18 0x4048115e3843886187096a23cd927216a2bc304e1224494a68e317a5c8364ab13e2f4809ba3f4564504b91c64e4b107ca323745c85c96a21c579520b936c2e4b71411c64f85e89f55438cdd2844650d04b9865b430cb514217a28471972384990e32544b45c88693222454867889464514a888f36491)
closed_8_52)
set_option maxHeartbeats 8000000 in
private theorem closed_8_54 : ClosedState 8 238 (0x40000000000000000000000000140, 0x2000000000000000000000000005500140000000000000000000010000) :=
(br 100
(k 7 22 0x474708a698a26a3e4930c118a3e53d0c533c2225491517628c6f8c51c25088c8a10a138c9e90d18a4b8618c51c24c8464df0e1304910cf24229c7094a0c530c4990d142384d90e337432c5d85311e4e4ab0a30a33748890a12e2ac498dd19e27c5d9392cc2327e9392e426a608fd14658823444a222c4718a3099454315210bb1c24f92a0ab21c5c85d93e254d5)
closed_8_53)
set_option maxHeartbeats 8000000 in
private theorem closed_8_55 : ClosedState 8 238 (0x40000000000000000000000000140, 0x2000000000000000000000000005500100000000000000000000010000) :=
(br 102
(k 7 20 0x5c8549411412042a491129152608c2152304354cb2823e84889b46421c499311222c5350651361f46d9c219e2e49910107e17e86887294354478b93243045b93513220cdd0dd0c91963547d1323849509915262846459982354891f20c35643545395e1dc888b30811622445ca621964c8d718a3e4ad10d0a913e11446941404658e118a324a1)
closed_8_54)
set_option maxHeartbeats 8000000 in
private theorem closed_8_56 : ClosedState 8 238 (0x40000000000000000000000000140, 0x2000000000000000000000000005500000000000000000000000010000) :=
(br 104
(k 8 24 0x16e464b918233c4b505564384384af1264445b8ca0c1564464709ae494194709aa1e8518991444e4548b71aa414709421aa384598fd23431c708b91aa172a4992057a9222c909aa3048686799221a599412d4324324709764546188c95a28c5c85c90d2a49d0c30b560c649a7252414a70c921a2dc598c73743549a92919643432453a5a21a5a8dd2243846a82e4b70b93546b9261dd4d067a322346a86a9922e422caa9423845a8dd29414a619291ae2846e8e1334234ac8b916a2845b8dd3640af484a69062cc9a9691c226c9c8534bb2822e4932c42ec648e114630cc5)
closed_8_55)
set_option maxHeartbeats 8000000 in
private theorem closed_8_57 : ClosedState 8 238 (0x10000000000000000000000004140, 0x2000000000000000000000000005540004000400000000000000010000) :=
(br 80
(k 5 12 0x17e33c9686a96613a5a8948b51aa23c564809862e54509f1b66b8b11a23243f4bd)
(k 8 22 0x2aa3a8df1012a21ec7ca6a182a28579192aa5b87ca0a56836d2d28230c3646da0a428364ad1353f4b90568b325c364c11621b24885890a6a860890a1a3f4588589aa1ae5c93a13630c9889d2425145f82b545242214d31550df2dc5d8b32bcbd0fd1552b44e8bd1aa6881225e899182849393743046c86c9ae3546e8d1146468a487c8ad1ba3f4c10e31fa5e8d10df27226cb90bd1ba28c60a220b61b4488d94a49505b95542416e568dd4846b82f8951aa414df0df1ae5f86d8bb1aa414b9086aea21c829b21fa21c6a97a212274b09292d24f4f9272548569a10d935c6882e8bb4a41ed3513114e5c8db09f1ae4046f92a2126e96a17e1be2b52516a1b2435050d31b24a826480a7e1fa478b319e9a8b91ba344c90dd0af24a32cdb23a29c1869a89b1b61f46597a3243f46a88f3642f45389a9964a86f8bf34436c6c96a17a4746a95238ccd))
set_option maxHeartbeats 8000000 in
private theorem closed_8_58 : ClosedState 8 238 (0x10000000000000000000000004140, 0x2000000000000000000000000005540004000000000000000000010000) :=
(br 82
(k 6 16 0x2c4398cd2541224097643420a678d9176368928d72a45a4549b620234cdd05697625c6e9412f42f46c8bb4a42dc6e8db20a5a85e8db166434a10cd344364b486c94e414e3)
closed_8_57)
set_option maxHeartbeats 8000000 in
private theorem closed_8_59 : ClosedState 8 238 (0x10000000000000000000000004140, 0x2000000000000000000000000005540000000000000000000000010000) :=
(br 98
(k 6 16 0x17e3649c84d8af14e2e52110117e948c910e2c25549e8bd21a4e8a11623746886888133430430521161274a507d0a71ae6c8dd19a1d495)
closed_8_58)
set_option maxHeartbeats 8000000 in
private theorem closed_8_60 : ClosedState 8 238 (0x20000000000000000000000004140, 0x2000000000000000000000000005550000000000000000000000010000) :=
(br 98
(k 6 13 0x34c6e86e93621a82847992192375111111f42c4828c9294524b910913e1364b87d20a2e46492a30c9c86597524a324ad)
(k 8 20 0x5245088714e1ba35c4e9b20913744e905344122484df212364449aa121364638d12342026a90923a37cc10508d73546f8d11ba4a8488d11ba1ba4a8c119e5886e8b733a2cc4e50d156404504d91092824c91512d142134928db464b50d518e19e5a85a92a23a3548d1ba4e4c90c70439252fc468a73642745a9322628688e8db11a2c4c11aa2726495a16a354808dd13a15d4742095a1fa9e884a0a1a64849e8932c4424578fd20a2d4568db2546497219211c30c9110515e468dd1112fc4549087b13628cad1621b22ec4ea620fa30c988b71ba2fcb508d16a374951725e8648b50d9192274678d74c4ca8488c912a6a8c10d93744344f92d0fa2c46091520a848828952e4a91091be6b4c887517216e6a85b9b21be2e46a95a182808699922223645c8c91b66386387f30c3045a8d524a688608d32c4364a91ae1711626c94920a4e831c790fd3044e8912f4a5))
set_option maxHeartbeats 8000000 in
private theorem closed_8_61 : ClosedState 8 238 (0x8000000000000000000000004140, 0x2000000000000000000000000005570000400000000000000000010000) :=
(br 90
(k 6 15 0x26c5393913e18a3446aa9212648901082aea28ca90a929236ca10b322a5f8618c92822c46d9320a12cc648932d2528689112e4524518b91b63749512918a40521)
(k 8 18 0xcb1250621946693d14664836cd51921ba688cd232166629320c92bc26c6e9b22726895a19e2625f8c90ea132474648753142ec4f8ab35430c629ba488638dd19a3648089918a5244f9250cd354950ab1aa29c638c524a4144145b8ad30c6993d1464e84d8ab0559b25248ea02292314c9242424324a48cf444a5091282192528d515d12223cc51413743146c8dd2541ba5994129a354398c94f41d46889518a4c8c7098a2230c8493a4e4b10558a50dd224a29b212e9686c91529a688cb0d511e9e86a8c50f232c4792a1925444a93a4e4b90cb1b622a4f8ad0cd30c59845ca5186828618b13645c49e9291266e8829a21626a9390db1923746b8d54b42946e8d52e4a1068a223744786e9661ba5883d9921922c46e9aa1563746494a13228cbf0a12443145299a35ca9))
set_option maxHeartbeats 8000000 in
private theorem closed_8_62 : ClosedState 8 238 (0x8000000000000000000000004140, 0x2000000000000000000000000005570000000000000000000000010000) :=
(br 94
(k 7 22 0x30cbe916644649092c217e3247110d18a18a4c91d24441531151344344cd0c717e29ccb07b1963454909d1226a82acd5222344950ab23241457976026454908af13a588488a51723348291d12520a989524e42324a47913f2445d8a91465a8658b91a20f6594c512a2b4a1)
closed_8_61)
set_option maxHeartbeats 8000000 in
private theorem closed_8_63 : ClosedState 8 238 (0x4140, 0x2000000000000000000000000005570000000000000000000000010000) :=
(br 111
closed_8_62
(k 0 0 0x0))
set_option maxHeartbeats 8000000 in
private theorem closed_8_64 : ClosedState 8 238 (0x4140, 0x2000000000000000000000000005550000000000000000000000010000) :=
(br 113
closed_8_60
closed_8_63)
set_option maxHeartbeats 8000000 in
private theorem closed_8_65 : ClosedState 8 238 (0x4140, 0x2000000000000000000000000005540000000000000000000000010000) :=
(br 112
closed_8_59
closed_8_64)
set_option maxHeartbeats 8000000 in
private theorem closed_8_66 : ClosedState 8 238 (0x100000000000000140, 0x2000000000000000000000000005560000000000000000000000014000) :=
(br 112
(k 8 20 0x21a4a4af2b42cc5f88726a5e86f9292e43046f91a2122f4538b32542f46f88b0fe1622fc7e98210e4884a90a6a85e97513e2b49d06a9821aa24cdf08517a8495215a5c4588bf2841fa5e8929521be4a89e8954a4909354441a6598a912a2f4254569965285d49e85d2422c42b9fa424d10a089d304c508890921a30c49116284d908e9411425e8ad1a233c4945692a2122847e8bf2a4484d909b3148c99a0bb30422c4e8a537c37c5396924437cd9095102669920a915a345090d3444dd)
(k 7 22 0x6e85444f98a2fcc915a13e6893905b9a2558578dd4843645f88f2e44c4679520dd1464c52d2c4116648750c51ba588ab32c5986886ea421e43149f15a2c49c8648d1444598a09b25083249115e2e4294579562cc2e46899e32cbd0499962ac51929172254324bb1112524c4bd2d4162628d124a4c44a46797d2225e8488ad2e5090832d21ecbe88f23a24c64867a5228c34541334504648d10d124c2e5290b113684931354df))
set_option maxHeartbeats 8000000 in
private theorem closed_8_67 : ClosedState 8 238 (0x100000000000000140, 0x2000000000000000000000000005540000000000000000000000014000) :=
(br 113
(k 7 18 0x5f8871413146788e94911d4c4bd0932848c88c8c51b25286c89527219c629521466e8e10d31be2f4619621252441d44892a2c49c9a223a374519210c52c422c9097a8884a85e95d1ba434913542ec2ec950bb2c43a86397e3547097211521c708509221151e4a894a1b2578b50b52e423a6c8df3746a95a0b723a45c2dc7d17a6c8c71a21553646395a2e46e8b121a28cc9)
closed_8_66)
set_option maxHeartbeats 8000000 in
private theorem closed_8_68 : ClosedState 8 238 (0x400000000000000140, 0x2000000000000000000000000005540004000000100000000000014000) :=
(br 112
(k 7 15 0x1b2608d12722222cc6c9051726f8608d71b21b67ea5a12a214bd06c9ae2f45992d1c6404b50c11be1a236c5896a1be829552fc1b665887142484688e317e6689886ca222ccd51ba19a2bc8e8409011725a8d546427a6f96d1ba2324048f23a21cc9)
(k 8 18 0x3645e86b9a217a36c6c9422b49e868a4a28a274949861b6494689621a22044785694a6489a8951253444d4c914a5c86186197a3246d8b91a25a8b089f24a325151051b630c598d90d12425c8328954b4d506f982182554a10df222414a50489aa294829521be354ad1621aa294a28ab1ae6c86c8a5116274559a20ad354474d90df16e688db2d4524388950fd2dc2545b96a5e8aa8d716109927c3e97a3045a8509b217e2d46b8d92942e5254542fc4593d14e494398970a895a30492a2a344c938c38c6f86f8e32dc1c69288514a414b911d2524e46d84c94512a2c8911424c4ac8d72c414a2dca91a26486f8574f91fa6c86c97228cad2320a93e4bd05c8b71926fa2a1193f48a8db354dd))
set_option maxHeartbeats 8000000 in
private theorem closed_8_69 : ClosedState 8 238 (0x400000000000000140, 0x2000000000000000000000000005540000000000100000000000014000) :=
(br 98
(k 6 17 0x9088293e274528b32aa1b24b9192021862bccd03d8e2404bf1ba354e10c11b22748286b8ad17e8a84e8c12843845c96a374589c60d938c9c9a2135364c9)
closed_8_68)
set_option maxHeartbeats 8000000 in
private theorem closed_8_70 : ClosedState 8 238 (0x1000000000000000140, 0x2000000000000000000000000005540084000000540000000000014000) :=
(br 106
(k 7 18 0x698698ad2f480836cf91c21f4538a11be608849052dc15a36ce326a5d8414b28a13f46d8e13441c6849051be2c4dd05a8b14246f9052a42f43f4a115e5c88487e909384418b91ba8e8808e3334282484fd1ba42457992142494424ad172474d9)
(k 8 17 0xdb1212f42f45a8b7344588689721491425a88296e129424af1b6464274cd092a922bcb10af13e608568af2b25045151909d2848097a708848fd1821fa528968a12b41a6969452d413e508ab1c215e5a97a71811e3050919a708698ad172404618bd38c15a2dcbd1264045243d9a22e4fd0fd26a2c46d8a5484384a94744245d8cd17e29c20a3d94523a2945c9fa2c434c6b9c66482546987ea4a6b87e94a2b44c45b87c8fa2b46d97a1c238ccd1250a1262719393442625b82b45ea4a21c509c629cbf06f9c24c4494829c6648689726c8539191a61c2608829721865787c8a52aa36c8297a12a4d46f8a517a588bf0cd17a4748295213e27a589091b65a8518ab15e4645f8e3324dd))
set_option maxHeartbeats 8000000 in
private theorem closed_8_71 : ClosedState 8 238 (0x1000000000000000140, 0x2000000000000000000000000005540004000000540000000000014000) :=
(br 103
(k 0 0 0x0)
closed_8_70)
set_option maxHeartbeats 8000000 in
private theorem closed_8_72 : ClosedState 8 238 (0x1000000000000000140, 0x2000000000000000000000000005540000000000540000000000014000) :=
(br 98
(k 6 16 0x264408d50790ca9486b8a12941aa188472725f86a9920d55949c89f3445a8cd1622a42c45e9192e467841451899304284cd1b61866c90d384384364cd0db21226ca117e33cdd)
closed_8_71)
set_option maxHeartbeats 8000000 in
private theorem closed_8_73 : ClosedState 8 238 (0x4000000000000000140, 0x2000000000000000000000000005540000000001540000000000014000) :=
(br 90
(k 6 15 0x7d1424a4629411ba264678bd38c38c578dd1467e9051250a716e849552a24e4988989ae37ce11b619e34c708d71b2404b9)
(k 8 21 0x2424e4849a236c678569113345045d89f1a2628628d9354344344cd1a61b2968a12f42844f8ad2d217a688af2e415e424509a23145e8d52c435c528db14e2c4b705ca62284668d72a40d32bcd5109364354a10d31ae5486a94a2b45886b9253441526a8a50d92b4678d13241b28286090e26c5298a1ae15e8486f9621644d8848fd2a24b8c92e42945c97a7183647e8b73049c86f93a34c1b2608d31be274d50b733420a568b91aa494cb0d91c653833cad12521a4d4d518216e71952196355310c124a3f454969172588424a10e65982946b95a5044f9920b13f4848c919a688668c11922125246f8db274bd09b142334aa8c9146629c20cb37c1967e8e11942bc60a82101334ad0e11424e49f13d15a404e30af1062b4889aa1c25e86c8cf28a3143f8a91822f4599621c6314589920f92b4808c10fd2c466858ab217a9e8c9344dd))
set_option maxHeartbeats 8000000 in
private theorem closed_8_74 : ClosedState 8 238 (0x40140, 0x2000000000000000000000000005554000000005540000000000014000) :=
(br 113
(k 8 18 0x5794515635cd50d918234c689192744248a8ab2e44343f44f89d354354d928437c6c9010fd3046a94a1a22c28e9051aa2e45595a16e33c494ad07b2ec689012725a86b8a291d0aa5544d24a1c413e6c8fa32c6184e97217e529313141824e8a51421d4304b51aa1aa9e8528b520a3147d0cb0f65a4ad2624e4c910908e294559051092e4264b50b937ca90909022ac4149314e05a3145292e4e43f4568b51864c8498972e45496211d5449c89d1364c422cb50c914a1dca10bf2822845a9321fa4992d0932c4bd)
(k 8 16 0x9290d0c323a4145d8d335432c578a10a15244c8ad3242ac6a8990d3274354a13442b4414969a22846586298620a344579325e82023446487d1fc5693934ccd0b726a2ac4149917a1a2508ad19a6c82b4c91aa192434599113144846a8c536c668508c515a6c94a1962d46c8989a232449468a6a1092049a97a11e908628d1354b111d1924e41563243eb4a4e8b520a334a903e8ad162334970d126431c9f15628c4f4a12422d42aca50d316229c6893a09d2f49e9352a4b9))
set_option maxHeartbeats 8000000 in
private theorem closed_8_75 : ClosedState 8 238 (0x40140, 0x2000000000000000000000000005544000000005540000000000014000) :=
(br 112
(k 8 19 0x1be34c718bb2b42e49a93a0b92745688094e304d90df0d92b45c9921fa364991352722647c94913a1b29e9511b65a84849c8b91c660835d3d12e29cd90d9264c509d19e3148089909a93a6c8f93341865a86c95a274364c50ad2e424c993542622e4369fa334849a20fd1b256882a5a1b6668d50d9314344828e32d434d251462e4a10df242364344808f909d365451412844a4689922ac5a85d8f921a2ccd329410e6a91d0d53f44d4cd24a1b25a8d70b91665285b905284a907513a2ac5493509d294364969324e45086d8a71763454d05094a41453aba1b25c96222237c569451aa1425152505b96a354a293e314bd)
closed_8_74)
set_option maxHeartbeats 8000000 in
private theorem closed_8_76 : ClosedState 8 238 (0x40140, 0x2000000000000000000000000005540000000005540000000000014000) :=
(br 110
(k 7 16 0x12937c37cf91464c425229cfd1c6354b91250d92e4608ab1464e86f8949f2304494609a25084d4828d53f4324e32a41fa50437cc51741bec18db4d420cb723a35c6a9621412c4a68cd2aa4f49c9012d41a64c84b2ea4f4518929522625a905105304648b938419ca88c90c9344548d91f25284147b105554ae8830d33542cc6c8d1294ad0e31c2564bd)
closed_8_75)
set_option maxHeartbeats 8000000 in
private theorem closed_8_77 : ClosedState 8 238 (0x10000000000000000000000000140, 0x2000000000000000000000000005540010000005540000000000054000) :=
(br 98
(k 6 18 0x514568b920a1f44d98209f204569b210e404a506a9b2509390579823643653d2d44b4b11ba1c66682e95517628c27cb50d920a4d48119a4043e4a517a4e8658cd14622238c539b24c8d1)
(k 8 18 0x1a6504518c12b434cdd04395a374d10fd3542bc698d52a24e4609321391265b86ea6a5542b4439aa35ca90af2c442425c6b9fa0dd32ca70d31fa6a93a0b70d3344608b9202498439454b436c991520a724c4c94d2c4b51111ba0972b50126a2c42d4d112d2221ba499011112749c95238ccd0b91fa15a434619aa19e4144ca8a15a9a86a90e1662e45695526a5a85d8b533429c568cd32235c5a9526c82c45c9fa0971ae5695e25a5b85889d1b63444596a0ad37c848bf20235ca92720c33546b8b51fa6c86c8d115219ccd2842c4bc85690538c5d85597915a6c890a5219a3645ca021ba354ac9051721ae718b12a43345a9a2528609212aa15ea088f09b5443346892e126294334908fa30c388db2d434cdd0932122ac6e88e96a294a906d2825886c87d2422d42d4839522c53d0fd16240466942274bd))
set_option maxHeartbeats 8000000 in
private theorem closed_8_78 : ClosedState 8 238 (0x10000000000000000000000000140, 0x2000000000000000000000000005540000000005540000000000054000) :=
(br 100
(k 6 19 0x6f8cf24c2ac870652324f429c9e8fd2b4689052924e8a312510e1fa9a8b522ca08c50439b23045a90926435c629420d137cb914119e2b4828d12942f44e8fd20a36c30d3514a478dd0a117a26a4749329a204cd)
closed_8_77)
set_option maxHeartbeats 8000000 in
private theorem closed_8_79 : ClosedState 8 238 (0x140, 0x2000000000000000000000000005574000000005540000000000054000) :=
(br 92
(k 6 15 0xad4d4668588cd514a689908b1625b43e8793544b4c50792422b4398c92945488a8c50d94946aa7a0d54f4668bb2da508688cb06a314528d32749c8539150d1274b5)
(k 8 17 0x18a344af1b21ae2fc414d90bf20a4d4c90c9186414cd0ad23a0d51252d14e27cd10599b2524c526418a33c8a921324848cd222166414a08cb2622b4d929430c928ad0ad15629c529b22a2494658c327a2b4c50a73546988e93507234cd1274186a88d1068902a68930bf262444698d12743648489318a344992f428a6c92d12d4d43149294a14a888849694f410c358d509b3449d1011a2314990d315e444bd2c424c5d8cb0a5232162b089d22a628588ad14a6c88a8b116e6883587f166344499aa0c5126408d1334324a48a50a5314568b719a5e94221a4c4314b2925464a688e8cb2949694927a24a4a4628d5284294628d53346b95228c29a2ec949421a21564094d274284a52824f432c908d1202a48598b119236c990a487519233c5b8f22a49097a4e4b5))
set_option maxHeartbeats 8000000 in
private theorem closed_8_80 : ClosedState 8 238 (0x140, 0x2000000000000000000000000005554000000005540000000000054000) :=
(br 113
(k 8 19 0xc12123f436c5b8df20a354a509d94a37d1d06d8d72745285f942354d91251b230c8096a20a31c3045b90d2fc5a98a1b24245f89d24a4f88a8868d11365a824c4d96a6a8929ae2126284e90517e454a508e9b25099214237c504a896a908284d514a14230cc520a1426f8b50c920a6c95228c1b2304364608fa5f8b506390d26c6a8b51b6508354a123a9686aa0a16a18e458c1152649390c91821426c8df294ad0c509d1468287e98624a304518b514e0c9274628f23e84987d4b41f48295a0fa204688c118a529621ae1964b46b95a29441452a8a2d44e869a9219664821cc71be27c579051aa5088884f9421f44e98a0872849888b27a414538b52a41426989715e484b12e416e9891d0c91563e8a687d2a435c3247d24a30c8e94a16e294579051365681ec88a3a4c84fc8c98e2ec549391be508494c9272484b50bf1be5c89c8af2c4bd)
closed_8_79)
set_option maxHeartbeats 8000000 in
private theorem closed_8_81 : ClosedState 8 238 (0x140, 0x2000000000000000000000000005550000000005540000000000054000) :=
(br 110
(k 8 20 0x9f20a1be628c10c1334579321c616e1e44c8c54f46b9721c621c8096a0b937c718b52742cc6786094515e6286fa6a1b28e83e8a71365a84e8a713e20cb720a5882bc5c9be38cc904b4b3172324df1c627c20a314df3645f95228c37c7186f8c119a2742aa6a11e4f4a896a554d10cb25a15e5c86593a2c424c849526a824c358a91aa6f85992d16a28c809c61be2bc6c8b5169106238d51ae5882d53d192564d12841922a4599be3e45f82ccfd35c8094a0b51562baca9551144b44e95528a9a8d717e3546548a8d520a5087e8f902e1f231ca7152474d90e31b6344848d9294ad028cd938cbd)
closed_8_80)
set_option maxHeartbeats 8000000 in
private theorem closed_8_82 : ClosedState 8 238 (0x140, 0x2000000000000000000000000005540000000005540000000000054000) :=
(br 112
closed_8_78
closed_8_81)
set_option maxHeartbeats 8000000 in
private theorem closed_8_83 : ClosedState 8 238 (0x40000000000000000000000010100, 0x2000000000000000000000000005510150011400000000000000000040) :=
(br 80
(k 6 13 0x4945e85e94921a29c5ba220931baa089130433c5e9254745a86b91515e2fc5a8dd18a4f4e310518a474679251012d4d90bd13e24c4d8d513d15e808c516e364404b51fa5c8658c11b2414ad)
(k 8 19 0x4649499652444495061a22408dd10523209b2ccdd214c108298236cbd0e31021e4d50969c61c48096a17a24c6a8d71ba2542fc6a8cf0bd2d46e9824484388e8d719e2ac628609ba4286b8dd28a2d4810dd19e1825e82f96a468d50d52223146e8c12244c462905254d90828c730c378c51ba1c62fc6b982354464598db1562545fa4a12a18636c391ba534b50dd17a2144f9fa5c824a6a8d738c6e8558d512638cc105e982215191051c62545e8d536422cc521a172254629fa4885e8db11a25c2f4c50c529c3049c8fd21a6e8718609ba36cb908c97a578d906d97a28c578e31012e428a5e8b930cd70b915e6a8718b31164645c9012d4639321561ba718cb11114e374629253642f45b8d92441b2489392d21f4a09211968e81ba3598138c5189b17636cb92742442d42ac91182718d91051865345e8972e4404928e31b26e8559012d22ec8893a25a2e48285c8b514e41519264ad))
set_option maxHeartbeats 8000000 in
private theorem closed_8_84 : ClosedState 8 238 (0x40000000000000000000000010100, 0x2000000000000000000000000005510150011000000000000000000040) :=
(br 82
(k 6 15 0x2023742b48293d20231c988dd17e7185d9311b65c8a89011825a82f45c982224389111228c8638dd21a1cc8c886901304990bd1721f236cb52a24c45f442986156464cb3643746d9710e632c9d)
closed_8_83)
set_option maxHeartbeats 8000000 in
private theorem closed_8_85 : ClosedState 8 238 (0x40000000000000000000000010100, 0x2000000000000000000000000005510150010000000000000000000040) :=
(br 84
(k 6 14 0x2e46b85b8cf1ae6e8b68b913c314678cb20a1c8808d74d42848097a2e224cc89292222046d9be1ae374508509c64885c8b51ae6a86f8b72220f2678c12fc1b64f8af19e35c8e911294414498cb23a3649d)
closed_8_84)
set_option maxHeartbeats 8000000 in
private theorem closed_8_86 : ClosedState 8 238 (0x40000000000000000000000010100, 0x2000000000000000000000000005510150000000000000000000000040) :=
(br 88
(k 6 14 0xdb4d46a88098a18a4046e9fa2aa45c94a4a0bd3744948a8b32025c89115e4c8578e30628d52e47c8dd1ae5186d9265086b95543436cb510d23a2dc5a8b93641226e8d716a474a906e8db5a4a5)
closed_8_85)
set_option maxHeartbeats 8000000 in
private theorem closed_8_87 : ClosedState 8 238 (0x40000000000000000000000010100, 0x2000000000000000000000000005510140000000000000000000000040) :=
(br 100
(k 7 19 0x6e8e2459311020bd28c949314446086594518238c4f842a5261846888a322f462a6a0bd32c7194d14e5a86e869119474b690d1225489889f19e29c6e94a1ba4a42d4c12c421a658dd1c64e8b911111a524548a735432c30c6e8be17e3755119e7e86f92921a30c5c93210212e4e8a522a4346a8dd0a738c5c8d916912e38c5493910a194c10f92c4a1)
closed_8_86)
set_option maxHeartbeats 8000000 in
private theorem closed_8_88 : ClosedState 8 238 (0x40000000000000000000000010100, 0x2000000000000000000000000005510100000000000000000000000040) :=
(br 102
(k 6 16 0x2e460817c3a98229d291112822cd190bd232488b10c32244c85c8dd1624048892622235c628a71325085f8d7172374434b30658e64a48d11911a32c9314254830cc13246a8e3)
closed_8_87)
set_option maxHeartbeats 8000000 in
private theorem closed_8_89 : ClosedState 8 238 (0x40000000000000000000000010100, 0x2000000000000000000000000005510000000000000000000000000040) :=
(br 104
(k 7 22 0x30c468c91aa1422d48a8c91a4196678692922649e8dd24a29c648649aa5346f0fd1ae50486867905192619220d7214638dd2821ba3546f0dd1aa434911f430c594c924a5c88a89b20a14e32519119444a510d0dd1f45c85c9aa126488a5224154598bb0c92e4529620fa2446198a1422e45a8dd13616a374bb274196618b124a374cd)
closed_8_88)
set_option maxHeartbeats 8000000 in
private theorem closed_8_90 : ClosedState 8 238 (0x40000000000000000000000010100, 0x2000000000000000000000000005500000000000000000000000000040) :=
(br 112
(k 8 22 0xa28712ba21c24c6a8b91824e4a08fa2da2ac5689317a17a808712342fc5a8b71462cc5c8518c11be2d4438724a8c289518a3043984d972354750950fe21c3a88d0db18a518d92c41fa2dc16d7d2e42b54d0931725e4c10a71ae364d52142b46b8c30c34d42e53113e2bc9482e4bf1ae4f4df2242cc24cc118a3541826189725a448d920a2526f9221722b4589350b92bc6f88096a18a929320952e45e853912494a108292d16a5c8df0fd2246a9a20b936c6a85e8b937c9a8569762245593a16e4046c8bf0bf3048295225230c3044c94d5f46f8b913a166a884f4fd284304951b264860898986186348a28b22244c8a9192668a0866a622eca5)
closed_8_89)
set_option maxHeartbeats 8000000 in
private theorem closed_8_91 : ClosedState 8 238 (0x10000000000000000000000010100, 0x2000000000000000000000000045540000001400000000000000000040) :=
(br 100
(k 6 12 0x4344148c8ab11a2f4d90b717e33d2108293d1cc4187d0bd494c110516e31459894a6a5a8dd0b70ab27236495202668b9)
(k 8 23 0xd926a2dc4905091920a6c98a18a36433c5b8b111e6d8d126238ccd0d919a2c43346c9226a82b46889934c38c6899a22c1b6669095142c5390d32446a9ba1960d319a509052a2212a08c5126264cf0cd1a236497155162a6866a621b26a8508c51b6344dd21418a354d91753348d05f8a15d432c628629662c4d9254222568e31ae1b25786694613e3746a9051f29892110120a484b12124e8508711ba0e2374390c51ba9a84888b176928db09f18a6146c8711b64c8669311664946d92a5a8434444951b64a49a9b25c824a498e33341aa2cc5a8db097374928921ba514854241aa4795512e27cd90d515a254be8b71ba488b92f4354124458bb33c2c49095d10628d050d75142ec58a9a0d7434588d9252578849ba15e33c98919264668869210c54a4568cb1568e86c972172474668dd12a4a5250868d524c578d93e44f4558b92324946e96a12a3746583a96525c254b72f4c1))
set_option maxHeartbeats 8000000 in
private theorem closed_8_92 : ClosedState 8 238 (0x10000000000000000000000010100, 0x2000000000000000000000000045540000001000000000000000000040) :=
(br 82
(k 6 13 0xad1aa12488925122668888ab3644f45e93524a2bc344b14242f411a36449444564b74841cc4b83b95e494908868c916e32c9f1a62ca5e9820d917a2485b982718558f91b62ecb5)
closed_8_91)
set_option maxHeartbeats 8000000 in
private theorem closed_8_93 : ClosedState 8 238 (0x10000000000000000000000010100, 0x2000000000000000000000000005540000001000000000000000000040) :=
(br 126
(k 7 17 0x598c90af24a50833cad13d1f46691215a474909292345584453108b2244b9252542bc9a94523a4c84a89720a4245393a19634c649210d3494a50b321a274911aa1762949a8b719a3444a8d92c41a65089515a49449456966166365310d90ee5297a2521a44e8591922944c8d52d4364688ad0d925a4185917a32c908a31394a4b9)
closed_8_92)
set_option maxHeartbeats 8000000 in
private theorem closed_8_94 : ClosedState 8 238 (0x10000000000000000000000010100, 0x2000000000000000000000000005540000000000000000000000000040) :=
(br 84
(k 7 20 0x4d46485797564c438b733cb483647ea1a4a8b519a25c2bc6482499a34c5d8b14fc434929ba1624442c52924a8387e91d13e3546e92528a6086f8d90fd21a3548e88d1b64282d12d1643545f94e1aa494c11ba5c90506f8cf13e34ccb1aa49436cb916a2c44b4dd1ae52841d091b22ec608b9202182528d738c2244f86992541c6e8a5077304374f90df2e4bd)
closed_8_93)
set_option maxHeartbeats 8000000 in
private theorem closed_8_95 : ClosedState 8 238 (0x20000000000000000000000010100, 0x2000000000000000000000000005550000400000000000000000000040) :=
(br 96
(k 7 17 0xa12126a8628db2d48e83e8b518a2fd250af0a1254628d533c6384b4ae92e5a420c4a8ea1a630c6392236c314b10b718a5f8d929426c33ca112e1b6528d327424a4a8c31b6222678b494216aa69922aa2744883992a16a8e861a425c8698c517246436c618b919234ca52a42c4a08b911d3242fc8a94a568df)
(k 8 20 0xd3186434145374df1113145d8d92c435c3e8af1a62c4314dd0dd3442c48f2742123446293a364d506993a31c6e8d50fa6484446a9b21ba35c9291d37c950fd125156254639b221237c439ba16e344869aa4886e83749d1661ba629b24544543a9be1f436495135354990d305f8c528c6a9b24542c4949151aa464fd2840da21c559351622dc2c4af23a575090cb16e3246e8ab14e2c4d90d920a4746a9be1ae3644448298a4045f8c9454a504f83ca1a29c4c8b134c638d90d922a354c92321193546c9be18a362848990ea464a51ae548374d9196111374af0dd344828a118a324ad0588911aa24a5691d2bc3745686e93624a8e9b20ad1aa6e84d23a4d428cb1232508324d91be4a9010b12762645f8db294b511d122176324809aa4546b86994a0fd2fc828bb2123446493a0fd244dd09d0c26291906a95e444ad0398991426f92a2422546d8c92d437c6d8bb1ae2d4848dd2a4b9))
set_option maxHeartbeats 8000000 in
private theorem closed_8_96 : ClosedState 8 238 (0x20000000000000000000000010100, 0x2000000000000000000000000005550000000000000000000000000040) :=
(br 94
(k 7 16 0xdf1b2988618f20c337c6c8cb4742ac8e95118e30ca50829be36435c8c8951e44649297e488544629b22ec68992139364dd06f95e2ecb10fa3042444a86ea42324928cf0dd2c4b509fa2a1466f86e96a5083a8b5122414a911115d37cb9)
closed_8_95)
set_option maxHeartbeats 8000000 in
private theorem closed_8_97 : ClosedState 8 238 (0x8000000000000000000000010100, 0x2000000000000000000000000005570000540100000000000000000040) :=
(br 88
(k 6 12 0x8a98a18a648448c717e424d108512a5588c8d11926c8968d11b228c55867374252428d915e2ec2bcab354314a50db1ba25a688c50af30c8a9320cb1f4b887112a36432cdd0d92b49d)
(k 8 17 0x12e6c8d10d53244946a8b322218e3444d90d13e18a37442a426491217e4649486886899e6491a0d34a4578d90c31ba35cc519a3242bcd126a18a344538c918e5f932212314598d91ba18a648628b32dc1ba628d725233d190b31863251d06d2322cc6899a48831c6ba62354628a70d522a32d1d16e24a26c6e9761b2488968bf404950404698921d4af13e2025b8578cb1a6404ab1311ba6c84f9aa1a635c6e8d54d49d04f4c517e2ec638d73243146e8cd1921ba9e86d1028489911d19a80824cc520a26c559b25286d8991ba0b222c314679026149a9921926686e8ab18a2025f92936431c6b9310d9374d12b4434514c91a21a26e8d9046a5a35c488793542022487516e354192658fa3746c8d72744744a8d916e35c6a8dd29426aa4911334a9))
set_option maxHeartbeats 8000000 in
private theorem closed_8_98 : ClosedState 8 238 (0x8000000000000000000000010100, 0x2000000000000000000000000005570000500100000000000000000040) :=
(br 90
(k 5 11 0x19242864996244790ce1a250494a5a192504589322d2484950889922444c8519624e8db)
closed_8_97)
set_option maxHeartbeats 8000000 in
private theorem closed_8_99 : ClosedState 8 238 (0x8000000000000000000000010100, 0x2000000000000000000000000005570000400100000000000000000040) :=
(br 92
(k 6 15 0xa91322424687d0689322324686195242868a8a18613e598ab2dc354698c91a22eca706c8ce6388c8a31765a89098a08913e628c716a6582c5111a62dc9d0bb1a62aca511d1622942bc6c9aa2dc95)
closed_8_98)
set_option maxHeartbeats 8000000 in
private theorem closed_8_100 : ClosedState 8 238 (0x8000000000000000000000010100, 0x2000000000000000000000000005570000400000000000000000000040) :=
(br 80
(k 7 14 0x29432c638c514a354b10b114a29c9e949324192528a71666d88096e11116258459902454c30cd0fe2c4649350dd345090dd1ae1b6324618d32043f8849a21a25a95a0dd324324c320a4f4344d52a430c5495d1922542c4cb26a424b9)
closed_8_99)
set_option maxHeartbeats 8000000 in
private theorem closed_8_101 : ClosedState 8 238 (0x8000000000000000000000010100, 0x2000000000000000000000000005570000000000000000000000000040) :=
(br 94
(k 8 20 0x698d734434c892223646691908694625c828d106b91a4e9222723145b848966464b90488cd22c358b921a2726893219a18a6986996e30c5c8752842e4488d7254364599190c3284ad09516e4d45690d1ae1122fc679962e46c94a09334c468c9222464324a5484524648619422441e511176548414d11a61d48c8ad1961b25986a972558444688c32e46287b30a0b91e469a520f2424810d54c4668c70b92844e8a92c432451830c791fc909651112ccb5)
closed_8_100)
set_option maxHeartbeats 8000000 in
private theorem closed_8_102 : ClosedState 8 238 (0x10100, 0x2000000000000000000000000005570000000000000000000000000040) :=
(br 111
closed_8_101
(k 0 0 0x0))
set_option maxHeartbeats 8000000 in
private theorem closed_8_103 : ClosedState 8 238 (0x10100, 0x2000000000000000000000000005550000000000000000000000000040) :=
(br 113
closed_8_96
closed_8_102)
set_option maxHeartbeats 8000000 in
private theorem closed_8_104 : ClosedState 8 238 (0x40000000000000000000000004100, 0x2000000000000000000000000005510154011000000000000000010040) :=
(br 80
(k 6 14 0xaf1be5c8dd0df1012e4bd22a1f21f48a8a48b91ba4d8b526a3f4c10fd1013046ea421011f4349590de1f2529961aa444bf0719823549a91d3642bc6e8b51aa14a8ea1a18e41428cbd1aa33c444990f92d4ad)
(k 8 18 0x9b0db186558dd16e1aa33c6e9121ae4743e89294e374851251fa4a9821aa2bc949251b617e8a8f91311b62143545591216e4a8721c64d8928791126e9720df18e3646e8db2e4404538dd1be6090d05f9312e46c86911a29d19244172282428e3304868cb1111728c836cb925a6a9321b2444618828bb1365c93a222434638658d9182988970888c12ac8697e18e474949311fa38cb906c982444c30b3112444bb1ba5286e8d920a44432c6c9aa1aa4446e96e2224c88885c9328c86ca1a1c66095a1965249889b1213e426c4f888aba3f4a298211938c9106f92226c8297217235c6589b26435c9520219e474dd2d42fc9685392125a3645189730c38cdd0389b238ca08c127c364db0e30f930c6e84ba521829e9121b21863588b2823046e90124428c8ca2a19636c6e94a1ae30c658db24a1b66e8972b430c5148b13636cb9121172504658db274bd))
set_option maxHeartbeats 8000000 in
private theorem closed_8_105 : ClosedState 8 238 (0x40000000000000000000000004100, 0x2000000000000000000000000005510154010000000000000000010040) :=
(br 84
(k 6 16 0x2621067c8a515a8c88c97219636cb51ba101374888b511a5e8444c31ba1965ba3a1962bc8c86594a2223b8ad43432c3748c90a2f4c111117e33ca105e9c6364678cb1112b4d520a027971444678ad30c6b8dd1722849d)
closed_8_104)
set_option maxHeartbeats 8000000 in
private theorem closed_8_106 : ClosedState 8 238 (0x40000000000000000000000004100, 0x2000000000000000000000000005510154000000000000000000010040) :=
(br 88
(k 6 10 0x1212b46a86a8db18e2b4a70a1202374fd12d21a21c304dd494414608910d52e44e4498d92bc990e31822948291d2a412a988a497636cb5)
closed_8_105)
set_option maxHeartbeats 8000000 in
private theorem closed_8_107 : ClosedState 8 238 (0x40000000000000000000000004100, 0x2000000000000000000000000005510150000000000000000000010040) :=
(br 98
(k 6 13 0x658888c138c80861951202444a69b20dd2f4b90c111d27a6c9220b92f48691d10d4447186e93e5085590125448c26cdf13a1ba30c7929a4c82e51921a3747194b14236c374c12a4142374db30223c988871c6304b1)
closed_8_106)
set_option maxHeartbeats 8000000 in
private theorem closed_8_108 : ClosedState 8 238 (0x40000000000000000000000004100, 0x2000000000000000000000000005510140000000000000000000010040) :=
(br 100
(k 7 23 0xdd222304579451c62941bc4389319654888865a329a865a52166374cf0f91664f832d191ba22cab0ab2a252cc514914e3e437c9f18a1969888c8fd2ec7d13d19e182548df1ba314304d92842a4608fd2c42342acc51ba2c4374a69521fa50861a7229c7193a1a51764b54927a4c4d5065aa211a3e8c5254186888951423746f88898a354991351161829487e9112ec7c8629621964a96a1861424842c9fa4a46a8618a12645a86292a454b9)
closed_8_107)
set_option maxHeartbeats 8000000 in
private theorem closed_8_109 : ClosedState 8 238 (0x40000000000000000000000004100, 0x2000000000000000000000000005510100000000000000000000010040) :=
(br 102
(k 7 17 0x4d859304488c22c432c5094e0691068090d20a3547d065982618c50869862c4991b10b233c6d8c11ba29a9484c962101124912a42cc588c513224c4d97225a284588b91264486d91d1014a45c8d51965e830cc11aa648e3)
closed_8_108)
set_option maxHeartbeats 8000000 in
private theorem closed_8_110 : ClosedState 8 238 (0x40000000000000000000000004100, 0x2000000000000000000000000005510000000000000000000000010040) :=
(br 104
(k 7 20 0x1ba4a42846c8b310628cb112224c6a8b70931b235c4d8a49622a45996a1623545385890d414354b516e578948df1ba1066b8b52e41be6e8b92224b46b8d5264284598d74f435c4152910513a4686094e1663a86789d1722cca89326185a9191194d4c50948891065789121a19e4a4418fa13e5c8dd16a1ba31c8b11a648648a11b219e8893d0ad196618dd2941668c88713e2946b8b1136374cd)
closed_8_109)
set_option maxHeartbeats 8000000 in
private theorem closed_8_111 : ClosedState 8 238 (0x40000000000000000000000004100, 0x2000000000000000000000000005500000000000000000000000010040) :=
(br 112
(k 8 21 0x2a253421c568e21263a84a4b50d22e42422497a136608fa16a404929192643645a86c9824a82cd250fa2546c8db2324884a9010c12ac6a92923415a6b8db1863645e8504b91622f4d50b70c616e478a69766090a1622b46082c4ab2e42ecbd04f982265191b24482e4bb112554c5030c492b4464a31be3546d86f97a27227cc52742e44e9311822cc4a8a73242bc8c89093a1721bea491e12d3f4891aa4a4d11012523643f4c119221c4e8d120a5485f8c512e1869a85b84d4b44d8d133435c9a8af23a2024b47e9721be4494217a3046a8c90c917a908b519a344a5)
closed_8_110)
set_option maxHeartbeats 8000000 in
private theorem closed_8_112 : ClosedState 8 238 (0x10000000000000000000000004100, 0x2000000000000000000000000005540005100400000000000000010040) :=
(br 90
(k 6 12 0xad11d25438c6ca6a15627c4a9660d92045b8b10d92549aa0a1aa5147186f9052745389ea525088292d09a4f4d11b620a29c68929324404dd)
(k 8 21 0x5587e8bb4343f50111628a5985192132421c3f4991926882bd090ad37c869222124b4b10688b137c6993a1be26a908911092bc5549d0ad186344972f4146568808cb2744c8b10b1242a088e8c91a65384494528232cbd04495e2fcd109d14e4899a17a2c42c4df14533421c669221be34c9d3542025b46a95a244324990ad186404bd1114c420c9a96221a4f4489354a4d9067905364264658d51a26691a12610a6989714627424a24ca7156668d908490a37cbd0be90a28cc905e9be334d10d91be2f5111094a4950df0df35c9e8bf0bf35434c4589733c3346c8df4d447486a5204d434598d91a296830c971aa244bd2841a26f8d92122c4344c90fd10e344cd0d11626a8658df25433c3f4ab1924044097e35c32c5f8c91a23546b94215a5144a8d511a5985689d0d5284bd1111be4946b976548928a90b31b627a494bd34c3342b4269522f45995e414dd0d917a0d534c6c95216e2f4618dd2ece3))
set_option maxHeartbeats 8000000 in
private theorem closed_8_113 : ClosedState 8 238 (0x10000000000000000000000004100, 0x2000000000000000000000000005540005000400000000000000010040) :=
(br 92
(k 6 14 0xb114526a9693910d2422c43d1926f84354520a1fa539b21be1fa9a92d0fd2f49093a0d53646f9420a337c4152117a548dd0d91312022c8a71ba5a8e3)
closed_8_112)
set_option maxHeartbeats 8000000 in
private theorem closed_8_114 : ClosedState 8 238 (0x10000000000000000000000004100, 0x2000000000000000000000000005540004000400000000000000010040) :=
(br 96
(k 6 13 0x17a3644649e83a91a374d70d71ba2f45996e162334829aa1212f45794921a4b85b86c9ae2fc4991108f2b4950d50cf2dc1649710d5046e97227a2fc5e9292d44b44b90d1aa718fd)
closed_8_113)
set_option maxHeartbeats 8000000 in
private theorem closed_8_115 : ClosedState 8 238 (0x10000000000000000000000004100, 0x2000000000000000000000000005540004000000000000000000010040) :=
(br 82
(k 7 14 0x414928b88d732d750b10fd2e45e93a2522752117513a2ec27511334444dd05ea7a2b46e86e99e1ed090d334419a3385890d14e25d090a7244a10b92622dc6e8d1252514829012d41b22f4398927188289524a2425c9092d237c8887e95a38cc1)
closed_8_114)
set_option maxHeartbeats 8000000 in
private theorem closed_8_116 : ClosedState 8 238 (0x10000000000000000000000004100, 0x2000000000000000000000000005540000000000000000000000010040) :=
(br 98
(k 6 13 0x8e92919e1ae4e8f9093222224518c31a21464649d1c6668494c119a344648e317a374bb1aa13a1f4568bd19a3542f45993e6c8338c11112c24e8ba8ad484a5)
closed_8_115)
set_option maxHeartbeats 8000000 in
private theorem closed_8_117 : ClosedState 8 238 (0x20000000000000000000000004100, 0x2000000000000000000000000005550004000400000000000000010040) :=
(br 96
(k 7 15 0xbf05524a26a588d11b615e475392d44749492a1152846c93a37c324848929224b4a089a8a15544a44e92a6a8868b709924aaa8648b51f42d52d2f440426d551923444a9351be2025a95a17e23a4a8fd15a5c86a909172254568df12d2f4a9)
(k 8 18 0xdd0df18636c364d52841a26f9091053646393a1b24546891a1b237c6a8c30df1425f9320b71966a8d91ba1aa364b323a4a89c8344df3745d8374791a66c86893a434b10888b73646a86e9760d53648492225c6791532435c554b89111ba1ba4a8d73542dc888951aa414c92a41ba7e8c70dd14e2548a8a1364828d50dd2a42726c8a9324ad02dc9a9a24646a92117e6f8508994244d46a9250fa6c9010bb24a2fc950d92a48a8a48d926231c869925a86a8c720a234908699ba2122646f93a0d54b48895a2426486ea820a137c9092a186254648ab2025a89e8d71a248464a8a52436c558d72a4b902acaa9b26341452122a3c8588fd1121644a8d1252234af09b1aa4645d8c70d519e4944aa5a4e83c89d1ae244968dd2a428e474619be4546c9411ba5a85f85587723a6f8a92e4bd))
set_option maxHeartbeats 8000000 in
private theorem closed_8_118 : ClosedState 8 238 (0x20000000000000000000000004100, 0x2000000000000000000000000005550000000400000000000000010040) :=
(br 98
(k 7 20 0x18e2f42289ca162423245f8dd2841365093119235c6c8dd23436490864a823748493a17626c558c12042744b89b192424988fa1ba29a648530cb1f46b95223a25c699310dd2a4991212cc2fc6e96a4644745b882a4216e5a86e9524a4950649a64549097209f424b112522220cad)
closed_8_117)
set_option maxHeartbeats 8000000 in
private theorem closed_8_119 : ClosedState 8 238 (0x20000000000000000000000004100, 0x2000000000000000000000000005550000000000000000000000010040) :=
(br 82
(k 7 14 0x1a2374588c92220c527c5f86a9221fcd31011622fcb50d511a3143148097e4943649d30418a438bf202325150951092c48e9fa05b93a6c8468fd4445c8c12a437d050b08cb37c8a87e9825e8314649151e431cae8df304ad)
closed_8_118)
set_option maxHeartbeats 8000000 in
private theorem closed_8_120 : ClosedState 8 238 (0x8000000000000000000000004100, 0x2000000000000000000000000005570000450000000000000000010040) :=
(br 86
(k 6 12 0x4087510126433ca523a414618448991b26282950122a10231c5c91618a33c9b32436c6786b95e364d10668dd4a4648bf1ae548619291b23446e8648dd294a1)
(k 8 18 0xcd28c4f8970868d54e4a289f25224a3449090a6286a8408d531418a2dc791aa6688e8d526a1265d9921566e8cf24435c6e853992584559210c94244f4498ab19a33ccb0a498a2ec5993123a8094a1b23143451d0db2dc2dc6aa420cd1ba5590518a658629a64a81b26294a2ac9e9390c519e374b30a8a924c5192643646590101d4d11b2295112ac9a88490149418a649462b25346a9114649d04f8a317e354668c95442dc6a8c921a4886a8bf2ac156a89761b229cd111544428c9d1690f2494952e44c4828b70d10d126433c890bb2e4c909d0b9254679aa1924a45f9050b93546198a146324dd1b25786a8325171aa3646394a2644246493e4049c8638d546431c888dd4a430c808dd1b21e52d0dd0d927c6a97250836c97106146404d90c53544a4dd08f12635462891176404c907d11e2445c8cb344314618b91b23251d0c91aa364688dd1b62cca108894a5946299a414a9))
set_option maxHeartbeats 8000000 in
private theorem closed_8_121 : ClosedState 8 238 (0x8000000000000000000000004100, 0x2000000000000000000000000005570000440000000000000000010040) :=
(br 88
(k 7 17 0x772e226c8884f9921926c8d1101166365350db14a2ccb710915e6a8428cb0a211e4f4a125a324c50628f24b44a89126226cdd0a30912525c8dd15618a50a3211d1864c46e8f24b46a9524541dc5c8d10d1354374a50c92326393a202344404c68d14d44a4c516546499)
closed_8_120)
set_option maxHeartbeats 8000000 in
private theorem closed_8_122 : ClosedState 8 238 (0x8000000000000000000000004100, 0x2000000000000000000000000005570000400000000000000000010040) :=
(br 90
(k 7 16 0x30c488629751aa374a92420dd15632c792c4224224678dd1e42a8a334418a414793241863c86721a2acad0cb131214b90a119e4a49a8934b41aa324d10ee4f45c84f9624549d06ea32314508c92822c45c9321ae2c4518b91ba4a8db)
closed_8_121)
set_option maxHeartbeats 8000000 in
private theorem closed_8_123 : ClosedState 8 238 (0x8000000000000000000000004100, 0x2000000000000000000000000005570000000000000000000000010040) :=
(br 94
(k 7 20 0x272116205091861ae6c8648a32e434c5c8cf1663542ccbf24424c9a951344414848b92ac25c3148c9163449895a1314b4314d31b217e2bcb91224a8649390de122558af2329085f96125221a848b9156484a50c31b2638488d13341ec6b88a912464cb03b8c51e43248293a4b44c952094a324c48a8f22742acaf1291563144a9a6232669621224a44c8d11525a8514688bb35c6683ba121aa48862909166528b91051762d4a90c92b4a1)
closed_8_122)
set_option maxHeartbeats 8000000 in
private theorem closed_8_124 : ClosedState 8 238 (0x4100, 0x2000000000000000000000000005570000000000000000000000010040) :=
(br 111
closed_8_123
(k 0 0 0x0))
set_option maxHeartbeats 8000000 in
private theorem closed_8_125 : ClosedState 8 238 (0x4100, 0x2000000000000000000000000005550000000000000000000000010040) :=
(br 113
closed_8_119
closed_8_124)
set_option maxHeartbeats 8000000 in
private theorem closed_8_126 : ClosedState 8 238 (0x40100000000000000000000000100, 0x2000000000000000000000000005500044000000000000000000014040) :=
(br 88
(k 6 16 0x1ae0fd504539251ba508b90d514e4144d95e1aa28c5b867136498829b2112384b508319e24cc914a16e374b30fd20a548242509062645c8d90d92ccad)
(k 8 23 0x2dc6a8618d520a6086190d0f235c968e12642648a81b8c3544ad04d8e12142cc931051863852d2441c2948ad2423545b91a0992bc608d71c2508708b91ae26c2dca121c2528c8d529c2e46a90d15e284708d72a4494708691724a4868198b31c22e4a92d4434639730993544a4679223842cc618fa19e4085252d2e4c90c118e20a678b51153245b83248c9062d4b31c24f84f85689f2cc4d8a11291162348d9351bea49ba1c225a384d51ba2226492a20a26c5a899142374d90598a73245c8870cf2440fa4a48699235caf07e992434468d72646e89490527c4f4599c2364890e108712226cb51ba4d40fa518a730c2d46e95a1921d44c972364186ac8e11725493a11a1961cc4d8d71b2508b916a252648dd1c20925442346c9822646491130c2e45a8c7274a5))
set_option maxHeartbeats 8000000 in
private theorem closed_8_127 : ClosedState 8 238 (0x40100000000000000000000000100, 0x2000000000000000000000000005500040000000000000000000014040) :=
(br 98
(k 4 7 0x1c21c250861aca09b33c63a5a2d4548d9)
closed_8_126)
set_option maxHeartbeats 8000000 in
private theorem closed_8_128 : ClosedState 8 238 (0x40100000000000000000000000100, 0x2000000000000000000000000005500000000000000000000000014040) :=
(br 102
(k 4 9 0x304464948a12944b51127a1114a48a8b92dc6e8e1)
closed_8_127)
set_option maxHeartbeats 8000000 in
private theorem closed_8_129 : ClosedState 8 238 (0x40000000000000000000000000100, 0x2000000000000000000000000005510154411100000000000000014040) :=
(br 90
(k 7 17 0x2ac868c332c38881136d8888919156248448b71b24742ad5b38c30c578ad16e534598bf2445d835d3514a1f235c4a9360b324c911fa6083556d0f91aa2ac6f922262364619365c86092519e6e87187e8cf20a618504c320a6586c9112525142cc891be6086596e4c901)
(k 8 21 0x1b2105202618cf1764745b83295631c2ac4f8d519e35c8111d2da3f49292a12a364dd0a716e30c6d9111192cc504dd214c106a8df17625c7d10120a4a8908bf1864d8598e31ae6e826cd516636c8286f9414648511913e8a97215633c6e8474c31c63746f97211a514539aa44824a6a8dd20a4048c8fd2e43546e8bf11a252514b70b71869886e91929c7e98233c91037c4687d464678e31ba2dcc115e13e38c374d712e0ba5149e9865c826cb915e6a9322221ae2446e9b213119e5f8d726a6182dcb28d9244809211365c93a06b8db2e46190a1aa578638f91864c85589921a888464cb1aa6c80ea6b8d5202428719b20cf26c61a222fc7e86194e2ba23c5c96d1be254869326094a1763046d8608cf1b214a808888fe3e8468b317636465aa221a2e4df0f91b232c60a6a25a3645c8dd49433c5c8d74643f4364b718632c9d0dd20a2e48c8cb264ad))
set_option maxHeartbeats 8000000 in
private theorem closed_8_130 : ClosedState 8 238 (0x40000000000000000000000000100, 0x2000000000000000000000000005510154011100000000000000014040) :=
(br 94
(k 8 15 0x2b4a09822049c86d8c336438c27d0525a5042248096a1c6544dd5b44046184f94135c2ec791292d46e8d21152426b84048d0de968dd0c11b638cb51f4186414c11b2a286e8d912e1c6458d71b6504b90b9065a322e47916a27c6d8dd0bb3042e46c92e5286f8b526a3745b95b056d3913e5c929125365511364451d08714a374186568b31c63748d18d18e3c9450c11ba404b516e186354df0929c6364a0a3a4888c86f9722dc464930b91f2518bb22236c9d)
closed_8_129)
set_option maxHeartbeats 8000000 in
private theorem closed_8_131 : ClosedState 8 238 (0x40000000000000000000000000100, 0x2000000000000000000000000005500154011100000000000000014040) :=
(br 112
(k 8 18 0x1590d95449c8928e21b22e45e9352041826c83f4b326a498499720d51246089b2f47d0618bd166568bf2822425f4c11aa2d48d1191192f48084d9721ae2e4c110123475030c9325a4048296a36436c568d91865e8af8590b32f46c8d715a6092224235c5e8828db15a26cb90ad3642ac928ad3046a90a1aa4046c8a08df304364b30d9172244b52541f4304390ad1642b46190a194538a68a72aa2b44f97a11d15a5e91a15a182619352443045992a4486c8d50b73046f8b526416a6188297237c6a9010c32025e93a17a15e5d86f982354a5)
closed_8_130)
set_option maxHeartbeats 8000000 in
private theorem closed_8_132 : ClosedState 8 238 (0x40000000000000000000000000100, 0x2000000000000000000000000005500154011000000000000000014040) :=
(br 80
(k 8 18 0xdf12d1be6a9721aa3f436c638d51fa5197a2dc31c5b8dd2ec1261f2a097a2dc57a221491aa2644fa821aa414b91fa494504dd26a6081125049332c6e8d71721c6444c10d72ec8096a0df1f2608a70c12f45a92d0c131ca886d9761aa2f45a9965286a91116e8e83545a99614a5f8dd434282808e319e19e8e8b70d724a4346d96a1ae29ca5364264718d50bb17a444a50bb35c6e86596a3644e43e95d1be2d4c12b40853551d0de264528df16a4d46c8ad15e404928248df2f4e1)
closed_8_131)
set_option maxHeartbeats 8000000 in
private theorem closed_8_133 : ClosedState 8 238 (0x40000000000000000000000000100, 0x2000000000000000000000000005500154010000000000000000014040) :=
(br 84
(k 8 19 0x2926d88d4646e82dc37891374618791c25e87c8bd26224a4c4af32c38c5e9111c237cc10969c2364658494d91be3846597a1722ccc3474172618dd2023642dcbf2d42e42e4dd1b64c45a8c11c20dd24a6c8c11c25f93e19610a2f4c12942244a85b8bd2e42dcad14e444d506594a30c6e85b8c12222948c97e8686a92d1b21f2404b519e1fa6585c97e17e32c439825090506793114a2dc3e9963e46a8a11b635c6e8808a123a5c8e10b717223a4146a90d064569b13649d)
closed_8_132)
set_option maxHeartbeats 8000000 in
private theorem closed_8_134 : ClosedState 8 238 (0x40000000000000000000000000100, 0x2000000000000000000000000005500154000000000000000000014040) :=
(br 88
(k 7 18 0x9685d93615a2fc2b4c117a3546c8db3842ac568dd2026f8354930fd374414710e32b48094e1263647c8df1ba36c2e52d2dc304708b70bc8e135c6d97235428c6f8d524a5793220a2345f8e145437c37cbd16e3548e87098e24a6c8908bd2aa31cad2842722dcdd1aa2cc568bf1ae8682fc5ea9238c24c6c8e32ac38cbb2025a8405350de4842e4e12821be29c718e12842149d16a364a50df0b74746c8d520a1ae2fccf0bf19e5285b91d274a9)
closed_8_133)
set_option maxHeartbeats 8000000 in
private theorem closed_8_135 : ClosedState 8 238 (0x4000000000000000000000000100, 0x2000000000000000000000000005541001540000000000000000014040) :=
(br 88
(k 6 12 0x7199a12e1429292d0e325426c5993116e9a8648e32946a9be1be48832ccd11112a354df0cd4943346894a4e838c8099a37c32c9f1669c837c7c95e4f46a849883274a9)
(k 8 20 0x6284547c9fa34c6d9110fd3142fcd50f9334990719fa34c38c5b99a4084b47199a424559291aa708708fd2022cc8892d324126384849112dc5f87d8951c69687194e448988628ab24c34c6495e488658c30d719a404708c92cc4a46286992a36d2d0f947434cab0fd1c65b94a13124a7e8d311a1112ac8e92a2225281fa65a62464698a52742cc294928b332c8e99a6888491128229c384b70e131c9c87e8c71aa22a928c919a1b638ca5095314af07ca1237c828c919a19a2153d2cca10e11f23442526f8e10e128c4f8e32dc6386f99219e24c649561c23f4718892bc38c4f8c926236cc50559be4244f90119e2dca523a414a90699be3846d83253932c38c36d3512231d2d0e119634c719121be1aa424af18e2fca90e31b61c6548808d51f24e8d1284ad))
set_option maxHeartbeats 8000000 in
private theorem closed_8_136 : ClosedState 8 238 (0x4000000000000000000000000100, 0x2000000000000000000000000005541001500000000000000000014040) :=
(br 90
(k 6 14 0xe30e35446388890219e31c910871223345188b2841f24c88119614a434a12cc21c8e8cd34438c22461902262554a09a2588558d11624a8e10509be3853d0e110d16e4f46a94254901)
closed_8_135)
set_option maxHeartbeats 8000000 in
private theorem closed_8_137 : ClosedState 8 238 (0x4000000000000000000000000100, 0x2000000000000000000000000005541001400000000000000000014040) :=
(br 92
(k 6 12 0x34c5993119a2b4fd08e9c6498354e316229c628719521f2599154b41666f86f9c61be4549f14a5089491914615e559411a25a8e1)
closed_8_136)
set_option maxHeartbeats 8000000 in
private theorem closed_8_138 : ClosedState 8 238 (0x4000000000000000000000000100, 0x2000000000000000000000000005541001000000000000000000014040) :=
(br 94
(k 4 8 0x2b4891261ac6da12708e3)
closed_8_137)
set_option maxHeartbeats 8000000 in
private theorem closed_8_139 : ClosedState 8 238 (0x4000000000000000000000000100, 0x2000000000000000000000000005541000000000000000000000014040) :=
(br 96
(k 3 7 0x252444628d7162708fd)
closed_8_138)
set_option maxHeartbeats 8000000 in
private theorem closed_8_140 : ClosedState 8 238 (0x4000000000000000000000000100, 0x2000000000000000000000000005540000000000000000000000014040) :=
(br 108
(k 7 14 0x3f42444a8c92aa31cab08512e254638bd1829c86f8539f21f2668d72c41927e886a7235c5f8c71a25482c4df2e431c5c8a713230428c8296233ca10e319218e1fa288bd10431c6d0f917a334991962a45f9092b41a6444ad18a1c637cab1722a432c82962464a505691d3e4b5)
closed_8_139)
set_option maxHeartbeats 8000000 in
private theorem closed_8_141 : ClosedState 8 238 (0x20000000000000000000000000100, 0x2000000000000000000000000005544014500000000000000000014040) :=
(br 90
(k 7 17 0x8c8fd1a65c46390d1c2067982508b70ca2246197e1a21125ba7223a6c81d92535436450a424041b2424b70c130c6790107d3444487e901284284a52425884c8708d54d4365251b6568578a11a216e2bd091fa364808bb254364a9)
(k 8 21 0x7e80f65b9011aa2acd92123846890d22a4849d04f8fd262414bf25232c6387e9a208b12e94935354990df0cb3446c89e8d92ec8e92a23217e2745d9b223a708cf0d9354a1021c5d2bc4687f14e15e2cc750c32ec3445092236c146514951aa8691510d1250fa33d1d1a64649d1fa60837c6b8d12dc37ccb0d9202234c71860875146188a9b62645544a899244698753040db304599aa4144f5150c730ca10d738440450a3a52830c329765549e8509223647081ecaa9aa364951ae0af354678fd30431c9e901196464404c11be414a52a40b71b64d51d282384d911d32c3646895e0d54b4d71150e11524f8bb222404678d52841b2248fd29417e29d0d1c215e5045f8a71fa384a5304ad023cd91861a630cbf19e2ac9d1a21b22448c9fa0e1364608d11ae568578d92120fa8e8fd294b1))
set_option maxHeartbeats 8000000 in
private theorem closed_8_142 : ClosedState 8 238 (0x20000000000000000000000000100, 0x2000000000000000000000000005544014400000000000000000014040) :=
(br 92
(k 7 16 0x8494a354808c11151ae8e9210a52622ec489fa23a4045d8d71051a64644b96e4e8909012d42d44e8df1764046b8d51c2508809551ae5481acdf1223549091d13a1be5b87e9524153d09d0a534c5d82f87311a264509be26c5a8e12541fa384af19614a384c10af2d46a95a05b95e244fd14a2124e8ad1052ec1a26f8d725cb1)
closed_8_141)
set_option maxHeartbeats 8000000 in
private theorem closed_8_143 : ClosedState 8 238 (0x20000000000000000000000000100, 0x2000000000000000000000000005544014000000000000000000014040) :=
(br 94
(k 8 24 0x2b22fc82882887092384a69190fd24a5f91226233c6891a0fd20a9888d1c246431d1d19e48863883076134498ea0d135c16e4490d1a22088aa321fa2dd1d1491d4790c31c2608364b71aa272608fa1fa1aa3785d07141437d252b430d1103c8af37c6c8494fd2747095118230c8a94a1b2122294fd1462ec9508e8b21d4378a50d505d1e45f92223a4a84a9765a8464fd0fd27423c6f8cb31c31ca506a9824853923a1224844a91d2d47094208b18e2545287b1965f86887b1368286f0df2841e44a9392d4364ad2642fc868d704a9fa28c6b95e5882dc5590d4b4508b5089464828e119624a1fa4489f222414a52a44f4124871861c45b8d709518e354589be384b9)
closed_8_142)
set_option maxHeartbeats 8000000 in
private theorem closed_8_144 : ClosedState 8 238 (0x20000000000000000000000000100, 0x2000000000000000000000000005544010000000000000000000014040) :=
(br 98
(k 7 19 0x4e96e828ab36417a8289f13a23455a423041f45d8c1424272708b7514102304929311f4908871c2424bf0e113631c869250fa5a9190ab18220a6388887542427c6c8c725ca50d91762b26087097e0d2698a096a30c23a6094a5086089717e23a5a8b70871a62fc4f9761a62d45fa5233c950889763043049293a2d4b913928a2d427c678bf16a6996216a10e5c8438c7156528cf20a30ca9)
closed_8_143)
set_option maxHeartbeats 8000000 in
private theorem closed_8_145 : ClosedState 8 238 (0x20000000000000000000000000100, 0x2000000000000000000000000005544000000000000000000000014040) :=
(br 100
(k 8 18 0x6b8d521a14e2744d4ad1aa26a354871ae18a494a328a34c35c5189714a5886a9426c8689511091a29c9250bd23c2b45b91a295150d917e4545ea42146274479550ca4543a8638b72345289287d2f4364d50a72b4c112519e34c4248f22a1a226c62a8a19e4c44589b28a29c7d06c89318a39962464354a517236cb511117a19e69884905186404c711517a908d909720a454a50bd2d4a910508a97a1cc344b511a254b714d13e2ecd51252fc17a928a118624c6a98233c91)
closed_8_144)
set_option maxHeartbeats 8000000 in
private theorem closed_8_146 : ClosedState 8 238 (0x10000000000000000000000000100, 0x2000000000000000000000000005564005550000000000000000014040) :=
(br 82
(k 6 13 0x212668d72222ba37c0cb19c4e99a6c95608093224c44a1a34433cd31b29686c8d31929484b4cb0db2cc6b9521b64f4449352521ae54a4a08899e408d90d919229cb30892a43f49f0fd2ac1b45489f2dcbb)
(k 8 20 0x1b2828d11aa10a364518cb141192136808d929a34c658d13346a8c32b42b46d8df0d528c9ea3a0851b2869090449b2648d51ae32c36cc30a49aa33c408db2fca7032c8e8ce5446994943433c398d32aa22c4f8cd0a7222568d727444437cbf224334828d31a24b8d52a43f46c86c9521aa07e9b22157513a21c6595a0ad33cc917e6686ca3298837c750ad1be2a4d511a0ba4054526a19e0d35d4d514e4aa521b24444b8a492232437c6694e1d408922c4b90d2b44890a0cf22ca28cd23435c9d06599e37c9a9052a5210950909012148895a264424a909706daea558bb1022a4cd02cd0d34c324699be28ca11aa9286d81a50d1b6a28d12524e4a08404869552a256844449334829521092b46682b465344558d72641b62ac6895532c849190cd33c4d8668fd1b64248ca6a18633c6597635c9d05990534c9108e8cb1266f8549012826691a19630c33d011224e4928bf1ae23430c6d935152669423652d))
set_option maxHeartbeats 8000000 in
private theorem closed_8_147 : ClosedState 8 238 (0x10000000000000000000000000100, 0x2000000000000000000000000005564005540000000000000000014040) :=
(br 88
(k 6 11 0x53a1a27c688730d54a42dc498851a22ec6c94a1aa644439052a4d30b70cf2024288691a16e4146894a5786b92127a0952b4cf1be3549d)
closed_8_146)
set_option maxHeartbeats 8000000 in
private theorem closed_8_148 : ClosedState 8 238 (0x10000000000000000000000000100, 0x2000000000000000000000000005564005500000000000000000014040) :=
(br 90
(k 6 16 0x14903b09a354d10849a24145d93a1a2588499521769a85891914e1a25494212648453a521ae334d90b31a2414a50d91761b29a8d114a2ccc911d186284991b620a4245f92912e36c95)
closed_8_147)
set_option maxHeartbeats 8000000 in
private theorem closed_8_149 : ClosedState 8 238 (0x10000000000000000000000000100, 0x2000000000000000000000000005564005400000000000000000014040) :=
(br 92
(k 7 15 0xbb54430888aa629c598b12726f835c5088d28233829cfd1aa21c8b3642b4aa9051462ec9704b8a716e234df1b235d2d0679053646f86c95e14a415210808d919e569051aa9a952105364324df1621fa5386f94a4849d0d92021b2428499014d4b5)
closed_8_148)
set_option maxHeartbeats 8000000 in
private theorem closed_8_150 : ClosedState 8 238 (0x10000000000000000000000000100, 0x2000000000000000000000000005564005000000000000000000014040) :=
(br 94
(k 8 19 0x5691d1aa4292134c534989291364d41b6539b23348b0d90bb14e6f9252bc0d22dc4495a24c8c95519a345450579be424929190a74748096a0d514e428424fd19aa28849b228a2ccb52542042b4df11e49423c4492d2fc668d524434c579622122ec8086f99621236c9510125a30c6a94e4e82ec659251253d0d514e13e2b45ba224045285393a2ac2c453a3a54814e6f9161be2dcaf1961be2b4a911127437c972325c82dc490929222c44a4ad37c11e248df1a2668459092a43344b88b2d4a1)
closed_8_149)
set_option maxHeartbeats 8000000 in
private theorem closed_8_151 : ClosedState 8 238 (0x10000000000000000000000000100, 0x2000000000000000000000000005564004000000000000000000014040) :=
(br 96
(k 8 21 0x925f46c85690521410a8282a24695a24498a5a328829112745e82b45890a2eccd0d71962cc668a489f4747513d1262f46685899e4a8668bd252928828b71661265f9aa15a1a6224cf12a274498b31aa15a27c9289513a5ea8a1923643645e88693e2ac9b16e1b28285e88493e3651129435c3e92518619a6786b9252545f93228a2148e85f92a13e52925166354829523f412a9e92515a2fca492917a5a88285286d4842fc6b95208b33c9513a4a443459a82364b9)
closed_8_150)
set_option maxHeartbeats 8000000 in
private theorem closed_8_152 : ClosedState 8 238 (0x10000000000000000000000000100, 0x2000000000000000000000000005564000000000000000000000014040) :=
(br 98
(k 7 17 0x11115a0bb4449c8db5141964e87f1662f53536419636c93146364cd1aa242242414811aa2722d45989489b485490bf1669282825d85b166a48d91ae4f90d13d32c1964f87b19e4e98220a32c6788889f36443888881186364cd1a24c84449d166354678388d513a4a4679113049506d9b24842f4890c126c6185d93a4344c8c92e45d43652d13a28a4b4668991b260859866a223044f8b72eca500b2722945988c99a2d4b1)
closed_8_151)
set_option maxHeartbeats 8000000 in
private theorem closed_8_153 : ClosedState 8 238 (0x100, 0x2000000000000000000000000005574000155100000000000000014040) :=
(br 94
(k 7 13 0xcf0ab13a28cd10d32420d734531166448cb1b21966688e8d74643144990d1921ae5b8d11294c43149d09d1124c46aa3a48833cc90cf424325212622dc2acd929413923a524ab1122bc4e8d53444c4528d73648892a10d3241ac449a610d2cc6b98613a4349a8a334499)
(k 8 17 0xc912e344324b70d111921a27c5b8679a26491a1b61265d89f16e0355b13646d8f2668c30409664144f8d51762dcc521a1aa344538bb17e33cc92441265d94520a33c6a8b726210a599112241a25b8ab17608ea622dc4f89b3446d88e98a4985fa22364950458d91ae424b304f986628c91a215634c2cd191925f88e8c91a253932116354434c918a1a234c8e8d725244498912135324468d320a2fc558c32524c8d92bc18a8c8d11aa0c93144a8649b634c618d92bc3153d0c510517e6c8d31b692822aa09091224b4d123240492836cbf3546ba6221a23a454c91b21566a8b729c9d0c514e4740c736ca727a25a6290532424c869251922bd0914915e2246497611d26a2ecc932c19236cc514e1ae5b8ab364a5))
set_option maxHeartbeats 8000000 in
private theorem closed_8_154 : ClosedState 8 238 (0x100, 0x2000000000000000000000000005574000155000000000000000014040) :=
(br 80
(k 7 11 0x649011a662831c52992414bb0c717634c6596618a2ec24cd530c19230cc507d18a688b30c3354484db1b257830c5d8d1414529711b61a253852a529283445d9ae4241d49088118e2cc6a8cb30c30ccd0408d758494985294bd)
closed_8_153)
set_option maxHeartbeats 8000000 in
private theorem closed_8_155 : ClosedState 8 238 (0x100, 0x2000000000000000000000000005574000154000000000000000014040) :=
(br 84
(k 7 19 0x32427486996618d511223c558d10d128a24c4c8bb11a224af0d12543245e8d91a29a8809311b25985e85e8c530c64a3a0c54849e8951b61925f94a1012526186d8c94b4a10d126236c599221b622230d2927a284628d11aa66905)
closed_8_154)
set_option maxHeartbeats 8000000 in
private theorem closed_8_156 : ClosedState 8 238 (0x100, 0x2000000000000000000000000005574000150000000000000000014040) :=
(br 86
(k 7 17 0x1b2668af23a6d8d3063a824145b8a7344364688d71326281cc9e9b60fa2fc628d122c36c8a8d1564344a30cf0a52648b936204c90c94642646c86c8a5192458d10d31b2465312f4334649120af344488bd1129082eccf2020ea36466a5217a449520cf3246b8c318a3443646195234c9d0c918e4946990524230c94864905334688828d12f4a1)
closed_8_155)
set_option maxHeartbeats 8000000 in
private theorem closed_8_157 : ClosedState 8 238 (0x100, 0x2000000000000000000000000005574000140000000000000000014040) :=
(br 88
(k 8 18 0xc71aa25ca082343e9922cca71351aa23cd10af19631c32d351b25585488922a2342bcd51b24a86598617e2549a96e10a1926586aa5a31cc508c8c911a428d91a256836c5b90a18a968d9196528344c914a31c5b91915a15a2948a98a20230cb31b21123446c9aa50834c3c90a1b64845994218a22a509962223448a9923641b2ba8793541e4a94f429c568cd1963442451d0ab4b4bd0bf1aa1362148a9a21b24a86897a1a236c6a8d9212464ba942192424639192b49d0669a24542ad1d0db2b4598bd232202424948c331499)
closed_8_156)
set_option maxHeartbeats 8000000 in
private theorem closed_8_158 : ClosedState 8 238 (0x100, 0x2000000000000000000000000005574000100000000000000000014040) :=
(br 90
(k 7 19 0xc71aa33c488868a722a6483392116632c8902244999a474338c91e46b9521112ac5b9190c34745348a98a5881ae3c986344928244688a31e4bd1151aa58942152434c496919219233d492941252246a9a218a408649052f4509294b4324829391562c4524398a31926883b8d13146788c98e4e8558a519e35459a7a1922a48e8a11624c85a48a9a22c4548bb2542dc5d93119256901)
closed_8_157)
set_option maxHeartbeats 8000000 in
private theorem closed_8_159 : ClosedState 8 238 (0x100, 0x2000000000000000000000000005574000000000000000000000014040) :=
(br 92
(k 8 24 0x2649085f8cd3543646a92d2ac1a2484d52c417e34467a12364418b3272162344a71565e8868d145419e5e8a711a4a45896e053916688b10bd4e4868bb32431c5883c8ab11a6c8c91aa33c5da320c321a4ba221213545f8cb0ee25c5386a97a30c33c61a4a272128452a40c928c96897544204b68792446686196217a5b8bb31425a6886887f19e5e8b10ab25a2c4d508d19e6585d911162628588d53649510d0aa3543549516e116628888c931c32c4a8c51aa58a7a0ad192a884a8bf27a2c4468d932c324bb0d52aca50c908d27a45458a2219e8c82fc3b895544929464241e44f4c327220cd90c319e5686894e19622ca50d12a49d0bb1a233465890992314b506a9225d4669210c73241ac589754942dcb68d527ca1)
closed_8_158)
set_option maxHeartbeats 8000000 in
private theorem closed_8 : ClosedState 8 238 (0x100, 0x2000000000000000000000000000000000000000000000000000000000) :=
(br 122
(br 120
closed_8_0
(br 116
closed_8_3
(br 106
(k 8 26 0x505091265d8bf244628cb0df2c49483c8a08a727aae8529352142ec5992e0db26c90922374b90b93845442e4889292544893d162554828dd2a4172848e126434cad05c85c92a22cbb0b90f6598cf1322c42a5314b41c27e9092744f45e89a8b9424c08e111d2ac3845f8c50f2458dd30418234d49172172a28af2525b8ed084952484444b90f2264cd0b887912a36cfd19a468988989be2746585e854922554678ad424494948ad1824585399a448848cd32428236cfd19a5082fd4920a2acd1)
(br 104
(k 8 23 0xfa1ca36c649522043944094a16a324890a69524a8b91c28886e86e96a1b43249e91611e488539ca4b45f96e16a384368a90e1244192248b72e41247d28c0dd4a45c92d1112dce52640b52dc3fa125e86584f8dd494b10488871c2122499511114d4678599467291a12a2945886915276826a3c9094c45c95d1092dc2ac9910a2240f22e51126c32c92ac215e2e4a08cb2622f4ae94626a6e99a04a8e534cb70e528c548ed284474678b917a3842a4449691a62125c8dd14a3b453a221ca4c831d112c49d18a09f264c18ab2be12227c669da1312644f8ed146a681a8b51462e51d0b729a3144753119a538528b71324e4a1051a9a29cbd0a7414c1)
(br 102
(k 8 24 0xc31624792118a26c5c9da0ed34c608c516232c8106098a2dc67aca14148cbc9251762248485c94618a0f2498b93053d0368b0909524588498d327ccb1da2e42c46fa9a1da518d72a4304186888659a6414a921a2ec26c67aca538828a4905282182664991868b8a724206d2e2575111764f9560c11326588119e212538ed2542e4828a72ca31430c698a32a44c48492a56832ca92323b44494114648440a2a3e40c12a45689722a2dccb26a2c44d8b939433c9a8728ed464162928c124c305391f210229a56896932215413244e47e90522a172908638a94c47c90d2442ac4d8e51721865045d94e2822ac951c65e82c44c93516a889392621623b5210c71da8c89097a4141726598a3e48d0399611ca435090d61822e4548c728c5889a8c922a3b4c30c1484a1)
(br 100
(k 8 18 0x9283e8598db132248131caa285344f8bf32c5695208695a264d31ca3c8628891093b44b90a1451ba2fce50619ca448930972ea3950d28c2b4102728d328c92a5a065394848849165844d8db1c2494444a50e54b4b506b2a227c9285b92e15a2a230c5ba761c48d0729162d4890928ad0aa2d5512e23948103392d2b45288916aa08518b31122a47290a40438c2c88517a2d4728a923a478e145415a84834cad16e8a869915202428cb1c237428a2d4cb394394b925421a3b45489934c3748688f152474c70699462dd2d1ca3149106388112a25c30c5491618cf90ad14a2dc394410fa264548ea212768768c72242a42b4888bd25d3507d17e294539391324883e8bf1162545489f24c3b52d30429c4f8a492e394405151252bcb1)
closed_8_10))))))
(br 118
(br 110
(k 7 20 0xe91a617a1e469a7224a2cc8c8d10d14548506c909186518e9244344970d9274648699511b29680f6389463a43a55105ea723a4911a22dca90d31a22f46c95a1091b2569250d91a696942314588d50e90914643a5511460ae3e49d8a75042b474941254558b12d428a598870c90bd0ea21c451aa578790bd0f24890918e15e2f4a312914629c6995a1463a4a9162608578bd2622d4e1)
(br 108
closed_8_12
(br 106
(k 8 21 0x3a47186f8cd0752bcb90e53442d43a99222a3347d18a11d1d25a89719a4488d03f55124c3445c8a71922cc3095e4c8324df1011863a4cd0e51324045c8f91d24d4394892d4a10e51be31c6696217219e4746188f0df27c4596a3344ec688e924a968668e31624054522a314790669d20f21843d992119224a116232c192729a2404850791d23e4284df0cd1be578e52544445891511116236c9294a21c1427e91530c1646895e1f2404cd0cd1a27493a1c61d229c68a621d258858936404284b918a4349100b4428e92846888930c394b712e33c3f5290af1a28a93d18a1f230c749722c4a91150c71ca5a8910e51a24b8465151ca4e8a92b4192558578ab20c3445594e504868324454a42153d1fa4542cc890ab1a24e87c9522c4c1)
(br 104
(k 8 22 0x474668e510a2aca50e519a2ecb10c719a214791111f41023342494622a3c8a51d238c9508f0e131c9c833452a3a1e46b95e3e45593214a28c558f9176468c9058a72444b908aa3229431d1d19a19a2ed2d0cb2e49a8e31923a49d13113916e8a8b9066a4a3a4a51c6314910cd2f431c6495a088a5a5287293a25aa889aa425347c9420e532c92858a621ca234588c524a45455946414748bd1c644818e488bb13e558294af2224188891a1962ec929423a4c112d1ca2743948924223c5c84f8a31762e4c10b92b45891520a324a9)
(br 96
closed_8_13
closed_8_20)))))
(br 120
(br 106
closed_8_23
(br 104
(k 8 23 0x15a1d220232aaa0e91fa554bd0df38c750288dd1be1ac4b4692aa3e4bd1091464c51d25417228caf13e5244d90a06790a5247509d2f47c85e8cd1ba424808bf1f24aa6a17a3742f4a705789233485033d35214750bf1ba4d4b48b9254990e91822fc6e8990fa5983a4a711e37c678e331433c4346e97a23c8e89910a3149494215a2e44a89f4541ba538c71590ca404564c1132578748c12fc4d4a099a0bf304748af1ba4e860959434254b929421c9e8db17e2949485fa72364668e915a5a810a9a8831b624c4f9311d4478b490d26431c5f94a4a4a909911e37c3f5650bb19c4a86694a0c3214a70db0e929c29cdd2f433c9a9f20e94d46790119a27c3496a0e94d44a8cd29a6291a1f25b44a8679721f24c4a706f9564982fce92946e86ea124488e84286722a2d43a85a8fa25a15c4998a7e82f53d14614a578c51565682bc639161243a9323a4c9)
(br 102
(k 8 21 0x6c8b10b14d42c4c509b1c432c7d0709b228cad19c33c5690116227c29cb30e11962cc951111f4c109f12a4048297212529c4a4b50fa3849107d2321762ace10591761fc4a89b2fc20c5c91929c364d714936c3848c9624e84f45c8e132c32c9496e28c10cc298224a2aca08b33a48d10d0948d2175250e231435c348cb1f42dc8894e20a404318b90fa4685692926a314c317e12a434468c53a4791f209f274948bb16a2e2275411c21c23a8a089d1e436c7106c95a3047d09498512a2ed251c2504910851b2469920e10e129c3252911a5b86784f90a1dc415293042ec618c5162414ad0d918a748f922429c3686c9651d22e4cf0d91722d49c92515a4a8f9264182314cf1b20931e6868d91b4618bb0c336c2ec5f8b72547c830cb707931458a5252835c658ad252ba88891d21a2cc79119274264c110d24230cc510d1324146d9725086784517e38432d350871f232c9912e2d4bd)
(br 100
(k 8 21 0x1051d25c43a45f8d706397a1142f4712b4db0b514a1f46b9f20bd1b65687d17e4a831c6b9c64f9290ba90a4b42bc4f9663e48906f97a35c9286b9662722245c95ea4816e828cb1f25e4848e127c6d8bd0bd12a38cbf15e3a49d0ad16a1ae2d49d12a2945e9b214a2bc7e87512e4545b8952ec0ab3648097e2126385b92e18e36c5f8b527c32cdf1ae17e5985b8df2eca905292137cb68a91a615e8a84aa0a18e37cb52c40df15ec28ab12621c7197a3a44e45c8b71d22ac698f95442f4d90b72cc6b89292a15a548e131418e254b71363f44c8929094a45f8949c212a628a908e96e28cd914d3a4910718b54f43d871a4a17638c598e131c7486595e0568ae9692113e6d8a298a3648d)
(br 98
(k 8 22 0x3487517238c34c7188321c1c65e8c31c223c5b8df1669c82f56511221a25cf90b74a49502ac771f24a87d0c1156448b535c2bc5e87c92a908929053643043047e92a24a4386f8e148431c71a0a528558478c138c22ca51c22f49093a0b73848a8fd1ba1d4828618dd1c25284e4fd2f4698cf2442545e8d9212166424a518e748748e116e1666e8cf12120c4346c9220834346c8e91ba4a87498e24a7c8304519154b46c9ae4687088f20a544564718d324222ca52321ba33c718e123435c708f931c25c5d8e31ba454bd28411c5c8951d21f23a8910fd1d2529211ae14a9495216624c4b4c129a4545c85e9be18e748498c12d44345e8b52a43f4a12c416230c749151f23f5590459f23f46c8e9232528d70e314a2346b8c32dcad)
closed_8_27)))))
(br 116
(br 108
closed_8_29
(br 104
(k 8 16 0xc52948286292a2b4214498a11962dce50e51a62dc44859a222744249e8d516e414a51c65a82cc6a96a2448e90d1922624e87292a142568e14845e82146293e2547282cc4e97e394568ab18a5282cc52996928448c503c996558ad1f24c85b97a2d47099a1ca1ca528468d52d424a658a11ca6685f98a2b48295211a14a828c521a3343945288694e508ab0c514e3954913119a5e82857d10229c558bd2243149d0a520a54835ca71ca4a84f85394a2f4718e52d4c1)
(br 102
(k 8 19 0x184228a51f21aa15a4b45089519e27cbb1ca848409112422fc648d31c23e42cc8e85d1c67293612d2223e4ab131166594275111a64f82fc7191125a3855b0951f238879172245490d31824c47094a6284e8499391661842bd1122a628e11c6468228e108b926488b90c54f44b489047a625c445494996468314cb25a4e81766588a52872a125b89690914a494394b90b917e8a8ab08509b5248a8cb3143022ac0d2b4274e11c625a24c3d89b156649321c22fc524708e3114444498452ac18e8891d1f23552d18221a568228891ca6982846122a274b90951ba35471886a3a494569320e32ac4c8a31266295218a12d5249096631c284579120b75246395218a3749291527c7c96a0ee0c65643b88f13a3e4889c212e4c49c8bb49424a968a3234ae85b9451464b47c90d2a43e49096a13d44419e3093638cac8a9264bd)
closed_8_34)))
(br 6
(br 16
(br 112
closed_8_38
closed_8_47)
(br 114
closed_8_56
(br 14
closed_8_65
(br 68
closed_8_67
(br 70
closed_8_69
(br 66
(k 7 18 0x4141b6548a71a2698408434ad24a808a71a22fccd060af219aa886e9051a24ea4211613c6d96a1a213c9a98632c2b22645c9823344a901232344c50bb15a404699192222326288f14a21a2eccd0c12d4649b21922fca289297630427462a321a236ca68d934c6e8cb2f4414868a116e61435c68a5a0f636c5596a3148c8b90bb2f4b110910d21c4a95913b3345893123235c658d1354e1)
(br 72
closed_8_72
(br 74
closed_8_73
(br 18
closed_8_76
closed_8_82)))))))))
(br 16
(br 114
closed_8_90
(br 112
closed_8_94
closed_8_103))
(br 14
(br 114
closed_8_111
(br 112
closed_8_116
closed_8_125))
(br 114
(br 104
closed_8_128
(br 102
(k 7 19 0x17237419e6089117238c33c388bd1ba30448952252374b723a3085c89b141304658c90cb2a4718fa14944460941122434648f94641c630c7d1ba186aa8608e21962c52529c16e888d51ae374719322321724c86595238cc509b0fa36c628af3841724a48519635c6e8c0929196578c51f25682fc62a320c3304930c317e33c58a52414719120a925a234628e136c21a6093631c35462a22324a1)
(br 100
(k 8 21 0xa522a11a598e315118237cdd15107a0b4268dd4c42a45384288b4c47d0e11be4d4194719862ac32c7e8a71f49312922211a4987e9126784c48b0a921c468548dd23c5398a0e1186608539be4882fcc30ab3144446f8891f43150d1c61be6e93a17e434908e11fa304304b31c64f818a30ccb1f24e8dd13e1ba9c86e95e1194446f94e18638c6e98213e3752925c314988dd1c218628c4f8911ba6f972065444709350ee224718468e323c2ac86a522e4314618e32a45e86293e5a833d290c33842f44992d1660bd28cc71c25c87098a18a1f4869961c222c888bd2d49904988d1fa4487113e2625c9aa1be2eca48a709d1f214e439963545f88ea1a1f233c6e98a2429e84c8fd2e413e6f9c25084448e9291f2548658dd2964588898a1964c8888e32d42cc558a9384950609c62e46785798a4545f862a6a1be354539422ccb1)
(br 98
(k 8 20 0x13a1a46c8893841f24e89ca8a1c6448db464558708e327a2d45594529a5c85e8cb1824d82dcb92223652d0af17a364809ba3f416e6c85b8fa3749a8bd0559b23049f1c22bc4da3a202384385591121c2494b91ba24a6c8e30e117e38d3d2843050d0719ba444274408db24a20c9aa322325a87c91928223c8089d2e4568d91c24c85092d1724447198d1ba1f26c85c8e1264504708bf4545a92a06e9b6a095515e3845144786dab226cb91c610a558b515a588708709322245c86d9b211233d192441c6618a319e2fc9887c98232c465350df19633caf0a32c4a9)
closed_8_134))))
(br 110
closed_8_140
(br 113
closed_8_145
(br 112
closed_8_152
closed_8_159)))))))))))
end Case8

namespace Case9
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 9 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 9 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 9 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 9 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 9 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_9_0 : ClosedState 9 238 (0x440000000000000000000000000200, 0x1000000000000000000000000000000044400000400000000000000000) :=
(br 67
(k 7 21 0xdf2ac608b71522c437c678a926c32c5b8b124c4f832c6c96a3248f15a3445c8659ae0f62ac5a8c919e618344931963646089b28c30c6589b15a35c304b90b925cb30c31a21f4568b51ae538a509117226c528c31a2638548229422d4648d914e294af)
(k 8 31 0x6f8bf1aa1aa6c8b71961c235c5d8d11823e832c5a9421c44a84b8fa35c5d8e11a207d2845a89f1a2384c11464d8196508530e2254b70ee1a44489913e2d46f8b114e384688d717248812e498cb35c488e11b23046a89f16e37cad14a142294708708a3264344b70d12ec6c95e17e37c6b9521b232c578d70932e45f8a914a5985c8ad1aa2fc3e89b16e294578991a2384c70a109526c4489912e2b45d8b514a35ccf0d51362cc658cf1b21726086c95a294384b70d729c2d4a923c2e448899152344708d70bf1a2508b515a2942d452996152679160ad10637c931962443d8659122fc5786b9522ac5a8a519e6186a86913e3445c89111637c6186f88f13e2e46195e2ccc9))
set_option maxHeartbeats 8000000 in
private theorem closed_9_1 : ClosedState 9 238 (0x440000000000000000000000000200, 0x1000000000000000000000000000000044400000000000000000000000) :=
(br 70
(k 6 21 0xc1156364678558c121c4d8951322dc264709661565d86892e19e1644c96a2fc2ac6c8d717e384a10d929c6f8a50c114a33ca90a516a364af0a11b23844a8a70de344c9)
closed_9_0)
set_option maxHeartbeats 8000000 in
private theorem closed_9_2 : ClosedState 9 238 (0x440000000000000000000000000200, 0x1000000000000000000000000000000004400000000000000000000000) :=
(br 102
(k 4 8 0x5b8c11661664f8951aa15e618a5)
closed_9_1)
set_option maxHeartbeats 8000000 in
private theorem closed_9_3 : ClosedState 9 238 (0x440000000000000000000000000200, 0x1000000000000000000000000000000004000000000000000000000000) :=
(br 94
(k 5 14 0x708568911925987d0c93645b86193632c35ca1146294578c7)
closed_9_2)
set_option maxHeartbeats 8000000 in
private theorem closed_9_4 : ClosedState 9 238 (0x440000000000000000000000000200, 0x1000000000000000000000000000000000000000000000000000000000) :=
(br 98
(k 4 9 0x658578c92ac5c8df17a15e3245d8cd23c548cf)
closed_9_3)
set_option maxHeartbeats 8000000 in
private theorem closed_9_5 : ClosedState 9 238 (0x400000010000000000000000000200, 0x1000000000000000000000000000040010000000000000000000000000) :=
(br 96
(k 6 19 0x1ce3144487d0f618a558bb136334708db0e72dc26cd514a37431c568dd1ce38ca709b18e5484389b1b6748df)
(k 8 25 0x9d106194508d71aa2e47184d8cd37c698e90a3126334418d31aa37cc70b738434c718df0d23841a64a8c321c6d8d714626c3686d9aa5a831c79172384508b51a66c86f8c30fe0a21e4368c31c6354870df2e45089b1c234420c6989b36431c7096a5f86988711620c17c248d91d25189b16a3146a87497e2dc6685f8d336c2e4e31a24b8a506f8e12e46d8d913635431cd10d330c34c5a8b91867194e0b71963446d86f274458911c226c5a86d09b1ae28c6c89125c698699c61365f8a52ec6e8364670f222c6689b1863146d8bb1a638c708a50bf37c6b95219628c328951d225c628d11ba274418d91c20c31143c86508e25c538dd1b2488591ae0cb34c6c8df2d4124458d112a2f43e8831c263831cdf106214748791b25f86f8b93544d83c89d12e6d8618dd1c22d46b8912ecab04288912a344358bd31c6b89116a26c4b8639762ac528a71722a46a8db1ba38ce7))
set_option maxHeartbeats 8000000 in
private theorem closed_9_6 : ClosedState 9 238 (0x400000010000000000000000000200, 0x1000000000000000000000000000040000000000000000000000000000) :=
(br 100
(k 6 16 0x1b216c558c11c6182698698e325c6b8e70d33343046f8ad1a63344b89526c34c618771ae5487396a0e32dc6f8c112e2d46e8ab2ec688e9)
closed_9_5)
set_option maxHeartbeats 8000000 in
private theorem closed_9_7 : ClosedState 9 238 (0x400000000000000000000000000200, 0x1000000000000000000000000000049e000101aa905000000000000000) :=
(br 81
(k 7 21 0x9939c5e88d3044a8db09518e2cc7199a1821a46d88d2bc334638952e43445c9c21c238c5c95611a2acc506d8e317a608e118a658344cd1c22ac628dd2ec1ba608d11723846d8bb18a568384990a232c2a88516e38cbf06510e234578bf0ea374e903b0ce2bc738cb17e2b46d8b91ba184c30a719a36c718bd1862ac5d96a18639ccf)
(k 8 21 0x32c688bf1323a417e344cb2e4708658b91c25e98e1ba2e42ec991d239c3747490e20c5e8c91b61c2324cf0b31ba274b73041b633c5b8dd304c50688bd1b620c608b917e3847185e9664e85c8c72646299a1ce17613c6e8e92b4116638cd1c64a8e119236c32cc30cd1ba33c618db1c25f8bd2d40c732c5b9a236c598e302a9965c8e90cd3246e86d0cb1b65a87497a06b2e4598d13046295e065906608609a238c648bd08d12a578b918a172384718db1922ecb52ac0c92147385d95e36cc10af17e3445d8e131c304b90c73a41323a46395e39ccd16a10a2ec7498610a678bd2a40ad39c428cf172264c118e18e6183749910e30c4695e3841822288713231c5c8e31c26683a4af2d4334558c71a230c5c8b51d22b4bd1b6538a5))
set_option maxHeartbeats 8000000 in
private theorem closed_9_8 : ClosedState 9 238 (0x400000000000000000000000000200, 0x1000000000000000000000000000049e000100aa905000000000000000) :=
(br 80
(k 6 15 0x38c6d8418c91c6578b31720e321ccb19e0ae1dce93041722cc451c230ccd0cd1865e8598ab18a1dc738d11226e82bcc119a5a8a5)
closed_9_7)
set_option maxHeartbeats 8000000 in
private theorem closed_9_9 : ClosedState 9 238 (0x400000000000000000000000000200, 0x1000000000000000000000000000049e0001002a905000000000000000) :=
(br 79
(k 6 15 0x628bb32c428708e92bc5a8e717a29453817cd118a36cb70b3324c10a716e2fc1bc5f96620c618418a936c368a51c6668dd)
closed_9_8)
set_option maxHeartbeats 8000000 in
private theorem closed_9_10 : ClosedState 9 238 (0x400000000000000000000000000200, 0x1000000000000000000000000000049e0001002a904000000000000000) :=
(br 60
(k 6 15 0xe711a294678468e71a233cab0de1c6344738cf28c344678a516a2a47093e1462bcbd1ba1c633c5e94e13e2bc559921c6234628a12dc3845b86d13e29c618a51c6668c7)
closed_9_9)
set_option maxHeartbeats 8000000 in
private theorem closed_9_11 : ClosedState 9 238 (0x400000000000000000000000000200, 0x1000000000000000000000000000049c0001002a904000000000000000) :=
(br 105
(k 7 21 0x17639c3b8cf2844f8599322d46e9823a4618428c317e5187195e182254618e915e12a3b956045304428c512a5e85989f13219e518bf1162ecad0990e22ac458bf31c5282449f0a22bc5a8c710e16a458628f61e41e4a11d216a558bd14a6586089917e27c618e319e1ce3c8c716a2bc6d8738cf2b4a7)
closed_9_10)
set_option maxHeartbeats 8000000 in
private theorem closed_9_12 : ClosedState 9 238 (0x400000000000000000000000000200, 0x100000000000000000000000000004980001002a904000000000000000) :=
(br 106
(k 6 18 0x578c91b6192558dd13e29c59836cc313e2e47489917e29c2bcb31ce38ccd15a32c528cf0ad1963043749114a334c70b31b62acc5)
closed_9_11)
set_option maxHeartbeats 8000000 in
private theorem closed_9_13 : ClosedState 9 238 (0x400000000000000000000000000200, 0x100000000000000000000000000004900001002a904000000000000000) :=
(br 107
(k 6 24 0xa332c5e8c914e27c4582d45c8a24a8698c71e44e8368c9214418e713205c96a314cb192578d11423842acbb1b62945b85b85b166284648d30c6668cf)
closed_9_12)
set_option maxHeartbeats 8000000 in
private theorem closed_9_14 : ClosedState 9 238 (0x400000000000000000000000000200, 0x100000000000000000000000000004900001000a904000000000000000) :=
(br 77
(k 8 20 0x2b4d30508a520c318d115633c6e9820c11ba4888d12a214528411a2384c70159821cc6386d14a38ccd0e70da284b50d30e62ac608dd3a41a6678d11c63743246e8cd3044a8a516a1ba748d70a51ae7095219a2a4719b60a12dc748e10b71a229c638b51ba608a90631a25e8db0e918e34cab0e9182598598e71a2374c92bc19a748d115631c528b509a39c648b72fc2d4608ad19e19c528bd1ae10e35c5a9423a42d47495e2fc618db32c2bc558b319e182638db1d239cd5)
closed_9_13)
set_option maxHeartbeats 8000000 in
private theorem closed_9_15 : ClosedState 9 238 (0x400000000000000000000000000200, 0x100000000000000000000000000004900001000a104000000000000000) :=
(br 71
(k 8 22 0xe913e2e436cb314a264cd1a60e13346994e33c1a630c5c8a51ba7496a0e13346994619e27c6d8e716a284698a707513a20c6d9461325986e936294c107388719a608b716a17a2dce914a35ca905099a3a44f8cf18626c698678ee19e3a4619c2182538d716a374bb0db16e2cc648a510a39c678748c134c30470976558384cf1ba39c39c5e88514a264318c31d2698db1762e45b95a0db334508ab0af2ec678bd192374c50748a914e2cc7399a6a86088310e28c628dd15e1765a86e8b70e621c578b52a42d49b1b62ac1b6324c12845e8c31aa718608bb1d2264578d51c26384f8d31362745087b1d22f4598af0d32ac5b8a518a384678628b52ec2f4e31b630ccb)
closed_9_14)
set_option maxHeartbeats 8000000 in
private theorem closed_9_16 : ClosedState 9 238 (0x400000000000000000000000000200, 0x1000000000000000000000000000049000010002104000000000000000) :=
(br 75
(k 7 21 0x1ce314548db14238c538d716a28ccd03a922324478bb1b638c508e934c2845b8b51462ec6497e1a63346b8bf10628c598ab17638c7089131c1a6488a11ae124308690f22344e8ad14a33c6d8e31c265832c7498e0f2518d715629470972196192748e30d70ea548a50dd2f432cc516a2e47395e0a931c538db1c66a8d1)
closed_9_15)
set_option maxHeartbeats 8000000 in
private theorem closed_9_17 : ClosedState 9 238 (0x180000000000000000000000000200, 0x1000000000000000000000000000400000000000000000000000000000) :=
(br 99
(k 7 19 0x9515e324718588b51923344694213a5985791e11a324478cf2442443a8e3102154698c124c324718b311e4b833cc91c63044e8b312634ca30cd2ac32c9f17e0e22245a8e30cb27c588588b524c2348f0b1244c504999638c468811862c4a904d19225c47891156568e1)
(k 8 25 0x3246b8d11022c4528e10bd28c35c5f8e118a4f8629560bd18a558e33346782e4c119a5d8678e30a72ec3689f16a35c5895e14e2b4678a311a35c2d49f0a72bc508a534c0c91bc3a8cb18a668d30d52b434cab1a22fc588e116a38c9b0578b515a3243b99a34c548c51a22c4708e317e4c8334b91ae2b45e8c90bb2ac34ca30a72bc5a8a9162344708e325c16a668d30ea204468c914e38c29cc10bb2a434c5388d1522d46095e1a62bcab14229434cb9162384950d111a35c538b51722fc7085a8cd3042d44693e0a73045c98a29434c468a533c2fc3b88b18235c6295a38c5892617217e5d8af16a2f417e658d517a5486095a1765583244a982538a50bd384628f618a1a43a8a51922444b8bd0d329c5186993e0c91c4af1ae2fc588e319e3848f16618234c2a49513623c23ca10ea33c568c91322c4528b317e32c6288d30c13a668d314e2c46885e956294598bf1c238cb7))
set_option maxHeartbeats 8000000 in
private theorem closed_9_18 : ClosedState 9 238 (0x100000008000000000000000000200, 0x1000000000000000000000000000481204013000000000000000000000) :=
(br 96
(k 7 22 0x9510a31c5689317a22c239c626c6e8679921c626c810c71b6254d705a8fa0b4378eb1ba35ca70bd1022b4508c30db17a31c569c63241a45e87729c5d8161b65982344a98e2f44d8d71262d85d99a18e36cbf0ad1023745f8a338431c618e116a3349f)
(k 8 24 0xb31361c47199a19a5f85f97636c1124d8bb1b65e8669160bd3945d98619a39426ccf1862cc5f8e31b64b8669ba0a72cc618c711636c5d822cc719e2ec4d91221436cbd32411a728cd1022546399604091238ccd384132668bb19636c46863992374334e104a99a5e93a13a2642e8c31962b4638890bd254498bb0a733ceb0658ad0de38c598bb3344b8711ba15a618eb11219a2ec7586912e374bd1c24f8354c717e33c6d8cb17a6b8398950c71961cccd0da2ec32c6488917e2ece50cb1aa4f8d71c636c758679ba384a10dd18e3346b8c91aa2f449831cc91aa2f4a71c6384394718e128435c6393e36cb50758cd2f4598e31ca2fc6e8d718e136334758d7324334b51c216a2f49f0e51d6284708b530c6a94619e31c264cb1b63841b63840d23c32c708bd2242a832ccd18e36c9d0e12842ec28871196648d71d61c6394c309d1b633c4a8e31920a25e8eb25cb7))
set_option maxHeartbeats 8000000 in
private theorem closed_9_19 : ClosedState 9 238 (0x100000008000000000000000000200, 0x1000000000000000000000000000481204012000000000000000000000) :=
(br 84
(k 6 14 0x1b630c3c8c70b62ec354718c73342ec608db2fc334970c719a6584b8a7384196678d51c236ca107287d234618dd17a25c668991c25b8d7)
closed_9_18)
set_option maxHeartbeats 8000000 in
private theorem closed_9_20 : ClosedState 9 238 (0x100000008000000000000000000200, 0x1000000000000000000000000000481200012000000000000000000000) :=
(br 98
(k 6 18 0x408b3146759922fc7088719a31c1ec478ad1463ac638dd24c384b50eb18e1dc448cd1c25b8759860e2204608e127c3acd50dd1922d46199619a374a9)
closed_9_19)
set_option maxHeartbeats 8000000 in
private theorem closed_9_21 : ClosedState 9 238 (0x100000008000000000000000000200, 0x1000000000000000000000000000481000012000000000000000000000) :=
(br 105
(k 6 20 0x9519e2a43688916e29c6d86a98e38431c6d96a28c354851d610a26c758b518e568d70b725c2d46b93e32c354c5)
closed_9_20)
set_option maxHeartbeats 8000000 in
private theorem closed_9_22 : ClosedState 9 238 (0x100000008000000000000000000200, 0x1000000000000000000000000000481000010000000000000000000000) :=
(br 85
(k 6 17 0x3944d8891c62fc6d8c71d60ee21c6398217e3745e98a0bf334628dd2742f4668e51ba23c629921ba384448e51c64f84087d0f21fc4f8db1c22744a8e31ba324cb08f34c1363246285631c498bf3542f4d7)
closed_9_21)
set_option maxHeartbeats 8000000 in
private theorem closed_9_23 : ClosedState 9 238 (0x100000008000000000000000000200, 0x1000000000000000000000000000480000010000000000000000000000) :=
(br 108
(k 0 0 0x0)
closed_9_22)
set_option maxHeartbeats 8000000 in
private theorem closed_9_24 : ClosedState 9 238 (0x140000000000000000000000000200, 0x1000000000000000000000000000680008018000300000000000000000) :=
(br 71
(k 6 15 0xbb1723747196a1763745593628c678558cf14c5f82fc488e319e3640d2dc15c298d519e324528bf1fc2ac518bf1022b46c891172628678bf18a3646595217a354244c9176294a7)
(k 8 24 0x19a5f8c31ba3244c8618c11ba3247195613e1f44c94e2941ba4e8d11b238c6196e0c32f4508d114a374558d90a11b23446196e518648c31562fc6e9760b71ba508cb19228c5299e1922ac668a51326a86c86c93a344668a11aa2948706086b1c630c6a8dd26c29c718d12345b88708d16e21c6a8e31b2508a52a42ec348b71ba2946596a19e2ecad08d13e2745f89915a2946e8e32cc1923145290e2fc4c97216a30c3b8718811aa4d89f14616a354a715637430c648cd2cc5f85a972294678ad1a24b86c8cb19a1865489d0bb2ac6e8668992cc38c4c96a0c316a658a12dc5284e9724a85f85b8bf0e613c3b86f19e28c8d1b22e45a86693210e2fc509961965e8e30b916a6a8678b72a42d46a8d91565385a9a219a38c678bb2b4930c30c336425ccb0ab18227c688ad29c6a86a97e29430cc51ba33c91))
set_option maxHeartbeats 8000000 in
private theorem closed_9_25 : ClosedState 9 238 (0x140000000000000000000000000200, 0x1000000000000000000000000000680000018000300000000000000000) :=
(br 99
(k 5 13 0x1c623c5191a2cc6a8c90c92643247f06297e38c7d0c929c568c3)
closed_9_24)
set_option maxHeartbeats 8000000 in
private theorem closed_9_26 : ClosedState 9 238 (0x140000000000000000000000000200, 0x1000000000000000000000000000680000018000200000000000000000) :=
(br 68
(k 5 18 0xcb1b230c3e8990c325c4e89f1463445d84f97a2843142f8a118e3046a97e3345286c95a0bb284cf)
closed_9_25)
set_option maxHeartbeats 8000000 in
private theorem closed_9_27 : ClosedState 9 238 (0x140000000000000000000000000200, 0x1000000000000000000000000000680000018000000000000000000000) :=
(br 69
(k 6 20 0x1962f4348872d4638b915635421c9709317a32c4b8fa0e311e5a88d1662a46a93617a1f45599216a26c6a942166354d105591a2245c8a128c5285299e1926e8cd)
closed_9_26)
set_option maxHeartbeats 8000000 in
private theorem closed_9_28 : ClosedState 9 238 (0x140000000000000000000000000200, 0x1000000000000000000000000000480000018000000000000000000000) :=
(br 117
(k 0 0 0x0)
closed_9_27)
set_option maxHeartbeats 8000000 in
private theorem closed_9_29 : ClosedState 9 238 (0x100000000000000000000000000200, 0x10000000000000000000000000004c000001a7e0b82000000000000000) :=
(br 86
(k 7 18 0x1b65f8dd19a344971c62d436436cb51c23045e8e31a2538538bb0d325ccf0cf1c66b8758a71763346c8ee1c2134688bd0793345a86994e3646e8fe1c63acc50c11222ecc719210a2f44c9860fe33c648dd19a0f24b8e108530cb3)
(k 8 23 0x668cf1c23745f8d708d1261cc3b8d319e0e2638d50d517a36cb50d30e63ac4897e1a6688bb0cf17a374c10d918e33c5e8758c7234659863843845f9c61c66b94e0d917a538d10d31b23ac930fa17236c688bd2545d8668bb1a2678e30e131cb70cd15236c29c499aa2fc2dc5a98e1cc718668bb1a66785a8db30438c708c31a6628fe0d30f22a42e9aa2dc18e3c99a10a29c7199e35c2dcdd0549d6364618b71c22ecbd04f1b618cb51a24b829cc719a3ac38c63877132344971862ec608c53241ae30c7f0c71d63248d0cb1262346b9ba0eb3144a8c912e374b70971722dc4c8d918e354770770fe25c5a8c11a2204648d518e668cf1c22ec12e3c8911a219a384c12fcb3))
set_option maxHeartbeats 8000000 in
private theorem closed_9_30 : ClosedState 9 238 (0x100000000000000000000000000200, 0x10000000000000000000000000004c00000187e0b82000000000000000) :=
(br 85
(k 7 19 0x18e6d8d306e8926c8951a218e598cb0758926b8699aa1fc29c628c31521e4688330fe3acbf17a0c52341a23c92e34c6c8951aa31ccd0eb1663644b8a71a635c3345e92a1a63e89118e5b8758c719a6484b9c217e2dc638dd1d65d8e3)
closed_9_29)
set_option maxHeartbeats 8000000 in
private theorem closed_9_31 : ClosedState 9 238 (0x100000000000000000000000000200, 0x10000000000000000000000000004c00000187e0382000000000000000) :=
(br 71
(k 7 20 0x658f219c8d0b51942f47715a3540f2668d91222b46a8e11b6598bb0668ce6386399218e718668b515a2a4718db18e2445c8c93140b714e248f21b225c598b519ceb0eb33c1c23c8c71d62ecbf06a9b22f4658e11766182e43e8cd17e3842f8eb24c658d90952d4618ad34c18e5c8d516a2b4718911b233cd7)
closed_9_30)
set_option maxHeartbeats 8000000 in
private theorem closed_9_32 : ClosedState 9 238 (0x100000000000000000000000000200, 0x10000000000000000000000000004c00000187e0380000000000000000) :=
(br 61
(k 7 17 0xbf15a23c750cb17e3741e45f9b63846b89217e14e1fc671a62b45f17615a2ac538bb2f43845e8d716a254538a90c614e5d9820bf24c318d51563642a47f18e384cd0d319a2fc6e8ad0cb17a3546e94e678538bb324244498c512a152538d93440fe31c790ce324618ad19e3746686c8a7304334d10669265f8e117636cb3)
closed_9_31)
set_option maxHeartbeats 8000000 in
private theorem closed_9_33 : ClosedState 9 238 (0x100000000000000000000000000200, 0x10000000000000000000000000004c00000183e0380000000000000000) :=
(br 82
(k 0 0 0x0)
closed_9_32)
set_option maxHeartbeats 8000000 in
private theorem closed_9_34 : ClosedState 9 238 (0x100000000000000000000000000200, 0x10000000000000000000000000004c00000181e0380000000000000000) :=
(br 81
(k 7 23 0x6c97a618d71922ec5f87516617a5c86c96e3842dcd10bb16e3746b8c30d71e43282f4eb25cb50d1166304cd08f1561ec618bf3147186c8c509518a0f4c110a6385f8e111e2046b84998e698208bd0ca38cdb0cd12a38c6b8c9186374688b333c6a8a5)
closed_9_33)
set_option maxHeartbeats 8000000 in
private theorem closed_9_35 : ClosedState 9 238 (0x100000000000000000000000000200, 0x10000000000000000000000000004c00000180e0380000000000000000) :=
(br 80
(k 7 19 0x33c33c791663441dc338991ba3546d8d70dd2dc344b33ac64838c8f1ae36c598dd2d4528bb0cf1ae2945a8dd304176758c11ae6183243e8992346a8c311e1922647f16e1ae354a919a2d4658bb1c26383f86b8b30fe638eb0d62ec2a45d91e36c5b8a51ba6c82d4c719a2145f84699e294d3)
closed_9_34)
set_option maxHeartbeats 8000000 in
private theorem closed_9_36 : ClosedState 9 238 (0x100000000000000000000000000200, 0x10000000000000000000000000004c0000018060380000000000000000) :=
(br 79
(k 8 21 0xcd2dc29ccb0ca3545f8db0bd1aa1f4488fe16a6286c8b91223acab04c8b73346298e294284518eb16a31cc31c6384264568bf0a718c2f47112e1fc2f4c30b313229c5089114a5b8a308d0e229c5b8c31225a8e118e38c79176196384508bb19a314558a51b63acd30a715a2146b8b516e2947185a9666883acd706b95a5387718a18a35cbf1b6166344378b93345d8a51c217635c528a71d65e9821d62ec30cc119a1863f8568cd34c2f4a3196294cf)
closed_9_35)
set_option maxHeartbeats 8000000 in
private theorem closed_9_37 : ClosedState 9 238 (0x100000000000000000000000000200, 0x10000000000000000000000000004c0000018020380000000000000000) :=
(br 78
(k 7 24 0x19a2ec718d51921f44a8ad1ba3848508d1c22eca117a35c2f4718e11661844a8bb1ae608eb0771762542547f18e6584c8b33642e43d8e31aa2b4558bd1c22fc384719823247598a09532c3245f88f3ac324bb17a1d6558d70ab1663f8e307d0a638cc70bd1ae6c96e2943844f8bd19e2fc3b87d0fe1544a8e30c22ec328d70638ee38c5f96e2942345f879192304c508d18a6c8d528c2144c8ab17a33c658711c23244a8a51aa688d3)
closed_9_36)
set_option maxHeartbeats 8000000 in
private theorem closed_9_38 : ClosedState 9 238 (0x80000010000000000000000000200, 0x1000000000000000000000000000500190000000000000000000000000) :=
(br 85
(k 6 15 0x1162bce51be15e37cc71c217a5986e8e130c3143b88510231c548df334334728951b6374598792847186f8c70df21c6a99635c32c7088f0d621c6687298a38c3149b1ae36cb505e92a2843f8db1ba38cbb)
(k 8 23 0x1820dd19a45986186538970c31ca578d70df1ca35c9506a9c230c669062041be334c3136394488972f437c5b8c315e6d85b8c5186244e307184a93a608df0fe2e46686f8d52f4728db1ba5d81162745c9be618491c235c1ba6f9761be394b71c65086d8871322444e88f1723345e8bb1ae13220c498b91b64a8669161ae509d62942f4408dd0db186758e10759863543593a1aa538b70c32147285e8db1c25d8d702f9be26c708970df2dca11c659823ce11762f4628d709926c758db2d422c758490c510e30c5c9be1fc6d8438c11321fc9d19a38c314668db2d45b8a50e312a35c59976658608df1860c31b6538e32f45a8bb1ba1c6668224c11be23c6d8e51aa29c6295e35c529520cd32c5b8bd08937c4e8a908f30461812a6186b1126f8b7284708a509116e12c6087714a1a46595a1ca384b30c31d62cc6287716a20c498a925cc7))
set_option maxHeartbeats 8000000 in
private theorem closed_9_39 : ClosedState 9 238 (0x80000010000000000000000000200, 0x1000000000000000000000000000500110000000000000000000000000) :=
(br 103
(k 5 13 0x5d8669161962649d15e38c708b31ca0cd314618e12ac3ac6594e31c5a8a5)
closed_9_38)
set_option maxHeartbeats 8000000 in
private theorem closed_9_40 : ClosedState 9 238 (0x80000010000000000000000000200, 0x1000000000000000000000000000500100000000000000000000000000) :=
(br 100
(k 5 15 0x2cc6e8ad1b625c618c709b3347186696e0cd10231c8917236c7295e0af18c628cb10e5a86599e1ca508a5)
closed_9_39)
set_option maxHeartbeats 8000000 in
private theorem closed_9_41 : ClosedState 9 238 (0x80000010000000000000000000200, 0x1000000000000000000000000000500000000000000000000000000000) :=
(br 104
(k 5 17 0x31c5088313a144498b31c2166728578cb0f235c678851c22cc9915219a558bd18a3546d8a5)
closed_9_40)
set_option maxHeartbeats 8000000 in
private theorem closed_9_42 : ClosedState 9 238 (0x80000008000000000000000000200, 0x1000000000000000000000000000500800010000000000000000000000) :=
(br 96
(k 6 23 0x750bb1a26a8bf10e374638c51562246181d493156374e111e17e2e42e89538c2e47093e1723746a8cd1125184496e176344318cd1ba22447932294384688c514627cb51921c6384528c51d6568df)
(k 8 27 0x33ce12045c8c70e11864e8790b31b64c89505c95a4486e8b91c2548cd13638c17e408711363846d96a0cd172518df27c2a47088d11e1c44d98a08113e2d46388910e33c3f8931b629c5f946688668c51a238cab14a0d128c11a344a33946686896a1ca3346e8c530c478db0cd1322cc538c51a22d46d936294c90a30cf2b431cb312a29c36c9b0a22ac6f8d11c6294d30c515226c558590f2374668db1921925c8498db34c1165696a3447192e0cf34c5988b156344d50c70ea2346187b116324558d114a3547096e18a2e4324539121be33c5191a19e4c82b4811b64e86a92a192314b30df1aa4f86496e2ac5f8c314a758314df16e354698e304f9aa2e43f88d1c62fc618e12a4528db0a53946e82e42b3acbb))
set_option maxHeartbeats 8000000 in
private theorem closed_9_43 : ClosedState 9 238 (0x80000008000000000000000000200, 0x1000000000000000000000000000500000010000000000000000000000) :=
(br 107
(k 5 18 0x19a1823448b09e3845d86892a27423ca70da34c518e30eb1c23046293e1323449714a1a2598db)
closed_9_42)
set_option maxHeartbeats 8000000 in
private theorem closed_9_44 : ClosedState 9 238 (0x80000000000000000000000000200, 0x1000000000000000000000000000526d000181f80c8000000000000000) :=
(br 81
(k 6 16 0x3842b43d88916e37c5c9ca334304bd02fcc93946f89119a34c7094e3ac2b4334a7196678658bd2d41ca648911722f42f4a70c233c758b52cc3045e8eb16a5d8a5)
(k 8 23 0xc73147291a56862952384678678ad0ea2f47087598647811e314a90e52b4cb1c230c6785498e15a7592617a324314c71c218633c4985e91e1867095a418679760b533c3a8c7106394658c306f88f15a728648c2384a912a0ad32c628790de23c368e112a15a358cf0e52e43948318e498498c93ac37c358bd2ecb30bd0eb12623cad0ea15a2545e8c92cc5d96e0951be244448c316e23ccb19e3ac33ce10c30ea3ac698cf2cc18e568912f45d86098a55830c8f0d63ac5c8bb06592a2e43b8bb1ca224c10cb37c708758df1c2324bd0649722044a8bb17a30cb306097a37c488e12ac19a658c11021bc5e98a11218a558549863843347b0e51c2478b70df2f45c95a15a32c7099e5380c12ac599523a8b915a2f4678b50e11566284589519e418598d60c1394418bd12a1b4758cf15a37c5c8c329c2e4678ab2ec2e4568cf14e1e4598c324c3046496e5f8a5))
set_option maxHeartbeats 8000000 in
private theorem closed_9_45 : ClosedState 9 238 (0x80000000000000000000000000200, 0x1000000000000000000000000000526d000180f80c8000000000000000) :=
(br 80
(k 6 22 0x1a65d8e51461b43d8650df1a65588118623c5c8eb2f4708bf14a16e2f44486d1c230c5f9922cc234528c3192384c50c718a394cd0c91763ac728cd1862d4cf)
closed_9_44)
set_option maxHeartbeats 8000000 in
private theorem closed_9_46 : ClosedState 9 238 (0x80000000000000000000000000200, 0x1000000000000000000000000000526d000180780c8000000000000000) :=
(br 79
(k 7 20 0x19a2d4678e51c219631c6497e1ca2fc758a319e5e80f4c111a1b4398df1ca2045f8cf1722f47094e294126448c719e2d45c8a114a2fc7597611e1041a84f14a2d45e8c91423847285397e37c24cc70d31825d95211a2d45088f17e324528bd314384538d319e32c468950cb152668bd0e117e5d8b50c1176334c52ac146678610ea24c53869976314b3)
closed_9_45)
set_option maxHeartbeats 8000000 in
private theorem closed_9_47 : ClosedState 9 238 (0x80000000000000000000000000200, 0x1000000000000000000000000000526d000180380c8000000000000000) :=
(br 78
(k 7 19 0x758e517a29cb91161ca37c758793145d8758bb30c0b3244df2fc37ca10e131c284708cb11233ca30e118631c5e8bf14e2846f98217a2fc758a71965b8a505c94e224678bd16e186498810a728c5099a11617c4988319a3046386097e1c2598b71d6568d3)
closed_9_46)
set_option maxHeartbeats 8000000 in
private theorem closed_9_48 : ClosedState 9 238 (0x80000000000000000000000000200, 0x1000000000000000000000000000526d000180180c8000000000000000) :=
(br 77
(k 7 15 0x5e8df16e19e2f4629c232c2dc5f9d61d61d46299217a2ecd305b97a2fc6f8d3196314b514a08f16e5e8c51be3945a87912a16e37c5a9421be6196619a2f4628a11862947095619a34c598c914a30c5e8cf1c2568568df19a30c528c90c934ca7)
closed_9_47)
set_option maxHeartbeats 8000000 in
private theorem closed_9_49 : ClosedState 9 238 (0x80000000000000000000000000200, 0x1000000000000000000000000000526d000180080c8000000000000000) :=
(br 76
(k 7 21 0xc93946699637c5096a38437c6792227437c669462fc28c6f86919a32c26c708c527c4a8bf2ec13e658729763246f98219a30433cbb1666182ec6689b17e678b3192758729a618a1345988d1be1b45f8bb1d6548a508f09d30c6486793634c3946f8d32cc3344785f1be2fc648e12a47595a1821c25d8ad17e2743b8b319232cb7)
closed_9_48)
set_option maxHeartbeats 8000000 in
private theorem closed_9_50 : ClosedState 9 238 (0x80000000000000000000000000200, 0x1000000000000000000000000000526d000180000c8000000000000000) :=
(br 75
(k 8 23 0x3945699633c4586f8cf0e64189b12a3341961ecb90ea334c30cd19e5e8a10df2a41ca658ad1526486f8ad192758314b31523ac678bd27c19e3ac6f94e1744189513e24c729a61261722f4a71c217a618cd28c1a65483d19a274488e131c3ac6989117a196629561ca22c408a11522546789f146334166728cd1d622c6399226c708bd2d41be3ac709ca1d4508bd0cb1362f4508d3274648c72dc334658911a619630c3d8a72e418a2e4e51a6334679323acbb)
closed_9_49)
set_option maxHeartbeats 8000000 in
private theorem closed_9_51 : ClosedState 9 238 (0x80000000000000000000000000200, 0x1000000000000000000000000000526d00018000048000000000000000) :=
(br 67
(k 8 21 0x2ec30c758c517227c308890d62ecbd0991263ac8f05499a2444688117228c6f94e1021d4539360c71421843a94627c4d8b51d66486f8b505a91256883186234518c90a7182478991721322e4810c91462045c93e65809f3045c8ea5389b19631c32cb5192234508e534c3ac4c8ad19609932c468bd2d47286999231c19251942678a506297a3943ac4494e24c34c9b07513e314cb14a558628bb12629c728284b51926785c8e518a4f8a917a1921d45e8cf1325696618e30c6589f132324628629561be4d8b51261965d8cf14a2ccbf)
closed_9_50)
set_option maxHeartbeats 8000000 in
private theorem closed_9_52 : ClosedState 9 238 (0x40000000000000000000000000200, 0x10000000000000000000000000007801fe000004784000000000000000) :=
(br 63
(k 7 16 0x1625c8508b10992746c8a735c6f81324f9721346b89d1b2374e315a14629c4d86b8b936cbd14a1423046e86e97a274354a31322c46c8df2dc35c5389b1563846c8b52bc0e124cc10971725e84995237c274d714a2bcb30d513a2c45e8a914a146364b91c629c6f81d4b92dcbf)
(k 8 20 0x1ae38c6f9821821b638c9f162264518971be5c87183d1ba1b62ac6b9be2c45186d2844e8a50931b236c35cc10a728c1826d8d72a46f95a1ae37c518384db1ba1e44089714a37ca72f41b6384c11be1363846f97a2945386b95217a29ca32cc126364b90d52b43986c9562cc4d8dd0731c63645a89b1b65e8df0dd2741b65e8d90da3745586a93a37ca10bd29c38c558e11aa5196e0ad16a37c6d92616a2e44e89f0e2508b71362946e9761821262d44f8dd1b22a4b903d18217a6e8b51365b8a50b72cc5d8384528b9156274d506f28c5d8c10c12a4719425f83545e86523c4f87b0db24c4d89710629c3846d95a2846e86f8dd2fc2fcb316e1261c45389713e26c5b86b9422946e976364af))
set_option maxHeartbeats 8000000 in
private theorem closed_9_53 : ClosedState 9 238 (0x40000000000000000000000000200, 0x10000000000000000000000000007801fe000004780000000000000000) :=
(br 62
(k 7 20 0x38c354558e31be5f8dd07086915638c418a73546f8dd2dc35cad1662bc4c8a91b60e117e12c910fe29c498db15e2a438ca110225c6e8509465e8a50e116638c38c7f0ee16e2045a87f15228c508e32fc5386d95a2946f9821ae2cc5389713a26c4c89f16e3546d8af14a374bb)
closed_9_52)
set_option maxHeartbeats 8000000 in
private theorem closed_9_54 : ClosedState 9 238 (0x40000000000000000000000000200, 0x10000000000000000000000000007801fe000000780000000000000000) :=
(br 74
(k 7 18 0x6f9aa3646d8a91325c836c6f93e608708b91aa2aca30e316225c558e12cc4e8dd0498ab3845489d0c627c6e8b51362cc718df2fc35c4d8b50fe1f44c8b31ba36c6c95e05f9827086087d0de2d44887b132508e30d22bc6f96e17e1ec3e8ab0e225c5a8b71ba5d8a5)
closed_9_53)
set_option maxHeartbeats 8000000 in
private theorem closed_9_55 : ClosedState 9 238 (0x40000000000000000000000000200, 0x10000000000000000000000000007801de000000780000000000000000) :=
(br 101
(k 6 15 0x6086d9362443549d13238c2acbf17a176304548e31be35c6d84e8f626436c6b9565082aca916a2646c95e0d717c7195a2942a426c5a8bf28426c95166364568db15e264b7)
closed_9_54)
set_option maxHeartbeats 8000000 in
private theorem closed_9_56 : ClosedState 9 238 (0x40000000000000000000000000200, 0x10000000000000000000000000007801de000000580000000000000000) :=
(br 69
(k 7 21 0x2e42ac5a85a9c63841c25c97e20c5387d0b916a2bca11366a8b31ba0bf384719ae0d52fca31b61be2d45487d13e5e8a505c8db1766a8df17a35c518b314a2c4ad05d8db3545e8dd0a92fc354a32dc2844b8b31c62544c86b95a26c5285f8992dccb)
closed_9_55)
set_option maxHeartbeats 8000000 in
private theorem closed_9_57 : ClosedState 9 238 (0x40000000000000000000000000200, 0x10000000000000000000000000007801de000000480000000000000000) :=
(br 68
(k 7 18 0x498e116237cb914215637cc10e332c22c6f8cb28c35c3f89d13e38c7094e0d7182508b911e28c6c8a716a38c6f8cb2fc2fc4b8d90813844f8db14e5e85e87f0c606e18c3c8ad2a4384d70e13644c85f9c61c62ac6d96a28c32c6d9823e835c6d9262f4508558db2d44a85097e32c2844c89f16a32c6d8fa5d8a506f97e32c32ca117a1965d89f14a364af)
closed_9_56)
set_option maxHeartbeats 8000000 in
private theorem closed_9_58 : ClosedState 9 238 (0x40000000000000000000000000200, 0x10000000000000000000000000007801de000000400000000000000000) :=
(br 67
(k 7 17 0x1be35c3e8588ab1be4d88b16a17a25c6f9b60b93746b8c1136354a30db1c65386f837c3994236cbd0b523c3644a88913a37c7f09b28c4586d89d1c65385a8d72b4cb14a1362d45088b1b62e46e8b10e3162354a31be5b836cb516e26c528dd2ec2f4658b512629c5d8b9072224588dd14a364af0609ae2ac5b85e9b61162a4b90d7116254488db25c35c8316a1b65d86d8b732c5286d8cb2bcb3)
closed_9_57)
set_option maxHeartbeats 8000000 in
private theorem closed_9_59 : ClosedState 9 238 (0x40000000000000000000000000200, 0x10000000000000000000000000007801de000000000000000000000000) :=
(br 70
(k 7 21 0x3746b9822746f86097e0dd28c4d8971b229c5a84d88f36cbd05f98237c448831b238c4589911e21c36ca71ae5485f8df17a36ce10c117a2a46d8a31c22646f95a15624c5e86f10e2b44c8d92bc528304ab1be2547089d0659565489914a598708bf15636c2f4af1ba5d8244719962544e87117626424c5e8df3042fca11b62bcb7)
closed_9_58)
set_option maxHeartbeats 8000000 in
private theorem closed_9_60 : ClosedState 9 238 (0x10000000000000000000000008200, 0x10000000000000000000000000005c8114060000000000000000000000) :=
(br 97
(k 6 18 0xd312e244758d918219a5186b96214e2c44093a2b43b86b8ad13a4f8759c610a1963549512e38c6b95604e8be6c8eb2e4274218d906234c2489112e1dc6097a15a2f44d8b909a5d86d8d91c62044f8bb19e25caf)
(k 8 21 0x1d6668b917632c718550ad162364498758c12e42b8a11962eccf0d30f23ac718719821c634c930d32c45086d9460be3ac6e9765b82e4588e33ac6d8d90d528c374bb07717a2246a99611e2ecd329c2e4568678b11b6334334bd2dc224408ad1dc194678dd1a63acbb14e32c6c95e16e33c4a8d51b23044e8bb27c1d66787514627c718db1a619e578a11ba0eb33c718d52dc2245b89313a5e86789d1a6374bb25c2b4658950a115a5b86c92e27c36ca70d92e419a5b87714e2e46c95e1727182dcad1ba5d8568d51ba608fe2a437437460996176374bd1b62a46792217637433c6e9821a6578408e32e46d8ab05b97627c4e8b91ba2ac588e32b46a9ae2940a13344b8ad1a66782ac6a92a36ca71263042b4478930f2588e30d30f225c578911d629c228e32f43549f1521a62643989714228c6a9ae2e4196568a72ecbf))
set_option maxHeartbeats 8000000 in
private theorem closed_9_61 : ClosedState 9 238 (0x10000000000000000000000008200, 0x10000000000000000000000000005c8110060000000000000000000000) :=
(br 98
(k 6 15 0x568488b119e7587585f15a3544b94627c28c5399a1c63ac678a330432c568c112625c428758cd0bc368d913e57835c9d18222c4f8568892bc6e9761962bc5b97a2943346d8e31461c65d87b12e354bf)
closed_9_60)
set_option maxHeartbeats 8000000 in
private theorem closed_9_62 : ClosedState 9 238 (0x10000000000000000000000008200, 0x10000000000000000000000000005c8100060000000000000000000000) :=
(br 100
(k 6 19 0x32c668c11362845e84296e27c12a668c123c2dceb0eb2441e4608eb2fc29c6d8cd22c2fc678dd2ec5487598a1b229c608cd1ba1d45d8d328c5c8a5)
closed_9_61)
set_option maxHeartbeats 8000000 in
private theorem closed_9_63 : ClosedState 9 238 (0x10000000000000000000000008200, 0x10000000000000000000000000005c8100040000000000000000000000) :=
(br 89
(k 7 18 0x1265b8af14e1ba2bc5b8912f43745795a16e364c50dd2ec1dc718b725c1b25e8ad30c17a538dd1b62c43287511e4e83a8e319236c3c87d16e2845389111e4f85e87f0b73744e93629414a698d933c11e3c87593a1746984f92e1d6458b91822a4d50b119225c6d8ad1b233c549561a61945b84f14233c6a8791523acbf)
closed_9_62)
set_option maxHeartbeats 8000000 in
private theorem closed_9_64 : ClosedState 9 238 (0x10000000000000000000000008200, 0x10000000000000000000000000005c8000040000000000000000000000) :=
(br 104
(k 5 13 0x5e9a6334ad14632c6a8668e31ae224658bb1562f4af17233c528a9)
closed_9_63)
set_option maxHeartbeats 8000000 in
private theorem closed_9_65 : ClosedState 9 238 (0x10000000000000000000000008200, 0x10000000000000000000000000005c8000000000000000000000000000) :=
(br 90
(k 7 24 0x14e2843346e8751421e4b70fe27c56811e069a6304af0792cc3ac7189f1022cc2c8c115a5f8698d92645485f92e1661e46c89f0b712a364699621623f8ad30c30c5f97236c1322fc4f8a9034bb0d915e304498b113e29cc50c517227c538d515636cd70d534414e5e8d913e648a5)
closed_9_64)
set_option maxHeartbeats 8000000 in
private theorem closed_9_66 : ClosedState 9 238 (0x10000000000000000000000008200, 0x10000000000000000000000000005c0000000000000000000000000000) :=
(br 111
(k 8 25 0x2fc2b45589f1523646792e344274598bb1d613e3a89717e3b8cb0bd29c2f45f8a91923acb70b715625c538cb0ba1565f90a17e2a4698bb2645282ec4b8ea29c5b8a528c2f46986517e26c4c8cf14a2a4950578c90ee568a71962546c8991522941c44a97a344830d31561cc5299a0a12f45989f354214528d512a2746c9ae15628c4d8d71921b65f8af14a2ec8f0bf14234c56869146364668bb1a22dc54962162344428d50ca2b4648a517615e4c8688952fc2c4b71525c85e8a50ea26429c950b227c6d8b11762a4b5)
closed_9_65)
set_option maxHeartbeats 8000000 in
private theorem closed_9_67 : ClosedState 9 238 (0x8000000000000000000000008200, 0x10000000000000000000000000005f0262810400800000000000000000) :=
(br 73
(k 5 14 0x2f463869344468469b22046786c8b310233cc508b15e5d8990c536c548548bb16e36cb5)
(k 8 27 0xaf1723542f8678dd15a598508db1aa518508af2ec1b65985f1460af1acbb0d22b40b0af16631c5c8204af28c2bcbb0b333c3482e1b61b6344af14215a5d84b8d528c4c86908c2cc6e8428d125c348ad0bc2cc5d8b903a992354db0ec2bc6d8d10d11b6138bb0d22b4470a10db1aa578690c915e354a314c354598c518e22c5d8991dc06898a33cc911a3545d95e36c830d10d512e518314eb146418c70912ec2cca12f40cf1a25195e214438bb13e15e6d8518bb10a5e94e0af0fa214c90b3176284bd0d229cb702cc538ce758db1765a8324850c9132578a10cf0b21a4b70dd2ec5985d8eb35431c6d8bb2d49b0a106a98a29ceb1a21a45e8b30b72ec4c8dd35c3745c84e902344354628d11663d85b0b71a24d8db1426c864812cc93142f4688bb35c344810689923647599e2646a85d96a1366d9121763746c8b90d71b25e86d96a2dc950c715a2842b48916617a354b90d528c6d85e9b2558a9))
set_option maxHeartbeats 8000000 in
private theorem closed_9_68 : ClosedState 9 238 (0x8000000000000000000000008200, 0x10000000000000000000000000005f0262810000800000000000000000) :=
(br 82
(k 0 0 0x0)
closed_9_67)
set_option maxHeartbeats 8000000 in
private theorem closed_9_69 : ClosedState 9 238 (0x8000000000000000000000008200, 0x10000000000000000000000000005f0262810000000000000000000000) :=
(br 71
(k 5 11 0xdb3546785788d1366486796a19e5c85097a29435cd90bd1aa558a9)
closed_9_68)
set_option maxHeartbeats 8000000 in
private theorem closed_9_70 : ClosedState 9 238 (0x8000000000000000000000008200, 0x10000000000000000000000000005f0260810000000000000000000000) :=
(br 97
(k 7 16 0x176578850b92740b62ec9924c3247b13613a3ac599421262145086e976254679221722145785912a274678b323c284578931223acdb0a111a1ec408b912a36cd90c91762046d8990de1b24d897172354759462a435cab0bb1ae164498cf1b22a4bd)
closed_9_69)
set_option maxHeartbeats 8000000 in
private theorem closed_9_71 : ClosedState 9 238 (0x8000000000000000000000008200, 0x10000000000000000000000000005f0240810000000000000000000000) :=
(br 101
(k 7 17 0x5a94216a648558cf13e2047594613a26cdb0c5166488bb0d931c3146e8d70fa24c4a8cf22c176648db22421c6b8c309518a488489125e8a509519e1865e88716a31c528ab2e45485d8c911a31c3749f1b61725e85a9422a4d1)
closed_9_70)
set_option maxHeartbeats 8000000 in
private theorem closed_9_72 : ClosedState 9 238 (0x8000000000000000000000008200, 0x10000000000000000000000000005f0240010000000000000000000000) :=
(br 95
(k 7 20 0x17a3ac4c8890db21c538cb0a715e264d10ad186488648891ec4a86189924c1a2448491aa2cc619560d11b24e8a712223c4c87b0d62ac4a97206a916249762a430c3d8771122a45e8c93145284c8c30e636c5c8bb1525a8244bd1a22d46b8c312a2cc628db1d62a4b7)
closed_9_71)
set_option maxHeartbeats 8000000 in
private theorem closed_9_73 : ClosedState 9 238 (0x8000000000000000000000008200, 0x10000000000000000000000000005f0200010000000000000000000000) :=
(br 102
(k 5 13 0x324618cf1b6314568d116e35c5e8628ad1662dc5f8d717a354618c91b452873)
closed_9_72)
set_option maxHeartbeats 8000000 in
private theorem closed_9_74 : ClosedState 9 238 (0x8000000000000000000000008200, 0x10000000000000000000000000005f0000010000000000000000000000) :=
(br 105
(k 6 15 0x1a23346e8c50d71ba5986e8b333c6a86b91e18a374678d121c3545d8cf0bb2344789912a5c8a50b91a22ecbf0cd1a2538224d711e26c6d8b314e354ab06498a35c448ab14e294cb)
closed_9_73)
set_option maxHeartbeats 8000000 in
private theorem closed_9_75 : ClosedState 9 238 (0x8000000000000000000000008200, 0x10000000000000000000000000005f0000000000000000000000000000) :=
(br 88
(k 8 24 0x2e4eb12221c3986389532c354bb0db1d61f46a9462cc32c3ac659021646d8bb12a618ab08b12e3544a9ba0be114638bb1b6254b70b70da30c4a8cb26c32c2cca10a2122618bb15e5e82f8c71721d45586b17a2cc628bb2fc2f4438a30fa31c5f8c91b62545b94e1ba314648db18e2ecb51520c7284318871721924e84e93636c324a707d1722aca3152688628d50450fc538b30fa254314598d52f4d305c8d12141865c97a568214509a6668648b312a23c6a8648d526c658cd08f2fc1ba3394e2a4d9)
closed_9_74)
set_option maxHeartbeats 8000000 in
private theorem closed_9_76 : ClosedState 9 238 (0x8000000000000000000000008200, 0x10000000000000000000000000005d0000000000000000000000000000) :=
(br 113
(k 8 24 0xb31ae27c638cb1b215e5e86e8bd2ec3446e8bd2dc2e46e8d919e2f4ad0dd1a2364758a12c4284638971a635c5d8d528c35c388bb1421f46a86c8d51ba33c4b0972cc21cb91965584e84397213a5584e97a17a4885e9b2418a90d117221c5589f1ae364548438951b23acb109d31ca714a16234c4a8d51062942bc9f0b912a2c4698d521c2ccdd0af17a6786b88714e354ab0a532c8b0990d91426385e9762cc6986899e2a45291a0569563acb711a25c6e8cf13234c5086796617a6386e996294930c71962c4678d31523ac8f02c4b91125e8d9126264488bb1d61d65b8a50b11b22e4ab1a65f85589b1322cc5f8bb16e2bc7583e8eb16e274508852c4549861a22fc23c6187d142588c71522ecb5)
closed_9_75)
set_option maxHeartbeats 8000000 in
private theorem closed_9_77 : ClosedState 9 238 (0x20000000000000000000000008200, 0x10000000000000000000000000005d8680000000000000000000000000) :=
(br 96
(k 6 15 0x618b515a1bc688991b60d12f4508429862c4af0950b63acb70b72e4538a905b96a254bf14a06397e4387d1d6294c5)
(k 8 27 0x6486297e35c6d8d11265685f996196558c309d05c8c512625c673ac5e8618eb31c5d96e0eb0de264348972dc618ab09a1b43a93617e35c5d8ab1421322fcc51861962b4c909d0ce1bcbd23c32c508c50c713a35c629b22ec9f06395a32c5589718613631cb71f425c4e8a117a6e8568bf1422ac4786b07d11e648971b62ec6396a05f9b22f4ad0eb3140b52b46723c5d8dd2cc364758c516a58831cbd06c81a5b8a10d923c6585e9862ec3746c93e578648b911a25c598c517a1b66c8a1156374658af2140d72f45789f09a1d6498c51661922e4851762646d8b12b4658dd22c5482d4548bb13e1f4428dd2dc6594e2941921f44985f1966288b1362f44c8d105e9b23acb70d91ae578648d71b22dc4c89718a6386c8eb1ba5f82f4eb1422bc428c715a35c6e96613a5d8274d91d63246894e294a30bb1962645c8bf13a2dc5a8a914a30c95))
set_option maxHeartbeats 8000000 in
private theorem closed_9_78 : ClosedState 9 238 (0x20000000000000000000000008200, 0x10000000000000000000000000005d8600000000000000000000000000) :=
(br 103
(k 6 18 0x1923e8bf10e1a4378db0b62b42bc458bf2343f88515231429c418cb12a1d44689f1362744486893235c558a90c513a5b9d619221c428c31d62dc4c89d0c928c6d8a918a638b3)
closed_9_77)
set_option maxHeartbeats 8000000 in
private theorem closed_9_79 : ClosedState 9 238 (0x20000000000000000000000008200, 0x10000000000000000000000000005d8400000000000000000000000000) :=
(br 105
(k 6 20 0xd71ba1965589b08528c588af0d72cc1ba5b8cb2e42e4a718e3ac468c105c96e2646c8dd254548368b11422bc758912fc1923746896e304b514a11a2fc438dd15227ccf)
closed_9_78)
set_option maxHeartbeats 8000000 in
private theorem closed_9_80 : ClosedState 9 238 (0x20000000000000000000000008200, 0x10000000000000000000000000005d8000000000000000000000000000) :=
(br 106
(k 6 17 0x3046c8bd1421e45283145f34c678dd0c114236cb50c116a458ab1520bd2e43c8a11b22a4558b52bc364608ab18634c5c8a52cc688d7)
closed_9_79)
set_option maxHeartbeats 8000000 in
private theorem closed_9_81 : ClosedState 9 238 (0x200000000000000000000000008200, 0x10000000000000000000000000005f8082800080000000000000000000) :=
(br 91
(k 6 16 0x19a0ce28c5d88f0da6c8668c922c528dd0a118a598d315219a354608c91722a4950a51ae6d83788f15e4b8c7)
(k 8 26 0x2f4588688b30d7364c505397a2e46c8b13745286b8db0bd3746c8d11762743746890e1b631c468d31b23746b95e294ad034c971222ec4d89d1565e8af0c71ae2c462942294448d90d3254d50dd0dd1625689d14a354354b50a31ba6d8528b117a36cc70d514a324579a63d831c5d8920ad2bc508d936c529322a42244c8c91061bc528b90d118a2045e89e1062b46e87d14a2e429c688de1e8610aa2d429c6a9561ae3b86e8771722d4529261ba35c9b0db1aa374b30a734c549820c9162568550e229c468d5132294274529b60db35cc10db34c2ecd9152478254448d91a6438971021dc2886311a3244786495e35c374c71660e22ec469420952c44498216a31c2846e89b15a5e92614e31c4688f192488589722a44c9961922b45c8db1ba3442c48712a2f46a89914a14a628478d718a3446d8dd2d4cd))
set_option maxHeartbeats 8000000 in
private theorem closed_9_82 : ClosedState 9 238 (0x200000000000000000000000008200, 0x10000000000000000000000000005f8082000080000000000000000000) :=
(br 95
(k 5 11 0x688a70c932c568528c91b6608911322a42d4d70cb1921b4598dd1525b8588d114e294d3)
closed_9_81)
set_option maxHeartbeats 8000000 in
private theorem closed_9_83 : ClosedState 9 238 (0x200000000000000000000000008200, 0x10000000000000000000000000005f8080000080000000000000000000) :=
(br 97
(k 7 18 0x5d8dd0c519a538b11b61aa598308b51ba2c42b8c520c334354d923c22c638608ad2049316e0ad16e3393a142488a914a1b63645b8b319a15c548d114e0d119c9d14a5f85989911e284498ad152658478991965c8628ad15e294d3)
closed_9_82)
set_option maxHeartbeats 8000000 in
private theorem closed_9_84 : ClosedState 9 238 (0x200000000000000000000000008200, 0x10000000000000000000000000005f8000000080000000000000000000) :=
(br 103
(k 7 22 0x1b62ac668bf06915620c5f89b19a1a2178a528c3444e8cd14a2d4990628a51a25192e106618bb0d71364983c8370c6274508d10b1182628bb1ec3044c8631b21826d8bf0fa2944e91e1821824d88f1ae4383645c96a30c4c8bf136274cb15217e1a44787b1361964e8b918a35c5296e31c3045b88717e294d3)
closed_9_83)
set_option maxHeartbeats 8000000 in
private theorem closed_9_85 : ClosedState 9 238 (0x200000000000000000000000008200, 0x10000000000000000000000000005f8000000000000000000000000000) :=
(br 79
(k 7 18 0x1361c4539b63246585a8d919a1ec518d133c2fc5a9422ec2045687712e2d4c30cb31c32c518a137419c608cd1465b8608d7192698568c91763446c8c71ba5784089514e2ec6c9aa1961945087112636c648d11762fc6e8a30dd2dc6986a95e598a9)
closed_9_84)
set_option maxHeartbeats 8000000 in
private theorem closed_9_86 : ClosedState 9 238 (0x8200, 0x10000000000000000000000000005f8000000000000000000000000000) :=
(br 117
closed_9_85
(k 0 0 0x0))
set_option maxHeartbeats 8000000 in
private theorem closed_9_87 : ClosedState 9 238 (0x8200, 0x10000000000000000000000000005d8000000000000000000000000000) :=
(br 113
closed_9_80
closed_9_86)
set_option maxHeartbeats 8000000 in
private theorem closed_9_88 : ClosedState 9 238 (0x200080000000000000000000000200, 0x10000000000000000000000000005c2a00000000000000000000008000) :=
(br 99
(k 4 8 0xd117a14a5c8a91762c4708c5)
(k 8 24 0x1963045786698618c304478c31545e87191a37c32c608a316218c3a89718637c669160a73045e88d19a1a4718609424f8334c117a17a3b87512e2c49b03c8d913e18cbf0ea2c42d88d11e37ca90239961847185f9820a12c4518f637c2c45086f8a338c368bf2542c45488d14637c990e33344f96a14627c304518e3134304630c11e44e8df2241822fc6c96a38c4c8a10e330c254348a31261dc718bd19a29c8b05f982548df0cd1122a4718df26c3645e95e4385f86f06f1c6234a71020d238c4093e17a2043793617e2646190668829c5e93e2d47086592a264588cd2e4528348630de0b46884119a16229c5c8a111a608df14a628608df1462544d86097e364ab0268592d4428d913a10a608b911a0992fc5c99a31417e5a8b910a364628cd11e4b8718bf1b25185f87526c2fc5c8e118a23451942294b70e11720e43787b1361946f8d91622f4688688d919a4389714a2a4bb))
set_option maxHeartbeats 8000000 in
private theorem closed_9_89 : ClosedState 9 238 (0x200000000000000000000000000200, 0x10000000000000000000000000005c2aa8880001802000000000008000) :=
(br 97
(k 7 18 0x354608991621ba314830d512e2bcb311611a3044c8b31dc548e314a1465a85d95a1ba2b4668451462a4688354cd29c2e86a9762e47193e0579aa2646689f344318a91160a73544c8ee364598b50de2c47190e1c6354408dd15a28c5888d1662a4df)
(k 8 22 0x648d112a6f8a50862d4338c11b23546e83745c8b137c6c86f18a1e4a719a19a0e12c45187111a364258d519a628c91c61aa25c718df24c4e8d114a598334d51322c4354c519238c528ad05a94e25cdf21c3743c8c10dd20c4684a9720c624c5c8dd2b44d828cc513a224718933844c82f45c8df22c4c89d0fa2243188112a38cb107710208913a429a26486e8a71261d4588c53541a26a8e31c2508a51b257829c719be2246c8dd19a30412a334d51be304718609a2324b30688dd1c637cb3152508324d115a26c468e31421d4448e11ba364af0bd16a1d4508cd1b2304b927c38c1e4c51a21ba28c648e1304334408e111227426cc51c6568609420cd1065388716a2a44487518a32429c9f06290e3249b09f2b427ca13542d44489f0ea3546e89d1666f8718d918a32437c9b1aa57956027cd515a1593a0689aa2b42b2bc518a5152364bb))
set_option maxHeartbeats 8000000 in
private theorem closed_9_90 : ClosedState 9 238 (0x200000000000000000000000000200, 0x10000000000000000000000000005c2a88880001802000000000008000) :=
(br 101
(k 8 20 0x1aa5389b0b337c4689917a1c4318d905d89d1165e8af1ba364218cd1be17a4d83546e8cd2cc7194e4f81b2198991f41685b0dd20c3486e8e22bc324df12e1362645a95a43825c3e90e08c358e122437ca905e8dd16a3544e90e3846689711227c5d94214e16a3884d09d3745688906a264458589421be548e330c27c668751021dc26c668b50e22246a8e11865385e9be1be548668b51aa2a46f96638c2d4438ad16638c971764986f8ad1521dc3a8b1132384498cd16a30cb9)
closed_9_89)
set_option maxHeartbeats 8000000 in
private theorem closed_9_91 : ClosedState 9 238 (0x200000000000000000000000000200, 0x10000000000000000000000000005c2a88880000802000000000008000) :=
(br 72
(k 6 14 0x498a917610c568b932c518791660672d4274bb1523645c88d166324ab06713a718598468d110e5e8dd15209537c5e9720d51923396a4f84f8df162284528a9166364374cb09d38cc3)
closed_9_90)
set_option maxHeartbeats 8000000 in
private theorem closed_9_92 : ClosedState 9 238 (0x200000000000000000000000000200, 0x10000000000000000000000000005c2a88880000002000000000008000) :=
(br 71
(k 7 24 0xd50d51be28c318771022645088730c5888b15a16a7180ac9d2ec2cc3545089730c2e8cd0cd2c42b48d1c66285d9522943845885098625c374871c66586e8a918a38c6f9821be1dc658ad32421c4589f1c629c38c9b12215a4b8a9192192334d51be2ecab0c51ba264568e30c524c3146e90e2946a8c91560b30acbb1b2578658c91322a4528b119a384b9)
closed_9_91)
set_option maxHeartbeats 8000000 in
private theorem closed_9_93 : ClosedState 9 238 (0x200000000000000000000000000200, 0x10000000000000000000000000005c2a88880000000000000000008000) :=
(br 61
(k 7 19 0x5887a458688b911e2947094e0bd3146e87710e2b44c8c90c514e264d114a354af0c511a23c4b8dd14e558354a715a374448689be24c3846e8d52bc9f0ad3643845c8d13340c90ac9d15e3646e9760d91dc458a91aa1b25d8589be334c30dd17a2247084a8a71b23749f0d517a384a107716a5c85d8b1172498708d916a3745890614e2ec970bd16a4d84598616230c7099a2b4cb)
closed_9_92)
set_option maxHeartbeats 8000000 in
private theorem closed_9_94 : ClosedState 9 238 (0x200000000000000000000000000200, 0x10000000000000000000000000005c2a88800000000000000000008000) :=
(br 91
(k 7 25 0x1c238c648751221c6478973145a8d51ba1ba5488b12a1b238c9f0851b222c3893618a3647189b1122e44889d0d52546692618a6f8628a312a37c4e8d911a264a10364e319c3c8324e3274218cd0ae2a44586c93e30c6e8931aa568a503542b274bb0c91aa3743845d98a126458d92bc152158b511e21c708c9176334274dd1b22e47189915a6582346499a27c498c31963846a8a11521924a89113214e518e31be294b3)
closed_9_93)
set_option maxHeartbeats 8000000 in
private theorem closed_9_95 : ClosedState 9 238 (0x200000000000000000000000000200, 0x10000000000000000000000000005c2a88000000000000000000008000) :=
(br 95
(k 8 22 0x1e4518ad30c7086c8de22c1c6618a71ba43832cb11c22b47b1921c61c62a4ad116374b70b714e1943e8e11c63046493e0cb2c4718df1c21c637cb71924a838c658a710e2543a96e1c62b4c313637c254b12743344e8c11525085889d192374b314a0dd32c648df1b21b2568a519a27438c669425e821c35885102224b1182384648ad0dd2f46c86196626c508a52bc2b4508890fa3744a86f93a1be304a708913a2f49b0d92bcab0c90c937c608dd0a71ec4c8c30bd284529a20688564e83442b2bc4b8a51ba364bb)
closed_9_94)
set_option maxHeartbeats 8000000 in
private theorem closed_9_96 : ClosedState 9 238 (0x10000000000000000000000002200, 0x10000000000000000000000000007c00000f0000000000000000008000) :=
(br 87
(k 7 22 0x17a0cf36c4185d0f2428b90ea38c2147187534c1ba428751a65d8cb0db17a688699ae3143145c8dd13e34c7194619a32c6b8e31a62eca714a1763446286d8b92f437c9315638cbf0cf1ae3145189313e2f4718dd14a608334ad1421e4658c10aa618d9)
(k 8 23 0x1ae13623cd30aa56834c9f1b21cc6889b19a3746d97a1921be5e8dd29c3646f94613e254428a713636c9314a15a32c5289507912a294a71ba1be6a86f9a21966486f94635cab04a8a7192374cb27433c3a8c91ae36c518dd0bd1b6538d10df2ac5297215a2a4498d51ae2e44e8ab1462946f98219a1aa518d11820a7364b90d32b41a63647910a2043d8731822b46d8910ee5e8408d112a27c6b95661837c5f0923344787513e0cd33c6889f25c528a70a514e5e8dd2ec37c678d30aa1d4688548fe1a64986f93619a2f4a715613e518b90548ab13e6798218234c4b8a70ea27cbb2fc30c2b4bb14a3745e86097e344e302eccb1ae284688db2745e8ad1c60cb364b91aa374528bf19e19e1fc6b85f0f23745c8a5304c5))
set_option maxHeartbeats 8000000 in
private theorem closed_9_97 : ClosedState 9 238 (0x10000000000000000000000002200, 0x10000000000000000000000000007c0000070000000000000000008000) :=
(br 91
(k 6 15 0x498a719e1ba36c678a91c61c6539a631435c6e8c513e2f4c114a14227c5e8931823143a8a52bc2bcb90ab19e2e4df05f13615257897192294678dd1565d86a8c519a254c3)
closed_9_96)
set_option maxHeartbeats 8000000 in
private theorem closed_9_98 : ClosedState 9 238 (0x10000000000000000000000002200, 0x10000000000000000000000000007c0000060000000000000000008000) :=
(br 88
(k 6 17 0x6a8d704c99a2ec618ee15a3346a8a736434c6c8591ba718a50ad13a6d8b90d53442b46e8d52f438c5e8d11ae5485e8751aa5f8608dd1aa35cab06099a38c568830c22944d8913142f46d8cd1a62ec548b714a344df)
closed_9_97)
set_option maxHeartbeats 8000000 in
private theorem closed_9_99 : ClosedState 9 238 (0x10000000000000000000000002200, 0x10000000000000000000000000007c0000020000000000000000008000) :=
(br 90
(k 6 21 0x1a65b8d538c568d90fe1a65d83d8dd29c6f82c8ad2fc27c6c8932bc3645d9ae1762a4b914a15e2445e8dd25c35c538b71be30c304bf12e2e49505594e2ec5c9921723546e8e314a6884089713e2445d8dd1a2628db)
closed_9_98)
set_option maxHeartbeats 8000000 in
private theorem closed_9_100 : ClosedState 9 238 (0x10000000000000000000000002200, 0x10000000000000000000000000007c0000000000000000000000008000) :=
(br 89
(k 8 23 0x6c8df0cf1ba2e4538bd16a5d8679a61827184987518a374b10df36c52834cb514e1dc5d88d18213e628e314a354a30bb17a33c4684689f3146a95a0df3543b8bd14a50834cd51b6314468b51ba2f41d46d8df16a184ad1724b8d10d90ea17a4b8950cf354528c51a24d833cd31b22d43f8591be2ec6d8b12a427c1964f8590ea6c8e31b6618628d90aa1dc32ca70ea2946e9920a112a698bd1be1524b8a314a314b705a95e24c5b87512a3545089b1be2c4558c319e2f4bf)
closed_9_99)
set_option maxHeartbeats 8000000 in
private theorem closed_9_101 : ClosedState 9 238 (0x20000000000000000000000002200, 0x10000000000000000000000000007d000f000000000000000001008000) :=
(br 95
(k 6 18 0x2d46d8950d90aa4c89d0b134c32c6f92628c374658ad11a2546d96e33c15a6c93e2844782dc569b2648a50df2ac2d46f96609112a28c528b137c37cb515e2dcbd)
(k 8 24 0x34434ca111a1be34c448a9156234cb1b6578d912235c5283644e9ba214488a912e33c698a51ae58832cdd1ae4c8688791b62a46789d0d33543444c9ba1ba5386c936234354689561b23444a8d528c528528dd32c3544a9265b86586e8af152234b716235cad0d91ae2ac6888d0d11ae354679421a6588a51b659822c4d89511e2b4af1263643645589b1225b8971aa2946d96a1b235c33c6e96e27c468a70539b25682b4d928c6888b0d92d4529921be1a26a8d710e2b4468a90b11ba2a44e88d132184b70b115a5584e94e3243546496a29435cb31b65c84c8a11b62c46c88d0d92b45b89f0ad162364ab0d532c488699922d4518dd2ec1aa1845488312a2dc3b84d14632c678a137c1ae33879364194508d72c42343c8a1146374b30d92d452822c5b8a915e354df2e4bd))
set_option maxHeartbeats 8000000 in
private theorem closed_9_102 : ClosedState 9 238 (0x20000000000000000000000002200, 0x10000000000000000000000000007d000e000000000000000001008000) :=
(br 96
(k 7 19 0x4695e3245886a9462444e8698b11665b87711e26421c6997e19e2c434c4c8912dc478c91aa36cb50d51261e4328851061c4688af0d317e5a86929c5283886f1a22d46d8652b4354578b117a36ca90bf13a34c468a515a5c8df)
closed_9_101)
set_option maxHeartbeats 8000000 in
private theorem closed_9_103 : ClosedState 9 238 (0x20000000000000000000000002200, 0x10000000000000000000000000007d000c000000000000000001008000) :=
(br 97
(k 6 18 0x5e95e23c8312236c6485f14e274528cf04092a2c43a8851aa21c4b85490617a5089b0971aa4e86e88317e558d70951ba4f8b737c37c5c85c9422ac648971ba2d4bb)
closed_9_102)
set_option maxHeartbeats 8000000 in
private theorem closed_9_104 : ClosedState 9 238 (0x20000000000000000000000002200, 0x10000000000000000000000000007d0008000000000000000001008000) :=
(br 98
(k 6 15 0x17e35c32cd309f1622fc5b88d25c3645f9660cb34c8b0d70f221c598bf1422f44d9462943644e8850ee1c46e97617e33c529821261a4b50c116a5c8c3)
closed_9_103)
set_option maxHeartbeats 8000000 in
private theorem closed_9_105 : ClosedState 9 238 (0x20000000000000000000000002200, 0x10000000000000000000000000007d0000000000000000000001008000) :=
(br 99
(k 6 17 0x1b24c8df0b930c3645c88d24c4f86b8df1326886486495a25c9b0d918237c6896e314528529a61923146b952186294b30af14a30c5d8db1925a8648831b6314cf0ad0b237c5a8a9142314244890a914230c6b972294bd)
closed_9_104)
set_option maxHeartbeats 8000000 in
private theorem closed_9_106 : ClosedState 9 238 (0x8000000000000000000000002200, 0x10000000000000000000000000007f02400b0000000000000001008000) :=
(br 97
(k 6 18 0x951321022344a8c712e33ca31aa2d45d8658b51922ec9f17a1722545d8991aa2f46586728435c5f8b919e5485f8dd1b25785f84f122324639b618a374ad0950ca3742749b1ae2b4ab)
(k 8 22 0x6488d12a20c6d8d706e8cf1526486e99619e4583443f0961646a946234344db126364af0c51aa35c6e9761166386e8d10ca25c4a8d90bb1b2324d52e419224c8b0ce1cc548cf0d12bc6c83448b15e25ca32f435c36c688d71ba364af0c92ec4886c97a05e9a2458d91763746a8992e4a714a14e28c4d89f1522646a89314a2ec6d8c72d43245487711a32c4a8bd1b23445c8578e631c36c5c93a0b91644887512a5386a9461b65a85e9261724c8a52fc2f41cc548488d710e1f89d19e1163f8a71466884186f1261c46788514e2d46e8912ec528db0a912a29c678c714a2f4d9035489122204528a719e37443916364b92ac1062a4518890de648bb12219e2ecb90c910e264628bb2fc36cb50bb1a236c4d8b531c6b8689ba0ea35c6288918e1544b8991b24f85e8bf11233c6b8db2acad))
set_option maxHeartbeats 8000000 in
private theorem closed_9_107 : ClosedState 9 238 (0x8000000000000000000000002200, 0x10000000000000000000000000007f02400a0000000000000001008000) :=
(br 88
(k 7 20 0xa108e579362f44b8c717615e6d8ab0b51422fc318c932c3446297205797a4b8a916a2ac638db30c204348b919631c558639864e8508af0ee1fc368a9374528192459a22ac658db29c0ac5387f3643746d8c3264364428bd17e3146d8558dd30cad)
closed_9_106)
set_option maxHeartbeats 8000000 in
private theorem closed_9_108 : ClosedState 9 238 (0x8000000000000000000000002200, 0x10000000000000000000000000007f0240080000000000000001008000) :=
(br 89
(k 6 16 0xd517e22c354bb0e22846d8678ad18a3749f0d91aa17cb10b11b235ccb0dd152558b506e9622ecb914a15e364bd0b91aa33c4f8bb14a36ca7)
closed_9_107)
set_option maxHeartbeats 8000000 in
private theorem closed_9_109 : ClosedState 9 238 (0x8000000000000000000000002200, 0x10000000000000000000000000007f0240000000000000000001008000) :=
(br 91
(k 6 19 0x364648dd1461646b8628dd18635c4893a18e364b90dd29c528cf059142364bd0b91a2294bf0d1254374a90a71ba26c528d72ac11635c510c22f4274a11b62a4b309119e294b50dd17a2a493)
closed_9_108)
set_option maxHeartbeats 8000000 in
private theorem closed_9_110 : ClosedState 9 238 (0x8000000000000000000000002200, 0x10000000000000000000000000007f0200000000000000000001008000) :=
(br 102
(k 6 19 0xc313e294558591322e46a8c914e33c136568b91562c45f8d514235c5e8a51862dcd90ab1b630c730ad14a1d42b0d71362342287514a2dc5f8c2186184c50ab1b630cb5)
closed_9_109)
set_option maxHeartbeats 8000000 in
private theorem closed_9_111 : ClosedState 9 238 (0x8000000000000000000000002200, 0x10000000000000000000000000007f0000000000000000000001008000) :=
(br 105
(k 7 21 0x3146d85e94218a448629720c52f46d8cf19a3748b12a1725d86b8dd23c4c8448bb1b620c6b8dd344374688c919e4f830cbd19e3744f89b1b6558a505d972264648db3542bc6a8b9176244668d129c2844c8dd18a598488c51b6344bf0dd1a2204558a71ae224529961b60d45086d0a12f45d8cb1a22cc4c84d8871b63445d8af224528688d52acb1)
closed_9_110)
set_option maxHeartbeats 8000000 in
private theorem closed_9_112 : ClosedState 9 238 (0x2200, 0x10000000000000000000000000007f0000000000000000000001008000) :=
(br 111
closed_9_111
(k 0 0 0x0))
set_option maxHeartbeats 8000000 in
private theorem closed_9_113 : ClosedState 9 238 (0x20000000000000000000000000280, 0x10000000000000000000000000007c003500000000000000000000a000) :=
(br 95
(k 6 17 0x4a89315619407e5e8af2e4df05516a3844e95a2ec36cd91ba1ba4c89f0449262f46c89911a36c5596e284528708ad17a2845d85b956224a305b8df2d4a7)
(k 8 22 0xab37c089344df1b21a235ca3132384b70951021d46889111a2946e8db2cc4787d04985c92a1046b8ab37cc304a8610862bc2487337c1a26b8dd1566c84f8d72a43444d8d72b43745b89b28c5297a05c8b7344618d537c6c96a06e8d537c6c95e274bb02e4c31a2264598ad13e294558a337c8b0df15a2d44785996e1262dc5c97a1ae518a51c263830cdf1322cc5686c9aa1be2b46c95e0c71422bc4f88d37cb914a18653830c670df1b2578d51365b8458af1b25d90e1be2d45688d12e2ac6e8374df18e25c6a94608b15e6f8d61be4f8db1ae384cf04588514223c6c8a31666f86188f264344970df21c30ca70df1b25b8a51b6067364d70df1ba35cad19e58835c9510a2346c8dd1321be2446c8d71a25986a8dd2ec4584a8d91c25882f88d1563544a8930ea374b90b71122845c8d11ba1a23546e8b328c5496a294354cf0a331cd3))
set_option maxHeartbeats 8000000 in
private theorem closed_9_114 : ClosedState 9 238 (0x20000000000000000000000000280, 0x10000000000000000000000000007c003400000000000000000000a000) :=
(br 96
(k 6 18 0x16e34c7085b8db2d4618bb10a354438af0af17e5886395a17e2b4a715229421c478af15a234688a516e5e8638b714616a2dcb11b6678df)
closed_9_113)
set_option maxHeartbeats 8000000 in
private theorem closed_9_115 : ClosedState 9 238 (0x20000000000000000000000000280, 0x10000000000000000000000000007c003000000000000000000000a000) :=
(br 98
(k 6 21 0x5f87098e2ac4d8bb07a22c4b86c9461aa5088710a0de20cd308513628438982374528528d71ba5485b8c10a517a27c872e434cb10558e1364508bb1725a8c3)
closed_9_114)
set_option maxHeartbeats 8000000 in
private theorem closed_9_116 : ClosedState 9 238 (0x20000000000000000000000000280, 0x10000000000000000000000000007c002000000000000000000000a000) :=
(br 100
(k 6 12 0xc71ae1b435c4f8a735423c628dd1ae568a506390a364364ad11a374b719e2d42b42a84f0491ba518b52f4364538c311e2ecbf0b719e2f46186a942294c1)
closed_9_115)
set_option maxHeartbeats 8000000 in
private theorem closed_9_117 : ClosedState 9 238 (0x20000000000000000000000000280, 0x10000000000000000000000000007c000000000000000000000000a000) :=
(br 101
(k 6 18 0x254338970d33442f89308a1b2578c10699522444a8af1426a8b916e2345282fc46982172548a52b41866f8c116e2946a97a1a61a64588d1826284c89b1222dc578db1a6294c7)
closed_9_116)
set_option maxHeartbeats 8000000 in
private theorem closed_9_118 : ClosedState 9 238 (0x10000000000000000000000000280, 0x10000000000000000000000000007e400438000000000000000040a000) :=
(br 88
(k 6 14 0xd30df2cc6687f18630429cad1b617e24c6d9561b237c8f0d114e36c3a95e2941dc5387f152254458c115e294cf0679b234cd7)
(k 8 21 0x5a8b315236c558598659562d46892e2942cc548c91a61965e86a95628c6d8a527c12e26cad13e2ac508950d91a637cb314a6786c8df13e24c5a86f8c32f46d85a8db126204449561be28c618d52cc2a45587912a30c25497166678a529c0d534c6d97a30c3b899196324274cf0d92ac5286a8df1925a86c8a517a1565a94e0cf124ad23c15a36c688c937c2245994e33c558cd22c3542cc6a8d125c37cb513227c36c4b88919e4785994619628c598bd1dc2d44a87914637c6d88929c37cc90d31be25c5987716a5686f9565f82fc5987118620c669aa17e5a8df196294c10318930ca1b4408cb3644a8d117e33c568ab09515a538a51b66b8678d106f8d31664b8d71a21dcad0db19624c448a3132344cd0cd0f21343888f1ae2cca70a71b65a85a982294186538b513a36c5297a364af))
set_option maxHeartbeats 8000000 in
private theorem closed_9_119 : ClosedState 9 238 (0x10000000000000000000000000280, 0x10000000000000000000000000007e400430000000000000000040a000) :=
(br 91
(k 6 18 0x24c618971422244f8d71b6698df19a15a264588a11aa2cc4b88f33c1e4599522942a4599820db34c668b31be2946097a19e2a45a88f32415a228710aa1b46b8c91423546086d96a294ab)
closed_9_118)
set_option maxHeartbeats 8000000 in
private theorem closed_9_120 : ClosedState 9 238 (0x10000000000000000000000000280, 0x10000000000000000000000000007e400420000000000000000040a000) :=
(br 92
(k 6 15 0x15a2bc5b8c916a2743f8a31666f86f8ab16628c6d8cf3642bc6c96229433c6d8c317e354588890ea294a70cf166364c1)
closed_9_119)
set_option maxHeartbeats 8000000 in
private theorem closed_9_121 : ClosedState 9 238 (0x10000000000000000000000000280, 0x10000000000000000000000000007e400400000000000000000040a000) :=
(br 93
(k 6 15 0x458af06595a2745c8cf1b26b86996a2cc5e8c90c30fa3345a8bd15627c5994e13a608a506595e3244d8d71562d461871182294b7)
closed_9_120)
set_option maxHeartbeats 8000000 in
private theorem closed_9_122 : ClosedState 9 238 (0x10000000000000000000000000280, 0x10000000000000000000000000007e400000000000000000000040a000) :=
(br 98
(k 6 23 0xcd16615a1442f8791221ec4d8bf14228c9716a33c32c2c86f13628caf13e1762fc678af0811ae4f89b304334a714a2dc6a8528b31aa588578b714e33c378b11925c8bd)
closed_9_121)
set_option maxHeartbeats 8000000 in
private theorem closed_9_123 : ClosedState 9 238 (0x280, 0x10000000000000000000000000007f40000f000000000000000040a000) :=
(br 95
(k 6 16 0x9b12a3545783549d18e26c6c9a21aa488db0db2ec6686c8cb0d6186518bb19a214578d52e43244c8d50e6538a50af2a4294618a91723346c8bd2b43446a86509230c5c8a71b62b4548d714a334ab)
(k 8 23 0x2bc4e87112236c6c89909728c1b25786488318654889122254638bb32c2bcd1017c9d32c6a8a91022ec578a30de5c8688d92ac324558b91b2254a714a0b93543a8cb1923444c8bb0bb1b6364af28432c648db18a30c5299a11e254538d10c918a5c8cb0cb2ac529a61a22ec6388112a364668a70cd2ac529ae1b61862a4c919a34c4c8bb1ae2948d0284b915e36c5388d0ea32c234508cb2ecc919e19633c4d8991b61965d82295e628ab14a3348b06b9861926586b1a234c34c638689761bc398629865084188d0ca3545d9463341ae5089511e31c6a8cd1121bc418cf24c34c6495e17221c3287308228c6188f1961026695615e548a50d11ae254528cd1aa2aca72f418a344af19a192698c71762e4558648b930c468638d135c324698c514630c6b8c70689165597a294136648b91a2192668a5364ad))
set_option maxHeartbeats 8000000 in
private theorem closed_9_124 : ClosedState 9 238 (0x280, 0x10000000000000000000000000007f40000e000000000000000040a000) :=
(br 88
(k 7 17 0x18a1aa518ab18e2e41566a91e30c344628b91aa23c4d99217212c3a89113230c1a8c52fc1aa2e4af09a2aca707d32c186339b215e548a50db18a34417cd314a2a4cd0cb18e1bc6a8c507e18e5f85914e2a429ccd2f430c628bd0a712e264bf14a36cad)
closed_9_123)
set_option maxHeartbeats 8000000 in
private theorem closed_9_125 : ClosedState 9 238 (0x280, 0x10000000000000000000000000007f40000c000000000000000040a000) :=
(br 89
(k 6 15 0x1862ac36c5f8d91526a86c99e14236ccd0cf1aa698618db19a33c9f176294354548db29c32c6986a9425886789f122274468a51865c85c8b114e35430c6a942294bd)
closed_9_124)
set_option maxHeartbeats 8000000 in
private theorem closed_9_126 : ClosedState 9 238 (0x280, 0x10000000000000000000000000007f400008000000000000000040a000) :=
(br 90
(k 6 16 0xd10ea27c598338af284628990d52c43444f8c332432c6788719230c568b31ae2e4629522ec27c6899a294638db)
closed_9_125)
set_option maxHeartbeats 8000000 in
private theorem closed_9_127 : ClosedState 9 238 (0x280, 0x10000000000000000000000000007f400000000000000000000040a000) :=
(br 91
(k 7 20 0x344628a10ae1a233c5d8a13243a89b0689922f4628e619233c9d15636c3445587518a36c5497e1b6314b114a0bf1925c8cf07a1b45294e093344588bb1b6294b50b912a2a42b8db30c33c6d8c514a2c4c70a535c2f4468cf19a36cb3)
closed_9_126)
set_option maxHeartbeats 8000000 in
private theorem closed_9_128 : ClosedState 9 238 (0x280, 0x10000000000000000000000000007e400000000000000000000040a000) :=
(br 112
closed_9_122
closed_9_127)
set_option maxHeartbeats 8000000 in
private theorem closed_9_129 : ClosedState 9 238 (0x20000000000000000000000000200, 0x10000000000000000000000000007c003f80000000000000000000a080) :=
(br 94
(k 7 24 0x3849f1be2bc3b8890af21c3646f8fe22c37c950d919e244830df23c498244498af37c23c6f9b227cab0d926c16e6b8e106f84e18cab19e4e86f9461b25d86f86a8870fa13c3c95626c678d72a43647088f19e35cb104389537ca10679be3643c86c9463545d96a29437cb9)
(k 8 25 0x204688a11ae2346d8e106f9a62446b8d91a236c344a70d128c529660d50c62cc951b63643f8ab1c223c6787d0d91ae5488d1ba1ba4c835c6d9522542bcd10d128c9f0dd19e34c9d14a5b82dcdf1b21be374b3146294ad06c88537c6b83444a9ae20c4b8891ba5b8cf0df1ae59837cb31ae5086c95a2946d9620cf24c0f26c8df19e568688688cf2dc348d91aa5186f85b8cf34c34c770a3364830b71a225c578df12233c950698d928c6f8d528414e688dd0d92dc4c88f0a137cb11b6294b50df0b735c6a86f93e1d410a354df20c37c6e9621ae2344c86f93e2cc5486f8d511a2a4b725434c9d0579be5686a96a294708db2e40d7354709723644a86a8b921c37cb10e11ae254b71b61c22b46c8b51221be589562744f8a1146374bb))
set_option maxHeartbeats 8000000 in
private theorem closed_9_130 : ClosedState 9 238 (0x20000000000000000000000000200, 0x10000000000000000000000000007c003f00000000000000000000a080) :=
(br 95
(k 7 18 0x588db364ad0cf28c02a2d4d911a224678db1ba5b8df06c96e2542eca30d91c24c8df29c35c408db2742bc708db2e452816e439b237c518cf1ae1f44e8a51c255835c6e9b23845c93e0fa0a22546b8a537c6e86c9462c45785b96a33c7097a0d928ca1)
closed_9_129)
set_option maxHeartbeats 8000000 in
private theorem closed_9_131 : ClosedState 9 238 (0x20000000000000000000000000200, 0x10000000000000000000000000007c003e00000000000000000000a080) :=
(br 96
(k 7 24 0x16a2f4428931762343f8991662c44e85899e19e2ec8f10e0a32d4468751763646a95e19e34ca11b6126364508751b62bc438bb2fc33c5e8871b21d4588db2b41a65a8d51762745686c97e538a50cf0ea2b46d8a52a436c538b717e2745688714a5c8df)
closed_9_130)
set_option maxHeartbeats 8000000 in
private theorem closed_9_132 : ClosedState 9 238 (0x20000000000000000000000000200, 0x10000000000000000000000000007c003c00000000000000000000a080) :=
(br 97
(k 7 19 0x3e85096a4195e3842585916e274478a712233c6d8a50bf17a20c6b85989f13a35c9110215e12c3b87510a2d43096215e5485c8951221d44f94216a4d8b737c37c5c86f13a27c538750471726a8b512e374bb02f48b13a27c5a8af0fa284408dd19e6f95616e33cd1)
closed_9_131)
set_option maxHeartbeats 8000000 in
private theorem closed_9_133 : ClosedState 9 238 (0x20000000000000000000000000200, 0x10000000000000000000000000007c003800000000000000000000a080) :=
(br 98
(k 7 17 0x1ba6c86a9a607d3646997e22c3842f89b1422fc970d907a21c4d8bb1aa5186c8bb0922146e9661aa6782b44e9c234c4d8699463544388f0bf284c106e9aa19e608ad1ae548a505f9a6384528dd2c41b25b8ab16234c678dd0d91ba4786e94225c5496a1822dc4f8b116a5c8c3)
closed_9_132)
set_option maxHeartbeats 8000000 in
private theorem closed_9_134 : ClosedState 9 238 (0x20000000000000000000000000200, 0x10000000000000000000000000007c003000000000000000000000a080) :=
(br 99
(k 8 26 0x17e6294236c6889110a2749915e35c2bc6c8bf1322444289b1421949f09f34c1f4458af12234c2fc6c89b1a64c91a13e2346f9260991ae5c89b15e344608d329c304488d115a59837cb913635c6c8d31b6344970ad1a2678568c11b635c4c9521262b4678db2d4528698b50ba1c436c7d13a1344b8c50b918a2d4931463645296e172274378cf1521f4608b51b6294c308d17e22c2dc8718a24c2dc9d0d726c608bb19e182618608df0e227c5f8b90ce314a10af28c2fcb514a5e8e1)
closed_9_133)
set_option maxHeartbeats 8000000 in
private theorem closed_9_135 : ClosedState 9 238 (0x20000000000000000000000000200, 0x10000000000000000000000000007c002000000000000000000000a080) :=
(br 100
(k 7 21 0x628cf1ba5b89f0d516e4d8a705b8dd364a30539b25685b9a20688ce5685393a638698d91b633c5091a1a64582dc518d512e6c96a2942dc5a8d32e42dc5186a93e374bb04e96e22c478628b728c4a8b916a33c688a114a5e829c438bd122374469b223c5d97e30c13a6c88f19e18e33cbd0a711636c398b52b41c4a31861aa5085b97e294c1)
closed_9_134)
set_option maxHeartbeats 8000000 in
private theorem closed_9_136 : ClosedState 9 238 (0x20000000000000000000000000200, 0x10000000000000000000000000007c000000000000000000000000a080) :=
(br 101
(k 7 23 0x18629c408bf19e37c14e24c459ba588d11120698ea1f43c8d108a244dd1aa508c10244dd37c6c8690c316c37cbf2541a66a8d11924b8368af1a22546e96e18634c5b93223452846803479182354d914a5686f8d315a294b904887f37c6e89f0f22a4528b71aa5e84f8990be2e4468bd1622b4438c31ba33c5b8a51826286288d1323244f88f14e25c4a8bf1be2f425ca1146374bb0ad1be116154608a916e36cb90bd26c234af1a6294c7)
closed_9_135)
set_option maxHeartbeats 8000000 in
private theorem closed_9_137 : ClosedState 9 238 (0x10000000000000000000000000200, 0x10000000000000000000000000007e0116b4000000000000000000a080) :=
(br 89
(k 7 19 0x548ad15624ccf1be6a8911b61d46e86f86f95a1a65e8ee0ea1be6a8771ba4f86e8df1b624c970df0df17a354a105e9a63c89b1821264b96e14232c3389712a3646a94609d33c498ab0fa2f46f8a31b62dc288dd29c34c6785514e36436cbd182578a5)
(k 8 19 0xcf13a354408a911e374518d30698d90345188d32c6b83346b99e19e568d91463546e8df304508a50df19626c6d8568db0f2224a712a35c37ca11ba294ab06595a35c1426788f1961e4214a31ae6d8338cf10635ca91261be34c0ee35cad1426789327c2b46589330433c33c6e8db2a433c8b12615a6988110628c6b94e2946c95e0d9136678db12635c5183f8db1ae55822ccf1b64786d8d31ae5086b8d91a6578df14a588678ad1ba1b62b44d99a19e23c4b89f2bc19e6b8cd1ba27cc10931962846b8792a46f8658669362b4458dd1ae1e4538d518228cab14a5b81aa32cdf1525086f10a374126244cb1ba4b8ad1b226c6d82b46d9a626c6e8c11be5b82b4499a64f82dc569be36c5487929c1dc4b89f1623043c89d14e37c6c95e294bd))
set_option maxHeartbeats 8000000 in
private theorem closed_9_138 : ClosedState 9 238 (0x10000000000000000000000000200, 0x10000000000000000000000000007e0116b0000000000000000000a080) :=
(br 90
(k 5 9 0x1aa364364d71562cc24c578bd1b253825ca72b46e8db)
closed_9_137)
set_option maxHeartbeats 8000000 in
private theorem closed_9_139 : ClosedState 9 238 (0x10000000000000000000000000200, 0x10000000000000000000000000007e0106b0000000000000000000a080) :=
(br 100
(k 7 17 0xbd1521ae3044a8bd1163749f0cf20c3045e8d326c6c8678950a22246688f1a617c6b94e19e2a46e96e0659b2678b71822144e86697a27c6e88b1ae5586c8df14e2dca30bd15a1cc3a88d11628c608dd2cc5282dc5594e36cb5)
closed_9_138)
set_option maxHeartbeats 8000000 in
private theorem closed_9_140 : ClosedState 9 238 (0x10000000000000000000000000200, 0x10000000000000000000000000007e0106a0000000000000000000a080) :=
(br 92
(k 6 21 0x4699e35c539b237c6e8364df1ba36c6b96226437c588dd1ae4e8658d528c52829c679be6484c85f1661fc4687516e1bc588db17a16247837ccf2746b8a314a324950d924c33c6b8d930436cb5)
closed_9_139)
set_option maxHeartbeats 8000000 in
private theorem closed_9_141 : ClosedState 9 238 (0x10000000000000000000000000200, 0x10000000000000000000000000007e0006a0000000000000000000a080) :=
(br 104
(k 6 12 0x35c930568d737cab1223341626f93616a2ac5e93e0b537ca314a0851ae6f8cd1a61b6518cb1622d45295e0af34cb3)
closed_9_140)
set_option maxHeartbeats 8000000 in
private theorem closed_9_142 : ClosedState 9 238 (0x10000000000000000000000000200, 0x10000000000000000000000000007e000680000000000000000000a080) :=
(br 93
(k 7 22 0x10a4d8ad33c1d42b95e2041826793a23c7719615a32c4988113a364d70c91820b624c9b1525b8658bd0ad1365b8d125c2dca704e8af09e5e88d0ea33c4b8d127c2dc689462943446b8a30ad25c5b8428d729c4f8c114a5586f8ad1621d4648a312e29c529661a6294b50df1b2304528c91965c8dd)
closed_9_141)
set_option maxHeartbeats 8000000 in
private theorem closed_9_143 : ClosedState 9 238 (0x10000000000000000000000000200, 0x10000000000000000000000000007e000600000000000000000000a080) :=
(br 95
(k 8 26 0x548224df2ac6685c8771b62142a8d31ae3f86691e19e34c5096e15237c9b0cf1be4c8558d71aa23c668992b41ac5b8cf2442dc34ccf1aa2044c8b90b72f46892e1be26c5b8d51a22845c8ea27c1722a4468d715a428cb3042dc6989919e3344f84f9822e4931461a61e46f8398931aa2545e92e3244086a9122ac5c8a329c2a437c6897a28c25c5c94e36cb50a11022244287f0b92d43a8791323042f46d9261b62f43c94e28caf0790cf34c6f86f8e6182578bd0cf1be4786f9560af37cb90c12b4b10d70da37c548d111a3342246b8d31a228c658931dc24c5c8ea112334a713e1a22b45c92e2d4bb0bd1821be498a31760db2b4508d12bcb3)
closed_9_142)
set_option maxHeartbeats 8000000 in
private theorem closed_9_144 : ClosedState 9 238 (0x10000000000000000000000000200, 0x10000000000000000000000000007e000400000000000000000000a080) :=
(br 97
(k 8 24 0x1aa32c6b8db29c3643b88117e3446a9461b24f86a9821a65686c8d713a344b904e889136304698bf334488770e636c6c8851722b424c6c94e5e84489d04a8bd334a706725c2487f10227c518c91a22fc6b9561b230428c771222fcb104f9aa33c5886a9823246d87f11a2b45f9660a1166364669261fc568d70c12c44b8db2d42b4518c119636c4b8550cd29c5a86993e2cc6c95e13e3045c8d51665b86c89b13a2e4478569022f42f4a70d12bc4f8c916a2dcbb)
closed_9_143)
set_option maxHeartbeats 8000000 in
private theorem closed_9_145 : ClosedState 9 238 (0x10000000000000000000000000200, 0x10000000000000000000000000007e000000000000000000000000a080) :=
(br 98
(k 7 22 0x19628c971922f432c5694e1ae3b8991aa1ae2045993e132498a11766c81664988515a26cbf1ae32c35c658b3136578d90b31962ec4d93e608a50ad13e678dd0af1363746b8d52c4688578ad18636c518dd0cf2c41ba3b8db2dc33ca70a328436c9b1b2294cd03c9b23344884f8933045b8b11ba36cb5)
closed_9_144)
set_option maxHeartbeats 8000000 in
private theorem closed_9_146 : ClosedState 9 238 (0x8000000000000000000000000200, 0x10000000000000000000000000007f0a40ca600000000000000000a080) :=
(br 83
(k 6 15 0x23cdb1aa344af1263746386e97619e2a46389517636cb50dd13a3546d8a927c33c4f9720648be3389d3643746a8c91b62646c8c7172588a5)
(k 8 22 0xcb18a648dd22c0ea2ec448d532467833c4e88b324c512628c6e81d46288b10e6488932c3546e91e04289d3146e8a31aa64906234af0cf0db1221ec678dd314468950c932c254498bb18e354a130c0661bc9d36435415e33c6a93231c3b89f0de244508dd2ec10e4586713a33cc31b211613a618d119e31ccb09f1161643f8bb1b2344408d528c0bb17cd50de31c468d1254b904d8d51ba33cc908119e354c31722542046d87d12a192658890c923c5c88d1323746c95e5481426895e21c5c8648db1aa25ca317613a18a5088918e2542d9960db146344c919616c5d89526c48832c6d9922ec3e89518e1bcc30950b22645c8a31a2354dd0658c926c3f8d511e6c8578dd2a4b106895e26c488a11321a2498950dd1aa33c9f0c50f626c3588f19217c3b8d52c46d833cc51a23545c8dd1b6548c71765a8a5))
set_option maxHeartbeats 8000000 in
private theorem closed_9_147 : ClosedState 9 238 (0x8000000000000000000000000200, 0x10000000000000000000000000007f0a40ca400000000000000000a080) :=
(br 85
(k 6 19 0x1589314668897162658db1aa1ba364588d531c1b631ccb20c04d8563a996354cf11e2ec6183a88918e33c2bcdd11e36c6a96a1962846e9721a236c6c8459621165c8658ea538a5)
closed_9_146)
set_option maxHeartbeats 8000000 in
private theorem closed_9_148 : ClosedState 9 238 (0x8000000000000000000000000200, 0x10000000000000000000000000007f0a40ca000000000000000000a080) :=
(br 86
(k 6 20 0x3995e31c1325788518a4d8428af18a4588711215e519922ec36cb509b364488b90c71a208c28c9f0b22d453893374374628cf1b6618409561462643e89b176244618c51b6588a5)
closed_9_147)
set_option maxHeartbeats 8000000 in
private theorem closed_9_149 : ClosedState 9 238 (0x8000000000000000000000000200, 0x10000000000000000000000000007f0a40c8000000000000000000a080) :=
(br 89
(k 6 11 0x468971423746186e86e9422ec2d8cb122588db0b9142244618db11a4f8a50b11b233c5c88114a2d45482a92236cab)
closed_9_148)
set_option maxHeartbeats 8000000 in
private theorem closed_9_150 : ClosedState 9 238 (0x8000000000000000000000000200, 0x10000000000000000000000000007f0a00c8000000000000000000a080) :=
(br 102
(k 6 15 0xb21a4448d11322e4678558ad132234618619421aa589b215630c568b91cc1bc418d108a0d44a8c50ac32c588d11b62b4468dd0ee1b224c8718a308a50ab166294468b919e354a70d11122c44c8db2d426cc9)
closed_9_149)
set_option maxHeartbeats 8000000 in
private theorem closed_9_151 : ClosedState 9 238 (0x8000000000000000000000000200, 0x10000000000000000000000000007f0800c8000000000000000000a080) :=
(br 105
(k 7 17 0xaf0cf214354891261263748b12a36c3146e9421ba4f85c9a21926586a8dd1a232cab0a30c5244354870d5224668db15e26c4a8648d118a2aca113218a22c228951a24b96215e17233cd519a1aa4a8ab12627c658d129c3445589b17630c6e8c52b45286d85f0ca1ec6788111a2b4658dd13e2445086a956294b3)
closed_9_150)
set_option maxHeartbeats 8000000 in
private theorem closed_9_152 : ClosedState 9 238 (0x8000000000000000000000000200, 0x10000000000000000000000000007f0000c8000000000000000000a080) :=
(br 107
(k 6 20 0x2bc6189711e31c4086a942244468618d52746c8950c7374538cd0dd18e3346895a186374698cb102244568cd2cc1262bcd10c3284598cb112558a50c9196254618b318e2ecb5)
closed_9_151)
set_option maxHeartbeats 8000000 in
private theorem closed_9_153 : ClosedState 9 238 (0x8000000000000000000000000200, 0x10000000000000000000000000007f0000c0000000000000000000a080) :=
(br 91
(k 7 19 0x2bc428d918e334699921ba36cb103a9a227c498a318636c6c86499a3147306895e19c498d318615c6d9421a20d634c688952c4678d92e431c6c8db18a254498cf2743244e86d0fa33c6d94e2ac5283646183311a1849d1a62ec558951a2294d70dd1421ac5c88d18e334698db12633c2c4a7152294b3)
closed_9_152)
set_option maxHeartbeats 8000000 in
private theorem closed_9_154 : ClosedState 9 238 (0x8000000000000000000000000200, 0x10000000000000000000000000007f000080000000000000000000a080) :=
(br 94
(k 8 23 0x831225c8cf32c688d712634c17623c678951722f8490b922c6c95e0d11961943888d19e2545f0951a233c6391611e579463343444a8cf1763645186319a35cb70d10d128c638570de24c398cd0b918a698698912ec2746996e354a10891461c45c8d51421044788306b942658cd18e364ab0d10e619c418d91ae2546a8cb17624c35cb7156334a714a0b92bc558cb1ae5486b8c51462ac5d8a915e18a34c5c942334c30c918a13c438a30da2a4618bb1ae176324890e631c6c861956294ad0c318e21c6283f1b23443447f0b2186508bb0d332c32ccd15229c3446295a588668d30e2234488c515e2ec6b8930b12b432c6b9562dc3545885712225c378d31862dca114a5986b8b714620c5588f14e33c598c91521a2668c714a2ecb5)
closed_9_153)
set_option maxHeartbeats 8000000 in
private theorem closed_9 : ClosedState 9 238 (0x200, 0x1000000000000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
closed_9_4
(br 88
closed_9_6
(br 111
(k 8 25 0x4e9720ab2e47192a22c3889b04a99661814e4689512e5c8d52446d86c9321961b22f8931b65086c8bf1b6548b714a17e2dc5c8c31c636ccd0b334c6b86a8e31362243789313e2ac1863385f12635ca115231c668a514e36cb51761a62fc448db1861dc6c8b90b92a45295a14635c3645c8971a62cc6b9220d72745b8b51a6508a915e1a6668a515a5e82bca91222d4518cb1121965c86d94234c2ccbd15a2dc5298a1aa2245b8d913a2fc6b8a713e2b4628d30619421848f09b0e6458bb172648e9)
(br 108
(k 8 29 0x23c3c8911ba568a31361664986e93e21c33c498dd1c24b895025ccb1a6438dd1361a633c9f126384b51aa0ad17c248b31d21ec7097a0891ba5a8b317a24c6a8c120c2d45d8c71ba33c698731222f4ab048956688608609361dcb714a0a516e339520971aa2d43299631c548b31c2166498598ab2543745a8ab28c5297216e2e45a8710d627c5987b1c22eccd0ab1822b44c85599e354688bd16e3341c2329662946e8d32742e43e8cd0a21cc3588316a26c548d315a2cc5d8688cf11a2d4398dd17626ca313e2acbf04a8d515a59810e5995a25469936234448b513a19e4b8bb0952ac6e85d97e136669920ae33c698bb1821cc4888d1ba2ac4481ccb31562344b8cd1764d8d10d51361b4498d10ba2ec748712dc3346889b1560ce2648719234c5d97e17e374398cd1365a8608e92e43546783b0ae2e4478dd1263a4a914a384a105c8dd1562cc438923343246685e9362b426cbf1d25b8bb1a6538e7)
(br 68
(k 8 26 0x488d50fa2a449899344618e317a29430cad17205590a6a9d238414e31c3786526c1c25b8e91ec26c709522844189f1aa39c1c25b8d50a92845e98616e4983187d0af3a4478c328c24cb918a35c528e333419a748a514e38c334a318a18e6a8ad0cb2fc2a96a0bd2dc6a8a517228c6b8e336c2dc4f87f1d231c7084d8731923a4328a718e5786a9ce11e3a43b8a71321fc6a8db28c354748cd3142ac708db2e436cad0d51b65a827ce71c22f46d996608508c916a2e4cf09f14226c1b66091e264498a315629c1c46d8911362acb507496a3345e9861362ac5e8c52bc4a82d4a338c24c618ab17a638a50d70f625c638e918a2ac508af1c6294cb05f12225c1d8cf13223c528612b4d3)
(br 73
(k 7 22 0x13223c578bb17a294d309d15e2f42f8c51661b43c8d313e2946d99a19a34c3c9861a63344d8af1c230c33cbb0a236c398a51565a86e87117a638669ce0af1862ec3d8c50ea25c6d9a615e30c6d8d33342ecc714a39c6b9520c31562146b8a531cd106685b19e638b31862a46e8af1a22b4558a51c25c82f4a314a27c568dd15e36c5b8d138c31cd5)
(br 62
(k 8 23 0x33c850cf2f433ccb0bd38c6d8e914a19e20c748db0ea294a107714a29c62885106324324e92bc13e428af1920a7214c117a19e2f4ad055922264568570b61b46b8871d2658578cb17a214a114a6983a4c11a62bc6b8951422a45985998a15a6d89f0da1a6558a51ba5d8609a2099196284d32fc6181666e8cf1a6608ad1862ec5f89509b1863a447871176548d714a10a35cd105b98230c7197a384c705b8831a63446d9821cc2dc6d0db1ae1c45e8a11a24b8508af14625c6890e1a2384c70c716e6182dcc114659828cc11662a46d8971a2628748791323449f1c666831cc119e3a46d8a518616631c5b99a25c718bf18a32cd5)
closed_9_16)))))))
(br 116
(br 115
closed_9_17
(br 88
(k 8 24 0x1921324e8d704e9423e88b1aa2fc708c506b936214618d518e25430c6398a7586b86392a1fc35c368bf2043143a85f21c458cf34c1ba3ac34c892540d8578c71aa26c8b0d612a22c368a10d626c7d06392a22c3489724c3f823cc71d63743698a1a6518db1c65a8578d319e2fc6e86e96e384718d72a4528718911ba3246286e8c91fc5a8508af1aa3149b1522945f8eb394254628a31221ba3148b0c71a64986488719e4d89d0dd1ae21cbf093394528638e11ae2fcb33043ac678bf15238422c9710a1b632cb50e12741fc5798230c6b97a1b63546389113a1fc618bf0af26c708cb1ae34c394b917a558698d718a38c528b517a6883f8cf1ae3745f875986264718b91c229422c638a534c728729a2568728d518e13a3945a8dd1fc374a309d0fa478bd17234c31cab14a16631cad0c7304d9)
(br 87
closed_9_23
(br 114
closed_9_28
(br 69
(k 8 27 0x17a1bc4d9ae2cc498410fa2e4628e304c90a24c4f8db0b325c4785a9ae1263f8451421b6324a731c7083247098e304bb14a1c22dc5e8c511e27c518d714a38cab05d8a715a25c7098e6a827c6b982688a906b9262f436c5e94234424c47966294eb0851422ec6285d97a2945b98604b97a2dceb13a31c11e758a11523044c97230c528d50a52ec5999e0c524c5085c8c7234528ad0a515a30c850569aa2dc6388f14a558d10b535cd309f18e1fc5d88719218e324a70bd26c698e10a713623c708c917a628e30bd0fe314a919e17a6b82d44698e3ac648d719e598c314a36ccb0b30931522743e8a511e2e45b89912e758d5186324678d71c26e8cd)
(br 68
(k 8 23 0x6d93a2a46c8d31c21522ac3e8990be1744a89f1422746885097e38cd509b1d63246a8a91c238c5f98a294264648e11a22dc4685b97e35431c5f95238c5299a10a30c648548d333431cc51c65686c8c51a2334648c31c631c4c89714a18638c6689714e6a8ad1b65a82ec6d93a2a4628d514e1e45286c9862d45f8cb1c65e84f8c71c236c6489517a17a538b53042d4518db05e8be5389911a21c4789f1862945585e95a17a5f8618811a22f4a10db17a34ccb1c66b8214378953045e8688bf2ec6684a8d717e5483048517a538990c911a35cad0eb30c234d30733542f42f4a11b6344b714a38ccf)
(br 67
(k 8 28 0x2ac6681d634cdb1a2264a115624cbf0db1322e49f09312a3644d8d11dc1a46c8771525d85f8cf37435c4a8bb172304468cf2cc2ec2a46b8dd2fc5991e1a62e4428a90c133c688bf17653826c6f1a227c4b8eb15635c538b91a651824ccd1b635c6c86c8cd12a4e8dd0cd172518bb2dc2dc3b85c8a629c558d117e234508d332c5286b88d13e264658d919a33c5983348d2dcc709f0ba304658991ba25c2a4468d12dc34c6698e2946d96a10a14e3449315236c6989f18e23c31c6d90213a1dc4f8d314e2dc688a92fc31c69996294c50b31a226c378d31562a41a63885f13e3746d96a29c628a535419e698b31463ac4683f98e2d41d6428cb314214bb0d7364c30eb18229c5d8b50eb16a5b8c515630c6e992099334608a71a23546c8dd0d12cc6b86e9d61823acc514a102638608c71765a8c906490a6195a085172314c118625c518bb12a35c528ab1a2354e3)
(br 77
(k 8 23 0x25c4c8d11c608512e1b44c99a30c4685d942678428671c230c718cf27c1766c9aa09312a6c9ae1862d4679ba13a3245d8d117a33c6e9d613a2ec708dd19213a5e8951a20a1274cf1c630cb70498bd3ac6c8d536c35c7186c9861b25b8c91763747094e0e329c678a11d623c668dd1b635ca9067099152758bb1aa3046197e19a30c60895192344538d71b61825f8d50dd1ae2fca90eb1b63446c96e38cab09317a2143f8e11aa29c548bf0851661fc708690ee29c759821d63346a94630c718db31412a2746789914235cb717613a36cbd19230c3745e8bb29c54823c4f99a3746b95612e2ec5497e314cb0cf0ee2ac5a8690e225c6c8558cf29c3345691e19a2545a8972ec33ca10c51b65186299635cd3)
closed_9_37))))))))
(br 115
(br 88
closed_9_41
(br 87
closed_9_43
(br 113
(k 7 21 0x6499633c5989d0cb2146b88f156264508a30628c311a27c5098e5e8a509113a56834c638971325b8ad19e184408a11461a6558a51b65a834ccb0c72b45e8d7186284529523840bb264618fe20430c638d3196314931163244188f08f10632ca30c92841064e8a10fe23c5197a2a43843c8bd2b423ca714a608608c906d3144286091e182324448b91222644d95a2a434c8d0a91724f8cf14a35c2b45d8c114a2e4bd156438dd)
(br 107
(k 7 22 0xbd1b628c428314c11b63ac5b8cf2743ac8d0db16e24c4d8dd1c24a8608cf17a568608a319e1bc538e120414e28cc116e17a4a8cf2443ac488e125c314569322943acbf0891763845e8c51b65a85a8b712626452891344598538cd13624c4888d15a0ad244b313223c4b8a31d6698698d102f982538890da2345e8ab07f19e5a8e1099314528dd27c1465d86d8bd2d4688b30a32fc3ac9f0d52ac36c4e8a31665b8c314a384a1)
(br 66
(k 8 22 0x31c09d3acd51be31cb31721be3acbf06d9d61fc448d528c558354eb1be1d65f8ab29c3745c8a71b63445596e05f98a6f8c71926185b8d51be27c5485b8b90da1fcd106d9723444189f29c1be598a916e4c8891362ac619a614631c5b8639862ac4e83acc910628c6193634c30c6f9ba1be3246996656820c6a93e1fc2e8ab12230c568dd17e23c638c93045284c84693e164478951023546499a1be3346089509d19a27c4d9aa1825f86f96631c528dd2ec12a5c8ab17e22c518b31a22945d8c715a6786f8bb1461be548d11ba708cb)
(br 110
(k 8 24 0xfe2dc36c568c926c1ca568b31164986892e16e3049d1aa3846f8728cb1be2f45a8e127c2d46f8e51b6384ab0d51c23246d89f17e548324e51be304658609263848f0688db192728cb1be2747091a0db192728cb1be26c3449d1c2418709721b62fc598cb0d22e46f8730559822fc548b92442e46093a25c5b89b1c25385b8d518237c36c72956384a10c117e1fc6389b1222ac658e10c21ca6d86392616e2e46093a122384a71aa51827ccb14631c6f8c93342b42b4e50db2d46f87297217a6085c8c12741926397e1be6a8cd21c37c638c91b6618a5)
(br 109
(k 8 23 0x728eb1be34c3546f94e1be34c7f0b920c2f45c8591061ac950c90d51be538c323c2f44189d12a204438c318a5986f8d31d63949306f94e3ac7289d1a24b84189319629c3ac4891e2cc3149d0c91d64b8d52b434c3c88919230c354b30eb13a32cad26c274758cb1ca18632cad1723443f8688c51965485c92a4c80ac6193629c6588f0ea0eb2f43a8cb2b44c84c8d11d62b4b31be354a314a09b1be3146195a08719ca914634c5298e11625c728c71be3ac5296e18a2f434cd50cb2243946f95a28c528b71d65583acd119232c528c71aa37c7293e1aa2346f8a91322fc1be48899152598b714a5d80565e94637c0fe28cbd1325b8751aa16e3146a9561aa37cb317e2a43549f192294a1)
(br 63
(k 8 21 0xd31362fccf1ca097106698e511227c5f97a1a63945a88b17e3546f9820471ca244932a4628728bd19e284418c52ac1be728c517232c678a313a7085c8a315a2fc7289b1be244548729c21826294e1323044884f8e5284558e10891223045c94e5b8678cd11219e4c8609522d4508698d515225c488b52f4194399361165f86698a16a314e12ec2e44488b1823344a85c97a2ac2e4a70cd14e30465843932548304569ca708304e52dc1364c8e117a5d9862941825e8810c127c34c751ca2845f830cc12a4628bb14a384c705a89b0be1b46789d1122fccb1821962fca31321322fcb71a613a2fca706085e18cbd09d17a24cd514a688c9)
(br 106
(k 8 21 0x2fc6494e2cc6583aca71123843c8bf23c2cc5f8791a64e85f89d0df2cc479261262e45e8b717e2ccad09d1a231434c910eb2dc9706f96630469889264528cf0df1d61d6598bd0d325c9b07596e2cc628cb1c22fc608a914a5586587510233c558c93342543c8bf192334528b919e508758cb1a222c398931363243046f11e2845f8df13234c34cb30d333c5290e14e274708df17232c3c8cf16619a1e48b0df1d64b8668df2a4528548b32ac5f93e1a62443ac931722cc3046985110e26c7583919e4c86f952294bb)
(br 104
(k 8 19 0x31c668e51d6224678930b919a384830b91a63343945a91a324448951c2658c50e50e63343d8eb1a622c518a117a6081d65f8b3274298910eb2343489504e97e608c519a4c8518cb0cb2d4668bd18a4d81a62049f126608cb17e244116758d311232c60893192394a30eb1225994e29413e334c10cd13e4c9520790ce34c438831262fc448cf32c18a4f89119a2845a8bd3042345f8e117a518a52ac2e4638b312230427c750c118e5084a8911465584689516a26c369261ca3049917e294b7)
closed_9_51))))))))))
(br 114
(br 117
(k 0 0 0x0)
(br 104
(k 8 25 0x13e3844a976304488a905d8b52848b1ba0bb3546e9260a933c5a8e126c2549d0dd1c2568638e113637c648dd2c4126488470de20c4d88d1622ec6b94e1622d4648a90cf32c708678c91c22c4830c724c33c7093612a1f4648e12ec35ca72bc2541944a8e12bc4389311a2b4538c1037855284708ad2c44f8d528c52832cc910e2a44e89b1223744989f1ae2c4518e114a304b304a8d715220c4f95e15e3746389f24c1dc49946182598374639264e8a52e41061bc4d8a71c228c6392619e2cccb0cb2543246795e294c30578c730c34877142374528e13340b313216c239ba2d41526e89f2e4930c332c374548b519631c488d52845182e4b118e334618cb13e5796e1ae33c4e88912a2c4518990b719e508dd14a6c8568df1361c22b4a31822dc33c708c916e468a70e12c4c5)
(br 103
(k 8 28 0xcb1266c8ab15e324438bb2d46e8df1b62644586e89923417e2acc126c304648993342649d05789b32c6d8dd0cb28c5d8cd0cd1b6608c92842846d8dd0db2644596209932c6c8dd11624c478658dd26c324578cd1b2374a110e3544f8d72a45281961696a37c468dd1522744d8b11b62945f8cd2cc3046d88d1621644c8a919a3742c46c8992cc32c6c93a37cb70b510e164548ab1b235c588a52b413a2e86f12e1dc5a8811361d4468991be20c6686c96610635cad0cb136518a530c132508cb1462d4448c90c90b22044487712e5786493e2b44e8558b517e37464865942548c30a115e374648c3234c50af1263746488f142294c7)
(br 102
(k 8 24 0x4e89716e264cb0731523546b8cb132064af10e1b63849513e19631c628b11ae264709420b732c6e8d7132384930b717235c6e8c52fc36c6b86f15e31c628990c52dc6e91a1ae448a50e117e304448dd29c18229c5b92621c4f8b914a5e835c4b89518a6586b98231c4c8a50cb1b65b86b8a12c49b0418ab2a44689b13e2945f8d71621625e8549725985985993624c3a87b15a21c4f8bf0bf1c24a87112e182448c513a31c1964e8670b23044d8c7264529861aa37452897172648e3)
(br 100
(k 8 28 0x314609560e12ac7b1ba1be4186e8a121c37c6e8e327c1bc218cb0ca27c5e8c11c6374539461be29c5d92e1463844b8e20cb3146087d1c229c3791a0dd17e5e8cb1c22ac8f0cb1221dc6c8dd26432c608df13e264b50dd17e384950629be32c4c8a316a1424385f9ba16a4a8ab22c12e658c11562d4378df0bf18a2ac3294627c5d98618a2ac6e89f1c21ba304bf09110e37c8f0cb1be509521962844c8d917637cd514a0e317e5086f97a2d46197218a2ac4c8dd0bf156234629461ba478d517227c5e8374450be30cbb1b2294af0314df176578d912a07b1166f8e317e5086f952274529621862e46e88b0bb1864c8e131c1962f88f17e134368af17627c5e8a30b22e46e8c7162294b3)
(br 99
(k 7 17 0x568490ea38c5f857902224304468cb14e2dc6292204d9b66e932176304628e30de2643047193e2dc6e9420b7304950bf17635cb114a106374478a51622fc6d8d72e42bc5e88d156618558c31721743487117638c5f8a5162598e1)
(br 98
(k 8 22 0x1c65c8dd2dc5d88d0ee2ac438df19619636c910dd10e37c5d8b923c2844887b1be2644089f0dd304374bb1c24d84d8dd2f432c5e8790bb17a244418b91c24e82dc9d2342f44695a1965598617632c618831822244b88f1560d25c8e328c32c3888709d2446e88f0c328c32c991825385e89b1c2204384890d91864884089b2745d8709425f82e4c317a3746d8790cb2ac38c659421865386097e5482acc31c22e4384970b92ec6e8d92bc26c488af14e2fc558ad1c2304b1)
(br 97
(k 8 27 0xab1ae1be4f8e112236c388770ab23432c870d7156458970cb20c16a658d90ea2fc4685f12e36c2d45f8db13e5e8e126c37c608cb15625c4683917e20cb306d8830b2608df1122a4224398e3182658bf1ae498658ab0b23646d8659663844b92a1be5c86f8970fa2346d8d7093196598e117227c990cb0911b25e8b91323849d0cb17e25c4e86097a384a70d71b60bd1242d87f1964487b0870fe0e86d8e11ae1fc399662d40b3034cb1b6458df0831c25c8ab0b91c24e95a1b62545f86f1322e42e46d97a17a32c4b93613a3844c94e1b6384ad28c5286c8cb0cb2544b865932274364b91462b46f8598b9384b70bd11220c70832ca92cc538224e119621c3e95a15a4c8d914a5783844e8e32f42b44689b1be4989716e1724c8a51562bcbb)
closed_9_59))))))))
(br 15
(br 112
closed_9_66
(br 111
closed_9_76
closed_9_87))
(br 117
(br 109
(k 8 26 0x12234c6089d2f45885e8c120c478df06f94e3045889b11a23caf19215e29c44873152364678bd2fc19e588c91ba344970b11263645e8c12b4124578931b229c6e93e0dd17a538972ec2642389719e2346f9420c13745688730c5282bcad1be24c678bd176294c705695e23c678c10a727c508a52e41365689518237cab0a517a3243449b19e6680af1bc4c982468a714a3343e89b35c0ae3245e8af1ae60829cbd182344668d7176518509be294b308d0d227c448bf1362cc698c315217e568a518e37cb7)
(br 107
(k 8 29 0x18a23c4685b2dc538cb0c51822e4cf03b96e29c2c86b1822b46493a15a314870cf1c63649b08d1b2274628e31924088b06596e21c95022cb533c7192e0ee37c5386c8c52444589519e1bc4b88924c6a813a29c6c9725b8cf1122b43e88b19237c5a85a92e3549f08b12a2745b8ad1aa24c388a70c1224718991b2324af0c916a3645c8cb19a3044c8d520c38c4f89719a32c5a94218a2645a89515e25c3649b0cb16a5089d2c4528274b71aa2c4334931c6294b303d98a3341b4508cd11633cb70852b44e8951aa27c3144f8e326c538648cd2cc6f8b52ac274274af0af2ac3145b94225c598a314a5d86c89f16e2bc2c45a9422ac5297e0c52ac4288d12a2b45c8e319216a588a5176638428b71323042c46092a22c598718b71824686493e32cd3)
(br 105
(k 7 21 0x18a31c3146389921c708608c524c448e31a216e2cc578c91c63449513e1ba384629421ba314648e32ac3144988b06e13c338251aa30431ccb0c22447097a2942f4578cb11e24c308688c927c5b8628d12ac448e1132294ad04295e2dc638e312a2646e89111e29c5297217a0ea38caf0af25c2bc3f0be12a5c86594229431cad2c42946e8ad2fc2b44c8a710e2e44789f1a22fc588a11c2294c305e88b0c66284f98221c5c8bf16e294cf)
(br 103
closed_9_88
(br 99
(k 7 26 0xc92b4538bf344598b51962343d8dd08d1223745a93e1924a8569861862243788f10232c4689912a2fca10af16621c4a9261aa374498952dc1be254c914230c6e97210e37429c5c8b524c4d86f95a5e8a50911ba24c688b31be20c5298a2a41662fc5e9be3145b8c91aa5585e89517e12a2fc418991ec568b90de324548c32c45d8e1)
closed_9_95)))))
(br 13
(br 112
closed_9_100
(br 24
(k 0 0 0x0)
(br 113
closed_9_105
closed_9_112)))
(br 7
(br 113
closed_9_117
(br 22
(k 0 0 0x0)
(br 110
(k 8 28 0x33c5488311a2845985993e35c668a537c37c2bc6199a27c678851b25186f8cd11a30c4c8d71b631437c811b20c537cb114a6584c86787627c468950ca204478a5152364d30df146184658a11b22c4529260c52c45489d142294679221be3845498e1a63246589f12e274638db18635c529aa0e12cc2988d0ee1626c88f0e132c3849b18a0e131c6293e354384db14a30ca70699c237cc10589261824d89d16627c538a518668824c698d118e1ae5188f14e2a4678a537c7095609f166284549be3846d84889f1b6558709a21c23446d98218634c6d9aa294b50708c3162598770e623c6a8668c913a1cc478850e24586293e1c25486f9a232c1be304931961e4478d529c28cab0e12d45286f8e131cb70689be384698c71b21c255829ce132c3646596214e2c4d714a3542646d88f1b25a95a06b19a2cc538ad14629422c528d52c4df1c25c81b6699c25e8bf)
closed_9_128)))
(br 113
closed_9_136
(br 112
closed_9_145
(br 111
(br 95
(k 8 26 0x588648db22c698cb0d91d44486c8d310668836c6895e32c698c31b21fc9b0bd1a24683246c962194689221aa36c688d311a4a86c9261863149902c9b62645e8b10e6354a719a1a218a6487b1ae2246a9460911b62c44a93a34c668d12dc5286587f0d10da164478c92c4398910d112a2c4318731a64e8458af162358831b217a618244bd13230c6a9461a25386c8bd0c65b8a52e4172578951a22dc618a52a422c4e8911b610a2f4d90fa30c548114891525b8448d91625c8a70d90e62bc930c71aa518d719a294ab0c91b228c314db0588a72f4ab1522bc528cd2b42bc3f8771961d4498649320fa5886592a35c2bcab1462b4529761221aa36cb10d52645488d1462f4668ab14a5986a8c315231c598d713231432c6196236c5b8bb14a334b5)
closed_9_154)
(k 0 0 0x0))))))))))))
end Case9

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro p hlo hhi r hrp h3 h16 hx
  have hp : p = 9 ∨ p = 10 := by omega
  rcases hp with rfl | rfl
  · exact solve_one 8 (by decide) (by simpa [Nat.shiftLeft_eq] using Case8.closed_8) r hrp h3 h16 hx
  · exact solve_one 9 (by decide) (by simpa [Nat.shiftLeft_eq] using Case9.closed_9) r hrp h3 h16 hx

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2.result
