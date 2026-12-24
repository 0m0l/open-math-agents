import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Proof of Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H1.R1.H1
-- Credit: @GusEllerm

/-
Branching certificate for Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H1.R1.H1 (single unequal reflection pair at p ∈ [1, 3]).
Lane-parallel bitmask unit-propagation engine with mirror folding adapted from merged
Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1

def F0 (P0 : Nat) : Nat :=
  match P0 with
  | 0 => 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe
  | 1 => 0x2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd
  | 2 => 0x37fffffffffffffffffffffffffffffffffffffffffffffffffffffffffb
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
  · have hall : ∀ y : Fin 238, (0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe : Nat).testBit y.val = true → y.val ≠ 0 ∧ y.val ≠ 237 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · have hall : ∀ y : Fin 238, (0x2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd : Nat).testBit y.val = true → y.val ≠ 1 ∧ y.val ≠ 236 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · have hall : ∀ y : Fin 238, (0x37fffffffffffffffffffffffffffffffffffffffffffffffffffffffffb : Nat).testBit y.val = true → y.val ≠ 2 ∧ y.val ≠ 235 := by decide +kernel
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




namespace Case0
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 0 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 0 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 0 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 0 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 0 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_0_0 : ClosedState 0 238 (0x440000000000000000000000000001, 0x200000000000000000000000000000000000000000000000000000000000) :=
(br 94
(k 5 13 0x96a3226c2e5490794942dcad09710230c60a6a1522245b8b9274638b10e12849c93d)
(k 8 21 0x3841c2688d51b24c835cd11c23649511d1ae2647093a1c25a86a86aa5a11e2543e89f1664288c8d23647099216a294648e1065a623244b8fa2244f8d13042945a8951923049e90e16630436464a621c2638c320a3f42ac4b8c11866584c8e118227cb519e4882ccb711e232a089f0d51325794933435c364b706ba92449310c91b24a9620ab192344d51be1b24649512920a31c68a9a274414588578b11b25b5314e42c4e10a316a324599323049e97215e132658709461fa5c98a0d12ec5a9491b22fc3e8588d92ac4c4c912231414a658d755470870a4a0d5324448e1196112ac8d92bc6686f8678d1294648b52aa334c10d51823f46b9725084b4c31b2186ac8388c9122384869661a2384930d5504474948b74e42fc70972292364b511d2c460870949284828c52a41043c8658d92323e89911a14aa28689195246a87e8c72e4176be8c30cb22cb50932c22cca918a1962eca49424f4ad))
set_option maxHeartbeats 8000000 in
private theorem closed_0_1 : ClosedState 0 238 (0x400000004000000000000000000001, 0x200000000000000000000000000000040000000100000000000000000000) :=
(br 82
(k 6 13 0x2cc670658d525c739b23747483e89112a2c4748949322fd091c221a6286c8f917a6f86c8b120a1ae4c91518a4047097617a32c628a09a62e4208659c23d4c1)
(k 8 23 0x12633cd314937c3f48729a09720a6989d06b8c71d4610f9204288f61a61b29a88492e35c6ea420d9126848619ba38c4546a8e32d47386c97235c9b05c8b5186414930bf1724c8e31aa3d55108694112a6c91513a1ae5a8811a60871ce414908d30349932c4f88a86c8e734c264cb18617234c8a8c31f434c8c95222a6a90d2446d83648097217c718bb1964146986f9123744f8d50d931c739620d73f48a8d912e39c6e96e11126a2ec4b8b5364e101c2679251ecd91fa34c524868e710a4645a9251faa087e830a123845a8b922c37c6c96238c4f8e932435c48887186324288711020ce1b23e8424751f25494926c888b11c23a46e9012f4454828c91c26884247d16a212828870d320a488f51aa3447098a18a0e63147d14e38434c7096a21ca08708708fa5c8aa8bd116424629ce166384a09510f6648698b317a6e821cbd18a3d4a91a2404c1))
set_option maxHeartbeats 8000000 in
private theorem closed_0_2 : ClosedState 0 238 (0x400000004000000000000000000001, 0x200000000000000000000000000000040000000000000000000000000000) :=
(br 80
(k 7 22 0xaa9250a9474488a51ce6c88c8b718a364fd0c315224c5f8c54243f46c86c905166529760fa3d48c92114a868db1c621288817c9d14a14a5d884aba2246a8f92c434ce90d938414b585091fa5e8d10868c5294948871923d4c10d32aa3d47c8d716e6e8908812321a6a490d1c62a4b5)
closed_0_1)
set_option maxHeartbeats 8000000 in
private theorem closed_0_3 : ClosedState 0 238 (0x400000001000000000000000000001, 0x200000000000000000000000000000050000004000000000000000000000) :=
(br 108
(k 5 13 0x638fd25225226d1d0bf2847a8869924945888a8b3294374bd10d24a4e8b5)
(k 8 27 0x424a283e48491e204908db1667387e8e71824485188328a424c50a099a25c469d20e728c749ba0c51ba3e47b18226cd50c71d22947a8bb0d526c6e96219a23c4b8b32dc282578f525438c28c749a63547e8cd2443e4a08bb07149439c951ba64838c409be25a928e9095282224749aa192404739666189f0d30fa1a64d83a93d25c2f4a52326788a8748df13636caf1ea1ea5193d19e5f8d70e90bd1fa3e46b09713e4886991514a5d83e5191d227c4a9364048284d9ba5a818444873464334334c31f2968b71b63145d8d31ba1ea354578c916e6086987d232868668d321a2ec428c116e7485b97e1862dcbd07e8d530c5d9091193a48096a35ca1060a821826d894a721827183c9be1b65a83f46a91a284a48dd0f226caf0af19e4549c92a1b65f81e4fd18e6188e8b3292464c093a414b911517623c4b47394a2746e8c51aa15e3d4c11920fa5546b9721823348c8c9284d1))
set_option maxHeartbeats 8000000 in
private theorem closed_0_4 : ClosedState 0 238 (0x400000000000000000000000000001, 0x200000000000000000000000000000051000555500000000000000000000) :=
(br 96
(k 7 19 0x1561c43e8c91a638c629ce0e33d426cab1929689f0af0dd1a2314f51aa27c810688dd19a424408d5192738558d122a29caf27a4048906686a9022ec6d8f94b48d1291a22344f815ce913e3d4c926227a334d504895e2cc5b9ba1d28a8649f209f335012144e4a88d51663e4808949ba42439cc90af31c990e72524b46888d20227c1f46888d202314ab32c444cf0891ba17638ce726232c698449924e8df)
(k 8 20 0xdf05d831c4e9024842049092a578933a48c8499b62447199a19a1ec74866931224718d50d515619a30d21274468519712c25a42c89b1f230c6b84e99a489a2040a5a58c3899a24a6f89515622c848bb040921156579492741be4d87b12a4c4908498ab274252669d23e48504e99a4247e92215e524748e321221259867a42468d13243a49088499a4b464866921222404688f9214334698f92224046492a19a484719020af252848cd1a23247e8344af12e2ac811f2448668df13e494679226284a8d3374212324b319a09f1ba3a4c90812e24e4cd1a2404af04094d334628b30a712a314c91c65d818a749393347e8d31661ba7c8688b3324bf04499a5b84b4cd0334af474d125238c6e8d331c4846899633c99))
set_option maxHeartbeats 8000000 in
private theorem closed_0_5 : ClosedState 0 238 (0x400000000000000000000000000001, 0x200000000000000000000000000000050000555500000000000000000000) :=
(br 108
(k 6 14 0x374988f51310cf244468a73240bf28cdd1a63a45b93d1ea4c87a8dd07aa723a49e8b7264494608dd14e6491212514e454793344946586e9562049493a0f51ba4c88d1561564889d3444e49891113a4f495)
closed_0_4)
set_option maxHeartbeats 8000000 in
private theorem closed_0_6 : ClosedState 0 238 (0x400000000000000000000000000001, 0x200000000000000000000000000000050000155500000000000000000000) :=
(br 94
(k 8 21 0x36c29c61901292669091be09b304668df1094b4910a31923448081cd411225249a8a33344c4d31f436c304948c93347c8fd214182948dd1c637c478809091ba578b72643346e9051fa1ba4c5091864082bccd26a414e90ab24a35c3f8c132c678888b31063a444498a122223a4df0c11a26692e27c1863a4df19a3e46792a1f230c409090cd224538699326388084499a30c648d10c133c888669d234c9d0948cd494868dd2724244f8488650e2254848dd4c44c49d1d2344d9)
closed_0_5)
set_option maxHeartbeats 8000000 in
private theorem closed_0_7 : ClosedState 0 238 (0x400000000000000000000000000001, 0x200000000000000000000000000000050000055500000000000000000000) :=
(br 92
(k 8 19 0x11135c719412345e89921a344618dd02bc7b2826e9461112744d97e09912e2458115528a29c6b8f6404688a30e926c3445197e27c7c99a15639ca68b326a454668970d528c39c3c8dd11a25d5513e19a27c5193622a2344f9012644049d1d26089c8ab09719a488658af0fa2cc8d0bf2649e8c91d26f82fc9b126354948ab21a27c6886e8ab2f424c6793a39cd903e46d8b21f48d2720db4b488a3a2744f8669ce1fa364ab0fd30c2ac7397a1aa4550d1313a4334c51ae32495)
closed_0_6)
set_option maxHeartbeats 8000000 in
private theorem closed_0_8 : ClosedState 0 238 (0x400000000000000000000000000001, 0x200000000000000000000000000000050000015500000000000000000000) :=
(br 90
(k 8 24 0x34c891ea1fa7c91526c4249104b4e91ea639960c3192698cd5443144a889192444810e90f528c4d982182264cf0a312a39c698d70c10d332c910e31128c8c92ac22226cc70ce28c7e87e95619e4587499a5c89f08919222c678b91f21725594e19e324748c72ec1a6459191d21829886090213e30d413743e45787a99624c445190e3182324ab0ab22c0e9034c72ec3f4a71a64e8658cf0c110e35c7498e4843247497a18e6e8cd5142129c8fd1862e42e48699626c4497e19e4c46588f0df21c9e8bf0911824c489132334d50dd1564443744a8bf5542546e8bf50428c60972242434c91ce6c8db)
closed_0_7)
set_option maxHeartbeats 8000000 in
private theorem closed_0_9 : ClosedState 0 238 (0x400000000000000000000000000001, 0x200000000000000000000000000000050000005500000000000000000000) :=
(br 88
(k 8 24 0xe909b3f43f88b1054e4186aa9c60e94242f4df22417a6f90516a4b826cdf23c0aa29ca28c537cb91ea0e91563f4490be0b917eba909262245111ea638738b911e1fa6393211d19cd10910e22546887d1ea1161f4b936439c8296e0d91863c9091f2454cd13e1863e45f86f96e1fa5c8ab08e8b9454e91b635c688cd1b24249d0fd1b22ac688e93241a28885154d20a5e47c96e2ac32cdf09d0da38c9914627cbb08f14e0da988e90e72246d8719350fe2d4c513911a5b89f0c51124249e9012646f9820e9364988aa96a136608749012623d49d19a19a8a86d932344d50f523238c6b8d11aa314dd)
closed_0_8)
set_option maxHeartbeats 8000000 in
private theorem closed_0_10 : ClosedState 0 238 (0x100004000000000000000000000001, 0x200000000000000000000000000000410051004000000000000000000000) :=
(br 92
(k 6 18 0x988d54d44391513953431c4787724c3949b27a16a7c86e88d1d611a48a4a22a2f44f8dd2c43ac6994a22a4949e93a1ba5486388d1d64249505a8e51bc5e93d1ba4c8f5)
(k 8 25 0xdd2123ac96a62554738b50eb2f43e48ea4a0f92224a4738bf2743947596a58c32c5e8d54b484a820be9aa2fc59a5a21426cbd0729562d511042911274dd1b239c8d1190eb2bcae8d90b717a2d49d075a5a8aa9a1aa26c9485590a2345a89d0789ca364b71ce45831c75a9a08aa88459aa5888a8d31c62d45984d8d12fc6184b45b906234b11aa9c8374b10b132c1a44093a3d46a9221a232c6c8dd1ce4244947a8d52443c4848699aa39d510e52123c5550bd1aa9c8b54d41a66386ca5a11a3d468a6a1a65f8dd17aa493d05391a5046a8b117a15e2d4988b130c5b8a09191ba2748194b4447c92a05aaea5b89f14e4543652917e4243546e8e51a22ccb11ea4c85b9291a22346a86e9253ac1d65b946424364848848f22123555129c4f8f517e5286c8d31222fc439411ba6d830c5f8b51ba39c8a9011d6248728c73e4a9))
set_option maxHeartbeats 8000000 in
private theorem closed_0_11 : ClosedState 0 238 (0x100004000000000000000000000001, 0x200000000000000000000000000000410011004000000000000000000000) :=
(br 102
(k 6 13 0x39c3d4aa90904490257a8224a9485ba3a27c26c7a91113e594244558c7474930bf27a494849322523ac0352513e1d6558e7196a6832c4c96e23c6889f23a528e3)
closed_0_10)
set_option maxHeartbeats 8000000 in
private theorem closed_0_12 : ClosedState 0 238 (0x100004000000000000000000000001, 0x200000000000000000000000000000410010004000000000000000000000) :=
(br 96
(k 6 13 0x23a3347187c8bf4542bcdd0830c72cc4d8b914e34cab1351c67a8db0450fa2d44596215d4c4b08a32949e83d89b14a594ac8d126a3e4a9)
closed_0_11)
set_option maxHeartbeats 8000000 in
private theorem closed_0_13 : ClosedState 0 238 (0x100004000000000000000000000001, 0x200000000000000000000000000000410010000000000000000000000000) :=
(br 86
(k 6 15 0x988d10b31f216638c6f17c1ca5593d2522fc4a4b0a5a3c42acc720439c7190923a4f5490e718247463a6a2123347594a05285229c0d2641d64987394a58901)
closed_0_12)
set_option maxHeartbeats 8000000 in
private theorem closed_0_14 : ClosedState 0 238 (0x100004000000000000000000000001, 0x200000000000000000000000000000410000000000000000000000000000) :=
(br 100
(k 6 14 0xe50810b32345e95e17d4b45a8e7214394558a75443c878825252302468a74e46a8788e52624e8468b326a30c7a9222944c8ad)
closed_0_13)
set_option maxHeartbeats 8000000 in
private theorem closed_0_15 : ClosedState 0 238 (0x100001000000000000000000000001, 0x200000000000000000000000000000414014010000000000000000000000) :=
(br 84
(k 5 13 0x20433cbd08e99e3d48493a454285350bd40420ca289b1727c8d10bf12a554638e323434c688f91b6528d7)
(k 8 25 0x1e21194347716a1ac418e51ea05f11630d350c32849c856aaa6b82845a88b30c689551b6718154bd1f2464418678fa34d41073a0a3e45050d126348268d91a635c146269ea0bd1ea9a9411464486ca5a408364af12d434728a321216a3947d23433c34cad1ea1f4284851ca5f83ac3c9590cf2847c94e34c394bb10e232344848bb3d44051d0cf1ae47480a721b2404699391ea5a94a0f917e394aa893504688a5089234cd0619a2364668d71b69486d88d0e72bc3e87397e1b27287c87f1ae8c8cd19e4887a87f1a617e394a72021ea96a6221214a38d0d20235c214bf0a099e5e88096a17a668d15144044749a88120a404cf1c6364669724f44242d47291d15a404869c613e2b5050a71ca35c810f92122d46b91a1ca36482a52254c710509f1ea3e46d96a22a4689b09b0b914225c8b33c6688e8f534419e5289b1f43d4489b234c3645e93d2ac9d))
set_option maxHeartbeats 8000000 in
private theorem closed_0_16 : ClosedState 0 238 (0x100001000000000000000000000001, 0x200000000000000000000000000000410014010000000000000000000000) :=
(br 110
(k 5 14 0xbe94e4043885e9161664694116a11626c59a322a42f48292a20a29c948b92846689d)
closed_0_15)
set_option maxHeartbeats 8000000 in
private theorem closed_0_17 : ClosedState 0 238 (0x100001000000000000000000000001, 0x200000000000000000000000000000410014000000000000000000000000) :=
(br 88
(k 6 15 0x5790d23a35c2b45e8dd116a28c71ca20a3744b8e522a5a86e9511ca3e55512d20a2d47c8ad1161f4f50e719e2fc6b88b1ba34c9d0e722a6c92927a11d2146c8e713e394a5)
closed_0_16)
set_option maxHeartbeats 8000000 in
private theorem closed_0_18 : ClosedState 0 238 (0x100000000000000000000000000001, 0x200000000000000000000000000000414055544400000000000000000000) :=
(br 88
(k 7 20 0x1550b735c478cf0eb1ae2dc6993a12a5f44c9aa3d4428e5017cc719e69869a3a1962fc699223d48d07291d1844c8d350434c4b8f11662dc658f55442bc728d520a2fc698698e51ae5b95212d2124a8bf20a618729a222a4947a8e50c7234d90d92123945f8829a239d3104647599e4a86388f21a828d10db16e364848d11964e86890d2fc364758db3542544189d2624cca59493d47d0d310a3946886b99e4641523648d2323447d1aa9c93d)
(k 8 17 0xcf1ea3543947890525215e6391d13e0eb4648e88ca42414d10e53647393206c9aa39cc321a09b2324246c9aa39c869761ea3952518e4a8558c70fe2cc4688b1a61a63947a9a227c6c8a09091ea395252744241f4c88eb3544145388d13a494738d536422c6c8d11e27289f2841d6678f90e313215e4294d0fa7a91d0f521a2fc3d48ea123c48d08d1022641e28e8af4946984c9ea3e49d0cf2123445d8f93548282744697e23c6a8f920a9886b8f536439c4a8f920a3553905f8923e46ba8225a0fa4b51919e234688a11e211933c788891568e8d5394a9))
set_option maxHeartbeats 8000000 in
private theorem closed_0_19 : ClosedState 0 238 (0x100000000000000000000000000001, 0x200000000000000000000000000000414055544000000000000000000000) :=
(br 82
(k 7 18 0x678f51aa0d5364728cf1d63e86b8f523c1ea2488494238d1d05f48f0fa29cd912a38c6796e17e3645b8d132c3ac6a82e9b2948728f517e0e517c554618eb4d48692923a6aa420f2176728bf1ea4142fc949aa9881ca248e32fc4148ea524844446996e4e8186658d1394758f52121965b8d91ae10a32c6b8a311e868d50d32323646aa425482fcd515235c948cf36c4244e90d1ca3ac6b94517e1a6474d51ea5893d)
closed_0_18)
set_option maxHeartbeats 8000000 in
private theorem closed_0_20 : ClosedState 0 238 (0x100000000000000000000000000001, 0x200000000000000000000000000000414055540000000000000000000000) :=
(br 86
(k 7 18 0x1552ca23c7c8e50eb1ce34c408954546b82ecd51c635ccf1212c222c808911ce5386a8cf29240433c8091a1f44c87ca6a5f822c479aa2647286a87b122538bf30c18633ca10cf20a30c851b23d4a504693233c3f88b0e530d2906a9a931c4692909d1765fa6218e4c4a48479491f4126069324a4a88759865887593526234c829a20972ec828d116621a588c31b6a093d)
closed_0_19)
set_option maxHeartbeats 8000000 in
private theorem closed_0_21 : ClosedState 0 238 (0x100000000000000000000000000001, 0x200000000000000000000000000000414055500000000000000000000000) :=
(br 90
(k 8 21 0x1b22844898d0f21742bc538d321c11e4d4cb1762bc698d912d31d491151a638cf51ae105354658f515e42434c7c9211e28a9320758de6a8d92220cc738728d14242745786b1a63acc72345f42e88f0d32347c8d114e1d68286b942928174888d91665048f0fa2642a27195e2b42646392a6185b9190de2b44c88c9c61f4828688b71963ac8d2a435c7c8f518e16e31c6991a18e3448493a18e5446c8f92bc7286989b1ae6a96236c1ae6887298634c394cb0d15141aa4687f0fa9a8b71c61aa394b12020fe25ca91ce26a1bcbb294294599191c64046a8bb1b29c93d)
closed_0_20)
set_option maxHeartbeats 8000000 in
private theorem closed_0_22 : ClosedState 0 238 (0x100000000000000000000000000001, 0x200000000000000000000000000000414055400000000000000000000000) :=
(br 92
(k 8 19 0x1ce368bf34c6c87a90a21a31c7589a9491ae548d91f2468548679252824a48091a2ec8f04d91a38c234b311522233c9910947434cd7274234414cf1aa1aaa68bf1ea588a89391e24844c86c9a61a63c46c94e2ca5884eac21b234ca91c65284148f10527473831c9d2dc3e4758d923411a2a4f11324844da1a4a83550910920a4c8679522341e2678db22a35ca70c713a5f84d4d32dc494a48a30f123c6a8bf2c431c6a9b23e8424c71aa4142123794e11a4545286aada3e86a89d1764796a0fa38c3792111e28a6a8bf3944147c8db17e45434d0d1ea2121e2be8f92a258839c8481a4c8e50b111638c4c94a5682126a8e51f48288d17e23a394a095a9893d)
closed_0_21)
set_option maxHeartbeats 8000000 in
private theorem closed_0_23 : ClosedState 0 238 (0x41000000000000000000000000001, 0x200000000000000000000000000000500100100000000000000000000000) :=
(br 88
(k 4 11 0xc1374378ab126254569251c21ae508e7)
(k 8 27 0x3745190527a0fe12e524752d40f64c46287514e619052744c8ad13520a3745f8c30dd3141ae3740d274910c312e4744148b1b61ae30c912f429a658bd16635c8e8dd504304828ad2527082f4dd0ce28c2f9190de08a5f86e936414709272a430c274b518217a4b8e320a1826e90e18a374678db1c24182dd190bd4144944b90d1965f82220692e07c1b95d2d4464709823747d11107d4147c89f0e12b46e94a11d1946e8445191ba38c7098a1c421c4c8a517a3846e9051f49e86e99e408e70598c52fc7a8cf0c11112947d17a1ce4c830c629964e9921924046b91917e1ae30c519013041a43a8812023746489915a868f5224444828658db2d432c6b98218a5591d13510e524c90bf20a2d4649521522ac56a1a3d48d0808ad2d417a928cf27a8e8c91c26a8444c10cb2a4829010cb30c32c569560db17c7187f2d430c6598a39c950e315a354628db1c235c24c354911f24151d13149427c6b94a39ca1))
set_option maxHeartbeats 8000000 in
private theorem closed_0_24 : ClosedState 0 238 (0x41000000000000000000000000001, 0x200000000000000000000000000000500100000000000000000000000000) :=
(br 92
(k 6 15 0x20a384608d524a4a48085b901232354bd27a11d2dc9d15a20a2745689f2541aa328bf1ba4f4a11ea1ce414b1)
closed_0_23)
set_option maxHeartbeats 8000000 in
private theorem closed_0_25 : ClosedState 0 238 (0x41000000000000000000000000001, 0x200000000000000000000000000000500000000000000000000000000000) :=
(br 104
(k 4 11 0x5a8b90c32044c8a511a1ae5886b9423d4448dd)
closed_0_24)
set_option maxHeartbeats 8000000 in
private theorem closed_0_26 : ClosedState 0 238 (0x40000400000000000000000000001, 0x200000000000000000000000000000501440010000000000000000000000) :=
(br 92
(k 6 12 0xc315a2946d9160fe5d46d96618a36ca30648c322c7092624a4e45f9155047882fc8a9463f45b9051f25093d)
(k 8 24 0x202234a28e71ba1ba26c9306194535c468c50f93747386e8db2d47e93215a3d4628ae88712e618304c324c35c5a8bf18a3d8719963c89a8dd1012d4a291d1ce2941828283b18a31c7ca32448eb0970618a722480a921824d8a538420a3847a8db2cc6391923a1824d861a223149107389b16a4146e932244304299c23ac810385012b47e85fa320b511a4648938c78a5a1d64445f8658db1d47c94d0db1f230caf0c35042446ea9254836c5793232c4a47a92220432c790df38454a4a1f23d4358dd2521ec2fc7ca9264831c609ce32c7c8bf19214a3e48e87d3742052d14118a3e45f96e0c13746f8cb1b6598eb4e436c708e711118a474448e31362ec488e1464504548db1c2a48708db2cc788c92749e8474aa90513238c529963241926591619630435a2a2923246e8a548432d0107a98e3e41f4dd4e44846e8db4947585b9c24f4a1))
set_option maxHeartbeats 8000000 in
private theorem closed_0_27 : ClosedState 0 238 (0x40000400000000000000000000001, 0x200000000000000000000000000000501400010000000000000000000000) :=
(br 102
(k 5 12 0xc1222574c31122324c8b91f21522243e92d13e2e4931920a73048892511e94823a65899524a1)
closed_0_26)
set_option maxHeartbeats 8000000 in
private theorem closed_0_28 : ClosedState 0 238 (0x40000400000000000000000000001, 0x200000000000000000000000000000501400000000000000000000000000) :=
(br 88
(k 6 15 0x22a3843748b1d61ba5247197614e39c388e12026442b8671fa1fcb318a5043753913915a544758e124237ca1)
closed_0_27)
set_option maxHeartbeats 8000000 in
private theorem closed_0_29 : ClosedState 0 238 (0x40010000000000000000000000001, 0x200000000000000000000000000000501400400000000000000000000000) :=
(br 102
(k 4 8 0x30c2fd450c3694708cf1f23c4c1)
(k 8 23 0x23214523a598c515c1be31499292242508974341ea4a5391a23148e9ba11918a659511c2558166688a70d2484988c31c251a2a2522fc6e90d1fa608474a51423744751511918a3753119e4a8284538e12326f8c12621861a22fc5095e3f486a72408628508c52fc6e9f21665b47e8c196d18a868679a20ab4447ea5a5a93d068848a523158519e17e6e86f90d2043747e8cf3042fc308a71c28a8315111827c91a14519e2ecb51ba27c5286e95e4c43f4c10ab4a470870a2aa6838451861a522485286f1be33c608811d423c4a8e11ba2fd310b315623c4c4598cf19cb50ab314374e30c123238ca70f919633c988c12844f9523c42423148c9964c432c789520ab23288a6a1964345d9421fa8e8f91ba4549d0dd1fa30438cb50c54d47a8b30e714a6886089115e37ca912d1ba3f4739423ac4e96218a4ac639191a227c6e84b4853f41ba5191913e4c89d05f8fd1ba2c539284b9))
set_option maxHeartbeats 8000000 in
private theorem closed_0_30 : ClosedState 0 238 (0x40000000000000000000000000001, 0x200000000000000000000000000000511550511100000000000000000000) :=
(br 86
(k 7 16 0x1828888094a2243053546419e2accb1ae4985f4c11025186b901262304628b53e475832ccf0cf204a68f90c320a5d8c718a3ac9927a22243419e618cb29a4c9151c61c6404bb0c31ae60a5216a414dd1311ba2648c86194e1f2948f14942927c9290e730c296069963ac9d)
(k 8 21 0x32c429862dc808dd10d202534968e31ce4546e86588f2822dc718a09ce3746b9012d4990a51194349e8db0cf2642945a8bf39c39d350e74944948c8db2ac1ea4c8db374149214dd18636c8685289b202888fa3f4c10f92020de264868f916e37cc123430c5a86b8dd0c31f25a9252641864345a9961c68e8889ce37c6e9824a838cc11b60e72d45b87d27a29c6e939264c501ba2a98e37c8e8b71ce6090d0ab14d494808948a73045290d32c0e2528b51ba7c82d4f92541f44c8c127a1961ecdf18e33d190cb0f24646d98a488f10851ce4e433c4145b9320e7264790f512a2aca332c1765846798a3044883f4969965a91d30c3046f8bf11a37430caf16a414f91d640830ca31fa2fc868b50db1662fc679051fa6087c98a3c4890474528dd20a7c8db37c1ba7c8e72029285b8951565d45281f30231c628cf07f07f30c869252646da223ac9d))
set_option maxHeartbeats 8000000 in
private theorem closed_0_31 : ClosedState 0 238 (0x40000000000000000000000000001, 0x200000000000000000000000000000511510511100000000000000000000) :=
(br 102
(k 6 15 0x11a196618690a72cc2dc7390614e0dca288d0d249856826a1bca2a321a40d44430c5687126a4946282c8a7072465ab3046392208d3046291214a33c6b8dd18a24c568af26456441511204758f9)
closed_0_30)
set_option maxHeartbeats 8000000 in
private theorem closed_0_32 : ClosedState 0 238 (0x40000000000000000000000000001, 0x200000000000000000000000000000511410511100000000000000000000) :=
(br 104
(k 7 19 0x6688f18e4c8a71e21ce334758b52cc214969ae1ec438638518a725a738eb24c1322cce70f22d4b70679ce3ac5a878a321ce3aca720a4081ea599152644a8ad14e24cdd14d182136868932721ce33c4d966334789052343747588896656420c75a321d630ca32941666590d2422b45b4759862949d13e1ba1827a89c8fd2bc29c5992627c89)
closed_0_31)
set_option maxHeartbeats 8000000 in
private theorem closed_0_33 : ClosedState 0 238 (0x40000000000000000000000000001, 0x200000000000000000000000000000501410511100000000000000000000) :=
(br 112
(k 7 17 0x1b64146282ac5f90a15630c4f8e71be49982344252688c124a36c8f0d1252404a50a714a2cc5b8db18a304304a32b42247386196a2946d8d10c31a2568c51fc2fc24c8c8fd304628d114a4a85b8a715e11926c5f8ad2ac478a5334182344629ce1324e4af0ad1222945aa6a3f46b8828951a2314850b52f25f8558833348103d9651ea2ccad1fa4e8f1)
closed_0_32)
set_option maxHeartbeats 8000000 in
private theorem closed_0_34 : ClosedState 0 238 (0x40000000000000000000000000001, 0x200000000000000000000000000000501410511000000000000000000000) :=
(br 80
(k 7 18 0xdd18a8086087e9112ec38cad1ba344414c72941325d8d112118e519ce132444cf0c51ba31c8686299619e374c14c43d44c8dd1469284345b8a70dd1a23198920a4c8558a71ae518538dd56431c5a9c69686791520a314718a5474234538c5132344cd1d64f428c3151d1fa494e1)
closed_0_33)
set_option maxHeartbeats 8000000 in
private theorem closed_0_35 : ClosedState 0 238 (0x40000000000000000000000000001, 0x200000000000000000000000000000501410510000000000000000000000) :=
(br 84
(k 8 22 0x1ce948fd07a966274409861c2404a70cd186186234b30a08a730c6d93a06f30d6114a6582744689b0fa404cb1c211e304b31ba5584c4cb4b430c0e717c44986408dd0159969898a0c54c470865a32404b51310c51022624e986224608dd0c34a470a3a02bd111d4ab16a334468158792fc6e85f8ab19a59a1a0df4a4679311b60a699ac199914e26223c9132c708688dd4b43846e9463052515925a1964053111a3046e8b53e44e4689190e11a2335290b31193044e99619a868468b51c2374b70913e4ad0a314e4345b82ac8699629d2d1ce38433c6596a1c25f9424f46b8eb)
closed_0_34)
set_option maxHeartbeats 8000000 in
private theorem closed_0_36 : ClosedState 0 238 (0x40000000000000000000000000001, 0x200000000000000000000000000000501410500000000000000000000000) :=
(br 88
(k 8 22 0xad414738dd10115639c7c8dd1fa608738ad1ba868305591ba4e4708e33143845994518a6684c8e14543f4628cd4b42b47e8c10e128c334639054c47ca6a2524347c8374991667386e8e34b4b70568dd1ae314ab0dd484314e31054e4810e72721eaa4870a5a25a39c9b0e73742cccd0ad294d11510e12646d84c8db5e4ac8e32925a8314fd10d1c237482a721a23846795a1323844998e0dd2ec6d9351c2928cd2840bb2b5490c638431d010fd4c43f45b90119a31c82a52294418e327421a608a31fa38c2bcb720a1063e49c98a54835c8515e24c6e9251425f8eb)
closed_0_35)
set_option maxHeartbeats 8000000 in
private theorem closed_0_37 : ClosedState 0 238 (0x10000000000000000000000000001, 0x200000000000000000000000000000544114560540010000000000000000) :=
(br 70
(k 6 11 0x20a2ec1ae27cc11be364cf0d92022ec364cb2b4434aa86c8872b45b4499ae5884a8808d9242658bf1f26686789f19a38cd50678d53f4e7)
(k 8 19 0x91255351c64f410d0d32fc9294e404951223e4cd033cb713e36d11292548d92421093348682dccd1fa5391d1c6414524d52c412a668d71aa2a44f9251be60866888a1a1963644486c89933ca70d919a6d84b88f1e2908b113e1aa518f91110ba13e30c9528a6095a12e1b22c4cf1d61251522c50d304126588d92822a4619aa23c2326089714e3f4518d535c6587586aa9a1fcf91252da4442a4a70a71526d8908db2c4518679f2464ad21436c6c8428d916e10a3649506c9164495a15a6082b8fd12a1be6a866a6a4144f9621be2fc718d72a4254828d515a304cb2ac1fa5882acc12143047d0c12241be588d528a27c992721464885195a1762245691d0cb4c4719052a4f50fd21a10d304788fd1b61ae5490a0eb38c868718c119e30cbb10d22438d352b426421c9295236ca68429564847199a364af))
set_option maxHeartbeats 8000000 in
private theorem closed_0_38 : ClosedState 0 238 (0x10000000000000000000000000001, 0x200000000000000000000000000000544114560500010000000000000000) :=
(br 78
(k 6 16 0x58936534a892a524cf1b60972aa56a2230c4f8524cf1b63f47c9050d930c65a6219a5444f8db1f239c75878a623f4828a929c15a434cb1ce152404a71623e44f8d920a464af1a60f91ae524c115a0cd2b5350d332cbb)
closed_0_37)
set_option maxHeartbeats 8000000 in
private theorem closed_0_39 : ClosedState 0 238 (0x10000000000000000000000000001, 0x200000000000000000000000000000540114560500010000000000000000) :=
(br 110
(k 5 9 0x3ac849111111ea4148495a19a1c6568b28e313e4e867952969311251a625488905304334829111f23ac85)
closed_0_38)
set_option maxHeartbeats 8000000 in
private theorem closed_0_40 : ClosedState 0 238 (0x10000000000000000000000000001, 0x200000000000000000000000000000540114560500000000000000000000) :=
(br 64
(k 7 20 0x33c718608bf35416e1bc5f93515621cbb09929a6789f1f256825cbb21a3e48d0499f24a8a293d14e15a32caf27414e658931aa82829d0d22247438c6a8c12545545f85489a2546791116e29cad0d5464850a91aa334d915911d2a46b88912a27cf50cf20a3546686789513a29cad1b27e8548c127a3e4dd)
closed_0_39)
set_option maxHeartbeats 8000000 in
private theorem closed_0_41 : ClosedState 0 238 (0x10000000000000000000000000001, 0x200000000000000000000000000000540114540500000000000000000000) :=
(br 89
(k 6 12 0x1ea2dc6d90d03c9be3e8548df3045247a86a9be474b110128a39c39d2510124a5486c8bb19e88843902304ad0f50cb2b4608499aa33c8d0c10d32b4dd06c95a1ba589451b61225393d0f54849d)
closed_0_40)
set_option maxHeartbeats 8000000 in
private theorem closed_0_42 : ClosedState 0 238 (0x10000000000000000000000000001, 0x200000000000000000000000000000540114540400000000000000000000) :=
(br 80
(k 7 13 0x19e568404ad1ea4146a97e2122443d46a95a36c354bf0e71aa5196612a4d4848d72721e2568e730c34c8686fa022b43ac7e9665b8568b71fa41433c9d0fd1ba9a8b306e9a63f46b952364af0f51fa37433ca720a2fc33cd50fd2dcb113e0bf1525244aaca5146a8988c319e4e86a96236421a374951b22c4548af4d4cd)
closed_0_41)
set_option maxHeartbeats 8000000 in
private theorem closed_0_43 : ClosedState 0 238 (0x10000000000000000000000000001, 0x200000000000000000000000000000540114540000000000000000000000) :=
(br 82
(k 7 17 0x19e428f549415a678a9101414848e31b25789887b10e39c6e92525a2a48689d4445744b8a91ae2046c869a224d4558848d92b46e9760d72222b47397615a7c8d92c2242365310f5274c106099e2b46e8b70d9484424e312521a4a8928950c61dc908f922415a66a0258835456a2210d2b46c95e15a90a520eb19a34d0d0fd36c33c4a9623e46c86590d0fe3c46c9665093d)
closed_0_42)
set_option maxHeartbeats 8000000 in
private theorem closed_0_44 : ClosedState 0 238 (0x10000000000000000000000000001, 0x200000000000000000000000000000540110540000000000000000000000) :=
(br 98
(k 8 20 0xc3275111aa26c334b706a8f21d63347c8965846d94a16e24a529120992ec668932b2608528871122746da522323642ec970d92cc7a95a23235c9486b982494464cd1293c4910bb19a21429c8092525c524669228e83747a9761e25989911114a4a48095a33430466a3a46875860ab25241762c8891dc4a4498774646ca5a16e4842b4f908d292608b094a36c29c5f925202948d54e41f2928a51b65245246aa6a46429d1d13a4a8538cb12628c5f86c9392bc92942119146404850c1166498789422924652d1ea5893d)
closed_0_43)
set_option maxHeartbeats 8000000 in
private theorem closed_0_45 : ClosedState 0 238 (0x10000000000000000000000000001, 0x200000000000000000000000000000540100540000000000000000000000) :=
(br 100
(k 7 20 0x26a2dccd18235c1b2304cf24a29c8092a16e4c4599121b23f4758b30d32a4518558a310e204a7112304ad1211b24146d90a1ae2ac6688f24205943333c6f96d1b6569211112ac6194e4e8dd06099a2746e90d2444146f8ad0fd224478b30ad33c37cb71ba2fca127a0cf26c598ad0ab35c4389f0df15a9a8678fd2846e94a1b23acc514d1ba404304cf2521ba5689f12919e8e87598a468f5)
closed_0_44)
set_option maxHeartbeats 8000000 in
private theorem closed_0_46 : ClosedState 0 238 (0x4000000000000000000000000001, 0x200000000000000000000000000000550005551000000000000000000000) :=
(br 80
(k 6 13 0x889091b61f23f52d1a214632468a4a1ea36c36c9d0e7192689491c69487186d96635c649560d118e3545b9be334a70cd26a6c89f06495e4f45b8d11b2212364ab0cd1d61c6969665290d)
(k 8 16 0x6686893219a638848eb1c64e8719014e43244c83c905274b31aa0fd2a2649292021fa3ac599092743e4cd2bc9e8648eb11234c32c990eb0eb26446a023e43f4848f94a49e83e4468c912242893196196849a25686682b4cb23a324619f24343ac698cb13a3245f9a21fa1be568eb20a3252927a528658f91d61b62444452d0b74647193a27a2fc809aa17e3ac7e8358cf1128a84c9666887c8df1d61223c48095e1a23acb32943e4444d11b65694e0c70cb2b4828d321a4749103f46995a3593d17e2324a9a21a63f4a519255831c5694639c17e568c90c9274ab0cb18637c8288ca623d4a527a0f932c638cf1862fc7588b02099631c5fa629a9b20e34c44f85f94e2dc37cad07c9be9484f8b71562cc6998e1a234c5f8d916638ccd05698e544868f917e334598d927a2acc90bf26222a4a84989d2b45b92913e09f274cd3ac81))
set_option maxHeartbeats 8000000 in
private theorem closed_0_47 : ClosedState 0 238 (0x4000000000000000000000000001, 0x200000000000000000000000000000550005550000000000000000000000) :=
(br 84
(k 7 15 0x29a26c7c8a50c291524c52a522622cc808c73241c6648b71664553917e1924048e8d13d482828c989923e43f52908919e5b905284324698f921a4743e46d94a18e3d4b30e32846ca5a4f436c758809662dc7c89f4d42bc6489b0c7424d5)
closed_0_46)
set_option maxHeartbeats 8000000 in
private theorem closed_0_48 : ClosedState 0 238 (0x4000000000000000000000000001, 0x200000000000000000000000000000550005150000000000000000000000) :=
(br 94
(k 6 15 0x949391fc9a8538b323434551045ab2474688912124c8598d125c344538b32949e9d63e414e34cad045471264539194e4d90eb1f23648690527a548f5)
closed_0_47)
set_option maxHeartbeats 8000000 in
private theorem closed_0_49 : ClosedState 0 238 (0x4000000000000000000000000001, 0x200000000000000000000000000000550004150000000000000000000000) :=
(br 96
(k 7 14 0x34475a4a0c33ac7a8fd2b43ac7ea5215a4d839cbd22a4a53903897a3449284e9251a2948889091468a9421be2647a9491aa1d63d4bd2a428c648bf1b610a31c7a8bf24c3249d4c42cc8c8ab0d118631c910cb4146684889499a518548c74744c48c95a9a83a86d1122f436c4492a17a49863966202224a90df1522fd352bc39cd9)
closed_0_48)
set_option maxHeartbeats 8000000 in
private theorem closed_0_50 : ClosedState 0 238 (0x4000000000000000000000000001, 0x200000000000000000000000000000550000150000000000000000000000) :=
(br 98
(k 7 18 0x7896512a324698db1f22f43ac7ca4a47460833c9519a5344995919236c6b91d2a43e4548c1202324b3075912152364770b7504608cd0d92321a8cb19e96875a6211e514354a9182294928648d52bc3e531284182334929d69a93d)
closed_0_49)
set_option maxHeartbeats 8000000 in
private theorem closed_0_51 : ClosedState 0 238 (0x4000000000000000000000000001, 0x200000000000000000000000000000550000140000000000000000000000) :=
(br 88
(k 8 30 0x524609021be1ea1b4409851264e95d0d71824b878ab29483c8599821223c44b9862224c8cd22c39d010830df1226192a3e4232608df24a414890eb47437c3d466aa22744a99212224c37cf90cb40437c6592a078ae2459011964c84998a5789f0a70cd1f4658351f236c9490513e5184a41c9be28c6589f29424c26c7ca5a3c44f95243437c7889915222c418890f1524809aa1291b624c5189911a2a4eb2f426a1d57117e32c4645f8cb1f43ac7e93223a5e8d721a39cd91190f11b2b884a932196aa9050eb2f437c6689317a574b31c616635c5e9464f4ad111067aea6c95d1522f47a9a21ea3043443448b0fa6f90d0df1869687e952324829010e31fa4153927a3153103e4a7166354628c916e6f8eb066a223c4628c9202578bd0f119a3545b8d728c37c7c8cb1263ac5195a2ac434689b227ca1)
closed_0_50)
set_option maxHeartbeats 8000000 in
private theorem closed_0_52 : ClosedState 0 238 (0x4000000000000000000000000001, 0x200000000000000000000000000000550000040000000000000000000000) :=
(br 92
(k 7 22 0x34cb71262f46c87e9920c937c7913e17a3246a89f4e48e90504c9fa408648d72ac08b2bcfd1b22746b85e9d627cb10d918e3247c93d3341c6668fd3d41927ea1a19a1c46888719250437cb107f4e46b89f156948584ad0d92c417a2c47713623c949464749889f1ae528688848d11e43389123a4f426d391aa414a910519a292365610bd1924c46b8ee1d63484c4599be3acb11aa1a67c87e9ea1e2424a513e5087e8f5262252354668d7284c1)
closed_0_51)
set_option maxHeartbeats 8000000 in
private theorem closed_0_53 : ClosedState 0 238 (0x1000000000000000000000000001, 0x200000000000000000000000000004554001550400000000000000000000) :=
(br 106
(k 6 15 0x404648d32b4679150568648d32744b81a5b91905d9d638cc513e0993ac7c9660669662b4eb1c6508669be2fc38c13d034c09d621c668f9274a9)
(k 8 20 0xd11be36c9921a2440b70c72449a97e26ce30bf29a25c9e901176758759a243438c3e5551d626a38cb70df5048699234cad11d24a30c2b4eb1f41c63c99a22235c4c89f1921ae7186687d1222b4eb314344334629b64141b66f8cd17614e629921d68689f0cd22a435312340718f26695a35c8a87c8d72ec4f875a1a1d6988c32541c65f8cb1e233c0be6b8db21a2fc0c5196baaba614868db105282409d620a324629f29287c8c918a33c758648cb17e5b9561d63e41f28e8ab1925b8cf1ae464a727a24a2ac888629d63444f8cf2cc3accd2124e88a8c521a3248c862a0209493a2b4629d65b8234eb1f2454ab14e0d72dc598d115a3e4559be0f26689f2843249e89510e5045695923a234508ab1f24142ac2fcc311a284324508ab0bf2224d8888bf4654520a73c1283110a0cf12a27c629050342d9d61927c8cd274a9))
set_option maxHeartbeats 8000000 in
private theorem closed_0_54 : ClosedState 0 238 (0x1000000000000000000000000001, 0x200000000000000000000000000004554001550000000000000000000000) :=
(br 82
(k 7 16 0x192628808ad2dc538cb1aa17636c6693520a758658c909724a2b4c522a7c83c4b71922b47190523294871a120df38c8c9562121c6649010ad2ec3c4c29052dc8c871956334a10469c63acd10c9202548849051860d71b6928df29c888789660fd38cab1a24e93d)
closed_0_53)
set_option maxHeartbeats 8000000 in
private theorem closed_0_55 : ClosedState 0 238 (0x1000000000000000000000000001, 0x200000000000000000000000000004554001450000000000000000000000) :=
(br 92
(k 5 11 0x2744a9864349e8ab24a21a354668538f24088d0d529413d2dd050c3444ac9410ad294eb)
closed_0_54)
set_option maxHeartbeats 8000000 in
private theorem closed_0_56 : ClosedState 0 238 (0x1000000000000000000000000001, 0x200000000000000000000000000000554001450000000000000000000000) :=
(br 122
(k 0 0 0x0)
closed_0_55)
set_option maxHeartbeats 8000000 in
private theorem closed_0_57 : ClosedState 0 238 (0x1000000000000000000000000001, 0x200000000000000000000000000000554001050000000000000000000000) :=
(br 94
(k 7 18 0x584388912e23449d10525408a4594623a538334488852325f8d14c44c44895519a35c890c53241312e44397e314688c92b4254568d119e334990629162aca50ad202434628cd27a29c6a9d619216e828ab0ab26c314830c918e528eb27a27a4a86f8b72746a9f226238c6b8db0758e31fa51445274a9)
closed_0_56)
set_option maxHeartbeats 8000000 in
private theorem closed_0_58 : ClosedState 0 238 (0x1000000000000000000000000001, 0x200000000000000000000000000000554001010000000000000000000000) :=
(br 90
(k 6 14 0xeb2827c8648d717a494991462e4808f50495413e4809aa0f5202568b70e31b66a93d17229c519421f20e3034b711e2649c91120239ca5073b6e428a9)
closed_0_57)
set_option maxHeartbeats 8000000 in
private theorem closed_0_59 : ClosedState 0 238 (0x1000000000000000000000000001, 0x200000000000000000000000000000554001000000000000000000000000) :=
(br 88
(k 7 16 0x172689190688fa4086594114a4a85b91d1163446f909083294e311115a33432cc30ad504469d60df15a718c31113ac8694e1d64f4688f918635cbd0345051a6718f113e4c87182ac5b93d114a493a344a904f9d6474d50f90e21aa5095d1462543e4991525a8f5)
closed_0_58)
set_option maxHeartbeats 8000000 in
private theorem closed_0_60 : ClosedState 0 238 (0x1000000000000000000000000001, 0x200000000000000000000000000000554000000000000000000000000000) :=
(br 96
(k 5 10 0x2d4808d12121be4744e96e1be4a8c50b518a37c6a942718e7)
closed_0_59)
set_option maxHeartbeats 8000000 in
private theorem closed_0_61 : ClosedState 0 238 (0x400000000000000000000000001, 0x200000000000000000000000000000555000055500000000000000000000) :=
(br 104
(k 7 18 0xeb1ea1ea6d8f91211e42fc739050bd2bc9a9311922e54910517e2e4808758df1d47c88295e4c824c909594b4659190bf29c37c5c9564a82fc5d8c32749487ca5a438758d717239c558c75342644e85c93138c738f1544254538bb18e5b8544e71f20bd2fc558d71926f8eb22a4885989d1ea3ac2e4948b7324254ab2340bd4c4628c919e7e8c70b33ac89)
(k 8 19 0x17e25c3c89518a12117a4049519a176a294910129ce71ae5c86f8d312e15e468850fd1a64e837c9520a404b90b905c9be34c95095234629027181725d90112e424314ac8db5542747538c424408c539c1ce3e45b93a2e41727190519e314af0f529c515412547e9820752f42ec811593042cc6199a0e62f424c9290214e6090918a4a9d61721a69884a8809be304304871ae334e71860b937c809f2166334639d64483d4ab05c89d39c7897a17a2ace30848871567c88b4b430488837c8b36d350759a6628c721a488334304498cf3d4829722741ae5c85d97a7c83f4b90bd27e9085ea121723e4c33143ac6d8f929c224739354740db30c738b917e2ecdf0bd34c202719823ac63a5217235c244408c139c7895e4c89f05c91d202a08789564b434c7e8af3143d5290e725a1ce608b911237ca70eb4544545345f9661ce628a726438c639221720c69a8991824b45985b98e1f26291a4f4c9))
set_option maxHeartbeats 8000000 in
private theorem closed_0_62 : ClosedState 0 238 (0x400000000000000000000000001, 0x200000000000000000000000000000555000055400000000000000000000) :=
(br 80
(k 7 19 0x2f49493a758464688c5274fd2021e44a4628a71724586f8eb1564145c90a0eb2f4538b918a488788b30eb1ce3a87c9b64c45c8989221b630d0518a6087c8fd11e6487591925236ccd23a04e966759961e24c4888c917e335150b315618a758414df1227ca5a4f439d0d)
closed_0_61)
set_option maxHeartbeats 8000000 in
private theorem closed_0_63 : ClosedState 0 238 (0x400000000000000000000000001, 0x200000000000000000000000000000555000055000000000000000000000) :=
(br 82
(k 7 16 0x4243c431d090c69a8738d34746288e88913a5944f8c70e74d4c90669d661846909156324628fd3e43ac7c8571761fd290e743431c66a221ce3ac628739921be718758e32cc8889f2841ea104bb13e242648bf1b61c63d4c12e41927588e982404d1)
closed_0_62)
set_option maxHeartbeats 8000000 in
private theorem closed_0_64 : ClosedState 0 238 (0x400000000000000000000000001, 0x200000000000000000000000000000555000015000000000000000000000) :=
(br 90
(k 5 13 0x2e45989490524a30c669d64344f9210699923f42e4bb3e4484718eb2641a2758b91f250901)
closed_0_63)
set_option maxHeartbeats 8000000 in
private theorem closed_0_65 : ClosedState 0 238 (0x400000000000000000000000001, 0x200000000000000000000000000000555000014000000000000000000000) :=
(br 84
(k 8 20 0x1211122743243d48c8ea33529041945464558c919e7c8324909293d43ac718c92544c878a3219a5e8cf4d41f234c558c212a4483a922434c50e71764346285d1e226233c6292a19a488969928889f20a19a0932ec40929196738f90909ea3147c92a2449e8d72e419a3acc30cd4a4968758f94c43accb0e7324828c721a27ca116926230c5789113e252758cd172414b712d1123ac7a87399612a5c8cf13e52832c951920b9254649fa1ce3c8910b32422bc61aaa35cd104d8e31a227a21c828ce484df2123acb5)
closed_0_64)
set_option maxHeartbeats 8000000 in
private theorem closed_0_66 : ClosedState 0 238 (0x400000000000000000000000001, 0x200000000000000000000000000000555000004000000000000000000000) :=
(br 88
(k 8 20 0x1413d4448952020cd39cb721237c2ac5a43c8eb37c404908c926ca487116e5981e2be8df1f439d3119a2a2334928712cc5786f97a538a885e896244668bb1921be2ecf51ae5c90d13e26a5e4658849721e25994a10e36d1d10d1125346f837ce716e33c5596619a4f44a92519e538d72a40b91d45b9361ea3ac8b2626285487916a3246d8e73441367a8952024f435c6d9092e43aca721a2d48e8739a21ea4045c905314990df0c652432c8b0df3442cc668af22a538b712d1a22748a9563148687596a1d63d45c8c92f24048894a27ca1)
closed_0_65)
set_option maxHeartbeats 8000000 in
private theorem closed_0_67 : ClosedState 0 238 (0x400000000000000000000000001, 0x200000000000000000000000000000555000000000000000000000000000) :=
(br 86
(k 7 18 0xeb19a1d6908c50699ce9a82bce7434808f90eb18a3e46d91a27c3d47194a18a27c808f932407d18a2e8bb1ae2c4eb45439c7ca521ce212264eb1c630c9484898a5e85248a88f10e264eb1f26885444e889162314eb0c3334648db1c61c65a87595e4f4a10e70d31867586592226c6889f0e72846290d20a3e4a9)
closed_0_66)
set_option maxHeartbeats 8000000 in
private theorem closed_0_68 : ClosedState 0 238 (0x100000000000000000000000001, 0x200000000000000000000000000000555444015590000000000000000000) :=
(br 70
(k 6 10 0x5f8b51721be2748093121271816a2445196e849ce1c64147a99e17a1c6428e73ac1ac39c9297a1f43ad2921a2fcc9)
(k 8 18 0x146214f51be1ea31c6b9721a6474968f10fa1021d4b90bf1ae3f54907d0fd2e4850eb242a087c8fd0ea2ed4d2f41f44289a8eb1721ea579160f235c578b717a4848f0df18e2b22fc80a5a1925c99152425a6487397a192558db0f51c65b9365a86f8738cf1e22cc6197e4843046f8a740417a0fa4090d37c889924249d0cb11e15e0f2a088a9ce3c45c8d32ac1fa29c559d61827a8b92f43acc90a491d282204ab1ce2e4649ae38c1825e8fd1ea414649b630c2e436ce305ca12739152dc9512510539c8c90106087f0ea29c499ce404d31e210a12a28cbd1b66f828ce71d60ea7e8789928e8524559ce254828eb31c8692216a36c678474eb20a36cc107523a36c67a4a1f22d4499250ea2545584a9020b52acd737c35c948751f22dc6d9a615e2044a9051ce1053f4f92f4890fd18e494224718b90f2464bd0db35c444698db2d42d45e85a8b9272658d73d555))
set_option maxHeartbeats 8000000 in
private theorem closed_0_69 : ClosedState 0 238 (0x100000000000000000000000001, 0x200000000000000000000000000000555440015590000000000000000000) :=
(br 98
(k 6 14 0x948bd21a234719d645480815e7588913a64833c5a992408d71392f4fd0c715636d250f124a5385b9861d63f46d8e7304192758f918640495)
closed_0_68)
set_option maxHeartbeats 8000000 in
private theorem closed_0_70 : ClosedState 0 238 (0x100000000000000000000000001, 0x200000000000000000000000000000555440015580000000000000000000) :=
(br 76
(k 6 15 0x6b8b30eb4b437c4089314e414bf0a30448921d4eb3d417a9a8b315e2e4cf04152d1727e8a8a724d428cb33242f482a320db3f45e8cf20a9087392149429c90a221fa33c4e8f94544347191920239cc5)
closed_0_69)
set_option maxHeartbeats 8000000 in
private theorem closed_0_71 : ClosedState 0 238 (0x100000000000000000000000001, 0x200000000000000000000000000000555440015500000000000000000000) :=
(br 79
(k 0 0 0x0)
closed_0_70)
set_option maxHeartbeats 8000000 in
private theorem closed_0_72 : ClosedState 0 238 (0x100000000000000000000000001, 0x200000000000000000000000000000555400015500000000000000000000) :=
(br 102
(k 7 15 0xf52021b61b65c8c126c9a8e30948f91724d95628222422459a6a2acbd0a71b63ac7c82dd3114e2e4759ea4688889890939c7589c969196504bd1f21363e50125437c1ce9c9824887ca320e7304658db27420a7a84d8bb2725e8c30b932c638fd1c64c93d)
closed_0_71)
set_option maxHeartbeats 8000000 in
private theorem closed_0_73 : ClosedState 0 238 (0x100000000000000000000000001, 0x200000000000000000000000000000555400011500000000000000000000) :=
(br 86
(k 7 16 0xaa97a7595e4141564245c97a504df05e9be9a85c8d743438c619292dc3ac3ac67aca35c7c8758fd22c3c5152521a64c44998a15e454988cf0b229c9d1866489f05788d11e27ceb22238d010f11f266835cfd18e09d4b4f10eb33499)
closed_0_72)
set_option maxHeartbeats 8000000 in
private theorem closed_0_74 : ClosedState 0 238 (0x100000000000000000000000001, 0x200000000000000000000000000000555400011400000000000000000000) :=
(br 80
(k 7 17 0x17e758f92ac3044c9ea0c53ac82a321be1d6334609051f24a84a88718a414811ce1ce9a97a1a64e49a89317631c738f9324146758af18647464a1a18e1927ea220d71b4578c918a31c1b44189917e73a4a1d61d638cbd1ae3d439cb70df24cb50e31862cc4c8bd2223245b8b521a5689f)
closed_0_73)
set_option maxHeartbeats 8000000 in
private theorem closed_0_75 : ClosedState 0 238 (0x100000000000000000000000001, 0x200000000000000000000000000000555400010400000000000000000000) :=
(br 84
(k 6 13 0x3e89d12220c478b91420ea988cd06fa6a5344d92906790a4c88d09f17e649d6414222559352aa27c4448d166126404758b326464860883192509053d423c678b90c9166738d72023acb5)
closed_0_74)
set_option maxHeartbeats 8000000 in
private theorem closed_0_76 : ClosedState 0 238 (0x100000000000000000000000001, 0x200000000000000000000000000000555400010000000000000000000000) :=
(br 82
(k 7 19 0xe7030d2d0af1148e95d28ceb0e71e256420cdb0e72e43d4a311a15e5051d13e608758f93343d5310f12b23e45b8738bd3041ea5b8c517a3c49113e47466a121593ac6b8b321238c6d96a22a22a4e4e719a2d467a221d61e231c952324c46b9921d61ea2bc639251864a9050f5474668c906321238cb513e508534578cd3ac5b85b9b629c888cf1ae27cad0eb0cb1a631c8c90124a6088895635ca9)
closed_0_75)
set_option maxHeartbeats 8000000 in
private theorem closed_0_77 : ClosedState 0 238 (0x100000000000000000000000001, 0x200000000000000000000000000000555400000000000000000000000000) :=
(br 88
(k 7 18 0x5b8c5222719a60948ce2bc559ce8a9210448b939c7c99a2b40cd32cf51f234c9d08722a4c42884a8b9262968468b55d4324658fa40429c7c95a1564d4bf1311924d88a98a1f23246395517234c9d13e7e8558659ce4f4648cf21235ca90848bf1312bc668989127e9011ce5e82fc4e8e33f42e47c99a1c65684a97645499)
closed_0_76)
set_option maxHeartbeats 8000000 in
private theorem closed_0_78 : ClosedState 0 238 (0x40000000000000000000000001, 0x200000000000000000000000000000555500000500000000000000000000) :=
(br 78
(k 7 16 0x5c99e4a46189f1192ac444bd0fe0c330431c264a913e658831361062a4811251324686097a7385b8c117231c5993135c25224c5e9d66d8e3212060a22454568b939c26c4c8c33ac3d48292933c848e32c41b6254829d63e4c9)
(k 8 22 0x30c598d724a2e45e8ab19636c34c32cb32622b49a8c317a2e4b10c50f6474868629722b46b89a88923a314868b920ac695217232c6d8992441152ac908cf0c6588c31a63044548489a8c5132608b10288b1445311ae54834c9324a28c3f8831ae5046786796231c8110d29a304484a29962046384494e4a82c45493929c4d94d0c1254bd0cf1022a4538bd1625c8659891322e42ac9c982488454790a915631c9526a35c2ecb918a469ce0db20a444738ad17230c5f8809591264643148910212629cb30a72f44c87a8bd2545cb1a2922e44a8991292ac568b10dcd88490aa609d63e44f85f89b0d62c48084d4b8a7230c588388812565b48aa920ee2545c8c716227c5e89726ce704c982758304e719e35c759223e4c9))
set_option maxHeartbeats 8000000 in
private theorem closed_0_79 : ClosedState 0 238 (0x40000000000000000000000001, 0x200000000000000000000000000000555500000100000000000000000000) :=
(br 82
(k 5 12 0x192428bd1022444c8cb085196588659524541924651d1b62b4828c516a758f9)
closed_0_78)
set_option maxHeartbeats 8000000 in
private theorem closed_0_80 : ClosedState 0 238 (0x40000000000000000000000001, 0x200000000000000000000000000000555500000000000000000000000000) :=
(br 80
(k 7 17 0x1a62ec8c8713044289c9321724087391d2222d4628c327a0c5304ab3ac18275a021d63d44c8a723a22298a0a1ea5892d08c889162739921ea1ea9887a9624f46995a0f2224b094518e20a4646da5216635cad0b32a49e9be1b626462830cc13aca5)
closed_0_79)
set_option maxHeartbeats 8000000 in
private theorem closed_0_81 : ClosedState 0 238 (0x10000000000000000000000001, 0x200000000000000000000001000000555544502180000000000000000000) :=
(br 82
(k 6 12 0x10125a35c7e8718db2fc2bc3788f20a254c70699ce35c808df18e9a87c8d72744246b8db4340fa2bce71f22fd190bf22a4146990d16d1626f8f90f52c2444a709c9ea618a09151864249a93256929)
(k 8 18 0x479191825681865a91e1d6569c60eb3d412e5689b12a808e316e414a902dc5d15e1bc369ea1826b8fd04d94d24a3a90120a16a718992b4c712d12a1b463875a0a0af3d4928d71f47e84588f1362dc7e95a58815a808930eb2245887d3d46b8849051b65a9661ea3e4758df1521c68a8758758df2b4809625f815a788df23a588759524242b439cb112a12a548bf4042dc5f9c61d64a4a49410ad38c4a91d1fa8a91a06d1524e4718bf39c5a9050608ad11a254459ce36c6ba1245436cdf1329a8848851e21f423c950eb162548534f521238c5396a08d0d65b45f9ea6383e8892926b8c31fa488212738f916e2a44545b8811a66f95a1091f2568639820c72b4df16e4682025795a32c71884844a7223c658b139c750f516236cb50c72722a4950e72648299e12529236d051be11536c524f9162568698d733c124a88f112a4147c8b721a5f89694e17e24a2bc7e9d634ccb0639f2224658d34649d))
set_option maxHeartbeats 8000000 in
private theorem closed_0_82 : ClosedState 0 238 (0x10000000000000000000000001, 0x200000000000000000000001000000555544402180000000000000000000) :=
(br 92
(k 6 17 0x5691d3e4444758f51c6588758fa16a82838ceb1ea3a88a926264212738832922c46b99e1d6424db0e71be8c8738db1322dc6f94e0e332c1cca89612b4454950d330c32d0529431d39033d0939d29)
closed_0_81)
set_option maxHeartbeats 8000000 in
private theorem closed_0_83 : ClosedState 0 238 (0x10000000000000000000000001, 0x200000000000000000000000000000555544402180000000000000000000) :=
(br 144
(k 4 12 0x10a1d4fd1964944a8e322a34c24a7196a33c3aca5)
closed_0_82)
set_option maxHeartbeats 8000000 in
private theorem closed_0_84 : ClosedState 0 238 (0x10000000000000000000000001, 0x200000000000000000000000000000555544002180000000000000000000) :=
(br 94
(k 7 20 0x1464d87a867982146928639127c838c6b0cf1c64d88b0cf28c3d92511224c5795a37c37c7597e1d637ccb1ae07a93633cad0f12fc8291136c15a808f90b71d48689314532c24d390df19e36d592e42727a94523a2dc6ba521e2414414869f21d6404bf1964e8868cb17239ca7)
closed_0_83)
set_option maxHeartbeats 8000000 in
private theorem closed_0_85 : ClosedState 0 238 (0x10000000000000000000000001, 0x200000000000000000000000000000555540002180000000000000000000) :=
(br 98
(k 7 23 0xeb1ea2b437c8883ac8b2b43acbd162a48968c31962d4808e321a4d86fa121d634c3ac7a97aa287586d8f52324b878a5233c499521be2224352d0f21e2a288888f2a4a506188b17a6f85c4df1d6568cb1a636c9d0cb2e43c4449191f236d2112a1c62bc37cbd1961be678b34941722f4549fa3e40627e99e19e69834c3112a0fcd71665186b8f519633c6f9221522f46d88c90a39c9914e1d61d67a89317236c8891a0a53f4bf)
closed_0_84)
set_option maxHeartbeats 8000000 in
private theorem closed_0_86 : ClosedState 0 238 (0x10000000000000000000000001, 0x200000000000000000000000000000555540000180000000000000000000) :=
(br 85
(k 5 13 0x2d4629e22f48a8cf494888404eb1a631cad05f8b70e6758c719633d390cb0eb2dc678d72a4608a5)
closed_0_85)
set_option maxHeartbeats 8000000 in
private theorem closed_0_87 : ClosedState 0 238 (0x10000000000000000000000001, 0x200000000000000000000000000000555540000100000000000000000000) :=
(br 79
(k 0 0 0x0)
closed_0_86)
set_option maxHeartbeats 8000000 in
private theorem closed_0_88 : ClosedState 0 238 (0x10000000000000000000000001, 0x200000000000000000000000000000555540000000000000000000000000) :=
(br 80
(k 7 14 0x3142142f9195343d8d71021213146d9120f62f44687715a36c58889274638638c31763149e9612e44f43d8bd1765286b8bd19617e434c115a71833871a122444583a93d1126086985e8f914e2fcc111651828ccf11229c459664042b4609522c4e7)
closed_0_87)
set_option maxHeartbeats 8000000 in
private theorem closed_0_89 : ClosedState 0 238 (0x4000000000000000000000001, 0x200000000000000000000000000100555550000011400000000000000000) :=
(br 74
(k 6 11 0x8c89308893a23ca91122c41644f9212e47186f84194a2f45885b9f27585c8a50a316220ceb13e4546f98213d3e4988c317a37cd3)
(k 8 20 0x3490515a15a518b30bd21a30c348b310640833d0514a2cc619121d64541462fc890f22d4b71151d622a4e88b0bd484ad07595a4943ac85204f908c8908f12f44a54117e2949e9be2ac678569c61869c8d72a416a39c6b8f92a511035c8915a30c548bd3ac658909411ae7ea120bd1f2414f113e4541ae759152b434ccb0711a62942bc5aa2230c25230c7515a409be1c6929621292227e8f90f90821e5210ea3c417a464fd0ea5189f0f10e71d47e89f2c416e75a0a5c8788ab0f12b45c91927a0a338c5d88f0df2e43f5191a6564bd0569d62f47e89f1ea4645ca0a1862bc6993d2624351126a2128e8718d70ee31c6f9110f112634c719112b48e89f2c41c6568cb0bd1ae6f94a1211e2294df2b232c86a4a5082dc5c9c60a323a7c98e4d4598718cf29421a528b714e5087c8eb10e2ec9d025c8a959172438bb27a738cf4448484e4699e239d050e710d3ac23aaa8b51e27c9623f4c1))
set_option maxHeartbeats 8000000 in
private theorem closed_0_90 : ClosedState 0 238 (0x4000000000000000000000001, 0x200000000000000000000000000100555550000010400000000000000000) :=
(br 72
(k 6 11 0x5988497a1a65285e95227c9289c89513e5c8a09621be4145b8811662f4639d615a37c2927e88f2cc162948b91526585c9827a90d)
closed_0_89)
set_option maxHeartbeats 8000000 in
private theorem closed_0_91 : ClosedState 0 238 (0x4000000000000000000000001, 0x200000000000000000000000000100555550000000400000000000000000) :=
(br 76
(k 6 16 0x10d11d4a44754512a6188ca121869084e4bd24233cb909497a454b105094910e5f8bd172414a685fa4a1ae2ec9d27a33c8c9c60b111d1626192137c242658bf20a3f4c139c176224528b13f423a7198e34cad)
closed_0_90)
set_option maxHeartbeats 8000000 in
private theorem closed_0_92 : ClosedState 0 238 (0x4000000000000000000000001, 0x200000000000000000000000000000555550000000400000000000000000) :=
(br 128
(k 5 13 0x4749310a44426cb114a14a508418aa8a51065242a4479226f9210df264508b939c868c1)
closed_0_91)
set_option maxHeartbeats 8000000 in
private theorem closed_0_93 : ClosedState 0 238 (0x4000000000000000000000001, 0x200000000000000000000000000000555550000000000000000000000000) :=
(br 70
(k 6 14 0x2f5152dc524438a51592425098224e2148295a182888588bd0e223c909290d7294558449291c69285e9252b438c678b1304f10588a14547583c4ad196a68b91327a8db)
closed_0_92)
set_option maxHeartbeats 8000000 in
private theorem closed_0_94 : ClosedState 0 238 (0x1000000000000000000000001, 0x200000000000000000000000000040555554000000000000000000000000) :=
(br 122
(k 8 21 0xb13e4444a91112fc4f82dc6989f4147c94d2f430c5e86b96217a224b71051865491d13e4a87c92120a23c8e91113e23235c6989f2a41fc5f8bd27a9a8b12941626b89f17e4448508f0bb12a658c317a3e87c96a11e1468289323a5784f8bb2321762a44fa2212a7c9092741f229a2949a8ea698391ae2242ed5113e212414a90d31ae4e9420b5444988a11c60fa5189f0a92621f451a3a8a85e9492223e42247ca2a1e24547c96217a23c8e8e320a5488a95d11217ca106199635c698f9274ad0448369c64d4499a616a2dcbc939454254718991a62d4639964889689d15a4742bca691d2a42dc5286988f24c950f915e4744a9024f4b9)
(k 8 17 0xc70c32d433c8d11919e428db0af14e32c678bf1a636c9511118616a30d2d17a528678bf1b6202529092742f4678869862c236c8c8bd2944346d8a52bca10c312e4245089521a548284268b117a4044591a504548b521a4d4ad38c434538b727a21a26a24a808cb2748497e1862025b90d29438c9e95a1864246788c8cf4d46d9620b129a28c52a1a554619011112bc29469a4a4c829c4c8b11c64251d0db2d45686788715a6593d0658f9234388a72bc3e484a4a4a9d609297e2d4aa8951862b4e309f14e2dceb03c92123a464850db1c64d48a94234c8894a5c8146a889693208a26c3888f13a868b30b729c4f84f962056528ad3ad05))
set_option maxHeartbeats 8000000 in
private theorem closed_0_95 : ClosedState 0 238 (0x1000000000000000000000001, 0x200000000000000000000000000000555554000000000000000000000000) :=
(br 126
(k 0 0 0x0)
closed_0_94)
set_option maxHeartbeats 8000000 in
private theorem closed_0_96 : ClosedState 0 238 (0x400000000000000000000001, 0x200000000000000000000000000100555555000000000000000000000000) :=
(br 117
(k 7 16 0xcb33c4f89312a1f213e658690fd1966383e49513e4850d1c44748a94920412e4f51103e4df5d4c723a0b532a678fd4e4a10f90fd2426788a88a8e22ec7e94211d282679ea4c87e84a8b513e658e71321f4679220cb274a90639ce3e45094a2cc1fa39c991262a4ad0454a29ce444b68ab27aae8b125224c86a1221a1dc738d31f21fa39cb113e28cb9)
(k 8 23 0x7519e0e215a4585a95632c2142c8b514a21c5692512a4349138c105525190c34c4444b507ca22528e728422c2ad0511e21c6791213a5148c8a71111864d48309d2448682c2488a1274308892624a8465512b4b90244b8a3a434e30cf0f91ac3e486922284c32642ac5985c85128a28456929464254508c316a888d08993d4b13f420a2fc508508cb1364c8b53e45881626f93a6186ba62638156658c321a2645c8619626f8284f931d390c310e284538891262c4678ad11510e26c5289117227c869c61fa12c588910c74c4e71ae54830c59a3a172678d714108b1622342e4ab21a6f88a96a4a4e34b422a7c93515a2cc12a7c8e735c1ce828ad0fa2945990d2845447199690835c488951725b85c8b328c5650d09129e1e46b8a11165688e8cb17635c868569210ad4348291223a32d493f4d3))
set_option maxHeartbeats 8000000 in
private theorem closed_0_97 : ClosedState 0 238 (0x400000000000000000000001, 0x200000000000000000000000000000555555000000000000000000000000) :=
(br 128
(k 5 11 0x4542849c8b94940da225092645681a6d89490831d429cb14e44b44687117e568a913a75911)
closed_0_96)
set_option maxHeartbeats 8000000 in
private theorem closed_0_98 : ClosedState 0 238 (0x1, 0x200000000000000000000000000000555555400000000000000000000000) :=
(br 92
(k 8 19 0xa113232c4f84ca0a4044946f89f1762125893a0cb37c6b90a09d474474b113e4048294a05927a30c4c8a137c6b854905294950909be5a89e9251b637c2642c8a720235cbb2621b65a95a07c96e828fd07196e444638b11be22a5d91a24a44414e5ba023f4852721fa10d35d2510119e37c7c8bb2644348a90524a16e4c8e332c9506b9151fa588ab2324047d1111c61c66b86d96e5147e87195e568678bb1ae54837c56939232428404b71fa5094a19638c8c8a31b65a93d3ac1f22ec5788d15a6985d9d61962ecfd0ad1fa1661d46d996548234791624a4cf08f09911e888db18615e24c8c88f1366786fb2a4a87ea3a14e1faaa8b10d32545f9022424646d88112a38c658619012a46994a1364a47c8f12025a86992d0fd2a4408698df4a53927a29a56434c46a520a334c8c94e3e45f8cf284f5)
(k 8 17 0x4e84a89d166ae87a90d29c618d311a8883d49d0cb4b41ac409211c6a695126a1ea474464c7112aa9be11d3f54504e9be1a630d112a44044389350435c7e9212322953908c98e41435c991fa26c848e30f518665832c872028e95a4f4125244908814544a44344995a4950906349f9269490d4442424f5091fa4c88686390d32c4d9051f2588698f9162528568b30d34e47e9052841564850907d1092accb0e3176948ba9fa2fc6b9520479572229c8658992544e4389060ea294bc8894750d065a1a30c6f8951b12fcb10cb2924c4524b129c4745188720a2acb322a4f4549d6404b5))
set_option maxHeartbeats 8000000 in
private theorem closed_0_99 : ClosedState 0 238 (0x1, 0x200000000000000000000000000000555555000000000000000000000000) :=
(br 94
closed_0_97
closed_0_98)
set_option maxHeartbeats 8000000 in
private theorem closed_0 : ClosedState 0 238 (0x1, 0x200000000000000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
closed_0_0
(br 86
closed_0_2
(br 112
(k 7 15 0x3a45b91225a28c5da9a142a299a0a34444c9b2055a226c8cd14e19a5d9052741323a8850d92545b8d727a5483a4929453346c97a04f9966c8cd15219a364850d9264748888e913e9094a07913a668d92c429a514cd1b25a88685886790a27d4d2223a49484b4b71d22cc3a9120a32bc8693d0fe6285e93d26233c658c5152a28749292745c85c96a6085b8b11462d4dd)
(br 84
closed_0_3
(br 82
(k 8 19 0x3e46a88888092218a509be0f21fa508890cb264254bd34c22a888618e31e46b8888fd20c33d1d10e404b508e9be1f25a9012e43547e8b516112d16a2dd591aa26c870cb19e34c629221424c46a86291a2e50130411a2248c8bf424868d517a2e4e90cb1095047e9010699422044c8b33148289d1d20c22ac6f96a5d8dd1191ce304828e93442f48e90910926c182509764a4424c31291d22f49d0d513230484a5a31c6b8e33343e47485a8fd2843f5110cb3047a8418d7186424bb1a24541167e8c32825c8dd2c44f859832c6aa8a92895112344494908612d2224468d12841123a468ab20b71e441242255310b32625c8748ab1725a8dd1ce4f4d9)
(br 80
(k 8 23 0xe717e2ec33c37c8d112474718e71aa6486a8df0a7494869211a63d4d90719351ce6486aa624348084b89111212e5ac7d0da1550aca729e698fd1962424c4c530438c7e8c9242192558d30d3314928aaa02364af0d31b2254dd1091553048e9d22c62bc749450c51d2324fd0ab2523a44a9b25c82626a8cb0952e4428b71d27e90930c19230c749fa6b84b49910e4447485c9262fc1266f9861be6a87a8b93646d96a0df1a63e4870fa0fa5d8d906faaa1f49a9921be98844a32053916274a291937c3f972374739052c436c354738c91ae10a3551d2745349091d252698254e9176364948b92025786a8fd252485190849fa354b118a11a4b47e935166424c133439c64815d11192224719fa0f61944aa122925a8448f533433484a3219a748ae8d31ba514b12f43343346c86d4b42dc499122b23a4488cd11a4444c5350bb494c11ba1225e8d51c6324d1)
closed_0_9))))))
(br 116
(br 112
(k 7 14 0x314814b43c8578792f412e2f4bb18a4e8d11c6668538971aa1a25293d1b6698668d30cb1ba408ab1a23547c8e70d32843348493a5483545f9a6588b90c32720c5524378851725f82826697634c8c8bf2522d4970a090a3143b894ab21462b4b52bc9e84b9ba324c1)
(br 98
closed_0_14
(br 100
(k 8 22 0x6182dd0d11e4649512d3543d42a8690be0c14b47389b28a4484854d254254b12d414624c3d49b20a5790a0d53ac25a44911172254e50af304738fa15e394dd0acafa38c3e4828f55441f4b721a3741ca3e8dd30c911210f52dc5942d4b31c6a08c13340d51542086a9222d47a95e0be2dc7d0e54345c8dd04da5a2d45d8b7334990308dd0cd435410eb18e2c471a4a19aa885796a3946093a19a3942bd190b31864849906d0fa35c7390d4d413a8a96e50838c9096a30c254678db1f43c45d8cd19e4c8728c121a9a94a20a3d41ec718f52d43945d8b529c0ee388551ce4c866a4a15e5b45a89729a145335251ce1e25c911504bd09a9ca3acd10788a51a26592926a1ca678e30eb19a5b8758e321a3d4bd0eb2e46d8729ba10d3947596219e6084b56d1322c4788b51823549aa2a4683e90d0eb2643ac668f90cd4a49b0db1c6454b50b130c31c8ca6a344ad)
(br 96
closed_0_17
(br 110
(k 8 29 0x11d3946c8c30e51b209a588d51f44883545e9d63946c9320fa364538791225044c9721961aa2f47d1951e43946c9321ca488b92d40eb0fa514c31322e45a9b23945f8558912a2538b3202434b08388b716a5889f1aa5284f44c97a2322648e8cf116528d51361b25a8458cf0fa2645a97242833c559ca364788912a421a5c8b324a3948e9390e514e17e9c97a0d922c3e89924a3acb10d91ae548d52341862497d16a2e4ad10d26a2e4928b32224146c89f2842645985289933c234598a924c9e8d933424a758cd25a2a44f8b91b22ac334cf2023546b93a17e2dc434a718627c808d91192d43948097a05a942be9b12c430c5a8cd0f65691216a1b25e8114b126a2949894921a2f5112324a8598a913a1ca2cccf15a3545e87290d2e42a43e9623642f5050791226184e8d922481)
(br 94
(k 8 21 0x2a2354eb0354452741fcb489321a3c84e9126686686a9d61e24a87894e10d334b70d54748295e0d5334758d7202274b50793647182d45d8d55047192d0811f4788d9394334b2826a679d63343b8fa5347c8db1b20f2548e51aa9c8514e512d1363e4890e522c3547c8bb2d4c30ab2224846185f99e36419e3c91210d1e5351a2414394f90f11b22ec9508e88a808f52943ac7a8758d519e6683951d2e23aca90eb2d46b8758e519a404a52325093d05a9451aa758d91ca39cb109d2920a512a869e23e4828d51ca16e3c46d9b21b29a93d2e42e4a28f117e1b230caf21a39c6b8729424f4ad)
(br 102
(k 8 22 0x125242152394928bb0f52e4610e72746c93d1151722a4a289d11e1022e4494b293a455310811ca31d4927a8885d8cf0d321a5487d1612d4d50d316a0d92dc9ea2234833ca91252124e88515a8e89091113e17e4d84e8bf2dcb30bb13e1aa5a909037a1a24233c6c9aa2748895e5649284f4cb1aa6384f89d2e42a46389f474990e517e1d64c89f3444c43d8b90cb1ce4949d0d931c2746397e10e2dcb31aa06d2dc498bf1564cc6a9ca09f274eb23421a4d8d516a48439c9e8bb23c8e85a9252cc4a48e9a22426c8268b52fa4244a95a15e2fc599ca4483f87393112627ccb16a16e4c84c4ae8d913e8891a24a27c9896616e13a4ca3a17e688cf2447188e8d30de1f45a87291d4442ec31ccb2b22e499166344354f50991aa5689f28416a2fc850d113e6c8d30d11b25349e8e51666588e8771665d8888d92545b45d85b96634d310bf19e444908d316a5344f9421a61bc758ab1a22cc3d95a3e4a5)
closed_0_22)))))))
(br 114
(br 108
closed_0_25
(br 106
(k 8 20 0x608e14c45b8928e12845f8cf05299623c8e8df1a41ae32c638db0c74c4a124217636c2d4692c4758508a71c225480982a4835c950db2ac444609427c86b8e10e1284284bf1111f62ec5f8df20c1f4468df1112d4930bb20a2f4929c63c87584da025b42ec9513e43499035cab1b626c294a097e42826c5a8e11825f88f13e38c931011fa27ca10a68a137ca08b513e16a498994b466836ca115e9288097a5c88287916a384789510d71062444c8af1d6384930fd16a102264af16e384b9344454708fd0589262e4bf27a0d72e4638a11c620a588c111a2d5311a2434759121d636c32c5d93114a7186d8ab1765c8588bd19e404908af0bb2e475a925683e45a9564b4688931364f438ca719e0bd3345a855a822944c42795e888f10cb2b46b9520969a2498a11c60f924c5d94e2fc2243e8b517665454a6212a21c13a47491284cb1e24f4c9)
(br 94
closed_0_28
(br 100
closed_0_29
(br 92
(k 8 25 0x1be2751929a4c8638dd29439c618ea13a374d70931ba7c8428e72328089f06d20a1ae3e8db09330c4e8fd3840da374a31be5884294927a39c6d87e9621863d4e11491ea4c8499f25682b4c31b60c338430cb526439ca5165292828738e11b65886b9c64a83848c8792147390209d1ba4c8871c61d49e87389f204454b131439c6e91527a1162c4598bb18a708e3202146828638d12b52d0c30db2b46e8fd0751b66086098a988518e30651ba26c8320238426cc123216238479156146304709191fa36ce704c8dd26c588f91c29696e0c51ae9c8ab0a324a808518b71fa39ce10fd1ba4144f982508f106293138c1fce11a253413e3f4c11a25286f8499822dc558a52cc829521f23741ba429561fa8c84589d4943847a8dd232a48970dd24a39c9127a1c2508708d72c437c498e71025797e10126c4985b8d72cc415311e23e4cd)
closed_0_36)))))
(br 112
(br 104
(k 7 17 0x444568a327a17a5042ea4a8d72ac4f8a10bd2b4284429627e819e6491d172354589fa4246e9692ba54819436c8517a2ac829fa424528e705c9fa424ad4b415a698df1560ad4247e95e1a64e86a8dd2a44f8a50df324738b92d41be195550df2142b45ca0a0da374b5484628475311122224e8e30e319652898aba374cd)
(br 92
(k 8 26 0x3d46f8ad0559fa3d42b45289b182678608931ce548f925410d1126f8a95643044450d29a5d8f221c8086a94614a3d4869011aa9a832d0d0f221c808a30fa37d250d926a1b2518e32028285150d0ad1ce4a8871be0ea3c8db20a1fa5393a1d61823ac6d0eb1f4518d90eb1b24688093a6286f8bb2aa2b45190120a3652d06f92a414aa93518a18a518db2641ae2a43a9491aa38c739822426f9014741762749c8f110ea88e716e4142dc951861be28c5da523147c86d2020fd5447c9014b44146aa620af3f51d2c4156354418751864a8a30df2c46d8d70df1aa538518f13147a87ea4a1624046b94a11a274808d74b45f9421d6414dd0eb1c637c618d520a1768e86c8c520a4a901121292274809323123f46c95e5a808b224bf3f4758809b214e3146ca8a1b2314790d515a364b10df2741b22c4df1d62749523228a5645490123a508932f42ec6287b26a2046d8274df1e25e88691a504508b31ea374c9)
(br 94
(k 8 19 0x2fc6a8d31c60c92146a8972ac890c11927a89f0515411664191d0d517e2cc71a92205192021fa2424086c9925149e85d1b64b46a95a1aa162624ba8b52fc37cf527a0bf224618d5202568f92543548091923a2bc9098a0f53f46a87e893334354b115236c6486f8d52b49ea6a10e4f4558a72020934254d1aa3e47a9ba09134c7e88523a3e43e4568dd4842b4a0a5a33438c4b89113e54866a6a19a808c52dc2a45d93d15a1d63f490a6a13e4e90118a658698eb1be1f2354739222743d46e8e317e4a84e88933437c66a6a4041be9a8951ce6483a945202568c50df1924749a8b5202315250fd14e1be668f12c44f9420d92b43e8568d929c364538cd2247a88898a1d6424b4931374335010df1e2304848970c1504950cd0e63ac6994227ca5)
(br 90
(k 8 23 0x1492b228c24c6192a073a923143a97e2323554d0d323442461a5a1e23d49695a7183152507c942ac8a68bf1ce498a68df1e24a8d50f9374b107a98a254828b11863355d0a30d538c1e23748b1c6588951be5393d20209e34c4f8f914e3543f8eb28a6c87a8dd20a1ae5389f202988254c30ff1ae9890115e27c539092740c56851d15a374354870dd28c464830d54d49e856956405290499a637c24cd517e1aa474b1202364829521164249489d1fa4e46e97625a364a69050e33d4374b31b61b236ca127a528628b31ea2529a89a9221fa4e87a94a4f4c9)
closed_0_45))))
(br 110
(br 90
(k 8 22 0xc31850c2254ae8c531c4582b49b0991364888b142718a727a4042bc888a11b6868638a727a4345c8d30ad23a244459c64086685d0ea28c7c88697e186568871ea27c80966179254738cf16e17234c870c31f2254aaab24f48093a16e354889291a63e4318cf1b64f4d10d11661669a90d19a1f2464a320227ca50d31663e4419391723149e9014c4196264eb1ea2248c8e32122123ad391aa5e85290910e4744f8bd1092224c8a28a329c508c11ea33cd90fd0d11d65b8ab1ea36c3d4991090c65288497a4f46a8d92a438c7e90115d28a22c29a322b2465410cf17a27c719012646c8a90d93041fc6c8c14e43649c8511fa1b44f956354b1)
closed_0_52)
(br 108
closed_0_60
(br 106
closed_0_67
(br 104
closed_0_77
(br 102
closed_0_80
(br 100
closed_0_88
(br 98
closed_0_93
(br 96
closed_0_95
closed_0_99))))))))))))
end Case0

namespace Case1
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 1 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 1 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 1 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 1 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 1 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_1_0 : ClosedState 1 238 (0x800000002000000000000000000002, 0x10000000000000000000000000000002a000000000000000000000000000) :=
(br 91
(k 6 17 0x4988d8e52cc688991923a4304a18a12166c852cd11ba384528cf11a3a46c9762865f8639ce18e5e88d8a19b22eca708d20e1b2578bf274244749031f6518d7)
(k 8 20 0x384838cb0b62266782264c98217e45a0617e44c418931722365988b3dc6b8648919ca3cc6c92e13e1ee658ff1aa35c858cf52c33c21c7d9b22fc59c679ee35c9d06b99e20e265232ee1233dcc51fe5a83951b0921cc408e9126364374a3a861ae2fd2b0bf12a4ac6ba16384c70e917a42c28e4c98e3dc57c3a89918a275130e924c6c95e0c114e25c7b9f618e3e92712218a52842cc11ee364af1fe35cbb07490731c3949d0c72bc32d2730c1824f8a18a53a421c6ba9651c648158932ec32c7485e93e26caf13b17650c93a9e0d728e4393b29626d2b1863941ae4f87313630ca734c24e2f4d32162c406b17d1b1a6a18699262cc619ce05d98e3650b0d146c3447f8c34ac1ee578cb2065c86192349c31c6ca3e21635d170b918e45cbf19e41c64c619ce1174ac7289134ca3))
set_option maxHeartbeats 8000000 in
private theorem closed_1_1 : ClosedState 1 238 (0x800000002000000000000000000002, 0x100000000000000000000000000000028000000000000000000000000000) :=
(br 109
(k 5 11 0x26e8d8629761a65787d92e1a6a586993a18a2e4a30c532c5f8d7)
closed_1_0)
set_option maxHeartbeats 8000000 in
private theorem closed_1_2 : ClosedState 1 238 (0x800000002000000000000000000002, 0x100000000000000000000000000000020000000000000000000000000000) :=
(br 111
(k 5 11 0x10351c205230b11b2a18618d51f4748db1761b63a5370e51ae47c819074ec2f4b7)
closed_1_1)
set_option maxHeartbeats 8000000 in
private theorem closed_1_3 : ClosedState 1 238 (0x800000000000000000000000000002, 0x1000000000000000000000000000000aa80228aa00000000000000000000) :=
(br 105
(k 8 20 0x8b98254caf90f0cd17e528ff27c4ec304832cc2546789791b21e4f8bf1ec43c3344a9661422cc6797e3f818a8d9664384c88926e29e3fc9531c19221c7f8c746c7486391b1222952f0bd49c3a52b26c19e31ce903b1362c48b95a0a517e568f64986391b1122b43d9170ad9221fc9f0b518e1fc93166658e501b8490e245c9994224421c2f4832966084d9d216624c5e848a2e3a4cb1ee4b8629271422b43f8cf17e1963d82b527136638658cf2b64cc798c725c4bcb31fe3dc879160dd19e54cb516647c8789502d89b19cad2263948f)
(k 8 19 0x4fc4789f19e46c6c8b506c99e2f49592310a23c7b0e90c91ee6084bc6799243c4f8e926e48c44c7092e2fcd909192e43c7fa3e1d21d241c8da06334a12cc142878dd1ee33c638d117e41827d2318a49c13e33c9d8ff40cab97e0bf17225c9b9b23dc878ff2cc214c71a2458708878e117a3147f96617721cab90f1ba3847497e1b258870815a818ce3dcb309721e5f99242c1fe6a8e919a49cc724c1f64ec671161aa384c11ee37447c9b84b87f4bc7b99e050a06838e92fc41c608e50dd20e568832162fc7098e11b2cc6399a2c45a9360638d9274608f721c20c9d8f718e16b284978f32561723a5372d48b1031060d240ca51123cc52c8da460bf2b452a9e18e52c8b8f32d42e493a3e1ca48ca125c1722c51b12231c5f83a48724693936067a4e2f9670e52965088190748c10e818e510617233d270e52848b1fc24625c9d8fb0ac8f02e46b1626093e06f1827d83a52325c509661ee1a2638fb24ccb))
set_option maxHeartbeats 8000000 in
private theorem closed_1_4 : ClosedState 1 238 (0x800000000000000000000000000002, 0x1000000000000000000000000000000aa00228aa00000000000000000000) :=
(br 107
(k 6 13 0x226314588f709b17a51c4189326e6387b95718e20c970f71a69f8638971363852719a2961ee244970e9274879660cb2b47d90f09f19e9386998a42c8b)
closed_1_3)
set_option maxHeartbeats 8000000 in
private theorem closed_1_5 : ClosedState 1 238 (0x800000000000000000000000000002, 0x1000000000000000000000000000000a200228aa00000000000000000000) :=
(br 111
(k 6 14 0x18a25c508979172cc142598728bf25c4788734c40c6593e44c4ec4ec6b8bf22e3d8568c517e698cb24c2d42cd5317e51c31d2f26c52c3249b20c12650c5997e52c9b93b10635c4dc958e534c8784f936458f3)
closed_1_4)
set_option maxHeartbeats 8000000 in
private theorem closed_1_6 : ClosedState 1 238 (0x800000000000000000000000000002, 0x1000000000000000000000000000000a000228aa00000000000000000000) :=
(br 109
(k 6 15 0x1664ccd30b343c91834cb32962e4658bf2847086f90f0bf34d4f0d31aa4d82fc659be4fc13e598c543c2fd330a9136698fb25c284838cf19a27c6593f0d32765989b14a48c3051f1f6438d7)
closed_1_5)
set_option maxHeartbeats 8000000 in
private theorem closed_1_7 : ClosedState 1 238 (0x800000000000000000000000000002, 0x10000000000000000000000000000002000228aa00000000000000000000) :=
(br 115
(k 6 14 0x196478c106095a32c4f93325cd319a0cb0cf4bc9b9a643c9b17e1a624434d371a24ac9998e04b8a92b4659a62fcb30d10c720c2fca91b61964bcd30d32cc6791618e34c6d86da66344598c91ae33493)
closed_1_6)
set_option maxHeartbeats 8000000 in
private theorem closed_1_8 : ClosedState 1 238 (0x800000000000000000000000000002, 0x10000000000000000000000000000002000028aa00000000000000000000) :=
(br 97
(k 7 18 0xe908b2d55704d8839166f9421be2847997a1ca1922fc4d85ca666f8d51f63d855c5f2761fe459621ee1ca2d4ad8cf1724884592720e4e9960a11064ad330d1162ab86f92b22c196728df1fc4ac648e12d437c9d88347c2c4c71fe49832ce510731ca50958b92262145a9be1d256c688fb31c8f06a9be6d8549ce0509be3546713a394858e733408f1ec4589b2b47487488f14a51d3b074a76488638e92c48995719a1d233cbf1b637cd3)
closed_1_7)
set_option maxHeartbeats 8000000 in
private theorem closed_1_9 : ClosedState 1 238 (0x800000000000000000000000000002, 0x10000000000000000000000000000002000008aa00000000000000000000) :=
(br 93
(k 8 27 0x9f16623c6788ba6e17e23c678a525edd849ca52be1d827c939d24bc3d8878b33046f0d92761ec1dc67a5e3144f0b33942263985f9271c2314a521e1663147d24c3cc14240cad18a528c90568c927646cd322e3e869a960c52766099a4b8608cf1661662fc6794a19e5a85291719e3846094b19a49c9705f99e3ec8b9ee0d819e2fca54ec1e69b8bf1f645d5f0678f34dc62927244cb1a21962b4196378bf2cc8d90b11e2164b8669131ec3eccf20c14a5689313e0ce59874a3629e4dccf09726e1ee6783642c32c568c920c9b12719a33c7090b10b26cc708d13e33c33c831a231c950d317e126898b50e153c6793a12a2442446995a5882c4931a668cc98cf16650cd71ba14a0774dd1713e51c1a650933162978c71d20c9122508a928e2c44f8f66f86584f92b22e43cc11fe33ce702d4d31063eccf0b11d226ca527e1ae37c478f639c7f9860fa43c5f8a78bf4dc618598f31a62fc971ce35cdb)
closed_1_8)
set_option maxHeartbeats 8000000 in
private theorem closed_1_10 : ClosedState 1 238 (0x220000000000000000000000000002, 0x100000000000000000000000000000800002020080000000000000000000) :=
(br 93
(k 5 11 0x35cd90d728435c790df2bc9f91f11716e2f46f9461ae3145e93625c2f4c7)
(k 8 22 0x9f86f2de2146f8cf11a35c5f8a506b8f63646594e14b1a632c5f8de57844cb71a22bc6f8a71ae314679360cf46c6b8568b514e2bcb71be47c37cc70ad32c9302c4a71a6339630962b44bc5395e31c1966797e35c8b0d31820474dc6794718e578639171a63048b1ae1ae538bf1964186b8c90509ae2065ba5e16e29cbf0d72bcab0bf16a24e1d4a399e1a68b84589b35c2d46894e17a4acdf1960df66cb70bd17e2b46f8b516e5594616e51c418d70b528c3248197e172578518c52ac6f90b25c1c25f8a30c72b46b86789315a9583887d17e898568c716235d1723c304859230bf4bc2b45c8d122e26d1f0d724c2fc539560d935c518bf2365b856885a6e18e8f95e1ae40c5b84f17e489131fc1ae15a5b8c118e4985b9961ae31d3b19e1522846b8c922e19656a8e37c2fc0fe6391b26628d3b1871426788508b1824a8c547c4dc638ad1c212a5e95e1ae2fc4a8bd40c3248194b15222e9d8e12ac87))
set_option maxHeartbeats 8000000 in
private theorem closed_1_11 : ClosedState 1 238 (0x220000000000000000000000000002, 0x100000000000000000000000000000800000020080000000000000000000) :=
(br 97
(k 5 10 0x4886f8cf22e588bb0b518a548c721615231ca50a50fa45c8b)
closed_1_10)
set_option maxHeartbeats 8000000 in
private theorem closed_1_12 : ClosedState 1 238 (0x220000000000000000000000000002, 0x100000000000000000000000000000800000020000000000000000000000) :=
(br 79
(k 6 15 0x4a8a39968f8bf14e23e818fb08598e17a32caf15635c5f8df1c2978658ad1be5886c96e27e2dc6b8df4cc31c6f9760bd51c5b9671ae2ac539720b74fcc3)
closed_1_11)
set_option maxHeartbeats 8000000 in
private theorem closed_1_13 : ClosedState 1 238 (0x220000000000000000000000000002, 0x100000000000000000000000000000800000000000000000000000000000) :=
(br 89
(k 5 14 0xb51032164888d18a47c6b89d8c52c43054711716e5182dca31ae4d86b9562ec2c49f)
closed_1_12)
set_option maxHeartbeats 8000000 in
private theorem closed_1_14 : ClosedState 1 238 (0x200800000000000000000000000002, 0x100000000000000000000000000000820000000000000000000000000000) :=
(br 79
(k 7 18 0x44c951e636cb719628c678c70e71925f82555713641c4e9621628186793f0d92dc3797215e32c58a5e045b062449d19e226958c71b693834d930be2dc365271be5982bc9d19e5588d8652be65c3a94f1d22e61f52716248ca7)
(k 8 23 0x33d571ce2942dcc519c17c67ac61ce2d42dc5a88f206678898d945c4bc9312e16a13662a7e0c126e6798f2be1ce9f94e2fc838df03b14e2dc1e8a18b718ab193f2ed5b12b17615ea18b71be2262dc6a98a1464fc748d917645ca70b12fd47015e3da46334b70bb2644d85794e324db0891622742c4e70fe36c5d8a792a1ce28c9394221c43ca71be1222743f94f1965b8448cb24cb30578cb33c7385f9b214a39c298872062dc28c933142dcad16a41c21c5b89314a5989f93736c8791609517ea18cf0de2d46f87394745c5386d8e721e41c7989d22e458498db1ce599061172c44685ca6e20e3d8db0cb24c4b88b89314a254978db22c438509766382bca58a313629c469621624994316e2cc458e734c44c3245a8db31c1cead8c728e8b85a92333c1026290728637c5c97624e48ca70932ccab))
set_option maxHeartbeats 8000000 in
private theorem closed_1_15 : ClosedState 1 238 (0x200200000000000000000000000002, 0x100000000000000000000000000000820800000000000000000000000000) :=
(br 83
(k 6 17 0x608e933c2fcc70e725439c8b1b618a688679c215e39cb90bf19e548688d51524789b9072dc2bc7392b1b6598cb0951524ac9f09f1ce36cab)
(k 8 23 0x6da762f44c8508bd20c8b9071ce0bf36c6284c8a547c3148303545f8ce3f8a39061ec2b98e344af0db1922fc8f8839133146887f25c304cf03f8cf47c344738db19e3fc8317e41c7d9461aa25c7399628e3a4648cf17e36cb70fb0d51c25e92b0e716e31c58996498628c70be3549186a96219e5f82c4a332c33ce126617e32cb722c15a6a88113244cab05b8b91d45f8db14f17e8586d9262a42a4cf23c0be1d47f2a61ba6d86d9161823a4cf0db24c3552b11b12e41c6e8af18e8b8bd8c71b6559360e11a28f8cf0cf46c8987f91f19e998bf0bd1c23a467a5617a324958e12bc618648db2dc9f0e113e3048384495218e26d170bf15e27d2b0e11ce678628d516e2a4528e722c354ab21c2f428e5e8c721616e528d52263f86d9621ce41c588db13e4486e89f26c31c6895614611ca98ff314b3))
set_option maxHeartbeats 8000000 in
private theorem closed_1_16 : ClosedState 1 238 (0x200080000000000000000000000002, 0x100000000000000000000000000000820a00082020000000000000000000) :=
(br 71
(k 6 13 0x2d49d8a30738cb27c4c8db2e41ce4594a4cc39cab8b510e1d252a560f24fcbb085a7e2d4588db14a5f86f8a538437d17)
(k 8 20 0x2fc659470bf162739370cb1161722a4e90a51ce48d2b0fb1ce1c25fa8e43c364db29c26e43c7397e3f8bb0f30f32168f85f8c31ce2eccb25c1ce30c938d137c2f45889513a43ce909724e284cb0b11867d90614717a5f83ec4b0ce5890f0bf1864185e8b117e3346897636c7b0bf0ea1828f86f90620429d2b0a71be6585d8792fe2d44092b2a42fce10cb30c9f11b1431762c4cb0cb31240ca713330c32cf30938c31f6658a71d2418890b51864cd3b059186738748a136c8705e97239c9d8d10e929c7d98e04f9be32d231d211a608468fb4ec858538b910627c8597a4fc13e9193b1a24b8d90fb2169b95e23637c37d4745c2546288191f1ce538a397f2ce5f88b90b17e418748a72c42fc8b94a16249c618e732c3146886f0cb57c528e72bca3117142236708a51ce11f1f66f9063cc30c5a8e732c93))
set_option maxHeartbeats 8000000 in
private theorem closed_1_17 : ClosedState 1 238 (0x200080000000000000000000000002, 0x100000000000000000000000000000820a00002020000000000000000000) :=
(br 91
(k 5 9 0x176a984a92721e5f93706c8932246d94e1ec2fc938c50f64794f)
closed_1_16)
set_option maxHeartbeats 8000000 in
private theorem closed_1_18 : ClosedState 1 238 (0x200080000000000000000000000002, 0x100000000000000000000000000000820a00002000000000000000000000) :=
(br 77
(k 6 16 0x2955746c39cb909f9d246c4dc991725e8748a32ec17e608a310c14e8f8e74ac2747392312e658264bd16227c7b1be1be2748f8972bc43c408fb1be294b70578b91e4959530af23e5198a1b62e4c7)
closed_1_17)
set_option maxHeartbeats 8000000 in
private theorem closed_1_19 : ClosedState 1 238 (0x200080000000000000000000000002, 0x100000000000000000000000000000820a00000000000000000000000000) :=
(br 85
(k 5 9 0xe737c7d85192717636c8f18a12a43c53c7d93e36ca70951f616e3ed571ce5f86889f18e36c9b)
closed_1_18)
set_option maxHeartbeats 8000000 in
private theorem closed_1_20 : ClosedState 1 238 (0x200020000000000000000000000002, 0x100000000000000000000000000000820a80000200000000000000000000) :=
(br 87
(k 5 11 0x7f1764ac9788392f31c458264b11d22dc2e47998e41c952061fe31cb31861863a4a7)
(k 8 20 0x1593a3f85f9060b717651d0323e4382a42b16a4ac438e723c63816e6c91f162256638589ce06821c47a56284df1e64584086f8e72a421c7f30c24e35473a7e0cd0348b0bb37cb304593a2fc63831c0d4bc898364b719239cb925616239c63a660fa1fc998fb2ec44c998bb37c21cc313f11631c99a3e0e71be2dc9d2cc9f039c618e1166068df1524585523e1fc0acbb25c23c56827c7d9aa39ca913f1163346e97a49c2964e88b19a47cb30b511e43c6e96208f2dc3795f1c25d85a8bd12a39c5d9be1623fc458cd0a927c979860bd16249c8b31c9309f0bd16627c951be09f17e3f8c31be4385f96a8d83853f08b3547388196f13e2cccd09993e374bd04f9ce3748f9821ce3544b90f24c3547390f0e72352b0e112639c5e9be21e9382d48b31ca71271aa09d1b42188b1768183a4d915a2ec811072062ec9f09f24c27c39cb124e538568b920e5e82fc9788722cc70a73049b))
set_option maxHeartbeats 8000000 in
private theorem closed_1_21 : ClosedState 1 238 (0x200020000000000000000000000002, 0x100000000000000000000000000000820a80000000000000000000000000) :=
(br 81
(k 5 14 0xc91c239c329672064ac3348f8951f6538498ad19239d2720e13e6185a8e748c51c839032bc39c97)
closed_1_20)
set_option maxHeartbeats 8000000 in
private theorem closed_1_22 : ClosedState 1 238 (0x200000000000000000000000000002, 0x100000000000000000000000000000820aa808888000a000000000000000) :=
(br 97
(k 7 13 0x8189390718a1b239c451ac45c5f8df25639d5b1030e92043346a8dd1ce21c6b2cc2764788522e8585f8d110e3344b8df1fe6d820cbf18a39c9b9430df4ac2fc6f8912cc37c5f9561be4b95216223c25c6f9024cc858fb2ec20e4b85988123c354df13739c93)
(k 8 17 0x37ce70bd1b20e65fc8585e96a419330b115a2d4739161ce9d97e0a146c748a510739c2445f8e91b66f96623e3347f87d8892540e6588a922c192569b21f640c739661ce37cdb0cd354871030c91f63cc4dd0b1525f8748df2cc40cc50bf1a27388591741c8f11f0b52263146686a91e1aa6f8838c911e73966498314952263a48588ba1e1a25f87f8cd1a26d92e12e37412a4dc791163a4708ff37c37cdb0bd2263ecbf06da1643c648931be2fce720e5186f87d88f11a10b47c599be3386f8db49c37d0709997e5ec498d907d9b29790721c19a3fc9320642c971ce0c921e498498e734425c73a3e17e39cd91b64d81e68389b15a3248721e21e73864a4e15a3549745c324838bf1c21ce6886a98a5184b9031be5c9560b1a066a88197e0cd40c62856a3e4388b8bf11f07e50c8594f0dec982350721636d6321e4b8ff08727e33458c970de2fce70d52161328f95b1b620e2fcad8b31b61e91337cbb))
set_option maxHeartbeats 8000000 in
private theorem closed_1_23 : ClosedState 1 238 (0x200000000000000000000000000002, 0x100000000000000000000000000000820aa8088880002000000000000000) :=
(br 63
(k 7 14 0x26c608cd09309326e45cff1a21b2479661163746a8d11b66f86e8df1aa1be43c870dd45c2f4548c51b6739560db47c568739564ac7487490e08759c73a0614742d0f2fc43c42c598cd17e9b8e70e737c43c7f98a21cc312e11a2e46a9930d12fc354e71ba5d913)
closed_1_22)
set_option maxHeartbeats 8000000 in
private theorem closed_1_24 : ClosedState 1 238 (0x200000000000000000000000000002, 0x100000000000000000000000000000820aa8088880000000000000000000) :=
(br 61
(k 6 10 0x8f92b58c45839cad16247c42c6f9466d85e8e718a4fc6f9561421561ad0b06b2568f88587f16254cdb2fc24c3589588320e548499031fcc30738d519a4b87f0c523c39cbf1be3fcbb)
closed_1_23)
set_option maxHeartbeats 8000000 in
private theorem closed_1_25 : ClosedState 1 238 (0x200000000000000000000000000002, 0x100000000000000000000000000000820aa8088800000000000000000000) :=
(br 79
(k 7 19 0x2b4cd09796a3243787d1363a43a4d12fc2e620d1f0d92fc47c6c95716a4d8c91b65585f9ce3540db2fd2f20e54839cbf13644c5a91f20e6086a8e737c2ac7f9c213f1a22fce90cd1362d4649aa24e3eca310f10e3cc6d85ea0e2fcc11be598838b30370de4d93f2160bd57c378fe4cc7d8df2ec2068386914f2ccad88197e3ecc3)
closed_1_24)
set_option maxHeartbeats 8000000 in
private theorem closed_1_26 : ClosedState 1 238 (0x200000000000000000000000000002, 0x100000000000000000000000000000820aa8088000000000000000000000) :=
(br 83
(k 8 20 0xfb1071d21d2688bf17617e4c93304ea0e46c6e83850727c428c52cd1f06e88d13274a060cd27c3c8951762fce70c30e141c738558d147c304cd18a498b190b1163043cc3348b2cc5fa6e17a3647d8609171aa558e70cd1ba344629764d8344bf1662ec748ff37c2a44286a8c52cc708c31be17a30cbf2069583449f1621be5f8818ff3a45590f2d42ec628d90bd4cc3cc5887523e4f88b10b1761d24f9565c840cbf1ce37411674a3e1765584e9662c4918c336c1a2374bd12619a738b120e30c3447392336ca3)
closed_1_25)
set_option maxHeartbeats 8000000 in
private theorem closed_1_27 : ClosedState 1 238 (0x200000000000000000000000000002, 0x100000000000000000000000000000820aa8080000000000000000000000) :=
(br 87
(k 8 20 0x3245e8459aa17636c959ce0f63449589b1bc44c2f4ff20e20e7389b09523e20c618f369c29c739071a237c4b11c2ae294d11ba20e2948f8df1ba5988384c9a24a85e90b22c5d0dd1ce2cc898899373448908b28e3a428e44c6a9e68f91a0dd2f45985e98a3442f53707f97a30cbf1ce2168990728c08a6d89d0fe2ec354314a513668895062abe1ba41c83146106528bf2f52f0df18a44c36c628671925e8dd0db0ae45c8b48c24c46c8b1761ba598bf1867d836c5fa8e1fc5986d97614a2fc4c9a29d829c5f87d1fe2e48b97a17e2ec899661d2a390b0d122653cdb0c91a2314919ce4b81b63e9632ae8f88b9260db11a8f94317e4a8a58db2ec2548b93a18a47c9f8951726895613f25e899071862263fcbd0752ec3748f8e94ac1ce41c9b0fa30c6d8dd1be598619f64f903)
closed_1_26)
set_option maxHeartbeats 8000000 in
private theorem closed_1_28 : ClosedState 1 238 (0x80002000000000000000000000002, 0x100000000000000000000000000000a02a00000200800000000000000000) :=
(br 91
(k 6 14 0xf718218e2fc6f85b55c3dc638fe1ee3988b137256284bb0f710254c7187d1821ca4ca7e18e668289431c2578639971164b8f3)
(k 8 20 0xb61621ec4d9be0b137c850df0df50c588c91fc37c2d8cb2563253308b9be4cc8b12f1be22caf11f1fe4ac548df0e544cc11e61ee46c46c8b0f712a5786589510e549561371164189d0af2c4649c623e1bc59822d2b166568af1f644c23e958e31f69f85891b2ac21c44a664dc37c9b31c1be5788b04084937c5788b4fc3a4898e131d4f0af8ad15274817c4a9232c4df0e346d3b0c113319626d4316231c31cc90c71624685389b2f471a1e11f1821dc46860a5638d470de182448c514a0fb64c71a4618a43ca70e926c7f86f8a726e116638e34ecbb0df1ca2f43dc2a45387613d7b07b8c23b8729161966683ece521e1e51708722e598659923a4274e309d1ca47c458dd22e5d8668e915244c5d98e4b86f8812a62b4728668871162c4a91c61ee08e50c872be8d8548c721e6484b9c21be334c50df2fc3fc7d89b2ec93))
set_option maxHeartbeats 8000000 in
private theorem closed_1_29 : ClosedState 1 238 (0x80002000000000000000000000002, 0x100000000000000000000000000000a02a00000200000000000000000000) :=
(br 71
(k 5 8 0x5f1164ec749be33421e5893b1c615e89850912384c7)
closed_1_28)
set_option maxHeartbeats 8000000 in
private theorem closed_1_30 : ClosedState 1 238 (0x80002000000000000000000000002, 0x100000000000000000000000000000a02a00000000000000000000000000) :=
(br 81
(k 5 12 0x3fc4998e3dc7d86397a1f64e8cf08d14e2f49997609b1f6638e52dc33caf0bb0fe33cab)
closed_1_29)
set_option maxHeartbeats 8000000 in
private theorem closed_1_31 : ClosedState 1 238 (0x80000000000000000000000000002, 0x100000000000000000000000000000a02a022aaa00000000000000000000) :=
(br 79
(k 6 14 0x17e7481c249c5f1165f91f46c6587b8498e11e660a6e0cb22646c5e90b43c7b8bf2e41c242c5a8c931c22e658cf334b101f4a199a44c63996548548fb24e3a4df11317a2a4e3)
(k 8 17 0x1f63a46884cc5f0df1ee4d8688589523148f09b9ca45c9f8f612350c898b11fc1ee3043f8b117c8732c32c6f8fb16a43c1fce933c19c22e9593b19241843856a9e2a49b9961961ee5291f26c7d98e0bf3ec608b18ad0c510e354b11173047d8589071c2449960fb32c68a6605688d4ac478cf1f66390f3cc8b0b51be162608334b122c12a3f86f11e384568df1d2998a511b1be1be1bc8b31437c7b9472fc21e234b111e44c5f89b08f2265298e1d218e528e133c930991d23244cc87899226628951ee11345c5496a34444c1965c8bd37c508f710b2d4cf08322624c7987d8cb2a4c725c45c08714a979162fccb22625c2943d86286f11a52c870a522c1eca90998ce22c8f08b8b54bc6593626e3cc930a918a4b8fb31ce3))
set_option maxHeartbeats 8000000 in
private theorem closed_1_32 : ClosedState 1 238 (0x80000000000000000000000000002, 0x100000000000000000000000000000a02a022aa800000000000000000000) :=
(br 81
(k 7 14 0x8d8c90659523ec930bf152224938cb19a6882a48b19a4f83350b1123f82fcc125e48d3f0490cb22c37d3b3dc1ee4fcdf136304648e91a28f83e86117a274648304a91363ecc71fe71842cc91c63a45f85a88b1d22fca10b532ccf)
closed_1_31)
set_option maxHeartbeats 8000000 in
private theorem closed_1_33 : ClosedState 1 238 (0x80000000000000000000000000002, 0x100000000000000000000000000000a02a022aa000000000000000000000) :=
(br 83
(k 7 18 0x9982fcdf1ca18a418933ec1c22fca90dd47c679460f732c5e8d519e4486f936182354658bf19e6883dcd121e31437cfb4ec24c4b8a323e11f46c4489729e7290f1366486f89f19242c6689b48c44c5f9173cc22632d1b0cb37c1fd1719e5286f8708d139432d0f15a47832c791ca3846f86591746c21c5e8fb4cd2b12b196284e3)
closed_1_32)
set_option maxHeartbeats 8000000 in
private theorem closed_1_34 : ClosedState 1 238 (0x80000000000000000000000000002, 0x100000000000000000000000000000a02a022a8000000000000000000000) :=
(br 85
(k 8 17 0x1271fccd1268583444dab62369b88d1f6638838bf0c717e3f9161271be31c7f2f4384d18c71162a4e50c716a43c6886fa0e0498be298871aa658668831aa4d8638df28432c4a8d1264b108785498e3052b06e9a232c7f1ee4f831cbf1522f46a85a93b136958a5093a663cccb0669622fc528cb24c06a27c8599a4ca2e12718e3944da561a2508931f6678638cb17a11f1fc5f90f18e688cf28c37c4b8588cb1a225c344658df305630fb1be344931e6538e3)
closed_1_33)
set_option maxHeartbeats 8000000 in
private theorem closed_1_35 : ClosedState 1 238 (0x80000000000000000000000000002, 0x100000000000000000000000000000a02a022a0000000000000000000000) :=
(br 87
(k 7 16 0x1aa858e910b17e4a87489b1a2638439171d2998334e926e4585f8d13ec41c6f8669d251c8593e1f69182a474a2642c9b9430932862944f9f68d874843cc90f45286497b1fc569070d13845c85398251842c639261363fc608c72c43445f92a0951a25893e3dc43c4f8e518e2c45f8fe14a6285199e5585684dc3e94f244388b588f1122948b26626c7d98e2ac539231fe718608e91362362a45c8d138423d430e92168386491a38c97)
closed_1_34)
set_option maxHeartbeats 8000000 in
private theorem closed_1_36 : ClosedState 1 238 (0x80000000000000000000000000002, 0x100000000000000000000000000000a02a02280000000000000000000000) :=
(br 89
(k 8 21 0x12651c4687310b26c37c31d2f4fc3247d8d109b1f642cf70c519633cdf2443a4658df0df18a58aae0fb4bc6f8992163a4192264ad8be65a4e1ca18a26c2896242c5a849c7d98e7486290725e3dc5a9964584e8df1162c4709ba21624431c6f885122959431963ccab10b20e31c31c5a8c510e2f832ce522d3306e8fb1a26386796a2a53b06f8fb1ba4990723e296324c50cb1c27b90b25c1a233c8b86717c9d843a6691845c3cd5b1422a47d98e7182355314f20e4e88723e1c2324689ee081142648cb1d2678e328c45c24c8b8cf192a589b064936a18898532864cc359231ec33c8b8d522c8595e1be4f847c649ca51c3952b1d227c3dcab22e38ca7)
closed_1_35)
set_option maxHeartbeats 8000000 in
private theorem closed_1_37 : ClosedState 1 238 (0x20200000000000000000000000002, 0x100000000000000000000000000000a80080000000000000000000000000) :=
(br 87
(k 6 12 0x87354709272763441472dcd716a958838b524c20c3a87f1461a4a589717e52851cd11fe2a46f93e1ae3449b92720e558d9)
(k 8 23 0x42c3785b90b1fe3142844c9be3b85d8f614a29c5c8c916e0ea52cb30ff2ec970b1a9626e37ca79032fc648fe1fe45c4dc538b71fc6f8bf20c25c648d91aa0c12464b8bb20e2ccc50b327625cdd28e20e6f85d8bf384870ff10e29d3304696e37cd705a9fe314838589be2b62dcbf1ae1aa44c7f28c50cad94f1c22864cc870c51fe354b914b294314b10df3448b1ee22645c958bb1ae1aaa78ff08b256314a31ee55837c6e9661ba5d8d70ff2dc5f91311317e938e523c1fe5b8ab1620e129c5b88f1aa9385a8bf2569b85f9ae12a28c9585f90e35cc51ca49846d371c244c418672ce28c6b8e531c3743fcb51821ba4a8599270ff4dc49a2e1ba5c8479921ae558f726c1c242ca512a1fea18c50b721637cb10a514e2ec639922163246f85f9ba518958d71be3fca7956137226628ff1c231c6b9523dc9f))
set_option maxHeartbeats 8000000 in
private theorem closed_1_38 : ClosedState 1 238 (0x20200000000000000000000000002, 0x100000000000000000000000000000a80000000000000000000000000000) :=
(br 103
(k 5 8 0x1829d84f92b55c4989d89310a3748711b20e44c9b13b162578df)
closed_1_37)
set_option maxHeartbeats 8000000 in
private theorem closed_1_39 : ClosedState 1 238 (0x20008000000000000000000000002, 0x100000000000000000000000000000a802a0000000000000000000000000) :=
(br 69
(k 6 14 0x5e86d96a1b64b85e97e17a4188f9ae1663a46b94e23e4782fcbd2b449d0b1460ad2d427c8324613e47c9191a2fc6d95e23e5d8e1)
(k 8 21 0x2ec7b891074a465a84b8bf0568c63445994249d370e925e2a468a260a12e43e8d725e1ec1fc4b87b2948d04cc8b9829b8e909150c55c4c8f62ec8708990e2fc5da3e24e48c47d4f12344cb70244688bb25c8517a1bc37c9b8bd4ec898648bd23cc30d717e25c688bb11f44c2f4c327c0f7236529230e2508970ad44c21c978e51865b84ba2e12e44c6197625e324b514e4d85393f0d725c618bf36c0fe274c311a47c8b85c9131d2978618d722e478df0c30c34cc4b8608df26c870bd27c6d849ca918627c4d8972dc830d10d927c6d8728bf4dc3953b11347c57c2d8832dca31f61820bf15a60a6e29e54cb717a182285330b728c6d8e114f27c8184f8b726caf0d91be274304a50891b65a8648d734437cc306d96a3dc5289d2bc2845f97a11b2944d8d724e8b811d4b15e61c4b88d2dc93))
set_option maxHeartbeats 8000000 in
private theorem closed_1_40 : ClosedState 1 238 (0x20000000000000000000000000002, 0x100000000000000000000000000000a802a80082a00a8000000000000000) :=
(br 69
(k 7 14 0xbf18a56822e498d92fc53a361762ac919aa3fc1265f8971031aa558ff37c1be5385a91e68851cdf05e9be7282cc9352c37c6e9761be4790b30c3048b88f3a446c5f8ff1866d8394ab11f2965686194a29c2f44b94b2063445d9663a4d7)
(k 8 16 0x6f8671ee3fca786f8e52f4818708bf09126e1b50312b1d235cdf1dc2842fd03040cb71ed570f74cc4dc5f92346c1722fc6b8f66f8395572766194e18237c838e50a738408248c7b14e618ff0ad1be2f429c6f17e6b8912ec35c9989d9be0488ce6f8a58d740c55ca19ee3b87b86729c1bc7d8bf1fe244bb2cc1074eca79ee11a2fc7d85ba968183d8a70fa56c40d430471ca48d3b37cab0db1fe1d25f8bb04e9823dcc30c3192295170c11ee2fcb91032ac13a818fb1ba2e46196e0db2fc378dd2fe354a79662066b8618a714a3a47f8ab16e40c6b8bf37c8592e05b9ae15a41c9114a3fcd90bf16e2d4648c33dc16a5f8b70bf16a708a50bf29c619821a23dc7f8d51072d45e82fd632943dc8f9863a4df24c3ec3fd271761b24fcd10729ba5e82d45ba963ecbf05f93aaf83ecbb0d92dc859ae0b728e2fcff1ae628729920bd1763a4df30c8f))
set_option maxHeartbeats 8000000 in
private theorem closed_1_41 : ClosedState 1 238 (0x20000000000000000000000000002, 0x100000000000000000000000000000a802a80082a0028000000000000000) :=
(br 67
(k 7 15 0x17a314598bf0ab18a2dc5c8d716630cf705597a5d8378bf29e2ec971f61c21c25d88d12e17a5f85f8d728416e568a11ca559b220616e468bf1ae0be7b85d91e6d82dc4b8db16629ce53fc3946a93b0e50ca6185e850a0e559231fe3a4df)
closed_1_40)
set_option maxHeartbeats 8000000 in
private theorem closed_1_42 : ClosedState 1 238 (0x20000000000000000000000000002, 0x100000000000000000000000000000a802a8008280028000000000000000) :=
(br 77
(k 7 14 0x1922b4b716629c558ff0d71165e88b8d71863648f8819167b83948f12e1033946494b25e5b8c30819ca44c5695636c40c7b94e9383648996e21c4b89f8ad29cc106b8fb40c9d93f0e12f47f89f8bd1fe649761864dc688354911d25a8ad0a12ecdf)
closed_1_41)
set_option maxHeartbeats 8000000 in
private theorem closed_1_43 : ClosedState 1 238 (0x20000000000000000000000000002, 0x100000000000000000000000000000a802a8008280008000000000000000) :=
(br 65
(k 6 13 0x23e45c2b4a717e0c91aa30c4bcc124c3fca10c523636c538c355c27e498a125c458d73dc25e9d93f0ee2f46e8bf2ec3dc6b8d10d726e3545f9261dc2ad1f09721c47d2f11f1723943b9763a4df)
closed_1_42)
set_option maxHeartbeats 8000000 in
private theorem closed_1_44 : ClosedState 1 238 (0x20000000000000000000000000002, 0x100000000000000000000000000000a802a8008280000000000000000000) :=
(br 63
(k 7 18 0x2e4e52061422e4a717a0b52b47497e0971422d4d91ee598bb0499373151b0911034dc5c96e17647c2e4b712314a2fcaf98a41847c2dc872ac598a720e7f85f89b1ba6d85b8e935c6480f25b8dd364539a20f716a2ec6e90a0c113648cf71763fcbd0e524cc30bf20635c68885a3e1a22d52f0dd2ec42c6b8e51fe5b847cbf1663fd230bd0a23fc6b90b20c24c8f9863a4df)
closed_1_43)
set_option maxHeartbeats 8000000 in
private theorem closed_1_45 : ClosedState 1 238 (0x20000000000000000000000000002, 0x100000000000000000000000000000a802a8008200000000000000000000) :=
(br 79
(k 7 14 0xb71aa1b6528ff11f16e978314ad2ac2dcb11662460d61ec4597e17e5983a4c51725586194329c6486aa6e1ae2e52f3dc344588b937c3dc4d87b986374488df1725d85b92b2263143dc6f9862ec3748994e2e42f46495a35d33)
closed_1_44)
set_option maxHeartbeats 8000000 in
private theorem closed_1_46 : ClosedState 1 238 (0x20000000000000000000000000002, 0x100000000000000000000000000000a802a8008000000000000000000000) :=
(br 81
(k 7 18 0x35c5f8911ba26c5a9920e12fc5a8ad24c1c244c931132d4c10d727e49c6f8dd2c46d837cd72262963f4898d72fc7f87f96636cb70a742c206628c924e1b25b8ff1be0df24cbf21652844cbf2661925d864a5e2be628898c535c3746fa5622e938db0d71f63746f9421be8595603e9b2394dd19221c1167f8b718a37c5f90b2944da3e0e114a8b8ff0c547c2fd2f1520d9314d71621ca5b86b96636c648384871225d8df2164f907)
closed_1_45)
set_option maxHeartbeats 8000000 in
private theorem closed_1_47 : ClosedState 1 238 (0x20000000000000000000000000002, 0x100000000000000000000000000000a802a8000000000000000000000000) :=
(br 87
(k 8 21 0x374588e937c7b8748dd15a5f830cb1037cd72348b1561569997a17a21c9586a95636d2302592f1066f9a220e2e45f8dd08f07e284c30d12ac8f8db49c1aa284b516236c6b86f97a3453706f9a22165e8d71aa36ca31c205ea0e30c558dd1b67b8fe1fe1b6284bf1f635c384bd1aa1be5c90b2cc15636cf71be1ae9586ba460a31126f9a25b81d2418b347c5a95f1074ec5c86a8bd42c52c5c8a31625b8bf1b6216978df46c3dc918db25e3ec6b83797a17235c6da562d628441d232ac296a392f1125b93f1ba5d81723a49d9ee37d071ba344708748e146c2966a8d71be3fc6896e36c3cc7f8d71b62f4ab26c6c847ce520637c37c6c8db2c437c41c8b0db2a4b916320636c618ff2ec9f)
closed_1_46)
set_option maxHeartbeats 8000000 in
private theorem closed_1_48 : ClosedState 1 238 (0x8020000000000000000000000002, 0x100000000000000000000000000000aa0008200080200000000000000000) :=
(br 89
(k 5 14 0x678a51723645e8e10db19e5190f1ae172698a11fe1a62752b0a911235caf)
(k 8 22 0x59c348d918619e44d3315f1023949387b91a224a307291e0b558c7b8cf28c488fe1b62f430d330a345c8312305c91f17c3a946438678dd10f47d4709522e22e43a5610b27e33c6d92b49c3a88f8b91b6438e52ac1231f699a7e3942262e4619332747b97a1a230cab25c05e36c688fb2962fc5f19a19a23c678e12265485f90b2ac931130e12a46e88595630c36d271724ad3b06298608759c62a5633c43c858e52ac3dc618db2d439493a764d84e8b11721c2a98619061caa79470662263845c8831125484a8b51a2394ab07d9523442090325c3dca99171a21ca44d3316a9d8648cf1563649b2bc15e8b8cf0cd24c559230bd18a24c589429b82fc4492b2f4688871ca6982bd1713b16a8f9471ee2ac7d9ae19e17e3449d2b615ea794714219e5a8ff0d117e4cc6797a0cf1d48194a15e2fc409372c41e45f9032ac1b6b189d9ca4cc9312b15e24c9b8cf1b619e6493634ca7))
set_option maxHeartbeats 8000000 in
private theorem closed_1_49 : ClosedState 1 238 (0x8020000000000000000000000002, 0x100000000000000000000000000000aa0008200080000000000000000000) :=
(br 69
(k 6 13 0x35cc50b33ec728448d7142394bd0c52c47f81e45710224c538b917a3dca50e11b228c7b99e1c23647295e18a6d90f)
closed_1_48)
set_option maxHeartbeats 8000000 in
private theorem closed_1_50 : ClosedState 1 238 (0x8020000000000000000000000002, 0x100000000000000000000000000000aa0008200000000000000000000000) :=
(br 79
(k 6 13 0x19e618db1ba2bc708878fb2ac6b86b9234dc3fc6988f15621cb11921f6224528b916233cb30698dd2c4709331922cca7)
closed_1_49)
set_option maxHeartbeats 8000000 in
private theorem closed_1_51 : ClosedState 1 238 (0x8020000000000000000000000002, 0x100000000000000000000000000000aa0008000000000000000000000000) :=
(br 93
(k 5 9 0x4dc5c8b32563fca111f1fe33c588e122c3446e94e0c522c9f)
closed_1_50)
set_option maxHeartbeats 8000000 in
private theorem closed_1_52 : ClosedState 1 238 (0x8020000000000000000000000002, 0x100000000000000000000000000000aa0000000000000000000000000000) :=
(br 99
(k 4 5 0x6e8e119a4584d8db1ba3853f)
closed_1_51)
set_option maxHeartbeats 8000000 in
private theorem closed_1_53 : ClosedState 1 238 (0x8000000000000000000000000002, 0x100000000000000000000000000000aa202a222080028000000000000000) :=
(br 69
(k 7 20 0x4ac4b9430ee24c9797e40c6b85b98a053856ad223ce12fc9d8d718a24c314528d734c35c6296e28cbd09f8892c46b83848d14235ca9a3e2465ba16126314819aa0d32e4344b73fc0e548c568d73ec1ae8f893256688a516e3746286ba0e364af11f22e2e4688e533c878e9)
(k 8 21 0xe52dc4dc5b95e364438528b71724b85f8a920621e48c9392b28456cb70fa5383ecbf08f86b9c2858d92bc3ec6b8951b22fc3e92f1ba0f63745fa165383855b0e62b68589d0d727e29d031ba5b9260b742c9d87da6643c3247da460d144d170e516e7f842d2317e43d1f20e0b92848b91f1aa1b27f8cd4ac1071e49f9a247c44c97a669385f8d11fe41c8794e20629c729ae0d651c978a11ae3746a8838ff18a588fb1b25787b8fb10248c8f8d94dca3044ca11a26285b88725e28c8905298a2fc5ba960d718a264bd0ff42c25c628ee4983ec9306b9266890209520e578871462049b9621a225c9b86d0ee538e534c7484b8e91a61fe3a48384997e8186c92a16216e56d5313a2065f85f91e3750b0c516a3a4f70898b711e8587b91720e374b112a34c748d92bc3243750b21e2d4a726c3ec698999071fe34c628f642c3244090b28c7985785ba16126978f326ccf))
set_option maxHeartbeats 8000000 in
private theorem closed_1_54 : ClosedState 1 238 (0x8000000000000000000000000002, 0x100000000000000000000000000000aa002a222080028000000000000000) :=
(br 109
(k 7 16 0x10a5f8fb1623449f88b8d34ec18a3348992e2c445c9595b0cd2949b4bc5485f8c51b24ec26c508d31dcb705297e42c6a8b70b74fc6789989d2b4a707b0e12742844d8bf1a24b89790b2866785888f2762fd3716e40c7295e16e3548b8a52761a2568728d92bc6691622e33443d370d933c33caf28c798354bf0e12dc6685f85fa7e56d3309f99240c5b8cf2bc87)
closed_1_53)
set_option maxHeartbeats 8000000 in
private theorem closed_1_55 : ClosedState 1 238 (0x8000000000000000000000000002, 0x100000000000000000000000000000aa002a222080008000000000000000) :=
(br 65
(k 7 17 0xbf17c4d8e10bf34c688a70649262f45fa5e1f62244b88b8d133c398a52dc19a5b9370bd4bc8b91628c12f42c6996e45c5a9fe0678892e6898bf1aa6888b12717a7d95e1f63147f8d717e28d331570d123e7d8bf06297a518858bf20e44caf08b37523043d3724c42842c852dc4e8a308997e3dc6a94e6d8e9)
closed_1_54)
set_option maxHeartbeats 8000000 in
private theorem closed_1_56 : ClosedState 1 238 (0x8000000000000000000000000002, 0x100000000000000000000000000000aa002a222080000000000000000000) :=
(br 63
(k 6 14 0x296284d30b717e28cd908907b1125e8991fe354679a216e3fc144bd0d542c2dccf22c33c6893613634c8b86e8bd1a21b454946958878d513629c1ed2b36c898f3)
closed_1_55)
set_option maxHeartbeats 8000000 in
private theorem closed_1_57 : ClosedState 1 238 (0x8000000000000000000000000002, 0x100000000000000000000000000000aa002a222000000000000000000000) :=
(br 79
(k 7 15 0x35cb719e3cc42c6b8af15a1a26986694619e4da2618a40c3146ba963cd370b70d72a4e10c926615e2dc8595a3a4db0af1728386a9370f63eca1842c934cc344a31723a46da4e0e12947f8678e10db2952f0cd2a42dc6e8cf0fb4dc748db2d45c94e0af42c878a31b645c7487490f48c36d131a61b63846994e4bcb1)
closed_1_56)
set_option maxHeartbeats 8000000 in
private theorem closed_1_58 : ClosedState 1 238 (0x8000000000000000000000000002, 0x100000000000000000000000000000aa002a220000000000000000000000) :=
(br 85
(k 7 19 0x838bf27e1422b439849a4e16e57883946858728a748c0e68588312628c919071521aa9d89da5e35cbd06710e25c9b8a716e2842fc998a52e42fca31fe6c81f636473266265471ba43c24451cbf2ae40c5388719a3fc8597221647c5c8bf1ca568668950ce21c728859aa2f53b10b1aa51a5617a14e41c6e9235ec7b8b134c146688d924615e6a89b0d92b46999e12f3345782b5032665f8d31ee354589b63cc1d235c7f8b91b65790f0b93649f)
closed_1_57)
set_option maxHeartbeats 8000000 in
private theorem closed_1_59 : ClosedState 1 238 (0x8000000000000000000000000002, 0x100000000000000000000000000000aa002a200000000000000000000000) :=
(br 89
(k 7 19 0x20648ccf17e2c433c699f62f412c399aa1ee4ac384ad17243c6a91a0fb24cab91f49c384c784b36c102224729b63547d9431623649b1431627f8ab8931b640c9f05f9f62645c8d90bf2a46d95e1c21b22a4a31023dc3fd2b1b65382444f9b250c6e88935c36c7f83d88d1562e4cd1b221e8391f1ae9d8f3)
closed_1_58)
set_option maxHeartbeats 8000000 in
private theorem closed_1_60 : ClosedState 1 238 (0x2000000000000000000000000002, 0x100000000000000000000000000000aa80022a8000000000000000000000) :=
(br 83
(k 7 16 0x1c21173ec2f44694a26c33d2318e2fcd906395a3544d8cb3dc24c6c88b1ee4f8394fb1921ee5e8b917e4e83a47d9b23dca908396710a234a388f19e31ce91f63dcd30e919248c7b89d35c1ee7f8679a63846b874a465190b)
(k 8 18 0x1ee3347d844cc717e1ee43c9b0e11ee46c9948c1ca384cd0b93645fa7611e26c6386397e9b8638991f61ee4d8bf4ac0c53a47d98e3741963549b11653c7d9ee0a523e748f746c38487a5609b3947d90f33cab0e91c22fc1ee5589317e8b8c70cb17e304668c722c3346393697879841c5f9d2394b90f718e2fcb10f72acd30e51f618a3845fa6e21e2fc608499131368b8c74bc3ed3f10f1a631440cc7064a5e6787987d1f66586490746cab25c85831ce92360fb2fc2fc6396255843c6292e31ccb1ee0a52fc7b8c748c1f63249711e2f449a5e17e47c628f70e52ad3b1ae9980dd47cf718e35c6a8cb19a0c73cd1b22c48c5593720e25c878d745c3dc4b8cb1fe18a6692b38443c8b91f1621f6658d72a43dc709a60c71a6748f718a6790b28c3a47d8e50e51ae99840ce10bf19231c6ea66344458639369783a4d917e44cb90cb1b23dc3552319233450cc11a633cab0d321e31c648dd4ac9f))
set_option maxHeartbeats 8000000 in
private theorem closed_1_61 : ClosedState 1 238 (0x2000000000000000000000000002, 0x100000000000000000000000000000aa80022a0000000000000000000000) :=
(br 87
(k 7 18 0xbf1ae31c479d2394324858fb11f14a4587291a978708f31ee6588985b0931527b8cf17e53843ce11d24e853c5899619a568c91823a45f94215a32c748bf26c3a47d8e50f732c2e47d887a766790e14a23c658ad1f61c22e4a70e119a33c458bd2564d8d10c25190306e8bd28c669a61c22e46e8cd0fb1ca59c6b95619a468d30fb4ac8186e8d72946493e15a152658c91823cc5f8d31b234497)
closed_1_60)
set_option maxHeartbeats 8000000 in
private theorem closed_1_62 : ClosedState 1 238 (0x2000000000000000000000000002, 0x100000000000000000000000000000aa8002280000000000000000000000) :=
(br 89
(k 6 13 0x3dd2f0e546c394cb1ae1522848d8d72262fc6995e41c384729461ca334628850d732c26c698992bc648d52164b883869946538f3)
closed_1_61)
set_option maxHeartbeats 8000000 in
private theorem closed_1_63 : ClosedState 1 238 (0x2000000000000000000000000002, 0x100000000000000000000000000000aa8002200000000000000000000000) :=
(br 91
(k 7 19 0x23e7482f44689719e4d8b93dc6085c8bf18235c9d08d8b322e14ce51f687843ce11d23dcd31a213a2f44a86c94a166344cd0e52846ba661ae4dc3546893747c3dd4f19a1aa558668d71a64e94604b1722fc468732143dca126632d2b0699231f6cf8728fb1564d98e0e533c6b89997a19e668728f62742a49726e1ca384a318e42c6c91b2bc3ec5f881a1e1f65487ba7e0a973d3b0e52cc5cc638bd0f2364af1a29787487b9f634c3eca316635c9f)
closed_1_62)
set_option maxHeartbeats 8000000 in
private theorem closed_1_64 : ClosedState 1 238 (0x2000000000000000000000000002, 0x100000000000000000000000000000aa8002000000000000000000000000) :=
(br 93
(k 5 11 0x17e17e5393b16e44c699d21322cc578d72463145b9ee0d315e748e529e3249f0a71a2518ff)
closed_1_63)
set_option maxHeartbeats 8000000 in
private theorem closed_1_65 : ClosedState 1 238 (0x2000000000000000000000000002, 0x100000000000000000000000000000aa8000000000000000000000000000) :=
(br 97
(k 7 21 0x549ca43c1ca5c8d319a224b71ae12f3951b0e5294838364e123c958708e52365787b93329c3845788f17229c43cb726e354394d728c1067b8fb27c14e35c5c9ee5d87d98e17e27c468c10fa26e2849999a14e2fcaf17641c8591325c3dc1f49717e598ff)
closed_1_64)
set_option maxHeartbeats 8000000 in
private theorem closed_1_66 : ClosedState 1 238 (0x800000000000000000000000002, 0x100000000000000000000000000000aaa0000a2a80000000000000000000) :=
(br 73
(k 5 14 0x1762245e9ca3fd070619ca9790309598e42c528bd3a4628749923341c25d8728e931c669961d240ccf)
(k 8 17 0x2fce52062066786c8818d119e728ad18a182384569ba4d85788f1a22fc21649d931421ba819367481d26093f24e3dc638ff26c2d43a4c713a478508a527e2768f8c71a24b9860ee11e4090b0b513615e4c8c31432469b84ca8e728ff2ec3dc8b8cf2060c3394749360e50ac8f0b91d2638284678c3394638f325c3947d976658628cf0a11bc6589525e42c2fc1766aa161b2678c30c32b4e513b1824fcdd09715e2742f50318e33ce919a458364e109b1c22ec274569861864bc8b394153304e51f6364cf05ca06186638cf3a4870bb1ee1ca3a46e9360ad2c4708bb22647d470ff0fe1f663a9e25e2ec57a9623e3dc6890317250c3a4af18e4b8748c923c3fc7b8f322c3a47290e69834c30cc71122f4679e611b55c578cb0cb0af4dc5d942374679ca1ca49caf85f1761ca4788922e2bc7f8cf38483))
set_option maxHeartbeats 8000000 in
private theorem closed_1_67 : ClosedState 1 238 (0x800000000000000000000000002, 0x100000000000000000000000000000aaa0000a2280000000000000000000) :=
(br 83
(k 6 12 0x29432c5c9b231ce915917a2c44988589350cf71031ca7d831c978d13a5130f31a211f3a51b11b25e7b9861824e8284859ca40c7f9760992aa748c91623dcd3)
closed_1_66)
set_option maxHeartbeats 8000000 in
private theorem closed_1_68 : ClosedState 1 238 (0x800000000000000000000000002, 0x100000000000000000000000000000aaa0000a2080000000000000000000) :=
(br 81
(k 7 17 0xa71b253c6e88701fc4e88a6c8978c13dc3ec7b94e61830ca115a4987d87994e8986c98a1861e6638f70f729c5a8c54ac3a45899e1ca20c498c518e2bc5899641c87830c659ee43c578930e11ee6c8c50e531d3719314241c879172063fcbb)
closed_1_67)
set_option maxHeartbeats 8000000 in
private theorem closed_1_69 : ClosedState 1 238 (0x800000000000000000000000002, 0x100000000000000000000000000000aaa0000a0080000000000000000000) :=
(br 85
(k 6 13 0x394498c50708b916a7ba0e1f649c34461976478851321ca3eccb0e51162eca705f9ca30c6788b18a2d4a30b115a79848c689d23dcd3)
closed_1_68)
set_option maxHeartbeats 8000000 in
private theorem closed_1_70 : ClosedState 1 238 (0x800000000000000000000000002, 0x100000000000000000000000000000aaa000080080000000000000000000) :=
(br 89
(k 7 20 0x1b23b89b2b61364dc8193f1fce90cb0c34bcf70e91b249850ce91ca57c950488bf39409353c5698e40c4e9d21d23646594a43c8b0638d93a47b90e0cb3947499e09398e748608cf3dc8305f8b5394bb0e51d21d23dd2713a53824c89863a5e748569ee0bf17a274f71d26192e2361cc31c879161ee4b89d3fc15a26ca51aa4ac3e94634c1967284e9d24ecab)
closed_1_69)
set_option maxHeartbeats 8000000 in
private theorem closed_1_71 : ClosedState 1 238 (0x800000000000000000000000002, 0x100000000000000000000000000000aaa000000080000000000000000000) :=
(br 91
(k 5 11 0x19e428af46ce11d21d23045d8dd17a698374d321e498274479e6818b312b17631427e74a062cca3)
closed_1_70)
set_option maxHeartbeats 8000000 in
private theorem closed_1_72 : ClosedState 1 238 (0x800000000000000000000000002, 0x100000000000000000000000000000aaa000000000000000000000000000) :=
(br 79
(k 8 20 0xcf304838ff1a21ee51c7fa3e2063443d9721a6364708d10e93045c95e0af385170709a63dc3dc2f8952b6608b912318e688609865686c8831a2216748569ee1869196a20634c3d8d51ba5b8304979ca19e748499b245c6e8819f61b23dcaf29489834caf1b21b2498818930a62e4928b514a748dd2c416eb18bd9a61d25786c91623e4b87498e1b260996127246748f72263fc34c818c31ca708cb20e1f62d46aa560d93a47d96e20641cc528c15a7b820891364658d31621ee6e87b94a2dc2dcaf94644c839660f72143947495e1a66591f0f72cc8b95606b19642c47c56982748fb06898640c4c8fb3dc31c7b9564ac59847cf31ee40c62a4e324a7)
closed_1_71)
set_option maxHeartbeats 8000000 in
private theorem closed_1_73 : ClosedState 1 238 (0x200000000000000000000000002, 0x100000000000000000000000000000aaa80002a200000000000000000000) :=
(br 83
(k 7 15 0x4c89541c3348f1032b45a86c94a1aa4d85f92e16e45c6086788d16eaa8bb0a11f622c5d90322e528608ad1126885091b1c26383ec619371763391e18e3047088d8d911a41ca518a5a8528b717626c4c9072e416a15996748f7)
(k 8 20 0x304548d11760811525292320e749031fe5f854c6a9033840a9354668ce7491e12617630ce90499c26e8bf18a4b8e505d89789526e8f8dd1b2708e922e08f3a50f1ee1f62f46e9961ca898448a51d243d2b27c23e27c5d8a52363744bca93842fc6685724651c479d206e97624c5f9473847490b25c7296e12f04ca7624c3190653c658771172fce91ee3ec0ce748f723c3949b0e544cc70728bb1ba418bf0f318e2dc8b0831ee1065d8508dd1d25b9121520bf3847296e54c851370728fe20c4597e31c1ca5092f2dc8d0a10fb294628798e52b6568bd24c256748bd22640c7b8c527c59c6a84ac770c27491718e3747b93612f3ec5f87718a40cad88d0e926c648f717a4b819ce90b71764dcfb1923dc8f33c2a45d89b20632c4ac2a4a111223c31c2d4b11373042b0999422244b1c208f1c2638cd25433c9b11627c31d030b512a354bb05f99e2ec6c8b148c6582fcc70ca4dc918d545ce91fe3dc87))
set_option maxHeartbeats 8000000 in
private theorem closed_1_74 : ClosedState 1 238 (0x200000000000000000000000002, 0x100000000000000000000000000000aaa800028200000000000000000000) :=
(br 85
(k 5 12 0xa729e334478d916227c4b8658a715a6386396e748f7)
closed_1_73)
set_option maxHeartbeats 8000000 in
private theorem closed_1_75 : ClosedState 1 238 (0x200000000000000000000000002, 0x100000000000000000000000000000aaa800028000000000000000000000) :=
(br 81
(k 5 15 0x4f8c718a5ccbf1061dc58858936748a38d117e7d87099611717e33ce929c6a8f7)
closed_1_74)
set_option maxHeartbeats 8000000 in
private theorem closed_1_76 : ClosedState 1 238 (0x200000000000000000000000002, 0x100000000000000000000000000000aaa800020000000000000000000000) :=
(br 87
(k 7 16 0x9592a2a45f8a70b51520f4c708d196478628ad224e90a52663fc4dc6e97a7d82ece908514e7d99e08b9aa23c658c73a4ab0fb12a1f65687d9963246893e10711e748fb23e1f66787494e2ac898b926c3a46790b0931a233c9f17617621d6722e4b903)
closed_1_75)
set_option maxHeartbeats 8000000 in
private theorem closed_1_77 : ClosedState 1 238 (0x200000000000000000000000002, 0x100000000000000000000000000000aaa800000000000000000000000000) :=
(br 89
(k 6 18 0x17641d2f1ba3245f89b99e09ea98a31072c43748713323e33cb705ba5e284858cf1ba2d48b0cf0be4dc648dd26c2c45b88f91221c5f8ff25451c5a94e708e5)
closed_1_76)
set_option maxHeartbeats 8000000 in
private theorem closed_1_78 : ClosedState 1 238 (0x80000000000000000000000002, 0x100000000000000000000000000000aaaa20002280000000000000000000) :=
(br 97
(k 6 18 0x4c8c1162638bb1fe14e548bf0c725ce90d915a2ec8790b3ec20c5f9ca20e8b8838588c11aa2ece91ee43829e74a3631c878f71ba4d8979071ba49820c5f9ca9387489d1ba2d48f)
(k 8 18 0x11a2fc6e8d10e90b51b22fcf721e458c907310e10a2f49d90f16e324689d240c6e9761033947b02f87310e43c899ca16e142728a712f14e43c6a98e7490615a3543649716e1030d65389716e3748711e10a236818cd22c2464b8b711623c7f8d12ec2c6669067d87b8878871134bce90e93540a125e8d90f26674a6e37446c5b8bb1ba7092609b98221e5baae0b746c9f9264ec17a23e9d8b917e2c51b11310221c2746f16e17aaf8bf132669d231c7f82c45b9422365f9170b73fc16e31c5d9428589d8bb24cf726c0c912e334c113241c9d883256748324839d23fcbb05eca9a3e2844c8a711a41ce91ee1e65893610649c899a20b715a878628ad2566090b3848195e02352315e638cd3a42bc5d88997e0e62bc8319a08590a7492f4dcf70458bb13a819f61ee1ee6687b8cd1925791f22e1e6978e126cb3))
set_option maxHeartbeats 8000000 in
private theorem closed_1_79 : ClosedState 1 238 (0x80000000000000000000000002, 0x100000000000000000000000000000aaaa00002280000000000000000000) :=
(br 101
(k 7 16 0x16e2065386c8f718a2f4939320bb17e7b8c1284394748ff0f348c394bf27410e2bc7489d17e7b9061d23dc578dd0e52fd470729031621591e1031767082953b17e728b10e53a48b05b0d922c9f92707b90322c7f11e6181769d8c33dc6a8dd26c18644c628b715a7b889a36132324b5043b9e6c8bd2164b830c5489b3944ec3188b27e45cc116a3fc93)
closed_1_78)
set_option maxHeartbeats 8000000 in
private theorem closed_1_80 : ClosedState 1 238 (0x80000000000000000000000002, 0x100000000000000000000000000000aaaa00002080000000000000000000) :=
(br 81
(k 7 18 0x5e8638f744c1ee5d9423343a46495209b21e2fc529d26082fce536440d0b04d88720c9b90f4ac9392f15319a2c46890323e0cd3cd3b24e29cb318a0a92fc9d88f98243c3950b25645c979860e544c61874a5616268866a361848195e0c30c326c569ca658d5)
closed_1_79)
set_option maxHeartbeats 8000000 in
private theorem closed_1_81 : ClosedState 1 238 (0x80000000000000000000000002, 0x100000000000000000000000000000aaaa00002000000000000000000000) :=
(br 79
(k 6 13 0x898939a22b46a84c96624e5f84b95f19a2fc4acad93242c304c314e29e598cb3a46c84dc538922062f8750c122c40c970d92bc364588c91762fca9216314e1)
closed_1_80)
set_option maxHeartbeats 8000000 in
private theorem closed_1_82 : ClosedState 1 238 (0x80000000000000000000000002, 0x100000000000000000000000000000aaaa00000000000000000000000000) :=
(br 85
(k 7 16 0x17622c60866a6e1163349710b19629c9d0cb12e42c52a661765b9c210f324588ad1863743745694a7287086593720644c589ca5989989917230c598a741c25660c598c33947d87292e41c3ecc71a24d8324e50b13ec32c5c8f242c839032bc25e2a4d91760f27290b27c1862dc8b8af394a3)
closed_1_81)
set_option maxHeartbeats 8000000 in
private theorem closed_1_83 : ClosedState 1 238 (0x20000000000000000000000002, 0x100000000000000000000000000000aaaa88220280200000000000000000) :=
(br 87
(k 6 12 0x13b0a144c3a83288f50c30d533dc0ca7b82c57b1224a91b20e8b81e6399ee41c7f91718253829455b9e3a53308911e68829c8ba1e70903)
(k 8 20 0x2748d9033ec10329e51c9396e2fc2b3cc2fc8d90704e91f12a3a4a18fe6194b25e27e2dc4785b97e41c8322621e2448988d11e3ccab3dc1d23845f8d540c54c608e91aa2f44a8c911e0912dcab3dc8702c4b758c8d823c8325e15a558873dd370a58c914a16e439ee1ee334478ff0e6938c14ec18a2f45f99a19a49c27644dcf2443cc6490e30c4cc89087856559ee0bd156728fb304930e793a58c2fc62a362ce8186491b17e2945688994223c16e508c325e5e85a90f2364bc5e98a1263546195672824e30ce519a1dc548567490b25c09d0ace910317e1ec364ab23616e2648d8ab1865a8559aa1aa344308c51e650885a6e28645c9f91b2f4f726c1b222e30cc90c91868d89790b24c2fc438c354c24c628b726444c6a8b52a40ac608b526617c438c5284e504b9330ace90618f214712ee793a226819f64aca7))
set_option maxHeartbeats 8000000 in
private theorem closed_1_84 : ClosedState 1 238 (0x20000000000000000000000002, 0x100000000000000000000000000000aaaa88200280200000000000000000) :=
(br 89
(k 6 14 0x27e798fb0e940c19a4e8c125c11a5b89f88d14e25cc316a44c2dc870a916a5288194b10624c548c122655889a3e7b820cf721e4dc858fb20657907)
closed_1_83)
set_option maxHeartbeats 8000000 in
private theorem closed_1_85 : ClosedState 1 238 (0x20000000000000000000000002, 0x100000000000000000000000000000aaaa88000280200000000000000000) :=
(br 93
(k 5 8 0xb717234415e2742b3a48385b84d913284f70439ee3347d8c51aa498ff)
closed_1_84)
set_option maxHeartbeats 8000000 in
private theorem closed_1_86 : ClosedState 1 238 (0x20000000000000000000000002, 0x100000000000000000000000000000aaaa80000280200000000000000000) :=
(br 99
(k 6 19 0x13f15e159d23dc0b9296159d246c6c8958c249c8d20e4dc3a42a44c92249c3a4bf0e52bc529072ac8f843ce542c4ac688d529c0d27293617a354448911d23048b8d124c7f8e1)
closed_1_85)
set_option maxHeartbeats 8000000 in
private theorem closed_1_87 : ClosedState 1 238 (0x20000000000000000000000002, 0x100000000000000000000000000000aaaa80000280000000000000000000) :=
(br 69
(k 6 16 0x579aa2645e86a9360874eca509388317a5995b14a25cc30294e518e17a4b89d15e14a5387b8a52ec998567491b09709d22e41cc340c40c5b8bf23e2ece10e91f66e8cd)
closed_1_86)
set_option maxHeartbeats 8000000 in
private theorem closed_1_88 : ClosedState 1 238 (0x20000000000000000000000002, 0x100000000000000000000000000000aaaa80000200000000000000000000) :=
(br 79
(k 6 17 0x274958bf23e3749b8c30ace91f604d8567491320e374bb0458bb2f4488bf46c0c70ace91f642c839032bc3653307d8bf40c3843690331c548c121e5383cd0f0bb46c819072cc0c53a47d86895e2a46a856304ab)
closed_1_87)
set_option maxHeartbeats 8000000 in
private theorem closed_1_89 : ClosedState 1 238 (0x20000000000000000000000002, 0x100000000000000000000000000000aaaa80000000000000000000000000) :=
(br 81
(k 6 12 0x1ba2cc629332062de42caf10317e539c22164cc8b85390e17e5e821c5e8be22cc310b2945584793718e2acaf16672907)
closed_1_88)
set_option maxHeartbeats 8000000 in
private theorem closed_1_90 : ClosedState 1 238 (0x2000000000000000000000002, 0x100000000000000000000000000080aaaaa8000000000000000000000000) :=
(br 106
(k 5 9 0x334d90d949c8d8b70b527c5589f94e05a8a926e4b88712727c49d4f40ce9)
(k 8 19 0x468b317e274f705788d9232cc4bc9509d26c5f9ca4ac305033841b27483ec559ee24c7493728c5698a0e52fc16628c5f9eea7872a7e2b413a7b96a0b31567b9032bcc902b6a797f1fc5c89d3dc394af10347cd10bd0c10b34bc5f9ca40ccd02bce514f276819333a443c5c98211b1527b90f2b41ca7492f10b46c9b06c8e525c4487290f11242c9d23648c959465385e8d907d8b317a8d8918e14bc5f9ca11740c6089117e25c5a8af1f67483a452a063442162f99233446c749c25193e1ca26e5f87d29e3243a452a4e2b440c9d04e88d3947492726c3dc2fc59a0644c9f0689ca4982064d9ca3a4529461ca3a43649b27646c6892e1ca1f4a793f12a2945694e0bf3950f0f721e18a4b91b2a62c43b87293e1ca25cb33ecb710f1b20a129e49c4b8b740ce923c15a448ab14e42c5c8668bd25c21648d5723e4bc2acaf10b24ce50af12e3945b92725e14e324a53a4bb))
set_option maxHeartbeats 8000000 in
private theorem closed_1_91 : ClosedState 1 238 (0x2000000000000000000000002, 0x100000000000000000000000000000aaaaa8000000000000000000000000) :=
(br 127
(k 5 14 0x598a711f08d23c5a8a718226cb38b13648389916e2fce9)
closed_1_90)
set_option maxHeartbeats 8000000 in
private theorem closed_1_92 : ClosedState 1 238 (0x2, 0x100000000000000000000000000000aaaaaa280000000000000000000000) :=
(br 95
(k 8 18 0x859d215e28c4a9f64fc1262b4559f63cd2b0fb2a42564988520e4f8c90ab2ce3fc3ec4b8a314a374c513a44c3843b9471fe498a70a189b1f624ce947c18a2ac4d89fab61ac499d24f90733414e43c838c53a49188d879a2e4d82c4e920c458c908b86f32444c9d8c52f4468e926e354a306e9621aa4590f2261e628c8791345cab11f1fe32445c7d946113214ab27c2345ac3188f3ec4585094e2d4354bd0d528c878304e114e6484590f226559260d53a43548994620e3ccab4fcf707d9562644f9130f32c49f9070859d2878374958ab3047488b19a7b9660a722e1466088f20e0e62444590724e498b30ab14e2f49b39503)
(k 7 16 0x3448986490319a4386f1c23142ac6e8e51163ec5c90b23c20647a4e2160459261dcc119a7f9030cd216479131fc2063386690e8386e8e52063ec858498d9136304a78fb2d4274879aa4f84590312321e6a90b1f64b87f8c50d927c83a8620628c729131c21ca6890729c19a348d5206136899431f621e3dc8190727caf))
set_option maxHeartbeats 8000000 in
private theorem closed_1_93 : ClosedState 1 238 (0x2, 0x100000000000000000000000000000aaaaaa200000000000000000000000) :=
(br 91
(k 8 17 0x45ce10bd0971fe499d241c1362c499929226709820c11a24d88b0ab11e48ce110b1fe18a2fcc10ff1f655a7611b19a7f8d50a13ec1067f9a249845cfb1823fcbd0dd0bf17a4acc5216354a30e121e1f65187092610f344558e158c38466a661a2748798e1264a71230c121e6e8ab17e0a91e659c4e9433745ccd124c8f8fb2cc1a2498a123e45d2f06e90b1e6334930708f2374bd0dd1664293e7b822e708628d13a46aa1e0c122e7d8d110b26cf7156938708709721c299868a86162384689461ca20c4786e9362c4a78c93a48d95e17722e5f8a11a249c558870a711e2cc5c84dcb916a42c970bd31e29c5988f13a5593b3ccd9)
closed_1_92)
set_option maxHeartbeats 8000000 in
private theorem closed_1_94 : ClosedState 1 238 (0x2, 0x100000000000000000000000000000aaaaaa000000000000000000000000) :=
(br 93
(k 8 20 0x608ad06091f12650cc50ad2fc558b92063449706289311248c55a363346c95e23c17745c528bf3049f0549532469794e2ae1a24989f1b2192539460fb26c4c8b50cd2866a90b04e99a478858e120e5389f93720e5f85a8a117e44c668fe08f21e4fcd51271c25688397e438365431361fc938d11c22363543c89714a5e87094e4f85e95727e294a389b8d52fc42cad0d11aa5395618212e5e841d0f254538c9206579d20fb18226ca18a50d14ac7488f2143a48397a1722953b06290a4ecab12f2ae3a4344992bc1a2578bf17a5987d8649173045c8e91a21f6324af27c3ec3ec9b10b1f6578ab0fb21c933dc27e1b452a1e1363a4a98ab11e29cfb050a2e42c398af1d27b92f0a516a43d0320e5b8dd)
closed_1_93)
set_option maxHeartbeats 8000000 in
private theorem closed_1_95 : ClosedState 1 238 (0x2, 0x100000000000000000000000000000aaaaa8000000000000000000000000) :=
(br 97
closed_1_91
closed_1_94)
set_option maxHeartbeats 8000000 in
private theorem closed_1 : ClosedState 1 238 (0x2, 0x100000000000000000000000000000000000000000000000000000000000) :=
(br 119
(br 113
(k 8 21 0x122338558bf2469f8d325e6f84386b16233c648cb16e37cc10d32362dd3306a8bf37c6991b49c2d42f86b0304ad39c5f92321c618438b710630c5aa966380fa4bcbf1aa34cdf1fe39c9393311716a6082b527186638998c318e2d46f9063448b052a3633c55833cc116e648648a927c37c6597e0f631c5b8df1aa3fc8725c11a37c4b8ce34c34c8b0870d6244978df3041a68986b49c9b0d30e73046f8bf0df2ac3745589b49c52c7f962518639071560c337c69a8e0b931c4990e1fe3548f8d128c5f86990b27caf05292e48c2953b10e20cdb0959ce4bc4f8db1561be2dc8998629c30c4f8e726c6e86095e2fcbb)
(br 85
closed_1_2
(br 87
(k 8 20 0x192728cd2461d21525b899246374fb0f321e19abd8879f62e48b0639d23ec9185b8fb30c910598e937c0ac7da1e3948b9420d714230cf721e384d107da463a4448469225eca30749c23246685990f47c31d071a217a3546690b28c6f98236420e3a4a10e9384818878a3206354c10d72762f4898c342c0acdf29c28c66899126324918c3166738355231e65cca99270cd4ec2dd0b0dd1aa43c5398214e334c908909f46c8592324e2551f0e937c8193608912e3fc5289b9869d85a88918e3745e90326c3a54b34c0a92dd0f1a648c5e8bf14e0b93346991f28c3445c8bd26c32e2cc359332844b8d146c6f9b61431ec688c308528e39c8b8d72cc1b49d0d325c334a50709324cc648a71d260869c3b16e2546893e16646c4790b26c6c8dd137166729761d225c3a48d8e118a2dc890c11ee598db1be2169188d8df27c6c85c9071b62dc7490326c15c938991b269848c9f21641ca30df30ccb)
(br 83
(k 8 22 0xe51063ec748cf1ae1d2458749132064d8879721d226c7d98e18e274879a21924ec939030dd31c688833043ec6b9620ff40c6b8fb2464ac6090b1aa518638d91f63dc5c87f93a35c3050f10a598728c116644c44c87a062743eca31fe35c7996e11a3fc858e90f61ae3ec990c5216898a18fb2765b85f8fb1fe4f9760cd28c4989b1762cc5f8cf39c23e9f83ec9d2762c459a1e11242c649ca18e3fcbb30c33c638b12aa20427ca190f2566082851b44c2b4e712f18e478bb0bf18a2b45d88d25c13e8d96639421c4988b1174aca30cf30cd309d8b134cdb0698bb2845b92f24636c4f86d8d32c42dc6d9363ccdf)
(br 81
(k 8 19 0x6f86597a42c63832c85a9e22e4389b1b670855c4997612e6384f9660db2f48309353c6fa1e18a3cc878a90b33ec4d84fa465f8858b11be1d2384c70fb1ec448b913f1125f98616242c5491b17e27e618fb2dc246818c11c22c4598bd11f2dc619fe0bf1069f867116304668e917636cb51aa05fa067f8c32b626c938cb18236ccf12f1d22d43388312636c878468b90ca5885ca2e1625b8dd35c1ba6092f23e2fc938a91661965d86398619a5c8db19e73811e35cc34bc878f30cf45c8f873a360c139c4986097a638e505698e3152b08b90a24cbf1531e626c6d92b236938589171ee2d48f94b32cd3)
(br 91
(k 8 24 0x488e911336440c9709b0cf40c264c721c61c4b97e0678cb2164d942384f709b8dd2cc748e12a44cc6e91318e4989b9431f63fc6089122c3ec6590b1e63fc6493e09717e285031ca568648e11fe31cb10709caa38648bf1962449d11309d2363847b92e1ee5097a1ca6281b2158c72661ac799663447d88309b8955ec44d1b0fb244959360fb1844c8a925645c933340e62cc99897334db0bf13f44c6d86da66192958729423a4df0fb04e91e45ca3a1e2ae32c910c91f433c6393612632c830cf23432c498d925c23c6794237c0b24d8730df19e5088d4dc6d8ff2ec10f164831122648989327e32c344c716636ce715f166224335370b10325cc7993321e458958cb274384689ca3fcc304794a2cc37c6d92b1769f8ff19e27cd7)
closed_1_9))))))
(br 117
(br 113
closed_1_13
(br 107
closed_1_14
(br 105
closed_1_15
(br 103
closed_1_19
(br 101
closed_1_21
(br 99
(k 8 22 0xc906896621c7487f1922581ac4a90e42c36c7f224374838d130c18c748c327c39c798c91fe4685e8c92e428627c5f0923d8fb19c41c20c6b17a23e4f841943166166618b94ac2c4738b32542cc8711f1ba5f85e8dd36c748fb22c1663388b1c25b8739131b63fc39c628ff11a18a2b8599131ac1fc431142b4648b913e54c6288542c39c68a8e15a3244297a5780be7391f11a3385e92f166458af1f60b31ac438db2dc112649724d8838df13e51c6d92b2260ce2bc8f1133cc314bd0d530c3146a8dd2ce3a4b724c14a8f847c9f11249827c5a91724c8b0d52bc1266f90726c9994e14239c5e841926276598c907d2a62642f5670d64d85095b2dcbb)
(br 91
(k 8 23 0x10f36c649170558c321e49cbf14a45c6a85f8c92b43144c8cd29c91a0639c44c73a8e0891be1585f10306254d170e71aa538739b6598ff13338439c798609b651c28e6a98a3ec304b34ec4ec458e710f36c6c9461b60ad3649d8f22744ec9f9521924a9761b239c6d87391318c798468d51fe3048996659c7d93e035b9e569131c225e8b8952761c24788b93620e51c6c8df19a5388789f20e44cb309b192798598c939c44c838e12ec930898e127c458c520651caf)
closed_1_27)))))))
(br 115
(br 109
(k 8 23 0xb109d9662fc3f8898b311e4987b8df29ca9023c5f32c2a4bf0e52cc3fa960f71661be538929f865aae0b341c6f9a60c657c8f84cc5f23cc71c623e1be29c6b1862642a45393b2563f97608518e7288f9a60fe6a87197637c6896e0d3354568bf23e3146e87f91f4cc32c6f98e2dcab0cb1be2a4508dd27e2948f84fcdf41c6486f89d9ca29cab0c91726990e1ba44c538ab0df13a3fd330c7192568b71c61aa374bb2164b85f8cb18e2ec698568d517e34d3b0cb16e3544991210618c3c89318634c4b8c7204196728d32a4858e322c26c538689622cc5f88d1c644c394b92bc1867290b1721062e45390b2668f85e8c3246508569662ac578538b318e5b8659be41c7194606aaee374991372663548707e2cc34d130df23438c958dd226578b79564f8d7)
(br 107
(k 7 17 0x54c9f8f316e2c48f8c31960cf2ac658c143c0dd22c5fa363340de1ac5b98243cbd01cd43304952ec10630d1b19a24c214e929c7183448912623c3046694e2ac719a61821f6094bd97633c18634c7497a33c7f12629c858e325c15e2b4a590b34cb30bb0bb29c5994623e0c6748fb12e1e65a8cb14617a28c939a633c9f)
(br 105
(k 8 21 0x18d7b0a12462547713e22c8984f937156324659a214242c2e8e9192638559be22649c3788f29e2e448c9513e7188d84698e51c5491f13617a23c9f1c625e28cb91aa37d5309191325e31c4f93625e48c3b95b29e54d3b24e0ee2d44f8c71ec458ab1c66781aa448bd28c6389113e38c47c71a8e11e898d12cc132508a515225c48c4b8e351c294719162364486593e21e33c6a8bd14a25c9b1662acbb06490f42c2dc408c925438cbb15233c204648cf1dc4cc8590f22c3a48d8cf27c46cab05f2cc17c970b92262ec4f8ab26ca70639961824bc6394a26c839431c610b2365b94e18e6784b8c12ec3ccab24c7b831c5193b30424c53a661c68786796a20e38cb30998be50d231be12e2cc264932ec38c498bb2ac7290e0d11ec48c5497638c2cc448e3176488839362ac1665d8890fea195e06794e3dc638c956c3dc54a6e22c1ca9b8c1136a9872a861760c120c5d91228c668f747cc3)
(br 97
closed_1_30
(br 93
(k 8 25 0xf750c588a523e0730f70fc5329e2743593720c374678bd10f27433c9126e4cc8b0a926e48c4e8f61521ee2a4fb21c374919660a58a93ec3c8a657858c998e922c668e327c20c5787f9620de2bc8fa6e26e3d84c8a921c1962fc8b21e4f8df46c17a224c11f61ac74822d1b07e21c7da6638c5994e0e937c7b8729622f437cc11c6236668dd2541bec986f8cb19e3cc8b19a38c3347197a3747f0890f32447d8b11521fc3a45492a6386087f1ba41c668c71be33c599460e931c6f8e318a3048786694e3fc54a7622e17431c6790f25446c6f94f2862fc518b14ec7f87493b29c719560cb3dc38c4c9821c68789189b13232d0709920c2aca70a3106264bd166122284c71ba4b8638cf1aa1d2a385f8d522e264958fe1323cc6a92e1522fc6295611631427c5f9f62bc838df3042349599a374930e30c74ac528bd1c2304334a30c72ac38ca70c71c6304970c118e498df1ba354b7)
(br 91
(k 8 24 0x44c708d11626390f19c3346592718e384f70b50e527c4a90f22c20c7190b3043a4df038c9b0e63443f8ce46c658f70f322c48c648bf1be599220ff31c5f92323e3348da7e1ca31c31ce30fe19638c9d1ec43d070e318e3169f88f0e326c8f84e86d2cc1f632cb322d2f0df1a238c4bc5898e9b86687193a394a70df0671ee3ecc71d21fc3ecb51829d850ccb236324274f31c21c2374659c642c9707b9963244b8df0c914ee18898e352c3a4658649222c4c70f71cc2fc7490f22c2545f8a70e6374c10b31163044c8911d2688d524c344394b328631c7483cc7f47c538e32ac3445986897a37c7f88f90b166898fb0d119a3fc708c948c23e8d8df1ee5090710b1264b85ea4e16a7187d8e92943447b8bf0d12f471956518588e1182344878d508f1c25c868a2618238489a8637caf)
closed_1_36))))))
(br 113
(br 105
closed_1_38
(br 103
(k 6 14 0x4bd1b0b70550de63a263fc2ccdf13b0fe2a46098629e37c6383e8551069d95e0dd37cab1f61862166f811a3ea2630cc10df2364386f8d12bc7d92e0a12365792b1b632461a4e12e0ac1e8a324e5f8d7)
(br 101
(k 8 19 0x2dc3dc5295611a27c4d84c8b72ac279220f72ac5f9131fd0307b9564ec528b92a41521b42d8ad133186529ee364af09b1372bc618bd18a6082bc2bdaf1bc5f8b90f716e2fc831ba2445397623e394558728d924651c870ee29c1ec91a6e18648c3fc830af2349f0a526cdf0558b71863243f88f3dc73cd90649ca3648d17e304394df1761ca46c4f98a4b817cbf15e26e52c264871a23a4a105e97225c5f90611f284488af0a111240c9197b16e29d371be4698e0ab17e30ce51371a247cdf06094a1ec4d98e4985e85da2e12e30c3c9be17a394bf0df13e41c4b9630f71be9b94f20c30c958a511e40c6a8e92bc3645f8d52862f4ff0628bd48c25ca50a52bcc722c3fc648c717e37c5ac5490b4dc2a4689563542fc5288b1fe8f84b87d0f72acc506f8f222c578c917e4f821c458a73fc978bd18a958438dd2eca3)
(br 99
closed_1_39
closed_1_47))))
(br 111
(br 101
closed_1_52
(br 99
(k 8 18 0x6e8568bf14e898830bf246598b1216384748ce0e11e6ab91f1469f89191f1f635c5f9761ba21c4d8d71c23a423441976216384bf0bd1aa35c7f89b0a1344748fb1cc3a4688fb33c8791606e8ce818bd19e1126488989f1fe6888f8c92dc7492619226c2f4811660bb2e4599324ac2ec2ecd719a41c3346b9669d89587d4bc799860e914e334c90bf21e4bc9b0bf21c708c336c24c14a33a0656c418bb16630c748fb0e11d23745f8c30ff344990871869586a8c31ae3853b1031f642c588a128cab)
(br 97
(k 8 19 0x7286122c40c2dc5a98a4bc47cd320410619c5f9722bc10644cb916a40a86246204458ff0b912e8184b87b3944a92222635c48d030d72ce8f9420a147c729562262fc5592323e41c264951422b46ba6616e21c6e86ea2e17a45d5b2661b23754714222e979621ca2fc45c6e962162355331ae2963fc958bd1022ac990d51722c53b15e5984595b2260ee205031030f62052b10315a354950489261fc409663949b0979720af22c558b32644d8d310713247d3333c79840c499221222ac970863546784c8e92cc5793e18a10a5c8951361ae9d8ab19e246568ff1e65d83d9071072fc2fc8393615e394b313b4bcdb)
(br 93
(k 8 23 0xbd1f63246d8d729485833c6888f1222cd572e49992708b8ea1a22e48b2bc36c6b8b324634444c6897a9d87d8db19e49c1ae508cf1523ed1f1a248d2f07daae47c5788702b4ec4dc6d9234bd2b0db1f635c9b864a2e5b82b41ac5f8e62762fc438da35ce528c15e838d716e33c15e6997a4a85f8fb1a614236d3710b48c36cb31464bc3ec91a6620e48caf29c45c67847a1625435ca10e14bc33c8996e11223c6a8d31922ccaf14e4d84282989b1a61923f9261ac5794727c6e8458fb10a1f6578a114a1ec568b124e2f4354d31ca0af22c5097228c2bc9f1fe558f3)
closed_1_59))))
(br 109
closed_1_65
(br 107
closed_1_72
(br 105
closed_1_77
(br 103
closed_1_82
(br 101
closed_1_89
(br 99
(k 8 21 0x106234b723e35426c5b8bf2cc3446e90713645c5e8598d12dca305b8dd2148f8918ff14a9d97615a354a191b1362c45994e0a73243749b0a115e688378d128c5d9260499ba41cc116244cab0609922345e86f156619ca18a2c44c86496a2765b86a9330fe3948b88996e418438c924e2fc3dc1aa1595e2d8910bf0860d42c4b712c49c6b1cc1925b8c517e40c314cd0fa2a4839460598d259c4085b1322fd0f0b52868985a8af41c8d8d924c1cc6287d10e12aa784a943182578c915a55841c990fe2dc8995f24e5d8578ab17e2e48187d29c15a2dd132061562ed0724e226354358bb23cc311b1b24b9d23ec1ba3145e88d17e41c558c33942ac6182d652c2b2bc4b8c341ce919a3ec8b)
closed_1_95)))))))))))
end Case1

namespace Case2
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 2 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 2 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 2 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 2 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 2 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_2_0 : ClosedState 2 238 (0x440000000000000000000000000004, 0x80000000000000000000000000000000004400000000000000000000000) :=
(br 90
(k 6 14 0x2922841fa24a6244430d410869963249892223a58864a4217633c991c20cf4447e9821569a8378c314e56843549142364a9)
(k 8 20 0xd10649aa37c888e1254344598e124a4e8354c919e20c498d914e1a22bc7096e1aa3f46b90d222484ab28430c688c90d129c384a11151669683644522a30d31244324468cf1a23341b24d843992334a10c7214c10559222344e8888bb284518e11b2092608cd2042cc558c31960af324689221aa24c668d1284708988cd1c2608d90d51824444f8c320489050976384668d71662dc990cb15e2cc4c856434942908d91c245433c668e13040d90accb18e384679210492cc61a622fca5085196234384811121c2489451423046c86188d1661823f490ab2528d52b41ae688d917611e4d8e10d92423849d0bb2042dcc109120a988304e11569c86c94a5883852d0d724c3f46b92e36460870a3a0b22c4488954c40d26a8c11fa35ca10a0942364a50d72b4b90a113e2fc4d8d919e4a44c8e115a4145c9250b330421a8e8b920a9c89291d2c4a9))
set_option maxHeartbeats 8000000 in
private theorem closed_2_1 : ClosedState 2 238 (0x440000000000000000000000000004, 0x80000000000000000000000000000000000400000000000000000000000) :=
(br 98
(k 4 9 0x1c21523248127223c324ab0fd2e4678cd)
closed_2_0)
set_option maxHeartbeats 8000000 in
private theorem closed_2_2 : ClosedState 2 238 (0x440000000000000000000000000004, 0x80000000000000000000000000000000000000000000000000000000000) :=
(br 94
(k 5 9 0x608d91321ae4456d0c11fa648648d914632c970c91c2508a493d2d4444c5)
closed_2_1)
set_option maxHeartbeats 8000000 in
private theorem closed_2_3 : ClosedState 2 238 (0x401000000000000000000000000004, 0x80000000000000000000000000000050000440000000000000000000000) :=
(br 82
(k 6 14 0x1661429293d222454284848c72225887493d4845486993d292344ad1721962ec8d0870ee2344a9214c46e8f5)
(k 8 21 0x1262ac4f8691621822842b45088a18c479ba16224a508588c117627d090b13747d08a97e305550c1142494419451aa05a5f88e93d22234c608dd2c49b03547eaa21fc8aa3a07d15aa8a8a1aa3a83a860842509312e41ba6088b10626c6a8b128a2524d4589a61ba5685b8cf2849105506e1b43748b1fa1fa4b85b9311ba428988dd19e488948852b4c91ce0c92b4518aa98237c474b91623a40ea5589732c32cd51ea46827c9888d4244d8989ba354868cb1312e4354c91ea4a824c419923a4aa89105711a192438b14c4284598cf1625c8dd2123d49d05b8691ba8e87311d222a08588ab2e4488f53442e43986e8e912632c4d8fa17e374a11560a14c45c93d28a37491075142848609353247a912166554648930cf1222e46eaa23a41ba5fab21464685f8dd22aa284b8b917e374a10dd4f44548e8fd26c374b11ea1ea375212a413227c468284fd29c589251eaba85b87b274cd))
set_option maxHeartbeats 8000000 in
private theorem closed_2_4 : ClosedState 2 238 (0x401000000000000000000000000004, 0x80000000000000000000000000000050000400000000000000000000000) :=
(br 90
(k 6 17 0x11d1cc4f931131162304dd0cb1d25c86086d31a374ac8a727a3a455aaa26c2b4c909a9a62124e92a1a62ec4f94a3d4548cd)
closed_2_3)
set_option maxHeartbeats 8000000 in
private theorem closed_2_5 : ClosedState 2 238 (0x401000000000000000000000000004, 0x80000000000000000000000000000050000000000000000000000000000) :=
(br 94
(k 5 17 0x374518849292443886e9021923753112e5045a8988dd16a528b11723342e4be8b51122c46493a2a4748d1)
closed_2_4)
set_option maxHeartbeats 8000000 in
private theorem closed_2_6 : ClosedState 2 238 (0x400040000000000000000000000004, 0x80000000000000000000000000000051100000000000000000000000000) :=
(br 82
(k 6 15 0x1d25044c9010a113e2f42d549232698c70bd2924049d20a2bc202548e91224844c96e142554479052c434c808e9304404748d3182628f9)
(k 8 20 0x1d11a0579920d6749124d8698e24846d88c8b511e16a194288c9166698970d52bca10931ce11a2f4e908e9d26a90208a9d23546d9292bc3a5092a44245189b0a31a631c5a8bd3a4908748d52044b45e9b63242bc849524a8748c716e4882245991a4545b86a8b74043a5210b324461861893252404a91a60b71ecb294d28a24c849922f49d1f21153a419cb31b63e42f4809460e918eba92d24c38c948931b64e97216934c1ea5197223a454e91221a65d88a96e3547193211919c3d4808c31424e8d31aa3e4b1051a9a4a4115411c6202234a11b121c2522a5b127c2ecaa92910a748928b307b5044693d14637c910f52724046a9720bd1149d05db624c9821a6404548a692e1b65c8f90359d2304908f92024082d5392123e4b10b1212538699420a33045992229a27c5c8e3254c5))
set_option maxHeartbeats 8000000 in
private theorem closed_2_7 : ClosedState 2 238 (0x400001000000000000000000000004, 0x80000000000000000000000000000051150000000000000000000000000) :=
(br 88
(k 5 13 0x444e72121ea34c628db2d4468dd28217a7483d42b27c374ad08d16a528fd)
(k 8 25 0x17a50841912214469a61ea6291521a1663a4dd0dd0749ba5e8c516e2628088d1c6272868fa0593747c8e91b6435550598e93747c8a12021129888d08951462a5a1ba514718e711a5c8598db172564d504b92934caa9591ea2023547a8e91ba5786e8f52eca906e8592b2aa86b24236c9908690925ad8a7a3f42e45092521a374aa85c92915e374e910619e4f4428b72ed410579092da2ac7a89b21a488aa901172234404af1d41ea4390609939c8490d1b65187397614125ad893e8889c8698e321a3a4910e30dd4247513e1ba5d88693d13139c909961763747498a3548106791510e488e9074b624f8aa8e920c12e5a41e88a9c9012d445459cac90d21c114db0d31be33c209011322a44d9761210ad3d1213a4a50cf0ba3a410a31cbd18a23454854902848639ba2d45c86988d16a4f8f51b621a3a4564749423e45c8f5294ad))
set_option maxHeartbeats 8000000 in
private theorem closed_2_8 : ClosedState 2 238 (0x400000000000000000000000000004, 0x80000000000000000000000000000051151510000000000000000000000) :=
(br 84
(k 7 16 0x3e4408274fd21231c7c95a09718e849d218e3e52d0628b311a699ba1f23746393612a1a66e8b31092b43a49b0dd3150d0d31ea4648a94a0c337c748ad35434c5690127c0de2248ea123f4399150c721240439a8209a39cdd0db1d23748e94a0d65546da7a5a905)
(k 8 20 0xd311906d9422444c91537c889aa05283d9325d8854245a45d8854541548a8851112242650d1ea3748caba0529a6508f9202a88415150891ba295090c71a63e90d244224ac8658ba4148e949202a283e4c71a64e82444591134c908f91b69c824d091c630c42434c619761fc719427e828447945292584449a631ce91aa568748739961f2222449861c41964491a1d24648721a0f909523c8a9a6222aa8749ae4c8638871c634c6184448315e448cf24412a35c5f88f15e698c72421f26184a8ad38246486922408518e937413252c2585942490888a32988748f90c72b48e8cb35425a468872424c5350a120a1be5f86390e1424248c91d484748dd29414a33cd31be1ea5d9314f48096a0d71662946e9a637c222848fd10a2bca11d20ab1ba848e91c61fa5a9122044a4408cf244c5))
set_option maxHeartbeats 8000000 in
private theorem closed_2_9 : ClosedState 2 238 (0x400000000000000000000000000004, 0x80000000000000000000000000000051151500000000000000000000000) :=
(br 88
(k 7 18 0x1390e21a48c8970c32122ac469fa17e8a8454718971324e4749beaa8ac91528a0c720e65956488559ce1963d47c8db23a34c6a88aa321ea32cac8a718a4896a202424a283f4c31229888496a47473a421561b4a28910bb1ec439530c71762544889713a1ce5a89917c928a14141c46f88496a2225da7a1fa1be5a9011d216a37c2d49f22a848808fd1ae5d94a1be4243285290214a194a6a42a083a47ca1237c35d150c71a64149d1aa548dd)
closed_2_8)
set_option maxHeartbeats 8000000 in
private theorem closed_2_10 : ClosedState 2 238 (0x400000000000000000000000000004, 0x80000000000000000000000000000051151400000000000000000000000) :=
(br 92
(k 7 14 0x13d0d5244518e90e92fc988a8a327e85f86e8f923a4c8fd1ae30c868a894a8a82fc438c51463a4fd22aa288a8df2b414225c749392627e962097444a48f90fd1d28e8659861be598888e728c24caf2021be5488a8fd2b41426f8d72c49d)
closed_2_9)
set_option maxHeartbeats 8000000 in
private theorem closed_2_11 : ClosedState 2 238 (0x400000000000000000000000000004, 0x80000000000000000000000000000051151000000000000000000000000) :=
(br 94
(k 7 19 0x5289f2224a4074ab0ad0c514a2b4cb22425436942142a084449114225c5190231c3f442865102454b109136c14a498b313e244638a320a4c9a611920ca29310b920a294df1b634c9d0db0b72444d8812bc3f47c8d31b6212508b11360dd34ca32a41fa31c9d1a61a6a688508aa223f4990fe25c6e8809461fa968a727a5a8e9)
closed_2_10)
set_option maxHeartbeats 8000000 in
private theorem closed_2_12 : ClosedState 2 238 (0x400000000000000000000000000004, 0x80000000000000000000000000000051150000000000000000000000000) :=
(br 96
closed_2_7
closed_2_11)
set_option maxHeartbeats 8000000 in
private theorem closed_2_13 : ClosedState 2 238 (0x400000000000000000000000000004, 0x80000000000000000000000000000051140000000000000000000000000) :=
(br 100
(k 8 21 0x23c8b0811663f43f48f0df264d30b4b4a2522ac228da544164409511f24d45893d24a4c4971fa60825cfd1f23546090a1be2cc37cd31ae24c3f4c30d34c4af0568bd4d4428650ea554e90748b72843a45b9223144689919e2c48e8369be908718e7041982848d71be12633c9915a282749212d44a82f45c8b515e6f8e90509829091d0499fa5690927418a5d884aa22fc3e51920a1f2568930d310e3f43b88550418a7e8b735434c438bb2cc3544b96a254a90b70b726c6a94d26239cdd)
closed_2_12)
set_option maxHeartbeats 8000000 in
private theorem closed_2_14 : ClosedState 2 238 (0x1000000000000000000000000000014, 0x80000000000000000000000000000414404415400000000000000000000) :=
(br 108
(k 6 13 0xa7121264cd0d72345f8e716a23a22c68892a52234344868e7172618479322d49d15925235c7a88d1f22e4a10495b11e44e8718e911a828cf1ea4882e4cf2fa5744f8b31ea4a835c598b52dc558952023d4c9)
(k 8 19 0xc910d13e5c8948c70689924889921a2e427c5f8e91227e90a414159434688e321235c808e92e42dc21a969ae30c3a8df3042dc5d8f93248d0851122343d49911923a688688cf2445d9010828c32cc67a921014a45d9921a22ec809723e4cd1491c63243048510d1a22fc5b8c92044149a91d2241a2738a71f2468638e326419e339220911c63399a18e3a47c9862523e4539560da22c639351f25c8db2d4424468a313e20227c9a8f530438c9e8db22a5a86095d1d2678ba9be0e9434a888918e36c6497218e2d4aa8e9344304748cb1663246d8e3334950c10d72e48e86496a3343d4b30e93443342d51d0814945799e0cd4a4688b930c2cc5b8b919a6d8608c923a0b724cb538c698668d12ec9d07499e4147e8e708ea1a2cc748d70cf3e48096a22a414748db2e437cbb07391e1249488c90a2a24c8c1344464688b5334a1))
set_option maxHeartbeats 8000000 in
private theorem closed_2_15 : ClosedState 2 238 (0x1000000000000000000000000000014, 0x80000000000000000000000000000414400415400000000000000000000) :=
(br 98
(k 7 21 0x3049285050d2a23d46691a24a3045aa6a0a12928285b99a30c7a9022cc2e45a88911a7c84d494919334ac8f92aa428fd0cf2723e4909193441123e4b73643447194d1ce24a468909366486b859a4a106869191c61fa35cc91764e83648d0d91a2534811922bce906490a3a49a92a1d2414c70c92324343c8a1424324848d11ea1927e8a48893a43247a9b233c91)
closed_2_14)
set_option maxHeartbeats 8000000 in
private theorem closed_2_16 : ClosedState 2 238 (0x1000000000000000000000000000014, 0x80000000000000000000000000000414400015400000000000000000000) :=
(br 94
(k 8 19 0x38cc514e34429c668cf2724b4c111518a6f8689d21a2404598e90c919a434c1204182324751ce514324fd04e468678c511a26c7c8fd0cd27a688678c5424850e71d21a2424851be4e84347494e1a2499010d13e43a46f93a18237c808e91d4a296a12913e4a8e90fd2742fc8132c44467898939166444fd2442a2248972224546889aa024c8484949fa264a29110e323a32cb51d2314a1062a723f44d4831391fa3a48b08d27a3f97211626a748748db264d9)
closed_2_15)
set_option maxHeartbeats 8000000 in
private theorem closed_2_17 : ClosedState 2 238 (0x1000000000000000000000000000014, 0x80000000000000000000000000000414400015000000000000000000000) :=
(br 82
(k 7 20 0x182678b71b60e9434458db29c1462bcd116a5f9290b335c292948772023443443ba6a668618618cd4d4688e73645d8608cd1d24a46c92a1823a45b8890ee1d28c89a959434c507a98a404749be1a26388a8b71fa3648285b98a7c8524d10e91fc3a4c50e94d41fc24c953f42447c8fd2d4bd1151fa4145f89d06b4b4908d1324434628af22a494304bd12d324d30b2a1a4d43146b91e3f436c82a2a1be648d11752d44d45187f2f4b9)
closed_2_16)
set_option maxHeartbeats 8000000 in
private theorem closed_2_18 : ClosedState 2 238 (0x1000000000000000000000000000014, 0x80000000000000000000000000000414400014000000000000000000000) :=
(br 84
(k 7 19 0x11d1f229c7398237c26c558c31a631ce90bf14e5b8bb15d21a26c435352e43a47e8cf31459839c4f8ab1d44687a8953224c8b91b6174a092934421240467a3a4847e8b31164545b94a0a52dc749b21165a8434618e92748a8951fa26a454bd16a658364bf1ce3148a9251be648d7)
closed_2_17)
set_option maxHeartbeats 8000000 in
private theorem closed_2_19 : ClosedState 2 238 (0x1000000000000000000000000000014, 0x80000000000000000000000000000414400010000000000000000000000) :=
(br 86
(k 7 16 0x748c91ae19a2dc5c899182464db0f51651ea2849d1d24145a9521ea414558990c93a4224b916a638618c9152454c50af1324448c9760c52dc6495917e4c44f8c13e4324628af19a192638509326886d95d11a4446487713e5142dc9897e3447a9b21494243a4a492d3143e48a9fa15e27cd11b218e39c990db1ce4c4a12f417e5344c9254044951512d2ec39c6d8c52f423c8a9a20f26c85b94938ca5)
closed_2_18)
set_option maxHeartbeats 8000000 in
private theorem closed_2_20 : ClosedState 2 238 (0x100000000000000000000000000014, 0x80000000000000000000000000001405044505014000000000000000000) :=
(br 85
(k 5 9 0xf91ca4a43f94a35c2fc828d5176688848c11ca588c9)
(k 8 17 0x17e1ce34c7093a1ce41439cc31c21f2544a7294c10c72124042949d11e2023f8738638c24f89e91126a404a4a5a5a89c8b50fa4343048e87d0b5285091761762d49d344434242508cb2745287d29a1ce5799220a2948e89d1ea0b52845991d20a4643e8e1454434829a65886986b84e9421f48692d3042ec948a520211e4f96a2423845a99218e384849620ba1f44e8cf344910a513a22430ca108b20238c9e96a18e34c9089f19e488c91a217e4a45095e6a87c8c1096992354688c12244091d14a0b316e475112742ec868b723a2bc484a515d34414a539251a2408c12842bca49411422945f9620d52d44b85b9a21aa539227282324d515126608b50a114a25c31cb511916a448909223d4d50e514e33c739a20e2464718cf1a2588578e70da649111c221a3446a88b1ca8490a0db0826b4678b11866b85509495e5a85f8ea16a4295503394a29c304d71ea2d46a9a61922d42bd191822fc718d53948d))
set_option maxHeartbeats 8000000 in
private theorem closed_2_21 : ClosedState 2 238 (0x100000000000000000000000000014, 0x80000000000000000000000000001405044505010000000000000000000) :=
(br 74
(k 6 12 0x25a434808e709b3948a85150d10a4e4354af11a0923fa321ca36c2c4aea2a234235192d47083552d2ba294479a60b14249c89d1aa394d1)
closed_2_20)
set_option maxHeartbeats 8000000 in
private theorem closed_2_22 : ClosedState 2 238 (0x100000000000000000000000000014, 0x80000000000000000000000000001405044505000000000000000000000) :=
(br 76
(k 5 9 0x1fd0904f96a384588ae92a8a86a8c92424544451927a728464e528a1ce9099e18e344bf)
closed_2_21)
set_option maxHeartbeats 8000000 in
private theorem closed_2_23 : ClosedState 2 238 (0x100000000000000000000000000014, 0x80000000000000000000000000001405040505000000000000000000000) :=
(br 98
(k 7 18 0x8118e32ce514d13e28cb50c95742cc4091d11d4c52d09b16a1fc579821f22ac418c92540ab2bc608f93948d07a97e1ea4692d1924e8a5058895454b093111a294d3063a126a8889b61ca2d4990e518e18e738a51a62126a92223a574e1)
closed_2_22)
set_option maxHeartbeats 8000000 in
private theorem closed_2_24 : ClosedState 2 238 (0x100000000000000000000000000014, 0x80000000000000000000000000001405040105000000000000000000000) :=
(br 94
(k 7 17 0x7d07d26a458751362824f8648d12244848693a36cc10c11021923148913a072574a50c1234e50c11f23246890d16a444850579ca6a86b8e516a404889620c914a7293213520a33cc10c9394a103a92e29c578a30fe36c95)
closed_2_23)
set_option maxHeartbeats 8000000 in
private theorem closed_2_25 : ClosedState 2 238 (0x100000000000000000000000000014, 0x80000000000000000000000000001405040104000000000000000000000) :=
(br 84
(k 7 16 0x2747084248893a7382d4c731439c6195d16a9a831c9d354284428f518a4249c8e12fc1c24e8a712a12a6a88e8d53152d0539825e834c9d17a5b8d70a51ce2d46a8bd1864147191a1c62749688d1551622dd3107b2fc608d539426c8891d0bf2122224d942414cf0928d51ae3f90d1092fcd1)
closed_2_24)
set_option maxHeartbeats 8000000 in
private theorem closed_2_26 : ClosedState 2 238 (0x100000000000000000000000000014, 0x80000000000000000000000000001405000104000000000000000000000) :=
(br 102
(k 8 19 0x2522fc448a510e0892f4ac91d1f2708658c91c21ec6a8e31123e82422e97a3e417a4e99227c599362b24c47c9410bb12e5e8bf2642cc908e524a2fc39c870bb24aae9a20d14c4528f919e4a49692a08f4943943997e102494488ab1a2948f92344347289534c0fc5d8719c225a4b87f1221a2888a48c917a4a86a9325a8454810da3944551d1a22545286896a4a45e94208e9151249d1a61fc494869ca0bf1252d1c65482ed4111a2cc5f8e708d21c2cca10f52bc7198212d4748886090950428cb31112947194d0b5244c5)
closed_2_25)
set_option maxHeartbeats 8000000 in
private theorem closed_2_27 : ClosedState 2 238 (0x100000000000000000000000000014, 0x80000000000000000000000000001405000100000000000000000000000) :=
(br 86
(k 8 20 0x489692bc0b11b4cf13e3150909509534c3e8c51224d51509a8c534c29d152140d533c629a64555d0589a61f4968e125c2945787f12e3d4bd0c719e30c4d896a12404bb10d11e4548e8b31c21824c47098a38c3846294a6682f4c50c31f496945142262468528bd15e9a9ca18211a314af28a648a08e10e1334638638af3145d8e52124e83e4948cf2143949113a33435521344414a08e10c351c9a870992224688910932845d88c9ca36cb51191f21a6468cf03a8926a8969ca16a31cbb0e51765e8d71a254899)
closed_2_26)
set_option maxHeartbeats 8000000 in
private theorem closed_2_28 : ClosedState 2 238 (0x100000000000000000000000000014, 0x80000000000000000000000000001404000100000000000000000000000) :=
(br 108
(k 7 17 0x1865289918a14a30c5a8da25c6a8528e71ae2c45a9110f516a628be8c524a94a7a16e24231c5b8d12323f82950916a5153d1823e82dc628be18a174930b718a3ea9a0a135c7a8d5212212628739824e84d51908f2c46d8ab18211e628e51ce46823d091562d4a08bea6a3947395a14a2d44149514e5645b8ab2025e85e8264674c4274a11ea2d44699a12e2ac6188d1ae39ca9)
closed_2_27)
set_option maxHeartbeats 8000000 in
private theorem closed_2_29 : ClosedState 2 238 (0x40000000000000000000000000014, 0x80000000000000000000000000001500550111400000000000000000000) :=
(br 94
(k 7 17 0x1824047394115e1fa304d71514742525d88513a3f4e10550fa2fd111390e13046590223a2dc808d70c115a469b22220de4f456a0a186304e72643644089912644460a8a25226c7c9210db1c24996a2a2224498b31023e4dd04fa0a2dc8a92d0e1252739451ba24a304b51fa32c911150c517eb486d90512e2b46e9263844449091d3e4a1)
(k 8 18 0x4989f14e928f905fa4a38c8d0f913e4a8890ab146484618f91961ba3d48912d1564a87c89a9b2468e13142ac1694514e0fe4a47e945304448929b21863146c88f1827c9012d43e43048c91a1123053520a1f2658249251b635c629c21ba6c95a1ba3d47c85a8b71b2658d70dd454384c519e4884a89b19616e8a90d1ae1821c2ac86c91a224364cb3143643642d2221c25396a196364738829c2488dd1b61b60f620c449393846b844996569021ba3841fe928db26a6090509f15a8c8928ad44437c6b8ad48439c6f8bb1b2404888a8a0a5a84d93d2023646ea1a1c28a93222223c6b8db0933e433c6b8f92441326585f8d71ea409011226c8598f93742422485f1667093a1ae374314db1012222d46ea4a22235cab0c139c4445a9051ce5686e8d94342246c95e38433c928e1474a1))
set_option maxHeartbeats 8000000 in
private theorem closed_2_30 : ClosedState 2 238 (0x40000000000000000000000000014, 0x80000000000000000000000000001500550111000000000000000000000) :=
(br 82
(k 6 15 0x7c95a1b6608fd0df474284cf0739828c8308509be2cc8a996176464678c118e4c8889b20f54647e87f17e20238ca12f432c988db1ce3e48c87197e48430c679325a86f91121a39c8e93a1b26e85e8b31fa36ce1)
closed_2_29)
set_option maxHeartbeats 8000000 in
private theorem closed_2_31 : ClosedState 2 238 (0x40000000000000000000000000014, 0x80000000000000000000000000001500550110000000000000000000000) :=
(br 84
(k 7 17 0x1c69a8831351ea36c9898a1f2294bd1c21b63e4988a51c26085a8489562949d9964144150d0df14a374658d913d11a869050e122250a3a1962a25f8e320a4a86584f8bd3043045f8c333c709360ad32c4690d1ba0e2504bf1c2222609052cc3745f8b318a2628890d20a364af073a324045e8dd20a4346592505ea228e8a09662325046e9b23849d)
closed_2_30)
set_option maxHeartbeats 8000000 in
private theorem closed_2_32 : ClosedState 2 238 (0x40000000000000000000000000014, 0x80000000000000000000000000001500550100000000000000000000000) :=
(br 88
(k 7 18 0xad1ce3846f9050dd484126404491f2608989391be3e4c50811ba304499392dc30455a1a1fa494608e1474304568df24a4e4a886094e9486289916e385150c117a2cc7c8df19e2fc850e71c24a45586295e17a5a8b719e35c26c5997e548928cf16a3746f87098e474474949524e85b90d2623847385ba3a6c8608b31c633c5a8dd23a364a5)
closed_2_31)
set_option maxHeartbeats 8000000 in
private theorem closed_2_33 : ClosedState 2 238 (0x40000000000000000000000000014, 0x80000000000000000000000000001500550000000000000000000000000) :=
(br 92
(k 8 18 0x6e8c71491ba7c84e8fd3841ba7c8e1564a68811491c66b84f8c71ae3e46e870a4a1b298a3a0d21fca68e10dd29a408bf504454628d90ba2fc6ba5a1c224a5f8d728437c304239861865d87a8a136c2846e9ae1ba8a9320992baa88a311e5049483285d2ba1e5492f41fc26c7c8ba2ba5e87a93127a374ac97e08b384af16a35ca9071a0a1224c86ba2a2f4ad0c31ce414304d9081374544bd22a22a4a81ac491c6564ad0bf284a510518e24a578fd1b63648e8bd0df294b1)
closed_2_32)
set_option maxHeartbeats 8000000 in
private theorem closed_2_34 : ClosedState 2 238 (0x40000000000000000000000000014, 0x80000000000000000000000000001500540000000000000000000000000) :=
(br 100
(k 8 22 0x314194cb1be31c6e8bd224608619511fa528a8851196304294df0a5384850a718627c2ecb91ba4c85387e986264304e11313143f4dd1f4264738e1232434d90c118608e946459721822f4a71ba3142f902145176658c10893f4708e728430c22c7d08e90a364e111917e6292a13129ca88c51c23f4678e32441c2518869821ba33cbb0dd3f48c91a1ba2e4948a71822426f9622422e44a8a122a4343f51d0bf232888dd07b1222ec708d9294718b127429a2c837c631064893517a5b46543792a1fa5896a0c52fc3e85391a21c5b4bd1fa33c3747c93e111114af0f91665888893a2d4a9)
closed_2_33)
set_option maxHeartbeats 8000000 in
private theorem closed_2_35 : ClosedState 2 238 (0x40000000000000000000000000014, 0x80000000000000000000000000001500500000000000000000000000000) :=
(br 102
(k 7 17 0x23a224508559ae24a468444a12f436c4490206389230479106224910c11124d44d88d2cc26a8c8bd1422bc5f850a92564e10618bd444708b70ad4a4609521c216e304c31052f433c60952374990e106126a3854118a182548992c41565b8c50c1504548992e423238494982648f90711324047195d0c91f230480a32384a5)
closed_2_34)
set_option maxHeartbeats 8000000 in
private theorem closed_2_36 : ClosedState 2 238 (0x10000000000000000000000000014, 0x80000000000000000000000000001540050440000000000000000000000) :=
(br 82
(k 7 14 0xe71ae2dc6d86a96634419e4045b9be364790cb26a3446ca120a91b67e8d31092cc6c95e31436427ca49a65887a90d0e74b45649895a2343149f1052c46ea421b23f4699011522c46786d9662ec484719721be6b93a0f51ae1fc6fac21b22744692221469823caf0864245d962354c1)
(k 8 19 0x1350a91aa224bf10d2e49485096e7e84a8928bf28461a120d14242e45993937cad0618b734c6f8848891f25690a0d31fa929010d31b6599051a24349106891d3f435454a1228c3545990d24443435467b222b49c891214b10658b337c8493a1be0d137c848d72742fc85109135434688c32221c6928699454f4ad0569fa5c82b50937434c6e962968574988a93f437c8691a2524c47d1ae0cf494d48b31f25689d1ba908868a49aa3d417e738589aa4283d4bb0e720a588d513e4e8589ba20a4f4a295a13a2b4448b127a4a87388912a1c65690d1ba4884aa520dd125110cb1722b46e8b34c47e98208916627aac8931494e44e4908f515ea28b28a326439c4b9592446e85944932c22c95304c50679512e4538fd09511a9887e8b910d2749aa5226238cad1ce0d72344f4832fa29c3c8f53144146d8b94641666a8fd15a5088290d26a3d45c8df2c4d9))
set_option maxHeartbeats 8000000 in
private theorem closed_2_37 : ClosedState 2 238 (0x10000000000000000000000000014, 0x80000000000000000000000000001540050400000000000000000000000) :=
(br 90
(k 7 16 0x3f46a91d1ce4b434c6b0df186424930e31ce6c88296b17e18237d472c437c738b71723e4a50d91c62cc8e8d31aa9a901109374344414a516e4043f5490af464544319492c4a10d918222c22c9715d5243e44693d186419553140ad162c68653647e8dd1a6186424829aa2ec9d)
closed_2_36)
set_option maxHeartbeats 8000000 in
private theorem closed_2_38 : ClosedState 2 238 (0x10000000000000000000000000014, 0x80000000000000000000000000001540050000000000000000000000000) :=
(br 94
(k 7 16 0x2c5090ab129224499fa2923448487e962404910df1162c4a90df2922c46d9254b47c8494c11a619468955159514658dd4844246f8949091262bcaa92236c9d09512e36c3e44989e21c2ed592d42527ea6a3141069e8c52424c4438c31b637c2b5353643f46c87d1a21b2848b5172284a5)
closed_2_37)
set_option maxHeartbeats 8000000 in
private theorem closed_2_39 : ClosedState 2 238 (0x10000000000000000000000000014, 0x80000000000000000000000000001540040000000000000000000000000) :=
(br 100
(k 7 14 0xb70fd1b25487e86d152a88568c50da518368fd4843d42547a8da3f4c10908b91944a8c50c52b45e86c8df1a68284f90d1a62eca52742949a89518a0ca828e70fd344679220fd2ec4a8a91a2274628d91ea4285344911639c3052526a5a8dd)
closed_2_38)
set_option maxHeartbeats 8000000 in
private theorem closed_2_40 : ClosedState 2 238 (0x10000000000000000000000000014, 0x80000000000000000000000000001540000000000000000000000000000) :=
(br 102
(k 8 19 0xa51ba0bf15a428af142868bd1790da1a2b298d17a5d86995904a2625345292a282374a92422f5350bd2f2a482944c8a14342fc549021424986e8a53445e89a0ad2ac578a923221c928498a32945ea0224a20c3d9491a2282808c30a93046e91229230c9c8408dd224524a53147c830d75071a6a26c8c90d1e4438658bb23cd91190db4b4868c11521a246486a4234c718d90cb2f45746c94a4e8518cf2123f4618bb08734434cbd14b2a44d4529b238cb10d926a254364bd0bd1dc364891f2156588c10d3274d5)
closed_2_39)
set_option maxHeartbeats 8000000 in
private theorem closed_2_41 : ClosedState 2 238 (0x4000000000000000000000000014, 0x80000000000000000000000000001550000451400010000000000000000) :=
(br 106
(k 5 12 0x1927e8a713a494212488b9142494a488b1863252d0fd30412232484a5a1ea8e8458d12e485)
(k 8 20 0x3f4ab28239ca495a6c9010c721a18e3e46595a1f227c9c8c717e494cd1b64c83c9013144b4444458db12a3c8c50fa648738fd30428c5244c9820ea3044c91618e365412e42826f899166364698f90994045c8739824e86c91d15923a4c8558c5282648cb1820c713e3a8e339c8506691616e2cc8c8c21322085c95d12e5590118219e3647c9923148d0829350c24587e9360bf3646f9f21ce4d45b8c53043648a89d0fe2bc7e996182809120f92e42bccb0d94c46d86d982202698608a7334234a08fd324628cf24440436d351f218237cb30e719e5c86795e10a3046292d2ac2ac6da122024c44c88d1a6568a486f9092cc9a8c519e929421b21fc8a86f8d9156474950fd2645c85689521437c848d912a4589292915a264cd18218e214e70c115a334a89420f92b45047c9724a49d0df3243345c89d1b22845386d982474890c12622b47c8c9244d1))
set_option maxHeartbeats 8000000 in
private theorem closed_2_42 : ClosedState 2 238 (0x4000000000000000000000000014, 0x80000000000000000000000000001550000451400000000000000000000) :=
(br 64
(k 4 10 0x1251863045fa2a3344952914e36ce7)
closed_2_41)
set_option maxHeartbeats 8000000 in
private theorem closed_2_43 : ClosedState 2 238 (0x4000000000000000000000000014, 0x80000000000000000000000000001550000451000000000000000000000) :=
(br 82
(k 6 13 0x2224344c8f920a354649fa1be38ccd09289f17e718b32ba3542fc9e95d3146797534c2e461822c4118a538a1111212988aa9926c8928c31f2404688b31a62e49d)
closed_2_42)
set_option maxHeartbeats 8000000 in
private theorem closed_2_44 : ClosedState 2 238 (0x4000000000000000000000000014, 0x80000000000000000000000000001550000450000000000000000000000) :=
(br 84
(k 7 16 0x1be4243e4cd1821923046f8ab2cc36ca723a2024a4718c928c4c4b90d317e31d2507a9322ac949a215628c688cd17229c5f8c71ce6c8718671464750d05c8c53e43f4c9182344d50cd19e28c5b8bf1752e44c4d916652905)
closed_2_43)
set_option maxHeartbeats 8000000 in
private theorem closed_2_45 : ClosedState 2 238 (0x4000000000000000000000000014, 0x80000000000000000000000000001550000440000000000000000000000) :=
(br 88
(k 7 22 0xb313632caa8c927a2546288ca8a18a4888d0952943144d8a122498894a6a2646a9fa1464047c91913910e9499a09737c738f91451ea458518bf1322ac8691a1c654473a6a1866689a89b2843f44f94a6c87e8d91b6146668d719e0c537c9f16e2fc6a95210d23a6c8cd0d92a4d1)
closed_2_44)
set_option maxHeartbeats 8000000 in
private theorem closed_2_46 : ClosedState 2 238 (0x4000000000000000000000000014, 0x80000000000000000000000000001550000400000000000000000000000) :=
(br 90
(k 7 17 0x5f89514633430488986151136718509fa4c8871021c61a25693923a9281f23a9462545387e90e4a53127a22a4a4719ea0f917e4c89b13e29c5b9520454c46189711619651832c455048e96215a2c44393d23a6a8db15517e2c4559010b12025188b0cb334a5)
closed_2_45)
set_option maxHeartbeats 8000000 in
private theorem closed_2_47 : ClosedState 2 238 (0x4000000000000000000000000014, 0x80000000000000000000000000001550000000000000000000000000000) :=
(br 94
(k 6 12 0x559b271828cc120238c5394539c364b10639ea5a86c8d125a2d48a87f1a6314910c724a314849421562845890118234ca9)
closed_2_46)
set_option maxHeartbeats 8000000 in
private theorem closed_2_48 : ClosedState 2 238 (0x80000000000000000000000000014, 0x80000000000000000000000000001554100041000000000000000000000) :=
(br 102
(k 7 17 0x648c31a62e435c848c9156244a69411622e4bd05c8ab33c448b12042242ecb912623c5ea7a15a37cc71c60b94348a85597a122224a71c64a898909282186424cf2f21564a8699021be639420931325589b2422245c9191c6234c5)
(k 8 17 0x1a64a4bb0911322b48e8f21624244a8a122c4246590a2124e94525a13d2527e869a4212a38c6a8db19e2ec910fd4e419e7e90951424a848fd1624e46d8bf242969721093f40da5646d9421424c8e316290834cdf1762e49710117638d39069a4237c6a8891621be5c8e321a488424b71fa2c4c72f446438cbd0e35444285ca7a2043546591225aa486191117a0d30e2d8a0a4e88ea2a22230c8a8fd2c414a27cd322222c8c86997a2646f92a1a64c48286997a38c6f95a08a20a31c7113215a848b71aa3f4a13041b6284fd02fd55304508db1628a8658fd0fd2c45c90a1725788e8fd17a1724e9010fd2843047e91525a449761fa1fa2fcbb26437c608af0af1be9082c4499fa31d292444698a15a16c31d690c71e431c618da0c3304929160c7294448991aa2325688a97a9c81b48c91d4546990a0c71b6568b117a30d4506d0d32f4679223142f4679721aa1b46d91a10134c8a8948db2b45f8c52bcc9))
set_option maxHeartbeats 8000000 in
private theorem closed_2_49 : ClosedState 2 238 (0x80000000000000000000000000014, 0x80000000000000000000000000001554100040000000000000000000000) :=
(br 84
(k 7 18 0x2746f91d0df4f45789905f8e638c849151864b46f98213e2645f8c5324468608df26a34cbd05e86f3047e9420c713a5651112a29c648bd1424247199a1023248486510617a5388912a28437d293542222ecfd06517a4f8a11661b65f82cc794b4b90c51423e4598629922341a6b09012f4564991aa56905)
closed_2_48)
set_option maxHeartbeats 8000000 in
private theorem closed_2_50 : ClosedState 2 238 (0x80000000000000000000000000014, 0x80000000000000000000000000001554100000000000000000000000000) :=
(br 90
(k 7 17 0x4148884592921a6982299514a2cc88a2a37c3f46b90919e5e8828d31f22cd212021c64346da3a0e324c599110e24044c8c931412471837c6b2fc38ca52e44c47c8629962eccd0b31c64546d8a697e324ad0e317a1fa9490523a1b63e49515a10e5c9521c64249086994a18a275231b6494a1)
closed_2_49)
set_option maxHeartbeats 8000000 in
private theorem closed_2_51 : ClosedState 2 238 (0x80000000000000000000000000014, 0x80000000000000000000000000001554000000000000000000000000000) :=
(br 104
(k 7 17 0x969662945e88f17220a49a121962dc4086917e17e51a2a22224433ca315e5586592a1722748a8890894e4cd082aa230a474750bd2244e847a923142f45f8b515e559821112ac628c110e254829521ae13a224cd26420a23c5f9824945994217a2fcd5)
closed_2_50)
set_option maxHeartbeats 8000000 in
private theorem closed_2_52 : ClosedState 2 238 (0x20000000000000000000000000014, 0x800000000000000000000000000015d4004100000000000000000000000) :=
(br 90
(k 7 18 0x1a43e8831362444345898235490833d49324454518d525a2dcbd0c912e6c849959192142564cf1121fa3551906319e2f4b7274494b68891424651d0d52622da6495a12126c6993210a284688a49a637c20c8e97a364950d51fa4d48e8608d117e2c4b70c74642c45f942528db)
(k 8 18 0xb11b22dc5482c46d99e37c6892a16e194868679421f46886f9821364248287e9a24a8990df224649aa0254fd46469850a5a444d51193446084f9924946390a1214b4928928b33444246f8cf30435cd917e3248d0b70c71222dc619824b46b8df0c91fa2fcd90c91761fa60861905494d5119136234649a24249d1250df4642dd1d09d162484d70499fa364ab1053241be274588bb41437d310d93249107e96d35c5f8689224c86492d23a638618b71aa4548ea222421b2274c911a22a8286f50417e234df122324418d92540f2274df0fd31ca690d23a1226a9425e89e92d0af284619050809825f8968419313648a8c1186474b70c737c304968c911624468892a0a1b2558688ab2cc454a12f413e2545095e15e4e8fd354a51151be14a6c82a97513a4e46c95911a688d5091272484ab0539b2648578d10bd2946490a0bf4b4a08c914e11a37ca5304ad))
set_option maxHeartbeats 8000000 in
private theorem closed_2_53 : ClosedState 2 238 (0x20000000000000000000000000014, 0x800000000000000000000000000015d4004000000000000000000000000) :=
(br 92
(k 6 13 0x468d514a25437c5d93e35c182a28bb2a25f8355b10d324c8a95e20a4742c43b8a112a6f97a16e2845d88e98218237c910af4043046d94a2125887e9a24e85ea821922fc4c4df1312ec6095a1be2744b88095e2fcb5)
closed_2_52)
set_option maxHeartbeats 8000000 in
private theorem closed_2_54 : ClosedState 2 238 (0x20000000000000000000000000014, 0x800000000000000000000000000015d4000000000000000000000000000) :=
(br 98
(k 7 17 0x6c8c70de13e2ec82a121b234c909921922ed450348d734c6c9561b20e22ac7d212484bf0c95541566c95118213e8494a1a6514608bf25417e639091b22ec6b94210d17e849452c4304849720bd2ec2946b9b24688a8589311f42849b1725a8c3)
closed_2_53)
set_option maxHeartbeats 8000000 in
private theorem closed_2_55 : ClosedState 2 238 (0x14, 0x800000000000000000000000000015f4000145000000000000000000000) :=
(br 82
(k 6 14 0x15e2ec8486b8c5324538364c91a6335110b31764d4d50599aa364ab19e192364849290de4c467869889444bd0db13234d1d0bd17e3146796e14e1a4298d90d92545d96219236c658b11b23549d)
(k 8 18 0x5d85586a8c7344950a713e1b2988d11764c88084a8d92328e8d111d4d4325110cd28a30d1513517e4646ca625883446a94123211e6d9112c4314688d51869686a86895e3646186aa2a55862a425086a8648a119a588ab06899227c558d94b48906a9a232c668c918a29a334b121a488648af1b23344044a94514e588c30d12325f8d723427c678d11b2196424b118e1b22c5190c5146354aa8c34749d04f9092625882acd5093334a111a156448869052442244898a5981569a8c529a514b109729a5544988499a4a4a10ab075284638345692225892a14e2c45d91a142344698d72743448891d19a4a45d91209d35c438cd324474618c93642c44e8a30e2344538bb264324678ab09518a65882a522922cccd244bd06486c97e1661d48c91d212828bd274324c70bf1b69886489d434b7))
set_option maxHeartbeats 8000000 in
private theorem closed_2_56 : ClosedState 2 238 (0x14, 0x800000000000000000000000000015f4000144000000000000000000000) :=
(br 84
(k 6 14 0x13a4a43c8a109d3440b125c9293a33c559b22941963445f93a33c529922822cc9a9aa0c32fc649211962846a9352f4488869291aa66905)
closed_2_55)
set_option maxHeartbeats 8000000 in
private theorem closed_2_57 : ClosedState 2 238 (0x14, 0x800000000000000000000000000015f4000140000000000000000000000) :=
(br 86
(k 6 13 0x80a92214588589050de4744b91531419a2fcdb21a6c8588c52f40a25590d25a424d10539b60c55a4b1282344639921b62c4649151b2344629421ae434202648691ae464c51664242fcd90cf3449d)
closed_2_56)
set_option maxHeartbeats 8000000 in
private theorem closed_2_58 : ClosedState 2 238 (0x14, 0x800000000000000000000000000015f4000100000000000000000000000) :=
(br 90
(k 6 15 0xab1262dc868a493e0a51aa3c952142444b322a1153446792a18d18e2cc549191e4bd079324344618d51264a4558cb1425788894112630c948a49aa252638a527427c5491516662901)
closed_2_57)
set_option maxHeartbeats 8000000 in
private theorem closed_2_59 : ClosedState 2 238 (0x14, 0x800000000000000000000000000015f4000000000000000000000000000) :=
(br 92
(k 7 21 0xd11093540ca9ea324345e8618698961644b84aa3a12a1282f48b234b111d162988232459092f44293217a3646599a10e264988bd1b233c64a6a0c9186a8867454474365351562f5250b719e5c46c8c314b4c5290bd0e2192488d10c92e230d112744646a8d91562cc31463996484a10d517a3142eca1192528868a516613e6a86a94e2f4488cd2a43246186b142484354ab2d44245d8bf1862f4ad)
closed_2_58)
set_option maxHeartbeats 8000000 in
private theorem closed_2_60 : ClosedState 2 238 (0x14, 0x800000000000000000000000000015d4000000000000000000000000000) :=
(br 113
closed_2_54
closed_2_59)
set_option maxHeartbeats 8000000 in
private theorem closed_2_61 : ClosedState 2 238 (0x104000000000000000000000000004, 0x80000000000000000000000000000410000000001000000000000000010) :=
(br 80
(k 5 11 0x494649ca1aa4a84499a1e25e857935304404579522b46b8d9)
(k 8 22 0x1e22c4828cf1863546482c44924a96817a4a94e2ac589b22342f46a8438b32c4649160f24c46d8c90c2232588d54e413d12a75a223649c8648d52bc9d0bd0788b130c988cb364404758b116e9c8314cb274a506c9162742f49a8d94e4b905892532c479350cb1d45286c9321ca949010cb1d6404bd1aa2e4b51251322fc5a8c509908e98a494811d62d49f0991b209d2dc314a5204648b923a1ec8d3341f43591d0bd29c29d511491b229c9b11d26a628588bd2d45c8cd13a608588bd186494a894523a4149c85f982324668e50b117e2325e85ea4a96875a02354890c50c115e3249b11218a1fc758db2229e95113d09b474808eb21a2f46491123414a6c8c51922cd191aa13d4a46c8cb2025a8728cf17e5c90a23a1ac9c85f8c55042f4830bd4d45c8249560b1394758cd2dc5a8d920a548618e51e21e24d89916a16a4648519a2c42bc9d0cd2a4528d71b22e4ad))
set_option maxHeartbeats 8000000 in
private theorem closed_2_62 : ClosedState 2 238 (0x104000000000000000000000000004, 0x80000000000000000000000000000410000000000000000000000000010) :=
(br 72
(k 5 13 0x2c45a8589862a46a8b920225a29ca690131429cc11923347290d)
closed_2_61)
set_option maxHeartbeats 8000000 in
private theorem closed_2_63 : ClosedState 2 238 (0x100040000000000000000000000004, 0x80000000000000000000000000000414011000100000000000000000010) :=
(br 82
(k 6 14 0xd9314689663943944799648436465a4a33c34c2348e9093146792124a4f84a8ab2f42446987b2d4424688e518a568f9)
(k 8 22 0x12d13a868bb1b24244f8c524a13e364629721562dc34c629722545aa2222234c274c515a344bf05c96d1252744a8ad204658b513d16e68a520b532c18a2d53d22a9490d17e3a8698b909f2d4d50d316e0e74445c89518a988c70eb136908d505d17232ca48c72fc282434b48f117e0695a1aa31cb52642d42dc4c8b526c47896a3a17e2d4d512d2cc890d103f93e3d4908c516a6585a8d11122b5290b5354910b722a2da574b092d1a2495110e715e6a86992d26c16e888af2fca91f21722746886881489f0ca2e51129a4086892a3643ace501e5113029292d0ea214728688c54c44a8b52aa9486c8e53541026285996e32c4c8d12fc7c851925111474498d91f25491a0f92a45c85f4229252749e8d9172a088513d2821d46c8f91aa3e85b84d9311f47896d2342bcb50f516e6885145b8bb2746c8445994f47c93224247416e4d95e3e4890af2ba5044c896912274688d9254bd))
set_option maxHeartbeats 8000000 in
private theorem closed_2_64 : ClosedState 2 238 (0x100040000000000000000000000004, 0x80000000000000000000000000000414010000100000000000000000010) :=
(br 96
(k 5 13 0x9f0628d32043a8d12fc2ecbd0bd564314728d12cc5242fc9f17a468e308d15238c868d318a52891)
closed_2_63)
set_option maxHeartbeats 8000000 in
private theorem closed_2_65 : ClosedState 2 238 (0x100040000000000000000000000004, 0x80000000000000000000000000000414010000000000000000000000010) :=
(br 80
(k 5 10 0x25a6a94917e1aa5988e8f52342cc8aa221725545a8d517e4c8599111764348494a19e2fcbd)
closed_2_64)
set_option maxHeartbeats 8000000 in
private theorem closed_2_66 : ClosedState 2 238 (0x100040000000000000000000000004, 0x80000000000000000000000000000414000000000000000000000000010) :=
(br 100
(k 5 10 0x15e5a84284e97a2547192926c23c19e408eb26c5996e3942dc4a8f51f2468a5)
closed_2_65)
set_option maxHeartbeats 8000000 in
private theorem closed_2_67 : ClosedState 2 238 (0x100001000000000000000000000004, 0x80000000000000000000000000000414054000000000000000000000010) :=
(br 72
(k 6 14 0x4586f20220c27d5d27225cd71f213a1f43e48caa22c4c706c94a2ac3e85a93e9a8234e31b239c6b87f1624d52d0c316a3443889f11a728cf)
(k 8 20 0x212569390f90e50e5464498b51ea1d8c20e326a678e70e734413625cbd23233cd75441a6538bf1ae3a825a25cbd4146888d1ca448378bd20a1c62b48b2128088288e9a217e468b515e2ec35c5691d19e2d47294e19e61873873a6a2d4469a620a6da7a20a2d415a7190a3944a93511d1ae22c848a71d5150bf18e21c57857a3241424c578e54f480a5215a31c35c5e93e1ca469b21ca0ea538b34c417a6d8d11764c4a082f4970a121c4089543439ce30a11ea2fcc72121ae4747c9461ce6c88a9664e8688a889d33c17a678b54b430c8d17e2ac33c4189b5243e46198e26a6987c9b63647d0848751b68e8a88751cab68a88cf1fc4355506897e2f48c8b94f43648c87f1d628d0508b0732424753d172394868d90d934ca71491b6364718e50bd29c438828fe5a8688f927234c679212743d48e9011ca5594a0c763435c8e89b25c1c52d09b27c2284a959126438578e315a7a85f89f2125286b91d4a4b1))
set_option maxHeartbeats 8000000 in
private theorem closed_2_68 : ClosedState 2 238 (0x100000000000000000000000000004, 0x80000000000000000000000000000414055514400004000000000000010) :=
(br 84
(k 6 17 0x23239430c9512e3c50d0c31b4464e716a21a4947c8679a24448d1151a64e8464e52122c26384a88d44424c9b2bc80825a728e7444718d12b255834c9d1ea31c3448927213a224e54746c905)
(k 8 18 0x1aa18e1ea688d902d8e7414b71a64e8126069aa3d4868e52643947593109b2748488a8f53643d45d9a2428688b31064d46b87a89112620a3e46d23c1ce36468875444598d71f23546d93a0c71b42446d93a3547f0728d54a4688348d929c1e44e89135c20c9a8f69e86385392214e4286191225238c9d045444af2d425a32c8090d3ac35467a1208f2d47589d2623e46a91d21a1aa4c9ca0d32d4988f50d3354d92341092ec619aa1965349a89d1ae38cb50cb2342da1fcb51aa4c86a89918e7287a87a96a35cd121a4a83450528239c524808991ea5a90d0d94d43ac6c8b530c0da5a89d21a234b704a8e33546d8b721a3652d04a8f523c9688d19e8486a8eb4743d44e88120246486a420d5504488af22a2fc758d9394a1))
set_option maxHeartbeats 8000000 in
private theorem closed_2_69 : ClosedState 2 238 (0x100000000000000000000000000004, 0x80000000000000000000000000000414055504400004000000000000010) :=
(br 88
(k 7 19 0xeb2121d6a68cf111292394bf06999e3e48a8e505f9ca424a916e5448c8d92bc15e698eb1b2468548c339c1965788d0c32fc4249699e1867a90a1961ae354849152745243e4951364444547c93a968698f5234548992d45345a925186186689294e424a4146893a1a23546ba9a1d6394a099e4243946397e16e5cca09511a62fd2d0e7364a10d92f21c4848d10993543446990a3d44146896a9e88e8d50cf26501)
closed_2_68)
set_option maxHeartbeats 8000000 in
private theorem closed_2_70 : ClosedState 2 238 (0x100000000000000000000000000004, 0x80000000000000000000000000000414055504400000000000000000010) :=
(br 62
(k 7 15 0x21233cbf18e2547c8678b713238c619ca19e4648d1ae1ae30c9e8cb1261c6468db2d44d4498a113a25411e6389d1f23948096a0d22745f9766a8728cb0d547467872a3217e414a90bf4c4d110509d28a2247296e3446382d4d522a908929461a2285191526c81ae3898e4443ac69a1a30c3646996e12a3648d11521430c638d1212354b50c74742dc468d716a5486aa0238cb1)
closed_2_69)
set_option maxHeartbeats 8000000 in
private theorem closed_2_71 : ClosedState 2 238 (0x100000000000000000000000000004, 0x80000000000000000000000000000414055504000000000000000000010) :=
(br 82
(k 7 18 0x3545f93d1ea1e23645f94e0b51ce6c8eb17e5b89a87896e2fc6a9a633c0fe6b8b51ea3548e8b30d916a9e8e321a618464eb0d11aa30cd913d1a22d492a12588698a69b21a64ea221d62d45b8db19e3e4828d51b254832c8d1b21e43647d27a2223551d0cb2d45085f9623ace506c8f523a3946da6a2846586c9665d8548728d530c1fc30ccf2ec950698d11225b8bb1ae4740e42388d2521fc6a8bb39531)
closed_2_70)
set_option maxHeartbeats 8000000 in
private theorem closed_2_72 : ClosedState 2 238 (0x100000000000000000000000000004, 0x80000000000000000000000000000414055500000000000000000000010) :=
(br 86
(k 7 19 0x1353546d87a98e09a9a6408e322a4048299e25a908968539ea4144d98621a3e49e8c32022a51d0618d71f22fc8081a468638812b238c1a6408f94344648d0d311a39d1d21410226455a2a4745d9014a431c38c5497e2bc454b32021a6868679861c66b88a97622a729420a7424559011222cc758e51ce6c82d4d719e1264349f14e6886b8eb10d5047a8bf18e1d6619621ca4149a90d23a19e4a4729763d4a5)
closed_2_71)
set_option maxHeartbeats 8000000 in
private theorem closed_2_73 : ClosedState 2 238 (0x100000000000000000000000000004, 0x80000000000000000000000000000414055400000000000000000000010) :=
(br 92
(k 7 17 0x10929a1ce34c9d20a2124a84996a12a2d4328f91f434cd50d51ea4c8a69ca0b51caa688493a2642d4a716e5289a8cb20a548729150a293a414738e52a51d03188b162245090a122229cf116a468728f536414a49c468e71aa6c8c70d539424c658b718e759314f423c458c70c71ae4b87a8d94d422c4e93e2a434cbf0cf1325d8e50551ca988368e5294ad)
closed_2_72)
set_option maxHeartbeats 8000000 in
private theorem closed_2_74 : ClosedState 2 238 (0x100000000000000000000000000004, 0x80000000000000000000000000000414055000000000000000000000010) :=
(br 94
(k 8 23 0x1d60a732c68a8a54427c6a9b214e8282c4d50f133c6b8d94b4364788f92b25a8868eb17e4446893a12e3ac3aca70eb15eaf8b54844d46191d20a0e220cb5264234a092d0752fc5a87892e564718d71b25486b86c95e928e70d907913a4b48e9d69885348ea6a2dc6a83c40d2ac6ba020292622d4d90d9116484e52024344848e9d65284c8a916a1ca6587599e404688a520a495490eb1ca3644186c94e4046aa7209d1aa38ce51d630ca11390791ca3e89b14e1ca4c86c8eb1ca3e4679165c81b232ca721a3c89d13635c0de29ceb1b25787596a26a1fca68af19633cbb1ce2e41fc9c94a38c95)
closed_2_73)
set_option maxHeartbeats 8000000 in
private theorem closed_2_75 : ClosedState 2 238 (0x41000000000000000000000000004, 0x80000000000000000000000000000500100000000000000000000000010) :=
(br 88
(k 5 13 0x5f8c911617e548b50cf2445b892a823847a8b90b92f439ca5)
(k 8 25 0x37432c4f4c115623c4989a8dd1c64096a1ba33c990b532430cc506e8b30e25246089f2d44c84c98a132518fa0fa166414c326218635d551c220a1c4708ca1f23849b202374374c92743746082c96a1b6374a70e32ac8d0b51923743246e866192418948c51ba27d1d0bf4942744f8bf1ba558e12a42225a8648e14a432c6e8e12a432cab2543846486094e2a48684653527a628b7061186559221860d21f4a097e0c12fc5999218270911202428f50a88b2374718b514e3843053d1112a4324628e12ac385010c913230488901214739121c24e4488dd0b32143045b8bf1c2a08d72e41c6608a09551225b8b90bf1923742fc7d17251851a8a5e826ccb1920931f4648cf2fc2f4b9202384d513112e2dc598cb1c633c6e8e72b4404a088697e1829882fc81106314288a7132928e120a1c2568f52841b62e4709821b638c94946186658e71aa0fe568648c1284a5))
set_option maxHeartbeats 8000000 in
private theorem closed_2_76 : ClosedState 2 238 (0x41000000000000000000000000004, 0x80000000000000000000000000000500000000000000000000000000010) :=
(br 104
(k 4 12 0x28c568c52221e45b85b94216e5a86b96239c5c8dd)
closed_2_75)
set_option maxHeartbeats 8000000 in
private theorem closed_2_77 : ClosedState 2 238 (0x40100000000000000000000000004, 0x80000000000000000000000000000501404000000100000000000000010) :=
(br 78
(k 6 15 0x21a4448a8cd14a37424c2693d2cc7a8528cd2e439cb109519e64832ca08925a8569391ce3845a94218627c5987095a548f1)
(k 8 22 0x12527a35c1c2a48cf244414c10498c14646e8b721a1c2a695a1ce15aa490d2ba18e2cca48e719a5b870a424c839c70966264869052a419a4c99619e39c6392d20a2e4668e11ba52835cc31ce2a4294b31ba49435c6e932538544708c32142dc2ccdd24c6585b91139c2944c89b14e6691a0b31c24c8c10e12a430ca525a15e1948a9729c83d4b718235c5785b8ad13245841a3218288833cf52322348aa721867090213e4a48696122a222528dd0549fa32c69102648384c31ae1865286091a15e7a8bb1ba1ba27cc92547881543746929a9286e9be12539c09949264528435252046b8668e11ba568578d71c24a9620b9124458b70c1172a48659921165287e9620cb2cc678a5172548608dd2547896a14622296867a4224228c709492b432c6b98219a374a71e215a4b4758d71c2548608ad2d424c5489922a4e45396e37ca1))
set_option maxHeartbeats 8000000 in
private theorem closed_2_78 : ClosedState 2 238 (0x40100000000000000000000000004, 0x80000000000000000000000000000501400000000100000000000000010) :=
(br 98
(k 5 10 0x6f8e71c22ec8c8868c3274638638e1182518eb0eb1ce2654d)
closed_2_77)
set_option maxHeartbeats 8000000 in
private theorem closed_2_79 : ClosedState 2 238 (0x40100000000000000000000000004, 0x80000000000000000000000000000501400000000000000000000000010) :=
(br 68
(k 5 12 0x1425d8c71215347385d94e0c93f47aa5a15d4e4609661663245092d16a888589ae1c2628eb)
closed_2_78)
set_option maxHeartbeats 8000000 in
private theorem closed_2_80 : ClosedState 2 238 (0x40000000000000000000000000004, 0x80000000000000000000000000000511510151500000000000000000010) :=
(br 74
(k 6 10 0xc311e35c7c8cb2b430c558af17e244c508d1323e4cd1d60c32b44d8618e34844c8a30e317e35c6e9112ccc1)
(k 8 19 0x6e91d05ea4a2b4c50c31b61ce5648c86fa921ae9e95a0949594946926a2f4619111c64284e46f8cf2023148c96e166404418c33347191a60839c8c95a1c6494494e71ae6083c8f9334304dd0d71ba1ce2346ea025e9021824747183790527a5145f97a2bc186454ad18237c469ce23a3d47c99a0a719a808f91be6e86198a44824a38c5981a658fd11931c6b85244d86b14e889051c6668618df28229c718b71ae6082b44492932c6088139c678668e33741c6568b31be29a578cb0f92dcbd0db18217a4498a488f109710619e6283fa2218a4684490d17631cad0b71462cc464ad39c11236cc115a3e42f4c521a6e83c86f28a5249e8889212b46e86e8db305051d60b730c39cbd1f23accd2640f532c9111230c4c86d8bb1464c45f98a1322321946399635cad0c53744146391d1867184447392130c1fa8c9f226c6d86b8bf204222234c324a1bc629011ce4897a3ac9d))
set_option maxHeartbeats 8000000 in
private theorem closed_2_81 : ClosedState 2 238 (0x40000000000000000000000000004, 0x80000000000000000000000000000501510151500000000000000000010) :=
(br 112
(k 7 15 0x18231413d124c11fa44860860a720c33d4830c11be2ed292b41765e8c51e23e8609351fa404628eb2142dc558a718a1f4448ad1e266830cbd20a16e514568e71fa414c1101334628eb24416e628c1112564234448692b4304a305195a6d8d7083334810cd1192b49505b98231417ca69023347593215a37c519311664149d)
closed_2_80)
set_option maxHeartbeats 8000000 in
private theorem closed_2_82 : ClosedState 2 238 (0x40000000000000000000000000004, 0x80000000000000000000000000000501510151400000000000000000010) :=
(br 80
(k 7 20 0x1ce048996a08dd19a5442649714639cbd06d8a32f4718e730439c6d8f94d4304468ad2823146e97618a3043f8448e34d53111133c18e274c517a52431ce7262375250dd21a2dd2d0d71ce1cc7c8335112f51d0cd1392044e8ab1ae708eb)
closed_2_81)
set_option maxHeartbeats 8000000 in
private theorem closed_2_83 : ClosedState 2 238 (0x40000000000000000000000000004, 0x80000000000000000000000000000501510151000000000000000000010) :=
(br 82
(k 7 16 0x9698639c8687e87e91211a8c8a336c1064e4909ce17a32c80a0a16c378cd1ba4c86195526215e469011ba454464bf3e47586f8dd1692f26d8578c704d22a5e8cf4442f44d8ab17e7c8eb2843e43f4868c35943084c8df40428c4ca2a1195948a8db272989821be2ec8c8828f51b66088927c334808af17a2cce1)
closed_2_82)
set_option maxHeartbeats 8000000 in
private theorem closed_2_84 : ClosedState 2 238 (0x40000000000000000000000000004, 0x80000000000000000000000000000501510150000000000000000000010) :=
(br 84
(k 8 22 0x80902618e10c31b66082f4c32727c8d79731ce1f450a221f237470a6218a39c6e8bd1c2578558891ba3047c99a098a32ba8af1ba384268c12a233438a52186374608cd0811f22bccb1111ba3e531494089444811c23045b9311ba1864947aa528e816e235111b6384b31f211a39c708cd2043e5311ba1961ec408dd2f4374c524418a719011ce2fc708709821fa304709569e830c5e9c6142314c123a1826e8e10e11ba474b35043f4598cd0bd0d665822511252374bf13d1b62fc7c9825281e46697e3226e8618b31ba4749b0cb1ba52a1a0c314a39ccb11a2647c8658e32b47086785699a948628f51c23e44f97a1ba3e45ea4a1be262658a0a52284bf27478905)
closed_2_83)
set_option maxHeartbeats 8000000 in
private theorem closed_2_85 : ClosedState 2 238 (0x40000000000000000000000000004, 0x80000000000000000000000000000501510140000000000000000000010) :=
(br 88
(k 8 20 0x990e72f44889b1c2808558dd1be3e4c506d8c526a37c491f2608608dd0dd5047c8ab2cc1ba1b49a8df11a608c51424b5250b71ea18a558af2523e4cd0c12523342f5351366b8508cd15629c948d71c26382cd250bb2b4609310af28d0d0e308a9563e5350631843e4609392dc3e48b2041ba314c11fa2dc3844852926c5a47c8df4d51d1e213628c708ab166334758d713933c37c5597e14e47471a4a54820a569325042846e8f9494334e115237c5f93a0b31c6568fd17e1063e4c113a1ae3746f9463aca5)
closed_2_84)
set_option maxHeartbeats 8000000 in
private theorem closed_2_86 : ClosedState 2 238 (0x40000000000000000000000000004, 0x80000000000000000000000000000501510100000000000000000000010) :=
(br 90
(k 8 20 0x11a599450a72ac478cf1051865144e8c538418a5b8491fa6084455906099647519112409211ba0bf4646e8c53e42cc318708b3244374f907923a3849ea925e812e6592630414e928cf20c448bc90d2ec7c94221a464284908f550421a489411122dccb1ae09f30c868dd1ea5984e95116627c5b8e71fe5e932179284678ab166384609190d71c233c739323e46e94a0f532c6794913638433c459051c29485e8f520a384a51ba0cb1245ba6218a7c9523c41f2908e107b264608bc93622c418a92923ac37d311251829a86094a58901)
closed_2_85)
set_option maxHeartbeats 8000000 in
private theorem closed_2_87 : ClosedState 2 238 (0x10000000000000000000000000004, 0x80000000000000000000100000000544150540500050000000000000010) :=
(br 78
(k 6 13 0x4143f46d9112b42a4628f91b29681d64a87133c7e8af1aa588568d5162518678f509f314434ad1b62c42c4a32cc2b47c89f0cb2bc2b4838f52cd1908899e2b46188895509a4b4c51ae90909)
(k 8 17 0x16e7e8fa10d494d517e4141aa7e9ce09f4346a8469050fa5486a90d2447e9820f91e2608cb1aa1d61262dcc112e354679226286289692117e7c84186cac2234549114344347c89b29a5b87a8c521a2dd290c51c64d43ac578a9182b88d723a4f86c86992e22c444a912518a1c4913544f45189114e4a5192b416e6a8f50548eb3547a89e0c12345b95e1b42bc498868d53acc50f52b44947a9fa5884d4a29aa2dc1ae609ea18233cc506995222c758a68f119e9095a21a6f9320d92b43f49918a15a314b120a808848bb23a4141526a8fd3042ec9a92526420aa492d2c40f62dc499291aa608589d61d6488d93142c45384189723a5b8bc891162628698d91ec4d47ca0a2526195a1492222b4c10ad14e35ca91f27a86c8d74048901e4d91d63f4cf17e0f2244c513d15a37c27c5699e6081e437cc10c14747544438c598b121a7a8354d915a34c8e8e730c95))
set_option maxHeartbeats 8000000 in
private theorem closed_2_88 : ClosedState 2 238 (0x10000000000000000000000000004, 0x80000000000000000000100000000544150440500050000000000000010) :=
(br 92
(k 7 16 0x6789290d0a71f2b895a0c50ca3d48d2ec29c7c97e1c66b839cd91ae315550d724c18ab08ad1aa51836486aa23e437d290da15a90841946589190ad0ad33c628d70d72c49d05150d2a2368df2648087a86c8df0d71648c8721be274650d919e4d8c509d2c495)
closed_2_87)
set_option maxHeartbeats 8000000 in
private theorem closed_2_89 : ClosedState 2 238 (0x10000000000000000000000000004, 0x80000000000000000000000000000544150440500050000000000000010) :=
(br 152
(k 6 12 0x6f8e709f10e25cd50d52c48286f95d2324147587c9462ecad0338be4a86ba5a0cf444568b31ae1966a93a1e22ed35)
closed_2_88)
set_option maxHeartbeats 8000000 in
private theorem closed_2_90 : ClosedState 2 238 (0x10000000000000000000000000004, 0x80000000000000000000000000000544150440500010000000000000010) :=
(br 66
(k 7 17 0x5b8d917222c808cf0a33e4c510d1562e4ac8911b6364659be0db1b26f8c52c44e4989111862c4950a31864445d93a0b133c5b8eb0e319e6288095e1e25f8cb18656833c4e88b16232cfd39c314c28678f95943e4591ce1ce2dca90718b12b46788e96e39d510cb1864a8548951623d43a93a19e6c9821fa2b42c48b1c63644a9a62124446291913a4d4438ab0ab1a6588549220c122c2c8c5474d5)
closed_2_89)
set_option maxHeartbeats 8000000 in
private theorem closed_2_91 : ClosedState 2 238 (0x10000000000000000000000000004, 0x80000000000000000000000000000540150440500010000000000000010) :=
(br 110
(k 6 13 0x1529287890918a948ab1622122a52d0b120a32c699293043ac6b8d32b415a549ea1d6544598f921a5c83e52514e1a63052d0eb2c43acb90eb1ae424ad1ea448488752b22123044a8f21969c88095a3d485)
closed_2_90)
set_option maxHeartbeats 8000000 in
private theorem closed_2_92 : ClosedState 2 238 (0x10000000000000000000000000004, 0x80000000000000000000000000000540150440500000000000000000010) :=
(br 64
(k 7 15 0x9492d2749291d09d35424a658698c12bcad0d523a2b4950791ae3ac6c8a894e2fc1824f8ad1321964e93512290860860926364af314122254c517e0f16345186297e2dc4a95a354850d34045244348b11215e62929046a1a3146a9b220a315212e4182314eb21a424304ad0c115a5443049d4a45c9ba1c6172628ad10a2741648912a374f5)
closed_2_91)
set_option maxHeartbeats 8000000 in
private theorem closed_2_93 : ClosedState 2 238 (0x10000000000000000000000000004, 0x80000000000000000000000000000540150440400000000000000000010) :=
(br 80
(k 7 17 0x1aa2b43accf0f122c36c950df1d6434ab13a1d67c86f9721aa414d90db0d53645b98611d3ac2344a8eb424354df1b29486a85c8d537c6b8dd29c7a8848569f2212548cf0cb16e6e95126a0fd5949a9663652d0a69b21b27e87e9a63ac15a6c8eb1be4246a93a1be2dc6ea5a5884344a9d613a3e46a9460813ac6c95e4d4658bf1623d4c5)
closed_2_92)
set_option maxHeartbeats 8000000 in
private theorem closed_2_94 : ClosedState 2 238 (0x10000000000000000000000000004, 0x80000000000000000000000000000540150440000000000000000000010) :=
(br 82
(k 8 15 0x5b85d94e3d46e8d50d531429c808b72cc3f4a68dd32c16e6f89c8ab2522ec5b8fe1521eaaea1a374791112c2364499a6202364628d510d1ba2eccb1a64e86a8cf16e13a628a90871b25d8ad1629e82cc892ca404a68d706ea7a494679961d6628868d327a4146293920238cad0e329c988d94b428c679051be5343145896e1be104388c5172908828d91f223d2d07a94634c678d91725686c8d31412a44693e13a559821222141b27e95d1ba33c790951628487c8d92bca1)
closed_2_93)
set_option maxHeartbeats 8000000 in
private theorem closed_2_95 : ClosedState 2 238 (0x4000000000000000000000000004, 0x80000000000000000000000000000550015511100000000000000000010) :=
(br 64
(k 6 12 0x23a7186a8ab0bf2b415a4f96e7588e95d21a32caa9012d415a2544c8b53c4c707ca226c8364688db15a2642cca53ac7c99a35c19a688db18638cf5)
(k 8 16 0x554a516a2b44e8db09d2022fc469350c33542cca522a7586f8eb2224244445b91d2323aca50eb21236cb50bf26a6a8698d54541f2658eb3343ac8487c99a454ad2644d42b91d0b718e3ac6f9322122126691d2940fe1a4a50f54f44d96a1d634c7e8c716a4a8338d30ba2fc3fa6219a2cc6d8718f24e83c8cb0df1e24c85a85d2ac94875a9a569a211627a23a27c4aa2a5244e9e20ad3acd3084a5a3545b95915a4648e9c60cd2b46a8d30eb2fc889b60cd2dc20c6d96a4744a9a21b66b9120ad38c4e90104a93a2b43c5351a28c839cfd1d6444254d32025a82b45a8993ac7a91920a638688db0d12b47c8c70d11b638cb5334869220c717e658df061a6a6685f9a22742648a8bf28c37c758f91ce5288887893e294719090a71a68e8f52b425c5f8d12ba4d4aa86694a27c678e72d4d9))
set_option maxHeartbeats 8000000 in
private theorem closed_2_96 : ClosedState 2 238 (0x4000000000000000000000000004, 0x80000000000000000000000000000550015511000000000000000000010) :=
(br 80
(k 6 16 0x1a64c94126a4446a86694a4047596a0cb4046787e9c61b65296621a21a888df0eb354af0db19a4246c8d10e74a432ca52b45d438c4693a22a8490d10d1be578d92ac102568930ad3449c8a70a315a948cf2dc36505)
closed_2_95)
set_option maxHeartbeats 8000000 in
private theorem closed_2_97 : ClosedState 2 238 (0x4000000000000000000000000004, 0x80000000000000000000000000000550015510000000000000000000010) :=
(br 84
(k 6 14 0x8d0ab19a9487596e434106848fd202364e30c721236c9a8f919e4082dc4c9d63d51d0f919ea085c4990cd29c8e8ab1c69e88490d1253349d0b515e1c69290d35436c578bf19e19e668b31b252905)
closed_2_96)
set_option maxHeartbeats 8000000 in
private theorem closed_2_98 : ClosedState 2 238 (0x4000000000000000000000000004, 0x80000000000000000000000000000550015500000000000000000000010) :=
(br 88
(k 7 17 0x186738f90358cd1d43e87c8d121c4c8658cd4a46a9fa09f444499011aa7885544c8db21a658f52d43f46a8cd01f4890e6438c30ea6590d4b4166354fd093334808eb0f919e579421be2648e8d10d71f432c7519e0fa2646b8d121a3d83e8d72945a8a136407c8be888c31662a4df1192bc1f45396a9886c84c8751ae668618df3ac464668d7244344668829862dc9d2b44a4618cd0a514e718db19e1c6928a91ae35539)
closed_2_97)
set_option maxHeartbeats 8000000 in
private theorem closed_2_99 : ClosedState 2 238 (0x4000000000000000000000000004, 0x80000000000000000000000000000550015400000000000000000000010) :=
(br 92
(k 7 18 0x4da324747a85695523a7c8438d119a26c9ca521a24546c8810e74744c8e30751fa265190df2cc9f0b32824747c9521be8683acb71fa1b22cca30e31a25694a4143f49e8f91ae6a87e8e70fa38c6885b8ea21c334689321be5990519e2fc6a9620d64745986c8bf4f437c8727225a588d74c4334b28d718e33ca08f91ea354a1)
closed_2_98)
set_option maxHeartbeats 8000000 in
private theorem closed_2_100 : ClosedState 2 238 (0x4000000000000000000000000004, 0x80000000000000000000000000000550015000000000000000000000010) :=
(br 94
(k 7 21 0xd30d32343f8d111631c1946a8bf15a2c468932364f11f24147383acd34c42c46c8eb222272444759324f46d8d52d418e3c8a8965112aa94d0ab23227cd11ea4349108a95a1ea2c4a311e354b91094941621e4429d63e46c95e0af202344a48b326a7588c8d3364929050d91e25c90d2941166943547910a758e31ea12236c9e8f51ae529520f528c4783c9aa2da344ad21a3e45592520a1d6528759721f22b46a8b72a4a1)
closed_2_99)
set_option maxHeartbeats 8000000 in
private theorem closed_2_101 : ClosedState 2 238 (0x4000000000000000000000000004, 0x80000000000000000000000000000550014000000000000000000000010) :=
(br 96
(k 7 17 0xbd1322fcdb1461b63c86d90e1a632c8e92a1a66b5293ac2f45f8a49a235c24c953d425a474eb0bd22a2d4f50f52844c4a08b320a4e95a0b51962649a9ea4884a4eb1ce264848d112929ccd0598d90c31d4668aa22c4c88d282494b11fa17e39c5385f87d252588d520a166559410db14e3545995e1622b4809052f4a9)
closed_2_100)
set_option maxHeartbeats 8000000 in
private theorem closed_2_102 : ClosedState 2 238 (0x4000000000000000000000000004, 0x80000000000000000000000000000550010000000000000000000000010) :=
(br 98
(k 8 19 0x1f23acb906a9d63e4812221be3ac409111c64487e8eb26254834cfd2644f47c88f18635c8e8b9364204668989322fd4506a9d69a83e44992a2dc3e4870771f29890519a508584659be38c40894881152554eb2621d64c4d91091b25546b8cd284a52021d63e4bd0549be38c334eb0871262ac6d8f925c2a47c96a5882c4949313ac7e9821113546b9350549be4c8758889aa58482919212528a4878a5a126528d72c48691518236c5e9220c12543c8912aa1d63e4cd17e1d6588cf1b635c8d)
closed_2_101)
set_option maxHeartbeats 8000000 in
private theorem closed_2_103 : ClosedState 2 238 (0x1000000000000000000000000004, 0x80000000000000000000000000000554001454400000000000000000010) :=
(br 106
(k 6 13 0x18a0f11c64249d0c527c275411429284c8788d3254668564eb274648ac8c919a509661d62844889b1f23246684e8df19e599522fc244548a12525c8f5)
(k 8 23 0x1963349a9291053ac16e4347199a4c85c81964142b0cb1862e4eb1f23c99a214910bf2b24146695222233c828db1c621a598c72324a8f505f9050eb2e4b70eb4644745c8cd1864f87ca62404738494eb1ea9a87891113227c6d8e7244c50eb1ea1be7c87a8cd474414668c51ce538718d119a1d6618f54a43d50d28407d2dc658df1e43146f8750da2547a8cd22cc90314eb0f623a7c9010c89aea081945f9d6668cb0e3515250eb2e43ac7c94203c4452fd0119a3147c9052a42222225348e8b2196429d6868e70759411ea5f8318c532c6ba3221a2643148c9d63d52906fa3a1e262878a52464464cb2ac444688890f64a44c9010ab38c868e728c3c4868759963e4545050e3284224c511d4e4444518bf30cc927412a718e742417234455a3a1f26684e8cb12a284758d1136619050f11b6628618d717e868549450e63ac7c89a98a33cc91ea4248d))
set_option maxHeartbeats 8000000 in
private theorem closed_2_104 : ClosedState 2 238 (0x1000000000000000000000000004, 0x80000000000000000000000000000554001450400000000000000000010) :=
(br 86
(k 6 17 0x3442222646d96e1aa5254d1254f45f8ab1a2758cf0534b718a758911367c8758e319a35438d2518e434434929151366f9920d53ac354f90c91f22ccfd0d52348694239c514638cf1ea355390db1362e4468e318a39d35)
closed_2_103)
set_option maxHeartbeats 8000000 in
private theorem closed_2_105 : ClosedState 2 238 (0x1000000000000000000000000004, 0x80000000000000000000000000000554001440400000000000000000010) :=
(br 88
(k 7 15 0xcb15a2544b8d50d724cf106991d4945688511a254f90eb1f24745689518e434a70bf0bf2e44a8ad0c92dc32c9f0c91c64b88d3f42dc718c7344186758e31fa35c9a8c709b2dca11ce1d635438c759ae2e53904aa32344508911c639d31)
closed_2_104)
set_option maxHeartbeats 8000000 in
private theorem closed_2_106 : ClosedState 2 238 (0x1000000000000000000000000004, 0x80000000000000000000000000000554001440000000000000000000010) :=
(br 82
(k 7 19 0x31435c8b0db1e4b71a27585688d3e424a758f915a2e43acdb29c24a3150511a18a508f918e32c5c9fa0873ac7c8629152845c9aa18e35c628a710e64837cf92ac738494eb1ea8c8718eb1863f47a873972588628cb16236c31ce31ce9e86b8e70f520aa88cd2a420a3349896e324808518b31924c47e8db3148c8414eb2e4688f51a64449d)
closed_2_105)
set_option maxHeartbeats 8000000 in
private theorem closed_2_107 : ClosedState 2 238 (0x1000000000000000000000000004, 0x80000000000000000000000000000554001400000000000000000000010) :=
(br 90
(k 6 14 0x9b0ca2fc869310349d3ac2121023e96e25c3ac4997e16e2b4a73e43e4464868d113e8e871a6a5887c8a72ba27c6694a404738a9)
closed_2_106)
set_option maxHeartbeats 8000000 in
private theorem closed_2_108 : ClosedState 2 238 (0x1000000000000000000000000004, 0x80000000000000000000000000000554001000000000000000000000010) :=
(br 94
(k 7 14 0x6893a172345390b920a4746896e19e538489660b94749a9290b920d310d51a2588518d5172314eb04191d16a28d2505b9ae3ac8e90e17e3ad3127a31c6a9f20b722c1aa219051161f25b9452745a9520eb2e4989410f1262504c91a61c6949390a2aa2549352b42ac1a28293116a718b91b63aca5)
closed_2_107)
set_option maxHeartbeats 8000000 in
private theorem closed_2_109 : ClosedState 2 238 (0x1000000000000000000000000004, 0x80000000000000000000000000000554000000000000000000000000010) :=
(br 96
(k 5 13 0x8d11e3f46d91d18a2b46886a8a714a5a88e8d31be4e8638a518a3546f942718e7)
closed_2_108)
set_option maxHeartbeats 8000000 in
private theorem closed_2_110 : ClosedState 2 238 (0x400000000000000000000000004, 0x80000000000000000000000000010555110145400400000000000000010) :=
(br 80
(k 6 12 0x36cbd17e2bc3144c878986988668668953ac5f8f50992325e9660bd3accb0828bd3ac7a8df22a314809820c7166758f517a36c3e96e1ce244578b717e31c619111b69a90d)
(k 8 17 0x314a08af13e3342cc80a6210910e428fa1014249505d8f24a416690aa219a4286f93a4b4a49ce09b2123144189e94e524b112918a544b286297a4e85899a2221dc638949112f46290a045a521e4711623142f509254eb0668af18e2ec618c50c520a5b86297a788db20430c4b8ab2921661f48493a16635c8c92a5041a46989507d2125991910a9a8c522a33c808fd30416218a3e84d06190a6688293a758268cd18a2f43046993a404f50e70fe5244a9090b14c434cbd3f4890eb0eb1f4308789152dc39c8b09692a102659a61112246998a1d63d496a6a1b6484698a73f43c47a8fd26a6690d2442f44985e9214642251d1092ac9a85ea0a0bd2426f8484b49662acd30c53045f9ce0c117a739311867584a909186474cd0e743499))
set_option maxHeartbeats 8000000 in
private theorem closed_2_111 : ClosedState 2 238 (0x400000000000000000000000004, 0x80000000000000000000000000010555110145400000000000000000010) :=
(br 70
(k 6 16 0x17627c82b625f4166628b71122648c861a7a2f4790af1164a9d61ce0f2224619d6264508d725236ccd06289517a75982202484df0bb1824945e89b0b7262598c534c39ccf)
closed_2_110)
set_option maxHeartbeats 8000000 in
private theorem closed_2_112 : ClosedState 2 238 (0x400000000000000000000000004, 0x80000000000000000000000000010555100145400000000000000000010) :=
(br 100
(k 6 14 0x448b10fa264b33ac2cc809ea1a62251109f0e71d6b88811761e24049d31419a7387d1329a84e8af18e524a10f52121866692a26a39c4f4c518e488314eb1ea176848788e72bc7e8758e72448d)
closed_2_111)
set_option maxHeartbeats 8000000 in
private theorem closed_2_113 : ClosedState 2 238 (0x400000000000000000000000004, 0x80000000000000000000000000000555100145400000000000000000010) :=
(br 124
(k 6 14 0x9518a51424a1215e1f4679821924c430469a5a428fd06096e2ac910d315629c5d93218237c698ab2742446784a9be5084b52103f479464851224c45097a12a37c89)
closed_2_112)
set_option maxHeartbeats 8000000 in
private theorem closed_2_114 : ClosedState 2 238 (0x400000000000000000000000004, 0x80000000000000000000000000000555000145400000000000000000010) :=
(br 104
(k 7 16 0x1d63f4a10509fa31c7591e0af2844b54d242428c10608bf1f25088115e21458a921be3ac5d8c30fd1f2558cb25217e609152744145f85f9be2ec554eb0eb31c990eb0fd3247391a0e71e25085f9211664e85f8bb26439cb1544474718e70bd0f25246492d3ac6592a1d637c638d70d730424cbf224242324ab0e32bc314648af1b65392522a43491)
closed_2_113)
set_option maxHeartbeats 8000000 in
private theorem closed_2_115 : ClosedState 2 238 (0x400000000000000000000000004, 0x80000000000000000000000000000555000145000000000000000000010) :=
(br 82
(k 7 19 0x588eb24a1764349894e15e3d44c98a324688788af21a508588898af109254909d6435290d32523451d1510c91a22eceb17e8a8458e74044b43e8d311a2fc6290d18e36c7e9824641be2ece718631d3d0df2624f4618c72121ce808738db24a8e8789664e911109092a527591d2226682d896a1237cf9)
closed_2_114)
set_option maxHeartbeats 8000000 in
private theorem closed_2_116 : ClosedState 2 238 (0x400000000000000000000000004, 0x80000000000000000000000000000555000144000000000000000000010) :=
(br 84
(k 7 19 0x132224468c915615e39c758ab186424c50579862ac6288938c34d110f50c33f44647e9114b52911909a2bc34c8d0ba3f5350578bb3f469a1a4543ac448579f23d425c4194e5e8424449ce3e4cd065035a224a4eb21a928a49250610d644446ab21d64884886111a39c8890d2546487a99a508448f118632c7a86f9211864448d19e25a4547e93a162324a524a68905)
closed_2_115)
set_option maxHeartbeats 8000000 in
private theorem closed_2_117 : ClosedState 2 238 (0x400000000000000000000000004, 0x80000000000000000000000000000555000140000000000000000000010) :=
(br 86
(k 7 20 0x738132a297a758544418c313223ceb4542323145894917a759421651125e9150d3314679224040c31e4eb48433c4a875a7a224598c7202668618930d30f21a4911429684b45b8951622ecd48e71061768c9d61ce33c990eb24c5994a12d39d3508a8f218a5252d3240b13ac9f25236c908c504940d3c4c90e72bc8a90927419220c498ab11e789a20c718a093035253ac2f4f512a2cc908cd21a1e2648d120a548f9)
closed_2_116)
set_option maxHeartbeats 8000000 in
private theorem closed_2_118 : ClosedState 2 238 (0x400000000000000000000000004, 0x80000000000000000000000000000555000100000000000000000000010) :=
(br 90
(k 6 13 0x28430c688de32424464a922949a86889f1665788a8b317a4e8688c12922c4828928c34442a468942166344348991525e9d61093246f975176634b89f20c927a274689d656901)
closed_2_117)
set_option maxHeartbeats 8000000 in
private theorem closed_2_119 : ClosedState 2 238 (0x400000000000000000000000004, 0x80000000000000000000000000000555000000000000000000000000010) :=
(br 92
(k 7 18 0x4d49490d17625ca49ea3e48c91d162848444e71f266813e5d8d139c7c91921a414c10850a206988a738855a4468c913d2523c86793124229d2d1311664f4c30910f22c46498a2623e4a13f434c2fc9088d1926f837ce72023c86990a1ce3e47e98252839cc11a633c1e45089137c3f4558c321232c2e8f90c525c8692a2b439c7c99a35ca90648bb37c568bf1ae404b5)
closed_2_118)
set_option maxHeartbeats 8000000 in
private theorem closed_2_120 : ClosedState 2 238 (0x100000000000000000000000004, 0x80000000000000000000000000000555444015100000000000000000010) :=
(br 90
(k 7 16 0x8f17a34c53826c539be2a25b9921ce2ac3a8cf14e4a505033c793f4758d720c33c434e71d64f82dc89172454678e71d6438528f90d31e238d7519220c3ac6494e49418cdf28c21a738609d63f43d52d4744447585e9fa38c39c84a721be6493a4841ea3ac4e9212f41ae2495638c64878a7a4a901)
(k 8 17 0x2444c84f931122264c10349ce11d1ae738f93043042fc71946758758e727a2ad0911114630c558d7324a50a6a4a2e48e8c121a3ac9091a0639d63e4a51ae3e8056758b722a3248494a17208128cf10c924a5786498e13e609ea428739011d61ce3ad090eb2124287a88514a494a487599e3243aca70eb38ca32422724943c49c9ea434912f410a1f49c9725746b82fc8291a214479490ea5e9310851264c45e9220909724289317a4d4559327e8698eb0c71d613e3ac750eb1822648505b94a9688d39c324718b725a4c4df0fd2fc37c608a541439c7c92d0911327e84c9765e9120d337c518848df1ae6083f4eb1a69087e9721012125e94920a5f85e9351322e426a2f4df3c4ab05289f17a264c13d413229453a6235cc718615d3f4638bb32c1e29c8cb324950759ea484182759212f43ad0d0b34540952fc4697a404fd1153e43ac7a95e1d631d1916913210e1dc4a9d63e48a8a52ac3ac7c9924249d))
set_option maxHeartbeats 8000000 in
private theorem closed_2_121 : ClosedState 2 238 (0x100000000000000000000000004, 0x80000000000000000000000000000555440015100000000000000000010) :=
(br 98
(k 6 12 0x1d63e48498209f23a609255244b49289f18e33cfd0c11be404950c71be484990759823f4968c92124e82f4eb2aa1d63e4950aa1d655857982404a30eb1322dd190df16e3e43ac5588d1cea49290f14e4608d3242404b5)
closed_2_120)
set_option maxHeartbeats 8000000 in
private theorem closed_2_122 : ClosedState 2 238 (0x100000000000000000000000004, 0x80000000000000000000000000000555400015100000000000000000010) :=
(br 102
(k 6 16 0x234448952824f42ac4a840a7a2344381822894e2e49e8ea314e72020f517a2fcc13ac528304eb30c7c8758f522a34c7193a14114629c629ce4a4908c32023c4719221e23d498873a4a4541cca099638c3ad190eb29499)
closed_2_121)
set_option maxHeartbeats 8000000 in
private theorem closed_2_123 : ClosedState 2 238 (0x100000000000000000000000004, 0x80000000000000000000000000000555400015000000000000000000010) :=
(br 80
(k 7 14 0x324c709c8c12fc639d64948285b8eb13214a35c5f9823143049d39c30410a788e74e45d8c94344e4124489ce2ed350c744419235cbd22a192538af0952224544e8754c49285d8b726cfd0eb2921463acc12221467e8609ea41439d252425a82f4c110a1d647463932294618d319637ccd)
closed_2_122)
set_option maxHeartbeats 8000000 in
private theorem closed_2_124 : ClosedState 2 238 (0x100000000000000000000000004, 0x80000000000000000000000000000555400011000000000000000000010) :=
(br 86
(k 7 19 0xc71ae0ea55824a6f9ae30441931272324e31011652021f46295e464324c726223c324479310772f49f3ac4245c8eb20a908cb0eb1f26687e86fa92434579112124148096a0c738d29149332454718eb26438cae90929a4c4828c917a1927e9250eb334888b5115434a107899a142638af11533c1d41689318a36c5589937c9d)
closed_2_123)
set_option maxHeartbeats 8000000 in
private theorem closed_2_125 : ClosedState 2 238 (0x100000000000000000000000004, 0x80000000000000000000000000000555400010000000000000000000010) :=
(br 84
(k 7 17 0x889090eb31c3ac448bb4743d42ea6a0752f25544c9ea9e92d0e71d6628304eb43422229c629ce6685f8c51924047596a41417e3247925a2224a8db1ae7e8558d72dc2e4314eb1964a48295a1823ac658c91be494578d728418a758889ce334578d308d1322b4649be4549d)
closed_2_124)
set_option maxHeartbeats 8000000 in
private theorem closed_2_126 : ClosedState 2 238 (0x100000000000000000000000004, 0x80000000000000000000000000000555400000000000000000000000010) :=
(br 88
(k 6 13 0x1f4668e6449150aa3122d48a93a17e5544a8d324a5c8888a71723348e88f4c416e3146ba120b9254298b51566f9c6047a2a0b266a2222a3352539c2f4508cd26a38c6b8e72642744d8e322a35cad)
closed_2_125)
set_option maxHeartbeats 8000000 in
private theorem closed_2_127 : ClosedState 2 238 (0x40000000000000000000000004, 0x80000000000000000000000000000555510001500000000000000000010) :=
(br 96
(k 7 22 0x494588db314698588bd1c4468588b721223431469a9225c450ab1b624c589291842356d0fa196474849052529a84f45e9d64d82e4eb4340b2314449d64249d10116626cc30629d63d4ad06d9e217a204f5254176738eb0f12544f90d26418a2dce72446f8f9)
(k 8 17 0x738bf18a4484f4408cf0e22b46d8ce10a112468db15a33c7910d254eb08121a2227e90520211127c4a9013acb90f51392526284d9054046784a4eb22a435190b71ea454628788ad18a6d8cf0759961d5191e4910e71d64d43152513d46463829cb28bf19c3c99e4c84145f919040a4a658414b7186629d613e15a6589518631cf521a0db3ac7a89513231c9497234c9d07398e3ac3ad010659d69488892516a4d53d0e71d662892a1a0c53ac314929193d49a95a0bb39c7593234c2e4228628b91b42c9350c311a26d290e72224f9be588f90890b92722ace72020b9444eb12128232c829192123f49905c9ea30c6b8cf0b11966f9223e4bd))
set_option maxHeartbeats 8000000 in
private theorem closed_2_128 : ClosedState 2 238 (0x40000000000000000000000004, 0x80000000000000000000000000000555500001500000000000000000010) :=
(br 100
(k 6 15 0x9a8b11724545e8424ad14631c5e8a706996e3049f39c948448bd1622ec808b53c41d63c8c11ea4546792209290a1dc6b9d64e87a8b320230c8484da6a474951f229a3d4968a718634c6f91d1b63e48d)
closed_2_127)
set_option maxHeartbeats 8000000 in
private theorem closed_2_129 : ClosedState 2 238 (0x40000000000000000000000004, 0x80000000000000000000000000000555500001100000000000000000010) :=
(br 82
(k 5 10 0x1222ac9485947936c658b106190a5246b86d9922c436cbd16a758f9)
closed_2_128)
set_option maxHeartbeats 8000000 in
private theorem closed_2_130 : ClosedState 2 238 (0x40000000000000000000000004, 0x80000000000000000000000000000555500001000000000000000000010) :=
(br 80
(k 7 16 0x234588bf3ac2422245893226cf50b889b39c7592918e475190254c139d350cf1624448c90131417a29c679ce84812a2cd753ac698db2d4968759212321e2589010649ce868b325a424ad05f8c316623ceb2941b629cb1061962598444b122a224b28b32f42f45c9292342f4a50b3414648598d72b4df)
closed_2_129)
set_option maxHeartbeats 8000000 in
private theorem closed_2_131 : ClosedState 2 238 (0x40000000000000000000000004, 0x80000000000000000000000000000555500000000000000000000000010) :=
(br 84
(k 5 15 0x1010cb1b6328cf0cb2e42624544ea223241dcc517a196538889352c4488649420b12acfd39c828f9)
closed_2_130)
set_option maxHeartbeats 8000000 in
private theorem closed_2_132 : ClosedState 2 238 (0x10000000000000000000000004, 0x80000000000000000000000000040555544000101400000000000000010) :=
(br 84
(k 6 17 0x27c539ea38c13d22a419c634c808f514e5e87395e2fc2fc5a87d254254cf06d89326a7387a91d3ac6783ada51ce7c95a1ea1969e92917e33c9694a17a494578cf2124e905)
(k 8 18 0xa285b8c7182578608da2644250d051929534be8b10b11f24f859a5a2fc8507a9822dc304f911d24a29c7c9461a6405112f46b87887d1661e26b823cf516228a86a121ce31c699052025384092917a4d45890d20a3e4b70f11a629c9293221220224c4f8b73ac24c851f20808d6738eb10226436c4c97a3e453a2a1d660936099166739865684d8758f5112524ad26a19e4148487514e948758f521a8883c54d1125045c8758c72b43e88a8ab2f4539f24642f4bb2025a836c6b8e2179544eb28210122ca09354543ad390f511e5149e90d18e1ae4348a96238c9a8db2d40db2da3aa2a27c6b8e316229d090e71f28c8759764a83ac31a024746b83c4b91561d68287d2dc17a2d4eb4444550d0934646993a09b30422a2fc9b2f2758459194e45d829c719ea1ec6189f21a848a0935166444698609f24648096a1c69882d4619ce3ad2d0d7232444868d3274a5))
set_option maxHeartbeats 8000000 in
private theorem closed_2_133 : ClosedState 2 238 (0x10000000000000000000000004, 0x80000000000000000000000000040555540000101400000000000000010) :=
(br 98
(k 6 12 0x5b86b95a4e4eb0cb0ad3ad091094044c8788991964a87590927428c4445188f1b4424af0f1274a523a21240521)
closed_2_132)
set_option maxHeartbeats 8000000 in
private theorem closed_2_134 : ClosedState 2 238 (0x10000000000000000000000004, 0x80000000000000000000000000040555540000100400000000000000010) :=
(br 72
(k 6 14 0x24a638c112a35c848a506396e3044b96a1ae2646384296e7583e54d25a0e323c3698e29a598288d31323acbd3d44d4598e715e414a90eb1ea32cc50c71ae618cf)
closed_2_133)
set_option maxHeartbeats 8000000 in
private theorem closed_2_135 : ClosedState 2 238 (0x10000000000000000000000004, 0x80000000000000000000000000040555540000100000000000000000010) :=
(br 70
(k 6 13 0x22d2939c39c9f0e72dc39caf05795a6d9d60b117e2dc9088b38c758b30eb2022944b95a6083689917a3ac718759622ec8085e9828483c4cb1664044a85b95a4d48e92d19e54919)
closed_2_134)
set_option maxHeartbeats 8000000 in
private theorem closed_2_136 : ClosedState 2 238 (0x10000000000000000000000004, 0x80000000000000000000000000000555540000100000000000000000010) :=
(br 126
(k 8 24 0x758c513618a658bf1ae17232862a0213a504808cb0aa2fc828f217a3a85e8e222a36c3a92117a44836caf0c51724249d12126c2fd2513e32c850cf0cf2e45f8b72022ec4746294d2c47d0c527a33ca08cb0cf0ee4058922a18a474578cb13618a9e90d0fc8294a18a5049e8bb21a36c990b90991f433c148d72949e8b74d431426a3e90d1323150121206d214b108b0a2184788b14e42144ca825685e8cb242404b505da022e41a65c9162dc2f492a3a19e2945c8bd1e22245895a4684343d89b23a36d7d05fa022f46291522c4345f96e4454904ea7a36c8a88a9262ed1911120a24c224bd0bd1622ed5113629c4f4c519e4884147928a13630cb88b120a32c3d93a09d126888ad1462eccf14a2d4a9)
closed_2_135)
set_option maxHeartbeats 8000000 in
private theorem closed_2_137 : ClosedState 2 238 (0x10000000000000000000000004, 0x80000000000000000000000000000555540000000000000000000000010) :=
(br 80
(k 7 18 0x455412321f46290926a21231cb29527181b45e89b0f638d0911614e60826cc72246d8a910d2e4588c539c304488849f24348092115e5290505f0da5942c4404c55c440462a425249a89a996112314bd09318a5686198e2323141655114a29d0509d2a4fd)
closed_2_136)
set_option maxHeartbeats 8000000 in
private theorem closed_2_138 : ClosedState 2 238 (0x4000000000000000000000004, 0x80000000000000000000000000100555550000000000000000000000010) :=
(br 126
(k 7 15 0x15a35ca52322cc39c5697a3c83d4a5166448658bf1d635c5293924221a294b32a42f4528528b30a32f4619d633c5492221a6983ac529ea5148e8b51a6464b104889b30c588bb11e31c699320f120c598cb24213e2f4b10cb23c4f4658d22d422c5892a10d30c5985116a424991111ea34ca52e430c1e23485117223cbd0b91ce464990464bd164ce9962124645c9621e22e45d8d3294a1)
(k 8 19 0x4e4a117e172a282c4ad39c1ae588458af2f4a28a71724a43e45ea6211633c9496517a3e4a523214111a38cd70e3112214468a71669c84688121a488c72dc738488f918e20c35c891524e438cab186274ad3ac0eb2b44a8b123a1f4f90b14c46b81f2a89d6519190eb2cc5c96a16a30c4f8bf1720a5172224519d64644ca0a3d4bb0438eb19e5045c9f24f4988908eb3d43ac7a9310ea4849294215912a28cf91d64e8234929f2434a505c8833ac73889132828910d719e569820a528a509312320c72fa504549054f43049d15a1824549729a2342cc408a92d4e715e33d1111d0711822cca0a1a2ac589451311f44f8638a10be528b91312322f418c3892e29c598a510530430cad3ad09))
set_option maxHeartbeats 8000000 in
private theorem closed_2_139 : ClosedState 2 238 (0x4000000000000000000000004, 0x80000000000000000000000000000555550000000000000000000000010) :=
(br 128
(k 5 12 0x5290921a30c31cd08a48b318e479452622042226f9291764e8b911a738c1)
closed_2_138)
set_option maxHeartbeats 8000000 in
private theorem closed_2_140 : ClosedState 2 238 (0x1000000000000000000000004, 0x80000000000000000000000000040555554000000000000000000000010) :=
(br 122
(k 8 19 0x1052121dc6586593e5284f8932042e48891217a4c45f9551ae5485f88317a23c44a2a1a6444850f918e46431cbd11e2ac8295a09f35c888d327429c8a9111ae0cb1d49f0639091f23a88f524618418571f23acbd25417625451a0a2322a4b589517e295150a711e3e4d30c72dc23a8aa625084549ea122b48896a1051f25e865a7a2544984e90920a3e4a913d17a274449764c87189507731a3e4bd1121a64e88b0b5292444c72442242a49511e2b48289905d17a9a8b50e32dcb1)
(k 8 17 0x284eb1f24448487c8f11a632c5397a1f20eb1f22bc5ca024f49091a042a3a2e4eb1462ec6993a07c8993ad1d0b917e6d93d2424a99e10123a7198e0e323a2a5012322f48a83ac7c91d36c38cc309b454a10f94d411a7c8b94242f51129411536c474a521a29ce30bf1c6758d32b430c4a8cf15a0fa4b452a7221a30c5b93d3ac8096a15528a4946988e89511e5a8aa94a16e2d469a6a7188886190e222465351a636ceb2821f25987895a58833cb688913226c849290db2d422c6d8991124a49a92a2742bca509521a588ad3acd7))
set_option maxHeartbeats 8000000 in
private theorem closed_2_141 : ClosedState 2 238 (0x1000000000000000000000004, 0x80000000000000000000000000000555554000000000000000000000010) :=
(br 126
(k 0 0 0x0)
closed_2_140)
set_option maxHeartbeats 8000000 in
private theorem closed_2_142 : ClosedState 2 238 (0x400000000000000000000004, 0x80000000000000000000000000100755555000000000000000000000010) :=
(br 80
(k 7 15 0x3a85a94b32c30cb90b91ce599fa0f2274638b50fd28cf919e1be4e45991121a9084e45c8cf39c6591d4241ce2e48c8513f437d211a6988474829ce92839cfd0f53e48e90d1a635ca90b10e237c928f923a0e337c4b8f5414679112b40da31c8c95a494488b51ae2e434c6b884a222e4fd0c73e4a5)
(k 8 17 0xb0a3249444931091242132699ae29c6784144c881282698464df2c4e7022c589862dc4c4588872422dc890891622d4528872424a90d08721a4c86b8b714a234988b521a489fa24a1864489917e35d153e42544481c4b50ab254528972448490d07938ccb05a9964946793517618e2d4869c618e7390920a5485892112233c12535c679be454a093138c0da20cd327238ce707c8cf11d186459be1fa909152648888691d2124448295256822a4396213147488aba2242145b9224d48688c8b119e5684890d11927224486aa24c4950b721a548848911367381c45885b91a2ac489be3d4889f208b3f45594a414b9))
set_option maxHeartbeats 8000000 in
private theorem closed_2_143 : ClosedState 2 238 (0x400000000000000000000004, 0x80000000000000000000000000100555555000000000000000000000010) :=
(br 117
(k 7 17 0x11d1663e439c39caa9151624a94909518e988a12526f834c6f8791462c4e71f227c4995a13511a3c8d315a15231c31cb126a9ea220710b26791521232c33c888c71c619e5f9420c71e52115a4c8254cb18e4b4869220739312ca5f8a137c658d32740f94e48b0cb1325449d2d432c33cdf2a21c64547d14e12a2c451935264b9)
closed_2_142)
set_option maxHeartbeats 8000000 in
private theorem closed_2_144 : ClosedState 2 238 (0x400000000000000000000004, 0x80000000000000000000000000000555555000000000000000000000010) :=
(br 128
(k 5 9 0xad24a0b129c508b91ce15e4545491d2b42b49a932274f1)
closed_2_143)
set_option maxHeartbeats 8000000 in
private theorem closed_2_145 : ClosedState 2 238 (0x4, 0x80000000000000000000000000000555555400000000000000000000010) :=
(br 92
(k 8 20 0x2a4538fe272132788b112a4785b8db2429689f17e7a8c70cb16e1967a99e05f98e2a4f904e96e28ceb29432c8c89914a2c42a4a69ea47431c6d8bb1567c90d2b421a2ecd31c64f48c8618c73ac559012d42d48693d2ba2646d85a9352122646d8ea21a29c528ad494234588c716a5081e24ea4a0af3ac8a95a294e335c5442444c89f10e1112c44f8992348c8853e47a84286d2421f465a5210a8a84f9211ea6786190d2722cc848c72224e87a95a12d13e30c4c9f23ac679152541213ad0d17e38c3e51129438c5f96a1214645390d17e5482ccc30f931c5b8cb284fd)
(k 8 20 0xc72144a9be0df1524a8b30fa4651111927a224e321a10114e7e8e31a633c8d08d41409537c3e9963e432d1d0c32bc808bb1a6075444cf1ae4e86f94a11137ca08bb23a404678a510d2348f06399635c32c679ce0f537cdb26420a4686b94a215390e7095272544598db12d484fd0fd2722bc598f91964691d2f219e699052841fa6191111e25c34d1527a23227cbf2b43f426c4a92121a6989f0569f25a515046887445290679a631c8104a9225544a47195a4e434d211fa151176849ae448638ad27a37c31d1d1ae5483e50914a12a598a91be414a10639962849089b1c635cb10162888a49f237ccf252ba8499161262ea65a320fd1ae32d750a322c5494211d2f26f9110bf20a5993a10e988414fd1054953d08a8d73f451833d750a127482a224a822d1513a3e44f4bf232569d6404b5))
set_option maxHeartbeats 8000000 in
private theorem closed_2_146 : ClosedState 2 238 (0x4, 0x80000000000000000000000000000555555000000000000000000000010) :=
(br 94
closed_2_144
closed_2_145)
set_option maxHeartbeats 8000000 in
private theorem closed_2 : ClosedState 2 238 (0x4, 0x80000000000000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
closed_2_2
(br 112
(k 7 16 0x11112e21c538cd3644886c976ba8669161291262acd90cd2ec8290127411e668909b219a6190528c0850f619c438c53a492850a9a294cd1b2578534cd1b25a8146968cb17633cc50bd2621d25792e1522ccb70b715a3a45c92921a4d8c908693623c448c51d24c42245495e444850a91723a4a50c92642e4b530425a9c8ad162244dd)
(br 108
closed_2_5
(br 104
(k 7 16 0x8c8d723a1ea668bb5d41262645f8e331c6691619a36c3354105b9424685d9563e4748d51ba608608cd2e4304668f91b62c48c8558dd232908bd0cd2e431cad2742f431c5b88d3d42424895626261866a3a1565c8d528c39c5d8cd1152746a8dd182182509520890ca11c288a91b624ce70c10b227c82956464334a10cd47446455976578c9)
(br 102
closed_2_6
closed_2_13)))))
(br 4
(br 120
(br 112
(k 8 18 0xa92424748687e8dd23429c6c88d24238ccd066a4a524868dd2442fc6f8cb0ab334950d519a304548bb2742548c8cd23a4942dc9128438c6c8dd2b4374aa842a9219e304952c429c6e8538d912e3745892a0523e48489b524514a11652b4bd04a88528c6a87112514629ccd0c120cc89210b7162354910972b4c50b11ba17a9a8710f9162508ad0b726a628d9129274b50e30d61b256939116254254629622f4b90cd1f224a374bb1a64342dca90d92e42b4c10891623e5350a71665a87c8ad2f4a50fd1762dcb88949121fa2dd4918a364c9)
(br 110
(k 8 21 0x12a2b4428d518e14e474599a208125284935151344bd0408bf146539012d42228a8d12020a31fcbd264186638e9292404689122622d48c9b211932c5a8b3212304354d113236c6c93a1a22ac4e8b31d236c6c8bd2842f48a93d2e43544486a8ea564a084a8b529c20c4e902628a49250b7174314689021a24c8db334304668b926a4945983052921236c9d1b21b28c8891fa16e2f4d50bd12a4d4ac98a4684f8b91d24b49a90111a1b64c84ca621a28486290916a5e9220971146f9ad0df2647488e89b13e4386192d1824e82f4658de1a48ea522324a4c50a710e314cd1292841be538c52e4b10c317e2dc5c8469622d42043598a4a44d49497a364a507f17a31426c9e93a2e49a8d91221162ccb10b7294a9)
(br 106
(k 8 23 0x4247e8c513521227c7e8ca98a588494618e90d4559150e6134a90c523227c5494124a568548b70578926294d0b31626f9420c937c268ad2242523142a47488a2c4a0b625d47e8c32124e86292915236439c94a42186ac85d94e1be6491a25a1925649a9221864e88109d23c3245d91a1562cc891312b2569a218e4f45c4a4a5227a54843a6a6143145395618a34cb1093152344539123648890a08b3146f8d31a22cc6489f0d12b4950d10d11be2cc951592448893d0d123434c9b26a1d22aca904710634c9d0c52846c97a0c535c35c4f92a1a2314468f217a4d44e90e13a6489a833212588df3044848a8b113a5342c46397a364990a4882b0e2389a9fa1846485e8d122a48830a8a166324569054c4b511125230a2ecc31322c45e8b512a1864947a94e668315291a62c47e8438e929c2c515242464574a90fd26429c6498249431c5b8a71fa5a89a8952326685b9192b2484464932b4a5)
(br 88
(k 8 23 0x20a648e31fa13a2d4cb08d0633f4951b616a6184a94116a4d4444c31d25f8d311926a4744d90933c1fa304e717e444b88e920a10e6795212a3f4be9011ea1d24d873a5212a36ca72f416a7487a9fa6741fa4a8b532c32cbd31c464738891d217e22c950bd40447453a2a4c85e8a90e72346197619e5247493d12a2447a9b226a2bc6f91d0fd4848a847935434524579a65283d4c30971265a84a8c72527e87a8bf22c4a49690523433d090fd2122347497a5085e8bf1fa2347a86fa821ea808a693230cad0990ea4f4a688911a30c4d9510df29c5448c90921a528bd2e42346792d0932aa608619be3a43a5150fd1d25e8a11152b4c50e71124342291911a2645c88ca6a3142346294215a528db1c6304cd)
closed_2_19))))
(br 116
(br 92
(k 7 19 0x6b9b2304364dd26a23c16e5045a8bb36435cc14f44e4bf05d8ba678c905a90527c8e8cf31c13a3248a90d4945a86c91a13a4c8d318a2524f4d51c6668698d918a3546688718e434950b726a24a6e84d99e5486689d12631c8284f97e23c4244ca1a364364b125c2fc6c8a0a9227a484b50dd23a5089e93218e4a8a939416e294d91ca5e86a4668b520a4b8b0976234648e517a374ad)
(br 110
(k 7 17 0x5e8889b20b13522dce51b2968728d9232a88658ad15e4e82fcae94118a728d9222428464750925741d4a70975444145fa822526286c93a6086c8b31ca4049296a38420444499252324518d9182384cd06ca22404679222823942cccd0b524a5785790a364a10c68b14748090521a548d5)
closed_2_28))
(br 114
(br 106
(k 8 25 0x5a8bd2849e8b70b53125a4790db07097a5094d196a48498e316a988718b517a1b6a485a9c222a36cc11f44186f86b87d27c5245b91636c6143291d2c45e9720e63843848314e3e4cd1050b936c5f850a621562fccb0b917a719121421b625c7d0c2162458e30db2d4888e1364284658930b15050d04897a1b66f85e9721ae2ec5c8e157c868cd26420436c888e20e119d4d0f22ecad0e315a4f4578fd19e2225584f9312825c9052a444424c8712216a1f55110616e5c8e13443e4968548f92ac5a8bf1723647094a17638c3089916a22a35c588e315a484390990e32d4889252b20e8e10db3f42ecd11252a49d0b90872ac7085ca3a2f43e4cd11d4b46590a11e3f49e88909f3042251d21a4446689d0e12b46892a15626c9a8678ab3042d498a4a4842ecaf0db20a384bd0e11c66691a0b54c4908d11961024e84f8bf20c6c89e92d1faa485f92a26a3f54d0bb234c9)
(br 104
(k 8 23 0x27c678e71ae0cf2346b87d1ba2044496a384234828e121a4886093d24a454539322224348a90516620a618e11ba5286784d10a574a09350e73742ccc109f1c24495212630c7085d9394a423c828e127c8a95a1ce204888449322946b8dd1c266831c70a324345a8dd0b52047393a26a1c43492929a3121a54106796e1385b90235c5245195a58839c929061cc2dc9a9212a24c88a8b120a498e10e116e549421ae16a4089911a19e508a51222c4738dd3644d4618e10e11864084d96253428c618bb1124698a15e32c384c31691b28292a23227c5b8811491ea38499162292335050f52946c97215111a9c89915221a445b51222228c8810cb254c9)
closed_2_35))
(br 112
closed_2_40
(br 110
closed_2_47
(br 115
closed_2_51
closed_2_60))))))
(br 116
(br 112
(k 7 17 0x17e2b45489089b0ea474bd126314688951c66686a9492023445a84a8db1a247a120e73446d866a922324a8a71663e45e8c928434c928b317627c1aa69a6a3d4568f918a2f4a51622e417e738c51291364988312a2945a8b907513a28e4495125c14a2495112e3f8628b50c51622f49314a9e8579ba324c1)
(br 110
closed_2_62
(br 102
closed_2_66
(br 100
(k 8 20 0x3941ca9a2741129489d202578968d72f4222478cf1ea35439cbd0690892f46a8e72bd3505796a1f24e90d1662f5250eb13a6882f4eb0a7304739361151ca8689d0eb2f499024d2d17a5a84e8bd5046890a13533a23c9185f07a5a839cc11d65e85e90a15e2f4479353942dc7189b274274d154415e7584b4cb1d62ac679ca1ca495510a71ca354689254840e22d4af1ca33cc11f41ca3545aa5a6183c55107891e2ac499354b44b44593a1ca4d42d48f13a544910b713a2f46a93528cc50eb05e9ca304a718a354438e70f118aa68cf0c5274a5053a8222c25c829d645426a638b5464ad0658870de2d4478bd18a38c38d3539417a968b53ac394539aa2b43945192930425a72a3239c8d)
(br 98
(k 8 23 0x11e2fc558af0f91aa5183f86993e166968579092fc3c5411ea4286192527a4d4364752d426c6a8af1c6548578688f12d43e91d152498424d51f218e7389e8e71365545ba3a262494b32742fc53853a3217e4249f2c223234c75a621c62fc932b44246a8699d60ab3c42ace527a4252d1c624c534d91ce46822ce50a73642bceb0eb26c739492f417a3d5590eb18e408688f924c31cb72c44c48e8639a6554464a096a39c9904c8ab31c8487d1ca26c6c9190b51865b4848ab1b29685a8c32a45ea220e7364354eb09f42430c449161ea5488488b1d6568759625282ace50d916a4e4a70d92aa3955d0a72822cc728cb1b296852a9a1d6424c70af2f4950b117e294a09554041ca31c7896a27a2bcc306c9022747291a39c698968f518e6a8db2444943ad4d22a16e2347a93a1ca31c5a93e5c85393913626a568af0e71fc4e81fd491ca4b48d08d2824b469a7a404234ae89f1063aca5159244c1)
(br 96
closed_2_67
closed_2_74))))))
(br 114
(br 108
closed_2_76
(br 106
(k 8 20 0x3ac7086d95f19a454a11a220a5445f8f10df1a23c8cd5a41363ac68a221a229c4d8d71c218e5b8c11d650ab20b713e254988a2a0a709010f216d2824891d20a8888890515e384d110d12a284639011a2608f15242bc404b51822225585a92d2623049a94216a2ac6f94a7c8708d119e4545d8718db2d4668454a1294789322221c432ca10b72ac4d88892a33c4b4418e13443e44f8e12b4384688e31364e8d71e25486d8f90db2f48a8bf0d723a36d110a51491962a4b518e47470a622022847e91512a29cc10fd20a688eb2244b4668ab1c22fc3845592617a33ca913138c1b650850982344719124447590a0f913ea485a88b2bc38c6f8db2842843452d0f236c850991c236c9b0af0bf2844d96e1c25e83f97513624c4f9052a4504ae91d13e5297217e484558f119638c1765589113e5387e8f92a42e43e8d12d42844992d234c9)
(br 104
closed_2_79
(br 100
(k 8 21 0x738e126a4c46186185fa6a38cc10e11764f48c85ca3a29cdf1ba18e27c6e88f1c239c9a88ca5217a5d9320c14644e45d8dd2642fc7a89119a7092a4340e2384c113d17e17e458a71ba6f8fa25a2f42fc73a9a204678dd1f21f25598a1511c2374a30dd1665886e8b329437c9495e29a53833d393147191a072194448bd0c31c6304a70c11465284a8a72325988695e1863144a956888f10911ba2ac7087e97238c5244a93111d28a619962c4788cd2740f67e88d0c533c5e9350dd2eca484593518a5f83889939c7c8484329123148686f93a658888bb2943f49a9823341969aa621fa474e1284146464a71ba314868609f21ba434708f9284a487c8c132c384628e319698832c678720948e8b10bf314950cf25a335290fd2224e8f12a419e57860a8a4c4588f90f92940ca2f5111c64e8b90c12cc18688921166294708b9264444951e22a4b5)
(br 92
(k 8 23 0x182204e70f51ae1ba7c95152435c638739223744089c92522c4b97a0b24045e8df1ae70830cb7182375410e31ce18e4643b932232408db0c33843846d97a4282755927217a1647c8915143c8dd0bd10a5649e8f51baa098a1c23147c94520a968808c515e3f46e94520a5886d8d713238ccd0608c724c588dd0b113a2f52512527c66a3a1c239c3c8618df16239cbf0f9334950809c23f4618e319a17e928c54c41c29c8c11ce37c4b8708c5162304b71011325d8609ae24a8e85b8bf18237cab0e11623f492a5a5086f8af13e3746283146ea7236c7097a3344d89e8f52325f9050709fa1c69293a1ae2f4ad2a438c6f8d718e2328e84d9ba22a374ad26215a3f4b10df284a51e21011c630c911ba1944d8a49194742847a8dd294b5)
closed_2_86)))))
(br 112
(br 104
(k 7 20 0xbf2ac5c8ad1622f4df0bf1ae5347e9a60fe32c8c90a1722cc1b4bd1092c47a8e3544444b28bf1aa39ca30fd21217a4e45890a10a5690514a3d52d0ad1be1fa648d519e4882e4df1a625a5687e9925a86f8ad0ea08f37c850bd1ba5a8d70b520a33c6e9229083545889d1562e4df2641aa7e8a520a17e414af1ea1fa5a9420a113e196558bd3f46986990a1664888e8d74b421c3b8851ae9086b96239c8918a0bf4c444888889274424a51c6374cd)
(br 102
(k 8 24 0xa30f22640608928493614cbc95514a25c4c85292618a1e4418dd17e514568a113230c6d33c434438868628ad595351aa17632c8f3641464c48d0c3156508a69312c424ca536c1fa4d8bf0dd29c2bcad16a1aa5e480942364a905b9824b4848cf1ba5242b46e9b62f22b4c51aa364810ff06a9a6474a90bb3642a46c90215a464db2244449a8891b223a28c7598a4044346083c956554c30d904614436d412323acad0d323a4646d96a4a88c88c8cb18a49479182182408bb15233c910425494741191e4ab24a9a8db04ba4a4d89a89b14a4a8a488916236ca10791423f4912f47c8608f117e1b2568808ad5345a86792a17a2aca7142374c90c5182142678808d94b40c64b9551aa5488894d20221c5797a15e33c608d91022f4559012941b6c68eb15e588448c91ba2f46197642425462a723e49d)
(br 100
(k 8 21 0x788b90a91824246c8bb2f41d41726f8d921c8d0b31b4828828a921a4a8f51091be3c46c8a32b44e4569210d711e27c738a31b4a509a9b23acc505e8df1b63649b1522545186d8a91b2568808bb2947a90a16e2f47e8b91ce4146d822d611724a53510514e4a96a0c1484365392ac2e45045c99e25437c9f0ab1726b8b29052b427cc50fd17a314b527437c37d411122542d4b309096e2554d0b516e6b85a8df4d4678f524414e698364ad22c364a30b93f43146793a508dd)
(br 94
(k 8 23 0x1090609f2478bf2320df474711091e22ec7d09f0931aa5f8c12322ec738f922437c698bb2a21ba96a520718e22249f1866c8588a91122ec484810dd1c65b8428e2364ad12d15a30c4b8f524a1e25f8d95043ac6e8f523a4646aa6a1352a4212448c315aa284ba42305110c313e2322dd411194a4252304892326585a9251c45145b95a1a66e8949ea488698c10c122c2ac7c91d2143644294515629c790a71561e4df0e71f237c6192213d3047e96a1451d4cb254364db0eb1aa494658f53141014945f8b14242544894915a7e8a28c53ac3ac4b88b2d4a1034c5d9669e88728a4b46f87e9ea1a6404a10970ea1be4a9012428886598a4e81623c9fa1fa315511e22023646295e1be18ca88d90bf2b46292e24c3ac95101274b90c51ba1be608948c51be404548d94b42bc7e93a09527ca68b715e364d30eb284a5)
(br 90
(k 8 20 0x1ea2fc2e5050931461f26c8eb0f92322fd45172628aa8bf18a2447aa524844a4314599022b4388b90ca4e8a48e3424414fd04997e34c6b8f51fa4a824cbf0df254ac87898a5887a9ba0ad29a4a4f927a5843f8df20a1f2698588dd24a4582598a3652d1b621215a6c8df0e3162404af1ba355350e71c63f45f85f9a616e3146ea6a4042b46f8d54a42928e90515a6182b48124a36d2d06ba7237c6a8f524a589420e71b68287a8df2e46e86f8d52cc36c968d929c2c46b901284a5)
closed_2_94)))))
(br 110
(br 100
(k 8 20 0x1b6738fd16233c598e3037d391668a8508972c4808f922c1627e8509ce3e5410659be68832cfd0db33421c9495e3e53d14513628c318d12545e8ab08311623a305391422ac568bd19a6c84345c89f1a22b4df1c63d46a91a1b216233cfd0679be38c9d0fd3346894a1561ce35cb11f21f24f8c717a1be6a8408bd1f24686f9a233c9107e8cf20a2fc8a9b2162738b71512724745990a1563e49f1291b63f49890d24a414a11012624a52d0d92f437c7191526c28c6f9221f26a8718d71ea5295209f1527e8988bf364c5)
closed_2_102)
(br 108
closed_2_109
(br 106
closed_2_119
(br 104
closed_2_126
(br 102
closed_2_131
(br 100
closed_2_137
(br 98
closed_2_139
(br 96
closed_2_141
closed_2_146)))))))))))))
end Case2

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro p hlo hhi r hrp h3 h16 hx
  have hp : p = 1 ∨ p = 2 ∨ p = 3 := by omega
  rcases hp with rfl | rfl | rfl
  · exact solve_one 0 (by decide) (by simpa [Nat.shiftLeft_eq] using Case0.closed_0) r hrp h3 h16 hx
  · exact solve_one 1 (by decide) (by simpa [Nat.shiftLeft_eq] using Case1.closed_1) r hrp h3 h16 hx
  · exact solve_one 2 (by decide) (by simpa [Nat.shiftLeft_eq] using Case2.closed_2) r hrp h3 h16 hx

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1.result
