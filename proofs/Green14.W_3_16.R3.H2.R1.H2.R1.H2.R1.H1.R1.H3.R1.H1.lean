import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Proof of Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1
-- Credit: @GusEllerm

/-
Branching certificate for Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1 (single unequal reflection pair at p ∈ [7, 8]).
Lane-parallel bitmask unit-propagation engine with mirror folding adapted from merged
Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1

def F0 (P0 : Nat) : Nat :=
  match P0 with
  | 6 => 0x3f7fffffffffffffffffffffffffffffffffffffffffffffffffffffffbf
  | 7 => 0x3fbfffffffffffffffffffffffffffffffffffffffffffffffffffffff7f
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
  · have hall : ∀ y : Fin 238, (0x3f7fffffffffffffffffffffffffffffffffffffffffffffffffffffffbf : Nat).testBit y.val = true → y.val ≠ 6 ∧ y.val ≠ 231 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · have hall : ∀ y : Fin 238, (0x3fbfffffffffffffffffffffffffffffffffffffffffffffffffffffff7f : Nat).testBit y.val = true → y.val ≠ 7 ∧ y.val ≠ 230 := by decide +kernel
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




namespace Case6
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 6 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 6 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 6 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 6 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 6 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_6_0 : ClosedState 6 238 (0x400000000000100000000000000040, 0x800000000000000000000000000002a440010000000000000000000000) :=
(br 104
(k 6 16 0x5589d1b2658c112227c3643388f122274548c71e4648dd0d918e1ac4a8a912627c6496e29c1b2658b71525f8a30d93a4394c5)
(k 8 26 0x1b25e8c71861ba2dca913a1ba30c8d0d31b2508639321a6528b31c206313a294538b319e384e916e4a834ce9106186478cf0469d22dc6798231c7906c96e0f234cc10c13a45986195233c910cf0cf1c25e8d91ba254364b71860ea30ca927c12a244749a63645b8c70730be284488dd152608608f256834c6c9d225409b34ce930c1d2294d319e4883645b2b4b514605b9366c8c31d2384bf09b1062cc70824cb719e3844c8ad0f66c8c332418233cb318e294548a116a30c578a31b22fce506c98228c24c5195a1ca649721ba34c648bf1ca28c34cab19e1ca5c82bcd32945b98a1ca2442c8e105296a384e90e116a5087497a1ca6085e93e1a6394930bf14a24cad07311a2bc508e11263a4b317230c518294af14218c5c8e1314364b732c2b45388f13624c598cf1ba30c34ca113e2a4518b918a324e7))
set_option maxHeartbeats 8000000 in
private theorem closed_6_1 : ClosedState 6 238 (0x400000000000000000000000000040, 0x800000000000000000000000000002a660090001511000000000000000) :=
(br 90
(k 7 20 0x6b9d2304678748c118e2fc990831262ec4d95a1263645f8e7274304638d71dc1c2638c11ce2ec478dd19e19c8504d8bb3646e8e11ae508708b90ea20c508bf1b2578a30e92943a46c8e12f42e4708a130c192608a32ac13a6c87498e2bc338569ca11631c4d9724a85585b0d624c518e9314364518e718e35ca9)
(k 8 24 0x1562cc508dd3040e130c5990a39c394a10e71ba35c5f85d98e1824d9521ca4f95a28c1ce3846e98228c31cad2641c2344850c1284578dd14635ce90e50ea2646189f15226c3048514e39c6886193a3745f85395a35cc90e7176182578dd14a3a46b8a33141c22146e9820a713227c6090e344638bb1ba568e90bf26c0ee5d8c71a2528e71466c86c8c71c239c598c31ae394364638d72ac394a118a28cbd0559d23944389f15a28c2f46c96639c2b4c90c11661b4739421d2384bf0e510a284c50d929427c528a11ca364af1a24b81ba6c8e51a230c418bb1ae39cad14618e35c398e1146748364e9146578c52541d22b46b8a52ec4b8dd18e06e9b2568e92fc738af14604d9b2568e932431c6e86d1665387297a3149305e8931ca3449d1861ae25c31c6193a56835cad1661b27494a1ba304990c31ae4a8e70d91323a4bf06c96633c5f8e7186508c91461d2394609561465784f8e5314b9))
set_option maxHeartbeats 8000000 in
private theorem closed_6_2 : ClosedState 6 238 (0x400000000000000000000000000040, 0x800000000000000000000000000002a660010001511000000000000000) :=
(br 91
(k 7 20 0x2ec6487297a28c5f8c50bb1c2394ad0689ca24c628dd1c221439cd90e52fc394ad166508e90bf1462f4398e50bb3249d0e118a324950568a13646086b12a3842ac709762fc738dd294394708418c92846e8951463a4638a51b2578344e518e618398dd0c730c3746095e2947087097e548d7)
closed_6_1)
set_option maxHeartbeats 8000000 in
private theorem closed_6_3 : ClosedState 6 238 (0x400000000000000000000000000040, 0x800000000000000000000000000002a640010001511000000000000000) :=
(br 101
(k 8 21 0x13a10e2ec638e72b4728d70638e5264748e10e1364a509d1ca5585589d1ce2ec950528bf394a10e91ae3842fc559b239cb90ad1d215a6c8b926c2944c8b91c225c508d115612e7286c8b926cc11861a2304708b31062dc748d90d92e46195e12a30c738b91ae2fc328970ea4f8728bb1b220c22cad02d28439c971d226c39c771861ca26c3b8e71724986192a1865782e49b13231cab2d4304678b91a23847497a0b515e418a517235c498b31d2628a3)
closed_6_2)
set_option maxHeartbeats 8000000 in
private theorem closed_6_4 : ClosedState 6 238 (0x400000000000000000000000000040, 0x800000000000000000000000000002a440010001511000000000000000) :=
(br 105
(k 8 19 0x4d81589318e3a4558dd2646186c89309f1d224c628ea1ba4c8732b42b46b83889b3a44c8ab1963948504d8c92b47492a0bb18a608cb04d89e1cc208851762d46295a254304e90ab30c7294209310e30c59942066284850dd264bf14616a324478950e918213c429422f46e86e8cf10a24cad0c115a3749f1ae15a5983a4cf16631cbf1ca314519521262645984d87b132374870ad2fc358318b313624cbb12a2ac728c30bb15632c5a8bf186748608e52a418c598bd0d62547486d1526294a0738ea264c10492aca7)
closed_6_3)
set_option maxHeartbeats 8000000 in
private theorem closed_6_5 : ClosedState 6 238 (0x400000000000000000000000000040, 0x800000000000000000000000000002a440010000511000000000000000) :=
(br 72
(k 8 24 0xdd34c5589917227c418739a222c598e118a394c10698d718a598691062645389b172344ad1460d1394648e714635cb70ad16e35c688dd13e26c5c8a32a42dc628d115639c6b8698e12745186b8e1192598a90d72945a8dd2ec1162dce51a6374519861a625c3443b93e2ac628698c52bc518a91ba2e45b9d21823943b8af16e2845a8bd0d32b434c9b0950ba2d4691c213a2dcbb0773a43a49f0558b5394c31462e4cb0ab07620c3b8a71d225c32ca513e38426c5989d0ca508ad0e1182324990ad2f45484b972374688a31ce6c8cf)
closed_6_4)
set_option maxHeartbeats 8000000 in
private theorem closed_6_6 : ClosedState 6 238 (0x100000010000000000000000000040, 0x8000000000000000000000000000430110106000000000000000000000) :=
(br 82
(k 5 17 0xeb11223c6d8771822d4728d5114498c51ce1a6658758e52cc518d7)
(k 8 23 0x1b234c728cf0728c519e6998e22c34c6388b1ba2344898618e758498912fc1863885b1162145e92e18a394638af17e4c8578b704522c3f88d0b718e3ac950af1862dc678bf2442bc9906e8564b83215e2dc658d912e4d85f8c31b23ac8f033c950ea2144488b18a1262548d196639ce0cf374298479d634c9d0cf1822fc4b89b18631c30c8f0b71a64e8e717a264d70609ae23c448cb19e3ac4d8c50b72bc3647597a36c364759ba4f8728c71d624c4787588f2bc234728992fc448bd13e1d63645e9ba1b231cd70eb30c1f42e88d186254479ce508618314933746789d17e18e394678c52646587593e0ee27c6c87f284284e72cc0b71cc608971b2394af1d61962bcbd07398e364728bd1124785b89b37418e478dd15e5086393a1b239c6e8bd1ae4f8db2d451824cb517e19e3188f11619e548c70af1ba6282fc9b15234c9d1ce2ccd5))
set_option maxHeartbeats 8000000 in
private theorem closed_6_7 : ClosedState 6 238 (0x100000010000000000000000000040, 0x8000000000000000000000000000430110006000000000000000000000) :=
(br 92
(k 6 15 0x4e88b1ae19c398bd09a0d92dc6293e26c1d65089317a3945f8d518a2448f0e52cc254728d516623c5e92e126374458c5294518e7)
closed_6_6)
set_option maxHeartbeats 8000000 in
private theorem closed_6_8 : ClosedState 6 238 (0x100000010000000000000000000040, 0x8000000000000000000000000000410110006000000000000000000000) :=
(br 113
(k 3 4 0x18a33c5f8e5)
closed_6_7)
set_option maxHeartbeats 8000000 in
private theorem closed_6_9 : ClosedState 6 238 (0x100000010000000000000000000040, 0x8000000000000000000000000000410100006000000000000000000000) :=
(br 100
(k 5 13 0x638729ba24c368728eb19630caf14636c3ac7d077186254598cb1ba4687593638c6783ac9b16e2d49d)
closed_6_8)
set_option maxHeartbeats 8000000 in
private theorem closed_6_10 : ClosedState 6 238 (0x100000010000000000000000000040, 0x8000000000000000000000000000410100004000000000000000000000) :=
(br 85
(k 5 16 0xe5114638bf13639c394d50d9264578e314615e648cb17235c124d3)
closed_6_9)
set_option maxHeartbeats 8000000 in
private theorem closed_6_11 : ClosedState 6 238 (0x100000010000000000000000000040, 0x8000000000000000000000000000410000004000000000000000000000) :=
(br 104
(k 5 15 0xd91ca528d517e1ca6985f8d327434c890e52cc4f8ab146324718e7)
closed_6_10)
set_option maxHeartbeats 8000000 in
private theorem closed_6_12 : ClosedState 6 238 (0x100000010000000000000000000040, 0x8000000000000000000000000000410000000000000000000000000000) :=
(br 86
(k 6 21 0x678bd1561fc738c70aa31431c8d17e2cc6e8e51b60d326c4c85519236c26c8d18a3a8498c91d62e44f916116274728cf1663644d8d3284394e30bf12e2cc4594a1162cc6289117e35c758dd192618d1)
closed_6_11)
set_option maxHeartbeats 8000000 in
private theorem closed_6_13 : ClosedState 6 238 (0x100000010000000000000000000040, 0x8000000000000000000000000000400000000000000000000000000000) :=
(br 112
(k 4 9 0x4f8528d534c628b91662f46e8a3)
closed_6_12)
set_option maxHeartbeats 8000000 in
private theorem closed_6_14 : ClosedState 6 238 (0x100000020000000000000000000040, 0x8000000000000000000000000000406080016000000000000000000000) :=
(br 95
(k 5 14 0x668e118a3542ec6f04f98a2746b86f1c2408b71d618a4c8c31ca1a2274428c31c635c6a8bb1ca528a3)
(k 8 23 0x1d630c1ca4c8930b5244758c51824685a8c71d639c5d8c10493146c95e049116538931923445d9aa12230c468d10c72048f0af1923f87593a13225c408910fe3446c8c113a38c618e735c3245d8c106095e324c31b223c3f84688f18e628d513a4a8274d718a394718d11aa39c9f0c91b227c4b8e30d2344728c31ce5b830c950af2d46884f9aa39c4e8274d91d65b9420c72d46c89d0c70ee628970628812345a84d27c72832c8d1fc5d86a8c7184284659a213a1962544e8eb0ee1bc6391a13a1e46293e2246896e38ccd1460cd11e468651ca25c718d704899a31c728e32dc1bc5a88d0c238c5d8c527c2d46294e1ca35c9919219a2ecd514639cb90eb1b22ec6287f19a38c2d4718eb394174468e519a1fc6491e0d1334508e32dc23cb907299a2e45a8d71aa4e8758b530c5194a0628810ca25caf304e1))
set_option maxHeartbeats 8000000 in
private theorem closed_6_15 : ClosedState 6 238 (0x100000020000000000000000000040, 0x8000000000000000000000000000402080016000000000000000000000) :=
(br 110
(k 6 23 0x1d6628b7334931ca29c458cb15e23c6489714a1864a872932186394b506116a5c83f8e511623c4c8971722946093a19a274a11ae12e708a3)
closed_6_14)
set_option maxHeartbeats 8000000 in
private theorem closed_6_16 : ClosedState 6 238 (0x100000020000000000000000000040, 0x8000000000000000000000000000402080014000000000000000000000) :=
(br 85
(k 6 20 0xc911e3646886590217c3346a92a1a4488728d52943ac7298635c394638d51d635c9d06690a5f84e8c512e6e8758d9264738728d92e41d6324851b2608e1)
closed_6_15)
set_option maxHeartbeats 8000000 in
private theorem closed_6_17 : ClosedState 6 238 (0x100000020000000000000000000040, 0x8000000000000000000000000000402000014000000000000000000000) :=
(br 103
(k 5 13 0xc70e52645c8dd0851764a85c93a27c578cd14629c6b8e3)
closed_6_16)
set_option maxHeartbeats 8000000 in
private theorem closed_6_18 : ClosedState 6 238 (0x100000020000000000000000000040, 0x8000000000000000000000000000402000010000000000000000000000) :=
(br 86
(k 6 17 0x1ca3643f8cd08b314334c118618a558d11c227415e4988d132314618d11c24f8708bb18e264618d11ae4086c8e51ae528728cd37416a6389319a384688c53242545d863126324cf)
closed_6_17)
set_option maxHeartbeats 8000000 in
private theorem closed_6_19 : ClosedState 6 238 (0x100000020000000000000000000040, 0x8000000000000000000000000000400000010000000000000000000000) :=
(br 109
(k 3 5 0xc115633c658e1)
closed_6_18)
set_option maxHeartbeats 8000000 in
private theorem closed_6_20 : ClosedState 6 238 (0x100000008000000000000000000040, 0x8000000000000000000000000000401800030000000000000000000000) :=
(br 117
(k 6 20 0x18a374618d3196264508db18e1ba448571822fc21c6385912e2544195a1aa498628991825385d93e28c6786d8cf14e2ec3185391a264bd)
(k 8 27 0x1121b4698314bf18620c538890d21cc3b8dd304186314e50c639c699221c629c628c31a6708718d5102334698e125c314668951c238c3b8891ce4d8728c7264394638911823847193e18e3944d88909b27c4c8dd1a6384a114618a31c708e31ba1c2334a92dc11a2fc6a98a304738dd0d531c708e313228cab0d319a3045f8e11521c62a477122224354448e11524c89f1ca0c21dc38c89126394ad0e32846e9761c63545d8dd1c21ba3947191219a3846e8891c6558c50e51ba3845489510218c4b8e32dc3846093e0c6384b51465e8608bd17626c394639422b4518e732425c2b4308c313e6a85d19219a25c618890ee3249909b1922ecbd1c63740ee5d85b1525b8c709b18638c608791763245b8d3284324a7146678448430be1fc5d8dd19e18a538970ab16e18c508a70fe21c7098e19e3749f0e518e5a8469c66584a84a8bd2347089713634c5089f1ba28cdb))
set_option maxHeartbeats 8000000 in
private theorem closed_6_21 : ClosedState 6 238 (0x100000008000000000000000000040, 0x8000000000000000000000000000401000030000000000000000000000) :=
(br 107
(k 4 14 0x234508db1a62646482f94e2dc5e8ab14632c718b5)
closed_6_20)
set_option maxHeartbeats 8000000 in
private theorem closed_6_22 : ClosedState 6 238 (0x100000008000000000000000000040, 0x8000000000000000000000000000400000030000000000000000000000) :=
(br 108
(k 0 0 0x0)
closed_6_21)
set_option maxHeartbeats 8000000 in
private theorem closed_6_23 : ClosedState 6 238 (0x100000000000100000000000000040, 0x8000000000000000000000000000416020038000000000000000000000) :=
(br 113
(k 5 14 0x7d10e29c4098e3945e87294a1162ac488bb2b45f84d94228c678d1)
(k 8 25 0x152738b505d8ce1444186d14230c3e85a93a29c689921b227c538d12640cd26c47976344608a918629c810a11b2304648c315229c8d0b50be254648cf14e3444f8e7354176508a911e29c6c9ca16e26c4e89f182344668cf102264508bb1927587285f0c91ca3e83f09e14e26c8d0e523cab02a4c333c1e8951b22ec2ec9d1a219e6485a8bb1ca1d62d4a70b52dc7d0b71a23248d0b711e6694a28c354548811922945b8c313e28c6098a1ca1bc39cd517633c39c678b5116244a705b1822ec6906a9562446092a204758638c5102274679921563245391a1aa324628cd1ce5295a13609b334b716a19e418668c10ba3643992a176408a70cd18220c539921ce26c7d1aa16a2dca11ca02a204418e730c30c538b51ca11c4a8c91ce5286c8d11aa39cab0c91ce5687298a5e85e8d514e20c3888119a344558688cd244334c10cd2b4334c50eb31c3946897628cbf))
set_option maxHeartbeats 8000000 in
private theorem closed_6_24 : ClosedState 6 238 (0x100000000000100000000000000040, 0x8000000000000000000000000000416000038000000000000000000000) :=
(br 101
(k 6 13 0x728c315617c5a8738b51364684686f13e3e8bf05593a13a2d48d0b51f4738d31a25285a89d18e2a46188b13e50830c5d9ca3ac7399215230c5286c96e1f44f98a097394bd)
closed_6_23)
set_option maxHeartbeats 8000000 in
private theorem closed_6_25 : ClosedState 6 238 (0x100000000000010000000000000040, 0x8000000000000000000000000000416014038000100000000000000000) :=
(br 113
(k 4 9 0x1861aa508cb0439ca528ab14633c688d7)
(k 8 22 0x950cf13227c539722fc34c9d06799a35c4e8a72dc2dc4c8d117e304538fa17229c8d0cb1b2344538c119e3ace504696e23c728bf17252833c930ce32c5b8d914a29c7297609b32c608d912635c528658d9234a904d93e14e308431222a44a8b91761765285f8a911a35c758d124c7295a1ae39424c4e97e1b227c688a512a5b85f8d31b2334bb0bb17e569421ca0e51444385f1ae29c4b8d3172658bb2ac518558cd0b71ca1fc478d926c5d83c89b1563486894235c5c8758d71b2468688eb15635cbf0bf26435cad2f41b2728a511e2dc428bf06c8be3e86c93e1425685b91a0f2234508831562fc6597a6185e89915a1d63346306995a3a89705e8ea4d8d90ad2741fc5388d27c27c6c8bd11a6185d8eb12236461839086274309521a22a4758c31b235ca10bb122274a53541fc438cd1a62542fc990ad176254eb0d31d6468508eb176394c30c2186608ab16e28cc7))
set_option maxHeartbeats 8000000 in
private theorem closed_6_26 : ClosedState 6 238 (0x100000000000010000000000000040, 0x8000000000000000000000000000416010038000100000000000000000) :=
(br 98
(k 5 12 0xc724c6c86b1361b25b8eb14a18e38cab0a91d614a6c9861ca3acbd09d1562a4cb)
closed_6_25)
set_option maxHeartbeats 8000000 in
private theorem closed_6_27 : ClosedState 6 238 (0x100000000000010000000000000040, 0x8000000000000000000000000000416000038000100000000000000000) :=
(br 100
(k 5 10 0x26c688638eb1a228c5d9261762dc688a30c65086086310628c758e51ae5e8608e530c214c5)
closed_6_26)
set_option maxHeartbeats 8000000 in
private theorem closed_6_28 : ClosedState 6 238 (0x100000000000000000000000000040, 0x8000000000000000000000000000616454078001d10000000000000000) :=
(br 86
(k 7 14 0xe33044c86b8b922c24c6997e0d32fcbb0bf1ae26c719561b25e85e8cf34414e608bd17e2e49f0d91a639c418bd284728738bf14214e5d8b912e3945588b1a238c6b94a0bd20c5d8d315212c378d705f18e35c3e89f29c2ec6994a2fcc3)
(k 8 22 0x364728cf1761365f8e312626438c678e70c32ec6b8d92f45b835c30c6d10e264678cb1b2538b71ca4a8a30678bf10634cc10c11ca5e8d716e28c6c9421ca3647387398218219c7187d13233c5f9ae28c6993a16e39c2fc3a8630d71a44a8771b20ea3643e8e730c3298232c2dc679a61ce34c658bf2ec1ae608b717634c9d0d138c3046588b1a22ec4385d9423644e9ca28ca50d30bd304304728b71a64e8394bf0f221c738bb12634c5b94a067986608e538c294d91ae28ca90cf1c62dc6c87d13210624c718d71b2548bd0a51c64582f4d918235c4c93e17e39c698bb1c6538a31ca5c85f8e718625c678a70c11726b8990a916e33c4c8e51a635c9d0cb1ce35c9514663830ccb14e39c6081f44e94a29cd113213a718d70c11ca31c4c8c31c635cbf17228c182728e71ae4d84d8bf1ce38c658d72f4ab))
set_option maxHeartbeats 8000000 in
private theorem closed_6_29 : ClosedState 6 238 (0x100000000000000000000000000040, 0x8000000000000000000000000000616454038001d10000000000000000) :=
(br 90
(k 6 15 0x5d8cb1a22f4718c11ca21c38ca70e71ae29c718d125c34c35c539a24f84d8b917621c4c8a51a21ae4f8e718234c7193a176264728e718638cad0d713238c618bb1ce32cc7)
closed_6_28)
set_option maxHeartbeats 8000000 in
private theorem closed_6_30 : ClosedState 6 238 (0x100000000000000000000000000040, 0x8000000000000000000000000000616414038001d10000000000000000) :=
(br 102
(k 7 22 0xbf26c688cb05e8c13444b8b710e1a4378d32742dc3f8cf1a63c85c8678b92f47d0750b70fe2ec498cb12e20cbd2542f45d8770bb2fc558d31a24c8678c11a62fc3f8d11965082ac688d31764c95a0ad0e24c98e19e2dc4a8930cf15a344990cf2f46095228c31cb504d07e1944386f16e2d42fc5b8872a4518930d6304698bb19e0691a23b92a2841dcad1b2528e3)
closed_6_29)
set_option maxHeartbeats 8000000 in
private theorem closed_6_31 : ClosedState 6 238 (0x100000000000000000000000000040, 0x8000000000000000000000000000616014038001d10000000000000000) :=
(br 106
(k 7 20 0x17e30cad05e85d2ec5c8c31062549b1a20d2344ab03b8631862fcbb1c62e46894a10639c688e50fe3341d4ab2a42ec5587f1ce3348b0d11321bc4d8d909b2f4548e314a34c9d0e51b239c6686c9724f8548e31863644e8e72843443445f9762e44f8729161a65494e17634c3946994e284b51ae15a29c5f8498bf2842846b93a34cc7)
closed_6_30)
set_option maxHeartbeats 8000000 in
private theorem closed_6_32 : ClosedState 6 238 (0x100000000000000000000000000040, 0x8000000000000000000000000000616010038001d10000000000000000) :=
(br 98
(k 7 20 0x1c631c73956254698b50c71c64c8638e324c2ac7f0b927c5b85c8e729c19a34c718d121c38c638f212c4d97e28c1a26c8930ca32c718b91ce528528a716e39c4f98617e39c668c30da2744d8e30e324c3346c94a5687297a1a6364d5)
closed_6_31)
set_option maxHeartbeats 8000000 in
private theorem closed_6_33 : ClosedState 6 238 (0x100000000000000000000000000040, 0x8000000000000000000000000000616000038001d10000000000000000) :=
(br 100
(k 6 17 0xcd16e2ec0765b8832742eccf0e31ca2ec3b8d719e3e89904b8731c6668c11964d8d10cf18e1bc2f4bb1ce538a30cd18226c718e5176344ab05f0de26c669aa03b1161845f30c33c718cd1362845e89d1a2568c5)
closed_6_32)
set_option maxHeartbeats 8000000 in
private theorem closed_6_34 : ClosedState 6 238 (0x100000000000000000000000000040, 0x8000000000000000000000000000416000038001d10000000000000000) :=
(br 117
(k 8 21 0x52899196678b51aa0d2344bd0d71aa34c6892e16a354688d327c17a35c4a8cb1726786d0bd16a4f87d1aa538528cf15226c2745a93e13e5396e1a21bc658990fa2dc344970d1196538d31ae5f8a30b91422dc5284995219e4a8a70a717a1f45f9325d8688d51963046c89f16e2d4c30d317e3646b95a0d51a21f4a719a21c568c317e17e4e8689362a45b8d31ae558284d51a632c4a8871522fc2545c95a2ec6798e18e2f46899216e2943687d14630c698ad19a31cc5)
closed_6_33)
set_option maxHeartbeats 8000000 in
private theorem closed_6_35 : ClosedState 6 238 (0x100000000000000000000000000040, 0x8000000000000000000000000000416000038000d10000000000000000) :=
(br 72
(k 7 21 0x738951563543f89d19a0e7364688cd2dc16a34c689ae3346a93e38c304528ad16e38cbb1460d91ae3787f19a548498e716e2ac6a8d30d527c518a91c65f8719ca0e327c3f8a517e2b4c307296e1ca5f8951ce29c38ca90e72ac38cbb16a1ca6199619618c3689514a19a3b8991a6354688668a52ec618a909f1522645b8c314e5f86c9562b4eb0a51863ac668d51ce18665834c5494a354bf314344518c316e29c2a8bb18a648cf)
closed_6_34)
set_option maxHeartbeats 8000000 in
private theorem closed_6_36 : ClosedState 6 238 (0x200000000000000000000000000040, 0x800000000000000000000000000050638af0a000000000000000000000) :=
(br 86
(k 6 18 0x35c338a51c238c6f82d89d1be35c3140f88d1aa1cc911923841c6628d729432c3999a1264a8e70911c25496e0c51ce6c92e2c426c66825cd519a3247096e234608df1ae1be588659c64f8a3)
(k 8 24 0x3c8cd26c3a89312e1c4d91423547096e3046f86a8b51b226c7193e16a738668b50b519a498e311e23438cdf0d539c35c608711c216e3549506f3345293a5984e8e30d710a1ce6c89d122334719661c6608fa28c08d3242dc7393e37c488428a11261f45a887334b3136364718a32240b535c668df2dc4487b1822641824a9aa1667381544786510e234d50e12d4388398b339c6f8328e735c418e327ca70cb16a274598e10b314e3344c9ce38c1ae5a8b311a264708d52540e62cccb1926f85a8931c6384a10599ce24c408e11c63244d83248b1221b4428e127c13e5399a25c8914658839ca50459b219a364851421121d4478e312e384932dc588354c913a23c668e31ce2446f852895126588c12cc2dc6a94e28cc50e10b32742e8b50c937c29c4e91a1f4478e31420e71aa658830b21c4478d91422d4648e327c37c9b048966628a50e114e2d4598e31be2944896e35ca9))
set_option maxHeartbeats 8000000 in
private theorem closed_6_37 : ClosedState 6 238 (0x200000000000000000000000000040, 0x800000000000000000000000000050638af08000000000000000000000) :=
(br 85
(k 6 18 0x1aa538771b24a89b1c60e31ae5b8d53142dc4b88d14e4486a8fa16e1b23144488638ca10479aa35ca9083192384c10c51662dc5a88939c1c626c4889d0863342b96e20c7089712a39c608d52b46f8a3)
closed_6_36)
set_option maxHeartbeats 8000000 in
private theorem closed_6_38 : ClosedState 6 238 (0x200000000000000000000000000040, 0x800000000000000000000000000050638ae08000000000000000000000) :=
(br 92
(k 6 15 0x6c8a51c23144d837cc5182364658d719a5b88f0e31ae538e70cb1921f44a8751c60d92dcd716a1be35cad1821c65393e28c29c738df18a35ca90c91ae38cab)
closed_6_37)
set_option maxHeartbeats 8000000 in
private theorem closed_6_39 : ClosedState 6 238 (0x200000000000000000000000000040, 0x800000000000000000000000000050638ae00000000000000000000000) :=
(br 87
(k 6 17 0x1aa3247086f8e138c7386f8610f6294498d51c23144d8c92c44c824c4498a28c4f8cb0c52c46490218a37c708e317232ca70c50ee184518910e22844c8891be32c4f8e11c65982b8811c6558d9)
closed_6_38)
set_option maxHeartbeats 8000000 in
private theorem closed_6_40 : ClosedState 6 238 (0x200000000000000000000000000040, 0x800000000000000000000000000050638ac00000000000000000000000) :=
(br 93
(k 8 24 0x29c2bc911c6384c519a2741663c9ce2a41aa628f61923842a4b724c65838cb71be32c738e21aa26c5389d15239c708fa1be274548a71b232c738cd2244c82ccd51123642f8cb1c62642dce71522741aa4e99a324950d51ce334538a91c238c9f0d91121a44189f1c6264598cd196508a307519a23c708e31ae12635c950df2845196215e39c668d907527c4787194e294548d72e419a324348891ce5b8628a93542dc7194e15e6f8b9146384ab0e31c23642246c8d50f2438a91060d70c4308cb152224930d71aa4c87b1721b25586b96228cad)
closed_6_39)
set_option maxHeartbeats 8000000 in
private theorem closed_6_41 : ClosedState 6 238 (0x200000000000000000000000000040, 0x800000000000000000000000000050638a800000000000000000000000) :=
(br 94
(k 7 23 0xad0569aa364648cd1c25d8738c919a598e30c91b238cab0b31c63b8a308d1c61b226c288e310e324428fa2a4738708b220c2a4a11161165686a96a28c9f0a11ce2545689911a26c708a31b22ac9706a8df0f62cce708d1ce1c42cc3308e1cc5a88327c3344c8df1c25d8668830ea2ec6f95628c6c94e0bb37c558d5152364718a713628cc502549f12e658ab18a39c538a51b228cb90c509515a418691662ac318991c61f45c8c9146364af)
closed_6_40)
set_option maxHeartbeats 8000000 in
private theorem closed_6_42 : ClosedState 6 238 (0x200000000000000000000000000040, 0x800000000000000000000000000050630a800000000000000000000000) :=
(br 103
(k 8 23 0x35c10432cd711e39c448e319a5a87385a93e09f32c738fa1964b97a26c70837c9f0a61b41be4f9163844484f8cd26cb90b919a3044d9320e32d4738e12841066f8c129432c538a511e2244c8b90c10f623c4c8b926c4b9621be35c3d8410aa3344282c4c11be4d86f91e62827cc119637c37c709720b937c6097a28437c608d729416221932364af1461b232c5c86d0d21c235c870c51123b8e30851262d4348cb1721c64b92a12a35caf0b910e508a32dc1c63849f0c514a29cb116e35ca90e11423645c8991ce2242a49b1c628cab0cb0a90ee4a8d719a1b25b86b95628cbb)
closed_6_41)
set_option maxHeartbeats 8000000 in
private theorem closed_6_43 : ClosedState 6 238 (0x80000000000000000000000000440, 0x8000000000000000000000000000700f400002fb082000000000000000) :=
(br 103
(k 4 9 0x568af1be38c1c64a8a115a2bc5296a2e437cbd)
(k 8 23 0x19623c608bf1be2ec1c2394c71ba2fc5a8c111e36ca106091e57837c8d172384718bb0de30c588608dd162579520dd224478bf1823845c8728c12841864797a5285e8c714223c6d8f21ba17e284708bd15e4688f1b63e83945c8c132c32ce10e11726f90607523c578570c61bc31c6f8e31865288d314026338a518216c5a83a8e31823846d8bd2a45795a0e119638cc11be3746d8588e317e0d6568df2f42ac6d8c716e30c659ca1c238c6d8df09a174c51fc284468e30e311e2dca518a142384df06b32c30c658e11c61be6086d0e32d4ad0558c339432c6e982549160ad11e2bc6f9820ee23c589ca1be394dd0e52cc32cb90df36c3845a8db1ba5e92a0dd3046f88d1b6162728bf0a911a2dc5f8e31be568374e51822cc3c8df2f423c6d9721166294e0c11962fc538d217432c7516e2c429c448772b43044188f1c2528478c71e4578658b116e2bcb50e506630c5b92a36cc9))
set_option maxHeartbeats 8000000 in
private theorem closed_6_44 : ClosedState 6 238 (0x80000000000000000000000000440, 0x8000000000000000000000000000700f400002f9082000000000000000) :=
(br 73
(k 5 12 0x5f9922d45887d1c2608bb1be18e2cc5d8df2dc304dd0c116a2ecb9)
closed_6_43)
set_option maxHeartbeats 8000000 in
private theorem closed_6_45 : ClosedState 6 238 (0x80000000000000000000000000440, 0x8000000000000000000000000000700f400000f9082000000000000000) :=
(br 81
(k 0 0 0x0)
closed_6_44)
set_option maxHeartbeats 8000000 in
private theorem closed_6_46 : ClosedState 6 238 (0x80000000000000000000000000440, 0x8000000000000000000000000000700f400000f9080000000000000000) :=
(br 61
(k 6 16 0xc30df1ba24cc1142234518db0c71e436c7285d11a628558951ca1c4518a11b65a8638df0a220c538e51462cc6d86b2f46787199617e2bc17a548b515e294509ca28cc90df18a36cb9)
closed_6_45)
set_option maxHeartbeats 8000000 in
private theorem closed_6_47 : ClosedState 6 238 (0x80000000000000000000000000440, 0x8000000000000000000000000000700f40000079080000000000000000) :=
(br 79
(k 6 13 0x17232423c638bf17237c5098219219c5f8dd19e20c3d97a16e2e46f8bf1b672838ca10fa224468c931438c7088918220c6e8c92bc3047087b1b65a8a3)
closed_6_46)
set_option maxHeartbeats 8000000 in
private theorem closed_6_48 : ClosedState 6 238 (0x80000000000000000000000000440, 0x8000000000000000000000000000700f40000039080000000000000000) :=
(br 78
(k 7 17 0x18a1ca618bb0be1a43e8658a9384718659620b337c659720e130c6d8931621e42f8b92b427c418ad17e1ec498c71623145087097a37cc10df1963044f8e117a1c6588db2d4176658df0bf30437cbd2943042ccc317227c528e31c26e8a3)
closed_6_47)
set_option maxHeartbeats 8000000 in
private theorem closed_6_49 : ClosedState 6 238 (0x80000000000000000000000000440, 0x8000000000000000000000000000700f40000019080000000000000000) :=
(br 77
(k 6 13 0xa51c237c518658db2d45c85c8af1ba28c5a8cf1967287286b18614c578610b61fc478df314394678b51262245c85b19258836c568c917e20c6198e3945c8e113a28cbd)
closed_6_48)
set_option maxHeartbeats 8000000 in
private theorem closed_6_50 : ClosedState 6 238 (0x80000000000000000000000000440, 0x8000000000000000000000000000700f40000009080000000000000000) :=
(br 76
(k 7 17 0xcf0cb2e43744789b15e5286f8e515e708791460bb162678db2d413a6f8cb16a628e303f9963847189311e2bc6e8b514637cc10e11c628c478af1662d46f8db1ba1762d4c52a40d66f8a308f13e608719525e830ce517a154338a332408616c3c93a1865484996a1c25789b2b41866f8c119638cab)
closed_6_49)
set_option maxHeartbeats 8000000 in
private theorem closed_6_51 : ClosedState 6 238 (0x80000000000000000000000000440, 0x8000000000000000000000000000700f40000001080000000000000000) :=
(br 75
(k 6 19 0x32c628db13620c718c713e29c18e6f9621e46e8c90c911e384558649ba37c5098228c37c608830f618c4c8c913628cbd0e317a31c31c4999228c658db2dc3245a8cb0f2304518e32e426c648b31c636caf)
closed_6_50)
set_option maxHeartbeats 8000000 in
private theorem closed_6_52 : ClosedState 6 238 (0x80000000000000000000000000440, 0x8000000000000000000000000000700f40000000080000000000000000) :=
(br 72
(k 7 20 0x569ca1fc6d8dd162384cb0b71be608930c11965f8a30891b63745e8931622545195219628c4b8dd1825c8519c61be1665f8ab17a36c5c8a3152374bb0e52bc1ca658bb11a2dc6f8791262cc708bf13a1b65c94e09337c608e11162a42a4e50a52242cc5c97a628538b10cb394c9)
closed_6_51)
set_option maxHeartbeats 8000000 in
private theorem closed_6_53 : ClosedState 6 238 (0x80000000000000000000000000440, 0x8000000000000000000000000000700f40000000000000000000000000) :=
(br 67
(k 7 20 0xb22e44b89b0e532417265922172468991422f41825e8cb0ee22c648608ad0de639861be394618c917e708618e11be09d0eca112222c3247b2a45184d8a11322e45e8a91c233c5194a0be1246f8c50ea18a3b88b18e116488638c12a45e8539865d8498a31c26e8618c10e131c6787b1923745195e196384384618a911a7286d17659822c6298230c6f86f9522ec2a4e10dd2bcab)
closed_6_52)
set_option maxHeartbeats 8000000 in
private theorem closed_6_54 : ClosedState 6 238 (0x80000000000000000000000000440, 0x8000000000000000000000000000700f00000000000000000000000000) :=
(br 102
(k 7 19 0x608df0a70c62343389b0fe30c638e532c1966183919224c298a11725482646e98626c63861962162678930c3324ad1c61422444c8a912a38cab0a707a0cc468b118e38c679761821765386192a17c5c8c913638cbd0c912631c548e31765a8a30c912a29c498c11762f45585595a28cb7)
closed_6_53)
set_option maxHeartbeats 8000000 in
private theorem closed_6_55 : ClosedState 6 238 (0x80000000000000000000000000440, 0x8000000000000000000000000000700e00000000000000000000000000) :=
(br 104
(k 7 23 0x1964f8648ea2e43048f19e21c17e548931123145a89119e2e4648952945e8990c119e174338bd19a254488b51c2264479560e532c8d03f996588658a918a33c4789129c578394cb2cc518728cd1963246384989b23c508ab166294578bf1465b8db)
closed_6_54)
set_option maxHeartbeats 8000000 in
private theorem closed_6_56 : ClosedState 6 238 (0x40000000000000000000000000440, 0x8000000000000000000000000000780176000000100000000000000000) :=
(br 67
(k 5 12 0x6b8678d5364378af0d72ac6f86c9c228c384b30cf1aa2cc6e97615620c578bb0dd2cca7)
(k 8 23 0x6d86d8e30dd26c708a315637cc115e1423646086b92e1c435c9f0af13e6f8931465c837cab13e294518709aa0b91266a8c1156294378a31c65097e0e12e4398af16a1d46d86b0d916a5586a8db2846e86c94e0b915e6a95a37c5196e0e33747085f8750e65c8db0d71be3746d86096e508a305b9ba35c7095a5e8718b514a384384bf15e1ac6f85a9aa0e32dc518a715e384bd0df16e354ad2341b6608ad0bd17e588d512a1c636c568b1284518708db1c63745796e0d92fc718d713a2c46d8a315e5c90a02f98228c6f9ba3846c8ab070982568488e125424c374bd0e6214558d912a2b46d96e1b22f44797259820caf12a2fc37c6a8db2e40c66b89f16e2f45f9421b6598a305088b2e44c8ad16628c5e94a374bb053982354568b114222c5d8b70dd2341ec6d94a1ba598a30dd1b6558e131c364518609ae04d9322dcdb1b2508d50dd16e26cbf0d72b42c46b8d92cccf))
set_option maxHeartbeats 8000000 in
private theorem closed_6_57 : ClosedState 6 238 (0x40000000000000000000000000440, 0x8000000000000000000000000000780176000000000000000000000000) :=
(br 68
(k 6 15 0x384468bb36c438af19e0e1304bf0c137451836c7095a28ca50dd17e718528e117233c439b21723846788735433c6e8af16636cb5)
closed_6_56)
set_option maxHeartbeats 8000000 in
private theorem closed_6_58 : ClosedState 6 238 (0x40000000000000000000000000440, 0x8000000000000000000000000000780174000000000000000000000000) :=
(br 97
(k 6 15 0x7086d96638c5595e0ad35c708af0de2345990a2e45186d8e3172144bd08515e384468bd29c1722acdf2fc13e33c6d9826c8468af16a38cb7)
closed_6_57)
set_option maxHeartbeats 8000000 in
private theorem closed_6_59 : ClosedState 6 238 (0x40000000000000000000000000440, 0x8000000000000000000000000000780170000000000000000000000000) :=
(br 98
(k 7 20 0x1c66086c8b512a1d45388d1763846196e0d92dc609b615621c6d89d1ba2eca106d9824c8a30b714638cb105c96e28cbd09b17a23c718b111a2ac5f8af14629c7098e18628ccf0db1c22243f8a315e27c558b718e33c588bd1c656833c6e88a2b4df)
closed_6_58)
set_option maxHeartbeats 8000000 in
private theorem closed_6_60 : ClosedState 6 238 (0x40000000000000000000000000440, 0x8000000000000000000000000000780160000000000000000000000000) :=
(br 100
(k 6 18 0x5d8871ba6086e9be2e418a708910f638c5c8dd2f44c86f98618237c4b87b0e62e44a8c31ba38c9f14617e30c4a8a310e52830cc11466385195e0bf186608a32cc2d46f8bf18a6785f8a710e364d5)
closed_6_59)
set_option maxHeartbeats 8000000 in
private theorem closed_6_61 : ClosedState 6 238 (0x40000000000000000000000000440, 0x8000000000000000000000000000780140000000000000000000000000) :=
(br 101
(k 7 22 0x578d714a2541be6094218a4e8628c312a36cb50c32ac3544a8650de21c508ab1ae2944e95a15614a5686c90e30c8d0c314a156578b5224314568db2f4518304cf091284578ab2fc2bc4c8c517a2fc618870c31566b94e17a3546d8ab10e274264a5146638448af12a314678628c31145199219233c5685f15e1946b8488871a42ac8d08725c33c6183710e528a32cc33c5688d18a2f46a8e32ec25c468871b22d45f8c31762ccb7)
closed_6_60)
set_option maxHeartbeats 8000000 in
private theorem closed_6_62 : ClosedState 6 238 (0x40000000000000000000000000440, 0x8000000000000000000000000000780100000000000000000000000000) :=
(br 102
(k 7 22 0x1b619e20c639422546e89b1ae26426cb90ab1b6384b119227c17e609262cc374a70b31c25685989314e3746289b2dc2fc6285b95e274c30c11ae2e44d8b71b628430c9f2f430c30c4b86b156488c110226430cc50d5254264629420fe3145095a658e3)
closed_6_61)
set_option maxHeartbeats 8000000 in
private theorem closed_6_63 : ClosedState 6 238 (0x40000000000000000000000000440, 0x8000000000000000000000000000780000000000000000000000000000) :=
(br 104
(k 7 23 0x15a37c7082b4e112a27c678dd2ec33caf0d51c25085c8af324374648e115e5286f8bb15e58835c65192598374bb2345184d8b11ba0bb1dca12d437c5d8d729c09b1723489110e498a315e284b70cf16a28c468dd3641fc4f8d915e1dc538b30cf2943048d18e2dc648a330c28c5d887186384c50a514231c538a316a26c5b99616231c508870c627c5b8891ba384cd)
closed_6_62)
set_option maxHeartbeats 8000000 in
private theorem closed_6_64 : ClosedState 6 238 (0x20000000000000000000000100440, 0x80000000000000000000000000007c0010000000000000000000000000) :=
(br 109
(k 6 19 0x18e15e25c6a8bf2945085c90a23c678d704998e3646a8d113e4e8b310212e588a30d71aa5d8638d72a4558dd)
(k 8 27 0xd10f622c498a51365689f0df136364528cf2dc384c10dd1a21a62846c9c212a344af2c40d32dc5992a29c4d8a50fe2844c88f116274679ae28c1be568b10ea364258a31ae5485988b12e2746789b1ba1aa6988515215a5a8a33141be6b95618a3045b8cf1321944b8d316a3443a86b1c21745198e0d119e6e8a515616a3744d86b34c19c3a95e28c27c4589d0e628c679ae1ae28cc70ad1ae1cc6084b0ea2d45189538421097075166578a10d335c538e12e42b45b89513e234428a31aa2d4354d31be304284b91621aa34c708d72bc6e9761b2284678c714635c6f8bb0d72ac37cb92f42845b8ad0b711e6c8bb1a61766b87b1be31c384bd0b5182528af07b13a25c4f8ab1165c8699ba5f834c9f14a1ec6389917a304678579ba28c3646097e1b23546e91214234c5d96211a2fcb70c717625cb915615a6299605b17a2e4df06631c2f46e86f1725d8bf1c2314c3))
set_option maxHeartbeats 8000000 in
private theorem closed_6_65 : ClosedState 6 238 (0x20000000000000000000000100440, 0x80000000000000000000000000007c0000000000000000000000000000) :=
(br 100
(k 5 16 0x1aa1ae29cd90ee15a638b70c716a1f48f06711618c8d1a234c4f86b99e374558bb07b14618cbd)
closed_6_64)
set_option maxHeartbeats 8000000 in
private theorem closed_6_66 : ClosedState 6 238 (0x8000000000000000000000100440, 0x80000000000000000000000000007e6204800000000000000000800000) :=
(br 16
(k 7 19 0x658a91422cc3787b13e2b44d87096e294344578559965886c88713232c468568be1c2508b714a5c86a8b314e2ec638cb2d4156708b51462bc598518b12e45b8ad1ae294bd0cb10e384318b70f626c2dcd91462c45299216632c3a8d1152274568c90ee294354b517a6786a8830be2ec3a89b1ae2b45e9861a22ac5c8c31aa1aa538e11520b61ccb119e324cd)
(k 8 22 0x32c468638b319e668950cd07231c4389511a1b2709721aa4f8418d72b44d86587b172528a306892a264508b30e2122254b90d133c518ad2f42945c89119e35c668ad14626ca906a9723343849f11a1ec488a513617227ccb07b122384bd1525885c8911022a44d8ad0a912231cbd0ea35c51986172264568a112a2a44f8419a2196678398c32c45196a1ae136688599722a4398c313e28cb70c31aa2e44d82e4791c2588a3166364af0a117a33c3d8c31960f6528af14611a30c3d8a512e6c8d50c3196589920bd2ac6a86a8b92bc518c70d522cbb))
set_option maxHeartbeats 8000000 in
private theorem closed_6_67 : ClosedState 6 238 (0x8000000000000000000000100440, 0x80000000000000000000000000007e6204000000000000000000800000) :=
(br 95
(k 5 10 0x2744783e8cb2ac5686b8b130c32c6c8ab1522946197217a344b50ab11626cb70d51922acbb)
closed_6_66)
set_option maxHeartbeats 8000000 in
private theorem closed_6_68 : ClosedState 6 238 (0x8000000000000000000000100440, 0x80000000000000000000000000007e4204000000000000000000800000) :=
(br 109
(k 6 15 0x15e2fc598cd0e11a2354b10af166568568b11864889d0d9294324a1146142234b707514a15c5b95215e5d83e8b119a354ab)
closed_6_67)
set_option maxHeartbeats 8000000 in
private theorem closed_6_69 : ClosedState 6 238 (0x8000000000000000000000100440, 0x80000000000000000000000000007e4200000000000000000000800000) :=
(br 98
(k 6 15 0x12e2fc1889f1860c6528af0c333c518518bb0d627cb907933436c6196216230c678db146598cb0ad16231cb5)
closed_6_68)
set_option maxHeartbeats 8000000 in
private theorem closed_6_70 : ClosedState 6 238 (0x8000000000000000000000100440, 0x80000000000000000000000000007e4000000000000000000000800000) :=
(br 105
(k 6 19 0xcb13627c5b8ad19e2f4588678c91c46b87b07b2845185e8b11421eca51a20db1ae244792ac2dc628d12fc1462fc588cd1e4569720f633cc3)
closed_6_69)
set_option maxHeartbeats 8000000 in
private theorem closed_6_71 : ClosedState 6 238 (0x8000000000000000000000100440, 0x80000000000000000000000000007e0000000000000000000000800000) :=
(br 110
(k 5 18 0xd72ac618cd19e3245289513e28c698b10d91425685096e2a4628af0c519e274b5)
closed_6_70)
set_option maxHeartbeats 8000000 in
private theorem closed_6_72 : ClosedState 6 238 (0x10000000000000000000000100440, 0x80000000000000000000000000007ea000000200000000000000800000) :=
(br 104
(k 4 11 0x3745f8c51ae2643145e8d72bc6784f96a2e4478d5)
(k 8 23 0x2ccc11722d44b86b9523741243a9a60d527435cb50dd1545987f2c418a244548d50ca2d4932dc3544f8b7176374698a90dd234cb0659a6508678c51661d45b8a111a084258cb16a528374c11a626c468b50dd2c46c86e9525785a8dd1aa35cab0b718a2d43a8a70a72246085989d16a6a85d875112468699ae2c40fc379720cf364991361ae508a50d3374ad09f12e2bc5b8c10a623c6e89518a2845289b1621823645989b2b45c97a1961965b89711e196578bb0cb18a196469022f44d8659421765a85d9566682d4c11ae1946a8658a11ae3548111e33c3149711233425c628910ce5e8af0cb17624c6a94e1822ec379522e4334ab2fc19e27c539b22bc5d83e8910ea5e85796a18233c5d8b2172558668af32c334bf0bb2dc6b829cd312240986152304488b50960b42985b0920c621c8113620c24c8b0ce08e26c538672744785f86715a2f44088f224528478bf1026681c84d186274ab1ba2e4c9))
set_option maxHeartbeats 8000000 in
private theorem closed_6_73 : ClosedState 6 238 (0x10000000000000000000000100440, 0x80000000000000000000000000007e8000000200000000000000800000) :=
(br 109
(k 4 12 0x12e33c669b227c364af1ae23c11e6696e2cc5f8d3)
closed_6_72)
set_option maxHeartbeats 8000000 in
private theorem closed_6_74 : ClosedState 6 238 (0x10000000000000000000000100440, 0x80000000000000000000000000007e8000000000000000000000800000) :=
(br 81
(k 0 0 0x0)
closed_6_73)
set_option maxHeartbeats 8000000 in
private theorem closed_6_75 : ClosedState 6 238 (0x100440, 0x80000000000000000000000000007e8000000000000000000000800000) :=
(br 112
closed_6_74
(k 0 0 0x0))
set_option maxHeartbeats 8000000 in
private theorem closed_6_76 : ClosedState 6 238 (0x100440, 0x80000000000000000000000000007e0000000000000000000000800000) :=
(br 111
closed_6_71
closed_6_75)
set_option maxHeartbeats 8000000 in
private theorem closed_6_77 : ClosedState 6 238 (0x100440, 0x80000000000000000000000000007e0000000000000000000000000000) :=
(br 23
(k 7 20 0x3446d8c92bc22ccb07515a2dcbd0cb0730dc4b99a15a156688b71624a83589112e1fc1c89f0da2545385c91a2a436cad0d5324244469a26c86188b166364668a515632c399ae17e35c618c91961cc6689f26c5183687b19233c4b8d1156354d30d7136314688a90e618a6584e9b61165d85c9a628ca1)
closed_6_76)
set_option maxHeartbeats 8000000 in
private theorem closed_6_78 : ClosedState 6 238 (0x8000000000000000000000010440, 0x80000000000000000000000000007f0000000000000000000000100000) :=
(br 109
(k 6 15 0x1a24c8cd18a2b45885f93a10625c950d528451850897132364518d511a2fca50c92bc15ca90d517e5586689317e2bcb3)
(k 8 24 0xc718a20c3d8568d70f631c6e99230c6a8cb0cb1b2528628d92bc2b4618cd11a3544997a13622c5e8c30f632c6a86c94a5085b8bd14a2346e8d50cb284668d72a41b230ccb1921444c8770d6354b114615a35c5e8b11aa5584c8d719630c17a408991263646a942102468af0c5244519660a626c4e8b113e28430cd514a16619c3997a28c264679565a86b8a314e32c638bd16e33428cb50cd1925882c4d916a264ab0832bcd106283719e1cc638f209f1066593a13a31ca514e2a42acb50d92bc518508d50b22344c8a32ccb90648a522c578b31721bc4985e9562d46e9761ba2cc3246597a26c6786797228c314a506297a27c599421922e4a70b713e30cb10b9162314668a315e374d134c1ec518d31a2354658c3172196638258b92ac2ac4b8cb1a6588568d72ec1bc518932ccbf))
set_option maxHeartbeats 8000000 in
private theorem closed_6_79 : ClosedState 6 238 (0x10440, 0x80000000000000000000000000007f0000000000000000000000100000) :=
(br 111
closed_6_78
(k 0 0 0x0))
set_option maxHeartbeats 8000000 in
private theorem closed_6_80 : ClosedState 6 238 (0x10440, 0x80000000000000000000000000007e0000000000000000000000100000) :=
(br 112
(k 8 30 0x364c510a1ae244d51360d9304398c31662dc6a95a16e5e86b95618219e6c8930ce1ae628bd1aa4e8a10d70fa284568ab186254368672643045b8d717a5c84e8bb13e2445e8314d929c6a8b732c1964f91a1722cc458ab17a438558bd16e4b85e9b61822dc5c8870e635ca90598bd3046c95e1862cc5788516e3545c89914225c548db2d46e86289d1b6304578b10a71b62dcbd1521b6568b50b714e3146c9962eccd0ad11a2d4668dd17a36c5b85e9aa13629ca909110e2a45396610e27c6e9961b63646092e6982ccd30ae25c628db1522e4304bb15617a36caf11e33433c5d8db32cbf06695a32c6a8573441522744f8d133c6585f12e2fc6a8538ad16e1ccbd17612e32c5b8d71aa2fc364652ac354539621aa2fc558ad11a5984b8831a22a45d97211a5782889f1065a9be1a23345d86b9522f42ec578a91aa344cb16e34c16e668d911e6d84e87517a6f86d8731a225449962528a3)
closed_6_79)
set_option maxHeartbeats 8000000 in
private theorem closed_6_81 : ClosedState 6 238 (0x10440, 0x80000000000000000000000000007c0000000000000000000000100000) :=
(br 113
(k 8 22 0x1ae2dc648648bd1c24d86b942344558568d52446e84795228c25c2988515a3745194a6c82ccb70ca1dc628c911e28423c9713a2b4538538972e4c10588c92dc4b8af142344518db1722b4538fa0b5364608e10fa2bc5287b1461c2538bd17230cbf0e116236c5f8c31aa2845199e0c12945c8c30f62645b8a31762cc1042e87d14a13c6d96a14e5f8af1c26382e46e96e3046487b1461926a86494a1ba28c6b9521aa2c46495613e374bb0791021c43d8a32fcd307d12a33c5687913a3543646a8a52bc5188b05d14633c398af2f433c6a96a1ba5d8578a130c5486198e15e2545e9720c31725e8d91ae2bcbf37c34c6082f4568c61c49117e2844b8750a1192364951461a22f4a50df30c3646989729c1aa488a11be12cab0df1b22bc6995214625cc506e9b22a45f85595e28c890df13e26c3d8a91825c85e8dd18a5d8568bd17e29c6f88b31ccb)
closed_6_80)
set_option maxHeartbeats 8000000 in
private theorem closed_6_82 : ClosedState 6 238 (0x20000000000000000000000000440, 0x80000000000000000000000000007c0036800000000000000000110000) :=
(br 94
(k 6 15 0x5b85d1262d4678890e12543849b0e128412a2dc9135c1c25b84b1ae284284951f46e85089b18e2d45194a16a1d4528d70f6354ab03d8a137cb9)
(k 8 23 0x1b63645186b95237c1666b8e113215e5885892a28c609a21ae4e82dcd91a62746f8a329435c4d8a32843442dc679a6364384a709137c518db2d42d44e8a71b62943445a95e2b44f8254b318236ca107b2a4d50569be3646989113e28c6d9ba1be36c6c85d0e1344508d70ea27c5191e1621aa5988f1b629c24c4796e27c37c6c8d313e5786e8ad1be2d4708a11b25491a14637c6b9161aa2644e8a114a374678db0db2a4568750ad2bc518b122437c6c8d30d3122588750b719e36caf0d335cab09d11a34c5a8c11b61ae344a50d92bc518e131c34c608c71aa2541f8699ae15e3a8db09327c34c6393612635c6393a18e27ca10dd14a2d43a8d51ae2b46d9561a631c6f952384b90c10e1234448b513a34c3889514227c6f8698db18227c6a88b2e435c7098e374bb))
set_option maxHeartbeats 8000000 in
private theorem closed_6_83 : ClosedState 6 238 (0x20000000000000000000000000440, 0x80000000000000000000000000007c0036000000000000000000110000) :=
(br 95
(k 6 16 0x36c5689f1ae16a234b70c119e134538fa1b25585a91e1565787b0ab37c518578d31ae2dc6f8ab1425c8608b706a37c6d8631562cc6b94a1a628cdd05c9be1f46c8b51ba294518b719e384bd)
closed_6_82)
set_option maxHeartbeats 8000000 in
private theorem closed_6_84 : ClosedState 6 238 (0x20000000000000000000000000440, 0x80000000000000000000000000007c0034000000000000000000110000) :=
(br 97
(k 6 16 0x2f4df1821be3a8e116a1421c4448950721fcbb06e9be3049103c9be5582f4df19e5886394a0c7214a70c71b629c6b8b92a42ec558d11c219c488db1121a24f8dd2bc31c5d89f1623446b8df1ba26c31ca51725b8bf)
closed_6_83)
set_option maxHeartbeats 8000000 in
private theorem closed_6_85 : ClosedState 6 238 (0x20000000000000000000000000440, 0x80000000000000000000000000007c0030000000000000000000110000) :=
(br 98
(k 6 18 0xbf13e698dd04f8e21344a8b70a217e5a8a11ba33c4e9c218e3644f89913a254699ae1a62f4608e11ba4d84a8c10ea25c5f89d1623546986b952528a30d516e1f4428dd17a5c8c3)
closed_6_84)
set_option maxHeartbeats 8000000 in
private theorem closed_6_86 : ClosedState 6 238 (0x20000000000000000000000000440, 0x80000000000000000000000000007c0020000000000000000000110000) :=
(br 100
(k 6 18 0x2dc4b891136498a114a2146a8568a51b61ec4d8d51ba29cd91723445185b8c106917e4788b1466382dcd92ac182508851b22acd309111e31c5f8dd1725d85f8911a23745587b11e27c678a11462ecbd)
closed_6_85)
set_option maxHeartbeats 8000000 in
private theorem closed_6_87 : ClosedState 6 238 (0x20000000000000000000000000440, 0x80000000000000000000000000007c0000000000000000000000110000) :=
(br 101
(k 7 23 0x6a9b234c4c88b12e33c6f82b45b8da27c6488b13233c699621be34ca917a1b226c458af12e3245e9121a625ca11461622844b8990ea344518bd1925283f89719e28c5e8df2fc254468a517a37cc10df17a2946a98617a294458a915a304b90b91823446989914636cc70b91322dc5e8dd2ec31c568bb1462a4618dd16e33cc5)
closed_6_86)
set_option maxHeartbeats 8000000 in
private theorem closed_6_88 : ClosedState 6 238 (0x10000000000000000000000000440, 0x80000000000000000000000000007e0006870000000000000000110000) :=
(br 87
(k 6 13 0x5c8518d30b22e4db0b91122941d9020b92b44494e1220832b4528dd2244d88d0d25481a66795a4f8528ad19e37c6b89f34416e698cd10e27c388c11be5e8d9)
(k 8 23 0xbb19a3742e46e8d711e1ba5d8ca0a93046f8d71b628436cb71462e49b04b8911822546d88311e24c6e8d31942dc9b1462b85d8dd27c37c3649b1ba17636cb70b722c1b2678df16e3749f05b99e36c4e8d72845195a1b22e44389d0b72b44f8d71be6a84d8a314236c5c8d50dd2b48d0c10d31b62ecb705c99e6a83384d1b2548a10b71422346a8731165685b8dd1b62a4cb22419215234cad13e35ccf0be0a912a6789d1962ec4799a0d332c4989f11637cd512e3742ec6e8d71aa36cb929c37c33cad0ce25c5d8a90d911a6686596e1962b46688d36c33c6c94219a21cc91ae374ab0df12e17229c6c88d19a448538df172364d50a60663546f88d2842ec658c11aa3746995a1a64d834ccb15a3745089b0e63549f2f419627c4d8bd1ae354df0dd34c52820c5d8d737cab19a28cd1))
set_option maxHeartbeats 8000000 in
private theorem closed_6_89 : ClosedState 6 238 (0x10000000000000000000000000440, 0x80000000000000000000000000007e0006860000000000000000110000) :=
(br 88
(k 6 15 0x1b634c448c11ba33433c5b8af2945085d8cf1726b8a31a21b2284498d73541c46f8af1ba1e46694e1b22846e84715e2ec6b95614e36cbd)
closed_6_88)
set_option maxHeartbeats 8000000 in
private theorem closed_6_90 : ClosedState 6 238 (0x10000000000000000000000000440, 0x80000000000000000000000000007e0006840000000000000000110000) :=
(br 89
(k 6 14 0x6e8ca22434c5397a37c4683f8871763246e88d17a3045195a1422ac5189314e1cc5e8dd2c410e274ad09625c608df3546882a45195a37c468c117225c5e8a70d3374af)
closed_6_89)
set_option maxHeartbeats 8000000 in
private theorem closed_6_91 : ClosedState 6 238 (0x10000000000000000000000000440, 0x80000000000000000000000000007e0006800000000000000000110000) :=
(br 90
(k 6 15 0x1262cc6a8971a629c37c6993e142364538b32b435c568a12dc6e8698bb16e37c688dd2c45183a8b11b2668588a71b2578db)
closed_6_90)
set_option maxHeartbeats 8000000 in
private theorem closed_6_92 : ClosedState 6 238 (0x10000000000000000000000000440, 0x80000000000000000000000000007e0006000000000000000000110000) :=
(br 95
(k 7 19 0xd113e3245c8c11122ec678608d313e5686794217a344cd0b316e2e43289b182548a30cf15212c2f8c91122ec5c94e112214458cd1765586d8931426b85686f10e2e4448cd1563446b95e1261d44b83515a2dc538c117236cb50df17a2145d8a90d335c538b50b92bcb1)
closed_6_91)
set_option maxHeartbeats 8000000 in
private theorem closed_6_93 : ClosedState 6 238 (0x10000000000000000000000000440, 0x80000000000000000000000000007e0004000000000000000000110000) :=
(br 97
(k 6 19 0x19a6788d0cb1b26a8658d11764c89b0cb2b46b85d93e36c182568cd2bc334bf0571ae5885c8d52dc34c678d12845186c8ad2cc10c3a8731223045f8d30c12bc3549b0c11aa4f8a12f434c6c8a30b619c418db1622ecb5)
closed_6_92)
set_option maxHeartbeats 8000000 in
private theorem closed_6_94 : ClosedState 6 238 (0x10000000000000000000000000440, 0x80000000000000000000000000007e0000000000000000000000110000) :=
(br 98
(k 7 24 0x659823645e86c95a29c5c8609320c91ae4f8a71721bc3f8c310e4e89709711a354a513636c32c4999e1ae508b11ba17e30c508ad1961125d8d933451820cc119a2f46c95e1823645389316e2c4438a32cc688608b31862ec6d8b91ba1acb5)
closed_6_93)
set_option maxHeartbeats 8000000 in
private theorem closed_6_95 : ClosedState 6 238 (0x8000000000000000000000000440, 0x80000000000000000000000000007f0000d40000000000000000110000) :=
(br 89
(k 5 13 0xad3643643a942264488d316212e2dcdb07913a34cc514612e34c618d73541226997618a364af)
(k 8 22 0x37435c6e95a254488cb1861ba5d86e9420c93746787512a35c9b0cf12a35cb714619e2ec6e88f19625c5189d2943744d8a511e36c418658cf14a3749d0f235ca90a512622c5d8dd14231c4b89f02394a33c6195a10231c6e8c32dc5198a1ae12620c618a11ae374ad0c90962844687b2946586594e28c33ca933415a2ec5189f14e648c718a35c5b8db0db33403e648b719a509a20f633c314a534c24c6c8a118617630ca91ae6a830cd91a61ae36ccd1420a132c6b8ad3444786e9762dc32c528d71ba548d52ac1b66789f0ae1ac33cd118617c374b70cb13635c5d8ea0752a44f87918634c688b7314518d92bc1143c8ad0c931c264699a219a2043988b18e30c6d95612e36c638d127429c6587518a364af0db18a324a51460d11565085595e364d504d8ab1141923c8ea2dc668c31465486a8dd2ecb1))
set_option maxHeartbeats 8000000 in
private theorem closed_6_96 : ClosedState 6 238 (0x8000000000000000000000000440, 0x80000000000000000000000000007f0000d00000000000000000110000) :=
(br 90
(k 6 16 0x628cf1a2264598499520d635c668dd32c528548cb186508a30d113e354638a71465884d8d112633c5196e19e19e658d71a22dc498a30be4a831cd118637456865962354ab0d51ba5d8db)
closed_6_95)
set_option maxHeartbeats 8000000 in
private theorem closed_6_97 : ClosedState 6 238 (0x8000000000000000000000000440, 0x80000000000000000000000000007f0000c00000000000000000110000) :=
(br 92
(k 7 23 0x6c84e8cd11a1f4688c732c408b10cb1aa5586287911a21c4792a264364358dd156508324688dd1aa1aa4a9165d86c95a1962ac5d96a28c3246e8cf15a28ca50d90be5784e8d914e33c668a52a41aa2c8ab196244618cf1465984b8a719e344438c512a698698d915630c244b3146294b7)
closed_6_96)
set_option maxHeartbeats 8000000 in
private theorem closed_6_98 : ClosedState 6 238 (0x8000000000000000000000000440, 0x80000000000000000000000000007f0000800000000000000000110000) :=
(br 94
(k 7 23 0x19223468891068996364628cf1325c8b70b718e2e4a11661062b8398830a6284598b92ac2346883f956264d30b90a6528688ab0e61b22acb92b42b4678a52ec518468cb2a42b45484893a18a5086293233c2acd3146618618d319a20c598a70cf14e5c9aa18a1d43c8a914630c558d92bc32c6a8950d61c4568d11722bc2bca70c52a4b10d71263445586892a19a508b7176294b5)
closed_6_97)
set_option maxHeartbeats 8000000 in
private theorem closed_6_99 : ClosedState 6 238 (0x8000000000000000000000000440, 0x80000000000000000000000000007f0000000000000000000000110000) :=
(br 95
(k 7 17 0x658db1a24e8af1360cd324698cb2941b64896614a5b8a30ad16e31ca70cb0db2942dc9113628ca90d91a230c2f4cb14a2a4ab09718e2946a83a96634c5b9621a23546d8b12d43246a86914a2b46b8ab2ec3441f8a31761a42b8a51aa1bc3d8ab1862c42c4b71a62d4b9)
closed_6_98)
set_option maxHeartbeats 8000000 in
private theorem closed_6_100 : ClosedState 6 238 (0x440, 0x80000000000000000000000000007f0000000000000000000000110000) :=
(br 111
closed_6_99
(k 0 0 0x0))
set_option maxHeartbeats 8000000 in
private theorem closed_6_101 : ClosedState 6 238 (0x80000000000000000000000001040, 0x8000000000000000000000000000720fc0008078000000000000000400) :=
(br 63
(k 6 18 0x608b90950ba244508b916e36cbd13e1825f8a50dd186708a70db1563047098a24c15227cc11be2e4708a732c648a3)
(k 8 21 0x16236c448cb1be1962fc5988d1be4f8378db0ab3742ac709961ba31c6d96654837c6e8852ac4f8bf11e5a81664493e23c618b71625c86589f1762cc6d8c311a3845c98a19618a23ca93241c2548c10cb1825a8db1922e47b08f13e32c28832c891d43748d0b72c4648fa11e2e46d877116186628729ba52865830c448c922c3244331c3c8c11be0c72cc6e9520c9234b51725682a4b31c21c22a4c30c90fa2a4751760b130c5d982176528638c91c25e8458e50b61ccdb0db1c26f86f8c11765c92a16a384598db0e116e2ccc90df18e1be6095217e324ad0708bf154528ad0fa36c468c93142cc648c52e49314e0ad1561cc6e8a732c36c5c97e16a37c4a98211e2fcc50dd17e2e4398b71825e8304e516e6492228c2fc528dd1c23242ecc31b616e588638c337c36cb50c7176244608c90c32947098a13e36c5b97228ca1))
set_option maxHeartbeats 8000000 in
private theorem closed_6_102 : ClosedState 6 238 (0x80000000000000000000000001040, 0x8000000000000000000000000000720fc0008038000000000000000400) :=
(br 78
(k 6 18 0x1c20b7244588a910622c4f8e11721fccb0588a932cc10488b932c6d97e1c25e8588b70fe22c608751422f45f8e130c3044f8b91c22cc394c3314538a3)
closed_6_101)
set_option maxHeartbeats 8000000 in
private theorem closed_6_103 : ClosedState 6 238 (0x80000000000000000000000001040, 0x8000000000000000000000000000720fc0008018000000000000000400) :=
(br 77
(k 5 11 0x1962c432c791861d45c8e107f0b92c429855156384c514606d98e5b97a0b731cc9)
closed_6_102)
set_option maxHeartbeats 8000000 in
private theorem closed_6_104 : ClosedState 6 238 (0x80000000000000000000000001040, 0x8000000000000000000000000000720fc0008008000000000000000400) :=
(br 76
(k 6 20 0x2d8bb32c6d85d9621cc558670fe23c6f83f8df31437c5a8731ba384a10cb18a5986d8c50fe37cb90ab13a2cc6e8930fe5f8a30df18a5e8c90e51961fc588b917a324ad)
closed_6_103)
set_option maxHeartbeats 8000000 in
private theorem closed_6_105 : ClosedState 6 238 (0x80000000000000000000000001040, 0x8000000000000000000000000000720fc0008000000000000000000400) :=
(br 75
(k 6 18 0xc11b61322446d8c506e3844f9961e4598dd0c130c186314e532427c658729665c830ce50fe2ac6f8628c32e44f97a28c3946d86b13e18a5986f16e214304911721ca6487296a588a7)
closed_6_104)
set_option maxHeartbeats 8000000 in
private theorem closed_6_106 : ClosedState 6 238 (0x80000000000000000000000001040, 0x8000000000000000000000000000720ec0008000000000000000000400) :=
(br 104
(k 6 17 0x648e52a4304a513605f926324492d44a8a10bf18a31cab1620b1394528ab11231c6496e0c72dc4e9661962fcb914e2f46d8a3)
closed_6_105)
set_option maxHeartbeats 8000000 in
private theorem closed_6_107 : ClosedState 6 238 (0x80000000000000000000000001040, 0x8000000000000000000000000000720ac0008000000000000000000400) :=
(br 106
(k 6 24 0x6084b97a20c5b8ab13616636c951121821e4b10bb17e4886098a22c2f45c91e21446836cdf2841666f93a182384628bf29427c508ab18a374529520d6254d114e2b4648cb)
closed_6_106)
set_option maxHeartbeats 8000000 in
private theorem closed_6_108 : ClosedState 6 238 (0x80000000000000000000000001040, 0x8000000000000000000000000000720a80008000000000000000000400) :=
(br 102
(k 7 21 0x17a2c432cb90b11962344e8a120c20c6918e1426185306199630432cdf11e5484d8cb0861bc298b91d42ac5a8671ca37c990a90fe18c5b8e51823746389b24c17a609761822147289313237c890659ca314548930be254ad09b17a27c488b10f66484e8791122c4508c9354538a3)
closed_6_107)
set_option maxHeartbeats 8000000 in
private theorem closed_6_109 : ClosedState 6 238 (0x80000000000000000000000001040, 0x8000000000000000000000000000720a80000000000000000000000400) :=
(br 87
(k 7 18 0xbb1ca2246685f8d51c2688384d12c45c84a8931c23749f0e131c162608df11a3541d4a5172628384d118a2ac448991625a8ad0911a26486f8b71a26d86a8bf15a2245a8dd18e314648911a2598a70df1aa3746d8c70591a26493619213c638dd14e23c6d8168ab15229c950df2ccc3)
closed_6_108)
set_option maxHeartbeats 8000000 in
private theorem closed_6_110 : ClosedState 6 238 (0x80000000000000000000000001040, 0x8000000000000000000000000000720a00000000000000000000000400) :=
(br 103
(k 6 15 0x3846587296219a284bb0df19a30c6295e1a217c6296615e1cc638c5186528c907919225c6585b14a2bcad0bb1422c44b8af14a23c5596a28c32c32c5d84610c2989d0e630c598d12e431c4e8b51be28c6888b2f45f8a7)
closed_6_109)
set_option maxHeartbeats 8000000 in
private theorem closed_6_111 : ClosedState 6 238 (0x80000000000000000000000001040, 0x8000000000000000000000000000720800000000000000000000000400) :=
(br 105
(k 7 22 0x4a8cf04d8c32244b89f18228cbd0e219e648608891761ac418d516a1b45c94a1aa3245c91a09f2ec3b85d8db2f49904d8fe2ec5589f132234448a518e3245a8a319e5082f4c72b45382ecd51822b44f8c719236c5395218e18c3e8bb0c127c358ab07e37c3f8a732c2f432c6914a31c518db19229cd108d13e2bc648971a20ea548ad0c931c678a314e598e5)
closed_6_110)
set_option maxHeartbeats 8000000 in
private theorem closed_6_112 : ClosedState 6 238 (0x80000000000000000000000001040, 0x8000000000000000000000000000720000000000000000000000000400) :=
(br 107
(k 6 20 0x4f8b11862f4538d13041623199a2444e84a8b10ee32c4f89d264398930d12343047086d13e578a30bb0a61cc5196a2cc304598990c227c3a89314e698db)
closed_6_111)
set_option maxHeartbeats 8000000 in
private theorem closed_6_113 : ClosedState 6 238 (0x80000000000000000000000001040, 0x8000000000000000000000000000700000000000000000000000000400) :=
(br 113
(k 7 22 0x324c718223c304990bb13e508c315616e2ec9514e17e2644a8a716a5289b05f8c91966092219629c9705698e30c3389112a27c588e11b64e8648b716a31c3389513e29c6d92628c2843e8ad12a23c6d8b916a2cc528a7156384a9048895126174c116a124598b919e36caf1ae1821323b8b30c62845286495231c4f8a31ae698dd)
closed_6_112)
set_option maxHeartbeats 8000000 in
private theorem closed_6_114 : ClosedState 6 238 (0x40000000000000000000000001040, 0x80000000000000000000000000007841c4090014d00000000000000400) :=
(br 65
(k 6 14 0xdf176176578bf18e1be2bc6d8d70d72943a8bf30c30cc905795a35c6d8a1384122618a10b224c5d8bf0a52a44e8c91b65a8a70d51922fcd9)
(k 8 23 0x1be1862fc6b9520df186718b31ae5c832c9b17237c5d86913e13e5f8af1665e8508b90e2126548c11b65a8498659422e46f99215e2a4658d71b61722ec6d8c126c42838c9f1b618c35861244192508ab21c459aa0db284458b91862ac1dc508931b627cb52b432c6a8bd0de1962acbf09313e2e4c90e319236c6196a31c9d0b313e1c46d8df1861865f8558c32e432c4989f1aa2e45697a0c31f45c8a132497060986354568b908b2f46d86d95632435c5e8b926c27c4d8ab19221c6b9426c82f8bf1262e435c378db1725086a8c11723a8bb0d50be30c870bf17a2ec8b0bb18626c4e85f92636c5790a182649c213e3545e8db12e18638cbf0a11ae2f46d9b21aa1c4619721aa2fc5d8631562a4c10c331c30c608631562ec578db384304c90971c2354648b91b62bc5d86a9366f90229c1b6578971be2fc4e8570de1c6438a709d17a37c5f97214e30cad07b19221c6a9c2528a3))
set_option maxHeartbeats 8000000 in
private theorem closed_6_115 : ClosedState 6 238 (0x40000000000000000000000001040, 0x80000000000000000000000000007841c4090004d00000000000000400) :=
(br 76
(k 6 13 0x5e8df14e2a44185e8b319624c6f98206f13637c569ae27cbb1c21aa2f47095e3243846c8e30d52b46d96a1aa3247098e1be36c6b8c90db38425cad0932d4b9)
closed_6_114)
set_option maxHeartbeats 8000000 in
private theorem closed_6_116 : ClosedState 6 238 (0x40000000000000000000000001040, 0x80000000000000000000000000007841c4090004900000000000000400) :=
(br 70
(k 7 17 0x1c6658d72b417a24ccb1762fc5286f146508568d71462cc6f8bf16a2acc11022642f45f8d72a4166568a117e24c3a9c217e384c906f8af1843a8430c9274408bb14e2fc2cc6489d384c30658c130c5084b0e21bc2b89315a354d9)
closed_6_115)
set_option maxHeartbeats 8000000 in
private theorem closed_6_117 : ClosedState 6 238 (0x40000000000000000000000001040, 0x80000000000000000000000000007841c4090004800000000000000400) :=
(br 68
(k 7 19 0xdf2ac5f85589f1420a4438db384388990bb19636cbd05f85d1027091a1962cc5c8ab11664821ca117236c4594a28c2f43d8a317e15a659861be32c324991722f4af14e08712e28cc30871c44c86591a29cd90c909715e658a117a2cc2fcbb14e36cb5)
closed_6_116)
set_option maxHeartbeats 8000000 in
private theorem closed_6_118 : ClosedState 6 238 (0x40000000000000000000000001040, 0x80000000000000000000000000007841c4090000800000000000000400) :=
(br 74
(k 6 14 0xdb1b235c5987189b1c237cc10df15a2bc548a511a38cc31461b62ac7098e0631366b88d18224c4f8b30e231c6197608d13e608a31aa2e4709921862645d8a10e23846f8d715636cb5)
closed_6_117)
set_option maxHeartbeats 8000000 in
private theorem closed_6_119 : ClosedState 6 238 (0x40000000000000000000000001040, 0x80000000000000000000000000007841c4090000000000000000000400) :=
(br 71
(k 6 14 0x1b60db3544f97228c5e8710c91be6085e8af2242443989d14a2d42d4b91462a4718712fc2fcd90bf1c2638a7)
closed_6_118)
set_option maxHeartbeats 8000000 in
private theorem closed_6_120 : ClosedState 6 238 (0x40000000000000000000000001040, 0x80000000000000000000000000007841c4010000000000000000000400) :=
(br 91
(k 7 21 0x20c708bd13a23c5685c8db13a2086d85e6a8548831165f8558830d5284d90d9122384548df10636cb50e31b22345e84f1be36cc10e12ec364718af15a618a309b0de1cc2c8bd15238c558ad1b61b238c5595e30ccb14e14638cc706097e2e4638ab1b632c22ce12cc25c638a11562346f8bb0c117636c719aa28c95)
closed_6_119)
set_option maxHeartbeats 8000000 in
private theorem closed_6_121 : ClosedState 6 238 (0x40000000000000000000000001040, 0x80000000000000000000000000007801c4010000000000000000000400) :=
(br 110
(k 6 19 0x1525e8530fa22c518af1be3243646b89b192528a70a31562cc648a731c38c6c8a714a36c5e88b20438c5e88b14e28c478a51be468830c12fc22c648a322437c6d96a17222c538af15a274548b51be26c638a110628cb7)
closed_6_120)
set_option maxHeartbeats 8000000 in
private theorem closed_6_122 : ClosedState 6 238 (0x40000000000000000000000001040, 0x80000000000000000000000000007801c0010000000000000000000400) :=
(br 98
(k 7 20 0x558c31dc478bd1922e44f8658c11be4386c8c1244451c21b63844b8ab13e37c5e8e32b43845e8dd2bc30c568ab17a38c478b92dc1945e88f13a2ec648dd15638c3e97e0bd26c7188f17e32c578ab1c263838c6c8c918632c5f8910b72bc450b7156638e10991b238cad234518a7)
closed_6_121)
set_option maxHeartbeats 8000000 in
private theorem closed_6_123 : ClosedState 6 238 (0x40000000000000000000000001040, 0x8000000000000000000000000000780180010000000000000000000400) :=
(br 102
(k 6 15 0x1ae2344c8c51ba15a708c90c530c1dc638d717a1a431893132658a70d5106314618cb14e5f86d8c30ea224538c91c2528658db1521964685514e598658af1561bc4188f0c62a430c690b924c6e8b314e5b8e3)
closed_6_122)
set_option maxHeartbeats 8000000 in
private theorem closed_6_124 : ClosedState 6 238 (0x40000000000000000000000001040, 0x8000000000000000000000000000780100010000000000000000000400) :=
(br 103
(k 7 28 0x25c3687310a2ec578951162846a8891b637c35ca90db26c478990d72741364c8af1122d4318731ae30c5494a31c1cc548d92dc518dd0171ba36c2d88915635cb30dd152648608a11ba36c4d8d733432c6d8c1132334478dd1926282285f192314618b317628cbf)
closed_6_123)
set_option maxHeartbeats 8000000 in
private theorem closed_6_125 : ClosedState 6 238 (0x20000000000000000000000001040, 0x80000000000000000000000000007c003e000000000000000000000400) :=
(br 94
(k 6 19 0x16e2084f13e3744385d07d15a374790df24c3846f92a0ba2546e9621562547093a1825086f8d90ea2ecb514616a1e46f8d71425286e85596e2d4528e11425f86f99e0b337cb9)
(k 8 23 0x1aa37c6d8751ba5989d0af19e37cc11461a6528a70598c134c6f8ab12236c6b8d92a41ae25c911b6304698e11ba1ae344708d31ba5286b9521a625c6f92a29c5196e1aa37c5b8d91ba27c3391a0d92dc4f8cf0dd2743846f8cf304518a72b41be4886f8c12b4678d314636cb50678952dc6f8dd0df16e16c468a513a1ec6c8ab1666886f94226433c3b8971be34c3d8b3304304ad14629c6d9620af12659835cd31d45689f1b61ae2849d0529a6344b11c229cb905b9b22bc3d88f18237c2bcb90b11262cc708650ea2e46d96a18236ca106b92618c698ab2744f8cf03f84b34c6f94a28c5397e17e2cc528ad0dd1aa6c8a71ae28c8b0d71b62ac1ae5797228438826cd51be5b8e117e1b6354558d71be2dc5195a0bf34cb514e374bb))
set_option maxHeartbeats 8000000 in
private theorem closed_6_126 : ClosedState 6 238 (0x20000000000000000000000001040, 0x80000000000000000000000000007c003c000000000000000000000400) :=
(br 97
(k 5 12 0x6d8bd1621fc4389114229c6784b89f1421ba488cf0912042f46e92a26c5b9be18217a508dd16a5d8d1)
closed_6_125)
set_option maxHeartbeats 8000000 in
private theorem closed_6_127 : ClosedState 6 238 (0x20000000000000000000000001040, 0x80000000000000000000000000007c0038000000000000000000000400) :=
(br 98
(k 6 19 0x6a8cf1ba284264688bd13e384871ae27434c609361f435ca51621762c4b70c117627c5e97228c13e6a8c119e294588d72a4304278ab0fa27c4289d1462a4678d72b42dc558a31362ec698cf1725a8c3)
closed_6_126)
set_option maxHeartbeats 8000000 in
private theorem closed_6_128 : ClosedState 6 238 (0x20000000000000000000000001040, 0x80000000000000000000000000007c0030000000000000000000000400) :=
(br 99
(k 6 17 0x274df1822d4096608df13e5f83d85c8d127c5e86b8d122c234b30bf1424c8b519e568a31b629c5b8bb0d717a3045d8b51b6618e1)
closed_6_127)
set_option maxHeartbeats 8000000 in
private theorem closed_6_129 : ClosedState 6 238 (0x20000000000000000000000001040, 0x80000000000000000000000000007c0020000000000000000000000400) :=
(br 100
(k 7 19 0x364d51821b234c4a8b106c96a4b8bb0932345f96e1ae2fca51ba28c13e6a8dd1b22945a8d709e548a705b9b229c4f8a90e628cad069942678d10c116e33c4f8a510e2b44584f88f2142dc5688b2346b8a314e2ecc70609162ac5b89b13e1162ac8f12628cbd)
closed_6_128)
set_option maxHeartbeats 8000000 in
private theorem closed_6_130 : ClosedState 6 238 (0x20000000000000000000000001040, 0x80000000000000000000000000007c0000000000000000000000000400) :=
(br 101
(k 7 19 0x1aa182344a50d9182324679221be5c86c8991a23046491a1b213c398992b419c3d89f2c4194608a51aa458a30df30c5386f8d91b62b4539521a624c468cf2dc1b24f88d16e3746798a1aa2dc3b8c90f21c42786f1422fc6f8dd14e5d8294df1763546e8a32f41bc568bf0ee1fc458358c50ba2ec6c91a2bc6d8b714e37cc7)
closed_6_129)
set_option maxHeartbeats 8000000 in
private theorem closed_6_131 : ClosedState 6 238 (0x10000000000000000000000001040, 0x80000000000000000000000000007e0006400000000000000000000400) :=
(br 93
(k 6 19 0x1a2668678d11726b84f1be0c119e2e4af1961125b8d92b4538468cd1a25889f02bcad11a37c519022a44d8a71ae2c4498b91b2334a50578df19e568d114627c539661a65a8dd)
(k 8 21 0x1ae35427c668ab1ba35cc912a23c37c6e8d730451833cd91a635c284458ab32432c688a91923746999a1b26086c94a28cad14e1161963543d8751ae6c8931a226c6d8a30d71be548a71ba5c8142678cd2942789f0ea03b2b46590a35c498c117229c6c95e19a19a678af1b62b41fc6b95219e3a834cad1aa4f8a314e5f8578578d11a66b82390a36c2b86888b1b65c8a10df1a61c46d97e29cb109710e374374c119e1a637cd512a1921d46a94a28c1a66a85f1be174518c9364538b12cc3445f8a90d92cc34c9d0df25434c6b9423745384a8a11ba588a31b65a8318951362ac2184f17214235c578b936c34c2b8dd11e354668c12c434c418b12a43348b12628c598a706995236c578cf32c34c6f8cd14e648548db2d4b7))
set_option maxHeartbeats 8000000 in
private theorem closed_6_132 : ClosedState 6 238 (0x10000000000000000000000001040, 0x80000000000000000000000000007e0006000000000000000000000400) :=
(br 94
(k 7 22 0x3544399607937cbf224688354891ba2ecb30d127c34c5f8df1923a8668df1c44d819c3a8611a224cd325434c9d0cb36c34c6f8dd19a2544f8c91a236ca106e91226c668db2945385f8dd1b62dc3a89b14e1be5989f2bc29c6d9b21be34c6d8d90d922c688578b72ec5395a1aa37c688dd14e5882ccdf06c91632c4d8930e65486c95e0dcb9)
closed_6_131)
set_option maxHeartbeats 8000000 in
private theorem closed_6_133 : ClosedState 6 238 (0x10000000000000000000000001040, 0x80000000000000000000000000007e0004000000000000000000000400) :=
(br 97
(k 7 24 0xcd0ce32c4089110636c6b89f1a234c2f46b8d3284304ad17e17e648304d50821fc338d71062fc6891a0cd17a438852bc518a70db2d429c6b9620d52543d8b90ce12c658b11922b45f8a71b6598538811665b8538d71a233c5c8670c127cbb)
closed_6_132)
set_option maxHeartbeats 8000000 in
private theorem closed_6_134 : ClosedState 6 238 (0x10000000000000000000000001040, 0x80000000000000000000000000007e0000000000000000000000000400) :=
(br 98
(k 7 29 0xaf15a6086b9b21021043f89112e1e4438bf1aa1748d0d912e21ca51723242ec6b85997e244428b710e498950bf1263544a8a51724c86c94226c35c608a517a21c9d099172678db14e15e588dd14616e224618ad16221c5f8af17628c538d93346886c8bf19a19a498a317636cb5)
closed_6_133)
set_option maxHeartbeats 8000000 in
private theorem closed_6_135 : ClosedState 6 238 (0x8000000000000000000000001040, 0x80000000000000000000000000007f0000d00000000000000000000400) :=
(br 89
(k 6 19 0x35c558890cb1624b86b9526684b8d90b6628659ba33c3343d8891b633ca513234c6386d8a92d45186c9aa1a65d8448db1b2578a7)
(k 8 23 0xb111e126568648db0ea32ca10cb294518638db2d40922843a9922b4668ab10e2d4a914e09308a20c678ce1e44e8c70cb1262a43b87b2845686d96a28cc50ad1623142c4a109f18e33cb512236c194518c7324539a20db26431cb10509b6528a72543146e88712e334688cf1062ac539aa1a22b4558c713a28c6c8a735c2d46b89715a29c5191a196284448db16233c558dd2ec3244c855895284468c51aa3742c46495a294518a719e698588cb10e1944c8570ee36c36cc90b13544686a8d31266e8374c91aa528344c91ba568648b1142194698dd0ee23c324a51aa12cc50c514a6b8a71b257826cd916a3446e8578d92c4294589221622946d9421ba5d88d0ad1261f45086892e35c314dd3245186b8951b6698a70c91a2374559525b8354558711ae508314b111a3549517618e374b719e28c2b46b9520f236c6789f12e28ccb0bb19e3646d8ad2bcc3))
set_option maxHeartbeats 8000000 in
private theorem closed_6_136 : ClosedState 6 238 (0x8000000000000000000000001040, 0x80000000000000000000000000007f0000c00000000000000000000400) :=
(br 92
(k 6 18 0x6a9b21a6508bb05b1b21ac5991a3240924f8a11022cc668b118e2accb0a11765a8a308f1462cca514e1962d44a88714a2ec478a72a4324478d514e6883c85f1b22cc568a716a578688a519229cb7)
closed_6_135)
set_option maxHeartbeats 8000000 in
private theorem closed_6_137 : ClosedState 6 238 (0x8000000000000000000000001040, 0x80000000000000000000000000007f0000800000000000000000000400) :=
(br 94
(k 7 24 0x6989519a4988715a23c638831b21ae558b10ab11e21c4897610e314648d714a344cb0d116e5c86599e28c2ec698b91b220cd514e16e35c678a7176364a90ab172244568bb19e10e25ccb146618398ab0961d46285911a30c588b914e364af06b95624c5b8cf18a364354469862ec538af2cc30c548d51ae29c598911462ecb5)
closed_6_136)
set_option maxHeartbeats 8000000 in
private theorem closed_6_138 : ClosedState 6 238 (0x8000000000000000000000001040, 0x80000000000000000000000000007f0000000000000000000000000400) :=
(br 95
(k 7 20 0x96234d11922b42b4649222d4528b11721261cc5584e922658a30af15631cbb14e10e294628a716a35ca90a91ae598688b90e21f4568d734c324628d91a66d8688b50e62e46487d1ae3145396e0d92f45b8b91921225486a9b634cc3)
closed_6_137)
set_option maxHeartbeats 8000000 in
private theorem closed_6_139 : ClosedState 6 238 (0x1040, 0x80000000000000000000000000007f0000000000000000000000000400) :=
(br 111
closed_6_138
(k 0 0 0x0))
set_option maxHeartbeats 8000000 in
private theorem closed_6_140 : ClosedState 6 238 (0x1040, 0x80000000000000000000000000007e0000000000000000000000000400) :=
(br 112
closed_6_134
closed_6_139)
set_option maxHeartbeats 8000000 in
private theorem closed_6_141 : ClosedState 6 238 (0x80000000000000000000000000050, 0x8000000000000000000000000000700fc4500000000000000000001400) :=
(br 88
(k 6 17 0x618bb0ea37cc10db27438c5988511a254ab0c11c26385b8c11862bc458db1c63743e9921ca30c708dd2843846f8db1ba4f8608df0c64b85d8c926c1ba6086f2642ac318b31921d45299618631c648b712232cad)
(k 8 22 0x17e24c6e8ab11e38c4b9822cc518478891ca24c4d8b319619c518df2d4186708e325432c5f8e30c11be374bb1462cc910b50ce1cc3b89712a37c618ab13628c991b61862444188f1ca2347087097e36ca10609422644689b04998e5b8508c3136264718ea2fc518db32417e6188b06f17e5a88f1ba2546d88d0e31ba5b84e9c2196384df146528608729ba0e618c498b717e488e11be2cc37c9505f98230c3788d3245194e0bb1c2374374ab3041b4618ab0be31c708bb0e127ccb08f15630c5f84f1ba19c990c310e27c7086d14a23c448bb1ba6f8a30db18e324b52a432c4c8e30ea234708671be1963047098619637ca705098e36c5397e0831666399228c29c6d8911262646e8df1c238c5194a1be394708b51222fcb72b41ca5686194a20c5b8b51262544f8c10c338c51830cc11b63845198e1920c23d8c711238c608e1122548728e11b638cab0c31be36c728dd2ecaf))
set_option maxHeartbeats 8000000 in
private theorem closed_6_142 : ClosedState 6 238 (0x80000000000000000000000000050, 0x8000000000000000000000000000700fc4400000000000000000001400) :=
(br 92
(k 6 16 0x618cb0761ca448608cb27c38c9511e122234578bb16a38c6e9661ca2ec750c11be3745f94228c528db0db29c2fc4789f0ea29c718db0c11865d8a315e1765a9521ca324b1)
closed_6_141)
set_option maxHeartbeats 8000000 in
private theorem closed_6_143 : ClosedState 6 238 (0x80000000000000000000000000050, 0x8000000000000000000000000000700fc4000000000000000000001400) :=
(br 94
(k 7 18 0x2846e8e113e2546488f3043943089117e2cc4b89b2b43744f8c917e4c8a30530ea1cc6d8dd17e3944e8911922cc568a32dc2dc56873146538618b31c229c519be12e20c519720951ba36c5d8ee3844789b09b27437cb30c725c4f86f94e2e4b1)
closed_6_142)
set_option maxHeartbeats 8000000 in
private theorem closed_6_144 : ClosedState 6 238 (0x80000000000000000000000000050, 0x8000000000000000000000000000700fc0000000000000000000001400) :=
(br 98
(k 7 20 0x2b42b88f1727285f8831c212c3c8a115a25c478b1304394648b929c29c5e8ad17e1bc6488f1b61b432c891222e45a9522cc2b45d8b315217e4f89317a36c468b11c26386d8b31061744c8e31962f4ab06f11e2f45f8639562b46194a12e2c41d8a10e22645d8c71120b31526d91e24c2ec59972294df0e118227c558a519231caf)
closed_6_143)
set_option maxHeartbeats 8000000 in
private theorem closed_6_145 : ClosedState 6 238 (0x80000000000000000000000000050, 0x8000000000000000000000000000700f80000000000000000000001400) :=
(br 102
(k 6 19 0x4885689915e2e45889b3943b8648af27c63826cc32f42e4649520b130ca109518e2a4508992ac518638a91ba2e4518ab2d418e4d8a11722ac6e8a715e2d4bb0bb0cb27c638a91721bc4385311e30c2a4a711a628e3)
closed_6_144)
set_option maxHeartbeats 8000000 in
private theorem closed_6_146 : ClosedState 6 238 (0x80000000000000000000000000050, 0x8000000000000000000000000000700f00000000000000000000001400) :=
(br 103
(k 6 18 0x264384538b3192568cd0e126c384ab06495a32cb11c616238c5596a15a508a30cb14630c508b51625286689f2e42c4658e514a2d4508ab2ec37c5d89f1465e8bf)
closed_6_145)
set_option maxHeartbeats 8000000 in
private theorem closed_6_147 : ClosedState 6 238 (0x80000000000000000000000000050, 0x8000000000000000000000000000700e00000000000000000000001400) :=
(br 104
(k 7 19 0x31c5a82b0f216c5582b87a2fc4f85f89f2a4cb14611e0fc2c8c5132106558a3304508bd0628b12ac7288d17a0b932c9b10e28ccd05b0b22d4478911822f46686695629431ca117e28cb70c112220c20cab17e324708b3146578db)
closed_6_146)
set_option maxHeartbeats 8000000 in
private theorem closed_6_148 : ClosedState 6 238 (0x80000000000000000000000000050, 0x8000000000000000000000000000700c00000000000000000000001400) :=
(br 105
(k 8 23 0x1921a24a86887b12636c9109f3044b829cb31b65c8304e319610e5390a172304bb0db1924c8688c117638c6d9561be4d8cf0cd16a36c688cf2845185b89114612a498cb19e2d4558b9176528598cb14a2bc4688319e36c5198e18232c538b3176254348a511a2ac4c8db1462bca90951b623c5a8cf0cf25c2dc5d94a15c4c8a91722ac4d8a32f433c2388d096244658ab0d62e4608cd16a15c4986794e28cad0ad18231c648a70a72a431ca5146618e5)
closed_6_147)
set_option maxHeartbeats 8000000 in
private theorem closed_6_149 : ClosedState 6 238 (0x80000000000000000000000000050, 0x8000000000000000000000000000700800000000000000000000001400) :=
(br 106
(k 7 21 0x2f45d899126374508950b3314df0e11ba2546f8c530425c5e89113632c6d9721be2fc5c8b11963846294a324294648c10911be2f4950bb264d30d32141be5d85992a2945889f10e324658dd2a434ccf091152568244d31be304588ab12a2dcaf0cb0cb2544c85595225c4488f15a2846499a1562fcd1)
closed_6_148)
set_option maxHeartbeats 8000000 in
private theorem closed_6_150 : ClosedState 6 238 (0x80000000000000000000000000050, 0x8000000000000000000000000000700000000000000000000000001400) :=
(br 107
(k 6 21 0x6196224c6289111a0cd3449908b19e4e84192a16232c6893e1163444f895284176254689825286695a2fc518378a516e2545196a0d130420ccd12e2d4bd16638c1662acd11263345d8bd1c6698db)
closed_6_149)
set_option maxHeartbeats 8000000 in
private theorem closed_6_151 : ClosedState 6 238 (0x40000000000000000000000000050, 0x80000000000000000000000000007801f6000000020000000000001400) :=
(br 66
(k 6 13 0x38cdd0c11726b8af1322c45e86b8591323645e91a0e330437838cc12645888b16e5085b8bd15e5f8a30a314e2f46c8b715e7085d8708d71f44685c94221c2fc9f12a364d5)
(k 8 22 0x1b60db35c6f9821ae0bc1b87113a37cb903e87135c4583711e37cbd0d50c22a43986f0c61ec6e8d92bc234708b90de36436c708bd15218c398af2846f8dd2dc2dc6e8e30d91c6488a91822bc3987b06096e5081726c8e126c3987b0ea3747193e274bf14617a3045c86f97e364458a32941b66a8dd17e3646b8c114653836c7098237c5b8dd1522bc35cb90dd17235cb106e97a2bcbf05a9822dcd91461be5296615e35c114708b1102374bf16e364518a70d72d417e6c85f94237cc1166558718c113a37c6a8b91b217a35c9f0e11be598a30b91ba5b8608df16635cab0df1ae2cc6d96a5686b8db11a3845f85f9421c2568508991c611c5c98228c2e4a50e31ae2e451956374bb04d9b638c35c6e9422945886e8d72e42f4bf1561122644995e28c1ba498af2cc7098e1ba2044b8b513e3846f8708e31422b46c89713e6a86094a1ba5d8a30e31462cc558e131c87))
set_option maxHeartbeats 8000000 in
private theorem closed_6_152 : ClosedState 6 238 (0x40000000000000000000000000050, 0x80000000000000000000000000007801f6000000000000000000001400) :=
(br 65
(k 6 17 0x1aa23c538850d22d46c86088f14e384db0a11b21ec498a715618cd714a1b257836c931422d4558b714e2bcbb0b916e384c70d90c62ec538d71525f8a304c8d72e46d9ba1762dc5485d8d21764c8a51ba28cad)
closed_6_151)
set_option maxHeartbeats 8000000 in
private theorem closed_6_153 : ClosedState 6 238 (0x40000000000000000000000000050, 0x80000000000000000000000000007801f4000000000000000000001400) :=
(br 97
(k 6 14 0x719822dc568b31c22342346d97a1c62a4558832bc0ea608b73643845988d15e16e6c8bd29c5182e46c8db304124ad16628ca50b716a2cc528e311228cbf)
closed_6_152)
set_option maxHeartbeats 8000000 in
private theorem closed_6_154 : ClosedState 6 238 (0x40000000000000000000000000050, 0x80000000000000000000000000007801f0000000000000000000001400) :=
(br 98
(k 7 19 0x6e8ab12a2845a8910d63843647198216e1c66384e9c22f4488752144c8438911c230ca70c11b24780f49b1c22f438c851b216e488c323451830cb72bc284608db12e2dc558c71c65682f4db156304518e318e588478a31b626cdf)
closed_6_153)
set_option maxHeartbeats 8000000 in
private theorem closed_6_155 : ClosedState 6 238 (0x40000000000000000000000000050, 0x80000000000000000000000000007801e0000000000000000000001400) :=
(br 100
(k 6 17 0x37cbf14e24c4a8991062cc37cc309f126284528c31ba5d830cdf2bc518608a331c1866f8a32e414e374c12ac1ba608df146588718bb1562fc6f88112a364d5)
closed_6_154)
set_option maxHeartbeats 8000000 in
private theorem closed_6_156 : ClosedState 6 238 (0x40000000000000000000000000050, 0x80000000000000000000000000007801c0000000000000000000001400) :=
(br 101
(k 7 20 0x5398626c6a8e31b635c4b85a8db1ae5086d88118638c6a95e18637c43895294144318a114a29c4386d05e5585584d13a2943f89318635cad1461ae36c6184d8c32d426c910ad1865297a09230c4e8d90ea2acbf0c505e9424d89931c2743f85f1b638c548548e32fc38caf18631cb70229862946d8c90be2dc5584b8b52b436caf2cc2944d8691062dc6a8e30b62fcbb)
closed_6_155)
set_option maxHeartbeats 8000000 in
private theorem closed_6_157 : ClosedState 6 238 (0x40000000000000000000000000050, 0x8000000000000000000000000000780180000000000000000000001400) :=
(br 102
(k 7 20 0x1ae2e46a8bd14225c4f9b62fc2dc9b0bf12e26c5e81c926264cb0cb1322245f88730c32c5f8bd11a35c6e94e1b6384a50d711a2fc36ca52cc3046a89332430c32c6d95230435cb916632432ca72ac2cc6e8a11722a46b8990b726c648539565886087113a23c438c70c61864c8dd112628e3)
closed_6_156)
set_option maxHeartbeats 8000000 in
private theorem closed_6_158 : ClosedState 6 238 (0x40000000000000000000000000050, 0x8000000000000000000000000000780100000000000000000000001400) :=
(br 103
(k 7 22 0xcb13a24c4789b16e2ec6088913225c35cab1ba28c15e568dd196528558830e22244c86b1821bc5d8dd1b65a85a8af1ba2ac448d91321c42aca90dd15e5d8a52842246d96615227cc90dd15a35c598a91465884d88f12e27c448ab19a1965286c942374418b31462ec588c92fc0a926c5794225c5a8bf1ba2ac6488918628cc5)
closed_6_157)
set_option maxHeartbeats 8000000 in
private theorem closed_6_159 : ClosedState 6 238 (0x40000000000000000000000000050, 0x8000000000000000000000000000780000000000000000000000001400) :=
(br 104
(k 7 22 0x708b116e2cc3745389b0b72c42ccd70d72646392613e2ec678950c737426cb710e508a30b11422a43989f16e204384c719e2cc3e8a32bc1ae4986a9422bc4c8dd19e4882ccd714631ca50af1ae31c598b713e3744d86e9322c452972106384518cf1762ccc90b918e2cc4a8e113e2bc648a330c2d46485110e1645386914a14a3d8c713628c2dc648a5284cb0b716635c578c71962846e8e133433c598a519628c6188d1ba6c8648e118633cc5)
closed_6_158)
set_option maxHeartbeats 8000000 in
private theorem closed_6_160 : ClosedState 6 238 (0x20000000000000000000000000050, 0x80000000000000000000000000007c003c000000000000000000001400) :=
(br 97
(k 5 12 0x6a8b51d46786a8dd16a1725884f8b9254df14e36c7086f8bd16a36c6e9760db3046f89b1725b8d1)
(k 8 22 0xa119e698d110a3746d8a51461b637cc10e118229433cd11b628c6c95e1be33c6d8d71465886a8a513236c519561b21c233c438a71be608dd146568498344d31be578850d31be1cc488ad2c424c9d0df1b6608344d73641c4538b10de234608db0e61ae688dd2945186c8dd146384ab2dc182698d90ea26416c4689337c1a65899e3543046795a28c6d96a1b21ec398d10fe22c198df0df1b26b89b1422a42546e88b1365a8588d715e1d45a8d52ac2845a8e12745186f83c9ae2543a8c11422d45194a33cbd05e9be34c3a8af12e3542944989917a4a8699ae27c34c6f8d728417a6f86f95e27cb105d12a5a8db1c25c85b8891b61b64e82588911a36cad14228c2bc328e114227c4e8872e434c558b91b637cb51ba5d86f86c95a0c12b43e8d31c25387719e17236cb504789f364b705b16e1cc678631a64e85c8af0ee2744f87b1c233c5a97a28c34c5989710e18c3b8db2942b45b8a3374bf))
set_option maxHeartbeats 8000000 in
private theorem closed_6_161 : ClosedState 6 238 (0x20000000000000000000000000050, 0x80000000000000000000000000007c0038000000000000000000001400) :=
(br 98
(k 6 21 0x4f9a63846786f12a23c6e8d71622fc3045d8a91ba5986e8bf1ae1bc4a89317a3648d1561aa35ca51460bf1fc518bb2b42ec558851723745196e1466885f8dd16228c698cf1725a8c3)
closed_6_160)
set_option maxHeartbeats 8000000 in
private theorem closed_6_162 : ClosedState 6 238 (0x20000000000000000000000000050, 0x80000000000000000000000000007c0030000000000000000000001400) :=
(br 99
(k 6 19 0x608df1ae2641825289b1321ac598cf2b419c4e87b1a225c6993e1321ecbf0bf17a35caf1462d426c5286714635c8b0b52dc2f45c8b50d621cc30d915a6d835c5f8871b65c8bd1b25d8e1)
closed_6_161)
set_option maxHeartbeats 8000000 in
private theorem closed_6_163 : ClosedState 6 238 (0x20000000000000000000000000050, 0x80000000000000000000000000007c0020000000000000000000001400) :=
(br 100
(k 7 18 0x364638d117a24c4a96e0bd33c3d8971b62944a85e95218e5098210e1f4678d70ee23ca71461821f44286716a2a45195a14e1dc6d88f1ba35c4f9aa16a29c488cf11222c4b8a32ac16e638d32e42e4558bd122374bb0a10ee1bc4787d17e374c3)
closed_6_162)
set_option maxHeartbeats 8000000 in
private theorem closed_6_164 : ClosedState 6 238 (0x20000000000000000000000000050, 0x80000000000000000000000000007c0000000000000000000000001400) :=
(br 101
(k 7 18 0x18625c6e86e8992ac37c6e8d528433cb10df1b23443f8dd14e2246d95e1ba5f86a8af0d61d45f94a28c2fc3f83f9b228cad0af152112528cf12a5b81d44a8a537cbd0a50bf284358d912e344698b71b628cc708b15231c5e8cf1ba304568a33142b45f8bd1be374bb)
closed_6_163)
set_option maxHeartbeats 8000000 in
private theorem closed_6_165 : ClosedState 6 238 (0x10000000000000000000000000050, 0x80000000000000000000000000007e4004440000000000000000081400) :=
(br 106
(k 6 16 0x19e5c8bf1a232c4e8a91a60cb27c6984f0ba2e45f9661be558698b313e5b82fccf1b26684e8b32941a66589315637c5c8bf29c1a65b88713a30c34c8113e29434cb317e2e46b8d1156568678bf14235cb1)
(k 8 24 0x1566c8c12544886b8c12744288d07b2946986f8a71563645288d2ec2e45d8c90cb17626ccf11a3046b95228c1723d8890df14a6789711a59819e6c89256835c6f92632c5286f95a5b8568a91ae1be5b8bb27c0d71245b88912e568698bb234558278d72145195e19633c4986f93a27c5986b95234c35c678a52dc364698df1922144f86996e35cad28433c37c428b71a635c5d8872b4538a32fc34c6b87910a2dc5d8bf15e17e468a330c1b2568c309513221c3f88d2ac4786d94a12a36c4d912304578bb0a510e3648104a94e2945d8811b64e84d8cb25c5f815e4b9b63644989d17e508a304e94e2dc448530c6284438d914a5499a15e22c498cb1b6254334a514228cd106c95a23c4e8498a11be4a88d0d914e254618931164284299a28c33c6d8cd1522cc5d8a329433c668db05a234238bf1422bc6b9561be2bc618a317636c6b972344b1))
set_option maxHeartbeats 8000000 in
private theorem closed_6_166 : ClosedState 6 238 (0x10000000000000000000000000050, 0x80000000000000000000000000007e4004400000000000000000081400) :=
(br 90
(k 6 13 0xb31762dc930a72bc4e8a30df1a6508284d715a21c5d8a73642846c95214e24c688a514230c559621b2668db)
closed_6_165)
set_option maxHeartbeats 8000000 in
private theorem closed_6_167 : ClosedState 6 238 (0x10000000000000000000000000050, 0x80000000000000000000000000007e4004000000000000000000081400) :=
(br 94
(k 7 17 0x1761365b86c95a1a6508354931b25a822cdf2e41ec688971b2334a506a99634c5d93a16e2744589b1a65485d8cb13a2a43c86919a354418b529c2b4448cb0f625c2ec9d0e63549f06a9be112538b313e344bf0ad1a23645d89f17e1b25398619a1cc488a5126274659b606a36c568bb16e3642b49f2bc37c578bf17236c2e4498db29cb1)
closed_6_166)
set_option maxHeartbeats 8000000 in
private theorem closed_6_168 : ClosedState 6 238 (0x10000000000000000000000000050, 0x80000000000000000000000000007e4000000000000000000000081400) :=
(br 98
(k 7 24 0x1823543c88d06093e2dc4486524c4a89b0de0cb364a70a7172354378c3264438bf12e1b22346a8972945086089717e21c538b71725a8db14605f8922dcc11b25784d89333c2bc499623442645d8c31a222460895146364cd)
closed_6_167)
set_option maxHeartbeats 8000000 in
private theorem closed_6_169 : ClosedState 6 238 (0x50, 0x80000000000000000000000000007f4080140000000000000000081400) :=
(br 97
(k 6 16 0x15e2644a8f21144f8a90bf0e235cbd0d717e4e8668a911a2f45f8d71aa1c4b30db2b435c6a95628c2cc6d98e0cd2ccb70ad15635cbb)
(k 8 21 0x26c628d71a2648d30cb0658f231c4b99a1963143e8d13244888d0a11aa6996218a2b4bf09315a21c6c8950d53346b94e28c3645089f15a234498d72cc0d929cdb11e1bc5985998a2fc6986486d12e2fc538d932c518598a712a2fcd529418a334408b1364498d118e1a231cc91a61a236c698b328435c6994a28cb70cb15a2c436c5994235c5b834cc51925286d1465d8648649422cc6a8a51223346b9520cb36c6b8c717e2641962fcdb36417e3e8410be15c4c8ad3440b322ca13542546c8a519a354a917628cab07319a19a3245f9962441923d87714e2fca50d134c1ecb10d1364284668d72cc568268691662246483f11a2b44397628c1a6658d714e2cc6c86597e1a66a8a32ac34c648d10c51d45196e1ae244668d91465497a0bf14e6d8d71962ec6885d9aa2cc2ec478890f224c5998a1762a4588bf1aa2545997a28c3545884b0de2046d8cb2ac3146496e364af))
set_option maxHeartbeats 8000000 in
private theorem closed_6_170 : ClosedState 6 238 (0x50, 0x80000000000000000000000000007f4000140000000000000000081400) :=
(br 103
(k 6 16 0x568c31321ac478d513619a34ca70cd2a46886996628c14e6d8a91462cc2d8d329432c6a8a7166558498b314a2bc5e8d32dc2acbb)
closed_6_169)
set_option maxHeartbeats 8000000 in
private theorem closed_6_171 : ClosedState 6 238 (0x50, 0x80000000000000000000000000007f4000100000000000000000081400) :=
(br 90
(k 6 17 0x3549b14e2a45f8d718633c1a45f8cd1ae30c63996294518628cf2cc166658c3162264548c91465e8678bd11e29c6b8a325428c4c89518633c538ad1ae354528c71665584c8b119229c598cb1425d8db)
closed_6_170)
set_option maxHeartbeats 8000000 in
private theorem closed_6_172 : ClosedState 6 238 (0x50, 0x80000000000000000000000000007f4000000000000000000000081400) :=
(br 92
(k 7 25 0x3485119a2accb0a62045b85f0b119a17c6789f2cc2244385f156334618ad2f417a2246699613e598d3174468990c319e34c8f14e0c33645686d19a2ac538d30ca5f85e8c513e23c538b319a548bb14615a364628bb29419e658bb186204538a315a648358c917632c3e8c713a2341965588d254698a334415c678891163642c45d966176618558912a430ca10c31764f8c908b344d50a115e186658a3156294b5)
closed_6_171)
set_option maxHeartbeats 8000000 in
private theorem closed_6_173 : ClosedState 6 238 (0x50, 0x80000000000000000000000000007e4000000000000000000000081400) :=
(br 112
closed_6_168
closed_6_172)
set_option maxHeartbeats 8000000 in
private theorem closed_6_174 : ClosedState 6 238 (0x80000000000000000000000000040, 0x8000000000000000000000000000700fd4500800020000000000001410) :=
(br 84
(k 7 17 0x6e8ab1ca608df0bb1c22cc6e8db2fc304728ab12211a5988b0559ca2ecbf1b62c4cb06097e38c6593e0e33046e8b310e36c6f8e517e4e84a8bb1622645f8dd1b631cb5022ce532c5f8df1c61b66395a0cb1444288714a22c38c6598236cc30c317e36c468e51c2508a3)
(k 8 20 0xe1254658b51ba18e38cbf0b52bc1cc9f30416a608df18e3c832c6e88f304718670ea2cc890cb0e53046e8af166254911b60e51c6608394cb17e2ec6f96a26c6d93204a9c2608b31be1be19c578db30c3047098e1ba2cc7189f1b63e86f8b516e31c458b30ea6584b9365886f8b11ca26c6d8bf1c20bb304c32841ca658c70ee1823a88d0c72c44d8a10c71823c8530c130c3946188713638c990c118e578638df1c236cbf2b4518618b50f22ec6d81e4c30c632c6d8e52c422c3b88f1ca162658db224196588b51b62445f8752cc36c991c628cab04888f1ba31c5f9ca38c32c6f9821ca31c278bb11a37caf0719825b8728bb1b65a8659c21c62d4708e513636c6e8cb2c451830cc71be36c6e8e1284a5))
set_option maxHeartbeats 8000000 in
private theorem closed_6_175 : ClosedState 6 238 (0x80000000000000000000000000040, 0x8000000000000000000000000000700fd4500000020000000000001410) :=
(br 83
(k 6 15 0x29495162658ab0598a532c708c11ba2dce50a913a6f85888f38c2a4468df1661864a8db1ba5d837cc11b63749f0c11be374728db1865f8728e317637c30cb1166578a3)
closed_6_174)
set_option maxHeartbeats 8000000 in
private theorem closed_6_176 : ClosedState 6 238 (0x80000000000000000000000000040, 0x8000000000000000000000000000700fd4400000020000000000001410) :=
(br 92
(k 6 19 0xdf0c11be658c316619637c38c59986234950cb1be254728658bf0e638c9d11a3745986598623ca90df16627c6e94216638c488cb2dc17e548e32946d8a30c11be5386f8e51462544d8cb1c61963a95a1be394b1)
closed_6_175)
set_option maxHeartbeats 8000000 in
private theorem closed_6_177 : ClosedState 6 238 (0x80000000000000000000000000040, 0x8000000000000000000000000000700fd4000000020000000000001410) :=
(br 94
(k 7 21 0x2846e8911c2608df06e9122447296e1c6304618a92b43045b8df1c22b4488670c73743192a0a11d4728ad1222dc970729864c8718e11862d44889926c38c4c8a91c22dc4d89d2fc2dc608950fa2fc4d89927c3747196628c2a42dce513a2cc5d89912a2fc519b60e1394608a31be5386184a8db2ac6e838c951ba4586e8ab1b63f89d06b25c4d86f9663844f86d8df29cb10df1ba384384a90f22544b89f14638cb9)
closed_6_176)
set_option maxHeartbeats 8000000 in
private theorem closed_6_178 : ClosedState 6 238 (0x80000000000000000000000000040, 0x8000000000000000000000000000700fd0000000020000000000001410) :=
(br 98
(k 8 24 0x15a2ec933042ec6f9321d4468e51b61c215a2ec9911e4886389b1c65886f8b118e3c82b49311a23c4d91218e2c4709661961bc2589b1261825f8b51662c49f0e11125085f87193223c4886d96612221c479262c4a90e513a1ca4c8a10e50fe38c9f1621ca4b88f11a36c32ca91265c8568e12f42c4708e30cb18e6086f8db2fc32c588db17e5483f972528708cb1262cca70729722cc458bb15a1724e88916223c718538db1c6548a114a6186d87918e196548b316a38cab0b31c23041d49f14a31caf)
closed_6_177)
set_option maxHeartbeats 8000000 in
private theorem closed_6_179 : ClosedState 6 238 (0x80000000000000000000000000040, 0x8000000000000000000000000000700fc0000000020000000000001410) :=
(br 100
(k 7 24 0x619ca3087504f9ca3e8638c31345e832c5091623ca51c22d4186728c709f22c8904789f3949917e31417e2cc479ca31c6292626c21c4b86189b31c6295a2e42545488b15a2245f89f17a0de2fc5e88d14a25c478e13945c94e0b31421d47098e2fc5396e18e29c7295e28c144498a918a2bc3e89f15a2d4718cb136588db)
closed_6_178)
set_option maxHeartbeats 8000000 in
private theorem closed_6_180 : ClosedState 6 238 (0x80000000000000000000000000040, 0x8000000000000000000000000000700fc0000000000000000000001410) :=
(br 65
(k 8 26 0x2ec2e8790d22543e8971363746d85489b13e18a32c609723746d93219631c358dd1b61f4b106f8c730c4f8a923c5082f88b11e27c638b118a2848d0728c732c6d8df2ac2ec618ab14226c4a89f1be374e10e10df1566088f18608b32c7098a2846d94a1be538658b11ba3845286f9561520b43c8951422742f89312e29c6f98215229c658db2e430c4d98e5686e8b918237c2c47094218e374ad0df294b70a11be31437c5495a17637c7092a11e384b11722644f89b1b6374bd14618a0d21e46f9822644d8dd17227c31cad16e2f4518db2fc3945887294e254394e117a18e2fc36879152498db04996e4d8a3324394518bb1be18a4687294a1ca5f86488d18a3845898e1ca314638a3136294ad0dd254af)
closed_6_179)
set_option maxHeartbeats 8000000 in
private theorem closed_6_181 : ClosedState 6 238 (0x40020000000000000000000000040, 0x80000000000000000000000000007801c0000000000000000000001410) :=
(br 91
(k 6 12 0x1863145685f8e3176408a90b51522f44a85918a30c910e31b63645495e16a114498349361525f8bb284598c7)
(k 8 24 0xc11326187195e08d152159561b2304559223543546d96a29412e294451c40b229c348711b2618d71aa294870d510e35c718ab0d71865295a0a91ae2ac6c8b50ac1aa458e32b46f92a09918a156569862d46d8468b52942d45487f354891261822943e81595617c304930a9254c909518a2346f8d513620c17cc30c3264324418a7136354a90c3294498ad1b64e8354af1b61aa4d89d1161b6568b51ae15e2b46b8c91be5584c8ad11a244458b51be5294228c192508470e638c628c309726c3146193a36c24c6a8e30e622c4c89b244548a50d711a30cad1465e83d815956354318750c917a498650c91c624c559425f86a8bd1b638c448bf15e08b136508c11465289912a6382446b8488d22944e89730c4983e8a51925e8631b618e2b46f9560ad1124b8d71b2294348ab21c5196619235c6089b146192448931063547186495e2fc2f4528b5284bb))
set_option maxHeartbeats 8000000 in
private theorem closed_6_182 : ClosedState 6 238 (0x40000000000000000000000000040, 0x80000000000000000000000000007801fe000000000000000000001410) :=
(br 95
(k 7 19 0x23c5e871116182708a90b11ae6e8708dd18238c364970c11b2499720dd364830f61b235439883224116114b916e36438c6c912558718d71aa224364ab2741726a86c96e2f47186b982508388c106b9b25c8890ca3747186c8b90e22f4719424f8a30b916228c6e94a0b1374578d70f6384448a51b21b25585b8dd27c519661ae204468630f638c38c6b9562944f8a3142374bb)
(k 8 23 0x384508d91ae36c0dd26cd71b63842b4ab1be6081b6559aa2646e8871823644d88f12625c4e8718db2c4284579be5c86d8df0ad38c4d8b90c112e5097a17a0dd38cb90d736c1b66b87110e24c5e8a71be6093e14e1f44389111a2d47186e8d91b65e8a51563846f8374c11be5c8568e11be4f96609b152708db1c62bc5e88d1ba274384b50dd2ac38c6d8c113a2345a92a0ab1b66a8dd2b41b60fa5c88713a6a8608dd2f4a11be1722d4438e311e2acd90bd1b236ca707093629c5688d1421c2364471be374b1070982194488df156364b32dc518608b11122cc35c6d87b1aa2d4ad0c11c24986b8d50e237c6d9720d71aa4287095e2d4ab0579ae2ac528b316a4a89f0d714a2d44d8930db2e4558bd0719be18c4d8ce27c4e94228c2ac608e114237c5196e374bb))
set_option maxHeartbeats 8000000 in
private theorem closed_6_183 : ClosedState 6 238 (0x40000000000000000000000000040, 0x80000000000000000000000000007801f6000000000000000000001410) :=
(br 99
(k 6 18 0x1ba2e44d9b62dc718bd11a2c4304d50c115a2c45b8d51ba5081ae4388b14e264e31aa36ca50a511a2c45e8dd2fc304448b11b65582dce30d22244987b11e2c4558d514e264af1461ba2ac6b8b9162598e1)
closed_6_182)
set_option maxHeartbeats 8000000 in
private theorem closed_6_184 : ClosedState 6 238 (0x40000000000000000000000000040, 0x80000000000000000000000000007801f4000000000000000000001410) :=
(br 97
(k 7 19 0x1be1825e86f1521b22f4408db2d4448830df2ac2f4ad0568b32145e98e1b221437cab2541721bc4a8ab30436cad13a528384851b2182558bd29c2f42b4b51062a46c8ab2bc2bc3b8e309f3045a8bd2ec15a5784e8e110e5e89518e26c338d908313a29c5990a2ec6f91a15e364568b314e234b71460753642bcdf1023844289f11228cbf)
closed_6_183)
set_option maxHeartbeats 8000000 in
private theorem closed_6_185 : ClosedState 6 238 (0x40000000000000000000000000040, 0x80000000000000000000000000007801f0000000000000000000001410) :=
(br 98
(k 7 19 0x3647086087d17e3746c90623c2dc4f8e121c364af0751c63846d88f0ae2c4b90d91b62fc6e9222241c636cc12a41b62ecc1264518364b71465e81724b8e32dc519860a31b6229be1b62dc6c86194e2a430c9917a31c558b114638cad)
closed_6_184)
set_option maxHeartbeats 8000000 in
private theorem closed_6_186 : ClosedState 6 238 (0x40000000000000000000000000040, 0x80000000000000000000000000007801e0000000000000000000001410) :=
(br 100
(k 7 19 0x5086f94a2144c88f1aa374304478dd18a5583d88f14e314b10df25c0c11065f8bb162449261c63146e92a28c1ba6f8a31aa5784488f16a2ec4c8df18a0e12fc5d94225438c9715e3745193e10e2546e8ab186384c70d513e12c498c318e28cb90631ba3645389f17217e38c438af0962ec3e8b924c5197a08f17e2ac4f8651763745e98228cb3)
closed_6_185)
set_option maxHeartbeats 8000000 in
private theorem closed_6_187 : ClosedState 6 238 (0x40000000000000000000000000040, 0x80000000000000000000000000007801c0000000000000000000001410) :=
(br 101
closed_6_181
closed_6_186)
set_option maxHeartbeats 8000000 in
private theorem closed_6_188 : ClosedState 6 238 (0x20000000000000000000000000040, 0x80000000000000000000000000007c003ec00000000000000000001410) :=
(br 93
(k 6 17 0x11a5695e2441ae5689d26c6986c8e222410e1ec6b9aa30435c912546f835c6a95e274b90df2c44f86f94228c2dc4487b12a2845c8db1be5a8dd)
(k 8 21 0xd7354678df10a374b309112a37c4e8304932346e96e12a3846e8d51824d86784a9a637c448dd1b25786089d1ae37ca10dd1be1d46b835cd91221cc358b31be3842ccd31ba5b94a28c1aa26caf0ee284608a31b635c6c9521b61c23746a96e1d41aa488db19e284af14655837c6c96e33c4286c95222c3749d0e119e29c6f98228cad013e6c86f1a223c3988d2dcd719e1b233cdd05b9ae37c6c8dd2bc558a106987312e3446096e37c6e94a1be304ad14636cb10b119e0891ba5b8c10af1a219c55962264679a61ba33cdf1b219e3a86788f1ba174d50b71aa2646086f99e5686f8d50cf2b4a105786b0be254911ba1421cc4c8dd12a304ad26c19e34ca11621dc3988b1b2548a31b65a8374d315a1aa2ac6b8b312236caf06e8991ae698ad24c2546d8d72744f8698df1b635ca10af1be294428ad11636c6e962384b9))
set_option maxHeartbeats 8000000 in
private theorem closed_6_189 : ClosedState 6 238 (0x20000000000000000000000000040, 0x80000000000000000000000000007c003e800000000000000000001410) :=
(br 94
(k 7 18 0x2545b8e10ea2a42b45788916e2548d1ba1b24d8364bb0ce37c578cf0ea5a8678df1762546e8e12842bc2d4d9142374678fa0d713a26c3b88d1c22d43e96e3743646e95a1d46a95628c16e35cd908912a6f8750dd2a44e8c11422d45194a1ba1be5787718233c6b8932c437cb9)
closed_6_188)
set_option maxHeartbeats 8000000 in
private theorem closed_6_190 : ClosedState 6 238 (0x20000000000000000000000000040, 0x80000000000000000000000000007c003e000000000000000000001410) :=
(br 95
(k 7 22 0x1823846d96a21c468bb1ae1b23047095a1a63644395e05b9b2568db1ba224679221b2244438cf1d40b72b46e9b22bc6b8e119e3e808d21c6e95a6c9560960d42e87711235cdf05b8991566c8cf1b635c6993a0d716a578699261be35c5a92e5c821c4b8d71b66c8bb27c166698df2940b5364ad0db3045c8a52845186b8dd16e1ba2bc791621d45285c8f616e5a82dc7111222c5a89f274508a31c233cbd)
closed_6_189)
set_option maxHeartbeats 8000000 in
private theorem closed_6_191 : ClosedState 6 238 (0x20000000000000000000000000040, 0x80000000000000000000000000007c003c000000000000000000001410) :=
(br 97
(k 7 16 0x2e8b91ba5e8850df1762ac708cf28417a374df19e35cb105c9be2ec2ec6b9aa3749d05c97a21433ca11ae5489f14e2941766087d1223742546e97a2ac3744a8cf2c4708708d517a1d4b51b616236ca52bc1b6274c11be2945c96e1be5f8d1)
closed_6_190)
set_option maxHeartbeats 8000000 in
private theorem closed_6_192 : ClosedState 6 238 (0x20000000000000000000000000040, 0x80000000000000000000000000007c0038000000000000000000001410) :=
(br 98
(k 6 18 0xd91a66a86c96e2144b88b0b13044e86a89d16e2ac2ccbd1f41825089317a4d86c8d72943044f88519e35cad1461aa27c388a51461a6678d72a43741f45f96e28c588d319e5a86a8b712e3744f8bd16a5c8c3)
closed_6_191)
set_option maxHeartbeats 8000000 in
private theorem closed_6_193 : ClosedState 6 238 (0x20000000000000000000000000040, 0x80000000000000000000000000007c0030000000000000000000001410) :=
(br 99
(k 7 23 0xd11726f8c10498531662bcc11be3644f8bd2fc0d635ca51a20af294688811ae2fc398bd284598204a117235c9b0bf2644e8cf2b45182f4bf0d65a84b8d71a21745a85e8811821dc4f97e28c6791611a25c698871465b85f8af17235cdb0df17a2946d8c116a618284b917e35c5b8db0ee2f435c549b25d8e1)
closed_6_192)
set_option maxHeartbeats 8000000 in
private theorem closed_6_194 : ClosedState 6 238 (0x20000000000000000000000000040, 0x80000000000000000000000000007c0020000000000000000000001410) :=
(br 100
(k 8 26 0x5b86c86d25c3647d0d521c6b8a10d92ac33c608ab2c434c6b91e04996a274b71aa2ac8517e1aa35c4988519e2fc4788731429c2fc628a73646b95a27c354698db1ae2fca51ba28c14227cd31ba364568a32a43546084996e36c5f829cd92b44f8dd0b72a48d08718a27c6e8d711e28c8b0a130c2a4498cf0e621c6d8410aa27c698a50da2fc3885b8b52346b84595a28cc705b98e34cb90851b21aa2dc8d13e2845f8c7146374bb06c8c72dc608a10f62fc4f85b87d18a478930a91825685292a2d4678b91a228cbd)
closed_6_193)
set_option maxHeartbeats 8000000 in
private theorem closed_6_195 : ClosedState 6 238 (0x20000000000000000000000000040, 0x80000000000000000000000000007c0000000000000000000000001410) :=
(br 101
(k 8 23 0x7f2b45786c92a1b234c6492222c6089719e37c34c6f8d5284364698c10ea25c6f8568c92fca50ad1323246a8d30a513233c648df2443446492e5586f8dd1a624c5589914215a4f8cf2c45186f98615a1a6488b112e1622fca511a2546796e1a62943d8731161dc3f8b118233c518c31be5482945587d13e6f8d515e14a548ad1b65c8284588951162a4529be3745b8d513627c568991465e84b88717a3745b8c119e28cc506998a1e4538ad1422c44c8bf1be374374bd1465d826cbd18a1ac5d86914e2a4398d91a62946886087117626c548a71a23146c86d2b46d86996e1a234c6c95e28cc7)
closed_6_194)
set_option maxHeartbeats 8000000 in
private theorem closed_6_196 : ClosedState 6 238 (0x10000000000000000000000000040, 0x80000000000000000000000000007e0006ec0000000000000000001410) :=
(br 89
(k 6 15 0x13e6f8dd0c12543a88d0d91a637cd508d1ba4386f86f9423642c8871222e4970cf1422346e96234437c698d110e36c648cf0ea374a514619e254468dd19221c21c6e94a28cad0df0871b2304ad11a28caf)
(k 8 21 0x19e13632c3988311621c698dd13e1a632c4f98235ca9027c870966c8d31ba35c1ae4e8891b6214698811ba6484d8a91b21fc648871022246e8d51a666832ccf106374698df1b26086c86d936204448d1294ad0a51a20ea35c9d1922845689b1b61b221c6b8df2a46e97228c1ec6b8cd04399a12c6f83646999e37c5299220c6d8851ae568648d51b635cb9146374a70ad14e15a678d11b635c20c6d8ad1aa35ccb0d93246e86a8418811b6568a9192344cd06599e3646f98228cab0a51ae1be32c3c89314a35c5c9b617232c668a518235ca90cb10e224678df1ae13cd10509b62246089115221c278b911a1b613c448a111a2a4ad20415a20ccf17235c6e84499a5382046599e3446b88d1263749f146364af0679b236c508931ba28c294af0cf304688364c115e2e4688d335c33c508931ba344578db1be4f81fccd1ae2544f8d929cb1))
set_option maxHeartbeats 8000000 in
private theorem closed_6_197 : ClosedState 6 238 (0x10000000000000000000000000040, 0x80000000000000000000000000007e0006e80000000000000000001410) :=
(br 90
(k 6 19 0xd309334435cb91162642e46b9521be4a8ad1561be528850d7284668498a71b25786c92e28c6e8698a5106254608dd142588db)
closed_6_196)
set_option maxHeartbeats 8000000 in
private theorem closed_6_198 : ClosedState 6 238 (0x10000000000000000000000000040, 0x80000000000000000000000000007e0006e00000000000000000001410) :=
(br 91
(k 7 15 0xa919614c6d9a637c19e698df24c3741526795a1b65895e162294568b91aa22c9b1460dd34c6b88f1823549f06d9a637c498911661be548ab146354a10a71462a436c8916226c6f86e8cb0ae26c58926668668dd1661a6334ad0d31be4f89b324162354548dd34c6f8ab11636cb5)
closed_6_197)
set_option maxHeartbeats 8000000 in
private theorem closed_6_199 : ClosedState 6 238 (0x10000000000000000000000000040, 0x80000000000000000000000000007e0006c00000000000000000001410) :=
(br 93
(k 7 18 0x4298237c578cb0df1ae204578cb1b25283a91a1b2081026364752bc658578d9294ad0ad1a63246585689b2944796e08714a568d91a26689f1461be34c4e8d919a112274a913e5385788f1a21f4468d919a324364a70d7274519560b11b25286c8cb2b44789f14e1f46089d2cc2b4598df1465a8dd)
closed_6_198)
set_option maxHeartbeats 8000000 in
private theorem closed_6_200 : ClosedState 6 238 (0x10000000000000000000000000040, 0x80000000000000000000000000007e0006800000000000000000001410) :=
(br 94
(k 8 20 0xab0df2cc6c812a658b337c668d3274224688872946d86f8db29c1ba24cd31be29c6d8b52dc1a26f8b714e374bb0d526c196538bb11a21c6f853136548698d11aa1ec6e86f95236c1cc6e94e304ad0b71821d4688df06e91236cad0871ba36cb30dd1b6538d92bc3044a8dd12e17632c6e8a916a5b8a706c9a6568af1aa4f837c6d9122b4398d11aa23c5786c91a15a32c9706c9be4a8c91ba2744989b2e4122528950f222c4e8d509313a4b8b509733434c9f1a250829c5a8731a26f8af1263744d8d313e2ecb1)
closed_6_199)
set_option maxHeartbeats 8000000 in
private theorem closed_6_201 : ClosedState 6 238 (0x10000000000000000000000000040, 0x80000000000000000000000000007e0006000000000000000000001410) :=
(br 95
(k 8 18 0x6994236c6f8ab15a2e42e4448cd15a608678df1a221c6b9521a624c6a93e19a32427c930ce32cbb1460df2a432cbb146334a70db1be334334a912e21c278d71a25786f8af17621c688c905b8872b4a91462342b46d8d125cb30598df24c5c8bb1322a45685494e2dc608a31b65a8698cf1762b4388b90ae2cc6d8a915e37c2a46f96e27c24c5794e1822dc458bb15229c6d96a5882ccb71a219a508b915a1be5489b1b612e698568d116a578ab0b52c44f86685112e2d4408d529cbd)
closed_6_200)
set_option maxHeartbeats 8000000 in
private theorem closed_6_202 : ClosedState 6 238 (0x10000000000000000000000000040, 0x80000000000000000000000000007e0004000000000000000000001410) :=
(br 97
(k 7 19 0x36c688ad1723042b4274698d93545c8c10cb12e678db25419c6b9421b23049f0d113e2346c8852bc5181d46d99a3644d83349711a2ac398511224e8d30c11964f8a10d32b45c97a12a33c688d72c41aa5e86a8cf14e19c3a9b23246d8bf15a5986b86b93a2545f8cd15e2c46d96a172354608811665b8518c116e27c678b91ae2d4bb)
closed_6_201)
set_option maxHeartbeats 8000000 in
private theorem closed_6_203 : ClosedState 6 238 (0x10000000000000000000000000040, 0x80000000000000000000000000007e0000000000000000000000001410) :=
(br 98
(k 7 28 0x35cd90418b327cc110e0d927c8917206099630c6b93e21c8d0b916e4b835cd90973049d0cb21427c5b86510e25c539261ae3045b92a176224648871aa2e4378c32641b2408951661ec5b8891aa5289b0c30fe6d86b94215a678dd1621422942dc9316221c5d8a71b2668a304f85315a2ccc119a28c6c95e18224c3388714e2dc4b8a319a3746d96a0598b51362ec930851762447113233c1ec9f3042dccd14636cbf1a20d5364bd)
closed_6_202)
set_option maxHeartbeats 8000000 in
private theorem closed_6_204 : ClosedState 6 238 (0x8000000000000000000000000040, 0x80000000000000000000000000007f0000d70000000000000000001410) :=
(br 87
(k 7 23 0x34c4999e568cb1122ec33ca913e23c6b86b83315a688950cf3543446a94209313e648cb12a354548a11ae23cc507915a264498a71526e8678811aa24c324bb0c92a423cdb1ae5281e4c91762a4698dd14a2346d8d72dc32c678991b61aa5d98628c0c6688dd14a284448751b6558d9)
(k 8 22 0x3646489d13232c6d86d86d8d11ba648810c922426c6393a09f14e26c4089d324358d133c3246c8d731424cd30448c50ea364c91b623469942568364db15a2243787b1ba1b220c238771122446e98a0c515a4999e19226c639960c91aa4d87b0c72b4a10a734ca50d10cb132648ad1ae19252832cc91ae344a10c91aa36c6889b1b46e97628c1a231c6687d1ba648d703149b1ae6493a254344679222341a24997634c6d84e8bb1a636ca70d71ba1a21e46c8d726c3586e97634c6d9420cd36c348cf17634c6e94a28cb70668d528435cd919628cc30658692741e8791023542888f0c916e28cdd0db1ba254438d116e354a10658db1ec678d530c324a50cb18633c6d9223346b9520ad1a212c4388f1ba6c81a46393a294668d71021cc6d86891234ccb04c9a236c6986e8d332c478d7284364c31aa0dd284bb1461aa35c668dd2a4ab))
set_option maxHeartbeats 8000000 in
private theorem closed_6_205 : ClosedState 6 238 (0x8000000000000000000000000040, 0x80000000000000000000000000007f0000d60000000000000000001410) :=
(br 88
(k 7 17 0x6d9423649f1ba12a27c638a50c7192509961b2374a70c51a22946a9a60d32846c88b18e4c8688cb08e15c6d8d518e55819c3b996264638a51a64e834c6d942364b70d913a2b4558629963346398628c254408c91b616e6886887529c344d50dd18a3549f1b2578558a51aa244568dd2ec364518cb0d11ba354ab186234374a7122334a9)
closed_6_204)
set_option maxHeartbeats 8000000 in
private theorem closed_6_206 : ClosedState 6 238 (0x8000000000000000000000000040, 0x80000000000000000000000000007f0000d40000000000000000001410) :=
(br 89
(k 7 19 0x658991a61ba23c4b99a162468911262243745896e1ba364568891324f8668dd15a264c30dd33c25c678b736c33c618a712635c699aa0de3746a8891321ba528d3314142378ab14a36c6b89119a5486a8dd2ec374658811422246b8db1b2578a3)
closed_6_205)
set_option maxHeartbeats 8000000 in
private theorem closed_6_207 : ClosedState 6 238 (0x8000000000000000000000000040, 0x80000000000000000000000000007f0000d00000000000000000001410) :=
(br 90
(k 7 21 0xad1ae314678c30f63741a2499521a24686894e0c91a2248750be102548d719a31ccb0689923544a8cf15a4486793213232c6b9421a22044a8b713a1ac638a113e29c288d52c4528a306e88334432cb11aa1aa448cf152264528a32ac30c678a909e1743a89f11235c6a8a3156598658d716e294598cf16230c508ab1ba5d8db)
closed_6_206)
set_option maxHeartbeats 8000000 in
private theorem closed_6_208 : ClosedState 6 238 (0x8000000000000000000000000040, 0x80000000000000000000000000007f0000c00000000000000000001410) :=
(br 92
(k 7 23 0x58833c4587d32c5893a1624685f14e34c47830c970f6274478a719e27c468dd2cc4c8618cb0fe18a6486c8b31ba4e86496e5084a8cd19655829c3e992374bb1461ba33c658639922745194a162264478a734430c628b715618a5986594a334a90588cd11a20cd907b156508dd1922ec688d33543245b8dd1aa2c4538c516628c6c95e0cf32c688ab14a284548a30b32ecb5)
closed_6_207)
set_option maxHeartbeats 8000000 in
private theorem closed_6_209 : ClosedState 6 238 (0x8000000000000000000000000040, 0x80000000000000000000000000007f0000800000000000000000001410) :=
(br 94
(k 8 24 0x2e4678649a231c2e4679063342b4689261723345288312235ccb0ad1ae23c5b8d11966984987319a14c3b8d10c534c348ad1721a25b94217233c6689318a5986489915a29c31ca10d22346886991e142234b32ec518698599726a84a8890fe1d44787115a20c538659722cc35ca119a1a2224d518e1726c8698892ec519561422ac6a89119e3346b95205c93a3143d8d31962ac831b21561c44a8cb142488cf19a19a598750cf1a6284558c52b4314bb0ad1762ac508cb1ae548a330c1926884b0f2234538d7176354548689321c4598d90bb30c344b915628caf0c718a1aa4087106b1aa4a8d10cd1a62cc628c332c538619760ea5786295228cb10689960a932cab0ee354618950e6264196558c32c435ca11661ae2645997628cb5)
closed_6_208)
set_option maxHeartbeats 8000000 in
private theorem closed_6 : ClosedState 6 238 (0x40, 0x8000000000000000000000000000000000000000000000000000000000) :=
(br 118
(br 88
(k 8 26 0x1ae668d11b215a728568c11b6254738ab0c11c25284d8d72445a8dd2ec1aa6689318a384368d70d92944e86d8d91a23149711a2246e85d88f13a39c6e8d71c236ca12dc518688bb16a2ac6b8b91c228cc70b914e31c5a85a89b2ac5d8a337c2d45e8c51aa344708a318236ce90cd1ca37c6c8a10f61ba244bb15635c7499216a3846f8db0db1e4468e70db27c648c516e28c6e8d72a40ba2343f8ad1a236c4286916a2eca10ab18c5489d08e3844f8c514a3a4bf08b19a2a436c708cd10a3d89b15611e5b8e916a18e0c4488a922431c5590228c35c738a32e42dc568e91ae528bf14e374c30a118e18e558c50b926451819cc735c31cb70e71ae4f86f8a32f42b46d8c513e31c52982658358e90cd136608538c10aa5584492235c1245089118a4b8c70c317e37c4d8810e925c6394a6982d45f8cb37c5d8608cb1924886f95234c5186294a374e3)
(br 113
(k 8 22 0x4389f1ba28c354608db19e3744c8b32445b86f97e136618738c111e34c6e8a327430c6a87510e2cc5b8cb19e36c950678db3046a8df1861be3046a8cf1b65a8bf28417e698c70bf21c1784b1be25437cd51b652833c739822444f8c31aa37c6384596a28ca90304c739c408db1761cc6f89114a26c37ca11aa28c4f8dd2b416a284bf0d606b32c618890aa1d49113a17e37c5a95a3546e89f0509be4a8db1ce5c81962844a89f34c8715a39c4588517e28c5a8bb1726282dce704b982508c50c12142dc398c51862447395224c4f8d515a3745c8bf32468837c618a9284578e718e2d437cab13e28c6e8d118a324bd)
(br 111
(k 8 28 0x30c1a65089918a24c4d8cb2bc4889f16a36c56826cc91062446689515a27c2bc5a91e3546d9120cd2845e87b19624c628af13e1c4728d70c50f627c728cd24434c992cc1925e8b51aa2cc448991b634c9d09515e0e530c8713e1421443c91a14232c4a89d22c668c91322b4b909916626c698db2fc5183d8cb12a36c5f8af16a3544d86f1ca1665c8d7294324698db122538142619aa3146d88f16a2f44e8cd1122fc2f4b914a1aa3146696635c5195217a2744d8d314a2243c89515e1725a8d71062fc5385c93228c6d956126224508bd12a1422cc5e8a511226c4b9563241722ac870f2324a713e28cd90329b230c548db0d61cc2744b8db18a364a11360e63644e8b3152448548b30e6528ab1465b8488658db0ae3944c8bf152528728c32046487291e2d4518ab2ec3342e46692a24c5b8ad13630c518d7176638e9)
(br 109
(k 7 25 0x509722943b95625c258558f223c4188d16e0d72145e8a117224ccd0a10559423b8931d233c568e72ec4d8a717e18a23c5d8cd1262640ab1dca12343d8a71ce26c5f9a619a34c5f8bb16635c9f07397627c398bf16e1a64d8b31c235ca90d30e923c3447716e1664a8e71362e45e8698b92ac5f83a4c119a1e4598d31522fc5c85b936508a72bc15e1fc5d8bd1222a46899a34cc305e9a63346a902172658a3)
(br 106
(k 8 27 0xad3646882bc689ca364344b728412e6c8d11d25c8e707910e39c5b8d12340ad3946c8b932c358e71a23a46792216e22c4186f0f239c639521ca364568e72546e81125b8dd26c688cf18e6082a49b0da2547285792623c488d11ce3a4c90e918e2fc6586591233c304578dd1d2508729221b22e44887318e3a4ad152324b50af1222e46486c8b52fc739320c116e728c70e52fc24487192172324b50c7264738e92ac6180ce16cc32844b8d918e18e2fc8116a39c5c8b7122304cd06895e1d2558638f22546486c8e92fc738cd0c730c6590a19a394608d90c31825b87497e32c6e93e04e2b4638a91822dc2fca50f639c39c5099618e3a4b50c730c394639564e85f8c912a32c738930459b21a4108731122dca10d92643646593a1b230c4e8e72b41726c8cd25c558558b93041ac4c8e91b232c9f2cc324608ab12233c598e7172334334c30e52b4394b729c2acc5)
(br 102
(k 8 29 0xb90b70ca3945c9122143d8e71223646181ec339122a46c8e91724783a4438b92bc3b8d92041a25b8e91c26385b8c117a2e47093a1825382dc7493629c5f8e113a2043d92607b10239449912324328711862fc539a61d22dc538619521862744790634c3d92a1d2304698638a917a24c8916e30c27c3d88d2445f9660e9172324738832bc5f89f01a912324428e511a2745f8932dc2bc2288d1262fcb307493a638d125c304748bf126204478b312a30c5b89b0e931cbb0c11062f4488d11b238439cbb05c9d25f8e518e4c8608e91321a2428951ce2ec12a748c112e2f4b3186508d714607095e2ec699d228cb505a8bd3a43a47089b08223c578c31522745d8d72dc11a2fce916e598e50e91a2394c12941c45d8910ee2fc7089716e1724783047095e4485d9322846b8598d329434c950d32a4728e71a228cc5)
(br 68
closed_6_0
(br 60
(k 8 26 0x2ec3746889916a2aca70e238439c830bb26c1a2578e7314679820dd3047487496a1cc4085a89533c6289d1ae54839ccf12e374628d115e182558d71c2508344af19e34cbd1461d23044d8d7294344739720a713a294690d31c23749f0e9254558a10e91824d86091a3445c8e736434c4e8dd0d31cc4b8831a21ae374bb0cf2842e46b94a12e3046798a28c5e95a1562bc4188f152254304a10ab2f4364a50911cc4e8ad1ba28c628d72dc19e5d8dd0ad22c4d84c8a515e508d116e28c558e11ce5f85c8b510225426c6091a1ce568a115e10e1b24d8731c22bca512635c6986c8d71ce2846992e12e35c3648d0ae39c364831c25586993a1b22e44e8bb3443445a97a28c5b9960e91562d46e9a6618c7)
(br 70
(k 8 22 0x518c108314634c32c5f96635c4c95a24c29c5986c9961a62bc811362ac2cca517e384519d218221c294e51c21766c85f8cb3a4238771ae508284659b235c364e50c70be5a8e12542ec2ecab18227c518a712235cd10991d23045289114228c708d1374182164d11ba31c518d71d25b8708bf18e17e6c8748b7122254709ba1d2294438dd17e254d313e2d4518d72a41c22bc559ca31c35ca91d22845a8dd30c15a698c717630c508dd1a27386c86c8e131c2d4710d71c24e8b30d93041b2639ba1d22fc6e8b31ae528608e90e635ca91861b22fc1d8c31ba35cab0d9344739720cb15e28cc117e10e32c489663441a22295635c3a4811ba1962bc6b895142528b717239cc50970e639c1ce698e12cc7289513a374688c30c12dc374c51d22e4c9)
(br 64
(k 8 21 0x1ec17c7733c2ac950698d932c518821922549b0d20b5192264cf0764f8699263441ca2ec5a996508344650d31045585d9361a24f8a33a4122214658a534c728d117a324518698e51c25a8348b3304ad05a8973645e8d11922ac6b8e51465c8558d11ae3a45683a4970de5c8b51c2638304d316a3842d4638a3066568e917219e2e43d8bb0d2384a11ca35ca90d118e3946587516a34c2e46892a294518bb1521d21dc3a942364af0cb0d33a4518748d115c34c728c92a432c538a32bc599860e915a1dc5589222c3646989315635ca11a230c709ba0b514a1ec3b8a734c708e51b21b2394b90d314a3a4598c930c364519a21d26e8638c91a2374ab2fc394548b90b91d4384910a61ca2ec3793e3242d46495a3445f8e91ae374c5)
closed_6_5))))))))))
(br 116
(br 88
closed_6_13
(br 89
closed_6_19
(br 87
closed_6_22
(br 112
(k 6 15 0x32c5f8448a52f4688ab17638ccd0bd18627c4a8b518a374c10ab142324478d51ba3145a93a28c39c5b8b50ce21c7189d13628c6a8a71ba548db0bf11e25c6a8498bf17632c4f94e36cd3)
(br 110
(k 8 23 0xc11322446a88b12e2f4728758e50e52f42041e8910b6254d91ae32c3acc52943144787294a244314728c117e36c8d0c32543649919635c649560c91965593a18636c648c526c33c2fc9b0bf2ac6c8d72a413a728eb18a35c648c32dc29c6b8bd11e20c4d8d517e33cb906b132324628c11d632c6c99a1b625c4d8c30bf3ac3f8d91ca2e46695a186274478b71162a4728d51b65a84e8e512226c4c8d51862d46c8758cb2f42fcb90991222d4a715a36c2f4d727c518678c91721d65b86d93e2b4608d7146364a1)
(br 109
(k 8 25 0x3ac698c719e35c3c8970bd254364910bd1aa2fc5b8d32341e45d90a17a498c10d90bf12e5b87112238c6a8c10911b24694a28c35c678b90d92f4990bf0d92dc638a31a64e8478b71463046386c8ae2fc29451922324c50bd1b223c6789312e1725b8758bb294628a320417a758d30eb1b25c8e318a28c9b05e88d2dc3a88518e2545387d12234c718c513635ca90a711a244558cf18218e628bb13a17e5489b2b42546b8b7136364518d31aa5086a87f1362645387119e2b46993e0d93145f8cf1ae2f4cb)
(br 68
closed_6_24
(br 64
closed_6_27
(br 70
(k 8 23 0x3143b87f19a344528a11ce1ae549a61a22945e8c52dc35422cb929c2944285f122274548d51722f4608d72ac344318d312629c1fcc517a39cbf14638c38c3889d0be29c368a114a2d46a8991a2364519ca14e1ce3345f87f1323946c8d71aa508a30d71aa1dc508e719a1fc8b1821ae2fc5b956638354d31ce314304a51c639429cc70e318e18c528e72fcad0bd12a354548a70d72945f87298a14a29c910d52d42d48f16e31c518e730c34413e394cd1a24e89118a364538458a717e38ca90bf18e3647287d14e24439c3e95238c5c8c512a5585c8c516e2847394a13a2e4638a72d43944a8c513e29c368b52f4156728d90ca17cc30b535ccb0d318a2dc4a8a90b516e538a30a713e2d4388b730c5685086318a638bd0c71b22d44d8bd14e30ccb3ac3ac6a8e719a14229c7598e28c14e638a518a23cc30c7304116638eb2b4c9)
(br 71
(k 8 24 0x1ce6c8d112a5b89719e31c5c8691461763643e8691a21bc488d71062545c8e73541766a8d716a3642d4d129c2545a8e730c1a622cd11ce0b71ae6896a3545c8770d908e1cc5a98628ca506994224c6a8bb18e39cbf04d9b25e85d8c71062445a8d11b23ace505d97a28c738739523945f8d71d6558488bf0bf2ac2546b1363ac3485e8c725c2d46994a668638a913a2845f8cf1ae344e305e96e354738b51c61a2244bf14609e27c308951462d4c30eb31cc50719162ec3347d0e52446a8738d529c558eb0cf1c64d87598a30cc9)
closed_6_35))))))))))
(br 117
(br 110
(k 8 25 0x2d4708a50c710e2945386911a264308d12f434c6896636c6086988916a32c4e8c105497a3046f926568538ad1b623c598d11825f8a308914e1164e87d1b66186d89d1a22cc29c5e92a14e4885d09e2fc518a92ac2844c88906d892538431265782fc6595a24c478a314a6c82a4528df1241146f8c314a4585a9422747084e8a91b62fc608a52cc519620832bc6188118e21c4d86a94e234558e11660d3254a518223c37c913140c327ccb18236c478810ba25c438a50c32b43149305994e25cb10c3264518e13341a626c708499661745a93e21c274cd0e1166304a917e0b527c608a917e21ca70b3186628a32dc2bc5888b16e27c618c71b22ac608b5146334b9)
(br 109
(k 8 24 0x15e5288d0af2544489912227434c468df2846c86f8d11b239c4c89b0d6568678c11a6588678950e727c458d72e42b46f88f0ee3245f8d11ae5d82344a8d317226caf11620c738569762845f97a28c18c5e8419322e46b8d331c0bf344df146538294bf1362645e8c70c72b42f4b9142254538d72a42b46088d13a25c678d714e23c738a31be5582e44d90a22c4485f8d72a42c84d91a254568810d91ae538bb12e34c638e714637cb708f0ee20c688c114e2bc2dc479021ce2bc990ad1f414e57875106468970ad2444f85f9be28cc30c315a16e4f8cf0ad26c2dc1292e1365589512628c6899a0d73041dc738a114a2a4b717628c39cc30a137cb3)
(br 105
(k 8 21 0x738e113e07d11a538c71c22bc9509f1ae294578c724c5086a86712231c708a114a2bc7191233c33c598a11962644696228c0b26b8e71522946797219e39c6386093e1ce4a8b3146324bd03e8bd354608324d5182468124d5182538a33141aa628a719239c608bd11228c679560d51ae324c517239c1aa5e926224548810639963044a8931ae3249f0d519235c4f8e12dc558a32b4304568c91466885e8e310e384538b71ae2b46897e15233c5f8569621aa628a31c227cc3)
(br 104
(k 8 22 0xc52541c85f1822b4408b9192106678a508911e18a4d86f9c6304418b919e364af0c9172364930df1822045a8a10bd2b45488d27c5184386b19e27c628a91722542044a95639cc709518e38c4385e8b92ac2ac548cf24419e608df1c64f8a329c142578750af21c4c85311e33c4d86f91a31c4f85e94e28c6c9761aa304488a32cc1ce608df17a204258c917615620c648871ce1949d1b22444f86f8b517a538a32fc10e3145487d1026a8c112227c638ad11a2945f8a3172364c3039c4c94e26c528bd17e608ad14638ccd)
(br 99
(k 8 24 0x19238c4d87d2f46a8d70c90cb21c6b87b0c927c6a8832b45783a8931365c833839c6a8e62e464916172478af1061963d8932c42c4648d526420c35cdf0df23c4286b92a354c504f9be6785a8751aa294438cb14233c628b90c9254b70d511232c7185c8d71c64f94e1ae29c478df18a1ce37c2788f19235cb11c6598a90c516629c4c8a91923546795606338c6b8c91362c46f8ab15229c7397e1ce29c5c85d16638c439860e32f46a8a518622430cb11321c633c6b9721aa2e49b0d71c62e4ad0c51aa598618992ac5b8bf1925d8e1)
(br 97
(k 8 21 0x38c5f96639c3b82d4cb1be33c9110628c364708d51820cb29ccd0d61d45196e0e12fc358df1aa33c418a32041ce37cbf10628c668e322c5c8598bf16a11a32c358e12743a8668c122410e6a8bf0ea384a70b533c6f8af1c61be2d4b91464f85f86a94e39c598b91c612c17e3544193a284278b916a0dc32cdf1c64f8912a4354678d919a38c244a9146628708548991ce37c5f93a334ad0738a50961d4669162cc33ca91c231432c599020ea2d45297e19a38c5f8c529c19e458c51524189715a28c314b90792bcb10a913a2846f8e31c21be5686c94a2c4738cf17228c668668d527cbb)
(br 95
(k 8 29 0x9f2d46b85a9b2324708e305b8b538c2b8d71c2568e70cb1c61c627c6b88110a20c558e736464835c7191639c2995a0cb2a47d0cf19627c6b8e72d4204cd27419e35c9d19a39c5a8810e24d839c9d16a3346b8e11c615635c738e12b49909b1561645086d1322b4738e115233c910e337c38c6c8d71be3245692e16e32c5685712e284548c11be3842a4cf0cb0e25a84f8a919e4886c8e3334890cf0d719e608cd1021ec648ad294518708cb1922946f8e72ec0c12d4cf0cf2dc408e10cf24433c7095219e3e8991be182558a51ce28ca70b51ce324428a519a16e3849f0cd16a4b96608b122264648591c66f8cb1b22b439c3988110a244558fa156508658d927c598678a115a4b8a30d926cbd09b1ae2942d49f0cb284568e114e2cc6f96217a29c588b31b239caf)
closed_6_42)))))))
(br 10
(br 115
(br 107
(k 6 23 0x142176314a516e1cc5a8ad0bd1864c86914e132588d11226085d8c119633ccd0ab1a224c5a92e19a26c5a93a28c3845889918a27c5195e38c264518b515a17a4b8ab12638cd30689a6598db)
(br 106
(k 7 27 0x9f1b62c45086d94a1763849912e1ec304ab1362cc2ec5287d31437c8701dcc12ec6f893244314528a115626c8b0bb1422c44d87f1c229c5993a1722cc8f05c8b337c8d11232c2ec608830bd2443c88719626c5285d8bd0664c9a6095124458410b22c4398dd142548ad04a9562244e89711e2e43d8cb13e1322e4bb0cb2a4cd0b91563145986291a2c42e49f15a26caf0568db34c5f8cd3242acd1)
(br 105
(k 7 21 0x5a99626c38c950e3284678679921be468658671062eca514636c24c678a517632cb90a3196284678df2cc27c6488d16a2bc668a33442542bcb51423043f8d114a37c64922182344558b31c63246f8b90df2346794e146304528af2a42444a8df19e3244c8d118220c2aca50972e46389b15228cbd041142244608ab12a24c5486319619e5986794e28cad0c709b2f46786394a19e324a7146618e5)
closed_6_55)))
(br 114
closed_6_63
(br 20
(br 113
closed_6_65
closed_6_77)
(br 16
closed_6_81
(br 113
closed_6_87
(br 112
closed_6_94
closed_6_100))))))
(br 12
(br 115
closed_6_113
(br 114
(br 88
(k 8 20 0x6d98a2fc5d8314af152364b70bf1062dc5d82bc451c26d9420730ee3644188a6e85f93a0c5142229c628c3845b8cf1ba5684589b17636c508ad14618cbd0718c5114c914e10a364678c914e598538b718a1a47098e1561344d88116a2946c8dd19e2cc538a335c2bc5d8d717e19c3884596e28c2ec9b09b11e4c85e92e17e2dcd90df2ccb90770f62cc548971321524d8e314e668384a111e234338a31aa2cc294468e119a418c914e16629cdd0bb2d4d1)
(br 104
(k 7 21 0x5d9422346e8e115218e384528a919e6489d06e95a5986b8cf13a2ccb50dd1ae27c648b32e433c12a6f9762d45991219e354498b916a374c114611a2d4234338b505c3242d10e1646389b0b6658a70871ae1944587113623420c609222e44a8e114629cc308d126264528ad11e28c6e9b21763846198a0d22a4458a31b230c20ccb14e2cc5c96e14a374638a11ae384cd)
closed_6_124))
(br 113
closed_6_130
closed_6_140)))
(br 4
(br 115
closed_6_150
(br 114
closed_6_159
(br 113
closed_6_164
(br 19
(k 0 0 0x0)
(br 110
(k 8 23 0xd33846f8d90db0f635c418cb3246a8c32b418e34cdf1c25c86a8d733c13e708df11635ca91460c512e698cf19236c6588b15228c6194a0ad1966f8e118230c5194e0ad14e2a4609c21866f8d90e12e4648a32bc15e29c6a9be3846d86f8d7186668cf0e119e2a49d0e12e464832cdf1c235c9f1461c25086789b1b630c4f9a258834ce11be1be294678d72a427c6b9720cd18a25cdf1c22a4b114630c689660c3132224538a337c708db08719e27c6d9aa19e28c6d94a0c31466f8e11b633cb12d40b119c6988b10e33c4084c94e294598af0af2a4518d737c709560e118a274609260931a66f8e1284518c31961be34c688a91465287095614232c518a92c43846484f99628c478a51aa2acaf0e12d4b70699c25e8bf)
closed_6_173)))))
(br 115
(br 107
(k 7 25 0x19a304538d12c44288b11a254488669261821b49917e19a2c46793a17e3449f0bf16e2ac6289112e1d44e8c311a3845889f2841c232c68982528ad1c61821824a8850d21843c8710f632c618cd136264498bb15a2ac719a628c19a34cd10d325434c9f14638caf0d32cc1e4598559a63842ccbb1321a64f8a51421a64e8a318a5a8db)
(br 106
(k 8 25 0x4f97637c5f98219c36cab16626c37c338bb2c426c2c48f0bb27c598f20c12546287913e2cc37c628a71662ac478cf2c44691609f18a2acdf0f226c6d92e16636ca10559824286286f9c22fc6d8539222dc4d86f9121be5086f9621fc9d0c10c22143b89115619e4486f8db2644e94a32c254608bd11e17c3e86d9261222e49711a21c3c8cb05d8cf2e4558771964d8a509b0e621c3288d14a4c85c8cb1822548534c1664a86f9762ac1962ac95224538870df2444783c98a2c42ec658d31664e85c97a17632c9f0df2846e9520a916633c4d9a656816636ca70ea6988513e224628b11ba6485c8679322346089106097634c599520cf2ec4d89125424cb109519e2c46294a19e558ad16e5784886913a33c32cb10f21a64c88911e15637ca90a92b4508c93342bc558bf0622e4d1)
(br 105
(k 8 28 0x3e8df15e2ec668388790fa7187b0db1a26487190e32c29c658e316a4f8578d11724b82ec6d96e37c5391a09f38c4188f15e36c649320c913e7186889f1d441827c6d96e468991964286f9361c6224608db2ac2544689715636cc70b715619c4d8991b62e4668b50b51725d9420c9142344c11be32c5b86b1561e45a8911062ec5c94a28c304658830e32ec498688cb112244428bb29c21cb911a11a52871956182324991b628c5795211e146578950b527c468df2cc2ac6386092a3243a8559760952dc6f8bb23418e1e9061be598558b31a24b8468791922845a8bb27c1664a8c91b64c8688c9106528a904a9662944b97226c5197a0b337ccf0a71822ac318cb19a0be2346489b0ea304bd13218e548448cf2cc324608830821e45a8cd152508a32b41362e4568db2f46483047529c20c648a719e2e4a50cd17a1dca9146618e5)
(br 104
(k 7 24 0x639662fc548550fe294558638e526c394830f218e5889f32c24c4488513a2842fc8b0e52643586589927c4898209f0d6658e1156244950ab17e314324588c5394a71461ca28cb90ab13e28cbd04d8b914e6580ea3c86716231ccb182558a116a21c5199a0264932fc3589519a27cc1146578538c113623c458468b113632c7514a324334bd0cd2ac31c589661ca508bf1465b8db)
(br 103
(k 7 20 0x19638458832c4b9322ac2d8790cb2c4598932b47184c8891625a8728cd10626c718c711e384c9031cc91ca1e4ad28451832ce50f214c398c712630c628c90ad2bc3849d0cb2d45194a16223c618cb13a28c7194e2fc0bb124df0a70e64f8648b51961d45789d1624a8c31662845f97215a2cc648791c62d45d89f1462fcbd)
(br 102
(k 7 24 0x398871ba23c4489b16e2c4e515e2e42444d8b71724a84a8b92342e45887d18a25c4c8dd16e26c9f18e09b23c3387d0ee1264f8511321622c99216207f18e4e8c132c6e88f0c7186648911725485c8a71122bc4d86593230c264831ba2c463976192394628a91722346f94228c394608a112a2645d89116e28c18e658c5146284a92ac31c548a31765a8638e50fe2644489d08d1221644a8a92ac304bb1362dc5c8c91465e8e3)
closed_6_180))))))
(br 114
(br 104
(k 8 22 0x9d1aa374bb1661aa37cb90cf1c2568708b916627c678599925782d8831ba33c648b915e58824cc71c237c578608c727c2bc6b8dd2eca10a1172324708af1662346e94a28c11e37c93049892578678af2845296a1c233c2744c97611a478679622cc488a506488337caf0c11aa15c6e96a28c890cf16a2542ccb91ba23431ca513618e508a321c35c518c71765380aa1a45b324234a50cf21c1125789318e37c3f8a32844a89b32c28c659b208311616c4f88114e6e8b915e1962c4578cf26c1d4638c116a3546594211e2bc4f8cf1b229c599225b8174308d713e3248312221c5c89b1b2254708648b31c25786497619231ca716e13a2047086b94a468a330c1324d8bb19228c3e8e11866282945b8b11ae418528b32346289511227c638a11ba384cd)
(br 103
(k 8 20 0x304668dd0d72a44786b93a2244c85489310636c668dd1b25086a8cd1862ac6b95a28c20c6b8db09918230c6395a28c4484d87f112508dd29415621c668ad15e548d90b62ec388db11235cb30d71262244188f1aa2bc508548951862044188f1764386f1ba1862bc4989711e354379321ba5289f1b65a816e6d942374558c10c62a46c88f1aa35c598a32c426c658b51261963646b93a334598c30b125c4f8bb0659522c4a50931763345294228cbf02a49b15e5089716a374558890cb15e224c311e1865f8a33141321c45a86532c478531122c408a6596627c5f8c514631cc9)
(br 102
(k 8 27 0xaf12e2f4639b62fc708a70b926c17c578a71ae31c5c92615e3d8870e10c11c45b8db0fa1945786093631cc30659864c830ccb1b6384950db2242fc32cc30b621c4b89111e0cb30ca712a35c2bc6b9725585c8c711a3844c8893142e46d8d527c1965587713a3044b89b18a384354bf11221c4987098e2644f83049317221c4f97a5086d86d94221c7094a16e21c4f8c318231c4484488713e31c81126314558b91ae1c24c8618db1c25295a1ae264538e10af17224c4d96e588609ba1561945e8b91ba35c3f8a911a2fc30c5f9120c25885694a5981125f9823545c8dd162648e3)
closed_6_187)))
(br 113
closed_6_195
(br 112
closed_6_203
(br 111
(br 95
(k 8 22 0x5985688936c324628bd19a38861871264354d105e893144688db2743449b0db2d40c524c5e9925285e8c312e3246d84994a26c30c6d9664884e8b31b63145e8a51a25b8a30bd0f22dc6c86893a1cc638a329c23c668b517a2944d891146548274d915e1f4528ad04b1a25e8b31ae30c2f4a90e628cab0558d136418a1d4792bc5e86c8d129c1e4a90c32d45b9621b62744b8c314a0751446d86f0fa07c5395617a30c388c90ca1cc4590e6582945689217c5b8a719a344d306897a1f43d8d515e2b41ecb111e2643986f1861a21c4658c32ac548648c31625b8a51462d4699721962bc5483f1662c43441f8872e4558a316a2b4bb)
closed_6_209)
(k 0 0 0x0))))))))))))
end Case6

namespace Case7
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 7 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 7 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 7 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 7 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 7 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem closed_7_0 : ClosedState 7 238 (0x480000000000000000000000000080, 0x4000000000000000000000000000004008800000000000000000000000) :=
(br 97
(k 4 14 0x142568cd34c5b8af1922ec588ab1722cc658e3)
(k 8 25 0x16e26c488a518a3546b8d104284f106314588d3304ab12636c1563544f9823345b89315a35c688db25c2f45b8ab10a264568d51ae38c6d9461c636c6993a0b719a24cd11a638c6d869992126538c52bc15e2443986d34cb30d31b62f4688a30d5244498b316235ca905789515a27cd318a33433497126274508db2d42c46289d15a27c5284f8b5126698951b626c6a8b316e6585686694636c5b8cb1aa468294791c62c42f89115228c558b71921922846d86d14629c598ab34c6691619205f304d31b635438ccd1ae18a2a46b8b324434c669421a6558bd1360e33046a8b117a5289d1a21a22cc6289f08a38caf0d313e2ac488db18a3345096a1465690e13e09128c4d8e3334508b114a2b46d8b317a5c812e28c5a95a38cd333c2644189b1ae36c304b711a1ae34c718db2743047194618234c6b94a14a4a8609521624986095618a5781822299a314a719e2ccbb))
set_option maxHeartbeats 8000000 in
private theorem closed_7_1 : ClosedState 7 238 (0x480000000000000000000000000080, 0x4000000000000000000000000000004008000000000000000000000000) :=
(br 95
(k 0 0 0x0)
closed_7_0)
set_option maxHeartbeats 8000000 in
private theorem closed_7_2 : ClosedState 7 238 (0x480000000000000000000000000080, 0x4000000000000000000000000000000008000000000000000000000000) :=
(br 110
(k 4 11 0x112264488b91aa2a4a31622b4648d1)
closed_7_1)
set_option maxHeartbeats 8000000 in
private theorem closed_7_3 : ClosedState 7 238 (0x480000000000000000000000000080, 0x4000000000000000000000000000000000000000000000000000000000) :=
(br 99
(k 7 18 0x23438c688a9182518a50c11061c632cad0d123c1d4d316630c870a315626c4497a0449a2304a31963749109d16e668334a310e214398a51ba5786696a16a3346e88d1021f45e92a0b730c408d11523045e8ab2c438c549761c65f8cf)
closed_7_2)
set_option maxHeartbeats 8000000 in
private theorem closed_7_4 : ClosedState 7 238 (0x400000010000000000000000000080, 0x4000000000000000000000000000084000000000000000000000000000) :=
(br 97
(k 5 13 0x2148b0f22ac338b516e6f8234671162ac218831c22f4c70ab14236cd314e1a631c688d72a438ccd)
(k 8 27 0x19238c850c91be364348911aa25c5a8db29c3645a8c520c4787187b1aa4a838cdf1aa23c5b94219a36c4a8590fa23c6a85b8bb11e34ca126c21c3e89518a5286a8c50fa3244386f94e18a284d3146264ad0971aa0b50ac8311636c5d86a9022a43d86f94a3941aa158df0b622c9b2fc204478d51c66882848b11a2443c8a30be194314c111e354294b532c18a2b4d31b22d44a89b1a232c478c9142748658d91d215a1bc2f9a6244668b712e23c5a98e09714a45855136314728c91aa3443689f0cb244518cd0c729c32ce31b65c85d8b91422546889119a2dc28c3c91e0ce748c918a34c28c6994e2645a8498851a22845692e1a63949b13e6b8718b914226c6c8e51ae34c34cc72f4254628d11ae176478a11d229c5c8bf1b67086d85e8db29c6b8a10d920c37c9b0d31ca324c50e31b65c8c70c518e658698cb1823145e9d20fa26c5c8bb1c2314bf1a21ca37c508cb354ab))
set_option maxHeartbeats 8000000 in
private theorem closed_7_5 : ClosedState 7 238 (0x400000010000000000000000000080, 0x4000000000000000000000000000080000000000000000000000000000) :=
(br 110
(k 1 1 0xd9)
closed_7_4)
set_option maxHeartbeats 8000000 in
private theorem closed_7_6 : ClosedState 7 238 (0x401000000000000000000000000080, 0x4000000000000000000000000000084000010800000000000000000000) :=
(br 105
(k 6 15 0x5e95a33c3e8bb14a0a53a4ab0ab19e438478bb15626c4294214233c910e91762d45593e0c73a4294ad116498e50a114a21c5a8bd13e4a85d89f18e2cc488ab11a32497)
(k 8 24 0x1cc668cf324b308b1827087912615a2dc6393619e1c4830cf23c6885989b3a4518608a511e658598cf2e415a2a4498cf2e4418df19a2644e8c914646828c6f8d51ca33cb914a2dc33cc918e344970b916632c2e49b0ee1ec4e8cf10a23426c6897a31c3443a8e10e2234c10d10f633c4788d0ee38499192558708cf1d22ac688cd2ec15a6588b1461bc498d116e334648ab0ad1e4194991021722b46786f2345483e8cd2145d85493631cbf0bb0b925c668df1062dc5e88f1561322dc558cf0e25f8b327c10e2ac65192254388591d21bc428a519a3845d8bd2d41c225cb311e37c354b709b20c16e4d9762546887284b0c20040d8711be2cc6792216e7484e8bb33410e26c6a96633cb90ab0e62e46a87289719222c5c9363345d8b32fc3a4418bb2d4a1))
set_option maxHeartbeats 8000000 in
private theorem closed_7_7 : ClosedState 7 238 (0x401000000000000000000000000080, 0x4000000000000000000000000000084000010000000000000000000000) :=
(br 83
(k 6 18 0x38434c6095a20434c5d92a2ac4284a8ad18e3849b1062344889714611a324398e12842643489b18e5f8508bf12e2ec348e12d42fc5a8c11c22ac488a11662f4b905c9be2dccd)
closed_7_6)
set_option maxHeartbeats 8000000 in
private theorem closed_7_8 : ClosedState 7 238 (0x400000000000000000000000000080, 0x400000000000000000000000000018552aa94000821000000000000000) :=
(br 85
(k 6 18 0x1ca25c198b90ee21c598db13e384c11be0a73046f9321be5a82e4b51825183046f97234c37c699421924d8a51c657837c6089f34c5c8e31c232437cb51b628cbd06095e2f438899142214c5)
(k 8 21 0x648f628cbd0e1132304648632bc314608b91923b8518c11be3246b90e0c92bc428df1b63348b06f1be324192608991b637cb307294637cd727c2e4930c10c1384428d71be1be649360df3340db2bcb31be26cc10b3324166578c93149702bcb31826289b0c50964f8870608973142145e93e26c438be24c314648a9254d306f9262146291a1a637c5e8c938c1662e4df0439661d45c8df304728c505c8c136c648451c63946295e384a10628d717a2e4719be15e6083589312a394d329438c2e4a30b927c38c6b92e24c24ca11b65a8518df0f605515e668d71c25c86f8e11a63149709b08a608314b31726d86f8db38ca706497a24c508284c118a4b8318c52140a73244f8e5304599363846b86094a2e4cf))
set_option maxHeartbeats 8000000 in
private theorem closed_7_9 : ClosedState 7 238 (0x400000000000000000000000000080, 0x400000000000000000000000000018552aa90000821000000000000000) :=
(br 86
(k 6 14 0x1ae518c91b63843846d92e192598678e50e636ca10df1c23945c8db22c3946f8db10a5382a4cf1c637c9b0b52642cc608b519225c5382cc6497a2341d89326c458c508516a314a107b264729a60e62146b8e50c125ca5)
closed_7_8)
set_option maxHeartbeats 8000000 in
private theorem closed_7_10 : ClosedState 7 238 (0x400000000000000000000000000080, 0x400000000000000000000000000018552aa10000821000000000000000) :=
(br 91
(k 6 16 0x2cc6f1925e85489d24c3b8c50e1294718648652bc28c708a916624c678718c51666492e1c26b86d8e11322cc4e8d70c92bc4994214a2f4488a31ae37c7187298a324ab0730df304678e329c15238c6d9be394ad)
closed_7_9)
set_option maxHeartbeats 8000000 in
private theorem closed_7_11 : ClosedState 7 238 (0x400000000000000000000000000080, 0x400000000000000000000000000018552a810000821000000000000000) :=
(br 93
(k 7 18 0x6b86d8c526438c6299208a468508e23842846f89d1ca3846b96e26c19a508db24c15e2147198a29c4d87127c3245b8e31a637c6b92a15e26c3b89312a5286d88d12a2dc6b8e12a434c5b89b12e304728a51c636c7095a15a3146d89f14a5a834c7095a10a35c649362cc4a85b9426785087094e27c6d8a50af314ab)
closed_7_10)
set_option maxHeartbeats 8000000 in
private theorem closed_7_12 : ClosedState 7 238 (0x400000000000000000000000000080, 0x400000000000000000000000000018552a010000821000000000000000) :=
(br 95
(k 6 18 0x7188116a33c4d8bb1a636c7092608d1b6548891924282d4d32841c47093e09337c5d8810ee52836cdf14257821ce310a1f46488913a2bc528e116633c990709261dc4c8a12dc37c5c8af146384ab)
closed_7_11)
set_option maxHeartbeats 8000000 in
private theorem closed_7_13 : ClosedState 7 238 (0x400000000000000000000000000080, 0x4000000000000000000000000000185528010000821000000000000000) :=
(br 97
(k 7 17 0xe51ae284708509762d46d82e4a11ca2ec548cd0b92f4718d316a2fcdf05f8d71c22745c8a724c2d4bd28c1a64e86f94238c2d4bd1ae2948505c9be33c5f8e51c2324528a72ac37c498891b63347095e0a21c45d8d7082294488e51c238cb7)
closed_7_12)
set_option maxHeartbeats 8000000 in
private theorem closed_7_14 : ClosedState 7 238 (0x400000000000000000000000000080, 0x4000000000000000000000000000185520010000821000000000000000) :=
(br 99
(k 6 17 0xd72e46f9262f45589110a17a38c990851be3945c9821ae37c668e32d42544387191a25c3789116a3346b9520b928c6095e166304558af1be5b8428931325d82e47290226c5d8a91565f8e1)
closed_7_13)
set_option maxHeartbeats 8000000 in
private theorem closed_7_15 : ClosedState 7 238 (0x400000000000000000000000000080, 0x4000000000000000000000000000185500010000821000000000000000) :=
(br 101
(k 7 21 0x1ca4c8db1122e42945d9223842ec528871322cc4d8e514236c6f98218237c7286f8e52949d0df0b93044d8bf1ae4f85c8d71c25e824cb917a2b4728d71c26385288712217c568408e327c37c930bd284729a61ca1824885c91a2844c87298a14631cbd0e527437c9f1c25584e8c51c22545d8e50e3294394990df27c6995e0b933c6b88d18e37c698af14a19e394638b924c34c7288d18e244ab17a36cb504a8b537c7298618a38c4489915a384b7)
closed_7_14)
set_option maxHeartbeats 8000000 in
private theorem closed_7_16 : ClosedState 7 238 (0x400000000000000000000000000080, 0x4000000000000000000000000000085500010000821000000000000000) :=
(br 116
(k 8 20 0x126668a11ae33c6d8d3053942608668d3182528518a712625c34ca51761724f8e11b6304b50a116a14a2fcd314e14a678db18e32c6b90a0a11664c8334991b6304871362dc4985a93e35caf06990a24c1ec638d3126578d72a432c678a11c261836c598a73045c9561261ae4d887186224708428b510e35c499421122e46b8e12944c95a0bb14e1cc4e8b72844989709b2145c8b50451261a43049b2bc558ad18635cc90db19a2ac5c97a10a2ac21c5595e2a4568c917a2dcc5)
closed_7_15)
set_option maxHeartbeats 8000000 in
private theorem closed_7_17 : ClosedState 7 238 (0x180000000000000000000000000080, 0x4000000000000000000000000000400000000000000000000000000000) :=
(br 99
(k 7 22 0x7119e27c2f8b516e1862dc2b87119a25c5a8c115e33cc91561922b42c8b51522dcb108716e1fc5889f1c6658548cb0b119c3a8830fa1964891e19620c3e92615e1cc4b89312232c4e8ad19a3242d4a125416a508b10b614c3689115630c519660b5152658a11665d8558b10722bc2f84b0ad156468588cb23cc508319627c5087d1265f8e1)
(k 8 27 0xd304e99e34c9b09d1a62945a96e2ac15633cd323c34c6691624434c6892e06d16a668d31aa2b4678c91fc2dc559260bd156668d319e518558ad196538196498a734c668d517a2b46b95219e2dc5a8c9152578b11661a617a274658b90de4d8a516a0b5254508cb1fc538538b91961dc870d30ae5b8a30cf1324b85c8b524c3348b06a99a578a91562ccbb17e3847181b44493e2f45d8e117e1f414e4f8a917a4183c87d16a2b45489d1763845f8fe07a1cc5a8ad152274708bb22c2f4a310e2bc4b8910528bd3445d8711a65586888317e3845a9263342f4e31921ae5898215a33c388851321a62b4a10d72a44a8698bb19e528c90ad2c4598b717e32c469860cb334618a711e2e4598d519238cc5))
set_option maxHeartbeats 8000000 in
private theorem closed_7_18 : ClosedState 7 238 (0x100000010000000000000000000080, 0x4000000000000000000000000000480110006000000000000000000000) :=
(br 75
(k 6 12 0x264388e516a36c6e87289514a34c5a96e26c33c6989b1ae2fca90cf18e2d46e9161ae2d46c8c71c6374c30e51ba2d4c1)
(k 8 29 0x728dd03898e4587186986319633ca10e522c2695e16a354678cb0af20c33cb921c1f45c8e511638c678d523c17233cd31961cc458710cb2d44884d1b238c6e8e50718cf0348f2dc31c718e52fc35c758d51a62fc6e93615e3745f8eb11634c5b8698d72d49f0b51ba3944587f11a2545b8698bf1aa578eb0cb1d6478759366286a8c518e1d64787136c3947588317e3744d8758cb1223648b2cc3746787f0c7394394b706e916598c51c61a65a8db1aa518e108d1a60f46a8cf17e314708629d60bf34c4590a1a632cb51c63946d94a0fe36c628871c6394578dd0d333c708678af3543546e9d61a6384bf0cb19e4d8d72a43ac728759461b6578dd1b216a2bc9f1ae5e84a84d1ae1165789116e1ec3648f0eb152438e30d731c364638b72847086e9460cf1142f94a1524d83ac8b0ce364b330c18a5f8dd18622c5185f90e3642fc7195e33c6b8628d727c35c728c52cc3745f87d19e3949b09f2f4c1))
set_option maxHeartbeats 8000000 in
private theorem closed_7_19 : ClosedState 7 238 (0x100000010000000000000000000080, 0x4000000000000000000000000000480110004000000000000000000000) :=
(br 85
(k 5 12 0x9f1b6314698bf0cb31c34cd50d335c304488d92cc7185c8dd17e728e1)
closed_7_18)
set_option maxHeartbeats 8000000 in
private theorem closed_7_20 : ClosedState 7 238 (0x100000010000000000000000000080, 0x4000000000000000000000000000480100004000000000000000000000) :=
(br 100
(k 4 11 0x6e86e91a1162843b8c1186578db0fa33c4d8b7)
closed_7_19)
set_option maxHeartbeats 8000000 in
private theorem closed_7_21 : ClosedState 7 238 (0x100000010000000000000000000080, 0x4000000000000000000000000000480100000000000000000000000000) :=
(br 86
(k 5 11 0x18e21c528973047288b1c219e2946a8e517e6986088b1d634cc30e51d631cc5)
closed_7_20)
set_option maxHeartbeats 8000000 in
private theorem closed_7_22 : ClosedState 7 238 (0x100000010000000000000000000080, 0x4000000000000000000000000000480000000000000000000000000000) :=
(br 104
(k 5 13 0x728c916a32c6a8b30cf0be1ec5991616a324708c328c4f8d317e1b2558e3)
closed_7_21)
set_option maxHeartbeats 8000000 in
private theorem closed_7_23 : ClosedState 7 238 (0x100000008000000000000000000080, 0x4000000000000000000000000000481000010000000000000000000000) :=
(br 85
(k 6 13 0x13a1a47185d97a3142f48f08f18a648cb0cd1962fc718e50a917a629361522745f8cd1262f434891354324498bb1aa2fc990d534c2f4d7)
(k 8 23 0x6d89119e3ac1ca6a8c91b65a82cc63873284990649ca2d4498db1f43ac2b4498910fa38c4398e33c8b0d51924d86a8e31ba5d829c378c91ba2b44a9d620c5a8d72f41bc6d8678c928c4384d8e324c14e648e320c36c7192e244c10d518238c6d8dd0d71ba5e93e1ca354324a718e19229ca112a1d63748f06a94222c991221922b46e8cf0825987193e28c3744197a618498c31c63945e89d10e264bf0dd0619ca31cb513a21c4f8db17e65818e658891ba33c991062d45e8b306499e25c6589f1664d8bf0773047199a1ba2545a89f106196508e511e1964d8d71c619a394bd0d72446d96e0ad3046685a89d2f4538db3841ba608e50e3334418c71960ba5f84b8bf196618708dd17a30cb71ae5482488b16a1c45f8910c932c638d50d51964f8e119a1c23743c88f1d6324b71826286a8bf1ae32c3d8a916e33431c931c226c6286a8c728c3149f1b633cd3))
set_option maxHeartbeats 8000000 in
private theorem closed_7_24 : ClosedState 7 238 (0x100000008000000000000000000080, 0x4000000000000000000000000000480000010000000000000000000000) :=
(br 108
(k 0 0 0x0)
closed_7_23)
set_option maxHeartbeats 8000000 in
private theorem closed_7_25 : ClosedState 7 238 (0x100000000000000000000000000080, 0x4000000000000000000000000000496a2001801f824000000000000000) :=
(br 99
(k 5 16 0x2b46a8ab13a33cc919a3143f8b50d527c14e2848d1c633c5698619e758718b92a42846c8e32dc2e4bf)
(k 8 21 0x33c192729860a518626ccf1aa758759422746686a8d114223430c758d11fc10a548d11861bc6a8c521c2944e9c617a3d8678bd26cbf0a709d11a3146697e38c394758d517e6193e06f14233c33c718bd16c349ca3ac668344a70e25f84d0e327c6a9460618bf3547188b2145e8758d529c344628e306090a5388d27cab1661d6354354bf0d51ca558cd0cf186648428bd1163246694a5d8528871663ac394c31463346286a850966104608c318a4f96a1aa27450829c2a8de468ab19a0a72f4598d518a3349f0e50e51aa598c519a19a4f8d1294259b20448d13347297a1d66c86c8bd19a38cb517e30c3246c9420cd1561cc2f8a717627c5a9b219a5e8bf18633c468e3294294538e31862fca92dc3146a8e515a3244e8bd1d633418a598e31aa2f4518eb0cd2ac9f0eb0539d64d8d51923345d86490e04322c9f1666786c8469420d93aca51525b8298e51c629c6a86f2fcb9))
set_option maxHeartbeats 8000000 in
private theorem closed_7_26 : ClosedState 7 238 (0x100000000000000000000000000080, 0x4000000000000000000000000000492a2001801f824000000000000000) :=
(br 110
(k 6 15 0x728eb2f42cc7589f182354a10729424d8678eb21426c6097e10a1ec5188d18226c6a952166394ad09b3640bf314538712344d89f1162dc5189d0bf1365487295a2ccab)
closed_7_25)
set_option maxHeartbeats 8000000 in
private theorem closed_7_27 : ClosedState 7 238 (0x100000000000000000000000000080, 0x4000000000000000000000000000492a2001800f824000000000000000) :=
(br 76
(k 7 17 0x3746798605a97a284758ce5b86198a2742dc6193e29c1d6339b214e1a46a8cf19a142334d92ec1d66c8410d519e5d9660a5394e30c308e0822ec758cf05a6486499a638758c714e38c284bb0cd26c6e8b71865f8364639d630c458a513638c6483b8e313e31ccd0d92ecab)
closed_7_26)
set_option maxHeartbeats 8000000 in
private theorem closed_7_28 : ClosedState 7 238 (0x100000000000000000000000000080, 0x4000000000000000000000000000492a0001800f824000000000000000) :=
(br 101
(k 8 20 0x348cd0cf16e4c89b17a19a5083ace513630c5e8d923411c4690e29c3346c8e51bc1ca4e8bb14e21c468dd2fc2ece30c30e322c438bf0f6334374668bf1c64694a0410d2728eb17e374890349d60348992dc9d1a238c5f8bb3345286e9b24f8668c911221cc50eb1162d46685288b2742dc3d8891c629c7591a5481dccd17e2cc7188910e31414a728991663646893a13a2dc5f8fe27c6e8a717a324ab04699a1fc6c8bf1523acc709f07710e33c5f8c7274558669422ec528b50cf2a4b9)
closed_7_27)
set_option maxHeartbeats 8000000 in
private theorem closed_7_29 : ClosedState 7 238 (0x100000000000000000000000000080, 0x400000000000000000000000000049220001800f824000000000000000) :=
(br 107
(k 7 19 0x8d11226c5e8599b217a3048b0c10f63ac3648d0d921c448712945f85e8a517e4e8e30eb17e274528dd27c2744d8a10a53ac468dd17e5b8468bd1861b23ac7b1aa27422c618fe1d65b8538a117a3443f89d1aa4f96a16621c5e8cf0c221471972172324348d505a27c3f8cf1c62fca31561922e46e8cf17a658538c3172354558a313a2fc2846c8e313a3545f8cb27cc7)
closed_7_28)
set_option maxHeartbeats 8000000 in
private theorem closed_7_30 : ClosedState 7 238 (0x100000000000000000000000000080, 0x400000000000000000000000000049020001800f824000000000000000) :=
(br 109
(k 7 13 0xeb0ad3640f2758d9176354a309f30427c4d8304cf2e46c85c9460fe274ab15a458528bb1121d635c8b1422fc3c8cf2dc3043f8a31363246e98a0c915a2e45f8c52146c98e32c14e5e86510e3146c85e96e32c528e318e35ca9)
closed_7_29)
set_option maxHeartbeats 8000000 in
private theorem closed_7_31 : ClosedState 7 238 (0x100000000000000000000000000080, 0x400000000000000000000000000049020001800f804000000000000000) :=
(br 65
(k 8 20 0x9d1b62f4398ad18a38c5f85c86d9821423448b0bd2ac618c915a354629d60d729c4e83f8991d633c8b0d519235cc318a638428a1136344538cf17e1d65e8d528c2f45f8d72a435c6386495a21c6889d1460fe3449f0c73146d96a0cf1922b4618b9284b30c72dc33c6889f1721bc5a8c705e93a6a8a90bd2dc7199a0c513a354eb19a33c5f8c91ae6e82949d16e17a7586896a16e5488907f1ae638c51b638ccb0db1462d4668cb15209f2945486d0e226c5a96e1d42e46590e16a2acd10b91463ac5a89d136344d70b728427466835c9d27cb305e89b35c6d98219a35cc70b3354d9)
closed_7_30)
set_option maxHeartbeats 8000000 in
private theorem closed_7_32 : ClosedState 7 238 (0x100000000000000000000000000080, 0x4000000000000000000000000000490200018007804000000000000000) :=
(br 75
(k 7 19 0x13629c6b8bf09931c18e4c8b91366a84f8db2d429c3f89916a71838c9f17e374c321415c334b713620c264c70fe2fc308a71122a4618eb1ae07b2746696a36ccb0e519629c5286315226c558db1861362d4b705d13a6b8c71ba6c8d1)
closed_7_31)
set_option maxHeartbeats 8000000 in
private theorem closed_7_33 : ClosedState 7 238 (0x80000008000000000000000000080, 0x4000000000000000000000000000500800000000000000000000000000) :=
(br 106
(k 5 15 0x629d624c548d30628925388313a3441d4689662ec2c45d8d12dc668408b1132344cf0cf13e314ab)
(k 8 26 0x718d111231c438b11ba6086d8e5136568729321823444288913e3945c8db1362643849d16a5185689910227c5c9661b66f838c5698237c728b30e52644e8729c21ca384970e128cc30569ca2cc6f8e329c3944c89f1661ca408d11621ca538b90e51a25a89b1b6648588b913e2945a8c71c23046898a1be394618e316a2e4324d10c31a24c8b133c3043a8b108929c628cf1721be4a82e4df15a4b8678d1264344a3166274136588b31924f9d61c618e2245c91e1c65286390637c7084a98627436c5c95a0ea23c4c9925b85c8c514a2544d8db0df29c5985d19e14a5f8eb1322dc6e9760d626c3984d96e34426c6e8c317227c60946186418608a329c2c4bb1c66686481924099e31cad14a2dc3246d91e15a598e31322a45d8688c91b65a8df34c3046f8891323843342388f14a68831cc11ba2a4728e118a5f8db16e19e23c3a8c717e36c6293638c344d30c53acab))
set_option maxHeartbeats 8000000 in
private theorem closed_7_34 : ClosedState 7 238 (0x80200000000000000000000000080, 0x4000000000000000000000000000500c00208400000000000000000000) :=
(br 97
(k 6 17 0x28cbd14e2b4338511923946d8538c925449836c5697a29c4a88523c324971d61ca4c86488712a19c42952085204ab)
(k 8 26 0x3e88919a38ca30ba2dc5a8b90a719a2d45e8b91c6468518cb24419a38c750ce498e505393e3241f4a31722dc5a89117a6082a8b912236c5b873126172324a70c10ea244638bd1b63e8eb11a3948f06496e304718c71661f44885e8e31a229c3f9461c62ccb916a1e4668e528438c4f8c70c914e22c6895213e3688f122172508b30c92d4324eb11a36c7290e14e3044588911a36c38c488cd1b65b86d8d120c728cb21418e2e47586396629c7196e4a81f4cb11a2cc334a70d1166358db1c6394ab07d0ba27c5384f8b718e648b30da2347584a97236c728d125c2f45988712e28c4588f10632c4f8931b6394df0b5166224498db192394990a315622c448c90c931c658a719a11e498648a711e4a8b50892cc728729325680fe5e94632c53822cbd12a3345c89912629cad0ad2cc558df1ca4d81925097a2245382cc5e94623c4d88d14e568df1562d414e4088f1425c85a9261724b8e31ca3accf))
set_option maxHeartbeats 8000000 in
private theorem closed_7_35 : ClosedState 7 238 (0x80200000000000000000000000080, 0x4000000000000000000000000000500c00208000000000000000000000) :=
(br 82
(k 6 18 0x18e33c478932b4538538e31a220c64982234488991561a22b46096e18e324538cf30c1e44a8bd2a438c4f96a37c5c8e5)
closed_7_34)
set_option maxHeartbeats 8000000 in
private theorem closed_7_36 : ClosedState 7 238 (0x80200000000000000000000000080, 0x4000000000000000000000000000500c00008000000000000000000000) :=
(br 93
(k 5 14 0x2b8ab14e2545989719e1666f8db1c61c6294b90e3304548e5)
closed_7_35)
set_option maxHeartbeats 8000000 in
private theorem closed_7_37 : ClosedState 7 238 (0x80000000000080000000000000080, 0x4000000000000000000000000000700fc0008000000000000000000000) :=
(br 89
(k 5 12 0x2c44789114224c658e10bd15a2c45c9ca08f32c31cad17a2fc6d8a32d47182d4cb1b65d899)
(k 8 26 0x16232c5289b31c5c8618b9152728568cb24c32ca703798232c6389f1cc38c7289b1963247f1c20cb31c3244f8c7304548e10c11c6619160c132c708a924419638c589821ac4d8e51c24b8990b918e30c548e106399626cad1324e83947095a3043389113a264bd0c91c217225c448cb394324658e53044f86389b1c22f4e31325182f4c91c619222c2c89110623c388e513a27c629822c41c6314c10d62c44d89713a394ad132508608890e629431c9310628c368910c114a5e8e115238cab0394b912e6189f18e2245588b15228c17c8305515620c5491e24c4d89914e384df0628b913225c63996384558638ab1c25686f946284b50b511a2444c8a50da1963b8a918a16226c8b17a1be6086086d1c230ce30cb1c6234358691862f430ca31be538719565d8628304e31263244d885196638a91862e47085e8c737c5a8304a9126314348991c65d97e15237c4c8cb13e1ca5c8e314a324db))
set_option maxHeartbeats 8000000 in
private theorem closed_7_38 : ClosedState 7 238 (0x80000000000000000000000000080, 0x4000000000000000000000000000700fd50080000e0000000000000000) :=
(br 92
(k 6 17 0xbd1b63f8770c32a46e8931361be2a4658b12cc2fc46873126374911c61962444f8a91c64b8658e11b65a81ca6d8df2f42a47097e2d4a30dd18636cbb0e51be25c6e8b51c6508a7)
(k 8 22 0x951666d8e31ba5b81ca159b61426387d09a1ca4087928c6f97a384384bf0708dd0f22ccbd1c655838c6d97a184708599ca61816e728df2f47194e1be6586586d93a2fc2fc5e94625c2f45f8cb31c1be5e8bf18e508e32b43742f4708e624c37ca70cb39436cbf1021ca2f4990c72b4196728bd1323843f85e9165586d8dd30c7194a0df1b65e8b712e1ba5d8e30df15a2cc5b8e131c30ca50b332cb10254df07f11629ce5162658c71ba055996728b31b631c388dd2fc618bd0cb1261b4718c723c3945f8dd17a25c618e30dd31ca30e117e3746387288b1c238cbd2b4a90448a51763745899631c32c6395219638c8b13e037c532a43186b1ba31ccb1c65581124882d1322ec4e88f18e2546e99638cb30c71522c4718dd25c708264cb16638c6e8e12fc2cc6e8e11c62fca10e512637c508e12b41ba6f94636cb5))
set_option maxHeartbeats 8000000 in
private theorem closed_7_39 : ClosedState 7 238 (0x80000000000000000000000000080, 0x4000000000000000000000000000700fd40080000e0000000000000000) :=
(br 96
(k 7 19 0x728dd23c31c8b16e2242f4ab0478ea244448b70c331ca307192629430c8f16a568558639462dc458992fc31c7086b17a4e86e8c71621625692e0c61c43f8b727c1cc3f88b0e325c488891462fc2acbd13e5385b8991ca2ac3588b13e2fca109f14a2745e8a71c631c2b46e8bd13e518638dd1c25f8c32a432c4586d17a30c7185f8e3274508dd2ec23c2a465926244538488b714e1ac810ad25c5a8a513e5c8df)
closed_7_38)
set_option maxHeartbeats 8000000 in
private theorem closed_7_40 : ClosedState 7 238 (0x80000000000000000000000000080, 0x4000000000000000000000000000700fd00080000e0000000000000000) :=
(br 98
(k 7 17 0xbd1be1be4c8708fe132558638db23438c5d94216a31cb10c71ca2ac388cb23c5285986316231c448a50a51325d8a124422c5a8a11621325589f0ab23cc10719962b42cc7191e13238c588c7304162599be4b827ccb0c62cc478bd1c62c427cb50db17a488658e3294294bb2a4182548a5136384348b329c274458e319636c4b8b10811b6548bb14e294c30a713623c4088d1621ca2ec910e52a45a838c9f1862c44888d25cb9)
closed_7_39)
set_option maxHeartbeats 8000000 in
private theorem closed_7_41 : ClosedState 7 238 (0x80000000000000000000000000080, 0x4000000000000000000000000000700fc00080000e0000000000000000) :=
(br 100
(k 7 19 0x18623c388a91c215238459828cb332c5e9ca11e2fc4f9820c11c6638a717e5b81f4a70b31c209e609ca1666392611617a1f44f9821242fce51c2508568a70922dc658e32c46285489f1ba18232c619ca0e323c2b89331c304b718a4b8728e31263842a45e8e1304a50599ca4c8b90bf26c32c6086395a38c388e104998e5b8a31725a8db)
closed_7_40)
set_option maxHeartbeats 8000000 in
private theorem closed_7_42 : ClosedState 7 238 (0x80000000000000000000000000080, 0x4000000000000000000000000000700fc00080000a0000000000000000) :=
(br 66
(k 7 23 0x122284528891462645b836c728dd2fcbb0c515a31c508dd30c31ce30571522fc728b51b66482ac8f0d62942f8bb1c65886e8751c6324628972e416e718591021ac3c8911322244e8dd1ca2ac2aca918a0b738c558dd15a4b89f0c72fc374bb0bf2e4c10c118a538cb)
closed_7_41)
set_option maxHeartbeats 8000000 in
private theorem closed_7_43 : ClosedState 7 238 (0x80000000000000000000000000080, 0x4000000000000000000000000000700fc0008000080000000000000000) :=
(br 65
(k 8 21 0x709862dc5d8990bb24c4f8c51422ac2ec718c51526586297e13e2fcb93041164789b15218c38c2a8ab1862c45485891e5e8bb0cb31413c4f893196608428c911e1cc4d8cb2fc7098e19627c5b8568b113e1643e8c51962547098e0c11fcbb25c18a194c10bd31c304a1274176304c7196154538db172384a302dc8b2244989d1962a4709ba0409862ec4989b1563745f1162dc6d8c71c26f836c5c8a317e2f45588b176384549be1522c4628e131cb3)
closed_7_42)
set_option maxHeartbeats 8000000 in
private theorem closed_7_44 : ClosedState 7 238 (0x200800000000000000000000000080, 0x4000000000000000000000000000582000000000000000000000000000) :=
(br 105
(k 5 11 0xc918a2fc478c111a10227c5f8c12144d8890af126568cb)
(k 8 28 0x599b23147186b1325b83c8c526c2dc50916182354a319608a38caf0b32243243d8cb1b24a8254b71be2846a8cb24c28c418d90d2678364b715e33c448b319216e4a893294224718d919e4b8408d919e2cc4d8932c41b25b8e319237c458cf1362c49f0609463545286311222c32c9716627c4c8a12d418a6c88314a1a47184590e2645988905b9164a8af0b124c2d44a93e37ca704e8a11823344896e33c4186314a32c588d912e2d433c8f0d924c5385a8cf14e4f85b9465c84c8971221bc268b110e24c6785894a224668678a51324e8b90b729cbb0c91322244788d10a354334b31be2d42d4cf0d51664d84994e2e43245c93e558314cd071942214ab064956448930e32644a86494a3044b8629622e45a95a15a10e2182d0b22144d8df16a1c63d85a8a51bc5586489b27c2644d9625f8294588ad1922e46715e10224c5091618a2e4a71361164f8568692ecc7))
set_option maxHeartbeats 8000000 in
private theorem closed_7_45 : ClosedState 7 238 (0x200000000000001000000000000080, 0x4000000000000000000000000000582a88800000000000000000000000) :=
(br 104
(k 6 17 0xaf0a31561d44f97a30415e6489f26c4389911e354354558c913e5d8a71ba08f3546e8a712627cc309b17a668d9)
(k 8 25 0x628e11323246c812a6498a27c508e11ba264b7041899274488df1925983244c88d10e5987b1962b8468d528c0432dc4388d1366286a8df2cc890cb1661846c88b136224519260b33146c89f19224cb10578d912e62899162224508dd2ec3746c8a11c204b9762bc813143b8a31321b2588659160d50de4e8d91322c4b330c0e12dc5898a37c4f94e0d512e26c5d98a24c538b1075374384578df1ba5b86e8b130ca50c50ee29c70827c709aa29c5899616e25c4f8a730ca90d9176294618dd0dd2c4314df0df1ba5495a1aa1c2314dd13a3246c837c6a87714e6289f1ba264b304b0be20c488d51be658578a51922ec5390e0b337c4c88b0ee2ec708dd13e5086f95a5e86e8b110e234428cb17a2b4528598dd314538df30416e628e11be5585b8c30509964f86290e2ac14a618c51822ac6488d1360da2986a90e5984988516230c4b89f04c96e2c4708c30e26594e2f4cd))
set_option maxHeartbeats 8000000 in
private theorem closed_7_46 : ClosedState 7 238 (0x200000000000000000000000000080, 0x4000000000000000000000000000582b99808000201000000000000000) :=
(br 78
(k 7 17 0x19a264508df1ba1d4488408e330c558870b71c63745c9522545e8718bd1aa4f86a8e313e384528dd2ec06b2dc9f18626416e2ecd521c5088f16a37c37c4f97a17a37ca932c3345e8d50d51ba2046f8ab17a4f8e111e2ec32c6a8d91522ec5e8b5254b3)
(k 8 22 0x1b2234718dd0b31c64b8df0d51722cc8f0e311e3546c90e16e2cc488df1c62d49f0629be3346c8d51ba1be2d49f2c41862cccd1ba23c718df0cd1866a8c529c172374b7077354318cb21438c6f86294e2641dcc320c1ba538a319a2c43186696638c38c599be4086688d1c637c4d88f08f1c62e46f94e264254dd05b99a26c6f8a11c238c9f0c51ba588334b33547f0951be24c5a8b916226c3182e88f1be598364b321ca50668811be24c6e8952dc618d52b425430ce314632c278658d521c314df07198628c630df16e29c7193e3d8314a713628c438d91c61c22cc4d8b916a29c9f1ba2b4bd07192e23c6f8d510e1be5e8719022cc3649f0b90e22cca72ac0ee2545088d2dc248b30ad16e4b86290e23c588b913e32c37c348b13541b2468df13e2e4a71ba0c537c4f8a714a3846e97a1ba354ab2ec67))
set_option maxHeartbeats 8000000 in
private theorem closed_7_47 : ClosedState 7 238 (0x200000000000000000000000000080, 0x4000000000000000000000000000582b99800000201000000000000000) :=
(br 87
(k 7 15 0x16e2846f820ce11aa628e31723743743f8b918a3844d9621c65184a8891262646f8e11722ec7194e162164348a313638c5c93e0922844c8e10ba37c518bb1c6244b30dd18a2cc374a31322e44f86295a38cbd0c51aa558d9)
closed_7_46)
set_option maxHeartbeats 8000000 in
private theorem closed_7_48 : ClosedState 7 238 (0x200000000000000000000000000080, 0x4000000000000000000000000000582b98800000201000000000000000) :=
(br 96
(k 6 15 0x23c6a8b719630c334b31c61c238c3789916e30c438cb1aa2ccaf0a51c632c358a91022f4a7053865152384d517232c5e93e15a314314af13e588df)
closed_7_47)
set_option maxHeartbeats 8000000 in
private theorem closed_7_49 : ClosedState 7 238 (0x200000000000000000000000000080, 0x4000000000000000000000000000582b88800000201000000000000000) :=
(br 100
(k 6 17 0xb70ab2a45d88917238c668bd0bd12a334558851c61c45a8d527c27c6f8d523c1c63392e1b210c3288313621c6f8bd146384c509d2945884b8b715631432c8d0c123c528bd2cc314598ad17a364af)
closed_7_48)
set_option maxHeartbeats 8000000 in
private theorem closed_7_50 : ClosedState 7 238 (0x200000000000000000000000000080, 0x4000000000000000000000000000582a88800000201000000000000000) :=
(br 104
(k 7 18 0xa30e3156578dd06a95e598cd0cd15e38c558bb29c3543d8751ba2642e91e15e1742bca312a2ec598990af29c2bc7119a364870df176334498dd10a4d86f8c110217a5193e1663546e94a0bb3546e85795a27c668668dd264334a51b22e4719860a52746089f2a42bcc9)
closed_7_49)
set_option maxHeartbeats 8000000 in
private theorem closed_7_51 : ClosedState 7 238 (0x200000000000000000000000000080, 0x4000000000000000000000000000582a88800000001000000000000000) :=
(br 69
(k 7 23 0x4a8658e1166374b706c96e628374b71623244794616e374ab0e118a4385997a38c16a5e8b110e38c9f0c114a3145c8ab1c65383843a88732c4d89715a3145b89314a2cc7189914e2ac6e9be15a14e628b90c51be5e89313e18a528c90c52ac5b8d92bc27c7187715e28c374d914a2b4659860c92bc368811122844e89b1561d45288f1822d4598dd0b527c304518ab29c618a91b2688cd)
closed_7_50)
set_option maxHeartbeats 8000000 in
private theorem closed_7_52 : ClosedState 7 238 (0x200000000000000000000000000080, 0x4000000000000000000000000000582a88800000000000000000000000) :=
(br 60
closed_7_45
closed_7_51)
set_option maxHeartbeats 8000000 in
private theorem closed_7_53 : ClosedState 7 238 (0x20000000000000000000000000880, 0x400000000000000000000000000079008007c000280000000000000000) :=
(br 107
(k 6 16 0x1721923649309d1724189b1a62ac1ca618c71b23446492e29c3144e88912e34c5c8d92ec26c5c8d313231c6c92223c34cb70df1ca354a30d91ca37c5d8c70d925c6d8b92fc2f4528b918a31c8d)
(k 8 24 0xa70b714e2146a8cb3741ca2ec5530c13e2acc30e6314370558d516e2a44e986234348628c33745386e8ab1bc190bd106374410cb16e24c538729825c8618b917a28c6c8c718a374bf0e516e3146c86498e1ca4294a1ca3645e872972184508dd0b71ba394c30cb1b61fc518bb1b23746397e4882ac5088f1ba6186096e28c548d918e1ba5385b97e4b85c8729963645e89316e224394bb0dd186478358bb20c638a314e05c91218ce513a2ecbf37c1ca618728bd13e364cb08d12e374bb1b628c294b70509ca274628bb2fc5392a1721d45387298631c1aca51921ba284d90df0b7186729561ca37c529821421bc5189d14a31c5598a4d8284e50ce2743286f11a374294bd16e32c186728d913a1545298a0d9274bf26437c6d8c118e28c649a20c62ac478d11422644f8cb19228c3746f89f16e264a50d92fc294608d51726286588f2a43145198e394d3))
set_option maxHeartbeats 8000000 in
private theorem closed_7_54 : ClosedState 7 238 (0x20000000000000000000000000880, 0x400000000000000000000000000079008007c000200000000000000000) :=
(br 67
(k 7 18 0xc30ea27cdf1a6154608c91b20c11be6a8b929c184268d92dc30c4289136c2f46c8d3192638648bd11a1be638d535c27c3a8c911236c2f4c71ae52834ca512a1946f8d917a5f82dcc11ae16e6385e94632c6198a0ce20c558a313630cd1)
closed_7_53)
set_option maxHeartbeats 8000000 in
private theorem closed_7_55 : ClosedState 7 238 (0x20000000000000000000000000880, 0x400000000000000000000000000078008007c000200000000000000000) :=
(br 112
(k 4 9 0x1262846d8bd17e2e46186a8c517e608d1)
closed_7_54)
set_option maxHeartbeats 8000000 in
private theorem closed_7_56 : ClosedState 7 238 (0x20000000000000000000000000880, 0x400000000000000000000000000078008007c000000000000000000000) :=
(br 69
(k 6 20 0x30c418c712e2fc2fc698bb13230cab136274388811b229cdf08714e3944d8d328c5485e89d3242e45e8831523146c8449920bd2e4728c918a468db32c31c648c33442f46f8c53043046d8b91a229ce1)
closed_7_55)
set_option maxHeartbeats 8000000 in
private theorem closed_7_57 : ClosedState 7 238 (0x20000000000000000000000000880, 0x4000000000000000000000000000780080078000000000000000000000) :=
(br 86
(k 6 13 0x29cd91820fe2ec5397e2dc2ec5f93a17222c4488d14221c4d8bb0d92fcdf0df14e3144d8d10c92945d8db16e274c70c71922e4468e109231417a638bb1123848b16e26c3849d35c294478a11ae314e5)
closed_7_56)
set_option maxHeartbeats 8000000 in
private theorem closed_7_58 : ClosedState 7 238 (0x20000000000000000000000000880, 0x4000000000000000000000000000780080038000000000000000000000) :=
(br 90
(k 6 16 0x3946f8d90bb354394a11ba1ba25c728d925434ca30d31ba37c6c86e9462ecbf0b912637c6095a1463747289517e30423cb71be538618b711a628538a51262dc5698e18a2e4c90e11aa3245c8c714a688db)
closed_7_57)
set_option maxHeartbeats 8000000 in
private theorem closed_7_59 : ClosedState 7 238 (0x20000000000000000000000000880, 0x4000000000000000000000000000780080030000000000000000000000) :=
(br 87
(k 7 21 0x1be3746a95a30c6386f8ad0b91a237c8314a384871b617a2b45089d1b63846e9761422ec4588911e2f4638c31ba728618e51c2538418a512636c438c716e106288771562ec7093e1822f46e8d528c3945a8911721647086f9822946892e1aa1ba5285095a6584e8dd1c22ec6086089d15a284d526c3845a8a91aa2e45d9a618e22c488711723846d8b71a628c539ae14a35c6e8ab17a28c2d49713a5f8d9)
closed_7_58)
set_option maxHeartbeats 8000000 in
private theorem closed_7_60 : ClosedState 7 238 (0x20000000000000000000000000880, 0x4000000000000000000000000000780080010000000000000000000000) :=
(br 89
(k 7 19 0x37c6c8bb13234c4a8c1354478e514631c5f82e8691aa264688db12a5a86a89f16e34c5f8c32941b23388b0bf2bc728bb1821425197a17a628518430e61fc358db1523945f9ba1b23042489b1522946e85a9be31c5b86e9ca35cad)
closed_7_59)
set_option maxHeartbeats 8000000 in
private theorem closed_7_61 : ClosedState 7 238 (0x20000000000000000000000000880, 0x4000000000000000000000000000780080000000000000000000000000) :=
(br 88
(k 7 16 0x6c9be0df34cb7067374374cb0cb1923646e97e31416a6f8e11ba2fcbd0c31be24cc10d11b2294648cb18a2dc6e95a1826d85c8dd16e364558b514e294e50d110a10a5a8bf0df2f436ce51b25786f8bf1a63645286e9c221c6196615a2dc708af12e6b8368d111e2f4438c51be1ba1c4af1ae34ca3)
closed_7_60)
set_option maxHeartbeats 8000000 in
private theorem closed_7_62 : ClosedState 7 238 (0x20000000000000000000000000880, 0x4000000000000000000000000000780000000000000000000000000000) :=
(br 103
(k 6 15 0xdd1a49d18213a30c688c125c5586e9a616a2ac4d8d322c304568bd0bd324870a93846d8568a91821825188917a3742849f0d32c46d95e1c22ac698952cc34c4389d1865f8d7)
closed_7_61)
set_option maxHeartbeats 8000000 in
private theorem closed_7_63 : ClosedState 7 238 (0x40000000000000000000000000880, 0x40000000000000000000000000007a05f8000000100000000000000000) :=
(br 93
(k 6 14 0x2145085289515a384d71260e13146d8d728c3045289514e2b44792e10a2c4508c52ac36c6289b1c25c8bf0d71423145c8bf2bc37c5f8bd1b6598dd)
(k 8 20 0x1321722d47086b8ad24c3649730c2e4708b52f414237c709823144c93e0b91ba6d87b1022742e4c30619726b830cb925c35c7087d18a60946182182518b109a1825687911e2d45e8df29c26c5c8a51b23846b8df06b90a364c32ac18625c478c1384364910d21cc30c6c9363741ba5e8c11b225c6197218a2e4709565b85e8c50dd17a518609ae13e2888b0b730c2f83745498230c5e8d71ec374630bd37c4e8618b513a37c588dd25c2e42e4c111625c2887b23c1626e8e118637c4f86f9ae5585b8e1186214388970c62f46f94e1865297e0529b65e8c502c4ab37cbf08112e294c30bf17a23c1c88110a1a44c8db1ae30ca31b25782f45c8db1ba6f86c8bd2dc3742e8bd1b635c588a90dd26c1e43a91e27cc10bd28c3645b8bd2b43045a8bd29c2f44f8a91ba2fc488d92bcb3))
set_option maxHeartbeats 8000000 in
private theorem closed_7_64 : ClosedState 7 238 (0x40000000000000000000000000880, 0x40000000000000000000000000007a0578000000100000000000000000) :=
(br 103
(k 6 15 0x6087d1ba2b4618304d716228c4788e2646286b8ad0fa30cab14a1825084a8a5186374bf0d91862ac528bf2cc1623049b16a5b8588c5102364508d70a128caf)
closed_7_63)
set_option maxHeartbeats 8000000 in
private theorem closed_7_65 : ClosedState 7 238 (0x40000000000000000000000000880, 0x40000000000000000000000000007a0478000000100000000000000000) :=
(br 104
(k 6 14 0xa115a2ec378b71860c33844793a3742746e96a3042d4b30b319e3746194a0dd1bc408b329c2c4618950ca2a45a8a51362cc4f8dd16e28cb9)
closed_7_64)
set_option maxHeartbeats 8000000 in
private theorem closed_7_66 : ClosedState 7 238 (0x40000000000000000000000000880, 0x40000000000000000000000000007a0478000000000000000000000000) :=
(br 68
(k 6 14 0x17a0c135cc313237c5f84e8a10a13044c94617e1e44b899142374bb05f9262f4b30bd1662ec5f94e1723746195e19e2945385c8d736cab0c31822ac5c8dd314374d1)
closed_7_65)
set_option maxHeartbeats 8000000 in
private theorem closed_7_67 : ClosedState 7 238 (0x40000000000000000000000000880, 0x40000000000000000000000000007a0078000000000000000000000000) :=
(br 106
(k 7 18 0x6d96e1f4448df04a897384bf14a1dc2fc5c88915235c4c8df27c688cf05c83b13a5f8b71621d4548df19e35c4c9361b65682e46889917c5b97609917e708d117636ca70a116e1d4138e10ee27c588a90bf1822b44f8cf2245d8a52ac35c6889914e2fc5089b0d72a4568bd14a364af)
closed_7_66)
set_option maxHeartbeats 8000000 in
private theorem closed_7_68 : ClosedState 7 238 (0x40000000000000000000000000880, 0x40000000000000000000000000007a0070000000000000000000000000) :=
(br 99
(k 6 15 0x2e46b8d50b917a6e89111a1ae2e4c11660b63144d9b630c528b10a71162946289b0d22c4598b7186558458c517a5f8e1)
closed_7_67)
set_option maxHeartbeats 8000000 in
private theorem closed_7_69 : ClosedState 7 238 (0x40000000000000000000000000880, 0x40000000000000000000000000007a0060000000000000000000000000) :=
(br 100
(k 7 22 0x17e3142f49d0c51be398d11521c22646f9763044b8cf14a18a478dd06197e284629560d117e6f8628bf28c3144991e57837cbf176314708c3156304a70a30ea2f4529660d137c6096a1a22cc3b8a70df314b10348ab28c6085f93e274478e131c29c6886b14a1ec6c8bb35428c558e11862943386a8ee27c354930df23c4b8c71662d4b9)
closed_7_68)
set_option maxHeartbeats 8000000 in
private theorem closed_7_70 : ClosedState 7 238 (0x40000000000000000000000000880, 0x40000000000000000000000000007a0040000000000000000000000000) :=
(br 101
(k 8 29 0x254c31441c88d16a19433c911361f422c3f88f1361a45f86f11a2541d0159161d4370c911a1bc5989114c5d84d8bf1224985f89b0f225c378bb14a3447b05299e24cd70d114a6a8bd0b31522444b86f8a924c5d8a31aa344890d50e622c408bb13233c4d8c10de234688df0bb324a10411862d44d8911aa344a70b31366d86d8d717e30c3048d08d294358d50c30d236c6b8a52243246f9425586189911e26c3d8b3156344678bd1765b8458a11761fc5b89d1b236cad0df17e1ec6d8c31a2186448d71362ec568a30a92dc6c95e16a3243e88118233c4d8a10de08911a159562b4c50ab09a2943d89916e254568c51a236cc7)
closed_7_69)
set_option maxHeartbeats 8000000 in
private theorem closed_7_71 : ClosedState 7 238 (0x40000000000000000000000000880, 0x40000000000000000000000000007a0000000000000000000000000000) :=
(br 102
(k 7 22 0x15232c6d889186294354731321ae688c71922b43843e86f15236c6b9561aa3446d93e065936548ad14a28432c991ae1a4448c92bc324708608911525f8891a235ca70c519e264b706a95e214649621826e830ccb0cb2bc5886d2cc2dc5389f1665e8598d719226c688b118a374b9)
closed_7_70)
set_option maxHeartbeats 8000000 in
private theorem closed_7_72 : ClosedState 7 238 (0x10000000000000000000000000880, 0x40000000000000000000000000007e0015f82000000000000000000000) :=
(br 102
(k 5 10 0x1a62d46186986d9961c44c8c31b25785796216a2a4588d528c14267865986364a7)
(k 8 22 0x658d118624c5382b4d91be3445399e28c6e82b46f966374208a50ca1b4374771622a435c658791b62645899e2486a89716633c6586c9862f82f8a50cb14e6a86d0f635c37c548af0af20c538d733c3646f8731ae30c6995a37437c588d90b11a6678a915a14e35c579861585689516219e288d71866d86616a34432c9312a0f2374578952cc2644a8cf30c2546e8b51aa538538d91522c46a9461ba2d46186a8df2cc6892e18633c6a92215e354548b1132294518931ba0ea538971ae3442a4598a51626784a0e8354d91be1b2568db1ba16a374d30c31462cc6e9a20d51866c8d333ca10689be3642cc4a8b133c6b86f8af2842c4d50cf15e35cc30b31863746a8a929c9f0df1a63542843a8af12e3746896628c6c86798629c9b0438971a2598a11ae30c53830ca31be5a86f962186204588dd1a2186308d72b48f0b519630c8d0b315e2345a89f0cf2c48b))
set_option maxHeartbeats 8000000 in
private theorem closed_7_73 : ClosedState 7 238 (0x10000000000000000000000000880, 0x40000000000000000000000000007e0015f80000000000000000000000) :=
(br 85
(k 5 13 0x588b515a0d45985514232c3342a9aa1b21e45798635c3341a8970aa1946b8b51aa538dd)
closed_7_72)
set_option maxHeartbeats 8000000 in
private theorem closed_7_74 : ClosedState 7 238 (0x10000000000000000000000000880, 0x40000000000000000000000000007e0015f00000000000000000000000) :=
(br 91
(k 6 16 0x15e2846588108329c0fe2d4578563b89b0af1a623c529b62ac2c4678cd22c37c9f1321ba2c46a9460db34c458790ea2c4b30cd30c19e374d31be1d493)
closed_7_73)
set_option maxHeartbeats 8000000 in
private theorem closed_7_75 : ClosedState 7 238 (0x10000000000000000000000000880, 0x40000000000000000000000000007e0005f00000000000000000000000) :=
(br 100
(k 6 16 0x1be34c458a51ae2d4558a311e27c618b306995a37c6189f1322845994e1022344e8c31466685989319e5b8dd)
closed_7_74)
set_option maxHeartbeats 8000000 in
private theorem closed_7_76 : ClosedState 7 238 (0x10000000000000000000000000880, 0x40000000000000000000000000007e0005e00000000000000000000000) :=
(br 92
(k 6 19 0xdf1562b44d88f0df19e4b8c31ae2d46d86f8e6338234569be2a45a91618635c6d94e1b25786f9462dc648dd)
closed_7_75)
set_option maxHeartbeats 8000000 in
private theorem closed_7_77 : ClosedState 7 238 (0x10000000000000000000000000880, 0x40000000000000000000000000007e0005c00000000000000000000000) :=
(br 93
(k 5 11 0xb516629c658528d72e46882488b0d725c538698a92dc5a8529665689d0d91a2668dd)
closed_7_76)
set_option maxHeartbeats 8000000 in
private theorem closed_7_78 : ClosedState 7 238 (0x10000000000000000000000000880, 0x40000000000000000000000000007e0005800000000000000000000000) :=
(br 94
(k 6 19 0x9317221c558b115a2ccdf1ba1dc6d8418d913a2c43a95e27c1666f87306a1443d8cb1ba5385789f14e6184e8a515e66824ca916a1664586d2dc37c698db186364910a51a2374bb)
closed_7_77)
set_option maxHeartbeats 8000000 in
private theorem closed_7_79 : ClosedState 7 238 (0x10000000000000000000000000880, 0x40000000000000000000000000007e0005000000000000000000000000) :=
(br 95
(k 6 17 0x1562f45388112a0a71526f97216a4b85885b09a18c2a88114e2f44b8913544f8698df12636cd70df1561245c8af12e5682a4d333c0e4268bd1a26685c84d1a235cbb)
closed_7_78)
set_option maxHeartbeats 8000000 in
private theorem closed_7_80 : ClosedState 7 238 (0x10000000000000000000000000880, 0x40000000000000000000000000007e0004000000000000000000000000) :=
(br 96
(k 6 16 0xc31ae2ec6c8a51aa33430c6e92e24c3645d9560ca5b89f08b11a24c294498d32741948f0d318624c9716e6783789313e2ac5b97e0fa2d4528751b25c8df)
closed_7_79)
set_option maxHeartbeats 8000000 in
private theorem closed_7_81 : ClosedState 7 238 (0x10000000000000000000000000880, 0x40000000000000000000000000007e0000000000000000000000000000) :=
(br 98
(k 6 18 0x14a2045d8dd1b61b4568a33341964f8791162645a8bb14e1fc368ad1aa3346d9b21b25e8b90b30c61fc248d90d927c3647b17e106518cf0a32e4c1)
closed_7_80)
set_option maxHeartbeats 8000000 in
private theorem closed_7_82 : ClosedState 7 238 (0x8000000000000000000000000880, 0x40000000000000000000000000007f0000bc0000000000000000000000) :=
(br 89
(k 6 18 0xf2374c512e31c528d719628c6d8890a11ae32ccd08914a314678c715e26c6b9aa14a314668dd0cb19a5086c9464f86586593e588578a119623c6b9a619624c6d8d715e2446c94e11234c2e8731462c4568c519e2bcbd)
(k 8 22 0x6493a314678991b625c6a8cd10209f12628c4399230c468cb0d11a4488cd1ae548d304e99636c6394a18e354a10c30c723439817c25992184468d91ba30c9b0cf1262046e94a0c933c689a61a26b95a1b63645188913219e6e88f07519e4f8a91ae15a688d52ac11e35c68873142648648cd0fa20c49885102234658db31c1b63393213236c4895618e6a94e196344698698c70d21bc32cc3284668668d31aa5184e9520cb1ae2b8691b2528358d12b435ca70a30ea294668830d630c568a7152364ab2f4324698930c91a2678a50d136c3148b15615a374c308b1422046d8d11ba65813e3449d324618db1563746a9461a23746a94e1a22946a85114e2ac6b84b0d128cbd1b25784d8518d518a6e86892e17c65827ccb1b21644b8af0e236ca511e09f344618cb2ac32c468c531c364628db11a568658c52f4b1))
set_option maxHeartbeats 8000000 in
private theorem closed_7_83 : ClosedState 7 238 (0x8000000000000000000000000880, 0x40000000000000000000000000007f0000b80000000000000000000000) :=
(br 90
(k 6 15 0x37414e678b117a1442f8a518e6585e8d11aa5185e8d51a24985e8d11aa2944889314e33c4c8c72ac3442c95e0e2374558a9196598db)
closed_7_82)
set_option maxHeartbeats 8000000 in
private theorem closed_7_84 : ClosedState 7 238 (0x8000000000000000000000000880, 0x40000000000000000000000000007f0000b00000000000000000000000) :=
(br 91
(k 7 25 0x146408bd12620c5488b32434497122334698c311a35c3146688d36c204368a91ae6e84e8d10e62345486519a3646d93e1b633c448d31ba528508d917a35c678a30d926c3645093e598568d114635c35ca10cd19e4d8689ba5586e89119236c5994e19236cb50c316636c6c98e15e21cb1)
closed_7_83)
set_option maxHeartbeats 8000000 in
private theorem closed_7_85 : ClosedState 7 238 (0x8000000000000000000000000880, 0x40000000000000000000000000007f0000a00000000000000000000000) :=
(br 92
(k 7 20 0x19c6988314a0e2244348a111a324668c722c364528c719a12a589961922243245e9623746a9461b21ac448dd19e29465956162364448a50be20c488ab2dc2ac418c913e32c6a8853442f46487318e20c6e88d09530cad0d119e364284bd0912dc3545e946234a7152112354668a10668ce4f8dd14a598b50628cf17a158ad16a364af)
closed_7_84)
set_option maxHeartbeats 8000000 in
private theorem closed_7_86 : ClosedState 7 238 (0x8000000000000000000000000880, 0x40000000000000000000000000007f0000800000000000000000000000) :=
(br 93
(k 7 23 0x1a210a2c45299223461814a5e9a65686f0ad2e42e4a10d12ac2942486110a3545593e0bd17c5089b1b4548a30418a5156428c31a63545495e1aa538699660c2224518cb14a6b8618cf1b62a45c8d52441ae5e8b11923146396e1b6314538b11565a8dd)
closed_7_85)
set_option maxHeartbeats 8000000 in
private theorem closed_7_87 : ClosedState 7 238 (0x8000000000000000000000000880, 0x40000000000000000000000000007f0000000000000000000000000000) :=
(br 95
(k 7 22 0x9d2f4628d313636c458688d52bc6c84e8d528c548688db15e2a45a8d91864786a8a50b2254668d125c3246a8b514a5c86885f1b21cc658db31c1cc658c71322f46894e1b65685e8d10fa334528d518e36c354a72ac254698bd1aa36c478a518612a4b831c3d1b6154ab09526c2f4ad18a5882f4890be2942f46d9563144b8d72dc36c6a8cd16a2f43645e92234c3645e962598628891a21662ac71122234bb)
closed_7_86)
set_option maxHeartbeats 8000000 in
private theorem closed_7_88 : ClosedState 7 238 (0x880, 0x40000000000000000000000000007f0000000000000000000000000000) :=
(br 111
closed_7_87
(k 0 0 0x0))
set_option maxHeartbeats 8000000 in
private theorem closed_7_89 : ClosedState 7 238 (0x40000000000000000000000002080, 0x400000000000000000000000000079015a0200d0000000000000000800) :=
(br 80
(k 6 13 0x608e313631437c6b9621ba1acb706e9462b4608df1ae2ecbd0b71825f8608b71761b63c8811c65385f88d0b92dc578a7354354348bb15a35c608b70f26583c8d91ba2c4cf)
(k 8 18 0x16a36c468718d71aa2a44a97e17e4d8628b71b62544697618a2b46d8e311a35c498c132c17e658b716226c6d8af176678628f217e33c6c8c116e1b64d9ba0398db2bce30d719e36cd90dd15a33c6d9260ad364499960b92c4bb1821e49705b8db3542a4c508d2ec4886a98233c3c8678ad16e1d4468c51cc172478e30b637c5b8469765f8718bf19e6c82bc489523645f8c111a24c6a8ad1ae6595613619e2dc468d52ac6b86e8b91ae6d8354ab1ae2fc6c95e0b92ac678bf0fa35cc10559522b45a8d71b62f4609963f86b8df0c61cc3887d18a2fc304588c52dc6a8498bd36c21c4d8dd1ae718bb29c2fc5c88b1b61b635cc10b92ec374bd1960f26794a1361f46d88d15625c608ad10e0812f4628ab1b65c86c95e1726b871976354a3))
set_option maxHeartbeats 8000000 in
private theorem closed_7_90 : ClosedState 7 238 (0x40000000000000000000000002080, 0x400000000000000000000000000079015a020050000000000000000800) :=
(br 79
(k 5 18 0x6e97e35c2f4488af12e2846a8a51ae29c549c637c678b51b60bf2a46295617a1e4bb0a118a35cc1)
closed_7_89)
set_option maxHeartbeats 8000000 in
private theorem closed_7_91 : ClosedState 7 238 (0x40000000000000000000000002080, 0x400000000000000000000000000079015a020010000000000000000800) :=
(br 78
(k 6 13 0x1ae16e26c548a138c6d8dd0df31437cb919e1725d82d4d910218c678a11be2ec6282fc9b2a45299618a1ec658e31ba27c55879102354a3)
closed_7_90)
set_option maxHeartbeats 8000000 in
private theorem closed_7_92 : ClosedState 7 238 (0x40000000000000000000000002080, 0x400000000000000000000000000079015a020000000000000000000800) :=
(br 76
(k 5 14 0x1ba23c5a8910f237cbd16e1461ec398d51be38cc119e1f41b61f4569ae5d85b8cf1c66586e8cf196254a5)
closed_7_91)
set_option maxHeartbeats 8000000 in
private theorem closed_7_93 : ClosedState 7 238 (0x40000000000000000000000002080, 0x4000000000000000000000000000790158020000000000000000000800) :=
(br 97
(k 6 19 0xe313e3645187d0d91525a85e8db1e446827c5190238c4c92e3043147309b13235ccf04d9963044f94a1825d8658df12233c3e8c11ae558408d92bc2044c8c11ae182558e31b65384d83918237c5e9721562e4ad)
closed_7_92)
set_option maxHeartbeats 8000000 in
private theorem closed_7_94 : ClosedState 7 238 (0x40000000000000000000000002080, 0x4000000000000000000000000000790150020000000000000000000800) :=
(br 99
(k 6 15 0x1ba2fc478d70b91ae2fcc10b7234528c31561ae2fc5587b11e30caf0db13a2545b8a5132658618db1762645c8dd11e5684c9aa1b6264b10c11862c4cf)
closed_7_93)
set_option maxHeartbeats 8000000 in
private theorem closed_7_95 : ClosedState 7 238 (0x40000000000000000000000002080, 0x4000000000000000000000000000790140020000000000000000000800) :=
(br 100
(k 7 15 0xbd1ba38c1c47188d126458718cb2a4374c50a508227c6a8628e62f4af0c51c65a837ca118a33cb106a8af0f62f4379422946294e18a2d44787b1ba3045886294e22c679560f629c3e8c11be618438cf12a374c70a317a24c558b518631cb9)
closed_7_94)
set_option maxHeartbeats 8000000 in
private theorem closed_7_96 : ClosedState 7 238 (0x40000000000000000000000002080, 0x4000000000000000000000000000790100020000000000000000000800) :=
(br 102
(k 6 17 0x638cf0cb17e2dc678b11ae4987313218a33c358bf13261830c629962c46d8c11ae548658c317e284af1ba186648548d71022646195a1aa25c5f89d126374638d71925c8e3)
closed_7_95)
set_option maxHeartbeats 8000000 in
private theorem closed_7_97 : ClosedState 7 238 (0x40000000000000000000000002080, 0x4000000000000000000000000000790000020000000000000000000800) :=
(br 104
(k 6 17 0x35c478870f22d42d4cb1b20b72849b09b1ec5289117216e6e83245c9be2b4478b716a29c6b8a522c3245c94618e33c5c8a51ae618528b11ae374cd)
closed_7_96)
set_option maxHeartbeats 8000000 in
private theorem closed_7_98 : ClosedState 7 238 (0x40000000000000000000000002080, 0x4000000000000000000000000000790000000000000000000000000800) :=
(br 89
(k 7 21 0x19e2a4558db0b22dc304cb0cf1c636c4b8a917e2acc30d916a438208711b638c4c9362f41ba4c8d90fe36ca515e0c11f4388db1ba2dc468bd29c2f42b4d70bf26c6788714a58825c991822fc36cb11ba2bcbb0c11862f46d9721822345b8bd19e2c4538b91362947199a13222c618b511a1dc588bd14e1ba5586193e2e4c90d719230c668dd34424c658ab1622fc608e30dd29cc7)
closed_7_97)
set_option maxHeartbeats 8000000 in
private theorem closed_7_99 : ClosedState 7 238 (0x40000000000000000000000002080, 0x4000000000000000000000000000780000000000000000000000000800) :=
(br 112
(k 8 23 0xbd27c3d8ab1463241822c4468df156498bd2fc1465c8b11b227c6d8bd2842fc4d89f15636c3f8a323c2f4810c124417e5c89f14a2cc6c8c11562d46d92e09621c5a87915628c4d89514237c6d96e0b93046d8b730c3245b8c12642fc618c91b21aa324a31ae538388a10ea2c44e87d1b6668508b51563646a95a1822fc648a3136274c506f8972e4668510da35c3d8c31461ae478b3156156548a51b2578508a31aa294628b33440fa2744c8630e227c9317a29c688af08f2dcbb)
closed_7_98)
set_option maxHeartbeats 8000000 in
private theorem closed_7_100 : ClosedState 7 238 (0x10000000000000000000000002080, 0x40000000000000000000000000007c0004018000000000000000000800) :=
(br 96
(k 6 16 0x1ae1f45b8cd1aa2fc3686b95213a5985b9723742cc6e8bf2d4364ad0dd15a32cbd1be16e33c568bd14a354e3)
(k 8 33 0x6d9be254354528930ba13c258590ea6c8730ee21c4b8c91a23742543a8c91b65c8658cf19236c6e8d313e5482e4df1a2354a31ae0cf34c338c910e23c6b8599be56828c2a8d31aa5699a1a64c8598b910e26c288d70d7364128dd07a3243746a9461b237c7919a538438a71a21722b4df0ad166274648a515227c659b21aa35ca32ac4882b4d31561c46e8b91ae1dc688db2d41b62a46884d1aa2ccd32fc19a538d711a1aa5189d1722b4598598b912e2546d96a1b2559860a710e27c688bf34c3389d1ae33c548b91867182a4658a115a33c6d9a61422d4df1560bf2a45689b1222645399a1965296e19a1b25a85a92e19e2fc5a8ee2a4688dd0688be6b85a98617e2b4668dd1ae538e307119e374b72ec13e23c5986d17e15c5b8d534c26ccd06f8b734c668db2945384a8dd18636cb505f91236c568dd0e6548568d31b66c8e30d11ba5d85b8552e4bd))
set_option maxHeartbeats 8000000 in
private theorem closed_7_101 : ClosedState 7 238 (0x10000000000000000000000002080, 0x40000000000000000000000000007c0004010000000000000000000800) :=
(br 87
(k 7 20 0x152658698bb16e128550a51526785d8cf11238ccd0b71ba36c478810ea28c7195a0a534c6f8b30821dc438cd1c65e8b90450aa334a10bd1ba2ec6685299e38ca71a20ad34c6f8db2d436c598e31a233c5d98607b1965689315630c388d11722845d8911a61225a86f2fc2dc618b9112294678dd1be608678c116a16a4f8a71b66b8d9)
closed_7_100)
set_option maxHeartbeats 8000000 in
private theorem closed_7_102 : ClosedState 7 238 (0x10000000000000000000000002080, 0x40000000000000000000000000007c0000010000000000000000000800) :=
(br 98
(k 6 16 0x32c518e30e313a1543c8d517a1f46686a8cb14e2f49f0cb244d917e0a33346c95e0e33346c87916e5d85186513a38c5b8dd2d435c3d8cf0fe20c668e317e2dc2444f95e09f2ec3f8e328c5a84b8592b4c1)
closed_7_101)
set_option maxHeartbeats 8000000 in
private theorem closed_7_103 : ClosedState 7 238 (0x10000000000000000000000002080, 0x40000000000000000000000000007c0000000000000000000000000800) :=
(br 88
(k 7 19 0x1be34c6d8a50bd17e598c109b1425b8dd0d11ba5d85a8bd1a22346e9c61825685799e1b61fc5f8911ba334718ad19e5386a86519e1262587516a294d90a50d92346a8dd06c81a499ae0aa2d4498dd1b629c5d8d72ac5c85b8db0c12b4558b3172618618b317238cc5)
closed_7_102)
set_option maxHeartbeats 8000000 in
private theorem closed_7_104 : ClosedState 7 238 (0x1002080, 0x40000000000000000000000000007d0000000000000000000000000800) :=
(br 109
(k 5 12 0x2ac24cbb1422b4618558ad31c2fcb714a11e294b10911b21a4638a5156538508cb14a598af)
(k 8 26 0x1a22b4bd1922942944d96e15a5385c8ab1345086888911e18c528af1562a45d84d0943a84488b16e1d4bf18615624c548c319e1a2539961a22545293a27c2fcb30cb15a2fc598a52c433c558bf16230c2c45f8f624c5d89f1662b4b505997a32c648cf13a1623246786e1863386490e1964f85c94216633ca30c32ec324588bd14a2cc5f96e2b45798a0bf34c3c8c91523441e46990e1843246893a28430c6713e172284b114e2bcd506597a2c4628d118624c5586a93e18c0dc5a96613e354a93341422fc5e8a519a4589d0aa20461893156142598559966386a89f16a2dc4e8ab14a02b34cb319618a618638c30ca2dcad15e6b85286712226c558750791721b8c917e31c33c6496e18e1543a89b12a27c558a11aa438398cf13a31c4a9a21922f4528711a2254d70a11962ac678b929c294668d718e2e4c50c918e3444d8c52b4d9))
set_option maxHeartbeats 8000000 in
private theorem closed_7_105 : ClosedState 7 238 (0x20000000000000000000000002080, 0x40000000000000000000000000007d0007200000000000000001000800) :=
(br 90
(k 6 19 0xbd0d6488c712633c5c87b15622c264348bf28c6a86999215e3244987b0e6568698bf1920f42a87d12e5884e8d10f6184d906711634c5c952156598db)
(k 8 24 0xd51b22ac4c8c911a2746b8438d71221dc458dd13a3246d97214a22c4e8db132364518a10d927c648a72fc32c2fc5589f10e344df11e08b3749910a35cb10d711a2ac2c45c88d244648d51ba1cc2889d09d26c478274d92646d84189f1ba2c43986a90e23c658db1b25786a8d91a24b84e8c912a3446a9465b86f8d316236c6b8cb17e324cf0679922bc37ccb04a9a63646f96e1a6354b91b635ca90d916232c6a8b91321be35c3689b1962e4579161ba2e46a8d72a4ad0488558af2a42bcb108517225457916264df0dd17e21c2e8c916e6c8578b71521ec4d8b91a2398548ad1363446594614650837caf1160fc3d8cb1365297a1be2745c8658df1321f4448db1b2528c908f2dc6784c89f16e224298cf1b25e82f48b0ce204658d115e35c154830af284ad0af1a635ca931c14234c458dd16e2e4df1a23643745b8b91a24b86f8d917a344a30d92a46d86c94e1a235cc70d32fcb3))
set_option maxHeartbeats 8000000 in
private theorem closed_7_106 : ClosedState 7 238 (0x20000000000000000000000002080, 0x40000000000000000000000000007d0007000000000000000001000800) :=
(br 93
(k 6 17 0x2dcc913e2b45786c956192378970d92842849117e1be35c559721b25885c96a112284d30db13e2c45e88d092598dd)
closed_7_105)
set_option maxHeartbeats 8000000 in
private theorem closed_7_107 : ClosedState 7 238 (0x20000000000000000000000002080, 0x40000000000000000000000000007d0006000000000000000001000800) :=
(br 96
(k 7 20 0x19e1f424c438d323c4186792e19e578d503e89d2346a8af284688498a115e354b90c71921c4508d11aa538cb0c914234c438af1b6354a30af0c92d4508d1172568b30cb1a6354578b92a42743787b16e5d86788d1425e8df)
closed_7_106)
set_option maxHeartbeats 8000000 in
private theorem closed_7_108 : ClosedState 7 238 (0x20000000000000000000000002080, 0x40000000000000000000000000007d0004000000000000000001000800) :=
(br 97
(k 6 15 0x1b617c428a719223c588cf3042f4678951721724885e94226c4f9be1be3745f8d71aa5b8244508b937c688c12741726f8971aa324638db2d412a6f8c71b635c6486f93e5486d8b91ba12a2f4a114e224bb)
closed_7_107)
set_option maxHeartbeats 8000000 in
private theorem closed_7_109 : ClosedState 7 238 (0x20000000000000000000000002080, 0x40000000000000000000000000007d0000000000000000000001000800) :=
(br 98
(k 7 18 0x17a35c478ad17e1a63646b89b13a518b306b9b21966989b13a4586c871106344508cf17e4b8698d92ec1bc408cf31c34c4b94a18e5b84b8bb1ba274b9162152274518ad17612c288cf1aa2845c9820c91f46e8b71725a8c3)
closed_7_108)
set_option maxHeartbeats 8000000 in
private theorem closed_7_110 : ClosedState 7 238 (0x8000000000000000000000002080, 0x40000000000000000000000000007f0000370000000000000001000800) :=
(br 101
(k 6 23 0x2f8cd0de1a44487b17e1944f82a4c523c688751ae21c30c8d1261ae648a70951ae28c5397a19229c5e89317e528538cd0e22a44b8c31b635cab0a517a36cc70a71562f4528a311636ccf)
(k 8 22 0xa70a51b2578ad0c51a2678678ad0ca1cc4b8bf1ba5b8578d917a1a6538d51322fcab05f97a3546e85f8d5364930a71ae244328cf1aa2645593e17e2ac678579a234c9d0d112a2644e8931a612e274b704e9a2364af15a3144f86899e4386789917a33433cc509927c6a94618a2644d8d50d12742743d8bd2dc2f4bf0cf24c3746794a15a33ca705295e24c5393e648344811ba34c364368931a66489513e3346a8a71321a62246a97a5085b8bd1ae324344cd2a415a3249b17e28c6a85f9562645285b94e14a364af0c92a4db0a9036cc933c6b95a19a35c5e97e4685e88d14a29c4c89715635c36c558af15235c6497e27c36c508af3148f0bf08f1023246e98a334334db1aa2f41aa1a8d717e548508db2bc354508731061846d88f27c5686299e15a5598618a354448991a21ae30c418bd2b43446c97e1b224c6b8bd112558569b619227c678b71325284c8ab1b6344344a129cc7))
set_option maxHeartbeats 8000000 in
private theorem closed_7_111 : ClosedState 7 238 (0x8000000000000000000000002080, 0x40000000000000000000000000007f0000360000000000000001000800) :=
(br 88
(k 7 20 0x1d42e86d10e2146a9a21ba648b70d136c6183448523c468618d11b634cc506a85617cbf0508d31d42b8628ba1144388f11a6581f85512e1fc3688116e34c6c94a0da354558512f430c458d317e2f4648c511a5686d8d919630cc7)
closed_7_110)
set_option maxHeartbeats 8000000 in
private theorem closed_7_112 : ClosedState 7 238 (0x8000000000000000000000002080, 0x40000000000000000000000000007f0000340000000000000001000800) :=
(br 89
(k 7 17 0x1ae2ac30c5f8ad17a2ac679b23546e8710d50e2374990dd19623c4686a93e2645f9620a5364588d529c1a66e8bd1ae30c6c8539aa5083c8ad1ba33c5f8b7146196668d72a4314668d931c142668c313624c5f8a714a2bcdb)
closed_7_111)
set_option maxHeartbeats 8000000 in
private theorem closed_7_113 : ClosedState 7 238 (0x8000000000000000000000002080, 0x40000000000000000000000000007f0000300000000000000001000800) :=
(br 90
(k 6 24 0x19a5e8d719e30ccb0ba3746a8990aa1bc344c90ab2144f8af0c32dc192659262943446485f12a1ec678c729c2f4688991922fc6a8a518e5886495a152598db)
closed_7_112)
set_option maxHeartbeats 8000000 in
private theorem closed_7_114 : ClosedState 7 238 (0x8000000000000000000000002080, 0x40000000000000000000000000007f0000200000000000000001000800) :=
(br 92
(k 7 18 0x638d90ba08f2944b9623442945f93a21c344b706c8c52f46489d1123746a94614614c4a86513a25c5b8d91aa5082f46e8d513a3642b2bc3246e8a5162354678d11a62bca70dd14a33c6a82948b12e3545388f11a5889d2cc2cc5195216e2042685519e32c6e85e94e294ab0bf1923742f4a30ae11233c6c95e2a4ad09d12a13a3987f19e17a314b109d2a4558ad166618678a71663745f8d514a2a4b5)
closed_7_113)
set_option maxHeartbeats 8000000 in
private theorem closed_7_115 : ClosedState 7 238 (0x8000000000000000000000002080, 0x40000000000000000000000000007f0000000000000000000001000800) :=
(br 93
(k 6 20 0x254bf19e2b4618b9196116638618c910a36c638ad3142349f09518a31c5c94228c2e4468c92942bc5e85c94232c4894e14a31cd705c9aa344ab0c919e314b70d315a31c6b96616e5a8dd)
closed_7_114)
set_option maxHeartbeats 8000000 in
private theorem closed_7_116 : ClosedState 7 238 (0x2080, 0x40000000000000000000000000007f0000000000000000000001000800) :=
(br 111
closed_7_115
(k 0 0 0x0))
set_option maxHeartbeats 8000000 in
private theorem closed_7_117 : ClosedState 7 238 (0x400000000000000000000000000a0, 0x40000000000000000000000000007801fa000000000000000000002800) :=
(br 98
(k 6 16 0x5f8b73843e8870e10ca23c608df16a21c9f0e31462fc318c126c214478a31be5c86e8d917236cab0b91b2578578e10a32e4b10d91c6568568bb1822dca70db0af2c4a9)
(k 8 22 0xab1b61be0e12b46a8df1b25786e8db2cc5089d13611a518284e327cbd0b31ba2443888514a37c6a86d8df27c4d86e88b1b2384499421aa558458d91b65897206d9ae38cb313628c5c84d8db27c7085495637cc10db11624c4c87313a38c518b311a0e1284469360564b8dd0bd1b22846d9821c62cc5c8dd27c6f86e8d91c65386c8609361046f8dd2ac4a96e1ae294708709722b4142608d726c384b712a09b35c5a8b715a36c9309b18236cb30df1aa384a70a116e2cc5c89b0c229c5e8e12bc6e9761ba0bd374708df12a5b87094216e304708d70c126c3193e1821c25a88b13a2341487d1be4b86e94a0d92e4598a12c426c588b507d17237c4b8b7384364c112a6a86f8bd1c2354a70528b9374708d71be2143c86093e354374b12ac1c26f8d51b2374af09313a2545888d1c62bc508dd2ecbf))
set_option maxHeartbeats 8000000 in
private theorem closed_7_118 : ClosedState 7 238 (0x400000000000000000000000000a0, 0x40000000000000000000000000007801f8000000000000000000002800) :=
(br 97
(k 7 19 0x17235c5a98211626c3c88d1ae36cdf0b917a2246d86b8b9304a30db172384b712e1c24c85c98a1c63845e8990b93045a8df0b93146d93e0b91c625cc129422c4987313a254628609122644687b14a38c37cb512e5d8608e11b62dc6294e1322a45295e1822e45388918a28cab0e112a24c538731be2cc5a899156314ad)
closed_7_117)
set_option maxHeartbeats 8000000 in
private theorem closed_7_119 : ClosedState 7 238 (0x400000000000000000000000000a0, 0x40000000000000000000000000007801f0000000000000000000002800) :=
(br 99
(k 6 15 0x6b8a10d717238c5f9821ba35c5f91a0db304a51621622645b976146224ab0a11c635cad0c11625986088d1566184c8a11826a8e1)
closed_7_118)
set_option maxHeartbeats 8000000 in
private theorem closed_7_120 : ClosedState 7 238 (0x400000000000000000000000000a0, 0x40000000000000000000000000007801e0000000000000000000002800) :=
(br 100
(k 7 18 0x18a3741be398a51ba5f8e30dd3042647098e1c6304c30df0ca31c518c318a5384a8991b231cd50c11ba38c6a9561822f43b8d512a5a8628df1aa2946e88d1c217e45877126548608df1461a46296218e3745f88b0bd264b30c517a274588e10bd10a2fc619be38c6a8b52e43542e4931ba28c314850df25c5989916a364af)
closed_7_119)
set_option maxHeartbeats 8000000 in
private theorem closed_7_121 : ClosedState 7 238 (0x400000000000000000000000000a0, 0x40000000000000000000000000007801c0000000000000000000002800) :=
(br 101
(k 7 24 0x950bd0dc268590a62fc318a906497e1a45a897037986488650fa2ec930448950d24988d0e20542b87d1362943c8c121c2f42747d13623c6098a11a6d85e85e8c1324348bf1222d46d9421b62f43e8651b223c528951266b86d8a531c17a1f45f9422546c8a93541f45a8db1aa2342d461889274478608a92fc5182742b314224c71b2558558a51b22646d8d51c65684c8c315a28c638d51c636c4886b952364af0c3122142558a915e264b7)
closed_7_120)
set_option maxHeartbeats 8000000 in
private theorem closed_7_122 : ClosedState 7 238 (0x400000000000000000000000000a0, 0x4000000000000000000000000000780180000000000000000000002800) :=
(br 102
(k 7 20 0x5f8dd1ae31c3e8c109d17e1944a9361864386d8c327c1426589b10e1f46b8e11aa374a70cb14226c6d8e12bc32c4b89f14a1945f8dd0fe324b30c11aa35ca909314e21c638dd0c32cc6b95a18627c6e98a1961c25085914a194354db1ae1c2568c52ac32c708db0bd304274a90c127c5396e1662ac6b8c92e42dc598b918a21c308d7132588e3)
closed_7_121)
set_option maxHeartbeats 8000000 in
private theorem closed_7_123 : ClosedState 7 238 (0x400000000000000000000000000a0, 0x4000000000000000000000000000780100000000000000000000002800) :=
(br 103
(k 7 31 0x13a2347d1161ac388a11122544c8b718a33432cc10648cd2fc628dd1dc6d8648cd2cc478b50a91823346d90e142374598a919a2fc3a9361b62843a8b51b24f8ad0db19a26cd70cb1162544c8db04b932568dd1ae224a50b51b6284568b71ba35c2649b2ec3046b8bb1422646c9aa09719a37459932132284c90612a46b8d92bc3645286a95e35cb10951821c43a88d12e0e44c88930c284498db1ba324c7)
closed_7_122)
set_option maxHeartbeats 8000000 in
private theorem closed_7_124 : ClosedState 7 238 (0x400000000000000000000000000a0, 0x4000000000000000000000000000780000000000000000000000002800) :=
(br 104
(k 7 19 0x18e6a8e10b716a5789f19a33c2dc548b926c6e86b8e12cc518598dd2942dc6a94e0a12ec1a45c8dd1c2498a90c633c538b3146588588e13141266f8730d633c518b3324192578a5136334cb09918232c538cf14a3243a8b316e6185989314626c4c8b7142374d9)
closed_7_123)
set_option maxHeartbeats 8000000 in
private theorem closed_7_125 : ClosedState 7 238 (0x200000000000000000000000000a0, 0x40000000000000000000000000007c0033000000000000000000002800) :=
(br 95
(k 6 17 0x1be698124ad1be35c4389712a458ab0559be1b25b8d32742dc9f06b8c715a6c8bd1a63845a9460b528c3d8ad3743645094e0e22745d8a5122284408871462ac6c95e16e6d8cf)
(k 8 21 0x1ba2a4708384af0932244e8851b614a2ac699b210a20c4a8a50822344b8e11aa4f96e15a35c2b4b70ea2346e8cf06e96e548db2c437c364d30d515a3746f8491223988b146122578cf0d91ae5496609514a3546e9a61a437c598850da2b4af0d72a44589d1c236cb90d515a3644184e8d919e5b8ab0d11121a4548d91aa518a51b60d12dc508db0c62943d8df2c4b50d715607f2cc529be374678558d72a41be6b8cf1ba4589f0df1b2578b5087136244a30dd1ae1be578a919e5897a14216e28c5688f1ba6c86a8d715a5486996a628314689ae33c5a8b911e2dc48825cb714234c6b88f1be33c1065e8d114a4990e26434ca30d918a2f44c8b727c6d8e131c2ac3846f0d92041ae314bd1b24589d16a2442d4951721be31c5c89d2842245092e142314d30b90d22146c8971a62dc7093e1b22844f8951aa5386c9b61b22844c8bd1b65986b8ab14236c5e8d92bc2f46c962374bb))
set_option maxHeartbeats 8000000 in
private theorem closed_7_126 : ClosedState 7 238 (0x200000000000000000000000000a0, 0x40000000000000000000000000007c0032000000000000000000002800) :=
(br 96
(k 6 16 0x284bf0d91422ccdb0db2bc294c50b51aa36ca30b718e2fc528af21c3544e88515e5d8578d5176314a908310e214508b52b4344598b71b223c5094e15a314b106d9422d47085a95e678688b719e5e8df)
closed_7_125)
set_option maxHeartbeats 8000000 in
private theorem closed_7_127 : ClosedState 7 238 (0x200000000000000000000000000a0, 0x40000000000000000000000000007c0030000000000000000000002800) :=
(br 97
(k 7 19 0x1fc1aa4e9be13a6386f87512a244638e61063048505e9be3048b0df1b635c448cf17e294638d125c2f45096217e374488c70c1284304cf0df162244972bc12e35cdf2ac5382c4830ea25c6a8db1ae548e10a1162384578bd1b62246e82e4df254bb02c4bd12a2e4598a91562ecdf1822946a8c71b65a8c5)
closed_7_126)
set_option maxHeartbeats 8000000 in
private theorem closed_7_128 : ClosedState 7 238 (0x200000000000000000000000000a0, 0x40000000000000000000000000007c0020000000000000000000002800) :=
(br 100
(k 6 13 0xc50fa2946a8dd36411c508b731c364508c7146698698c72d4284cf0b70c218e518b52f45f8508a51b21ec678b509b2b45b8a90cf2f4c1)
closed_7_127)
set_option maxHeartbeats 8000000 in
private theorem closed_7_129 : ClosedState 7 238 (0x200000000000000000000000000a0, 0x40000000000000000000000000007c0000000000000000000000002800) :=
(br 101
(k 7 18 0x17a3141e8dd146156548b905c9be4886f8dd1aa3245d8b70ea314354629461aa37491152698c30d90529726f88f1ba30c5e8ad17e29c314a315233c6d9160a512a158451aa2e4548bb15a364af0b91863246988f17e1fc468bd1be608438b91221fc548d91a22dc568bb1b637c314609162bcc7)
closed_7_128)
set_option maxHeartbeats 8000000 in
private theorem closed_7_130 : ClosedState 7 238 (0x100000000000000000000000000a0, 0x40000000000000000000000000007e4005400000000000000000102800) :=
(br 93
(k 6 13 0x659be2bc172408cf1b26b89d17e15a224971a21be5a8658b51a2668558b313e30c6694e1a622c578c90da35c588b518627cb7)
(k 8 23 0x6a86d8891a2154698a319623c6b95a27c4989d0d30ad334398911462a44f97e081156224bf1461526a89f1ae5386f85088b1526784a8db34c3a8870d31be22c970d334437cbf0d528c3543f88b12e1f4548a30ea539661be35c6c8cf0d319e4586f8d717e548508931a2669621be1ae4e86d94a1ac3f8930b329c368b11b21a6264678a112626c538b1146364cd17e5786b8d31a21663447117e13e37c950a712a568db2d434c4f83c8890fe1d43e94e28c6b88d0d5274364ab1622cc5686695e11a1e43889116236cb530c0ea678d71161ae498a30ad21c4a8548ad1a6204458d714621c4a8a11125389f0df2fc598c30d31665a99219a1326d8910db29c4986d16a1b622c4995e1b66186a8cf2c437c9f0d528c21c6f8a32cc2945984095a1b43a8d51a635ca909516a6496e16633c518ad1923441ae4a8a714a354d91361b237ca90d7274364618db2d413a6f8d92bcb9))
set_option maxHeartbeats 8000000 in
private theorem closed_7_131 : ClosedState 7 238 (0x100000000000000000000000000a0, 0x40000000000000000000000000007e4005000000000000000000102800) :=
(br 94
(k 6 17 0x37c3a8d30ee1cc2fc6d96a1be338658db23c3346a88915236ca713e1b66c8658df1523646d94a11619c4e9720df2a45088f0ee34c528d52b413e528b519a5d85689d1725785a86719636c668910b92bcb7)
closed_7_130)
set_option maxHeartbeats 8000000 in
private theorem closed_7_132 : ClosedState 7 238 (0x100000000000000000000000000a0, 0x40000000000000000000000000007e4004000000000000000000102800) :=
(br 96
(k 5 15 0x4e86d0b219e568ab0fa294668d517a1861c46c8bd2bc2f45f96e15a5a8578b31b25c8df)
closed_7_131)
set_option maxHeartbeats 8000000 in
private theorem closed_7_133 : ClosedState 7 238 (0x100000000000000000000000000a0, 0x40000000000000000000000000007e4000000000000000000000102800) :=
(br 98
(k 6 15 0x1422b45185289915a334d90d92bc1e4a716213a5a8b90ad3543343b87f0a62e4598a30da36428c5f93e1964e8b530415e2b4811461346486f0232945989b04f1361bc6493a29c304b92ec364bd)
closed_7_132)
set_option maxHeartbeats 8000000 in
private theorem closed_7_134 : ClosedState 7 238 (0xa0, 0x40000000000000000000000000007f40000f8000000000000000102800) :=
(br 97
(k 6 14 0xd718a32c36c5e88119e518d50c527c638629421ae2646a89b19e244bb0c517618e648d50c51aa4f9720c519e2e46a93a18a354791b635ca90d7196558172438d72f4648db18a254ad)
(k 8 18 0x6799623c22c3e8cd10632c518d129c33c6486b19a21c6886c94e28cb90c911a34c6c93a0a517c314a10931a232c6b9a628c0c5204638a50d632cc91ae4586899e5d86c852996354354b91122641266a976558648b919e28c3c8ab0cb3345d8d72a409336c6c99e34c518419563446386788e18e6b8648811a21ac438631ae538bb0c91b25c83c8d72a4ad0cb19e3245d85d95233433c6286919a23c5c94a3643341b8d528c1a26b8cd0fe364358a31761726a9560a32e4628d70d5284c70d90d135c5d8cb14a172558d529c29c638a31563446c8649421a22acb91525697a0e226c6a8a512a32c488d31b621c3146497614a354649721723446b9521b62945e8c729c2246389d1aa1f45d8cb14a2a4388db1362646b9561921c4628a51ae34c5d8db2b4bf))
set_option maxHeartbeats 8000000 in
private theorem closed_7_135 : ClosedState 7 238 (0xa0, 0x40000000000000000000000000007f40000f0000000000000000102800) :=
(br 87
(k 6 16 0xa117622c6d86a93e08a628a315a33c35c5d996116124a50d10f6294408cf116538249520562b44f8ab1a25c834c8117630c558a91a25e8d9)
closed_7_134)
set_option maxHeartbeats 8000000 in
private theorem closed_7_136 : ClosedState 7 238 (0xa0, 0x40000000000000000000000000007f40000e0000000000000000102800) :=
(br 88
(k 7 17 0xc90c61421f8354c921c4886a9a608a2942a8d92bc294648d91221b24797e17e1b46393213e28c6a8db18e23c5f98a1723246c8c70be6183487b14636445862986344970db14630c648973341aa6888b1b62ec658c717e30c6c9561aa2ec698bf0a2164228cb18631c2e4c52f411e3c8af2a429c5f8c30b92f4ad)
closed_7_135)
set_option maxHeartbeats 8000000 in
private theorem closed_7_137 : ClosedState 7 238 (0xa0, 0x40000000000000000000000000007f40000c0000000000000000102800) :=
(br 89
(k 7 16 0x6a9ae27c6d8c51242945c86511a2ac8b0db1aa2e46299a17a32c6b88d1226986d8cb17230c5588d2c42943989b1ae5d8668d90cd354588b9284284334ab0cd24c6b8668d527c5d8db29c28c6b88d1762fc448c531c1426a86c986104558891222c4354a911a334970d71b22f4ad)
closed_7_136)
set_option maxHeartbeats 8000000 in
private theorem closed_7_138 : ClosedState 7 238 (0xa0, 0x40000000000000000000000000007f4000080000000000000000102800) :=
(br 90
(k 6 18 0x688c712a35c4f8b91aa17a2246b8d513a31c4f9561962f4b30b930c3444f8d71121cc2e4288892cc4a94218635c689920922844a8cf2bc354528c712a324b10cb16231c5998a192568528b91925d8db)
closed_7_137)
set_option maxHeartbeats 8000000 in
private theorem closed_7_139 : ClosedState 7 238 (0xa0, 0x40000000000000000000000000007f4000000000000000000000102800) :=
(br 91
(k 7 20 0x6886c89319e1ec5d8d1324192628d126c4682ec688f630cd70a111a35c9f09b14235caf0cd1b2234db06d9b22245d8a91725282e4d912a1a4508bb1a22a42689f1b65382689f18636c6b9a61522f44b8d72ac2e4688ab0f61343997e17e314288628da15c6d8a707e31c529620b13645089d17e2244988d0912f4b3)
closed_7_138)
set_option maxHeartbeats 8000000 in
private theorem closed_7_140 : ClosedState 7 238 (0x40000000000000000000000000080, 0x40000000000000000000000000007801fe000000040000000000002820) :=
(br 95
(k 8 21 0xc11be498971360812f4a306e9263d8950609ba244708549be182364b9093254b70950910f22046087d12a4d87b1126a86a8dd1c617a384b71661724d85c8e12a42dc449824f85b8b31523549d09b0b2244468b10d52d43786a93e2f4288890931ae3d88b1c61c6609420d22043187b16238c708df1ae166364b713a0c627c5b89d354ab0558b309a1d43e89537c508d51b2374af0d5182374a505b9ba2f46a8e11be18222c488791be5586e8ab294a706a8b51be498a115e374bb)
(k 8 18 0x568d711221c4f8d91b60d51b2578b305995a708df0db1ba2b4374708fa4989b0e11be5086a93e5e86b8db06f97a3546c95e2cc3986a92e24c354ab0d71b236cb11360ab3545e89b10e2746c8db284b90df0579b62e46f97a354a3099146244364d71c62944d8e10db2e41466b8e316a29c5c9421662f44d8e127c2a4ab1be6082f44a86915a36ce11b22d4468df09b1c66e8708e31b626c6e94e0f62b44c8b118229c3688d1ba37ca108f11a2d4568a70e12842e49b1ba37c4e9561aa36c6c95e1c21b62bca112e2545c89d1462cc718dd1be4f96e0ad1aa1e4468b51be36c930e127c1be6b85c98227c37c7b15a5082f4d71aa38c4d8e129c1ae37c508db24c529561c25b8284df0e226c5b8d51563845e95e374bb))
set_option maxHeartbeats 8000000 in
private theorem closed_7_141 : ClosedState 7 238 (0x40000000000000000000000000080, 0x40000000000000000000000000007801fa000000040000000000002820) :=
(br 98
(k 7 18 0xdb17237c2e4bb10e17e2ec5c91e1c22645a8e322c38c6e8c10bb2e45f9360bb1ba384b70d93046f93e0e12846c86511e38c3e87090e2e41724d88d17e5e8438b927ca30b91ba37c4789117e3845a8c12c43045188f16a5386f8a31c65485b87b14629c5f89b0fa5582dce12b42e4478b512e2ac6e863152364af)
closed_7_140)
set_option maxHeartbeats 8000000 in
private theorem closed_7_142 : ClosedState 7 238 (0x40000000000000000000000000080, 0x40000000000000000000000000007801fa000000000000000000002820) :=
(br 66
(k 7 18 0xdb2f44887714a26c6f9ba35c3646d8d72e41c6628d72840b73746f97a3145295e17a35c5296218a2943b8a70e226c5b8b117a2346e97613e1722c4b71be2ecbf0bb0f23641365c97e2c4538990e32bc36ca135436c264bb1121ae5c8e30ab1b61ae5d8e328429c628531ae5f86b8db1262ac9f0bf1ae549821561726b86e8d73045086e95e314ad)
closed_7_141)
set_option maxHeartbeats 8000000 in
private theorem closed_7_143 : ClosedState 7 238 (0x40000000000000000000000000080, 0x40000000000000000000000000007801f8000000000000000000002820) :=
(br 97
(k 8 20 0xb92f46b89537c24cc10df25c1be498d917a4f838c5c98237c9b02e4a937c6088d1c64285e8b50d724c4a8712642e4708c50b91022f4628792744c88d11235c314970d7304a306297e2d4608e312623428849932384b706f8fa21c5c85f9520fa4d86f92e1be4689d06c8ea234b712a16a1c44a8b711a4c8608df27cb306b8e312e6094a102294608e31ae0e30745d92e2342f446966538718d71be314ab0e10b91c25e870932182538a50db152274b318a2acad0bf1be2944c8db12e2a46c85f98a2acaf)
closed_7_142)
set_option maxHeartbeats 8000000 in
private theorem closed_7_144 : ClosedState 7 238 (0x40000000000000000000000000080, 0x40000000000000000000000000007801f0000000000000000000002820) :=
(br 99
(k 7 24 0xd50f61c64f87194e2fc458608e31722f4930bf0389ba35c3709a3145085f9c6354a30d523c2f46d86f21c2646a93a0d53048d0c118a28c5f8d72ac172374a31aa5d86a89911a528950dd1563546d86b8dd29c6295a1aa2645c8c51b65882e49b1222bc2989315636c5888f1aa38cb70c1156234c30ab1ba2dc4e8b1172598e1)
closed_7_143)
set_option maxHeartbeats 8000000 in
private theorem closed_7_145 : ClosedState 7 238 (0x40000000000000000000000000080, 0x40000000000000000000000000007801e0000000000000000000002820) :=
(br 100
(k 8 26 0x7086f182354719461f43d8771ba08d2ec408e113a3043d91e0df1725d8d51ba38c9f0e32944c84c8df1724b8518bb0de2344a8990ee18a4785d8bf27c368dd14a25c6c8e322c264378bf1c263811a518d910a25c4e88b2fc6f8bb18e1c65e8b91324985f8e10f61bc24cdf14a38c6089930c1425f8df17631c2fc718bb27c52860986314a70c30ca1c2608e31aa374ab0c50e318a558951725a8628df1822f46c86e9161dc1ba3892a3547086294e24c3844596a5486187d1561c4478374df1cc6a8a913218a5384f86124c6c8b52bc17e428af1b21be234628e32842e4930c52ac2fc558c529c234c72c428c30c9f1ba186254c706c982558b1172294b3)
closed_7_144)
set_option maxHeartbeats 8000000 in
private theorem closed_7_146 : ClosedState 7 238 (0x20000000000000000000000000080, 0x40000000000000000000000000007c0037a10000000000000000002820) :=
(br 94
(k 7 20 0x1362e4708dd19c37c6c95e1be3646e89515a3443289f11a428374af10a2447302b4d710e2344a8b937c478e113e3748b09f0ab2bc5b93a1be4c86f8d92d416e468e116a6386399e06f1726f8ad1062d44a89f19e26c6e8e12842844385a8d12ac5b89b28c1ac4f8dd1b21943e86e8b92b42d4a319e35ca9)
(k 8 23 0xd31c21be35437c9f0df1a626c9513a384b913236c2647098e0df2e47087715e528d90930ee2544d8e10d31be2e44486b94a384af0d31a24b8cf13a31c6d8a31ba0a51726b88f18e3846a93e2642746a8ab1a66c8294559a633c708d51ba5396e0d609f1ba698cf2dc518db1b20e12dcc71ae5482e4d719e3846e8d505794a234870d31ba508670671721b2244af27c3545b92a1ba354a306a9a637c6e94e36c19e578d918e36c6b88d1ba549660b937c6c88b05c9be364850b328c5086d8d931c3545c8c71ae5495a0df1724984d0be33c37cad0b71323746788d1724a8d905b9a62e46c9061be1c2698691321c25b8d91aa518354851b2548a518e36cb5))
set_option maxHeartbeats 8000000 in
private theorem closed_7_147 : ClosedState 7 238 (0x20000000000000000000000000080, 0x40000000000000000000000000007c0037a00000000000000000002820) :=
(br 88
(k 7 17 0x37c670509be3846c9a629c374538d322c4b8cf0428bd37c708d91ae578698df2a41b2518df2d423c364af13e3746f86892e234b7017c5789534c6e8bd37c2bcb70f65c86f87b1ba0fc3a8831ae2d47094a0df3446e8d719e568db)
closed_7_146)
set_option maxHeartbeats 8000000 in
private theorem closed_7_148 : ClosedState 7 238 (0x20000000000000000000000000080, 0x40000000000000000000000000007c0037800000000000000000002820) :=
(br 93
(k 7 19 0xdf2b46988d18e0d52e46c90a1c248835cd92642e49d0d91b65a86a8b528c0e6234d516a2e4950d51a6254468db2cc1b66a8a316e1c42e4c708d2cc970ab18e2345a8e12f41566a8c71c22f49f0d31b62f46c96217a508dd)
closed_7_147)
set_option maxHeartbeats 8000000 in
private theorem closed_7_149 : ClosedState 7 238 (0x20000000000000000000000000080, 0x40000000000000000000000000007c0037000000000000000000002820) :=
(br 95
(k 7 20 0x384ad0b937c384ab0559b21bc44895264172558b115e2445086b92a1be498b506b8c722c7b0a11224c8e12f437c4c94a15a6e8568e129c4f82e4d30bd2744c89f0711c236c972dc678384b51ae2b45589118e37c5d85b93a33c284488b72f42745e93e29ca3)
closed_7_148)
set_option maxHeartbeats 8000000 in
private theorem closed_7_150 : ClosedState 7 238 (0x20000000000000000000000000080, 0x40000000000000000000000000007c0036000000000000000000002820) :=
(br 96
(k 7 23 0x16e2944c87d2fc33c8b02dccf2fc6d91e1b60bc2e8d31aa3446787525c344678bf1b65786d88d13234c6394217e31c5b85f95e384830cf2f44d85f8db2cc294508d51362cc5785097a17a2bc830ea18e5c90e0fa1d43d89b10e25c698e119e36c6a94613621c5e8b91c215e384a52b42d4528db0cf2bc4386d8cf25c598bd15a588568bf0ee3642fcb916e264508d529c2e46787095a36ca90d91c22dc5e8a11a65d8df)
closed_7_149)
set_option maxHeartbeats 8000000 in
private theorem closed_7_151 : ClosedState 7 238 (0x20000000000000000000000000080, 0x40000000000000000000000000007c0034000000000000000000002820) :=
(br 97
(k 7 18 0x3744889f09d1ae264bd15e15e4082ec578910aca10dd15e4989b37c1b62e4598751c2274d519e37cc114e2942f44a8a50ee29c6789715e35ca91a21be3046786f1a23844e8a51b66382bc498611522e4508bb1aa6f8c114a31c6d96a1be21c5986f12a2fc708d71aa1ae548608dd274254448dd2d4b7)
closed_7_150)
set_option maxHeartbeats 8000000 in
private theorem closed_7_152 : ClosedState 7 238 (0x20000000000000000000000000080, 0x40000000000000000000000000007c0030000000000000000000002820) :=
(br 98
(k 7 20 0x4e8e116616e384c71561b22745597606d19c5d90e0d92b48b0d90fa2ac971ba2141566a9a616e344558ad0d717e638d30ee5285b9720651a22ac639b22f42aca113621c428429a65186b8699aa2b4a90709b22145c8871361725098217a2846b8dd2c4384558cf16e3742dc951762c45c8569525a8c3)
closed_7_151)
set_option maxHeartbeats 8000000 in
private theorem closed_7_153 : ClosedState 7 238 (0x20000000000000000000000000080, 0x40000000000000000000000000007c0020000000000000000000002820) :=
(br 100
(k 8 21 0x1a63644e8ad1aa1b24d89312e1b22b46e86c8e626c4b88d2dc4f86c86a9a622c4b94e3445c85b88f10a21c378db1ae22c548d30e629c136568b7234c70d511625c6394a30c214498d90f60c45885691613a5c8a518636cb50871361cc258ab1721b2538c311236c638a11ba5d835cd90b731c318d105698e3648d0b724c5a97a09d14236c3188d18e6c8a713e2545287b11e2ecbf08710a2d4398a51863546984189b2dc4b86c94e186354539422ec29c5b8a52fcc1)
closed_7_152)
set_option maxHeartbeats 8000000 in
private theorem closed_7_154 : ClosedState 7 238 (0x10000000000000000000000000080, 0x40000000000000000000000000007e0007f80000000000000000002820) :=
(br 88
(k 6 15 0xd13546988712636c468cd0d52946e8334d533c33c6a9560df3645087710e23c6e8db2b434cd70cd1a633caf)
(k 8 21 0x29426ccf11a34c668951ba0d534c08634ccf0ea2a4649b219e36c8706e996458910658fe09c298810ba36cdf0699aa3446e92e598678dd13600d32c598d50a23446e92e12e354688db0ee374a10cd22c32c8711e5684b8d51ba23c699321ba2cc3646895227c6a946095112354649661963644388b1be36cad0ad19a354a30698e64c86f8d52846e94e1be6b8468508d715a354689be19235ca91ba06c99e36cad1263241966c94e21c6899a1ae36ca32ac35c5187b15a1aa2cc699423344b8ab1ba1aa1ac288871162a4568d919a35c5289512e2ac6e94e36cb509d0db1162043b8d12b44389114e1161243983a93a2446e9520b334c6f8db1a252814e568931ba3a88b20c6b833c9d0d32944d8d727c1d41a89f08a154538d11ae5086f9561be5a86d8cb1320ad1cc418d125c33ca712614e508ab16a26ccd0db08a32c3a8d70b327c36946364af))
set_option maxHeartbeats 8000000 in
private theorem closed_7_155 : ClosedState 7 238 (0x10000000000000000000000000080, 0x40000000000000000000000000007e0007f00000000000000000002820) :=
(br 91
(k 7 24 0x1a62cc478dd19e65834c970f21fc3887711620c6e8b11ae23c488892bc2bc9b1321be4f8698df0d31be36cad1962446a9420a9142698df13210e26ccd15e2c49306a8dd34c6f8db2d42cc4f8a916a354a30990da25c498b30cd2a4518a116a3746a9560ab29c5984a99e374c9)
closed_7_154)
set_option maxHeartbeats 8000000 in
private theorem closed_7_156 : ClosedState 7 238 (0x10000000000000000000000000080, 0x40000000000000000000000000007e0007e00000000000000000002820) :=
(br 92
(k 6 20 0x4e8c91a22b4599be0d52544386b2a45a8d70d72ac6d86f1361aa26ca30db19e508dd0db19e2244d8dd1aa5382d4df1b2578b706c9162bcb1)
closed_7_155)
set_option maxHeartbeats 8000000 in
private theorem closed_7_157 : ClosedState 7 238 (0x10000000000000000000000000080, 0x40000000000000000000000000007e0007c00000000000000000002820) :=
(br 93
(k 6 15 0x1961dc6c8af06595a294588b919e364d716a28c2d4cd04595a1a44686d19a2d44f8b31a24b86b8c90fa32c448d313e334a70cb13623c6b8b504495e34c4b8b111623cad1565b8dd)
closed_7_156)
set_option maxHeartbeats 8000000 in
private theorem closed_7_158 : ClosedState 7 238 (0x10000000000000000000000000080, 0x40000000000000000000000000007e0007800000000000000000002820) :=
(br 94
(k 7 18 0x2aca51422d44a8659aa3342845a8ab16616a34cd51523345c92626c3b8db1ba0254651622b48b37c5488914a3545a8cd1ba5389f0549a637c438c90df29c5a8db19a0f62444a8751aa2cc3b92626c4f96e06d2b46684d1661f42dc9f126274558b51a2374bb06f8d11b6568871221e45d8a71621be5a89f1b2334af)
closed_7_157)
set_option maxHeartbeats 8000000 in
private theorem closed_7_159 : ClosedState 7 238 (0x10000000000000000000000000080, 0x40000000000000000000000000007e0007000000000000000000002820) :=
(br 95
(k 7 17 0x892ac478b31ae08f172458791fc2844689f1a22b44a86f9666986f8ab16635c399522641a6658931aa2cc3c8a11a24b8538b31621aa2dcd31422a4679221a2354599461a20be2cc930e61fc4a8a717236c4b96a1a61346a8ab102156688bd33424c658a72ec2f425c3d8991a6568d70db2d43446d96628caf)
closed_7_158)
set_option maxHeartbeats 8000000 in
private theorem closed_7_160 : ClosedState 7 238 (0x10000000000000000000000000080, 0x40000000000000000000000000007e0006000000000000000000002820) :=
(br 96
(k 7 19 0x3a8d70d92b4598dd0d70d728c558ad1fc35c588551662fc2c8d30ea4f86b8d91662fc6e91e1ba5d833ccb12626c518b31ba196668d50cb2ac9706b8ad192678b11521ae478588fa3646a86593e528334cb1762fc3a8931ae1565289f1ba5786785f9522cc4f8bb14a5b84f8b71ba2b45d8ab1961f4bd07d156374b50d710222c368b516e2cc6a8dd1b25c8df)
closed_7_159)
set_option maxHeartbeats 8000000 in
private theorem closed_7_161 : ClosedState 7 238 (0x10000000000000000000000000080, 0x40000000000000000000000000007e0004000000000000000000002820) :=
(br 97
(k 7 27 0x9f032ccd2546c86a94223c4f87d1b61d46494e1aa518d711a1aa4e8c10db1825684a887122324609660721bc568a717e5c8668d117e35cab0b91222545f8cd1b65a8678cd1a229c569760b5354658ad1822ec3546593e5e82f4d30aa364668db1a22ecaf0cd15e2fc5385e95a2546d8b3172588568cd1aa2ccb7)
closed_7_160)
set_option maxHeartbeats 8000000 in
private theorem closed_7_162 : ClosedState 7 238 (0x10000000000000000000000000080, 0x40000000000000000000000000007e0000000000000000000000002820) :=
(br 98
(k 7 15 0x5b8cb15a66835c539962b43f8cd364364b903d8971666c8cd28c6a8668ad1321c43387916a27425c6d06c966518b7172374bb0dd19e2e43f89b16e2fc2e44d8cf14a3642995e19633c5f93e13a2e46a89f28c5886b8bf1463646795a0a32bc6c8bf2d4c1)
closed_7_161)
set_option maxHeartbeats 8000000 in
private theorem closed_7_163 : ClosedState 7 238 (0x8000000000000000000000000080, 0x40000000000000000000000000007f0000fe0000000000000000002820) :=
(br 88
(k 7 20 0xc50cb0c30fc288a919a28c648c53741b6508a91463646892e18a6984d8d93541426486318a2a4518d919634c9f0d318617c6d9320d21f46589112a2346c86d94e3448f03a9a234c2a44399623c3446e8991b21b4a710a36c6a9561aa2545585d096374658c50cb1a24f8628d528c4c8c30d51ba344a91b2578658c331c374668c51aa36c6994a0d136c698c30ab1866e8a50a3314ad)
(k 8 20 0x244319ae25c4a9b233c3a86798a19e2649f0a11b2638d50d70c932c4c8c719e26c6a87b1a636ca50cb0dd26c228d711e1ae6a88914a558658cd1323546b89134433468836c6b8ce22c6e84a9a21923444a86c93e5086688b32cc729c36c6e83447510e648ab11a0c9314678750f2234558d530c3246299a35c3346a94e54831c3988b1b23744399211c0de334c90812ac4a8971a635c9b11a13631cdb0a31a6374438d71ac1022649b1a633c6b98a18a33c6e9860d124c629060ab0be11cdb18a3746b94a1b23243588b09334414a1f4349926d94e09d1b630cc919a3746b952568518c312636c36c530db1a2284344970ba2ac9b0c918a16c378d31561a24b8810c9224cb0568a310e1a2314733246589315630c830d11563748f0d11566a86a8c91262ac6e8d12a432cd706289532c498ab1ae2646d94a15223c508811163446b8951aa1346e94e364af))
set_option maxHeartbeats 8000000 in
private theorem closed_7_164 : ClosedState 7 238 (0x8000000000000000000000000080, 0x40000000000000000000000000007f0000fc0000000000000000002820) :=
(br 89
(k 7 18 0x30c559b233c4486c8cb19e35ca91462b43546692e3741ae6c8dd264354db06a95236c6c95e15e32c6e9a60d332c6c8d52c430c6d8d90cd354354af28436c6a89b0e21b2314af0d92ac698698db2946e86a8d7196374a10dd1a6314659624f86e8b10cf2a4698d50d919e1c46a93e36ca7)
closed_7_163)
set_option maxHeartbeats 8000000 in
private theorem closed_7_165 : ClosedState 7 238 (0x8000000000000000000000000080, 0x40000000000000000000000000007f0000f80000000000000000002820) :=
(br 90
(k 6 18 0x68869146224639962346a868926196354b306b986374659421ba4c8659921661cc50832c750ba234508f228c2a8d70d1324a70c319e2cc498cb156578658cf0b635c558c71325284789f1a23246a8a518e588db)
closed_7_164)
set_option maxHeartbeats 8000000 in
private theorem closed_7_166 : ClosedState 7 238 (0x8000000000000000000000000080, 0x40000000000000000000000000007f0000f00000000000000000002820) :=
(br 91
(k 7 23 0x6898a648b113e2444a88915236c6986290633c314d90568dd324254b11a65788d04f8c73246c8910dd28c6188d1b634ca105f11a3746185d24c0518f64088b364618dd13e254698d135c1b66c8b5162254448a91ba34ca506790236c528509ba5384e8b512228463893146224548dd1a635cab0668ab13628c588ad19e6c86b8c31b65086c89d1b64f8a90cf156498668cf29cb3)
closed_7_165)
set_option maxHeartbeats 8000000 in
private theorem closed_7_167 : ClosedState 7 238 (0x8000000000000000000000000080, 0x40000000000000000000000000007f0000e00000000000000000002820) :=
(br 92
(k 8 24 0xd11b2358639961963745b9420c91622546c8d119a234cb27c22c2f89513e33c639861ba3446991e0c50ba204b10da2446c8c30cd2dc4a831cc927425c9f1ba5182f88d19a28c6e8d91022dc830d335418a588314b130c678658c319e4f8509aa5984888711e2cc668a32a433c4188911e2046e8d116e21c659561961741666c8cb2c4648ab2943346a8cf0d527c5b8871921aa518d115253831ccb0d5284528852d414218c458b31b21595e0af29c468d90c92c45586c94a30cad)
closed_7_166)
set_option maxHeartbeats 8000000 in
private theorem closed_7_168 : ClosedState 7 238 (0x8000000000000000000000000080, 0x40000000000000000000000000007f0000c00000000000000000002820) :=
(br 93
(k 6 19 0x23434ccb1aa24c41831cc91aa30c9b15218a324a50528b91064595e15e32ca70c50c931c5c88d14e5082e4d52ac518ad0c916236c468a714a2acb70b71562b451889196294d716619629c678950c62cc628a11b65a8dd)
closed_7_167)
set_option maxHeartbeats 8000000 in
private theorem closed_7 : ClosedState 7 238 (0x80, 0x4000000000000000000000000000000000000000000000000000000000) :=
(br 118
(br 115
closed_7_3
(br 88
closed_7_5
(br 110
(k 8 27 0x36434c5f8c31ae31c6a87126c2b45482688f26c638950c61c47b0d31b25286c8c30c234c8b0d91a6354679221aa4086989118e35c970af126598698d915a244990912f415a2f4d916638ca70749b234c35c990d923c5987197a29cab1c21d216c3a48b1562b47096a1a6364354a90ab2d47093e314166568ab18a3546b8e12841c25196e08d1425b89716a3143b8591a624434c5b9363543a4558b729c638598bd1c2324ad3042dc6089113a30c4f8a11c238cd1)
(br 108
closed_7_7
(br 106
(k 8 24 0x394a10cb1c63a4971323441963a4a110238c688c90aa3142289314a264af0668db1723946f94216638c5c8992bcc10608cd186508930c91a2304af1963147915a33c38c628df14e14238c4a8db0d61f49b0871c63446f8cb0d6558e919e4886d8a511e26c498609561ca3346f8db2fc3341d86f0aa224528d11d2618cf19642830c4a8d12bc7185f94a24437c728e92ac6d8cb16e2b41be508e915e32c4c9661666093a11e394438cf1261c6508cb0e91c6538ad0a11325f85789327c6d96a1a22d4568e51961a24889b1be304c707b102304448b91d2244688e505c95e30c9b18e33c2348516a0e21644488f1823249f15a314a9)
(br 104
(k 8 23 0x2dc384a313a23c658bd1c61ca30c638f220c28c4798a1ca2944c8931c626c4195a3a431c668e10cd1062bc9d0d715e3d9760de6082bc990ea2f4498e11ae2044e8c31c632ca106b9761ac5186387d244618639362f4718e12ac648578cd18232c718c91565c828c6f17a2ec238830f20f2204c1172324558e327c334618c70cd2945c8d71925483287916e294638d70af20c3946b8a21061e44c89119a37831ce52b4334c51422ac718e921c3043945191231c718b90c72ac618c91b6538204558c5152518e90e91762549d14a19a5c8cb16e36cbf)
(br 60
(k 8 22 0x498b732c709ca37c518e91b613627c388b71d20b73846d8cf2243846d8e92d42ec830cf132508df30436ca70cf16e35c6f8691b63a45d88d3143942dc679263a45d85d93e1264686f936384c909b14e2dc448a31be36c3a46b89909237ca519256824cc91b6294708af12e35ca904b976204488658cf2ac4a8df1b631436c658bb1322ac4d942324729a619634c35c678c924c518698c915e28c488451c2558a90df19e28cc10d71c22bc728931564f8ad1d25e8528ab1362ec728c916a1ca294931c216e3a44d8932845797e112244408cb1b6384558728e115e214518a91d25e8728a91b65a8698af16e2fc6d94a618698c31c218634ca5182314304629b6182408418930be4e8699ae2d430436c850a117e2145295e27c3a4c914e3146b92e668c7)
(br 65
(k 8 23 0x142718284538a50ec5a89f0cf13e7185087b23c2944b86911a14a448b319e26c3a4a117c499a618a1c634c891362344989f16e264274c91d26f828ce30a10c632c6088b1662545e9a637c5b95a12633c438658e312233cb516e2ac6f89b0bd1964a8d731c16a5e8931d235ca90e90c127c6386f8d72dc508698e93242745a9261be38cab0df1ae5295e0a52bc2dc9119618a2b49716a708304d31be16a468b71362a4648e104a96e578398b51ae274a50c91c2498508e133c324718c5146559760b537c6389b15616e488488a91cc458a115a1425d8a50a914a2f46f88f122324d314e16e37c458bb14232caf1c261827c539a626c6f8ad1421a64e8e30d32ec618d71c26d834cbd12631c708db13a0c12f44996625c37cc30e1182538d70c12841ec3487516a254528b313a2846b8c72bc2846b8a518e2cc4a89b1865d8e33343a4668b51c636c628a915e324bf)
(br 71
(k 8 27 0xad18215c548b318e2944a85110e2bc718df1ca1be31c598a915e394970568cb34c288e315e24c548711723946f96a12637c578b90cf25c4a8e50970ea5999210a2bc6d84518e2d4bb06796a2e46d8368851761bc5c8b530436c5c8c92f42ec4b8b510e36cad28432c5c8e517616a4c88713e31c528db35c37c698e30df2d45685e8af1be608699b613e2b4bb1ca538608af0e51ec2b49717a1ae5a8a714236ce10a506495e384568a525c508a71ae5b836c4f98237c6b85c96a38c4c8a10b517235c870db2f42c806c5e982648b30c93845b8648c139427c6d8e51922f47089729c27c7187d2ecab0db17632c6f8810b238c2d4338d710a2bc5d8ad284388699922dc2d4578bb192558e130c2846b8b912e2bc658b518627c34ca516e2cc558bd1c2324e90649be0f62b45292e1925a85a8c92a4718649763a4c5)
closed_7_16)))))))))
(br 116
(br 115
closed_7_17
(br 88
closed_7_22
(br 87
closed_7_24
(br 112
(k 6 15 0x698cd1ba19a3143296e2fc6d8354d319a4b8ab0cd1a25d84e8d51ba36c6294609d334698d52a4598b91c60bf24c5e8c31c6314c1)
(br 105
(k 8 24 0x2d4688c124c628ab0d521c618354d90d524c5585d0d24787f0c736c18e1343085e16a31c870b61522d48f0c51aa518c12343646396e18e1dc6b8d12fc7286299615622c548931b62e4478cb17e3949b0c70b632c728871862dc5a80695a2fc990bf1a22a44a8771962dc7297612a3146a8e53341b44a88d0d226c4c87f15a2fc668e52840c729c5198a1b2314638d12d4498b717e2846d8cb17611a668eb1ca4f8508890d51f4208c10a217e3042e49b16e468318d52144f8971b6172304eb1ca6786c89319a2d4354bb1a22fc548ab16e1163ac628b717e5c82d4d912633c5c8bf23c2fc448c51b2658e50a719e24c3f88f17632c618d918a2245b8e527ca5)
(br 62
(k 8 23 0x1ca09712a344478d932c6a96a1ca35cad0bd1ca29c6797211e29cc50b936c172334cb136374394cf1ae5482a4528c93944988f1a22f46e8db2ac15625c4f8a115a3545a8b917a729c619e518344e51b22b45e85711e26c5083546596a284649722ac48827c9d334518dd2ec0ca2144b8e313a2945c99e3146d8ab0a72ec6e8d930410a2f43c88b15a2d44b9ca2ec688dd11e35c6a81fc4b86b2944a8b53643144686c97a35c5a88327c304a10e50d635c5d9521b2394558d71a2354a30971ca679860a918a3b8e31a21a2528658711262f44f8a11aa1c632c6a94a1962846289f2745c9ca2643746897635cbf07511a33c4586a8b524c22c3d8db13a4f8990b523c55835c6a88a23c4a89907261830cd52ec2644e86a8fe2a4628d72fcc7)
(br 71
(k 8 26 0x3242086a9721961a4678b921c4d86794a7285a87b152234498db15a3545d8dd17a6c86a8bd1763242eca31ae55832c358631261e45093e26c438db0d71ba36c6c91a294598ad1aa1ba5d86e8d52ac36cc90dd1aa51832c4f89b14e5c8790d61fc6b8971462eccf3ac3ac528529261422949f0cf3545e8d71562b4719a217a3ac4689515a3545a8758fe224678bb0bd156344678d528c3445a92e26c16a35c6e81a5b8c91c6618374d91ca2dc16e6c9d613e14c5e8db16e418244688ab11a6c98613e5a8ad1c6324c50488cf1aa728eb1ae25c5d8c51965f85682e4671ca2b4a71162ec32c4996a1922d47f0932a41d62d40d2dc284c30c33643acc50c52fcc7)
(br 72
(k 8 27 0x298452cc2d43d82d4b324c448a712a284cb0cd12a1fc3789f1b229c7598e14e3646392e19a274758a720c16a6586f12e3945397218e1965a85b9d614e5c84f8f620cc51ba16a6a829c5b8c53943f8eb16618a638729725f86288b1421aa2fcb91666d85f8dd0b32e4418d528c18e658a718a36c5c8dd17e354759520dd32c6d8eb11631c1c4418b333436c6c8dd18e548538cb2e45184f89d19a6a95613e1b4668539322fc3f8669161965b8a91ba5d8528758a72cc5d8d50498ee29c5b8a91763146a97e126364ab1466884e8e51962946a8db17622c548a31a2718628b30de1cc458b51b23746d8344bf20c3146e8fe1a236c971460ea36c469562ec29cc70e538cc106e89511222c4f8b7294508b50a517e3946598a1d64c8831661d6688374a5132344ab1c61ba6086e97631cc304f89d1ba2987709d1ba458a50ca264364758a31265b8ab11216631c4f8990ba618328ab3442e4d51c66b8cf)
(br 73
(k 8 20 0xcd1ca19a758dd0e516a364c10a91723ac324728971d61ecc133c324378cd1b219a2946487725c6e9760a90f63544c88d33c7297a0b51723046c8a519e598678d52ec6e93e1aa29ca30569162344c8d51b226c548759461825986093e6d84689b1323545e8a335c1b26e8d71923344c8a91aa1ae5e8bb2ac17a304e519e35c6d9c60b612c33c669161ec7587f1562ec19ca90669165a8db0b51aa3349f08d10e6098e1d629c4b86696a2945c8d70eb27c638538e51363246b91a14a2341784517631ca90cd3743745e8a52ac6d9960cf1662e4cd0b928c394a10cb1d633c6b95213e4b8e30e32d433c6e8cd2ec1724689919e27c7198e19a6c96e0b93945d89918e3346b87297a13228c508972dcbf0b313228c648cb16e2ac538bd14a14a4f8bf1ae38cd1)
(br 74
(k 7 21 0xc91422d4548dd14e5d832ce538c2646786e8b529cb30790719ca29c6e8aa20cc30234cd0fe2643789b19233c54996284618d12dc3645d8cd16e5e86188316e0b527454996334c5025ce516e374cb0c31a26c8658c919a374bb0759763345b97a5282dceb1b22f4224568d12d4d70728972dc508a31662ec3acc90cb2d4629721b2354648c50d92a44c8e336c20c4b8731461fc6c8ad0f62ec628a916a1d6538db1ae30cc7)
closed_7_32))))))))))
(br 115
(br 107
(k 7 24 0x6289d1662fc568628d116e668db0629d6334af0b71623f8758cd22c3449717a38c1b6314d50bd1aa2c4b71c65d8718d528c528668eb16e5385b8a318a36cb506a89515a758cd18a22c6d9963846e80c64598a2ec3585b8811d64189d14629c20c5b97a0c66898203b97629c589826181fc55932214688a30b3146214558a716a4f8871261a21443a86519a4588d0c10ee24c408891462149111e1a24b89b0cd2bc2044c8bb0ca25c951c63acd3)
(br 87
closed_7_33
(br 106
(k 8 21 0xe117e37c3044a92219c2544d87917e24c7f0b11be3147595633c6d8c919613e244538950f224c688db25c1b44a8d114e1d46d9662b41d6598bd17e36c2fca11ba3045b8a52742f45685e8ad1be4d8cf09314e408cb0b724436c9915617224c971826982f4eb0df12e2b49d093304598c919e1666990e0613ac6f8d303f88718a249222fc34c598c52e45384f8bd304314ab05f1362c4698a711a4b8b71ba5d82546794e2c46f89915a14e4b8b71421a65585b8d3274cd0df17a324668c50c91962f4d30cd2ac37c758830ce598538cb1663745c8952eca90c10b914233c4d8c529c182198d3294548538cf1525586087913a3144d9761822acbf1ba32c85)
(br 105
closed_7_36
(br 104
(k 8 27 0x26cb716a3ac4589113a24c608728951925287d0729961ac3c91e38424c638b71922e4bf06096e2fc3c8eb1c2324990b72f41ca6599e16e384418cf28432c648bf16e10633c5a94223c4d8e10e12e433c5b97a5183c89b11624c4c8831c25885a8a110624c28c911162044e8eb0c723c589660b132c31893116324598e11465485a85198e2f47585f8a316a19c931063742fc4f8bd16a3585e8a116a2444d8a933416a65962294ab18a1d66d86686b1720d62f4eb06b2142dc359221d6478c909110a224a3152122334a10912cc304c506598224c5b8892ac6794e0b919a0443f8b518e384559461462d4cb1b631487)
(br 103
(k 7 22 0xdf18e314668790cb1ca384b10b118631ca50e6224394c906495a498384ad28419a568df1ca32c498a51c2558e30c90990e665813ccb1163ac9314a5a832c6f93a19c0b82d16a2145897218e3944c8b11be2e4708728b51724e9661c22cc618e31723245094e0b337c5697a0eb32c5697e1d62d45c8384cb2744284d8e10da274418eb00e4c85a9662fc5e8a119a5d8668c90c926c2ec6197a192538e30c931ca3)
(br 102
(k 8 23 0x18a274568e50b110a234448ad18a2e4a714218a6f86f90628c09932c4d8b127cbb0a730c718488b914237c7192a1823ac6596e14e37c29ca30ce26413a519362dc3ac951c65e8658c51361d4448811c6638638a316e2f42e4a71d638cc903044e8c70f24f8639262342c99630c438bd0648bd304a312237c719521961c45188312630c6384094224475832c609ca27c4194e09712231ccb2a419c5189b2f417a6097638c31cb72ac18a338648f238cb5)
(br 117
(k 8 28 0x4f8810f22144386b1062844c9620c92c4750658c72c4a90bf16a56822c5b8db2d45091216e2fc638b326c2b44c8db1923f86588f15a37c3a92627431c2e8db0fe2646589312e1d454865966618ab0950f25d819cb10b213a32493176284b90274bf176284599be1522344c95a26c37cab17227cbd0459b632c6489317617a5c8c328c1521bc3588f1322d4cb17e2f46f98217a3246385b916204608a912618e4a8b10b92ec6194a1622f4488ad10e26c5d8a50ad11221c528a931c558c931432c36c619621b64785e9662ac4b85e936314a7)
(br 67
closed_7_37
closed_7_43)))))))))
(br 117
(br 109
(k 8 22 0x17e528bb12e18237c678992bc6c8d30df12a5986788111a364668bb1ba4f821c5997a3344f88f1be33c4b8bb28c2ccb706e94a3344698616e2fc4e86919a17e5e8df2841ba518df16e34ca708910225c5b8d914a2543188d17a54826caf12e2ec5f8a911a30c6f82d0af264214a116e334ad0dd14e558254df17a194528cd1ba1be2ec990c32b46096217a334678c114e08f214b70851b22b45e94a1622f4a115630cb9045889162568529762ac5b98e0578a114a5c8792dc418a30a52644a8971920a53046691624c4d85b94e31cd7)
(br 107
closed_7_44
(br 105
(k 8 20 0x31c648e30d51c23247192a18e5e84a8b70d528c718c124c2f44a87f15e29c598e31823249f16219628c5b8af18221c3d88511238ca106495e17a31c579aa38c6088b08d29cc50c110e38c538c73442f44786895e2844c8cb1123845886e8d51962c4930c92dc23c688c512e548c12b43442e8c911229c628e312216e2f495182196588324af14e3745b94616e509721ba344538b718e21c6a85799238cab0d50d1294588990c522c5489f1c2618528c11c22dc6185895a374bf05f9822dc43883045863314719462e4cf)
(br 103
(k 8 22 0x608b52344289d0708a7304cd06698237c658f22a429cb705a9b2344548e119a26c608e321c14232cb704689919cb510627c6c8b90b92a49505b8a90ea224b50b5274218d10b220c224a70cb26c2dc6089910632c850891c62844c85d0f24a97e0d1182214e30d929c4786089519a5f88d1961964d94610a24c5c8c529425c3d8bf136294689761321544f88d1a2204548bb0cb1a25381585f26c498a509d1a22642a8c119a234a10df2e437cc52f43045c8cb1c21c2508c50cb1c64a8688c528c5285e8c51822e45194e364af06596a26c2e89718a334708668b518a538539521964286590214e4685a8be07f1526592a2e45296212a2a4628a71c22c4c7)
(br 99
(k 7 20 0x116126338410dd1924a85c8d51a232c6e895126278344c91ba254208cb1c6578b30b7244324558b319618a5e90e1c62f4558d51ba4f8a70870de2d43a8d11ba1a25585e94e27c5286e9365f8a909f1aa3145e8bf1321be43893192294314ad0c52cc5496210e2c4c30b912a3746a86911e264264bd14a2ac648688c521c354b11665d8e1)
(br 95
(k 8 21 0x5b8b5364658c91c21fc718df12a2142cc448951be3046884a8d1324364e30cb1a25a93a12a374af09d182344579421be28c6587f0cb27c3d84f9c613a38ca12f42145e8df29419a37c6e92a1ba5486f05e9165a8c11a216e528c30b538c30cd90bd12a2d4688c10e24f94e1be2f4688cd0961d44086696e3742f4428c3112539561920e3364648991be334b71561643187b1ba384264548e110a1dc6c97a2946195a0cb37430c8712e2144f8c114a14a4d8c90c91ba3846195a17a509620ad2546689d14a374bb)
closed_7_52))))))
(br 11
(br 113
closed_7_62
(br 114
closed_7_71
(br 112
closed_7_81
closed_7_88)))
(br 13
(br 114
closed_7_99
(br 112
closed_7_103
(br 24
closed_7_104
(br 113
closed_7_109
closed_7_116))))
(br 5
(br 114
closed_7_124
(br 113
closed_7_129
(br 20
(k 0 0 0x0)
(br 110
(k 8 23 0xd91a626c618708df18a0cf37cc91b25783244c8af37c709460f62746a8c91b233ca10518a10a2264629be3846b8cf04b9be619620628cd2c43f8cf37c708508750fe334d30e131cb306a8c31b2294df1c25c81626f9b2384384639960a137c709663146d8708c527c37cd51865382c4e11be60829c588b319a6f8db18209b37cc50ee3546382bce134c6b9521723046d8a519232c508b11660b137ca70b918e274598d327c619a20a318632c418c710235c529be384ab0599be3846d8588e11b61d4ab1523641966f8e11b6528618d31b66a96a097284658af1a624c448d911e1b6538c318e10224ca91aa18631cb90449be384d72b413a30c588b310627c2bc8b37c708d31ae19230c688c516635c4e99a18635ca705892618e33c4c95e2cca314a32c126224df1c229c5895a1c25a96e04f8db16a699c25e8bf)
(br 112
closed_7_133
closed_7_139)))))
(br 114
(br 104
(k 8 28 0x5b8a118e498891c216a2bc5b91e2042ec578b72e46e85c8950be37470992126358cf0679be2b45b85b96a1dc37cc922c2ec5786f9161dc3f8871ba2dc6788f1223145c8e60c7324708df19e4e82843a8d737c5b93e0b924c458cf1ae548384df09912224cb707f1ae384b10e12bc374a91724d826c408ad2844387d1720f6708770ad172254bb0e113a2e46793e23c5b8d528c26ca506f0af28c6a8d714a26c5d94e1ae3743a8b51022945198218e384cd06795e24c648b10932dc70966182204304750c72646686394e2bc678b30579466486494a618578648a72d4324a11363343343798619a5299616e1e46b89515a2044d8b114a26435ca1146374d9)
(br 103
(k 8 25 0xca6596a2ec398db1ba1ae5581f4c91ae548d515a1162ec648db21c2b46e85695635ca50528ad32c6e8951aa2a4448d71b25786b8db1ba4d86093e0c932c6e8ab1b622c3049b2840f61c45d96a3744588d1ae2ac4d8db0af224b30c10fe2846a8c9132374cd0d716a254508db1aa2b4b10cb16223c668dd16637c37465936304b70931462246488d1362cc5d832ca922c3646096e1b2324669422c4bf0558dd214508cb0cb17e518891921925798a17e334608971562044689914a1324d9861822846288f1ba324c7)
(br 102
(k 8 23 0x4b8bf2844a8a51ba324618c70708db284618a512a4d86190e31414a658d51823746b952142314648e11aa374a706d9823549f0618a532c6a95e0e117e3c8c510a1826186095235430cc92ac1963284112a164388c310e31432c991ba1aa374a72dc2bc448870c72841963847325c558c11261c2354558c129c2dc618d52a46e8d72b424c308a918a264318dd1ae0e136c538c72ac6496217e3241fc618c91f4186658c12a4304a70c314e374b71621965785b8c32b4b30d518a1743487516217c358bf17a1c44e8c71262cc6e8d71925c8e3)
(br 101
(k 8 22 0x26c35c6f0e621c3e8690c5186112264a31662ec970db2d41be2045389730c719221662f45484b8c917a628690fa36c9d0548b50ac3c8d72542a45a8d919225c7197e0e237c518e31222a42f43c8bf16a618598e32545d8db1ae4985a89d1b6176718bf0df13a25c388c5324a10448631ae25c3988d13638c6494236c378951522ecd500e86b1161444c8b313a25cc31761f4a507f1be0d91249d0c114a3e87516a1526486d89b1526a82742b314304648df284518d72ac2f4618ab0e62946c8db1c6568618e31aa36c548c917e1c636ca118a1b64d81595615a354a31b25782fc37942224628af10e11a528951b615a294608c52acc706193a38c5f89517a2b45a8558b52442fca105e9422fc4a8ad18638c93132186548b3026497142168ad2bcb7)
closed_7_145))))
(br 113
(br 101
(k 7 25 0x29cdd172194df1aa3246c89905c8d62fc3b8c31b628c588871b2264911762dc3741726f8d92bc5b92a1723744c8c922c6785788b1a65486c8ab1ba244458b72341923446f8b91aa2a4d30dd22c2446a8811523446c95e30ca502948b1561d4df2f4568568cf0ca1dc5e8df3040341b24f89511a2ec970ce23c4d8871ba2dc6786994630c33cc13140c521c5f97234c3046c8bd18a528d115a36c2f4628ad17e34c489422bcc7)
closed_7_153)
(br 112
closed_7_162
(br 111
(br 95
(k 8 22 0x18e23c3d88928c4b8d50cb1b2578b506c97a30c4b92236c36c5e8cb0fa35c4c94a1a23145a8951122f4618d72a419631c4c9a23546b8cd1861c4548a50d536cab0db1862945e8ab16a334ad06a8c61f43a8870f62a45e8d10cb2ac6394e1a23246a8d912e15c2f8cb18e29432c5e85f1b65586d8c32b4b10c50c317a2acd9152294448db0bd2c4b305e8af3543d8a514e1cc598ad19a344d30db0ea314528bd1a20d92f46d95635cb704486510e3443486b10a5e8689921c46a8548d11aa4885e94e0ae25c538d31923446a9621b22f4b714a1aa2c4538a5196334ab2e424c558c515e32c6b8459a218a488a90d129c598a315a2d4bb)
(br 94
(k 8 22 0x658b71a235c6993a08112a35ccb18e334a106689d32c698b719e4985c88319a2346a94607b35c678689723546594e19a31c3d8d51ae5a82dc628c7284538cf1aa2d4519760d311e33ccb14e09532c930d72ec5c94a03a8d5344a10d60f6344668a332c344508871aa4788314e364354b92ac234638d50de2046b8d31462ac498751762d40b22a8911561cc6988d1725089919a6185c8a3176244668448c32d4538b71ae5482246486b34c438a71a22e4638d905c9a2558a308b1762acc30ab1a2508a92b4324538a9172172558558751a6518c316a364af0cf19a30c658c517218635c2e8b5172234498cf244244a30d3264122334cb1862645b8d328433c629761422acad2cc2e44a88d0f216466831ccb1a2354a106d1aa438a70d11aa5a8990cb2ec5686196617234c6a8b33143145395e2a4b1)
closed_7_168))
(k 0 0 0x0))))))))))))
end Case7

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro p hlo hhi r hrp h3 h16 hx
  have hp : p = 7 ∨ p = 8 := by omega
  rcases hp with rfl | rfl
  · exact solve_one 6 (by decide) (by simpa [Nat.shiftLeft_eq] using Case6.closed_6) r hrp h3 h16 hx
  · exact solve_one 7 (by decide) (by simpa [Nat.shiftLeft_eq] using Case7.closed_7) r hrp h3 h16 hx

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1.result
