import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Proof of Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2
-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2

def F0 (P0 : Nat) : Nat :=
  match P0 with
  | 39 => 0x3fffffffffbfffffffffffffffffffffffffffffffffffffff7fffffffff
  | 40 => 0x3fffffffffdffffffffffffffffffffffffffffffffffffffeffffffffff
  | 41 => 0x3fffffffffeffffffffffffffffffffffffffffffffffffffdffffffffff
  | 42 => 0x3ffffffffff7fffffffffffffffffffffffffffffffffffffbffffffffff
  | _ => 0

def Sym (P0 N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ ∀ x, x < 238 → x ≠ P0 → x ≠ 237 - P0 → c x = c (237 - x)

private lemma F0_lt {P0 : Nat} (_hP : P0 < 119) : F0 P0 < 2 ^ 560 := by
  have h240 : F0 P0 < 2 ^ 240 := by
    unfold F0
    split <;> norm_num
  exact lt_trans h240 (Nat.pow_lt_pow_right (by decide) (by decide))

private lemma F0_ok {P0 x : Nat} (_hP : P0 < 119) (hx : x < 238) (h : (F0 P0).testBit x = true) :
    x ≠ P0 ∧ x ≠ 237 - P0 := by
  unfold F0 at h
  split at h
  · have hall : ∀ y : Fin 238, (0x3fffffffffbfffffffffffffffffffffffffffffffffffffff7fffffffff : Nat).testBit y.val = true → y.val ≠ 39 ∧ y.val ≠ 198 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · have hall : ∀ y : Fin 238, (0x3fffffffffdffffffffffffffffffffffffffffffffffffffeffffffffff : Nat).testBit y.val = true → y.val ≠ 40 ∧ y.val ≠ 197 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · have hall : ∀ y : Fin 238, (0x3fffffffffeffffffffffffffffffffffffffffffffffffffdffffffffff : Nat).testBit y.val = true → y.val ≠ 41 ∧ y.val ≠ 196 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · have hall : ∀ y : Fin 238, (0x3ffffffffff7fffffffffffffffffffffffffffffffffffffbffffffffff : Nat).testBit y.val = true → y.val ≠ 42 ∧ y.val ≠ 195 := by decide +kernel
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




namespace Case39
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 39 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 39 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 39 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 39 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 39 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem cert_40_0 : ClosedState 39 238 (0x440000000000000000008000000000, 0x40000000000000000000000080000000000000000000000000) :=
(br 62
(k 6 18 0xd92dc29c598c90de4288914218e568991aa1a2498508af14a2fc649761a22bc598bf18e30c8318a1a22cc608bd132244448ad18a658648d514a30cdf0d516e2fc498ad106314618e119a458b9)
(k 8 27 0x13a1666f8b907096e2cc5c85095637c629821421362ac599be304304d91ec15e294bb1662e43b9320591ae314688f63643286f14a16e4d8a71321326086487b12a5990a1823445086b9321323c996142234608c912a2e4689aa16e2843787911a304528b517229c6a95a16e2ac4a8c51a235c3c86915212a648b91aa478324b31aa17e5086f16a35c2fc6290216a528648b314a558558c31665d8b922c1665b8991aa35ccd0648f22ac658ad1ae194304558ad2cc688b925c37c5f8ab1ae3446186197a1ae30ccb18a2e4648fe16e324688af0f637c618b309b132344cb15617e32c619762b45c92611a2ac598c317e3045c8bd11e384c70df1662b4548608de3642f46289911e364598ad182658d50cd1c2498b92243041b43a89d1c2354648af284548b5112176244448a91823d8d91622fc598df0cb1562ecc50cb0ca344c30a51c22843c8d52b4284cd0ad31c83))

set_option maxHeartbeats 8000000 in
private theorem cert_40_1 : ClosedState 39 238 (0x440000000000000000008000000000, 0x40000000000000000000000000000000000000000000000000) :=
(br 103
(k 5 13 0x608d91421923e8649061924b8b506f14a324608b321c3545f8b312a2a49b18631c4c8d7)
cert_40_0)

set_option maxHeartbeats 8000000 in
private theorem cert_40_2 : ClosedState 39 238 (0x401000000000000000008000000000, 0x400000000000000000000d0000000001400000000000000000) :=
(br 104
(k 5 11 0x13a2ac398cb16e1ba5286e90e1ba2fc9b0cd14a3046e9062e42fca1)
(k 8 22 0x2fc5884495a28c34c9d1560e92ac668ad294334b50cd1762fc5b87d16a33ca11720be2dc668bf1aa2d434c6088916a334a11724d8338c70de28c748ad1562945a8bb19e15a2d4529a61122ac678df166538b924c34c5685f0f61a61ec558e926c5b85089519a398d50d21f48f0d30ad1622eca10a126c5c8cd22c28c2b4608c61463045686e2745288f1623a4dd09b13a34c5d8810c115a274851be15a29c5f8ab1ba4586a92a19a1845589b10a2045d9262d4c906717e2dc568ab19e24c32c5d8ad1a62043789b1463a46e8bd1f46a82f8811262ac508611ba2d4a51724b83a84b14626c2c86709d1ec568408ab2d434ca108117a2843a8610e62545a9920ae3a4408710a60cc3487b1464b84b8cb16a33cd50ab37c2845a99a2e4870b109617c228a10f6354448bf07d1d24d8508e61422c4dd0ab13a2c45a8cf1423545d92a1aa2fc448cf1ba6483a8650aa1c4608c922c29c5f8bb3341f4388e937c83))

set_option maxHeartbeats 8000000 in
private theorem cert_40_3 : ClosedState 39 238 (0x401000000000000000008000000000, 0x400000000000000000000d0000000000400000000000000000) :=
(br 72
(k 5 19 0x11226c3b12a03d966558a120c3e8d51a231c518e90d1264588ad0559826e85899625c5c8cf)
cert_40_2)

set_option maxHeartbeats 8000000 in
private theorem cert_40_4 : ClosedState 39 238 (0x401000000000000000008000000000, 0x400000000000000000000d0000000000000000000000000000) :=
(br 70
(k 6 20 0x17e34c668b10bf19a34c7d1421624a8a70e92943047493621c3746095a2442fcdf0df182648970c10e2334648d11d2428558bf2d46a8b9)
cert_40_3)

set_option maxHeartbeats 8000000 in
private theorem cert_40_5 : ClosedState 39 238 (0x401000000000000000008000000000, 0x40000000000000000000050000000000000000000000000000) :=
(br 115
(k 0 0 0x0)
cert_40_4)

set_option maxHeartbeats 8000000 in
private theorem cert_40_6 : ClosedState 39 238 (0x400000000000000000008000000000, 0x40000000000000000000051950000000aaa000000000000000) :=
(br 111
(k 7 18 0x38c528b90ab15e314398b90b22f4890529a631c5f8b918a4c8518bb1b62b4538b918a4082c8ad0ce29c6392a1762943c8bf1b614a62852952498698b10b61862647715e2e48d0b317e31c6d8cb18a4284a8af1626a82f4ab1662dc338a71763146a8b92441962ec588d3284598ab18e4d8e9)
(k 8 23 0x718bb16e18c398ad1461b6578b30718791562cc568651122f4379b6508a70af3a42accf172608182519ce2945d8b11d22fc5c8b51561c62fc658e92bc538748cf24cc70e91621dc6787d17a2a45685e83e8e73045892e12e2ac628b118238c8d0bd0c70b2184718a924c558af29439c658568670f2498ab14a1cc578bd1b64482b489152598398e71b62ac578a70ee509a61c636c5789116e18e2f4c30e31a636c5794218e5585e8e31b6528428e92a45f83a4d318e2445f8db2d4176294d31d2588b926c1b633c468a71661d4c10c1176294578bd0c128c5f8b334c548558c116e33cc70ab1ce3045396209334c738b514e36cad1724c8468ab17e2045686994214630c719221561f4678a108a294598ad26c588e93740ce2ec7498e1523745585594a26c508b11c66982b4d31d238cbd06e9a6628b925433c588db1660bf3a4658ad16e25c608cf1ba30cc712a39cd5))

set_option maxHeartbeats 8000000 in
private theorem cert_40_7 : ClosedState 39 238 (0x400000000000000000008000000000, 0x400000000000000000000519500000002aa000000000000000) :=
(br 71
(k 7 18 0xd306995a3049b1be2c434ccb0931623c8588ad2d436c4c8a90c72c45086d8f2254539ce17a1645287512a2ecab0638651962d4559622f4518ad1a636c5998615e2ec6f98a1622945b8c31662ac5e8c53a431c6f8b11b62dc628b31ce6a828c4983d34c558b718a354618591d26e8b9)
cert_40_6)

set_option maxHeartbeats 8000000 in
private theorem cert_40_8 : ClosedState 39 238 (0x400000000000000000008000000000, 0x400000000000000000000519500000000aa000000000000000) :=
(br 69
(k 7 21 0x19e2cca514e508e712a1be304b10c13145186f97e0d537c608db1c628c9b0c119630c508db2bc19e39c178b10961643a8ad1666092e18237c618b32ac548b506f94a1bc2c4970ea23c37cab1862646d8cf16669833cd318230c598ab10a2dc6a9d214634c428d51d26e8b9)
cert_40_7)

set_option maxHeartbeats 8000000 in
private theorem cert_40_9 : ClosedState 39 238 (0x400000000000000000008000000000, 0x4000000000000000000005195000000002a000000000000000) :=
(br 67
(k 7 20 0x528b111615ce71422accb0c1057314558a10b230c4a9a62f42c46182d8b52b4468911322f44b8ab12a638b70d315a31c4a89b16a2c4dd0c70da26c558910e232c5e8a91865985589718a29412e5a8c5156274529962cc608dd15a2dce90c31ce1a6508dd16a2546599e1560ca578cf0d21522ccd31866d8598db35411a7185f12629c518ad16e36c6286a93634c558c71d26f8b9)
cert_40_8)

set_option maxHeartbeats 8000000 in
private theorem cert_40_10 : ClosedState 39 238 (0x400000000000000000008000000000, 0x4000000000000000000005195000000000a000000000000000) :=
(br 65
(k 8 25 0xc116a698bd12a2b42ccd506990e294468bb14218e3185d9322545988b15e354e70589ce2f44d8cb1221f4528a11aa378ab0c71522ac598af0e72ec6a9260d531c6998615639c6a97e0791522b44c9a60bb25c4689914629c579822ac224468b515c478bd12a244c50d318e678608a50aa244304699162f4368970d30c24785e946354659b608918a2fccb12236c558c115e1a64d8b318633c2bcd517a7484c8ab12230c478d51ce3a4589ba16a2fc628991aa36c5d8c30bb18a548619223a4df)
cert_40_9)

set_option maxHeartbeats 8000000 in
private theorem cert_40_11 : ClosedState 39 238 (0x400000000000000000008000000000, 0x40000000000000000000051950000000002000000000000000) :=
(br 63
(k 8 26 0x3042b8790da2244c88f0d31b62c4e704589534c4788513a2fca50c117671839cc118a398d51522d41a6528e31562d46a9be1c6274548b51aa33c9106d8d52844288f0c12ac0f26f8d324c9b0539822c45a8df1aa1b64d89515a2a439c629c64383046a8cf152254a11262ac5f9661be314518991262a45389b0a325c4a8b52f41562c45714a23c2086d12633c4c8bf16a3546f8bb1526382b4388ab17a698c10b115c5a8d50d32846d8588db37c5f8718d522c2ac5a8891462c45f8db1be4d8b319e2eccb022cd318e4988512218e34ccb17a748748d319e19e548638d31622b85a97e0df2a46987924c6d82c8e70e27198608715a15cc10c7244548699161224d8b11d26e8b9)
cert_40_10)

set_option maxHeartbeats 8000000 in
private theorem cert_40_12 : ClosedState 39 238 (0x220000000000000000008000000000, 0x40000000000000000000400000000000004000000000000000) :=
(br 63
(k 5 17 0xa51422a44389f12238431cad0ad1222fc6b91237c6885b89f17a38468875122468c319e2ec5c8c9)
(k 8 31 0xa71661ec5d8d31c22dc950d11c21ec558c318e2dc8516235c5c82844a8f234ca918a18a214508d113e2ac5f8e11be2f4a30cf18e35c970c517a18a6089f0a91626f90e1c2344158470df18c698c316e31c2acc51722c49305e93e1bc5f9921be31c6b85b8e633c910d318e324548b718a182688b92941be5088504a9be5e86f2d437c6789116a2e49b19618e26c4f8df1ae18e4886f8b7294324ab16a2e4ad0304c51ae4289f0ea26c488a116229c618d11be2a47086296a2fc698cb23c27c6b8bb12a284488e119e28c578d10ad304618df0c518637cb117e34c3446294a1be2dc628ad1922fcb5196408568df13e384698b70b730431c699921be6885b8bd2d45c91a15a3845e89b1a229c5f9b20710b62cc708bf2546b86910229c3146b91a14e37ca50528ad3046c86e25c2045696a30c548b91a632c8b0ad17e29c6986f1be18a5a8af1b217e37c8b1c217e384548d71422c4cf1962e489))

set_option maxHeartbeats 8000000 in
private theorem cert_40_13 : ClosedState 39 238 (0x220000000000000000008000000000, 0x40000000000000000000400000000000000000000000000000) :=
(br 62
(k 6 21 0x16a37c638af0cb1be4f84f8c71ec2d4638c1164568708d318e37c870df0f6234598c114a688d90b514a4d8638df19e29c7f0cb25c2c4608ad1b232c850b518e4885691e31437c6298617e648b9)
cert_40_12)

set_option maxHeartbeats 8000000 in
private theorem cert_40_14 : ClosedState 39 238 (0x210000000000000000008000000000, 0x40000000000000000000420000000000008000000000000000) :=
(br 64
(k 6 17 0x5d8a917e2ac6c89f19e29c2f45692a17e2b4851862345a830cb71822b4c50c53743145e8bf14e33c6e8b524433cdf)
(k 8 25 0x16e30c4f8b12b4498588d919e508588bb2642c4628bd1e419c628fa2e4314508ad17a24c518b11b24285e8d919a1e4678cb16e2645c94e17e30cb50590e228c628538d31e4568b91b23749509f1462dc6e8c10f22c45f8bb2cc2dc5f8a117212e4f8cf1762b4a90cf16e2e4508951622fc569be17e2cc3345a8d9186538ad17224c3649b1ba2ecab06f93e29c428bb17e33c37c6e92a2b42eccd04996e2bc5d98a15a558558bb3645c91217a37c5b8cb19e0a92dc5e8d915a3145891615229c61867932374588f218a2f46f8cf196364af0d516e3746596619a1e4448bb2ac374d321c2144a8891661d45a8b915a3146c9920f22bc618c515a192314951ba2a46c8cf2442b45a88b1b22bc354a710a3346e91e09a17c5888f1922cc2e895142374558df1722a4698628af0ba2ac5c8dd2248d))

set_option maxHeartbeats 8000000 in
private theorem cert_40_15 : ClosedState 39 238 (0x210000000000000000008000000000, 0x40000000000000000000420000000000000000000000000000) :=
(br 63
(k 5 19 0x5187516229c568d919e15a37c678568ae3e8c50c523428c5690218a618bf12216e3548f1722ec648cd)
cert_40_14)

set_option maxHeartbeats 8000000 in
private theorem cert_40_16 : ClosedState 39 238 (0x200080000000000000008000000000, 0x40000000000000000000431000000000000000000000000000) :=
(br 107
(k 6 17 0x39c658bf15e2ac6d8b70c10ca2943c8e919a458770c11d21a4388b51ce294418590f24a86692e2ec10a294791b64d85a93e10a2947388b12a438b9)
(k 8 28 0x2bc608688b719a39c618bf0c320c389321325882f4991ce31c668b11762fc318c51e41dc748f61862c45f8470c637c7d0fe34c3a45f86297a1f46892e0852f4738df27c30428c608d12f434c4194a508608b10c61e4418bd0e239c6f8348b1314950c51d21ec6d8a11861a493093106314618b113236cb51721621a4518930b230c4c87397e17e3b82c8c51462fca70a536c1fcd312e17e5b8e91723348b0a5162304398e91b61dc3f8711a639c628df172448344830fe30c608b11d2162304a711217a344348c31dc29c9521c16e17cbf0d129c4489514227c5d8b918a2c4a906098a21c294d10e936c5485e97e19a4c85e93e37c3a45f8992dc5d8b109918227c5d8891d21f45895e18a638ab1724d84c8590f230c4d85e93e2bc2f4609260a32d49704096a27c3687f1825085895213e748b71722eccb))

set_option maxHeartbeats 8000000 in
private theorem cert_40_17 : ClosedState 39 238 (0x200080000000000000008000000000, 0x40000000000000000000430000000000000000000000000000) :=
(br 108
(k 4 8 0x1a235c4a8b91962d473893)
cert_40_16)

set_option maxHeartbeats 8000000 in
private theorem cert_40_18 : ClosedState 39 238 (0x200000000000000000008000000000, 0x40000000000000000000431cf000002038e000000000000000) :=
(br 73
(k 7 18 0x1a21ba4886f0ae27c548c716a0b515e31cd129c5b8c30bd1d231c4a8b51be598628d115e29c5a8c118e528629621662c4e70a5162204538bd18231c428a936c1465e8db1a23a4608a71ce31c4785e8b10f220ca516e698b9)
(k 8 24 0x36c4288d18e1d24f8912f45b8c30b71d22ec3a4951dc1a23a8b7294508dd1ce0c33445b8e71422ec6e8a508536c6b17218629c518e73142f44786f90618a538b30d1294748628db374508b92bc23c418bf0d6254598bd13e15628ce70c517e538df30439c318a91321ce468c30c516e3a4619be2cc30c628af14a2dc599ba0dd2944685b8d1214739b62e4638f20df2f4478b51d218e528b91821be6295a1be3744a8b30db17e2948f0ad11a3747313e28c74831cdb1d23745f93230430ca70792a41d4c50c31b65a8b92c42cc29c831d22b4528bf0a7172344748bf1dc31c6d8611e41463a8b715a2b8538a518e2b4748b91ac294b10830ae18c3b86b0de2c4618dd3142945f8c71d22b45c91e698374b11521d4538c31ce1a65e8568b71ce628b517234497))

set_option maxHeartbeats 8000000 in
private theorem cert_40_19 : ClosedState 39 238 (0x200000000000000000008000000000, 0x40000000000000000000431cf000002038a000000000000000) :=
(br 62
(k 6 13 0x1be28c5f8518df34417e39ca32f427c5795a17e37cc10c71522ec5e8a73142f4608a718a2fc589a60af2843a85f1460ea36c8f12e6e85f8d117a2ec618db15a18a478578bf374e90691d22f4598a71b65a8b9)
cert_40_18)

set_option maxHeartbeats 8000000 in
private theorem cert_40_20 : ClosedState 39 238 (0x200000000000000000008000000000, 0x400000000000000000004318f000002038a000000000000000) :=
(br 106
(k 8 19 0xe92bc951320671762c45f29c132538a91cc3783a45f0992bc7714a2cc2c4a10e9186304548a727c254548dd166284b716a15e2a44687714a27c7382345f29c2944f8fa2cc5086396e2d46892e1d231c548738da18c598590ee18a588508e727c8f0bd11e20c528950e627c264771ba284738b116a5686885d0b31762f4608b10de29c9f09f1be30c568bb152398618ad1a63b8548c71665b86196a4985d8df0d2164538b71ce2645485b8ad14e2a45a9261cc91)
cert_40_19)

set_option maxHeartbeats 8000000 in
private theorem cert_40_21 : ClosedState 39 238 (0x200000000000000000008000000000, 0x400000000000000000004318f000002018a000000000000000) :=
(br 69
(k 6 17 0x5785918627c5f827c791d45a81acbd0d514c408b324c17e20c4f88d1662a45a8a5344698d529c37c698bf2c43745b8d31861a6589d20e92bc498e708114e4786997a2a4558b53142dc4789717e0e92f45f94e6d8b9)
cert_40_20)

set_option maxHeartbeats 8000000 in
private theorem cert_40_22 : ClosedState 39 238 (0x200000000000000000008000000000, 0x400000000000000000004318f000002008a000000000000000) :=
(br 68
(k 6 12 0x738db1822fc748588b31b6698628af13e37c698c737434c7387316637c2cc6f91616e1d46f8c724c5386387d27c31c539226a8b9)
cert_40_21)

set_option maxHeartbeats 8000000 in
private theorem cert_40_23 : ClosedState 39 238 (0x200000000000000000008000000000, 0x400000000000000000004318f000002000a000000000000000) :=
(br 67
(k 7 20 0xc50c530c4f8a70a112a3145f0ad2dc29c4f8c31661bc8b0c51764882b48b2d4d51560831aa2a4c5186264448b111e2d42a4a715631c5b9be0ea17c4789f3a40a623c3e9aa37c4c8a50df2ac7486f86113e2d4528c71d24a9a216227c638b316a22c4c8638b3344449ba0b718639c598d12bc294599ba17c3e85893e1422648f156698608891862ec748c716e37cdb)
cert_40_22)

set_option maxHeartbeats 8000000 in
private theorem cert_40_24 : ClosedState 39 238 (0x200000000000000000008000000000, 0x400000000000000000004318f0000020002000000000000000) :=
(br 63
(k 7 21 0x6f8c52f46a86a8df18e18e6e92a23c1be568c114e3546b0639a637c548a71262ac8316630c39c6e8c71be2cc6a8ab186688688b71aa2cc5d0dd1aa37c5b8d10c129c6186e9664f8910df18631c5985e8b3374166458d33444890e0dd28c608c716e37cdb05e8be18a3548b14a2dc16c688a51dc478b312230ce90639ce28436c6e90629c31cb30c723cb101585f0d22a4d116631c698e90c118e558b7186224588db2fc5c8bb)
cert_40_23)

set_option maxHeartbeats 8000000 in
private theorem cert_40_25 : ClosedState 39 238 (0x200000000000000000008000000000, 0x400000000000000000004318f0000020000000000000000000) :=
(br 61
(k 8 19 0x1aa3746d8b50951a60ab1462f88b2f42f44194a11a30c4586d15a4798a16e22c4189915c3146e8d51ce144354738c514c479261aa2ec4c8a117e36c5691208d17c458a113e31c528bf1462643146a8c71ac2f4931a66882f88f1222ec6d85d9a214c18c638a91122ec558b718636cbf1fc2f4448c50dd17e3b86d8bf20c618df3041aa27c6888711e2fc5f0bd1b63744488f22c18e2f92a1b65a9d209f15236c5f11628436c9715a31436c8f182588b9)
cert_40_24)

set_option maxHeartbeats 8000000 in
private theorem cert_40_26 : ClosedState 39 238 (0x100000000000000000008000000000, 0x40000000000000000000607aa800000003a000000000000000) :=
(br 67
(k 6 15 0x1ca5784c8a914a354930e514e428648e1314618b108512619a3689f13a6882ac5d89515a2944d86492e2c4e538c176669ce1923343087513e314324e71761ca314890cd1ca27ca516218a3249513a608b9)
(k 8 21 0xe22dc324bb18a0bf2bc5e89312e2583146a922468499562743245a8711aa314488b6344344b106a91a1dc398ab1722bc628a926c344990d114a2e41664688f17a648d5176458718d51622b43682f13a2cc528d10b33245c86a8c918a5786a8d127c850bf1362d46884d9862bc328b70da3144e8b91f42bc5f8b3176449ca16639415a648e11f4468598e52243949b13e2fc394468ab17e68838cd10ee18c5d94a1c238c518af3142b44f89714a394b10e71122bc588b311a3942bc771c2314950c512a294598c92745c9821463446a8991722dc7385e8d10be2e45b8e72ac2ac5c93e06089d25cbd1ce3545f9760992fc5b8971522b45c8e724c1c4708bb17239c5b91e08d14a4987513a2545d8b51ca10a6896638ccd))

set_option maxHeartbeats 8000000 in
private theorem cert_40_27 : ClosedState 39 238 (0x100000000000000000008000000000, 0x40000000000000000000607aa800000001a000000000000000) :=
(br 65
(k 7 16 0x14e15e2c4498ab0da254e70b11226188713e2cc5f8598e3186688688a51921aa3245995e1923545f9261162c4688b626438c9b13a1522c44c87514a2cc4b8c115a3446a8ee72813e4c8d12fc4a8ad1ca2cc5a8e11c6668b9)
cert_40_26)

set_option maxHeartbeats 8000000 in
private theorem cert_40_28 : ClosedState 39 238 (0x100000000000000000008000000000, 0x40000000000000000000607aa800000000a000000000000000) :=
(br 64
(k 7 17 0x488b704d8951ca5e85b8971524986290a1324199a30c314314891462a45389d3842bc4988517a2b4c90cd1323843948514a438618b71ca688578c9126294689c618629c448a31a20b64f8bd0861a24b8718b7334e70e5186588b9)
cert_40_27)

set_option maxHeartbeats 8000000 in
private theorem cert_40_29 : ClosedState 39 238 (0x100000000000000000008000000000, 0x40000000000000000000607aa8000000002000000000000000) :=
(br 63
(k 7 18 0x62946254538870e33340bd16a718d130ce51aa1a218a2a49d1c218a384430c51544186685312e1f4619ca1a2608910e513a294e30d139cbf0bf1ca588334708811224987392a2a43b8992dc3545a8668b71aa498184cd1aa30c7712228c608728d11825f8b11c2598384c119a5d8c9)
cert_40_28)

set_option maxHeartbeats 8000000 in
private theorem cert_40_30 : ClosedState 39 238 (0x100000000000000000008000000000, 0x40000000000000000000607aa8000000000000000000000000) :=
(br 61
(k 6 15 0x19a394930e517c234772fc14621c66982738729aa2d43947395e0bf24c578e7122384b30bd1ca2bc528e70cd1fc718a92ec0be254e51622ec6a9861ce19a3947192626c708bd0e52ac4e8bb1a2648b9)
cert_40_29)

set_option maxHeartbeats 8000000 in
private theorem cert_40_31 : ClosedState 39 238 (0x100000000000000000008000000000, 0x40000000000000000000607aa0000000000000000000000000) :=
(br 99
(k 8 23 0x4f821c5793e28cc50e518230c588c52342cc710c11ca21c598c91fc3243b8c32dc27c518b718230c588fa0ad394518c513e2fc7194e17e2cc588530ee20c308ab14e16e6492616e1923f8611061f4538c525438c358a72a43145f8ad0fa2a4cd0e52ec5c8324c125c0e22c4af2d4394578831522d43e88719a1ca2d87b1761522c4bf12e0b12bc339862e48f091162224418bf18a1f42bc510c22cc2d8bb18612220c618f63344b9aa076334408a712e2fc5d8ab1724c8e1)
cert_40_30)

set_option maxHeartbeats 8000000 in
private theorem cert_40_32 : ClosedState 39 238 (0x100000000000000000008000000000, 0x40000000000000000000607a80000000000000000000000000) :=
(br 101
(k 8 23 0x1763385492e19a3943e88116e3149308f12e3f86693e0c63144f90621c1ca2eca516e2ac3d9322e417c738a50f6314728668bf2ec2fc5286d0f6398b910e3249d0648c318a72922122324618e117239cb30618831222a4e519a45819a4994a0d21ec438ea19a1fca918a1cc4e84b8e518641823ce52440fe728cd264538b92d41322a4e52bc2bc558bf19a1a47287113e1ca4c88712e3845c98e0e731cb10c71ca2bc6485a8d21523588310225c4f8538c90c22dcab17a17a5f8728af2642bc4f8b72cc588e1224394578b70ca2d44585e87725c344348b516e1b45793a2ec448b11723249b)
cert_40_31)

set_option maxHeartbeats 8000000 in
private theorem cert_40_33 : ClosedState 39 238 (0x100000000000000000008000000000, 0x40000000000000000000607a00000000000000000000000000) :=
(br 103
(k 8 23 0x15a324388e30de34425c728bf15e3541dc851661ca5893619a394138b116631c9907f106154388cd0771624d86f0cd2a4334b31c63249505f8f220c608b10e72b4334b31922bc9d17218625c418cb1a21964d8b91924384e8d1172334b70618bf304a70e50bf174668e70b1204538b919638c9f07f1061f46588713e2cc5b8a71a21bc648b91ce5283245f9823343d8991962ec324608ad10627c538af26c5485496e2e4930cd09518e6088510639c2a8af1622746a9460c114e3447192e2e4738cd22c1320dccd17e1363e86f15e39c3348b0953242fca716e38c89)
cert_40_32)

set_option maxHeartbeats 8000000 in
private theorem cert_40_34 : ClosedState 39 238 (0x80000000000000000008000000000, 0x40000000000000000000700fd00000082aa000000000000000) :=
(br 101
(k 7 19 0xad0ab1be2cc5b8b115a374911720ad24c558e116e29c6e91214e304628b1172224568b71ba5286e8df1865186e8b315a3045c8b11c230c9d0629be3945b9020811b6498691ba1e4718a90dd28c2c4b31f43846e8608c71ba37c930fa2045c93e1ca2ec5f8b113e2ac5b9320408732443e879162498ab17e2dc518ad1ba36c6396a0a93945189f0ea3746d8b118214a2ac4f8b13147183e8df146538c31723848f)
(k 8 19 0x1665f9be2b45b8b11c61122546e8df30437c608a71125182246e8ad14e608df24c304508a916229c7191e2e41be374730ad1ca2dc6f92a1ba4c86f8bb1723748d0dd182284539560bb3846e8df24c5186f8a323cc30719822b46f8c314e2e4478ab31415627c488e618c6084f9c62fc5488f0df1562dc5896616223c7198611a374598df186518718608ce30c6f8a31ba2ec54926384c70770e614a4786f91a2dc51830c8f0de1dc518b72644f85b8bf18a4e86e8c717e498518df16e448e31726d8608b30b130c4e8a718a112314549c211e31c5a8c513e29c528dd38c31ca304914238c4c8a31662dcdb1724285e86711228c384c71422d46f8559ba29418e618b70c6588318a713e2ace30c51ba37c2c46198e4985e8a316e38c5f9b62e481))

set_option maxHeartbeats 8000000 in
private theorem cert_40_35 : ClosedState 39 238 (0x80000000000000000008000000000, 0x40000000000000000000700fd00000002aa000000000000000) :=
(br 75
(k 6 15 0x1ca1c2608db14e1623948f0e31c2428ad0db1322c4718850e523c6198a0e3304a316a2a41c26098e15a264598a31ba5e8568990e22ac4088f13e30c3049d16e2a43946396a658b9)
cert_40_34)

set_option maxHeartbeats 8000000 in
private theorem cert_40_36 : ClosedState 39 238 (0x80000000000000000008000000000, 0x40000000000000000000700fd00000000aa000000000000000) :=
(br 69
(k 7 19 0x254c13846f8608df2fc548c31462cc13a2bc428bd14a2b4518a7304e316a0df11214c508b52c44f8bd1ca2fc548e33742746f8dd1c22fc408528f230c37c6e93e25c518b315a2dc548568c514a728244e52d4cb0df11e25c518c31ba18a374cb16e38cdb)
cert_40_35)

set_option maxHeartbeats 8000000 in
private theorem cert_40_37 : ClosedState 39 238 (0x80000000000000000008000000000, 0x40000000000000000000700fd000000002a000000000000000) :=
(br 67
(k 7 19 0xa91460de29cc30e517a2f8628c30e516a2c46314627c4c9961ca37c5e8c51524583943782f11e1f44c99637c528a318e4980fa608a532c548c70a5394589761be264658a118625c579b616a2a46d8bd1322c4b309913e2f46d88d0c122cdd0df38432c6188f12622c4b86593e28c538af1562cc6d8dd1c2718b9)
cert_40_36)

set_option maxHeartbeats 8000000 in
private theorem cert_40_38 : ClosedState 39 238 (0x80000000000000000008000000000, 0x40000000000000000000700fd000000000a000000000000000) :=
(br 65
(k 7 19 0x17a2ec2144e8bd12a1dc2ece1146314e314a6085685386716636c8513e1823844f92e2bc3148f39423c4b8a1152182558950c12f45d8a3166384c7063982264618db2fc10e384ad0f21cc618990be2c41e4618b30a22b45893a15a528528c727c3943691e0c11622f8a513e23c7d17e6585e8e119630cdd0e50c31522ac9910217a448dd14622c3146590a102578c71c26f8b9)
cert_40_37)

set_option maxHeartbeats 8000000 in
private theorem cert_40_39 : ClosedState 39 238 (0x80000000000000000008000000000, 0x40000000000000000000700fd0000000002000000000000000) :=
(br 63
(k 7 22 0xe53145a8a7132284548df0638f22dc128b110e2741e8a704c9ca408dd13e6586f8dd18e15a5e86b0ad18a29c659566186186f8e532c528a122c37c728571022744f8a71162845b8bd36c32c6f8a528c22c608cb1ba5d8728df17a2845a8a50da152638951765f82c4c11561b4568a118a2d4304970e527432c6191e196438dd38431c618ab14e3845d8b70c12145183e9961464e8db1ba718b9)
cert_40_38)

set_option maxHeartbeats 8000000 in
private theorem cert_40_40 : ClosedState 39 238 (0x80000000000000000008000000000, 0x40000000000000000000700fd0000000000000000000000000) :=
(br 61
(k 8 23 0x4c8e11c61ca264508a918a2948f0e327c3043589f14a264af0c715e30c2ace525c3942a4c707098a5785b12e3746f8718c2254830c11c64583946f88b182254c313e38c9d0a90c5384528c70c338c930639c62745088328c1c6608e113a2d46f8c321c384378830ad2542a47092618e3489117a2645089d2cc38c37c6097e0e40e4528ee14230c468de24c31c729062cc304a3132374bb0bf12a234528b313a37c508bb2dc3746386917e0e52b4598bf2f45b8e336c394308870e51525f89f1222d44a8a30c52ec6f8a10bf36c1ac478910f227c548dd142708fe1c22a4728bf1ba15a244750a91f44f8618e110e2dc5a93a10e3146e94a07d3949908f0ea374498591562944f8c71c23c86189d16e18a4589309627c6e90238c374bb05a9ca31c7092e658b9)
cert_40_39)

set_option maxHeartbeats 8000000 in
private theorem cert_40_41 : ClosedState 39 238 (0x40020000000000000008000000000, 0x40000000000000000000780188000000000000000000000000) :=
(br 73
(k 6 19 0xb51521cc608e317e16a14c358691c616645897152448192598971943b8730f61e4718c130c30c9915a15a6d86d9561b62ac718329864d8608bf1862b4348770ea264558e33342d45f8a915a334718992dc324bb)
(k 8 22 0xc90ad156488628a917e448d51b60c317a538d51922a4790c91862a47f0628df0b3156548bf1b23549120c6b81c66f8bf15a5594a1823545687b1920be5e87514a15e2b4ab0752cc970a70de1ec4b8830e63047184494a3243a85a97e17e1b4569565082f4649860c62f45598a1ec3887d15a3542aca10558bf30c649522946d93a18a2846a9760db1c6304548d730c38c6d94229435c619561566286a95e4d8718510b21a43a8730f236c548a10fe2ac38c378791421fc6d87d1aa4385095e156204628e326c598bb2dc314568b50ad2946a8db0db186418648e31b630c970d514a4d86c9ae2cc2fc548b32dc294bb22c0ab1b62486712e4e8d70a90f635c5b9362946a85f89714e508e33342ac228690ea1ec6f8bd16a2fc6b85e90e0890ae38cc53245282a42b2dc8f0608b31162d44b98615c3186d8a90fe1cc478f6186368cd0c326c3e86b95e1bc448bb1b22942f4448830ea18c6d9422dc99))

set_option maxHeartbeats 8000000 in
private theorem cert_40_42 : ClosedState 39 238 (0x40020000000000000008000000000, 0x40000000000000000000780180000000000000000000000000) :=
(br 99
(k 4 8 0x2cc6b8590d2156448c519a14220c99)
cert_40_41)

set_option maxHeartbeats 8000000 in
private theorem cert_40_43 : ClosedState 39 238 (0x40000000000000000008000000000, 0x400000000000000000007841f800000236c000000000000000) :=
(br 76
(k 6 16 0x17c4d89113a0cc588e136c1be5d8e12844a8d90508db35c4b8a711a37c709822dc14e36cbd15e16a1e47b0d71b64b98617a26c6088f1be628b9)
(k 8 25 0x27cbd15e18a1c237c5595a2ec5a8db1364385e9022c41c6578bd2a45c85a8bf1725286f8b70db2ec5f8e11725081666f97a17e5093a15e13e5e8b918a1c22846b8b91c6408ea1c22ac528578a514e2fc629221be35ca10629be2ac9b0e31562cc9d1723b837c5d8b7284568a904e8b315a5e8af30c2fc6f8bb156304c50e10f26d8f614218a2fc719821ae568b925c10221c488ad166578a11ae1dc608a51724a8708bf1ae1ae538b50db37c62838c6d95e2f4630db1ae548b923c37c5b86f9860c138c548df1c230c3c9b60c6304c52342dc2847307196e37c630af14235c6f8bb15a468a70db2d42844a9c21362546b8b12a45c9aa0c514e2ac618e13041425b8e12045a8354971023b86188135c35c4d8db0b7284568708d71864b8f61563846b8bf18a478598d71722b4718568e31ae3786b8e32843545692e438618c51564a85f8c51c235c6a8c3234d9))

set_option maxHeartbeats 8000000 in
private theorem cert_40_44 : ClosedState 39 238 (0x40000000000000000008000000000, 0x400000000000000000007841f800000216c000000000000000) :=
(br 69
(k 6 15 0x384bf0c331430c5e8a113237c598f61b26b83d8b117c528468870df1bc4f8a512e15a559c61c66a85e8a515635c6a9b6142264528d51665d8b9)
cert_40_43)

set_option maxHeartbeats 8000000 in
private theorem cert_40_45 : ClosedState 39 238 (0x40000000000000000008000000000, 0x400000000000000000007841f800000206c000000000000000) :=
(br 68
(k 6 17 0x2ece31c22cc5386f88d162378298b30e62448b13e2d4d70e331435c991aa17a2845598212225c558a91be384db0d71422344c85f94e2d42d48714a6c8b9)
cert_40_44)

set_option maxHeartbeats 8000000 in
private theorem cert_40_46 : ClosedState 39 238 (0x40000000000000000008000000000, 0x400000000000000000007841f800000202c000000000000000) :=
(br 66
(k 7 24 0x5f0b60d4218d7122618708d73645888b0c316235c2dcd91ec528458a513635cbd0b718660813a618d938450866186364478c10da2983d86d11e364508d714a18a608bd18c0b7314c31ae284458af1be294991661822dc628b336c364598db2242dc628db14a304509c617e22c7089515e6a8b9)
cert_40_45)

set_option maxHeartbeats 8000000 in
private theorem cert_40_47 : ClosedState 39 238 (0x40000000000000000008000000000, 0x400000000000000000007801f800000202c000000000000000) :=
(br 110
(k 6 16 0x17e3646d8c116e1be598990ad0b73046b8df172478558b31522646d8d71be1bc8d1121824a85a8df1662dc5c90e1822b46c8d71be1c65b8f61be2dc578a114a36c718b926c2846c8ad1ae2645e92e1ae2f48b)
cert_40_46)

set_option maxHeartbeats 8000000 in
private theorem cert_40_48 : ClosedState 39 238 (0x40000000000000000008000000000, 0x400000000000000000007801f800000002c000000000000000) :=
(br 73
(k 7 20 0x38cb715a2cc6a8b505a97e2cc7193621c578a70e31ba4582d88f0922dc578b31b2708991be1566d8a90709aa3044d8af1ba09c328a90a11c26d85095a25cbd0e10ca1b64d8bf0d9254348990ee182538a915a6186f8db18617e4d8a11ba5d8b9)
cert_40_47)

set_option maxHeartbeats 8000000 in
private theorem cert_40_49 : ClosedState 39 238 (0x40000000000000000008000000000, 0x400000000000000000007801f800000000c000000000000000) :=
(br 65
(k 6 14 0x6a9762fc5a8c50558c1166568af17e6186a8bb22c18c7089b11a23c4e8c510a6d86b8991763846a8db0b521c4f8ad0db314df1ba1c235c528719422c46e8b316a6c8b9)
cert_40_48)

set_option maxHeartbeats 8000000 in
private theorem cert_40_50 : ClosedState 39 238 (0x40000000000000000008000000000, 0x400000000000000000007801f8000000004000000000000000) :=
(br 63
(k 8 22 0x27c4a9021be4589715629c4c8c10ca2b4c30d929458824cb717a37cdd0e313a2d43c8931661c44a89914a374508b11b24d8618891ba2c45085e9c621c6c9ae0c33046f8c50619824b8ab1b22dcdb0d70db26c35c9f05f9425289515a2dc549aa10a24c568a11aa364628618d517e3149b0c31666d8b11ba4186c8c30c31445588f0e617e548618ee26c6082a49511a2c44e8d91b6498618ad13a2c4248db1ae364850d9314314890449822d462906708b9)
cert_40_49)

set_option maxHeartbeats 8000000 in
private theorem cert_40_51 : ClosedState 39 238 (0x40000000000000000008000000000, 0x400000000000000000007801f8000000000000000000000000) :=
(br 62
(k 8 20 0xe313a364528a112e5686287914e3845096e16e498384b72541226c8e11422a4bf0e114a36c5090a0e1126364b717a2245686194e2842b4db14a6081e49315a1c2398630e322c4188d0a715a4b8718f617e29c3f89715a38c9f1b617e528708b71c64a8993543846d8b71c62bc38c7b14a22c3849515a2844c8c51026f8498991661824686192e1b63c857906294102304a52845f8d50d5254bb0c10e32dc3384c88114221c7b16a254528df1b26e8b9)
cert_40_50)

set_option maxHeartbeats 8000000 in
private theorem cert_40_52 : ClosedState 39 238 (0x40000000000000000008000000000, 0x400000000000000000007801b8000000000000000000000000) :=
(br 102
(k 6 14 0x14e1bc3e8c513e1b62fc598a918a5589b12a2e44c8598dd0b22645c96e16e2b41826d8dd1f4378a717a2645c9261522b44c86918a618e3)
cert_40_51)

set_option maxHeartbeats 8000000 in
private theorem cert_40_53 : ClosedState 39 238 (0x40000000000000000008000000000, 0x400000000000000000007801b0000000000000000000000000) :=
(br 99
(k 7 20 0x1c6428bd1ba608d50c11a4304b30c11c45d8598bb1c644827ce31562ec6e8d528438cb708d18a2dc348b32c42cc5d8c32645c86e8c3254304668b71622cc618619c62f4186608b721c354bb17249838c8d17e3046d8b91ae478e1)
cert_40_52)

set_option maxHeartbeats 8000000 in
private theorem cert_40_54 : ClosedState 39 238 (0x28000000000000000008000000000, 0x400000000000000000007c0028000000000000000000000000) :=
(br 67
(k 5 13 0x6e962244559a2354618cf1522b435c224ab095284bd0bd15a6c8b9)
(k 8 25 0x2ec698b51722fc6185e8c317e3a87916e0792cc1c46a8a30ea258630d1172379221b23449b0a11622ec4d8d12bc0d71bc5097a3545b8dd1724482acd71b2568618d51662441866e8ee2946c8b71a62fc5c8fa1ba2dc588b517a16e688b91b2468618d513e2c46c88d17e2ac6e8d109617430c6e8ee2945c8d322c244548354c316a258d317e364468a513e2b4688b920c2845787d15a2e4a70d51b23443e8ad1ba0d51e4b50b517a468bf16e30c5c8fe0a92bc5e8c315a34ccf0d119e29c558ad1b20d51a233c7927c5884f85d14e2dc950c31422ac569ae2445c90a0ab2bc488531a616e6e8a91b2294618ad1ae2ec5c9020d51a233c5b9222b433c5a8c30a21dc308811b2344830d91a24f86a8bd28c2bc558a529c698528951b25f9261ba07c2d87b0d516216c5e86627c186354951f4238ab17e13e2ac6890634c27c618bf24c30c810d729c8f))

set_option maxHeartbeats 8000000 in
private theorem cert_40_55 : ClosedState 39 238 (0x20000000000000000008000000000, 0x400000000000000000007c8028000000000000000000000000) :=
(br 105
(k 7 21 0xa11723146e86e8d916a2e46292a18a17e324a51623445c92e33c3546790611a284678dd1723247f10227c374598bb1723144f9360dd364508cf0c120c4f8508a91dc3547095e2c4688b918a438408d110e3244f8b1182294628d528c558d709b0e21d4708a11021ac3c8ab1620f43548317635c890d522c2fc3c8d11ba314354a515e18a4389f16228c2d44a8d511a5b8ab17249824c6e9aa344558b713e2fc6b8c91423048f)
(k 8 30 0x16e3545e8db15a3845d8b310a2c45586b9421ae2846a8850be2ac9f0671cc1ae4e94a15a6e82949d1ba35c9709f1763746b8bf234384398c917e35c6e9161763845f94e14e3745f8b724c16e4e88b1aa2844b8dd0d52346b8b11661847092218a2946b8a71c227c5d88114236c6a8b120c2f4568b512e3545d8dd2541925b88f17a27c508d71c216e5d8274b716a538dd26c2dcd10dd12e3546d8b314e3446b83396e439b204195e274d514210c2b87b07d0bf2846c88b1461d4a51620e12dc5c8c314a4d8850b914230c7705796e24c508b90db176618d125c324708b91863447f0418a10fe26c649aa4385f89d1361e4418971a2176618b929c1f48f0e12b415a3646895e2843f97a0e12fc4d89716223c428871726298209b1c2498bd10a21c5784d94230c4b8d11aa36ccf))

set_option maxHeartbeats 8000000 in
private theorem cert_40_56 : ClosedState 39 238 (0x20000000000000000008000000000, 0x400000000000000000007c0028000000000000000000000000) :=
(br 111
cert_40_54
cert_40_55)

set_option maxHeartbeats 8000000 in
private theorem cert_40_57 : ClosedState 39 238 (0x20000000000000000008000000000, 0x400000000000000000007c0020000000000000000000000000) :=
(br 99
(k 8 22 0xb718634435c2f46095a5084f8b7192698c51be13e1ac3d87f16e30c608c51a6378608d71be2b427c578d91ae37c9b112314699062d4284bf0a90fa27c6b8ad16e2d42b4608c31ae378bf2442f4648d30761ac488568a910a37c4890e0c10d6568de1ec5a86098a15e5b8b323435cdb0c918a5d8b90d916e1b2628d71862e4688b525c1125289f1be16a618508890f628c4f8c92f42d45f98a36c5c9261922bc698b50b524c618568c520c4b8db1be678e1)
cert_40_56)

set_option maxHeartbeats 8000000 in
private theorem cert_40_58 : ClosedState 39 238 (0x20000000000000000008000000000, 0x400000000000000000007c0000000000000000000000000000) :=
(br 101
(k 8 22 0x314548ad1821aa15c364b706e1a6304c50ce4d8568bb18233c304c50d32c4364ab17a2846181f4b11862ac3b89b14e3645e9be438508a715a26c34cd51922a45b8771fc37c2f46f90e0a3154c50c51dc3f8438ce354568589b236c8309b0fa1dc6d8871862dc679220fe2bc488b717e36c5698e0dd2944888116230c678a718a2dc6d8ad192354930591b2314368ad0c516e3e8db0fe26c5389115215e508c90c91ba6a86386717e5e9122e41421f8628d51862dc9f0b715226c648a104a3e85915e29c6087f17e2e46d8d119e4b85e8c31a21dc4b8b718e3142f48915234c37c5e8fa2c4538db23c30c6a8d918a3243546e9a62e423c578cf25c5f86f8ad29c8b)
cert_40_57)

set_option maxHeartbeats 8000000 in
private theorem cert_40_59 : ClosedState 39 238 (0x10000000000000000008000000000, 0x400000000000000000007e414000000ccd8000000000000000) :=
(br 106
(k 7 18 0x399821061bc658b718a2e48b0df184568679a61a62242a86129c3683044b0de2e4539322d4174398b51ae2c4a90df17a34c658a72741be5f8d30ce20c588771721a62246194e32c34cb724c2fc6b8830d932c568a716e33c91)
(k 8 21 0x2cc6d8c31462c45a86187b15c364c51760bd1ae4e8b516e2c435cd918a29c1624e8b317c1943087916a2dcab0df18a678679b62e48b0a70f22dc29c5b8fa1ec6b86098a4d8658ad14e1f46186b9822fc5b8538bb17e33cc516a34c5c93219e30429cbd18a2d46b85689916a2f4df1724186f89f17e0db37cb31862bc3d84e99e1462fc751822dc13a608c916233cc51724983246d8b715a6f82bc4c8830c632c4e86d314c10af1421b46d9ae09f274568bd1be29c599b233c910b71722ac578c108a1b4538cf0578bb2dc398a7192568678ab1821cc770a72742ec2ec6987b1621c4ad17236cd70cf1be1dc3589f1ae6c8368d70e21e4318771b22b45885793a2dc5c8cf31489))

set_option maxHeartbeats 8000000 in
private theorem cert_40_60 : ClosedState 39 238 (0x10000000000000000008000000000, 0x400000000000000000007e4140000004cd8000000000000000) :=
(br 75
(k 6 17 0x628d715a28c618b71222cc1dcbf0c66084f8d714e2643d9a611230c568af17e17c538c52f4314598a31ae2f4d90a11861c45b8c51222fc314c11ae6a81b64e9b25a8b9)
cert_40_59)

set_option maxHeartbeats 8000000 in
private theorem cert_40_61 : ClosedState 39 238 (0x10000000000000000008000000000, 0x400000000000000000007e4140000000cd8000000000000000) :=
(br 74
(k 6 16 0xa73541826c99e19e2dc698ee2a430c5b85b0ee3049717e2ac284568ab35c34cb50539b22d4c506c89d1aa4f8a104a24c5589118a29c5f8b52f41aa5e8b51ae27c5b8d919e6f8b9)
cert_40_60)

set_option maxHeartbeats 8000000 in
private theorem cert_40_62 : ClosedState 39 238 (0x10000000000000000008000000000, 0x400000000000000000007e41400000004d8000000000000000) :=
(br 71
(k 7 21 0x30c569ae20c5589316636c6586c8c12f4698498b113e29c5e96a0b534c6099219232c498ee2dc2dc6b97e17a1b25a89d1f42dc2d4368c934c5f8538b71622acd725435c5a8298d91f44a9be12a34c5b8b11ae37c4186f94e0b12d44e9266a8b9)
cert_40_61)

set_option maxHeartbeats 8000000 in
private theorem cert_40_63 : ClosedState 39 238 (0x10000000000000000008000000000, 0x400000000000000000007e41400000000d8000000000000000) :=
(br 70
(k 7 16 0xc517a254598670c50ee4e83144a982364570bb1a62b434c951b218a6192e2d434c618bb12e284568d9192478578bb17e5585e8bf36c2d4568db12a6f857830cd923c4b8ab13a0bc6d9ae16a34c568c51ae16a35c5991e6a8b9)
cert_40_62)

set_option maxHeartbeats 8000000 in
private theorem cert_40_64 : ClosedState 39 238 (0x10000000000000000008000000000, 0x400000000000000000007e4140000000058000000000000000) :=
(br 67
(k 7 18 0x16630c5a8d50df0bb26c3e8b51662f86f8bb1866986f8f61aa4b86c95e0d92b45e8df1262ec4c99616a37c518cb12e2bcab0d31be5b86a8a91661b237c2188312e2ccad1362c415a6c8df254cf0cb1aa33c589ae1662dc678d736c5c8c5)
cert_40_63)

set_option maxHeartbeats 8000000 in
private theorem cert_40_65 : ClosedState 39 238 (0x10000000000000000008000000000, 0x400000000000000000007e4140000000018000000000000000) :=
(br 66
(k 6 17 0x618d71922d4d90891562d44785f12a2846b8a71622dcdf0d91523146b9aa1be3646a8bf18a6781165f8d72c4618d913a19e5685f9561ae2dc6189115a578bd3045c8cb)
cert_40_64)

set_option maxHeartbeats 8000000 in
private theorem cert_40_66 : ClosedState 39 238 (0x10000000000000000008000000000, 0x400000000000000000007e4100000000018000000000000000) :=
(br 102
(k 8 23 0x33c851b24d86c86d15a1645a8c30c64c8518e60ca1d4618cb16a28c368c120c6a8bd0770c61cc368b51462fc5e9421562c4518db18a4385e8c316a2c4508db24c33c5688314236c3e95217e354618b70ea28c34c9318236c7b0bd0be32c5d8b714e2fc6a8c123c0c11dccf17a23c5885397617a438c51462a4698db27433c3988f0c117c368d51b20d933c618d30ee568518ea1aa23c498c110e34c9d0932a433cc52542ec6c8950ab2fc6f8d52341265089b10e3045b89914e1aa34c608bd2546c85b8d31425686993a16e5d84e8873148907719e304548bb0c12f4438538a124c20c5d95a14e2b45d95618a6585496e16e2b4448a1186314db0db2d497)
cert_40_65)

set_option maxHeartbeats 8000000 in
private theorem cert_40_67 : ClosedState 39 238 (0x10000000000000000008000000000, 0x400000000000000000007e4000000000018000000000000000) :=
(br 104
(k 6 17 0xd519e10e2d46a83e1922883d08516a1d8088ae1aa398d70b52ac5c9be34c30c598d50b51aa358ab1962e48f0558d51726f8d32542fccd)
cert_40_66)

set_option maxHeartbeats 8000000 in
private theorem cert_40_68 : ClosedState 39 238 (0x10000000000000000008000000000, 0x400000000000000000007e0000000000018000000000000000) :=
(br 110
(k 6 19 0x27c518db1ae21c5a9a610a1b6498831423446599a0cf34c6685f0ee28c598bd1aa304558b51a235c970b519a2ac598cf2541a236c599a62145a8cd23c34c5e89f15a2e4648ab16646891)
cert_40_67)

set_option maxHeartbeats 8000000 in
private theorem cert_40_69 : ClosedState 39 238 (0x8000000000000000008000000000, 0x400000000000000000007f2200000002cb0000000000000000) :=
(br 101
(k 6 15 0xa92c4678c90d629c4f93a3e8cd1ae1ae2d43f8c726c3742b8730ca30c6289d19a1425e8a719e2e48b0648dd2ec598b50fe2a41ecbd1b22ac5f8b9224324618b51663142fc618c52f4548bb17233c91)
(k 8 22 0x2bcc319e6e82c4b33545e833cc31dc30c5897e1622dcc50c51ba5d8b90bb1ba2ac4f8cf17a2d4264cd0d528c33c6e9222e42a44c8cf1723746a93a1aa2645c8dd16e33c773440f22d44f9a230c5987f16e3144e8a51123346e9ae0dd22c338d518a2e46b81bc5b97e3745c86e9ae4e8cf15a1565286e8a5172354a119a0dd1ae2c84515633c9f0ab1ba1f4568d516627c678cd0d1284990cd1ba2ac950cd1ba28435c5f9462ac893641ba6186e97633c33cab08518a2dc518cf1ae688428a11ae668688990b72cc568bf1aa6c9360cf344558a50d52ec6c8ad1721a26b94e05d8bf1724a8c316626c2fc8919cc705484518e224224cf15a4d8a70448cd26c5193e0cf1a24e8c30c519e4d8a72442fc638a914e2b4790d91f426c5797614e3445e8af0489ae344358a715c5d8bf09d14a2fc628e62b4668b922cc9))

set_option maxHeartbeats 8000000 in
private theorem cert_40_70 : ClosedState 39 238 (0x8000000000000000008000000000, 0x400000000000000000007f2200000000cb0000000000000000) :=
(br 73
(k 7 17 0x598bd0de354509862945d8488cf0c22ec508d5324324cd0b31765f8ab0c91362cc6a8598ab1aa5f9b20951763246731c364598cf1565385086a8c917c628990a21f43d89f16e374639a217a1dc548c30c316633c911ba27c224508dd16a518bb17e3346885e98e19e538338cd2accb)
cert_40_69)

set_option maxHeartbeats 8000000 in
private theorem cert_40_71 : ClosedState 39 238 (0x8000000000000000008000000000, 0x400000000000000000007f22000000004b0000000000000000) :=
(br 71
(k 7 16 0x16227cc31b22f4548a10c514227c498a90619422246297a6584a8dd1265584d8b51ba1325585593e688618af17e2d4668d512a344559ae0d72ac528d50fa2cca70c31ae17a30c6a91617a354af1ba5d8186508bf17a3146731c37414ca917e1dc458d714e1425e85298e648b9)
cert_40_70)

set_option maxHeartbeats 8000000 in
private theorem cert_40_72 : ClosedState 39 238 (0x8000000000000000008000000000, 0x400000000000000000007f2200000000430000000000000000) :=
(br 67
(k 7 13 0x6a8b53141224989b19a688bb0dd19e1ec458bb3241863246731c29c6e9560b6186374679220c3154470c719e30c6f0c719e30c648fe13e31c448c314e55996196324538bb132132688648b6334d70ad1ba2ac5385e986122324cb1aa6c8b9)
cert_40_71)

set_option maxHeartbeats 8000000 in
private theorem cert_40_73 : ClosedState 39 238 (0x8000000000000000008000000000, 0x400000000000000000007f2200000000410000000000000000) :=
(br 65
(k 7 20 0x244354b30fe618618a90c51ac3e895176498658d7132224398d514e4389f0d72ac35c5e95e2b41ae354a93342cccf04a8d7132558cf18a2d4d10a91a232c6b868922224dd02a49d30c6888914a1522986b8a7176478730a937413a5789317a3586899e126104618891ba569920ce6384f8d510e24c538cb1a233c33cc91ba6c8b9)
cert_40_72)

set_option maxHeartbeats 8000000 in
private theorem cert_40_74 : ClosedState 39 238 (0x8000000000000000008000000000, 0x400000000000000000007f2200000000400000000000000000) :=
(br 64
(k 7 25 0xfa64813a4d8bd152244258651866488f1761ec5298a2ac33c5a85795620c4d89911e688559421a22ecd70750ee22c448c50ab2445d8d732c344548c919e28ccd03247b1125b8cf18632c528a73642dc284c91ae294568a91b26e86e8a11a228c2f85199a2943445b9b22ecb10558b117630c448ce638b9)
cert_40_73)

set_option maxHeartbeats 8000000 in
private theorem cert_40_75 : ClosedState 39 238 (0x8000000000000000008000000000, 0x400000000000000000007f2000000000400000000000000000) :=
(br 105
(k 7 21 0x294618b71062b45e87b156344598dd19e1ba33c2f8a30ee2cc5b8cd1622ac6a9121ae2c43a87714e294618c90a333c6e9021623443b8b316e30c568891ba254a117215e32c558c31ae3745093618a2b46b88113e3743546e9662ac5c93212a20c4f89b1862043b8bf14e354314cf16e4986b8991862fc528dd1661ba224d51922e48f0dd18a14e6a8c919e2e487)
cert_40_74)

set_option maxHeartbeats 8000000 in
private theorem cert_40_76 : ClosedState 39 238 (0x8000000000000000008000000000, 0x400000000000000000007f0000000000400000000000000000) :=
(br 109
(k 8 23 0x3241b2334638bb17e6494a28c3d8b10fe3442cca90ab0a7176528b72841426a8cf18e294559320a914e2bc791922946c8ab1a234c518528c92848f06a8b73346c85095a1945d8c717e2ac2fcc9196448294bf1422bc5486b15a2c4658d10f62cc558d32741662649314e2843f85b8c9164578a918a3443444e8c51ec678cb18e4284e8d114215e284448a918631c9b14a1a25886891e32c16e3c95634c810c51862cc548d119e488518d91a23346a86a94e2ac5b90e06795a31c688bf176648cd186244518b311232c294811322ac698558a721c83)
cert_40_75)

set_option maxHeartbeats 8000000 in
private theorem cert_40 : ClosedState 39 238 (0x8000000000, 0x40000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
cert_40_1
(br 112
(k 8 26 0x4b95a2bc598ab16e1663d8530ad1962042c8991dc588b93043146889d14229c6199a19a19a4b8af19e4182dccd2a45a8538b31421d44987b10a2d432c5692e2e4589b217617a2c4508ee29c5486090a28c6d85b8bb2bc6c8d126c16e2c4508c30be6685b9820da304598a71f45685687b186408d90b732c5c8d123c3a4628b719216e284cd1b233c32c5b8c517e228578e90f629c2289119e2f46c9362b4548b31b62c45c9121b21bc628cf1522e4688b72541d225ccd1820571766095e2cc6c8b92343646686692e314688668b718a3d8b119e2e4870c30e624c5585d8970762d4570cd21c1966c99e304628628d919a448db1723247f05b95e2cc468770b22b4628b113a6e8d7)
(br 108
cert_40_5
(br 104
(k 7 21 0x142488830ba1a43e8cb1c6294748db17217e2845c8e71ae29c618e3334132304589461a46184a875186558b91ae38cc70608c315c3347f0d62144586094624438ca71b62bc588b926c2e4638af2a4136508bf12235c618ab1d232c639760af1526392614224c3b87d10e244538ab15235c618e31723547391a0b71722a44a98e6e8c9)
(br 102
(k 8 23 0xc30a31866f8e9182162528d51ae1b6284698a31521b634ca51d230436c548c31aa439661ae30c648a91263a4b70811621c4418bd1421dc468a516a39c6b92e2e42cc1ce60942142388e90a12042846b94a5d86f8bd1823a424c6d8a90e6598c90589be304748f60db2142c4932dc2ccc30c31d25d8b926c3a4598a10ea1d2408bb2fc1723398e1662dc3045990e24c34c619621865d89b18e2e4a70e917e34c24ca51722045d8d71ce6286f8e71ae1cc2fca116e23c2845b8c51ce234bb18e3545c9321323a42844c8e91ec34c748961dc398891461524d8810a12ec34c5d89b1021664499218e5a8c51724a8e3)
(br 100
(k 7 24 0xcf1662bc38cd516e14220c558b315e4b85b90a1665688b11e1422fc318750ca2f45a8ad16e17e3985690622c62826caf23c538b91d26f82bcc11be5d8e712a1521243c88b0ca204538730b62d439c21c408e725c468ab304618c505d0c22ec3b8b513630c5591e2bc6f9a61a61562bc7b10229c448b30da25c5c8cf1d26b825cb315616e4d85991e1222ac8b1aa39cdd)
(br 107
(k 8 23 0x7385e9320b334ccb1720bb1566f9420dd18a4c8951222e4748c328c5b84e8a11862cc5c94e1563a4618b31723746391a1622e47494a122284628b92bc2dc6187b18a2c4638a51ba2e48f0749561d25187f0c523c538b315a1a61ac611221a6588a11ba2e4890a11d22c4699361862f45589916e28c368af1ba32c850749321563147910228434c229663748b06e8ae3142286e8f626c468e70e91ce3146e912294509060bd3a4738cb0e7204448ab15e2b4508b925c678db)
(br 61
(k 8 23 0x4a9a62844289114a38c738102698bb2a47194625c6d86584a86d1b66997a1562cc488db12e2bc4d8a119e608678a11962a4b70e71b61c639c8d19e628304208950e22ac4c8cb31c284518ab34c1566998a2445b85e9b61a66790e1a615a518e319e2546285089519e38c871022ac34c830af244619ba1462dc718cb1b6214448a12fc304639621626a85f8509aa2bc628ab1a612a214528c718a32c5797a136354518af11a2dc638db18a34c8737c14a698cb1623044186f0d233c488971360a534c8d0ad30c32c5890e3742bcd517a748b9)
cert_40_11))))))))
(br 117
(br 113
cert_40_13
(br 112
cert_40_15
(br 103
cert_40_17
(br 101
(k 8 25 0x5a8568b11ae39c668b522c368bb08b0ea3c8599822e4186588991d22b45d87918239c810b51863a45b8d715a548d304f8dd102264748fe2e4338b517e5e839c668751ae30cb11021c45b89917a3a45a94e0e71ba2f43086b0fe29cd331c3743688116a1ac5d87b0de18e2ec9f0bb2dc334bf1862e460831cbd1722d461952508588bb0fa1643b88b1022cc538d92bc2b45a89906995a2d46a8a70da588bb15e2fc7485086b15a204dd0dd30422cd91724485e85e8971423547f19a2ec5b8c30c315a2dcb505d9aa2cc5a8e71625485b8b51ba478548b13a42dc5a9361a63044d8c316e1dc6694e1622ec2e8e91ce2d4c71724986e89f1d22e4598b50792f4548d92442ec5e85e92639c6984f8bd176549920548ea588c91760fa538c316a2f45c85e98e35cdf)
(br 77
(k 8 23 0x5e85b89714a2343e8d628c2dcbb0d131436c890748b33245d8d117e3c836cbd22c3446f8bd31c3147483297a18a4b85e9662fc638648c71be568dd2bc2945b8c91be608578850a915a498971820be5e8458fe2d431c893541d26a8689522243e822cbd16e6d86d92e1a236cab18e1d23544186f126224af29c214638db0fe6b822caf1b635cb108d1a23743e85915a2245885b99216e0382f9162d4d906086717e35c6890a2f43f85e94e19221c528bd14e498388c91325a8b10538d1214d917666818a6a8e913e2f88b0c52f4354c91b6698b9)
(br 108
(k 7 22 0x374618b31723444786694e0bd25c6e8a515a2dc6698a18a30c599aa1462dcbf0b11722ec598bf35c3143e88d32428c7488d11e1fc3b88712a2945b8ad13e29c29cc50b73542fcd708d32430c588ab17a27c6d8a114e2fc688619ba35c2fcc9172188cd22c488e7)
(br 107
(k 8 24 0x31cc52bc738a11662dc314638b9166488638c92044f88516236c7484189f17228c638531be2cc5891a0b71b61745f8df3047f0db2d42bc5288513e2345b8e916a2e46f8cd29c2ec6a8b916a1c43545a8c12cc4087f0ee14a2e4db2642ec3f8df16e1e4648408c62e45a8d51621b6638e90c71624f91e0ad16e2cc5c8c92bc739a615a3345d87f0f62fc4f8db1aa1b65087494a3245a8b925c15e39c558533143a8a70be1fc748a11a62d4478bf1b627c6a86495a3348b0608791b6368b10e21824a85714e1fc4f86691634c638648c537c87)
(br 102
(k 7 20 0x7510e294738c50519a21c4528b516e3146183993e182598b929c1862ccc13543f8bb0a50a51ac5d87f17a6d85c8d518a39c408bb2c42cc538c50c62dc7488114a2f43f8748a12d45d8b924c2cc588a70e226436cb517e3a43f8c5176448498bf14a1f4468bd17636cc9)
(br 100
(k 8 22 0xd12342eca30f615a354748a916e31c930c515234c748bb18e36c870d51ce4f83a8bb18a21c314931d23e8c10c510227c6d8d323c314890578d636c5d8d318e2a4529661a631434c871822142dc7498e1765992a0c539c5189313e2cc6d86291e2245d8e91a24b8b917e0d13a46d8569a62e44295616e2ac6d96a1aa13e2fcd117a37c15e518e7112628598fa14a2cc8d0c52d45c8a924439c6d8ab1d225c3148d1a60e92bc7d0e923c5b8a913e15e39cd10c52542dcb317e2e48b)
cert_40_25)))))))))
(br 116
(br 110
(k 8 27 0xe51b21864b8b70c316a2f43c8b727c2cc428b11924d8728b919235c609161ca2c4608729161363e85e0ca2f4428750ee1f4570b71962bc9d0b31621ae2c4528c5364728b71923f84c8b916e2f4628cb1b24985f8d71b230c24c628e51fc4f8b70b72748d0d917a2fc5986d28c25ce10e518a2944c89714618a4f8d91c2668156728cd2fc6b95207713e2f4c50cb15c728b315e16e3e8659262a4334bf0d935c5c91e1b22c4528b3126274648e518a334548e12543646086c9ae254588e515a448314e519a1fc3349312a2f46c8a919235c568b9186418608b1192274558a90bd394708548e52dc5c90205114a2cc648733946687290232c6b99e0e5304648628b31925b89f1ae3646584c88319626ccf1724386b8a315e25c328550fa6d8d5)
(br 109
(k 7 15 0x5f8b71ae31caf06b9825e86986991a1823e8c70c7314708bd0c72a49307f17e314324c71662e4708a92141ae638d32046585288f14e32c4d88d17a2e4d90bb13e26c6c86b93a2bc6986c8d3192468599aa2e47090e0fa324628bf14e26c5885289b28c678d30d518a438b317238483)
(br 108
(k 8 27 0xa527c5e8c50c723c3b82945f18e3e87b0e518e344629023042c4528e50ca3145586b97a1865a92a14a3045e86f156344628d32745c82f49d10227c2887d26c1ae4e85d0ea1b43e8950ca26c7284f8b72d45e8c726417a314a513630c588b90a535c8b0a51862ac4f8b90ab18234c5a8b92742d49918e4384d8b51663945c95a16239431c7293e2ac4d85289929c29c4d97a2e48308f1362544185994a39434c5a89b106438b93540d22c4689ae2ac728b318e05f35c5592a3146a8418b31564d8ad1722d46590a16e26c2dc6393e23c2d8bb16a6686a8ad17a23c5583893e15635c5d14a1ae4086387111635c4089b29c688e519a2e48d0bb1363045384d97a2d416a159ae14e4c835c2b18e6585a8c519a26cb702b394890b71a2304638950da30c3e86b8e527431c8d15a3146a8b924431431c9f13628c31ca71ca18a5b8529760b719ccd172498e7)
(br 107
(k 7 21 0x1ce1a2428588d116e4a8af0d327439c6390216a3445b89f1663f8344492f439c558c311a34439c7f17a07f3045a8c727c5c94e18e2cc234a728c528638b913a2543b8d1132354870c71862744f87f1a22048f0578d31245b93614625c4e8b11a62fc6a91209d304698951562642bcb514a2e45e8d520c31ccb04e87f2f40e8b319212e20ca707114469916172718578a70fe0ec2b8550822fc378c917230ccf)
(br 105
(k 8 24 0x6594e0d51bc1f8cd0cd2fc2f8b717249831ca71622dc3d8b91dc2dc528c50ee18e314b11fc19c398a71a21b46089516a17c3347f1c2418408e11962fc31cb719a2e45286a8cd1722b4750ad2ec3345d95206e3b91e1aa18e384668bb0ee4786f11a0d50347f0b13045c90e14a3545d8e11822e431cad162344970e719633439c8f14a558478a710219a7383c99626432c639622d4618e10b12b49f08115a29c478971aa1dc4c829c492545d8a90b11525b95e08f24c5b8ab0e72945885f15e3845a8628ab1621fc5a8e127c5c8c31aa5182fc9315e39c1c4830ee354438b933c314568811523345f8b513e1aa6786796230c5c93614a314358628da11e39c538fa14e4a85a8de27c3145895a334294658790ce27cbb18225c7086693635426c6a8a71826791218a0fe528b712e1ce5684b8d518a4485d8b723c29c4795614a678b919a458e5)
cert_40_33)))))
(br 115
(br 107
(k 7 21 0x334658708bb17a274990668f21764c8cb16a39822c3b899304c316617633ca308b14633c628b119635428c9f16a2ac5991217633c5e88b14230c558731663846890e1163143d8cd1c230c5191e0a5196608cd14e28c3849f19e3444288d17e0e1304950c519a478b31ba4183844f8d11466095e38c2cc5d89915a2d42cc538cd17617a4189f15e4485e899176334518fe19a344871c6698db)
(br 106
(k 8 33 0x2cc5d8db264628b919634c5386f8d31b64485d8c12942246d8b327434c6089f1f42647704f8be3d84e8d31522244f8fe176384598b905f1ec148510b31c2258dd2541b64c8b30d61123047d1621be708658e133c930c11a617e3f8770b91663d8698630de1c46e93a1522e4598e124c750d31b62c45c8e1166374b715a17e14e5d8b91523843d8cf16e374659221621be2dce10d236c418b31962a4698ad22c2ec608dd15a3145b8cf0931ba5889117e2e4af0b313e2bc5b8bf122384588c5172478699921be5082eca713e24c568b70a119236c7b12216e4583c8c92bc708b918a46837ca711e30414c6093e2bc498548d322c34cb30df2f47086988b15224c708c91ba284658fe1be678ad21c34c3f88711a2645687b0f2224478a1172324cd0d319a32c258a1122304304930c12bc34cb71723747092e0c51726f8cd2142fc418591322e4d1)
(br 105
(k 8 28 0xb915a2f4638e31761c62e431c5e8e3176608ad1524a85386b19a1ec718951821824f90233c1e43e8cd1921ec518571fc6583047d19a2b45e85e8c11fc5d8a50c1254830b719a29c5d8711961966085a8b328c2f4658c11f4718b92242f4538b937c2d4288ab19e2942d4950a3156688bb0a72a4568678d120c5c9260751c64a8cb13e334498648fe1a22346594e2a43345e9061963c8508c914e2d47194618e1ac528e317a448718bd14a558648d12cc142638a7156334548b5166568df172478294d10a7204678710ea2ac718569122ec5c95e1822a4558c918e33c498b930c1c627c1e982334618bb166344334a916a112578538d1234204cf1be2e4870b91926d828cbd0ea24c658a915a2cc2f4b51b62bc5c9321761942689911a1765e827cc1254598638a711a2ac498b32b45b87199e2bc6d8b91a24b84f8970be0f46584f91e1fc2ccbd0891262d45995a33c5d8df19a458e5)
(br 103
(k 7 23 0x17632c6686f1a22fc2f4378599621c4708bb2747181ca12c832b4a10df1964f8428b50c6334719021be5385a8cd17a2847192a0b1264508e318e2ec318d11c24b8658cd18e648648b11a238c5d8c72bc32c508ad1622f46494a2e4334648e10b61cc558bb14a38c638b924c162658a7192196598a115a3345d8b91c6438668c718618e508719562cc5d8cb1be518668df22c2ec428c511624c708df17238c89)
(br 102
(k 8 24 0xb70e62e4618e507525c518c732c1321cccb15a2846e8b914630c8f03591e204618639561fc4384c8b11ba4b8b91a22f85c8d10e5152558571be28c2647f20c0992c42b8d10d621cab1461463f87504c99628c8f16e37c7712a16227c3b86118a2e48d07f18e394bd06288d1e43486d0c32841e483152186344418cb1524b8a317253858829c490ce1ec568c132c5e8a316e2e49d0548ad1462dc3789f182374639960dd18e6586b2c42546388113e4188d0c10ca2344a9560d22344f895146184a7172498538cb18a264468608992846e8b118e2e4bb05e8b11425d8b922431c518b711227c4087b0c118e1ec9317a648e3)
(br 104
(k 7 27 0xc72fc708c91ca2a43b8b516e498528930d62bc7089123c2a4628a517e4c85b89111e2fc579660549ca2945f20c2d4a317a2e417e3a8bd14a31417e4889f1022945187731c7095616e2647286b1562f4648e12542bc5f8b910632c2bce517a28ca70e510629c394b315e2e4558e12c43045a8b3152394a10a114e394628bd1622e46e87b1c22bc5993a0b73948d0a314a2543188303d96e728a917a3848b05186f0fe27c4e9962f4628b9132438db)
(br 100
(k 7 21 0x29cc10c71ca478728e121c4f8b30f61ca458cb0608a51427288d10a31c730c711a38c8909f18e30c7088515251828c618e131c5396e2e4146538b71c21522cce518e2e4930a90e532c5987294e166228658de1825e8610e51c23e88d0bf2dc5c9223142dc518ad0ad24c5e8518e3166538c51962e45492e0a9186638e52bc394658a31725a8db)
cert_40_40)))))))
(br 114
(br 104
(k 8 26 0xc318e33c6b8a5162132294b30de2e4648af0ee3846f8588b515e384678df1525086f8c716e384598c912a3147b0c11722c4831aa1be2dc6a8a710e3244a8dd1c219c5c9761be3547089f16630c9d05389d1be35c588e1214508a51aa32408a509764682d4d514e2cc5b8c31922ec5c8cd22c1aa5d8af16a2cc6186e8d516a5b86e82d1c25884f8d53043744f8af1866382cc578c311a4886f0a217c6094e2e4930af1ae1ec35c4089d18a368a518e3046e8b923c2dc638a91662946a86796a1aa2946693a37c6483f86f13237c4d8b724c479961862dc50893172374d9)
(br 103
(k 8 23 0x792ac388772a46092a36c314588d51763045f8d71864d86d9960b52cc608c31b62ec990af1962fc5a8c31ae4185485495e4f86e8cd1621963b8589362ec2645894a35c9d0b519a176418dd1562a45f9421aa2b46088516e2844c8dd3642946a8711623646e8318c320c508ab1ae37c284558b718a6d86b8dd17e5d8cd22c2ac2fca10e635c2ccaf1ba1326c8c51aa4486b8c30de2d4418890cb28430caf0d7364364dd21c2243187b16e32c294668dd2640fa228ad1ba6c8628bf30c9706197e21c458b313226c398bb1562bc668668b51e4448df1ba1962846a9521966d9260549262944b9962fc628dd1022ec4a8c11b2284669920de2843a8d51ba324c7)
(br 101
cert_40_42
(br 100
(k 7 20 0xe311a1f4618dd3041ba5d8c337c1ba30cdf2bc2fc5d8e31863d8d50df1ba2a4388c523c27c6e8e11562cc6292a2e437c618ab274354b50a71761be4f88513a1a45a85d92a2cc37cc303994e30c7198e1825585995e0c3304cd1522e493061982354d90508dd17229c529be4582ec618e330497)
cert_40_53))))
(br 113
cert_40_58
(br 112
(br 63
(k 7 20 0x4e8d13345989f14e2246a85685515630ccb0cd1522c4448a71562cc6d8312fc25c5588505593a66875186186498db1622fccf0d919a36c688b10ae33c2849710e19e334498d114e204750ad30cd306f9422142a4cb0d319a2d4589261666186a93e5b8618bf1a62c45b8cb19e36cd706f8ea1625b8d11521e46b9760cf24c30c8513e2ec658ad1be608668ad13e3545586696e2a45a9ba0b521430cd9176182334588dd0f6364933145c8c9)
(br 64
(k 8 24 0x2ec508a90f62244e84e8bb1122345592e27c5a8a70a72dc32c509ae182334498b50bb2fc2986589d14e3184c8f23246198a0ea2845a85f1563345b8c525434c6b90e0b715a2746b8bd304910cd17a30c658d715229c850cb17614e34c3d89f18a568628cd12e2b8538fa1825b8d70ad2144a86990e678658c11462845a8bd19a6c8678bd17e2b4628870d92145b8d736c2b4668c917a28c4988f1422ac4a8b51ae15e5388d0be0cc35c7b0d70f636c6696e364df06d1ae36c4e87b0cd1ae4289510e1d4678c534434c608c519e2ac5a86696e6e8b9)
cert_40_68))
(br 111
(br 70
(k 7 18 0xa70d527c4a86a9a619217c8715a0be2245687710e3546187b36c5b8548810b636c5e99a2c41522ec588bf1ec6a8cd16a6884188112a29c5288935c324498db14227c538b114a2b46a9b21862646b8d512a224528d915a34c264b30d12c4dd06b8711062244c87b1622ec5f8ce638b9)
cert_40_76)
(k 0 0 0x0)))))))))

end Case39

namespace Case40
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 40 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 40 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 40 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 40 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 40 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem cert_41_0 : ClosedState 40 238 (0x440000000000000000010000000000, 0x20000000000000000000000040000000014000000000000000) :=
(br 69
(k 6 14 0xad12a186528364ab2444c86c942324708708d91322c4528ad142428638c32ec2fccb04c95a384d70b9126324b50a9186364cf)
(k 8 24 0x498bf1be3143847b1a21be558bd0c52dc6786f86f9261dc5b8bd15a1e4448bb15633cc31aa32c1b2558bb1862a4708b31a2528598c3172196344709122d42cc5d92e1be498a30d529c6c95e1922d42d4af1722cc51932065912558c516e33c2a4c314e4685f8ab1c26382f43445d9265685186d16a2f45993232c6f85c94233cd70b9142294478ab0cb2cc5b8618d11ae5786b9c2354648c516a4a86f8b916e19628caf1523243646592614232c7b0a5192678498af19633cc30e11821ec658ab14e5987098e0ad1a2498a119637cd721c284438c719e2ac658bf0cf0430e4118b117e344a516e19623c5288d14e31c648d90ba28caf0ad1966184c9be1a26b9061662b44a88913a2945a8b91ae2f46f8578b532c2cca71aa0d517222879162558658d71c22e45e8c930c30c7098e33c91))

set_option maxHeartbeats 8000000 in
private theorem cert_41_1 : ClosedState 40 238 (0x440000000000000000010000000000, 0x20000000000000000000000040000000004000000000000000) :=
(br 64
(k 6 18 0x384c90f221c548a31720f65586598619e35c508c523428c5c8c51ae324950d70c332c679161c22acc70ab18628c67899152284284cb16a448d50cb14a2346488f14e31c6b9a236430c648d51c2314bf)
cert_41_0)

set_option maxHeartbeats 8000000 in
private theorem cert_41_2 : ClosedState 40 238 (0x440000000000000000010000000000, 0x20000000000000000000000040000000000000000000000000) :=
(br 62
(k 7 22 0x5089d0ca2346789912225c294508d515a33c8b14e10a37c658a314e264770cb1722585c8d714e31c658e124c384659b2132284678c91aa146658d90a31c2364618822546f0c31c25b8678b71863242d8c71c21bc1a82b09619628cb314e4385d8a31c22dcc10ad0a1182468910ba2fc618c91be1924c9061321bc658a509618e4988918208727460906354d10cb1562e4c50a3196314bd)
cert_41_1)

set_option maxHeartbeats 8000000 in
private theorem cert_41_3 : ClosedState 40 238 (0x440000000000000000010000000000, 0x20000000000000000000000000000000000000000000000000) :=
(br 102
(k 4 11 0x830e21c23447b0e62fc638d71122646a8a1)
cert_41_2)

set_option maxHeartbeats 8000000 in
private theorem cert_41_4 : ClosedState 40 238 (0x401000000000000000010000000000, 0x200000000000000000000d0040000000500000000000000000) :=
(br 72
(k 5 12 0xb912e1a46a87d1921d2538ad0ad1aa508dd07d142698cf)
(k 8 27 0x2ac9b192428648c10e23748b0851b40ab22c4d972324608bd1d231c5a8bb1ba3c86e8c71d22ec608b71923e85d8ab1662d46e94a0ea1c4378c910a374678b51fc3744d8a51d22f4810e9176214548ad16a1d24d8b30e916631ca51921926f85596e498608bf15617e3a4b905b95a354c90d519e2e45f8fa0c2304398b51be2e45594a374a10b314229c5a8ab0e62dc6a8e90bb16a2ac6e94a4c8558bb0f21f45a8dd23c2b46088f14a2d44d8971423a424c4d8771d25b86e94616e26c3f8a31d22cca70c112e6385f8b937c2e45a9564386e8b117a21c428a516e2b4509a20b32b41fc218971be328d51621745a8a316e2ac528d11ba4e8558811463545b8c115a33c2fc9911e16a4e84e8fa1324599619e2ec5287d16226c16a2c4e924c5f855942374d309d1522c4698e91423443b85d87d1822cc6994a1962ec6886517e2ac639360c728c749ba1ba2c4bd0e937c83))

set_option maxHeartbeats 8000000 in
private theorem cert_41_5 : ClosedState 40 238 (0x401000000000000000010000000000, 0x200000000000000000000d0040000000100000000000000000) :=
(br 70
(k 6 15 0xcf142304418a31be15a28c871560f23045d9320f2304b51d20e926c5589912220c5183c8fe2ec6f9960a121c5c89314a3749d0c11062646e8bf34c32cd5)
cert_41_4)

set_option maxHeartbeats 8000000 in
private theorem cert_41_6 : ClosedState 40 238 (0x401000000000000000010000000000, 0x200000000000000000000d0040000000000000000000000000) :=
(br 68
(k 6 23 0x12637c688c70d21cc3e8dd1d22a44e8b717a2943745f89d20c568558a51d22b4638dd2442d4d304916e4c85b9421a62e4cf0e935413a508a716a2f4358ad0d2374c9)
cert_41_5)

set_option maxHeartbeats 8000000 in
private theorem cert_41_7 : ClosedState 40 238 (0x401000000000000000010000000000, 0x200000000000000000000d0000000000000000000000000000) :=
(br 102
(k 4 12 0x2dc5c8b10d62fc0ca5b8bf20c598a9142274538bb)
cert_41_6)

set_option maxHeartbeats 8000000 in
private theorem cert_41_8 : ClosedState 40 238 (0x401000000000000000010000000000, 0x20000000000000000000050000000000000000000000000000) :=
(br 115
(k 0 0 0x0)
cert_41_7)

set_option maxHeartbeats 8000000 in
private theorem cert_41_9 : ClosedState 40 238 (0x400000000000000000010000000000, 0x20000000000000000000059d70000001595000000000000000) :=
(br 74
(k 5 12 0xc72b4528af0af2f4508568bd1ba748b90588bd374738ad17233c558db2d4628b7)
(k 8 25 0xb7182374b10429a62f45c8dd3a42ecc50e90e924c2b8c51ba5287485e8d6176508691ce14a679521822dc618b90930da314e91521782d4284cf172314638dd3a43585487b12606c3b8e21e823c508da16239c50952314314851640a534c679d22dc6085b8b930c6702d4629a631ce9172374750698c72c46e833cd318231c558b91ba748678dd2943a45586b1c630c5c8dd1d4410156159a631c9b18a33c2a4730e916e1d4c31722e80ee1cc629a631ce92fc2f418e3749b17623c498b72a4588a718218e5c9461762fc4b86094222c5a89318a1ba528b72b4304b30b10629d2698bb07498e56834cbd28c2dc518e93040cf3a42388f34ca520c142748e31ba28c738a51725783a4d30b13044d8af0508af304a51726d86d8bb18e30c5e8b1146172548bf0be2d4558589ba19e2fc6e94a2bc6993a02f97631c599820c7374699462dc17c5c9b62b439c5d95e0e636c678bb15e18c598dd3a499))

set_option maxHeartbeats 8000000 in
private theorem cert_41_10 : ClosedState 40 238 (0x400000000000000000010000000000, 0x20000000000000000000059d70000000595000000000000000) :=
(br 72
(k 6 14 0x2e42f44d8e714e2e4db12a16a568328771622b4558b918e748b70c730c2ac588e91c630c699ba1823a4538b116e2cc5c8ad1ce628cf)
cert_41_9)

set_option maxHeartbeats 8000000 in
private theorem cert_41_11 : ClosedState 40 238 (0x400000000000000000010000000000, 0x20000000000000000000059d70000000195000000000000000) :=
(br 70
(k 6 17 0x15a16a2946386d95e26c589822ac33c499460cf304568c52dc34c518b12a434c608b137404228c2a88a1a6318af0631a4488c50b91c4558314559a6528b316e374e906e8e931cc3)
cert_41_10)

set_option maxHeartbeats 8000000 in
private theorem cert_41_12 : ClosedState 40 238 (0x400000000000000000010000000000, 0x20000000000000000000059d70000000095000000000000000) :=
(br 68
(k 5 11 0x698c718618e588b9166518ad03988f156314528cf34c6e9d21ba5b8db)
cert_41_11)

set_option maxHeartbeats 8000000 in
private theorem cert_41_13 : ClosedState 40 238 (0x400000000000000000010000000000, 0x20000000000000000000059d50000000095000000000000000) :=
(br 101
(k 7 24 0x39c3d8c51a623c418a31662bc990ea17255839c990ea33c710cf17e3a43a8ab12a508328951723a43b8bf0c126ca516e19e3a4bd0b518a2ec1d25a916184678e31062f45192610639c5f8b512a28cad05698e18a608b723414a3145e9d22fc5c8e70bd1362dc911462b48918615a2e46785f14230c5e8af1a64e8db)
cert_41_12)

set_option maxHeartbeats 8000000 in
private theorem cert_41_14 : ClosedState 40 238 (0x400000000000000000010000000000, 0x20000000000000000000059950000000095000000000000000) :=
(br 106
(k 4 8 0x6d8b30c315a26c658c131c73895)
cert_41_13)

set_option maxHeartbeats 8000000 in
private theorem cert_41_15 : ClosedState 40 238 (0x400000000000000000010000000000, 0x20000000000000000000051950000000095000000000000000) :=
(br 111
(k 7 23 0x30c3d8bb2845c8a30b51b63548d0ea0bd34c2cc672442c4b70670d31645e8af2242fc5c8699622dca50bb15e5486a8af13636c112578bf2ac5b8a525419cc70730f6254558db0558b71ec9109128c9d0618db17e3389d16a568284ab15e36c5693215e1b65a8e31462f4568c315249855857976194518750c536c2e4338a51b62ac3a92a34c8f0c31722bc4d8db06d8ad30c5d9420d52849119634c8b1d212a28c388bb17e36c2f44d95a3a483)
cert_41_14)

set_option maxHeartbeats 8000000 in
private theorem cert_41_16 : ClosedState 40 238 (0x400000000000000000010000000000, 0x20000000000000000000051950000000015000000000000000) :=
(br 67
(k 7 16 0xd52bc5b88314a39c33c2c8830de2947399618a5686a9362c43a4dd04916e29c4d8a916a374518b123c13630cad14a1c44c81a4e319e5c83a44899633cb517e37428c7492e2ac5898e19613a2ac6a94224c2849715e36c5b8c50b92b4749be1aa3744d8ad10632cb3)
cert_41_15)

set_option maxHeartbeats 8000000 in
private theorem cert_41_17 : ClosedState 40 238 (0x400000000000000000010000000000, 0x20000000000000000000051950000000005000000000000000) :=
(br 64
(k 7 18 0x5f9aa1aa488638d52641426f99615a2945f8d51861ac890599be628314df36c31ce719e1461d45f8cf1b66982b8db0cb26c2e44b85718a26c911ce2b4bd0cf1762b438c5191a34c6f8658d339cc104b8a534c6089112a264568b31b62e4638579aa32c5e8c53a434c34c259823a4dd)
cert_41_16)

set_option maxHeartbeats 8000000 in
private theorem cert_41_18 : ClosedState 40 238 (0x400000000000000000010000000000, 0x20000000000000000000051950000000001000000000000000) :=
(br 62
(k 8 19 0xad1ba264558d50678ad284638cb14629441825cb915e2945191a1666e8659ce6086e97614231c5f8771462bc528db09132c498b71766f82846a89111e36c5b8a311a6f87397626c608dd2c41ce608df0de1be418b11c62ac5f8dd3142ac508dd17e2342fca50c51c44786e891264638a312a37c36c6296239cd30cf15632c578411b6146468bb1362b431c6d9621a6448c31aa2dc6e9d218226c36c8112e2ac6588915a2841b6228609ce1ac910c72c4618b90dd3a4bd)
cert_41_17)

set_option maxHeartbeats 8000000 in
private theorem cert_41_19 : ClosedState 40 238 (0x400000000000000000010000000000, 0x20000000000000000000051950000000000000000000000000) :=
(br 60
(k 7 21 0x1d25a8c51b62c44c8c312a37417e748a30fa374619262f430c8f1ce1ce19c5e8a532cd30cf10e25c5889b0e23a46d85789b1d233c3f91a374c10cb1ce36cb90db3542ac6d8bf0e324c6186d8ea13617c8518a3542e45a8c51aa478658c51aa2bc8704a8a51a636c6288f17c3a8658c3124718d51fc2c44c8db15a294698cb22c749be0db1ba578b117a18a6f8e91965b8c7)
cert_41_18)

set_option maxHeartbeats 8000000 in
private theorem cert_41_20 : ClosedState 40 238 (0x220000000000000000010000000000, 0x20000000000000000000400000000000008000000000000000) :=
(br 64
(k 6 23 0x1925b8b315633c5185b8ad1e44a86b94e16e29c2705696e29c5a8ab19e2386c8c915a35c2f0b71822b4558304cf24c6989e1ae2646491e1ae2545a8ee19e4f8bf0b731c5d8cb0c72bc618df)
(k 8 22 0x2c44486096a2fc6f86c8c118e37cad0b518a5e86f8cf17e1166b8791123845393a1b23144b8c717237c538fa10e314638c93442c45e8c70de1ae4e8d912e5784e8b50b22e45b8d70b72b45393234c15e2c8d714e1944c8e117e17e5e8438c51d42bc608a316a384ad1662a4314bb0a7344950ad16e15a648970678f2518649ae2646384b863156578679a62cc6190a18229c578c71ae12a2e4df0951c2314ad0cf18a688d920c17e28c4995a16e4a86f8ea1dc538af09514e3e8d91a623ccb09d17a2545789716e15a558df0c91165c8c309529c37cbb09514e688b327c35c5b8bf1c230c35c3b8bd2e4254c916a2a4638d319e48831c6789513e5e85e8c11623845595e0f231c4b8630ea27c6b90a17a688d90b732c8d))

set_option maxHeartbeats 8000000 in
private theorem cert_41_21 : ClosedState 40 238 (0x220000000000000000010000000000, 0x20000000000000000000400000000000000000000000000000) :=
(br 63
(k 4 7 0x1be2745f8d918a18a5e8c9)
cert_41_20)

set_option maxHeartbeats 8000000 in
private theorem cert_41_22 : ClosedState 40 238 (0x210000000000000000010000000000, 0x20000000000000000000420000000000420000000000000000) :=
(br 71
(k 4 8 0x578dd0bb17c5b88b1a61aa538d9)
(k 8 23 0x3685797a364354658dd1462e45b94e1723147b0b50c61b46f8b71b2498628c317a1ec648a31662ec498ee15a2ec438cb17e244558b92a42a44986516e2c4568c305393a1e44389b1f49f06a8c513a5985f8a71b25485f8ad27c18a2b4b70ea2c86a8ad1b23147719a1526e9120f23044988913a1ba2b46a93e1262f44f95e1266f9021761c43e85d0da2043a89f15213c518b109f3045c8df17e3247f04d99a2ec6584e8ea196304558f21be4f8b917e6782dc6699628c628658c117a224931622946f8538df1ba2fca915a33c29c498cf17e28c6f8dd2ac1fc519724a85e8cb12619c5986f8b21262c45f93e2b437cc90ab1ba2e4538b11664e85f8ad1622e4649121be2c45f8c91fc29c6f8d51ba4083049513e2c46f99e19e6c85688716e37caf19a4586c8bd13e18a568a317e18a6185e99a1aa2dc790ad2ec2dc6c8c32bc970bd1621ec4d87d0e21ba448c317e33cd3))

set_option maxHeartbeats 8000000 in
private theorem cert_41_23 : ClosedState 40 238 (0x210000000000000000010000000000, 0x20000000000000000000420000000000020000000000000000) :=
(br 70
(k 5 15 0x13e3548112a3344d8a51ba18a3747f0dd23c6f86c8ad12a2f45d9961625c85c89533c33cd3)
cert_41_22)

set_option maxHeartbeats 8000000 in
private theorem cert_41_24 : ClosedState 40 238 (0x210000000000000000010000000000, 0x20000000000000000000420000000000000000000000000000) :=
(br 65
(k 6 20 0x1be304658a9146162498678f62cc558870df25c478a713e34c3145992a18a568588a718a6e86298614e33ccd)
cert_41_23)

set_option maxHeartbeats 8000000 in
private theorem cert_41_25 : ClosedState 40 238 (0x200080000000000000010000000000, 0x20000000000000000000430200000000000000000000000000) :=
(br 101
(k 6 15 0x548a71361dc438bb1ae39c22c498872d42d45f9463641824a8bf15229c6c8870d920c3c8bb2742e45e8e716a4c83d89b1d25b8c3)
(k 8 27 0xda2c43048d18a18a4083388109b234418bb0a51e45c8c50e91a24b97a1d2304468811121ec5d8d717e1fc688ee30c6c82f4670d91623c8c10e91a2468771722d46193239c30c4d8bb37c37c468b11722d4628c317635c3f95204b8752e46d8a32f46c8294bd1b22c4a71ae2fc5a8e719a4582149913625c5a8c50ee29cab04b8a33a45f8630fe39c6f853916224418d718a1d25885f8e712e5a87497217e558a90791525d92a0bd3046f8d92741dc558c50f628c34817c8526c4c8970d63a4b706897a214304588d729c668951020bd3a47d16a17a518db186364558e71be4f814a5e88113e25ce91ce314294830e91a46b827c4d9d25c8bb15636426c7496e30c9301cc5b86912a1944f90a24cc111230c5d8d90c116e4e84e8d91ae548d116a2c4738df21c1be2dc738c51262ac688ce0df1b626cb916a2c4538e922cc7))

set_option maxHeartbeats 8000000 in
private theorem cert_41_26 : ClosedState 40 238 (0x200000000000000000010000000000, 0x20000000000000000000430ee80000c5546000000000000000) :=
(br 60
(k 7 16 0xd91b628c5b95a29c364c50771022b45486917e364314528af0c4dd0a51621b2314ad15228c470e918a29c268b30db1622b46c86f3745f8c21b630c2b4b11525c86e8c31922fcd10588db14a578529266f8688991821a4538d916214e314dd0a52fcbd0c917e204598bd0bf1363a8a709317a29c611a22ece7)
(k 8 20 0xbf1b60b919c608a718a2cc3a4389761b65a8b70dd16e364af0bf1b66f94a0dd1d230c5288f1d4439621a2364418db1ba18a3645c8b718237ca50d92fc3146f9625682dc688c51be609520df1a25e814a518730ee339b21ba5b85e8771622dc6c86c97e3745495a1b25a9320a51142f8931521c42ac5f8ad16e17a3a46e8da264498b336426c5e87f10621c4b84d94e2fcdb0bd37c8b0d10df24c314870ee22c3148f0b12fc3446f9521763445a9321b25b9920db1762f4a51620db1245b8bb26459830cc12a436c5795a19236c388931522cc539167385f8628ad0e6364d10d117e2ec608a911623cc90c917a2ac618e937c344568b717e5a8528bf1763646489716e6d8498b71be3146c8c310622c3f8db374344628ad1be30c2f4db39c81))

set_option maxHeartbeats 8000000 in
private theorem cert_41_27 : ClosedState 40 238 (0x200000000000000000010000000000, 0x20000000000000000000430ea80000c5546000000000000000) :=
(br 102
(k 5 12 0x5b9321fc5c8b53642acbd12e18a344e71761ce5885b8b312e28ca7)
cert_41_26)

set_option maxHeartbeats 8000000 in
private theorem cert_41_28 : ClosedState 40 238 (0x200000000000000000010000000000, 0x20000000000000000000430ea80000c1546000000000000000) :=
(br 74
(k 7 19 0x518dd0ee184528cd1660e72f45d8c90ee4c86e94e1462b428ca70d221c1565e8e72bcd10a70e925c36caf1762cc550db15a0923743c8c91d2688748a31a4350c11760d4a90c92dc344748dd37c344648ad1ba37c5f8db2d43a46f86315224c5b8c90ba2d4598cd3142b4738df1d22a437cc51922d4b10af1ce2dc548df18a2c4b9)
cert_41_27)

set_option maxHeartbeats 8000000 in
private theorem cert_41_29 : ClosedState 40 238 (0x200000000000000000010000000000, 0x20000000000000000000430aa80000c1546000000000000000) :=
(br 106
(k 7 21 0x264628438772545b84c9020c237c6087716e204648d917a2647f0b30e2254748c316e344970872a41dc5494e0af2544c87f1525586286c8991823b8b126c2c4748d118a2945684c8ee2a48f0b31b22ac3a89b0ee2b46185289525c388588bb23c36481152238618b119a458548991be1dc408ad1cc364b5)
cert_41_28)

set_option maxHeartbeats 8000000 in
private theorem cert_41_30 : ClosedState 40 238 (0x200000000000000000010000000000, 0x20000000000000000000430aa8000081546000000000000000) :=
(br 78
(k 7 17 0x1ba1b65a8bd1ce0a52fc6d9be0d136c5f8c22e4628344df16e3140d8b91e46a86e8d11aa2a45c92a1ce2e44986c9561b65f95a1ce37c238bd12a2d46a9620c317c3a8b71ba2c4598db0d11b65e8d92bc30c5585e9a22fc628db1ba5d85f86295e2545c85696e2d42fc56956648174d917a30429c4a9aa1a42ec619ce16e5c843962324cd)
cert_41_29)

set_option maxHeartbeats 8000000 in
private theorem cert_41_31 : ClosedState 40 238 (0x200000000000000000010000000000, 0x20000000000000000000430aa8000001546000000000000000) :=
(br 79
(k 7 19 0x2d4589d21ce334438b11b61ce4a87717a2e4c118619a36c688c328c304a90bf17a2a4618b12b439c6e8d9186578618791522b42e8e91725b8668b115236c2f4711766486c89b0fe2ec738b30bb23c588619ba2543a4a70e7324d50db0ad324324a91d2344df)
cert_41_30)

set_option maxHeartbeats 8000000 in
private theorem cert_41_32 : ClosedState 40 238 (0x200000000000000000010000000000, 0x20000000000000000000430aa8000000546000000000000000) :=
(br 72
(k 7 16 0x3c9b224c5789513a1b63345f89b2b419a7496e37c1d237cdd19a0f2274308ad3645c98a2a45a8578d91362a44c8630de36c6689f2f43147488f15e3645f9920bd36c5c8cd0db2ac578a716e324549ce1ce3244a8df16e27c264a71523a42a45e956364d5)
cert_41_31)

set_option maxHeartbeats 8000000 in
private theorem cert_41_33 : ClosedState 40 238 (0x200000000000000000010000000000, 0x20000000000000000000430aa8000000146000000000000000) :=
(br 70
(k 7 19 0xdd14620c6686889d1aa2ec9f0c61aa2ec7f09237c374a912e5e86d8e90e912226c418c227c598a51821fc5b89d1562e4af0a71763446d8a518623c4b8b51aa6c86c8af14e0fc5a8e91665882acd915e1a4354590e91c45c8631a22f43646e92220c3746692a30417a364d51a2568b116a6281cc3188f15a6a8b91862c45a8c50a71062c46299a344e7)
cert_41_32)

set_option maxHeartbeats 8000000 in
private theorem cert_41_34 : ClosedState 40 238 (0x200000000000000000010000000000, 0x20000000000000000000430aa8000000046000000000000000) :=
(br 68
(k 7 20 0x6f98a30c6a84a89916a28c538b21762e4598c324414e6a8c327c1b26a8bb18637cad02bc8112a628e71722cc2cc9f32415626cc516639c358a917628c538c30d91ce254d51e43544c88d1522b45a8a717630cb10bb19225c4d8a31861724f82b4b72045999a16e29c5c85f11a2544d8cd36c364468af15229c5d86c8af2b44f8b11b674836cd92fc09f324df1322946d8cd17e3a46c8e71aa688588b71362a4538cd1b22fc6d8df1a2354dd)
cert_41_33)

set_option maxHeartbeats 8000000 in
private theorem cert_41_35 : ClosedState 40 238 (0x101000000000000000010000000000, 0x20000000000000000000686040000000000000000000000000) :=
(br 80
(k 5 14 0xd11722d42d4b70b729c448870811622ec4491e1fc468c70c7354568e5)
(k 8 22 0x1e45885585a91e26c7f1820b119c971721a232c4d8478da2c4608b91f4344518c1136314810a514e26c408d717649824c3f8c50fa2f8528ab166248750751b47290a18a2ac618a50c5204294b11a23942d4cb2342e44d8d70d72343947d09a1b4234588b317435c5c996458ad014a078da5a8c312e2ac5c8618b5234498ad21c2f43689714e26c6b8b915a548698b30a523c2d45c93e136408698b11361943788d22c34c628fe186438e5354304628ab1722b4c709f1aa2cc2d4ad13616e3e88d156394639320b71562ec5a97a34c354528c527c2dc770658921d48d08d0b711e618971ae2e85b89b17632c2946587e13c378fa31c5691217a3942f48f0851ca268c718a19418a528e517a3f86b8b9162194638e518a3686889f0822c47d04f94a4389b20c18c3946293e13e3c8b30c523c15625ca518e3f86b83f1ca13c8d15a35491))

set_option maxHeartbeats 8000000 in
private theorem cert_41_36 : ClosedState 40 238 (0x101000000000000000010000000000, 0x20000000000000000000686000000000000000000000000000) :=
(br 102
(k 5 14 0x2946386915a2244686b06b1563145a87327c32c5a88d1fc6a831c7924450859889152688bb)
cert_41_35)

set_option maxHeartbeats 8000000 in
private theorem cert_41_37 : ClosedState 40 238 (0x101000000000000000010000000000, 0x20000000000000000000606000000000000000000000000000) :=
(br 115
(k 0 0 0x0)
cert_41_36)

set_option maxHeartbeats 8000000 in
private theorem cert_41_38 : ClosedState 40 238 (0x100000000000000000010000000000, 0x200000000000000000006078a00001b0174000000000000000) :=
(br 105
(k 6 14 0x182538bb18e334e702f87b172278c10fe38429c3787f1c2368bf24c3544b8930be29c5d87b1c257831ca71a218e17c5b9261d45d8bf23c2ec3f8cd162458e5)
(k 8 21 0xa7304728b10b12d43044b8e11622ac6195215231c6185d8c31c2478871e414e5d8c31622fc598c529430472823ce731c4392a0c32f4a30739922fc6285f98e498708bb186254254a30c11aa30c970c11c2548718e118a5882f8e31c23245e956578648ab0c22c4578c31c25b85f8a706315e1b4c907295e6187298a0c515e609c20ab2bc739aa48839c318e1176648b70ad30c2d43b8e7182186568e131c16629caf1ce6a9160e131c5d8c30e12545f8bd14a16a254529ca18e6a8c91fc21c57858895354488b90d539c1862bc5517618cc90599222a451897172708f60b123c348ab14e244568c11722fc39435891314598bd18615630c488a517239cd507112a174528b93848d0e516a2ec708c514a1765185e8c50bb2543d8fe2442fc5e87b1823845291a38ccd0618bb2546a88f1ca1ca498668bf0f630439cab2343046695a38cd1))

set_option maxHeartbeats 8000000 in
private theorem cert_41_39 : ClosedState 40 238 (0x100000000000000000010000000000, 0x200000000000000000006078a00001b0074000000000000000) :=
(br 68
(k 7 17 0x2b4c91c62dc588ab2bc14a25ce52f431ce70619ca14e354c70e516a3243c8e218c4d0e518e29c628ab1ce1ca39c5d8c22dc5d0619ca0ba638610f6468518b30f62bc5d99a0b7334e107297a5f839ccd1ca688354e70e72bc6286a99a394d3)
cert_41_38)

set_option maxHeartbeats 8000000 in
private theorem cert_41_40 : ClosedState 40 238 (0x100000000000000000010000000000, 0x200000000000000000006078a00001b0034000000000000000) :=
(br 66
(k 7 17 0x384538c53041e4488a51aa344539ca0a72b44b8e131c12a578e512e2cc648d11fc29c588e31c23142bc208d11ca2943849112e5689a16629c718911c225c3247098e30c6d0629821562443c9ca18a29c7098e2e838c6a9ca1222acc71c24682bc530ba0ec5388d1a2354599ce1c2176384608de1623845d126294bf0bf18a394468d11ce38ccd0ab18239c688a51122c44b8bf116394d3)
cert_41_39)

set_option maxHeartbeats 8000000 in
private theorem cert_41_41 : ClosedState 40 238 (0x100000000000000000010000000000, 0x200000000000000000006078a00001b0014000000000000000) :=
(br 65
(k 7 19 0x728548b12fc5c8588891222cc558b9174528729921622fc618da19238c9505390a24c738630c71c64589715256838ce512a1ce314c115a2ccaf0e51ce2fcd10af19218c688e71ec24c648a51467087097a15e39c638bd1c238c38c5e8fe6684289314e2bc738e51c2334d3)
cert_41_40)

set_option maxHeartbeats 8000000 in
private theorem cert_41_42 : ClosedState 40 238 (0x100000000000000000010000000000, 0x200000000000000000006078a00001b0004000000000000000) :=
(br 64
(k 8 21 0x5e8628b315a2545288f384538568c532431c2b4af126228668b318a3d8d10bf0c32f44885d95e294689ca1ca18c6687098e468708b30c918a31c6117e0c92bc4507e344318668c91762a9120e52f45785791a0fc4996e0ad2bc314638c92143848d17e344e30e314e1fc308af0b718a29c5d1a215e29c8d0af22418a578bf384599ce1ce25c518a712631cb90cd1ca38c5f87518612e638890c3234628d11c26a8334af0d11b429c8d10a2fc49873972394d3)
cert_41_41)

set_option maxHeartbeats 8000000 in
private theorem cert_41_43 : ClosedState 40 238 (0x100000000000000000010000000000, 0x200000000000000000006078a00001b0000000000000000000) :=
(br 62
(k 8 22 0x38c24c738d51c63f83144a9a6304568c21b42ac5f86f15a294498a721431c6a946146354638f218224c5b8bf14a2b4970699ce28c810c122c1c6588a70e71ec5688b0c52045195e1c211e3047091a1bc1c2468f61c623cb10ea2946a96a2f42bc5899218239c578698e12045f8c72ec214588a517e30c708bb0d3176738bd19244831cc318a244498b50c322c22c648c51fc31c388d514a24c8d0c918e3545a8c511a4486288d2042f4b70b918a2b4529067283f8e518e384628e33342fc5588f16a2ec668d51ca38cd1)
cert_41_42)

set_option maxHeartbeats 8000000 in
private theorem cert_41_44 : ClosedState 40 238 (0x100000000000000000010000000000, 0x200000000000000000006078800001b0000000000000000000) :=
(br 101
(k 7 19 0xbd1ca1f4668c508f1c62e43345c8c514e63863234134688e311e328698bd0753943c8bb294438668e11ce3145c9660ba2cc708bb1c629c4395e0b71ce6687f01e1f45c83348d31c7089110e156578bb25414a2cc688bd394c30548a50f21f44a8bd10e3445d9ca09a1743a88314e3945f98e3842bcd32241a22cc5e871186729920d21f4738cd0cd1ca528b90529ca334b30b918e4a84a95e5a830ce51a638c106728d32a45c8c715e3348b)
cert_41_43)

set_option maxHeartbeats 8000000 in
private theorem cert_41_45 : ClosedState 40 238 (0x80200000000000000010000000000, 0x20000000000000000000700800000000000000000000000000) :=
(br 99
(k 5 18 0x344304418c31562bc54893112204950f62d46d88d13632c678e5)
(k 8 26 0xcb1c61063045a8b319238c950558af36c608e316a478718c91b61847d0ea2a42a4668bd22c0ab2f45d92a38c5c8b315e1965488f2240ac3c881156538648af1021ec4c8ab1aa2f429c558e3166304bb0691c62cc5b9121ac2f4db2442545484797a2d4648b92940bb354bd1c617a4585c8c336c1766a8b52cc539361921843a8cd14e294548c118632c850c91b61825388b1522f4174609764b8608cb14e204528b71922bc718b31b637c5a93e0b72f43088f1c62d42b8db0e32e4408a519208a26c750c12a44483342b29c5994205c9be354891c62846499e16e2bc538b316a2a43045a90a0fe528658830e24484487b0ae1fca13443045d8af17237c38c8f0fa294358a715633c418359a236c931ca1b625c5789f10623c3a8b312633c7189114e16623c6f8cf0e25c8a10b929417629cd52a42ac3687b1c66682e4528a71665b9a23948d))

set_option maxHeartbeats 8000000 in
private theorem cert_41_46 : ClosedState 40 238 (0x80000000000000000010000000000, 0x20000000000000000000700fc00001f81dc000000000000000) :=
(br 111
(k 6 11 0x1763b8af18a1c22c48f18e1c25b85288f18e3a8598e10f62946591636c2ac6d8c51622f45b8a50a515a2a49317237491)
(k 8 20 0xbd15a2c46186587512a30c588e131c8f02fcc1394588c50c31c62c4c70a9374930bf12a2f46e9760b11ba248751c62ecab0628618e123c5a8b90d6324c10e31c25695e0c923c358af1ba2f4628478e1394558bb29c18e24c728a930c5585f8af18e71830cc11945d82ec5e982374e10e518e2ec7185294e2b470996458718a71ca18e3749318618e30c6495e2e4398638dd17a2b4750c7294b70658c915e2ec5c8b714e2c46e8bf394b308f1522942385906b0c623c49072996304578ca2cc15a658e1166628588a72ac29c7289315a2ccb70e51965c831ce31c25e8384c118e374bb24432c618b11c20c72b4578bd17648832cc738c32cdd16e2e48d0e5182374478c711a0c51661d44686e1520e86b1762a8608c51cc578304c71a411e7288311a7086387311e18e314a917a384608549ba4884a8b517a384304598c31ba2bce50d6648579723d8488628b915e30ce51c62ecdb))

set_option maxHeartbeats 8000000 in
private theorem cert_41_47 : ClosedState 40 238 (0x80000000000000000010000000000, 0x20000000000000000000700fc00001f01dc000000000000000) :=
(br 75
(k 6 13 0x578a718a2dc5e85e962134358608c31562c45c8b73945d84a8e11562ec5698e1926d8628771061c45489318e384df)
cert_41_46)

set_option maxHeartbeats 8000000 in
private theorem cert_41_48 : ClosedState 40 238 (0x80000000000000000010000000000, 0x20000000000000000000700fc00001f015c000000000000000) :=
(br 67
(k 6 17 0x3041244587117e2345c9961622a4bb1661523043a98638432c618c515255831cad0f6384970a719624c4b8bb16222c5f865122234314b91c27185c8cb182324718e13746d86d8b91c232cdf)
cert_41_47)

set_option maxHeartbeats 8000000 in
private theorem cert_41_49 : ClosedState 40 238 (0x80000000000000000010000000000, 0x20000000000000000000700fc00001f0154000000000000000) :=
(br 63
(k 6 14 0x6086097e1be2d4951721626d8558f618e6e8a70751ba2ec438a717236ccb0c3162294438dd38430c5e89118e2d4658dd0da1865296e0c72545d8b90f636c5395e083304658a70912e45e8ab16e718c9)
cert_41_48)

set_option maxHeartbeats 8000000 in
private theorem cert_41_50 : ClosedState 40 238 (0x80000000000000000010000000000, 0x20000000000000000000700fc00001e0154000000000000000) :=
(br 76
(k 5 11 0x1222a4418c904986f11e36c490db2dce51561c636cbb0e51562ecaf0ab18636cdf)
cert_41_49)

set_option maxHeartbeats 8000000 in
private theorem cert_41_51 : ClosedState 40 238 (0x80000000000000000010000000000, 0x20000000000000000000700fc00001a0154000000000000000) :=
(br 78
(k 7 16 0x2fc6389112a7198218e3946d8972b431cdf0c10f230c4c8db0992a45c85c8ea65832cc11ca37ce10e11c65786285d1b62fc4a8bb0c332c379661662bc638991c238cdd0639c62cc2e4cb2dc3046e8b315a2dc5c8c515e53821c468c3172658dd1622f46d8b70cb29c7086398a37ca5)
cert_41_50)

set_option maxHeartbeats 8000000 in
private theorem cert_41_52 : ClosedState 40 238 (0x80000000000000000010000000000, 0x20000000000000000000700fc00001a0054000000000000000) :=
(br 68
(k 7 19 0xbb16229c490cb0ee23c538c31d44585a8a5176176628af162488bd0bd1722bc5393a0df124991c61561ca658df0c323c37c488a9254c70cb0cb22c198e315e3f8274489ca2344c8bb1be24c719b618e37c5c87193a2cc578b11865b8394db1322bc5b8a91622e4718c33741726f8e31ba7085a838c6e9163842d98e11e488730e52bcc9)
cert_41_51)

set_option maxHeartbeats 8000000 in
private theorem cert_41_53 : ClosedState 40 238 (0x80000000000000000010000000000, 0x20000000000000000000700fc00001a0014000000000000000) :=
(br 66
(k 7 19 0x2244b86d2b45d85892a2cc528a707098e7187192226431c448e314a2dcdb0df12a2d42e86f16e29c6d8911323d8638e113236cbf04e8bb3842382d87f0da1cc5491e3946288714e2fc528910c72d44c9821c22fc6289716a2bc598990c715e5b8db32436c558c3112274608e11c66e8cb)
cert_41_52)

set_option maxHeartbeats 8000000 in
private theorem cert_41_54 : ClosedState 40 238 (0x80000000000000000010000000000, 0x20000000000000000000700fc00001a0004000000000000000) :=
(br 64
(k 7 18 0x3144e88712e374618bd12a2dc538488b904916e418990bd14e448548c11c22441b8531ec458dd3943047098e1162e45b8af18e384df0a90c12fc4c8a71964283745b85d172224709be598708c512e18e498890e12dc538bd1666484989710e2ac578a51222cc5c8bf1926d8618c51962a4648a716e1862fc5790e2643142b4648a93045b8751c2638b31b6374e3)
cert_41_53)

set_option maxHeartbeats 8000000 in
private theorem cert_41_55 : ClosedState 40 238 (0x80000000000000000010000000000, 0x20000000000000000000700fc00000a0004000000000000000) :=
(br 80
(k 6 19 0x648274df1c60ea324568df304192608df2a4c31ba2d437ce10608df30c8b0c71c230cbf14a394394db0e511e53830cdf0e52b45b8c51522444c8a71c6558314c11be2c437c991ba5d8b3)
cert_41_54)

set_option maxHeartbeats 8000000 in
private theorem cert_41_56 : ClosedState 40 238 (0x80000000000000000010000000000, 0x20000000000000000000700fc0000020004000000000000000) :=
(br 79
(k 5 18 0x39416e7289713a374e11761765886095e2e4304851322cc6f8649b62ac1be2cc7516e2ec37c8b192658e3)
cert_41_55)

set_option maxHeartbeats 8000000 in
private theorem cert_41_57 : ClosedState 40 238 (0x40000000000000000010000000000, 0x200000000000000000007841c800011057c000000000000000) :=
(br 69
(k 6 12 0xdf0af35411e5c93e2f4538ad1ae0b912a6f8ad1ae618b70b515a2dc478d732c3545e8ad12e2c4528c919635c709b218635c5d8cb17a1c4db)
(k 8 20 0x568db18a2dc7186d8e11b2314af0a532c29c5189f16a3646f9ae1c62fc38cc50c130c3646196e15a2ecd50e118a30cdb07097a2bc569be4b8718708ad30c1865c97e15a29cd7176192384df0c92ac35ccb0e11866d9261961aa32c5a87b0f2304b70d529c2ac5e9522fc648c505f9962dc4b8750ad0ae609860c525c559b615a3142c8751b6194df0c51923545f86289d17e619c21863844789313e1722a8651be29cd72441722cc648c130c6c8a50568c130c5386196e294cb0619222a4569c616a3644b8c91c26a8708c51862bc5289f36c324718cb0b11922a8558b615e4b8e11b6354df09d0d515a7085694e37cd721c16a17e2e4c915638c5d8ad1be498558b30ea2946a8b50c32dccb0c31962a4af0931621ec378b535c1262bcc31ae3046f8c536c95))

set_option maxHeartbeats 8000000 in
private theorem cert_41_58 : ClosedState 40 238 (0x40000000000000000010000000000, 0x200000000000000000007841c800011047c000000000000000) :=
(br 68
(k 7 18 0x37cc91862b4588d70ea1865782acdf10e2cc568c30df1862b4551a41bc5a89f15230cbd0c916a2f46f8930d217a378bf11e1d42a4538b51be558d732c24c658bd36c15a5e8ab0499be2b46915e30ce105f9961b65e89f35437c2accb0af0f62c8e13142e45e8ad0bf1c635ca91c21c26a8618c214e30c010c311c2a4b505710e194550cb314d9)
cert_41_57)

set_option maxHeartbeats 8000000 in
private theorem cert_41_59 : ClosedState 40 238 (0x40000000000000000010000000000, 0x200000000000000000007841c800010047c000000000000000) :=
(br 76
(k 6 15 0x1be36cd70df30435ca71522940f61dc388db14a4b8af30c30c5a8df162244538db1e42f44887714a1bc538e332c0aa2d89714a2445c8df14e1bcc90df1b61e45d8a73141765e8af1926a8628db36430c5a8af1b232cb7)
cert_41_58)

set_option maxHeartbeats 8000000 in
private theorem cert_41_60 : ClosedState 40 238 (0x40000000000000000010000000000, 0x200000000000000000007841c800010007c000000000000000) :=
(br 70
(k 7 16 0x1ae2f43646b8c1166348cb0b710435c35c6592a16e2088915435c608d924432ca5056996294ab0b30db2446c8659122942cc5293a2acc30931622ac608e30ca244bf0731322ec608d71b615e23c449562946c9aa1ae2ac6d8c310e3542b4913842ac5a8bf11e2bc2c47091238cc5)
cert_41_59)

set_option maxHeartbeats 8000000 in
private theorem cert_41_61 : ClosedState 40 238 (0x40000000000000000010000000000, 0x200000000000000000007841c800010003c000000000000000) :=
(br 66
(k 7 18 0xe3324708568df1c262830cc51c62945993a2dc30c5b8bd11223c568a51c23c88d14e11223c538ad14a384d90558e11266f8d92fc2fc648708c517e4a9820de1943d8c112a1be4f8588c121cd706b97a3643c8b316e304629b61c22ac648bf1b26a8cb)
cert_41_60)

set_option maxHeartbeats 8000000 in
private theorem cert_41_62 : ClosedState 40 238 (0x40000000000000000010000000000, 0x200000000000000000007841c800010001c000000000000000) :=
(br 65
(k 7 18 0x15a29c930db214348a90c937c1c24298a18a23c528a71562e4488a31625782bc549c22c44286514629c558991b65b84f8b913a2b4458a718a1dc6f8af38c2dc718af14e15e384c51664686f8c12fc3244488d132172438a5166384d90558c511e5486f8db224518791823645f89d1322945d996172364578a71262744c89f1c637cd7)
cert_41_61)

set_option maxHeartbeats 8000000 in
private theorem cert_41_63 : ClosedState 40 238 (0x40000000000000000010000000000, 0x200000000000000000007841c800010000c000000000000000) :=
(br 64
(k 8 23 0x8314a2ac468bd32c5a8df05b9c21964c8a91822d45598a186314658a91c4648384ad35428c548c113e2f4384df1aa3244d0cb09d182628659323246a8b211e2641b8df16a2ac438bb0cb10e2ec558b228c6a8c919414a6189716a2bc558709222ec6a8c925432c558c51821964a8a51aa5f81c26295e32c2b4bd1aa4482bcc315a2dc2bc9f0f61cc6286f8af1aa2b48713a718324af0c51aa3245f97a5c84389f10638c5f8b51722f4d706089730c5b8b514a16e354b91c235c27c538bd224d90658d720c6a86a8e31ae46837cc31c235c5d8f22ac4b85c8ab314db)
cert_41_62)

set_option maxHeartbeats 8000000 in
private theorem cert_41_64 : ClosedState 40 238 (0x40000000000000000010000000000, 0x200000000000000000007841c8000100004000000000000000) :=
(br 63
(k 7 27 0x1c21864289f05c9c22f44f8db14c4786b11a18a2ac771620e11825c8a911a314731122646a86d94e2941ac528891aa4383b8a525429caf0b91621cc4386d93e234528af2cc3042f4b910236c4286195e172314871b271830ce314a3845985f88d364589161822fc3146d88d17e2ccc314a18a2e46c9c20e32dcaf20c1725e88515624c4a8b71b63145288737c186558950be11c2d4550e6234348651061bc5f84e97a658c9)
cert_41_63)

set_option maxHeartbeats 8000000 in
private theorem cert_41_65 : ClosedState 40 238 (0x20000000000000000010000000000, 0x200000000000000000007c20380000012f8000000000000000) :=
(br 108
(k 7 16 0x568d3142344548bf1ae3142645e9ba37c34c2dc6b8d12645085b8d32740149b0d518a2d44d0b13747d0d70ba37434c5a8ad17e314688dd1f47907d11e344558b70b71623c8a725c1cc5a8ad0d726c3a8609c2498508ad1a22ac2386b8ae3745391a18a24c558d316e2b42dc7d1c235489)
(k 8 18 0x9b1761e45f86f95628c628dd2f419e2fcc11a61a63445892a2e46e8678dd29c0acdf1c21be6a8608df2b41be4e9ae5082e46e97a1f40df12cd11ae374b10591461844d8c11c22245696e1a24b8548e11663445087d16e224c303a96a1dc5b8d52acaf037cd32845e825cdf1a63745e8e12bc9f0398af3842fcb914e33c6189b0c116e3745185b93e0b52dcaf0a333cd30bd17e27c4b9be49816a698df24c5086b8971be2845c8608a71722dc258d236816e698df24c4917a1ae25c6f8b616e17e2b4678d537c13e498a134c2e45f8c516a258e60d32845e8731ae5486b8c10df2b43a8e114217a3849f1565786289514e1cc3d9763748d))

set_option maxHeartbeats 8000000 in
private theorem cert_41_66 : ClosedState 40 238 (0x20000000000000000010000000000, 0x200000000000000000007c20380000002f8000000000000000) :=
(br 72
(k 7 17 0x15a5a8364890ca2cc5696e1b227c2f44f8fa284558bf134618750df14227c6c8ee15a0be2dcbd11a6b8698b515a37c950df16e2f4548d715e1be608ad2e42dc5e8a10e623c6b89f1be18c358ab1762b46c9aa16a264588931562fc518bd1b26e8cf)
cert_41_65)

set_option maxHeartbeats 8000000 in
private theorem cert_41_67 : ClosedState 40 238 (0x20000000000000000010000000000, 0x200000000000000000007c20380000000f8000000000000000) :=
(br 69
(k 6 13 0x5c95e2fc5687b0ca29cc10bb17a2fc238b115625c569be1be2fc708d51522d4cf05c92669830c6a89f37c699ae1be35c3e8dd17a304d9)
cert_41_66)

set_option maxHeartbeats 8000000 in
private theorem cert_41_68 : ClosedState 40 238 (0x20000000000000000010000000000, 0x200000000000000000007c2038000000078000000000000000) :=
(br 67
(k 5 11 0x5f8b9186354284df1a22ec16e608ad1be2e4688b11ba578e106f8b72b4468dd1aa384d9)
cert_41_67)

set_option maxHeartbeats 8000000 in
private theorem cert_41_69 : ClosedState 40 238 (0x20000000000000000010000000000, 0x200000000000000000007c2038000000038000000000000000) :=
(br 66
(k 7 18 0x608d115628c478bd16e354e107513e2ec468d5156578688e110e5084f8a312a23c578df1aa698608bb1aa33c910708df15a1ec468652dc4e8bb14222c244bd07096e2b46f8a312e284458e2354679ae04b12e5d8871ae1743a8910df27c5b86f9263446298605587534ca30691564f8d90a30b64886c90e2b4dd)
cert_41_68)

set_option maxHeartbeats 8000000 in
private theorem cert_41_70 : ClosedState 40 238 (0x20000000000000000010000000000, 0x200000000000000000007c2038000000018000000000000000) :=
(br 65
(k 6 16 0x16e3641b8a31762842dcd71a616e2ac6b88f186628608af13a688698d9374304ad0ad0c53046197e18a5c85b99e1b21ae2bc4a97a0d72f46e92217a56835cbd2fc5d85e8b71a215c3897234cdf)
cert_41_69)

set_option maxHeartbeats 8000000 in
private theorem cert_41_71 : ClosedState 40 238 (0x20000000000000000010000000000, 0x200000000000000000007c2038000000008000000000000000) :=
(br 64
(k 7 16 0x304930d31ae428a10d32bc0f22b48518a3545d87717219e4a8a10ab2bcb50af1aa26c5c8c311a21c4196e19e374688b70ab1aa2ec6796a2cc254b937c354698bb16a1ae468a70c516e4486a9423746f9b216a0a12d46b8ad3843649f1721822b48d1ba1b23045c8da1b23049d15630cbf)
cert_41_70)

set_option maxHeartbeats 8000000 in
private theorem cert_41_72 : ClosedState 40 238 (0x20000000000000000010000000000, 0x200000000000000000007c2038000000000000000000000000) :=
(br 63
(k 7 20 0x6e9761d4578a913a304354b70d51ba488830628b7364428b315e2a49f04f98a2d45187124c314708d328434cb91861aa688344c10ab16e6c97a0c134ccf0d91a22d4618558b52f421cb937c24c3987b1a616a6788718637c37cb90c52f4bf)
cert_41_71)

set_option maxHeartbeats 8000000 in
private theorem cert_41_73 : ClosedState 40 238 (0x20000000000000000010000000000, 0x200000000000000000007c0038000000000000000000000000) :=
(br 109
(k 5 14 0x608bf14e2ec488a30ea1b2438850bf2543645095e33c6e8d7)
cert_41_72)

set_option maxHeartbeats 8000000 in
private theorem cert_41_74 : ClosedState 40 238 (0x20000000000000000010000000000, 0x200000000000000000007c0030000000000000000000000000) :=
(br 99
(k 7 21 0xbf16a5e86f14e25c5b85c8b724c4385a8db2bc2e4a11a63441720fa2f42f8b20bcbf1362b4688bb1b64c8438d333c16a568a31a62645d8d72a43046d8d130c09c5685c97a2dc3a8cf15e34c4986f9ae4686d8af12633c618871462ec698d722c2e45f88706d96a4c8c31b209d1725e9422a42fc4989d0d64685c92e15a6b8bb19e488e1)
cert_41_73)

set_option maxHeartbeats 8000000 in
private theorem cert_41_75 : ClosedState 40 238 (0x20000000000000000010000000000, 0x200000000000000000007c0020000000000000000000000000) :=
(br 100
(k 7 22 0x1b229c428710c32a45e8d716e374304a30a10d53646d8bb18a3984389533c1dc4485b1b62ec518d714e2fc6787317a638d10c718a33cd309d0d215629c7d1b6314678951125a8304a11b2214638a30c12d46b8d125c34cb905b9a64f8568a712a344628328db0ee344478c52d45e8b924c2846b8bd1262244b8c31ba2e435c5498e07717a5b8931725a8bf19e488618ab12a2f45d83e96a2a44f8dd17234c8b)
cert_41_74)

set_option maxHeartbeats 8000000 in
private theorem cert_41_76 : ClosedState 40 238 (0x10000000000000000010000000000, 0x200000000000000000007e4400000105f00000000000000000) :=
(br 107
(k 6 14 0x19e4093e2141b24389f1a2528b915e19e2e4930d919e538578d912634c618b9274304364a513a4d85a8a515a15a4f8a71a24b85389b12e214518df1a6418db)
(k 8 21 0xd90791922ac5d9963045e8b50cb1722cc338c937c196214cf1a23141b2438852bc37c7f2941a232ccd1b22d436c5987714a6f8bb28c5f82fc5a98236416636c5f17e6f9260df24c5696e16e2bc678b910e3344e88515a2fca909d10e1b23343f8a932c588b716a1965d8bf0cd28c4994e0af196194618bd16a2dcc107914a2f45a9b22ac6d8d10b510e1963a8b737c9f0cd0930c527c598bf0e2608a316e16e5585e9b613a28c558b72bc314b91b20a91e4568af13a6f9361b22cc2ec618b315a608b91462dc26c5c9522d419e608a317230cbf0bf1262ac4f8a319a6f8628d916630c5f9b6344970658ad1862a4cd06697632c5b9820c12ec6597a27c648568bd1966d8b90a719a33cd90cb15215e5686c97215a5e9be4182945a8bd27c618db19e2fc36ca30a5162304618db16e33c930b72a4196528cd14636ca70c11be36c5393614a29c598d125cd3))

set_option maxHeartbeats 8000000 in
private theorem cert_41_77 : ClosedState 40 238 (0x10000000000000000010000000000, 0x200000000000000000007e4400000101f00000000000000000) :=
(br 74
(k 7 17 0x628b10cf19630c7f12e2f451830c851962f433c9d192196348a333468817cab13a15c148d70b2204328870cb2e4df0c914653824c659be3345686f8cd2744b8a71ae5486f8d714e25c668ab1b65a86596610229c5b8db1a22ccd3)
cert_41_76)

set_option maxHeartbeats 8000000 in
private theorem cert_41_78 : ClosedState 40 238 (0x10000000000000000010000000000, 0x200000000000000000007e4400000101b00000000000000000) :=
(br 70
(k 7 22 0xc53046f8a9186182678591ae4986f8c117e2b4518591861826290a19e37c37c7503a2686f8650b23486f95e0d73046f8d127424c4d97213e2b437c95172314bd05c9be2ec6287b0fe28c37caf1ae658ab0cb1563144f86f89e1ae4386f92e2f437c9b0cf15632cad36433c5c8cb17a2fc628d736c3143049710e37c4a8d10a32fc348a91b26686884b0fa1ec2485999e36cd3)
cert_41_77)

set_option maxHeartbeats 8000000 in
private theorem cert_41_79 : ClosedState 40 238 (0x10000000000000000010000000000, 0x200000000000000000007e4400000101900000000000000000) :=
(br 69
(k 7 17 0x5f99e17a24c679be1be2b42b49713a2f4bb14e1be4f8af0df14e2dc568af176658b50df17a25c4a9a61762c44289b13e29c5e89715a6c8658bf172254558b31a61a637c9f16a2ecc90cf16e2b45a89535c34c6c89d1be17c4b86f9561be4a8cf1ae6d8cd)
cert_41_78)

set_option maxHeartbeats 8000000 in
private theorem cert_41_80 : ClosedState 40 238 (0x10000000000000000010000000000, 0x200000000000000000007e4400000101800000000000000000) :=
(br 68
(k 7 19 0x3c8b71b62c4688870b719e3a84d8b712e32c850931f424c5e8cb1a22a42344d8f24a85789516e32c9f0db2b43445f8b90f26484f8db1662b46793a13a6b9be0df26c688af14e2fc2bcad1922eccd0df16e2cc1a26f91a1be2dc951ae17a659a61762346f8c319631437cd70df1962f49f13634cd9)
cert_41_79)

set_option maxHeartbeats 8000000 in
private theorem cert_41_81 : ClosedState 40 238 (0x10000000000000000010000000000, 0x200000000000000000007e4000000101800000000000000000) :=
(br 106
(k 7 21 0x364c319637c9f1522d4668bf1a61cc34c668bf11a3d834cbd1b22b46b92e3440f24f89716e34c668bf1fc37c468b52ac37c698cf1ae4d830cd90ad32c870b112a34c548a519a35c5a8cb1a2428658d316a2e44f94e1362e45f8a712e2244e86f8d3254558658bf27c364ad1ae3348b)
cert_41_80)

set_option maxHeartbeats 8000000 in
private theorem cert_41_82 : ClosedState 40 238 (0x10000000000000000010000000000, 0x200000000000000000007e0000000101800000000000000000) :=
(br 110
(k 7 18 0xbd19e0cb334598d32745b89b0f617a2c45a8db15e3348b0cf17a314688cb21433c4e8a91462c46d8cd234438ab06d9a64f827cd317221c568c916a36c669020cf17a36c689a64982c4cd15e3145c8bd1922a46b9060bd34c668698af1964286993a35c89)
cert_41_81)

set_option maxHeartbeats 8000000 in
private theorem cert_41_83 : ClosedState 40 238 (0x10000000000000000010000000000, 0x200000000000000000007e0000000001800000000000000000) :=
(br 80
(k 7 18 0x1862c4628891a236c6e83389733c3344089713e3445f8bd0cd32c469a619a3146e89f16236c4b8b70cd29caf05896e32c32ccd16636c36caf2942a4399aa2e46b8648b712a2cc658670558ce1dc4b8b72f4324688ab27c2ccd507510a25c6a89519a2dca90b12e46b9be1a2354538bd1621be35c9d12e2b46286999a1ae528dd1b65a8668ad1623246286f9ae2d422c9f14e34cd9)
cert_41_82)

set_option maxHeartbeats 8000000 in
private theorem cert_41_84 : ClosedState 40 238 (0x10000000000000000010000000000, 0x200000000000000000007e0000000001000000000000000000) :=
(br 71
(k 7 18 0x1ae2ec4b8b319236c3087f14a0852f4528d72242d4598af1b61a4a7136698214d714634c3e8b71261fc5985695e37435ccb0930fe5f9822e417a2f88b1621ae4a8870d12e42e4418d714a2482f96a16236ca10b316a2ec9f0691ae649be0d713e1cc599be34c619aa1be36c5a8bd0cb29c37c971aa1862ec891422b4d9)
cert_41_83)

set_option maxHeartbeats 8000000 in
private theorem cert_41_85 : ClosedState 40 238 (0x8000000000000000010000000000, 0x200000000000000000007f2220000181a08000000000000000) :=
(br 73
(k 6 15 0xbd0388be2dc3d8c73240be2dcc917a6889b05f2ec5286189b14a31c5d97e15e2dc568b517a1f4549562cc2dc568bf136294688ab3642dc68859956294dd)
(k 8 21 0x264a31521ba3244489918e2f46a8bf18a5884c88d19a688579761b22bc338bd2ac334628dd1ae1ae3745c91a19235c688ab2747b05b9b20ab3446e8c51b2579360c5112588a51562b45b87b19e35c2f4cd1923445192e0ad1ba2e4af09b16e324d90d92ac870a516e33c6b87b192344156579761aa35c649ba16a3746685f9b225cb321430c2fc6b8c51ec688688a91b22949b16617a30c5995615e124bb0c31a21a24d8311662acdd20c23468835cb70ea334a31661b2528ab046899344548cf26c2cc3c8a317a2344d8ab18e618d50c30f63246885b156428428d910e1ec1b24e9362acdd05798a2cc6b8dd2ec810af16a2343e8870d231c6e8a919e15e2f45f85e98a2249914a35c2bc298d10862741a8893541aa578bd2c41562dcd116233c17cc314a1866a8c52e495))

set_option maxHeartbeats 8000000 in
private theorem cert_41_86 : ClosedState 40 238 (0x8000000000000000010000000000, 0x200000000000000000007f2220000180a08000000000000000) :=
(br 72
(k 6 14 0x1322c45a835cd9294558bf0629b22c4bd0dd1564a8374d90c32f4b90bd2a43645189d17a186358b71621ec549923545d8cf)
cert_41_85)

set_option maxHeartbeats 8000000 in
private theorem cert_41_87 : ClosedState 40 238 (0x8000000000000000010000000000, 0x200000000000000000007f2220000180208000000000000000) :=
(br 71
(k 6 13 0x15e6189b1562ec3445a8c50c51a2418911922ec344d717c106688ea1aa294498ab2cc2cc2f875156254689ba1862f45f8930d52cc688689562c4d9)
cert_41_86)

set_option maxHeartbeats 8000000 in
private theorem cert_41_88 : ClosedState 40 238 (0x8000000000000000010000000000, 0x200000000000000000007f2220000180008000000000000000) :=
(br 69
(k 7 19 0xae2442f88130c4c88915a2ac2dc5986c93a204559ba2541560ee619722bc6b8a50d72442b8b72f430c5b9261ae6383a8891ae2742c8810b715a6c8bf17a15a2fc578b724c2f46b8a513224c5f85f8ca489921ba5d85f88918e3643189b10e2046b8dd3541464185914a26c6a875176678cd)
cert_41_87)

set_option maxHeartbeats 8000000 in
private theorem cert_41_89 : ClosedState 40 238 (0x8000000000000000010000000000, 0x200000000000000000007f2200000180008000000000000000) :=
(br 101
(k 7 20 0x374648c318a35c5d86c8d71ba344830528ea3e85d8d72043244919a1861ec558bd1522cc5d8cf24433c5d8bf1a22ac8702a4c33645e8d10ea2ec8d07b11a2e42ec4797a21c559121a22ec2f4618c917e2f8d724c1e45a8dd1862bc4688910e294498cf17635c9502d46708e21cd11862ec6288d14a33c578d726c2f4468931ba364528d731c172294599b22ec678950a52f43749318e3348b)
cert_41_88)

set_option maxHeartbeats 8000000 in
private theorem cert_41_90 : ClosedState 40 238 (0x8000000000000000010000000000, 0x200000000000000000007f2000000180008000000000000000) :=
(br 105
(k 7 18 0x678bb15e2dc6e86888111a1725894635c6a8518cd2ac18a2cc5b9622242c8cf10228c6b8d125c172588a515618a5d8b71ae2046e8b319e488388591221b4408bb0af2ac990629861ec558891063742c4d11ae2dc314588bf214950d117e374598991961d46b8c314a3248f0a51622ac679360cb2946189b1a22ac35c488c514a2f88b16e33c93)
cert_41_89)

set_option maxHeartbeats 8000000 in
private theorem cert_41_91 : ClosedState 40 238 (0x8000000000000000010000000000, 0x200000000000000000007f0000000180008000000000000000) :=
(br 109
(k 7 18 0x15a648d111a23c6a85b9622ec34c810bf1862dc438d10a526c458a30bf2342fc8f1aa6c8af05f88f324408c50ba2344a82245f17e689261a62fc6a8971262bcb30c918a6586288715e2346784d8ab15e354598be22c689321462ac698bb1aa18a4d8851962cc6689519e2c491)
cert_41_90)

set_option maxHeartbeats 8000000 in
private theorem cert_41_92 : ClosedState 40 238 (0x8000000000000000010000000000, 0x200000000000000000007f0000000080008000000000000000) :=
(br 80
(k 8 23 0x16e2f430c568a31a24b8648b717a2744b8d217a5a8628c32c41ae618d13546e85d8d11460d125cd70d72dc6a8dd0b41aa618b71ba32426c890d11a4458618ad1ba498bb1542dc618d51f41766288d14626c5a8d51ba488cd04d8af13223c5d8cd17a688d52ac2ac5d86e8c92446b8cd0fa1265a9961963146e8b712a30cd30ab19a2c45a8d52cc2f4254d319a3742442c88119a254a30c518e658a91aa2cc558b52e4374628951aa2c424cbd0961926386a9562dc5c94a0c30ae234d71aa126628991a23743446e96218a374a515618a374b9364334698c31123543346a9622ac598b717632cdb)
cert_41_91)

set_option maxHeartbeats 8000000 in
private theorem cert_41 : ClosedState 40 238 (0x10000000000, 0x20000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
cert_41_3
(br 112
(k 8 26 0x1b2334608ab0cd1721745f8d125c1c4790cd1ec2cc568b516e2fc3a45b893284a90d929c364608b31a232ca30970ae324508410be1965786594a2d45393a14224c294538a32747d0678b73043c8a30bd2bc5c8ab1263649b05d9b23045c8791621ec5b8e91863446d91e1562845c8af0d224c658648ee1ec4d8b116e33c5f8db19a45814e5799a12e28c5389315615c4789b364870cd1b23a46786c9961726086698a3247f0c11b22f4508af10e28c3c8a90f62c42c45196e3a4618d10a114e2ec6199a36c8312a1162845a8a314e2f46d8b716217c368668d9142328568651424e87b19230c36c598bb1b230c9b19e4883a4cd05d16233426ce90fe28c659821824e86d8bf2d45c8ab0b916220c4d8a11266c91a09b0c63243f8951a2314538c313a668d915a33c2dca917e36c588b32241465b8b318a6e8d7)
(br 108
cert_41_8
(br 104
(k 7 18 0x2ac448990e60732943d8a718631c4c8b93347187188d14229c4d87515a3a46398215e2c4668e90db3047f0cd18229c5f8ad1564e830ccd18e1962146d8af26431cb71622f4558d51c65182bc6199a2746a8dd18e39c6b95207521c3989b16212c618af1ae498234c118e0c317c3d8730ce29c5786d1824e8ab1ba5d8c9)
(br 102
(k 8 29 0x9b18a34c26c7390218a4687f10e0b926c4b8e21dc34c7d14e35436c36caf2cc05f2e45b95e1a4488a71621dc388e71a63d82f49b1661623e8d720c1825e8af11a21436c710db204548d328c146608a516e2445e87b1aa1ac5c9d21d234c6d96a0e9102578a9106354738d706b8d512e2296629ca10698a31ce608e92ec26c598771aa1d228cb90c517a2bc6a9020b719c698f629c738bb16a4a80426a8df284488790be34c589860d528434c772fc26c5e8b11721bc28c6990230c30cd50c31aa2542842f922204388f612e28c599b61222c46186318a3545996e39c890bd16a39c6b8971766382dc4b96637c5f8bb0bb1bc588c315239c6b8d30b31862ec6992a6486b8b31021ac648a71722ec2cc5c98220c354358c1192548a517e15e36ca317a34c9d0af14e3143f89513a2e46b88714617628c831be1462e44e97e2dc2ecc71aa4c8e3)
(br 100
(k 6 17 0xa117a2bc598718af20c2cc910af1ae2dc4188f1220b21945e88311e2bc5f9262d4749be1d238c6287492630c3789d19e5d8ab1ce0cf3046f8810af1f4538608df0fa4786293222c6b86f1862acd312a0ad2ccdd)
(br 107
(k 7 25 0x2944d8d316a254578b716637c5d82ccdf2841ec578b91662dc528dd2442d4248698f2244568b11ba2cc5c8c32241a6748b7176538528dd18e2ec588cb21431c6f8b515e294738b71a64786f8d315e2d45b86991e2c4598b91ba4c82bcc71be34c5a8950b92645b94618e37c5e8dd16a34c9d0638e916a568e71ba34c8b0c51ba31c598e90c52945090615a2446f8a518a3745990e1a61a6588698b9224508b325c678db)
cert_41_19)))))))
(br 117
(br 113
cert_41_21
(br 112
cert_41_24
(br 105
(k 8 27 0xbd1ba2dc638c90c71f47485e8832545f8a51aa17a28c6a88312e30c688e91d4254528971866282bc7392a2ac3c8b71462fca70bd1ba2fc5c8e92a411a7386a8c92bc5f85794a5986d8e91ce354638bf26c18a5e86d8bd2bc619620d51d2374478bf1242c46188f17e3745f0af1aa2f4628ea2dc8506e97a2c47488f19229c598268c91ba29c528b331423ca905f2fc2fcc30d52dc910c918a1ec5b8e735c18a538790c51a43a4a512228c314b10e935c5b92617a39c6a8e90bd24c5f8b30bd2c42e4599922a46b91618e3a43e8d71666586a8a91ce3745c89b0a9244518db0d52c4598749a21aa658629ae4483d8b71d2234448748c114e3e82c48d0c61ec3486f0ba204498ab17a2fc528a31122dc851ce67833c5f98223c558af166374658891222dc2f46795230c748d719207490a6b8bd2c49f)
(br 103
cert_41_25
(br 101
(k 8 22 0x9f1863743587f0fa35c2b48d16a16e4c8648ad2ec6f8568c317237439c6a93e0fe2443286b16a39cb31764e80fe5b8dd364748e71d41662eccd15a15e2b45f8bb2745a8df1ce3048105b8dd27c6a8c90c91d23746f97635c950bb1b22dc5a8d518616e598e91ae548548bf1ce30439c548c11d24f84a96a1526a8af29c254408910a72344d8630f62646a8a916a2745c8df15a5e85a8bf1ce2ec6e86a8dd27c2d45f8bb1d24a874952176648af0c937c204538d91766b82a40d1462545d95a1b235c4a9724485e86f92a2d4478871d235c35c6f96617a6e823c5993a2a4748d716a5b8748a31222a45b86d1ce1bc6b94e0e7274569864985e8831d22e42f4568dd2545d8a91ae1ba2dc931be39cc7)
(br 99
(k 8 26 0x6488f14e2ac4c8b71b620c628dd0b22e47486e8b91a43146f8591725e8ce1923a45586490e36c418b92bc2ec6d8e7122374418b930c3246288312236c5c8e91ba2d4538bd24c1ce338af1d2354368bd0bd1aa4c89314e2ec648b52c43a4648830a71ba37c5f9121d2374770c91a237cb90c22d49512e11219c5f84d8b917e3a85f8d61923f8264db0fe4188704c8b90f65e92a3745386f92630c39c5f8c916a29cb11d2354579162a436c6a8c91d22d42945a9162ecd70d71aa1a42bc891d230c3585284524458830cad12a738739762a48d)
(br 107
(k 8 20 0xad08a26c334a70d915a0bc738b20db18cbb05a8aa1c44b84708f2343d8bb1463685b9aa3146f86c8890ba2e45d85f1dc39c4489d15a2ec16e6c8e729c6d90216a39c4487393a3346a8df15a458538b711a2bc6a85388d2c44e8ad17637c62836caf2e4950c909b2c44083e93a22c6f86f9121662c45f9b21b23a4468b913636ca727c1ac26c6f0db2044589f13a2e42e47119210c6f86498a1be3149520c2dc538c51ce37c18a5b8e91ce28c539022942bc538a3254314770d922c5986f97636c93)
(br 61
(k 7 21 0xa70ce18c4789710e6d829c5789b1262743e97a21c5f88d3441e43b83d1362345a85f8be22c749be0df1243248b1262ece70db16a37c558e72142fc738518c10b227c5d86911a6885e8b937c748971923f8748b13142bc498c51be234dd0739b63743b8c5152618738bf0c91dc4d88d0ba374748c31b62c4cd05e85d13631429c950de11c6e8be22c6685d9866a83142b0a92346f8c912636cb7)
(br 62
(k 8 21 0xd912a344d51b62bc2bc23c4d97621c4a8b312229c588cd31414a6a8ad0d52044a9ce1ce3346d96a1b62944a8e718a5e86a8a718a1867387395a6086a8c11b62ec4c8738731762486d91e3344b89f116648608a316a1925e8c31625f86d8b3186166364618cd28c33499053946304bf11e0b233485122354dd0870c21945d86b0e63741b64089f12a344750fe1aa3245f9166f84d86a8ab0de2246094e1923446c8db0ba2947f19a17629c9f0d91b63444f8a523c6182ecd51b6344648cd25c5a8bf3a418a648dd17a28c748db132294618b10db29cb9)
(br 66
(k 8 27 0x192628629d21923a49505b98a2946489313e2b4314430cd254518a91e4192628e917e29c550bf1265e82dcc517a2fc2fc8937419a5b8ad1922fc5e93a0c92fc668a717a4c829c5e99a374b50cd192254568830ee1d4478bf14e2f4c1095152314314478bd16a558dd354354649a21662fc2fc9d15a2245b835481152344c5126334c30d519224c558c11862344e8a51121d430c4f8951366e86e9321ba30c468912b45b95e09e2cc208598a51aa30c558f221c4a8bd13217a5f8b51d26f87489f17e2b46189316a2f46f85693a1d2354af2c415e688bd1922fc538689be166324668d12243445391a0bd1249916e6d82ac6689b3546f8b70d519236c539021b4324588db1a24a8bf16a3043145495a30ce7)
cert_41_34))))))))))
(br 116
(br 110
(k 8 31 0x658d90d91ca2dc3c8610da2d42b8a722c1e46586115e2d45691e1562b4578791964f86289f0c630c478f60b7394318c51b2498528ab0a521c1e48f0a524c30c6593e3f8196628c11262ac568b11726c8c917e2d4729221ca314608b917e1ec2fc729221222fc6187b1b4314cb234708658af146364cd0cd0f62c4488ab0ab364568d71862fc990629662ac518a716230c5e8d725435ca90549ca3646b864922384668ad186418648bd1522d4578cb19a2dc7294218a2fc6b8c30c33649b0508931522fce513632c6b99e16e2bc4d8ad18635c6582f4a514e2b4548a31ca334d90cd2d47091218a1825f8891522f4668911863646b8cf0d926c33ca116a32c7090a19a2144d89112632c6c8c31ae2cc7085f8c33048107d18a6d8d5)
(br 109
(k 7 20 0x31c4889714633c6b8a515a498bd0bd2bc1c45f8c91a65d86389b1a63548b0af27c15e638c10d71f4518418a715a4589b14a38433cd3214658328ad1aa15a4b89f10e16e4d9b218234c6c8af1aa35ca107f1c21cc4889f17e28c608af10a1a64a8870a329434ccf16e38c6b91a18e34c4a8ad0d92346485389b1a6428e30d3284598cb1ae38489)
(br 108
cert_41_37
(br 107
(k 6 15 0x388b312a28c26c6196234414e2245889327c2c46092a1ec5c88b34c6a8588431021ac538d30c619222c9318663834c9f08d31c34c9310218e4a889166488569c612e28ccf)
(br 79
(k 8 21 0x30c3d87f176284488b31a27285f8e11663147288712218a39caf0e7284c10269662ec278e71aa3942ec598de17e1bc5990638ccd0e519a1ca408c318224c5399e17e234618af18a2444c89715618a4488f1c2394d309717630c698248b317a2fcd10d12b439ce118a35417e688bb0de314cd294344458ab1c6244578468bf0c6668729a63846a9460e738433cd32c4394668af1aa1823946a8cd2cc1aa598d125c344608cd1ce528479465a8668e518a5c8718c31a217c448b30d125c528699462e426c5c8c5166244cd2dc18a698628d31361e45e857334244ab03698a578b91c633ccb)
(br 80
(k 8 23 0xc91ce30c658ce11e29c5f8e734c68831c4a99e39c618c930431c3f8c11cc304739160b911a638d319e48830c6591a1bc3f8930c31a64a84a96e548e10a71925e8688c90fa29c4885395223c638bf2ec18e33ce712a32c718991623247090a0cf162698678d31a218cc110e23c1cc4896e5286984787f17a384a710e1a65b86f08f16e39c588a71c26396a0fa2e45d8a910e234688b716a192488678b51a22eca539433c5f8631022e47285f98e05631c5d9122cc34c658e5294648e133417e7286316a23c2fc7098e0a731c8b16626c618e735418e2ecc916a26c4789516e234548e1166304718c307298e30c6496218e30c668b31626a95e0e7304458c91aa3447287299a384354618bb0be324af0932d4ad)
(br 77
(k 7 17 0x3445f8cf1866083a89712623c408c319e30429c6791a2fc708b134c12a698a31162cc5e8b11c6384629720f62d4568c11462bc698608811321ccbb0e717a2645f99e2e4598e33341a23145c8b319e6696e19a3445e8bb0da2d4478b919e38ccb)
(br 76
(k 7 17 0x1762f8e311618a488658b319e418a916e166469ca12e17a354bf11233c3d8ad1c62eccd0b715625c458669922b4c70ad1162545585d8c3156448e71661922cc55996578729620cd19c3347114e18c6286391a2ac648e717e5c8354e519a38c1943d8b11aa38cc70b33142cc729722b4b50b714a2fc628cd0c52e43546296218e2bc4a96a394d3)
(br 103
(k 7 22 0x2cc6183d8bb0fe20c568c31a24b8e30e316651825cc31a62a4719023544a8698b90a325428c7f0f23e8c907392e20c438c710a344a70e517a2b45d8a91924985e8e71c630c598e519a2ec8b0d31ca3246696e1662b45385f8c21ce3e8498612a434c811a2394618b717a4686988310a2fc5b8b114e1a63348b0d31764b8a31a2394719120c9394cb)
cert_41_44)))))))))
(br 115
(br 107
(k 7 21 0x334608b70b71a24c89d0a113a2dc8314e2cc1a22ec9914e2cc7311227c33c7089f1a22cc8704f8a712a1e4c119a4585889511a1c4408e113e29c678d116a2cc9705b8e62cc911260d1132608cd2bc3146891e38c2bc668b317a2ec3349911214e488931c6698db)
(br 105
cert_41_45
(br 104
(k 7 29 0x318c514e248548ea498b110614a5b8658a714a408578e527c3946487093e2c47310a0a913e658b722427c2bc5a86318a498d61ca32c4f8852642dc5c8538bf18e608f616e6684c8a7106224578b113e384479560a911e2bce52cc19629c3a8b1334334c70c72147093619a5e8cf0c11321ca498bf18e2bc1d45f8a72a45993a0b517e20c598991726590e13a384598ab28416a6588f0f626416a658f20670e6659521ca334852346a8db)
(br 103
(k 7 21 0x1be33418a2e4c31964c86693e2142e45a8a513a3f8598ab1762145a9121862ece505b10a1fc5a96216a3945d9421be2645886b17a2ec9714e0ea28437c8513a1cc5c83a92e2d48d0df19645837cb91aa2d45888b14a394538a11662b45f90e0923845c92638c37cc70b518e334c9)
(br 102
(k 7 22 0xab0f61b49918e2543a8d517a29c0ea2f4c314e3549d0b114e2746291a062952264cb12e3749f0c120430ca11720609324a8a118e2c46e8c514e1dcbb02ace532c5d89d1423043c8b924417a418bb2242643d89f10231c448b926c648e3)
(br 77
(k 6 17 0x1aa314418930c325430c790db126374910c52b44086d94a384384bf16e6f8568c50871b6718c312a1d46e8bf176384c706292230c4a8e315a1e4528991aa658b9)
(br 106
(k 6 17 0x166508ce2741d4af0b31e42e4628e618c6e9be1522544c98218237c3c8b316e4582a4c11664385d8bf0e11e4628b30599be304708b20a137c609324282ccdf224648cb)
(br 62
(k 7 21 0x63863899156718a70ad1be2ec771660c73047506296230c890e324431cdb0b3122224639ca27c2646f97e17e304639ba1862445a8dd18e2fc608a70639822d44a89f15636c488dd38c8105d98e37c6d8b317e1c66194218229c438b711e16e29c5f8ab11e2ec7f0bf38c4f8df1ba708638e11ca3146d8bb13e18a3843d8db2444b97a06338c5e830cc1394588db32439429c9d1821ca37c6d89e20c37c950f21b63247f0628dd124bb13e38ccb)
cert_41_56))))))))
(br 114
(br 104
(k 8 29 0xb316e33c3e8cb08315a37c3784f0f231c668d71623145d93235432c3349918231c518871c2528384c319a2cc328c91fc1964c8871aa3347087094a35c8107f19e31c648df0c319a658b92740c23146a95e1dc4c8b31962dc8f0b91925a86b8b11463545d94e0cd1c22ccad1822d4648b71be0be2dca314e1c22d4bb27c1924c8c511e21c708b915e37c5a86497635c9505799627c678d718e26433cbb0e10ae21c5b87d18233c6a946508264b73743246f8ad0e12cc5b8c115e23c1943797216e1bcb51621322c46f9ba192384a10dd31c5385c89f1862cc639ae498294a11c20d2254bb0f216232c830b935c35cb30cb1aa5a8c50a133c6e8cd22417c2eca114e2646a8cb16e1c228c4185914a1dc6b88119e618598a51623846b8a733405a12c2085510e334b71be6e86198a468658a316620c6b86b92626435ca1112374d9)
(br 103
(k 8 23 0x6f94a35c32c668b10559523b8d71b64a83d8bf196294668730de4e8c909d1522b4668a51621dc618d721c1466089d1922ac7d0c91b230c6b9021b2324588c520c2ec5a8a515a30c6d8c516e334990bb13236c6e8b31622a45a8ab18a2dc8d0bf1ae1ba264569b2314890d71b63745f86c8ad1b65a8bb06e8ea558b724c3345b89914a3246f89518a4b84385b9ba1dc628db15a11a5f8bb19a1925294214a304548ab16a3245f86d9423146b93e17e284408519121ba4a85191a25c5a8d71b62ac5b85f96237c6691616a35c608ab14a334d50c51ba324c7)
(br 102
(k 7 24 0x3846d88317e2c4598b90b71a43e83543a8db18a658bd2446e88715e14e30c628bf196428d70b315636c2fcc30c11f4708c523416630c7095e2f4970b918a29c384a92843543e8b91ba64832c608ad15e36cc31723543b8c91ba11a3745f8b91925992a1b62cc6b8d522436c5f8a918a374538b717a4f82f45b9964c8e3)
(br 99
(k 7 19 0x1ae418c51ba29c5e85e8b11c630c5d8af2646586e8871622ec6191a1ba172498c517a32c9d06187d2346e92a0d738c6d88f1622f4538dd18a32c910cb1625f85f94a1c62f41f45889924c5b8dd28424c718c314e2fcc90b7186374649561922645d88d16e6a8e1)
(br 80
(k 8 22 0x6c96e2646f8e319235415e718e116e3646d87192220c354a31261924c85b93a5c84b8df19238c4889f18a5e8498d917a1c25b86c88d15a2ac6a94629c4a8c52a438c648df30424c608dd11636cb50b912620c5188d14e364364c135c324628b51ba5d8538831ae08335cc11aa3246e8e11721925e8649562d4a50c91ae2f42ac3d8c91b26a8bb18a1aa6085594a192304a92fc18a21c579921922d4548573545b8991b620c11a488a31521fc578df2ac244498bb182274348ab0ae5f85e8d535c3244c883294cb)
(br 110
(k 7 22 0x17a3242f43891e294304628610f64c8d90b32c45f86c8bf24c2ac7d05489928c6f8a516a2dc8b0c11924a86f8ad16e1e44c85b9824286f9ae0c12f47188b18a6d86f8d71b6314910d71822cc3e8a714a2d46d87196e4386c8df1262cc5b8db1ae4e86c8d713e2443d8b50c229c628bf1b64486c8d717e36c8306d90a2f46c8c12042f45f8d70d221c4886d8fa294558c511217e418558db2042dc5e8691222cc9913a37c8d)
(br 62
(k 8 20 0x16638c539821aa4a8499722bc16e37cb91c225415cc109a488618c11aa1b65c9320b91c2498e31aa4e8578df15627c3b8d51725286d8d52d43044f89d1aa38cbf06a8e317e2546f922304528991ae65835ccb18230c5f8b51721aa2e45b89736c709020df2e42e4910a51c64c8618bf2746a85299619636cb5224234488b715e2044b8a50e11e45a8a30c315e2dce31961865f86d8e12e4bd07190a2bc5e8cb1be1c41c6428bd1e4304690bd2e430c709120e330c9931417e294499be14e37c5a89d166294389961be6a86a92a17e37cc10c12f41662f87712a27c6f8d51724c9921c22946b8c31061aa438850d5224608cb0ad2342b4708d72442fc378e313e2242e4b315a32ca30bf1ae498708db12e314418bf1c62446a8d72744c8628cb324d9)
cert_41_64)))))))
(br 113
(br 101
(k 7 27 0xd92b4688c9176304548a31422640dd1e4d9182438438db19230c4c8ba23c3646993e16e328608af0fa3546994e2fc1ba6c8d313e324478a717e3047509931c304bd0c1314314cf0a115231c5e9be18a29c6d8ad192498538b90ee1ba6a88f18e33c6f8bd22c1a26f8770c92ec5e8c516e3549503748714e3548b0f21822ec6f9222ac3646095e0c5264358bb1b237c538af31c2bc559522dc8d)
cert_41_75)
(br 112
(br 72
(k 8 21 0xd310a5b8c31b60cb3643387b16e6287d0658db314598d323432c950b11b22dcad03189318627cc11a65d8628a50ce1e46587d16e254508db2f42ec568b71623642dcbd37c3646f8d72a4126698bb15a2f46f8db2d42b4658c11262245086f13e26c37cbd027c5d9266098a30cbf03c8fa1a64a86c98a18a2dc6b9121be5f85f986648588a51461d43f8529121cc4e8bb17e324438d909529c5a8a9334254548df14223c4b89b14e2945b8d71a66a836cd314e2b4588cd1926e8cf)
cert_41_84)
(br 111
(br 63
(k 8 21 0xd91a61aa4887b1b6254498bb1321221c46788109313e3d8db0752ecc50bb1965086c8a111e1ac4a88314632c6187b17e5c8598a91461664d8d515632cdd0d91422e4658dd21c3144a8dd1b62845d96210a24c4c865976284588db2d4244558cf1461b234c4f94a36c3146e962254358a12dc1125585718a2c43886b1160d52e4388f6132224668a51aa4a8a11760ea2accb0cb24c5a8b72f42f4618dd1721b44289716a064398d931c13e2f4b50d31d42c41d8571322548710a0ab1e4490ca2dc6d82acd31cc21c4d8dd1b62dc810b533c638559aa688c9)
(br 79
(k 8 20 0x1ba1dcc913623c3246e88b13634cb106e9922c44798a1862846d966186114448951a25c8598731721a42e49919225ccd0c918a1a44b8ad12a36c2843b8c93345c94a14a14a6e8a10ea22c4986894636c2e4cd0c32cccb0d119236c698b3186334cf0509922dc6189719e1d44d86494a264588cd2a40a1254d11a62143a8db18633c114cd0ca25c374b32ac264568971660cb374a516e2c4d90970e626c4787b11234c658b315e16e2bc56895294689ae1ae314688cf16636cb508b13610c358d71ba3246d8558db2542e4cf354354598c319e2ac5a8a5146374bb)
cert_41_92))
(k 0 0 0x0)))))))))

end Case40

namespace Case41
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 41 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 41 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 41 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 41 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 41 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem cert_42_0 : ClosedState 41 238 (0x400000000000000000020000000000, 0x10000000000000000000059954000208929000000000000000) :=
(br 66
(k 6 16 0x2ccd30db2bc488698bb1b64d85f8fa254638e30d32f43a4c30488a716a2f4d318e38c6d95a1823a41b9ba15a2fc618db39c14a698c7182588cb)
(k 8 21 0xbd1723041ce638599a643832cbd16a264718bb17e2e4ab16e1760da31c679822d4a70db0e9172638bb1861d26985c8d32a45e95e1c62ac6d8a915a2ec5b8e70da3045c8638d329cb103e8c331c739aa14e33c5a8bf12a2b4548e302b2e41a6658db2c412a698e71525e8d516e4f810e4e8950e6638c106598e304af0cb1ce2bc558bd132304598ad0d26994a1a627c5f8bb1ce2b411a21cd31862e45f8c209534c5c8c70bb18e738c324439c488bb1862fc5e8b619634caf05d9ce2bc4f8bf17a3a4679522c46a8b71ec1562443d87316631cd30d317a3a45495e07117cc126c34c5689b0d5244588589823a40e3244af274dd0254b517e27c568b719e3046d99617e254568b115236c678b7166354e70cb17e36c5d8b71d2578748b11c634cdd22c0fa2dc678c31ce38c5e83a4b52e4548dd31c93))

set_option maxHeartbeats 8000000 in
private theorem cert_42_1 : ClosedState 41 238 (0x400000000000000000020000000000, 0x10000000000000000000059954000008929000000000000000) :=
(br 81
(k 7 18 0x204244569a6274468bb17e1a66e838cd32d415a6993e0b532c3888d1322cc4d85e9ba36cc10678c7176568bd18217a4d8bf2a415a698db13226c6e9620b132c6d8bb12a1a639c618e32f45f9560dd31cb70e71b65c83745c98e32c6d88d17e30c6984a8db13630cbd16e578d5)
cert_42_0)

set_option maxHeartbeats 8000000 in
private theorem cert_42_2 : ClosedState 41 238 (0x400000000000000000020000000000, 0x10000000000000000000059954000008129000000000000000) :=
(br 71
(k 6 12 0xb91ce6382d4a90ee214528e709238c6e89934c2946788517614626c438bb34c638e305939c5886796a374c1)
cert_42_1)

set_option maxHeartbeats 8000000 in
private theorem cert_42_3 : ClosedState 41 238 (0x400000000000000000020000000000, 0x10000000000000000000051954000008129000000000000000) :=
(br 111
(k 7 19 0xb11a61dc5a86a8b51a617c870e617a3a8254ab1ec1622285f1a62b48d0bd0ee1cc578b529421c5597e16a548618ab16a16a4388d1523545c90215e4d86991e3a42cc528bb18e2d46d8af1962a45f8e921413a408af17e3a4930bf15e3a48b)
cert_42_2)

set_option maxHeartbeats 8000000 in
private theorem cert_42_4 : ClosedState 41 238 (0x400000000000000000020000000000, 0x10000000000000000000051954000008029000000000000000) :=
(br 68
(k 5 14 0x6e8af1960c139c4c8c31d21262bccb1c617a338ad1721866e98e0ad1b64e8af1d26f8cf)
cert_42_3)

set_option maxHeartbeats 8000000 in
private theorem cert_42_5 : ClosedState 41 238 (0x400000000000000000020000000000, 0x10000000000000000000051954000008009000000000000000) :=
(br 65
(k 7 19 0x18e39c448cf0c719e4c8639221a60f44d8a517e234578b51262dca91aa0638ca2a43687339c6d88d1221c65287195e1ce1e86d96a1b62ac8f136608488db152354618c737c12627c618ab32c6d8c115e2fc548cf0bf1866a8b717a748698991d22c4dd)
cert_42_4)

set_option maxHeartbeats 8000000 in
private theorem cert_42_6 : ClosedState 41 238 (0x400000000000000000020000000000, 0x10000000000000000000051954000008001000000000000000) :=
(br 63
(k 7 21 0x1ce374618618b626c0e32b4c7182418274ad182678931b60e7304a30609ce214618a317a36c6f1660dd3048d0c112a39c6389915e21c3984c91e38c304a50e230c304b119e698438cf1761623787b0b927c4986b15e2cc468db17a30ccb0569a62345986993a33c5286f0cf1b6418dd17a7482e4c71a65f8598cb11a38c6d8b91ce6a86d8d51722fc548b51123a4df)
cert_42_5)

set_option maxHeartbeats 8000000 in
private theorem cert_42_7 : ClosedState 41 238 (0x400000000000000000020000000000, 0x10000000000000000000051954000000001000000000000000) :=
(br 75
(k 7 20 0x248dd16a2ac4499e1727383045f0e722c569961962ac6789f1ba2c4e307d1ba2f44f8870da3a4568690c11222f4830ab2c4d30e71265482d46e98209238c638b134c498698c6126558b928c3042b8dd13e1b47489317627434cad1525985c8ad16231c4d8a914a3a4df05892632c4189118239cd50d3112184658b916a13e6a8df2bc1d2638cf1522bc718d51ba5b8698d516a2ec6e8df1c633cbf)
cert_42_6)

set_option maxHeartbeats 8000000 in
private theorem cert_42_8 : ClosedState 41 238 (0x400000000000000000020000000000, 0x10000000000000000000051954000000000000000000000000) :=
(br 60
(k 7 23 0x32c678e70a50ae21c91132162368e30e729c33c830e72546185697a15a6e87491e1d25f9a615633c5787114e3a46e98219e448679723542b45889317e2a4162658d517e5c8568d31aa2fc7d0c30fa3549105589332c891d26f82c45e9be5b8c7)
cert_42_7)

set_option maxHeartbeats 8000000 in
private theorem cert_42_9 : ClosedState 41 238 (0x400000000000000000020000000000, 0x10000000000000000000051950000000000000000000000000) :=
(br 98
(k 7 19 0x6919e37439c2f8ab0fa6086097621c5c85d8214d33043c8891022e46e9220b30be21cd317239c5f86e9763f81822c46511a1e4559a6244448cf172518568cb0dd24417a698e71562f8811122e45b8bf19e4b8d50d31ce2eca908d12e2ac448791522e46a8b717e39caf1260891522bc9717e3a4419be1ce3748f)
cert_42_8)

set_option maxHeartbeats 8000000 in
private theorem cert_42_10 : ClosedState 41 238 (0x400000000000000000020000000000, 0x10000000000000000000051150000000000000000000000000) :=
(br 107
(k 7 28 0x5885e8b10c231c538691360cc3a88d1ba698af0b10da29c4b8ad2d434c498bd1c414a7485d11a4188907498e37c448d32742d44e8ab1062dc498af0b127ca30d30569a64b8dd18e3c8274b115a37c598dd1a6294870578cb31cb901264e962638df1a63748f0b717632c8b0568b116a699321ba32c588b9314678db)
cert_42_9)

set_option maxHeartbeats 8000000 in
private theorem cert_42_11 : ClosedState 41 238 (0x220000000000000000020000000000, 0x10000000000000000000400020000000014000000000000000) :=
(br 69
(k 6 21 0x14e2c4448b311a2945a8931563143d8ad19215a6b88f17225c6381063c97a2c45c9be17e2b4638d91ae578d3)
(k 8 23 0xbd18e33c5b8a712e31416e29ccf17234c3d8bb0c13145692a18a1ec568ab12e35c8505f9821726f8d718e418568953442b4d90688c52f4106259423846b8af0952b425c538d115a35c850d12942f4d928c1c2678c312e2c437caf15619e538578bd1a237ca30df35c6c85795a2dc639261c230c2b49916a2e435cab1a22a435c5a8bd31c699220c11be4186b8df18617c68926162264ad0ad2dc5391e15e294598e11a223c5186892629c6386788514a4b8344bd162384ad16e35c6187085d17a6285e9b217a2bc5f8b32ac870c117e2b46f8d119e364314698c319e2fc608d1274284688c52f47f0b71be30c3f87093a2845286f8cf1ec4c8ad1462d421c628bb31c29c678c534435c528d116a6c9120c72b42b48f17a2fc6899218223c708b71662d45e8ad1b22ec25c5b98a15a2445d9563248d))

set_option maxHeartbeats 8000000 in
private theorem cert_42_12 : ClosedState 41 238 (0x220000000000000000020000000000, 0x10000000000000000000400020000000004000000000000000) :=
(br 64
(k 6 13 0x10a19e518910cf1b2588ad0d1186364568c51624986188315a2ec6c8c52842dca519214a2b4bf09331c33cd3)
cert_42_11)

set_option maxHeartbeats 8000000 in
private theorem cert_42_13 : ClosedState 41 238 (0x220000000000000000020000000000, 0x10000000000000000000400020000000000000000000000000) :=
(br 62
(k 6 16 0x10e3144789710a2c45783a94637c378d70d712e5c8568a31be35c910a120428c6887b1162cc628972542f4c9)
cert_42_12)

set_option maxHeartbeats 8000000 in
private theorem cert_42_14 : ClosedState 41 238 (0x220000000000000000020000000000, 0x10000000000000000000400000000000000000000000000000) :=
(br 101
(k 5 18 0x870a71521ec3b92a1c4448c316e2e4648c715a10e24c4b8bf1822e46491610e25c7d0bd2346c8d3)
cert_42_13)

set_option maxHeartbeats 8000000 in
private theorem cert_42_15 : ClosedState 41 238 (0x200020000000000000020000000000, 0x10000000000000000000430218000008000000000000000000) :=
(br 68
(k 6 18 0x17c378d713629c2cc8d13a2ec6e86b9161662ec548dd284748338750fe2ec6e96e2bc5c84e9861ba35cd905887128cad)
(k 8 25 0x3b8548b91623a47f0e91662f45d86916a2fc1d2538a916e2e4452542d4668e91622ec930668bd1aa304618b124c2dc951e41247b0dd17e3e82ecb716230c3e8b512616a39cb317a2a49115a15212c3a8bf17a33c5d8b937c3746c8b916230c5d8d51ce2b48306f8d51822fc9517a1e4618d90cf1b25b8ad0c12cc870b71523643987916617e1e4630e720c3d8ad1d21ba6f85b8ad2e4669160e71723646b0c630c2d46a8b117639cb317a0fa2ec5e9be3048d0dd1be0b52c46a8a90f64586f966234618bb06f1725b8cd0450e21ec608cd0c62ec6197e2b4a10b50e729c39c8b0ee234568b30cf21c29c439ba0df2846e87f11a2b4b11861166c8b91aa5184988310e17624c459422b4d70538d72c46a8c30c32cc5b8d92bc3a46689305a9b25b8ad06321c678bd0ad2a46086c8a92e49b))

set_option maxHeartbeats 8000000 in
private theorem cert_42_16 : ClosedState 41 238 (0x200020000000000000020000000000, 0x10000000000000000000430218000000000000000000000000) :=
(br 75
(k 6 17 0xbd1363643f88d15216a418d70bb1ae508cd15a1aa234568cd2dc3342e8d711a39cb908d19e618df17e1b22b4af)
cert_42_15)

set_option maxHeartbeats 8000000 in
private theorem cert_42_17 : ClosedState 41 238 (0x200020000000000000020000000000, 0x10000000000000000000430208000000000000000000000000) :=
(br 100
(k 4 9 0x15a5492621c5c85f92a3a45d8bd)
cert_42_16)

set_option maxHeartbeats 8000000 in
private theorem cert_42_18 : ClosedState 41 238 (0x200020000000000000020000000000, 0x10000000000000000000430200000000000000000000000000) :=
(br 99
(k 5 12 0x16e3a46e85a8df16e374951722b45486b9362f44b8bb)
cert_42_17)

set_option maxHeartbeats 8000000 in
private theorem cert_42_19 : ClosedState 41 238 (0x200000000000000000020000000000, 0x1000000000000000000043c63c00000e2ae000000000000000) :=
(br 107
(k 6 12 0x14e08d29c5d96601129c5b8da1322d46c91e1762c46c8558da3785d9420b714e6d8b314615c5d8d90d622836ca30d62ec6c89b16e09936c6c91e31836c5715633c2246c8de2ec77)
(k 8 20 0x13a1b65f8738d10b71823a4428ee234b30e71222d4468bd10a33cab05f8bd2944e8db0e916e3347391a1a22fc598b51ce408bb0d11722a45d8ab1b639c9129c0b73645989936c2ec5f8c33a4548b91a21b2538468b90d629c6d8b510a678339ce19a2cc328b51ce29cc123c16a334479d23045c82146d97a558b70811a217e5e88f17636c5b99e39c3347395a4d8608991ce2dc618b904d97a1dc508b933c6c95e15a3a413629cdb1b2579620d626c4685e8e7304578b308d1b62442086516a2e45b8579ce538689762c4234569b2518334738c1102538a10631023049b0db1ce548d112214239cbb0b914a39ca30e92ac284468e72cc568304cf15a2ccb115e448294e91421c4518e70b31422244799a2b4588c30cf1ce6c85e86790228c478ad0ba1467384b0bf1bc39c71344162678e71a228c619720bb1362b4d92dc79))

set_option maxHeartbeats 8000000 in
private theorem cert_42_20 : ClosedState 41 238 (0x200000000000000000020000000000, 0x1000000000000000000043463c00000e2ae000000000000000) :=
(br 111
(k 5 9 0x33c5d8b11b60e628c5c89b34439c5a8b917a344a10d12246b8e9)
cert_42_19)

set_option maxHeartbeats 8000000 in
private theorem cert_42_21 : ClosedState 41 238 (0x200000000000000000020000000000, 0x1000000000000000000043463c00000c2ae000000000000000) :=
(br 73
(k 6 11 0x668cf1a21667386d8d129c3346d8df19e608679720ee15c408db1a22b4579d21361c4538891ce2b46d8df35c2a4538b5172304b10748d1182538df19a33cbd)
cert_42_20)

set_option maxHeartbeats 8000000 in
private theorem cert_42_22 : ClosedState 41 238 (0x200000000000000000020000000000, 0x1000000000000000000043463c00000c28e000000000000000) :=
(br 65
(k 6 14 0x1b62ec508a91b233c2846c94614e30c568b50cf23c548d93a414e748c1132234508a915a5e874962152304669ce0b53a4609ae1ce33c518c31b62ec6b8e937c364af)
cert_42_21)

set_option maxHeartbeats 8000000 in
private theorem cert_42_23 : ClosedState 41 238 (0x200000000000000000020000000000, 0x1000000000000000000043463800000c28e000000000000000) :=
(br 98
(k 7 17 0x9d1223b9ae36474833473936244568df1764086b8d11741d21a45c87511e228409361ae568892dc2dc749860cd2445489d112174578e71561a2224618df0ba39c811765986b962102364738ad13633c33c831622cc8d05b8ab35c6f8af1861ac408cf1622a4689420af19e104688b11426f8e91b25e8508930ad2f45d8770bd2ac1dcb71662e46185e9b2344a3)
cert_42_22)

set_option maxHeartbeats 8000000 in
private theorem cert_42_24 : ClosedState 41 238 (0x200000000000000000020000000000, 0x1000000000000000000043063800000c28e000000000000000) :=
(br 110
(k 7 16 0x37c2bc5e8ab16a37c9116e1b22bc8f0d91b626c3682f9a218a6f90a16e2bca109918a11e2e46f8c5132358528bd17e598b116e3c82cc5b8c214e3b8b9162162258d917a4985389b16e37c5f8d928c1b4588db14e364608bd1be468578b71b2448538931be3145c87716228c578bd17e36483)
cert_42_23)

set_option maxHeartbeats 8000000 in
private theorem cert_42_25 : ClosedState 41 238 (0x200000000000000000020000000000, 0x1000000000000000000043063800000c08e000000000000000) :=
(br 69
(k 8 20 0xe92f4498748b12842e44f0539d23146b0ba1062aca30bd19e6c8b515a08d13a628a51822845a8b30be1562948f15a6b8314588bd1721d2418ab33c528b315a364af0af11e29c548b31622d45b8c139c26c2f85e8ee23c508ad18219e3045c88f1b22844d95e35c739b60931562e45989928c3c8ad34418a2bc248932f44d89d14a2dc5c88d1662c46d8d71d26f82a44c89d10c0b8d70e726c5b8b50b714635c568ca16a2f4a70db2bc6f97e0ee2d45c8d111e2fc6c8df16e6e8cd)
cert_42_24)

set_option maxHeartbeats 8000000 in
private theorem cert_42_26 : ClosedState 41 238 (0x200000000000000000020000000000, 0x1000000000000000000043063800000c00e000000000000000) :=
(br 67
(k 8 23 0x1662243a8c1152364e90528a92fc598cd36c3a46d93628c3a46d9860ea2a4ab0669b2284548931ba5b8af0e91423440ec4c97e30c348518a520c29c688d613a2d43786510a304318db23c34466936678344bf0d12943446111224c3446b0a10ee458b315e1b6344dd10616e2fc9b17434433c650c62a44d8bf2f4334688c32b41dc264630cd22c569ae19a3444c88919e30c568af39c334688e913a1bc568af1ba2f4c50b513633c548c31ce35cb10419a2194568a116e3144988916230c6b8dd1b63a4df)
cert_42_25)

set_option maxHeartbeats 8000000 in
private theorem cert_42_27 : ClosedState 41 238 (0x100000000000000000020000000000, 0x10000000000000000000607a0c0005c0aaa000000000000000) :=
(br 77
(k 7 22 0x668bd15e2a4102669120cd18c548b517e3446592e15e3944495615e2a43c83b0632ec348931a2234728b515630c5f9820c133c2accd1522fc5a8cb1ca3444f0c319639cb109916a2bc4a8b118639cb30408c9334ad0678a9334728c914e2c4b90b71562a45f8b31a2254739c20b1394d5)
(k 8 22 0xcd1a22cc738668e51664c81d4398e51a2608b315617a2d8e125433c608a72e4344618992b433c4a8bb1821c64b9521561925d8c115219a394cb1a212a39c579c2498384c10a91662e4689ca132384548e719238ccd04999a30cad24433c598649ca588668e30e6244588bb1ca1e45b8648ad1962c45b8e517c38c450ea1a22dca72d42fc38c6587314e2ace51ce0b72cc5e8cb0b3394398e71c66691a0af1562f4738ad324598e10234c916a2f4e532c1b4d10b3152344538e733c5b8578bb1822cc2bc571c6669121562cc468bf0cf1722cc468891c6668538c315a33c5989317e5d85f8a71762b4a90a716e3344a8b115a2a44c8b91a233ce5204156668b507719e2045e8c13942ac668811965d8488cf1762b44c97e0cd224568e717e1dc678649860cb394e325c688394ab16a2bc5b8cd19618c5c8728c133c589263e82e45f9ca176668668bf244394408c319e3848d0e51662d48907e264d5))

set_option maxHeartbeats 8000000 in
private theorem cert_42_28 : ClosedState 41 238 (0x100000000000000000020000000000, 0x10000000000000000000607a0c0004c0aaa000000000000000) :=
(br 80
(k 6 16 0xbd19232c719ca2ec930a916e3549b0bb1963448516629c2dcb507317e38c708ad192354af1860b719e7296217617a5389b1662d4738678c92bcc1)
cert_42_27)

set_option maxHeartbeats 8000000 in
private theorem cert_42_29 : ClosedState 41 238 (0x100000000000000000020000000000, 0x10000000000000000000607a0c0004c0aa8000000000000000) :=
(br 61
(k 5 15 0xa914226c448970a718c24c7711a1762a450877254344911661ca5885796a2e4c1)
cert_42_28)

set_option maxHeartbeats 8000000 in
private theorem cert_42_30 : ClosedState 41 238 (0x100000000000000000020000000000, 0x10000000000000000000607a0c0000c0aa8000000000000000) :=
(br 82
(k 5 13 0x19e2cc6885b9122345d99a0e633c3b8cd11a384319820448f2668668d1304a90b32d42fce316214218cb9)
cert_42_29)

set_option maxHeartbeats 8000000 in
private theorem cert_42_31 : ClosedState 41 238 (0x100000000000000000020000000000, 0x10000000000000000000607a0c0000c02a8000000000000000) :=
(br 71
(k 5 19 0x17a24c5286312e1cc3a8ab0343382dc9315e598e33342dc599ca1c23543787d15238cbf19e344568c3)
cert_42_30)

set_option maxHeartbeats 8000000 in
private theorem cert_42_32 : ClosedState 41 238 (0x100000000000000000020000000000, 0x10000000000000000000607a0c0000c00a8000000000000000) :=
(br 69
(k 5 12 0x468b31a21f43b9821922cc5b9ca1a223c4d87114e2e4718e733c1222e4e535414233c5a9ca658cd)
cert_42_31)

set_option maxHeartbeats 8000000 in
private theorem cert_42_33 : ClosedState 41 238 (0x100000000000000000020000000000, 0x10000000000000000000607a0c0000400a8000000000000000) :=
(br 79
(k 7 20 0x18c5089b3341763586919e0cd28481186728728cd22c468408930e239c528d125c708668571ca33c2944594219e468429361c233cc30d1136394730ca1c22cc810e729cc10c10d529c394b30da2346696a0c11ca498a117e3543b8e719e29c71972116568668e512219a608b92ac16e66861072354166608d524c718cf2bc58838c688af334cb)
cert_42_32)

set_option maxHeartbeats 8000000 in
private theorem cert_42_34 : ClosedState 41 238 (0x100000000000000000020000000000, 0x10000000000000000000607a0c0000000a8000000000000000) :=
(br 78
(k 7 20 0xea1a4468a90fa2647099a1666785b8e12847189105099a5c82eccf0fa3447197e0da22c598bb1a2384032338bb27c488a119e1362ac4897e2e4589960b314223c3e89917e32c708a91c66695e142234588b91562cc718bf1a2254c10951a226c708810d12fcd506a9ca304b506889f19e2cc194b711a2a4cd06790a2f4c116a354a5)
cert_42_33)

set_option maxHeartbeats 8000000 in
private theorem cert_42_35 : ClosedState 41 238 (0x100000000000000000020000000000, 0x10000000000000000000607a0c000000028000000000000000) :=
(br 67
(k 7 16 0x324348508b11aa2dc688b62745484e8d52d433c2d88b10a2b4688c311c354970931523549b1727282dc6f1321ac3d85b93639c5a82b4b313217c3b8a51ca4984e97e38439c5b9a238ccd0bf1022c4718a712a394578718bf334738c31922d4c1)
cert_42_34)

set_option maxHeartbeats 8000000 in
private theorem cert_42_36 : ClosedState 41 238 (0x100000000000000000020000000000, 0x10000000000000000000607a0c000000008000000000000000) :=
(br 65
(k 7 17 0x1c25786d13e3445581b8a90da5e8b513a17a3844d89f09e1263b8ab0ae3443a89d18238ccd0b716a16e3e89f0d51922d4871722ac19a5b8af1aa4d8c109f1a22b46789b30c4e9ca16e19a728cf0f6344608668e52bcbf09d13e2843d8891c633c274a509d2e4394b518613a5e8e712a2c4cb)
cert_42_35)

set_option maxHeartbeats 8000000 in
private theorem cert_42_37 : ClosedState 41 238 (0x100000000000000000020000000000, 0x10000000000000000000607a0c000000000000000000000000) :=
(br 63
(k 8 20 0x33c4b8bb1a22943684f0d127419e418bb0ae32c4988f11a3547705296e23c5a8970a22ec578cf136354b30cf15e1323449d27c1764b88f1a21765297a38ccd0af14e17a308bf05f839294468a115e29c5e8ee17a2d4539162cc4e8688a71022f46193e608688b515e2842f86a8af1963b86a8811361d8730d116e2d46589b13c26c8f0cd22c3d8668a915a3445a8951aa1ec7193a16e30c4b8b51a22049f08d2cc344c13943944b8a516a384738bd196588c9)
cert_42_36)

set_option maxHeartbeats 8000000 in
private theorem cert_42_38 : ClosedState 41 238 (0x80000000000000000020000000000, 0x10000000000000000000700fc40001b80ae000000000000000) :=
(br 64
(k 6 12 0x5497e374588bd0458c32b44a8b31262fc2d4a91c2638244b312a1446187517a31c708db37c11a2f46f9462445b85f8c9196458558c329ce5)
(k 8 22 0xaf0ea1623b8bf17a1865d8791c6324708c10af18236c558559be4883247096a2ec558dd1862e42d4cb1661ca31c4a86d176374b715a1c22b4df24c32c2cc6d9be2b45f8c917a5483245e8c31c6608b70489825d8ad0bb37c3245e9521862b46495e5382e42acb516229c5699630c6d8598ab2f4648dd1c6468608df15636c5a8e30b518637cc71c21c23045c95218237c5489116e5e94a15638c538568ab18230c630ab2a45e8528ab2342445c9661c6374729c21b62ccb528c1bc538e10e5192578648e128c5a86f8bf2a42d44a8af1862a46f982186718648e312228c3a8db17a2cc6f8e51c26391e0950af17e648cb14a2a4c11ca2cc558558bb1463044785f0c632c5f8e131c324658728bd18c478b31c238cdd0639ca374528af16e2fc5d8c936c32c528dd1b66f9160ab1622cc5d98e30c468b91ca29c17e608ad192708719ba18e3846e9be1ca2ec6f9b632c85))

set_option maxHeartbeats 8000000 in
private theorem cert_42_39 : ClosedState 41 238 (0x80000000000000000020000000000, 0x10000000000000000000700fc40001b80aa000000000000000) :=
(br 62
(k 7 18 0x17e3844892a224598630da1c22fc488c11dc5685f8b7146658638e10ea18e6095209131c568cb1ba718608e115238c811b607191e2acc11b62dc468bf15a2ccbd0af3241825a8ad1461c21d4408a31dc6e8db0e610a5485197a324e5)
cert_42_38)

set_option maxHeartbeats 8000000 in
private theorem cert_42_40 : ClosedState 41 238 (0x80000000000000000020000000000, 0x10000000000000000000700f440001b80aa000000000000000) :=
(br 103
(k 5 9 0xdf19238c6586f8c7176498a706b16630c558bb196518588e123c3848b)
cert_42_39)

set_option maxHeartbeats 8000000 in
private theorem cert_42_41 : ClosedState 41 238 (0x80000000000000000020000000000, 0x10000000000000000000700d440001b80aa000000000000000) :=
(br 105
(k 7 20 0x12a2a48f16a2b45d83a8b317a36c9107191e2e4538ad28c5583a8e21b6244254bb14e37c388ee1562ec7919e1222b45c8a7192156134db0e31c48d0951222ec6d8fa1562cc5a8db1be2f46385199e408718c119236c850ad1be658718cb15a0da538df19e458e5)
cert_42_40)

set_option maxHeartbeats 8000000 in
private theorem cert_42_42 : ClosedState 41 238 (0x80000000000000000020000000000, 0x10000000000000000000700d440001b802a000000000000000) :=
(br 67
(k 7 16 0x3e85d16a0f46e836c588931525a8dd11638c6198e3842b4548b51821822b4470c91523045390a1923e8db0ad32ce50c30a918e458608e6244304670e536c5f97a1ca2c4598c31723847199e14e28c4089111624c548db37c2d4608cb1be394d3)
cert_42_41)

set_option maxHeartbeats 8000000 in
private theorem cert_42_43 : ClosedState 41 238 (0x80000000000000000020000000000, 0x10000000000000000000700d440001b800a000000000000000) :=
(br 65
(k 7 22 0x29ce317e24c458bb15638422c048e123c38c708a718cc116e18e29c5d8e128c6782fcc132c568dd0a72e41c2678bf14e22c498c7186374df08d15a2a46f8e10e11625c8cb0b12dc324548fa7285e8bb16238c528b90c7214648df36c36c5e895196394d3)
cert_42_42)

set_option maxHeartbeats 8000000 in
private theorem cert_42_44 : ClosedState 41 238 (0x80000000000000000020000000000, 0x10000000000000000000700d440001b8002000000000000000) :=
(br 63
(k 8 21 0x304568dd38c588588e11c62fcc30c32dc2d4618e111221c718ad32c18e718cb12a2c46b0529c6374448c71be3982c47098e37c528a922c518718c329c37c638608e114a458b71c630c538dd2ec16228c538bf14a608df0df3742c447042889162608df384831b60af15a2dce11162c46d8638ea37422c6d90215a6586596a728718c71522b4588df0df14e36c6e9761b64897a18e2fc718af146394cf09115a32c638810ee22c438db0c128c578cf1ca698c9)
cert_42_43)

set_option maxHeartbeats 8000000 in
private theorem cert_42_45 : ClosedState 41 238 (0x80000000000000000020000000000, 0x10000000000000000000700d440001b8000000000000000000) :=
(br 61
(k 7 18 0x214549c61962b4609a63746f89118e0d338c6d8568fa31c2c8861b65a82bc608d32145a8e3122358608b515232c6e8911b63247f1c20cb2cc538a91b62b42d4c9172498438b71b62b4638c11861c4384618ad18e3c8dd0cb1c22ac5390215e29cc93943045b8cb1be36c728dd2ec3046486f94e3943586d8a91fc708e30a71b65d8408e11c65997a11e32c458af10a2f45d8e11be31ccf)
cert_42_44)

set_option maxHeartbeats 8000000 in
private theorem cert_42_46 : ClosedState 41 238 (0x80000000000000000020000000000, 0x10000000000000000000700d440000b8000000000000000000) :=
(br 80
(k 7 19 0x30c708c914e1fc0ba2f4a711222c558df30429c6d9721a637c618db172384a30bd0ee22ccf17e1be33c6d9ca1c608334c718712f44288d1b6394304a317e33cbb0df11e22c649621be1be5e8a91c22fc619661ca2ec708c11be36cb50728ea2cc2f4db1623845f8c31925b82ac598e12f4648b716a37cdd)
cert_42_45)

set_option maxHeartbeats 8000000 in
private theorem cert_42_47 : ClosedState 41 238 (0x80000000000000000020000000000, 0x10000000000000000000700d44000038000000000000000000) :=
(br 79
(k 7 20 0xe131c5d8a71b637414e608b71b67287d0c117e2ec6d8a11ba2a4b510a0a51761fc639822dc648851b638c5a8e534c6786d8d31c26f8718dd1925786e8e11ca2bc5d88d16a304448d31be518384891461b46d8a91c6324699960b137c5b8a319659832cdf1ca324538c114638cb9)
cert_42_46)

set_option maxHeartbeats 8000000 in
private theorem cert_42_48 : ClosedState 41 238 (0x40020000000000000020000000000, 0x10000000000000000000780148000000000000000000000000) :=
(br 69
(k 5 14 0xc50c615c4a8930a11522243d9aa2f45686c96e152678db0d51b24d8508d935c2d4b3)
(k 8 22 0x156578bd19230c5a91a0cf142648bf09a3646192e0c229c5e873146364568509be146678db02842b324718d92bc870db15a2a45087d15e3247f0a11aa2fc6c8ab152156468ad146418314569861be23456956186348bd0fa36c2b45e9023545a9121b616a508890fa2fc36c5f17a1565482ac492bc1c63396e3146c8ad2441121dc6096a1564687f0e236c5e8c30c3112518448770ea36c3387129c568a90971525b8bb24c1dc678c10c118c2687b0ad24411824c7d1222dc578ea1aa324890c33646292a07b30c6a8a10e62ac30c1f85f0ee37c628d915a488618ab16a2846a94e2245e8db1524e8618b715625c6088917a36cb30db15e24c558cf1aa1f42aca11be2b4d707d17a2542ec2acc116a508db1be0ab2846098a16e2d4538db186314608bd24433c628931560e4608db1be0143c8d514e2d4418d72a428c6b8b71b6578618db3649b))

set_option maxHeartbeats 8000000 in
private theorem cert_42_49 : ClosedState 41 238 (0x40020000000000000020000000000, 0x10000000000000000000780140000000000000000000000000) :=
(br 99
(k 2 3 0x3046b8bf)
cert_42_48)

set_option maxHeartbeats 8000000 in
private theorem cert_42_50 : ClosedState 41 238 (0x40000000000000000020000000000, 0x100000000000000000007805780003002bc000000000000000) :=
(br 79
(k 6 14 0x6b8b917e3146d9821c22cc5c87b1ba36cb70e137c2fc364b529c3846d8d72a42bcab0b71be1ec4281583b25c5d8ab152718314e11ba36c5c8e315635cad09715636ccf)
(k 8 20 0x1822744c84e8b71c62c8b330c35c538b71363844e8b336c164388c10590ec36c7311e1f86d88d05f98636c710db13430c6d9360e330c9711e2b85f86a0c136cab0c11b635c5785b91e37c30c992e435c36c709862744b8d90619ae3646d9722acad0304c338c17e499c2264568b11b61c66c92a0709862fc9d11e2bc558e30e31865c8a904c8c31565b8c126c2fcdf3141722b45a8f22ac2f4911b61c42dc5c8c50f6304990d727435c5f8d91b64d82acc115a37c5b89d0d91c66286f8d91448d0bf254dd0e304b9ae36cbd0609ae348af0618991626b8db2e42b4608570be25c4a8b938425c719b2182628629be1b66e9120d71b62e4558bf304314618e31ae6f8708c51b230c38c70972568568df374850b31ae23c5f8bb0dd1b2448c11860aa30c3c9321b2304548e625c18c598c3126274548df26ccf))

set_option maxHeartbeats 8000000 in
private theorem cert_42_51 : ClosedState 41 238 (0x40000000000000000020000000000, 0x100000000000000000007805780002002bc000000000000000) :=
(br 80
(k 6 18 0x1ecd712225c3749f1b22dc6287317e16e2fc3c87310a37cb906d9be2dc6c95e1ba35c4e8851be1ba6d93616e364e105f96e304ab0b714e1cc6086f9362d46b9521ba38c38caf0e327c314ab1b25682a49b1ba364cf)
cert_42_50)

set_option maxHeartbeats 8000000 in
private theorem cert_42_52 : ClosedState 41 238 (0x40000000000000000020000000000, 0x100000000000000000007805780000002bc000000000000000) :=
(br 81
(k 8 21 0x33c358771764c84a8db38433c5f93a1b633c9b0b90d926c5d8db30c30cbd0b91b623c588cf3143845c9be16237c598c50dd36c1694e0b124c5e8d92dc274468bf1123746086e99e1363747096e29c2fcbd0dd1726f9421322e45b88d1622f46b95217e3843a8df11a254448b719e19e508c5186364af0bf10a374678c111a30c2fcc516e1ae549561c22344b8891663645e8dd19e1c2628709521ae30ca71be1ae384a12b42f45d8d71b62ac608a918a7186b8dd16e37c548b909d3849f)
cert_42_51)

set_option maxHeartbeats 8000000 in
private theorem cert_42_53 : ClosedState 41 238 (0x40000000000000000020000000000, 0x100000000000000000007805780000000bc000000000000000) :=
(br 69
(k 6 14 0xc51b20e13145b17a1b238c6f92e17a50838cc51b22e45097e1b62345d8df1664d85f89511a1cc4d8a11b6244558df3745a86f8a315a1ba488b535c1b64d8731b235ccf)
cert_42_52)

set_option maxHeartbeats 8000000 in
private theorem cert_42_54 : ClosedState 41 238 (0x40000000000000000020000000000, 0x1000000000000000000078057800000003c000000000000000) :=
(br 67
(k 6 15 0x3146c8384b714e37cc313e17a30c4488f0dd25c5585b95e27c5994618a18a4b88b1462a46c9c613a1be4487b1662ac6e9b61c62e44f86916237cc10b91b63644786f8a7136608608ad116599ae18635c6d8c11422c4cf)
cert_42_53)

set_option maxHeartbeats 8000000 in
private theorem cert_42_55 : ClosedState 41 238 (0x40000000000000000020000000000, 0x1000000000000000000078057800000001c000000000000000) :=
(br 65
(k 7 17 0x17638c2dcb90d212e438911be0dd2c44c99e2a42a4bf0e335c18a2e4b70bf1ae26ca33646086e8cf08e1ba3484b0e62e42e48b0aa182438b71b219e2e44e8ab1b235c9b1be6d836c6b9261be3048508917225c6f8b51b64f8ad19e2bcc308f15a27c6f8bb0c51322b45089f2242e4970b915a2ec4d8c51cce1)
cert_42_54)

set_option maxHeartbeats 8000000 in
private theorem cert_42_56 : ClosedState 41 238 (0x40000000000000000020000000000, 0x1000000000000000000078057800000000c000000000000000) :=
(br 64
(k 7 17 0x16e38c488bb0589422a4538d926c38c8717216e304468ad19e20cc305b98a30c678bb1ba2c4db0c314e38ca30c517230c7188314e6f86e8b714237cbd06e9b2284428a30b730c4a85b97a5f81ecb70ee3044188711225c478448972346c86c8db27c4e8a30ad11227c4797637ce1)
cert_42_55)

set_option maxHeartbeats 8000000 in
private theorem cert_42_57 : ClosedState 41 238 (0x40000000000000000020000000000, 0x10000000000000000000780578000000004000000000000000) :=
(br 63
(k 8 17 0x1a3044289918a1826187916a0db3045e8dd15a2845886e9c61866288e1861e45886e96e07a274db2e42846784c8c51b633c550b12e42e46d9361c635cd91bc23c598468d73045685996e7086e8cf0de38c5e8d71c26f826c5388d15e6280505a2d4588cf1b20b72e4e10db30c38c6d8b91be609060c328c508b50c320c498ad0c31825c86b8c138430c6b9360e12dc6b9661b235c468dd38c2e4618e31c26f92e19e284718df16e304548478c138430c9509519e5986c89b0b223c508d71825c8388a12bcbf)
cert_42_56)

set_option maxHeartbeats 8000000 in
private theorem cert_42_58 : ClosedState 41 238 (0x40000000000000000020000000000, 0x10000000000000000000780578000000000000000000000000) :=
(br 62
(k 7 27 0x6b8a10b91422dc2f8d713a2d45989103b13c35c7b1121cce10d70e62244b8cf17435cdb06d98633c6b8ea11225c36ccf2341ae6d87b14216c518e12642d49b0e116a2846d8972ec1565f8cf14236c30c6793228c4b8bb1be608428af172264c50679424085c8df1ae2dc679ba1422a46b8ad1ba3141ae4187914236c608dd214e307185d126568a316e3146e8970971ba408708dd304bd)
cert_42_57)

set_option maxHeartbeats 8000000 in
private theorem cert_42_59 : ClosedState 41 238 (0x20000000000000000020000000000, 0x100000000000000000007c023c000280014000000000000000) :=
(br 67
(k 6 15 0x172618dd19e3442e4a70d12ac2f46791612e284539ae19e3448f0d71aa2bc618771ba33c930ab2fcdf0bf1a217e2944b96e1a2458db1aa384d90d519e2c42948d12e20c6c8bf17237cc1)
(k 8 26 0x651ae2c43d96e224468a11b6254548a71763846a8b51ba6c816a384c32bc3d8d913a36c2545489116a2ecd50d517e539821b66786e8a71720b62e48d0ee19e3748f17e1422a4ab0b917a354568951ba02c2c88d2442b4588bb1ae3645c9120d71865e8bf1722b45a8dd05597a4885b9b24183746a9221ec538950bd284578b524c2e4508d514e33c3d8bb1863747f37c304364709261825f8398f635c2fcb906a9863646b8bf37c37ccf0579be5592e0a719e6081dc508b530cdf15a35c6c86b9b61be364dd21416233cdf1662d42e4428db12a398a11820b52dc9105c8d737cab0cf30c709a204a906244c30c63843d8b91a21ac588db17e1a22c44288912a2b46d8dd14e304d90d509135c6e8d90bd172508b137ca506e9b2304364d11521c235c6e8d136c678ab0b314e5c85c8d117e172294428d51ba558cf37c8b))

set_option maxHeartbeats 8000000 in
private theorem cert_42_60 : ClosedState 41 238 (0x20000000000000000020000000000, 0x100000000000000000007c023c000280004000000000000000) :=
(br 64
(k 5 11 0x2dc6c8d519e1724386792a1aa274558a10ea619be1c2374bb0a71be33cc10c117230cbf)
cert_42_59)

set_option maxHeartbeats 8000000 in
private theorem cert_42_61 : ClosedState 41 238 (0x20000000000000000020000000000, 0x100000000000000000007c023c000280000000000000000000) :=
(br 62
(k 6 15 0x2cc2c4678db172578578d514a25c870e12fc2744b8590ea344678d50d11ba4385790635c33c8b0d523415e418751222dc6892a2fcdf)
cert_42_60)

set_option maxHeartbeats 8000000 in
private theorem cert_42_62 : ClosedState 41 238 (0x20000000000000000020000000000, 0x100000000000000000007c023c000200000000000000000000) :=
(br 79
(k 5 16 0xb916e35c6888515a2bc4586895633c548b137c6c85b97e1b2374bb)
cert_42_61)

set_option maxHeartbeats 8000000 in
private theorem cert_42_63 : ClosedState 41 238 (0x20000000000000000020000000000, 0x100000000000000000007c023c000000000000000000000000) :=
(br 81
(k 6 18 0xe12fc3646896e1b2344971760992fc438b11422dc3e8bb1a25e8374df2ac5482bccf10e344708bd304374db06c97a304708db1a25282fc5b9b237c274bb0e12a49f0529b26b8d5)
cert_42_62)

set_option maxHeartbeats 8000000 in
private theorem cert_42_64 : ClosedState 41 238 (0x20000000000000000020000000000, 0x100000000000000000007c022c000000000000000000000000) :=
(br 100
(k 6 17 0x3546088716e2fc16e6c95a1f45e88f1ae37416e2d46b9b22ec558dd1aa5185a87d11e144558b91ae4b8d106b9b22d45d8ab1723446e9160e66789f)
cert_42_63)

set_option maxHeartbeats 8000000 in
private theorem cert_42_65 : ClosedState 41 238 (0x20000000000000000020000000000, 0x100000000000000000007c002c000000000000000000000000) :=
(br 105
(k 8 21 0x5889536406b354911623647095e15e384588c91a2508cf0b11ba2841c25b8b92942ec7b192162678d125c3445b8950d1294a70cf19229c5c89114a548509560df284384af0730aa1f4548ee1ba6c8599a21625590e1be33c6e86e92e1ac4a8e115e3245590a10a3248b03087b254608cf0c129c548a11561aa648559a2478688dd10e2547085091e324678a91562fc9f06e90a1ba2d4708bf2845785784b156344a51aa5186f9ae1662fc6c86e8f6154438b70de27c588d714e1aa558488bf29499)
cert_42_64)

set_option maxHeartbeats 8000000 in
private theorem cert_42_66 : ClosedState 41 238 (0x20000000000000000020000000000, 0x100000000000000000007c0028000000000000000000000000) :=
(br 98
(k 6 14 0xdd3646986b8e124c1f45c88311e2c4679821a63645d88f19e35ca90d717a3843789312a284364c90d321c688b71aa33ca3)
cert_42_65)

set_option maxHeartbeats 8000000 in
private theorem cert_42_67 : ClosedState 41 238 (0x20000000000000000020000000000, 0x100000000000000000007c0020000000000000000000000000) :=
(br 99
(k 7 21 0x30c578db1a235c2bc5e8c31ae4e8d90d710a324a50bd1023643e8d11762bc890d71a230c5f8df21c2a4598b917e36c2945e95a35c2f45b93a2ec910609922fca30d91a21945f8c927c2f4379320db18621c648a70e2344c11463646b8df16e1922fcbd19e4982f4bf0a711e304c916619236cb515e17a418bb19e4584f8b719e2746b8df1762a4688d925c2bc678d734c2f46c8b90b91ae498b719e628e1)
cert_42_66)

set_option maxHeartbeats 8000000 in
private theorem cert_42_68 : ClosedState 41 238 (0x20000000000000000020000000000, 0x100000000000000000007c0000000000000000000000000000) :=
(br 101
(k 8 20 0x810870ea354a11523045c8438b717a3547d15a1b26481b22490e3046f85f8af1be374a31421b4a50d10519ba3445c9be1c46c8bb1522dc950871723543542f93e25412a6f9861aa2f4b71522ac6d8ad0b72ec9106c8b71523c8670d92bc374bb1864486e85e9be1be364a515a2dc8d05d93e3745b8cf31430430cdf1b2324354468b71762846198a1be678314d31be558d125c2f42ac618bf1a26f8b71aa36c629261ba3245f81585f27c3246c8c112a354870df24c5686f97a1822ec468b115a2f43b98a1be6786c9b64585c8b718a18a438511263046d8df1a22f4c7)
cert_42_67)

set_option maxHeartbeats 8000000 in
private theorem cert_42_69 : ClosedState 41 238 (0x10000000000000000020000000000, 0x100000000000000000007e4404000284038000000000000000) :=
(br 82
(k 6 19 0x17217232ccf15e35c6d8770af1322443787b10e25c5c8d913632c6b95a15e35cb106d8cb37c6c9661522cc5c89716a35cb70cf16632c5e9421522b45e8d934c334d1)
(k 8 24 0x3a8551862c4608d71562d435c5a9321722dc5a91616a4785c8b11664d86993a5783984d8ea2a44e8c12f419e3045d8b5162548d70ee3246182e4df1a630c649a215e2fcbd0d71a22e45f8e21ae2fc478b936c8505e8c126c4c8731a21b63449d11e6682fc679821661545e89d37c37c548b52dc13a6f9a235c5c92617a3442f8698df2cc37c37cdb23c66873192304910598b93042bc498bd1ae6f82f4df2dc2a45699a0bb16236c5c8c937cd122419a3049319e19a2ec9d15a10e2dc9107515e35c5d8ad16e449960ad32c2dc5f1861bc388669262e46b8568668e230c5e8ee1765f86f8bb2cc2a4b51a63449708d1be36c668c316a35c35c9b1222f433c6b8bb16a2f46192e1be2cc5a8cd24c35c990d716224c4b8b316a479b20cf1d41b6568df1562746190a0850ce568df2bc6582b4cb1a633c428d117e4b86f8d31b62bc3c96e35c2dc6b9622e42a46d8d12d42cc6988f16a334618db364a1))

set_option maxHeartbeats 8000000 in
private theorem cert_42_70 : ClosedState 41 238 (0x10000000000000000020000000000, 0x100000000000000000007e4404000284018000000000000000) :=
(br 65
(k 6 17 0x16e5d8c318221c478b11520cd2b4cf1ae19e458d10af1ae22c688cf32c5c8558a917215a35c6688d14a448bd05d95a35c688ee0892ac6b9261523449737c33c588cd16a2f4509b2186364698bd16e35cdb)
cert_42_69)

set_option maxHeartbeats 8000000 in
private theorem cert_42_71 : ClosedState 41 238 (0x10000000000000000020000000000, 0x100000000000000000007e4404000284008000000000000000) :=
(br 64
(k 6 15 0xcb14222c438931822cc6882d4b310a2ac6889311615a439be08533c2ccdb1a2478558b31a24b85288f1922cc6d8c112e2d4b90bb30c3045c85d96625cbf0669161e4b7)
cert_42_70)

set_option maxHeartbeats 8000000 in
private theorem cert_42_72 : ClosedState 41 238 (0x10000000000000000020000000000, 0x100000000000000000007e4404000204008000000000000000) :=
(br 79
(k 7 17 0x2d44b81b65689b1ae264cf2bc61827893162204689660a537cbb0679ae2cc5a9821862045d8db2ac2cc558d71761be1eccf1222b4cb0b510e18219ca5324304558c312e2cc5686095e2c4438569b25e86097e14a24c4b8a9166204b7)
cert_42_71)

set_option maxHeartbeats 8000000 in
private theorem cert_42_73 : ClosedState 41 238 (0x10000000000000000020000000000, 0x100000000000000000007e4404000004008000000000000000) :=
(br 81
(k 6 12 0xd116a2ec648b908b1b66b8548d1334344598ad1ae5f8688d925c36c4e8930d6364af0ab19a2fc4b8b32dc2ac4b86c8db35c388d10ad2fc36c4995e2dc9f)
cert_42_72)

set_option maxHeartbeats 8000000 in
private theorem cert_42_74 : ClosedState 41 238 (0x10000000000000000020000000000, 0x100000000000000000007e4004000004008000000000000000) :=
(br 106
(k 7 18 0x6b952334890df1b21d45a8cd22c2a4508d9162418598a11ae46837c66942478d30b31a24b86f8831b22c46b92615236468932196344588df16634c6b93a1be1be2d45b0cb10e338730d725c608b317e4f86b8b117e3446992217a22c6c8c312e19e1bca90df1746986f8d317e2f85e8d31c4364b916e4d8658ab1a63345b8b31a216a508659222c4a5)
cert_42_73)

set_option maxHeartbeats 8000000 in
private theorem cert_42_75 : ClosedState 41 238 (0x10000000000000000020000000000, 0x100000000000000000007e0004000004008000000000000000) :=
(br 110
(k 5 12 0x6d9a62c46486899a1ae4b8698d119a488698cf19642836ccd1a62c4830b128c5a89f)
cert_42_74)

set_option maxHeartbeats 8000000 in
private theorem cert_42_76 : ClosedState 41 238 (0x10000000000000000020000000000, 0x100000000000000000007e0004000000008000000000000000) :=
(br 74
(k 7 21 0x5e8a30ee29415a36c418c312e2646099e27c354a119228c529b22dc2844b8ad16e2fc6d9a61462c45e8b71b634c4f8bf37c37cb502fcab1b6224428a113e28c568b51726f8d334419e6c85b1462b45f8bd07511620c6789f1b228cdf0df17e488b732c34cdd)
cert_42_75)

set_option maxHeartbeats 8000000 in
private theorem cert_42_77 : ClosedState 41 238 (0x10000000000000000020000000000, 0x100000000000000000007e0004000000000000000000000000) :=
(br 63
(k 8 23 0x1821b2304d512228c32cd70d5142294771021821826a89114635c8b0d92b46886b9520cf2cc3387710a3542c46891e25c2cc9b12635cdf0cb0df196678d51ae1362cc6f9820ea6193e1be364598c312a5a830c688b524c2b45a8df214658304cf25cbb09517232c4b86a89534437c679261261c4658812ecbf06599e2b45088b17e2d45c8d92bc1be678b112e2d45189315e1023549f0cb2ecb70698a513a678d90d92ec6185d8c31b24984e936344cd06f8cd1b2678428f6116448b913a35cdb0ad1962dc4a8d51ae304588b916a6e8c9)
cert_42_76)

set_option maxHeartbeats 8000000 in
private theorem cert_42_78 : ClosedState 41 238 (0x10000000000000000020000000000, 0x100000000000000000007e0000000000000000000000000000) :=
(br 98
(k 7 23 0x5d8b30a22846b8b91b66c84f85f9261a4318d91663542085d0f22e44c8b105d1962346a8b9162518950d70ca3545c9361022543f8d5274c10328bd2ec5f89d1421b2578658bf1aa21cb315a26c5c86c8d5176518b725c2bc5c99e3746885b8631b6182518591321422b45789b2243c8c31b2344cd)
cert_42_77)

set_option maxHeartbeats 8000000 in
private theorem cert_42_79 : ClosedState 41 238 (0x8000000000000000020000000000, 0x100000000000000000007f2200000404678000000000000000) :=
(br 67
(k 7 18 0x126364688638d132c3249f156142364228cb26c18a15ccb11c2e8688c51863a8558ad142344d719a19235c4f8cb15624ca704e9421ae334d11b21b23386b15a2a4588c92f43443d8430be35c2a49b0a918e5597e0cb2c4508b914e30c548931b25784f8a71a21dc6e868926364d505a8b932c6189719a2b46a8930cb26ccf)
(k 8 20 0x1ba3145f8751aa35c638598bb17e2ac3084f8ab1762f4a10c935c688628d11ae3245f0cf1a22ac6b94e1422accd0c31ae6c8598d91a26e91e15e364558d719e3446e8668a918e2d46a8588d929c33cc91ba3d9361aa31c5e8c51a22ac5483d93e3245f8d715a152324688fa28c324398d11562fc6b8bd146658678c51a26692e09732459830ca12f4518bf0c919e2a44d8d732c558548a10ee2d4bb0a719e2fcd51ba31c1ae558c91aa2f46e9a21923545f8c50ee344569b249816e374d935c314b114e2e46884d88f13e29c4999216230c648ea1b224c4e8ab1862ccbf0b11b22e4538c535424ca90b913a3745a8ab1662c4374a7152658658b71522c4648ab08f344568d52f45d9221762e45a8ad0689922ec5c8b52c45485a89312e1645499613a638628ad13e3a85d8d133c558b30c93342bc6787319a5e84e87919a2e4d50c918a2745a8cd1aa17626cd10d127c6e9ae1922b46b8bd36489))

set_option maxHeartbeats 8000000 in
private theorem cert_42_80 : ClosedState 41 238 (0x8000000000000000020000000000, 0x100000000000000000007f2200000404638000000000000000) :=
(br 66
(k 5 12 0xbf0bf172648911561622acbd0d933c6883245f95e5d82f8c3176284538cd12226c559ae1666e8cb)
cert_42_79)

set_option maxHeartbeats 8000000 in
private theorem cert_42_81 : ClosedState 41 238 (0x8000000000000000020000000000, 0x100000000000000000007f2200000400638000000000000000) :=
(br 74
(k 6 13 0x6586515a1e45b8a71a20e61f4478912ac30c578cf1a25e84d8a71a224c5d9aa1a22dc618d51725f8588892d43645387b10a1e4448631462b4dd)
cert_42_80)

set_option maxHeartbeats 8000000 in
private theorem cert_42_82 : ClosedState 41 238 (0x8000000000000000020000000000, 0x100000000000000000007f2200000400238000000000000000) :=
(br 70
(k 6 17 0x9515227c3e9962b46788f162284364679721525a85f9661962f44b88933419a598cf0a110e1145b8c91364f84e8cf2142c495374192538dd1722446c9aa0cb2f43e8af17e2b45a8cd16e354d7)
cert_42_81)

set_option maxHeartbeats 8000000 in
private theorem cert_42_83 : ClosedState 41 238 (0x8000000000000000020000000000, 0x100000000000000000007f2200000400038000000000000000) :=
(br 69
(k 7 20 0x6b8c514223c5c8b10bd1625986b9361920c5324b928c10c358a71ae25c5985e8ae6586492614226c448931ae2dc2e4733442cc6b89316e2345f97617a17a2dc3a99224cc70b116e10a1f44e85e2242c45b886344638951266e8314479922ec468dd15e2e4374638d715e2e4cb0b73643246e8591b2344469464f82fcd11622e46e86e8d728c579561723445e99e0a12542f8bb0b31b2578790af24c4686c90e1b24d8d71ba6a8cd)
cert_42_82)

set_option maxHeartbeats 8000000 in
private theorem cert_42_84 : ClosedState 41 238 (0x8000000000000000020000000000, 0x100000000000000000007f2200000400018000000000000000) :=
(br 65
(k 7 19 0x638cf15a27c2883246b9261d4678cd0ee688b91461a21845c8b60d71924988512a488688dd11a2246b89b18e2b4668289922448b1861525e8578dd1522f4458c31726285e86a99235c5a8c518e30c6e97605a8a30d22e4ab344618911762a4468890c51525e8678d125c2a49f18e35ccb05b92213a4b8a31aa1ae4d85b8b911a3246e8d522c6585b86127cd9)
cert_42_83)

set_option maxHeartbeats 8000000 in
private theorem cert_42_85 : ClosedState 41 238 (0x8000000000000000020000000000, 0x100000000000000000007f2200000400008000000000000000) :=
(br 64
(k 8 20 0x1361e4468950639922f4ad13a1a25088f0509a2364a715211220c5688f19e558364d118a31cb106c9162ac5087719a314649720b717a2ac489a233c4689719a5186e83d88d1ba668ad0ea2f4488a31425986e8ab08f12e2ac498a12cc5e8cf0ea20c3649b0bd23418e3399228cc306c96233c518d117a334334ab0a118a224678ea0bd1621ec518a72746c8751123146792a1a22ac66972658538558b919a30ccb0d114e518a90c92c4468b32d42a4538751223445888b17a334d50b51862b4678a9156374bb)
cert_42_84)

set_option maxHeartbeats 8000000 in
private theorem cert_42_86 : ClosedState 41 238 (0x8000000000000000020000000000, 0x100000000000000000007f2200000400000000000000000000) :=
(br 63
(k 7 18 0x35c3644a8ad1462a45d8870e65e8970d116e6e821c689ba2d43988f12e2f4629620793645d8550cb2c44b9861b22846585989714232c770cb22c364408cb19a5188311e2fc548a72e42c45b8931862f46c98e0cb2e4548cd1a226c5d99e1b2284668b30b329c5c8dd12e6a8c9)
cert_42_85)

set_option maxHeartbeats 8000000 in
private theorem cert_42_87 : ClosedState 41 238 (0x8000000000000000020000000000, 0x100000000000000000007f2200000000000000000000000000) :=
(br 82
(k 7 17 0xb332c679ba1ba6a82c4dd12a2dc6794e31c3741e4cf11e3643a87d3243745b8a31aa4b833cc91762a4598d92bc5586e8b90b622c558bb2b45f8648ad18e1f45f8bb16a6b86e8cf0f62a4518ab1966682b4c91b22cc658952f43245b877102254668d516a126176648970da3345a89532c5586a8cb1925c83485715a11c398b72f4a1)
cert_42_86)

set_option maxHeartbeats 8000000 in
private theorem cert_42 : ClosedState 41 238 (0x20000000000, 0x10000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
(k 8 26 0x13a5c8e118217e2ec388d7186384790c127c5e8b706b972588578b711e35c418b32a43845a85a8870d24e8a90de1e4384832b42a4418618832746086d1aa68830c6b8ea1242f4730c31c22f86196a1c2578d919e354890c11621e45d87119e2fc688a917a648578bb16232c688548bf1aa3c8c92542f46c8b718e30c6a8771062ac3545c95e16e30c5e8ad32c910cf1863245d8e11663042b4608912a4588488b12ac2c4d72342e42e4ab19e6285c87b16631c488628bf16c6a89715a15a418b50e1192558cb19e16a6b9161522cc618d11b23843843c8c711a568cf0c93046590a18a2245688f14e28c5d8e11a226c5c8c30d51963846297e1865e87098e408344708b32b44888d1be32c578ab0b91a24f86f97e26c5b8c51021c2344890c51a2548cf05c9be64826cab172324c10d11923045b9aa0f225c6b8c92f47d06896e304628d51ae6681726b8cd18e4986b90a2f4648d50c9176578d919e2cc99)
(br 112
(k 8 23 0x4286f3042dccd0c119a4e86088b0e6274148c31dc6d89510e0c53a4618931b621c558b913a27c2fc628ee2dcaf0c12d42cc4d84d90e1dc234649522644989f16a6c8598b719e1b22c49d0cb24432c8519a36c16e6595e2d4568d12943646085d99616e294438c52bc5a8ad1b64183a4a505f1cc2947b16619644832cd92e46285788516233c4d8b514a2e4659823247f1ba1820992bc6099a19c4389d0b71e43f8d90c11b62bc55865192428950c12d45c8d11ba4785c85f0b915a27c548af16a458cd0cb19e364891561b22e4b317e0690c624c388bf1526696e09f304668b73146e8d125c3042284912a2045c84a93623c558850d11722ac970c113e2fc5c8db15e598b71ba518d7)
(br 108
(k 8 27 0x2e46a8951941025f8611823a43d8d321c1944a89617e204730d312a2b43a8b11765a8748cb1be31c5f8569162dc4a8bb1e4304749ba1d227c33cdd21417e6e8970ca354a30538c134c678b71762cc2ecbf26422c2f88f0861845987510e12a6a87b17a37c5b9361d232c4b8ad1522646e8bf0d61d4678a31760be1d49b0cf3548d0dd19e4483a49717634c4789511a132568891ba2cc2b4b72946886f86f14a25c26c4b8a7166254d304b99637c638f22dc689221ba3a4548bd1823443745a93e2c41ba2f88b18e2a45889617a4d89116e3546f84a8bb112344468b52948308311229c4783c8df17e2cc9b13e31c5d99a17228c598b719e12e2746a8cf1a22dc478b514a4385c8b305a1ec5a9360ad2fcdd18e4985b8dd1622a4374990dd22c498911aa3342dc5a8df15a4485d92a648e7)
(br 104
(k 7 18 0x1ce2fc24c2d89b1722fc719166382444f9ce38c6d8bb1ba31cc10c11ce32c6290a18e304738bd1622945f8fe116244738bf21c3045b8991d22fc618bb18e38ccd04199a19629c6398219a2dc638f219a3f8d71c6448638c11222f4528e91b617631c6199a09331c6697e4e86386d8c33345d8438bd26c5882ec912ac2243c8c32dc32c5888711e4186697e1824f86698a18e568d51c6518638bb1ae548c9)
(br 102
(k 8 25 0x304e914e30c4d8619220913a4610c31e417e2f4e920417e749521525b85b8d51863883048f1aa2cc618fa0af2cc648e92e42bcc70b935c2cc6384896e0bd26c630b71ac3885e90223431c7b16a0c73a4831aa35c738c32240b323c6393625c1e4810791c4204598fa39c18e749722ec619260a917e34c7393e24c5d8d516e30ca30b708a19c388771ae182448811221a63045790a182418d536c2bc49877176204488c1093214304a317a30c6993a182274748890e217e408749721d23d85d98e354990931d22bc548bf1120be4f8bb0852442ec6d9021724c8b71ce6284e8a91b620c3c8990e2244608d318611e2d4578c70e22646191218236c9b1ae528e3)
(br 100
(k 8 26 0xaf16a39c6186f9622dc3545787d176304678a926c0c11f4a91862ac588b519e41834c9b1c41ce2c48f1dc1ce608bb15e37c588b50e25386f8e719e38c890bb10a35438ca919e39cc50579827482ac679822dc26cdf1d24b8b90d31be184748c51c61c45597a2fc2e4498891d238c6187b0df1c6548730d312e4295a1a64a8182698bb26c448df10e29c1d4718891ac118951723a434cc50d32a42ac7197a48839cc116e2b45c8bf1aa24c749320c21c45c8cf1621564b8e935c1a6258330c624c558538bb1ec4c8e915e2e45f8b70ad1726f8479ae458dd)
cert_42_10))))))
(br 117
(br 113
cert_42_14
(br 112
(k 8 28 0xbb15a1b237c6791a1cc3a86c8bf19a458dd0cd19e2fc7b02e8a90b4218b30962e46e91217e3e8d50b918a2f4558ad0de2cc6e8bf2542bcb105f99e3645d8a91ba4c86c8c31522cc30cb119e2fc8706b19e2a45c8d91ba4d86289b15237c5f8b11b230c6590a17e648679a60648d6254c51762cc428b11ba34ca30cf1522e46c85d96615e2cca10d928c6494a0c50ca1bcb71ba25c518b31a62fc810b11362ac5c8a915a1965d8dd18a2d4608df1924183748b1b23544d8c30ee25c2546996e19e30c3b8b71aa1aa3a8cd13c2b4810b72a4598578b712e374bb17e1762c4df1923f86789b17e2745b8bb16617c5c87d1ba3248f04397a1fc4a8b71be2ec3146e9021be598a917e2d4910b718223c6c8d515e16e4389b1963746f8b30b3244648488c92a42944d8dd1923645497618a3746f87b152324bd0d52c493)
(br 105
(k 8 24 0x1a27387715e3545e8bf15625c19c608b911a25c7f0b71aa1e4b30d52c41242f46a8b925c20c6e8b323417a2ccaf24435475314166468751322c46d8c70b918a578a50c530c5b8bf1a25383a4b91521c4608a51062fc5e8c50e91e47399e17e2bc6a8b118a1a26e8738fe1ce3445f8fa33c870af1ce31c6a8bd1521b65983a4648be6286a8e91d42e4748dd162569360c91565e8e705997a6d86292a13239c5c8c91dc4088f1a229c2f4358a72fc2fc408db33c324b71aa5182f4738b933c2f44b8e91fc578ad1a22fc598dd18a15e589420d531c518871562dc6783893623c538db0ee2645c8e907499e39ca10a7344598678d12fc548508d13748b0b110e3046487d1662f4508dd1d265831caf196264598b710a39cd7)
(br 101
cert_42_18
(br 100
(k 8 24 0x18e3c84d8ab0de20c4389719c36c588931122e4af17616a2a46a8bb2dc39c5b92a1ae608bf0df1ce0b936c6395e2dc37c5788126c31c2e887102224608a51323a46b8b71ce3585b92a17a548b117e4582dcbf1aa36c739b21ce2dc448af15a1d4438b915635c588d528c3644b86510e35c16e518971362ac748af22c548d112a39cc506d16a22c4c8459522045d8498af1ce6285696e3045f91e0e715a6c8bb1b6668518890453143689516e2a46c8bb1822d48d)
(br 99
(k 7 22 0xab1a2124618b31aa1d24885e8911663b88915a1d23749916e14e37cb90b31aa24c538bd2940d4438ad1724d84c97e3385b8c514e2cc4c86a8dd1dc2cc6e91219e4d8589725785c8d516639c628e90d5132418314b121c2047395a2fc2b45f9a22ec5a8a923c4b86f8ad07517a3b85e8ad1ac4389911e2cc2e48306f8ad39c67962354748bf15e4584288716625c4d8ab15a2945a88b1b637cd7)
(br 74
(k 8 27 0x3141dc3487b11a2646c87f10e20c588bb33c29c628cf1d26f8dd0499aa33c3e88d0e937c37c831b2578678831b23448b0cf1d236433c6e976344970688df0d2234bd19e354a30c51a21a237c449aa0e92f45d86d11a2744494e2646795612622c558a91be34429c678c128c37c831b26d83a45085b14a24c5586f354448629b228c608910bd36cb30d515236c688c10df1b633caf16673836cbd1b239c5895a19e36c6896a0b11162bc4c99e36c518ab2e43a44c8ad16a2e4598df1b65b86d86f9a22a436cb50db304598dd0db2dcbf)
(br 75
(k 8 21 0x17a29c678678bd0cf18a2ac288b91aa518ce37c4586a8679161b23546e8df19cb10b31162c46f8c319e3645490e0c519c5a8a91722a86e8cd2b419e738c318a17c3f8dd1be2b46690619e3646a8bd0d930c17a678b31dc3d8669567486a87489b15a3544c88d2f42b4358b91dc5b8c31b22ccaf0c306297a2042e9aa33c7386a8991423a4b30e719e2847703b9aa368cd1ba5d8518ad1d22e42d4771aa19a458df35c1dc4586b14a374538df0fe5f8d1)
(br 106
(k 8 21 0x23c498d70ee15e29c589220f61d4608fe2a424c488471521cc3b8e7204374618c116235c830e915e24c318608ee35c598c321c2a4248b31261e49b0598e924cb506198a2a46b8b32dc2a4688b31ba274538b11023a48906b9ce14e37c5b8d724c3a46e8a71dc418af22c0b31766285617c26c790e92042748b18220c224749522d48d0b3162374618af1ae2ac749321663a424c711221665b8811ba2bc2f483162508498af1862047389b1ba3442dc870bb20c2c4a10d1304a50b316e2445888717a39cd90439662045e8e714e35ccd)
(br 61
(k 7 25 0x36c5f0f21b623c5088714a2a4450cf24c1ae4d89e2b46e8ab0b92bc29cc30cf0fe294548c60a736c6b8ab1521ae678ee1ae1b62c4cf172364568cd22c2345886099e26c5498a14e2946b9be0d737cb70d90ee314314a71ba3a4bb0cf1766886d8688d629435cbb0990725387f0db1ba4597e18a35c678770ad1b6458cd39c3046f8e90df1ce2a4830ad17e39c318f21d2628628df2c46c86f8cf24cbd)
(br 62
(k 7 19 0x36ccf0ca2cc28c568af182738578bb23c294358cf1762a4478ad2fc344df0b11861bc4985f1822b8304e717e30c6f90a18228c6186d9ce2b4588df21c33c4985f16236cb50df1a22443f86091e2fcdd0a11a22cc6e88d0bd15c2b4b533424c6e84991e1fc578b53a41262bc8f1525c86e8e70e217c258bd0df28c4686b172628334a31d22e45f8df15a314d7)
(br 63
(k 8 23 0x3a46683f15a03b93a294d91522b4b70ad12c194528589ae3182dcbf1222c45d8cd14a2b4570b71422a45d8af0db35c588de1762bc588ad17a4982b44696e2c45e98a16235c498a31762bc35c9d0e226c628588c52a4cf0470b624417ccd15a448294a115e2cc5887518a24c538bd30433c4e8bf19a2cc608ad1b66183a4378652fc5d8db19a29c5e8910aa2b4d10c112630c588618b133c14a6c96e17e33caf09d3a4344ad18a4383045894e3343b8c510e1d26c8b71666e8294b714615e6086d1ba22c548ad0b13146685b8cf24c33c588a319a5086d8cf30cb906897a146498a10c32ec6b8db1d26f836c2b0be24c37cc50c530c314ad19a2ec1124595e2dce7)
cert_42_26))))))))))))
(br 116
(br 110
(k 8 31 0x8d17a2fc678cb1022e42bc5b0b32643989b15a2ac2bca70cf17e1f42cca71864b8b508112e1c45a8af0af3043b8c917a1cc708ab18632c851ae0cb17c669b217e3943d8b11562cc334b71c235c9f0cd18235c6c8e10d932c5686096a4e87284e8991cc5a84e8cf16c628bd1b230c6b9060af3345e8d915a1b2538b5162394890b315a16e2d89f0e619a3947918235c6c8bd284304588af1ca15e2a8bd0e51f41b4429061ca35c6c92e2745a86c8d727c394c90e52ac708cd22c3645a8a70f62ac5c8bf1ae1b2508bd19e324a505f881034338c917a33c394970cd22c2f4578c91c23f8b51863646b91e1b23345f8e115a2ac314e516a30c910678be196508a51c24a85787f1666d8d5)
(br 109
(k 8 25 0x5695e2f43687b1762fc5986987b17653834caf17a2ec7f06b8ad2bc5e91e0c71c235caf24415a648911ae2746a88d1723846991619222c468e11a62c45990a08d1922f4c11a62b46a9422942ac628bf14e2a42fc6291a3846b92617e29c3688f142264678324c71824a8a50a1274568bd1c2418588c114a29c5b8b911a2b4708d327c126638bb19233c528ad11a3842dca918a2f4810c91ae2345b8a51c2448508468a706e254598a52144f8508d32742fcaf0a716638c6b8d51923847f21c17e4e9961aa2ec658c70d51fc478ad0de24c5e9b21b223c628a90d921c34ca71662ac658b71ae3249b)
(br 108
(k 8 29 0x2745887b13216e5e8b918634c14a2e4a723419629c599ae284628d322c568568ee0b32944889915a2345d8c314e2f43989b08e13a378c51a61ec728fe0a50fe2cc7916a668d50cb099234668d516634c5690e11a1aa5089113a29430cb308d1a64a82d40d0ce538a90bd3442344e89b35c5886198a3945691e19a274388e51aa16e5a85b97211a30c608b51a652830c6f2f42745c95a0d71344d8170e22e4599621aa2f4669761a615c588bb1862cccb27c17c3546b8d3274568a70b513a2c4548e515a4785297a3449705388f1aa698cd1ae6386a8d318e0da15c4c8b1196134408c713a3547293e0b719c4e99a162394638d51fc31c6a8cd23c2746087114a334bd18a418334b31760b5142668a71ca2b48f0b127c6288318e25c6b8d511a498e7)
(br 107
(k 7 24 0x5887d15e1323f8850d129c1ce538610d61fc588b717232c9f11a0ad16a5387119217c578598d51fc659161a24d84597a0bd1c45a8af16e34c9d04f96210a4e87514e344870b917e528598bd13a508738d11562e44e829c9f2946a8bd20c34c1625798e4785892615a7183788d13a2e4528bd33c344678c316626c4f88d12e27489)
(br 105
(k 8 21 0x16e31c3a8549621623f8771a233c668588af1c232c5f8cd0c22643b90a07915a31ce710a2bc9505f99e1fc638b519a3444a90e0cb2945f8950ee264708578bf16a538678c315e5894219e0ea2d4a70fe3445f86788112a2e4a51c22b46691e1ce23c558ad0569ce278cb0528ce3f8cd22c0e22043d8c133c5885687f142458cd1c24685d8538bb10a32c33c3b16a21c3d8ea1762648b1624d823ca513630c4889911a384558284cf2b45a8af0d117e2b46f16e32c2d4c70d117e2b43f89116e31c6589911a2d4a70b52c49f08515e32c5886a93630c3186d1a21621d45f93e1723548b0b92441723b89f1821b48d12a628e5)
(br 99
(k 8 23 0x811c61ec33c718630d61ec5993a17e38c6692216e73838caf0fa1865685b99a274890ad29c39c598c314e2c4970e30d61ce5f8b914e4f82644895e6a8438b713e2642d875162184b505a90a39cbb0b115e2645d8ab14e14e618ad32405798633cb139c728b508a15a648690ea29c6292a19a15e324471c61c633c4f8ea0fa3b85789f19e538728cd1322e4bf0e52ec6a9260c319c33c4e8b51aa2a47287f1660fa499622ec24c5d8d6126408738cd17e3547198a1ec8f0588ad39c328991722d41dc970ab16a538c90648b539c5791e0fa25cd519a458668ab17e2742286910e13a5c87b06f0fe2fc930ab1ce588718750e21fc5393e658e1)
(br 98
(k 7 23 0x728b117a224688c91965581e4cd2cc2cc910b31b45c8669161fc3d85c86d15a7184088b03b8e13346892620c102668e10fe20c9b1622e4728e33041567294e19a26c2bc4099629c718b92a41ca38cbf1661c65b8668af1521ec3688711620ccb0e52e49d0648ab3945392a0bf034338e71c619a4585788d0c22c47f122324538498af122598c31a2478d5)
cert_42_37)))))))
(br 115
(br 107
(k 7 26 0x388af0fa2dc3349b0b11821c4629223741bc5b89b1ba3f8608af1562cc6e91233c3446791e32c3046883b18a2bc5894e1a6468e30608c63846189116a2cc7194205889a378dd16632c6787114e3447192e18234c3c8e319e3746691618234c598e319e4386089918634c588e3214304538af09925c718609a6374830cf1c6518344c12944982c8e11622f44c8a30b517a698cf1ba4f8db)
(br 106
(k 8 26 0x608a71b64a87b0c124c708811121be3743048317e16c368cb1b62046991618a2f45b8c11763f86f8b11ba3846086294e17e1ccab2441e4368bd116244399520f2314678b91a62442e4a9166578558e11662ec29c5e9522246e8cb18a46817a698ab24436c890d32a46e8489c24785d8588b937c548b327c34c478bf0f233c708699822e42ec698fe1a6578890b91765494a14e2c4628db324304698770d31763988f0a913e2fc7f0bb126578b91ba384679321be36c648d316632c6790e0b337c3f8cf1623244d8db28437c418d31c21fc37c930b327c1f4628b313e2344c97632c970cb15223c408bd112284cd0930f22a4d1)
(br 104
(k 8 26 0x288b30da34c5c8a516a2ac5f8bd0951ca33c6d8bf172294648b310629c4f8d332c4282fc5387f0b23845986d32ca90bf0a917e4f85f9160fa418e53040b50ac2f96e106394c11522fc2fc588b331c678e123c1a61544f8b91ca6590e18e34c728890fa384598638bf1a6558a715236c9105a8bf1ba384cb16e2441e45c89110629c2f8a91ba18e5598236c930e516e26c7088519e36c9907f11e2fc132248fa16a34ca50e533c14a4593e1ca5b8bd28c14e27cd316233c7289b1661a62ccb51c210a2d43e946182548bf28418e244729826282d49b05f214488871321825e841942374cd)
(br 102
(k 7 24 0x569021ec2c86315e2d4558c30a7136728cb17619629c9f0cb1dc30c5a98e0e532c5388910e548518d31563045d877152374990d31562a4bd03e8df132608c318e26c8f01d4a914e2ac5685132c5d88911e26c4c86918662814e2dce5176314cb11221c478991922a45c8bd24414e548650e625c418dd13e2645d8bd11e3148d077152394558c51022e4698bb14e0ac2049f11a508e3)
(br 98
(k 7 21 0x728e31c21ca658df14e16622c5f8bd14e1be4b8588ab24c718bb2a4384af0558a932c5d8e11c62c427c538fe1b4578df304394709363242a4538b11862cc5d8c936c3946f86f93e124548a712638cb906f9521be2787f0c925c618598c32bc638b91c63048f0df1862ec71871982384a10559824c85989303625c5789b1122ec238e51c2304388728bb18231c569961ca4c8368af2e42e45989329c2f4a119248832c488bb3948d)
(br 75
(k 7 23 0x33cb12ac518728df24c33c729a6384192608ad19e37c699161be2e45193e0e534c5896617221c4789b0fa2344c86f94232437c631462bc428791c21be598d330c162618e112228c304d311a374e30bd1c624c648b10d322cb70609a633c728e11362ac538b316a374bb0e317a2cc5689b19e2ec1a4648ad1665887195237c7098e04a2345a8e50fa1341345c8e321c558548b92cc37c698e11824f85a8e131ccb)
(br 76
(k 6 14 0xc317223c488c90db27c6e82ecdb1925e8a93940ee2244f9c2284578c90e32a4558dd0dd1ca27c559621765e98217636c38cb915e1fc5b8ad192394d3)
(br 77
(k 7 14 0x5c8ad14a2845882dc568578ea384c732431c708b5192518648e533c2c4568a313e33c6d8b9192394cb0751b637c6588b13e2cc5a8e534c34c6f8ab1ca5385a8b318634c508dd2ec192638d30d319c2b45b8e124429c618cf192294399462ecbd)
cert_42_47))))))))
(br 114
(br 104
(k 8 26 0x3746f8c71823541be588b926c2dc5d8c31c24c82dc9916a126384b115a418810df10233c568dd1664286e8b129c3745b8b51aa1ae4185d9c229c8f0588c72b46f8cf1aa4e85a8e11ae548708a718e2cc678dd1b24486a85a96e2cc638dd2442b46f84916a2dc678304c319e2dc830b33749f0cf1663745b8a70d92041ae498b32c46a90e1261dc4d8911c235c3846b8b61ba2dc4706b8dd214831b24586f8b71763549518a08126c358771223846b8d50d729c374b72842e46189b112304538c716e33c6c85b8e1284598d528c1266f87d18e30c172518df27c6784f8bb19e508204df18e458dd32421c6f8cf13a20c5085b936658658990ee284598d71ba384cd)
(br 102
(k 8 22 0x17e2cc3c8e11862e42a45c8e124c17e618e10e12b4144598bf2a45c8c51ba488608af196428d70771662b46b8dd1aa5382acc113a1822ac6d8d7244304a90db204304b31724d86d8c30be2cc548c10b31ae3e8c51ba4685f88d1ba2cc2cca914e1ba6089b0b93148f0c316e384628ad13a2e43145c9022bc678dd25c18a618c114e2f46a8dd1ae2e4990d70fe20c4e88f18e25c5789914e2e46a8e118a374890ab18a30c4c8a717e18636cc10db2a45e93e15625c6789918a3845f8a70db19e5789f0bd1b633c4c8bf1c24d85f972374a10d50fa23c678b91ba648e3)
(br 101
cert_42_49
(br 100
(k 7 21 0x37c3d8930df22c618e11562e437c7096a1ba3142fc5595e2e42fc771c61721ac418690ee2245788d156458379c2172619461222bc438df112314a706095629c3146794622c578d91265486e8bf182182408cf06097e37ca90df2e45a8a71c64f8708dd0b5186608b92542546e85598a25c58827cdf22c718628e12345a8398912a437caf14e4785087d1522bc6f8bb12a2346c9aa1aa2bc5c8cf1ba4c84c8bd11e29c6a8cf17e384c7)
(br 99
(k 7 21 0x2c414e6d8b93745b8c50609722b4518cf16e2ec628dd1022c4579061ba2c4718d722c10238c579061c46e85113e2dc628b117a2cc9106094e2dc6195613a2ac2ac6b9262bc628751022f49b12a0b135c4489915e6a8354c11725f8e1)
(br 106
(k 8 20 0x25c708608b11ae498384bf15e4d88f2e46d8990b916e23c5d8bd1c20d49f0708e317a4f86f9362c42e46d96e29c13e708c10e629cbf15e1ae38c538e1274a107197236c36ca122c2c46b89713e23c4d8bf0ee36c1d45786111637ca12ac172304a105913a27c1c8db176498790db1c21646907092638cbd0c11764c8fa33c1822dca11b238423cab19e4684985f9561ec6d8509223042849f0bf1be4d87717638c2ec5895e3646792a06b926284ab17a1724f8d914e33c890e116a16a3049b0e329c2dcb115e33c87)
cert_42_58))))))
(br 113
cert_42_68
(br 112
cert_42_78
(br 111
(br 109
(k 7 17 0x15230c588ab10234c2ac950d91aa4682fc618ce34c910d315e2a4558c721c0b3114d315e428338d310a15635491196418339121a2324628a315e2b4448ab19a458354688a911a1cc568c52fc578d3274314478bb0fa244618cd1a62ac5984e9aa5081d4428a907a144448bf11e648d919a1f4598ab13a11e3646a8cd284a5)
(br 105
(k 8 20 0xcd17e29c568bd0558ad2f42f4cb166488578cd1ba468598d114e2ac6790a14e1dc6a8970a719e51902172354558628ad1862dc3a87d2446885590a10c2cc6d0c517a3544086916e3449711a5886488f0ea2cc2ccb111a29c6793e15e244658d715630c668dd26c27c488cd10216e6884f8d10be5890e11e2e4438a711a2c44f8b70c50ee1f43289f16e29c6892e2b42f4ab15e16e23c538ab1a2518b31ba5085f8d519e2e433ca31ba5282e4d51a2214508dd0dd31495)
cert_42_87))
(k 0 0 0x0)))))))))

end Case41

namespace Case42
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 42 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 42 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 42 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 42 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 42 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem cert_43_0 : ClosedState 42 238 (0x401000000000000000040000000000, 0x80000000000000000000d0000000400000000000000000000) :=
(br 73
(k 6 20 0x8f106224b71560f24d8670cd11e5385590e28c5a8e90b131c2b45f9a63745486a8dd1a62d49f0ab2cc5c8bb)
(k 8 27 0x5683a8ad1761e45f8b50b31ba3e93615a2ac588b719a15a538dd23c1d2438b919a3246e8b31a64e85f8ad1621ec688ab19a2ec990d316633464863932344678ab17632c6f92a0bf26c1eca716a0b926c7513a264678cb0bf132558bb23434c688cf1ba2ac4684d97e0fa3349917632c8506592a156748dd1a21a25b8bb20c2fc3388f1361ec598ab1ba1565c9461d21ac188450da204678b911a6a86482f0862043588f1be2fc3246688f0d63c8334a70d64189513a28c5a8cf15a1d23e8cb0cf1565c8558609361e4419a218e6e8249a64484e8b312a2c44d88f0f6354678cb1723745d8cd22c17c438a30d222c304831361f428c588c12145c8cb0b93546f8cd16e2cc5d93e0dd22c418bd16a2e46689b041136354668b92cc748bb0dd31ca90c714e21c6f83e93e1dc144b708714e468639320dd17c458b71a2418438dd16e648a91aa33c91))

set_option maxHeartbeats 8000000 in
private theorem cert_43_1 : ClosedState 42 238 (0x401000000000000000040000000000, 0x8000000000000000000050000000400000000000000000000) :=
(br 115
(k 0 0 0x0)
cert_43_0)

set_option maxHeartbeats 8000000 in
private theorem cert_43_2 : ClosedState 42 238 (0x401000000000000000040000000000, 0x8000000000000000000050000000000000000000000000000) :=
(br 82
(k 6 19 0x31c10c5e8c70d62ccab1a623c498668d11962345892a18e34c49912354568639722a45a8254d31be334598b727c6e8bb)
cert_43_1)

set_option maxHeartbeats 8000000 in
private theorem cert_43_3 : ClosedState 42 238 (0x400000000000000000040000000000, 0x8000000000000000000051954001404051000000000000000) :=
(br 76
(k 6 13 0x37c6385a8df244438db0268b532ce709318e2ac3985592216a4f83d8b32b4d316e1a62244f8b715633c738d52fc354598b717e1f4438db19e748658db17a578bb)
(k 8 21 0x1aa30c468cf1961c45d87d1ba2f432c518569ba34c4f8cf1561ba34cb50d31ba39833c6993a27c6d1aa26c0d321c558a739c5b8dd1aa26c26c558dd174748bb1f4468db1be608658e71aa15a6f8e918e36cb90df16a30c6a8db0c139c196274872ac37cb906f8e24d838c5c8e24f8d30d51d236c718b717230c2ece71f428c5c8c71ce30c5a94e0d31861645f0922e432ce316e39c5d91a374b106e8739822c4374ad34c5c8df05690e2c45a86f91a0d317c7d11627ccb0288b50d6658ca1ce2e4db03a8b537c698a730c57830ce31ba2e45898e15a2c4359aa16232cb70450fe30c2d8b315a374609d22ec6792206a982738c319e38c6d8678498cb2b4368db34c1a62441e89b3046193e1a61a44189f1c66e839cc118e2e4618dd2c45f867819e27946244718b114e1b4d31aa2fc6d96a2bc24c4d8af0bf1b65a9be1ba354568c13a489))

set_option maxHeartbeats 8000000 in
private theorem cert_43_4 : ClosedState 42 238 (0x400000000000000000040000000000, 0x8000000000000000000051954001404011000000000000000) :=
(br 66
(k 6 15 0xd302ccbd34c578b719e3549118e13e36cc105e9a62fc348c318e354478e72c439c698af17a4c82b4539a631c30cd51462bc5e8dd3a45d8cb)
cert_43_3)

set_option maxHeartbeats 8000000 in
private theorem cert_43_5 : ClosedState 42 238 (0x400000000000000000040000000000, 0x8000000000000000000051954001400011000000000000000) :=
(br 74
(k 7 20 0x34ce30be29c368b31ce1ec558af16e31c186718c706f986458690f61b44d8ab16e374b10b11c636c6e8ad166448cf0e70b10fa21cd31162bc990638cf1245b9d21be30c5a89f16e2b4718a30e32f4578cf32c31c5e8db1ce5c8bb)
cert_43_4)

set_option maxHeartbeats 8000000 in
private theorem cert_43_6 : ClosedState 42 238 (0x400000000000000000040000000000, 0x8000000000000000000051954001400001000000000000000) :=
(br 64
(k 6 21 0xb111239c518e317233c4f9822541ce2f4d319e4c8c30ab12e10e6987311a30ccb0cb1ba748bf1aa1725782542e8bf14e156588c334c4b8af1aa5a8699b616226c578db1863542cc8d0931aa36cb51d26f8bb)
cert_43_5)

set_option maxHeartbeats 8000000 in
private theorem cert_43_7 : ClosedState 42 238 (0x400000000000000000040000000000, 0x8000000000000000000051954001400000000000000000000) :=
(br 60
(k 7 22 0x4f86d16a204e719e658a713636c6e85e8b51ba2b4618cf0ad19e37489065962244568dd1c42f48511e17a2b4990bd2546d9a62bc2245f8991b634c38cb110a29c569be0cb37c498af1b6374739720db1726f8e712e32cd50569a62f46e8d515e7486e8af2dc5d8c7)
cert_43_6)

set_option maxHeartbeats 8000000 in
private theorem cert_43_8 : ClosedState 42 238 (0x400000000000000000040000000000, 0x8000000000000000000051954001000000000000000000000) :=
(br 82
(k 7 20 0x2fce30bd1962e436c7192a6f8cf1860bf1b66f96a1962e44f8ad0ad26c6f9823a40f23a4ad1661ac5584991a21c4d8659122fc718678bf2d43a4c30bd10e2fc9f12a6986389311236c6f8e918618e5c88f0d31be27c6d96a1863a4698db274b10479a66e8bb)
cert_43_7)

set_option maxHeartbeats 8000000 in
private theorem cert_43_9 : ClosedState 42 238 (0x400000000000000000040000000000, 0x8000000000000000000051950001000000000000000000000) :=
(br 98
(k 7 22 0x9928c498bf0f22c4d31a4558568bd1621be5f8db1aa39c5d8fa0e30ea17c3d897166698df11e36c408e716e2f48702e93e2c46d9722bc34ce904b9a6304368608f22e45588b15e2eca50b113e22c748a316e2cc5e8b9102354578e717633c910b515e6e8518cb1161e4598af16e1c65f8db19e2ec95)
cert_43_8)

set_option maxHeartbeats 8000000 in
private theorem cert_43_10 : ClosedState 42 238 (0x400000000000000000040000000000, 0x8000000000000000000051950000000000000000000000000) :=
(br 84
(k 7 23 0x5c8e71ba1c62d4588c10bd19e304738b527c2f439cc11621ac970bd19e4d89318636c214738b520426c5e8db0db10e608991d22b44a91e19e39cb30e91263747194a69821c389a62040e910cd3304528b91ba2542b4618dd12a4d8748dd1ac588408e61c626474922638698c72fc5785796e2ec2cc38cc717e30c578bb1a64e8608b31c62d4d5)
cert_43_9)

set_option maxHeartbeats 8000000 in
private theorem cert_43_11 : ClosedState 42 238 (0x400000000000000000040000000000, 0x8000000000000000000051150000000000000000000000000) :=
(br 107
(k 7 18 0x32c17c619a62dc5d9621be28c5b8bb1664889f0639623a4791161d22ec618972d43a4a506598e5c82d4ab13a23c528a71662dc5d8b926413230c588930fa27c48897166374d31be448558a51ba2043f88b15e2445d8b9314678db)
cert_43_10)

set_option maxHeartbeats 8000000 in
private theorem cert_43_12 : ClosedState 42 238 (0x400000000000000000040000000000, 0x8000000000000000000051140000000000000000000000000) :=
(br 100
(k 7 27 0x2f4910599222d4810b71e437c6d0e605e9a62cc7198237c5c8b525c5885e95618237c568e321439c6f91210a2dc598c31824686f8d327415a6f9263a45d86f8b71662ecc504e9be5f81d230c811766f95e0cf304618b51262bc5f8c516e3545d95216634c538c11561be448bf15a2dc678bb1d24c85b8c511230c5989917233c749ae1a64a8204628b91d26f91617a39cdd)
cert_43_11)

set_option maxHeartbeats 8000000 in
private theorem cert_43_13 : ClosedState 42 238 (0x220000000000000000040000000000, 0x8000000000000000000400000000400000000000000000000) :=
(br 73
(k 5 14 0x274629ae31c7096e37c5a8b118232c2f4c90cb13e2bc6f95a16e27cd9)
(k 8 23 0x1662643042ccb715a324344509564385086092a3b8bb0ad16e16e608bb13a3984a88710a37c3c8c71862ec7b0df18e1ec428b117a3644385f1c21c25b93e0c717633cdf13230ccb0c717e33cd30cf0cb16e33c9f16a13e2c49d19235ca90e118a2c4548751921be5f8991962ec324628fa2d46892e09527c3d8ab1ae2c4384af06b972384970b117a3046f1762d46c8c90cf3448d013a318ab2dc598ee31c6189f19637c5d8708d92bc810ad0b70e22b4678e12742dcaf176162608cb0d734c6382e8b116633c618bb3148f0650963845a8c718a18e37c558c52b42c4628f219e30c548e118a438588e116a3145916618e254d11b21722749f0cb3246b9161821222acbd19223c2e464916192468b518a16a4b86395218213e5694218a33ce10c534c6c8bb20c16e5689718e37c174418ab0de5e8b911a35c2f4c51763247f0ad10637c5c8b5192304304a917634c9b))

set_option maxHeartbeats 8000000 in
private theorem cert_43_14 : ClosedState 42 238 (0x220000000000000000040000000000, 0x8000000000000000000400000000000000000000000000000) :=
(br 82
(k 5 17 0x3a8e118a3442dc5c8951c23646f95a20c588c918234c37c5b97e1622fc9d0bf2d4618a9)
cert_43_13)

set_option maxHeartbeats 8000000 in
private theorem cert_43_15 : ClosedState 42 238 (0x200080000000000000040000000000, 0x8000000000000000000430204001000000000000000000000) :=
(br 82
(k 5 12 0x3c86b18e21c4d97a0e917e4e8df12e31c850749161e4a118235c578bb)
(k 8 25 0x19635c408e912a37c6d830c4c97e39c688751d235c6d90e0e729c4c8c317e35c318cd12a4582246194e0b532c6f91612a334991d23d85f82f96a2043a4a71b64187f17617e254748b91121723b85f8751d22e43d94e37c6086b8cb1724296e0db1ce6f8b71963a46c95e0e929c6b8630e6184408691122d4418790b9344608d91862ec8d0b718217e538d11ce20c6f84a8d91722346b8f22ecab0b90d23a45b8810ea2f46186b8f22642f48717617a2545a9062fc6d8d125c17a608df1b214e3644a87f1ce37ccb1764f86d8970d230c4c88317e14e36c6f8e721c3c86f8691022fc3c86510a0be6087b27c3645a9563a45d91e17e0b90ac2f97a1823343c8811a222c478ee35c4f8ab16e1a2578e71be2ec9b0db11618236c668d22042d44098634436c890c31dc344bd09516a23c4293e1d220c5e91a2ec739420d11366f8b71d223cc7))

set_option maxHeartbeats 8000000 in
private theorem cert_43_16 : ClosedState 42 238 (0x200080000000000000040000000000, 0x8000000000000000000430204000000000000000000000000) :=
(br 84
(k 6 16 0x5e85617c4684694e25c5a85e90e17e3a48f0a71721dc4686d10e2ac7905f0f227c9b08517a2e44789b0965285c92a31c5d8d7)
cert_43_15)

set_option maxHeartbeats 8000000 in
private theorem cert_43_17 : ClosedState 42 238 (0x200080000000000000040000000000, 0x8000000000000000000430200000000000000000000000000) :=
(br 98
(k 5 10 0x17214a6685290630c5486717a25c2945e8830a64a8c7)
cert_43_16)

set_option maxHeartbeats 8000000 in
private theorem cert_43_18 : ClosedState 42 238 (0x200000000000000000040000000000, 0x8000000000000000000431ab4001405057000000000000000) :=
(br 70
(k 6 15 0x29c5c8608b71be6d8638ba1ce598618c711229c4d8b308e1bc609620de36c588ad1821745c8b73a41665e8a113e174dd0e717a26c4c85994e1ce558b533414e37cbd142174738d51d2688bb)
(k 8 18 0x618bb1a23a43a45b86918624c5d93a0bd20c6a8e918624c6d96a0c630c6f8dd17636c7396616617a2d49f0b3344354c30dd1a22f4e91b623c2dc6397e2ec2745a99a5085e84194237c618d50d10fe2b45f86927c39c748db15a4985e8ad26c479821a23a46f8c72e42d427c688630a22ecbf1ce1861a47389b1be3045a8cd1a26a9120dd36c5989d08f13a21c6e9be0c317a2fcdf11e3a43191635436c6f8bb26c6684f8931b65a9620e92f46d81b63a9062e45b8c31664e86e8db172448d50d51122d44d8871263745f8b916e23ccd1760dd274618df0e236c6a86a9122ec5f93e31c0ea608d51be5894e0bd2fc6d85f98e2cc748638e73443a4589aa1aa3a43a8bf29c2ccab16e1be354c10270da18c6a8b711e2245899a2ec99))

set_option maxHeartbeats 8000000 in
private theorem cert_43_19 : ClosedState 42 238 (0x200000000000000000040000000000, 0x8000000000000000000431ab4001405047000000000000000) :=
(br 64
(k 6 13 0x1823546f86f8d516a30c354a713623c608bf2c4304738b117a2fc6889916a354cd0d519a15e354450af24c2bcc7182748bb)
cert_43_18)

set_option maxHeartbeats 8000000 in
private theorem cert_43_20 : ClosedState 42 238 (0x200000000000000000040000000000, 0x8000000000000000000431ab4001405043000000000000000) :=
(br 62
(k 7 16 0x9736cad02b48b13a498bd102374d50db15a2e4c10539b625c558870ba334990af10e36c569be15a3046f8d53441862cc5f0c71a22f4db04e9b62585909b2042cc638d524c2f46094e738588df0e229c4f8bd2fc2bc538970e226c4e8c116a30c5f8cd1a2748bb)
cert_43_19)

set_option maxHeartbeats 8000000 in
private theorem cert_43_21 : ClosedState 42 238 (0x200000000000000000040000000000, 0x8000000000000000000430ab4001405043000000000000000) :=
(br 108
(k 6 16 0x13a668bf1725b8dd0bf1ba24c368748b12cc558db23c16e5f8bd0b7264870ad17e30c688b91dc2dc558db10e4f8748c31722c4a70650ea3446a91a0dd3a46a8bf20c738bb)
cert_43_20)

set_option maxHeartbeats 8000000 in
private theorem cert_43_22 : ClosedState 42 238 (0x200000000000000000040000000000, 0x8000000000000000000430ab4001405003000000000000000) :=
(br 66
(k 7 18 0x284af13a344e9182172668d906a8a7156668c723c6f84b8c70c736c668ba18e3742f4df21c37c448c70db304344a127c3344c8c70fa2846e8c31b25f8748b918231c618cd1b211c3a48d2c430c688478c31b24684d8fa1865895a1be354668b91821b6568bf39c0cd2745c8e736c2ccdd09d2b44b8df18e2bcb7)
cert_43_21)

set_option maxHeartbeats 8000000 in
private theorem cert_43_23 : ClosedState 42 238 (0x200000000000000000040000000000, 0x8000000000000000000430ab4001405001000000000000000) :=
(br 61
(k 6 15 0xaf1262744c8c117a3a43a44f85910630cd50749be274608ee33429c5f8cd0fa31c428dd1aa6884c8d117a3544f9b21562bc6f8bf0ee164458c70fe30c499ce17e5b8bb)
cert_43_22)

set_option maxHeartbeats 8000000 in
private theorem cert_43_24 : ClosedState 42 238 (0x200000000000000000040000000000, 0x8000000000000000000430ab4001401001000000000000000) :=
(br 74
(k 7 18 0x36cb92f4558bf0bf0db2c4591d21722d4688dd0e2348638db1823445591a1be304749020bf37c31c3d8872b45a8d11123a4358c11564c82bce90e93042fc7493253831cdd1ce5986396e11a2f47385994e14e4c85e97e16636c5396a668538e713e6c8bb)
cert_43_23)

set_option maxHeartbeats 8000000 in
private theorem cert_43_25 : ClosedState 42 238 (0x200000000000000000040000000000, 0x8000000000000000000430ab4001401000000000000000000) :=
(br 60
(k 8 25 0x2f4df0ee36418ccd15639c172588cd36c29c3046f88b15a3a9a21622f46887d0df36c6c829cc1334450d10ee29c510d91c430c5885e9be2e82f4d11b62fc6c8cd1a417a6f8cd20436c6c8c117a344668dd23437c5f8c126c14e5e8bf1123649505e9ba39c37cb111625430ccd0e226c468891b25985e8831b22b437cc319a1b25f93217a2bc5f86c98614e1a88911a19a3b8d10af254e90b917e2b46e89f1be5b86c8c31a21dc2f4930df2244d8b73545d8c7)
cert_43_24)

set_option maxHeartbeats 8000000 in
private theorem cert_43_26 : ClosedState 42 238 (0x200000000000000000040000000000, 0x8000000000000000000430ab4001001000000000000000000) :=
(br 82
(k 7 20 0x749b617a5f83788d17230c850db2642fc810bf23c1724296e172374438831323445e9b217e3044b87f1263a4618d12b42fc5b92a0cd30c5f96219a3445e8dd2cc1ba568b71b2578618bf15e17e689421662bc5b8dd1a21a2569aa0e92fc6a9be0a12c4568630d626c3a8d110e2cc4a8bd17e638bb)
cert_43_25)

set_option maxHeartbeats 8000000 in
private theorem cert_43_27 : ClosedState 42 238 (0x200000000000000000040000000000, 0x8000000000000000000430ab4000001000000000000000000) :=
(br 84
(k 7 22 0xdd16a21c4b8771a22541b24e8b51d4738738dd1a21dc5a8d21b65e8748dd12e2545a86d96e5382fcb70ee21c4b8b515624c348e714e4782ac5e97e1dc5a88f186304739021b23445f9322cc2b425cb71821e4348ab1a22f4738b33545d8608dd15a354598bb26c304438971ce354598bb2c435436c6c8d52dc598bd176528c7)
cert_43_26)

set_option maxHeartbeats 8000000 in
private theorem cert_43_28 : ClosedState 42 238 (0x100000000000000000040000000000, 0x8000000000000000000607a20000c024d0000000000000000) :=
(br 103
(k 7 17 0xcd1ca4d8711a230412e4d8991a24e8618c11ca2fc1bc6495e1e4a109918e5c8728d12dc2745e8b919a458688bf15a30c5b871182448578a11361e41d8b92a41924d8c315e2a45b8b30bd1663886487717a508e32545d8738bb1ca4785d8671ca2fc5b85f92e0564185e8bb1d4478b31c6354a3)
(k 8 20 0x5e8bb16a2bc668d518a1ca1662acaf0e719c6a85e8ad25c4e8728cd1764c9921ca1340564e8e22a44c8bf1bc394668bb2e418a578970de1d43347713a2ec5f96e1562fc2bc5f8e3172668c51920ab15a2a4af39439cb720c1566485f89716a3246187709a378558bf1522e8b90c916a25c5c86b15222c708bf2dc588bb1f41c23245e8e333418a579ca2ec950559ce0d517e2c44a8b718a579ca2ec9105e8af0ba2e4599ca0d52bc5e8e711238ccd1c22ec6191e19a19a4c8729622f42dcbf1860c31dc5f9822eca105e9062fc628b112a2cc2fc388e33345d82fc618de1ec588ab072132418d11660ec4a9ca1a22c4598971765b8c91fc19a2fc6293218a4e8618c5244588ab11e0c320c628b11923f8648af1c61f4728cd18a5b8578e713a1f4668e3156314328588e7156314731c41a4324419321f46292a1322dc588588bf2aca904c8b1284b9176162324c10648ad1667392e384c7))

set_option maxHeartbeats 8000000 in
private theorem cert_43_29 : ClosedState 42 238 (0x100000000000000000040000000000, 0x8000000000000000000607a20000c020d0000000000000000) :=
(br 70
(k 7 17 0x1ca568718c319e30438c688de1ca2e92a3842bc334a30b31b45a8490ca30c2bcd512215e4589d18238cc90619421841ac588ad18238cc915619a1ec558c11924a8e131c23c4e8911ce2cc718b516219a638669925b83046694239c5a8bd1562c4b9)
cert_43_28)

set_option maxHeartbeats 8000000 in
private theorem cert_43_30 : ClosedState 42 238 (0x100000000000000000040000000000, 0x8000000000000000000607a20000c02050000000000000000) :=
(br 67
(k 6 17 0x2cc274629922642d8b11c633caf0751821c438c9513a3945b8b50e516e648b128431c558a315e274548b519a13431c711322c4e70e7106264719a20cd20c388d116e5f81525799a708bb)
cert_43_29)

set_option maxHeartbeats 8000000 in
private theorem cert_43_31 : ClosedState 42 238 (0x100000000000000000040000000000, 0x8000000000000000000607a20000c02010000000000000000) :=
(br 66
(k 7 18 0xe4718679063441667289d15a3044d8718c1234c90c71ce1d45f98a05698e2ccc91a233c548c117e0bf394c51bc1bc5f87d0cf17e26ce5186314739aa0de39c6889d0b31363449517e33c2ac4d8cf1862fc579061ca33c638c938c3945f8c73145d097162394608a315638c739720bf394bd03249b18a598bf1321363e8e71a238ccd0cd17e708bb)
cert_43_30)

set_option maxHeartbeats 8000000 in
private theorem cert_43_32 : ClosedState 42 238 (0x100000000000000000040000000000, 0x8000000000000000000607a20000c02000000000000000000) :=
(br 64
(k 8 24 0x39c2bc9919238ccd18616e19a558e30f61fc4b88d11e30c5f891182638b10588871863244c8e32bce50cd1c623c588b704c99a38c1e89b1624e86191a394a90e31822a44d8bf0b31c6668d10bf1463444d9ca4282cccd1c617e2dce515230ca107307616c418284cd0f62385d0ea234618a911e38c6099e06699e2fc588c51ca1585f8f20f24797a15e2a4448c511e38c2f46790617a31c579423246887287b2c4619aa18a1c6668c31663446a9c20a133c638650f62345e8e718a2c4718d51c25c8bb)
cert_43_31)

set_option maxHeartbeats 8000000 in
private theorem cert_43_33 : ClosedState 42 238 (0x100000000000000000040000000000, 0x8000000000000000000607a20000802000000000000000000) :=
(br 82
(k 6 15 0x1a230c648e30bf1866a8b90bf2b4394b112e384850e519a1ca4c8e10c31c6548c52f45a84788b1222d4618b71ca508bb)
cert_43_32)

set_option maxHeartbeats 8000000 in
private theorem cert_43_34 : ClosedState 42 238 (0x100000000000000000040000000000, 0x8000000000000000000607a00000802000000000000000000) :=
(br 101
(k 8 24 0x1862fc5b8371921584511e7284309912e38c678c91625782bce521c17a668b112e3f81a47709a2e45b86310e2943a88f1e40652943d8af3349d03c84f39491029454856728cd22c2dce70e518a2dc348e714a2c468873172274b506289916a294479ca448bb06293221c2fcb111625c708b931c10e1fcab0f623c708e31922e4334a513a19a4584e9ce13a5a82bce5244618558951165e8b108f0d62fc3788b0fe1a4488e50e721c5c8e131c8d0b71a233c3a86691619a4e8691c221c5a87291219a5c8728e119e4886694a1ca648b117630ca1)
cert_43_33)

set_option maxHeartbeats 8000000 in
private theorem cert_43_35 : ClosedState 42 238 (0x100000000000000000040000000000, 0x8000000000000000000607800000802000000000000000000) :=
(br 105
(k 6 18 0x39c658ab1462945a8951c22c4468658b51c22c44a90e19a33c23c708bf19a4686794a14a568e728431c408951c21ac99176314314568b911232c5589712a39c6890a0b91822b44699e2fc4a8b11764d8e5)
cert_43_34)

set_option maxHeartbeats 8000000 in
private theorem cert_43_36 : ClosedState 42 238 (0x80000000000000000040000000000, 0x8000000000000000000700fd0001b80150000000000000000) :=
(br 70
(k 6 17 0x2c4598e117a38c578b517e20c384718c71e41c2728e318e348990e516632c458dd30c2f46e88327437cb90b11862645b8af1726d8bb)
(k 8 23 0x16a25c578ad162374e518e1d42d46f87931432c5e8c71562bc6e9c60e5182384b115e1625a8c51cc1c6658af2e45d8304ad17e3945784b91638c2f47098e2ecc306396218e4889516e2ecb30bd1ba16631c578bf11e3745e92238c5c8728911be4a9b61962ac628b315e0fe32c609862fc5e87287f16e2f45c8af36c2fc5b9c62ec9904b9861722f4db09122c6e8b715e2fc558e318e2ec9b0c30ea1be384ad16a1b431c3b8af176488578bb38c1c2569661c62cc991b643825c579722ec6d8e318e0c712a2f47195a2dcc105b9ca26c708791562cc5d9324186589b17e36c5c8951c60931b66589b1c62bc6198a07192a21c629862fc4d8db2f436c578cb2641622446d9be31cb30df3845d93a0ee2dc4985f92a15620c5989b16e374398e131c264709be1be384cb02b4df3145e9b60df18e374569261cc5e8c315e26c598db0c51824c9ca2ec7d))

set_option maxHeartbeats 8000000 in
private theorem cert_43_37 : ClosedState 42 238 (0x80000000000000000040000000000, 0x8000000000000000000700fd0001b80050000000000000000) :=
(br 68
(k 6 16 0xe13946f8659622e44c87093a38c36cb50c71ca2643f89b1be30c578e11661be2bc830af1665c86193a628588dd15a20c6f8c31722744c8b712a608bb)
cert_43_36)

set_option maxHeartbeats 8000000 in
private theorem cert_43_38 : ClosedState 42 238 (0x80000000000000000040000000000, 0x8000000000000000000700fd0001b80010000000000000000) :=
(br 66
(k 5 13 0x224488bf15e628dd1561be7082cc629862bc6e8db2e47182b4c31062fc3989918a186718b93045d8cb)
cert_43_37)

set_option maxHeartbeats 8000000 in
private theorem cert_43_39 : ClosedState 42 238 (0x80000000000000000040000000000, 0x8000000000000000000700fd0001b80000000000000000000) :=
(br 64
(k 6 14 0xe1132608e30729825b89b18636c0f26f8b72cc578498891ba2cc6d8e32d41966f8af18e2cc4d8e31ca5887288312626c6e8b316a1b4468db15e38cb904c8c7156384df182374bd)
cert_43_38)

set_option maxHeartbeats 8000000 in
private theorem cert_43_40 : ClosedState 42 238 (0x80000000000000000040000000000, 0x8000000000000000000700fd0001b00000000000000000000) :=
(br 79
(k 5 15 0xb51ca19637cc505f9c217e4c87091e254378b516e37cc106f99636cb91662f4718bb)
cert_43_39)

set_option maxHeartbeats 8000000 in
private theorem cert_43_41 : ClosedState 42 238 (0x80000000000000000040000000000, 0x8000000000000000000700fd0001a00000000000000000000) :=
(br 80
(k 6 15 0x5b89b1661826e8df1722642cc7193a22c6d8e10e31822646d8b51723846f98a0c11cc4c97e1be304568491123145f8db1c2618bb)
cert_43_40)

set_option maxHeartbeats 8000000 in
private theorem cert_43_42 : ClosedState 42 238 (0x80000000000000000040000000000, 0x8000000000000000000700fd0001800000000000000000000) :=
(br 81
(k 5 17 0xe51be26c3d97a2bc5a8bf16e3045585c9961422e44288b38437c5e8db27c5985a8b713a718bb)
cert_43_41)

set_option maxHeartbeats 8000000 in
private theorem cert_43_43 : ClosedState 42 238 (0x80000000000000000040000000000, 0x8000000000000000000700fd0000800000000000000000000) :=
(br 84
(k 7 18 0x17c718bd186374708224cb15a2f46e8b1166384e503d0fa1b4378c317a2fc2fcad1ba1323845f92a18a374619ca60825ccb0cb17a2fc7198e22c6e8b31c22bc9d08d1c238c598af2e41962cc5f8db394b50bf13e30c6e8bd1121ba2e4618db112728b316a518478619822e4458db1ca1b65f89f156204598b51c2508bb)
cert_43_42)

set_option maxHeartbeats 8000000 in
private theorem cert_43_44 : ClosedState 42 238 (0x80000000000000000040000000000, 0x8000000000000000000700fc0000800000000000000000000) :=
(br 100
(k 7 19 0xb70e22f4498c31823845c8e50b311a1824387d196588728951c22f46e8b317e5485e85e8b31c2728b728c394718b72d416e638e5152578c508b1522dc2dcc11c23945f8c528416e1644a8871c62f45f893186639360bd0de728ad17e4c8db)
cert_43_43)

set_option maxHeartbeats 8000000 in
private theorem cert_43_45 : ClosedState 42 238 (0x80000000000000000040000000000, 0x8000000000000000000700f80000800000000000000000000) :=
(br 102
(k 7 23 0x1621624f8b50e61ec6e83f8711be2dcab05f26c5788918618241832c991724a86197a186638bb0e51322f4c90dd13e2e45e8bb23418e618731723245d94228c0da31ccb19230c448619822e46e8a317a156508b52a4162374568b711a1d46099626c518bd1764e8e3)
cert_43_44)

set_option maxHeartbeats 8000000 in
private theorem cert_43_46 : ClosedState 42 238 (0x80000000000000000040000000000, 0x8000000000000000000700f80000000000000000000000000) :=
(br 83
(k 7 19 0x5f86f9821be4a8b30608bf15e1ec598e13945b8db32414630ce51062ac598db1be5e86e8658dd1b6196478b31c2729521be5c83846d9ca23c598b918637ca10cb0c31423246e9522e45e8ab0931962ac953341662e4df0bd3349d03f1721ca5e8df0a22ac9b1760cb126608db0df2c47089d0c12a45e8b91662ec9f)
cert_43_45)

set_option maxHeartbeats 8000000 in
private theorem cert_43_47 : ClosedState 42 238 (0x80000000000000000040000000000, 0x8000000000000000000700f00000000000000000000000000) :=
(br 103
(k 7 25 0x13e2bc3d8ab37c6689b17e2f41726f96609537c669022d42cce51162ec718c707085f2b4a10cd17e38c638e132437c428b91362ac5d8e3224284708ad19a2ec7190e1161c23c8890de2e4408a11562ec8d0df18e3847291e09b17a648b51962cc6f8ab17638ca30df19a30c4488f19622c518ab17e284a7)
cert_43_46)

set_option maxHeartbeats 8000000 in
private theorem cert_43_48 : ClosedState 42 238 (0x40000000000000000040000000000, 0x80000000000000000007811f4001314134000000000000000) :=
(br 67
(k 5 13 0x608e31162445a8a7374304d71be16a2b4c304f982294539b6186708bb)
(k 8 21 0x17635cd51be05a9663c9ba1ae1be6e8b71763885d8e306e9263c89f1561a86b85e9ba2ac5b8821ba05624c750b91ba2fc558f22ec4d06b9721622ac5b9ba2c8498498bd0ab1365c8971e4650498511761ec4b8f222c578bf30c6d8c705e9ba30c2acd50e32bcad0608df116374478bf1b65e8af2940f20b91e49305615c578bf30c35cab15a2dc6d82dcc11ae27c568a517a36c719ba4283546b9722b4638304d518e5b86389a1be18c5e8af16631c5917e0931ae718b3182328458df37425c6f9b609337c3d8498bd27c27c5d10a1946383a89b16a36c9714a2b45f8af30c910bd0db1862e4ad16222c2ec930d71622e47505b8bf3046f8db11e354318d724415e5c8711762f46d8ad1862443c90a0bd2e45994a7086f8d517e1c45d8e11561265681e4932dc304c329c16e22c6f89109326c538ad18e294dd0b736c35c578c7116398608730e331c5f8ca1826186d8ad14a2ac5f9c22ec8d))

set_option maxHeartbeats 8000000 in
private theorem cert_43_49 : ClosedState 42 238 (0x40000000000000000040000000000, 0x80000000000000000007811f4001314114000000000000000) :=
(br 65
(k 5 15 0xab1861ac479721645f8304d5194354c714e2cc6e8428dd36c172618a515e29c6a8df1b6708bb)
cert_43_48)

set_option maxHeartbeats 8000000 in
private theorem cert_43_50 : ClosedState 42 238 (0x40000000000000000040000000000, 0x80000000000000000007811f4001314014000000000000000) :=
(br 68
(k 6 13 0x618d73045683f8af13e294559722d435cdf0c11be6d8dd0528931ae6f8ad38c5d835cab1b627c608a71c61c235c5c8ad13e31c6f8db24cd5)
cert_43_49)

set_option maxHeartbeats 8000000 in
private theorem cert_43_51 : ClosedState 42 238 (0x40000000000000000040000000000, 0x80000000000000000007811f4001114014000000000000000) :=
(br 81
(k 5 12 0xbd15a3042fc4491a1724d8b70e11b635ca70ad1b61bc328a71362fc5e8df30c5d8d5)
cert_43_50)

set_option maxHeartbeats 8000000 in
private theorem cert_43_52 : ClosedState 42 238 (0x40000000000000000040000000000, 0x80000000000000000007811f4001114004000000000000000) :=
(br 64
(k 6 17 0xe11c627c558d716a2f46f97229c5f83847196e388708a717e61837caf2242f46a8df13e25c588b718e224419b617a6e8bb)
cert_43_51)

set_option maxHeartbeats 8000000 in
private theorem cert_43_53 : ClosedState 42 238 (0x40000000000000000040000000000, 0x80000000000000000007801f4001114004000000000000000) :=
(br 108
(k 7 17 0xdd26c35c6e92615a2e45193e2ac35c450c21ae2dc8b1c21562b45b94e1262fcc31b611e1bc558dd15a5286d8e11662ac568b721c29c718ad1b630c35c618bf1946a91a1b62e46e9060bf3046a8dd14a2b4718618c123489)
cert_43_52)

set_option maxHeartbeats 8000000 in
private theorem cert_43_54 : ClosedState 42 238 (0x40000000000000000040000000000, 0x80000000000000000007801f4001114000000000000000000) :=
(br 62
(k 7 17 0x5685f8ab15a37cc11ae10a37c5b89f14e26c6b9b615627c568d71b66a8608e315e374890db20424c6b8db15e31c1aa498af1463a8810db2f4b90b50e327c518891662b42b48d1ba35cd9049982354418d905f9aa30c608ca2246d8608e6204468d717217e5586f8d717e23453946708bb)
cert_43_53)

set_option maxHeartbeats 8000000 in
private theorem cert_43_55 : ClosedState 42 238 (0x40000000000000000040000000000, 0x80000000000000000007801f4001104000000000000000000) :=
(br 76
(k 7 22 0x488850da2945e8df1c25c836c6b97220c478ca17a304a705e97236c529660de36c4687f0bd27c2988f38c30c36cbd0c31b4468af1642d435cb91b60ea708e20ba2d430c6d1aa2346f8499c64486d8bd0d51b65c87b2c4384c70d71aa2e46f85c90631c36c8d1c23e81fc398b330c6a8e30c3294638b12b4384b70db16e6c8bb)
cert_43_54)

set_option maxHeartbeats 8000000 in
private theorem cert_43_56 : ClosedState 42 238 (0x40000000000000000040000000000, 0x80000000000000000007801f4001004000000000000000000) :=
(br 80
(k 8 21 0xb51be1b45785c9022346e8354609363746f8971225e86f8b515e438718dd0e32f44593e05c8dd26cc131c1b64d8992dc16e6097e1aa5383746b97a354538b717e31cb106d982354418af17e3746f8608db2345888b14e528638df16e56838cd517e35c6386a8df2c4568608df2942dc6b94e18231c9f2ac04d97e6a96e16a2047193e2644688715a29c6b8dd1561ae2e4b1071982354a536416e244931b21be5c86d0df1722bc6d92e20c3986c8512ac2ac429122945686d97a708bb)
cert_43_55)

set_option maxHeartbeats 8000000 in
private theorem cert_43_57 : ClosedState 42 238 (0x40000000000000000040000000000, 0x80000000000000000007801f4001000000000000000000000) :=
(br 74
(k 7 18 0x3b893304378971c62dc31cb91462ac31ca108d18e1fc55871136374a51c237c11e708b71222bc4d8dd1561c64f8c70df294bf0b312e2bc378c715a384468bf04c95e5298613e1b635cc11322b45886f1c61ae478ab1ba6c8bb)
cert_43_56)

set_option maxHeartbeats 8000000 in
private theorem cert_43_58 : ClosedState 42 238 (0x40000000000000000040000000000, 0x80000000000000000007801f4000000000000000000000000) :=
(br 84
(k 7 18 0x618b32b45b85c8dd166384c10dd17a30c47877106264719462ac2f4b10c318221c378b51c22cc4c8ab15e5286086f1322c4578ab16a2f49b0c329c15a5b8bd0e2224539aa0d93743b8af14a2f46197e0b53546d8c10de21c5e87717e0e12dc6d94e508d7)
cert_43_57)

set_option maxHeartbeats 8000000 in
private theorem cert_43_59 : ClosedState 42 238 (0x40000000000000000040000000000, 0x80000000000000000007801f0000000000000000000000000) :=
(br 98
(k 7 24 0x6c96e224638af1724f8910b7284284578710d63744592e15e5587190e1c22fc2ac632c438cad0dd15e3642f88b1222e46391e36c2b4bd0dd1421dc578bf16236c5e93637c5d86f9861c61b65e87093e2ac25c708c115638cb1176518508b51b6384568910fa37c6184d97a2ec990719862fc558db1ba304a9)
cert_43_58)

set_option maxHeartbeats 8000000 in
private theorem cert_43_60 : ClosedState 42 238 (0x20000000000000000040000000000, 0x80000000000000000007c22b8001004004000000000000000) :=
(br 81
(k 6 16 0x374d91c25f8b30a11325e8384d93143149b0df1363845a8c52b41ae374709b237c9f06c8df1222b4588bd2ac598c513e284709a20531661b44d98a1bc478ad10e2845e8d13045d8d5)
(k 8 26 0xd706b8d10f66f8f20f6568628d71c230cbf06b98a2d4328ad1a22e47086f9864e83644e97e35c731761b25783647918a2b45c89d0d92ac328bf1764f8608b518a06296a5b89f2b45c86c95e2ec9b0689be3642ac528f2174568b117e3845c86b98a2d45d91617e1aa27c6b8b71862e4df15e2ec7f08116a1ec458569221fc7086f8d91e45f9ba0b91864986b8d117e6f8bb25c1ae2fcdf0e11363746b9b22ec8903087711227c3d8dd0e619c709b20ea27c4c87713625c6b9be30c2b4c118a2ec870688b71ba21c5c89137c2f4599b21262dc5c95a3142dcc11764285f8374558f22fc2e9be1562744f847136384d90c114a384688c318a438bb20c2fc3445e8b915a20c3a85e90e1a24f89917e6f8ab0d11ae2245a8c13645d91a0dd37c364ad16e3146a8618e115e314d70c513637c619822ec8f02c42b0bd24c0fe5e8d11622146e8f2186438ad37c6c8c50568b137c6c96a2fc3546f9822eca1))

set_option maxHeartbeats 8000000 in
private theorem cert_43_61 : ClosedState 42 238 (0x20000000000000000040000000000, 0x80000000000000000007c20b8001004004000000000000000) :=
(br 105
(k 7 18 0x559b20b73046b8dd1aa37c930df1121fc5c9320b937c6088317e2d45d8e12842c4438990ce3143f8d50b135c4190a14224c6c8651ae1dc7088317e1ec4c8ab1763149f0df1ae3548f0c512635c5589f1623446f8498df2946a94618237c6a8b51722ec9b)
cert_43_60)

set_option maxHeartbeats 8000000 in
private theorem cert_43_62 : ClosedState 42 238 (0x20000000000000000040000000000, 0x80000000000000000007c20b8001000004000000000000000) :=
(br 74
(k 7 22 0x3d887142244bd12e28c4f9be3642f4619a21b23749b0d11b228c709321a228c4d8991c230ca51821b25986f96e1b22744388f13630c6e98a0df16e5286f9321ba5a8d906f0d22d46e98a1be2d49b34c364398b110a2bc4885b93a17e5089717a2ccd705e9be3146b8d31c25c8bb)
cert_43_61)

set_option maxHeartbeats 8000000 in
private theorem cert_43_63 : ClosedState 42 238 (0x20000000000000000040000000000, 0x80000000000000000007c20b8001000000000000000000000) :=
(br 62
(k 7 23 0x451220b622c3d8b517c1d85b8b51e47086288b0f6354708e216e3146a8b51344a88d0b71c2438d11ba6c8c30d916e2fcdf0e116a2b46a86a9823745e9420d137c2f4708dd3646090a0d137c5e827cbf1ba6c86c8b7384364a120c07730c558b516e11c468ad1aa6f8e11ba2f4628d72e437c6e8d10ab2e460817c6e90a364c50a11565a862936354d3)
cert_43_62)

set_option maxHeartbeats 8000000 in
private theorem cert_43_64 : ClosedState 42 238 (0x20000000000000000040000000000, 0x80000000000000000007c2098001000000000000000000000) :=
(br 101
(k 8 22 0xdd0751564f8d518a2f45c8bb1820c32946a8b917a2b45592215e1cc608fa15a304578fe0fa1dc588811b2304568608fe3146a9461ba1a2528651722ec6087f17e2b43047d1863146a9421221be1dc5f94a30c5c8d515a1aa508c5176448588c51822b45c8d516e4986f86190e0dc3389f0a207937c6097a1c43b8ad18a17a3e8b72540f22bcdf15a3746a8559b22dc5d91a0d337c468b718a30c3f8af176478354d31be2fc5d8d125c2f45d8b72643745e8a30fa23c4c8ad0ee2e44b8d518a2ec8b)
cert_43_63)

set_option maxHeartbeats 8000000 in
private theorem cert_43_65 : ClosedState 42 238 (0x20000000000000000040000000000, 0x80000000000000000007c2018001000000000000000000000) :=
(br 103
(k 7 18 0x4b8698b71aa3142f49b1822cca30e12b4284658dd0f220cbf0bf1c22d4990d318a4f8568a110a2bc4b86f932384870a315a3844b8df1664a837c870ba2dc4b8af1aa2d4374790df2548d05189f1aa6f9161560f62043a8991aa518871662b44a8bf186448d7)
cert_43_64)

set_option maxHeartbeats 8000000 in
private theorem cert_43_66 : ClosedState 42 238 (0x20000000000000000040000000000, 0x80000000000000000007c0018001000000000000000000000) :=
(br 109
(k 4 9 0x6a8b318628c478ad19e16e6c8bb)
cert_43_65)

set_option maxHeartbeats 8000000 in
private theorem cert_43_67 : ClosedState 42 238 (0x20000000000000000040000000000, 0x80000000000000000007c0018000000000000000000000000) :=
(br 84
(k 6 20 0x1ba354d32146c81626990a364c50d332c1166c95a2bc5c8116519b25e86e8658b927c3a87715e2f4a50d326c1ba32cd31b25086993a36c2dc528db1722f46a9822ec618d7)
cert_43_66)

set_option maxHeartbeats 8000000 in
private theorem cert_43_68 : ClosedState 42 238 (0x20000000000000000040000000000, 0x80000000000000000007c0010000000000000000000000000) :=
(br 99
(k 7 23 0x1861ec2f8711965e8b91763646b85c9be18236c5c8bb2742f45c8db294182508db15e2dc448b924c36c4e8d91ae27c5d8ca182294498651be2246d97e13e2fc5b84f1762e46b98a09b3145d88d1be2e46b92e1ae31459899186304328b71726884f83a89b0e2224a51662e45b8d734c26c628d31823446d99e19e30c688ad0992346d8b9176458e1)
cert_43_67)

set_option maxHeartbeats 8000000 in
private theorem cert_43_69 : ClosedState 42 238 (0x10000000000000000040000000000, 0x80000000000000000007e400400058c028000000000000000) :=
(br 83
(k 7 16 0xd911e568d72245b8db0c31ae2d4364a91765c835cb916e2ec4490215a3345a8890ee35c408db0d72a45d93a19a6983646995a37c4c821cad2a44088b11e35c19a32cad17235c6188111634c9d33c37c5b9660cf37c668771962045b8d716a2cc37c6b93a2ecab06791630c6589d1a61a62d4a91022ccd5)
(k 8 21 0xd90d72745e86c91a19e2b48f0d11622d45e88f1b2578b71761763245b9661ae34c658cd17e2dc5d9260771921d4659be2bc5b8cf0d935c1d46a8d71845a8bb19a4585885f0a235c5b88907134422c6c8cd13a34ccf0b52cc5d90e1b233c33cb916e0bd37c6695e16e1343895a2ec2ecd11964284c8d911233c5c8b717617659833ccd1be364598bb2bc810ad0d92bc408b70c31b2324b317617a2bcd119e4882bc5c91e21c4e89316610e4c82fc7510a33c910cd1325b8d736c3646888515a34c35cdb19a2fc5b8bb0df16e598d528c36c5b8b916624c688d51b22ec182468b71163546686c8cb264cf0c90ce2ec4393a0db19e2245f8d13346c95e35ca9))

set_option maxHeartbeats 8000000 in
private theorem cert_43_70 : ClosedState 42 238 (0x10000000000000000040000000000, 0x80000000000000000007e400400058c008000000000000000) :=
(br 65
(k 6 15 0x2a40f25e8d3112538698ee2bc5b8b305e88d0ee1f43a9be2dc549160ab37c6a8d334429c599860cd22c438c91a615a4786491a6782ccdf1b22f4668669466d8bb)
cert_43_69)

set_option maxHeartbeats 8000000 in
private theorem cert_43_71 : ClosedState 42 238 (0x10000000000000000040000000000, 0x80000000000000000007e000400058c008000000000000000) :=
(br 110
(k 6 13 0x668d716a34c34c910cb2246886990e1a628c598d11522ac830d71823546791a19e2dc5c8ab1ae3045e8cb1a24285a8d320434c548a715e35c93)
cert_43_70)

set_option maxHeartbeats 8000000 in
private theorem cert_43_72 : ClosedState 42 238 (0x10000000000000000040000000000, 0x80000000000000000007e000400048c008000000000000000) :=
(br 80
(k 7 19 0x3346f8d11a622430cd90d52c437c3b9562cc6d8588d12146e85f8d50d52c46686f97a17e364ab1ba5386c8df19636c6e9721be3745c8cb0ce364af08515a37432cdb1aa5486987914e354354618bf14e6686693a0ee5499e0db34c6f86f9662c46a96e1621c4538af17e2e45b8dd19636cd7)
cert_43_71)

set_option maxHeartbeats 8000000 in
private theorem cert_43_73 : ClosedState 42 238 (0x10000000000000000040000000000, 0x80000000000000000007e000400040c008000000000000000) :=
(br 79
(k 7 17 0x608cb1b66b86719e2bc598578d92b41963a8d716a6f82c4b315a2fcd50d31b23442597a0ad34c6f8d916236c364d7284354548991962fc37c5a9560d32d4599621a623c6f8b1186354ad17a16a6b94e1a637c6a96e2ec17a2d4598db34cdd)
cert_43_72)

set_option maxHeartbeats 8000000 in
private theorem cert_43_74 : ClosedState 42 238 (0x10000000000000000040000000000, 0x80000000000000000007e000400000c008000000000000000) :=
(br 82
(k 7 21 0xcb2b44089d0f634c498b91ba0df36c6e8891962043d8d329c37c5688915e2acb31aa2dc21c3b8ab1aa2e4a906090a32c32c6d8992bc5986695219a4e8d333c2a46d8dd2c42dc4082917a1ac6c8c10c11be5686f99e36c9f17615e27c548ab16a354679a219e2ec688db1ba6b85689f1aa2ac578cb0b313e2243699e1be5b86997a1b26b82dcd31ae36cb10d3344a1)
cert_43_73)

set_option maxHeartbeats 8000000 in
private theorem cert_43_75 : ClosedState 42 238 (0x10000000000000000040000000000, 0x80000000000000000007e0004000008008000000000000000) :=
(br 74
(k 8 23 0x2b4df17e2c4428a916a35c4f8b70df1b2539560d137c668db1ae4e8d30df1b221c4f8db122274648cd16e34c8904493a1e46990213a3346c88317a37c569820ad34c658c11ae2c4559ba1b61b23c8d31921cc498c10df15a36cbd1ba3445886e952528304bd1021dc5a8bf30c2dc6f88911a27c2a4ad0cd1164e8d717e304364c31ba6782dcd319e2ac6086c9865986786b1a236c598930e6274518c111e19e304688cb2145a86c9ae1be588bd186324b9)
cert_43_74)

set_option maxHeartbeats 8000000 in
private theorem cert_43_76 : ClosedState 42 238 (0x10000000000000000040000000000, 0x80000000000000000007e0004000000008000000000000000) :=
(br 75
(k 7 23 0x4f8d317e2344a8d71ba0a537c699b624c19e698d715e54824c528cb34c6f8d728437c6e8d327434c5f9aa0ee1cc418a3116254408930f62a4318d71563746a94e09332c5f8a915e34c6e97a1b62ac579661be2a43c8a316635cb90a31b62e4579862d45d8d1)
cert_43_75)

set_option maxHeartbeats 8000000 in
private theorem cert_43_77 : ClosedState 42 238 (0x10000000000000000040000000000, 0x80000000000000000007e0004000000000000000000000000) :=
(br 63
(k 7 21 0xa516a30c304568b70ae2e44e8df2c46e8284d3186598d506993a1be2d46b94e2ac37c568dd2c46193e0d32b4528ab10227c4e8870bf35c5985f942374cf0678cb17e2b4589be45832ca110a29432c5f92a30cd10cb05699e2cc689be2d4618c11264182c4599be3744e9b62bc2ac528cf12619e4e8558a51b62dc679020b7214498cb2542bc658bf15633c33942354294a73345d8c9)
cert_43_76)

set_option maxHeartbeats 8000000 in
private theorem cert_43_78 : ClosedState 42 238 (0x10000000000000000040000000000, 0x80000000000000000007e0000000000000000000000000000) :=
(br 98
(k 6 18 0x5a97e498791062cc2e4a30d70f233c990cf2946a851832c618b516c278a127c4188b1aa2b45e8b31b66c8d11761ba33c3749d1021ba4a8b50a32843c867932364cd)
cert_43_77)

set_option maxHeartbeats 8000000 in
private theorem cert_43_79 : ClosedState 42 238 (0x8000000000000000040000000000, 0x80000000000000000007f222000050e918000000000000000) :=
(br 66
(k 7 20 0x31c8b1aa1ec38986244688af14e1864d86a9560f2244568ab2cc2c4488a717e2cc5596e1a24f85c89b33c1722bcc913e172468911562ccdd09f14e2dc488dd1566b84388d18626c208d11723242ac990b91923444f092668bb)
(k 8 23 0x1663746786e8bf1662f4830324c515a2d4b917e374679221662ec5f8dd1b2468166459461b2468bb17e33c651aa0c51a233c579923745983b8d12341b4bf16217e2f4688b31d43645f89119e5b8688b33549d02f45993a374d916a3545d88d1a26b8628ad10630c458d706d1a26e86c9aa1b2598bb0c933c9b0750f22ec6c8b719e374244b30b51aa4d8d72ac1b25c8af0c92c45a8bf1aa3743a87d0b91b25985e9561b22fc368b5162354559362ec324d729c1624689d1162ecc70d917a1f4568a33342d41aa6c8a21846785a8a319e1a46189b1c41ba6c9221b2558579a21a26b835cd929c5d93e06a9a22b4bf11a27c598cf0d51f42344597230c3546c99217a22cc706497a3645f8d11aa31c4f89b314234418638d51e45c8a33342ac588c51925a85987d1a22acd71764c8688c30d13145b8688a217e26cd70d116230cc70d11366786c86c95a2444f9ba2ec3746b8b12ac87))

set_option maxHeartbeats 8000000 in
private theorem cert_43_80 : ClosedState 42 238 (0x8000000000000000040000000000, 0x80000000000000000007f222000050e910000000000000000) :=
(br 63
(k 4 9 0xab1862cc18e618d51565c8bb1925e885)
cert_43_79)

set_option maxHeartbeats 8000000 in
private theorem cert_43_81 : ClosedState 42 238 (0x8000000000000000040000000000, 0x80000000000000000007f202000050e910000000000000000) :=
(br 105
(k 5 14 0x1aa16e30c6a9221c4538cf0f626c5d8518a73442f4538bb19e5583448527c344dd)
cert_43_80)

set_option maxHeartbeats 8000000 in
private theorem cert_43_82 : ClosedState 42 238 (0x8000000000000000040000000000, 0x80000000000000000007f202000040e910000000000000000) :=
(br 80
(k 7 19 0x31c598dd1561665b8d50a311a3544c9a218a2dc618b918e2cc338991aa2c86388d1721dc648c51863686a8d71663247f0c31621d4438c70d6354648d10b92acbd05c9462cc344ab16e1626c94e2ec2ac3f8b317229c5b8bb1a24f8558c31661fc2e4558d114e37479146668538bd1622ec6896a1ba2ccd3)
cert_43_81)

set_option maxHeartbeats 8000000 in
private theorem cert_43_83 : ClosedState 42 238 (0x8000000000000000040000000000, 0x80000000000000000007f202000040e810000000000000000) :=
(br 68
(k 6 15 0x5f88313a28cd10d12e427cd91321b22b45c88b33c33c4f9aa0b93446a84b1422b45b95619e5986c9ae1a23746b8ab1aa698bb)
cert_43_82)

set_option maxHeartbeats 8000000 in
private theorem cert_43_84 : ClosedState 42 238 (0x8000000000000000040000000000, 0x80000000000000000007f202000040e800000000000000000) :=
(br 64
(k 7 17 0x35c678b70c50fa354509b2264112364b714e3346b89926c1726c8bd20c2446c8bd1ae26467966089106688cf1ae558598cf1562e45e87519a354a30b91562c46a8dd166314b505f16e2143b8990ab16a19c3b9723546286a9362cc6c95e050966588c91061624d8af132162518cf10e618678dd1aa20c4c89b0cf2cc4486a94e698bb)
cert_43_83)

set_option maxHeartbeats 8000000 in
private theorem cert_43_85 : ClosedState 42 238 (0x8000000000000000040000000000, 0x80000000000000000007f202000040e000000000000000000) :=
(br 71
(k 6 26 0x5c88316a2bc2e89d0ca628d530c354a31b218a668870b927c4486a89f1b2508ab0ab1aa6e85c89f33c33c5e84111a3645894e1866b8668830ba1ac5388713633c6b98e1862acbf0dd13e284538d717e698bb)
cert_43_84)

set_option maxHeartbeats 8000000 in
private theorem cert_43_86 : ClosedState 42 238 (0x8000000000000000040000000000, 0x80000000000000000007f202000000e000000000000000000) :=
(br 82
(k 7 18 0x166628a71aa2fc2ccdd0d91022d4668bd1aa2fca30c91c426c599321ba3245788314629c4889917a2fcad19e2ac2c44c88f17a31c6785d1562b4354a31925c82acbd162698648bd17231c538b70c534c35cab2841fc3a88f1362842c8a71a61b4678d718e4f8bb)
cert_43_85)

set_option maxHeartbeats 8000000 in
private theorem cert_43_87 : ClosedState 42 238 (0x8000000000000000040000000000, 0x80000000000000000007f200000000e000000000000000000) :=
(br 101
(k 7 19 0xc30b919e2d433c791ba1ba46946172374374a317633c910cf29c3646688f0fa33c5c8d72ac3245a8811ba16a3488d1a22c4344750cf29c5f85395634c9d06e98a1d4578d90fe33c5d8ab1a21a6538d727c36422c408d3106628cf0bd1b25c86c9562eca50c516a1b46b8750fe344374a70d72ac314a50a71a24f8bb284324578811b22945f864916192364d71562ec890ab1ba162294d90831726686914235cc7)
cert_43_86)

set_option maxHeartbeats 8000000 in
private theorem cert_43_88 : ClosedState 42 238 (0x8000000000000000040000000000, 0x80000000000000000007f000000000e000000000000000000) :=
(br 109
(k 7 18 0xcf23430c9f15e21c14e3546399230c69932314354910ad17e2dc578b126c2ec538af23c2dc63899176408428af2cc344408cf18e264648bb0cd2b4659120b3186668c511e324578b71763645686a94e508658af1b230c6a94616232c4389f1462dc16e4d9421f43446c95e2cc6993a0c53245f86c95e2ec4084296619229c5b8bb284a5)
cert_43_87)

set_option maxHeartbeats 8000000 in
private theorem cert_43 : ClosedState 42 238 (0x40000000000, 0x8000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
(k 8 27 0x1be5e8af2e4558cf17632c2e4d916e2b42dc5f8d71762acb10d73442ac578c31a232c6a8d91c2488678b7186344588bd15a438608b311e2ec6f8c71aa2dc186658d11c2354911b22fc558cf20c28c6c8c31a21b2588b30ab3845d91a04d14e318650f6364658658e117e618df10e1864f8ab19e2ec810d916a3042ac6397214a27c3044d1ae2e4688d919e488708b32b46f8b12242e4528b50689ae2d4890f22b46388311a2dc679320992b4384678d928c2bcb70b511630c3c8d116e35ccb0cb37c5f8bb2542bc6b8c305595e5c8d90d91727086c93612e35c6597a2ec5f8fa0e128c5c8df1960af28c319122641643c8690ee2246f8bf156418cf176344c50ab19e234628d118622c6f8bb0df25c4a9921661e470883132314648c33342c43889916a2f40ab2fc5999230c7091227c354b903e97e2cc5c9b2186568bb1964985b8c111e3646286199e19233c568c32cc2dcbf0cf1aa3045993635ca9)
(br 112
(k 8 27 0x1dc5b82e4538c922c3c8bd1822d4d91d23446d8bb19a0d91b628c870bb2ac6786694e4e86692618232c558b919e3643346c93a16e548b31b64482fccd1b233c3d83d93e196304678ab1b63b8a71862ec810748b7182668cf1523645d8cb214334678ab172324658bb1fc6e82e4b510e254558b310210e3d86c8bb12a3281ecd933c2ec558672146e91a19a3644f87b1122c432c8516e264568cf0328ee2d4c11ba2e45d91e13a2b46887f0ce29c5b8c31b63a45484919e3745a8bb24433c3d88d1562dc5d92e1963343f84f9b22cc678bb1ba528d7)
(br 108
cert_43_2
(br 104
(k 8 23 0x36c30c5f8b71c6668ad0c131c2e46392a20c39c5e8c317e31c558638b929c9d05b99a2fc639321ce1dc5e8c3244214738cd22c3045e8b9156374a505f0c331c3c8911563747190e17e1722dc528bd132668e32bc334d70b71b614e2dc5f8c33346e8e31ae4f8334318db304334790cd1d4748bf0e726c3047d0e718e48855891196578638b917e3346d88d2741844289111a528d71ba38c8907199a244c502bc73076668dd1aa31c5c82bccd18e4e8d72a4648bb)
(br 102
(k 8 24 0x348c21ce3a44d88d30426c608a717a428748c71ae2fc698e213a618bb0c11462746b8bb1a6588648c11d22bc7904d9d235c479020c12dc7388f1764c83247b1ce28c3886b0fa304588748f219429c8d0a31663049d0c71ce4d9720b11724987b0b213237c6087b2043b86308f0f220c23c7b0e65b8bf18e354354c30c31a64e8428c10da749121360c4258510c2324588811862ec6a96a1822744188d1ae2e41dc6b89d2246a9b609916e1c45a8bd0f6748e71860e26486f8b736c39c578db2e45d92a0db24c36c5b90a2f45789b18631c30cb11822eca50b71a62cc3e8db162304618e71921ce4a86d97a14636cb90e916630c6d8af18e4d8bf1ae548608771ce2bc4c8bd0d32c45a86094a30c3045a8b915e30c4c95215e30cd50b31262544c8a92dc2cc6194e2fc5d93e0b11b62cc40926162428af17e1024f8bb1ce628e3)
cert_43_12)))))
(br 117
(br 113
cert_43_14
(br 112
(k 8 30 0x2e45688f1ba2fc274a70c116a0c30d64e94e2dc6e8931621e4374af27c33c668ad09d3643c8bd1dc5d837c750ca1dc5b8b50b13542e4791b233c6691618221c5b8b50ce2ecb30dd16e2ec598b90fa1762fca710e33ca90b317a2fc6784592619e668b12841b4548cb1aa2dc538bb26424c538cf15a2ec970ad17a2c4679a61ba174668b11764682e4bd19e1dc29c5b9523541dca11ba32c850cf1be19e3c85a90e19e668ad176418508af16e374548b313e29c5f8df1764085f8698c31424f8b305388734ca90bf2046c8bb19e488598931ba2f42cca11722b45886e9523645d94a0df1961946099e2f46c85093e19a5b86f8b724c2dc548dd16a37c4c94e2c45985b9a616e34c5994a4a82744393e2445688117e33437c668bf19e2b45c92a1422bcb11763f8618b319e20c3545b92211630c5990e16e3749508312a4b8bb1b26285f8bb1b2314c9)
(br 105
(k 8 26 0x638960d45c8cb0fe4b8770a920c3d85890e0fe2c4b31a20549962c4c71b63445991218e2f4648d1152558648db1d235c588bf0b12b46e9360db25c7488913620c598b11a22ac6b91a1aa2cc608a923c3546b8b11821f46d8d117e53821c6d9522e4748ad07f18e5e86396235c9303f8b91922b4b709210a5f85f97a374950c116e1ba658498d12b46b8c317e196304438c716636cb127c2f45b8c317239c3f8951d21dc478db11a17a4c8d11121b65f8639621a2374b32842146b86b9262b42f44987725c4a8a11a26282fc4c8c12f4588d50b915a3a44a92617e23ca11662dc24ca72941422a46091e2f44f8a717e294418871ce314cf)
(br 103
cert_43_17
(br 101
(k 8 27 0x1ce1d4448b90c63a46f8af14235424c3788d1be2e4568e7254668498c115a1e45c8cd1aa5e85e88b0bd1be374670b939c6a88d16e30c9f0ee0c61d47485f97a1dc4f8af16e4085789f35c3745e8d517e14c2e4748d50e711a3a4b116e458af31c5d8588c717a3a43346e8e724c3a47916e2ec4f8df186538748dd1622d4468d709f21c2c4570b71863a45894e2ec4a9b216e1ba2e45698e1aa2dc6388d0d62fc6e8a727c2fc638b52f420c5a8a70d23a4811862ec6c92213a2c42282d4b1204738398b51d25387f0b124c638589822ec8f0578d71b21b46696213a5e8a70891d21a44186f0ea29cc71ce2ec5b8c326439c39ca70de24c39c7705f8ea264748b52dc2d48f0ad0d630c5e8d527c5d85b89517a2d45d94235c6395217a37c498e716e15a3b8d50990ea2f46b9522ecc90c707498e2a4738d50b916e4f88317e30c6489522c338af1ae1aa2f4a70fe2ec97)
(br 72
(k 8 21 0x2dc6f8db0db1625f86388511e2fca10b729409914e558db37cd10db18e1dc4a85e9a2234124a50e72ac0f25e9422d45b95a1a22645a8ab1ae27c5b8688c71e43445a9126a8588bd1b61e42bc7b17e2ac31c6a8bd1b64185e9266e8538bf1ba0e223c539aa2d4598d116e748258688d5172578d71be1361ec568871d2254638a52dc0f21acdf1a23a4b306b8ce5a98a0df36c598e90e91ba688748af18e144810771a26289f30c2f46b8b70688992bcc710e18a31c830af0fa2f4b30b7254344639561625f992364548bb)
(br 107
(k 8 26 0x16a3343e9662e46281d49d1dc5f8ab06c8ee4786285996e19a23c791be4984e88f1622646c8bf1b41ce598c5136194588d51d213a314ab0ab23c5f90219211c3787d16a2fc669160c92744d8e71826d83644c96e2cc3e89b162438bb0db1b23345c8b51622fc458c50cd13237c5c9560c5114af176508378b10fa2e4578ab0c13146f8d91764a85b8df16a36c3d8b11d2324578bf0b11b24a8c10b717e508b917652823c5f8732dc7489509b36c588df21418a5088b1722bc428a51366384d8b307e37c578b10b72542bc8f1163545586a98e3648d0c70ee3545a8a11ce24c5c87f17636c9704589d1665b8c112a24c558af18e2e46d8bb1be5382f8b71b236c4983e8b51625c85c98e1725585c87d15631c6f8db29c9f)
(br 100
(k 8 26 0x39c6a8b718a2cc3b86f98e16e5c86c8c7112408bd0b73a4398b50891721d46c8b717e1a2738b526437c5c8ad0ee1b45f8e916a2f4638d125c3544c8d916a5586a8ad17a36c6c84b8fa1b42bcdf16a4982e42395e2dc378690d118a5583646895e3547d0db1a25f8b12743441d49910e1ac6a8b518a2cc748d92945d85b8bf3040df2f44c85910e3a47508714a3a46b11217a558930ab31417a578ab1a23e89d16a09d15a6296e2fc6c85f96216a2f4b303a89318a568891621ece722c39c4b8b715a31c5f8598d11dc1a95215a3a45b8bb0b7304628d92542fc4986f1d22ec6d8b90fa2d46a8e7334102578e91aa254688689663345b86a8e90de638a91763648d)
(br 98
(k 7 17 0xd91ba2dc6882f8b71265682147915a2744789b20c354a10e910e24c5b8ea10e31ca90b91261ac5b8c31a2374478b325c37c24c478893a4811760dd25c2e8c311e2a45089318e1aa31c8115a5886c8b713631c20cb310e15e688bb2941ba498ab1361d4738b11863645086194a3445d99a0ee2ec558b71661121dc5b8d214a1dc8116236495)
cert_43_27)))))))))
(br 116
(br 110
(k 8 25 0xa315e2f4528a91ae364658348a50af1461f4bf18617a298b923c3946c8cd14e35c2992a186568c905a9ca3646b8811623043f8589523249b09315e3845386696e2fc678cb1ae3648707119e2545e8811523648307519a19a3e855946294548cb1c2428578c9136254408a5186364708cb0d935c890b10e52945e86c8a91f433cb907b1bc648678bd186418ab1c23348b0bd1620bf28c5589b14e33c7516e1b22c4599162e422c4d8b90de4285b8d72a43943a8d92b430c950bd3242dccd1963848d0608cf192728a91ae384970478c53644a8a917e0ea728ad172384679220cf3344589b1622d46c8628b119e2cca515a1ae5493a1ca33c488728cb23432c891362c4568c11ae364a10a31666d8d5)
(br 109
(k 7 24 0x18233c498ad1663242c49b1321722845e8c520423c638d719e2cc910d316e4b8a719638432c508c10e62e45389b17a35ca90d514e2dc548ad17a35c8d0d30d323c34c8d13635c71912152284368e319e35c648a7166438708c92bc2b46a8c51c2458bb0a115a2345e8873641725e8c51aa35ca30d91aa2cc678a312e35c648e11c62eca5)
(br 108
(k 8 24 0xc314a2b430cb323c428728b92ac3345c9362ec0d70348f0cd26cb709b10235c334a508f16a2a46b89b2dc870b318e254408a91822c45c8e516e35c6286b94a2ec930559ca2dc6b8cd22c0f2668e51ae2f49905e8e51722486b9160de5b8468ad17a4d8bb29c31c618d70cd1bc30c9514a2ec698b70b716a538b91ca5081f49318e16a478ab1720992dc3189b3345e9060de13c568ab17220c2b46a9421943546391a4882dc5e8cd114568c51a64e8228a709a2f4558d5176518e7)
(br 107
(k 7 23 0x2ac3f85a92e2bc4d88f1321f42cc6390218e2e4648c12541a6638af24c1866389b1262d4a114618e34c9d14a1822d4648af14a5381444e98e344608bf0a12bc658a3214284bd1161a63448904688f17e588a7192274738d114622c5290e38c124cf)
(br 83
(k 7 21 0x1aa2fcd30bf3943948f0e52ac1dc4486483b1562fc75304394b30d30c622c708c9166354578e52843446a8608d5112698bd2d415633cd31ca5b825c368a916a699720d53445e8c912a33c4488b1663845a82d4a12dca51761ca39c39c6188d2a4458af0e52d44a8cf176658648618810f62245f893156264e515a0d22fc558af1161143e91a2542bccf15234c3946788b23c5c8bb196384c7)
(br 73
(k 8 32 0x870d21ec3387718a2e45a966384738991c6668468c51621625798e18e3348b0cd1c64289112e28c2c47095219a2d4a10708b508a0b4268fe3346486d11a6084689910626c7086099a25c629a61921d43b88317223c3246686f2346087d0b31c64d8b512e28c549ca1a62a4578e31ca568bd07199a25c698e50c531c18e609ce0ee34c830c52dcbf08f0fe2c45a8478f61f40c6638b5234718bd0508a93345a9ca17a4b8508c71625f82ace5324cb0e51522d47388b15e2cc2fc5098e16a2bcc935417e668c11622cc4b8d51c6528bb)
cert_43_35))))))
(br 115
(br 107
(k 6 18 0x5e8c31023445185588918232c5199a38c5d8598b713628c478bb1c6698558690da204658bd18625c458cf16628c578bb29c334698bb24c0b7156688b317a698e11ba24c718af1764a8db)
(br 106
(k 7 22 0x1a636c5888b1561f419e698ab1622bc9105c9be34c8510232c708629820ad34c598e113e22c5791a2ec1c26f8bb1a64e84f8e113a1cc468cf15e2ec990b118231436c9115a22c2b49d196448678891322b45d99a0ab1b66f88b19a2b45f8b719e508698cd32432c558af1922645985993a1a6334891423145d8dd1c2548d1)
(br 105
(k 8 25 0x284bd1922dc558ee2642f47189516e30c611960e328c508b51564082d4478b933cb30c90c91fc5b8b319638cc715219223c608e310231c658b315219238c5c8a9166192408c328433c911322dc751761462dc6f87d1926d8358750c2264518811be1726d8cd176468568cd19e30c4684a87f186408a907f36c4186795632c5d8c118e4483a841932204468518b938c4d8bb18e36c93071982334618a116a33c5d8b311a36c6f90e1422345b8811322d45d8cf16636c4d8df1c64f82e47519a2b44a85d11a134678811561be4d8cb08111a2cc9f176538648db1662a4538750b923428c538b3224324608752842ac598a30de4886590e6886d8c91c61643e8df19e3342cc950718cf2e48113e2ac608608c92a42cc4387f1921f4d10991522ac71912166568c3196428e5)
(br 104
(k 8 24 0x2c4ab1c22d45f8b71724f8af0b526c598658e12146481ca2296e32c4e85f9824c82d4cb21c17e608e12840ee728cd0b932c1664c8cb1c24f82e9822f45f9460639963749f1622643884b1723245088510e2bc598a32a416a5b85f17a3348b02dc519962645e99a166264659ca0cb394668b919e2ac6917e4682ac5996e28c608bd19e48832c608a13946686488717a518ab1361465f8af19e5384189b0fa2e41ccab0ab14e2747b0cb1524c8bd1824a8db)
cert_43_47))))
(br 114
(br 104
(k 8 27 0x1be3545c8ad0f61d4598d719e2dc8b1c219235c2bcb319a3846f8a72642843d8e11ae1bc6e8cf24435c7085a9663046693e0b9304568e11922041665695e1dcc31761721424c8cd1662d46b8c30b729c2646b8b32c45d9360a1304568711661ec588b51923546e8e129420c4c8df19e35c648a10b31dc398e10810ee618bb234374678af1421dc588c91aa3846b9520a92dc6387b1ae18c448e11be20c3c87308118e33c528a926c2ccc31764386688d1ba30c708a10ee3245d92a18e2c45d8c31c2628378a5162264468ad0f616e438dd0ee6c833cc90ee1ec438e104d95e1dc6c8870fe304810df2345884696e2cc538a50e127c6a8bb28c3245486916e3343d8c71122545a87d17619e30c870a119e2644487518e21ca50af1861dc528d928ccb)
(br 103
(k 8 28 0x5a86e8ab1863345f8bb1664a8608b717632c418b31aa1cc8f15a0b5304a50b514a1ae478ad166438608b518a4f86d8cd15e2b4528b318a374890c30f61e43888118a2bc6689f18221c4481e4bf28c4789b1ba2cc6a8ad1ae548578bb10630c4492e1821744188111236c6e8b715e2d46a85595a2ec5991a37c106658659521e43586f18223c5d8db136234428cd1aa364990af1b626c548d90e221c668dd14a2eca1057932284c70a312a1cc6086514a1dc6c8bf152264468870bf20c20c518dd284668bb16631cc9)
(br 102
(k 8 28 0xcb2a4708bf15618c428568db18e498dd08f14a598c31ae1622946b8bd19630c7f0cb1c23e8618a91663846d87d1ba4186a8ab1ae5c832c7091e408708a70fa204558d70b71fc5e8c321c32c598d717e29c558608dd1663e8c318e3848d0619822dc9b0b91ba2043d8d51564f8558db0db1c24986d90626c304a909b2e41aa6d8bf27c6e9421b62ac5f8e119630cc50e11b6284598b91ae374629120c3384528511360e64086188f16e468ab19637436cb31724a86288117a2c44d8d71aa2e4990c11aa648e3)
(br 101
(k 8 21 0xb50d62f4718db1aa0893245e8db1ae38c930c12ac1f4438bd1565686a863106204398e30413245f8538df2aca105599215e508d918236cc517615e3542b4970ad1b63e8750db284248810e31be55838ca115a5e86098a488508790d20ab14225c498b51c60692236cb706192e234378ad18a36c248691061823e8578bb20415e618c515a488b71c64c8558e317e2f42dc55922478388c91562dc268618ab2fc3c8558ee2f44785e8b71b63246094e14236c5b8ab0f23e85587d28c6b95209718238cc319223c5f8a108911e1f4931be2ac3144c8a92dc5d8d72540d635cc31562d42ac7b13229c2788f1be2f46a87189916a37c5e8bf1aa5085787b12e3545595a09930c718d711e2f42c8d52a4a50a7112314718db16e26429c4c94a254c7)
(br 100
(k 7 19 0xaf1be18237c719861c22bcab0e31562ccdd06194e21c5a8dd1662f46c8bb1c63e8558c31ba31cb90b90af1f42386b0ea2f4438dd0bf172518a71662ac5d92e17217e2e46f92621c6c8ab1c220c718bb2842ac608c31c621c278b315e3846a9521861462445f8dd37c5d98a0851ba5f8e30ca2cc2a45a8dd18e384c11764a8578578a737c638bd0f6234378d51b22ec99)
cert_43_59)))))
(br 113
(br 100
(k 7 20 0x15a34c4a8732dc5f82a46e9b234ca31a20a3364b509517e608c31761b24d8548c51a616e6b8c30dd36c870bf1762d46b8dd25c2fc2b4298c514a21c368610de2d44d8d5364618bd24c0c51ae5f8871366c91616e2ec698b51aa468304438ad2845e8cb1a235c6d8dd33c142438db1862dc398770bd2144586888b17a33c548b72b43045b92635cc7)
cert_43_68)
(br 112
cert_43_78
(br 111
(br 74
(k 8 26 0xdd2c45f86e8b110e314639a2196518618330be27cb514e2341966e8c714e28c8114224c0c72acd12642044688714229c6389918a6c82c8d10ce264418d90d91861fc4b9225e831c5e9a230c5f95a1861b228cbd0ca2bc18a5e8f2234558ad0bd162688b50618be284339020d122c578b51564c9721562645f87f1123145c8618bd1122e4628c71e4cd0b91322ac668711021043288d0f626c5386c95a2246e99e11a2fc588b92dc1b25e8b517e2dcd706b99626c638831262b45f8bd19a17a2c4a11322dc67832cbd1622345b8a32e4a50d717e23c528b71863746284797229cd30b1132364468ad1a21b2408cf19a14229c5f94a6d8bb)
(br 75
(k 8 22 0x34cdb18623c578b707b08b14c3145293623436c8915a1dc6385799e6482845786d0b2648d314a234479ba1a630c6e92616e3744696628c214578a11ba30c4189f0fe24c489aa1aa31c679561722bc3587d15620c488578a1126648dd29c1922b4679a630c438648ad1aa508a71460b13146a9662acbd0bd11a15a1dc3e9922245b86a98628cbf0c31a62445188d1322244f8d514a2acd70c91222fc6d8a315e0a12f4a514e35c6382f4c91b66789f156658d1)
(br 73
(k 7 24 0x6d8c93146687b1b2224518bf0bf0d936c5a91e35c324a113e0b33646d8710d92bc2ccad16a1925094a17e2942cc89102192508af35436c5f8ad0f65385086493a2244585399a2cc6198e18a30cdd1561ae2fc31cc90ca2d4558dd2dc3345f8c70c53243d8ab2f43545389f18a374d30dd14a186374a11123345f8ab0bd31c6d84f8911b65386d992658bb)
cert_43_88)))
(k 0 0 0x0)))))))))

end Case42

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


theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro p hlo hhi r hrp h3 h16 hx
  have hp : p = 40 ∨ p = 41 ∨ p = 42 ∨ p = 43 := by omega
  rcases hp with rfl | rfl | rfl | rfl
  · exact solve_one 39 (by decide) (by simpa [Nat.shiftLeft_eq] using Case39.cert_40) r hrp h3 h16 hx
  · exact solve_one 40 (by decide) (by simpa [Nat.shiftLeft_eq] using Case40.cert_41) r hrp h3 h16 hx
  · exact solve_one 41 (by decide) (by simpa [Nat.shiftLeft_eq] using Case41.cert_42) r hrp h3 h16 hx
  · exact solve_one 42 (by decide) (by simpa [Nat.shiftLeft_eq] using Case42.cert_43) r hrp h3 h16 hx

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2.result
