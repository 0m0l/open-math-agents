import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Proof of Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H3.R1.H4.R1.H3
-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3

def F0 (P0 : Nat) : Nat :=
  match P0 with
  | 43 => 0x3ffffffffffbfffffffffffffffffffffffffffffffffffff7ffffffffff
  | 44 => 0x3ffffffffffdffffffffffffffffffffffffffffffffffffefffffffffff
  | 45 => 0x3ffffffffffeffffffffffffffffffffffffffffffffffffdfffffffffff
  | 46 => 0x3fffffffffff7fffffffffffffffffffffffffffffffffffbfffffffffff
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
  · have hall : ∀ y : Fin 238, (0x3ffffffffffbfffffffffffffffffffffffffffffffffffff7ffffffffff : Nat).testBit y.val = true → y.val ≠ 43 ∧ y.val ≠ 194 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · have hall : ∀ y : Fin 238, (0x3ffffffffffdffffffffffffffffffffffffffffffffffffefffffffffff : Nat).testBit y.val = true → y.val ≠ 44 ∧ y.val ≠ 193 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · have hall : ∀ y : Fin 238, (0x3ffffffffffeffffffffffffffffffffffffffffffffffffdfffffffffff : Nat).testBit y.val = true → y.val ≠ 45 ∧ y.val ≠ 192 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · have hall : ∀ y : Fin 238, (0x3fffffffffff7fffffffffffffffffffffffffffffffffffbfffffffffff : Nat).testBit y.val = true → y.val ≠ 46 ∧ y.val ≠ 191 := by decide +kernel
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




namespace Case43
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 43 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 43 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 43 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 43 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 43 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem cert_44_0 : ClosedState 43 238 (0x440000000000000000080000000000, 0x4000000000000000000000004004000800000000000000000) :=
(br 103
(k 5 15 0x142528770c920c5b87b13e1924b89b1162d426c5990e31c618d7)
(k 8 27 0x6692a2647b0de0de2c46b8c30e22e45a8cd24c2e4618ee17e264790b91c2304688fe1a22dc6691a19a2bc5c9420cb1aa4a83316e1122e4930fe15e364709421c235c8d2ac17e708708ab30c578cb1aa42855871172364598c31a25285b8af18e2ec60834493274528b90e118232c578a51725585b98615e2ec6096619c7d0c31ae334588a50e119a2c45b94215630c5b86318e3e8df0c32d4830a10f62f4608d91a229432caf1662342e4c7162384870af14a264508709121e45c902156156528811aa1762e4a10c320c648528e12c4354b519a4582fcd90b924c468304d91725586c96a2c41a2284d920c6b8609664d8508b90c72ac2dc599160ee384378cd1ae4d85b9861565a8af2442dc668b91c23043d8871be172558bb0cd196364af0bd1725986f992344970649be3045e89b19a182428d50c31a25b8d90d91c25f8708d91825593e1aa1726f85c926192598c117a1422fc9b16a35ca9))

set_option maxHeartbeats 8000000 in
private theorem cert_44_1 : ClosedState 43 238 (0x440000000000000000080000000000, 0x4000000000000000000000004004000000000000000000000) :=
(br 71
(k 5 9 0xdf1623546c8578d12dc2bc438b51366584389b33c2c4688b935c35ccd)
cert_44_0)

set_option maxHeartbeats 8000000 in
private theorem cert_44_2 : ClosedState 43 238 (0x440000000000000000080000000000, 0x4000000000000000000000004000000000000000000000000) :=
(br 86
(k 5 13 0xa112225c6589316e33c384871aa1762cc708c112e3546894a31c5c8df)
cert_44_1)

set_option maxHeartbeats 8000000 in
private theorem cert_44_3 : ClosedState 43 238 (0x440000000000000000080000000000, 0x4000000000000000000000000000000000000000000000000) :=
(br 98
(k 4 10 0x5f8c915e37c438cb16a3345c891)
cert_44_2)

set_option maxHeartbeats 8000000 in
private theorem cert_44_4 : ClosedState 43 238 (0x401000000000000000080000000000, 0x4000000000000000000050000000000000000000000000000) :=
(br 79
(k 6 16 0xcd2e4698c117a2d4304bb06d1122e4a70792dc224971560ab1e4658bb0e634c6697e17222c3e8bb1962fccf166116548dd)
(k 8 24 0x324698dd0b11ba2d4970d327434c5e89d2cc5583c89d1665c81acab1a23745f8b91624d82dc398831f45a8dd0e91a62ac5f9361d25c8d1284738638bb3342d44e8dd0f63a4698c11922645e8c705f9423a45c9661962cc5e89d16a34c4b8c72ac7390e0fa3747489b16217e438749722f42cc9d1ce5485b8a119a3a4649be16e2ac4387719633c1d4b91ba344374648b72a4668e722c2ec5e8b51be34c668d110e2cc5c85b9623747394a0d11422249b0fa3745285a89b1961dc6890e37c668e723c2dc5488b17a1d22845c966374304749a633c739221561a25288d17626c488bd1922d4668c71ba39c950cd1ba31c598e91a61a65586f8b318e3346e922192678678d317a2d4668e912a2cc870e918e2cc678cd17e5c86486b1d22d45c8bd10e2c44693639ca70bf1922ec4b8d10962cc528ab0c91cc438e917211a214a70b726c6e85c98e2d416a749a639c93))

set_option maxHeartbeats 8000000 in
private theorem cert_44_5 : ClosedState 43 238 (0x400000000000000000080000000000, 0x400000000000000000005196a0020a0200000000000000000) :=
(br 105
(k 8 20 0xc50e70a518a36cb317e418af0df1823b86f8cf1ba284314ad14a2fc7b06d9be4285e8c91b6374678890ee214738b115e3f83044f17a1ac598bf0bd1e4648678c91ec2cc5f90236c1b66f95e1825486f9624b83a89907b2847187d0ca2242bc738ee2145a86488116a2f43187b2b46e8a523c0b3284738771322d4c10c537c870971622d4578990bf21c478c53a4314398af17a2d4378dd0b518a2f4ad1ce1762f44b8a51ba54926073856608b51263146d8bf1be2c42c45d8912b4a7)
(k 8 23 0x2e4508bb1d236cdf05e8e71766488d1be36cc10db1c639c628d519e17e1c6508bd1524b8b911e0bd37cb305d9be4994a1ce2cc3288d112244304e90ee1b65389517e1b63a44c86517a2445f88916e3d82f4df24c1be609421c637c478bd2945c82845d9be6295e15e3a46d96a029cc914a718db1663a4c105f94a324748bb37c5a8cf20c3046f86f9663a4304af1923f8528b50748b32bcdb11e39c324568911622845a8b91d26f90e0970d21945387316e314b312239cdd))

set_option maxHeartbeats 8000000 in
private theorem cert_44_6 : ClosedState 43 238 (0x400000000000000000080000000000, 0x400000000000000000005196a002080200000000000000000) :=
(br 77
(k 7 16 0x589d20a519c4b8e710a5687392238cd30dd0851d2194718dd11a4b86e96e19e528418c921cc10c10c11a66488d0698c92145b8ee2547395e09314a2f4589a636cb50bb15e38c468bf12a1b45a8db1622f46e94e1926a8b9)
cert_44_5)

set_option maxHeartbeats 8000000 in
private theorem cert_44_7 : ClosedState 43 238 (0x400000000000000000080000000000, 0x400000000000000000005196a002000200000000000000000) :=
(br 79
(k 7 18 0x891666989114a1623247f0bb1261ac2d8ad25c314e917a3545c8dd0529a637c6a96a1a637caf03989918a2ec5288734c6a8b715e37cc10719922d46e8608bb1922d4718dd34c3746995e1ba5f8b92a42dc6f8b117623c598b936c2f4428891322346285e96a1b65287d0bb136324719520be348bf172354cf)
cert_44_6)

set_option maxHeartbeats 8000000 in
private theorem cert_44_8 : ClosedState 43 238 (0x400000000000000000080000000000, 0x400000000000000000005196a000000200000000000000000) :=
(br 85
(k 7 18 0x6f8c10df17a274598891c65286f8e31762c4749221be2f4970b314a25c628e721c37caf0d51b65a8b90c13243249b0db1ce2d45d8b110e2442d4608c51ce538719321822eca10e926c3246296610e529a61721d4418bf192678608e91c63546f8b91b619238c6f95e2fc9f)
cert_44_7)

set_option maxHeartbeats 8000000 in
private theorem cert_44_9 : ClosedState 43 238 (0x400000000000000000080000000000, 0x4000000000000000000051968000000200000000000000000) :=
(br 97
(k 7 23 0x1be254398a10e21846d8b11723546e86f8d311e2e4790e917a3746a85892627c851361be34c6e8850ce1d4738fe1a6374374b113636cb50df1a6374bb14e0921845c8b51ce354ab059895172284df1a64e82145a9be0ab34ce91660e337cb7244528cf)
cert_44_8)

set_option maxHeartbeats 8000000 in
private theorem cert_44_10 : ClosedState 43 238 (0x400000000000000000080000000000, 0x4000000000000000000051948000000200000000000000000) :=
(br 101
(k 7 22 0xd31be2f4871b62e439c6d8b91e45d8bf0c52bc20c5d8770f639c478891722fca50bb0be2ac38c438f217a3f8b915e2fc990a517e2ec739621be2c45f89916a2ac748e72345b82d4d30b51e4338730ba1ac2d4e90d31be438db17e2e49305e9a6304578bf1b62e49b0588a516626c3f8af10e698c119e2ac5f8b91b617225c4488d15e6f93e04f9a638c4685b1ce6085c8e71e434cb51b656827c5d8af37c9505a9be618d5)
cert_44_9)

set_option maxHeartbeats 8000000 in
private theorem cert_44_11 : ClosedState 43 238 (0x400000000000000000080000000000, 0x4000000000000000000051148000000200000000000000000) :=
(br 107
(k 7 23 0x32c4a8c51b6324730ee1763f8698488d3324738ad0d32ec588c51ec34c3c89d1ce2d4748db0ee408b90648b52446d8c50bb2645c8b114e2846186993a558698ab0e60c51cc8919218a5787f17236c749260569426f94a0e91926f8264b519237cd30d31fc6d91e1a637c5a8c515a2c4478588b52045c8a51b64f8314d30fe2cc528b915a36c738e921c4d81f44a8a518a6f8bb1423a41d26f8d32d46d9062346e8cf)
cert_44_10)

set_option maxHeartbeats 8000000 in
private theorem cert_44_12 : ClosedState 43 238 (0x400000000000000000080000000000, 0x4000000000000000000051148000000000000000000000000) :=
(br 69
(k 8 22 0x992b4748b11c6698dd0ad1821ce648e92cc1d2699261ce1d2698dd176538324738e3304af0d31824f83245a9a66b8c316e1a6304ab06097634c5a8831ba21c3a8c513e35c7399e1c639c568608d31dc678b713627c618d736c5c8608e71c62c43046995a1a63d838cd324c3049712a0ad34c6093e2bc5b8b918636ccb0db1562cc4f9aa1b621c2c44b15e2e42e4618ce24434c9f14e20c32c4192e2cc3549d1ae0d32844886314e21c4f8971622743c8db1c62e4ad07b1726485896e3a4df)
cert_44_11)

set_option maxHeartbeats 8000000 in
private theorem cert_44_13 : ClosedState 43 238 (0x200080000000000000080000000000, 0x4000000000000000000430208000000000000000000000000) :=
(br 98
(k 5 11 0x5783888f14e608b918620c6f82c83910a5e8448ea14a29cb1)
(k 8 24 0x3a41145c8a71b24e85a91e1722f43e88518218c6c8f22c4418418bb334658334e91721f4588bb1062749b0bf0ea2ec6c8b91622dc5a8c12641d2468811ae2d42f49d1063642f4990c111e264791ce0b532c749623348b0b11d237c5a8db19a2fc6892e1623446c8bd1ce1a4388970f216a42839ccb1a24c83c97e17e2f4c10c1334a30b91a23045a8b119a35c418690c11ae3c84d8bf28ca50cd1362bc2bcd70cd0f24e86697e11a3445c8af1ae3b85794a15e588e71be4482645894e3447488f12e1ce518d71120d9132658d12d44e8608992942945883920c304db0992ec3a46595e37c870a318237c5a8229963347498609d2bc3345890a37c5a8d91961062c45a89b0c632c3c8d92f43445f8cb28c9f0bf1be0ea2c49d17217a3c8bb0bb1624685f8b92946b9521723343c87d10a39c688c117e1ae4e85193220c2fc6b9521823349b0d137cab))

set_option maxHeartbeats 8000000 in
private theorem cert_44_14 : ClosedState 43 238 (0x200080000000000000080000000000, 0x4000000000000000000430200000000000000000000000000) :=
(br 99
(k 3 7 0x2645c8bb1623a4548c5)
cert_44_13)

set_option maxHeartbeats 8000000 in
private theorem cert_44_15 : ClosedState 43 238 (0x200020000000000000080000000000, 0x4000000000000000000430282004000000000000000000000) :=
(br 73
(k 6 14 0xdf2f463839c8b2c4668388c716628c4b8df29c4d8738b31be23c638d50c25a85a87d12e374890d71d22f4a90e71aa2cc6b889192374b70b718e39c5a97217a1f4598b51be374c1)
(k 8 23 0x3043545e8e90748de2f46f8dd2342dc9929c12a3c8c11dc166338c11fc0f22c8e916e0cc6386e9b218c2dc6e9324585f86a9ce36422c4a9d2418538bd1ba14e738b717e20c7b0951ce2a45b8c91b22d4b90d51b23245d8bf0dd17e4c8df1ce1aa39c7494e4386e86f1923045987d0c71663f8bf1be16a6c87388b16635ca90c72e48907489914e1e45d8812c46c8c119257820c648d922c2d45e8ce17a31c790b71ce5c8af25c31c31c738d51922e4548bd22c578c126c1be37437cb3106588b71d21be5c86a99212e31cbd0d51ae548c127c39c5d8d91922542c4b90dd17a2fc5c93e354a303f8b727c538970c126c304a31ae39c5d99a14626c578bf1922a46f88b1322cc5a8dd0a939c2c4668a31ce21c4c94e3048f))

set_option maxHeartbeats 8000000 in
private theorem cert_44_16 : ClosedState 43 238 (0x200020000000000000080000000000, 0x4000000000000000000430282000000000000000000000000) :=
(br 86
(k 5 13 0x1166388916e3745a81a3042c49308b16a518cd05b8f25d8af)
cert_44_15)

set_option maxHeartbeats 8000000 in
private theorem cert_44_17 : ClosedState 43 238 (0x200020000000000000080000000000, 0x4000000000000000000430280000000000000000000000000) :=
(br 97
(k 4 10 0x374b51823343c8b91aa2a44c8e7)
cert_44_16)

set_option maxHeartbeats 8000000 in
private theorem cert_44_18 : ClosedState 43 238 (0x200000000000000000080000000000, 0x4000000000000000000430eae006080a01000000000000000) :=
(br 84
(k 6 15 0xd117a3246e8d91dc488890db17a2345c8b129c0d45c87726c37cb312e1b237c6e8911d22e4b70e71ba5d8b5)
(k 8 21 0xb70bd1b22dc588b90e91726d94e0e91ba5b8528bd132344bf1dc304a3036cbd16e5386d96a598bb05894e264448a50e92345b8b90490be274d11b257836cb70db1a2334a30951a22645890a146334448c9304e70db1723245b8630c91a21a44c8891723b8a31ba3a4df0688a519236cbf0bd37c1322f8cd0b3136318b139c830374af1622ec6c94617a2fcc11723347486e96e16e264e71be3247f06d9a23645c8b51ba1723644a8a71762fc6e8b10bf11c5f16e1626682f8cd16a748f60db304748a30c10fe5986c8dd2ec648264490ea3246c95e1ba3246d9be438374648b3304124df0bf14e748539723e836c490be204578911b2324588579d233437ce70a71021a4588b519a39ca30cd1ba5d87497216637c6e96e4983246f8ce1122643088d1ce2ecaf16e1be2645b94a2d45c85e8bf1ba6c86d99a34497))

set_option maxHeartbeats 8000000 in
private theorem cert_44_19 : ClosedState 43 238 (0x200000000000000000080000000000, 0x4000000000000000000430eae002080a01000000000000000) :=
(br 86
(k 5 12 0x19c6086d93a1f46697e344498bb0db0a53444e86d8d126c7395e19a2646496e1b61d45f8b11762d4a3)
cert_44_18)

set_option maxHeartbeats 8000000 in
private theorem cert_44_20 : ClosedState 43 238 (0x200000000000000000080000000000, 0x4000000000000000000430eae002080201000000000000000) :=
(br 71
(k 6 14 0x5b9b65785c8dd24c374d906c95e2745486f1323b8b50c91ba5986694e08d36c668810ea264539820c136c518bb16a264749a218224c5481d16e2cc36c7f1322c45a8cd39c3445d87d14a074598dd1ce3a4df)
cert_44_19)

set_option maxHeartbeats 8000000 in
private theorem cert_44_21 : ClosedState 43 238 (0x200000000000000000080000000000, 0x4000000000000000000430eae002080200000000000000000) :=
(br 60
(k 6 16 0x6486f1ce2ec598599b614e2ec588bf1323d86d90e2f832442889344528920e7344750a71b67487496e0ea18c498a50fa2c4748b72e42dc6d86f0fa2c4cd0b71d22f42fcb30de1f4468d117639cd9)
cert_44_20)

set_option maxHeartbeats 8000000 in
private theorem cert_44_22 : ClosedState 43 238 (0x200000000000000000080000000000, 0x4000000000000000000430aae002080200000000000000000) :=
(br 106
(k 6 17 0x498e7274588a50fe37c124b305f1823345a8730872a4748668b51ec2cc93162538188cd17611c3988d16a3449705d9ce2a46088d16a4d8dd15a1ce29c6e8d91665b885)
cert_44_21)

set_option maxHeartbeats 8000000 in
private theorem cert_44_23 : ClosedState 43 238 (0x200000000000000000080000000000, 0x40000000000000000004302ae002080200000000000000000) :=
(br 107
(k 7 18 0x1b61ce264528bb1fc2ec6c95e0b32dc6f89916a3b85d89916a2c4408e723c2c46c94613239c5f86d92a37c3e8b11ec2dc3e8bb1321c45a97217236c738b119a538ad0e719a2fc6d8ad2240ac568db26c39c648df0c92cc7486f1621662249b1b619a539261d2304648e715a37c6d90e0e93642e4930cd39c83)
cert_44_22)

set_option maxHeartbeats 8000000 in
private theorem cert_44_24 : ClosedState 43 238 (0x200000000000000000080000000000, 0x40000000000000000004302ae002000200000000000000000) :=
(br 79
(k 7 19 0x931762cc6c8dd2dc4d8af0b71923f87d0c91ba2cc5f9a21b65a86e88d1b22cc5a8cd2f421c5a8b71926085d8db0dd1d25f8bd162538234b30599265388517a324568dd3543245c86911e2d4748dd1a26f856875162304648649be2e4378b50fa192688bd2a417223c518e924c3246f95e2b4588b51b21824d8bf0c129cd7)
cert_44_23)

set_option maxHeartbeats 8000000 in
private theorem cert_44_25 : ClosedState 43 238 (0x200000000000000000080000000000, 0x40000000000000000004302ae000000200000000000000000) :=
(br 85
(k 8 24 0xd911e1fc5b8b31ce1b22dc7397e1262dc598891222d44f0d51d23041c86a96643839c6694e1bc498831662dc7902ccd51d25e8b517e2dc950d132439c669b61b23244987f11236c6892e1a236c468b71b2578748bf1b63644e8bd12e2dc5a9521aa1aa2dc5393a1a23646d91a5d81a25f93a23c3e88d1ce1aa5d84f12a2bc5a93212a3445a9721663245a8db11a29c4d8cd35c2245f86a96617e3449d0d70d2418689322e4748db37c3a43e8d10de3244a8608c9354354b50d525c5c8bb0d52a46f8af1ae4f835c9310a39c3446f8db2f4ad0d11b61bc648d716e26436cb51b2354a3)
cert_44_24)

set_option maxHeartbeats 8000000 in
private theorem cert_44_26 : ClosedState 43 238 (0x200000000000000000080000000000, 0x40000000000000000004302aa000000200000000000000000) :=
(br 98
(k 8 18 0x35c308b91b21dc5e88d0c91d23646a8950912946e8489625984984896639c588d70ea538cd0c11d237c5a8b11922e4830d51d23243683a45f2cc5c9361be254688c910623c3d8598c921c4989b1ba5d8588e90c92cc5d83a94a334608d91aa51828cdf1761762c4539aa3346892e1ae364688d51921ae418688e71aa5e8448b91924d86a8c129c304b50c11d235c6a8c9274354688e911a20c73966558738d710220c3449b16a3345d8d51d21764e8388832acad)
cert_44_25)

set_option maxHeartbeats 8000000 in
private theorem cert_44_27 : ClosedState 43 238 (0x100000000000000000080000000000, 0x4000000000000000000607c14001807c1e000000000000000) :=
(br 65
(k 6 14 0x1a22d438c6889b17e5685c8b516e668688b519a34c9d0d31a2334719ce172334718b51a2518458b713230cab06897e6082d4cd2f433c5f8e7186598668d11ce38ce1)
(k 8 18 0x3846885989f1a25a8588a117e728578e118633cc10e52f42f4708af19e2dc6993a17e0e1224b714238c6599a1761ca334c70e517631c5a8b738c394b30e31c21c4c10cd16e34c7093a1d8688d317e264ad05692e1dc334698c31622cc728e32242642cc4c96e4584c8cb2142644e8ad21c17a33457996338148791862643383045f196428ad0d61a23844c8ad21c3b12c2f4718cb0cf1963444d9121dc31cbf1c20ee6684c8ad34c394688cf19a38c5989f0e10ea2b45e8cb1ca3348b0ec34c388d1196428de16a2c42cc689161bc1ac6186717e0ec4b0521124b88728c274428e31ca2dc658990cb2c45e86995a11238c589465585187290e38c598728cd22c5b86593e0cf1a64e8e71dc32c5a8e71e41dc738cd1c656872956384b9))

set_option maxHeartbeats 8000000 in
private theorem cert_44_28 : ClosedState 43 238 (0x100000000000000000080000000000, 0x4000000000000000000607c14001807c0e000000000000000) :=
(br 64
(k 6 18 0xd30e726c678c71661824184318632c4c8739c21422244706399a5c8e30d1186304e50991a631c34cb91a2394ad0e5186588508e50f2344608c30cd1ca5783a9462c4bd)
cert_44_27)

set_option maxHeartbeats 8000000 in
private theorem cert_44_29 : ClosedState 43 238 (0x100000000000000000080000000000, 0x4000000000000000000607c14001807c06000000000000000) :=
(br 63
(k 6 15 0x34c39c568739063344099e30c6585d89f1ca2f4658d125c1dc418bd304264698b11965584e8e517e34c568c3102304c70811061c45b87297a32c689c618231c588b71862d4b306694226c3b8ad10632ce1)
cert_44_28)

set_option maxHeartbeats 8000000 in
private theorem cert_44_30 : ClosedState 43 238 (0x100000000000000000080000000000, 0x4000000000000000000607c14001807c02000000000000000) :=
(br 62
(k 7 15 0x678c11c45b8c719a17e17c3b83b16e34c638ea17a2845a9960d12fc5a8bd19a19e6590617a344274c10cb2ec810bd13a334e10c715a17a418b712e1865a881196344709c615a34c31c6996a5886988b16e25c668cb1c22d4b9)
cert_44_29)

set_option maxHeartbeats 8000000 in
private theorem cert_44_31 : ClosedState 43 238 (0x100000000000000000080000000000, 0x4000000000000000000607c10001807c02000000000000000) :=
(br 98
(k 6 13 0x1c630c5f8c116a384598bd0e31822bc698b91664d82f87f1721e4304712ac34c3b8cb16a2b45e8638b51fc7393217e2cc4d8af1c23345e85f8b32ac5c8d32741bc718e110e12c5e8c31622e4a3)
cert_44_30)

set_option maxHeartbeats 8000000 in
private theorem cert_44_32 : ClosedState 43 238 (0x100000000000000000080000000000, 0x4000000000000000000607c00001807c02000000000000000) :=
(br 100
(k 6 13 0x19e2ace51ce31c3946f0589ca304678bd16e5782e4e52644d8bb0c7182394688e118a4e815e2f4810ee21433936384728e333419a678ab16631cad)
cert_44_31)

set_option maxHeartbeats 8000000 in
private theorem cert_44_33 : ClosedState 43 238 (0x100000000000000000080000000000, 0x4000000000000000000607800001807c02000000000000000) :=
(br 106
(k 6 14 0x3945a89b18a31c378cd0b509d12e2d46f132174710d319e30c638bb13e38c62902176334558e31623943947718a2cc4f97209f214738b10e51a631c9d17a2cc830851ce26cc90b50e11861c4c713a2cca1)
cert_44_32)

set_option maxHeartbeats 8000000 in
private theorem cert_44_34 : ClosedState 43 238 (0x100000000000000000080000000000, 0x4000000000000000000607800001807c00000000000000000) :=
(br 61
(k 7 17 0x5d9422c43e8c711213a1f4518de1ca31c698791c2314558e712e264cb0af19639c274a31662246289718e40825ce50da3845d9921023545f8cb18e3847199a0e128c668a10e11243185b1a630c4c8588bd25c2845e96a418598e318e2c47097214239c668cb1362fc608830cd1f44c8ad0ad166408c517a38cd1)
cert_44_33)

set_option maxHeartbeats 8000000 in
private theorem cert_44_35 : ClosedState 43 238 (0x100000000000000000080000000000, 0x4000000000000000000607800001803c00000000000000000) :=
(br 74
(k 7 20 0x1ca334394bb13a0b130c668bd13a264af0689ca1126686d13a5b87386912e1bc4187d13a39466858992304c70cd384394578c70da384a30c31321bc4d8e3182384649661ca3344e87296e264688bb1c22ccab0c91c22ac5e8bb1a2568394b713217c638b51c25c8688c919a384608e3314132344bb16630cd5)
cert_44_34)

set_option maxHeartbeats 8000000 in
private theorem cert_44_36 : ClosedState 43 238 (0x100000000000000000080000000000, 0x4000000000000000000607800001801c00000000000000000) :=
(br 73
(k 7 18 0x408991562144b8b118e18e39c7297e0d52cc588d31ce32c2fc6a98e13c6d0e707f31c6982d0c71bc5c8a331439c4b8608cb1a2728fa1aa31c5c8cb1c61822d4e527c31c3e8bb1a6394af0bf1762cc608d10bf27c288af0bf1ce2bcc50e5284ad07d15e384628ad324314638638ee1364f8831ca3247199a18e27c38cb51921ca668af2dc38c3b881162354558c118a344bd)
cert_44_35)

set_option maxHeartbeats 8000000 in
private theorem cert_44_37 : ClosedState 43 238 (0x100000000000000000080000000000, 0x4000000000000000000607800001800c00000000000000000) :=
(br 72
(k 7 17 0x38c5f98e384384668bf2dc176708b71ca2e4810cd1c64f8569321c22ccb10b113a2843b8e71162542fc9f1c238cd507f16e2e4608951622cc728e32ac15e2ecb71323845999218e27c39c5a88312a708a319a13239c588932b4648d53142b4628831122c4738e534c15e5a8c91622846989913e2cc708bf18a618cf)
cert_44_36)

set_option maxHeartbeats 8000000 in
private theorem cert_44_38 : ClosedState 43 238 (0x80000000000000000080000000000, 0x4000000000000000000700fc0003f00c22000000000000000) :=
(br 69
(k 6 12 0x718e11260c2648618dd1c21ba2f4c92dc1924a8ad0e31dc5d8c53041e4408598ad1c24a8970e526ccb04e9662545e87715a1e4448cb1b6384df)
(k 8 20 0x31c648369260e52dc6590218e3e87906496e48832ce518e4b8c507296e5e8658658fa3845e96a0bf132578e50ee2f45a85e8e125c2d4c51966086e8811722bc648c11c61ca2e45f8c924c122639365682cc568e131c7285b8b51c23046295e0bd196639364482d4c71c23145e85e8bf3049d0e31921ca6589d13218632c5a982438186729c226c30c4d8991dc304bf0690f22246189b12e3845c99618e5d8498dd18a2645d8b916a1263c84f0c116a4b9c63247f0dd19230c6282e4b7196224489ca2ecdb07d126172384810db1964483845d8be4c8126598bb17c5b922091176374638be4385986b0e21cc3e8931c232c970b11c22fc5e8ad1fcdf0c910e25c638c11ba31431c708dd2ec13a2ecb715a2d49b04d9723143c8891926d85687f1722246e9c632c85))

set_option maxHeartbeats 8000000 in
private theorem cert_44_39 : ClosedState 43 238 (0x80000000000000000080000000000, 0x4000000000000000000700fc0003f00c20000000000000000) :=
(br 61
(k 6 16 0x1862746e8578e512e2745a8bd204488489660e3304569321b631c790bf15a136274568b33946e9c217a3946d99218e658b90cb12a31c5d8db12e2f4df)
cert_44_38)

set_option maxHeartbeats 8000000 in
private theorem cert_44_40 : ClosedState 43 238 (0x80000000000000000080000000000, 0x4000000000000000000700fc0003f00c00000000000000000) :=
(br 65
(k 6 12 0x38c5b8cb13a17a30c4c89d3045d8dd17217236cdf0659322142c4810569323e8dd1922fc32c409367285c8cb1b610e2e4648c725c5d84e916598318771022cc4b89507295a458bd1ba37ce1)
cert_44_39)

set_option maxHeartbeats 8000000 in
private theorem cert_44_41 : ClosedState 43 238 (0x80000000000000000080000000000, 0x4000000000000000000700fc0003b00c00000000000000000) :=
(br 82
(k 5 10 0xc917a22c5b8c3304384df08b1be2c4648b91ba658608db2d430c388af1c22dc4a8911922d4e3)
cert_44_40)

set_option maxHeartbeats 8000000 in
private theorem cert_44_42 : ClosedState 43 238 (0x80000000000000000080000000000, 0x4000000000000000000700fc0003b00400000000000000000) :=
(br 71
(k 5 14 0xc51923042dc529961c2324bf39461832cb114a1ec438bd10624c4c8911c22fcdf0af18632ce3)
cert_44_41)

set_option maxHeartbeats 8000000 in
private theorem cert_44_43 : ClosedState 43 238 (0x80000000000000000080000000000, 0x4000000000000000000700fc0003b00000000000000000000) :=
(br 70
(k 6 16 0x324418bb0e51be6586590222c5a8729ba1d44489d05d9ca628e30b717e32c4489513a3742c44999237c7098e0df2cc718b516e324bd0489ca37c448b919238cdb)
cert_44_42)

set_option maxHeartbeats 8000000 in
private theorem cert_44_44 : ClosedState 43 238 (0x80000000000000000080000000000, 0x4000000000000000000700fc0003a00000000000000000000) :=
(br 80
(k 5 12 0x1725d89736c478e11ba38c2cc6e8e51c2638728c72fc37c459820bd37c17671982274304c717e384c3)
cert_44_43)

set_option maxHeartbeats 8000000 in
private theorem cert_44_45 : ClosedState 43 238 (0x80000000000000000080000000000, 0x4000000000000000000700fc0003800000000000000000000) :=
(br 81
(k 7 17 0x8111a284bf116274598bd1922243245c926083384388a117e2f43b9c61ca6d84e8608e31662746d8a12dc1b620c72936284609161ba2445f91a37c7098e18226c5a8c71ba5d84e8a51ba304508c915e37c4785297e1323746097a6185d8c10c122c708b50b52cc6f8db17230ccb)
cert_44_44)

set_option maxHeartbeats 8000000 in
private theorem cert_44_46 : ClosedState 43 238 (0x80000000000000000080000000000, 0x4000000000000000000700fc0002800000000000000000000) :=
(br 84
(k 7 17 0x32c5f0e51d43948b06e8db3946f94608f1ec518db1625a86f8b122437cbb1c60e30ea658af1ba2fc5d84791617e438891be6085c88717637c428a50bb1f4589860c3394368b512e37cbd0dd1921c66089306095a3745f8b31b6518bb16232c5a98e1ba31c5e93a0b531c6d8bb0f62146088f1ca2e45f8638c130ca1)
cert_44_45)

set_option maxHeartbeats 8000000 in
private theorem cert_44_47 : ClosedState 43 238 (0x80000000000000000080000000000, 0x4000000000000000000700f80002800000000000000000000) :=
(br 102
(k 6 17 0x5c8a90ea658870cb1823587b11a0b132c3a88918a30c8f0548c115a2dccb1dc18e2c4cb20c5e86189d18e2bc489361625d832cc71721fc4e8bb17a518e3037cbd30c5d8c11ba204a1)
cert_44_46)

set_option maxHeartbeats 8000000 in
private theorem cert_44_48 : ClosedState 43 238 (0x80000000000000000080000000000, 0x4000000000000000000700f80002000000000000000000000) :=
(br 83
(k 7 22 0xdb1be0334c9142374a917e2dcc117237c6d9462cc2dc0ea668c91522742a4630e66087716636cc31c20cd192608ad146384598db1be5784185d0ee204458a317e2b4e30e11be36c6e97618238c588e1192528254528c3304708df152224598b11b617e6499619a6282745c8e33349b)
cert_44_47)

set_option maxHeartbeats 8000000 in
private theorem cert_44_49 : ClosedState 43 238 (0x80000000000000000080000000000, 0x4000000000000000000700f80000000000000000000000000) :=
(br 85
(k 7 20 0xbd1be17a7088d1220df0d23041c87d32c5d8bd2a40962a44998e19a658bb1c25886f8bb17e2dcdb0db1c21964b88b152598638bb1b63946f86d9622cc709421c232c5a94a0cd2c43f8bf0ea2ec394891821122ec70942294c30659622cc6d8609422945e98a1c24c8618cb1122bc668991c24d8658db18a1c232c6d8f2182618b3112538e3)
cert_44_48)

set_option maxHeartbeats 8000000 in
private theorem cert_44_50 : ClosedState 43 238 (0x80000000000000000080000000000, 0x4000000000000000000700f00000000000000000000000000) :=
(br 103
(k 7 26 0xdf05888518a30c3e8ad1c22f43b8be1d45f93238c2b46593619a394638b11c618c5e92e12e394719560e316a26c598e10c25694216216c718c31364486f9161722f47186f8730b622c7190616238c810de4683b8bd1122cc458a11c238c6191e16a23c5f8b3112134568cb1ca518668c319628c508e329c3946689b0cd1ec4c88f1c6384c90bb1be204618cb1163144e85895e2d45e8c9075116224568b528ca5)
cert_44_49)

set_option maxHeartbeats 8000000 in
private theorem cert_44_51 : ClosedState 43 238 (0x40000000000000000080000000000, 0x40000000000000000007801fe007080004000000000000000) :=
(br 78
(k 5 12 0xdb0db176508b90e111a2646f8d517a5188916e1b235c6f8b92fc2e45e8d517e528dd)
(k 8 23 0x4a8b517636c36cd70bf1c22546d8d724435c990d917e578384db17e3b8608b71cc2fc708388b512a2345796e17a6d9360d72bc498d92e41625b8df0992e4dd0708b91ba5b8771c637c2d4d70d91ae38cbf09b17e374bb0d917e5794218215e2fc6e94235425c47972528374b71c223c6f8384c123438c6f8b926436c6f9620bf3746f97a17a2dc6c95e1b6384588bb182528d528c0dd2dc518b114237cbd17635c3645886c96e284d522c16e2f4468b928435c9b1c62bc5f8c10718566e90205097a2e4df0bf28c384c122436c1726f9163643045c9361767084d8b51c26a90e11a1423785c96e2f43046c85314a5f85e95e17e36cdf0bf0c12dc6f9ba4285b86b91e2e416e3797e16e5085b9ba1723746d9be4182e43d88d182354a30db17a1b650936172364b30b52dc3647188d16e5f835cb90f621c5a8b31b236c5b8c10b3224e10bd1322dc5f8d92bc7f))

set_option maxHeartbeats 8000000 in
private theorem cert_44_52 : ClosedState 43 238 (0x40000000000000000080000000000, 0x40000000000000000007801fe007000004000000000000000) :=
(br 79
(k 7 17 0x35c2dcd90ee1d4408850811c23541e9421ae458e30b91ae6f86c8790d538c6e8892942dc708df1ba5987189b1c2374bb0d72bc2dc5086512e3844497a1ae304438a50bd22c578e128c3645d8c11ae0ee2f4e10e11b235c5d94238cbf)
cert_44_51)

set_option maxHeartbeats 8000000 in
private theorem cert_44_53 : ClosedState 43 238 (0x40000000000000000080000000000, 0x40000000000000000007801fe006000004000000000000000) :=
(br 84
(k 5 11 0x5e8d50d516a36c9f1362cc6086f8d516e234579420c1374bf0b917e4e8d7)
cert_44_52)

set_option maxHeartbeats 8000000 in
private theorem cert_44_54 : ClosedState 43 238 (0x40000000000000000080000000000, 0x40000000000000000007801fe002000004000000000000000) :=
(br 86
(k 6 16 0x35c6f8db384388dd08512622c488e31ae2bc8d0fe1b65a86f88b1ae11c5a8af0fe384a10708b911a2d46e89f35c9916e17a35ca90bd12e21c6d8a50b7284549aa0d724c2eca10fe2a4518851be3749d)
cert_44_53)

set_option maxHeartbeats 8000000 in
private theorem cert_44_55 : ClosedState 43 238 (0x40000000000000000080000000000, 0x40000000000000000007801fe002000000000000000000000) :=
(br 62
(k 7 16 0xdd13e15e2fc4f8c61ec43827c7325c2f48b38c2a46f8d71b22e44389f2cc2dc374b316a37c5e9261b23744c8b514a37c5985f9ae41816e159c6374608bf0d72cc549360a10e62645e8b924c4188711635c35c5f93e1ae4d8d93842e4568bf1524e82dc5a8650f61bc4f8df24c428af142374bb)
cert_44_54)

set_option maxHeartbeats 8000000 in
private theorem cert_44_56 : ClosedState 43 238 (0x40000000000000000080000000000, 0x40000000000000000007801fe000000000000000000000000) :=
(br 85
(k 7 19 0x1c62dc6d9726a8af166364172354df0ea2cc6c97e17e224708b31b25285f9520b72cc6a8db3043645b8a911a22c608d528c1c636c9310a5686a85b8fe37c438bb1821c62fc7094a182569420709762e4930df2842fc4694622cd70b70bb2fc384a31122a46c93a09d16218c4388f1b66a86c8e316a5b8c126c35c5a8d91c62bc18cbb0e12fc9f)
cert_44_55)

set_option maxHeartbeats 8000000 in
private theorem cert_44_57 : ClosedState 43 238 (0x40000000000000000080000000000, 0x400000000000000000078017e000000000000000000000000) :=
(br 103
(k 6 14 0x1b2214508ab0d71ba2cc6d94a1822fc599121cc364608fa1b62cc6c95e1421cc3e8d91ae3548b0b115a2ac6088f15e4b82d4ad1ba37c6b8db0d71664590e17e304548dd1322cc559361ae2645a8bf09926c9f)
cert_44_56)

set_option maxHeartbeats 8000000 in
private theorem cert_44_58 : ClosedState 43 238 (0x40000000000000000080000000000, 0x400000000000000000078017c000000000000000000000000) :=
(br 97
(k 7 24 0xb90e117e35c6f8e324c2fc1d4718bd17e4f8a915e4886091217e4082e454926418718b921413e3c85b16a204418af1c24385a9161c6182598af17e4a835cc10e32dc408db26c304578df17e2e46c8db25c27c3e85a9ae1ae5c8971c22bc9908512625c6d8af2ec2241b2598892444d87b1022ec7093a0db13e254c12940ca1bc4f972264608df1ae1ae2fca515e09f2e43d889102264528df2745e9461be0e44d87514a3046b95617e26ccf)
cert_44_57)

set_option maxHeartbeats 8000000 in
private theorem cert_44_59 : ClosedState 43 238 (0x40000000000000000080000000000, 0x4000000000000000000780178000000000000000000000000) :=
(br 98
(k 6 17 0x2fc718bd0e32242c4831b226417a6f9861ba2f47193e2741c2274479b62646f8bf17a38c3845d8df1c6438274e117a2fcc30c31c24f8af28c30ccf0c31c65586d8ab19e38cad)
cert_44_58)

set_option maxHeartbeats 8000000 in
private theorem cert_44_60 : ClosedState 43 238 (0x40000000000000000080000000000, 0x4000000000000000000780170000000000000000000000000) :=
(br 99
(k 7 20 0x599ba38c26c719062fc6b8628b12343e8608b10dd2dc7f0db18a28c6e8bf1bc1ae6d8bd11a284589160b91ba4d85f13a2ec298b30ee1bc418b115e4c86089918a2f45f8891ba1ae2fca30bf2ec9f1861822c4cf0d71363145f889186558e10a10c11b6498ad132384d5)
cert_44_59)

set_option maxHeartbeats 8000000 in
private theorem cert_44_61 : ClosedState 43 238 (0x20000000000000000080000000000, 0x40000000000000000007c289c007aa0800000000000000000) :=
(br 69
(k 6 14 0x5e89515e164df1b2344608b510615e374bb0931a21f45a9a60671066f8d917a3045d8991aa6582bc911063747f)
(k 8 20 0x1be2346e8b51aa2543743647d0ea2c46986e97e2e42c44a8b717e364df25c6886f8dd1a63845e8a51321f43a85e97e3d83c8bb0d63845885e8bf30c2c4dd1a22e4509061763746989906c94a3546892e6586c8dd0b31b2344529be1be2f44a97e32c37c2fc6316a344589a64985f8bd1a63546f8a1093106278dd0b30ea2d8254b721437c37cbd1722546c8d51ba488bb1dc17e2d4c31ba16e488d31c20e12945a8b125c1ba4a8cb214384a111a36432c709723443045f8df1a24995e0991666f8dd17e1ba2d4b106f92a2ec588bf2bc810b71721cc20c3a94a3843546c87b1965e85088317227817a5f8830b25b8631423e86f8bb30c2f45b8bb2bc688dd1fc0b9294d31763842ecd50bf1fc618bd0dd1962ecd904c8d32e4498c30a12f46a8d937c37c579a24380f65f8a11322cc6e9be1ba1ba6f8990ea698488670ea2c4850bf0f22f44b9961422d44a9b230c89))

set_option maxHeartbeats 8000000 in
private theorem cert_44_62 : ClosedState 43 238 (0x20000000000000000080000000000, 0x40000000000000000007c289c0072a0800000000000000000) :=
(br 83
(k 5 10 0xf25f88d1762bc294588bf37c344468e11aa2ecb70b13742ec6a8b12d432c4a8671662d45d8b71a6384d9)
cert_44_61)

set_option maxHeartbeats 8000000 in
private theorem cert_44_63 : ClosedState 43 238 (0x20000000000000000080000000000, 0x40000000000000000007c089c0072a0800000000000000000) :=
(br 109
(k 2 3 0x1fc5f8dd)
cert_44_62)

set_option maxHeartbeats 8000000 in
private theorem cert_44_64 : ClosedState 43 238 (0x20000000000000000080000000000, 0x40000000000000000007c089c0072a0000000000000000000) :=
(br 71
(k 6 15 0x2bc5382f4c12dc448d906f8d5176619421be3646a92634c354dd0df1623646987b1ac30c579a21b229c418d3132304374bb1624386f8b71a6284708c12fc37c588bd14e658db)
cert_44_63)

set_option maxHeartbeats 8000000 in
private theorem cert_44_65 : ClosedState 43 238 (0x20000000000000000080000000000, 0x40000000000000000007c089c007280000000000000000000) :=
(br 77
(k 5 9 0x5b86b10e16e6c86e9a60b71866a8dd2ec6d85d8db2bc13c3e8af10e36ca7)
cert_44_64)

set_option maxHeartbeats 8000000 in
private theorem cert_44_66 : ClosedState 43 238 (0x20000000000000000080000000000, 0x40000000000000000007c089c007200000000000000000000) :=
(br 79
(k 6 15 0xcb16e354374a51426c82542b1262bc438b10f220c5b8d90b7294df1a21b232c688851862fc6e94e0bf3741c2244b716637c5f94a1d4d3)
cert_44_65)

set_option maxHeartbeats 8000000 in
private theorem cert_44_67 : ClosedState 43 238 (0x20000000000000000080000000000, 0x40000000000000000007c089c007000000000000000000000) :=
(br 81
(k 7 22 0x166698751422c4af07a2546d8bd1b221c364698b71fc2f4408db1624786e92e1a6374df06f96a374a70950ee24c3388f16229c4c8d91b625c609961ba5d8578790fe2045d87b14e34c608751c2284bf0d90762bc3588b0ca37c1626e8bd32c6d8bb1a24f8d5)
cert_44_66)

set_option maxHeartbeats 8000000 in
private theorem cert_44_68 : ClosedState 43 238 (0x20000000000000000080000000000, 0x40000000000000000007c089c006000000000000000000000) :=
(br 84
(k 6 14 0xc11a61aa488af0df0ea244a51ba36c5886e9b2182354a30dd1b65086e8a118629c438db15e4d86185895e21c5097a1be3646e8db1761ba5088f1362e42846194e34c9f)
cert_44_67)

set_option maxHeartbeats 8000000 in
private theorem cert_44_69 : ClosedState 43 238 (0x20000000000000000080000000000, 0x40000000000000000007c089c004000000000000000000000) :=
(br 85
(k 7 18 0x7905a9be588e10ea32c1e458906162538d11aa1aa1d4418d914e4382943e8cb1865e8b90a52bc7097e11a3846c8bf2ec1d46c8b70d52ec588cb0f2548db0d11b22445f8a110a17a5b8bb1b634c4b8e11aa518354df1b21aa4287514e2fc6993e1b234c9b)
cert_44_68)

set_option maxHeartbeats 8000000 in
private theorem cert_44_70 : ClosedState 43 238 (0x20000000000000000080000000000, 0x40000000000000000007c089c000000000000000000000000) :=
(br 86
(k 5 9 0x688a11ba2ec5a9be16a384384bf14e37cc10df1ba548d5)
cert_44_69)

set_option maxHeartbeats 8000000 in
private theorem cert_44_71 : ClosedState 43 238 (0x20000000000000000080000000000, 0x40000000000000000007c081c000000000000000000000000) :=
(br 103
(k 6 18 0x37c698b11322a45e8c11863745f82a4589ba344508ab17e1a4608ad1aa518698ad1be20c34c608ad1aa5190e1c23046892e1a63846a8c122c34c9f0d315a4d8db)
cert_44_70)

set_option maxHeartbeats 8000000 in
private theorem cert_44_72 : ClosedState 43 238 (0x20000000000000000080000000000, 0x40000000000000000007c001c000000000000000000000000) :=
(br 107
(k 7 21 0x1a23c82f4df1b257820cbd16e218344df1b2278384b717a2d837cbd1b23846711e1be1a26c88315a244708e62fc678c3172354354bb0689be26c708af0d91363849f1aa2e4678c31763f86a9460d137c5d8688bb2ac37c6c95e28c708cf22c698db)
cert_44_71)

set_option maxHeartbeats 8000000 in
private theorem cert_44_73 : ClosedState 43 238 (0x20000000000000000080000000000, 0x40000000000000000007c0018000000000000000000000000) :=
(br 98
(k 7 22 0xb11b22fc249a617e2e46e88112a5d813c6b9aa3f88d0699aa32c850d91561724f8b117a23c8b0f233c3843484f0be23c4d87d10633cc116a0e2384148831562544f85f16a3545889707a23c34c1e90e32c5e85e9365182fc4692e22c598d70bf1ae3645e9462c4364ab17234432c6c93e354a5070982568c3)
cert_44_72)

set_option maxHeartbeats 8000000 in
private theorem cert_44_74 : ClosedState 43 238 (0x20000000000000000080000000000, 0x40000000000000000007c0010000000000000000000000000) :=
(br 99
(k 7 25 0xbd0bd2bc6f8d110634c5c8b504188119e1c46c86b2845c8d316a4d85e8b5172548d70bd10a2d4c30b92dc2e46297610e1bc5c8bf16e2ec6c8d719e488578d90af1b25086518a3443145c8de2fc418d327c33c578bf0cf34c5b8d71be214a30df1ae2d46194e16a2ec538910ad13e35caf14634c5c91636c35c6f88515e30c2bc3d97a2dc698b51b64985c89f0c12fc618df1b213e698db1a24b8e1)
cert_44_73)

set_option maxHeartbeats 8000000 in
private theorem cert_44_75 : ClosedState 43 238 (0x10000000000000000080000000000, 0x40000000000000000007e1012002ab0000000000000000000) :=
(br 74
(k 4 12 0x18a658db0b71962946a8b91626f8d716a3044e8b3)
(k 8 20 0xcb2cc6e8db0f61a62f45885787709a3745e8b11b62e4ad23c1622ecdf18236c6686f95e1622ccd32943985985e91e32c2f4608cb0e62ec6b8792948305799a0cf162529a637c6d8d711643821c2f8d737c35c6d8b134c2c4358db1cc33ccd03f8cf294b70c53043348b22411636c20cdf2b42fccd0db1fc17e334b72f46a85998a2e436c678d31722f4a50631063345c9761a62945e8c13742ecb51a24b86d8b30cb166438344c51ba5d8608df1b62ccbf1623542cc5f96e1626b8b924c2cc5d8bd0af17a5683e8650ea214528cd1ae44817e2b48111620c528d73045e8d531434cdd0d3162314669b633c910688cf37c37c6b982374668668df36c5e8d32742cc6a8668ad32c1661d4659021b65285991a244af0cb1ba244578d51265b86688d0ea214688d52fc1be6d87b19a24c6a8dd16e58815a429a6334334971a211e25c458da2745999e0cb334c51ae2e4a1))

set_option maxHeartbeats 8000000 in
private theorem cert_44_76 : ClosedState 43 238 (0x10000000000000000080000000000, 0x40000000000000000007e1012002aa0000000000000000000) :=
(br 76
(k 5 13 0x1122845682e45689d1aa6f9a22541061dc479be3045f99e1ec658dd1a61a6254b7)
cert_44_75)

set_option maxHeartbeats 8000000 in
private theorem cert_44_77 : ClosedState 43 238 (0x10000000000000000080000000000, 0x40000000000000000007e1012002a80000000000000000000) :=
(br 77
(k 5 12 0x931ae1a63b8bd12a0bd1666096e2846d83146e9821b65689916e578568b71763144a873334688b9)
cert_44_76)

set_option maxHeartbeats 8000000 in
private theorem cert_44_78 : ClosedState 43 238 (0x10000000000000000080000000000, 0x40000000000000000007e1012002a00000000000000000000) :=
(br 79
(k 6 17 0x16a4986d8d70f222ca10d21a637cd10b72f43746b8df1b665837cd11262dc34cb117a5785e8d31be35cc1034cad0ce264608d7136578a10be20c588cb33c32cc509b1a22d45b8c51ba5d86b8b11a22ec3c8cf1aa36cbf)
cert_44_77)

set_option maxHeartbeats 8000000 in
private theorem cert_44_79 : ClosedState 43 238 (0x10000000000000000080000000000, 0x40000000000000000007e1012002800000000000000000000) :=
(br 81
(k 6 19 0x2d4df344588b31762642bc9b18a1be4b8589ba0c22b43587512e2c4d30b918a6b8468a51ba24c4a8c51721a6569961ae1ec698dd30424c5d96e166344628b72fc2bc37cd11763146e8629621665b86997e4f8d5)
cert_44_78)

set_option maxHeartbeats 8000000 in
private theorem cert_44_80 : ClosedState 43 238 (0x10000000000000000080000000000, 0x40000000000000000007e1012002000000000000000000000) :=
(br 83
(k 7 21 0x1622d419e58887112698628cf11234ccd0d31022e45b8511ba2d4628bd2b434c668cf24434c678b918a2d49706f99e2cc5a8dd18a3345e95e0ad33c658dd1722f4629b60cf37c668d327434cd70cb11e2045b8d312e2e46b86d8c52b46a94619e34c6d8af1be2e4408698df25c254911465f82e45f8c52043b85f16e2cc6e9761a6172518bd16e2646a8dd12a4d86a8cf1962fc37cb31762244e8bd18a3749f)
cert_44_79)

set_option maxHeartbeats 8000000 in
private theorem cert_44_81 : ClosedState 43 238 (0x10000000000000000080000000000, 0x40000000000000000007e1010002000000000000000000000) :=
(br 97
(k 6 17 0x12e34c629aa2dc608bb19e35c34c5a8a117e2bc6293e17a2ec678db18a3b8d116618235c628d12641aa6699616e0cb16e23ca71b6284608b518a668b91a24a84f8db1a22fc3d8c5172354a3)
cert_44_80)

set_option maxHeartbeats 8000000 in
private theorem cert_44_82 : ClosedState 43 238 (0x10000000000000000080000000000, 0x40000000000000000007e1000002000000000000000000000) :=
(br 100
(k 7 20 0x29c8b1822642b45e93e1963988517610a2ec608d729437c678d31764e86b8b728c1462ec459be3048d0a51b629c6b89d1462e4930d319e4d82ec9317a1ec598a510e33c911ba0db2f45d8dd19e6685389d1ae36c9506d99a34c428bb17e618c5)
cert_44_81)

set_option maxHeartbeats 8000000 in
private theorem cert_44_83 : ClosedState 43 238 (0x10000000000000000080000000000, 0x40000000000000000007e0000002000000000000000000000) :=
(br 108
(k 7 18 0x6f19236c628a51760db37c6594e1aa37c6b8618c529c6d92a18a35c6a8a516233c910a71ae37c930df17a3146091219a29c9b0bb19e4682f88b09232c32cc51122c4538df0c133c5d8db27c37c618910ea2344d8db1a617a5286a8df27c5d8b519e4b8294c50f621c588d31aa33c6f8b526437c6a8b30d533c37c9f0cf264699420952742e84794e1bc598cb1b612a6f88d08f1be5082c8db09a37c9f12e354a3)
cert_44_82)

set_option maxHeartbeats 8000000 in
private theorem cert_44_84 : ClosedState 43 238 (0x10000000000000000080000000000, 0x40000000000000000007e0000000000000000000000000000) :=
(br 85
(k 8 24 0x214588cb19e1165686888921c1623c8cf1266685c8b10ee2cc5e9b21b25289b08319a22c5e8df1b26085f89517232c568b71a24c86f8d919a4b83b8cb12e2dc528d92bc2f45996a19e2fc5787f16a2c4c30950d137c568cf14a4e83b8ad10e1724b8b714a3645f9760c31962fc4a8f216e33c618bf19c2f4b30cd22c568568cd25c4d85693a2d45d94e0d11762b452879112274df35c3045b8851761b45689d17a22c6b8d13242bc5c8930e62944488714e2345686f8cd22c3f8970df274658d736c284458bd1b632c3547f0df16a36c6792e196578659822fc648bb27c3343f88710a29435cad13a324618971822dc5d86f8bb1624f8d917e354a3)
cert_44_83)

set_option maxHeartbeats 8000000 in
private theorem cert_44_85 : ClosedState 43 238 (0x8000000000000000080000000000, 0x40000000000000000007f0a00006d80000000000000000000) :=
(br 76
(k 6 13 0x2e42fc5c9463742e4388cf0dd172519860d12fc6e9521a2374678b90c928c6c95e0bf1721dc5487918e618d51b2588618b91ba28c2fcd5152364b30cf17a3545896a192184128c7186314598a316a2c4bb)
(k 8 21 0x2fc598d90c318a18a4488317e2cc324b90c51662e4b506f1066e8cd1aa5181ac3b8891261ec688d93242cc5188116a3448317e1926a8438b518e2f46a9620872fc598c536c9d0c50e21f46d8b71720c536c638b92fc3645c8d62f46a85f8db20c2bc6c8b91161f46e96618a2cccb146162668d125c12e364b1172116338cd1062fc498669a21865b8db0b13542c46a9764a84e86585f0fa2e46a8bb2c44982748b12e2fc5e8dd3246782f4cb1262fc890bd15e6884388b36c36c688dd36428ccd23c28c5c8b716216e3344186919218c329862041b25c88d19a458b50970ca1744988d16a598599b63545d86a8b5374679220b92dc2e46a8cf1e4598dd0bd1723745995e364374648bd19e3546893a17e1a43288112230c588cb1666d85f8d1334a9))

set_option maxHeartbeats 8000000 in
private theorem cert_44_86 : ClosedState 43 238 (0x8000000000000000080000000000, 0x40000000000000000007f0a00006d00000000000000000000) :=
(br 79
(k 6 15 0x6a8bb16a2346686c9ba24c334c50af18a3346786a9ba2248b0711b2354309061b22d4548b1172478548cf17225c378c70c92c4cb1b60b51245b8db2cc172648831963346e8a916a2dcd1)
cert_44_85)

set_option maxHeartbeats 8000000 in
private theorem cert_44_87 : ClosedState 43 238 (0x8000000000000000080000000000, 0x40000000000000000007f0a00006c00000000000000000000) :=
(br 80
(k 6 16 0xb919a23ccb2c46c8d50dd2cc57817a6292e2a46c89d18e354598b930c354910c30c3152658770dd2cc6893e1a25b86e9761662bcdb)
cert_44_86)

set_option maxHeartbeats 8000000 in
private theorem cert_44_88 : ClosedState 43 238 (0x8000000000000000080000000000, 0x40000000000000000007f0a00006800000000000000000000) :=
(br 82
(k 7 19 0xdd2cc1ba2e4c91aa518364c92bc374bb0450f22244b88317e2ec5489332c1ba588af2540be5f8bb1666d82488b0fe1dc418d51262a41dc6c95e192374bb16636c9f0c91761ba5785c93e36c36c9733c0be6a8cb2d45b8628c91b633c5199a18a2cc314cb12a5e86a8770d92cc314db16e2f4a1)
cert_44_87)

set_option maxHeartbeats 8000000 in
private theorem cert_44_89 : ClosedState 43 238 (0x8000000000000000080000000000, 0x40000000000000000007f0a00006000000000000000000000) :=
(br 83
(k 7 18 0x1ba498b519a33c3445a89517a3346a94619a1f4508bd12a2c4c709112631c6a8b12fc2e46a8931522fc3e8b517a1ba3446796e418a50bd1b2244b30598a33745e8871262fc688cf19219a5499615e2fc1f88512a3545889119e2cc5b8a119628c639b611e2cc3e8871022944a8b716a284518cb1ba5d8528c91322d4588d50dd1925d86c8cf2a46d8648bb15233ccb0dd2cc9f)
cert_44_88)

set_option maxHeartbeats 8000000 in
private theorem cert_44_90 : ClosedState 43 238 (0x8000000000000000080000000000, 0x40000000000000000007f0800006000000000000000000000) :=
(br 105
(k 7 17 0x36c2cc5e9623449706a902518668dd1aa1f44790e1aa3c89306197a24c408b90b92143e8b719e374910bd11e2ec688b71b62cc6e94219617a588dd224314508b719e2ec4086299a35417e5e9263742f4648cf102354589465285e88319224c578a514223c5d8811121b46e8b32641cc6189910623c6d8b116633c9f0cf19a27c578b317e344a7)
cert_44_89)

set_option maxHeartbeats 8000000 in
private theorem cert_44_91 : ClosedState 43 238 (0x8000000000000000080000000000, 0x40000000000000000007f0000006000000000000000000000) :=
(br 107
(k 8 23 0x3149128c30c628b5264688314c31b2204688bb1ba1ba5b9422bc1ec3e8c518e2bc238a30d22fc418811321461f4418811aa2dc8b1a64e86986919a20c5f89118a2746c84e9923748906a9a232c6c92a1863344a8d3196344408891ba3545f8bb21c2cc658c515e284308731a231c6a8b527c1a25e8d516e2cc8d04f9863245f8d112a3346c8891ba2bc8f0bd18a1666c8b516e2ec374c917e13a2bc598b716a4f94a1b2344348c911e274438dd0bb192528911a61a24c86487d13234c5a8d127ca7)
cert_44_90)

set_option maxHeartbeats 8000000 in
private theorem cert_44_92 : ClosedState 43 238 (0x8000000000000000080000000000, 0x40000000000000000007f0000004000000000000000000000) :=
(br 85
(k 8 26 0x254478a312e6c8658b51aa3f8891a60f2548931160c224c5f8891160f2548d33442f4688672bc1266a9760d65b86c8691122d46198e18e2e46a8d1112364488bb2841762f45a8a10a62dc1d883344658d319a1ac619ae1aa344508d71a64e86a8bb18e18e688d727c2c45f8a91b232c5c8b50bf2242847d2cc2cc6b835c8b2842fc4e8c73446c9321aa334cf0911a62dc598bd0b313234cb119e3643446397e1a624c6c8bf0d21f46b9962eca705d8bf354448b719e35c668d92942ec638af1662c4698a919a32cdb)
cert_44_91)

set_option maxHeartbeats 8000000 in
private theorem cert_44 : ClosedState 43 238 (0x80000000000, 0x4000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
cert_44_3
(br 112
(k 8 29 0x328578ad25c628b71321321b45693e294144628a516e3c8c930415e2ec9b1b61cc688c30652744084e8f615e274930ea2fc628a10b72c424c6d8d118a2fc5092e126528a73342dc7492a1821e41b4598bb2bc2cc4f0bb1664e83c8890f626c971562c45c8dd234334870c10c11e44f8a71861ec458ab16617a2cc658bb1263445092e33c6d8dd20c19a1ec970cf314314471262ac334498ee21c304a51862544f8b1172374648fe1d2334334bb10e274528b910618c6e8ab18636cb505d9562cc4d87b0ce1d43e8b916233432c8712611233c9f14229cd905b9823344a8e916a36c0893a43d86b16e6095e1b64d8a114e30c6c8dd19e488d7)
(br 108
cert_44_4
(br 104
(k 7 25 0x2845399a2ec3345d93e30c4c8668bb1d22f4738f62e41826694a0e9176609560bf14a29ccd1762ac4c8b91ae39c8d0cd0a517630c5f0c11e44f8ab1fc304538b91ce30c5793a19a304478e71ae2e4a915a354718931ba17626c3e8d51861765584b19a2b46b8e331c28439ca713a2a431c7d1062b43049b1c63744f8638c11ce27c748e313a558a51723348b0cb1322b46a8e321c334448e31d224c3049f15e628c9)
(br 102
(k 8 26 0x891821d21d4428db1ec4389709720c09d234e91a6324bf0db2e41dc5e8a91a621c3a8b91ae39c6d9362c41ec5d8c116236c6b96e1820db1524487b10618c6b81b2dc748738930e71ec508e911c194648d71121827385b8bb1b4428ee2e46f91e3541a62ece91be39c6a8b91b65a86f8e90d71d25b85087b1d2418a91aa21c9104494234c648b10be16e37c6a91e26cc30a111e2fc5489b1121be304d30bd30ca505d8e923c5a8c314a2c43a4811b60db186328e911c438498af1ac2dc4d08f1f4398971aa15e5c8749061a62ecbf27c3041d82ecd31922f46187b12e478228791a64e8b1172354a70bb1a6294c50d50af16e6d8a717e2ec26cc906d17a2843d8d53a42dc5789b2a45a8749723149507493a2bc6b8d5136638e3)
(br 99
(k 8 25 0x2cc258b71ba4187b0dd1fc264698e62d45c8608dd0c12644e8d321c3a46595e1ce2f45a8510c23a43a4cb0e9204718bb1622fc6f8b925c2245f8dd16e16e3e8af0e92e4931aa0f62e4388b1176374a707195a24c6a8b71ce32c5c86b17e2245d936162274538b9136374c30ad1821ac738d31761764081dc5d96a20c990e71a630cb115e3748b05b8c139c578dd1860ad38c6e90e2e4588d51d233c91061962304578911322d45d8588e91be538d317a1224d8cf2ac2f46585c9261561f4598ad2346e8df1366b84c8df17a1325589b1ae3a41165889932c2c4bf0af11626c5f8c32e495)
cert_44_12))))))
(br 117
(br 113
(k 8 25 0x628c12345e88717e28c448629621b2344a71a61a2314468b11be2e4a50d92d414e35cb118221c4b8e117a2d46289b156364688fa17a2fcc90b71be2bc4c8b11b214a2dc5a94632c8507913231c5b8bf1922ec6285d93634c6b9021862d4528b90d631c648b717635ca90af0df21c384bf0bd32c2d46496e1be32cb90df1ae5492a12a35c5b8bf14e1a25188119e3846c85e9620df1e4458b72a43245e8cb1b2428c31a64f86885c8cb11635c9f10621c5f8648fe29431c7b0cb18e548b70bf1623446b8b72645d8344c715e264528b71ae4d8b51c231437c5f8e118a35ca30df1ae2e45b956568528df16a1fc708688ab19231cbd18a1be2dc5a8c51822bcad1b2498558df16216e37c890fa2e4548ad0ad16e638c316a33c910930aa22c6587d1b2304438b71762bc6b86098a2fc2bc5b95a18a25c5f99234c8f)
(br 112
(k 8 23 0x3546e8633143d8628bb0dd2cc6590e17e37c7d16e18a3046a8cd19234c568df1962dc8b0b30c13145b88524c6c86c8bb2e42cc5b858926334538d922416a538bd1622b46e8b91b21b24b86587515a334871921625f86e98a4a8538b915a3146683c9761bc4686e91e3046f8c920c2b46e88b17a15e6286e93a1ba314569121923345e8d510628c5d92640816a6a8cb17e34ca70bd1824e8ad09d2242fc699621ba5d85d9461963045b95e196224d927c2cc568b10d5314668bb04398a32c3a89d1b234c5895e2dc364b91be1665f8c91fc3142f8830de2e46587f0ee25c5b8af17e334c305b8832145788716227c6c8bf1966785f88910e3245e8b90bf1122e49515a15e4f8d91462ecab)
(br 105
(k 8 27 0x7717a12c6186b0e61ec548b305696236c6e8b91961fc970db1d21aa589360a925c598e71b61624d9060751b6214bd172264358b11aa518d102492e31c198b715e1f45c8e71a2498498d11b62c4599121662a46a8b121c1625e8b3112304638e91863542cc9b0ee374c50b335c3a46b87395e18a39c7d17e5381fcc718a0d716e2cc491b45384c8cb2f42f4d11b61726e8638b916221c538dd1f4618a922c2fc6a8ad1723244c8d723c1ce2fcbd089172548c916e35c599221aa21c478af1a22cc5e85e9223240a6324ad15e518db18655831c4d8d11665e88116221c748ab16e2fc6b8c914e36c6193e0bd182628e733c1a23a8c50d6066498568dd13223c6a9162245886e9661125485f8c133c39c679722dc2c45f8af29ca5)
(br 103
cert_44_14
(br 101
cert_44_17
(br 99
(k 7 19 0x931361bc490ea36c738c91be1362ccb719c24c4d8b916e0fa4f8738b3234af12e0d51ae49837c419622d4649ce166354b71b61aa2d45c8ee1be5e82e4ad1aa4d85c9ba2bc8b0468ce1aa2c4930ee2f41d46b8bd27c2f46a9561aa4d8af17e2eca703a8ce0c924c8b15e39cd10af1ba1ba2bcbd1661d25382f4df2c45b8bb2643446e8db1ce618a9)
(br 97
(k 7 25 0x1b65983187d0f221c5d8850d22d48f0b116a334628d91ac5c8274df10e3346d9160ea2c48305c9b63646f8ee3444f8294589ba314668d113e37ca308f12e28c5387719a27c6897e1b62c4738df18a18a5d9020c51a221c5393a214358a516a3346e9aa1823545a8bf3a42dc6f8e91ba1644f85897e1be5986f8b714e3a481244214738b726429c748d513e1ce4e8d1172548334a7152264688429062d4738df1721bcab)
(br 69
(k 8 21 0x13a374e90d119c5187f11e3243545c8ad18a364518830fe23c4c8a919217a3549f2ac2f46e84393e2ac234c51b2578364d51d2324b70c90be29c278c10528c1314598e91b25787d05198a4789b0932b42b46493e2d4d70d718a2943443b8d728c538628d71ec1a25791e0bd28c4e8a724c2f4871ba35429c5e8d125c598b70d11aa5586b8d527c749be1261fc3a8951062f45c8d91a21ae538870d914e2e46891e25c4f828cbd3746f9b614636c5e86918a354598830d51ae498688b237c35c598530ce3146f8d520437c6a8b314e20c6d8f218a5883145895e2cc5b9921b63246b952738cd)
cert_44_26))))))))
(br 116
(br 110
(k 8 25 0x16a7284c9b216a1b24c8e623426c648c51622cc468fe11a608cd0d92742cc5785e9b23946692a1663946b8cf0d715e2748b21c334810c316a32c8506c9163945c8bf0cb214334728fe274394b30b1196334af0b935c7093e19633c428d91ae304599420ce1663785b8b520c5f86c9723846682f48b1623849f28c364728b51c2334679221ca334608c5166214488951ae364659260af17a728cd0e52044888512a16e4f8a316a3846082bce52cc618d925c2f430c6089917a6c94e0bd162728cd0952344c8a716a3046c8d72a43245f8cd14e35cad09510e25c648b318a6d8d5)
(br 109
(k 7 19 0x8d1b22ec6386c8d518e2ec9d1c234c34c8105f93a4b86c8af19e2f43186c9361fc708d31964283687f11a23c6588117a304598b11923844d98a0d929c6a8d71822dc7092a0c52fc468c91c227c578d717a4986a86b8d9234428d30ca2c44a8e10d317e2cc588e13146792218a26c708bb2b41825f8bd14e25448850897136568d319635ca9)
(br 108
(k 8 28 0x378bd1821f45c8d518e0fe3545e92a16e2f4418990de1e4558c11a23146a8d32742e42e8d31861322f44d8fa31c9707913a13a6b86b9721aa31c5e96232c9f0b91622745e8e5196428728d521c35c728cb0cb27c6385a96e4485e8c30bd27c628bb18e16a598d528c2f4588d113a394628d523435c6a8b30ee12c438a307127c418bb1963945586b92a234698b118a4785b8990da2cc2e8c51ae2ac4688724c354638b11822ec6186a91e16e5c83c8c10de22c4d8851862ec5b93e34c7294216e31c5c8d72a416e2d4549960f25e89d10e24c6a8bb33418e5c8c116623c5b8e515630c3546b92a11e5486a8c725c669221ae2dc4a8bd0931562dc5e8d323c31c478ab18a2f44891a538e7)
(br 107
(k 7 19 0x31cb315e15e558699360c331c5f89913634c7f07f28c2e4698b51a25383b97a15e2dc29cb31962f49f04a8bd1725a8b713234c9d0d323c234618ab1462bc6589d1663243244e8cb31c5e8d522c019284658b32d427c9d0c7254648d517a418508c912a18c588d324c39c518d512a24c5889d1323446990e38c2f4cf)
(br 84
(k 8 23 0x3946989711e1a65a8578bf31c4685e8e3334394588c31320af2c44689910e6392a19a2dc488e51062f45789711649832cc71ca1865e8639265086686594221c4688111e38ccf0d316a39c728e32e4334698811ca25c5c8991c617a678729864d8678751122c4728e30e71a6639460cb34c5a89916e2fc678bd29c0cf2e4d316a31c31ca112a30c718e53542547188f1aa1b4578cf2ec162658d512a1bc418bd1161aa3344398e0cd31c5888b24c3346389917e38cb70b11c63545e9461161d4719721aa5d95611218c5388312a34c34c7511631c468698c724c2f4ab3041422e45d99e1ce6a8951260cf18e069322f43546986795e2f49b2b43345f8e712618233c8d1320ea23c458c11122dcab1aa6881e44d8e222c418c712a35455833c6a8e2254bb0c72dc19a5f97234c9d)
(br 83
(k 7 17 0x1921a62ec618cb15e324e71c21a6264598a112a1164888f3543548d0c71a621c6888d0639263847b1121d45b96a08734c6888f1862bc6588d0d12d4648e11ce6287386d16a28c3b97a17638c5989518a12a6388d17a558628d312e2546386396a18e5d8699a22f4ad06988b2b4488c711a284618b91aa384718bb0d11c22cc5b96a2f49f)
(br 70
(k 8 24 0x891721364e87b1c666818a659623345c85892627432c7193e12a2746696e1c65a82d887172124b30a119a2c48b1c2638658e10c516e27c638e13345c8e32ac2dc388a11c21c2668e32443346285597a2c4a302c4af31c3688f0f22044c89d11219a558718bd1123e8870c5244598b53943946689d18a2fc3d83a89d13e2dcab1c66881947198a2d42fc9d0b3204438c712a18e7282f8e518e1c4ab17a6087185885f12238cb70c11ca598d10c71ce2dc991c232cc90bf07624c5c8c91362844f8d10bf384ad05998e2f4628e73540b12bc4285f10e22c5f87d3941625798e192738599722f4cf)
(br 71
(k 7 18 0xb7176204448751561561d45a93e39c17a2ec458951722cc6732c588e303346732c5f8e31461462ac7f1222745998a0713945d8ad1c239c334af16e648668e10c61c4628b51ce2ccd51a230c1aa4589f1a2224738e534c284658bd1ce30ccf)
cert_44_37))))))))
(br 115
(br 107
(k 7 17 0xbd1a2608cd15a0cb304668631022747916624c334618cb1c2448304cd1762943349d1122641a22f4c119a3f8dd20c2cca30cf1462645995e38c344498bb0bd176334689161663444990223c719a60cb14e2f4709824a8db)
(br 106
(k 7 22 0x14a2f4678871326986709914a3c8698cb214204294558ee2545e8b71963f8c90b328433c599c23741666f8d3274314318a71023246998214e2cc589261823146589d1661823c86f926374699161665685d85c92a324cd0d30da1d43f8cd13a3041665d8b11923346594e17634c5c9222f434cad0cb294508dd2a42acd1)
(br 105
(k 8 24 0x2ec2d43c8c919e2a46d8e30db1522f4750e319e4294630c38c6685a99e1b66194217a38c6885e8cf28c5b8bb29433c5d8db16637c5495e1c61722dc508ea204678af1be0cf1d46d88b18632c4190a17633c7d0bb1925294e19638c448db166558578cd1c6324538cf10632c9b028c6797a508cb19a0da334c908f2e4608a908115222ca72b42f4718b516e26c2ccad0db1c64085695217a528bb08129c2ecc119233c910a71c63444187d15a2ec6d92616a2bc368579522143e8ad1be15a224bd1924c82bc5b8a313232c5388115221c751262ec5c85e96622c6d8d125c324548c10c1284498b319638c438d109b1a23e8b51b6638e5)
(br 104
(k 7 22 0x1ca264649362fc6089d1c21c2578658b71923f816e729362fc8309d16a59820c648bf1665b85f0f2498870b317a384438cd19e4582dc5988d0de1dc6389d3945f8c11962d4668bd28c2d4578a30a315e1e45c857932384599ca2f48f04d96e2f45f8b313a3043048b0e5294669420a33344988715e2fc6494e0be1d4598a716a33451860916284a905f98231c598cb11a2d43349506689532c5995223c2f4a315e29428c991c2558db)
cert_44_50))))
(br 114
(br 104
(k 8 20 0xc716e6a8cf1ba1ae2dc5c91e28c33c6b96632c374146364a112a32cb71522d46b93616a23c598b91ae578234bb0b92bc4d8b30f6354e10d513a17c6b8951422a43546b9061ae5c8d91ba4386f8c114631c658dd2241825b8cf15235c1424c8d722c498bb1c228c374b327c304658d50d52846c8a31c22e44e8dd294384598cf0cb1022cc679062bc4e8a530c1ba1ec6f90a32c448930a3166374619161724a8598bb27c2cc3e89f17630c658930be5786794a19e14c358952a4274528a319e469921c22ec448b518e0e128c9b18223cc50dd1ae384cd)
(br 102
(k 7 21 0xcf11227c5787d18e2e42e43e8fe35c388c90ab1123248d0e12dc4d86b87b16226c608c92a41362a47094214227c5288d1362fc8520c314dd0c116e2a4568d71ba2e4648c724c13a708c919e36c629861aa2f44688318e2b430ca512e23c1c4930db0fa23431849936294a118a658e3)
(br 101
(k 8 25 0x2ac598b71762d46b8af182156468648c317a3041383e89e2cc388db25c25c609020f26786d8c315e254870b715233c6d90614a1bc718db12e20433c5f22c35c468bd14a2fc5b91e15e35c5288717a1b26186191633ca30d516a294608cf17621c36ca318617a2a45f0e24d8648df11a1945e8db0aa21c35c438db1861c65e8f21862f91216a3245486f0e61925188d10623c718bf1762ac6a8b71b607236c9b1ae4981942c8cf14a618679361c43e84b97a38c3a85e8b514a38c891b22345b9321c6354498b712e0de25c268bb1824d82f8af33c33c830cf1822343d8890b238c5790e15e558318751122bcbf0e30df1e4a528433c6d8e31362f45d8508b513621c3e8be6286b8af1322dc448bd1c611a528469b65686b8d518a21c5e8db1122fcc7)
(br 100
(k 7 26 0xbf102304a31c61462ec5792e0c528c731221f4374a50f61462948316618a4c8e10dd1322cc719720bb3146e8b91621cc3d93a0e32146c92a0a51121ec851b22bc598c11c66182ec991621c4378bf1c6384c70911822cc2d8e117638c9f0599862344a87717a23c3787b1ba31c3846e93e05f37cb11b238c8b0c50ea22c638c119e38cab06089917c7188b11a132478df1622ac93017e518562487511638c558c11262f43749f2a42fcd5)
cert_44_60))))
(br 113
(br 100
(k 7 18 0x4d8b717a374458d70bf18a3546b94634c14a35cd327c3046c8bf29c196214618b91622fcc51ba2dc970c123c1ba5b87514a21c34c9f14e36c618d72a418a6989713e35cab0d333c27cd10a72b433c448d70bd1a22e4ad0de2fc2f45688b17229c8d12e34cc7)
cert_44_74)
(br 112
cert_44_84
(br 111
(br 86
(k 7 17 0x3445c86889f34c4886798a0be518172688c50c528c69992458b30648871462bc639161c45f8d12f42e46e94a1a624ccd0bf16618c668bb16e374b10c91461f4488b919a2fc6b8bd166548648cd18a15e25c5f8a716218ca50d123433c911666d86e8b71a6344344bd284093344488a11766b8991622cc5f8cf1b62e4ab)
cert_44_92)
(k 0 0 0x0)))))))))

end Case43

namespace Case44
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 44 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 44 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 44 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 44 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 44 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem cert_45_0 : ClosedState 44 238 (0x440000000000000000100000000000, 0x2000000000000000000000004000000000000000000000000) :=
(br 103
(k 5 18 0x1362a44589313a224348990a92845b85094a2b43248309b2341b25090e2d4618d7)
(k 8 25 0x7097635cd109b1b232c32cd11ec2f46a8e119a2a44c89d2dc2ec658b316e25cad0bf19a3246f8b32243846c8cb16637c648b921c3845d8bf1724084089d1aa37c3f88f14e1946c8c919a2cc5f8cb21432c5f8a11be19a5b8bb2542d4708d91922e45f8709124984c8b517226c428709823546f8cb2443845389b1822dc668c910634424c5b9761966f8599522fc7d0e119a2d45f8b9166196438bd1921c24986897612a528d92bc24c328bf1662bc668e1106638568568ca384408c71663344a8648d91c2344870cd2dc8d0b712e2c4324951422645686c8d1204638cb0cb18e3444194a14a20c538b335c5a8cd22c32c1945f8c92cc32ca50cb2247085e8bf1c2408c730c354658c117619623c6c87b1c23045d8b32942c4c70c91162d46b8c71762c46c8e12542fc578c71c221432c951763e86c8cb1aa5b8658910a635c5a8c71762c45b93a30cab))

set_option maxHeartbeats 8000000 in
private theorem cert_45_1 : ClosedState 44 238 (0x440000000000000000100000000000, 0x2000000000000000000000000000000000000000000000000) :=
(br 98
(k 3 7 0x2bc6f8b717e2e4678cb)
cert_45_0)

set_option maxHeartbeats 8000000 in
private theorem cert_45_2 : ClosedState 44 238 (0x400000000000000000100000000000, 0x200000000000000000005114a015000080000000000000000) :=
(br 68
(k 6 17 0x1cc578c51ce32c4b8db1ba0c532c748b51261e4538a11b61b6608628b327c3a4cf07498a528dd34c5f8658d318a2545b8910bf1923d89f1b63a4df)
(k 8 22 0xbd32c748b514a488cf1c6204196598e316a1d2528ab2644a8a114e374649a60db1aa1ac719422d46e8e91720e31566d8dd18a3a4af0bb0d6374748b925c25c458af1aa648698e31921ec6e87195e53816e508b513a648a515e244628e915636c36cd520c33c528b91ce3748f0b918a2ec4b8e71a6194648a727c12e20c509a618c478c915e3549b0b91b633c5e8ab0e720c3a89b32cc106e8c934c11e5d8c914e33c6e8229d21a64d98209534c6d89117a7183247498234c9d1661a65f8b91aa3e8698648a514238c738c516e36c6e98219e36c5e99613e5c86d9aa3c83546285d8c51a6498b70650d226c6f16a5085b8c51421c45e8631963c87d1b60d516a1bca11b61b6628648fa4084a88f14e22c598c92e43245f8bb1c62e44693216a264718b915e36c9f0c50b90a62347b1b626c6a89f2442d46a84f9721ae34c8d0d3264648fe3a4df))

set_option maxHeartbeats 8000000 in
private theorem cert_45_3 : ClosedState 44 238 (0x400000000000000000100000000000, 0x200000000000000000005114a011000080000000000000000) :=
(br 86
(k 7 19 0x718a51d224434c9916e2e43b9161d238c5a8b912e4d8648cf17e1d8678971d23247b0d31c65d8718c917a2ec3b8dd1ce37cc10df0762ec488e717e374598d327408219c468811ce698d7112374648e30d31ce374b316e0a52ec6987f11e38c5b93214a1a45a8e71c6324cf0528b534cbf28439c3b8b719e1fc4b88d1722545f8d70b70fe3c86993a658d5)
cert_45_2)

set_option maxHeartbeats 8000000 in
private theorem cert_45_4 : ClosedState 44 238 (0x400000000000000000100000000000, 0x2000000000000000000051148011000080000000000000000) :=
(br 97
(k 6 14 0xb5324718698e917a4083a4d32241d2699561c63a45e8ab1023c8a70739a61c6354df14e508db0599be468cb0648d51966f8d327437c5b8e90d3374658ad0fa36c91)
cert_45_3)

set_option maxHeartbeats 8000000 in
private theorem cert_45_5 : ClosedState 44 238 (0x400000000000000000100000000000, 0x2000000000000000000051148011000000000000000000000) :=
(br 67
(k 7 19 0x22c5789f14e2dc38c790e3354678c91ba0f22e4ab0c21c60c8718c90862045e8dd25c22c738dd0e233c648fe1aa4d8e90cb1d22cc6481aca51421f43f88113229cc119e374d306199238c6a8bf18a20c3e8951b61c42f4811221965c8698db26438cad13e3a4df)
cert_45_4)

set_option maxHeartbeats 8000000 in
private theorem cert_45_6 : ClosedState 44 238 (0x400000000000000000100000000000, 0x2000000000000000000051148010000000000000000000000) :=
(br 84
(k 7 18 0xc91d233c5f8b51ba2e4374488c112e20c5f8bb0c117a2fc3b1ce2bcd30739821821dc7389110e698df16a1a6578bf1aa2e4a105f9be34cb30df18a2ec468d31ce2e4db06f9aa3a46d8bf19e34c5c9361be1d2698db0e6618d7)
cert_45_5)

set_option maxHeartbeats 8000000 in
private theorem cert_45_7 : ClosedState 44 238 (0x400000000000000000100000000000, 0x2000000000000000000051148000000000000000000000000) :=
(br 88
(k 6 26 0x26c6a8db0254cb21c508a516e2f4648c51aa36c4d8b50db23c2e47f0db25c38ca713e6f86589b14a2443247d2ec36c7389513a314618bf2a4192609560e337c6a93235c6e8e9)
cert_45_6)

set_option maxHeartbeats 8000000 in
private theorem cert_45_8 : ClosedState 44 238 (0x400000000000000000100000000000, 0x2000000000000000000051140000000000000000000000000) :=
(br 99
(k 8 24 0xbf38c5981c63e8cb2b46a9821ac1723e8ad1262fc6a8670f61ac619021aa30ce908f12e24c5989b22410e698e711e2cc528b916a1ac6a8dd17e548658851262a45e8b51be354678dd1824c85f8cb1362d4718bd20c34c738c31aa374358b51062fc4d8718b517240873952468548991d25d8658b515a22c4d8bb1ba2f4619ae03e9c6224598a939c618e91ae33c6a8dd2443043e8830e932c35c4f0e921c5d8bf0d326c2ec9919e55822c4d8bb2b46f8911d232c2a4bf0469962f4b92542fc658748cb14a2f4871721aa374699561964a95e1d21943a49510e20c3e88915a37c3a46b91a3545f89705f99623c458972e42fc5a93212630c3e8bf1aa264448bb2acb1)
cert_45_7)

set_option maxHeartbeats 8000000 in
private theorem cert_45_9 : ClosedState 44 238 (0x400000000000000000100000000000, 0x2000000000000000000051100000000000000000000000000) :=
(br 102
(k 7 24 0x548d336c6f8711ae25c5c8bf192112598548c51cc354748c12041022a4138b90ea25c2187f10e2dcaf08912a428df0e23d8e70698c51144387911e39ca10d713a2044b8c91663a42844c8d716a1c46d91e1d239c952ec2ec5b8c5112304388b929c2dc6b87911213e598598e92744c8b50bb1d24a8a71ce2a49108f1662246d8bd1762fc1e45f8b308a19c5e83b1765085d94e1be489861762845c8c514e35cb10bd162264388bb1ce638e3)
cert_45_8)

set_option maxHeartbeats 8000000 in
private theorem cert_45_10 : ClosedState 44 238 (0x220000000000000000100000000000, 0x2000000000000000000400002000000000000000000000000) :=
(br 88
(k 6 18 0x5f9be304478b512633c2d47d0659be33c5a9163146b86791a13e5c8468cf1c25786f92e1be2345c8d71c25386f8cf1c225c5a8d70ba2e4990951be35c9d)
(k 8 33 0x37c8716a2fc698e12845c8d712e32437c9f1762cc37cb709710e35c4f8b71be5189b0cf12e35c4f8b71be31c7907f13627c698bf2041825e8d91962e47d05099e27c638971be2cc35c7d1964284a8d71be2fc518c70e11be4f86f8b5284ad0bf1963241c2338792b433c7d1be4486f89b1c22b46386f8fa2fc698d92bc1724f8a31421344188910e324d10d116a2545f86f93e2045b8d71b20fa2dc79176384698cf2443043a8d11022e45b82f45c8ce488bb0688ce568d31ae4c82dcad10a3845a8cf13234c5795617e2b46f8d91a21f4388d70c13245d8cb23c2ac6789f1022dc6985512a2ec2f4408b71e43845695e3642dc479921922f45b99646835c6392632c6982b88712e4a8b311a37c6886395e1ae6c9160cf19c33c770cf1fc4c88f1422f45f8d10df1a233c5f8bd27c33c5f8d72ac2e46c95e1925d8d3274182678ab16e2ec4f8d31c22e46b8d90d91ae27c5c8d1274a7))

set_option maxHeartbeats 8000000 in
private theorem cert_45_11 : ClosedState 44 238 (0x220000000000000000100000000000, 0x2000000000000000000400000000000000000000000000000) :=
(br 97
(k 5 16 0xa119cdf1822644b8c716e31437c850e20b72d4628851823449d0fa29c558cb)
cert_45_10)

set_option maxHeartbeats 8000000 in
private theorem cert_45_12 : ClosedState 44 238 (0x210000000000000000100000000000, 0x2000000000000000000420010000000000000000000000000) :=
(br 84
(k 5 16 0xf625c5e8831261822fc9f0bf1fc2f4871222b46c85f9661aa3745996217233c5693617e558bb)
(k 8 26 0x408ad0bf15a4a8d509727c608cf17615a2ec6c8fe2e42b47b05193e2ec2d8c50f63e8598318ea2e4338bb24c3146187715e2b45f8d919e1266f90a19e28c5d8a71721be5a84a8a32148309517628c5784a8d92146186195a34c6790e04a96e628d91aa27c6e8c11a633c5f8b314e448254c51be2b46c89f0ad18a3e856902374598b51a63348b0af1be2fc6e8d512a24c368b313e2f46c8314672d4679220ad364658af17e37c6e89310a2e4608cf23c2cc618ad15e2f4478df19a32c5f8d30d91fc364890b733c194b928429c5e8b51262246c8ad0cd25c578b91462ecab0cd1763146e8df0bb1fc30c6f8ea1b25785d8cd18a3748919e17a6991a08333c518af1862346f8bb1722d46a8dd15a4c8448c117a25c2f48506d17a5c89917e37c314ad1b217a354ab26c314678c1106224498b91ba1be5786791e1be2cca31322b4668bb186284b1))

set_option maxHeartbeats 8000000 in
private theorem cert_45_13 : ClosedState 44 238 (0x210000000000000000100000000000, 0x2000000000000000000420000000000000000000000000000) :=
(br 100
(k 4 8 0x16a2e4448bb1b2314668bf)
cert_45_12)

set_option maxHeartbeats 8000000 in
private theorem cert_45_14 : ClosedState 44 238 (0x200000000000000000100000000000, 0x200000000000000000043471e00c100780000000000000000) :=
(br 60
(k 6 12 0x12e36c6081c4bd13a26c6d8b129c17a3a9521826b83899a0cb2e4608658b33345396e19e26c4989f1662dc5f8db1ae3a4df)
(k 8 22 0xea678b30cf1961945b94e2ec13e678bf274274d909d0cf1545a8b719642833c6713a364608e92543045b8691462cc5a9ce16e29c598bf19a6d85f8db1d26f85619e36c328951ce15629c7391e13a3786b93e19e2f44f8d71ce3046317e1d236c254748cb11e5b8364b529c470c11323884f8b707717e378991ce16e39c378bd1045504c8bf14e1c43299a39c608bd1fc2f4598db1d26f88a0db1962fc6c89d11e37c2f46d9ce158738b317e2f42f4d91be228fa17229c6d8c119637c1144f87f1be5e9260c1114498bf0488df124bd0c11722f46f90a04f0ee678d71b62ec991963d836c6c89b16e32c6f8bb19c9706f98205399e36c5e8ea2dc2fcdf2742e45d9ce2cc36c738df27c5a8d72a4126658c11d239c2f4339361d236cb50951822d46b8cd11e2cc9902fc75274339be13a3044f8bd16a35ca90cd1662f46f8db1725383346725c1fc6b89113614e608df28cb1))

set_option maxHeartbeats 8000000 in
private theorem cert_45_15 : ClosedState 44 238 (0x200000000000000000100000000000, 0x200000000000000000043471c00c100780000000000000000) :=
(br 97
(k 4 9 0x658a70cb16e39c608b52746f8658bb14e588e9)
cert_45_14)

set_option maxHeartbeats 8000000 in
private theorem cert_45_16 : ClosedState 44 238 (0x200000000000000000100000000000, 0x200000000000000000043431c00c100780000000000000000) :=
(br 106
(k 7 16 0xe91ae2c45a85a8b71142cc6b91e2ec2dc611be09d2cc659860e92cc738d71962f4850c113a334588bd29c1ae378e70ba2f427c5e94e17a3086b89b19a3045e8df1ce408cb1f42cc668e91821d2538b11521223345d8752dc950c113e2445d8749521524a9560a71663a46b8b511499)
cert_45_15)

set_option maxHeartbeats 8000000 in
private theorem cert_45_17 : ClosedState 44 238 (0x200000000000000000100000000000, 0x200000000000000000043031c00c100780000000000000000) :=
(br 110
(k 7 16 0x162658d91b62f42746d90a05513a158792446a8428d917a2c42f4a717237c9f0a717a16a408430d21ac30c488aa18c6f85e8fe4184e8b309f37c488b9162364930b71aa37c5995217e36c3046d8bf29c4c8609462dcab0b10cd17a748df1322dc9709f1be354498db0319824c8a91b22ac95)
cert_45_16)

set_option maxHeartbeats 8000000 in
private theorem cert_45_18 : ClosedState 44 238 (0x200000000000000000100000000000, 0x200000000000000000043031c00c100380000000000000000) :=
(br 70
(k 8 19 0xa735c5e86b8a716e6a85d9021ce2e4cb0d70ea3e86a89f1562e4738d7254354739b20ce16e4e87b1563f85e8d936c3644e8b717a32c3a8db05a8d61bc410ca1ec2f4668ee19636c8f0cd12a35c5b8fe74832c7493a1aa3c8b316a35ca906c9aa2d4358970fe37c5d8db1ce618428991b63a4408691461e43f8c30d72a45d8d933c196538b51ce2a42e49706725433cd71660fe749621b23a44c89d15636c2f49f0cd25c2f4750bd214334618ee19a4a8b909d0e21843a8df12e2ac518991725b8a90bd354dd)
cert_45_17)

set_option maxHeartbeats 8000000 in
private theorem cert_45_19 : ClosedState 44 238 (0x200000000000000000100000000000, 0x200000000000000000043031c00c000380000000000000000) :=
(br 80
(k 7 15 0x3043049f1ba2e45d8354b31ae36cb506a96e4685d9321762f4df06f1722f46b8b52a437c2dcd530c126598750911ae5487b1322eccb0a316e24c6185e9962a46c99e18230c4c861996364bf04c87937c24cb507928c6c8338d71b23345191a17e33c658d930cb1)
cert_45_18)

set_option maxHeartbeats 8000000 in
private theorem cert_45_20 : ClosedState 44 238 (0x200000000000000000100000000000, 0x200000000000000000043021c00c000380000000000000000) :=
(br 104
(k 6 17 0xab0ee5a8650f61fc27c811062cc4d82e45989b2f4a705397a4c8304750923a4668dd16630c850c139c1822282b10a1e4304a728c3a43c8bb3543043c8bf09a354a1)
cert_45_19)

set_option maxHeartbeats 8000000 in
private theorem cert_45_21 : ClosedState 44 238 (0x200000000000000000100000000000, 0x200000000000000000043021c00c000180000000000000000) :=
(br 69
(k 7 15 0x234a11143c89305f88a24c3c8a13641d26c8a112632cdd0b517e264b30bf1822e4658598b919e539621b225c2e4dd1ae1ae6d8fa172264598dd0b936c194d90b517e5892a19e36c5f8d71d26f8d10cf19630c588df1b6738cd)
cert_45_20)

set_option maxHeartbeats 8000000 in
private theorem cert_45_22 : ClosedState 44 238 (0x200000000000000000100000000000, 0x200000000000000000043021c00c000080000000000000000) :=
(br 68
(k 7 20 0xd73a4d91260b53a45b8b32142fca308526435c6d94209514e2044989933c6d8b718660829c2b0e916e3c99a1260d728ca11d2588618b519a1ac608690fe2841d8d7093254408b11b26a82dc450f212a2e8a11360d5114810d719e498db39c39c5b86d0ea1f4498991421ae6089d1d22fccb0bb17e33c5b8e937c08a4089f1be1d4428a71aa688228931421b23183587711a32c6a8b71e432c4a8cd1b64e8df0a7344dd)
cert_45_21)

set_option maxHeartbeats 8000000 in
private theorem cert_45_23 : ClosedState 44 238 (0x100000000000000000100000000000, 0x20000000000000000006078b801d050000000000000000000) :=
(br 74
(k 5 11 0x1aa2cc708a71c6126728a50e511e2345b8a71c63847517a0538ea139821aa394c5)
(k 8 24 0xa51365b86993e1745f8c10bd16e38c4d15629c890334bd2245c8a51a6344970c50a718a528b31722d47190612e17c34c4b0f226c5a8c316e2ec5385e9c63e84b8cd0c11a627c490bd19c2a8d50e717a3c82f4c11845c86698a2cc718bb2041a239ccd06694a26c538ab1863545e8e327c5f8668a317238c738d517a628698c317639c688e31f48502d49b12e5e84d8a509b2045d8d1156334853941ca3041d8d50d12144097a0f6354c50e30f62dc4b96a2cc7f0598971562ec618d51c6394850d319a3446286f0da2fce70628e53046a8cd1661e47f21c1ce30c9f16638c1dc7d1ca1ce3f8cd22c0d1214739a610a39c5e8ab3340b33446299a2d47f1c60cd18a428bd1aa7291a0b31c6668bb18647834c669ce16630c698e317e4284f96a077294a70738b53447191a0c311a2e4851ce628698c535418a38c6190a729221a61825d84588116a2e45b8e7314718b317a39493))

set_option maxHeartbeats 8000000 in
private theorem cert_45_24 : ClosedState 44 238 (0x100000000000000000100000000000, 0x20000000000000000006078b801d040000000000000000000) :=
(br 76
(k 5 11 0x62827cd32ec25462877294688669161aa314b516638c24c688cd394334bd)
cert_45_23)

set_option maxHeartbeats 8000000 in
private theorem cert_45_25 : ClosedState 44 238 (0x100000000000000000100000000000, 0x20000000000000000006078b8019040000000000000000000) :=
(br 86
(k 6 13 0xe51c624c738770e51c6458669663443945f8cd1a61a6498d531414e6089717e5e860897166344478bd26c18a22c5589b166428931aa1265a8e117a38c9f)
cert_45_24)

set_option maxHeartbeats 8000000 in
private theorem cert_45_26 : ClosedState 44 238 (0x100000000000000000100000000000, 0x20000000000000000006078a8019040000000000000000000) :=
(br 100
(k 6 13 0xe70e71e439cc11760ce21c8505e9ca334394668b31363c8730e523c568ee1ce3348b0cd16e19c4289b2346282ece51822b45e8c51ce2dc93)
cert_45_25)

set_option maxHeartbeats 8000000 in
private theorem cert_45_27 : ClosedState 44 238 (0x100000000000000000100000000000, 0x20000000000000000006078a8019000000000000000000000) :=
(br 78
(k 6 16 0x2f45988317e1f439c5d8e53447182fce51162947398a17623c4f8871662344d85d94a314719aa2d41ce688e306897e2ac5d94a21c5a982182394688c53242cc5a89b176568d3)
cert_45_26)

set_option maxHeartbeats 8000000 in
private theorem cert_45_28 : ClosedState 44 238 (0x100000000000000000100000000000, 0x20000000000000000006078a8011000000000000000000000) :=
(br 87
(k 6 14 0x18224cbf0e139c598384c517a26c4993e05698270976102718738bf176314d505b8bb3349d0408c52cc5b8bb1363045e9921ca26c6a8771662545e8bf1c24c8728e317625c5e8e129c1aa26c7087713e5d8c512e2acd3)
cert_45_27)

set_option maxHeartbeats 8000000 in
private theorem cert_45_29 : ClosedState 44 238 (0x100000000000000000100000000000, 0x20000000000000000006078a0011000000000000000000000) :=
(br 99
(k 7 20 0x19208917e34caf10a2ec6293239c264648711a65581ac711561aa324812342d4718cd1ce0de354558711724692217e39c7182bc812b45c93e0ab234608b512238c4f98613a22c5d89113e21c6191e1122b439cb31861ce478bf1a64b8378e3096204698ab1863545c9460fa22c698b90b92d42d49f0b92341844091e17234c4c891314930cd0831864c8751721f4204308ab234628c11a64a8e1)
cert_45_28)

set_option maxHeartbeats 8000000 in
private theorem cert_45_30 : ClosedState 44 238 (0x100000000000000000100000000000, 0x2000000000000000000607880011000000000000000000000) :=
(br 101
(k 7 23 0x34c1d8b91c611a1d44389b126384738e319234c5d8b91dc1d4698970ee3087289717e2f48907f1722643448d1c239cb318a16e2cc4188f12a0b72644d8d1394738669760f226c648b91f4334c51a64e8c308d0d624c4787f17e38c378c31a63842dc598c2224394c50c529c910a511e1f44c88d13a1fc669160cd10e598bb12e3945f8d31561fc7098e18e3144a8628c92745389117e38caf)
cert_45_29)

set_option maxHeartbeats 8000000 in
private theorem cert_45_31 : ClosedState 44 238 (0x100000000000000000100000000000, 0x2000000000000000000607800011000000000000000000000) :=
(br 103
(k 7 22 0x1721a63045f8991123949b0e523439c9517a20c478438e517639c638cd0fe2346993a2dc1f44d8d118234c6193e16e23c7191619a34c468d11762dc728d528c34c7286890a1e4608bb0e711e458728d31463345d93a324a509f13228c5f8c10c117e5285d95a20c728639922dc5e9260c9394638bd182334334d30d320c3245e96e5782fce532c1261dc5784d06e28cd319232ca7)
cert_45_30)

set_option maxHeartbeats 8000000 in
private theorem cert_45_32 : ClosedState 44 238 (0x100000000000000000100000000000, 0x2000000000000000000607800010000000000000000000000) :=
(br 84
(k 8 21 0x106344478bf08b1062fc3b8750fa26c1c8d139430cb50e52f415e2fcd31a2394ad05f95a22c4a8990bf2345e99e0bf394448e71c22f41ec368971fc358cf3342fc728cf19a2f4a30a712a1ce2ec2e8850cd0541d439126344728af0ecd506599e2dc4786b17a1a65a8bb0cb19e28c6886710e23ce51aa528264d31862fc6587394a6282f45d18a11625c1cccd18a5284b8e519e22c438c11d4394991ce1ca4687296e254334af1762b46a8d327421c6a86b0962ec1cc578931a612c438d52ac678478bf1aa1ac208ad12233c3f91a1aa518c1186384c7)
cert_45_31)

set_option maxHeartbeats 8000000 in
private theorem cert_45_33 : ClosedState 44 238 (0x80000000000000000100000000000, 0x2000000000000000000700dd401f480300000000000000000) :=
(br 80
(k 6 15 0x36c728c11be0db2f46f8608bb1b4991c613220c7289d21c17a36c728b534c810e31ca46834c6f9b638c4696618237c6d9862fc11e5e88d1be2cc618e5176638608c7374394e1)
(k 8 18 0x1ca1ca2fc6e98236c36cbd09318e468398b31ca2fc5d8c71ba4a85d8c717e17631c9312e28c6d96a0a334c618cb17631c708df26c17a5c8e31821765a8db1e42f46d88f1822fc6585d92a17a7086d8cb3943047098e16a36cdd2441ca4c8a30c231c38c638791c25e8708b31c628c5f8db2d47d05e8bf36c658dd1c61966385e8e330437c638791ca618d32741726f86d96a3846086d8df166384c70bf0b926c4e883196374e50b912a26c418db1c22dc6e9c64085c8bd1be31c34c6092213230c6f87d13634c9d0d31be408609ca13237cdd1c24385c8e318e1c631cc11a617636cb505d98237c6e9c232c850698c116e5c8bf18637c518488c118637cbd0e32742ec770bf204638719ba1822e46e9ca18228c5d96a07294625cc11be3746589b3847f))

set_option maxHeartbeats 8000000 in
private theorem cert_45_34 : ClosedState 44 238 (0x80000000000000000100000000000, 0x2000000000000000000700dd401f080300000000000000000) :=
(br 82
(k 6 12 0x638df17636c34c6d97a19636c6388d1762d4e50e318e2ec6998618e2ec6f8db08f39431c931724a8728df3742ec5e8cb3841dc3788711e38c5f8c30e31a630cc71ba384a1)
cert_45_33)

set_option maxHeartbeats 8000000 in
private theorem cert_45_35 : ClosedState 44 238 (0x80000000000000000100000000000, 0x2000000000000000000700dd401d080300000000000000000) :=
(br 85
(k 5 13 0x1c22845d89916638c6d8d30c118e34c708e329434c5d92a0d31fc708e32f43849b0e516636cb5)
cert_45_34)

set_option maxHeartbeats 8000000 in
private theorem cert_45_36 : ClosedState 44 238 (0x80000000000000000100000000000, 0x2000000000000000000700dd4019080300000000000000000) :=
(br 86
(k 6 13 0x698df04899637c6e8b93940ab32c478b939493061982638708dd38c31c719360e331c4994a18237c394d3186508304cb17e2d44d8d317238c9d)
cert_45_35)

set_option maxHeartbeats 8000000 in
private theorem cert_45_37 : ClosedState 44 238 (0x80000000000000000100000000000, 0x2000000000000000000700dd4019080100000000000000000) :=
(br 69
(k 6 16 0x294438dd17e2dcc11be36c7286e9422cc698488bb166284728db2d436c5087f17638cab06198234c728df2b412a608a115a394e1)
cert_45_36)

set_option maxHeartbeats 8000000 in
private theorem cert_45_38 : ClosedState 44 238 (0x80000000000000000100000000000, 0x2000000000000000000700dd4018080100000000000000000) :=
(br 84
(k 7 18 0x394991721ca468ab32c5a8dd07f2fc2fcdb05d99637c278db1722d46e94a1b6394d30b51c2638608d31c25e832c6d887394638bd17634cc30db11e1fc6f8e11765083045c9963845e8df1862fc4786598e56832cb91761ca3b8dd18e10e264ad0e51b6374a517a34c9d)
cert_45_37)

set_option maxHeartbeats 8000000 in
private theorem cert_45_39 : ClosedState 44 238 (0x80000000000000000100000000000, 0x2000000000000000000700dd4010080100000000000000000) :=
(br 87
(k 6 14 0x498d31362b46e9c61be374bb05a8ad38c4a8bf1ba3f8e50e31a6384c70b736c36c728bb1a6384a50bf0e131c384a51ca34ca90c71a63749d)
cert_45_38)

set_option maxHeartbeats 8000000 in
private theorem cert_45_40 : ClosedState 44 238 (0x80000000000000000100000000000, 0x2000000000000000000700dd4010000100000000000000000) :=
(br 79
(k 5 9 0x2e46d8dd0c72fc708698c11c25e8608bd18e384719420c131c5d87d14237c699521ba2d4708bb12a36cab)
cert_45_39)

set_option maxHeartbeats 8000000 in
private theorem cert_45_41 : ClosedState 44 238 (0x80000000000000000100000000000, 0x2000000000000000000700dd4000000100000000000000000) :=
(br 88
(k 7 18 0x3745789f3846f9820df2ecdb1360df30437c3588d2746d86f8f222c4d8e10dd1be3f9862ac304598e131c0811fc6f8c33045c8ab1b631c5b89b32c30c6d8dd17a0ea6588713e548658e51ba2dc618b513638c5c8e129437c5b8c315638c708dd2843043c89d11615c4989b1722dc658c70df18e528e30c3284ad)
cert_45_40)

set_option maxHeartbeats 8000000 in
private theorem cert_45_42 : ClosedState 44 238 (0x80000000000000000100000000000, 0x2000000000000000000700dc4000000100000000000000000) :=
(br 100
(k 7 16 0x658c115a15a32c9b0d312e5b806c4d8ea1ec6d8e52843946984d98e2d46d94a1822b45e88f17e1b6438a11065484b8db1522fc5b8b51660a911a659ca2848b13e38436c458608db20c25c570a21963046d0c71cc34c568b72144c8d61963044f8811c606d304a508b18e3c8b50c726c5c8ad16e36c930ad09238c658b516e2e44d8db2c415a304c71622e4698dd1ca36caf)
cert_45_41)

set_option maxHeartbeats 8000000 in
private theorem cert_45_43 : ClosedState 44 238 (0x80000000000000000100000000000, 0x2000000000000000000700dc4000000000000000000000000) :=
(br 68
(k 8 19 0x16a30c6089912a1ba38c831361ba1d4418c314246831c3e9822d44189b1c65886f8d31c62d48106598234c528dd2a44f8b31b61a61ba6089f0c715a2cc611621a63c8b50b71663746d92238c2dc6093a1822b4a91be5e831ccb17a17c4587f14237414a658ad1ba478488df1b62c4638c31ba4986384f0de1fc6e906728304c71a626c728df2bc3045d8cb122374578a514227c5e89b1be38ce102b4c730c4c87090a38c6584f0f22345787313618226cb516e36cc9)
cert_45_42)

set_option maxHeartbeats 8000000 in
private theorem cert_45_44 : ClosedState 44 238 (0x40000000000000000100000000000, 0x20000000000000000007841de00f000608000000000000000) :=
(br 80
(k 6 14 0xbd0609ae1b46f9361b61b46f96e1aa3846b9460bd1ae708c11c6538bb0d50db2442f8830ee21c5186f14e4e82e49d36436c36cbd1aa3644186310e528244bd1be2945b8d513a658384d50de304528e314e32cbf)
(k 8 20 0x2e46d96a1b64b835c6c91e1dc9d0d716e36c4b8f218229c4c85c9c637c7d1960d51b65c94a0db16e5c85b89a1b66f85b86d9c637c7d14e32c9106d8b32dc2f4b90ea17228c4b8f21dc5386d8b91462944c8771f4e10a30d926cbf0708db16629c6f92632c32cb70b716a38c5888f17e2446920c2ec718df1ae20c32c5e9b61c637c658d717e3e8820561147085986f1be3d86d92612626c791061c235c8f0db1ae4e8274d911e32c910d51be5f8ca0b71c65c85b8bd1be6d89d17e08f1465c8a717e709021b61726f89916e1b65a86d8b70d91b637c751667092a0b70ba1b48f1322742e4df17a1b62e4518931062746517e1c22cc5b92a428488c11462ec2a8b11b21764c8599c21c26d91212e384538df1aa32c87))

set_option maxHeartbeats 8000000 in
private theorem cert_45_45 : ClosedState 44 238 (0x40000000000000000100000000000, 0x20000000000000000007841de00d000608000000000000000) :=
(br 85
(k 6 16 0x36c438bb0d52dc1e43488914a2ec708fa12a354718658c10ca2d45d8d716638c6d0cb174354608cb2242ec658b71825391e0c6364658e31ae5f838cd51662c45a8bb0db2946b93a0bf384a3)
cert_45_44)

set_option maxHeartbeats 8000000 in
private theorem cert_45_46 : ClosedState 44 238 (0x40000000000000000100000000000, 0x20000000000000000007841de005000608000000000000000) :=
(br 87
(k 5 12 0xdf14638cdb1062fc3549519622432c5287b14e2d45f86a946384a10658b13546d8bb1c2558d9)
cert_45_45)

set_option maxHeartbeats 8000000 in
private theorem cert_45_47 : ClosedState 44 238 (0x40000000000000000100000000000, 0x20000000000000000007841de005000600000000000000000) :=
(br 63
(k 6 14 0x9713217e2d4931b20de2043e8df1665c8950b91b237cb11121b22c4ab16e1be2e48704d0f60ec3e85c89e0f624c750ee1424482e8df2c4598d938416e718bf196364af)
cert_45_46)

set_option maxHeartbeats 8000000 in
private theorem cert_45_48 : ClosedState 44 238 (0x40000000000000000100000000000, 0x20000000000000000007801de005000600000000000000000) :=
(br 110
(k 4 8 0x6b9822cc528db0c10fe38c5a8af2645b8df)
cert_45_47)

set_option maxHeartbeats 8000000 in
private theorem cert_45_49 : ClosedState 44 238 (0x40000000000000000100000000000, 0x20000000000000000007801de005000200000000000000000) :=
(br 70
(k 6 14 0x36c5d8ab1961b652832c890ca264579aa17a3846b8e21b61c44c8df1662c4b70d516e32c528db25437c708af17e2c44a86f0d52dc5d8658db294a10a517a37c4a89b0bd284708b3162438598d717e6e85f8bd1ba2c4d9)
cert_45_48)

set_option maxHeartbeats 8000000 in
private theorem cert_45_50 : ClosedState 44 238 (0x40000000000000000100000000000, 0x20000000000000000007801de004000200000000000000000) :=
(br 84
(k 6 16 0xa716a2244786f9ba20c3646a95e234598bf0c11c21dc578830f621c598d91aa528608b70f62342dca316a354ab0d517a2945f99617220c5b8d51ba4e86a8cb1122ac468bf14e1c236caf0bf3646e86d96a508d7)
cert_45_49)

set_option maxHeartbeats 8000000 in
private theorem cert_45_51 : ClosedState 44 238 (0x40000000000000000100000000000, 0x20000000000000000007801de000000200000000000000000) :=
(br 86
(k 7 17 0x599c216e3e87f0d72345a86095616e2f47094e1be2f4148b31b2518af0e11be374588d911a528588d711a364709aa0d516e558c106a1fc598bd1ae6585c8e31622cc6f88d16e374990d51ae37c6593a1ba38c4c87f1c23546c8c10bb2d4364af2841c232cb71be35ca9)
cert_45_50)

set_option maxHeartbeats 8000000 in
private theorem cert_45_52 : ClosedState 44 238 (0x40000000000000000100000000000, 0x20000000000000000007801de000000000000000000000000) :=
(br 69
(k 5 12 0x6e8df0f62045a8a12fc6d85c97635c35cad0a51b6364598b71262fccb)
cert_45_51)

set_option maxHeartbeats 8000000 in
private theorem cert_45_53 : ClosedState 44 238 (0x40000000000000000100000000000, 0x20000000000000000007801dc000000000000000000000000) :=
(br 97
(k 8 24 0x4b89b1f46d96a0b71b23e8db2442f4730bd1b635c658ca0c12d4750b32144088b06b98236c708bf122538598e123437c4186d96a2dc7088d2642fc5984d16a1b22f45d11a448bb0df16e32c2f8659122ec9d0289662f4378bf0fa3046d8871ae5482f85d0ea2346f8db17e2a4384850e12645d92a1b21965e8df17e2a44e94617a1965f8b511620c4b85193a0fa4685e87d03a2344e8de2ec32c398971b21bc5d8db29ca50468731c6658950d719651956081384658931321944588d06b922214549662d44e8ab14a37cad)
cert_45_52)

set_option maxHeartbeats 8000000 in
private theorem cert_45_54 : ClosedState 44 238 (0x40000000000000000100000000000, 0x20000000000000000007801d8000000000000000000000000) :=
(br 98
(k 8 22 0x6d8c11c62ec17e508af1be2f46c92e0579622f42f8bb2e4328bf1c6518718bd2243045f8df17617a408e326c26c4487b1ba2fc7186d89b2c49506e96e468428a11be2f46e9320d92dc6f8bd11228cc30e31863644487d1822bccb06096e1946e8db1be32c619221c237436c5f0db2444389b15e32c5184098653826c5c8bd2dc6f8db1961dc4182ecc31b62d4990c32446e8618db14226c5a94e2fc9d0bf1b232c619521023644e8a90bb1964c8c116238cad)
cert_45_53)

set_option maxHeartbeats 8000000 in
private theorem cert_45_55 : ClosedState 44 238 (0x40000000000000000100000000000, 0x20000000000000000007801d0000000000000000000000000) :=
(br 99
(k 6 18 0x20cdb1c62fc588cb0e23546b85891617a354588dd1fc0cb26c5f97a2c46b88b1ba354a106a9962c45d8dd2342845f8d70f636ca50db0de22cab1c20e32343f8b91ba30428c71942314ad0bd15a384c3)
cert_45_54)

set_option maxHeartbeats 8000000 in
private theorem cert_45_56 : ClosedState 44 238 (0x20000000000000000100000000000, 0x20000000000000000007c00be016000a04000000000000000) :=
(br 79
(k 6 15 0xd51426c86c9be0d72dc9d13216e37cd30d71a6354a30b30fe28c288e11322343c89d14236c5e9a20df34c338bb1ba3545c85c93a538bf)
(k 8 20 0xea2ec5c8870bb16e384528891a2364af0791822bc5a8a32f4284698bb1b21a66f824cdf35c16a578d51be26c508d73442f4b92443842dcd317614a1d45a9be1be35cbd09716a2845d8871a22690636c37c34c6f8f61be438631123646d86d8e129cbf04886314e2d4448e13546b86a9422fc1422bcdf2f46d85f8bd3642f4508b314a364d12342e44489714e344598b70b517a4185a92a2fc6d9ba1a234c5d8d91b62cc34c6c8db2fc2dc8d0d51762cc5c9be1be3545c89116e2fc6c9ba408354d10932e44387111216a1762e4d537c37c508d71b43845d8d91a65786b8a116a3646891a2fc11a2846b9221d45188317e2e4bd0bd1b2344dd1fc16e2d4d31ae1a635c8d1b630435c37ca116e1c4448dd1fc34c6f97e1be5e86f9a24c85b8d70c229c6f8dd17e2e41be498b72f42dc6d8dd2642f4498d51ba1be5c94a14e36c6e9a234c9d))

set_option maxHeartbeats 8000000 in
private theorem cert_45_57 : ClosedState 44 238 (0x20000000000000000100000000000, 0x20000000000000000007c00be014000a04000000000000000) :=
(br 85
(k 5 10 0x1b20fe374d31062fc6b84e8d71ba5d89f0d91ae3545e8dd1062fca306e89f34c99)
cert_45_56)

set_option maxHeartbeats 8000000 in
private theorem cert_45_58 : ClosedState 44 238 (0x20000000000000000100000000000, 0x20000000000000000007c00be014000204000000000000000) :=
(br 71
(k 6 12 0x6c8578b31766f837c598ce4f86a8b713e36c5d93a1b2538274bb35c37cbf05196a2845f87b1362ec438a71b637cc1)
cert_45_57)

set_option maxHeartbeats 8000000 in
private theorem cert_45_59 : ClosedState 44 238 (0x20000000000000000100000000000, 0x20000000000000000007c00be014000200000000000000000) :=
(br 62
(k 6 14 0x6d8d510e1b63c8a717e0770631844489f214374af34c5985e86511223c468b51b625c1aa3c9662fc688dd3643445a8af14a1723446a902264df)
cert_45_58)

set_option maxHeartbeats 8000000 in
private theorem cert_45_60 : ClosedState 44 238 (0x20000000000000000100000000000, 0x20000000000000000007c00be010000200000000000000000) :=
(br 86
(k 7 18 0xd90b51ba6f8bb1320ce328364af1724d86c97e1be2bc6a94e067364ab02fc673646f8d528c1b25794a35c11c6b8bd09b10e3447d17e1b25282fcd92ac790b530416e6c8df1ae2e49f0bd17e2642fcb50d117e578c11765085c8bf13e344558a11763049d)
cert_45_59)

set_option maxHeartbeats 8000000 in
private theorem cert_45_61 : ClosedState 44 238 (0x20000000000000000100000000000, 0x20000000000000000007c00be000000200000000000000000) :=
(br 88
(k 7 17 0xa717a2fcdf0d92dc12a6f9721a24b82fcdf16e488d717605296a384d11ae2ec6e94636c3645f8bd1be36cc10df17636c688d72642f45d8b914236c6e8339a21b23746894a4e8ab0bf07d2444e89916e2e4708bb18235cad)
cert_45_60)

set_option maxHeartbeats 8000000 in
private theorem cert_45_62 : ClosedState 44 238 (0x20000000000000000100000000000, 0x20000000000000000007c009e000000200000000000000000) :=
(br 101
(k 7 17 0x5f94a698d90d92444b8bb1723046f86c8911763045b8b92c4344364b118236c6a8b90d52447d06a95e3442ac7912e2ec5b91a0a537cbd06e94a2f4990d906e94a2fca71aa26c5c86f8d912e1ec5e8d51f44c8b72540f26c8c1142264ad)
cert_45_61)

set_option maxHeartbeats 8000000 in
private theorem cert_45_63 : ClosedState 44 238 (0x20000000000000000100000000000, 0x20000000000000000007c001e000000200000000000000000) :=
(br 103
(k 6 16 0x5a89917a2b4df1a62846086e8bd2fc37c5f8d327434c9f15616a1f45b89b13a3842845e8e12bc8d0bf2c46b8db)
cert_45_62)

set_option maxHeartbeats 8000000 in
private theorem cert_45_64 : ClosedState 44 238 (0x20000000000000000100000000000, 0x20000000000000000007c001e000000000000000000000000) :=
(br 69
(k 6 13 0xd91a229c4f8db1625185a8db3042fc5c86895e26c5d9be1a237c5786f93e2645285a93a5686c89d14a6b8708d31be67829cb114a25c6989917236c36c4c91a2b4cb)
cert_45_63)

set_option maxHeartbeats 8000000 in
private theorem cert_45_65 : ClosedState 44 238 (0x20000000000000000100000000000, 0x20000000000000000007c001c000000000000000000000000) :=
(br 97
(k 6 16 0x9d2dc5a88f0f221c2e88b0fe2f46784c8b313a22c5887d1960ce21c589420b5254bf13e2dc4d89737c182374851425d8ab)
cert_45_64)

set_option maxHeartbeats 8000000 in
private theorem cert_45_66 : ClosedState 44 238 (0x20000000000000000100000000000, 0x20000000000000000007c0018000000000000000000000000) :=
(br 98
(k 7 20 0x5b8c11aa33c1ba698cf16e2ec990b720c6b8d10b50c22146c8d71765084988b16a1f45e9360bb2dc5f8bd1ba33c6993a0d71ba6c8d327c33c3f86993a20c5b86d0ea1f44d8bd10e0be1946b93e354a307087d28c608dd0dd2dc4d84f9723449706c946264608bf0dd13e3645b89b11a4b8608da1b22fc6993a354a502fc9f16e6c88513a33c4389b17635cad0d91a63746799616a588c3)
cert_45_65)

set_option maxHeartbeats 8000000 in
private theorem cert_45_67 : ClosedState 44 238 (0x20000000000000000100000000000, 0x20000000000000000007c0010000000000000000000000000) :=
(br 99
(k 7 20 0x5f8bb1361f42ec8712223c32c5095a37c688314a11463044882e4a12643e8b509d224bd1b217e35c6f88917a2d417a314bf1ae508689221165694a0a11844887d16a02a32c5a85d0e24c8d90d71be2445a8d92946991a1b22f4498b92bc25c458c51322fc17e33942244688d30bf1a6518bb0a32bc9f0d936c15e508d31822d46d99e1be618e1)
cert_45_66)

set_option maxHeartbeats 8000000 in
private theorem cert_45_68 : ClosedState 44 238 (0x20000000000000000100000000000, 0x20000000000000000007c0000000000000000000000000000) :=
(br 100
(k 7 20 0x17c698bd14e2fc6786c8d515a1dc5e96a1b234c3e8bf1cc1aa6c8d32741ae6c8d321429c5f8d725c4f8db0d910a20c24c9d06116a4d8a50cf2845685b92e32c5e8bf1b66086287110a2b44f8d722c6184e89f1425d82b45e8bf3048f0184a119e1c45f88b1b6608ad0a13446c8d331c32cdd)
cert_45_67)

set_option maxHeartbeats 8000000 in
private theorem cert_45_69 : ClosedState 44 238 (0x10000000000000000100000000000, 0x20000000000000000007e1542012300008000000000000000) :=
(br 87
(k 7 20 0x5e8b316a37c418dd0f623c3148d0d31822d46e9220b334c608df294176608df1a63749302e4c13142e4ad1063745a9161723746294e14a6d8568df1b62fc6e8b50ee4c80db194971726f8d310a37424cc10b3294a90db1063045c88d0a719626446881172568c533c34c6f8608bd18a569361ba36c5986295a2f49f)
(k 8 19 0x1e48914e3246d8cf11a2544c88b09711e33c5c88b0c92244c9be1ae22c5c8bf1ba37cc106112e2fcc509b0ee3141be4993e23c32c6f99e0cb37c6291a11a348dd2ec32c6d832c8913e36cbd1362fc6b8c50cb17e37c6b9823746792210e2646d8971921be5e86992a2fc2e46994e314324408a71ba314bb196428598c518225c5e85f88f1ae25c598c529c314b90a71664a8dd1b65a82e4599be34c6e85f8dd30417e448cb0f61a637c6933c10a1245f99e21c5e8db1722cc9b0b71be29c6793e35ca90810ee2f4628699321a6488970bd37c1725d9162541764296a2cc37c6089717a2cca90c912e2dc288870bd37c8913e374ad))

set_option maxHeartbeats 8000000 in
private theorem cert_45_70 : ClosedState 44 238 (0x10000000000000000100000000000, 0x20000000000000000007e1542012300000000000000000000) :=
(br 63
(k 6 16 0xc50c52b4374891be33c6b834ccf17e2cc438df26c17e374569821666995e1ba314a706f99e2241d845176182428af14e1be5b8d71ba548608ad1be182314cf12a4f8608a91ba5a8c9)
cert_45_69)

set_option maxHeartbeats 8000000 in
private theorem cert_45_71 : ClosedState 44 238 (0x10000000000000000100000000000, 0x20000000000000000007e1442012300000000000000000000) :=
(br 104
(k 6 13 0xb51ba19e5691a1be478d70bd1ae4f86e8b3192448a513608921c5a8a51ae3746792208f0da19c6b9be4c8c5)
cert_45_70)

set_option maxHeartbeats 8000000 in
private theorem cert_45_72 : ClosedState 44 238 (0x10000000000000000100000000000, 0x20000000000000000007e1442012200000000000000000000) :=
(br 80
(k 6 22 0x7912636c4c88d14e12e2cc3c89b07b29c4f88f1166f8b909f2bc648bf19e12a3f82dc658c91726d89517e4286e89f12a2fc6795235c34c6f8db2d432c3b9a21a21fc648bf10a1ba5482dc429a6678b51ae568c5)
cert_45_71)

set_option maxHeartbeats 8000000 in
private theorem cert_45_73 : ClosedState 44 238 (0x10000000000000000100000000000, 0x20000000000000000007e1442012000000000000000000000) :=
(br 81
(k 6 14 0x6b9b61ae538bb18a18a2545c89b16a2044798208a234dd0628bf1ba4993e0c12ec6289513e5686d8b917e3046295e1be2bc374cb1662b4629420b51fc358bb14a314d1)
cert_45_72)

set_option maxHeartbeats 8000000 in
private theorem cert_45_74 : ClosedState 44 238 (0x10000000000000000100000000000, 0x20000000000000000007e1442010000000000000000000000) :=
(br 85
(k 3 6 0x2b45f8b51ba2f4c1)
cert_45_73)

set_option maxHeartbeats 8000000 in
private theorem cert_45_75 : ClosedState 44 238 (0x10000000000000000100000000000, 0x20000000000000000007e1402010000000000000000000000) :=
(br 102
(k 7 18 0x106344658c50bd29c5a86908319629c5e8d125c3445e8db24420c5e8a723c3445f8688532bc5a8df0da29c6993210a32c6d8698db2bc5b8dd14e518518650c5294478dd23432c5e8a70ca14e4486595a33c950d11ba28c3f8a718215e6795217633c6d99212e2944487b1a620c4a8a90fe23c5e86e94e33c649421962344a8bb0ca1925687b1a22fcab)
cert_45_74)

set_option maxHeartbeats 8000000 in
private theorem cert_45_76 : ClosedState 44 238 (0x10000000000000000100000000000, 0x20000000000000000007e1002010000000000000000000000) :=
(br 106
(k 7 19 0x9319a37c6b8bf0952f432c3f8a517e448d10cd23c3b8698bd16a344b30bd17218c3f8b50d316a37ca90ee2cca70cd2ac34c558bd16a344ad0b30bd166548ab15a32c870cf1522b45a8d711e2ac6893218219e548ad1722ac5b86994e35c9b0bf1ae4f8c5)
cert_45_75)

set_option maxHeartbeats 8000000 in
private theorem cert_45_77 : ClosedState 44 238 (0x10000000000000000100000000000, 0x20000000000000000007e0002010000000000000000000000) :=
(br 108
(k 7 20 0x2948f08119e2e4a70a711a2946a8951b62f46990e19a35c6791619e488538cf1764985688d17a34c6b8658df294478db16a4b8438ad122324458b51263145d86f92e5986f8d726c19e608ad17a3546d8df27c37c568b31a650832c5d88d1aa27ccf16a2f46d8cd1ae15a354598bd37ca90df1722d46086f93e284314971aa51833c5a86d196568a50ca2244f88718228c4d8971662f4ab)
cert_45_76)

set_option maxHeartbeats 8000000 in
private theorem cert_45_78 : ClosedState 44 238 (0x10000000000000000100000000000, 0x20000000000000000007e0002000000000000000000000000) :=
(br 88
(k 6 12 0x628a516a3545b85e86a9421aa2548914a6f8dd0bd11e07a508ab3342f4ad05295e24c6e97635c304538ad1522cc6a8df19a2f4d9)
cert_45_77)

set_option maxHeartbeats 8000000 in
private theorem cert_45_79 : ClosedState 44 238 (0x10000000000000000100000000000, 0x20000000000000000007e0000000000000000000000000000) :=
(br 97
(k 7 17 0x658d50791a65b8c10d51825a85a8cd2ec364b30d31321ae608db27c18a36ccd1b217a36cb5166324a10d91822ec3b8b713e1ec408bf18a354a307b18a354608b32b468829c338970fe2ec6899a2d46a8bf1ae558304ab1062343286f1a626c498bf14229ccf05a98216e3c8890d12ec17a478cf244304a318a2ccb1)
cert_45_78)

set_option maxHeartbeats 8000000 in
private theorem cert_45_80 : ClosedState 44 238 (0x8000000000000000100000000000, 0x20000000000000000007f000001cc00200000000000000000) :=
(br 80
(k 7 18 0xc70669963543597a1863546b9520cd30c30cbd06a98654875146598314c32d4354b91ba17a3745c96e196354d11321522346887b1aa31c6e8b93242cc648c71a22e49f0dd2ec2dc628b912a2cc6e89f13226c619a61861964e8b7166354db)
(k 8 25 0x1a2314bd19e2245d8b316a3742e4bf1ae30c6a8db1b231ca30bd1ba3545a92616e2f4598cb17e1662fcc31b617a24c5b8cf1a232c6d8f235ca90791ae374c90911aa2245f8618cf192658628cf1aa388b505f16e324b90b51aa324d11b60c31aa418c911e3446b8871b6548d32740b932c3888127417a5f8cb172598598db2dc51832c408c316e224bd1b6324d30c935c3245b9ba17a2e4cd1a24b83746389530c6b8b906b986354b3176112254388bb126698d10c91a26d93218633c698d706990a31c408cf1ae36cd50c51b62d45f99219628c5d8b534430c6a8c91666c813a62992234678bb1862d44a86516636cb726c16e6c8c716a136648b31322ec698669b633c5c85a8bb3449f))

set_option maxHeartbeats 8000000 in
private theorem cert_45_81 : ClosedState 44 238 (0x8000000000000000100000000000, 0x20000000000000000007f000001c800200000000000000000) :=
(br 82
(k 7 22 0xbe36c6684e87919a31c6b8990c926c5998a20432c910cd17a4a86d93e1b62d46699e2ec12a5e8cf34c2f46788f1462fc4f8b30b65c81ecbd1b65b81664997e2e45d88118a6a85b89b1262e44f8659222f46d9b21962cc5c8a9374192628d917223c374b30b33541ae658c919a1a4638b92f45a86e96e36ca1)
cert_45_80)

set_option maxHeartbeats 8000000 in
private theorem cert_45_82 : ClosedState 44 238 (0x8000000000000000100000000000, 0x20000000000000000007f000001c000200000000000000000) :=
(br 83
(k 6 14 0x6a94635c5d8c919e1a2354d30bb1022545e8b719e374a50d324c35c5d8d11a6334598dd32c32c678b91ba6c8688cb1aa2ccdb0db1aa34c488730fa2544986d94a5f85b8d117634c428d71aa254324358d73649b)
cert_45_81)

set_option maxHeartbeats 8000000 in
private theorem cert_45_83 : ClosedState 44 238 (0x8000000000000000100000000000, 0x20000000000000000007f000001c000000000000000000000) :=
(br 69
(k 7 23 0x1862dc6e8d90e21e44a8911121ba30ca10d717628427c4d8811062446d89716e19226c9d1a65285f3140db294c5186374990314d91a66b8831962045088f14e5186c8991a63145d8892cc374648fe1b6324bf0db18a294c70c7050976648cb17e5c8618bb1a62244d8db33c2e46b89f14e0ae5b8db1a61f42dcd9142688cd)
cert_45_82)

set_option maxHeartbeats 8000000 in
private theorem cert_45_84 : ClosedState 44 238 (0x8000000000000000100000000000, 0x20000000000000000007f0000018000000000000000000000) :=
(br 86
(k 7 17 0xcd1a20d31ac30ca118e364688618551a21f4668d31722246c9166486b8d12f430c6988918e16c5d8cd1b22f4b30bd192334bf0d119e34c6c825cc532425c599524d826cc91ba2e4518bb1a6334688bd29c142648cd1b22e42d8b31ae1425d8bf17a374a5)
cert_45_83)

set_option maxHeartbeats 8000000 in
private theorem cert_45_85 : ClosedState 44 238 (0x8000000000000000100000000000, 0x20000000000000000007f0000010000000000000000000000) :=
(br 87
(k 8 25 0x13a0c514e649361922e4ad17e0d5204750c918c3547906299233c469162545e86a8bf24c2eca51661a22545685311a23c5f8b322433c5c89d12e2cc5f8d11161a22b4599362945a93205f0ea2b4628892ec4d89716e294598bf17a5482943e89b234398cf0cf3444a8b70962ccdb0d51a636ca305289d3244d8db1663546793e0e26e8648b51461d44a88713e2344c8b91ba23c6a8b314e19226c6a8b32a43546294a0be6d9421923444e8648cf2a44a8dd11219e4d85c91a658d9)
cert_45_84)

set_option maxHeartbeats 8000000 in
private theorem cert_45_86 : ClosedState 44 238 (0x8000000000000000100000000000, 0x20000000000000000007f0000000000000000000000000000) :=
(br 88
(k 8 25 0x1423645996e0a33745c8cd21c6a82ccdd1921f4374a31a2354a716a0cd1b26e8d52443549506a9423249b0c91a22d44d88d12a3545d8d92bc2843c8af16a2046489b1a2354488953141aa6483c8af2844689136c374598cd12226c5a9521b62445489518a2ccbf0b917e2246c8b31aa314334689422bc5a97a18a1fc548bf12a36c374a719a2f4688a325c112374d11aa1aa374b31762d46d8cd2641923646a9ba2dc6d86598a1b23546489716a2dc6294216632c628c911e28c4b8b70be5c8648630fa2bc4a8b71b63544d94e1965f94a19a2cc324a516a2fc4689712a2f4518659b617a4c98e0dd1666c8af17a28c5a8579b61b63449908b16636c6a94210e28c3c8c916636ccb0c90d21f4c70db17e26c6586311e2dca508713e2cc5b8dd2a49d0b30b5274478db19626c3746592a18a14c6d92e13a5486290e2ec4c8668bd18a508c730c344618c514a33430cc90c32fc2cc9b0649b22849d0a329cad)
cert_45_85)

set_option maxHeartbeats 8000000 in
private theorem cert_45_87 : ClosedState 44 238 (0x100000000000, 0x20000000000000000007f0000000000000000000000000000) :=
(br 111
cert_45_86
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem cert_45 : ClosedState 44 238 (0x100000000000, 0x2000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
cert_45_1
(br 112
(k 8 28 0x36427c5e8fa12e2fc648871165686c86d12e2785f9621764c8a10d92bc538588a118a32c5f8f20a533c5788312e284598bf16e5483a4c11b22fcb50588a713e26c559b24a833c329b2468658b70c11945e84919e488338b511a1dc5686c92a21c3046c93e29c588bf1923f8578cb10623c568c919e3645f8b3162448558a114e19c3a8910f22545a8e915209b18a6095e2942486c8a112e13c3c89516a2bc8f17e32c850c11b21043584f10e254568c919e14e21c8b09515a324850f20cb3046c89519e488b517e408dd1b63443446d8810db1124787f10e10634497025c8f142344af1ec5f8a7334618d7)
(br 108
(k 8 26 0x3445b9361ec5d8e919a23c3443c94a0fa1ec658b1102274358bf0fe13a548d125c33cb51ba1962fc648cf224738648b90b9294748d11ba33c668e722c3a44587b10e324738cf34c14a2c4749962ec698338d31763d8cf1ba39c8d0e917626c6985d91a1364486a88b2fc598dd1ce4f86689f13622c598dd05e8be22c599a633c739220d11445986d18e2ec26c4319e13c4386b03b32416e488c91d24e8638412c45f8e713e5581d2528bd34c5c8b51aa32c5585d99a1aa648678b91ba2d4a91ce4a8338ab12a2944b8bf1aa3343544b885156598648cd12e3445f88911a548df03b0a221c648a91663546796e1762fc5c8cd1be2acb11ce5082845887d2fc6784d88719e234529aa1ec478e909b11e374bb0d331c172749561562944d8552cc2cc6a8ab176648649be07d1762c44d9925b8e724c182698bf16237c4d87b0df24c748698c92cc2444286d2dc2345c8b117e508bb0bb334a7)
(br 104
(k 7 19 0x1221b4748db0b714e2fccd1ae30c39cc70b117e2f4538cd1fc29c618e313632c6b8dd18e428608bd0f23a45c8db17e284558a727421439c791423746b9521ba3045095a0cd304638c313a2c45583519627c6e9760e93348d0a70ce2c44d87f17e32c2c46698e35c6e8e322419c5d98a17e12c3388719636c668e30cd2842446690626c2ac4c97614a2f45587d27c354a718a578c9)
cert_45_9))))
(br 117
(br 113
cert_45_11
(br 112
cert_45_13
(br 105
(k 8 25 0x1ba2fc22c6b0862dc2b9b63443e87905b9b64285c8c916e31c4d91a35428c3888b11a26c4288718227c6a8e916e344750c71962ac748d52a40c62646e8af1aa2acc71d23444f8bf2b46b86a89b1b62cc689120a9354638831822b426ce91ae628548bd10228c4f8db0ad17a4d8831ae314354af0d72dc9305e9262cc124d10bd27c124c50dd36c5f9221b61fc448931722bc5b8c7196314568bf2842b45f8d118a618314bd1822dc748bf33c3544a8af0fe27c6788d0cf1e435cb91a22fca7)
(br 100
(k 8 20 0x498db1d20bb16237c490df1d49b09f17239c6d8c72d424c31c6d8ea3885a8df0ae1ac4d8739022cc8b09f1665b8598d51962dc358d72a427c6b8c717e224658e917a2c4ad0e717632c5986d8bb2243a46a8b71962ec9d1522b42b4658e913a2d4b12342d44086d11a2c4548bf17a2ec598db1ce6c84e8bf0e218c22c6f13e2f46a86a89f1b62ec8d0b311a2ecb72543047486b96e0bd2cc5f8db26c2f4b90bd1b22dcad2ac3645a8bf0ea2f45d8b10b917a2c45a91a1c46d8e7334214658bd13a2dc5f8e70db304668274852ac2f46d8b91aa32caf0cb2ec990490ea2a46383a9022fc4f88b0c21aa448578bf2745585c8bd1561f4ad1d26881aa578d11662d45e9361ce498d90e71a24b8870b30da21c328e722c21c5b8972ec2bcb10e920c5484b92a35cc5)
(br 99
(k 7 19 0x354658e911a2646e84c8bf2f46d89f1361f4670ad08d18a2d4569ce3a46b8dd1b64583a84f94222caf0dd17e1fc4386316616a4986a9762245e8db1ce558748df13226c3b85a91e284cf05d9aa2fc4f89b19e39c5c9a210633c2b48f1762c42c4931b6618a9)
(br 98
(k 8 22 0xc306c92230c3a8e916616e2bc9535449813a1ec772dc6a9ae0d708a1b25796e39c6186e8c324c7488b2042dc7387b11613c3f8af1ba2e42bc9523428ccf0851b208a2743e8790f6618598690de12c458bb0fa408750b32bc6b8b90c333c28c748d91ae4994e1663a46187b10e234830df1061dc6e8d51b21be498e91ce5e84a8cf1aa35c30ca712620c22c669665885b8df0da21c468d51663a4688518b70722245399e2f45c9360d22543d8931b21bc4d8dd17a33c588911ae3a4a90598a337c468cd16e26c3b8a71a24b8458931523446c87b10e28c748c317a1ae26c5b91a2c4ad)
(br 87
(k 8 23 0x6a9a22e4354990df0d63544990a1a24e8609d225439c7d095234448678b917a1d4830d51023a48f06a8e7112234491162544e8e91be2ecb30d51be2dcdd0748dd2f44c86d9722244888d08d0ee224748c133c37c9b176254124d513a5384c8e91561743f8688fa2244e8910db254bf05e9be1fc6788311a26c2fc448b919e2044a94e1362346709914e6a9620812c43d89b17e2247489d0ee2ec5b88d166354cb0bb1962e46892e1ba27c598d50cf3443746a9622fca10b918237c6e89d11a2dc5f8cb1ce568d9)
(br 86
(k 7 19 0x6e9b20d90346187d12a39c559aa09717e548dd32c6b81fc548c33546b9761aa35c6587d16a22c810dd1ae4683f8a92f41163645e9963345d89713e1ac7488d1ba3546b9621ae3a46e8bd37c2a4408e90ee2f4559321ae2c42f4cb1821965d86b95237c9b0dd0e22e45189b1be1be4f86f932334d1)
(br 67
(k 7 17 0xde1c44a8d92fc5b833c452642fc831361b22dccb16607928c6085f9961a24b8d92f429c3285490a26c658658a71f4364658672244881e4b32842cc5d9a226427cc13543446a8cb0e21964581c44526432c6a8fe2dcdd0548a1146354bd1762dc618db1d2374df06088a24c5d8c319a73830ccb1262cc12a224cb16620c4f83917e6e8cd0bb1be374d508b13e2f4608cd19e738598c319a39c6a8dd28430c5f8d53a4b1)
cert_45_22)))))))))
(br 116
(br 110
(k 8 25 0xe51622d4618a70d63849915610a2aca507296635c6c8af16a304364ab2742fc358c11ae30c6c92e19a1ac408cb182364870e50a51566c8e119a4586c8c30d635c608e50d92ac2992a1b2334608bf0bd0fe2fc538cf0f22d4c307f16e558e128c17a304e51b249825c528c53645c8b519a2fc7287294e33c910690fa384498b51b235c5385b91233c0fa6c9862fc8f05e9ca3342fc990e52945a8c5182364708d72a411e29cc3081156364e50b11662243c89d28c3946792213a314cb06299628ccd0bf1ae548e123408b30c5e8b13646689114e2ac578bf1c24f85f8a91c21cc538d71865685e8c91ae6d8d5)
(br 109
(k 7 20 0x1a62e49917e29c4d8af16e33c6b8e114a2f4608528b71c245834cb718e354d90bf166304528c91c22dc5e8d9314314609621a633c5c8bf1aa1a64e85f8cf1462bc9109f17e2bc8516235c718c9234314698af12a2647085f94a1a6468459360ea3045f96235ca9)
(br 108
(k 8 21 0x18616e2e4528a30d125cbd0d317215c26c651823e8ab0a51a232c558911023146993a17a17a35c2294e15635c772343147295a1561562f88b0bd2dc3986b902156488fe0b32d45589113a2344a82345f294548ad05f0f2244548ad29c8f1aa18a2ac608bb1aa3945b86b91e4983b8d10b93944987f1862b46a90e1720bb2dc5a86b126528c50a51363147d0619ae314598bb2143146993a1a64683d8b72f41245c9aa2b45593e09335c608bd1ca25c5c8ad1561662ac9f1aa5886b8b112e2e4698ab0b92b419c8f0b11aa4f98e1aa2cc32cd10fa3143f8638b323c5e85593e1663d8b5176668e7)
(br 107
(k 7 22 0x5a89b13e1a63f81fc5a98e1b46a851166468638f21a64a8bd0d3274448638d30b61a49104e98e34c8514a1a6538e30c31022fc6983f9a21624886894a2544d84f8a517a539820699a22cce70d12144984994e38c528cb22c186638e71a629c528e31aa518428510da28ccf)
(br 88
(k 7 17 0x4589d0ba2444a87d39c22c930649262f4e50388c531c728e319e2fcc10e518e33c6a9461ca33c5b87294a35439c9d2a426c548e50a631439c6289322c5b8bf0e717e4c8559462744b8e32bc324728e30c716e47862891136468638fa2744f8a51862f4688d51465a8568bd16a254528a31867082bca917e314cb)
cert_45_32)))))
(br 115
(br 107
(k 7 27 0x314c11761822ec6d0d318227c6296a13e2ec4d8d51963844089306d10224c7092a2fc588b51fc176608cb15a24c708e325c34c9d14209f304699161a61a63d85b916234598588931c64b8a11564885d8e328c1762dc5a85313230c4a8bd1626094a374678628cf1c6668608a10fe1824587114a354678bf136384d10529a22546691e17619e4589513a27c698bf18632c568dd1c6428db)
(br 106
(k 8 26 0x5c85f8c51661a64a8e632c304610d30c22ec5502b0c124c6d0529a6304628f23846e84f8830b91822046792a374648e11962fc5b8fe13e6686f8d316629466912102324608cb19a1824f8e111218234ca52140df254368b72ec648c50d326c5f8dd0d31925995e0bb1e4578851c232c6e8c52341b66f8cd23c2ec4a8608e12c434c6591224c21cdb19e4886689910216c3f8c115e34c9d0308c51222c4af0de1fc708cb0bb1c232c8d0df224668698cb274478dd0e127c5e9520b337c669420cb166698c10a92bc5f86d94a384ab05e9a6324628b31422c45589b1c2568d1)
(br 104
(k 8 22 0xab1ca19a1cc5b8cf17a5185b8a31ca334709420ea2a43f87d10a324708cf27c1565b8c1146334708cf22c2fc5a8c116e2f45983a9564785b8a911e2ac3049f08f28c668cf2243041148311e3845e8b319e1824282ac2b1fc648728cd0e227c649522fc990bf07a17e33c9f112324a50b90b932c508bd19a264870b71821ca4c85b8c12946695e0a934cdb0d306911a2646b1b6294708e50c116e3848919a33c910cb08f15e33c3f9ca3242dcb517a36c9b0cb1822f428cbf1ba17e638a916636c6993a1363945989d116294548db1c2588c5)
(br 103
(k 7 17 0x37c4c9362fc70826cdf2ec1c26f93e0df26c4185d05c9be708e31625781c25c9be2b45890e0e137c34cad18e49812a0695a37c7b1160cd18a6f87195a2d4728bf214394618c515a22c718b11926587189b1ca2fc5d85e8cd1322fc7294232ca30bf13634c528b51c632c709561721ca658ab1863848f)
(br 102
(k 7 19 0x2dccb17a324e5162204638870588c732c438a11722f46993a27c254438dd0da1dc4f9761762c46e8b715a23c408c922431c4e8ad28c16e274519962ec4a8bd24409139463996174408b51a62dc5e86b1322ec2ec9513e558558d3192578e306199638cc5)
(br 98
(k 8 26 0x750da1c4618e31c21fc3e87917e3045a8890df2841764e84d88937c508bf0bb1fc36c5f96a4c8bd059996468618e10de32c4b8658972343886f9325683948b18218e4b87f1862d4b10cb0b913a4d88b17e0db1626f9661be5e8598d231c4492209932c3b8e317e384608708bb1b65a85d91223461832cc72c432c6f95a2e4931921be2fc6d82fcdf2cc2c45e98e16a1dc588bd25c648659725482ecc10bb1e45f86d8bb2740be498bf1be4886f86092638c5688722c2eca9186324a50df1662745c8bd15238c6493e09317e608b31be2a45888d14a324af)
cert_45_43))))))
(br 114
(br 104
(k 8 25 0xb3264478ad19e35c6a8e12141664c86f1522dc678b52bc658cd0678aa2e4668b51ba35c7094a0479be578b314a32c668d71ba354890428ad2bc5a8d714a3545b8cd1ba384a10b71ba2846b8a50de3545d94e1ba2dc6b8e10cb2cc32ccd16a468708d519e2ec5382ec85234658a121c1be508771962bc304b7172176468b30b72d4294a726c21c5c8cd14a2cc6e93a16e33c3b88d04e8bb18231c9b0ee29c7094232c6a94608118237c578b513a31c9b176334648e13142dc6788711a1f4528791ba32cd90668b31521f4830de2746c8c50cf1663344e87f176468a30cb18235c638f23247098616e264708c50c53046f87091e2744487098e2bc5c8dd19e35491)
(br 103
(k 7 24 0x1163545a8d71be2dc5d8dd1b61b258824ca916a648990cb16235c9d0bf1b62dc5d91a11e2346f8dd1b635c4588916a2645894a0ee32c468b50be2546a95e0bf3043888311a2dc5d8991b62c457936162324658a90ee3045a8d50932fc1c45a94a364a10db1822944d8a9162354870991522fc578c91ba6286e8c931c324cd0bb156132528a919a364ad0bf1123345687711a3144089909926c4186594a31cc3)
(br 102
(k 8 26 0x17a2bc348b31623046e85886d8cb244529523845f85e8b117e374a70ea0f218c598b90e232c850db1723745885c8ad1ba548bf14e4e8d70709522e45e8b11ae3747f0ab3246383e86f0db14a3546e9521c4708c92341e4648730db18235ca9172508708bf192374890b31ba3246588918e1922cc8d17e4a82dccb2642f46585991a274184708b70ae274910cb1c24a8658db294638ad132324c30c313a17c568a90da2245c8dd0fe2c4638af17e628e3)
(br 100
(k 7 19 0x2d47185a956448b90e237432c5a8ab22c374bb18e1822cce10b31962f47091a12e30421c6f92620c5d8c71722ac6e8d91c238ca10b514e3743545a9564e82cccb18237c5d86094e61837c4193a2fc17c5f8832842d48b14e3845898a0b31562eccb182182708c516a354950ab1661dc498df17a38422c9509323c5788714e156364498df10e3846e942314a90b30c30fa6586f0cb1aa384a112a0ca3845c98a37499)
cert_45_55))))
(br 113
cert_45_68
(br 112
cert_45_79
cert_45_87)))))))

end Case44

namespace Case45
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 45 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 45 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 45 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 45 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 45 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem cert_46_0 : ClosedState 45 238 (0x440000000000000000200000000000, 0x1000000000000000000000080000000040000000000000000) :=
(br 98
(k 4 7 0x19222c418668c923c3c84794615e324ab)
(k 8 23 0xe10b91c22dc950cd1c228c418b71664c86489918e3c8658df12e35c638bb17e4087094e0b736465832c4c81a578688f61aa538cd2445e85c8d111e2044c86b9221e46a8c71065686489716e32c408d91a24687087d10232c4a8d5186264264831922fc669161aa364618cb07b1964a86589920432c911c22b432cdf17a448344c31b22fc648598b724431cb91ae2f49d0ad1aa364658c32d42dc5788b1be3343446492e3845d86a93a176344811122d45c85d95a2f4a105b8cd24c5088b1061ec448d91922fc6f86394e1724c82344489716e498d928c5e8b52c42f4508c919637cc105b9262846f8c91aa27c518d914e1866586a8c918629caf0c31463d86f8cb30420c468c11c2638bd21c1862e4750d9192458b718218232c3c8c917e30c7d0c11922bc5c8d71be508c70df2c4324bb0658ea2846b8b70a62ec5893a17e31c618cb1aa304a30d927c3046589d2ccab))

set_option maxHeartbeats 8000000 in
private theorem cert_46_1 : ClosedState 45 238 (0x440000000000000000200000000000, 0x1000000000000000000000000000000040000000000000000) :=
(br 103
(k 4 10 0x19226c26ca111a2ec5686596a30c6b8c5)
cert_46_0)

set_option maxHeartbeats 8000000 in
private theorem cert_46_2 : ClosedState 45 238 (0x440000000000000000200000000000, 0x1000000000000000000000000000000000000000000000000) :=
(br 66
(k 6 18 0xc51562844c8cd19219a3248f0c319a3d84d98233c3245f8c327c6b86187d13e2dc4989111a33c608a12b42acdf05598230cb30d13545e8cb)
cert_46_1)

set_option maxHeartbeats 8000000 in
private theorem cert_46_3 : ClosedState 45 238 (0x400000000000000000200000000000, 0x1000000000000000000058aaa0540003f0000000000000000) :=
(br 70
(k 6 16 0x931d22e43582e4db1a23e87712a0628b736cc119a5085d9360d2244508a717659829ccd176648324c138c16e2cccd1a219c3b8bb2a4284dd1b20e3334e7)
(k 8 22 0x19a15e3b8579220389b23386695e548bd0738bf192374d92742ac5f836ccd1446e8364d51d2648bd2542e4598d51a229c3549b17e1a23246a8ca19a738ab17a3e8668db17229c4e8a91462ec1d22e4d92ac6e8bd1e41ce1dc358b913e3243446a8b9192578e91b61b6334b32443745c85c8dd14e558c916636c990b30e72647b0b914e26c598fe1ce4e8bd0648dd2bc5e8e72a4c1036c7917626c328e73346e8c113a1824b84b8e912a2746e8f617236c738c11361ce5493e0bb2645c9562f41762543899a3046e8bd3248f0668d125c5f8650f22ac4a8d51ba3245e98a0668c92cc489aa1763285d8db29c5b83a4cd1b22dc6d97e1921b6378a91723b8478c11aa688364750ee25c5b8498b72fc68936166364dd09517e1f46d8b91362bc364dd0d923c36c4e9aa558668931ba324c517a50836c3c8d1146324738c5304e3))

set_option maxHeartbeats 8000000 in
private theorem cert_46_4 : ClosedState 45 238 (0x400000000000000000200000000000, 0x1000000000000000000058aaa0540001f0000000000000000) :=
(br 69
(k 5 12 0x2a47495e28436c7b1c60e3244e70a11724c87393e1ce648648ab1421565c8dd1ce6c8cd)
cert_46_3)

set_option maxHeartbeats 8000000 in
private theorem cert_46_5 : ClosedState 45 238 (0x400000000000000000200000000000, 0x1000000000000000000058aaa0540000f0000000000000000) :=
(br 68
(k 6 12 0x1422bc648dd04c8bf1925785994224c2845c9b666827cd51462ac3b9b21aa32426ccd13a2a4598db39c5e8e3)
cert_46_4)

set_option maxHeartbeats 8000000 in
private theorem cert_46_6 : ClosedState 45 238 (0x400000000000000000200000000000, 0x1000000000000000000058aaa0440000f0000000000000000) :=
(br 88
(k 5 9 0x13a5b8e93646685c8dd28c628e30e71c632438ca71363a4c1)
cert_46_5)

set_option maxHeartbeats 8000000 in
private theorem cert_46_7 : ClosedState 45 238 (0x400000000000000000200000000000, 0x1000000000000000000050aaa0440000f0000000000000000) :=
(br 111
(k 6 14 0x284cd1c62fc6489b19c2ec718b91562fc6d95e12e2a45d8e31562845e9261b6142258bd1922ec4f8ab1c626c8f026ca117e324671fc2cc5c8e32342ac6d8b712e3145885c94226c2e4c919a458e9)
cert_46_6)

set_option maxHeartbeats 8000000 in
private theorem cert_46_8 : ClosedState 45 238 (0x400000000000000000200000000000, 0x1000000000000000000050aaa044000070000000000000000) :=
(br 67
(k 7 19 0x2bc6c88b0d125c1aa6d8d91c6508718334af12c3387513e364518f209627c6889d06a1dc7197e0a638c6a8d117e19c930d11c62e49b0530d63646f8d512a27c344bf0c126c629561a219c4e8ab07a27c488c12c42bc628ab0f627c4a8b91c66486c9ba0bf1a2668d918236c5c8b11927483046889d11e518d518a2c4548e319226c5f8ab1b6738bd)
cert_46_7)

set_option maxHeartbeats 8000000 in
private theorem cert_46_9 : ClosedState 45 238 (0x400000000000000000200000000000, 0x1000000000000000000050aaa044000030000000000000000) :=
(br 66
(k 6 18 0x16225c7389914229c5f89b1462ec688e3334334738e315627c6484d8ab1c63c8b11b66083348b37c176668c11523446d9d216e6e8bd)
cert_46_8)

set_option maxHeartbeats 8000000 in
private theorem cert_46_10 : ClosedState 45 238 (0x400000000000000000200000000000, 0x1000000000000000000050aaa044000010000000000000000) :=
(br 65
(k 7 17 0x2fc6882dc6a97e284489b2304374364bf26c648e70c91d21423445188d126668bf13a374af18a18a324688990e62746e9761d21823a44f99a2344e8a30d92fc27c4a8bf11a24caf18a2ec6e8e72cc19239c628db304e30b316e2ec5488d0e62bc4d8e91c66f8bd)
cert_46_9)

set_option maxHeartbeats 8000000 in
private theorem cert_46_11 : ClosedState 45 238 (0x400000000000000000200000000000, 0x10000000000000000000508aa044000010000000000000000) :=
(br 105
(k 8 19 0xc517a1be3048d14218237c5885f2ac182538a117e4289b1263a42ac428c517a18a5f8931ec156238850991dc2ac7b1262f48f0649be3a46c84719a458508e91ce36c4a85f12623c458508951be5587b17e4384d8cd16628426c738fe18a3b86091e29c6c8bd2243345986094e2c45f8bd095324628558b121c9f09311e2542c4850f62ac5f8bd28c39c3a8951c61c64282548f1c63245f8f60e73045e9121ce598c52a437c548e90ca314324ab0c91322a49f1c62f4af0c11562f4dd)
cert_46_10)

set_option maxHeartbeats 8000000 in
private theorem cert_46_12 : ClosedState 45 238 (0x400000000000000000200000000000, 0x10000000000000000000508aa044000000000000000000000) :=
(br 64
(k 7 19 0x790d113e3743b9b2314738498e9136284468dd0ae39cb30c91663a41663d8650d60e44d8d11466689d2bc1b2338af0f2374738d513a2fc951620d12bc6e8b31461dcab0c10c139c34827cc11dc6c8a11d21ba5f89308912a588748c92bcd30609a6314688dd1aa71834ce91462c46c87492e38c558771ba314bb0bb1a624c5489b06299228caf0c525434c718d518a438ab1d26f8bd)
cert_46_11)

set_option maxHeartbeats 8000000 in
private theorem cert_46_13 : ClosedState 45 238 (0x400000000000000000200000000000, 0x10000000000000000000508aa040000000000000000000000) :=
(br 86
(k 6 18 0xe31723a4488a117a3445d8a30792dc6d84e837c8b1f43c8851522cc3987110228c5d87b1d236cbf1ce0ea26c3385f0fa304136598bd1827383a88929cd3)
cert_46_12)

set_option maxHeartbeats 8000000 in
private theorem cert_46_14 : ClosedState 45 238 (0x400000000000000000200000000000, 0x10000000000000000000508aa000000000000000000000000) :=
(br 90
(k 7 19 0x38c9b1763741c62c4d31b25182c4d3176498478dd18a408971720ce6f8bd0dd16237c4d8e72fc34c9d0d312225c5c8bd1c63146e8df2842b4438b91423745e8c51be5382f46294637cab0a31be2e4748e30c22fc458911422f4af0719be3645488b1d26a8db)
cert_46_13)

set_option maxHeartbeats 8000000 in
private theorem cert_46_15 : ClosedState 45 238 (0x200000000000000000200000000000, 0x10000000000000000004342ae038800070000000000000000) :=
(br 96
(k 6 15 0x284738d11aa2ac3b83549d1ae438df05f8d52847396e1b62dc990db1aa344a506894239c218ab23c4d84d8b714a498bd)
(k 8 21 0x16e35cad1aa37c488b50d91ce36cd10df1222d42acd11dc5e8354d90d739c3446d8c924c35c468b50fa344ab17a4e81922646897e6c8931d235c324e71aa2f48b0ad1d235c6a8bd06a9b25b8738d517a498f20bb2dc468648d52ac6f8a91ae1aa37c6b9262f49b0c906c8b52dc6f9ae06c9ae5b8df1dc558750b72fc35cad0d717e7486f8d726c2ec6f8d735439cd117a4f87389309f1722dcd907a0ad17e3445c8d7364738931e45d8bd3342b46f88d17239c748d50bb334890749aa3242fc630c92ac5a8db1be0e9364770c91b637c8f0b706a37c3b8ab26c4f8499a21a236ccd0d5176334569ce17e3346d8c935c5e90e1b606f2e45f8bb35c6f87d1262ac568990d72d41e4cd0b513e364669aa1aa688bd2842543b8df12626c738d51222d4688bd0cd1723445e9160e91aa5b87d15239c3649b1263345f8bd1e42fc498d51761b66b8bd274a5))

set_option maxHeartbeats 8000000 in
private theorem cert_46_16 : ClosedState 45 238 (0x200000000000000000200000000000, 0x10000000000000000004302ae038800070000000000000000) :=
(br 110
(k 4 9 0x2fc468b914a3545b89317a1be2dc9b)
cert_46_15)

set_option maxHeartbeats 8000000 in
private theorem cert_46_17 : ClosedState 45 238 (0x200000000000000000200000000000, 0x10000000000000000004302ae038800030000000000000000) :=
(br 66
(k 5 12 0x35c045304b712e264db06b8c91bc5a93e16e6686b9aa3446f8bd)
cert_46_16)

set_option maxHeartbeats 8000000 in
private theorem cert_46_18 : ClosedState 45 238 (0x200000000000000000200000000000, 0x10000000000000000004302ae038000030000000000000000) :=
(br 83
(k 6 13 0x6e96e37c6886f8a926c2ec669aa172234348dd1263643648f1aa4f86e8d91b65a827cd11aa264348dd0d11aa4986a94a37cc117a16a3045c8db1ce334d7)
cert_46_17)

set_option maxHeartbeats 8000000 in
private theorem cert_46_19 : ClosedState 45 238 (0x200000000000000000200000000000, 0x10000000000000000004302ae028000030000000000000000) :=
(br 88
(k 6 12 0x748dd16a37c36c6f92e22c2fc748dd1b24f8bd01d0de3044689707214cd706b9822fc6c8db17a5386b8db3342647489f1162345a8dd1be2f4a1)
cert_46_18)

set_option maxHeartbeats 8000000 in
private theorem cert_46_20 : ClosedState 45 238 (0x200000000000000000200000000000, 0x10000000000000000004302ae008000030000000000000000) :=
(br 89
(k 7 21 0x6a8df1d236c488d70d517639c6d93a1aa4488d0d52143544e8b71b61fc5f92a1be114328852c45e86f8d51ae6083a49b11a2c4448d517e36c2285b8fe66826c468c91262ec588469ae1143647f1b62f46f1be4f81a46a96e1144f86b956334468990cd2c45e942126214548911b239c5d8df11a2c44c8db17a53824c649aa39c5f8db14e2f4b50cd16e29c4e8b517a6e86d85f8f237c228930d71b6668b50df1aa2dca117a374a5)
cert_46_19)

set_option maxHeartbeats 8000000 in
private theorem cert_46_21 : ClosedState 45 238 (0x200000000000000000200000000000, 0x10000000000000000004302aa008000030000000000000000) :=
(br 98
(k 7 18 0x8f0a52cc468a71ba1aa37c8719a2f4354649d21d21bc498691ba21c234539362f46495614e3745988d17a3246f92a08910e2a4d51be4b85388712a2946a8df30414a3545d9b20c6428931be5b84e88d093294738c1156354649ae14e2ac5b8d70ee22c35c6493a5a81c88b0d624c448a90d23446e8468d91ba558bd2841ba3a46696635cb1)
cert_46_20)

set_option maxHeartbeats 8000000 in
private theorem cert_46_22 : ClosedState 45 238 (0x200000000000000000200000000000, 0x10000000000000000004302a2008000030000000000000000) :=
(br 99
(k 7 19 0x6b8a11aa2945c8b70bb23c35c748d51ec3246b0b724c39c2e89316e2946a8d71724d837cc917236c6a8e916e4f8448d51d26285f9ba1aa314a70e70f624cb10d716239c428951d22fc649662f41aa35c6e8c516a5085a89f14e2246d8dd172498e70933245e8568b90d21f4528e71aa6882cc498c916a738e914e2fc5e9621b48b)
cert_46_21)

set_option maxHeartbeats 8000000 in
private theorem cert_46_23 : ClosedState 45 238 (0x200000000000000000200000000000, 0x10000000000000000004302a2008000010000000000000000) :=
(br 65
(k 7 18 0x1b236cbf13625c4589f0ad324374d51ae09d35c6e8db2d43746d94e1763246a89313e3345a9661166f836c990be3345386d8d121c6b86d8bf22c6f858966738bd0d71a23244984b12e2cc5a8d91623745e8e93142b44d8370a61dc6f8a70bd1ce3a46a86d22cc7)
cert_46_22)

set_option maxHeartbeats 8000000 in
private theorem cert_46_24 : ClosedState 45 238 (0x200000000000000000200000000000, 0x10000000000000000004302a2008000000000000000000000) :=
(br 64
(k 8 26 0x4f89511a2646a8bf1926c85f8bb14220c598d70fa1aa4589911a2949d06a96e2ec568cd1923f83a4b71921f44d85324c3548908d1aa22c418930bb1fc4b8651360de114298b314220c548971dc4498a13e2a45f8771421ae24c348c912e628892ac3244c88b16e6383344a8ab15220c4d89112e628d518e2fc448d937417e748ad13e31c4286f2c431c448a912631413a6b9562c45996a0d51ae4284f8c91aa498b130431c5a8771aa2146c9a2106264448951922b4378ab1ba3443746498e2c42c4648588dd1aa189163a4429be0ab304568d51922dc2dcc71622cc2d46a9be738bd)
cert_46_23)

set_option maxHeartbeats 8000000 in
private theorem cert_46_25 : ClosedState 45 238 (0x100000000000000000200000000000, 0x100000000000000000060689b02c180060000000000000000) :=
(br 67
(k 6 14 0x1b234c6682340d23c7096e19a2e45d9ce1ce264234b70e72e439c668be3b8b10d919a4b8498971622a47397e0992ec708b519a2fc689aa38c18a5586c8d52d42dcd11723343349308d28ce5)
(k 8 22 0x4e86f17e17e4784b8bf394718738d11563545f8e10f45e8c50b71b22f4658e50730ee6a83b97223c28c498da11e3545c86717e14c7b0394bf24c738cb0ee3645e86e38c790102244793346c8952ac728558f60bd0fa3c85593a3947f0e517e5182dc708910fe1e8d125c2dc718e11ce4787296234c498be172384588991262f4314728bf1322f45f02f8cd2dc708bd25c19a2745f1ca34cab1c617e39c708e318a152558bd3549b0970e31aa16e528b123c14c588e11c63d8658b11324d85b8b11ce38c4a8be122384718e71fc5e8384b71ce34cc50d311e314718bd1aa5196a1a63343d8d91c232c2dc9b0d31b21b26589b13a2c4ab08f1b22446989b1dc32c5a87b1fc5e8e30e314a244588bd0ee364519ca468708e70d925c5c8bd1c6172728cd1aa12e2e4718e51aa3345e956458738e312e39439cb117a1522f4cd0bd2fc89))

set_option maxHeartbeats 8000000 in
private theorem cert_46_26 : ClosedState 45 238 (0x100000000000000000200000000000, 0x100000000000000000060689b02c180020000000000000000) :=
(br 66
(k 5 11 0x34ce70d31265f85d8fe25c5886996a38c19a5f8b91762646888d3945e8cb)
cert_46_25)

set_option maxHeartbeats 8000000 in
private theorem cert_46_27 : ClosedState 45 238 (0x100000000000000000200000000000, 0x100000000000000000060689b02c100020000000000000000) :=
(br 79
(k 7 17 0x39c811c234ccb1361ce314448bb0bb3348f02eca52dc4c8ee3941cc728c50d321c4d8e12fc23c4b8d11963144483b15c2fc148870f22d4468e11a65184b8bf1ce5887289714a28c588b52e43346288b1122144b8911462745d86697e3945c9560bf2ec4b8e11ce334448b918a6a8bd)
cert_46_26)

set_option maxHeartbeats 8000000 in
private theorem cert_46_28 : ClosedState 45 238 (0x100000000000000000200000000000, 0x100000000000000000060689b02c000020000000000000000) :=
(br 80
(k 6 18 0x19a478e50e52fc34c5c9620e52fc588911b21ac4687d1163845c8b50d112a2445d96e5281b25296e2345c85c99a3849f1c61ca6a8bd)
cert_46_27)

set_option maxHeartbeats 8000000 in
private theorem cert_46_29 : ClosedState 45 238 (0x100000000000000000200000000000, 0x100000000000000000060689b028000020000000000000000) :=
(br 86
(k 5 10 0x34c728e71c61ca2343b8971ce558b117a06a976408bd1c65f89f)
cert_46_28)

set_option maxHeartbeats 8000000 in
private theorem cert_46_30 : ClosedState 45 238 (0x100000000000000000200000000000, 0x1000000000000000000606899028000020000000000000000) :=
(br 97
(k 6 14 0x156728b71ce2a432c708e71aa5f8bb1b20851b2204e512e1b2344518ab17c5b8e71f42045b8e72345e8378b71c23445e8458bb17a528cb27c2fc718bd284394ad)
cert_46_29)

set_option maxHeartbeats 8000000 in
private theorem cert_46_31 : ClosedState 45 238 (0x100000000000000000200000000000, 0x1000000000000000000606891028000020000000000000000) :=
(br 99
(k 7 22 0xea2dc698558bf10217e5889712a3946c8cd21c2fc628e62b45c85689d12e2e4e30b71561cc2ac8b0fe24c2e49f1462b4728d32342ac5c89d05c91a5887d17e17e568e31dc19a468d30fe0a42c4931162dc8f1aa1b2394668bf1c62b46a94213a0c4278d30de2b44f88f0e31f4508d52d41766a8b712a618e1)
cert_46_30)

set_option maxHeartbeats 8000000 in
private theorem cert_46_32 : ClosedState 45 238 (0x100000000000000000200000000000, 0x1000000000000000000606891028000000000000000000000) :=
(br 65
(k 7 21 0x4b8c72dc6a8a1152668d303d8d11f44d8d519a2f8638cd1722782c40d18e2a45c89d19a35431ce523c25c638e5136354668fe1ca33416a528991ca5b89b1963549f0658891365a8a5314334e1085126162658448d526cbf0cb1361fc508e11a2354e3087146294548c51722fc719ce09931c668e316a394548e10e53444d95a0a91a25f8d50fa2446386596a28421c738bf152568508cb1c23446a93e618bd)
cert_46_31)

set_option maxHeartbeats 8000000 in
private theorem cert_46_33 : ClosedState 45 238 (0x100000000000000000200000000000, 0x1000000000000000000606891020000000000000000000000) :=
(br 87
(k 8 27 0xbe14c8f0da30c698e70cb0669a6314d5254418bf1c238c3344988d1c238ca911619a3845d8951c64489106399a2dc2f88b0ee3947088926434c9d05b98a2a44c893156394718629aa4d8bd03540d2ec4888b1c239c3d8e317a31cad0991962247189115224c7085d95a2745e92e18634c2247198e2745b8e128431c36822cc512a134890f63844e8bd1ce25c719620e52c4718c31c222c34c728c332c34c9b12e18e274729321ca6a8bd2d4354448c519a2344d831cc532c26c728911125584e96218e568bd27c3845886d1023944a8729362d4618bd1ce1562249f1c6354a3)
cert_46_32)

set_option maxHeartbeats 8000000 in
private theorem cert_46_34 : ClosedState 45 238 (0x100000000000000000200000000000, 0x1000000000000000000606891000000000000000000000000) :=
(br 89
(k 7 28 0x19c258890ee27c278850531fc658ad1c6354308b917622c334408891162543f8b115a1aa4f8c51c64d8830e50ae1b44c8b115a38c5c91a0da2c45f92e39c334c70d918e39c62891196294b50ad14a3545f8e318a364c30c70aa2943f88b1223344689513a2c45b94219a27c5287916a39c718d528c31c388911422ec7286388130c6586593219a4b8314cd1ca4f86a946578e1)
cert_46_33)

set_option maxHeartbeats 8000000 in
private theorem cert_46_35 : ClosedState 45 238 (0x80000000000000000200000000000, 0x1000000000000000000700fc5003880000000000000000000) :=
(br 65
(k 6 19 0xdb0db1fc479721ca5687105f1e41962f89b1464488b10238c5f8c71ba172578718bf1862646d9921ca31c6489b10e1f47096214625c4986316e2046f86495a1c2578728bb0c61f470962598bd)
(k 8 23 0x7299636c990658db2e4c30e51be2ec5f8ea1ba0dd3946f9663845f8f618636c9306e9ca408e318e16a36c718c728c3946e8db0cb1f430c811c631c7094a2f436c5c8c31461d43f89312e294718bd18e568498db15a38c5c8bd18e4786f8e51b61c2528ad11e2046e8e318e2f48d0c70c72cc6e89b1c63845e962032c7528c5f8c73945a8728c724c5e86596236cc9032cc91c22fc3a8dd394498c31c61223247f0c72741ca598791be1d4578631c238cb10e3294394db17a4583945c99638c38c498df13618c3e8dd1c2638728df0e131c4d8e32cc394578931c2374bb13a1ca26c528e316a37c5c8bb28c1762e4e51ba324db0598e13945d8dd30c5e9120811ca658991c215a394658e332431c5187f13a38c6f89322c31c6497e19637c4c8e3176618528c936c5e90e18638c568638f21c43848904e9ca37c719722442fcdb0729462b43e8bf1b6648648b51163847196232c85))

set_option maxHeartbeats 8000000 in
private theorem cert_46_36 : ClosedState 45 238 (0x80000000000000000200000000000, 0x1000000000000000000700fc5003800000000000000000000) :=
(br 79
(k 4 8 0xdb0c732c31ca316638431cc90e11925f8bd)
cert_46_35)

set_option maxHeartbeats 8000000 in
private theorem cert_46_37 : ClosedState 45 238 (0x80000000000000000200000000000, 0x1000000000000000000700fc5003000000000000000000000) :=
(br 83
(k 5 12 0x394cb1be2b45b8b91662c45e823c578b117a1ece53242e45e8b11924f8e3)
cert_46_36)

set_option maxHeartbeats 8000000 in
private theorem cert_46_38 : ClosedState 45 238 (0x80000000000000000200000000000, 0x1000000000000000000700fc5002000000000000000000000) :=
(br 84
(k 3 5 0x578db1862f4df)
cert_46_37)

set_option maxHeartbeats 8000000 in
private theorem cert_46_39 : ClosedState 45 238 (0x80000000000000000200000000000, 0x1000000000000000000700fc4002000000000000000000000) :=
(br 96
(k 8 20 0xfe1865384e8f623c38c870cb20c3943f8bf13a2049305392a21c478dd1224b8c70bf1c66483e8384c72743846d11e5186489718e30c4995a0751967188f17e29c2785188f17e6387092619629c9d29414e374648fe14e31c618a318c5b87191e3848b17a0ea3245f86f1ba1644788713224c2745f94a2f4a90638ad38c6e8a3102384648324931c6548b916e1ba324971325782a4cb12e2bc498e518e1c4708b717a16e4e86593258831ccb1921b4398851ca29c1d48714a2dc384548e528c5e8af1724f8df)
cert_46_38)

set_option maxHeartbeats 8000000 in
private theorem cert_46_40 : ClosedState 45 238 (0x80000000000000000200000000000, 0x1000000000000000000700fc0002000000000000000000000) :=
(br 98
(k 7 20 0xe22d4648db06d9be31cb30df17e4f8bd1520db37c9309f0fa21c498599363845e8e32c437caf0549be13c3f8bf0f62ec1e86d0de2245789d17a48831c708c31626591a1be1fc708e31865286f8cb0af13638c6392e478a70a90bf2743886394a24c2fcaf1be29cc1)
cert_46_39)

set_option maxHeartbeats 8000000 in
private theorem cert_46_41 : ClosedState 45 238 (0x80000000000000000200000000000, 0x1000000000000000000700fc0000000000000000000000000) :=
(br 85
(k 7 16 0x18e30c37c3589930449836ccb22432ca90391122b45a91e1b637437c638dd32cb117a0b1224498c31b62a44c8bb17a628394cb17a31c619360892d42a893162314638b717a598608bb1ba37c4a8b511e2bc6d8e513616a598bd27c18a728b71be2fc5e8bb186538e3)
cert_46_40)

set_option maxHeartbeats 8000000 in
private theorem cert_46_42 : ClosedState 45 238 (0x80000000000000000200000000000, 0x1000000000000000000700f80000000000000000000000000) :=
(br 102
(k 7 21 0x608b706588d29c408dd16226c5c9ca37c638608c90cb29c398df27c5e8bb07912a30c4c8bb2ac3043049f18e5785d8bd28c32c4c88f17226c648b118e136578a32b432c468c30c219230c469261444c881162244558df17a548264c11962245d8c30c308f2aca918e628e3)
cert_46_41)

set_option maxHeartbeats 8000000 in
private theorem cert_46_43 : ClosedState 45 238 (0x80000000000000000200000000000, 0x1000000000000000000700f00000000000000000000000000) :=
(br 103
(k 6 18 0x2343f89714e24c3886693632c184718b528c32c719560b52b46587114e314558648fe196458728b125c5e91e2ec528c31c237c37c668bb1962944785393e19a27c9717a24c1766f96a274b9)
cert_46_42)

set_option maxHeartbeats 8000000 in
private theorem cert_46_44 : ClosedState 45 238 (0x80000000000000000200000000000, 0x1000000000000000000700e00000000000000000000000000) :=
(br 104
(k 7 18 0x31c7299618e5b85c98216e2f4648b528c16e7287098e3147b0e516a2dc3a8b117a3247091609f1122e4729821ca31c31887052324a316a1725b92614623c398e517a374679220b73948d03a9361f44385918a224608c708d28c3b89117a6685c87918a24c2448f0c128c5e8cf29c28c498a718a334708b52a41165f8c70ee334468b512219a2245a9361122a4628dd16a2342e93e23c18e659622f424c4494e558db)
cert_46_43)

set_option maxHeartbeats 8000000 in
private theorem cert_46_45 : ClosedState 45 238 (0x40000000000000000200000000000, 0x10000000000000000007841fc02a080000000000000000000) :=
(br 83
(k 6 13 0x5f90a17e5088702dce11c66a92628c4d8b11b235c1b24e8a513236c719862f40fa2fce31b235c5688f17a37cc1)
(k 8 25 0xb91862c4568bd0a10a11322344a8b11fc3647b17a5b86c8bd1724785c836471972384b71be30c830619b22845e9160ad1c66a8c111a1c6384c31b61866b88f0b737c5e9260e324c6b8c30d527430c7b0ee2f4528126708d7354608e314a2c4a12fc0ad17c3a8d516e4985687111a2dca117a1425f97617223c3f8364348c12dcbf1ae1c20e1354bf0bf30c5d8d724c5e8498b717e6f8608bf17a35cb126c36c498b717226416e6c93614a7182fcd91dc2943d88910636c468991c21dc9d0db1c637c5d9421ae38c6f9621ae1ec458c314a3647195a2f46a9461aa30c5088d1ae23c1aa499762942dc508b928c29430cb91421aa3f8df16a4d871836ca516e30c8d17217430c6d8fe23c568df3041826b9622f4870224e130c384388631021ec498e31be1bc4889516236c3f88b35c2b44489313a1fc518991624186b91a2841ae21cc31b66086b8df26c142708a51865f85d88913236c719aa2f485))

set_option maxHeartbeats 8000000 in
private theorem cert_46_46 : ClosedState 45 238 (0x40000000000000000200000000000, 0x10000000000000000007841fc00a080000000000000000000) :=
(br 89
(k 6 20 0x2e8bf1be1b224cb10b122c4488f0bf2142444b8d91ae4a8708d92b415a619321b635c9d0b723437c5688d1b65a85f8e12ec16e30cc11322345d8b51ae37c589362f42146c8bd17e528428bd28c2945a8e11762f4a7)
cert_46_45)

set_option maxHeartbeats 8000000 in
private theorem cert_46_47 : ClosedState 45 238 (0x40000000000000000200000000000, 0x10000000000000000007841fc00a000000000000000000000) :=
(br 79
(k 7 19 0x364498870f6304ad0db1c22b4d709916a218df10a0d90d6618e116a3546f94a1ae1ae529361b62dc7088111237c304ad07a5086a8891161946b8c313a2943546086f1161ec52889284bf0c11aa2845a8790d92fc6f94e1b62e4328d71be2b45a86b93621430ca50d729cb30a70f221c1a88f1663845f97617e36c4786508637c6b8bb1662144c8b91aa518bd)
cert_46_46)

set_option maxHeartbeats 8000000 in
private theorem cert_46_48 : ClosedState 45 238 (0x40000000000000000200000000000, 0x10000000000000000007841f400a000000000000000000000) :=
(br 99
(k 6 21 0x569863545e8a517628c448bf14e1724583548317e4d8b70e209f2e4568d526415a24ce31aa2dc5e9421ae5886d92a17e59835ce317a2c45d8b3186468e1)
cert_46_47)

set_option maxHeartbeats 8000000 in
private theorem cert_46_49 : ClosedState 45 238 (0x40000000000000000200000000000, 0x10000000000000000007801f400a000000000000000000000) :=
(br 110
(k 6 20 0xc117238c931b227c508a50c72645e85b93a17a31c8d0b918e27c719361722dc5f9061ae2944f89917a31c810db17a2fc7190a09317e608d714a2646389f1c636c5e96613e2946c8e32545a8df)
cert_46_48)

set_option maxHeartbeats 8000000 in
private theorem cert_46_50 : ClosedState 45 238 (0x40000000000000000200000000000, 0x10000000000000000007801f4008000000000000000000000) :=
(br 85
(k 7 18 0x5b8718bb1ae1e46d92616e29c458b10fe5085a8ee2cc6e8d90b714235c6a97e1ae354364a726c2fc6d88f172204528ad14e17e598b11be6086f8c130c37c5b8c10fa1ae618d528c3644286d8df176374a127c234588db14e28c598b713630cc7)
cert_46_49)

set_option maxHeartbeats 8000000 in
private theorem cert_46_51 : ClosedState 45 238 (0x40000000000000000200000000000, 0x10000000000000000007801f4000000000000000000000000) :=
(br 87
(k 7 21 0xdb0d72c440889106384488b50951b6618618b72642ec6189911e2d47094a15a37c6b8b116a538708d71b6598bf17a1b66e86f8d726c2dc5c8384c717e38c5b8b31861e8bd28c2ec6186b966186518dd17a4f816a4087514a35c498bd38c388993540b71be5c9aa31c31c9b13e3745f8a517630cab)
cert_46_50)

set_option maxHeartbeats 8000000 in
private theorem cert_46_52 : ClosedState 45 238 (0x40000000000000000200000000000, 0x10000000000000000007801e4000000000000000000000000) :=
(br 100
(k 7 21 0xdd17e2742fca10fa1c23746f0b90fa3546e8ee1864385c8bf12a1743e91638c3748d0dd11a3047191e12a1c4498751c62ec4689d25c5e85088b1be174428dd1aa2f45d93e182244378e11321d4468bd11e0f66a85d90e37c2246189d17a4f94e05097e38c6194e28c478951762e46e88b2ac234718a72c41862fc6e98228c4f8ab17a5984f88b15625c5889912a2ccb50a31ba30c5985e93e2acaf)
cert_46_51)

set_option maxHeartbeats 8000000 in
private theorem cert_46_53 : ClosedState 45 238 (0x40000000000000000200000000000, 0x10000000000000000007801a4000000000000000000000000) :=
(br 102
(k 7 18 0x5088d12a708db1723740c13846197e2c45e8c717236c6e92611a6b82fc6196e2c4304a70449261dc578951ec30c648fa2345296609714a708bd1662e46b9361822dc408a11722644d8bd1aa4f8234db1ae29c6489b1862c4ab0af10a31c508531022c44c8b90c32ac498b31ae568e3)
cert_46_52)

set_option maxHeartbeats 8000000 in
private theorem cert_46_54 : ClosedState 45 238 (0x40000000000000000200000000000, 0x10000000000000000007801a0000000000000000000000000) :=
(br 98
(k 7 23 0x6c9022ecc315621c4d8bd14231c2f4dd1b63347096e1b21b65084d95629c709821b22145a8870c329c4d8c70b7284668ab17a3749f0ab112384719620e12dc0a126c6c96e608dd1b6186468b117a488c90bf19230c558618ba2c46d8e10e11b62ac6488707e1b2384c3274478bd0e10de31c5e93e5185e87b16236c6e9be16e30c708a319a29caf)
cert_46_53)

set_option maxHeartbeats 8000000 in
private theorem cert_46_55 : ClosedState 45 238 (0x20000000000000000200000000000, 0x10000000000000000007c20bf000000040000000000000000) :=
(br 104
(k 7 15 0x5085a8b124c4c85a95a1be364528dd172488354ab1ae4589d0b11162748f1c208d14a5b8dd10e1fc4589d1724d84187f0df11e2acb50df2b44e8791225781cc6b92628437caf29c2dc5289915619c488ad13a15a538e11aa518bd)
(k 8 25 0x364438498d92dc224508871722782dcd90d324c588b317c0b70acdf132254364508dd1bc16e6989e0b73645f14a22c2846e9663b84d88b09b20c7d0d92740b91ba5d88b0d62cc509aa2345a8791222c47095e0d32dc5986e8f624c24c5784f1162746f9062c48f0374b514a2744896e37cbf0af1421b23d8930b70fa2848717e3f8bd06c92a2e46982e4b72c437ca117a6b837cbf1762e42e4d725c1762fcd91ba16e14a708d70de2c4d307097e2dc9317a354a30a115e16e354931ba2e437c6e8b920c3a86c9621aa5285b89913a2946f97e1662ec508b935ca702ecdf3542345a9a62cc588791ae2fc354a317a5582fc548951c217e5388b3646f87b11a2e46b86a8e11021ec468d72cc354a11461b25282ecd91aa5586b9622f4ad))

set_option maxHeartbeats 8000000 in
private theorem cert_46_56 : ClosedState 45 238 (0x20000000000000000200000000000, 0x10000000000000000007c20bf000000000000000000000000) :=
(br 66
(k 6 16 0x1622d42f8a311e698971aa2ac5d86f8d51426b86b8911c22a4558d516a2ec7f05b87f1422545588f1a2354d31be3e8ad0d5176598bd)
cert_46_55)

set_option maxHeartbeats 8000000 in
private theorem cert_46_57 : ClosedState 45 238 (0x20000000000000000200000000000, 0x10000000000000000007c00bf000000000000000000000000) :=
(br 109
(k 2 3 0x1aa2ecd9)
cert_46_56)

set_option maxHeartbeats 8000000 in
private theorem cert_46_58 : ClosedState 45 238 (0x20000000000000000200000000000, 0x10000000000000000007c00be000000000000000000000000) :=
(br 96
(k 6 19 0x6a9b22142dc288791b63445c92626c508708651362e46892e1aa538418790ca2a4508d113617e538fe0d11726a8e117e578b311a16e478688a71b2214588872b45e8df)
cert_46_57)

set_option maxHeartbeats 8000000 in
private theorem cert_46_59 : ClosedState 45 238 (0x20000000000000000200000000000, 0x10000000000000000007c003e000000000000000000000000) :=
(br 103
(k 6 20 0x7095e2c45f8509822043848516e17a304568d10d32843548917e51856877162478708d32742dc6e87517a4d86f92e1a6224568df16a2f4930d31062bc5e8d51be458578c116a2f48d0d31aa5585e8d52cc6b8db)
cert_46_58)

set_option maxHeartbeats 8000000 in
private theorem cert_46_60 : ClosedState 45 238 (0x20000000000000000200000000000, 0x10000000000000000007c003c000000000000000000000000) :=
(br 97
(k 6 17 0x2ec5c8dd1221723e8b30d51522bc8317e35c678bd37c1f45e8cf1be36cc109d0fe2f4a514e0b917a374df2ac1e4d1)
cert_46_59)

set_option maxHeartbeats 8000000 in
private theorem cert_46_61 : ClosedState 45 238 (0x20000000000000000200000000000, 0x10000000000000000007c0038000000000000000000000000) :=
(br 98
(k 7 18 0x16e2ac6982dc992d434c5f8dd2ec4185b92a0bb3649710a1c22942acd716e25c6888719e1b45e8d528c34cb10b716a176518b12cc1ae6c91e17e22c2588d13633c6985f89713621c698cf28c2fcb105897e3a88f16617e33c4d8832846a9821b22ec698b110e1f4374a51ae548c3)
cert_46_60)

set_option maxHeartbeats 8000000 in
private theorem cert_46_62 : ClosedState 45 238 (0x20000000000000000200000000000, 0x10000000000000000007c0030000000000000000000000000) :=
(br 99
(k 6 19 0x4d8d316a2b46883a8b91ae37c4488d16a2fc35ca10851ac182508b917e5694a1062b45a8bb2dc2845a99e2f42fc3f8d736c35c608bd1a236cc30c11b635c34c5a94a1062e48d17a578e1)
cert_46_61)

set_option maxHeartbeats 8000000 in
private theorem cert_46_63 : ClosedState 45 238 (0x20000000000000000200000000000, 0x10000000000000000007c0020000000000000000000000000) :=
(br 100
(k 7 18 0x34c6a87d15a3445a817cd323c5f8354a108e2fca70ad1a6638314d918e49831cad23433c628dd0a735433c688d52b4364ab17a4d8970d917e2d4364ad17a34c8b0c71522b43e87510a3542b4a712e2545e8bf3043543786b1563146b87d17e374c30cf1ae234618d116a2ec91)
cert_46_62)

set_option maxHeartbeats 8000000 in
private theorem cert_46_64 : ClosedState 45 238 (0x20000000000000000200000000000, 0x10000000000000000007c0000000000000000000000000000) :=
(br 101
(k 7 17 0x2a45c8c10dd2442e4548c11924586f8c91aa518970a90fa33c6f9361ba2bc5b91a1b24c85c8b72545e82ecbf1722dc3c88d17a33c578a31565685f8c11a22b4468970ad0f2558b91521726f8bd2942f4528d530c304698c317a3746798a14a2dc628831b62ec478d11be2f4c7)
cert_46_63)

set_option maxHeartbeats 8000000 in
private theorem cert_46_65 : ClosedState 45 238 (0x10000000000000000200000000000, 0x10000000000000000007e0007068000000000000000000000) :=
(br 88
(k 6 19 0x6f8bb0cf1725b85b88f1322a46c8bf1be1cc770cf19a1dc5f87315253837c4c8a91a64289321c2e49517a0d333c548d11b236c33c6d94e24c4794a0cf34c3c88b1b22ec5e93e1a66b834cad27436c688cd1a6518dd)
(k 8 24 0x6586a8dd1725b8bf0d537c5e8d703992233c6482ec8517a3648f0bd1b22ec6590e1b24a8679ae09222c5e8d71964695a0cf2b46a89316e214668bd1760c4688d71ba4b82ec6995a254498db1ba2e436cb726411e3246b95a3546e8b916e2f49b06d8bf1a65683b8df1aa548951ae37437c6b96e1be5c8bd2841a65b8791122e434c6b9b216e33c6b8d11365489306999e35c6c89317218c33cb71ba19c2dc6e8d72a4bb17a52834c6c8df0ad33c2f90e2dc1a66a8de19e2a46c92636c3248f0d910a37c7b1761be2546c8bb25c16e568bb1aa5c8698d917236c5d94a1b22ecd70d51be294478971b22e46b9422f46e94e0db1ae6c8d32741a66589308d12a508d50d311e538dd14a12e2fc4088f1aa5b8d90658df2946c8c91a22fc4e8dd2ec5e93e172324688cd1260f25d825cad12a1dca70bb1a25f85c96e1a66e85d8dd27423c4e8a51763745b93e354a3))

set_option maxHeartbeats 8000000 in
private theorem cert_46_66 : ClosedState 45 238 (0x10000000000000000200000000000, 0x10000000000000000007e0007028000000000000000000000) :=
(br 90
(k 6 17 0xd53443d86a94e25435cd91761be354b912e142344698b70d929ca517a0b72945f8df2c42c46c9321a64e8dd0b912a3446986d17a648db)
cert_46_65)

set_option maxHeartbeats 8000000 in
private theorem cert_46_67 : ClosedState 45 238 (0x10000000000000000200000000000, 0x10000000000000000007e0003028000000000000000000000) :=
(br 98
(k 5 16 0x529b233432c5189b1a24b82945d9b24f8bd16e2fc3647b0cb224678659ba2c45a8d5)
cert_46_66)

set_option maxHeartbeats 8000000 in
private theorem cert_46_68 : ClosedState 45 238 (0x10000000000000000200000000000, 0x10000000000000000007e0003020000000000000000000000) :=
(br 87
(k 7 19 0x1762e44483099e1fc458db09711223c498bb0931a24c8b13341966f8d31763348d0d306899a3b8df0cf36c498d70d12c4a50d11ae1fc5d85091a19e36cad27c5e84387f11e2444189311627c4b8b917a6e8698cd1a22f49b13a0db32c6f8bf0cf1061c44888f13a2946995a2e46b8669161be4d8bb17a538294d116e3745c8a717e22c5e8db2d4628688d7116234568dd0d114a658529021be24c9f17e3141b6528dd334a3)
cert_46_67)

set_option maxHeartbeats 8000000 in
private theorem cert_46_69 : ClosedState 45 238 (0x10000000000000000200000000000, 0x10000000000000000007e0003000000000000000000000000) :=
(br 89
(k 7 20 0x3742c43d8d30f2374a51b62f45f86d88f1262f4b706d94a2b46c88d1ba2f45f84f27c17a374a516e2fc9b0df1b65a82dcd31b24a86c8bd25c14a658db1a62c44a8b717e5184e8b50ca2443486f87d2c44a8bb1122f46e86c89513a2d45d8dd17a4f94e0cb364c509f19e1544788115a2f46e8bf32422c4b8b517e2742fc951be1be4f8c505b8f22844f85d0e622c4b8df20cd5)
cert_46_68)

set_option maxHeartbeats 8000000 in
private theorem cert_46_70 : ClosedState 45 238 (0x10000000000000000200000000000, 0x10000000000000000007e0002000000000000000000000000) :=
(br 96
(k 7 19 0x6a99e23c628b31ba16632c7f0ae25c314479ae2e45e86989f0f22e435ca913225c598bd2dc31449895192264668a916612a3546689b1ae4b97e1623345b89317e12e2dc5f8933146a9461b233c498cd1aa19e698b70ee092334cb17a52832ccf1622cc6c8bd2b42dc678730cf24c548b31722b41ec3889315a528bd1ba578df)
cert_46_69)

set_option maxHeartbeats 8000000 in
private theorem cert_46_71 : ClosedState 45 238 (0x10000000000000000200000000000, 0x10000000000000000007e0000000000000000000000000000) :=
(br 97
(k 7 22 0x6687f1223146d8971b23445e85e9721aa5186c93e3242f4628972041ae354d92742b45b8b92ec17a6c8cd2341aa6c8d315a2ec5f8b912a2f46d96a19a2eccf0d512a3345b8bd30429c5b8bf16a314668bd1b6578244d90fa2dc6488d17a33c568bf1b62bcb3)
cert_46_70)

set_option maxHeartbeats 8000000 in
private theorem cert_46_72 : ClosedState 45 238 (0x8000000000000000200000000000, 0x10000000000000000007f000005d000000000000000000000) :=
(br 85
(k 7 18 0xb719e204498d5176196698c71ae17232c408d71ba1d4d10d31ae354a30b91762cc6591219a3645988f1122e46a86a986508bd0cd0d5284659b60b33546e8410ae2fc618bb0a717e689321962442a8d30d329c678d126c1ba2e4a11b21b6374b31961aa518d71a233c9f)
(k 8 21 0x3346d8891022346e8d72cc688c90c511a36c368cf112204688d50b71aa5c9462f45d85988516e2ec6e8d30b73446a8bd24c1b6354a317a4a86a8dd1760bb214b911e18634c5c8d91ba598bd26434c6886a8cf176518970991b25986c96e4d84b8dd1b23546d8698cf11a374b30b335c34cd10cb1b22cc6a8951325c86c8b92dc9f09709728c448cd1ba1ba598db0d323c36cd50c90de2dc6e9722f4a10d512a1aa2549f08318e1cc469b62ec678dd05098a2cc428b734c3745988912233ccb0dd0d922c4a8c71965c8488992fc5e94a1b62ec344d30d118e21ca112625419a354c91b634c598d927c6b86687512a264518cb1666e86d8b917634ca5064972294cf05c8d3234348751422ec528951b63646796e2f4354438a50e63645e8b72fc2fc5d8d3132354648cf26ca7))

set_option maxHeartbeats 8000000 in
private theorem cert_46_73 : ClosedState 45 238 (0x8000000000000000200000000000, 0x10000000000000000007f000001d000000000000000000000) :=
(br 90
(k 4 10 0x16630c448db1726584c8b31b6498599422f467)
cert_46_72)

set_option maxHeartbeats 8000000 in
private theorem cert_46_74 : ClosedState 45 238 (0x8000000000000000200000000000, 0x10000000000000000007f000001c000000000000000000000) :=
(br 84
(k 6 15 0xc519e16a618b90c51666a86a86b11a23c438db1a24f84a9ba3242fc658d11ba3249b09f1763246589b0fa2546d8bf29c30c598bb18a26c374c92846b8bd)
cert_46_73)

set_option maxHeartbeats 8000000 in
private theorem cert_46_75 : ClosedState 45 238 (0x8000000000000000200000000000, 0x10000000000000000007f0000018000000000000000000000) :=
(br 86
(k 6 18 0x678d11022345f8d71a61b6448990d32ec294b90751a6224358991562cc6b93e30c5a83e85f19a20c438c317217230c2f8872344487308b2044d8d332435c6186c93e2dc22cd11a62ec5a9421a2548bd)
cert_46_74)

set_option maxHeartbeats 8000000 in
private theorem cert_46_76 : ClosedState 45 238 (0x8000000000000000200000000000, 0x10000000000000000007f0000010000000000000000000000) :=
(br 87
(k 8 29 0x4987712e34c4584917e2ecc918636c4a86294217e344a911e19e468d71662dc284a50c314222c598bb1062fc4a8a51a66a8688ad1b628c4688912a2d4598a5264132284d50cf1f43a89515a1a25a8d714a2cca708311632c468b5146254548b316e5c8678459a213c448db2ac5e8678ab1521c4599ba0c9142628db1a22e46a86497619235c5c8dd1b6344a919e1ae5593e1022346a8951322ec5686e8b319625c5f89515a548d10d12d43746894e35c344b70d12ac9b)
cert_46_75)

set_option maxHeartbeats 8000000 in
private theorem cert_46_77 : ClosedState 45 238 (0x8000000000000000200000000000, 0x10000000000000000007f0000000000000000000000000000) :=
(br 88
(k 8 24 0xa119a25c478d90a12cc4a8cb0bb1a62cc4a8d91964f85b8db0e61b6508ad12e518638b9192166478648cd25ca70214b93244a8cd21c36c910d911e32c488b30d336cab0db2643444c8b30e634c4a97e2f422c338b31a66281cc8912e29c558bf12a2dc568b326c3145d8bf1b22e4a50b70cb1fc438c51921b44a86c92e224398910d9166538459461a229c5993210e28c4b8952acdd0dd0662cc5b88d1761f4438db17a548508bf13225c4a8ab1ba18a5185b8ab1a223c9b06288a4f83246e88a17c31952172468a50dd29c5e95e146254548689562ec6d8c714a2f4b5)
cert_46_76)

set_option maxHeartbeats 8000000 in
private theorem cert_46_78 : ClosedState 45 238 (0x200000000000, 0x10000000000000000007f0000000000000000000000000000) :=
(br 111
cert_46_77
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem cert_46 : ClosedState 45 238 (0x200000000000, 0x1000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
cert_46_2
(br 112
(k 8 23 0x1661ec3649b0d924c4f86692e19a1ec598b718a5185d8b316e33ca70bd10a3143c8cd1923a46c982176588668730ce2cc4a8d90cf25c5185b8cf29c658b917a3448f0c317612a2dc748bb2cc1e46091e176678bd20c32c5c8cf0b9146254588c91826c8e91a22fc669160ad364668c50c5162608d11923f86c8bd18a2c4688c321c25cdb0748b71326683c8b71522645c98219a2842cce90ce2e48d0a91722ec5f8d126c438a717a274af16a16e6e8d7)
(br 107
(k 7 26 0xcd1a605598e589d236c5b8df0ab1365d8c30df2444a88317a0930fa23c418a717630c5e8dd31c6993a1a22444e8bd2bc2746f8cd17636c6892e1723a45e9661d26483a4d31be4f82bcdf11e2146e8e913a508478ab1a639c6e98a0c71a61f45c9623146d8bd32c324658db13a3a46e8c71a23348b0ab0c723c314810a239c488970e92745c8a118636cb50588a31be2d4c71ce17c488c91721164b85c92618e4786993a28431c69966568cf)
(br 103
(k 8 28 0x15230c649761a631c9b17a274354358b31362dc5e86f0d216a3f87710a5086985b942438748ad13a4483a4439a63645986990a2742cc499764082846e86124c2847f0e23242cc8109d20c34c6c91239c1b25090e3d86c8d31ce28431c7916a142419160e934c638b90bb3645a8e72342dc718851d22ec970568e934c6c86a8e91e46388b0c91ac3646390e0d6284459062f48f0bf17626c408e716a1ba1f47489b1ce458749861c6358d517a518638d30b922c3989b1ce538698d90e92ec2ec810711ce2ec7b0b522c9f05b9b231c718d31925583a4a117a2dc21ca718e2e4358648fe1923c85c8e927c27cd911617a518ab1aa6082fc4b8610e21e4408c11562e4d918639c5d8e31d2658304d33140a13045e9a62ecdb)
(br 101
(k 8 34 0x2e4638d326431c3687d0f2364698e91722d43585721c17e2d4698be38c3a90617e3d85a89d1723f8b717a0e72645f8bd13a2d4ab0339463a43f88317e2f4890b10fa2b46086516e2f49b0c713a364698bb1d22dc558bd23c1c6568b70fa3a43a4b51822e48b0e717226c3e8e90b51ce1cc4e8a30fa558b72346d86d9be16e2b45f8df1ce38c6d85c9822f46892e0e91465c8d30d92ac6f86c8f226c688bb16e156588bf0d32b45e93e0db2ac28c408892344c88313e3a45d8b71a6578264398830fa39c5d8921d43a4af0b922c5f8e316e1b2568bd25412e468254d910238c6f8b72ac5a88307d12e22c289ce2bc5d8bd24413e264d317624434cb511a1a65787192e6282d4d918e344718e73542e44b88116e2f41ec738d52ac34c9f0db10634caf1d21d2469660b537cc3)
(br 99
(k 7 23 0x16e354498b30e626c304830d616e438cd0569b238c8d1762f4364116519262f4b90d11ba2e43446088321c5f8d527438c419861aa1cc619d218221c258e91862f4ab0e710e29c498c31562f4d30d11561d22786d18638c5c8dd0d1172374870d61165f8bd0991722ac7493a34caf07499a374558bb186274568b917a2fc7392a11e1a25f8971be1a4344b90688ce6685c8d329cb10e315a2ec6e8ab0e330c4d8b916237cb5)
(br 97
(k 7 25 0x2b4599162fc669be08e1945e95e1dc4483546f8bd2bc7302bcd53347906a99a5382a4df1fc42820c718bd19a6f8731122bc911761023446a94627437c5b8db11228c408bb1a22748d1ba0bd2046e9a60dd1a22e47510e172598bd27c748698699ba1944089d17221c5e82bcdf1a636ca12d43543e8b31362344e8b90b92845e8a71ce344ab)
cert_46_14)))))))
(br 117
(br 113
(k 8 25 0x6585b9262fc5c8c70b11c2568628ea37c5e8568cf162314648b92d42f4658b91f432c6c8bd0d324c95065962324638e122418a5b8c7112304384bf0ea2c4196568c51f46f8cf17a438658df0b118a2d48b25c22c3c8971522c47089d18234c6f8bd2643044a8b915225c6f8d717a508628c117e37c5886f9263844b8b50bf2745e94a19234cd10d913221c4489514a0cf32cc11721be33c931a25386b8ad07713a5b8c71a21c234c6b8bf162528589be2f43846892e57837c5b96a2e4688c110e2ec6298616e21c2dc8f1861f4488990b72d44b8ad0d719e638bd19637c850c51b22e45a8bf1921ae3246895a2f435c628b92842f4af2ac3145d8d716216e4986b956304b3)
(br 112
(k 8 26 0x2fc334b711a3545e8b31b22e46e8678dd2c433c9105b94e2c45e8d9254334678971be2445d92619e2fc668bd1625085c8bd1be17637c930b133c830679062445e8bf2042545b8931b217e5388312e1066a8911763347f0658d511e6e8cf17619e538a517a4e85b95a1ba1aa5b8df0df1ba4a85b9422c45f85895a2f49f0b719e2fc6f88d17a1022cc5e94a17e4b95e15a2742e8791662fc669860cd2dc24c3b8bd1b25389b12e16e678af1062ec15e609626284289d17a314c90d91aa34c588c31962fc2fc6692a16e33c2fc330bb15a0d84a8961b23d86791230c771ba37c32c6e8d50ce3646691617e33c5d8b11ba4f84e8a52bc254c50bf3245e90e1662545c8c917a16e538b117e37cb5)
(br 105
(k 8 20 0xcf0ea31ca51122e42e4548bf0a518e358990dd1d23f91e3545e820c3a94a17c6d8bd24c1a2638b71ce3045c8991122fc5e95a0af3546788d17a6285f8ab15e264738b915a2f49b0a115a3445f8bd27c17236cc71a2314548ab13e648568bd32c17e608b7196264468d50c52544f8db0b72e4a70b710a1f44089b1ce3a4569ae1ae25462817ce92bc3149315a32c5e85e9320c73a46d8bd284b10db1ce354478671ae2fc3f8bd1122c42c45e93e17a5286e9422bcb3)
(br 103
(k 8 28 0x428e717a0d22f4668b10fa10c378df26c14a4590616e2f45917617a2146f93e1ce2f4668c70fa20c790811062f4930bf08b2944991219a2f4588c10c11e419a2f4c11be4f88929c214498d71be2f4a90e719a6182c4c116e30c418df31417e3445c8d71361ec4190a24c628b117a39c9d0df17a2c46d96a17e29cd906d8971363444f8b11064287d1d214a498c716a1166f8e70b111a39c6f8d912e538318a93148f06091e1164e8cd18a24c418c316a0cd3a45b8c12942dcc717a5085f8691ae0ec4083446b91a39c628b523c6f84f8c71a22fc739365583145887d14a24cc11863a43a8e71be1d24e8749062f437ca72bc1165a8791b216e30c458a716a4e8c10a71ae25c4387918237c738fa2bc2a45b9d22f4cb)
(br 101
(k 8 23 0x4d8b719a378598fa1926f84689b2445a8a717a1ce3243a45a86d17e1d2438e71025885c93e2a4364b30e716e5384a9aa3345e9161762c42b8811923544a8598fa1764c827c58856548548ea1763584c8711ce2a4a717a31c7903e9623545a8a71923641d2588c91aa39c4f86b1b24586e8d51e422c749664482fc5a9b2234738b91762041d2159521ce354b30d510639c5c93e10e07436853176264598a90f62e44789f2c4648bd27416e1f46488d1ae2244c8b10e22d4738bd034ad09f1ba264568c91aa26c2b45890222c354b314e17e638df12e578264549ce09939c6493a26c468af19a35c27ca71662e46e8df17a6085b86515e27c438971aa39c27c549063346f8334b310e2fc7394e2b4c3)
(br 97
(k 8 19 0x5085d8a913e304669aa1aa1f45f8e718a334a50c51ce3749d0bb2343a4468dd15237c6d87f15e274224668d91be36c9f1ce5982946a96639c439260e92fc548749661a2428db1be2ec910d518a374354b311a39c668689821b6294b906e8852cc5f93e3a4830d50c521c738cd06e96e354b3087304344ab0d51762a45c89d17e36c9f1b253836cb70529a23047495e39c498df17e2744f95a14e36c6e89f0990be2848310e3a41d26a8a522c3545395e14a29c851666383649d18e24c418c51be36cb5)
(br 87
(k 8 27 0x478a11266a8bf0fa21cd112a1aa2548b1721d2304b718a0d13248905d9b63244184312a2048d06895a3a45b8c112a354990d118a224468bf1ae4d8224c51b62fc6b8992c45e8458c115a20c4d8b117a3449f0c51aa2f46892e18a36c5f8990ba26c5b8b913e2f4dd08b11a20c6287716e2644484c889344a509d0fe2045f8a11ba294608bd12636c2388913e598374c11aa2345e8db29c1ba354508ad17e2f4738561ba3547386f16e3389b13e2cc688a70753242798e0c5324738b71ba2e46a8bd1ae17e36c568b71722f46a8dd22c5586a9a23a4df)
cert_46_24)))))))
(br 116
(br 110
(k 8 26 0x12633ccd0b71667286712219e2747f1ae32c6c87089519e35c9706d122364658cd22c284658d91162f46b8b11c24f86289d142244658d91ae2fc7091e08d0ee27cb317e25c708d7196428264628850aa1fc648b9166728711963646b8e120c12e598e51ae364658c926c2f4659120b11927288d1c23045e8d71b22fca302dc2b1e4608d91ae5482cc4d9ca264458b912e324248bd1222a46584a9b235cab0cd1c22dc508c11522cc4a86d17a1962c45f8bd264284588bd27c394ab13a5781ae528c13645e8cf15e6186c8e51522e45e96a17a2fc598b118a6d8d5)
(br 109
(k 7 20 0x182284648d907f3543546b94a33c2dc9517a2b45986c8c7172324508bd264294498951462ac648bd1b2468458a92242ec3f8a3172234548bf21413e2bcc11b231c364658fe3244a8d50d5264870c91323645c8b717e418e10d5162234678a11c22fcd30d318e0a92fc6a8a521c488e111a324c5)
(br 107
(k 8 25 0x5a8c327c608569a63443549b0d924c19c6389315a508688d91022fc438b9126354738b720c5e85b8b512e39c4d8d51923045e92a0a115a30cc71a624c6c8b717a4585c8c315a24c5a92203440d2dc6d0f62b46a8bf17215a2d4c70bf2c46486c92e4781821d8b927c438c31361a65b8bd2342c44585f0c91dc4d8bf0851262349f18639c6a94608b1aa3246198e344ab0d516e2045f8c312630431c8d0b52546486395a2ac588e72cc2c40f22e8b911a0da20c911261864b8a312a2d4739b22f45f8ab2942d44d89509f1b44b88305a8971726c8fa22c698e71922f4cb02f8a117e588d50de24c568b719222c608698c218e34c9f17a5782485f1862342948b33c324e3)
(br 103
(k 8 32 0xfa1bc688891ca274608bf26c1024d8832843d8e317a2c417c418bd162518c70739a63946391e08126c5e8d11c4176508bd2dc1ce284688c113a4085d0bb1c43948316e3f87189b0c11f434cb70c72b4688e517a46826cb11a223c728e31aa2dc738bd19a458738589a622c668b927c1622fc6088b34c688e519a2dc3e8668bf1762dca10850e64694a0d5176204d30c11ce2e44f93638c26c8d1162dc5e9260e726c5b8cd17a38c528bf0521f46892e1423044b87717e2dc5286991a2c434c608cd24c5e8e32a42a42a42686f1ce6a88913a234718c10c7106394739621c64b8bd2bc17e5686f12e3443e8e518238c738bd0a91ca5285e91a6183948d0e22e45e8ad1ce31c38c5e99a648728bf1ce3545d8cd0e519a5b8ad18627c719660c9394cb)
(br 100
(k 7 22 0xe51aa314388831861f4b50e716a5182ec688c32d45192e2e418e5a8bb0fa354708c523c4d85d99a2f431c6689b1a25582ace518e30c498e710220c3d89b1762f4af0c71ca1024686391e2e4668bb0578613349b18a384b30cd1c22f46895a1c630c5d89b0d523c568bd0578b931cb31a2384a10c515e274718ab1363443e8cb15a588668e511a26c31c4b95e15a2344d90e384c1)
(br 96
(k 8 23 0x2f4728c50628d11522245889d2fc9b0e70e716222c718a31ca3643d0e526c5f0528a911227c708e32fc7911a1563946c89b0e734c468ee0c52fc6988d1ca38c5e8fe05f98a6686f0fe22c7188d15a2746c8e521c18a438631261c4458e30fe234348b91c263838ce515231c708bd30c3946286893e23461922186294728cd1362f4588d125c39c6987098e2f49506897e31c518c317a508718d918e3844a8e512e30cb309104097e2b4930e328c558870bf10e30c6690627c588718c52a44d89717a1c631c950c512a1b44b966284af)
cert_46_34))))))
(br 115
(br 107
(k 6 16 0x15e19a398bd1c23144e8bb1260f22bc6689717a29c4e8bb20c6186094638c0950ae539822f4719a62cc5a8db)
(br 106
(k 7 28 0x12a5d8db16e244538bd2e4408e113a304304698db20c2fc6086f93e2f49906f9723145e9121a62dc6086094e498698c121c274699161825785e8c515e478698db0f2254578bd1163844e9660db37c5d92e1a61be34c1b976112304708a71964a873122176314871ba548608c51661a64489b19610e548bd19e558558bb0f22644088919e2f4cd0b31322a45e8db1c25686989f10a2246289119a6483a8ab16e164d1)
(br 105
(k 8 25 0x36c9915632c678bd1a21b61fc248df11233c638cd17a4784c8db176344930c91b65a85e8b91a25285a8890ea2645c8db08f2346f8cf1862f4a309519a2ec5a8991b63245e8cf27c3045c8630ee24c558cf17633437c8d13e26427cb50e33246d8c321c2d46484793e264558951b630c6590a0c732c5189519e24c6f8bd26c26c6589519230c668bd22c15c558db1763443c83a90a234658254c116e20c5d8e30f22245c94a22c4d8718c128c578cf1be538468c908d38c6d8469262ec192608cb0662e4458bb1b624c2888d29c618bd15e54828c4599229c4a86315618217c5791e32c10231ccf12a2945588b26c498b513214e264658812a45e95a1162ec6584690227c678448cb2b428c9b1be15a36cab17a598e5)
cert_46_44)))
(br 114
(br 104
(k 8 24 0x16e1c24f8d70df1aa2dca118232c2dc5d8af17231c7093616e1c24d8c11961021f470942354a30b71ae284678cb1aa43832cc11923545088929c28c658a11aa2043f93a14e3545085c93a176274992b41aa37c618be1d45b89b18e35c5086a9821aa568a724c1063346b9822842f8df1923544e8890f63841aa0695e33c9106b89f19e2f8b723c19e35c9b12632c6489d17629c4c8df11e384384892342e44c88d1921c2508708bb1ae5787f0b718e2846488d24c6682dccf19a4d8708c913633c9d2c420c318659122442dc468b113e4989b2d4083214658a330c6b86b95e2c42bc9116a31c508d51c2528568b91ae1ae5286b9621ae508c51326c86f8c70b116a304539363245289d0ee364dd06397235c6786a8ad1ae508a70a711e294578c72c44686796a1ae708264a518e33cc30990c61f4708a115e2d4539923348b)
(br 103
(k 7 26 0x9d32c568db1822c4648c51ba2dc6687d0c528c304850b527c214589360c12146c87d1762b4618b51663248d0d918a3748905f9b23246089b1ae4982f8b719a3746486496a26c5890e182136518d910e2d43247d1b62b4a11be0c1214658a129436c5886d84d8b70f4a31261922c48916630caf0d71b22b45d8cb35436c528c513635c6a8cb1261b2598cd1be30c8b)
(br 101
(k 8 23 0xe30569b238c971761b238ca711e1aa518bf14a2f42fc5a8d716e4a830ce316e2fc578db1ae3544a9560a5364b30558c317e6c8bd18a1c49b18e3341aa2b46d8e30ac518b30b52245e8bb18e3c84a8a316629c6287b0ca1c4568ab11220c3c88d14a36c9d0b51aa36c2b46f89d1aa36c830fa1bc3c86d89d0be1bc8d0c31565f81aa308b50fa2ac3a8db1660695e18638c9b0b30f625c6a86911e1ac528771b61d43c8e33341a46c8891b6628bd244097034ad0fa2544d8c50f2334378d90db2d45d8bd16e4c83344d8a7132244409862ac3e8c512a37c718bf0c30c623c6f8990fa2fc5594a2f4c10a71861ec5f8af0e6354608bd12a2cc23c5f8af2ac4c82f875274c9)
cert_46_54)))
(br 113
cert_46_64
(br 112
cert_46_71
cert_46_78)))))))

end Case45

namespace Case46
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 46 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 46 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 46 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 46 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 46 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem cert_47_0 : ClosedState 46 238 (0x400000000000000000400000000000, 0x8000000000000000000514a912400000c000000000000000) :=
(br 98
(k 6 12 0x1be5a837c8722c34c6e8d72a44286f92e1265d85d8d31c66685b8bb1ba468548b10ea254468791322ac6b86b912518e7)
(k 8 23 0x468bf1ce36c688698ab1262ec3244b11626c488db1a21b62eccd18636810e668d33a434c5584b2447b0a10e22ac738274c92dc1cc749222343a4b50c92fc6d92e0c31b61d22c8930da29c6899a1b66f8d32246e85b8748df2ac3584c9161be4887b0b525c37caf06e9925d8db1a24f837c790df22437c910b717a1ec5d90a17a4c8db1a27181562d4a137c748749221a61ec4989f14e2fc618dd2243a4991b634437c648bf16a194438af1a21340ac498bf224cd1c639c8106d8cd1c62dc910dd17a3c84e91227c1a66e88919a39c5b8db26436cab1760890da21c238bd1c6669a25182ec648c31c66f8668df1221864e96e3a424c5e8d11ce4f8668651122843486993a4c85a8971a62645589113638ca31ba5885d8db1a21a64e8b11861a62047b0d338c324498d31c62d4970cd17e30c408751c634c4a8d1122448dd0d327c334498df11230c4a8bf1763445b94635ca9))

set_option maxHeartbeats 8000000 in
private theorem cert_47_1 : ClosedState 46 238 (0x400000000000000000400000000000, 0x8000000000000000000514a9124000004000000000000000) :=
(br 63
(k 6 15 0x16a314738d10a918a35c738b51a21b6668c31b434c7b0bb1a62f4628e725c334af0cd0ab37c4c8c322417a6f8d31a2718c9)
cert_47_0)

set_option maxHeartbeats 8000000 in
private theorem cert_47_2 : ClosedState 46 238 (0x400000000000000000400000000000, 0x8000000000000000000514a9124000000000000000000000) :=
(br 62
(k 7 18 0x1a61762dc37ca117e36c7492e30c1d2698df0bf32437c6e962288d106d96e37c748a3334334498db16e1b634c791860d62ac4912228c37c5b8912c42dc619523742acc517e344154248670f22446e84339c890519a617e6f8bd1a236ce3)
cert_47_1)

set_option maxHeartbeats 8000000 in
private theorem cert_47_3 : ClosedState 46 238 (0x400000000000000000400000000000, 0x8000000000000000000514a9120000000000000000000000) :=
(br 86
(k 4 12 0x1521a45f8bb1623a4374a11320a930c8916a314d3)
cert_47_2)

set_option maxHeartbeats 8000000 in
private theorem cert_47_4 : ClosedState 46 238 (0x400000000000000000400000000000, 0x8000000000000000000514a9020000000000000000000000) :=
(br 92
(k 6 16 0xaf0e6324df0bd1ce1a2244af162518ab0f60b11322f4cd24c3347196a0af3349b0559be508669d20228d6244df1d235c6895236c568dd)
cert_47_3)

set_option maxHeartbeats 8000000 in
private theorem cert_47_5 : ClosedState 46 238 (0x400000000000000000400000000000, 0x8000000000000000000510a9020000000000000000000000) :=
(br 106
(k 7 18 0x6f84895e16236889114498578cd17e22c588e311215e2244b8931c6508f20af1143c8931ce27c458951b62c48506f88a1e44989115636c5b8b11ce4e85c8ab0e21c6508b117e36cb518a0de24c1ac4d895172578314df27c5b9522b46e8d1)
cert_47_4)

set_option maxHeartbeats 8000000 in
private theorem cert_47_6 : ClosedState 46 238 (0x400000000000000000400000000000, 0x8000000000000000000510a9000000000000000000000000) :=
(br 89
(k 7 20 0xaf3a45d86d8bd2840ce38ccd17a408718e92440ce2bc438933346b8e91c636c6297219a2fc488a31c63146b8bb2a42a45f8811122bc6b8651222f41d2668db2e49d0628b937c9905b85792e354478911762a46b99a648ab15a39c4a8dd)
cert_47_5)

set_option maxHeartbeats 8000000 in
private theorem cert_47_7 : ClosedState 46 238 (0x400000000000000000400000000000, 0x8000000000000000000510a8000000000000000000000000) :=
(br 96
(k 8 27 0x9b2bc558418e91c62bc34c7488e1a6399221ba34c5d83447d2ac3b90214e39c2383186f1f43b90a156468558dd0ab324192578f612e1b4811aa2348904b8a70c22246e9a63a4458d515e2ec10e2291a1763246e8d32aca10450dd25c428a71aa1d25586a91238cb30911ce354648871a64e8738870ee2f4578c911237437464956176458b326410e2284b8871c63c8ab1aa5182849114620c7488d1aa324718e72d42bc3b8d11ce38c6a8558e71e47497210a2341d2159a6354648b327c1543487d1722ac688d513e3a46e8a316662817a5590e1423b8a3116112344990a31564b89f1c66d83f8bd0d325c6a8770649422e43a8e31a22ec3b95e28c1e49f2a41ce29cd31c63247486e8e32cc34c719522744f8b91a22ec6d95a09b34c5d8e31ce1b639c628b51464b86f0d31fc3149f0d329c4e87395a1c629c991ba588df)
cert_47_6)

set_option maxHeartbeats 8000000 in
private theorem cert_47_8 : ClosedState 46 238 (0x400000000000000000400000000000, 0x8000000000000000000510a0000000000000000000000000) :=
(br 99
(k 7 20 0x873445488d12a35c6e8374a91c62f4b71be1a256838c468dd186338688bd274374af1ae4882ec4899a7487488717a1c44d8a92d42fc2b4e316637c668e922c19a2bc719a22ec3445a8dd1944188d1be3a49903889b224458e31326981ece91a22444189b15a6a8334538d130c5d8b517a354748bf1a65886e8718d30a22745a8af2f453889136234598990d637c688d51623a4c1)
cert_47_7)

set_option maxHeartbeats 8000000 in
private theorem cert_47_9 : ClosedState 46 238 (0x200000000000000000400000000000, 0x8000000000000000004302af11d00001c000000000000000) :=
(br 65
(k 6 12 0x2f4598d71921be4a82f4a31aa6c86a8d111e3246b8df2ec12a598bf1ae3584f8bf14a12c5e8ea1662f4dd02fcd116a4e88b1362f4e90bb0c2364748d719a2d493)
(k 8 22 0x2dc6f8950d90bb11a598ee1a2324298e916a2cc5e90e1921ac308890ea364748bd19a4585a8b31be3247385f8e73448f0b31ae1ae5b8bd24c17e254b71a239c4786691a37c39c4996a2f4ab0b71be1426888b1262ec37ca50d12345e8f20db19a23cb71d21ae558bd17e3d85d8df19a1e4364890d724c5e92e0c91b6344e70b724c324bb17a4d8344a516a2846b8b31b62f424c6d88f0b73648b0b31762dc6b8db1e43446d86f11a6694616613a37c95066966364890951b24685a8b719a4584e8d90de22c5a8911123a46b8b724c16e598e71a25285b8cd1764b84b8e71ae37c5d8b71164d9aa01140d354b71be12a39cb515622c4d8bf1b632439cd109112a35c6d8d91aa5183a4d11923644597a4f823c7116624c4689b1a237c6a8b737436c6c8374b31ae2946a8d91ac4986d12a1aa374d10e91ba36cbd0db2d485))

set_option maxHeartbeats 8000000 in
private theorem cert_47_10 : ClosedState 46 238 (0x200000000000000000400000000000, 0x8000000000000000004302af11900001c000000000000000) :=
(br 86
(k 5 13 0x5a8db1263545d8d10db1a22ec389321ba39c6891a1764d83446a8bb19c9d0972f46b8688c917a35c9f)
cert_47_9)

set_option maxHeartbeats 8000000 in
private theorem cert_47_11 : ClosedState 46 238 (0x200000000000000000400000000000, 0x8000000000000000004302ab11900001c000000000000000) :=
(br 98
(k 7 17 0x648bd0ab19a39c354bb2741ba2f4b31761d4930831261e46a87516a3348b1420df13a598bb19a3746c8e7294324558d916a374668a525c16e24c7735c2ec258dd0d91ba598d10ee37c95075156324738d11be2ec5083b9ae4781a4b30b3192298971b216e558dd10635c35c9523435c468b311e1ae23c648870f6528ab1a21a2668d528c0ee354479b23a4688e719a35cad)
cert_47_10)

set_option maxHeartbeats 8000000 in
private theorem cert_47_12 : ClosedState 46 238 (0x200000000000000000400000000000, 0x8000000000000000004302ab11900000c000000000000000) :=
(br 64
(k 7 18 0x2ccb71320c912a5b8df1a22d4850610d11344a88912627822c8912a2d44f8db1263282dc951be36c7392211e264358970ea2244989f1ae4d86d8d12b43346497612e3645d8db15a5e823c5693616e39c4d89d1643286f90a1be5e86f92a6283088b1be2d427c9110a2f4689aa19a2dc6a85598a2245e8d93743245e8bf0d91ba1c44510a2346a8d10d91262f46a885314e9)
cert_47_11)

set_option maxHeartbeats 8000000 in
private theorem cert_47_13 : ClosedState 46 238 (0x200000000000000000400000000000, 0x8000000000000000004302ab119000004000000000000000) :=
(br 63
(k 7 16 0xad06b8e715a6c96e3544b8738db0db2dc4388d12e354ab1be19a2fce90d51ae1a22dca512237c4a88911a598598831222544c8d91b62b4748972f41aa5e8b71ae4f823c6a96e19a354b31122b41aa5b95621c5e8598e916e6f89708939cc505e92a1d44686c93217a4086f9665d8c9)
cert_47_12)

set_option maxHeartbeats 8000000 in
private theorem cert_47_14 : ClosedState 46 238 (0x200000000000000000400000000000, 0x8000000000000000004302ab119000000000000000000000) :=
(br 62
(k 7 21 0x39cbd19a688d70598891ae2845e89b19c2f4791161c4d507387928c991b610e23c738d72b4344568c91ce35c6c8db2d43545a8931462346689b0d50fc2785691e0d525c478de19239c7f1ae628468951ae2ec4c8db1926f86b8db1a23546f86d9161ae36c468df1e422cb52942cc668db37411e35c79116314e90689462b46f8e712a3a4bf)
cert_47_13)

set_option maxHeartbeats 8000000 in
private theorem cert_47_15 : ClosedState 46 238 (0x200000000000000000400000000000, 0x8000000000000000004302ab118000000000000000000000) :=
(br 84
(k 6 16 0x1662dc5f9b224c8b0df1ba36c5f8890dd19237ca51aa2341a8f20732fc648599aa166468bb18a4e86e97a11a374598911b62ec628bd2840b722c492b437c648d517a06d9162495a4f8d7)
cert_47_14)

set_option maxHeartbeats 8000000 in
private theorem cert_47_16 : ClosedState 46 238 (0x200000000000000000400000000000, 0x8000000000000000004302ab018000000000000000000000) :=
(br 92
(k 7 19 0x5e8bb16a3346b87391a1ae2d46891e17a3e8688a316a3345e93215a3247f0e93142f4668c525c0d9274558a319a2b4d71923143686d94a1ce4a8668ad24c4c96e1ce2f4558bb37c17627cd719a2f44c8d90d72946f94216e6e8528db16e35ca9)
cert_47_15)

set_option maxHeartbeats 8000000 in
private theorem cert_47_17 : ClosedState 46 238 (0x200000000000000000400000000000, 0x8000000000000000004302aa018000000000000000000000) :=
(br 96
(k 7 20 0x1665085993a35c1564e9021ac18a558b31ae4485f95a18a4a86d8c51ae5188d05e90e35c9b05f9ce2b4648fe05a9a2324bf1ae1bc4689b17a17a598458b53549f0e913e11c6a8d118a3743b8d72a436c6b8c51aa5285597217e35c6d88d0bf1fc39cab0d72a49904f9aa374628cd1ce498df)
cert_47_16)

set_option maxHeartbeats 8000000 in
private theorem cert_47_18 : ClosedState 46 238 (0x200000000000000000400000000000, 0x8000000000000000004302aa010000000000000000000000) :=
(br 87
(k 7 20 0x3045988d1422b4748dd1ae1ce3746b8df2ec047354d111235c6e8a51ac2ec6a86b2042546a8911422b4748dd1ae20c9f0d51121f4478ab1362b4748dd1ae4986f8ea0d515a688d70d12cc648fe1925b86a8d113237c35c749922fc478b314a4e8648a5132194388d50c92cc418e90d10fa25c9b04c9a2324ad1ba5e83a88d1ae2545b8c11ba5c8d9)
cert_47_17)

set_option maxHeartbeats 8000000 in
private theorem cert_47_19 : ClosedState 46 238 (0x100000000000000000400000000000, 0x8000000000000000006078141f2400000000000000000000) :=
(br 84
(k 7 19 0xaf14231c618770813346581a65388f1862fc3299e3846691a0cf1c6668ad26431c678e219e344658bb13234c4789b1c24a8708bf21433c658bb1c24985085b0f624c6889b176384719aa17619a508c31c65e8334af15a2fc384c71a61c66a8d10bb0e4354950650963845e8cf32c9d09917a2bc32c8d12635471867922254e5)
(k 8 23 0x3344d8e509b2241c22ec6885f124304358d11763844594e17e384970d126c3345f8e31a24995a0c72b46886398617e728750e13346792214e3443787f1a62fc638cf1ca1d44890a0931ca16c6895a21c0d3124ad39c4486098623c4d8cb0d138438ccd2340ad30c4387d18434c6a9121822688319e0c139c751ca31c39cd10c724c34c688c1234708cb254136608e512633425c3e8cf18638c7295e14e24c678d10ca204718cb106428344709824a97a0cf2bc688a718613620c7397a31c5693203299a2f46a86d2ec568384bb19e488e50cf304468bf06f1322f47088312a32caf1a64e85f83687f0d222c488bb19e3946188d136608e312e2bc3047297a15e2f44b8991c62fcad0c31ce6a93e09914e6389b17e1cc33c911760e73045d90a0d32b4af0c71a24a85d8d32746586786793219e428cb3342fc4889d0e2334d50cd38426c658951aa38c708c32f4a1))

set_option maxHeartbeats 8000000 in
private theorem cert_47_20 : ClosedState 46 238 (0x100000000000000000400000000000, 0x8000000000000000006078141f2000000000000000000000) :=
(br 82
(k 7 22 0x284738cb0cb39433c5f8750c61dc718c304f0fe1a4358771864f8e530433c7297a05b0c61f435877116608e50e530c44834467982508e317a24c6590a15a24c5e8d525c33c33c9513e2245089917a32c729761a61b42286f11a38c6899a176304698d51c67085f88f13e2343788b18239c5d8d51c238c6993a19625c478930cf2f4708e31aa2eca9)
cert_47_19)

set_option maxHeartbeats 8000000 in
private theorem cert_47_21 : ClosedState 46 238 (0x100000000000000000400000000000, 0x8000000000000000006078141f0000000000000000000000) :=
(br 85
(k 7 16 0x176739a6184182738931e434c8512217a344cd1962fc3344d89515a3045d8c33940bf394479962146a8bd12e24c5d95219a32c5f8e71a6578428cb15a2f41522f4cd2bc4a8e511634c9d0bb14e4c85e89911a274568bf1aa3949f)
cert_47_20)

set_option maxHeartbeats 8000000 in
private theorem cert_47_22 : ClosedState 46 238 (0x100000000000000000400000000000, 0x8000000000000000006078141e0000000000000000000000) :=
(br 88
(k 7 22 0x7398e38c5f8d11ca18e33c4e8bd0c23945f95e24c2fca90e52641ce20c4286b17e638d11f45585f9963842b4729a60d32144c8a917a2bc718931ca4b8698e526c33c5e8c70e2344708e735434c9f0af1aa32c5f8991c215a698932841c63446190a24c658e114239ca5)
cert_47_21)

set_option maxHeartbeats 8000000 in
private theorem cert_47_23 : ClosedState 46 238 (0x100000000000000000400000000000, 0x8000000000000000006078141c0000000000000000000000) :=
(br 89
(k 7 21 0x354638cf19a19a12633c7391a3844e8de1c2354710669a23848308b1ac4087092a25c3347099611a2fc388811221e4608e112a2c44b8fe0e53344a8e71aa4d8729321963547393e1c239ca70378d13346589713e264538e11ce354ab0bb14e2ac3943c93a384a5)
cert_47_22)

set_option maxHeartbeats 8000000 in
private theorem cert_47_24 : ClosedState 46 238 (0x100000000000000000400000000000, 0x800000000000000000607814180000000000000000000000) :=
(br 90
(k 8 21 0x39c708d11aa1aa4386893e2f472823c5087113a384c717a394af0e134c126638bb10e394688488e12cc608688b30d23949f17a538698e115e1a4718e517a4185e88f32c18e498698d1234658bd1ca4a8658ad13627c738e117a34c990e11c620c3888f12a29c5e8af1ca2644d84987d15e26c5e9964b85d89710639429c479961a62eca10e538c5994a048996384c71a630434c9b14a3446a8970d327c34c5794218e4c8bd1ca38cb10e31c23543a89f17a3946586a94a6184989b0e21d44c8911421ac5d8d31c23447199a11e31c4989510e25c34c6589b12e3447194e2b423c5e86f284a9)
cert_47_23)

set_option maxHeartbeats 8000000 in
private theorem cert_47_25 : ClosedState 46 238 (0x100000000000000000400000000000, 0x800000000000000000607814100000000000000000000000) :=
(br 91
(k 7 24 0x17e488e117622c448750cd2046786697a3442f49506381a2fc7191a17a33ca70d319a38ca50d115229c5e8cf19a25c5f8e124c34c728bf07098e3446996a1d439c688e30d62fc488c3234529620529a22a4679a631c34cb11c219e5794216a3444480acd32945e93e0d638c638668bf2a44a8a11622d46993a06d3344e9360d32944e88314e26c5f8e51c25583346892639c508a51c259899)
cert_47_24)

set_option maxHeartbeats 8000000 in
private theorem cert_47_26 : ClosedState 46 238 (0x80001000000000000400000000000, 0x800000000000000000708650000000000000000000000000) :=
(br 88
(k 6 17 0xc71962445a89314e18631c7d18a3842f40e8cb2ac374bb0b51564c86e8a710231caf0a71963148513e1c22ec538cb18a528658e31c22b49d)
(k 8 21 0x32c618718cb29c638618a717a35c3e8b91064a830ca7214184428c722438c35cc31724b831cad17229c3a87b12a3445e8d72442f46e97610e1d46189508e3846b8a71a21c60dc6b8872f41c4629764e8458e30e131c418bf0e3274688b51ae5184e8bf1ae30c30c718c72f42fcb50b521c25442859176384438831f42fc688d728c38c658e12b432c638bf314a50bf0e328c6b8c506d18a394a50c50de3b89509d2ec38c5196a1c62ecbd2641c6618c70fa17c458dd18a3445d8bf0c51a22fc5d9321c62ec5f94a1c6314ad2843145d8e510e164638728c72942ec9917a2d46b86b9462849f097146244568c31163745e86294a126314b507d0ca2d46e8bd3442ec990e50ca2d45e93e284ab07098e2e4448bb1ba29c2fc7d0a725c21c618a728c688688e12946b89915627caf))

set_option maxHeartbeats 8000000 in
private theorem cert_47_27 : ClosedState 46 238 (0x80001000000000000400000000000, 0x800000000000000000700650000000000000000000000000) :=
(br 111
(k 0 0 0x0)
cert_47_26)

set_option maxHeartbeats 8000000 in
private theorem cert_47_28 : ClosedState 46 238 (0x80000000000000000400000000000, 0x800000000000000000700ed300ef00008000000000000000) :=
(br 64
(k 6 15 0x1ca36c4b8cb07196e32c850659ca4c82c49b0f2254438b513a24c2e49116e20c4c9be09136c638d12f437ce1)
(k 8 20 0x1c22e46e8b71b61be374b10c71d42e4588e31b63848d0bf1c64c831cb71be5e85882d4639264a8b30952345e8b904996e488993443944c8598c70922645d8aa12a264290b50fc23c6912e38c7d0718e12d46d838cb72f45c8f60df16e2f4b90b9196588e30df17a4c8e10599966893a1be1964c8d117a22c718c70df18e0fc5e9624f86f86388d17a394708b91c65881d43e88f1c238c5d8bd25c4d8790a64c86d8b31c631c7086d8da348d13140266f8c70c71b44c86892a12a24831cbd1a22e46e8c20df18e588b7126344910c507a32c708d127437c6589d13e728588d11962645c89d1762a91204e92238468899172658df0891722444c8a60b90e6658bd0a61f44d85c8992cc6d8dd25c7190e1b62e4708bf0d117e3a88918a0bf2e4708d12741a25989912e27c3e8e118a2d4b11c632c8502f98a2dc6e8bf1163443944388d07a4e832ce51ba2dc8918e1be7085897a38c83))

set_option maxHeartbeats 8000000 in
private theorem cert_47_29 : ClosedState 46 238 (0x80000000000000000400000000000, 0x800000000000000000700ed300ef00000000000000000000) :=
(br 63
(k 6 16 0x688c716a2f41be4d8c71121f45f0638e532c5e8d11dc32c5c8b50f6478830d122c31c5c96e0db2d45c8e52fc628638bd1b63144c8732ec344659c20bd31ce3)
cert_47_28)

set_option maxHeartbeats 8000000 in
private theorem cert_47_30 : ClosedState 46 238 (0x80000000000000000400000000000, 0x800000000000000000700ed300eb00000000000000000000) :=
(br 82
(k 6 10 0x6f8bd0d238431c488e10fc37c708fe1a222c344e51c6374708398e3244950c71261f4348e31761fc709621960fcc5)
cert_47_29)

set_option maxHeartbeats 8000000 in
private theorem cert_47_31 : ClosedState 46 238 (0x80000000000000000400000000000, 0x800000000000000000700ed300e300000000000000000000) :=
(br 83
(k 5 11 0x44862966254408b11ba18a688e305c9be12a598e32743846e8b91624885e8dd1c62e497)
cert_47_30)

set_option maxHeartbeats 8000000 in
private theorem cert_47_32 : ClosedState 46 238 (0x80000000000000000400000000000, 0x800000000000000000700ed300e200000000000000000000) :=
(br 80
(k 5 13 0x6d9be0b12cc3188714a26c5f88311e384c70c716220c3d8e11a24e8e3)
cert_47_31)

set_option maxHeartbeats 8000000 in
private theorem cert_47_33 : ClosedState 46 238 (0x80000000000000000400000000000, 0x800000000000000000700ed300e000000000000000000000) :=
(br 81
(k 6 20 0x6d8e31761ba4c87f12e1f46f97a2144488d17e0728a71665e9b638c9d0c71162345f9423841ca1f86f0fe2fc5e9a21a22fc638dd0d12f49f0df0df17e4c8c7112244344b71c63845d94a0db37cb5)
cert_47_32)

set_option maxHeartbeats 8000000 in
private theorem cert_47_34 : ClosedState 46 238 (0x80000000000000000400000000000, 0x800000000000000000700e5300e000000000000000000000) :=
(br 103
(k 6 16 0x5d9726f8c71a239432c708d113e176598bf2640bb37cb91ca4a8bd0e52045886f94e1be448a10729a2518e3)
cert_47_33)

set_option maxHeartbeats 8000000 in
private theorem cert_47_35 : ClosedState 46 238 (0x80000000000000000400000000000, 0x800000000000000000700e5300c000000000000000000000) :=
(br 85
(k 5 16 0x588db2d4cb17a20c5b8cf17e3142f4629121c220ca505f9be4c85d9421c2518d1)
cert_47_34)

set_option maxHeartbeats 8000000 in
private theorem cert_47_36 : ClosedState 46 238 (0x80000000000000000400000000000, 0x800000000000000000700e5100c000000000000000000000) :=
(br 97
(k 7 23 0x3b8990a64b8dd19626cb110e20c5f8b712636c67837c5b92e33c459ca2942645b8a517222c394951624e8728dd1c26387286f90222c6386f9621be3948d14a32c6e90a38c18e2e4bd1ba2243e89d1322345f8cf06d9ca528e128c394ab)
cert_47_35)

set_option maxHeartbeats 8000000 in
private theorem cert_47_37 : ClosedState 46 238 (0x80000000000000000400000000000, 0x800000000000000000700e51008000000000000000000000) :=
(br 86
(k 6 17 0x30cbd18a38c508b31622741c2618c518e2c43f897122374678708c32645c8598db1624e83c8b112e2445b8dd29ce50c71b65a8cb)
cert_47_36)

set_option maxHeartbeats 8000000 in
private theorem cert_47_38 : ClosedState 46 238 (0x80000000000000000400000000000, 0x800000000000000000700e51000000000000000000000000) :=
(br 87
(k 6 14 0x6889d16a1a25b823c599ca4c8971be162678438cf1c238c6f8dd2941626f88f1c6374a70d12ac5d8709861ca31cad)
cert_47_37)

set_option maxHeartbeats 8000000 in
private theorem cert_47_39 : ClosedState 46 238 (0x80000000000000000400000000000, 0x800000000000000000700651000000000000000000000000) :=
(br 107
(k 0 0 0x0)
cert_47_38)

set_option maxHeartbeats 8000000 in
private theorem cert_47_40 : ClosedState 46 238 (0x80000000000000000400000000000, 0x800000000000000000700650000000000000000000000000) :=
(br 96
cert_47_27
cert_47_39)

set_option maxHeartbeats 8000000 in
private theorem cert_47_41 : ClosedState 46 238 (0x40000000000000000400000000000, 0x8000000000000000007800ff006000000000000000000000) :=
(br 88
(k 6 16 0x1c23445b8bb12e1a2578578d920c3445e8810dd224478831b23487096a0af0f6688db26c384bf0bf2741ba5f8db2442fc718dd1222744b89913628c5d8db2e437c5d89716a2f44d8a71b66a85c8dd1b2344a5)
(k 8 21 0x1b225c4d89f1c62e417a26cb917e27c35cd91c617a6e9020e10e25a86b88f1be2f4b91ba1ba354709a23c85c85c8bd3842e4709b21aa688fa0bd16e1c26c8b31be38cb914e27c8505f8af0b22cc6b87d116718e10df13e374d114e17a344d924417a6f8d51462fc8905b8e12d46b8d91123748d05f8d72e46888d06b972344e10e32d4598d91ba4a811a5b9a22f42dc910dd1ae2ec4b9721a228c4b8a71b22dce10dd1725a9321722cc5389117a374db0db1c21b23849510e1462dc5f8b51be5c86f8bf1aa448d127427c5d8e106e87d1c2518df2e42ec950f61164385d9aa2fc6894a17a364578b31a20652f46f8af166364dd0d10d129c5289513e2e4598d91b65a8384b70e626c718a516636c790b71c25f86a8b51b238c6d91a1be2345f93a35ca9))

set_option maxHeartbeats 8000000 in
private theorem cert_47_42 : ClosedState 46 238 (0x40000000000000000400000000000, 0x8000000000000000007800fe006000000000000000000000) :=
(br 96
(k 6 16 0xdb1722fc3d86e8db2d42fc611c20d516a5f8e31722f46e8db24c2fc3d8bd1123f86e8611ae2d4871a21ba344a70e31ae5486d89914e2ec598d117a4f8df)
cert_47_41)

set_option maxHeartbeats 8000000 in
private theorem cert_47_43 : ClosedState 46 238 (0x40000000000000000400000000000, 0x8000000000000000007800fe004000000000000000000000) :=
(br 85
(k 7 16 0x1be6a8bf2e46d86d94a17e3c86f8d51224486f8dd1b635ca907d1163745b8a91aa518248750c222c3f88d1522d4598dd2c41ba5f86512e2ec4688716a26c6f9821c237c3c8b31b62dc6b94e16e6c86b8db1b24f85b83a8b71b6498771123649d)
cert_47_42)

set_option maxHeartbeats 8000000 in
private theorem cert_47_44 : ClosedState 46 238 (0x40000000000000000400000000000, 0x8000000000000000007800fe000000000000000000000000) :=
(br 86
(k 7 16 0x6c86c96a1e44189915236c2a45b8d13742dc6c8db2e42d45d8d10c22cc5e9ae1c2608458b30f6204438831a23046b93e0e12ec4c8dd1aa2e43f8d129435c5c8550fe2cc5b9561c62e42ec991a21fc5b9621aa36c7087b16e21c4186b9563449d)
cert_47_43)

set_option maxHeartbeats 8000000 in
private theorem cert_47_45 : ClosedState 46 238 (0x40000000000000000400000000000, 0x8000000000000000007800fc000000000000000000000000) :=
(br 97
(k 8 24 0x970d71c22fc5c93622c12e6f87b1c22fc458872442045e8bf27c1c63c8bf0f6384850810d71b65c8e12644486f8bf116244408e120c152498db1b25b837c930ee36c4b8d925435c8d05c93618417a718d91124887b1c24e826cb90d925c3987b09b3044e8bd28c35c4f8771062dcd10db1c6384688c10e12f435c6d8bf1c64f94e0a7304518db0d91c64b82e4c12d4418d111a1464e8bf29417a718e114e264528d91a25785c8c11be2bcab07097223435c709820f22a47b16a20c4e85c94a2acad)
cert_47_44)

set_option maxHeartbeats 8000000 in
private theorem cert_47_46 : ClosedState 46 238 (0x40000000000000000400000000000, 0x8000000000000000007800f8000000000000000000000000) :=
(br 98
(k 7 21 0x708c12145e8368bf1ba37c6d8c125c3649511216a3742f4b70dd1e47093209b17a2ecb71be21c6d8e12741c25c89d0da20c608891c6518428e316e3748d0a316a2fc6c91e1762d46e8df17e3049f0e11866881ecb704c93a2345e87128c368bb1ba2d46888f1825384288d16e2d4688e32c41b6428d91322f4688e30665486086c96e2ec538c32ac364ad)
cert_47_45)

set_option maxHeartbeats 8000000 in
private theorem cert_47_47 : ClosedState 46 238 (0x40000000000000000400000000000, 0x8000000000000000007800f0000000000000000000000000) :=
(br 99
(k 5 15 0x578830608a336c6888315e2dc599ba30c30c8d0e3294588314c11625f8e1)
cert_47_46)

set_option maxHeartbeats 8000000 in
private theorem cert_47_48 : ClosedState 46 238 (0x40000000000000000400000000000, 0x8000000000000000007800e0000000000000000000000000) :=
(br 100
(k 7 21 0x374df18210e3742fc8b1c617e619461862bc910d10d11b2518e315e4686f8c117a2ec598b925c1ba5785f0ee3045e8b31b22ec709320d93045d8d11322e4950d11722ec598bf1c61f430c5d9be4f82f49f1ba38cc50c11665a8314688992ec4b86898631c4a8d917e38c9d0bb1c66a837c5f8c51c6518870d11c64f8af1aa2cca90b30b322c5485116a314b106e9be1c4638870bd3844687b18a2d4588a91c64781622497e2cc4589d1ba314ab)
cert_47_47)

set_option maxHeartbeats 8000000 in
private theorem cert_47_49 : ClosedState 46 238 (0x40000000000000000400000000000, 0x8000000000000000007800c0000000000000000000000000) :=
(br 101
(k 7 21 0x552f46a9ae344274568df30c10c688c723436c598d220c11a2f46f89730c910c32543446d8fa09d30c4a8c71763449b1c615a3441dc4b9865282b46896a1f4718db1ae5486197e1a22d4598d915212e4c87d17e35c5695e15e3445e8bf0fa2ec5989511e1a24e9921aa1aa5484a90e1f413c6f8330ea4485a87d324578ad1ae5582d45e92e22c38c871361f4318830c92346d85688f2acc5)
cert_47_48)

set_option maxHeartbeats 8000000 in
private theorem cert_47_50 : ClosedState 46 238 (0x20000000000000000400000000000, 0x8000000000000000007c2033154000000000000000000000) :=
(br 84
(k 6 15 0xaf1ba6a8d917a31c628cf0c51d425c3e8c71b22f49f0579aa3746c8c72342ec5e8c71c233c6994219e3144f8d327427c3e87512a2cc1aa4f98a528d7)
(k 8 21 0x34c598bd0d51a23846c8b32541ba5e8cf1aa25c910c717a384699361aa21c4d85e8dd2445f93e0bd354638bf11e37c314dd19e27c688ea1b22f4166384bd19e488c71e426c6985b92225c678698b719e37c950d93845f8fa1ba27c6f8971aa34c2ec6e88b1c21e44b95e2cc850c71763845f8d31b22bc8d0d906f9b25f8259ae26c6386c9a63842f46389f1be5d9321b2354578bb18e33c124bd1a23846993a1be1a2598970dd2ec2ec9f19e34c2ec6388d1b2384af06c9465f9421c23443444e8bf1c25b86c9ba1766a86e9361ba1f44d8d527ca706a96e31c698cf0d91a2578b30cf1aa5085098a1662ec5b9c205b93a1f4469b23845797e1a66e9020df1b231c7911634c1b231ca31be3a8698d512e3749107096e25c4d8df0f6354438930d929c830971aa314688629a64f8344d318e3846b8b317a37c6c95e18a5f86c88b0f6354708931a234c5f93a18a20c5e8bf284a5))

set_option maxHeartbeats 8000000 in
private theorem cert_47_51 : ClosedState 46 238 (0x20000000000000000400000000000, 0x8000000000000000007c2033150000000000000000000000) :=
(br 86
(k 6 14 0x5b97e384d90d917a6386c8811363446b93e0d919c3c8dd10e3545786c93e294a10d51a2384a70c70c7284628d72a431c688831424e8cf)
cert_47_50)

set_option maxHeartbeats 8000000 in
private theorem cert_47_52 : ClosedState 46 238 (0x20000000000000000400000000000, 0x8000000000000000007c2033110000000000000000000000) :=
(br 90
(k 7 23 0x24c37c698bb0c2364951161c24e85f8bd1ba22c699460911c25b8d31be374810dd1a25386f9661d4126274b712a2f47b11a35418e5b8d50fe3149b0af17a37c6a9420d92dc6a8a325c1a63743a946244358a112e29c6f8d518e2fca504796e28c3b8a51362cc508314d31b24a8df0dd2f4990dd18e1ec5087d12a3643a8c52a41ba6c8c70c7264ad)
cert_47_51)

set_option maxHeartbeats 8000000 in
private theorem cert_47_53 : ClosedState 46 238 (0x20000000000000000400000000000, 0x8000000000000000007c2032110000000000000000000000) :=
(br 96
(k 7 22 0x20c518810ee1d43d89d0c62ecc50a305f98a20c4a94a2cc4d89124c24c428c71fc688d517a0833445f88d1c2284af025ca110a528d516614a4d8bb14624c3687f15e2f4870a312e2f44e8e115e6782fc9d1062d46a8bb29c2bc384a51a22f45085f99e29c5a95a1a633c7089714a548df)
cert_47_52)

set_option maxHeartbeats 8000000 in
private theorem cert_47_54 : ClosedState 46 238 (0x20000000000000000400000000000, 0x8000000000000000007c0032110000000000000000000000) :=
(br 109
(k 4 11 0xc12fc2fca5142354598d113635c5d8dd)
cert_47_53)

set_option maxHeartbeats 8000000 in
private theorem cert_47_55 : ClosedState 46 238 (0x20000000000000000400000000000, 0x8000000000000000007c0032100000000000000000000000) :=
(br 88
(k 7 22 0x374a31661dc4b8db1820d92447097e33c698c506f8bd12c1f85911e1dc5d8dd12e234608bf126364af0bf1a633c6293e1be34c3746795e25c608d929c1ba578db0aa2ec5f8bd0ce25c6c8c50ee508678af13e2f42f4851821a6628314b70c62845e8c11be5a8d11b63e8344b71be3745f8c118a1be598a11b652829cd9182314ad)
cert_47_54)

set_option maxHeartbeats 8000000 in
private theorem cert_47_56 : ClosedState 46 238 (0x20000000000000000400000000000, 0x8000000000000000007c0032000000000000000000000000) :=
(br 92
(k 7 23 0x1063744689b2dcaf0d3284628bd0bd1423686f8bb1aa20c3d8a10d729c8514a0528be6985789914a3148d1062fc7f0d71aa2ec6286a9421ec34c9b17e29435ca725c354b51263842bc6a87b1a229c5d88718a37cc10df1822fc538d71a64e85b8a517a27c6f8dd1ae5482bc429be122698a50d32744b8e118a2ecb11b60af304ad)
cert_47_55)

set_option maxHeartbeats 8000000 in
private theorem cert_47_57 : ClosedState 46 238 (0x20000000000000000400000000000, 0x8000000000000000007c0030000000000000000000000000) :=
(br 97
(k 7 20 0x1722dc4085b12e22c4d8a10c233c5f9be0fe2745c8df19e6085e8970df19e31c5e94235ca90cf1a21be29c7906798237c4f9421be4b8dd17e224af05e88b12a2fcdf19e36c6896216e478508498830913743089b1722fcdf18e36c6a96a15e708c5)
cert_47_56)

set_option maxHeartbeats 8000000 in
private theorem cert_47_58 : ClosedState 46 238 (0x20000000000000000400000000000, 0x8000000000000000007c0020000000000000000000000000) :=
(br 100
(k 7 22 0x5d8dd1a234c34c6a94221c2f4508d527c34c6a94a1f431c6987d1ba4d8354a11b22f43746a94a36ca90d907e34c5b8db25c31c4e8d714a3442dcd30a517a3e90a16e33c5f91a18e2fc8b0a117a2dc5485b9b233cad07d10a2746d8bf19e17c5d9622e46184389510622c568bf0fa2ec2849713630c6a98204d8fa2744696e2b426c568f62e4608a51aa36cb50d309d2dc6b84d95a30c13a5b8ad2d4588bf18a3748f)
cert_47_57)

set_option maxHeartbeats 8000000 in
private theorem cert_47_59 : ClosedState 46 238 (0x10000000000000000400000000000, 0x8000000000000000007e14070b0000000000000000000000) :=
(br 87
(k 7 16 0x6b8274df1962b4699a21be2fc6584d1ae5482485f06899635c9d1ba5286788714a2e46e8931d41a6678cd17e1642b8d114a35ca103d99e09c118b91262846e94e14e20c3a89117e2b4810509be3348b0df2d42fca30ad1be29c558b919a374bd)
(k 8 22 0x688d70cd12a34c8f1361ec3346d8dd1ae33c5c92617235c4a8dd1b64b837cbd1763746787b29c1be334cb11e24c6b97e0a532c344538d71b62e45f86d91226cdf1922ec6e9560d11b66586b8db19226c5c9be17e29cd32840d229c5f9be5a824c6d8bf12e284678b937c2fc668db0aa2444e87b1ba35ccb0a10c24a91a1522fc6786f8dd2ec2eca70688a137cab16a3348b0cb1a636c3246d8852f43a89519e1ba35c5f9521ba5d8648bb1ae2d435c710bd2549d1720bb22c3a8b90c62243d8bf29c810498cf3444d8698c9142374669121723a85d89a0bb1262d4df1963085a9160972243d89b2f45390617233c37ca513a1b629c688bb14a274ab0932d43345a9163247f05f8db15635ca117a2e46595a05f96a2b4d11b62e4648d71761763349d0d712a34c6d8bb29ca3))

set_option maxHeartbeats 8000000 in
private theorem cert_47_60 : ClosedState 46 238 (0x10000000000000000400000000000, 0x8000000000000000007e1407030000000000000000000000) :=
(br 91
(k 6 14 0x29c418bb1ae26c5c8dd1921b634c6e97a0cd29c4d8b91762f46e8d724c1b6254549a614e36cdf28436c5d89b1ba5184d8a70dd1b65e85e8db0da5094a0548ce5688117237c2f49b14235caf)
cert_47_59)

set_option maxHeartbeats 8000000 in
private theorem cert_47_61 : ClosedState 46 238 (0x10000000000000000400000000000, 0x8000000000000000007e1407010000000000000000000000) :=
(br 89
(k 4 8 0xbb19e1d45b8a117a29cdf)
cert_47_60)

set_option maxHeartbeats 8000000 in
private theorem cert_47_62 : ClosedState 46 238 (0x10000000000000000400000000000, 0x8000000000000000007e1007010000000000000000000000) :=
(br 106
(k 6 13 0x1962fc4d8d10672ac498698d727410e1ec308df2a44089d17e538698cd1be458448d31ae33c548b913a3746592a1be2d46689d1a2528b3)
cert_47_61)

set_option maxHeartbeats 8000000 in
private theorem cert_47_63 : ClosedState 46 238 (0x10000000000000000400000000000, 0x8000000000000000007e0007010000000000000000000000) :=
(br 108
(k 6 15 0x6a8cb17632433c8b0cf23c2ec930df1961ec468a11922d45d95619a1bc6d84b142234528bd1923546595a1ae2eca304a8ad33c6f8a31922f45d87514a25c37cab1262d4b3)
cert_47_62)

set_option maxHeartbeats 8000000 in
private theorem cert_47_64 : ClosedState 46 238 (0x10000000000000000400000000000, 0x8000000000000000007e0007000000000000000000000000) :=
(br 88
(k 7 20 0x951aa33c2d46a8ab15e24cbf0931b62f4328d90f22bc6f8730db17e5594e19a34c5d8d116e23c9b06795626c698bf0df29c5b86f8b72bc689421b23444a8bd1b62ecb904d9be34c5d8cf27429c5c8d316e354a30cf1b224c2c8a317626c4a8a91a2354a50df08e254688b717e1b2548a3176598dd034c4933c6d8bb17e2dcad)
cert_47_63)

set_option maxHeartbeats 8000000 in
private theorem cert_47_65 : ClosedState 46 238 (0x10000000000000000400000000000, 0x8000000000000000007e0006000000000000000000000000) :=
(br 96
(k 6 21 0x5d8971162945e8d92b44287d15635435c559361965f8dd1621ba5a86587516a374930dd1ae126678bd25435c6e8af12e2d44a8d92e42bc5a8dd1aa598df)
cert_47_64)

set_option maxHeartbeats 8000000 in
private theorem cert_47_66 : ClosedState 46 238 (0x10000000000000000400000000000, 0x8000000000000000007e0004000000000000000000000000) :=
(br 97
(k 7 22 0x2f4a71ae354354791561962fc6b8d121429c4387f1ae33c408d11a64e86792a2644d8668284cd1b25e8ab25c35cb90db2d419a4e8671a2498678951a24686c8b50d925c558d528c35cc10c10ae14e518d12c42145f8bd16a2c4608a31b2578b7)
cert_47_65)

set_option maxHeartbeats 8000000 in
private theorem cert_47_67 : ClosedState 46 238 (0x10000000000000000400000000000, 0x8000000000000000007e0000000000000000000000000000) :=
(br 98
(k 7 19 0x1b23346e92e19a2d4a71862cc3f8b719e3385b8f204099a5b8cb21417a1fc6d9b23348b05d88732c29c6b95a2cc528d11921fc6793a06b93a2944b9b23345d8d11662dc5f94635435c6586b93a28c35c658b92646a8d919e19e5686c8bb294c10678c3334b1)
cert_47_66)

set_option maxHeartbeats 8000000 in
private theorem cert_47_68 : ClosedState 46 238 (0x8000000000000000400000000000, 0x8000000000000000007f000016a800020000000000000000) :=
(br 82
(k 7 19 0x7912631c6a87513e136518710658b21b43f9622ec34c950dd0f2548498951626d8698cb2fc1962ecc5126334bd0dd2dc11662827cc917a658b11aa34c9d0cb1362ecd706989517635c6c89f18e628698c918e3645d9623545e8698d92dca1)
(k 8 22 0x13a2046a832cc319234469813a314970ea31cc3112354648d10c534ca10d318e354a32f4324688d52fc186638c5112244668d31aa1b4314488bd19a3649704799618a1bc4e8d12846a9360db2846c8bd11a3344b8d31aa519621b61bc638d70b11b6508910d52343246d1465d830c4389325c4a8bd1a23545d8890c91aa508408d51e4188d70c50ca2144485f17a1d4498951623446c8d51ae4e9521462a4618bf0bd25c2fc588db2746986d94217a4a8344638c32144986d9420d1284b11764d85e9ae5b85b87513a30c4b8d714632c324689521a231cb11b21ae6a93e0bb1b6648c51a6254468cd33c1a211a4d8cd12634c6b96e33c478d90d92a46a82dc8b12e244628a919a1b225ca31aa5884a8c532cdd))

set_option maxHeartbeats 8000000 in
private theorem cert_47_69 : ClosedState 46 238 (0x8000000000000000400000000000, 0x8000000000000000007f000016a000020000000000000000) :=
(br 83
(k 6 12 0xdb1ba3542fca910e1a2678688a52f4374bb0499ba36c6c8bf2dc17a338d31a26b8354bf14235c6993a05514a244dd1ae274678d51b634c9f)
cert_47_68)

set_option maxHeartbeats 8000000 in
private theorem cert_47_70 : ClosedState 46 238 (0x8000000000000000400000000000, 0x8000000000000000007f0000168000020000000000000000) :=
(br 85
(k 7 18 0x19a0e6538cf3444c82f4509a21a44e89714a2244c9ae1a2334cb03f8a71b21e44c8cd146688d71b65f8344891522ec258a514e1cc508cf19a34cd508f1222144b84a8910fa36ca717e5886a8cf1ae4f865829c9d3444289f1a63549b0cb17a3546b98619624c548d319e28c5288716e35cdd)
cert_47_69)

set_option maxHeartbeats 8000000 in
private theorem cert_47_71 : ClosedState 46 238 (0x8000000000000000400000000000, 0x8000000000000000007f0000168000000000000000000000) :=
(br 65
(k 6 15 0x2fc648c50cd1a63645389112a2fc6b96e1a6354a50a72f41ae1a44787d1aa33cd11ba2f4ab08912623c638ab19e374bb0bd12233c6e99619a374628c91aa2fcc3)
cert_47_70)

set_option maxHeartbeats 8000000 in
private theorem cert_47_72 : ClosedState 46 238 (0x8000000000000000400000000000, 0x8000000000000000007f0000160000000000000000000000) :=
(br 87
(k 7 21 0x1a6254d11ae04c92a21cd11aa5588b12630c354bf0649a230c6a8d717a548254d12dc35c32cc911a3549f0d51562dc699360d50e634c429a23242b87718625c5b8bd2c415630cb11a624cdd0b710235c4e86b9922346a8649ba30ca10b10c93445f8d31aa35ca30cf0d2254478831762ac5b89d1aa2fc498d717a5285e8d7126284658b11ba538d9)
cert_47_71)

set_option maxHeartbeats 8000000 in
private theorem cert_47_73 : ClosedState 46 238 (0x8000000000000000400000000000, 0x8000000000000000007f0000140000000000000000000000) :=
(br 89
(k 7 20 0x1b609718a28c378a536c498bd3341aa509ae1ae2845e96e33c4f8528d72a43546b91a17a3645889f1ae5585289911a17c668911ae5f8294cd17e3543289f16e2444c8c717635c9b07906696220c8118e35c2a9ba17a364af)
cert_47_72)

set_option maxHeartbeats 8000000 in
private theorem cert_47_74 : ClosedState 46 238 (0x8000000000000000400000000000, 0x8000000000000000007f0000100000000000000000000000) :=
(br 90
(k 7 20 0x17a688dd0dd0e628cb11863546b8a7132558b30b12942944c8b114232c598dd2ec354418930d22344c8b714a2cc6b8c327c638688c30c331c4f8a714a2dc4c8d71664e86e8a90fe29c2f8bb17e4a82f8b331426c658a518a648db)
cert_47_73)

set_option maxHeartbeats 8000000 in
private theorem cert_47_75 : ClosedState 46 238 (0x8000000000000000400000000000, 0x8000000000000000007f0000000000000000000000000000) :=
(br 92
(k 8 25 0x33c9711e1626582dc9111e25c438811ba32c679560bd1aa558af11a1dc830cf1a20cc5b93e0d33545f8c917a23c730d519221c478cb1ba5d85f8dd1b2354a30450be0cc6788716e1a232cbd2541b2558870d92dc5e85e8d528c548bb13e538578bb19234c5e8a30ab1ba27c6512a4c812e648b117a6585f16e34c9d0cb0d51941548511a2dc6e8af13a264b30a71aa25c438950ee23c4c8b71a62f4648bb196274a105e996192588668c913e508b710220c32c951766286c820c4932c5b8bd1ba0d520c5d8bf2ac2ec558cb0f25094a1060ce4c8a11223244f8628c913e364a30c519233c4f93a18a2f4a90d91062fcb730c156538c519230c4e8a50c92ecb5)
cert_47_74)

set_option maxHeartbeats 8000000 in
private theorem cert_47_76 : ClosedState 46 238 (0x400000000000, 0x8000000000000000007f0000000000000000000000000000) :=
(br 111
cert_47_75
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem cert_47 : ClosedState 46 238 (0x400000000000, 0x800000000000000000000000000000000000000000000000) :=
(br 118
(br 114
(k 8 19 0x1e4419a23642ac708c317a25c6b8df2441ae688d92643546c8e117a2ccc9059992344638e116e33c2fcd90d122431c678e12647d06896e354598c933424c518c31c217e4e88111e26c448d70e11e4a9032c4d8fa354ab19e344c104317e15c6885e986164354931820ca24c478a312a1aa304752ac0ea5586b1a2488708d11864d97217a1ec4188b12e32c6089f1b22e4ad08f19e2ac608a915a2e46698a11a17a4d8c9122334639621721a44189b10e24c22cad03a95626caf12a30cb5)
(br 112
(k 7 18 0x19a3642b4cb0a11925989b0cd0da26c688ab2ec3343a49318a3247f0e91964287488716a19a2d49718a2b483025c3d84516a7499a364af02b4cb0d22bc5c8ab25c1764d8cb18a428b53040f6668c118a2e424c971b21b2599461b22645985994615e6086c92a5485f96205d89723c518670a26696e0da1ec4e9b60de6e8d7)
(br 108
(k 7 19 0x3c8bf1a22342444b8690c11963c8bb22c34c751262846a8df07b13e5987496e17e17e5586b1a62b434c5591637c4a8bb05f84112e398cf2ccc903a95a324588678c922c2249f0d113e33c7488d2a433c6389512227cb30c93545b825ccf176344748dd1262dc6f9423e85f8630d6354538a31ba33c4983c8dd1d43546f8e9284b91ce0bf14e284830bf1422e4931ce16e2445e966142478c91766685c8dd1a61cc34ca115239cb5)
(br 103
(k 6 21 0xe903a95a3a430ca11c61ac538bf1163746d8c534c124718a109f32462982182558b316e32c374649760e65c8d7)
(br 101
(k 8 21 0x1720d31562896a16a37c7318a1a638c748bf16a4b8588b916a18437c718a21a64487312e3c84b8a11861ec8b1b60e317a2843a86537c588e70972d46d92235411624c5589710636c3a8b537c6993a16a25c4e8e92ec68839cb50aa25c448bd1be38c688bb1363541ce5a92235cc715a1ce224468d30870d61e46d92e38c638d11762c4458558d126c1a6438791a222c5d84b11a26c9f1be608354871ae15c6886f9561a24487b18626437c6a93e3a46995e1d239c638ad1aa35cb3)
cert_47_8)))))
(br 117
(br 113
(k 8 26 0x13e22c5d89b15e176264678d317e3849513a15e274890a131c2f4708d31963646490a234628498851a638428ccf18e37c4689915e5b85e8d113237c2dc8d17e3247f0bd1ae2fc7088d18e37c628fa0bd1a2518850f63244189314237c5f94a0bf3242bc5e89b1c22fca50c51a2384830d12541c23396e1a24685e92617e2dc9f1965685689918a33c364388e11122fcb70ad1a231c9319637c81097196264708bd19e35c6f86993e548698df18a18a4b8a50d312c4996217e2f46f8b112a27c6b9661a62b4528e1192344628a91be6086887b1360d71bc970ad1ae4f86b92609f35c528c513a37c7096e13e37ca92e425c5f8324c518e2fc7096e2645c8499362a4284688932b4b50270de25c328cf0fa31c628b70bf29409c5b8b914a3446392221c244a913e32cc3)
(br 112
(k 7 17 0xc51262b46e86e91e176114568a30df22c548c919a4385e8f62fc324478891522fc5d8d92ac2fc668c11762c46286291a21c24c508a9294cf0cf1022f4608d92bc0f2548508ad2045c8a30cf22c3545692a2fc2fcb31925b8678bd34c33cc3)
(br 105
(k 8 28 0x2dc748bf17a0db1a22bc5c8971ba5e8bf132324a30cf172374a50cf24408311e638ea568344c714636c5c86d96e2fc951561ce6083a8bd192344458ab2a46a85783398e23c5b8c317e3a4608cf1723247f06797a36c408c917e4f86d8791ba3245487513e2fc608e926c354890990fe2244d8688ea3246a90e0d515a1d4528dd19e31cbd0ab19e428a1314324629ae1d23247399608b2844a85f0de36c3c87f1962f4268c91aa17e114528a11924b89b0ad12a3249f0cb2bc4c817c6492e26c6d97219e27c578d528cb1)
(br 103
(k 8 25 0x4b8671ce37cbd1122fc3045e8bb17e4a83f8d117e2a4618df2642e4658bf214344378548d122c3887f1322ec2fcc32742644f8e91b2284458d11862fc830a917627c7390217e1ac438db1d22045d91e35c37c748d71b23048d0df182558658c11d21fc738d711a364af099186668738bf12a36c668c311a23c608d728c254458db17e3043886b14235c468d10e91be478cd0cd30c2546b9461a25794a0e722c186264cb146294748971fc3a48d0cb2a46096218217a17c6b8c128c558508c1234c50d710e2244b8e91421ae4686c91625435cc50a21d431481085142528a315e1d26f8932dc2dc588e915236cc7)
(br 101
(k 8 23 0x748b52c43c85891a1d23245a8b31b22f4911521aa152364748d727c3747b0bb39c7d0c91b235c27cb31762a47492a19226c488b521c3542a4b31ba0b339c338d51521ec6e8e92c4890388870f22247491625c6e8df0bd2a43a4b50a923c6b9260d92cc5a8c717a18e5885f9524c81d4e70e927c478738c91d2438738f60b539c6f8bd24c3a4739124e82d4e91ce6683a8b10872745d8990f61d2548890dd2343a46e8b31be2c49f17e5086e87506718e354b10d52746c95e1ce1d43b89d1322bc748cd1ae364548b50b512e35ca106f0fa2d4932e4568588e709d1ce2c49f0e7162498d71726085088f1323a423cb110e39cc3)
(br 99
(k 7 22 0x2cc1cc7d0589be478bf06a966448db1ba2b4244569361be648431061b6374990ad17e2c42286f0fa4f86e96e1323248d07d132374bd19c2c46887f10632439c750df2f46e83d89f1ba4486a89f1ba2f4930dd2642d4628dd1325b8568b717e374db0588ad354649d2458688c91662344185b93622c374469325783446b1b62c4738871d2618a9)
(br 97
(k 7 21 0xd10d91426a85a8ad2fc364628629d21843146c88f1ac5a8db06c97e489022243147f06897e2bc3f8df1aa4f8930d50d237c468c519a39c9d1820e915a6a8691b65486d97215e0d13745b8b523c5f8e719a3541dc668d51a26289d0d52a4a50468d510e688df18a1fc738cd20c274578e719a1ba418611124c86f8db14a17e3a46e92e224568c515239c418b9182334b1)
(br 88
(k 7 23 0xb31126a8db12e294568351462e4308dd17e304668648bf1d23745c8bd37c6c837cdb17e3a4608c912e3f86c8dd19a3047491a1ce304668bf1d24c86d96a0e717a1fc479663a43d89319a6286f8d50d51be4b88f13e314a9)
cert_47_18))))))))
(br 116
(br 110
(k 8 26 0x629262543e8568b11661545b8598da26c970648bd3946c95e0b91ec2d8af0fa1c45b8cb1323c830cd9162394679223841822f4e512e3146c8d72a4304548d70662dc658cf1c214e4891a0bd394658d922c30c5786910632c628c90a7264358728c32c430c6587235c4d86195a2dc709121b25086c84588f32c6b8b31c22845b94a166314324629ca43830cbf1063246b86b91a26c394870c919e314b30d918625ca50d9284658e12143945588d1361bc598c30c32bc394851ae3149f05492632c578850e1294314990394b324c4c8a5234568890b3284488d9334364668b314e3943946296e1ca528b91525a85988b12e6d8d5)
(br 109
(k 7 18 0x468c91ae15235c7f1260d725c4993226c3248b0c911a2a44989b17e35c810698d51bc648cf0d72643548b21c708568bd1b22ec2ecb91ae5384d8b91763646993e17e35cab0d918223c4f89d17e2a46b8e12942fc4e88b1962345c82fc3b9a631c871261b24786c94a3247098a2cc09f294629b231c698cf16638cb7)
(br 108
(k 8 23 0x30ca51222e424cd71763542ac5c87d1962045d8728bd176354468c31962ac5f1624f834c599aa2f46b8c30d31962e45a8e51f41666a8cb15c2c4251264b8728b30c325c659161ca244468d115a2c45e8bb1564c84f8d70bd18a5284b09f2646a88d12e2b45d9121823143949f0f6204498b115618a5c8d517a41832c5f1162f45d8ab1223941822f89730c3d8459121dc314368930f622c4a89916a15c408911ae468264d32b42b45e9725381862d8a735c6a88b17634c5694214a11e4f8650ee394628c30fa2e42f48912e1ae4085c96611e588930ab1a64e8990891722cc3789d284b70a112a1fc6589718a35429cad1322ec5b8931666385b8cb12e354538a113a2b45d8c717235ca90408bd1065b88d1322ec658d518e668e7)
(br 107
(k 6 19 0xee2b45c93e21c4b81fc9f12a2f4a713a2fc4689b16628429c5f91217a29caf0559ce05693e608cb16a2545b897156538771322e4d309d13e1c46588719230c53895126638e30510ae1fc368bf15e234cf)
(br 92
(k 7 20 0x4d8631821bc70826ccd1aa39c4e96632c4f8bf0e117e3e86493233c3347191a314264528cb10e2fc368c51ca698608790cf2445f8851661664b8b517a314718e129c3544b8cb0cb1dc5f85d8bf1c2538bd0bf1a64e8c51c6394a90e50e52cc538bd17e1ca4f85d8bf2a4ab09d1a62f472859936314718c9132384b70950c5394b1)
(br 100
(k 8 19 0xcd1760bb2d4970e12742ec688e1254568cf0bb1c2334738b515a4c82cccd26c32c678bb1a2384a10c71ca344c30991c23446187d17633c910bb18e30cd50c30c30fa2b48913a2ec5e8cf2bc2cc5089514a3543e8ad19e2744d8d12c432c618e52ac334638b51c61d43347904127431c4088b1064889504e98e508e116619a558991a25b8608e50fa384458d116a11e2844d9621a24889d1c609d394cb0c125416a6395a1661ac688cd1ce2b4990b30f61cc568c133c31c6686b1222844c96e468c5)
(br 98
(k 7 20 0x18634c658b317e1963845e8a51c62cc6993a1ce38c618b31a63c8378cd0d11c238c6190212c6590a1ca30c6d1aa04f90212c4586f0e2738cb1aa3845898e0870f22cc8517a32c638d11c239ca702b87f0d638c5898e384728c313e29cb50b11662ac4e8bd14a354418e125439c10a384bf196668a70bf11a1f46698e18e4f8d117a49824cc70a5334558e514e32c688c323c23c568d50d329c34cc71c61c65a9521262f44e87718e264b7)
cert_47_25)))))))
(br 115
(br 106
(k 8 24 0x9b2e4558931b6204458538691562cc6d92a2343044f8ab0c113e418b321437c538d71b64486f88b0599be2ec970c118415629cdf2142ec9f19e5884a8b90c62f43c88919e3842ec67962488cb0df17617a488431061be588cb27418a6f94210e2ac508e10e11fc36c911121826289d0bb0463094a2dc17a1c82512e134408611161d42e4608b72246787910e116528cb34c56834cbb1821a65588716635caf08918235c50881196668668d33242acd1)
(br 105
(k 8 24 0xb919238c5a94635c3247193e14638c890db1c627c5a9021c62d45c8bb234658718cb10a37c9b05c9c62f42e47f05c88a448751b60b9114b71924c835cbd19a2644d8c11962d4ab0558561141a2229121a232471883304950a116e23c4d8cb11638c648ab0bd0c65c8db25c344334b715636c2e48d10205f3049f12a26c1e4a329c0951fc4497a29c668851ae324c305d92a17c6189b19629c438c91c63042f45b8e30f23249f16a1c6344449462e4a50bb1c626c2dc911322944f8b51925783247194230c3f8508c92546d8649363446588d0c114619c6188910e528af16a638204bd0a737c468c91c66782ac518cf2f464823cc919e2244b8cb1d408f0eccf17a18c45889284608951ae29c668b5132568e5)
(br 102
(k 8 22 0x4c8890bb0b9314931be33c618d70c118a2e4264bb1ae33c9d0d11961a25888918617a4e8cf29c37c6894214e3945c91e0e532c6f8811723448d0d10ea2044c8cf1861a2468d70d13046e8df28c14e588cb10220c438d10b2234478418c3284488488bb19e4982c4d110a244678c31764c86894655830cc518e244448a11ae2e4678a307910e35c5089b14630cab2b430c588c1176578688c318e29c3e87711e35c558bb2dc3446289315e31c5d96a38c162638e519e38cc9)
(br 100
(k 7 21 0xcb06f0e230c2b45e96e294478e531c31c718b72d44c8638e527c196528990b52544f8c31b42d4628e633c15a6386396e4b8658b714a2241f4b119e4881b44288d14a1a461916384688cf08b0ea30ce516a518678e11a22145b8b10ea5085988d1a233c728b516230caf04b95a2845e89f17e2bc30ca3057986448991c2608db)
cert_47_40))))
(br 114
(br 103
(k 7 22 0xd70c11f46a86497e22c17c288648dd1cc408c11aa192468d11ae548608bb26435c9d06e8ee3441ae598c11925486597e2246a89f0d1274304390d128ca515a0be22c6e90e1ba2ac3f85b0ca25c4688115a20c6a8529a235c6c95e0dd1522ac4c8710d223ca31823546d8ad17e588126599ba2fc558d91b62b4b70af0ee24c478d518236c5698e3142fc3a8811061f46a8d714a3244c99a17e25c4e8cd18a1d46888110637c4c8658c7294c3)
(br 102
(k 7 20 0x1b6608870e21a4498bd058982448609521ba4c82ccdb1c23e8d50d51b6384ad0499c22cc5f85995217e428dd1323445796e0c70f6144438b71524e86091a2fc2fc8909d18e36ca50c11b62942888725cc30d71961c2538708fa2fc6a85f87530c2dc708c11aa35ca91625586d8dd1ae344388bf0bf26c3449d1325c8234db14e264688b118e2fc6e8e10c32dcc50c7186648e3)
cert_47_49))
(br 113
(br 101
(k 8 22 0x528931362c4478c91b2354568bd19e1be608c506f9623544d86f87710e304a515a4586f8d909f10e528771aa34c7905f9b21be608c315a3446a94e15a1be538fe0d91be5289313630c18a5298217e37ca113223c6d8cf0d529c970d91be2b4538d31ba5d8678c31be2f42f46f94a23437c6994213e254b915a36ca90911161aa5088f1522fc608b90cf25c4d86e8d527c468ad0911aa2345f8a918230c688ad2946c95e13e2b4578831be34417e528ad1222ec548df2842fc9317a36cc7)
cert_47_58)
(br 112
cert_47_67
cert_47_76)))))))

end Case46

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


theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro p hlo hhi r hrp h3 h16 hx
  have hp : p = 44 ∨ p = 45 ∨ p = 46 ∨ p = 47 := by omega
  rcases hp with rfl | rfl | rfl | rfl
  · exact solve_one 43 (by decide) (by simpa [Nat.shiftLeft_eq] using Case43.cert_44) r hrp h3 h16 hx
  · exact solve_one 44 (by decide) (by simpa [Nat.shiftLeft_eq] using Case44.cert_45) r hrp h3 h16 hx
  · exact solve_one 45 (by decide) (by simpa [Nat.shiftLeft_eq] using Case45.cert_46) r hrp h3 h16 hx
  · exact solve_one 46 (by decide) (by simpa [Nat.shiftLeft_eq] using Case46.cert_47) r hrp h3 h16 hx

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3.result
