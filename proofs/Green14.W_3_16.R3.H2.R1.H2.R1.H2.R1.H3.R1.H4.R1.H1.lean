import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Proof of Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H3.R1.H4.R1.H1
-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1

def F0 (P0 : Nat) : Nat :=
  match P0 with
  | 35 => 0x3ffffffffbfffffffffffffffffffffffffffffffffffffffff7ffffffff
  | 36 => 0x3ffffffffdffffffffffffffffffffffffffffffffffffffffefffffffff
  | 37 => 0x3ffffffffeffffffffffffffffffffffffffffffffffffffffdfffffffff
  | 38 => 0x3fffffffff7fffffffffffffffffffffffffffffffffffffffbfffffffff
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
  · have hall : ∀ y : Fin 238, (0x3ffffffffbfffffffffffffffffffffffffffffffffffffffff7ffffffff : Nat).testBit y.val = true → y.val ≠ 35 ∧ y.val ≠ 202 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · have hall : ∀ y : Fin 238, (0x3ffffffffdffffffffffffffffffffffffffffffffffffffffefffffffff : Nat).testBit y.val = true → y.val ≠ 36 ∧ y.val ≠ 201 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · have hall : ∀ y : Fin 238, (0x3ffffffffeffffffffffffffffffffffffffffffffffffffffdfffffffff : Nat).testBit y.val = true → y.val ≠ 37 ∧ y.val ≠ 200 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · have hall : ∀ y : Fin 238, (0x3fffffffff7fffffffffffffffffffffffffffffffffffffffbfffffffff : Nat).testBit y.val = true → y.val ≠ 38 ∧ y.val ≠ 199 := by decide +kernel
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




namespace Case35
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 35 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 35 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 35 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 35 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 35 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem cert_36_0 : ClosedState 35 238 (0x440000000000000000000800000000, 0x400000000000000000000000080000000010000000000000000) :=
(br 67
(k 6 13 0x9317a658df156294648a31721a22e46f8bd14632c6c8a72bc1522acb90f66185e8cb11a2c4668d135c2a4304cd11a2943846b95a29cb3)
(k 8 25 0x508b91223345985b8cd1663249309112a61830cbd1261dc5095a1262f4508c917e37c24ca30a330c8905f9c235c488b32142fc6f870986126598c919a3f85d8c3166528518df16e2445095e12628c5d8b715e30c6888f18e274628c117e658628c32d432c588a11923046295605631c588579262dc658c13542543d8ad1a22345b8cb3642e45287b18a2c44886f8911cc708ad16e15e598cb0c924c264a30c930c324b50cb126384558a135c2e4708c9364669160de2d4648d70ad24c35c5b8c91ec558448d130c274bb06a9962dc56857284668c520c2bc4988d12e3544886f8d522c354649562dc284ad09338431c4889a15a538618a31a2384279120e12ac3549314e2dc5690a17630ca50ab1aa31c5b8c31c2418c118a1a22746a8c11222ac5f996186668618e11261c4508c92f42dc659b23e8418c30d91c24885f8c3192458b1089106364708ad1ec2e461946304628b514235ca9))

set_option maxHeartbeats 8000000 in
private theorem cert_36_1 : ClosedState 35 238 (0x440000000000000000000800000000, 0x400000000000000000000000080000000000000000000000000) :=
(br 64
(k 6 17 0x3a9562b4508991961a43c8a91623645c8a30c517e3546c8cb1ae458708af162354648d91564384585f14a1ec3b8bf196618cd)
cert_36_0)

set_option maxHeartbeats 8000000 in
private theorem cert_36_2 : ClosedState 35 238 (0x440000000000000000000800000000, 0x400000000000000000000000000000000000000000000000000) :=
(br 103
(k 5 13 0x1562cca517e15624c7d16a1ec638648c114a2cc8716e28c618d7)
cert_36_1)

set_option maxHeartbeats 8000000 in
private theorem cert_36_3 : ClosedState 35 238 (0x401000000000000000000800000000, 0x4000000000000000000000d0000000000000000000000000000) :=
(br 104
(k 5 13 0x17e28c658b90c724c5e8b71221ba418a10a323428c5b8e92242dc4888f1ba25487)
(k 8 28 0x2fc658a70ee27c304ad0c91ba4a8b71aa2c433c6e8ad14e2dc9105d97e374748fa18e2fc5d99a19a2c4568ab16e2ec6e8cf0fa16e4894217e334748c937c25c748cb0ca31c3a84e97e3745e8ab0bf15a1ec4e8ab24cb90598ad1be374638b713e2fc670669424e8b10d21f4488bb2a41263985d19627c6a8b70a11ba274b90bf1723544883b10a3045b8961ba2a85689916e3c86e99216e2446e9522c45d82e44e97e324508bb12a27c748911ba3e8cd22c09932c5497e204608c912a23c5087b14e3a4668458c119a5989117216a4f8dd08b16612c478e919a2e43b8dd0c215c2b4a724c2d45f8cb192244598951426984e8cb1822e45a89513e558bd21c12a48832c7d1565f8b512e2ec6a9460cd254478a719e27c3b8cb12e34c13e438731921dc588cd2d42c45d8b71560cc398b50ae508dd20c374568b517e2ec518c117214621cab1d2468338790c12ac748691461ba33c348b513a4183a8a134c89))

set_option maxHeartbeats 8000000 in
private theorem cert_36_4 : ClosedState 35 238 (0x401000000000000000000800000000, 0x400000000000000000000050000000000000000000000000000) :=
(br 115
(k 0 0 0x0)
cert_36_3)

set_option maxHeartbeats 8000000 in
private theorem cert_36_5 : ClosedState 35 238 (0x400000000000000000000800000000, 0x4000000000000000000001579a01040002a5000000000000000) :=
(br 106
(k 5 14 0x668ab1c619238c488c111231c6b0ba2545f81585f1524f8b10a10f61dc17c731c61c64788918e61893)
(k 8 19 0xab1ce28c8f0668df3046994e24c156608df314304478a70e32cc6f8af27c2ac950a30b224c3a8bd13e37c528952242ec718d318a2ac578e70c1112358df3240e73242b1261be2f8b515e1a6528cd28438c37cc51761ce6486992a1a62ac7194217624ca52c4334738c50b728c3149305d91e2245793e16e509520b123c4a86f87317a254669421be488284df2ac598a70a928cc30c51a616e498b108930c324ab0b127cbf0a712a18e618ab1c61765986f8c31c6648449821826291a0b3304518cd12a13e3348f18a284588608c538c618638a51522cc648cd18a6f9020a112a27ccd1122ac718c50e31a62645494a08913e28c5885631c371820b1294648cd17c0df2844a992264518c71122ac608e318a3986497a12e28c4f8bd1622ac2f44b8a313e698c724428c608558e323c638b318a2fce704a9be39c38cb730c7b))

set_option maxHeartbeats 8000000 in
private theorem cert_36_6 : ClosedState 35 238 (0x400000000000000000000800000000, 0x4000000000000000000001559a01040002a5000000000000000) :=
(br 109
(k 7 18 0xb123c498d51c62fc2c49f14a15e4e8ab0610d22fc314a925c4a8618b312e166668a910a1dc5e8a515e38ca10c1166354990bd18a5382f8931c629c5f8c51824682c4619a637c5291219a2bc448bd146152294308d523c37cb318a38c81)
cert_36_5)

set_option maxHeartbeats 8000000 in
private theorem cert_36_7 : ClosedState 35 238 (0x400000000000000000000800000000, 0x4000000000000000000000559a01040002a5000000000000000) :=
(br 116
(k 7 21 0x264598b11862bc4b89117a2d434c950b51624781b4cd1a6508478951862fc6a9460af13227c558c534c5e8db192448668d313e23c34cb11562f4628b712e36ca50c929c1d4668a3122294c10711822ac588db2341ac698a51562f4618c716215e4882e8892841421accd2346d8c50d318a6090208931c158930931b6508c118a5481bc4b8a313e23c488c73341a650952314468234cd18a354771922ac6d8c11622f47b)
cert_36_6)

set_option maxHeartbeats 8000000 in
private theorem cert_36_8 : ClosedState 35 238 (0x400000000000000000000800000000, 0x4000000000000000000000559a00040002a5000000000000000) :=
(br 92
(k 7 23 0x1222a4718df27c648328c91cc39c7b0e71bc5f8668df23c2bc9714e31c2fc6d8ee2f474837caf17a314649561d236ca506d8bd3342f8c512e2ac6a9460bf11a314538e715e38ccd24c36c478a71263a45587514a314739420df19cc3)
cert_36_7)

set_option maxHeartbeats 8000000 in
private theorem cert_36_9 : ClosedState 35 238 (0x400000000000000000000800000000, 0x4000000000000000000000559a00040000a5000000000000000) :=
(br 69
(k 6 15 0x324c10b317e2e4c704898e618354648b114a314a118e2fc284648c31dc3245d8bf2bcdf0629be28c488528c3254739a60a22845785b0de2fc618b91ce34cdb0a717236c34ca116618264863962748cd)
cert_36_8)

set_option maxHeartbeats 8000000 in
private theorem cert_36_10 : ClosedState 35 238 (0x400000000000000000000800000000, 0x4000000000000000000000519a00040000a5000000000000000) :=
(br 110
(k 3 5 0xd3182324748b1)
cert_36_9)

set_option maxHeartbeats 8000000 in
private theorem cert_36_11 : ClosedState 35 238 (0x400000000000000000000800000000, 0x4000000000000000000000519a00000000a5000000000000000) :=
(br 86
(k 7 17 0x1ba22c618b131c6f86f94a3144985485a8bf24c31c2e8bf2641eca50e7254488618c72c4d30d31be16c3493e07b11225c639a623c598db1ba748488d516236c34cc328c37cb90509a638c6d97a17a36c4289113a39ca70e71a627c6d86d94a37cc1)
cert_36_10)

set_option maxHeartbeats 8000000 in
private theorem cert_36_12 : ClosedState 35 238 (0x400000000000000000000800000000, 0x4000000000000000000000519a0000000025000000000000000) :=
(br 67
(k 7 23 0x8f17229c0db2bc608550de2645a8a30ac2f8518db24c738c33342cc5f8a112a1ec5285191e1cc558608b315c3786b18a13e28c5f0aa0bf3a44c8cd24cd30d319a2743d89911e354738a516e5885c8e9192234588d51ce6e828cd338c1b63046199a3246e8e32f4568508bd1921444b8991722fc2ac6a8c311e28c718b918a2fc5f0c32b43245c95e3a4df)
cert_36_11)

set_option maxHeartbeats 8000000 in
private theorem cert_36_13 : ClosedState 35 238 (0x400000000000000000000800000000, 0x4000000000000000000000519a0000000005000000000000000) :=
(br 65
(k 8 21 0x9318e27c4a8b3192284618618bb1923048f0ad18a3986090e0c92f4df11a07312a3245987b0ae28c5d86d34c162478b331c34c56916314e70b10c323c488b30912545099a13a24c558a11621d4618618aa29430c9113e19239c8d0c52b4458518971422446f8c321ce308b13e224558e317a244518c10c91a638ce72bc284738608e322c568b11266a850863926182538ab0c31262ac4f95e0d52bca318a2dc5e8c93a41822f8930c125c4e8ad1c62ac738628c12ec6f9b60389a62cc718b12b45b8d51d239cdd)
cert_36_12)

set_option maxHeartbeats 8000000 in
private theorem cert_36_14 : ClosedState 35 238 (0x400000000000000000000800000000, 0x4000000000000000000000519a0000000001000000000000000) :=
(br 62
(k 7 21 0x172618c91d22b46285c8bd14e354508df16230ccd05f1863546d0d51d22bc910df14e2b49d0a516228c628c92a43344185f15a3146a8df3041862c4cd14a2bc608ab1be6386d8930e9334518c70cd1926a86a942428558b91861be438b118a36c649c61c630c408ad1221ac4a8a10cd29c55817ccd21c6285190a354334931b67382543699a37c638a7182314bb0af14224c738bb1d25f8dd)
cert_36_13)

set_option maxHeartbeats 8000000 in
private theorem cert_36_15 : ClosedState 35 238 (0x220000000000000000000800000000, 0x400000000000000000000400000000000000000000000000000) :=
(br 101
(k 5 12 0x1722c4ad18633c608c90df14622c6c8c90f618c7d0ee29c4b8d3)
(k 8 23 0x33c278b31a229c6389f24c2d4a10b72bc6986f87713624c358c91821be5194a19e1ec4d8c11922fc4f97a09f16235cdf1763246286491e3846091a0e12bc508bd0c524c5885b8af126344a51522d4ad0c31a22d4508c519225c538cf13e23c3145e94618a5885e8c114a314ad0df35c830bd1be2a4708c10c118a5685e97e2e46b8c91fc2d4628bb1ae2f4648a314220c689b217e1c42b44f1ae0da518688f21a229c6394a2c42c4df0c71be3446491214a618a90df2e4699161b22f45789f0bb1922fc890bd284688df19e2cc6190e13e35c0630d65c8d935c638c512e294b71621ae2dc6289728c28c588c913a4786b9be16e35c648c51424386f9662d42dcc121415a3c89118e30c274bf13e34c6b8568cf2c42fc638b532417e5b8a13646f90206798231c6189117e2acaf14227c33cb10d1214628e107114a31cbd09f2e4648628c910a37cd70ad3647d))

set_option maxHeartbeats 8000000 in
private theorem cert_36_16 : ClosedState 35 238 (0x210000000000000000000800000000, 0x400000000000000000000420000000000000000000000000000) :=
(br 66
(k 5 12 0x34c5b8ad0a72543b8bf0a722424cb10b91ba5784d8ad3146c8cb)
(k 8 25 0x14e2cc4f86a8c117a4e8d306e9662f4698a717e16e6792a1aa51834cd514e374b105189d32c6086d1aa314618fa0cf24c5e8bb16e528608b117a578374b317e29cb50cf14a314608b51b21262d46689718a33c951924184f8b719e6f86c89d1a6568678bb10e25c4f8a71062944d86597e0c124cdd0a51ba3e8ad16a5481922f93a2b46c8cf17e12a538a31762bcab0629821e44e8d317a1962dc628c329c1a44f8c333c29c679561566f85e8ad2bc5f9020872cc5687519a30c4789714a33c33ca90d52ac6986594e11e588bf1be2ec2fc6795e3247f0bd0b13746c8790bf17a3643c897254538354cb1662fc6519215a3744a8d50f22c46c86a9463e84e98a14e3145696e15a6f85e8dd2bc6691614a2f44a8c91be374364ad1865c8618b918a3745986195e18a6791a1262bc4686294a3545686f8d52c42bcdd0d515a374d30d536489))

set_option maxHeartbeats 8000000 in
private theorem cert_36_17 : ClosedState 35 238 (0x200000000000000000000800000000, 0x400000000000000000000435ae01140002ab000000000000000) :=
(br 84
(k 5 16 0xd50c939c358970c91dc478931421866287394a3a42cc748db17e4d8a70db2ec5a8c7)
(k 8 24 0x1a23144989f0de39c1566488f0a624439c6a8971225d82ac5d89d3243885e192408448591a21c42f8648de2185b8c524c618ba15e214488b312605e25c3a89122439c810c52d44f0c512e1bc4989d1820e7126598d113a4f84f92230c224bb1ac18a25c57893354688df2542144b88118e24437c9516a30cbf0af13e3446288f16e1b45f9d20c51866a8598d512a688354b32d45f8689d2508448b71d230c628c111e19239c9b0c52ec498811aa51837c5b8c70d6338c11261be5d8344d51be2dc6095e1764e94a0df2fc7487495e31c344970e927c2bcd50b518a31c932f418a3244f8b511e2f4d509537c2bc528c51aa5182f4638ce2bce90bb2842d45e8e92fc1a2578d51be2fcc109f0d523c738bf30c7d0c113e2fc618a30bd17e748b729c37c5e86f8c121437c6491e3a43a46f89d14a4d8608e91862948d0e91be294810bd14a304a316e284db))

set_option maxHeartbeats 8000000 in
private theorem cert_36_18 : ClosedState 35 238 (0x200000000000000000000800000000, 0x400000000000000000000435ae01040002ab000000000000000) :=
(br 88
(k 6 14 0x16a3a46d84d97a2345d8ce1ce4e8748c72bc36c5e89716624c629420af37c7497e0bf18a6f8e930c2bc6a9460e737ca7)
cert_36_17)

set_option maxHeartbeats 8000000 in
private theorem cert_36_19 : ClosedState 35 238 (0x200000000000000000000800000000, 0x400000000000000000000431ae01040002ab000000000000000) :=
(br 110
(k 6 11 0x629820d63389d0db1d4688c30c32bc2dc508a90c112a36c770bd27c688c30d51d24892616e2fc6389714e18e579121422bc5f8b313a2f4b1)
cert_36_18)

set_option maxHeartbeats 8000000 in
private theorem cert_36_20 : ClosedState 35 238 (0x200000000000000000000800000000, 0x400000000000000000000431ae00040002ab000000000000000) :=
(br 92
(k 6 15 0xe71b61ce36c8d14e13e2445d8c515236c6b1d2254304639ba0638e723cdb1761bc748951ba5286d86b1be618324df1d25e8324af16e30c628c117629ca30c314a31ca1)
cert_36_19)

set_option maxHeartbeats 8000000 in
private theorem cert_36_21 : ClosedState 35 238 (0x200000000000000000000800000000, 0x400000000000000000000431ae00000002ab000000000000000) :=
(br 86
(k 7 19 0x738df06f95e2ac4f8971ce3746397a1261cc558893545a828c6718224cc50a31d239c3448d16a35415e688ae18e6291e1b62945a8e71aa37c6286294631c9b0c718a37c6e89b1265b89d0c317a274bf0c11be1dc4d8c511a31ca904989f13628c6a8ce274b1)
cert_36_20)

set_option maxHeartbeats 8000000 in
private theorem cert_36_22 : ClosedState 35 238 (0x200000000000000000000800000000, 0x400000000000000000000431ae00000000ab000000000000000) :=
(br 69
(k 8 20 0xc92342b49b1ba6d86e8db37c36c4a8bf29c12a36c4f88d14e6f85295a23cd10c111e2fc5e8ad1be738528a71922dc639260b51361f44f8ad1be234529a214a6d88f0db29ca30dd17e39c6f88d30c16e30cdf18e6285b86e98225c5a8ad1722944d8c318a5485b8c11be374b30c50c61cc278931522ac4d84e93e15e4a8b335415a294629aa2dc6e8d114e1925e8638c936c3246a95e1b6549d20b31927389512e2b44f8631262d4538dd17e1aa578bd0af3a4374499861d2354a30d52a4b1)
cert_36_21)

set_option maxHeartbeats 8000000 in
private theorem cert_36_23 : ClosedState 35 238 (0x200000000000000000000800000000, 0x400000000000000000000431ae00000000a3000000000000000) :=
(br 63
(k 7 24 0xb318a374528bd1a27485689f18e278508bd1ac4a8a30689d23042e8a323c4b8a70b31821aa2ccd114e2242f4598c73742246b2bc1aa578a918a374bb0ad0e90ea234d10d2618749622e43a46089712a28c599b60db2845e8690e62a45c8c31ba3a4df0459be2b44a8d11821be4f8458c128c6a82f8a71b65586f8d52ec24c518b92bc29cc339c36c4488118e2cc508ad0ea2a4748bb0e92c439c569865f8c9)
cert_36_22)

set_option maxHeartbeats 8000000 in
private theorem cert_36_24 : ClosedState 35 238 (0x200000000000000000000800000000, 0x400000000000000000000430ae00000000a3000000000000000) :=
(br 108
(k 7 20 0x6289f0bb12e3445c8b11421ba3e9d22fc2fcad0aa14e314598d12145b8599aa1aa448ce09b2fc468b11722f41aa0696a29c688dd2742dc628ab17213a538628c316229c8f0bf2cc274bd1a24585b8bd12a2cc5a8db1aa648e7)
cert_36_23)

set_option maxHeartbeats 8000000 in
private theorem cert_36_25 : ClosedState 35 238 (0x200000000000000000000800000000, 0x400000000000000000000430ae0000000023000000000000000) :=
(br 67
(k 7 19 0x5a8d117a6a8c917e182244b312e1aa5182fcd1192578a703446293a2bcd52ec16a3148b15e304538bf3a4354748bb1a239cd906c9aa27c5d8c51662c4538e730c1522f8951a228c3b88f1362f417cc914e3a4df0df02440d354ad15e3a42cca52dc37c508d916e3045985b8e7294749b61aa27c688a51b62cc2ccbf0c52c45e85e9b22dcdd)
cert_36_24)

set_option maxHeartbeats 8000000 in
private theorem cert_36_26 : ClosedState 35 238 (0x100080000000000000000800000000, 0x400000000000000000000607800000000000000000000000000) :=
(br 70
(k 6 17 0x2943b8588c315a3043048714a1f43c8bf0c12a42a43b87310223c648fe354e50b11921a46a8ad0e21ec6098e2e4738bd)
(k 8 29 0x618cd0c61c4830951dc528bb0f616e4988f05987712a668254612ec368d50bb13c589360b72644087114a30c2bc5290623c638e60cd26c638bd1e432c5287d18e30c588c91fc2f43c86115e2c44c8c725c1bcd105296630c308c70e52c46a9461ca32c688b12fc2946a8b30508c213c3987717a5786b17e25c3d8b1186132638d12b415e7291238c1a24b8719861bc38ccd1926082cc5d8cb1aa324af0f21862c47f09914a2b46192e344394668a11aa518c11c64382b46089709e2948117e1dc63857962394d30589a62cc5e8990e229425c518c70921c45d8b31fc6a8d118230c658e327c0e62ecd310e0c61c47918e1f431c5d92e3046597215a38c0f8a513e2e4378bf0a1182698c729c284578930e22dc30ccb12a1ca334d518e29c30c5f8bb1aa4c8e30d528c354a50bf2c4a9))

set_option maxHeartbeats 8000000 in
private theorem cert_36_27 : ClosedState 35 238 (0x100000000000000000000800000000, 0x400000000000000000000607ee01010000ba000000000000000) :=
(br 66
(k 6 13 0xc118e09f156304c71a2738b112a2b42ac538ad17a0b131c5d8bd2bc4d9ca18e38c728c93142b44c8712fc0e32bc628bf304e1)
(k 8 22 0x27c4d8c530463829cc118e398a312e448638c30bd25c25c478c327cb504f9822ec27cb512e30c911320e71c2638bd23431ca10538c5304950488b529c2d49912a17e5185e92e1c631c468951322dc628911a23e8498951322dc5f9361662344c89b1dc344a139417672824c3194e608478b328c38c9713e3145b94a0e131c5f8bb17a1824d85a8bb17a384a70c9394508952bc0fa638394c71c6578bf13617e26c6d16618e4b8d10e516a5186192227c528e12c430c31c7192216c30ca116226c498d112a12e528529c2568304e714a3244a8bd18a1922f4a30c238c192499ca17a38c4c89b12a5785e9c255814c568a70a13244b8b70fa154628a31c26385e89f15a24c718b313634418e5689b1123446f0b518e38ca70e714e628738c5294c10c918a28c578bd0c21ce708e32ac30c138c911e1f41f4638a614e24cad03e9923449714a18e344a10c9162314ab3948b))

set_option maxHeartbeats 8000000 in
private theorem cert_36_28 : ClosedState 35 238 (0x100000000000000000000800000000, 0x400000000000000000000607ae01010000ba000000000000000) :=
(br 106
(k 6 18 0x1ca558b51623e8af0c31c63445d8bf1cc2fc2ac7112a488c51361ca31c3086f16a1c4628d1214186638af0af214489420af31c5a86d1a213642863922468a50618bb0fa6393e1861ca508718c31765789b22c738e1)
cert_36_27)

set_option maxHeartbeats 8000000 in
private theorem cert_36_29 : ClosedState 35 238 (0x100000000000000000000800000000, 0x400000000000000000000607ae01000000ba000000000000000) :=
(br 84
(k 5 16 0x2ac618b531c728e313629c5b8950e32b45f8e10c330438c6a98a186314a5)
cert_36_28)

set_option maxHeartbeats 8000000 in
private theorem cert_36_30 : ClosedState 35 238 (0x100000000000000000000800000000, 0x400000000000000000000607ae00000000ba000000000000000) :=
(br 92
(k 4 9 0x598c516e2fce51820be2fcc70c727c394ad)
cert_36_29)

set_option maxHeartbeats 8000000 in
private theorem cert_36_31 : ClosedState 35 238 (0x100000000000000000000800000000, 0x400000000000000000000607aa00000000ba000000000000000) :=
(br 102
(k 7 22 0xc10de2ec930bd1821dc398bb1c23247388f26c3045c8b318e5185d8c72d431c7295e16e1343a8b316a31c6892e1766a85d8af17a26c708d12642ec608d51a2394a50c717e2bc7089b2a4314728e718e5684d82f493176608ad1a20d1182468991aa358598bb2949f0bb15e3945e8bf15239c688a51aa508e3)
cert_36_30)

set_option maxHeartbeats 8000000 in
private theorem cert_36_32 : ClosedState 35 238 (0x100000000000000000000800000000, 0x4000000000000000000006078a00000000ba000000000000000) :=
(br 105
(k 7 17 0x12a38430c7091e182738638e10ee314d50c311e4d84a8bb1a22dc9707715e2844d8971ce3349f0bb17231c4b9320d123c568cd0d62a45d8e118a354a50c316e2647084794a26c6a8c52242bc688c513e558548b70be344528ad0ea16a2949f2c40b11aa2495a1ac298ab12e19c3445886b1aa3146d1c21ce378cd22c16a3145c86f156264a70ee384588d509f2fc4b85495e428e5)
cert_36_31)

set_option maxHeartbeats 8000000 in
private theorem cert_36_33 : ClosedState 35 238 (0x100000000000000000000800000000, 0x4000000000000000000006078a000000003a000000000000000) :=
(br 67
(k 7 17 0x8f16e344628bf0d11b45c8970be1525288b0971564f9a60da2345f89f15a60818a59899152498e114a2346889f0bb1a25b8e70c51c22944f8e71a2358699aa38ccd0bb16630c0b30acc92bc478a9126294588b70b314a688d50af334e5)
cert_36_32)

set_option maxHeartbeats 8000000 in
private theorem cert_36_34 : ClosedState 35 238 (0x100000000000000000000800000000, 0x4000000000000000000006078a000000001a000000000000000) :=
(br 65
(k 8 19 0xd51662d4618a50fa09734c264588a731cad05a8c9186638499a625c8f05698e7181923798e34ca30c70c31623145a85d34c4f02ac61916638588c534c5f02d48b31c18e5087710a39cd31464f8638d30e335430ce70b527c5b86a92a1aa24cad04998e598ab2bc1a64989b1c230c7388719219221c3685d15626c4f8952bc34434966608b909f12e29cbd0699263445b89b15e15c738d517a38ccd0c510e2a45a89b0ba2dc688b31861562845889b1aa2a45b95e1923146891e16e2bc4d8e3334e5)
cert_36_33)

set_option maxHeartbeats 8000000 in
private theorem cert_36_35 : ClosedState 35 238 (0x100000000000000000000800000000, 0x4000000000000000000006078a000000000a000000000000000) :=
(br 64
(k 8 24 0x611463345f85f88d15a718498e7186489820498e7334c51c630c128a714631c7902cc5b18e3c8a712238c518a515408d24c508e710628c5f8e3334538c314a304670c51823984992e1c623c5587191a2dc528e12a417e628e715628c548a71c22944d86399238c850598e3334508718e108a184438cd1261944c95a1c64f8952bc334618a718a5e8578cd1c66a8578ad1aa314b10c70930be2e4558992b4708d50d614e3846a9122545284a8a52c4669a615e1825e85e9121c623c5595a17e2dca114a1925885f9aa1862b4588c118a354870ab18e38c438a3214e5)
cert_36_34)

set_option maxHeartbeats 8000000 in
private theorem cert_36_36 : ClosedState 35 238 (0x80200000000000000000800000000, 0x400000000000000000000740c00000000000000000000000000) :=
(br 66
(k 6 17 0x3242cc2989f38c4a85c8cd29c14c3c8911d430489099192378710519c629ca9047972324db09b0de17c669161721825386f1b62d46890e37c568cb)
(k 8 23 0xb914a0ea18c648830bb19e488c12f453826ccf1321865e8831b4172284cf18238c38c9320426c5b8af12620c478c914e1923692a15e1bc3986b0fe32c28c810f624cc706794228c4989517632c33c911821724c85c9c63b8304bd19a23c4988119e324304a71c64f8ab05c94e2ec7189f14237c678ad2cc1d4598bb15e2b42b4a10bb25427c508b329c559521c62cc5d8bd19e31c568498e318e4d83b89b28c2eca10bb27cb505e9061dc2b4ab14619e4785e93631c4f83c8c313e2b4a114e12a578a916638c15a518c11765a91205b97a4489314e2ec718244ad1923f85a93e16638cab0ad1925484088f1462acdf19a4584a89f09519a538608d60ce2bc9116a1822bc638c91963f8268cb24c1443b8831661c447879146449a20d12dc5189f1be2a4649b60da26c578c91422a438ccd0c129433c718af27c318b309317632cb50cd22c2cc529561962bc669a236c87))

set_option maxHeartbeats 8000000 in
private theorem cert_36_37 : ClosedState 35 238 (0x80200000000000000000800000000, 0x400000000000000000000700c00000000000000000000000000) :=
(br 114
(k 0 0 0x0)
cert_36_36)

set_option maxHeartbeats 8000000 in
private theorem cert_36_38 : ClosedState 35 238 (0x80000000000000000000800000000, 0x400000000000000000000700fe00020000ee000000000000000) :=
(br 111
(k 6 16 0x9904d1b62dc7714a2f42444c8bf1864d86192a1864786d93e17e30c5a8dd172578548b91222d45e8af20436c618c728c2c4528bf17a1c46d86d91224436c2989114a2f48105998a31c5e8f228c8b0db29c23ce1)
(k 8 18 0x162384c71922fc6196e1761cc4a8718e51ba31c5292618e2ec770c312a3945c91e1c24e8648e329c2ec9f05d92623c5398a6086486488d13a5b83307089247847889132718b30c11722d49f0648c331c7189d1722d4a10509ca38c7094e518708b30c230c2c4718c118a6389b0c711a2843089b1662e45f9461ca28c6396a568324538c518e2fc6e8e5186608498c314216cad06395a5a8708c11c62945c8b528c589520c519229ce312a15e2fca917a1c66189f06489b38c598609862c43885f926186468e131c186569ca186374bb0e117a324b70509ca1923044998e274718a91223844f8b528c8b0c51263242a4628730a923c152568b722ce517609d152729320a518e224e517629c598e328cdb))

set_option maxHeartbeats 8000000 in
private theorem cert_36_39 : ClosedState 35 238 (0x80000000000000000000800000000, 0x400000000000000000000700fe00000000ee000000000000000) :=
(br 85
(k 7 17 0xe11861163945f8db1c26f8628bf1864789316e1c22945a9462441766f93214a23c6288917a37c6e8c31326085d8c11be2cc488dd052538374bf18631c608c50df28436c6e93e5485f85d9821ac518c31622d463889136578e3)
cert_36_38)

set_option maxHeartbeats 8000000 in
private theorem cert_36_40 : ClosedState 35 238 (0x80000000000000000000800000000, 0x400000000000000000000700fe00000000ae000000000000000) :=
(br 66
(k 6 14 0xb131c6d85f9ca1b65c85c9ba16e1c4468a90b33945a8b117e36cc90ab172324e107098e71836cb317627c558e31723846498a08f384528b913218a3986b13e29c648568c917629ce30e1274c1)
cert_36_39)

set_option maxHeartbeats 8000000 in
private theorem cert_36_41 : ClosedState 35 238 (0x80000000000000000000800000000, 0x400000000000000000000700fe00000000aa000000000000000) :=
(br 62
(k 7 18 0x5895a2fc478931361562f45d85d9862a44f89d11e26c589c21866f85e8c70f2284728a91c26e86e8e11462c44f90a15630c728a71363844985331430c548b51366482a4e513a18a3985d8f22bc428c91ba6d8478c519229c618af0c118a23c4f8bf1c2638b11b6374e3)
cert_36_40)

set_option maxHeartbeats 8000000 in
private theorem cert_36_42 : ClosedState 35 238 (0x80000000000000000000800000000, 0x400000000000000000000700fc00000000aa000000000000000) :=
(br 101
(k 8 22 0x18a38c5f89910236c728a915a498528c91c23746d8e3102538648bf1c23749506398a3246e9360e515a19c931862a4718992ac3046393e1ca31c6e96614e27c4d8730a9254619be05f15a4989917e18e2c4628db1924d96a18a2a44f8548df304314648df152368b51c61ca26c588b531c7091e18231c5889f15a2946e85d8b138c5487919230c6d8e506d0b21e4718c7186478398c31ba598588db37c13a2a4c11be709160c63844e8ad1c61c63e8b50491c64c8649661924f87195636ca30bb1be27c3b8a30ca26cb9)
cert_36_41)

set_option maxHeartbeats 8000000 in
private theorem cert_36_43 : ClosedState 35 238 (0x80000000000000000000800000000, 0x400000000000000000000700fc000000002a000000000000000) :=
(br 67
(k 6 15 0x18a2fce31562b45a82b13e2f4c10a311e2844589b1562bc598648b3146428608a113628c7d394136314619ca1ca5d8608e522c4f8b3162384cb0649ca6e830c659ca6d8658628cb13a29cb91b623c2a4ab112374df)
cert_36_42)

set_option maxHeartbeats 8000000 in
private theorem cert_36_44 : ClosedState 35 238 (0x80000000000000000000800000000, 0x400000000000000000000700fc000000000a000000000000000) :=
(br 65
(k 8 21 0xdb37c186314df0c3264314408a51662e43f0bb14c2e9ca23c394b71921ca37ca305d8c93946f8e122c37c628e10df2b4850a31ca2b45c8ab1763144e8df3042f44587d13a17c2dc5690a36c548c518227c30c548c11922845191e17a2b46293637c7098e0c929c63831cad2cc4f8b71722c44a89b13a2ec6f95e186264588db0c31cc5789d10a2e4438bd1c26e8628bb15630c528db19216e4f8608ad13a28cbd05688b1c26391a21c30c578a30bd142384c71b63e8b11ba718378c31261824e8c518e12c2b4628be1323848713636c5882d8791365c85287d38c31cb70df374cb)
cert_36_43)

set_option maxHeartbeats 8000000 in
private theorem cert_36_45 : ClosedState 35 238 (0x80000000000000000000800000000, 0x400000000000000000000700fc0000000002000000000000000) :=
(br 63
(k 8 23 0x548a710e6583088b13a718ab0bb1ba3582eccb1dc5e85d8c328c1c6658bd20c2f4448a723c5a82a4538a2054558b52fc528c50a727cc10bf08f106214e31362c45d8db1961964f8498a9374304c331c3744989917226c6d8a3030982274639961565a8618b918e5f86395e15a32c8b39430c5f8bd0da1dc528b913e224628db1461ba5d8c70cb1b6459be0ad15e22c22ca312a2244e8e515627cc10a330c26c4989511628c4f9062c43948f1be1be2eccb1ba708c9)
cert_36_44)

set_option maxHeartbeats 8000000 in
private theorem cert_36_46 : ClosedState 35 238 (0x40100000000000000000800000000, 0x400000000000000000000780040000000000000000000000000) :=
(br 69
(k 6 23 0x3544a88d1c20be14c4c86b1061dc468d71cc4889b0d72942ec8f1ba2cc37ca70c71be568b50c91c223c3a85f1362cc6e8a52e435c598a321c3745796e0c72b4518b730c2dcd9)
(k 8 27 0x2487516631c9903289217c3a879182498708f613228c598fe06a95e498991961fc6f8c115a428648af1065885c8e118632c6492a0691861f44a99235c5c8618b6384a506b98232c518c71c22cc5c8af16237c9b0e11be32c6793a136254b50e10e12bc308b514a2746f8cf2442d46f87b122294638cb19e478c50c31be33c6b91a18628c478991726c8568c315e37c628cf2dc08d0aa2b4850e61e45896e33c6c8df3743745b85b8851b22ec9b19631c348c50fa354488ad0c90cb33c6c8bb1aa5786a96a35c32ca528419e5d89311e31c488b91aa294708499661461066f88f2bc6e8d922431c418cb186304468b51ae2cc5d89b126374374b70c32442b4478a11ba5294e17635c528d519e15a5982495e32c2bc658cf1a42ccd90dd2dc35c528b72e4628568cf30c87))

set_option maxHeartbeats 8000000 in
private theorem cert_36_47 : ClosedState 35 238 (0x40100000000000000000800000000, 0x400000000000000000000780000000000000000000000000000) :=
(br 102
(k 4 12 0x4c87d18a1d46b8b114214a30c8d1722746e8e1)
cert_36_46)

set_option maxHeartbeats 8000000 in
private theorem cert_36_48 : ClosedState 35 238 (0x40000000000008000000800000000, 0x4000000000000000000007841d0000000000000000000000000) :=
(br 112
(k 6 17 0x2e46c88f0d92243d8b30852345289d0bf354628921b235c4e8a70f62246d8df17c3545a8d914e36c6f8ea1b6314568b31be458b10d91ae2fcaf)
(k 8 26 0x5e98228c3b8d930c47838cc313a2a4479122944a8a115a0c135cd5097126304478a51aa26c2f46c8a515a438618bd38c35c6f2e42e4508ad214304618a12ac354558a71862a4bf0268971c61e4a111e2542644b8ab30c274268bd0f22645686f0e23e8498a30f61dc6c9ae0921a4284ab1c63043090e658568d514232c354bf1721865585f88f3648b0619462b4284d51961862d4528891b6558d92bc2ac2e8498ab3045a8a715a0db1aa4d86f15a658568a730c2946184d1b2579060c33046c8ad0c315a658bf2cc234116578de2fc264930f628436cab055942264cb0b92ccc70d71662fcb10c315638c478711722b4608b10db1566398a0ad38c3546d8f618632c7192e23c52889162142558718cb21432c6d8c520c17a618d5156284629721b62245c8ad2ccdf))

set_option maxHeartbeats 8000000 in
private theorem cert_36_49 : ClosedState 35 238 (0x40000000000008000000800000000, 0x4000000000000000000007841c0000000000000000000000000) :=
(br 100
(k 0 0 0x0)
cert_36_48)

set_option maxHeartbeats 8000000 in
private theorem cert_36_50 : ClosedState 35 238 (0x40000000000000000000800000000, 0x4000000000000000000007859e00200000e8000000000000000) :=
(br 69
(k 7 17 0x30c628a10c91562a44d85f0de2846288f2e43246288f15638c4d97e2ec2fc4888913238c3e8ab12a2b45288d37c1765c8b11122b4468a913631c509aa17a1dc5789b18a2b4e10c51862642bcd51525b8708c50972046a8b918e1122a47095612e224468ad156354538af284db)
(k 8 18 0xc91322e46185f8e31925185b8c11aa264719362c438cb52f42d44d8b105c9c23545e97617e324c30244bf17a23ce11765b8c709911228c4789b1aa718324bf16e38c63956498628df16e26437c2b8bf16e5c8d516a2442ec6f8c7162324ab2842347089d11e25c638ab1be2243544c87915638c5c8bb284db0618c72f430c931425686a8950e32e45b8589361aa1c45b94226431c5e9b61b638c5886d94230c6a946186708638a11aa5695e06397236cbd15e1be31c718ab2b458825cdb18e1bc6487b0c71925594252836c930bf16e36ca114a12626c588c317e3846d8c92bca90bf1c62ac468b71b62b41c2568bf19237c5b8991825e86d8b7122314a106395a28c5a8bb17e3246f8a12bc274718c12a4a7))

set_option maxHeartbeats 8000000 in
private theorem cert_36_51 : ClosedState 35 238 (0x40000000000000000000800000000, 0x4000000000000000000007859e00200000a8000000000000000) :=
(br 66
(k 7 20 0x991c21e4558a92e44d807e6a83105214c5497e264950f61765087089d1522844487b1622acc50708b9314b70e129c384294628d5284639b61b63145b8bd1921c23d8508c914a2642588d17a2dc6d8c522c5385d9366f8708a71322a45086a9922bc6d83b8af14e1922848b37c7d09911629c268b70ca3143247d0a137c489c61561bc5f89317a38c6488909b254538a91b66082dce11c62e42f8791422bcad)
cert_36_50)

set_option maxHeartbeats 8000000 in
private theorem cert_36_52 : ClosedState 35 238 (0x40000000000000000000800000000, 0x4000000000000000000007859c00200000a8000000000000000) :=
(br 101
(k 8 23 0x2ac5f8a31f4204c312a0fa30c931b617e30c6f8b50c32a43a8950f224c9b0c315624c2f86313a29c910c30bd244648951bc1bc4889d1b63b85598e1361dc638a916a274990559421846389d0ee1c44a8c32942844b8b51b65682049b1922a4d50a10a118a488bd09b2743c8c7132156274a92dc38c3b87b18e3045f8d514a5d8618650e231c6d86195a1525b95e16a3246d86d95e2948f0a11462a43b8a70ea18c638a51322545788f0a118e378d50b5186568648c31c6254569262dc6d8528e337c8b)
cert_36_51)

set_option maxHeartbeats 8000000 in
private theorem cert_36_53 : ClosedState 35 238 (0x40000000000000000000800000000, 0x4000000000000000000007859c00000000a8000000000000000) :=
(br 89
(k 6 14 0x2545d926708e3304518df0df172618708c30ee3d831c5c89d24c6f96e1c22acdb07098637c718c72b42bc618ad1be0d2488a313a2dccb)
cert_36_52)

set_option maxHeartbeats 8000000 in
private theorem cert_36_54 : ClosedState 35 238 (0x40000000000000000000800000000, 0x4000000000000000000007851c00000000a8000000000000000) :=
(br 107
(k 8 22 0x36c990f2204488ad1c65e8af0bd15e36c6f1622ac4a8588ad0bf254930bf1aa1be558a716a36ca10b51b6304b30a11b61c4638e115618632879102132488638bb1bc609720db1725e85695e1b62e4a10ad2c4a50a315a2942789d1222bc378ab16228428c569662d428c5085d13a3847b17e3042e4718db132304d504a9562b4df22436c528e314e2ac0be5c8b138438c5e8db2342f49b0bd37c3544d88d1be5f8c12142d42cc990db304578770ad2046f99614a0c32f45d9c628c4a8bf18e2d46a8a10bd36c4085d9c218e2f44989515a28c5f8e121424c568c31aa6585a8cb2cc8b)
cert_36_53)

set_option maxHeartbeats 8000000 in
private theorem cert_36_55 : ClosedState 35 238 (0x40000000000000000000800000000, 0x4000000000000000000007841c00000000a8000000000000000) :=
(br 108
(k 8 23 0xdb0c129c478990c32dc16e328c52a4498628b72ac11a2fc6518a398558e31c248836c9b1c223c398970e11564889a0932dc6d8c31f43046a92a2b42dcb105f8ca3144786291a18a2689515a1c23e8d528c2b470895186598648e11964285589b16623c6d89711a1924a8991622b46a8e122c6b85e8d51261ac6088b06b1d4628950ee2a46d8e11ae1c236c9d1562cc569720a73045686d90a26432461946182264d71aa4485b8db18a1aa36cb91ae2b4a1)
cert_36_54)

set_option maxHeartbeats 8000000 in
private theorem cert_36_56 : ClosedState 35 238 (0x20000000000000000000800000000, 0x4000000000000000000007cc2a00008000b4000000000000000) :=
(br 63
(k 6 14 0x18e35431cd917618e3846c8bd18a3546f0bb2e4364708a527c30470871176364558c52fc28c6a9ae18225c558bf0d722c4d8d11b2384db063982618c9)
(k 8 23 0xd91622fc9d17a26c1b231c578732745885e8c517e30c891c25b81bcbd1863849916a1d41926c9aa1aa2dc31c6c89717e2d4688c53248d0314d90c931c7096e16e2ac628c91ae5182ecd93543a82dcbd1922646b8d513a3147312c1ae324c729431c529b61aa3144d8db14a2d42846d91a35c709522e41864d8b309d16a3446d91e18636c5289d1dc5f8529720b73845c8a5314549820bf1a2314d90db31c17e6c8c728c388a50db14a608b90d918e284628b52a4234d72b431417e608a318a27c6b8648c114a30c6b8b52f43246b8bf1dc2345f95e638314c12ec15a2d4c1384548b115613e2b44b9b21b235cd50d915e2fc5685f8d7234558e136c8b0c90c923c598579a2284364ad0ad176324c10bb2e46282b4c11b2708638e11b2324598bb36c2ac6493e1b6294708c913e2acd505b9b231c568d535c85))

set_option maxHeartbeats 8000000 in
private theorem cert_36_57 : ClosedState 35 238 (0x20000000000000000000800000000, 0x4000000000000000000007cc2a00008000b0000000000000000) :=
(br 62
(k 6 15 0x5b8a51aa3243a87b172314568bf0608b52945c8bf08f1821ec6f09f17a2fc5c8d72344c8c30a32dc7098e0411823242787b18e25cb70d7192378a11c2344d90ad1b231c708d736c16e324458a3364b1)
cert_36_56)

set_option maxHeartbeats 8000000 in
private theorem cert_36_58 : ClosedState 35 238 (0x20000000000000000000800000000, 0x4000000000000000000007cc2a00000000b0000000000000000) :=
(br 83
(k 6 12 0xb90f22c46b95a0d7364b706d9b23245b87d28c508324c73442b45a98230c1ae36c6498e2845889f1c22dca5)
cert_36_57)

set_option maxHeartbeats 8000000 in
private theorem cert_36_59 : ClosedState 35 238 (0x20000000000000000000800000000, 0x4000000000000000000007c82a00000000b0000000000000000) :=
(br 110
(k 4 8 0x3989113627c5e8852b4d9)
cert_36_58)

set_option maxHeartbeats 8000000 in
private theorem cert_36_60 : ClosedState 35 238 (0x20000000000000000000800000000, 0x4000000000000000000007c82a0000000030000000000000000) :=
(br 67
(k 5 16 0x1ae5b8a71362344f8e11423c82a8bd22c22c6a8fa15a6e86e9a236cd90a514e2e45f8ad0bf314c1)
cert_36_59)

set_option maxHeartbeats 8000000 in
private theorem cert_36_61 : ClosedState 35 238 (0x20000000000000000000800000000, 0x4000000000000000000007c82a0000000010000000000000000) :=
(br 65
(k 7 24 0x18a6085e8d51922ac4d0c523c186608fa29c4f8638f20c530487062982708638bb14e6d8428a718a25c4f8ab22c3046d8ab14e3144f91a0c11465e82f4c115e3e86291e1822bc8d15227c6d96e1b613c5c87f18a2f46489d14e528628ab1c2354ad0629822b4558a51b62ecb50ad14e1e4518c5344588508b518a1121e88f13a1422d47d10e2c4354911a26c8dd0bb192079364b7186354d7)
cert_36_60)

set_option maxHeartbeats 8000000 in
private theorem cert_36_62 : ClosedState 35 238 (0x20000000000000000000800000000, 0x4000000000000000000007c82a0000000000000000000000000) :=
(br 64
(k 6 14 0x2fc518a71aa3242e46486496e27c618db18a384c71ba18a2fc48818a4e97e2d46a8db1f44389b18e374d90428a718e6c8b31723546d9ae0b7364b1)
cert_36_61)

set_option maxHeartbeats 8000000 in
private theorem cert_36_63 : ClosedState 35 238 (0x20000000000000000000800000000, 0x4000000000000000000007c8220000000000000000000000000) :=
(br 103
(k 5 18 0x16a498db09325c538870fe1dc28caf1860c92843588d12e20c3249f18a30c708db31c558b11123546b8dd)
cert_36_62)

set_option maxHeartbeats 8000000 in
private theorem cert_36_64 : ClosedState 35 238 (0x20000000000000000000800000000, 0x4000000000000000000007c8020000000000000000000000000) :=
(br 105
(k 7 21 0x678a31222dc6e8bf0f2182354810b726416a5194218a4f8374d51423148714e1426886296218a0c521cd518e448628791922d44f8a31621aa578a716e428374911062c44f8c91465285b8c918a6b8608a514e2dc638c91ae2fcb90369aa28c8b)
cert_36_63)

set_option maxHeartbeats 8000000 in
private theorem cert_36_65 : ClosedState 35 238 (0x20000000000000000000800000000, 0x4000000000000000000007c0020000000000000000000000000) :=
(br 111
(k 8 24 0x2646b87d0d117a30cb71aa1862b46c8d519e6e84d86896e3746b8b31aa448558b51aa3745686b0e62fc4b85f8c71ae3c8be16628c578bf0f21ec3446e91225c638e215e2f46b8bf16a3648d05097a354a50b718e2ec6a85514a27cb90bf19e35c6c8a307b27c3749b11e5382ec3a95e1862e4bd18e1763748905695e4f85787113631c790d135c1225e8cf1dc528639b24185c8bb1ae2fc678b134c3744f86e8c71e4588d912217a2ac488a11323545d8a535c3545c9a64285d8dd0c72d45c86b8b92f41ec6b88d16a5f8c319e3f81f4530de3742f4b90c71ac31c9f0d11623646e8b92142f4bb1861862ec5c9aa1b2344538ab1ba3543b8a51fc172429a64583446e83b15e28c4188d0fa5b8a913e2645d8d517a15e284698d51ba3786e9160913446989f1765c82dc559221445d8b12fc1425e8991522c46a98617234c618a90a23446a8dd1fc26ccf21c2cc5b8a315a35c588d918e2e481)
cert_36_64)

set_option maxHeartbeats 8000000 in
private theorem cert_36_66 : ClosedState 35 238 (0x10000000000000000000800000000, 0x4000000000000000000007e4440000000658000000000000000) :=
(br 84
(k 7 22 0x1dc5989512e21c588598f6678b70d91661ec7305299e37c4395620c2bc37cb313e364890a536c33c6589f16234c5d88916e538658bb1b61945789b2e45f86c86514a1b25c89b1823e86f9461be26c2e4db0af22436c3d86f2741d45b96617e4f8c106534c5195a17e5a8d7)
(k 8 22 0xbf19e498cb12a1e43e8b93142e43a8c915635c9d09b0be1145c87b0d71063249f11e2ac5b94a2f42f4ad30433c2549313216633ca70d715a1dc598d1224d30628b31562e43788f0d6274618ad304698a728c6d829c6792a1f45d8db0db1ae4e8910d11d45286593e2b417e1e4528871062ec6497a4489916626c2f45b8bb13634c7737c1066788916e1a24f8db0689be34c9d0d70cf1764f8ab126344478db0d314624c6d8d11765994a0be20c498c116e2ec3045b9362e46d97a14a2b45e8a31225395e0df11e5e8931ae3145287b19e14a2dc6b8cf2bc2bcab0d327435c568c528cb10678be1ae2e46d93a1825e8b10b31762ac5c8c317a368910a31622ec5e8fa087124ad07918224c5d8830ee36c17c973140bd2e44189314e2b4492242e4598c517a30c5d8c11a63a9b21ae30c5f8b30c11324b8ab11e2f4688ad0d329c34c6c95e156344599be13e2cc6894a36cb5))

set_option maxHeartbeats 8000000 in
private theorem cert_36_67 : ClosedState 35 238 (0x10000000000000000000800000000, 0x4000000000000000000007e4440000000258000000000000000) :=
(br 70
(k 6 18 0x19e1ec518a912a26c2d8b5186498678a516a578bd3042b44c88f1366c8d10578bf1662d45f0ea17e2e45e8bb166249be0df3644986c95e2f4db0498db124d7)
cert_36_66)

set_option maxHeartbeats 8000000 in
private theorem cert_36_68 : ClosedState 35 238 (0x10000000000000000000800000000, 0x4000000000000000000007e4440000000058000000000000000) :=
(br 69
(k 7 20 0x2bc3686b13e2a42dc538410de18c438930b7314598b91322fc5a9761722cc5b8c90fa2244789706c9723d89f0a71762743e9566f84988717a2fc5d87b152172254df15e2dccb0c115a37c5a8af17e1f45d8b70af126448ab35c37c4785f1122fc5486f95618a398bd0bd2bc6b9b607b0ea35c1d48911e6f9a215a2f4688db16a1b23d85f0b71b46b8568d7224d3)
cert_36_67)

set_option maxHeartbeats 8000000 in
private theorem cert_36_69 : ClosedState 35 238 (0x10000000000000000000800000000, 0x4000000000000000000007e4440000000018000000000000000) :=
(br 66
(k 7 20 0x17a2fcc10c914a26c3a8a913a6f8950ab29c6b86b95a17e2ec3a8951ae3b85696a0791322a4df2c41926f8bb14624c5a8c13642fc6c8bd1462bc4b8d736c112478a50e235c328c107b152364ad34c13a36c6b87b11e6f8d312628cd10d914e2d4588d110e628cb)
cert_36_68)

set_option maxHeartbeats 8000000 in
private theorem cert_36_70 : ClosedState 35 238 (0x10000000000000000000800000000, 0x4000000000000000000007e4400000000018000000000000000) :=
(br 102
(k 7 17 0x19e24c3d88f0cf29417a34c9b1462d4658ad1dc09249879186628498cb19230c478bd36c33cb106d9262dca909915a30c1d85914e2fc658498a7162294a92bc6885e89510e28c5387b16219e5685e95e0db2b452893162324609523446993a0ad33c36c5691e194629b212e23c1d8570de21c3d8db1be176528d113a2bc8d)
cert_36_69)

set_option maxHeartbeats 8000000 in
private theorem cert_36_71 : ClosedState 35 238 (0x10000000000000000000800000000, 0x4000000000000000000007e4000000000018000000000000000) :=
(br 106
(k 7 21 0x618cf1823147313e2dc658d71be0c12f4628658df13e6c86c9261ec4c92e0bf34c6b8df19633c910df29410e6986712e3044f8df1ae5486f8d32746884988f0be294698d715a5a84b8d719e1be548870cf2444e8d10d72d45591a0d934c5c8c50d32fc3644f8871ae314cb22c32c4b8bf3341a65e87716a3344585a9623146b8d11b232c85)
cert_36_70)

set_option maxHeartbeats 8000000 in
private theorem cert_36_72 : ClosedState 35 238 (0x10000000000000000000800000000, 0x4000000000000000000007e0000000000018000000000000000) :=
(br 110
(k 6 17 0x23ccd0bd18235c588e613e35c679221a236c678c51663046b92e0d3182499522ac15c478b916e2f44989f16226c558c12bc5a8a70ad1aa304628ab16e32c6b90a04f83d12a304bd19e21c27cad1ae36c689a64488d)
cert_36_71)

set_option maxHeartbeats 8000000 in
private theorem cert_36_73 : ClosedState 35 238 (0x10000000000000000000800000000, 0x4000000000000000000007e0000000000008000000000000000) :=
(br 64
(k 8 17 0x6286f17e24c5588f17a18228c3e8b90c5172658db17a6c86b8d914e32c388ad34c34c628bf156448698a31922e46d84997e2acb30518b315a2ac448d51822486087317c27c698a717e3a98607317c3785385f1821d45c9b21646e86e8ad34ccf08917a0a72b44c8a910a32c6d9a62e46c95e12633c648a315e374598bd1865b86786792614620c4995e2f4478d917e1b26288d3341a62f4ad15635c2f4950751b2298d51721b63246b91215a36c658d71aa4586d96a19e4684b8a316e2d4538d92ccdf)
cert_36_72)

set_option maxHeartbeats 8000000 in
private theorem cert_36_74 : ClosedState 35 238 (0x8000000000000000000800000000, 0x4000000000000000000007f22e0000000098000000000000000) :=
(br 69
(k 8 20 0x1ba1ba29c3c9421dc2d8bd09d14a2544b87918e3d86b89d14a5b8648bd16e5c820cd11ae2844f8a5162374af0d109d2f4bf09d2b425c638bb1ae2845c8ad30c2244c8c70c91ec4f8ad0c72c4528d718651831cd117229c5f8b70b928cab0b12cc374598ad12a3445b8598ae1622cc6e90a2645e8598ad12a2f4688e61ba478344bd2e42e49f0c91422b44c89f1ba448688b916e559b208f3245d8b716230c638294830a61acb91666282c4af0ee244508890b11762e45f8af3443446b095364d5)
(k 8 19 0x5c8bf1ae11e578b71ba12225c3143889127c5d8af0c91ba2e45d8af0c61b24f8c723cc30578b51ba35c488992ec344d920c142324bb0d730c344b71ba31c628e60d927c18e688951b25b82dc479a2354af0b718a5f8688c511e31c6e97617e548689ae1aa25c2c88f18e2ec549864d82f4264a118e3c85b85304e1926c89916a1f45893a16e6b85a8c31ae364af0648d72dc9f1aa5182bcd11ba31c264549421aa518b7186017caf142378a31ba2dcd118e39816e448a33446197a17a6c817c890ea0be588c31b22dc638a92fc0bd2544b89117c5b8578d91cc2e82f932284618dd2e4ab0d11ba2e4618a91123142fcd90b51ae30c628a926c31c4e8ab13e35ca32b418a6c86e90a1aa224a11761ba314b90c32bcb30b91ae364274468bb15235c3e8d93241ae344a31765b8b10d118e4d86c93e1a22e46c9560ea2d43c89516e35c589ba2cca70a11ba2cc6b8bb0dd2544c8ad0bb2e4538ab0ab2f4a5))

set_option maxHeartbeats 8000000 in
private theorem cert_36_75 : ClosedState 35 238 (0x8000000000000000000800000000, 0x4000000000000000000007f22a0000000098000000000000000) :=
(br 102
(k 5 13 0xf219c488d70d517e6183d9062a4648711a21ae324689361864b8a3)
cert_36_74)

set_option maxHeartbeats 8000000 in
private theorem cert_36_76 : ClosedState 35 238 (0x8000000000000000000800000000, 0x4000000000000000000007f22a0000000018000000000000000) :=
(br 67
(k 7 15 0x9915a334578688c90aa3344b9462a4478d50d517e23c9b0bf16a3245c8dd2ec314488990d62ec548b915a6185e8c91ba27c618d53641bc5184b0ba2dc1c8831722a41a25e9b226c6e86c94e5581426c93a374618d51363442f4891562ecd7)
cert_36_75)

set_option maxHeartbeats 8000000 in
private theorem cert_36_77 : ClosedState 35 238 (0x8000000000000000000800000000, 0x4000000000000000000007f22a0000000008000000000000000) :=
(br 64
(k 6 16 0x5088b18e29c5181dc449ae3344d8dd1626c8b914a2b418e6e8b51323646b9662ac1b22e4c50ae2a42ac751061ba598bd1326182d4c31362a4588d7354354af)
cert_36_76)

set_option maxHeartbeats 8000000 in
private theorem cert_36_78 : ClosedState 35 238 (0x8000000000000000000800000000, 0x4000000000000000000007f2280000000008000000000000000) :=
(br 101
(k 8 24 0x4d9620da3748f14616235c6e8b52942d49d1560c319c3c89d14621c6b8ab2041623649510221c528ab152488628a919227c6b94218a2746e8d60ce2d46285891e20c1ac870ee27c750b131c0f22ac5a96231c388d714232451850952538618a318e3346b8a71564b82d4c31563745096615230c558d71022cc6c95e0861bc5285919a2cc638ab2e4374bb07514e31c478b909f1462e4951061563645c90e6885a8cd0cd1722746491e31c30c5c90220c314669222ec344970c91725297a0ab274668b5186172488228fa1862c4952fc192588950b113e528510be1ba314570ee2f4618528648c61f47b05e992364970c32cc14c3b89f2e42cc6e8b92ec2e4c705c97a3643e97e3348b)
cert_36_77)

set_option maxHeartbeats 8000000 in
private theorem cert_36_79 : ClosedState 35 238 (0x8000000000000000000800000000, 0x4000000000000000000007f2200000000008000000000000000) :=
(br 103
(k 8 23 0xb3264618619463345285b06599230c669361863346e8f61962bc618d919a4f83d8b717a29c5c8510e23144f8ad1a230c668a325c3643d8811522945a8dd2ac30c5b8b518a1ac32c559724a8628dd1a26a8618c90c91ec4d8771a23544f91e1b2344388bd0c316a31c4d8d6354598a90dd1862cc4d8f64684d8b91561ec6a8b50b728c568b318a2f4890c90d12bc5a8c31ba5d815e688aa2543d8711761ac408658d11ba4b89b1863343644d95a35487)
cert_36_78)

set_option maxHeartbeats 8000000 in
private theorem cert_36_80 : ClosedState 35 238 (0x8000000000000000000800000000, 0x4000000000000000000007f2000000000008000000000000000) :=
(br 105
(k 7 21 0x1ae2cc4f8cb17a3245889910223c314598dd1a24b8628dd1322c44088f2542e44089517a2ec5b94a0b11022445c97a12c4c8b31862946e95615e2c4558dd3542dc6889f15e2ac4d88f06a9625f8cb1ae4281626a98a30c568dd1a21862c49f0dd2dc750bb1623446e8d511e2044f8ab06888a5790e1a22aca704b8ad2e4cf0d10e625c4a8ab11e26c6e8811320571321344197a314d716635489)
cert_36_79)

set_option maxHeartbeats 8000000 in
private theorem cert_36 : ClosedState 35 238 (0x800000000, 0x400000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
cert_36_2
(br 112
(k 8 26 0x2788d1566086096a182398658b91fc304668951a22c4398a716a30c679220ae244348a716a2fc688cf11a2e4970cd2743042c48f18a2e44e8a728c304b315a1866d8608748d123c334a310630c598a71725782f8751260be4f8a312e1dc5a8a71760ea2ec7d19a6c825c5a8a515a3984a93a1b25c9521b21bc48832cc11b24f86c95a1b23d85b8bb16a2bc628ee2c45f8d11b63348b03a9961726c8a717e28c668bd16a36c3345c8d92bc2bc6d8ad17e2d46691630c810398ab25c3b85519e364588bf186314688db2243346082dc57162478a914a3444e88117a36c1d2344cd1825788915a3646590a16e6e8d7)
(br 108
cert_36_4
(br 104
(k 8 25 0x609ce24c618618b120c38c9d0c318e3c85b8bb1824685d9560c71c6668ab186538738ab0f238c618830e729c9107398e334bf1ba2b40be558790f638c6e93e18e2944689511e38c6e89315630c6a97209310a638c107939c6691628431c4a89f11a39c3f8e935c39c39cc711a284528dd17e24c6d8e31d235c890558a516e2f4910f224c718591862546d8d70993343345593a32c35cbb0c119a418498c329c126638cd1865f85b8d7112214528e327c5095e3241462dc748e333487)
(br 101
(k 8 23 0x2c42c45e8be1844988f1662b42e4528c51ae1622f8111066f839c348ad0ee1446b9a637c6196a08734c6f8e311e2e4791b60e21f44a8d71b639c618ad1721be184b328c21c4989f1662ac408e30a517a6f8db1d22d49705a8db1566f8d32746a8568b311e274528971be1ae5c8e30ab28c738d50d515a2f4718971724898e1be1d4568d516a264408d30d32847497e1be31c698e91b65785896e0c52947186d0f21f43f8a312a27c34c639260da3d86993a23c4b8b315e3a4bb19e02f0fe438990a32e45e8cf15619e4b8558ae19e2645d01f4e7244418b517a33c6b0e717225c790519ce2b4678a527c6d8af16613e33c6297637cc1)
(br 107
(k 7 24 0x670672444986516609317c5b8e609f17c5b8a116c34c9d0f21662747f0df1d22d4971ba31c5c8698e71726685b8c51862e46386395637ca30669a6324748a11263746390a146294508b3172334af0c30f21cc698c716625c6e97616e28c528ab0df30c748dd18e4182e45b99a6d8638911ce2846f84c8b71425686498a2bc6d8cd22c37c334629a636c5c8e91ba438cf)
(br 103
(k 6 21 0xc92f439c5e83d95a3a4648c115217a398770c90f236c398ab14e2fc970c11b43246090e1826286088f10e2d44f8a9156528dd34c5c88d1aa0e6294618dd1ce2e45598e14a2cc64895182374bb)
(br 60
(k 7 19 0x738bd16229c5f85e88f25c314890698af1ac37c830bf1cc4886f9021be459c624c0dd2b4d319a38c2444f9be618488c31ba4682f4438bf34c5b8af186518bb0df15e39c618bb1a61a6448e336c12e698731022bc6d8ad11a2fc34c8917a30c648dd3a42ec748c516a2344f88915a23c518579b63746f9820cd36c748518d625c4f88b186294498c91ba5c8c7)
cert_36_14))))))))
(br 117
(br 113
cert_36_15
(br 112
cert_36_16
(br 105
(k 8 28 0x832f4648c518e17a3446492e17a324771b614a5485e8f215a2546d8c92041aa39cbd152314910c50c9354608db1d21e49b0c529c174748db1ba344488a914e478648b71ce354354c514e42839cbd15623c6d8a71d23249f0c713e23c648e914e658344639261fc11e638ba2545486398a36c3b9420dd3045b8db15e32c6a8c72cc1260be3187f2f46089f1863244b8344bd192628cb16e29c598d51d25185488512a2b45397e1921922f4751020ea3984787715c618930c917c3248309f32c25c6e8b71b63585e8db26c344bf14e14e628628c92cc548628811526a9160ea3746a8c514a1423f8771661a439cad0a5166579120ba344628658b3374254488a107a3f8688d52bc5f90e17e2f43c8c90c521c5186a96629c6585e87919630cad0e912a294628b31b6509620a5182628b90891627488713e2fc738ab33c304648ad18e314314930ee22c658b716639cd7)
(br 103
(k 8 27 0x16c5d8bf16218c618e70f218640839c4f8e25e8738739462ec5c9361822045c98a13e2fc5388316236418c930b639cb5026c5e8b914e2d47532c2e87b27426c328a71d22c4618748ee39c4e94a0fe20c3a4a517268830ccb1d22c42c45c8fe344528c528432c408b514a0e732cb10452fc6d8bb1d247812a518b51825e8a10ee25c5d8d71ce1a26c91a0e914a508609262e4738d92240b12343f8951767484186914a518c31a22845c8cb13a3647395e13e2ec4e8a50af13c6284f8a514e314950a32043144789b0ee27c688551023c8891b63a4df0339be3a4c70a30ee26c5f8d71b25582e49510237c628b10b13a42ec4a8b12346383a4932945a8d72a42bc6c8578d928c334328970f61a4930bb1b62fc6c9420b9254cb2dc136538749521c44485d8fe2845282a42b2c46183a8658d92fc388a92d45e8539b61d235c529461d2688e70551d218c618d12bc3646687b1361a46596e0f2224748a937c87)
(br 101
(k 8 25 0x30cb10d631c5d8d916e0d23647d19c254738a91ae1f46f8c71e41aa588c71421b45b8d716a1ba5f8548fa16639c6b8b516e2fc951be3348b0b112230c6c8951aa5181ba6c8e712635c618b10345195a1621fc5f8910fa28c618ad1b25786c89f18e1ec2c87d1ae3a46f8cd12a2ec3f92e1be27c2d4d90d92dc2dc790b11ce1f46f95213e2dc6e8d919a598bb083166364af2743646a8dd0738bb27c6e8bf1f4748a918e1d25a80695a0ad364748930f243819a3c9622d4d71be25c3647495e1ce519360458a939c6a9622cc6c8b715e2fc5d84d8b52746f9920b31be28cb107d2a46c8498b21c42c47b15e31c618bb09f166438244cd2dc748b506e96e39c9d29c3346c8d70fe1bc4d88b0e72b4618c72e40c637c670f20fe37c418cd16a25c5f91631c1f4378971761fc6f8bf14653822ce926c3249d0a30f24883f89b2b431cb92f43747386318608f39ca90dd2cc5c8af1be35cc1)
(br 107
(k 8 22 0x2dc519ce166578598fe19a2c46294e19215e2b4b70ee18a3f9262142c44d8b71261923f8a727c16a748ad18a638274b71361f4538e91926d85989d1122fc578970b31fc4f8c70b724c6d9420ce0ba2cc5a83317e09c9d0ad24c578a31b65585b8c50b71824e8ad05396e124638c523431ca50c511a508970e91c43247f19a5c85986a92628c3c8c71b60f25c97609f1d25b8b114213a498c912a1f43f8c50e926c5d88912e234518e736416639c4506f9563545f15a27c2cc648fe0b73147905b98a2cc6a926192638db0a71b6304569d21d22dcd919a4585d85f96e14c1b24a8b31b62286087913c2745f8ee27c3346313619228c6698a1b21e4388a11aa3a48b09f2b42fc6d8ad13e29c4d95614e2ecdf21c3544589f18e2d46d8c9172334354608db0f21aa458df1242d4598db0d6294668a112627c630b91825786d8a73a43a4d90a516a3346d8b925c83)
(br 102
(k 7 20 0xc11d24687b126314374a50db1fc13e26c5a8db2cc3e90228c588bd1ce15a27c598c10d639cc30db1a22ec6192e0e71866087b11a2c45d94e10a3644982944698a0a53749d0c51ac328711b2408951b62b47385294e1ce5c96e0b71b25987d1b616e5c8609461c4739920ce304508c315a2045a8bd1626a84e8bd1d21fc5d85e94e324bf)
(br 60
(k 8 24 0x2ccc513e2c410a1d44389b1d2629be2ec374db0a9172568548b713e1dc348bb1422744a97e1b62fc4a89f3241666f8b114e1626e8374b11925f9161ba294538a315a2543489f1761266d89b172324324e911a3d8618528b71666d86919237cc10af1ba28437c7710e2ec498c51863a4569a20629926f8dd15a294588db1764182b4bf18a29c348b112a16e648b31066c84e8a713e2fc588a10ad1d22dcdb19216e3a4468951b62c4d90db1923a4df20415e28cc317e324608609a217e3247b0a313e26c498fa2ece70a71262c44b8e90d12ec6e8d909d1623246c97e0d12bc6f9825e8c7)
(br 61
(k 8 20 0x13a224638df0d6156438e90c72c43744f9b21625282f86b172274588dd2ec34445883136354a30df1d22e46386b12627c588a329c354478210a214c5886b06720c539861ba37c5289d0a318623c8b13e364db0dd15a36c6c96e0dd2c42f4a70671ac2b83a4bd15a3f8bb2fc1a24289317a37cc10439be23c5b89314a304588d51d22d46c9920b91be31cbd18a29414c288bf0d63b86d8bf23c344479061a24d85f8a309222c548c318a538638c51a24682c9aa324e7)
(br 65
(k 8 20 0xc13542ac748d537c13a27cd51be598648ab1822b43a8bd0599aa3f8930d126c7495e1be538748b917a1d2568568d6284538c531c13a688bd1be314558648bd1fc3249314e192638688b31922bc8739c22c4e8bd15e1ce4d88d15a2d45396218e15a498a71ce166438b116a6182e4628ea1ce2a45e8c31722f8c7092284519761723045e8a70df17a518971d231c37cbb0c121c274b10e916230c8136c174748c514e2f41d4538bd1ac2cc950bd14e30caf09d2c42bc5990e1d26d9ba1d22cc648d50d52ec298d11b639cd9)
cert_36_25))))))))))
(br 116
(br 110
(k 8 28 0xb30c2394588e11563041ec5892e2f4184398b112a25c7089b16e3b8182499662a47f0cf244618cb07927c6b825c4d0c61e44785886e14c1e49f1322e4548751ca334d90334b324c6c8bd14e30c6b95a09b394668e11821661dc7f0e529c16e7296227c6c95e16632c364af0d91ca3f8a71822a46b86c8e526c1866c93e384669160669662dc678e524c3346095e16e3348b19635c6c90e19612a57866916244548d91ae2b4619061ca2c4398b71522f46b8d9284314598a713e2c4528a91ca384b50d71b21ec4f86c9861b22a89b1060ea2c4910c32bc458b51c22dc890cd18a27c4b8af1321822e4568bd12e2bc668a91322244f97e35c2e4d916a3846590a17e2a4628d71666d8d5)
(br 109
(k 7 21 0x578478a116e27c578cf34c718bb1662f46b8718bd19235c6998232c1f44d8b717a6c86c8d519235c708e3234354638a115a2fc708d72241a6234c513225c508b915e3246a8bb1b23846b90e0c5304a509715e27c6a8a111a3644d8d70c521c31cb7196384699161b23246b8ad0d7304528e119e34c83)
(br 108
(k 8 25 0xc714e2cc4d8618b92f41a6618ad1361dc548810ba478728c318a3547f08f186368354c31f42ec5b85e8731362b4ab0fa3784d8bd1721f4830599861f4498bb1a632c4d8ad13231c7904786f394628bb1a629cb509512e1f44189913624c5b88b35c3044787d1023146a8c708130c348b70d724435cb915632c9f0bb18e2cc6a8d70b510a4f94618e3543548f0b517631c6993e2b4688b71ca5085a8bd1562ec5b8a70c517a4085e9320f23443e9ae394890268b10426b82c467182638c50c71e45a8d50d518e478d10c13945691a1aa35c728608550de2a4688cb1762e4728c31b4468b715a4385a8a11aa32c63899152136264b710e2f4468d1176668e7)
(br 107
(k 7 25 0xb317e25c4d86992616653873897126354578b31624f8609021a64a8bd0b318e518568d517a55831c5189517c508638922ac5e90a0af0ce14e3687b1826391a29431c609721a6658b70618ab07232c56893192638d30a712e5e9160d22445f88d1ce18c6184f8651562bc409a6354890e714e0fa30c6a98e24c698528c91ce3445b8c31aa368498952bc27c528d52245e9060d1214608791262cc870bd12e2344a8bf33c2b4e3)
(br 103
cert_36_26
(br 101
(k 8 22 0xd31c22643999a324324538da3442ac5c8bb1921bca50b317238c8104b94a2648707294a324a10d10e2264378910fe3845392a1323845b89f1a218c38cbb0e519a3086689f1fcbd05e89125cc30871863246398a1a238c618ab1423245c8d318a4d8638e3122384af0af2c40d33344786d19431c478f229c7187d12a17e7283c8fe1bc394af18a1ca6183689717e084618b126c31ca10a52eca906710e1fc3983d89b29c0ea728cd0e64b8c70b318625c5395e5a8358c312e39419cb50a60a5394bd0c71ce34c648e113e3f829cb51522c4478e32bc14a728fa3348b)
(br 61
(k 8 23 0x61856324e514a21c6a8e713e1ca2fc6a86d05639c129761323546289b06097a3688713c3245c8ab1862fc6a8ad18a3985e8931a24b8628b915630c910e51762fca90c318a21c4789f1222846a8312d435430c8b1ce1ce354c505e9ca28c5d8e706a3545a89e27c648fe0bf394b111a0ab1462b4618a907623c419ce39430c418ee2e4c709f1362a43b86511a3245288915625c5e8c33841bc2ecb50fa2a4738c70639263447391a3847199a17e1b4478c710219a2944a8c51463f8e10e73442944c8c71023849f112394d3)
(br 63
(k 8 21 0x668c10cd1aa182738ad10225c618e327c1c6344cd18230c539661820e13046684316a738d513c1aa264738e3334608568c31aa2bce11dc1c22d4598a710e608cd22c1c6668a72342cc568a717a354718c32fc10a70824c3b96638ccd17a39c558a7186354c50bb1862bc3b8c10c23545f85f98a2041b4568cd22cd305f9a658824cb517e3142ccd50a11aa314d309313e2c4568a10d27386a85b182314618e716234c8b0509aa39c588c316a22c8f0b51525d8e131c14a6182d4d11c65986189920c5087192e2ac314388a119a458d50ab12e3046a8b32fc588628b11aa23c3898e728c9)
cert_36_35))))))))
(br 115
(br 107
(k 7 18 0x176344cd09914e1e4619820b113a3449914e24c618fe19a45829c4e8b5304890c10cb1a2668538ab1662344f13a1823145389d1fc6e906166518344c119a2044588906898233483146428708cb14e3449f05b89f14e608cd2bc7185189b18622c4089315627c3087f0ad16622c498a314e34438912156428871c6698db)
(br 106
(k 8 23 0x10624c6f9821763043f8e1274508304951923845b86d18a398374629761825588f192548cf1960771b64d86d11e21c648b715624c678398c119e448ad1962a4d30228bb34c26c3993a194708c9065192548a12cc304548ab0c120c4488f0db1064f8b11663242ccd3196428244549760ca608831722046489d1ba1a64d88f17e05c8ea5d9661322c4cf0b32b4af07089d1b66f91a18237c598a11b62fc498cb0931b6699161961dc4887b0fe2a44f88d1be21c478a11926685f84b1061645e8b913a294d1)
(br 105
cert_36_37
(br 103
(k 7 22 0x11e2ace518e5a89b0cb1a24e832ce518e278990c71ca2cc4d8831b439463872962344448659063247f0e630c324688568c3394558b528c162728c72ec708df05d8bd37cb905a9be28c6886f936186568e30ca31c5895e1422ec6486194638ccd0df19a28c5f8c3052224508e31a2538668b90992ec3345c8c91763f85695e2cc5f8e10af13a32c5a8cd1466f8668e638c87)
(br 102
(k 8 23 0x1ca2145c8a113a34431c9b10e2ec30c608b91a25e82dccb18e2ec771021362e45d94e0b72645689d17a23c2f4c31be16e5392a1361e4588a71061322d82e4cb1fc628608a631c6f85927c27c5888117214c304c32a431c729920a130c648a91723448d0619ca2a4278b113a1523b8bb0773140671a44d9962c46e93e1523148104c9963046196e1526388d0c116e2044d8b118e649260c730c5d88d10226c5c86088327c4e8d12bc0b11e4cb1a22ecb50cb1322042bcc11922e423c6593e182548c31be518e3)
(br 104
(k 8 28 0x2640bf124b515e2e42d899122498394cb26c304658fe0e516a2494620c2fc5c8f613628c3b8c72dc31c518af19226c708b527c2145a89117e27c5789d2cc628598690ea274728c516a3047091215e20c4d87d0fe3744e8e12c43944e8b528412a498a518a1ec418a30b116e294649ca5384f8a316a2942fc5898e284709560dd14a274628b116a3844a9ca468bd0c117e28c4684a91e1641487f0b71821ec3249f11a1f8728dd0a62fc4e8af16a1ec4796628431c418b3162558e117a45832c5c9ca438db)
(br 61
(k 8 23 0x5f8951222ec4e89f156608618990cb26c32c8f02a49d32c61926728304e50952eca70c328c18a30c548a711e2ece536c1967290e18236c718a3196428274bb13e2f4708db0c515627c6590a28c8305d8c317e384e52cc3946082acc1384658b322c4685d8cb1b62a42ac6d8a21222a43709d182328731361b628c8b1ca1526185491a0a92d44d8c31ca598e131c2a42044f14a244508c318220c5c8e31c26e82ace517a2846286191e2cc4e8db18e15628c638bd1c2408618bf1765c85c8bd29c384658b91422d4850b30a229c5e89b1c2418659ba13a4386d8e122c30c638e11b6469be122384528bd0d22e431c9d1c60e5384638df3045d8a10e51be6e96e1462f4428b51521462f45a8850de374e517236cc9)
cert_36_45)))))))
(br 114
(br 104
cert_36_47
(br 103
(k 8 22 0x19a364648668de19a4c86d8b113a3742c4ab1664d8608c519628c1d4408cd1622cc4c8dd26ca90cd1ba2dc588a117e132228608c919a2d8668dd1bc5f16a1b6304668c906596e4987f054895142658db2d42a4ab06c97e518c70cb20c7d15a0ad32c26c558c9284378dd2942fc388ab16a2dc6d8dd2ec24c5189b0de334418971762fc62986186234588468951bc388cd1361f46d86c8a32046e9ae09b176234990d22cc3f883126196408c30b72a42045495a1362c4a31ae364af0bf1ae36c588a51423243046b8ad1923e8730ad2bc628dd2240a52a4cb1ae20c5888911a2ec4c8d935409d324cb1662646e8324cb15e5488d0e21e4568891aa6f832cb514a28c2d47b1362dc578bb16232417c5b9663342844d8a536c6e86d9be0b31962f8cd30c87)
(br 102
(k 7 23 0x5c8bf1ae32c7085c93a3541362746296e2e4971062643545c8c12a45883144c9962c46b8e12b42f44c8a918a2fc588b928415a6d8cb152354af07318a2e44989911a284578bf25432c6d8e12941825b8d717a2845894e12e31cdd19216214c2dc299522e45f8c914e26c6b9661662f44687317e31c7085f8cb17a1f49718a3244c86594a618e3)
(br 110
(k 8 22 0xdf2ac5689917a35c2f4db0c11be3b8c70d916235c648df1fc2ac6f91e0df2ac6d8e326c5286f8d718e5c86087f15217e5c86098e4988b06097e31c6b8db112264528bd19222c35c4c8bd24c314e321417231cad1be578498608992144787315e2946d8df1c65984b89d1c62a42ac18e4d8572e44e8c51c62a48515e284588ad1be2f4b70d71b223c5a8c10b926c498db0c92cc2f4b721c2dc3248b12e23c578a7162264598b511224c6b8db15a36483)
(br 63
cert_36_49
(br 65
(k 8 23 0x304a70d51dc2f9c614e17cdb0db14a478354c91822e4314db21c4b8e106f15a23c26cab0ab15a508970d515a2c46d90e384b70d51c62343b8ab192182628870a129c5b83b9c2126479760c918a429be17637c6d96a1c637c5d8c914e3647095e1922e45789d1be364b30608b91322b4930df2bc6298611e2743d86312622c4b88718a2942dc629360c4258b31be3044c8db1b22d41822acad0822bc529866582ec6f0be3845a8c118637c1be3791210430c4e97218637c1f09d1be1be4489b15c274468df21c234488d90761dc244398de1824287e172578268db2ccd7)
(br 67
(k 8 19 0xc10f60b90c629c5d9926f8d515a1aa2a4468df1425b8af1b20df1924b86f9562b4448a708114e2f82f4e11ec609860bd1222f84912a0c92f4559422946a8528a31aa3648b0c32dc2b4528d51b25799617a1ec548bb18630423c558851825c86094a12e2e4478bd0be294811aa1722848936c2f45b86491a304628791361424b85e8c1294244c30c11866d8628c322415a558a11b62946c8d5182324810db182324b90b919228c538ab2ece30bd0c21c45086f9961964089109515a6082944e8972f42b4931424485e9b2086244378bd1825c9ae19238c628ad0bb2dcb10ad10a28c384b70c31ae2ac5b99636cb3)
cert_36_55)))))))
(br 113
(br 101
(k 8 23 0x17209f294508c518e28c3c9a63642dc990d30fa364648990fe548629821b2304698a31921f4a706095a5f8698c5152264499622f4354364ad17e2f43645689b3742b4a90dd2c49106c8ce304648d31522bc6d91e192678c306d0fe27c3b8251b21222f45f8ea29c284811522e41149718e172529be1aa34c578bf16e37c6e9760c30ca438970dd1722a44b8af0c630ca514e1ba498c70d30be1bc588bd10623c618813146d829cbf14a1e4ad0d93548b)
cert_36_65)
(br 112
(br 63
(k 8 24 0x24c5788913e2ac598b50fa2b46189d3042745a8ad3641263144b9822c4cf0d919e2745291e0b9364429be344364618b91522bc6b9b61be19c30c4f92a1b237c910ee1be538d7176658dd0db15e19e6186797e24c2bccb0c329c2bc32c9d16a2946e95217e23c6e8af186468bb3342b4668bb1462245888715e19a538d70ad1623048505795a3046f94a1b633c609ba19a3748b34c6485f89d1222b4548b50cf21c358364cf27c37cd70289b2658dd0b30a2374d30cf334d5)
cert_36_73)
(br 111
(br 63
(k 8 26 0xb10b914a3d83f0de20c358ad14229c5d97a13e2a45086f35417a354d30b60d33147b1662b4448ae16230c5a9560751122ac538a51765e8d519a4584f89b15a2cc3a8618de2845589714e20c428b13640ab30c5c8c5364428d3112354dd04c88912e284bd1aa17a5d8a71ba1722146a9b2438588bf1423546c98e1ba2d430c950fa25c438a91422e45d8558d312e2e4bd0a713e374508b319a4585898e6585e8b5196284668a51aa6b84d87d0a628c478a116a20c6988d17a24431c5f0c71ec3744f87711a2f44a9121a62648705a956374570e635c284d519a6886587b156196688bb1a667830c8117e3646a86a8b315c34c730971a63548f1562244c8d10ab22c5384297619a678629061864686298e6d8c9)
(br 109
(k 8 24 0x26cb106b18a3449d12a3546c89f0c3136598cf0b32b434c678ad1b22cca70d91a24c8188af15a2dc598a728431c4b8ad19e29c6c89912a354a307b16e15c2f8bf16630c669520c5192508450ee33c548af0af29ca51561a6314618a1156294bb06890a364558c319a354598cb20c1526284a99a2b45284e8b3284558af07b19e31cc90cd19231c528cb15e428528cd192458d31aa408344970c31ec5d8cf14a2dc668d523434c508811522ec3e8c714a33c568b32243144789f146264688d318617e398cd0c92046a8bb15e33c274a71962ac87)
cert_36_80))
(k 0 0 0x0)))))))))

end Case35

namespace Case36
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 36 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 36 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 36 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 36 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 36 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem cert_37_0 : ClosedState 36 238 (0x440000000000000000001000000000, 0x200000000000000000000000080000000000000000000000000) :=
(br 64
(k 6 16 0x1c22946b86f8772ac344628951e46388d0d11c25086f8c114631c6908b1564885195e02294a508911561e44685f0ee16a199961166a8658d52fc6c8cd)
(k 8 27 0xbf2845e85f8c719a384930619be1265690a17e37c5c8c31dc3846b8b919a2fc9f0e112a2ec5689f1622645e8c511e1266b9463642b4528d72cc2c42e4df182314ab0c114624c618df13e23c31cad18a4182b4418b319a498bd1422ac608668ab142324771b21765f8558b91526f8fa1662ec558608ad1f4508d91be538344a31be1be508cd1b2184af06f97231c418a10df2ac17c638648a21b47d14a364324b30a91a2618638e111e2bc599ae4581425c8b12ac648d919a6a8b70688688f229c549262f42f45095a324668c115e354324df0ab3645b90e19230c448d50df0f2384ab182364b50c11b216a4387b1ae2f435c93132344618c516e6582ccbd172344508771062c4458c516e1822cca715e354186228791822dc598c71625586188b0be1dc6385595e2dc6299648850899162324608df12a15a30c649761c22c4608870cb1f44a85d146558d918a2dc8d))

set_option maxHeartbeats 8000000 in
private theorem cert_37_1 : ClosedState 36 238 (0x440000000000000000001000000000, 0x200000000000000000000000000000000000000000000000000) :=
(br 103
(k 4 13 0xa11923643d8c71462cc4988f16a30c5b8d7)
cert_37_0)

set_option maxHeartbeats 8000000 in
private theorem cert_37_2 : ClosedState 36 238 (0x410000000000000000001000000000, 0x200000000000000000000044800000000000000000000000000) :=
(br 65
(k 6 18 0x1b2334518c919e2ec2ec990bb2a40ea5d89f1463348d0cd21c314b518619a2a4910d919e2848b15a2c46d8b7)
(k 8 25 0x5f89717a30c6d8c5334314748b93042845c9b20d90f24f87b294364288c914230cb30618b928c7494e1661d45f8a316a36c618a11325683646514a2ec3645c8990ae2d41a8be284539560b9194298648ee264508328f22bc4f8ad1462d45f8d11b64584e8cf13e1dc6486c95a1f4508bb166344344a52a41a2284398a50e21f4378a71263146188f1b66682b4bb3646590a0bb17e30ccd0cb15a6c86694e172274569823247f03d9d224c558d113e32c6c8cf0cd2fc364668f230c5c8ad16636c890db2c45b82b474982334618b716a36c1e4358cb16e578cf244334608d915a1ec548a31d2274508658e91b6448628ad0f63a4a50af1b2304488bb15a1764f8a31b61b224c770c133c25c552045986c97230c27cc90931b630cb50d914a2ec5a95617e5891a08f1322f45a8a514e668d905e9b2598911622dc87))

set_option maxHeartbeats 8000000 in
private theorem cert_37_3 : ClosedState 36 238 (0x410000000000000000001000000000, 0x200000000000000000000040800000000000000000000000000) :=
(br 110
(k 1 1 0xb7)
cert_37_2)

set_option maxHeartbeats 8000000 in
private theorem cert_37_4 : ClosedState 36 238 (0x410000000000000000001000000000, 0x200000000000000000000040000000000000000000000000000) :=
(br 107
(k 0 0 0x0)
cert_37_3)

set_option maxHeartbeats 8000000 in
private theorem cert_37_5 : ClosedState 36 238 (0x400000000000000000001000000000, 0x200000000000000000000055da0080000555000000000000000) :=
(br 72
(k 7 18 0x6085998a2b44186f8db0db1ce599422e45a84f89916236c5c94e073334a306d97a39c328598821ce2c87112a20c1dc4b85d1b62f45a9421ce568e334c38c28cd3172578508830c92bc529560ad1666f8a315e61834caf0c3284528cd15a2a45c8b13a42e4378c10d629c598831563a4c7)
(k 8 18 0x37c588c51920a7304304c534c37c6093e19234c5a8e225418239c4b83d897192438b117e699420a117a2bc388570ee2d4639be618668d30b92c4a30df16239c628508bf18a528c312627c39ca32ec2f4668c91820df2944b8951ce509660e73046f8bf18628c264c72ac0be4c8b919a12a588731862a430c5c89916229c739420b12845789f0ee2cc718a718a39c9717e0b93044f87b1ce30c5f8d30d32644a8df1c6438608df1a6458608a11562fc619066d85c8608b518e34c9d0bd1862fc751660bb1a63045a8af194618b9166508558c51b62f45c8b118e4a85a8c32942d4a70c72a4e905c92639c548648e72c439c5e83b1be608bb0698ca314528e717e2d4a10e736cad))

set_option maxHeartbeats 8000000 in
private theorem cert_37_6 : ClosedState 36 238 (0x400000000000000000001000000000, 0x200000000000000000000055da0000000555000000000000000) :=
(br 91
(k 0 0 0x0)
cert_37_5)

set_option maxHeartbeats 8000000 in
private theorem cert_37_7 : ClosedState 36 238 (0x400000000000000000001000000000, 0x200000000000000000000055da0000000155000000000000000) :=
(br 70
(k 7 21 0x648d30990d40ec5c86f8e2172488b20bb2b4669660ca38c528b93141a6324df1ce2fc4c8c5172508508af17231c6f9820c517624c538b534c719560b918238c538bb0d4568568df2842ac5c98a164db0a517227c5386912631c518668c518208c7b1561423144a8b61d436ca90609a6568698750e4126699620b6304b30a7324e90638bb37c518e91b6618b7)
cert_37_6)

set_option maxHeartbeats 8000000 in
private theorem cert_37_8 : ClosedState 36 238 (0x400000000000000000001000000000, 0x2000000000000000000000559a0000000155000000000000000) :=
(br 106
(k 7 20 0x4c95e1b6498668669063244b9421422ac2acbf1924a8284df1d231c8b09f1d2334718c11562fc4194a2b4334b10df0cd2743a83a4c32a46086696606a6d86d93219a2645f8c92543346d8c11563b89f1621be7185f8b32945690e19a7383345f15a24c738ab18e38c6f91a15639c668c91d238c4f8af18e488b7)
cert_37_7)

set_option maxHeartbeats 8000000 in
private theorem cert_37_9 : ClosedState 36 238 (0x400000000000000000001000000000, 0x2000000000000000000000519a0000000155000000000000000) :=
(br 110
(k 6 18 0xb918218e34c6091615a2fc3b0c71a6304568a215a2545f8d31c6388690c11ec6186395228431c698ad17a284629220d328c568b71aa2ac619061c622c5588313e28c628c31722a48f19217a748b1)
cert_37_8)

set_option maxHeartbeats 8000000 in
private theorem cert_37_10 : ClosedState 36 238 (0x400000000000000000001000000000, 0x2000000000000000000000519a0000000055000000000000000) :=
(br 68
(k 7 24 0x2843089112e698c71622d4468731722bcc10d30ab2d44c861162518244589a62a4528b92b415a698c71561ec5c98615a3044685109317a39c730d319a509b615a2c43d88f1b62bc619c619a2944f8b518e24c334a90c730c719aa0f6304588a33742c4558db2fc14a698b91561a6294588ab28415a36cd31cc579be0d319a2fca10b517e244618ab2bc5e8c71ba748b7)
cert_37_9)

set_option maxHeartbeats 8000000 in
private theorem cert_37_11 : ClosedState 36 238 (0x400000000000000000001000000000, 0x2000000000000000000000519a0000000015000000000000000) :=
(br 66
(k 7 22 0x314598a5162334df1461461d4538bf19a156448b10b125c5288f089284d30c31927186f8a30e32c45d8cd24430c548bb14a224488648b11765095a12a38c6489f1623345697a1622fc558bd132244c70a512e13e2344899a2f41666699231ce90af0df274224268c52842545f916156588e735419a578a11121663988d0bf354719b61521c444871922284568c91d26e8b7)
cert_37_10)

set_option maxHeartbeats 8000000 in
private theorem cert_37_12 : ClosedState 36 238 (0x400000000000000000001000000000, 0x2000000000000000000000519a0000000005000000000000000) :=
(br 64
(k 8 22 0x1565a8bf34c588a91662eca308f0d227c498a917e1322a48b1422c45d8a518a5682b4628cd39c38caf1766085689f18a488608ad18a5e82b4488ab1921ecd31c6618498b518e2c46489505d9a6478971561862a8c515e1867186494e18631c588e3156438698c30aa1d45289718e314388ab22c2cc4b8a7156489be0c937c638cd1ce2c4609aa0e6254738b114230c568c50af12e314668a22ac2ac6291a2fc37cd50bd21c719b60a51123544f84f91a254cd1b615e224d30a115e21c4b96618e5686996231417666992166314668b115a488c10cd2f4e907190e15a2085592a1c630c5e92227c648b118a3a4dd)
cert_37_11)

set_option maxHeartbeats 8000000 in
private theorem cert_37_13 : ClosedState 36 238 (0x200080000000000000001000000000, 0x200000000000000000000430208080000000000000000000000) :=
(br 70
(k 6 17 0x2e4db1ce23c2086c8f2174528b10b135c2bc5e88f304304529420ee1bc428a10be2542e4a714a23ce909f16235ca9176176618478c10be1dc5e8a712e30cc5)
(k 8 21 0xb91122049518636c1fc418e71123a46195e36466839c8b18a25c3c86f2c45d83346292a3a4418db162538749a2063254428d118a12e29cb11be2ec6b95216a1fc658791a230c5f8bb16217629c689524c87387494e344618bf0e919a4184195e1d2588bb29419a6082e4cd1e42f48b17e17a578658bf1a2428668fa17e548d714a37c5d9360bf2d4688991ce0fa2243f89913629c749161e44285e8d92bc6b85f8b529426c5e8970a636c3789914e588208c31123441bc5e94a628538c50fe39ccd28c25420c6d8b92d42d4a91a22ec6f83e8b512a36c2d88316237c6694e4f832cc310a3a42bc5c8cb1763f8c507716a314c11b61ce30c418a51c4294d10b51b62fc6893e0cb22c6095250835cc109b17e518a70b11ce2645f8f21ae3e8851b61b66f8588bf10a37c9f0bf1ae548459d22ec8f))

set_option maxHeartbeats 8000000 in
private theorem cert_37_14 : ClosedState 36 238 (0x200080000000000000001000000000, 0x200000000000000000000430200080000000000000000000000) :=
(br 99
(k 4 8 0xa73a45489b14a2ec58899)
cert_37_13)

set_option maxHeartbeats 8000000 in
private theorem cert_37_15 : ClosedState 36 238 (0x200080000000000000001000000000, 0x200000000000000000000430200000000000000000000000000) :=
(br 91
(k 0 0 0x0)
cert_37_14)

set_option maxHeartbeats 8000000 in
private theorem cert_37_16 : ClosedState 36 238 (0x200080000000000000001000000000, 0x200000000000000000000430000000000000000000000000000) :=
(br 105
(k 5 14 0x6284998222c5b8538bf3a4478748c118a2944b8750e9164418b718e468628772244f8e7)
cert_37_15)

set_option maxHeartbeats 8000000 in
private theorem cert_37_17 : ClosedState 36 238 (0x200020000000000000001000000000, 0x200000000000000000000431080080000000000000000000000) :=
(br 72
(k 6 17 0x338790de0fe468610fa34c34cb307388d1be31cb116a538739322bc2244387310634c578951ce6a84f8cd3a46486a8c72ec618a9)
(k 8 26 0x2f49322c4b8a31aa324748cd13e4a839cb10de1c43f8df116408304648d316a2fcbd1ce3e8bb0b11763c86b89f17637c1fc970b1354699420b517e3545196234c4d9ba30c0b52c4598dd1d24a83548b16a2fc698dd2841aa5089527c5d89b31c1924f8e716a26c588738971362c8589461ae3545d94212a26ce91864682c45c93e39c648c112a3346f84a87f2045f87d16a08b1625e94625c2d46689b0f234c6b8e7182498ea1721ce284698b91265887d13e0de1fc4a9aa374748588e92fc6191209b1461bc6986d2c45c8cd0ee25c6b8e71661d41665898e2ec618c92640df254408d52c4af0d517a3342c4599ce1ce1b46f8d51764384a8bd1be498738f61ba4c85e9d20f2224638df0d23747493e34c354af186538648b517e30c748bd1722842f4588c917e4f8c71ae37ca9))

set_option maxHeartbeats 8000000 in
private theorem cert_37_18 : ClosedState 36 238 (0x200020000000000000001000000000, 0x200000000000000000000430080080000000000000000000000) :=
(br 108
(k 5 10 0x1522e43549510e0a72c45d8d5186468c91321aa448b5)
cert_37_17)

set_option maxHeartbeats 8000000 in
private theorem cert_37_19 : ClosedState 36 238 (0x200020000000000000001000000000, 0x200000000000000000000430080000000000000000000000000) :=
(br 91
(k 0 0 0x0)
cert_37_18)

set_option maxHeartbeats 8000000 in
private theorem cert_37_20 : ClosedState 36 238 (0x200000000000000000001000000000, 0x200000000000000000000431aa0088001547000000000000000) :=
(br 110
(k 5 16 0x638ad1522c4628d114e2946a8970db2cc2cc9f2f42c4628c728447836c5f97a284334b11be35487)
(k 8 23 0x649be2d46288313235439c5c93624c354608df2cc2b4649561aa6186899a0ea24c618d528c1662a4d51723249f0c50ce35439ccd10627c518c329c0ad22c538a931c618c51922f4668d107515a2f45593e748116688ad15231cbd1d21a25589f0e9304618c92fc16629c608c9106738990e724c3289b1d22e46687495a0bd3546493e0e731c5a8b918a24c748cd28422ca317e588598a917e05295a7398e30c1d23248b37c37ca70a718e37c628c113e2b4d123c2f427cd517e39c5c8a10ad11e2e45f8c518639c508b30f46497602d45495a639ce3343a49f0c11162d44f8cd3545186a8c7192558518c71561666a9a20cd39c558e929c31c598bf30c186324749166f84c8c32ec8706718216430c6516226c083154ad1824c8df1d218e2a45585913617a5c8e913e24c8b0688b939c4b8b11322544f94611619c4789f29cdb))

set_option maxHeartbeats 8000000 in
private theorem cert_37_21 : ClosedState 36 238 (0x200000000000000000001000000000, 0x200000000000000000000431aa0088000547000000000000000) :=
(br 72
(k 5 12 0x508638b139c0be4c8471421bc5a97a1d2668538cd17a39cd50dd1ce31c6a98a32467)
cert_37_20)

set_option maxHeartbeats 8000000 in
private theorem cert_37_22 : ClosedState 36 238 (0x200000000000000000001000000000, 0x200000000000000000000431aa0008000547000000000000000) :=
(br 91
(k 0 0 0x0)
cert_37_21)

set_option maxHeartbeats 8000000 in
private theorem cert_37_23 : ClosedState 36 238 (0x200000000000000000001000000000, 0x2000000000000000000004318a0008000547000000000000000) :=
(br 105
(k 7 25 0xdd22c688ab14636c598610db2c42c49b0c70e72b4628d61aa39c639260e72b4830c91463747705e95a3246d8a31ba1ba638ae0711ce568db1462c45f1d21323789114e19236c608a71d24f83a452962344bf0d116629c748bf23c2546a8dd13e438b7)
cert_37_22)

set_option maxHeartbeats 8000000 in
private theorem cert_37_24 : ClosedState 36 238 (0x200000000000000000001000000000, 0x2000000000000000000004318a0000000547000000000000000) :=
(br 87
(k 8 24 0x5e8d30fe29c4186a89714221c6e89516636c3a8b11261b62c4599ce0a711e21c251ba0bc588c916620c4717e308324d51b623c6f8ad18a2542f46488e3b834c3786918a5e8c30dd2944c8bf16215a648e70dd17e36c618c504c6a9460a31a6324d116237437c930d530c5d06f0e21fc458dd18a2844a8b11be20c2c4689925c85e8651aa29c598c11a22fc2b4df1ba4d86d8dd0d52546f85d2ac2546488115a2fc2e8bd0951b62f43549717e2f88b1427486a8c11923446d834cbd192354ad1be4f8b7)
cert_37_23)

set_option maxHeartbeats 8000000 in
private theorem cert_37_25 : ClosedState 36 238 (0x200000000000000000001000000000, 0x2000000000000000000004318a0000000147000000000000000) :=
(br 70
(k 7 20 0xc50c11a631cdd0dd14a2f4e915627c3144b88f0fe2ac7514e0a734c63862992488b50598c92bc508bd0ab1d23744f8c92542e9aa334354558a319a34c334a739c3246395218e1fc6e98609f1dc6486116229c2a4308a711c324e712e1ba618cd36c3546489f1b630c39c5e8c319236c611d26f8324d51ba5d8b7)
cert_37_24)

set_option maxHeartbeats 8000000 in
private theorem cert_37_26 : ClosedState 36 238 (0x200000000000000000001000000000, 0x2000000000000000000004318a0000000047000000000000000) :=
(br 68
(k 7 21 0x2b4d51362cc538b109b1622cc538b20c7354588ea3443786a93e37439c6189b16227c388991022b45c8d11ba6687387391a31c569b614a29c34cd51661aa669220cd1ba509d21ce3444f8ab1d22b4af06d9163446289115a254748b51726f836ca115e28c6197e1a25d8b7)
cert_37_25)

set_option maxHeartbeats 8000000 in
private theorem cert_37_27 : ClosedState 36 238 (0x200000000000000000001000000000, 0x2000000000000000000004318a0000000007000000000000000) :=
(br 66
(k 8 22 0x132284b33545c84f8d51d221cbd0d31424a86f8753246e8a902c95e1bc4a85790224c558698d51d25e825cbd10230c558830ee1748d1ba0df2bc8f3141be324478871d2294d10c91d2628c31562a46e95a18a354568a913e29c890df0b92bc4988311e29c314d513e194448a115a294549620ad1d22e4498952bc698dd0af1a63747503a284db00cc538d12bc34c8f0ac0ea5788a12a2245488117c1b6538a92342c4ad39c224518a10de2ac4f8e9136294738c31922a4bf16a2dc638cd)
cert_37_26)

set_option maxHeartbeats 8000000 in
private theorem cert_37_28 : ClosedState 36 238 (0x200000000000000000001000000000, 0x2000000000000000000004318a0000000003000000000000000) :=
(br 62
(k 8 22 0x30c3444a8bd18e6a8508bd2b44282f4598ce4c8548bd1a26085e8931a2628508c713e2b48d09323c2544f8ab095374af0d51ba254608b91a223c438a713e6985e8ab18625c4f8cd1662044d88d14e6d8628db15a0ea3349b0b31644286d91a34c638598c519a36c8f39c2b4518d30af0ea27cbd18a3744a8698c53542cc6199a2a4910a716a2e4628c3166244568db37c1bc2586a86a86e1345f0d614e238568c517a2d8608b526c528d10c51863448f19a7482ac6895a3544389f1be0db2f45991615e36ce9182334c90c7112254548c11be22c4f8c319234cbf0d10ca2ac618890de29c2c88117e3a46d8a10db1a21e8b91ba324bb)
cert_37_27)

set_option maxHeartbeats 8000000 in
private theorem cert_37_29 : ClosedState 36 238 (0x100000000000004000001000000000, 0x200000000000000000000607b00080000002000000000000000) :=
(br 101
(k 5 12 0x19e2e4770bd19e3249b0529ca5f85c8a914a3287291a0a9394e311239c324678a913a16c5f95e14e2bcb5)
(k 8 31 0x3841c8d52f43045698e07718e30cc111e2ac4b8a3176308678811561d8608ab1c223c6689a18228c750e1274334608c725431c6698a17e314558e127c304a50e122c18e608e7146354708cd2343846a8170de12e678cd0e119e3546689a294890e111609331c669aa25428c6a8bb204618cf2440ea2fccf1c22ec558e712a1423046691a294628652a41021344e8e71860ec2d99e314af0d51561344e8a50c724c26c668962ec176339021aa31c8b0a31162ac579120a2489ca0c51426a8ad1522bc6686689b17e5e8e71c2294850c70cf2fc328728371443a88f1363342847289719a39cd51c2418738c518e1ca304830a7134394950c5294478618af18e5f87291225c26c8d0c71223543788d0b623c811c27186186197a39424cd50d518e3048d0c31d43849f0e7294b50cf0e13046686691a3145a8468c116a719720e329c558af1c219a738668e11ce2bc7707199a4785791a0de1d45388d33cc9))

set_option maxHeartbeats 8000000 in
private theorem cert_37_30 : ClosedState 36 238 (0x100000000000004000001000000000, 0x200000000000000000000607b00000000002000000000000000) :=
(br 91
(k 0 0 0x0)
cert_37_29)

set_option maxHeartbeats 8000000 in
private theorem cert_37_31 : ClosedState 36 238 (0x100000000000004000001000000000, 0x200000000000000000000607a00000000002000000000000000) :=
(br 104
(k 5 17 0x7288118a1ac648e11ce3346a8ab0e51766587292622c33c5f93e23c5a8e3)
cert_37_30)

set_option maxHeartbeats 8000000 in
private theorem cert_37_32 : ClosedState 36 238 (0x100000000000000000001000000000, 0x200000000000000000000607aa0080001536000000000000000) :=
(br 63
(k 6 19 0x3b86306f10e2844d0bb1844a8a70cd27c598e30708e3334af1160e13348f05f8e316627ccd17a354c50709826182fce30be152528bd0d213e288c10bf184688b3116284e50c51ca58824c4a9ce30c598d51c2638c9)
(k 8 22 0x4982f4790e64b8d10718bb3346086696a274871160d51722b4508951a25d8739663b82cc708e33348f0931c62ec508d5394628608e51422d439cb31c2314a70a516638c728a70d51ca50824ccd1ca304628e111e5a93e09d15a648931aa3346285093e384c70729163444d8bb14214e708a52a43047286a8e71ca314ad11e618688b914a1ca31c718bb2b4176498e723c38ca913e274ab0ab15238c2689714608f31c718ab274394ad0e512e6086393e2f4b10b11aa31c728bd1ce1d45c8ad0c71c23448f10e0de3945c8e12a4304729360ea27c6892e30cbf0e31260b529c498c519a3c8e50e71ca29c628d52545886693a2842845897e17e2f47089d16224c36952152394348c11923847187913a5595e1ca284558a514e0d13347287714e598e3186172628558bd0c926caf1520e3334e71621661dc718b91262c42786d0be354538c313e638e106698a2c44f8bb152394384451ce2944d8c32fc85))

set_option maxHeartbeats 8000000 in
private theorem cert_37_33 : ClosedState 36 238 (0x100000000000000000001000000000, 0x200000000000000000000607aa0080000536000000000000000) :=
(br 72
(k 7 18 0x3342d45c8c911e334c70668c72cc358688ab176348e31922686395a19a31c6a8c93147082cc529a238c27cc71c2324559820c531c718e12c431c669520c71c26285d8d5344588669562a47197e1922ac478cd1522fc629ca1921927295e18e394568bf1c22ecc3)
cert_37_32)

set_option maxHeartbeats 8000000 in
private theorem cert_37_34 : ClosedState 36 238 (0x100000000000000000001000000000, 0x200000000000000000000607aa0080000136000000000000000) :=
(br 70
(k 7 18 0x1222e46685b18228c5588711e1ca31c6686a93e16c5286492219a324a10cd0cd24c2d8771365596618e1722945592616c4d8af13e324e30c71c62ac5c89b15e588719c22f40e216c508b107a638cd0a72ac2d4951c2738384931563141b8708ab1d4384a30c626c738b12fc3044e8b11ca354458e30bf29431c9516a29ca90750e529c228728ce1645487f11e2f4628bf1ce384c3)
cert_37_33)

set_option maxHeartbeats 8000000 in
private theorem cert_37_35 : ClosedState 36 238 (0x100000000000000000001000000000, 0x200000000000000000000607a80080000136000000000000000) :=
(br 101
(k 7 17 0x14a2fc334bb18e1fc19c208bf18e3149d0729a23846189b284394718c317a3845289d1422fca906899a4b8394c50aa1bc3f87914e14e548c31c24682f8a717a25cb50708bb2944a8c913a1c2508b909714e1fca90e531429c4b96a30c9105a98e1422d4639ca0fe274b31523848b0488b913e2ac5f98e5886682f8972ac4f8bf16238caf)
cert_37_34)

set_option maxHeartbeats 8000000 in
private theorem cert_37_36 : ClosedState 36 238 (0x100000000000000000001000000000, 0x200000000000000000000607a80000000136000000000000000) :=
(br 91
(k 0 0 0x0)
cert_37_35)

set_option maxHeartbeats 8000000 in
private theorem cert_37_37 : ClosedState 36 238 (0x100000000000000000001000000000, 0x200000000000000000000607a00000000136000000000000000) :=
(br 103
(k 7 19 0x31c6a8ad14a136428508a510a1945f8e724c4f8c90bb19a24c428d125c1bc5f8c91a23a8790a91424a8738ad17e284c30a119231c738a30ea214a705f126294538639720a513a6092e2a4518cb15e14a729161ca38c4b8c914e2f48f06a8c9166378ad1621821fc2a9161ca528718a52a4394bf0a115e354389862f42c4e714e468b7)
cert_37_36)

set_option maxHeartbeats 8000000 in
private theorem cert_37_38 : ClosedState 36 238 (0x100000000000000000001000000000, 0x200000000000000000000607a00000000036000000000000000) :=
(br 68
(k 7 17 0xcd1ce0de2ac2591a2544d82fccd2f4538a504f17e2b46287294a254579c60c32145e8539422445f89b18a39cd509514a2fc7184b2c414a2a88f0de1ac304bf15638cd10bf15630c34471166134528e315229ce10e716a0bf394a517625c4a89f17a186508578c30ee27cc51a22c47099618618225c6f0cd15a528308e719a4a8e314e678b7)
cert_37_37)

set_option maxHeartbeats 8000000 in
private theorem cert_37_39 : ClosedState 36 238 (0x100000000000000000001000000000, 0x200000000000000000000607a00000000016000000000000000) :=
(br 65
(k 7 20 0xc9172538871522d466829cc91aa334b305690a24c3f88711e25c5189f15e7189b0e3166628638cd1aa2ac628a514e2cce70578913144d97e14a324578c50be1d431c8f0e52fc4b872966354c305c9161862b4649ca3345399e0a51ce1847189d2a4318b31623146186685d1c62c4af0e513a39c8b0af1865a9960ad2bc618ab0ea294668a71aa708b7)
cert_37_38)

set_option maxHeartbeats 8000000 in
private theorem cert_37_40 : ClosedState 36 238 (0x80000000000000000001000000000, 0x200000000000000000000702f800a200017c000000000000000) :=
(br 113
(k 6 16 0x32c5f82fcc1196294304a922c1c25f8c318e2c49312e0c516a6395a0cb31c9b0ad1322544b8b115230c8f03a89d126384c728c2a461899196294468e121c0ba2745698253861887162578dd)
(k 8 20 0xc115a12a658b51be374398c916223c638bf05d8a90a21ca2e4750048ee1bc990cd0be589960df32ca504c996314618b92fc4787288f17e708ad24c1c26f8ad1ba324588588dd18e324cb26c32c668bd1922946e872893122384c709e18431c508dd0ee26c5a8e1274a306398624c4b864946274708b11761822d4728391760c12746b12e192368638a212670996162394dd0e112e30c728dd37c8b0c70dd2ec23c498bf1422e4c30b117630461899172374cb0c714223c6e89715a6f8648bf1967090e18e09d37c6386b11e284c31321be7089b1460b91d43c8c30c62d44c88703b8a52745f8c71ac7099609713630c5a8e532c478c13346e8659923d86f86d0df196468ad0b91c237ca912a1be32c708c51ec1cc489ca1c22446f8a9116478549ba18619630ca92743944e897176518608dd1be1be708b1284144628c312637c6e89d1725294e18237c4e8ad14e374394c31921324a89b0c928caf))

set_option maxHeartbeats 8000000 in
private theorem cert_37_41 : ClosedState 36 238 (0x80000000000000000001000000000, 0x200000000000000000000702f8008200017c000000000000000) :=
(br 89
(k 7 17 0x6e8c337c22c5488713224c7186b1221c624c9b2b42c41bc6391a374cb04b99637c6185895a1622eca92741323a8bb13a2d45e8e328c30c6494217a134198930d230c6294e0613946f8911c23144e89b1c65783245a8a9122568cb1c62f495)
cert_37_40)

set_option maxHeartbeats 8000000 in
private theorem cert_37_42 : ClosedState 36 238 (0x80000000000000000001000000000, 0x200000000000000000000702f8008000017c000000000000000) :=
(br 85
(k 7 18 0xbf19a30c468ad05f18625c4698a1ac2c45f8e51ba508668dd26437c6e8c52944d837c2f8bf2a44c8dd09b10e254b132c32c5f8bb384244508dd132518668c318a26c5195e1621ca6388b11e2b44c8a11c230c3586f8aa314b30cb1ba2ec398df0e518a668e1186538e3)
cert_37_41)

set_option maxHeartbeats 8000000 in
private theorem cert_37_43 : ClosedState 36 238 (0x80000000000000000001000000000, 0x200000000000000000000702f8008000015c000000000000000) :=
(br 65
(k 7 23 0x324518a53946686686d234324b103949d18a548bb0e626c5188715618a184398a3234528790c52c4cb0b11924a8728cb11a18a4e8ab22c3142f8cd12a284478c319228c2c46495a1562fc618c91464589b31c162658a30da1ca568af142598728c715e3245f9ba1322ac6e8b30e22942ec4c8a51362ac6e8be22c6687918e6f8628b91622942945d8b11662f8a108d156458dd3840c33049d12a28c528ad15e374e3)
cert_37_42)

set_option maxHeartbeats 8000000 in
private theorem cert_37_44 : ClosedState 36 238 (0x80000000000000000001000000000, 0x200000000000000000000702f8000000015c000000000000000) :=
(br 91
(k 0 0 0x0)
cert_37_43)

set_option maxHeartbeats 8000000 in
private theorem cert_37_45 : ClosedState 36 238 (0x80000000000000000001000000000, 0x200000000000000000000702f80000000154000000000000000) :=
(br 63
(k 7 19 0x37c568b1182172304e508f1062fc4d98e0bf31c5d89b0be29c6f8990e51322a4cd2ac2844d8cd1721ca6f90e28c2ec3186b1ca28c538c70e52ac4388b0c119a5899619a2e4618c717a2a4394a30cb18e419ba1963144e84e98613a1d47711e374e1063887186608ad11e0c33045d90629c658ab1ba28ce30e51322546689b0c12ac518e32bc5b8c9)
cert_37_44)

set_option maxHeartbeats 8000000 in
private theorem cert_37_46 : ClosedState 36 238 (0x80000000000000000001000000000, 0x200000000000000000000700f80000000154000000000000000) :=
(br 109
(k 7 24 0x62837cab0d62cc690a218a2e87b18618a30c638af17e374750b127431c6195a2f42cc24c598c50a22986d0d630c8f07298a3746589d17a2bc5d9320c3394578bb28c71811e5e8c51622bc5d9ca5c82b4659ca37c4c8e31724685989b1c6374658991be4382c4e51be2fc6e85d8be22c718c720c156368b10be2e44c89b18625c598dd17e50830c5495a648b7)
cert_37_45)

set_option maxHeartbeats 8000000 in
private theorem cert_37_47 : ClosedState 36 238 (0x80000000000000000001000000000, 0x200000000000000000000700f80000000054000000000000000) :=
(br 68
(k 7 20 0x5e87111e1dc5c98626c6f84794e18e37cab14609a254538a12cc37c598cd2d422c438a70be2346087509d14a2686f0da0ab304588ba1ca4c86f97208b3045c8fe6584c8b119a28c508b91523946f9ba156186728bb0e5264658dd0a937ce1022cad196639c60c33946388b0e20a7394751362a44986e8bd21c17630ce52346f8659566d8b7)
cert_37_46)

set_option maxHeartbeats 8000000 in
private theorem cert_37_48 : ClosedState 36 238 (0x80000000000000000001000000000, 0x200000000000000000000700f80000000014000000000000000) :=
(br 66
(k 7 23 0x2e4558db37c518b31ba172374558b3234528ad0a931c1467299215a37c5f8c70f62ac2fc993141462bc5f8c914a194559ca37c478dd3841be6385f10e1bc4b89d0c92343f8a915e29c5c899176294709621621ac708b917e36cb519a06295a384c738c5b8cb)
cert_37_47)

set_option maxHeartbeats 8000000 in
private theorem cert_37_49 : ClosedState 36 238 (0x40020000000000000001000000000, 0x200000000000000000000780080080000000000000000000000) :=
(br 72
(k 6 17 0xdf0de618c717e1f418e5e9422946482fc6d9426a8608c71be116618db21c2d42786f17e324548df1865586d9c618e4a83e8bd1b630c4a8619821527191212a2ac6195e17a324c5)
(k 8 27 0x186344186538d114a31c5787121c14a3242985717a3e8c30c321c1c8630c3134638538ca1c43791a15231c6a8711a235c719261b6294688c918e38c990d510e364688b519238c2acdf2541ec4c8c11c631cc50c71c62f461863956354a30db1a230c4988d1460ab30c3e89b0ee37c538d11aa5489917a1a25283e869146354358771a22644a9924e826cbd0db30436c608d72a46f8a718a1b6578990af1ae36cb51a21563546f99218e264688d50f25294217a1ac3246c956354608930c9284bf0539862d45e8718d516a5f86c88d14e38c6f18e0e631c5189d29431c608b52641d4528871865986c8b51ae284af18a14a2f4498b517e1cc628db37c689120f62644188d17e24c5e85e91238c629761c62846385d93235c6c8508db1ae3648919212a37c4194a1b66a817c811aa21c6d8c90ca5a8238832cc8b))

set_option maxHeartbeats 8000000 in
private theorem cert_37_50 : ClosedState 36 238 (0x40020000000000000001000000000, 0x200000000000000000000780080000000000000000000000000) :=
(br 91
(k 0 0 0x0)
cert_37_49)

set_option maxHeartbeats 8000000 in
private theorem cert_37_51 : ClosedState 36 238 (0x40000000000000000001000000000, 0x200000000000000000000781da00800001d8000000000000000) :=
(br 69
(k 7 27 0x1c63143788311a2644d8411422c4108630c91866384d28c2c4628c90866f87b0df294192578931425586f86d1522944c8bb18e26c3891e29c5a85e8a12b459831c508a7162518df3742ec638af18620c31cdd36c23c6d8ad166314e1)
(k 8 19 0x719322ac5f86f18e18e2fc6d8a91842fc528c91f438ca718a2d438c6d85f14e334649866083143e89b2f44985f8c918e61830cbd12620ca70dd1b62fc5487d156314a128c3146e89f0e324c5c8ab1661923748f1061866d8618bd18a36c6e8e66f85e86e89128424c5e8c50de2acc30c329430cb52b438c6486e8db18a324df16a24436c990db28426471891162284a519a1ba2f47195a578558b11522e430c5c9361be4e8ad05c9262bc9914a12636c649461be324668ad1322bc529421be2b46d93e15e37c6d8a90df1f4509060df2845e8f217e2b4618a71422bc5292215a3242f8df1b63345f91e708314508ab14a324619820c33146e8ab15224c59946146304718bb1866d8618af17e2ac478db1427085588f14a28436caf0bb1427086d8c32d4ad0c316638c648dd37c8d))

set_option maxHeartbeats 8000000 in
private theorem cert_37_52 : ClosedState 36 238 (0x40000000000000000001000000000, 0x200000000000000000000781da0080000158000000000000000) :=
(br 67
(k 5 11 0x618b9304569c60bd31c539ba2d4578508b90e3172374c136c3746d9be19237c2ccad19a2c4e1)
cert_37_51)

set_option maxHeartbeats 8000000 in
private theorem cert_37_53 : ClosedState 36 238 (0x40000000000000000001000000000, 0x200000000000000000000781da0000000158000000000000000) :=
(br 91
(k 0 0 0x0)
cert_37_52)

set_option maxHeartbeats 8000000 in
private theorem cert_37_54 : ClosedState 36 238 (0x40000000000000000001000000000, 0x200000000000000000000781da0000000118000000000000000) :=
(br 66
(k 7 22 0xb910e2bc31cc310626c2ec4d8a51622acdf05d9722444989f15e2945889b2641166f89912226c7d05199223c5892a0af28c6f94229c598618c711a324579c633438c5e88d19a2845995a1721ec718b317a31cdb06f95626431c4c8a61a45e89b1b619238c9515a33437c6289b2445f9ba1be1161d4578b12e4538db18a274528cd09d14a5686d8ad19a17c5291e708b7)
cert_37_53)

set_option maxHeartbeats 8000000 in
private theorem cert_37_55 : ClosedState 36 238 (0x40000000000000000001000000000, 0x200000000000000000000781da0000000110000000000000000) :=
(br 63
(k 7 15 0xcd26436c8d0c71e450836ca315a2bc638dd31431c8f09b18a2e4529821462bc568ab0c33146386091a156479c61825f85e8b31b63142645889f18a5c88714a374df0bf11e294598c113e21c668598cd2b42e4df3845b8c9)
cert_37_54)

set_option maxHeartbeats 8000000 in
private theorem cert_37_56 : ClosedState 36 238 (0x40000000000000000001000000000, 0x2000000000000000000007815a0000000110000000000000000) :=
(br 107
(k 8 22 0x5e8930fa38c17c6095a37c15a2e46e97a24c2ec568de334991c220c0bd26c6d9821c22fca31562b46f9421be2945086119a2b45995e18237c5086f8c10ea2982909b1be2286f9321be3e84d8ab142378551622e4304cd0c11be284638e238457922146304568df1ba4782845f8e11b66086194623c498df1c61824a8ab0c11865691a17a2c46d8bf1825a8518df0e31f43889f12a36c2e4a10a32c46e8910df1b62c48f0e131c668468b11c2284ad21428c6d8e10e3142384ad16a3748b)
cert_37_55)

set_option maxHeartbeats 8000000 in
private theorem cert_37_57 : ClosedState 36 238 (0x40000000000000000001000000000, 0x2000000000000000000007815a0000000010000000000000000) :=
(br 68
(k 7 20 0x638b90c33345389f1c20792b46287f14e23c6d86b87d0ce1fc378c514e468c72f40b135ca30c52b4538628fa2cc6d817cad2442b4cd0ad384850c11863145e97e18629c186609c211a2ec5386f14a31c668bf2f41c2568db21417a608fa2682acd718e334628e114a508518ab18a2fcaf05d9ae314638bf18671828cdb15e38c5f8c51826e8284529762444789f15e12a35c4997e3146e8db37c30c628a10c32642bcdd18236cb5)
cert_37_56)

set_option maxHeartbeats 8000000 in
private theorem cert_37_58 : ClosedState 36 238 (0x40000000000000000001000000000, 0x2000000000000000000007815a0000000000000000000000000) :=
(br 64
(k 7 18 0x2ec538bd0dd14e38c6295a14635c528cd1c64c86497e3042b4628a70ad2ac910e318220c5f9861c62fcaf0ad1825a8618a51623745e8c90af31430c348a51563f82f4bb156449be1863144c8628ab10c2f8bb1822942bc5e912334304bf1ae18a2b4668bb14a35c5f90a18237c5d8a317a22c8d0a71ae4786f8db1ae2b452922708b7)
cert_37_57)

set_option maxHeartbeats 8000000 in
private theorem cert_37_59 : ClosedState 36 238 (0x40000000000000000001000000000, 0x2000000000000000000007814a0000000000000000000000000) :=
(br 104
(k 7 19 0x1362e4328dd0d62cc850ad182374a107090a284408a51621fca30851422eca70ad1be2e45195e15a1dc4d8c114e2bc5989f1be498568df0e62045c8c10b32946e92205d9be28c568af1667087514a3748f0b32d438428c528c73243246f88f1942c4398df11e3845c8de3745a91618635c3385285c8a535c6f0c714a5089f1ba10a24c508dd18e3c8cd16a438384df18229c4f8a5146334598b51ba448b7)
cert_37_58)

set_option maxHeartbeats 8000000 in
private theorem cert_37_60 : ClosedState 36 238 (0x20000000000000000001000000000, 0x2000000000000000000007c82a0000000034000000000000000) :=
(br 66
(k 5 17 0x1ae2f4688c528c0d714a4589d1b6638d9156314ad14e354364dd0629b2708638d92d4578b7)
(k 8 29 0x930ae2542947093a1bc4d8b3192344618bd30414a274368b116a2f4c51a25186c8d718e5687086197e25c628638c31926b91e0c91ae5686489d0e21eca51723449f05696a23c4f8c31c25386389712a35c518a70ee6d85e8b91c21c24f8d72a417e6c9560d935c4b8c117e384618ab09f3446d8a721c364608c70d73845c8ad15629c3046c8d71762ac708c32fc364db1923f8688db1b257836cc11b22947089f1921522b4708a521c688ab1ae6a82d45e8711a22c4628a7364dd06097a25452831cbd126568172608ad31c6d8972d4548d506f14a1c43b8b11c22b44387f1722fc6d95e2ac6e9221aa2ec6b835c6097a2bc498d52b45582ac5f95a6c82ecd51ae2f45f92a1c227c4789912e2c45989d0d2254558bb0bb2e45a98a37414e4387b0c12fc4b86f13e11c478c51ba6486c8e110e2a46b8dd36c8d02fcd928c172384bf14e2d44895a2bc364d71861726d8d11aa0bf364dd162448b7))

set_option maxHeartbeats 8000000 in
private theorem cert_37_61 : ClosedState 36 238 (0x20000000000000000001000000000, 0x2000000000000000000007c82a0000000014000000000000000) :=
(br 65
(k 6 13 0xbf364638db0c31b625462982126314ad0d915a4f8af1ba14e2b45d8dd38415e29c5c8bb0d63846d982364559aa0a5364558af1aa6b8b7)
cert_37_60)

set_option maxHeartbeats 8000000 in
private theorem cert_37_62 : ClosedState 36 238 (0x20000000000000000001000000000, 0x2000000000000000000007c82a0000000004000000000000000) :=
(br 64
(k 7 16 0x638498a520c374478a32d43644991a2ac2d44c8c514a30cbf0c913e2546e9221b2578648d11ba6d8608d914e1b236c590a71c45588914a244688dd384364468e11a22d4628dd3543144a89b106324388891b6344364a51561b2598b11aa6b8b7)
cert_37_61)

set_option maxHeartbeats 8000000 in
private theorem cert_37_63 : ClosedState 36 238 (0x20000000000000000001000000000, 0x2000000000000000000007c82a0000000000000000000000000) :=
(br 62
(k 7 16 0x2f45787b1a20bd2bc911b62b46285e8c30ca29c3b8db1061bcc71c23742b4468c718225c688b50b53546d8c90c116a418dd3641ba31cd915e35c810bd0c11b227c4787b132468a31560c9364578b91ba1ec558e218222c488ab1fc5a8c31c25f8b7)
cert_37_62)

set_option maxHeartbeats 8000000 in
private theorem cert_37_64 : ClosedState 36 238 (0x20000000000000000001000000000, 0x2000000000000000000007c8220000000000000000000000000) :=
(br 103
(k 5 16 0x14e1dc708971b62c42544b95e314688c30c31c2638b71123546b8dd)
cert_37_63)

set_option maxHeartbeats 8000000 in
private theorem cert_37_65 : ClosedState 36 238 (0x20000000000000000001000000000, 0x2000000000000000000007c8020000000000000000000000000) :=
(br 105
(k 7 19 0x9a608a324c6c97e0bf0d231c6b98a2e48d0469aa28c8904f2ac688dd05a9b23e89f06e96a3544189f1b235c5f95e1ba2d45f84d182488b70a31222dc6491e1823745b8c91aa6786287d1c22945a8a70e11625788717235c6488f1a22dc85)
cert_37_64)

set_option maxHeartbeats 8000000 in
private theorem cert_37_66 : ClosedState 36 238 (0x20000000000000000001000000000, 0x2000000000000000000007c0020000000000000000000000000) :=
(br 111
(k 8 22 0x598d118e2f4618b905993e30c5e8b91742f44f8b915a35c950528931c46c8ab2fc22c3b8bd2ec19e568bf2d42ac6a8d112a2e4678dd0b918e2d46e95a17a5d91208a2b43c8bd16a2946e8d92c412e228ad1ae2d4a90d917a2e431c5e8d31e42e84597e1ba5885e976468b70578bd1a227cb91b21aa30c3e8d11bc2fc688851565885f8d71861e4688a91b21c8428c713e258688d91aa5385f8ab1aa498dd16e438498a513e35c5d85d8ee2fc10e5f8b91ae2ecbd07916a374b109f1263748d1662a45b8cf2440dd2544518e24c2bca71a64783548914a2a433c9111a21c698bb11e35c568bf18e3645b9060b516635c638f2174618870b51a24a8bb0d119e2cc910af1b234cb116e4086a8b910a11230c5c8511525e8d119e2dc7f)
cert_37_65)

set_option maxHeartbeats 8000000 in
private theorem cert_37_67 : ClosedState 36 238 (0x20000000000000000001000000000, 0x2000000000000000000007c0000000000000000000000000000) :=
(br 101
(k 8 24 0x6f88317e3045c8c32941a26f8d92546384f8dd314364608d10df1b2344951aa1aa5c8c51f437ccf1b61ba1825f8c50792ac6d9020c626c3989518230c368d117229c3c8c70fe36c6793208b37c6c8d3172264558c519e5886e8c52ec30c6e97a18637c25cb91562f4638db2a41be528d51a628c37cdd0dd2641be4f8fa1be5586995e1ba588a91b631c679220d11261dcdf18e29c4b8c50d3132364688c53746d86c9aa2f4619121be3741ba2944d8d514e4386c8ea2c86f8dd1aa3e86a8a2264304bd0528bb2e4c70c73141ba6c956468b7)
cert_37_66)

set_option maxHeartbeats 8000000 in
private theorem cert_37_68 : ClosedState 36 238 (0x10000000000000000001000000000, 0x2000000000000000000007e45000810011f8000000000000000) :=
(br 69
(k 7 19 0x1825d84f8bf32c3b8a114634c598608cb1422c42c4c51a66788f0bd1b25785c95a15a33c2fc970ae6f85d89f19e2c4698ad29c1922fcdf05732c598cf0561cc5d8aa1b22ec4689319e6b8698b31ae5a85d8b3162364538b52ac274578b918a192338a31a61e4164450ee23c3147315635cdb)
(k 8 19 0xcd17e4b85c89b1be3a85e94a2d430c5c94e0bf2f46c94214e37cab01c47733c29c6197a1b233c8d15656826c6f8973641dc4b8bd132308a50cf0ec498bf0a50ba2bc668bf13425c618c11262647516424c56830c9714a33c8d1723243c87d17e1264c87b31424c558bb17e2b4619ae1362fc32c4c8bf12e1d46c87d33c3645e89917e1f45a85d94a33c6498a1be5082bc4b99e2746295a1b22ecab0df15a1cc558b51a624ca727c30c698bf17a29c5c8c50a118a4e85e8c51cc334628f213a1ec5f88d1a6364618c525c2b45c88d0972fc3e8930e627c751ae6d8608df0ea2fc538a517a2e4334ad18a14e314db0d91262d4628a51ae469620d91ae6d86b962294698314d91a636c9f28c14a5d85d0df0ea3c8af12e0cf2ec3084f12e2bc8d16a34c6185287711e3243144f8ea30cad0df36c30c678cb0e61ec468c92843645d94619e2ec468c11a624c629622acb3))

set_option maxHeartbeats 8000000 in
private theorem cert_37_69 : ClosedState 36 238 (0x10000000000000000001000000000, 0x2000000000000000000007e45000810011d8000000000000000) :=
(br 65
(k 6 15 0x1b4d90b224cd714e2cc5d8cf0678b134c5d95a166618cd0d914224c698bb05798a468cd32c23c4f8a715a35cdb0598d9294668ad06c94a35c8d16a2e4df)
cert_37_68)

set_option maxHeartbeats 8000000 in
private theorem cert_37_70 : ClosedState 36 238 (0x10000000000000000001000000000, 0x2000000000000000000007e45000800011d8000000000000000) :=
(br 84
(k 7 21 0x18232c7712e1745885517e234cf1560bf25cdb0cf12e5c8b30bb16622c25c9f1065686f86c8df25ca11461be36c658bd1920cd1b63d86b0de27c3a87d17219e5693a2cc5d94e1960dc5886712e28c418b31563345794a1be5a8d7)
cert_37_69)

set_option maxHeartbeats 8000000 in
private theorem cert_37_71 : ClosedState 36 238 (0x10000000000000000001000000000, 0x2000000000000000000007e45000800001d8000000000000000) :=
(br 72
(k 6 13 0x1862f4508608d314e2bccb06098a1f46188f1625f84e8b11ae29cad19a1a66d8a90508b327c548bd15a36c1b66992e6f8cf)
cert_37_70)

set_option maxHeartbeats 8000000 in
private theorem cert_37_72 : ClosedState 36 238 (0x10000000000000000001000000000, 0x2000000000000000000007e45000800000d8000000000000000) :=
(br 68
(k 7 17 0x1821dc258af18636c538bf19e0b917a4b9be1722f4468388c11723a8c314e2acad06997a29c678b91622ec568ab29434c6f8bb14a32c6d9ae17a37c5087714e1ae418a50a12b4559b20b915e458bd0f22b43d8910bb13a2f45c8971b4618771662fc678b131430c6d8a10ee29c2c4528db1865685497e314cd)
cert_37_71)

set_option maxHeartbeats 8000000 in
private theorem cert_37_73 : ClosedState 36 238 (0x10000000000000000001000000000, 0x2000000000000000000007e45000000000d8000000000000000) :=
(br 91
(k 0 0 0x0)
cert_37_72)

set_option maxHeartbeats 8000000 in
private theorem cert_37_74 : ClosedState 36 238 (0x10000000000000000001000000000, 0x2000000000000000000007e4500000000058000000000000000) :=
(br 67
(k 6 20 0x6581ec2187713223c7d11a2d45e8890b91c44d8d337c37c5a8af1a6668578c316627cad06d9be34c668398b91d45a86d9265f8698b3172588588931b66b8b7)
cert_37_73)

set_option maxHeartbeats 8000000 in
private theorem cert_37_75 : ClosedState 36 238 (0x10000000000000000001000000000, 0x2000000000000000000007e4500000000018000000000000000) :=
(br 66
(k 7 17 0x324bf2ec698d7021c2394e1dcdf17635c34c6d1866c81921ccb937c30c698c92b4bd05e99a24c438c90892fc6b8a71720ad2245c8e66d829cd917e2b4368890ee3242fcab14a1cc6b9520b91766f84b88d0d2364548d30e6294ad1ae15a2845f8d314a4799e0a33346c8538bf2ec618bd3145b8cb)
cert_37_74)

set_option maxHeartbeats 8000000 in
private theorem cert_37_76 : ClosedState 36 238 (0x10000000000000000001000000000, 0x2000000000000000000007e4400000000018000000000000000) :=
(br 104
(k 7 20 0x5785717627c498731722d46b9be33435c5689b2ac37c668ab13e2b45a8d721c598d30cf1ae52837c4393a1cc528d719e4886f8ad1ae2c4518bb1562d45986f8be2fc34ca119e4781ac2a8ab1ae1f45687537c698b30df33c549160571ae2fc3b8db1622f4668750d71c41e9be1be2fccb15631489)
cert_37_75)

set_option maxHeartbeats 8000000 in
private theorem cert_37_77 : ClosedState 36 238 (0x10000000000000000001000000000, 0x2000000000000000000007e4000000000018000000000000000) :=
(br 106
(k 8 25 0x16a5e84996219e568cd06699e25c4990635c33c6b85a9422b4378c517a2fc6593e34437c5f8830ee334ab06f93e2b4668b11a2528588b30de2e4688ad1ae548698cd19e1be5494e17225c6b8c509a24c4e8ab14e1b41b85c89d3445986786b0da3444b8d71e45686b95232c5a8679a645820c669862ac458ad15227c5f8cb1a235c870bf1a622c538d70d228454869996344628cf2445b837cd70ba1be438d30c519e488658c319e26c458430da3c8cd2342245a8c312e2746c89b09b1e4558459422a4688d70d121c33ca50cd1ae4689118a32c85)
cert_37_76)

set_option maxHeartbeats 8000000 in
private theorem cert_37_78 : ClosedState 36 238 (0x10000000000000000001000000000, 0x2000000000000000000007e0000000000018000000000000000) :=
(br 110
(k 6 20 0x1a60db0aa2c45e8a61a4af14e1a64b8ad1a227c34c668a70b23245c8ad1622f48715619e354548cb156314830cf23c5b8d709d1522f4589821a6314678b11b6334334a90d320c34cad16e2e489)
cert_37_77)

set_option maxHeartbeats 8000000 in
private theorem cert_37_79 : ClosedState 36 238 (0x8000000000000000001000000000, 0x2000000000000000000007f20802a0001538000000000000000) :=
(br 69
(k 8 21 0x6882f4c31a227c538d3274192264d313e314619721926c84d8ad15e284344410fa27c628648bd3644986a1922c4698c315c344698c318a17e6c91e1921a65c89f14417e24c3d9a230c6298e1a21cc698c51b21a23644713e6b8308d7172274588c714e26ca505f8b915a2743e9a2558588c71321d44e8b90509622746b8930ba21cab1863145389f13618a2fc3a9b20ea699aa1a21043e8589321d44a8d71aa30c2e45398e34cdd05e8b117c638930fa34c3c84f89329430c639ba0f231c4f97217e2e4618a7364cb)
(k 8 20 0x13e3743745e85b0d62d45f92a0b92c4358bf12a2f45087321c13e314c912a21c6687314e3646892e15e3642b4a716a152364358a115a5889f132334638374cb2945f8d526c2844a8cd15a3143b8dd1321ba2546a8bd19a4b87518e18e2b49b30c15e6883649510e10e5c87d12e658c304e9a230cbf0d10ea1945a8cd1ba548344639362fc2f8b90fa4c83c85f18e274618ad2841a25f8b93540ec4c87d1aa538a52ac2fc6c8d1156294364d513e4985882fc6492e24c668c32f4568d1156162284668871364a8dd0ad196374688ea29c196628d115626c5389327cd30d31a224c4d85a95618e3446289510a364a10d1156274648c3264324658ab1a22544f86893234c8735c0af2acd11b231c588c918a2f41ae508bf136364558bd30c29c6489f34c8f))

set_option maxHeartbeats 8000000 in
private theorem cert_37_80 : ClosedState 36 238 (0x8000000000000000001000000000, 0x2000000000000000000007f2080280001538000000000000000) :=
(br 89
(k 5 13 0xd713e31430c8b1562b4d914e3742844e99634c314528d918e17c659621ae334a9)
cert_37_79)

set_option maxHeartbeats 8000000 in
private theorem cert_37_81 : ClosedState 36 238 (0x8000000000000000001000000000, 0x2000000000000000000007f2080080001538000000000000000) :=
(br 93
(k 7 20 0xbd14a314598b917e172294c90bf1aa30c558d731c2fc6b99614a2ac538d11ae2f42f48f15a2cc1a2508bd0f621c4988f1962cc4d8d717e309a60c91aa1445687b14a2f41ccd7156314598cb22c3106486b0ee29c5687d11e26c598a51ae30c658c517a45886374368a9)
cert_37_80)

set_option maxHeartbeats 8000000 in
private theorem cert_37_82 : ClosedState 36 238 (0x8000000000000000001000000000, 0x2000000000000000000007f2080080000538000000000000000) :=
(br 72
(k 7 15 0x1a61921ac4d8b91aa5081442f8973246a8dd1dc2ec5a8c51864985a863126324a716209730c318871923445d8d50bb1864997a0bb13e2c4438b52e46e8a70dd12a2f4a512e2accb1520cb2f45388f13e2acb30d115630c498d7192354cd)
cert_37_81)

set_option maxHeartbeats 8000000 in
private theorem cert_37_83 : ClosedState 36 238 (0x8000000000000000001000000000, 0x2000000000000000000007f2080080000138000000000000000) :=
(br 70
(k 6 20 0x2c44388f13a25c5f8c71362b4618a90ea0910ea658af14e3245d97a0b91e4cd16614e244324b11522e4dd0bd1ba6983249b17621c27c8b1262a424c9135434cd70bf14e2a4368570c332c2f4d713e294478931aa31cd9)
cert_37_82)

set_option maxHeartbeats 8000000 in
private theorem cert_37_84 : ClosedState 36 238 (0x8000000000000000001000000000, 0x2000000000000000000007f2080000000138000000000000000) :=
(br 91
(k 0 0 0x0)
cert_37_83)

set_option maxHeartbeats 8000000 in
private theorem cert_37_85 : ClosedState 36 238 (0x8000000000000000001000000000, 0x2000000000000000000007f2080000000038000000000000000) :=
(br 68
(k 7 23 0x1662c45c89517e3742c45a89317a17c4389b0a52bc3e86f1720c62d4498b91545f8d30bf25c139960c72c45e8bb1a62fc26c6592a16a26c5f8a91d43744f9161ba284668552642e44784e24cd10a118a23c4f8dd13a2d4668d135c18e22c951a6274488bb1ae23c5a9561562842547313621c4589317e31c6e8638dd3446b9aa13e3544989b17e2ac568bd18e6c8b7)
cert_37_84)

set_option maxHeartbeats 8000000 in
private theorem cert_37_86 : ClosedState 36 238 (0x8000000000000000001000000000, 0x2000000000000000000007f2080000000018000000000000000) :=
(br 65
(k 6 18 0x951721ec3b89f2745389105c90a27c5789522c498891a616a334308c712259822c851262b4598d71ba5d8cb0c313e1c46586e8ba1ec324690ea35c498bf14a122478c73143245f8b914e2cc308ab18e6c8b7)
cert_37_85)

set_option maxHeartbeats 8000000 in
private theorem cert_37_87 : ClosedState 36 238 (0x8000000000000000001000000000, 0x2000000000000000000007f2080000000008000000000000000) :=
(br 64
(k 8 22 0x324d715630c5984e8a73743346a8dd2241664e9521662a4558bd2c42c46496a08f1ba3244b87b14216cc31760b3142619161a4668a51ae31c5898a1a62ccaf0628ab3746189710e24c314588cd2f42f46191a1622a4b50b12546b8698871ba1d45a893106254559122bccb06995e1043e86d18e1ae558698ab1ae458d512614e2b45e9321622bc6e8931aa4485891e1922f49118a6886189510e3446e8cb1621624586191a24c4c8a7106294448d518e6c8b7)
cert_37_86)

set_option maxHeartbeats 8000000 in
private theorem cert_37_88 : ClosedState 36 238 (0x8000000000000000001000000000, 0x2000000000000000000007f2000000000008000000000000000) :=
(br 103
(k 7 22 0x4f8cd1861524a86494a08a2b4970831924086c9323440ea1ac328c714a648638a51e44f8951863346a8b326c3343c8971964984f8c5172698bb06490226c5d8b91a227c8f0c90f62a4408b317a3545d8d3172468528b317625c3149f1a63448b0569a62bc5e88b1722ec4b8b51ba2642e4d91a2448b7)
cert_37_87)

set_option maxHeartbeats 8000000 in
private theorem cert_37 : ClosedState 36 238 (0x1000000000, 0x200000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
cert_37_1
(br 112
cert_37_4
(br 108
(k 8 28 0x608b11021fc438e914a334294438b327c324438b12545c833c970fe21c2f8a5172508609ba13e33c6e87712e2e4498f61662844a8a52ac354568e91822acb50b91922d4638dd19e538304598bb27c678690ba1f45887718e0bb3a4cd1be4782acdf0e91822e46f8ee174598cf04397e2ccd50698a51e46e8b91be3046793e4585a8d30ee33c1ec559ba1a622c528c91ba24c7d2142ac528b517e1562d4588bb14a4a8cf071142304328a51763e8dd0bf1926f9062dc2944c8b11d21aa3a4a10833043a4498a114e408df09d1823246e89719e34c5d8f616a2ec5f8b92ac8d0d31762fc408b11822642ac9707487916231cb914a20c608992343a4b51aa0ab2e45a92a2dc678608b316e0f25c85c91a3e99602f8dd1f4bf0bf234374ab12e18e2c43d89714e5c8d528c20c7487b0e23345a8611ba2046f8a115a2f4608639a633c28c658fa2dc8909917a2c4528528952ac6e88b11e1ba448a116e688e7)
(br 104
(k 7 25 0x2e4c719a2c46d8c51d20cd1ce519322f419a518e921c548a1066946578a515a0a53349f0e917631c618ab10a264528af2445b8569ba17e6a8e30b915e39c3d8638d61844f8cd1b638c7498232419a3c87d0a32443d86f15227c528bf1423a45b8af1ae24c718dd2241564385f1461cc5b8b91821f4618a115e2eccb)
(br 101
(k 8 28 0x8918638c6d88d1161f42243087315e528528d21a640837cb510220c718db12e3c8558af06b1c63a4c51022fc9f0c50b2204228e30fe488244628b537c950528bf15e699320db37c6993a0db37c699421561a64e8e31ae09334c6f8f22e44f89109d0aa2d44a9161be3f8e72c42444c8b913a1d43f8b112a27c6d8e31d25e825c5586f1022d43489921c2bc558db244698558e71a62947d0ab11a1563e8f20db2ac57912284628bd05f2c436c628b11424585c93e37cc10df17a294618951ae39c749660ab2746b8589261723685c8871c46983a46993a4583a88b0e62247392a1821723a85c916528b31c62645e8718991664898e1a631c38c5c9622cc5e8c31b6518d519e0e635c468c507b2844987d12e27c5f8cf1d25d8b7)
(br 107
(k 7 21 0x39c568748d31862ac611745c85c86a1562e4648e61422f4b5034cb115a2ec618e924c738739322d4a30d3132294628c91421ce5a91615a3243684592a2642f45d8fa16a5090a0bd162698e916a28c558b927c6d8628cd16a39c334a317206134c6f8b91b64f95e2dc2cc558c50ca1f42c4638812545c86f94230c30c748fe36c8d0cd1ce30c528a11d212a1ac6196a31c6e8b720c1d26983a4bd1ec5589918a2b45c8668b90f6588db1ba448cf)
(br 103
(k 6 17 0x18e1c62648b15209318627c358e91ba2f4459a640834ce914e2fc738c51323d83a4d32841421ec6388d13e698b9116608618c91ba39cbb0748ad34c5f8a918e25410a568dd1825d94a14e2ec598bf1726d8b7)
(br 60
(k 8 24 0x718b90d51be2bc538ab1c62b45c82b4df22c739863745182fc629be2b44f85f8cd2146e8970589c62ac488ad1ba518558dd30cd30ab0dd30c578cd18a2c43891e0d32c4578e71ba1861ac539425e838cd31566482acdf15a25c6e8a31aa2bc34c558e71ba6186189518a2fc569c6408314df1ce25c4e8cd1722bc2b46a8b922c4c85c90e17e2bc618a32042bc6a90a38cdb0559a633434c5690230c4886188914e2e452869926508314d322c3f8bd192374e90629b6324538e70af38c5e8d513e3746f9821823143147d14a30c7481f13e28c648dd2ec5b8c7)
(br 62
(k 8 26 0x2ac214738738e222cc90e717637c2c8330811766183b11654817c419862ec428ab0cd1945f8d30d5234378e714a1aa324ad0df2a4a10738c33344f8bf18a2ac6a9120ca2844688715a30c30c8915e6d82cc6190a2bc638db38c3345089d15a1be618e30d31927386f8a31322888918e2ac38cd52441be578930df284b905395e1567386d8ab106368558db0da1bc739421ce264478b30de324bb08d0ee1b6578890de488438db2b438c4686f2e4638418c51aa2eca515237cc1069946354608c937424c5c8c706635424c6a8a51923285c8c92b43345d8af27c5f8c30d319a304528c923418a304d31423546d8a517e30c891ba748b70db0c139c1ac511860ea6e8b90ad1d21ac618a92843882ccc115a27c618a3244718c718a2dcbd)
cert_37_12)))))))))
(br 117
(br 113
(k 8 25 0x17e608688cf0e22fc4c8a728c344df0c115e2fc638d715237c8310e27c2d4c30a518e2fc6f8af1a627c811960ee2e44b8d313e2bc2c45f89914a33c6b9be18a33c710df3446c8a70df17e5a86f95213e5992a04a8a522c6897a3645186c8c71e45d8b51c23146b8c109b1ae2fcaf0d717631ca90bd1b2344992b41be498d914e2bc5f9561723245789b1a62fc618b51560bf2f46b8af2b4548e10ad18e5d8cf2445b86b8608d733c5d8c90df27c31c608c92b4628569b22ac5b91a1be1a257877132364618ab196156468c51c216231cad16e4486b8991be2e45686b8d32bc37c6797a15e37c6b90e18a598c316a2dc638cb2141722ac618911a62fc6b95e12a13e3d8b90de384628c92f434c6b8c91662d4618c518e42827c8b0f22644a8b5192344d90df32c7d)
(br 112
(k 8 27 0x1762fc518b91f4588790ee0d918a4b8cf15e2fc5894218232c6a8dd1623348d0cf264182354b10ce2cc3145988d13e2d46a9461345f9160af0b61dc7919a064368bb0d9114388578dd2cc33c5a93e418618dd2b4334618cf15e2cc6e91e19a2b46e8bb2ac18a3c8cd12e16a5185a8bd1d45683a9762fc810c519e3346a8dd14e2c4478569762fc4b8fe18a2e4518d91622cc34c5e8cf284a50b11762fc569be1b2314c90bd1aa374678a51663245d8b915a37ca916e17a1342dc5e98a1863145b96616e5d8cf152488588b30ad134388df19613e2a4911761be2946a8dd1863c8bf0bb334354ab09f19e6c8b722415230c7d15e174498a519a37c268ab0d9176568548b3224354668d31126e8b721c26c518d91122c45586d1a62fc678b71962a485)
(br 103
cert_37_16
(br 101
cert_37_19
(br 108
(k 7 28 0x2cc4d87f10e3344f97a2ac618b516e3744787506689f3a45b8dd16a4086e9321ba29c308b51462dca509f1b62dc618b52fc548334bf16e64836c4089b1422a4328c92fc628c314a2cc17a7494e17a4f8b722c374648e92c41dc26c4f8f222c2ecc50aa2dcd50dd16a3245f8db20c162324a31d22dcd70568b72fc538a50dd2646a8d722436c5e8bb1322b4528b116a18a6e8d50a31162a45d8db12e2d4668d530c314d7192468e7)
(br 107
(k 8 24 0xbc388b52842b8af0671822c4578fe15a31c3f85d8fa14c3089b0a11bc5792616a3044b8a313239c5d8da3343a45a8af19a2acb30c70c134c5693e1366d8638b118a2b46684d0c21d43583b0c52042cc2a88f16431c9513e36c31cbb244162578638b313e36ca11ce4685d8c737c1ec6a8591a6142638b30c51664985a8ad27c324db22c5b86a8599ce1665785994a1a62648b0b31ce166529421ec748ab17615e5c89f0c136c890db0fa1c4638d313e18e4589b1be3245b90e1322d4324db1be31c85)
(br 60
(k 8 26 0x1d22b4508344ad14615c5393215a4485f8d32c45d8688cd0af16229c811861dcc50e717e2244f8cd14e2647d0e91ce264b30d11ce32439cb11661ce344c50e718a3e9821762cc2b8629d227c618cd1824686688d13e2bc5f8e70d12b42644689f192608b92543345988715e2fc5d94a1261a224c358b934c438e91ce2ec5f8b10e929c668b30539a2334699321666097a18614a22c6088319a538bf1a62644f8d11b617a21c428a508f3147507711a4486d8a31062fcb13741dc5e89312a27c5c8688bf14a27c558a712630c6d91612629c3a8b10963144f90a16229c8d0d1224324588c321c36c830e718a30c810bd2cc344dd1d21b44883737c30c4d8d314a1be2f4b305d1a65883e8dd2ec2ec3445d8621d45886a11637c9f05f11615c618bb1ba1d44d8df13e468cd0cd1ba30c4389f1be344893545b8c7)
(br 61
(k 7 19 0x12a1b66e87d16a31c990a1116528e90ba1422bc4f8db1be448749260d639c5198a1ce28c6d8d32341b6518df12630437cc51d25e86f8dd0e91ba2f88b18a284519620db37c608a31562a4528b51622fc749921a236c6e8bf1d22944f8c918624c5899a0c72f45f8b111a294628c91ba5d8b7)
cert_37_28))))))))
(br 116
(br 110
(k 8 28 0x5192a2d4162598cf27432c7d0c115e30c648b526c26c708b31624b87089b12e4f84a8b513e364a10bd14a284518b513627c598e519e5384f85b1c22848f0d9166394ab0b11923346195a2a45c830c5e9b22cc588cf35c32c5e8c31625f8618cf1ae4885885e8c114e32c589b2244548cf1ca186558e11724583f8c91c22cc3346914e2d44b89515a3646b8c320c5b8608c31ae33c308a10e519a2bc5f8711443649b1622d416a6c9963845b9121b2394708b919a2dc5f90e1ae274678a51662d435ca10b633433c9117a32c7090a0b33043384d8d70fa4e8970cb166274668f22ac548cf1ca1ca334bf1c20de364398d719630c7090a1963949116e408548bf18a6d8d5)
(br 109
(k 7 24 0xc51ae31c5f89b1c20b124c578b934c2bc5e82506e1fc6387a1a64b8578b11c2518698b917a2b4a70af1a635431cad14e2e4679221a629c648ad17a354a10bf18e35c5889b1c2548558bf19234cbb06498e1aa698d717a428cb0d30fe2844b88f1362f4d90d519229c568b91362fc2fc6498a32c354d91c2418b70d31422c4548c517a32c6c8b71ae408b30c719e2c4568bd1c22fc5b8d72243546989515229c578bf16e38487)
(br 108
(k 8 24 0x658e516a19631c6993e30c5e8668d51fc17630c3e8610fe6a92e13e34c810628cb17a2f8a918e2ac568b929c25c618e51562d46586518a3342d46993e5285584d8ea274528b916a34c358528d3204638cb21429c5c8c71565185a8bd0cb1362f47519a448698a70a7294728c328430cd10c714226c558b514a16a2ec638ea34c4b8d11ca478728c317a25c508598a11866a8cb22c21c4e8d313616632c7f09b1a64f8a309f23c638238a31964583889519627c6091218631c5a8b92142e49335c34c638ad0fe23c5e8e52c45b826c5e8be1d4388d50c314e5086b8c114a3546290218e558698c514e4582f4c31ae54831c539a6568448a5394668558a510e2d45c89d1ae14e2ac9f0fe65834cd71ca5891a0de18a4f8971aa31c5c84f8650ee26c6a8be12e31c7d0fe18e66869841162478698c71262e4d716e418e7)
(br 107
(k 8 22 0x688c714224c4a87d02b47531c5888117e468498d5162182468b327c12a27c5898e3444b8fe13e2c4bd09b17e142638ab1a64e8458951663246a87f28c1262c4c71a22ac34c9f0c922c8f09d17e2c4a506989f2c45e88b166578b705089315a2c4c715e344698c316e48868831cad142368951461f45f89f0d317226c750fe274578cb17a428558b7186294578d31261866a8e720c2f4268951ce3445f8b10d115630c458ad34c6a9120952bc5e99e15a24ce3)
(br 105
(k 8 30 0x33c1b45a8cb1c2354639262e46187b12e2ec3b87387726c19a2fc6894a26c1263045d88933c5f8a51a2568c720439c6687718e4a86888112a33ca306a8be2544d8cb19a5583443b8be2d46a87512a33c9106794a2045d8c71c22fc6691e1822ac4b89b18e2d4204ad27c136678bf1c2578528cb10627c4d8e10c22ec538771ce2543345f8a718e254739022bc384a328432c708c716a29c31ca11722545784a9aa438638c110e1dc33c811463444a8c516a19e5786792225c4d82f9565882e4d516a3144f8ab0bb18a568d109f1561dc4b89b10e2d4629623848b16e15a17c3b8d51562042d49f0cf22c608578930ee6285197e1362fcb10c51622fc2c88119e488cd16e3848d04f8b52c46286b0b508e5280b14e06f1ac508551343141d8690c5144508f20af33c5f902172738c30a115a3349509f21c708d1196428e5)
(br 61
(k 8 31 0xe508f13a2a4a50cf16623c3789d1522ec550b61a4344cd11a196558e10bd0d22ac708a519424c5e8c31c23a85186f14e2f44687294222c708718e13042d8ee0a13947090e0cf304668ab1c6344970a71562745e8971163849f0648bd3944e8870cd25caf0528a717a5488f02b1161e44088d144498af166384e70e30b33944a8c30cd1c6738cf20c33c5e8e51522945d85d8cd1566884b8ab1762a88d1c21522ecc30bd1c230ce30cd1762a44084f13a23c678af1c6384e71f43943784f94a21c30c709421ca3e8668cf234738689765f8598688b339c618548550fe30c4697e2bc344e519e488394cf1c6294558cb17e384b10478e314e304e51463844f8e70931c66696a1ce274718a512a344558a706d16a27c6087f1222c4e53141ce33c5f9522cc5d89f06713a394608b32ac1bc598fe21c538c30c322c2fcb10b109e27c618cd2d47098e0e33345d8a70b511a27c6098e18e628e11622f4b9)
(br 62
cert_37_31
(br 64
(k 8 24 0x638738c313627c4e8bf30433c6495e15e15a6189b1822fc679ca0e533c5189d06f3241b8729aa39c8d05b0de2ec558c70ab2444b8a50c739c5f9520e726c478a515627c6386391a2ec7199a0af33439c5988d0de27c4b8ab30438c890e32745d8668c112e2a45388d33c21c428510da2ecc90c73542ac33c6495e304e517e3086a8c92c4394738cd1562fc4787291238cd10cd1ca20c718578e51e46384989d1c6294738910b32bc538e50e32c48d0e530c648d53141a23044d1362bc3346891219e4e8e70d11ce3045f8ea2c419a678bb17e308c50bb324bd0d113a184468c30cd244578528c311a2745d95214e2fc4987f13a3446797a15e27c718a5314738b132c19a2ccc514a17e4b827c6f0e63a86690e29c4784f8cb16638c538c52243348309714e5484b8ab186738d11aa708b7)
cert_37_39))))))))
(br 115
(br 107
(k 7 25 0x2c45f8b50e2344708930c1186368cb0658c1334709023744a82b44e8a53048b16e0cf334851460c31aa608cd1ba2c44a8811222d44e8a32845988d1c60bd15a2ac609123442dc951260ea2ec4991638cd30b716238c628cd19e478608a51ba204458a31a62cc688e31c2438304698cd1c25d88119e38c5b8b31ba418db)
(br 106
(k 8 26 0x1be304708831263246582e4db34c6685e8c914e17a588930d317e4c92a2bc324658cd15e304498e117e4085d86d97a384398c921c12a29cbb17a314568971963346e8c915e548658cd18231432ca91c25585d89515a384648af0d317624c4a88715e3a81d2cc1562ccdf1822b45f9421be14e1f4658ad34c37cab19a44834cbb18a2f45f8a715e2cc3f8811423846599e0cf11232c5581d1424a89d0ab196548c50bb0c23694a0b925c3386f10e1cc2ec8314a2a4568891023245082696616632c9315e19a2ecab1c233c6291a0c11cc4188111a294708b118a1763c89d1122bc15e60952176598cf15a32c2ecd322c5b82ecdf19a1b669854956152528538ab16633c6291a0a137c699160cf37ce10559be34c669123746590a0af24c2fc8b0be29c2c8611522dcd1)
(br 105
(k 8 29 0x33c3a8af18624c468e31c44c82d4c71c61bc66877172608718cf17a208648cf0f2334418af144182718bd18e3d82f4890f6304498990c138c810b91926d8718bd0bd1d46d92e1b637c568cf0cf204a70c71b6304ab03a8cf0be4087b14e38c288ab1be5986089716638c3c97615a31c6084d8c71562cc6d9121be334678b329c3245c8cd112518b528417a518df11224c3247191a192508a51562d424c318df3042ccad19e488234e30b5204324638ea3345d8b321c2cc639962dc2f46d84112603697a448a7126568b719637c8b0b718232c538659261b628c3a87915e4783e8b519a23c8714216e459a20cf28c6f8ad14e33436c718b31d438c5989515636c890c93445b8c3196428e5)
(br 104
(k 7 19 0x668e518e4d996304172728bf16a3346494615e2a46294e0af2fc728c518e2c41b4579522d4518a724c152274cb08128cb30a3182508284a305a97e29c729822cc8f0c10bf0be224cb1362945a8b31622bc2fca311e29c7095613a294558a917e2d4294c11622f48b0e117a2cc274518bf172658990538b328caf21c5b8db)
(br 103
(k 7 25 0x648511961e4708648cb1c22f85c8ea3343d87109b19225c428cd196408668c3196254a704d95a32cb11c61be214668e315a2c44b89d2d4324538af1c21864094a12e26c6397a1ca1c24c8b317a334bb17e09916a6486116638c63946132384324bd1722c47282e4752ec8d0c918a2c43249b10a18e59865172384a10ad1be1ec518a10e23848f0e11be2848b0e11762e4538bd1362145988b16223c508b514638c89)
(br 62
(k 8 20 0x6e8db30c334a90dd19a4886d8dd1662fca10e5166448e10cd15e23c538a50e131c6f9821b6304304528be2ec668a709113223c448a51d4468e10c71c25998a0af37c36ce513628c508bf0a31be7084889713224c4489518a2bc538df3043946d8bf374669021822945f89b1463346d96a1822b431c608d61ec598a311e1c236c9b0c318e6682eccd25c304708b3244304950c12d45f85698a5e8728cd17e26c6d9920c1156548708f61764885594e1222ec4e92a3745a84c883176628db09d1b64d837cb51ba598729921522ac3a86713a1c21987f1ba4499613a32c5f8ad1222d45e86087111e20c518e131c6d8dd15e718b7)
(br 64
(k 8 26 0x6586f9823744a82aca90c620c4588711a31c6e9ca28c18a5487912a2745199a0ad17e548a32f44d83942e86d19a658871ba2b44a89b17a1965f84d8bd37c990498631462fc208530e22546e9965a813a234cb1ba728c70992f4668df136448a10dd1be1be274668dd0c61d44399626c5e8498a931cb10c314e28c4d8bf2bc0a91626288912e29c639be19c5085496a28c5e8af2cc394668c70dd1663a8b10a7304c90cb16625c4387f18e1dc2785514605126c4a8c51ba2ccbd0c52842f4a90b312e28c830659ca26c6f8b3224314b10cb21437c8d15e3245f9b60cb3144e8c317a18226446891394598df1ba708618a914e15a438af16a17e2bc910c50c5304498751361ec598a31c2638db1ba718b7)
cert_37_48)))))))
(br 114
(br 103
(k 8 26 0x3245d8d732c608b10cb26c668851ba1ae2c46486c9ba31ca30a9075106658b12943444c8a919a6a86b88316230c4a8dd0b11a2518d92bc1a2518d51823646293e17e364418c91ba3143746495209a2646a84f0ee3746c95e1764f84194a334a10d719a304508d917656832c6e8c5264568a91422545f89f2d4334608ad09b15e508bb0c6314db0cb10a2546e89b1b66f8668b31861bc288751aa1423646197e07530cb50ad2bc6b9260b110a2a4bf1862b46a83a9ae2bc5a85d96637c3746b9b618636cc52341525086191a3646b8508af1b26e85d97e0a532c6a86f1ba35c5f8951625a8c51b6458284628d11ba518d50b12b430cc119a162214b31be19a6d9121823745684716a1822a46e97e294638c5192478b7)
(br 101
cert_37_50
(br 108
(k 7 21 0x408a51c6324588bd1ba27c59836c7909e6089915a3541aa1fc8b18a304354608bd1722ac9b1520b9144c32fc5b8708a11622cc1863c84f30409f1e4279824c85f8aa22cd70dd15a36c708d712a314598b723c3845089314e36c558b118a0ab1e4279821c64c8ad1aa4686a8ad14e2cc618b71b635cb50d71ba2945e8a71c6314304539861823745e97e35429cb52242dcd1)
(br 106
(k 8 23 0xbb17e5e85c8bb1be2646d85c9c6498264932541b63f8c717e3846f87093a324a10e12b419c5f8c110236cb505f8ab26c6386d9be1be2fc1d19213631c5505c8db26c718c91c42f4638a118c2b4e12441065094a0db2845e86f1c61c631c9329c29c568931ae5486d8e30fe2b4638e11be29c378bb1924685085d93618238c931c22d42ecdb21c25424c488610fe334468b51c6558c92bc27c4d8a90df1365084c8a91924a8870b91766d86d94e0ab2e45e879132324468a738c1ae5c8cd17a7090a0a718e2ec93192384d10b113238c548af0751322842acdb1a25c8e10db2d42ec1564989b15e27c318a12e4bf22c5b835c930c714e6d86f85f94221c528b52ac36c5c87114a458d10db18e17c358630de27c6890a38c89)
cert_37_59))))
(br 113
cert_37_67
(br 112
(br 63
(k 7 19 0x19e19c438a514e23c5d99a0ad33c528a73645c8568b930c3345289f15e0c33346c95a374c505c8c31966c9ae0bb18a33ccd2fc15a6c8a93541ae2248d18a2b435c528791062b49f0770ea2b4b113a13a2c4679222cc6e86e9961ae619820b11a22fc790a71ae354508cb22c2a4b937c5b8c9)
(br 64
(k 8 25 0x19e1a62acb50ea16a4b84f94a1424685a8b31be2c85a8df1c40f2264bb1926286c8bb13e33c27c6c8a729433c7506c996628820a72bc508b518a2ac5d95a0c133c628d919637c25c4787b1be6691212625c34caf19a1ecbd0a317617c304598a31d46498617a2944f8ad19a438618bd19a13a5685d99e3146590a0c13146685395a37c679220b325c648c315a2f4628870c917a3146590a6d85e8c515a304558a90972ec30c568bd0da36c750c11962b42c8c30f64497e1a637c2f88519a1ec628c317e2ac5283588514a478cf0db19a2fc6291268834c9f146364364678822ac498bb0499765f8628bf34422c4e8c11a618a418730c510c890d91a2438db35c32c418c30ea2f4568568c5244668bf1a26a8b70b51b62b4538ab1ae3043045a9221a65e8669522dcdd)
cert_37_78))
(br 111
(br 63
(k 7 22 0x628c71e44588312e2344f8b314e2a45d85f85f9b229c2fcbb0d91765c8851526a86c8bb2f43145f8ad0ab15a2ec638d92e4549860a519a3146189b18e6c8853742ac6e8650e615c3b8db0b123c31c6e94e19a36c810dd3545e9a20d917e4589f166374619ae2dc16236c438570ee1944a8d71862f4638f213e3645f8db186458334b115227c618ab2e4cb0dd16e294628b31b632c548d112e678c9)
(br 109
(k 8 26 0x1b226c4995a254688d50a70f6588688cb14e3549f16631c1b25789b1663146993a1921dc4f8cf18e2c4578d91a24c86987914e2bc6c84993a5083246293a2c42b8d117e2cc6695209b2c4578a71b2192548d10a92fc8f05789b186648d319a2c4398ad0af1b2678d52340a1184d32ec1e44e8d30c52c434c8f15e18a6886292a15e344258530c518624c7711e2a8428cb1862bc751aa2ec6c8c7204354638751021cc5d8bf15e558b7049895102314698d125c3d8d514e31c6786393e1862845f97618a658ab16e4582b49b18a34c618bf1760ad214730d92ac6686696632c5b9061b22845388113e192548c719a1aa558689762dc870c50d12fc618a11662ac468cb087334548cf2442fc5687d1a6142214498a90ae2acb312232c688cf1762dc89)
cert_37_88))
(k 0 0 0x0)))))))))

end Case36

namespace Case37
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 37 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 37 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 37 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 37 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 37 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem cert_38_0 : ClosedState 37 238 (0x440000000000000000002000000000, 0x100000000000000000000000080000000000000000000000000) :=
(br 62
(k 6 19 0xd917a26c518d1102324608c51762ac2e47098e0ad24c5e9ae37c3044c8a91b216e4889b14a14a2b8c719a35c850c114e31c558a31ae37c830d916e3145297e1561dc6c92a1562fccb)
(k 8 24 0xc317e314194518cb26437c638cb17e3c8b705f12e30c7095a1863445f94a1865a831c9317a2fc6f96219a304688df1962943447095e2d4619121be0d72e4a314e1cc6a8c10c332c384bf09331c384af1fc2bc5a8bf162384950d11623042b4609c23148d0e11ae2b45288915e28c658c32142e44d8bb186384b30669862dc478c516a384578b31ae54832c5f16e6c85c8e11ae30c658d913e1b2304a316637c589561862fc30c9512e2946a8628e12ac31c5f89b2c430cb50b52a42dcd919a45830c8917225c4c8bb18a3445882e4df22c354ab152186468d91666485b8811722642cc7b1921c2608770c937c588b51aa31445830c8529c3546c95e1c2638638c918637cab24437c6c8559961b2518d5126156314568a317227c638f21c22a45c9663242b4d721c1a25b88f14a2a44486c8f62642bca316a304648df0991a26586f87b30c3846195a196364648cd2cc2b4c70d135c83))

set_option maxHeartbeats 8000000 in
private theorem cert_38_1 : ClosedState 37 238 (0x440000000000000000002000000000, 0x100000000000000000000000000000000000000000000000000) :=
(br 103
(k 4 7 0x136294548b51861923046589b14a438d7)
cert_38_0)

set_option maxHeartbeats 8000000 in
private theorem cert_38_2 : ClosedState 37 238 (0x401000000000000000002000000000, 0x1000000000000000000000d0000000000500000000000000000) :=
(br 74
(k 5 12 0xd319a284518cf17217633c5c8c71e428c6790618e1b4ab0d319e1546696a19e6a8cb)
(k 8 26 0x5e8ad19e1aa4f89917c2c4b70990ee28c4f897162558598d317e33c1f4971ba16e5599215a264bb0bd1ba3242b4b71623546590a0971023044289917c5b8c90f22ac12e2f9ba198324398871565b85c8be34c930c11362c44887710233c5c8dd0ad1bc2b85b8f21ba1dc589560da6986e92e1322c48505c97e6a9160e61b4608b11762145b84287610a3545f12210a5589b17216e17e3e8d51362e4350cf3742ac588971363746f2841e42a8bd18e2c44c85c8c724c5d99a08515632c4b87f1021323747917c24c4d8bb2846696a0dd22c508df16e2d4669520bb0ca15c548df1622f46392e10e6984b9261965c8398810760d46f8d51725084d9562d4a50a117626c518cb13e2d4294ab19e3748f0c70c716e2ac9b1961922dc970d32cc6a869891082354a509b12e3545294223c19231c791a6498368d519e5f83a45f1423244b96a0a11e4cd20c2e4608bd1762a4568a31962942fc830bf284d1))

set_option maxHeartbeats 8000000 in
private theorem cert_38_3 : ClosedState 37 238 (0x401000000000000000002000000000, 0x1000000000000000000000d0000000000100000000000000000) :=
(br 70
(k 5 18 0x2946990e15a2885287e27c608a316a18e238990cb10628cab1522545f0df17e508639aa17e374c9)
cert_38_2)

set_option maxHeartbeats 8000000 in
private theorem cert_38_4 : ClosedState 37 238 (0x401000000000000000002000000000, 0x1000000000000000000000d0000000000000000000000000000) :=
(br 68
(k 6 22 0xfa2d43245f88111e27c27cd50d628c9b0b719642820cb70de25c5a8cb1943d8e90a916a668668b52940cd26c648a91d25b8ad2445c83246696e5e85f8b91262a4519a22546e8d3)
cert_38_3)

set_option maxHeartbeats 8000000 in
private theorem cert_38_5 : ClosedState 37 238 (0x401000000000000000002000000000, 0x100000000000000000000050000000000000000000000000000) :=
(br 115
(k 0 0 0x0)
cert_38_4)

set_option maxHeartbeats 8000000 in
private theorem cert_38_6 : ClosedState 37 238 (0x400000000000000000002000000000, 0x100000000000000000000155da8008006aab000000000000000) :=
(br 86
(k 6 15 0x6486993630415c398651764b8648c31dc4f8738e31be2ec5b8db186314a70d32fc34c6d8bb1be518718db17e30c5196217634c5888117e39c7194a2e428499)
(k 8 26 0x2dc6080894e1a64f834c718b314e448698e31f46d8ab09e1cc11c3285118a2cc558db2445d9ce0b70ca1cc5c8738ea314448561ce136338be1f83245d8d316e738bd16c136608d31760de3243884f98a488d20df2f47394a0cd1a638c4d9821221cc5d8331c66f88128417a36c4f85617a37c5f2641c66f86d8ab2645c84f8b91562ec4089b1be608ee0b31b63386f98218273836ccd1be5186097614e2244d8649be18a518a534c5f92e0b9284738a304d8b71be50982468698bb08117628c6f8a516630c538609b6192718648e31022cca11142dc334e70d613c618df1462f90a09b17238cc10cd2dc2cc5c8c511a518990a11926f95204d9a637cc10bf1022ec4d8c31be5189702290a538a11b65a838c6f8a91a63e85917a1c64f84494626438c4d8c91ce28cab0e714e4b828c672e434ca117e1422fc4b8b9294b1))

set_option maxHeartbeats 8000000 in
private theorem cert_38_7 : ClosedState 37 238 (0x400000000000000000002000000000, 0x100000000000000000000155da8008006aaa000000000000000) :=
(br 60
(k 6 13 0x1c637cd3182334378c512e2ec2ec519b613e2ac34c971922fce70d31522044c8b11be33437cb916a508698df14630cbd)
cert_38_6)

set_option maxHeartbeats 8000000 in
private theorem cert_38_8 : ClosedState 37 238 (0x400000000000000000002000000000, 0x100000000000000000000055da8008006aaa000000000000000) :=
(br 116
(k 6 11 0x2e44093617655834c8517a4b85b8bb1862e45f9460ab2ec5b8bf10230c6d8b929c142698a51722fc618c5192568b3)
cert_38_7)

set_option maxHeartbeats 8000000 in
private theorem cert_38_9 : ClosedState 37 238 (0x400000000000000000002000000000, 0x100000000000000000000055da8000006aaa000000000000000) :=
(br 87
(k 6 14 0xd30c128c3047199a264314a905598a38c770c51a6234559d230c2f4db0db19a3a4718c31ce59837cc112e204628cd16616e36ca51c62aca10c317a37c6d94e1ce30c558db2fc36c3a89b1c639c3346f94629cb9)
cert_38_8)

set_option maxHeartbeats 8000000 in
private theorem cert_38_10 : ClosedState 37 238 (0x400000000000000000002000000000, 0x100000000000000000000055da8000004aaa000000000000000) :=
(br 73
(k 7 17 0xf2668df0d62c42c45a91226c558b305d99a2c45594a2e412e2eccd14a2345a8ab2bc1563c8731521ac5189f1625e85286713e2bc4d8559761563a44f8a715c2d4bf0bb1624b8a909b1565e9a61662e4648df30c34c5d8a51562cc629ce15a2045789f1362c45e8c3172324e3)
cert_38_9)

set_option maxHeartbeats 8000000 in
private theorem cert_38_11 : ClosedState 37 238 (0x400000000000000000002000000000, 0x100000000000000000000055da0000004aaa000000000000000) :=
(br 99
(k 6 11 0x4b8b31367387397a3a419c608b11d237c850738cd19c2c4d31764987495618238c5c87497e578598c31722c4668bb14e3a491)
cert_38_10)

set_option maxHeartbeats 8000000 in
private theorem cert_38_12 : ClosedState 37 238 (0x400000000000000000002000000000, 0x100000000000000000000055da00000048aa000000000000000) :=
(br 69
(k 7 18 0x5495a698699c61a63b8718d329c5f81ce6995a598c30628b3156699462e45b8628c90c924c558b90b31722aca117e1c630c528ee6f8af0b11562cc5c85897e34c5d98e0ab18a698c1142294598b91527486f8d315630c608e31726d8cd)
cert_38_11)

set_option maxHeartbeats 8000000 in
private theorem cert_38_13 : ClosedState 37 238 (0x400000000000000000002000000000, 0x1000000000000000000000559a00000048aa000000000000000) :=
(br 106
(k 7 23 0xe31b630c2049b0ea2cc5b8ab05a9422bc358c51d2334910991223486f0cd1be2ac5992e15e3a48d05f0c51d22ac2b0db156398ee0811c65793e19a738578810f227c4d87492e5286d8ab18a18225c4d8ab15c38c628c927c3a46d8c51bc334e72143345f8b51323247496213638c30c5f9be3a4669162b42b4588c131c1866f8c717239c93)
cert_38_12)

set_option maxHeartbeats 8000000 in
private theorem cert_38_14 : ClosedState 37 238 (0x400000000000000000002000000000, 0x1000000000000000000000519a00000048aa000000000000000) :=
(br 110
(k 6 19 0x698b31c630c5f95a2ac5786b0c117a264468931c62fc568b528c1aca90c71a62b4508f227c2f4468811321ce5389f1861461c44f8992ac2d9222c434c638c115a428638c10b22444f8b122c648e9)
cert_38_13)

set_option maxHeartbeats 8000000 in
private theorem cert_38_15 : ClosedState 37 238 (0x400000000000000000002000000000, 0x1000000000000000000000519a00000040aa000000000000000) :=
(br 71
(k 7 25 0x36c16218c5c8750b22044f9b639c518931922946a8b505e912324c30c129c1aa338af2cccd04c8b3334618ab2ec314558750b930c6489f0a115e2c8668c92a430c931761422ac6d94e6f8608691921863986f8fa314739c60a11462ec2bcb3334e90b50e239c4d8bb1c61ce548c131c2acdd)
cert_38_14)

set_option maxHeartbeats 8000000 in
private theorem cert_38_16 : ClosedState 37 238 (0x400000000000000000002000000000, 0x1000000000000000000000519a000000402a000000000000000) :=
(br 67
(k 7 25 0x16e28c38c911521b45a89713e1462acdf05c946164488630e61ac4589316e294478df16a2fc588ab31c2e4b30a316627c3b8990ae2fc6f8e333418a334a315619a508df17e2d4af0668b116a5089f0de39c638b30609ce37462946142579a61561c66f8cd1666a826cd317e354304af1421bc11c5b0d51dc5b8ad192374e90b91823346a82c86b1be4685b15226c4f8e70df29c5e834c4f0761aa668629be29c5e8ae38cdb)
cert_38_15)

set_option maxHeartbeats 8000000 in
private theorem cert_38_17 : ClosedState 37 238 (0x220000000000000000002000000000, 0x1000000000000000000004000200000000a8000000000000000) :=
(br 71
(k 6 20 0x9333c6b8d919217e5586c8fa314324c70c918a3784e97618a35c4c8bb18237c638be0e2324378ab1221a44c96e18a31c5b8c92343046298618a28c548b12cc2ac3494e17e2b46c9c2186284af0a313e29cd1)
(k 8 23 0x318538731763b8b30b11ae2e4628ad14630c8506b90a2f4508c71620cf10a629463446f8f61a23845e93e16e37c608b115a28c3889f0cf1ae2b4750b71be31c588a3194294628cf34c930b713230c628bb0992cc34c588df28c688628bd14a2c49318e3c85f8ad16a27c428c716e3844a8a91a633c9109f14e1ec5d8b11c21bc698c116e2d46291a1ae2b4708c50a11ec314a30d724c488629a63448906794e37c488b315e31c5f8ad0d128c4f8569c213e4685f91235c5d8c52041be4f84f8d718a37ca31862e4304618a329c7d0d118a28c27c811222ec3e8891722c45f99215a27c378244b724c5e8628b728c688e13643145a8314b71dc4f84f9460ea13c2f8771be2f4578e124c538d31725582f4a30aa294254c515a3244f86c89935c638688b115a27c5c9be14e31c528d72bc8b))

set_option maxHeartbeats 8000000 in
private theorem cert_38_18 : ClosedState 37 238 (0x220000000000000000002000000000, 0x100000000000000000000400020000000028000000000000000) :=
(br 67
(k 6 18 0x17e6c8a110a1f45e89f0b728c18a3391e146314639161ae28c2f8a72246f8638bd1be4984f8a717e364708bd1be5585e8d92bc3146f9821622f4548a313e1d46b8df33c33c4f8b318e2bc6c89515a314d1)
cert_38_17)

set_option maxHeartbeats 8000000 in
private theorem cert_38_19 : ClosedState 37 238 (0x220000000000000000002000000000, 0x100000000000000000000400020000000008000000000000000) :=
(br 65
(k 6 14 0x608c713e18e2bc4e91e0c72bc5e91628c6886094e3142545a99e0b533c5f8ad13e30c548b914a31c459be1be6b8d9)
cert_38_18)

set_option maxHeartbeats 8000000 in
private theorem cert_38_20 : ClosedState 37 238 (0x220000000000000000002000000000, 0x100000000000000000000400020000000000000000000000000) :=
(br 63
(k 6 14 0x384698bf18215630c688df1d46782e4a11f46b8688c117635c8d067942628518c714a34c4885689e384438df24c17e508ab13e2e46297a1563445e89f17e6c8c9)
cert_38_19)

set_option maxHeartbeats 8000000 in
private theorem cert_38_21 : ClosedState 37 238 (0x220000000000000000002000000000, 0x100000000000000000000400000000000000000000000000000) :=
(br 101
(k 5 12 0x6f8670ee2dc618a709515a264538b72344488f0a71be3245c8ad1f46c8d3)
cert_38_20)

set_option maxHeartbeats 8000000 in
private theorem cert_38_22 : ClosedState 37 238 (0x210000000000000000002000000000, 0x100000000000000000000420000000000020000000000000000) :=
(br 67
(k 6 12 0x2f45685f8cb17a2a49505f97a2a4ab07319234c9f0df16e2a45686e93e4583e88916e3745f8b1176598669b21622fc6599e1aa2145d87b15a324c5)
(k 8 23 0x2846a88918632c6e8d90a717a3746297617a5f85089912e2746c95a16a2042d49317e33c5d8b709329c9f0cf1122745e8dd0cb1822dc9f04499a1d44f89716a164a715a0f22245e97e294950bb16e2945a8c11721d44a8dd0b72b4a90ad16e2542fc9f1ba2a46c8cf24414e3389d1722b44f8971561222e84f09f2ec33c6c89f2bc1d4c10952fc6f8fe15a29c6f8d514224c6e8c32c42c4618c11962fc568cf34c2fc5d8c51aa16e3142f8b51222fc950bb122528a91a637437cb12cc17a578df1aa2a46e8950bb2ac6c84e8b51764f84a8912cc5885e9a6468568d91262945c8c519a2fcc902f9662ec5b8a119e1023186c87d13c2ec771ba1422c4678bf1764f8c11721b25685d9924785f8b718a2b44c8b913a2ac2fca70bf2f45485f99e18a2c4790c117e33c5b89327c33cd90b518a648678bd0f6264569a63348b))

set_option maxHeartbeats 8000000 in
private theorem cert_38_23 : ClosedState 37 238 (0x210000000000000000002000000000, 0x100000000000000000000420000000000000000000000000000) :=
(br 65
(k 6 14 0xdd0dd2c4388b90dd1e433c6587925432c678a51522d48715a1826285e8c319e314910c318a2c4b30bd18a2acd90c319e668c9)
cert_38_22)

set_option maxHeartbeats 8000000 in
private theorem cert_38_24 : ClosedState 37 238 (0x200000000000000000002000000000, 0x100000000000000000000431af00000020ee000000000000000) :=
(br 71
(k 7 16 0xad0e91ba5d88b13a166294518df1d26885d8810de2745b8a51ac1aa3747495e5389f0af1422946f8b71726d8a904b9d22dc5d8db31c2bc6a8b50b62a4598692c43741e4d113e1a25d8c72fc354314a71523442e8bf39c1a227c8d1321a25f8b11ce37cc1)
(k 8 22 0x688e70ca2d4264559161a24b86d92a2dc3749f18e1422ec638749a21563745b98a122549661be374748db0b90d117c298e91ba2cc3449713a1a23595e1be28c748dd1b65f8688559be1cc548dd132488688c127c6397a0af0e231ce90db1d26f89d0e91ce3586f89912a5f89f05e8dd17e3146186917ca316e16e30c7389f1be608b529c37c6d8d11d216e568b90b718e2cc749161a24b86d9461d22dca70d11d236cb52940c319c3c92e17e374618c72bc17e6f8e9172458374df29c4f85a8e73043045a8a1166294a30e72b4b10688ee1cc738a115a1ac3c86f05e8f23445092e0e929c688a115a4085d8c30bd2bc559320d22ac5688122c2bc7389d12e1cc628b31162dc950ad186448c11be12a2d46e86312e2b4458891422049f0e71be3a43184716a588598e9142264448748a11123589d1be1bc3445b8ad2545894a0e62c45e8b51be2dc4f88913218e27cab244d5))

set_option maxHeartbeats 8000000 in
private theorem cert_38_25 : ClosedState 37 238 (0x200000000000000000002000000000, 0x100000000000000000000431af00000020ae000000000000000) :=
(br 66
(k 6 19 0x30c354b11562544f8a315a15e2443986b14a1743a88916225c3689d3a45b8628c71aa27c5c8991126e8b50629aa6086f8b736c146628c70c52545889d0c736c29c6e93e304bd)
cert_38_24)

set_option maxHeartbeats 8000000 in
private theorem cert_38_26 : ClosedState 37 238 (0x200000000000000000002000000000, 0x100000000000000000000431af000000208e000000000000000) :=
(br 65
(k 7 14 0x458b93a45189f13a2b4638538950d6304589aa0b3354628dd13e29c5a9a217a3143b8ad18e3444f8e937c2f44a89f18e2d45897e17e31c618d11be3a4db0528ad314638b10c715a2ac5714617a6d85688f1423046a8c51ac538598a31b629cd10d11b64a86f8a72fce7)
cert_38_25)

set_option maxHeartbeats 8000000 in
private theorem cert_38_27 : ClosedState 37 238 (0x200000000000000000002000000000, 0x100000000000000000000430af000000208e000000000000000) :=
(br 108
(k 6 17 0x2cc428990598c33545b92e2e46d8598bd27c6e8b10b72fc6886a88d13e3744c8a50dd204314911b63442dcbf1624786a8dd13227c5f8b71a21bc4094618a2542fcb70b73543549f22c25c468d114a2e46d89f1aa418e7)
cert_38_26)

set_option maxHeartbeats 8000000 in
private theorem cert_38_28 : ClosedState 37 238 (0x200000000000000000002000000000, 0x100000000000000000000430af000000008e000000000000000) :=
(br 73
(k 7 19 0x6f8b70b3102374688e70d214c2b4688d615e27c6f8dd2443449535431c6f8e70ea2844794a1ba2dc689d214a354354689be18e7386f8ad0ea2d4c30c3184830c72e4254748c50e92bc5286d11e27c6186a94653829cd51be6086a8c7142304b10d115631c344d51721aa4f8b10df304bd)
cert_38_27)

set_option maxHeartbeats 8000000 in
private theorem cert_38_29 : ClosedState 37 238 (0x200000000000000000002000000000, 0x100000000000000000000430af000000000e000000000000000) :=
(br 67
(k 7 26 0x5788f1ba2b4538910b32dc608831322d44e9aa37c5489f0df16a5885a8b129418a6a86e96227c4e97a1d25f81acd517e374bb05989f16220c5e9aa2fc549ce0b22cc5b8a91d26383a43543f0a73145312a12a578a3176176568578bf1322b46b13e31c2fce73443a4344531ce2f46086f05d22c5b89913e6d81e44e89f3545e8bf0d522c688dd15639cd9)
cert_38_28)

set_option maxHeartbeats 8000000 in
private theorem cert_38_30 : ClosedState 37 238 (0x200000000000000000002000000000, 0x100000000000000000000430af0000000006000000000000000) :=
(br 63
(k 8 21 0x738568a712a264509aa3142782244c9aa3582dc539aa2ac4e8a918a1aa7391e1aa1cc548992f40bd2bc3a9a22a4478ab1862b4629822e418a1544489d10220c6b1460ea2646392a6e85c8dd12a25c418d11ce6c8518c10c10ee6e89f12e39c2a8c716e1ce479b608918a39c4b89313e2acd50db1a227ca721c0c31ac6705e946174688490aa4585b8c721c30c498892ec6d9be09911a2dc618d92bc4e82f46913a1a2268ce1aa2a468916142638db1821aa439d21ba18c528c315a39c638618bd37c3045691e1ba748d92c4364738a30a32f4748b109d2945685e8db1a26f8c702b15a31c8f0d12ecbf)
cert_38_29)

set_option maxHeartbeats 8000000 in
private theorem cert_38_31 : ClosedState 37 238 (0x200000000000000000002000000000, 0x100000000000000000000430af0000000002000000000000000) :=
(br 62
(k 7 15 0x1b61a22c4a10a51624986e9d2364364508c712a2d44f8ad14a2ac6f97e10e15c6c8d106c9461ccbf10a27c6397a1861d43485e9021664686b15629cc505e8bf3742f4a715a3146f9820b314e6f8ad17e2f4608d10a71a23045f8a523c34463926254e7)
cert_38_30)

set_option maxHeartbeats 8000000 in
private theorem cert_38_32 : ClosedState 37 238 (0x100000000000000000002000000000, 0x100000000000000000000607be00000028be000000000000000) :=
(br 69
(k 6 14 0xc914e2e4c10b31aa30c568568d51dc5b8a718a15a5c8568a314e30ce30b114e578e131c26c598a708d13c2f8558a63542bcb50a51aa2e45a95a25ce5)
(k 8 23 0x28cc71ca244298ab182122264518a51723842dcb31564e82dc5a8e71562ccc91362a45c87398a1662d4559aa384608548d530c6f0618c5172728708c914e608a92f430431c3b89911a29c5e8be2e8608c30c926411a1589914a26c511521862a41e4571321d83048d17a6285e8973547085e1363542f4a71c230c628708c713a548608c714e5a88d0a716e2d4618a918a2e4e50fc234648a313625c4e8638c113a738468a918a2dc5d8e31dc1aa428e730c39c5d89512e3543097a097304e1132278728e7176384384c113625c4c97e0771c226c5f982394598b70e53141bc3888512a2dc6298e18231c7094e1c2508718d528caf0ab18a1824d8af0e31123142f91a18239ca713218e6486397218e2eca114a0c3214578971767282eca7136384a90e52c4ad))

set_option maxHeartbeats 8000000 in
private theorem cert_38_33 : ClosedState 37 238 (0x100000000000000000002000000000, 0x100000000000000000000607be000000289e000000000000000) :=
(br 65
(k 6 16 0x2a4628b50d52cc718378a51622746a9ce2dc314548910e62d46a986073986718d51ca2b43088916626c538c52bc3043889b1622645b97e162314e10519ce29cbd)
cert_38_32)

set_option maxHeartbeats 8000000 in
private theorem cert_38_34 : ClosedState 37 238 (0x100000000000000000002000000000, 0x100000000000000000000607be000000089e000000000000000) :=
(br 73
(k 5 12 0x3948d1c22f41ca6a89b0721845995e2fc548b718a1ce1523146a8b12bc5f8c91762e4c7)
cert_38_33)

set_option maxHeartbeats 8000000 in
private theorem cert_38_35 : ClosedState 37 238 (0x100000000000000000002000000000, 0x100000000000000000000607be000000009e000000000000000) :=
(br 71
(k 6 14 0x16a2bc628b7152728244a11ce12a394af17219c4984898a2a4c7022cc931c728bd16e38c2f4af1ce538234c730c1ca6289b12e39c5d8b71865f8e1)
cert_38_34)

set_option maxHeartbeats 8000000 in
private theorem cert_38_36 : ClosedState 37 238 (0x100000000000000000002000000000, 0x100000000000000000000607be000000001e000000000000000) :=
(br 67
(k 6 15 0xbb3945b87298a0ab2144998e0bb2144988f16c31ca107298e5781c45a8a916224c4e85791e638891722ece7026c5a976729aa1aa5f8e1)
cert_38_35)

set_option maxHeartbeats 8000000 in
private theorem cert_38_37 : ClosedState 37 238 (0x100000000000000000002000000000, 0x100000000000000000000607be000000000e000000000000000) :=
(br 64
(k 6 21 0x5591a2fc578bb0c22745c8e131c31431c438951242d88912228c4b8718e118c38cc31363243248d1761ce4e9821825e830ce31c22945e9520e330c4d96211a21c4e8c91721865e85d8ab1522c44c8972bce5)
cert_38_36)

set_option maxHeartbeats 8000000 in
private theorem cert_38_38 : ClosedState 37 238 (0x100000000000000000002000000000, 0x100000000000000000000607ba000000000e000000000000000) :=
(br 102
(k 7 26 0x39c5b8bd0da144609361a46117e16e39cc507289726c850ee1662f45f8c916e25c530558b726c348c90b712a3b8851bc314e10c91c2274558e72441664d89d1222545e8970e71bc7091e16e2f45d8e11ca5285f87303292e1dc4087512223c438a51ce2fc4a9763145185b966394890e12846a84489b12a1a4378b70da17e5e85b98a394990bd1c231c739520a52cc548c7192354738e11765a8e3)
cert_38_37)

set_option maxHeartbeats 8000000 in
private theorem cert_38_39 : ClosedState 37 238 (0x100000000000000000002000000000, 0x100000000000000000000607aa000000000e000000000000000) :=
(br 104
(k 6 20 0xbb2fc5b85b8b5176324469461cc16e6690629c6a8e50bb1ca2dc930e51ce3b88f0c11ce3348b09d19a548b10a71865685f86d1022344589d1462545d87295a438e3)
cert_38_38)

set_option maxHeartbeats 8000000 in
private theorem cert_38_40 : ClosedState 37 238 (0x100000000000000000002000000000, 0x100000000000000000000607aa0000000006000000000000000) :=
(br 63
(k 7 20 0xbb3844d8c514621c4b8a70e7344234bf13a0c33846889512e274539221ce508ab3041422d4d51c623439c5f926122234b710e2547098e08513a2d4358e117a738bf1a2588294bd1263445b86295e21c3446a9162145884189d18a354438bf31ce50738d12744984a8d118c26c4a8bb13c2dc4b8e71aa2ec77054956628738d5176478e51c6668c9)
cert_38_39)

set_option maxHeartbeats 8000000 in
private theorem cert_38_41 : ClosedState 37 238 (0x100000000000000000002000000000, 0x100000000000000000000607aa0000000002000000000000000) :=
(br 62
(k 7 16 0xab17629c4b86f14634413c1e8bb15a25c4e97e2e4c10468a12c4548b518a23c30ce31162ec5c8a71c26384286098a2e4648971763444986489320c5a8b70bb16e3448b05397a4484989513a3145c98e7282ac54936284448c51c20f22746291e3945c8d118e38ccd)
cert_38_40)

set_option maxHeartbeats 8000000 in
private theorem cert_38_42 : ClosedState 37 238 (0x100000000000000000002000000000, 0x100000000000000000000607aa0000000000000000000000000) :=
(br 61
(k 7 15 0x728354e51924d83545f9ca3043948711c5488d08f15a2d4578bf1aa61823c609ca2945c8b31aa6280b43489110e25c5798217e3144b9ca2c4648fe0b317e1f4e71ca2a429c599860a912a2b4e7234438b10c511a30cd5172638618bd0ee25c549c21ce2bc548c71aa2643f8bf1c238ccd)
cert_38_41)

set_option maxHeartbeats 8000000 in
private theorem cert_38_43 : ClosedState 37 238 (0x80000000000000000002000000000, 0x100000000000000000000700ff00000020be000000000000000) :=
(br 66
(k 5 18 0x1623946d8a931c618b91ba3841c615c5491e274728bb06a11c5c89f156284358dd14e6086089f1b637cc5)
(k 8 21 0x2cc539621765b85b8e3152558628b91c62dc5d85f8c71b66f86f9c246829cc11523141c6608619ca2fcad0bd15a384538bb37c2a4719b645838cab13a234548db1625a86f8a91c22e4a509115a2946d87916a37c6188d0b32a45c94617e2cc5382f4df1c62fc6291a1b629c598e317e234638c52ac568e10b31b65b85c8e32945894217a2fc628a30a715228c719164f8728e11ba3145c8b10a116230c7186f9c24593618226c6f8db1760d62844d9461825b8548c130c27c6d8c311a628598df0df2a4af0df146304b925c1e4548330ea18c384b71422ec5e8e306197a1cc508bb17e2bc4f86b30438c5d9724a816e5e8ab1622fce518e30c2545c85115227c588c530436c618619721862b8a71526f85c8b31ba29c619c216e14627c5f98e2a4538dd1b67191e0b930411e729b637c3944d8e116e37cdd16a1c22ac6098a38c89))

set_option maxHeartbeats 8000000 in
private theorem cert_38_44 : ClosedState 37 238 (0x80000000000000000002000000000, 0x100000000000000000000700ff00000020b6000000000000000) :=
(br 63
(k 6 14 0x2ac5389b14636c29c6d8a913a1ac529862e436c6e97618e17c31c8f0c12545c89b2f4182708c71b62f4c50a71ba294638e137c30c5c86f97a31c5197e1822dc29c8f15627c518891b6374e3)
cert_38_43)

set_option maxHeartbeats 8000000 in
private theorem cert_38_45 : ClosedState 37 238 (0x80000000000000000002000000000, 0x100000000000000000000700ff00000020a6000000000000000) :=
(br 64
(k 6 15 0xa9186638638c5394394b90729b62cc5a8bf1c6518518c31c62c4358bd3043145e8710d612e3b8a714218a36c4d8ad1ca298b91121b6468dd16a6f8458ab1862741826188b394598bd1ba37ce1)
cert_38_44)

set_option maxHeartbeats 8000000 in
private theorem cert_38_46 : ClosedState 37 238 (0x80000000000000000002000000000, 0x100000000000000000000700ff00000020a2000000000000000) :=
(br 62
(k 7 15 0x548e131c6185495a224384dd04a8b72f4518bf15a23c538df3042f4608ad13a2d44f89b2c431c5e8b71422c46e9b60a515227c7098e36c6e9c61863945f8e11122f425c518bf1c2608519c61be6d8952043844d8e317615a3a89111a27c528711be0a513c2a83b0d22144d9b62f4c5)
cert_38_45)

set_option maxHeartbeats 8000000 in
private theorem cert_38_47 : ClosedState 37 238 (0x80000000000000000002000000000, 0x100000000000000000000700fd00000020a2000000000000000) :=
(br 101
(k 7 18 0x274638bf176608b516e12e6d89b05598237c5a8db22416a4689d1823844a8c3176548609c61b61d45996218231c3f8810f238c4d87d12a2cc588dd1be4f837c9f12e2b44e82d0fe2c44d97213e3046186e8b52ac5c94616a314728e32942a4718b109f3043586f9723848f)
cert_38_46)

set_option maxHeartbeats 8000000 in
private theorem cert_38_48 : ClosedState 37 238 (0x80000000000000000002000000000, 0x100000000000000000000700fd00000000a2000000000000000) :=
(br 73
(k 7 18 0xa91d43587d15622c7089f03f88f32c4d8dd16222c579ca37c4884e8df1862ccbf0619822cc5a8910dd2a46f98e1c252870875156254448c31ca3046e97618228c568af17e2345397218e30c4a89f1c22c4568dd38c1766587114a2243589115a30c6f83c9522e4c5)
cert_38_47)

set_option maxHeartbeats 8000000 in
private theorem cert_38_49 : ClosedState 37 238 (0x80000000000000000002000000000, 0x100000000000000000000700fd0000000022000000000000000) :=
(br 67
(k 6 19 0x5c8b30df24c31cbb0c118e6e8e105d97231c508b32fc1723a8b5162124638b31ca658548a114a26c3e88114e18245891146182498af1122ac588e11ba7183a82e87517c37c9111238c6e8a10df22c528728c72f4db)
cert_38_48)

set_option maxHeartbeats 8000000 in
private theorem cert_38_50 : ClosedState 37 238 (0x80000000000000000002000000000, 0x100000000000000000000700fd0000000002000000000000000) :=
(br 65
(k 7 25 0x568cb16203508e2244b8b915a618cb0d617a4788718a2844f86295628c1fcbf14e60821c5299636c638dd0c115a31c5f84d97215a218a71ba4088d0c518229c6e9122c4e50c106925c518bf196224b707295a304304bf15626c5184496e57838c618a7304448b91ba1ba2fc5c9ca1ba5b92618a36c2e46e88713629c810dd18a2e4510ba2f4458bf16e31cdf0569621bc218bd0c113e26c5b8b311e2c4e51be374e1)
cert_38_49)

set_option maxHeartbeats 8000000 in
private theorem cert_38_51 : ClosedState 37 238 (0x80000000000000000002000000000, 0x100000000000000000000700fd0000000000000000000000000) :=
(br 61
(k 8 22 0x2e44a89d30c5f8c70d61ca2e4274df11c5282cc4d8bf37c468a731414e6d8df12a5e8568c323c37c629821721cc6d8a316626c8706911a2fc5e8dd0c317a608fa1ca294388bf1361be2e4db1462f4609060bd304b70db1825a8a10c51522f42b45b8b31527288d10e1726f8dd38431c1d4418c717e314c10c71864785090e28c5b85f9c236c6e9c612e1ca248728861ca378690b913c638e105f10e31c708ce1c2398bf0e51be3f8dd08f18a36cb507514a1246e8e11e47185a8a51c61ac439762dccb)
cert_38_50)

set_option maxHeartbeats 8000000 in
private theorem cert_38_52 : ClosedState 37 238 (0x40000000000000000002000000000, 0x1000000000000000000007805f80000022ec000000000000000) :=
(br 110
(k 6 14 0x6f0ea1cc28c598e22742fcd923c1825e8d91b63c86c8f615a364558730f21ec6f9221b235c5992a17e2a4538b70ab0ee288608d91c6628df2342f4578b913e37c6291217a2ac81)
(k 8 17 0x2f45f8710db384172579ae0c32bc37cbd0d72a42f4b11b617a30c6d9c60bd2e4c52241ae38c5a8bf18a5792a0d717e5e8af1be1b6588a90df1822dc5485e966294e10bd15e2a4588db12e0c52bc5a8a9182708950fc36c6285a9c2268f60df12e2644f8c116e5e8f20709862fcaf05b9be314608db2f4910e30bd176294268951c6304db0af2b42f4d707197a2bcc52340c53845389b1c62fcaf0a30f21b65c8c11ae2fcbd0db2c4810df1820e3186628a512a3d8628e329c2c8b30af2b4588ab0719be2b4609720bb2bc5e8c11561cc5c8e30f26d86d87115a15a2f8b3172254d71dc26c6d8e11862e436c6187925c2dc588b31c63d8810ab16638c950619826b85f8c516e36c558b928c2b4a50491c63145a8bf18625c890bf1021c44c8c309b28c6b8a5234d9))

set_option maxHeartbeats 8000000 in
private theorem cert_38_53 : ClosedState 37 238 (0x40000000000000000002000000000, 0x1000000000000000000007805f80000020ec000000000000000) :=
(br 69
(k 6 16 0xc3124af2b435ca30b92fc2cc388bb17e244468ab14e294df0d716a29c548b31722ac4a9c20c32bc5e85e91a6d8618b317e5b8b10bd1c635c6186297e1865b9b216e2545a8d71b637cdd)
cert_38_52)

set_option maxHeartbeats 8000000 in
private theorem cert_38_54 : ClosedState 37 238 (0x40000000000000000002000000000, 0x1000000000000000000007805f80000020ac000000000000000) :=
(br 66
(k 6 15 0x95136294538ad0de234172558bd15e2346f89131438cd916236c1b6314ad16e37ce10e317227c538db3042645e84e88f17a5c85e96211e27c4d8db3046c8528e3156469ae0c118a5589f1162f4518af16e2ccdd)
cert_38_53)

set_option maxHeartbeats 8000000 in
private theorem cert_38_55 : ClosedState 37 238 (0x40000000000000000002000000000, 0x1000000000000000000007805f80000020a8000000000000000) :=
(br 62
(k 6 15 0x1c61865f8b31322344b86d8b7166288a53642fc4f89718a17e5189914a1c62fc792f42f44c8e12e46f83044e8d93845e8a51c62cc5c8df1b642830c4c9b2172428bd1b66b8608df17e25c5b89b15613636c558b3214dd)
cert_38_54)

set_option maxHeartbeats 8000000 in
private theorem cert_38_56 : ClosedState 37 238 (0x40000000000000000002000000000, 0x1000000000000000000007805f00000020a8000000000000000) :=
(br 99
(k 5 10 0x2fcb91c61ae38cad16e0e32145e98223c16e718ab1662ec6191a1b6588e1)
cert_38_55)

set_option maxHeartbeats 8000000 in
private theorem cert_38_57 : ClosedState 37 238 (0x40000000000000000002000000000, 0x1000000000000000000007805f00000000a8000000000000000) :=
(br 73
(k 7 15 0x2fc458b3374548b505f9c66187d0dd29c16e304dd0f626cbd04797e2d42fcc313a2bc598d915229ce105c89b10a2dc4f9822d45e8b31ba5d85c8991623745f8e117a6b82f4e31c22d426479152374df0b71662ac618b11ae2ecc7)
cert_38_56)

set_option maxHeartbeats 8000000 in
private theorem cert_38_58 : ClosedState 37 238 (0x40000000000000000002000000000, 0x1000000000000000000007805f0000000028000000000000000) :=
(br 67
(k 6 19 0x1c63145389f1122446f9ba1c637cab1660c1374559b610a2f48114a1521be558811621842a4b72bc374d90b114a3645c92e1b65a86f8d938414e6088b15a1b2388df1c22e4d7)
cert_38_57)

set_option maxHeartbeats 8000000 in
private theorem cert_38_59 : ClosedState 37 238 (0x40000000000000000002000000000, 0x1000000000000000000007805f0000000008000000000000000) :=
(br 65
(k 7 16 0x588a712e374304568a738c528af06c98a36c6e96e37c598374d915e2c43b8a51665f82dc608ad11a2948515e2cc6d986186498718b915e274304771261825b8b131c364608b905c90a24c6c8a511c5a8af35c2240bc2d89a2e436c5c8c61e45288716623c588d91ae37ce1)
cert_38_58)

set_option maxHeartbeats 8000000 in
private theorem cert_38_60 : ClosedState 37 238 (0x40000000000000000002000000000, 0x1000000000000000000007805f0000000000000000000000000) :=
(br 63
(k 8 23 0xe11820662e4709b62944f8469ae248428bd1b21826d8a50c135c5f0c10b91c26d8a51ae3a835ca315a458608609ae2b4528e121c2e46d8ad2c45a8304c3146294588dd2ac28c608b515a2ac930a315a2d4628ab1ba364af0ad172264538a51ae2345a8db18616a608608b9156499c608f1560bc2289d14a37428cd721430caf1b21ae498b120c24c6c88714e2f46d86295e18a708951625b86b8c50e23744d8b1156172498478b7162418e131c38c498ab09330429c5e8b12dc2dc608e11623d86c95e5f830c6b90a17e25c6b8b12f430c8d0bd2dc5a8708d724cdf)
cert_38_59)

set_option maxHeartbeats 8000000 in
private theorem cert_38_61 : ClosedState 37 238 (0x40000000000000000002000000000, 0x1000000000000000000007804f0000000000000000000000000) :=
(br 104
(k 7 20 0x24ce111e1ec328b316e2d43045b85b966418384931d430c5a8c71ae408418b52c424c5a8b729c1c21d4589263649d04195a28c708b529416e37c931b26e8618df0be1ec5c8a518e3749108f14a2046f8dd13a29c51823c932cc186499763148d0a314e2d4598b71762346c8a50d935c870a314e27c528b317637489)
cert_38_60)

set_option maxHeartbeats 8000000 in
private theorem cert_38_62 : ClosedState 37 238 (0x28000000000000000002000000000, 0x1000000000000000000007c0020000000000000000000000000) :=
(br 65
(k 6 20 0x1022b4dd10e1f45588d1123546b8a51523645f8c7035c5288b0fe2bcab0f64485919e5e830cbd1ba2d4688cf10a354910810ab16a488a923c1ec688811162b42387d0d65c8d3)
(k 8 23 0x2d45284d8b51862fc5293229c2f4568b71a23643649f0d93745a91a172548ab0b72bc2e46e87b0bb1562a85b0b934c850dd1a635c5a8d10d92347d06b8ce172698a50ba0c327c7916a1565f86c9461ae2dc548ad14a1d46c8b51ba2fc8d0d926c7f0d517a30c6e87913e34c5f8ab24c2fc528b30bf2f45c85c9aa0b934c8517616a2145b9862a4910bd1ae2845d8991a62b4588b51ba1462dcd10d11a628c568dd16a498b31aa0ca354b92242145e8a315217a508510d317e3d8d71b21724f89b0bd1722c44f8a71ba5582e4bf1a63742dcd10ea488d50ad1a234c6a89b1423749318e43835cbf1a22e4344af10a1122e4688a3162214bd0bf16235cc30b91a63746a8d11863f85e8d711a2b4538dd2ec2fc6898e458588d5122294238dd0fa26c5d8d7166364638ab0d530c810dd1aa21c548bd15a6786c8811522d43e8dd1a217a2042906e9563445f09f33c2ac6e87d29c8f))

set_option maxHeartbeats 8000000 in
private theorem cert_38_63 : ClosedState 37 238 (0x20000000000000000002000000000, 0x1000000000000000000007cc2a00020003ac000000000000000) :=
(br 71
(k 6 14 0x18e5a8a31b64d85b8b11b22f45f95e0ad09e18c4e982364e106096a2fcc305b9b2344d70e129c2d46b9521ae2fc6198a0e1364d506f1862fc2d45d8c71cc4285092235cc9)
(k 8 20 0x11a6382fca117a0b71ec3b8e631cc10608c70aa2cca117a2d8638608c70aa08a34473234304638ee0bb2845e8bf1662dc5b0bd1aa2cc7513c284810c118e3c830c6b96e354304a70b71764f8b321411a638bd14a384384618a52dc6b9520c118e468bd06092a618608e12dc31c9f05d8d514e36c8d26c688618e10c12fc5990216e5295e0a117a3144f8bf3246b8af0c9294a306a8c32bc30c4c93628c528c915236cb50b517a29c569621ae3844c85b0de2d45f86d8d516a344810bb234274468c72941e4468b50ee2ec950bd1922dc2dcd716a4d9b212a284568d118a26c5c8c314e1dc3045b8a314a35cc70d710a354468c713e254628d10c7294709b2498708b30ca2542d45b88d1c2688578c713e2ec5f9861865c8638e136c1c26395215a588234bf14a384d90b71822e4618d10ee214528b53241422ecc11b236c4c8e135491))

set_option maxHeartbeats 8000000 in
private theorem cert_38_64 : ClosedState 37 238 (0x20000000000000000002000000000, 0x1000000000000000000007cc2a00000003ac000000000000000) :=
(br 85
(k 3 5 0x294b718a2fcd9)
cert_38_63)

set_option maxHeartbeats 8000000 in
private theorem cert_38_65 : ClosedState 37 238 (0x20000000000000000002000000000, 0x1000000000000000000007cc2a00000001ac000000000000000) :=
(br 69
(k 6 11 0x1b23146182fcd927c6883845f8ad3046c95e1825382fcc11762cc3246191e28c7098e05798e5685289f28c618ab35c364d50d917e29c6b86b8e131cdb)
cert_38_64)

set_option maxHeartbeats 8000000 in
private theorem cert_38_66 : ClosedState 37 238 (0x20000000000000000002000000000, 0x1000000000000000000007cc2a00000000ac000000000000000) :=
(br 68
(k 4 7 0xd716e1ae378ab17e0bf2dc6a8db244d9)
cert_38_65)

set_option maxHeartbeats 8000000 in
private theorem cert_38_67 : ClosedState 37 238 (0x20000000000000000002000000000, 0x1000000000000000000007c82a00000000ac000000000000000) :=
(br 110
(k 3 4 0x9518a1dcd9)
cert_38_66)

set_option maxHeartbeats 8000000 in
private theorem cert_38_68 : ClosedState 37 238 (0x20000000000000000002000000000, 0x1000000000000000000007c82a000000002c000000000000000) :=
(br 67
(k 6 16 0x13e36c14a5b8e11bc2dcbf11e17a468a112a0b719c4589535c688519ba6c8488a911a2dc648bf0d122c2dc578771b6378b91c26386d8c717e3144d8b915a608b1)
cert_38_67)

set_option maxHeartbeats 8000000 in
private theorem cert_38_69 : ClosedState 37 238 (0x20000000000000000002000000000, 0x1000000000000000000007c82a000000000c000000000000000) :=
(br 65
(k 7 19 0x8d1c22e4508ad2bc354a708d17a5b88717e31429c468450de2d461814cbd15a314b70ad18a458e131c6e810a5b97a2344e8a511e27c508951a231c6285a9ba354709b20bf364428ad18e18e458c314e3846e9b60b73645c8d11b6354d7)
cert_38_68)

set_option maxHeartbeats 8000000 in
private theorem cert_38_70 : ClosedState 37 238 (0x20000000000000000002000000000, 0x1000000000000000000007c82a0000000004000000000000000) :=
(br 63
(k 7 21 0xd509f17a28c548d514a6282fc70982498568c51325a8ab0711562fcb70c51aa4787087918a2fcc31120af1e4518c515a2fc3145c8e117e6388920c30c6388d1c2688639ae0b729435c6f1a22f435ca30b72fc2fc6b8d1142438730d526c2fc910b70be1cc688b5136384508d520c639b20b9354538d718e18e2dc6c8e12143a8c336c6e8c9)
cert_38_69)

set_option maxHeartbeats 8000000 in
private theorem cert_38_71 : ClosedState 37 238 (0x20000000000000000002000000000, 0x1000000000000000000007c82a0000000000000000000000000) :=
(br 62
(k 7 26 0x214508bd0b11821ec468b519216e4188b14a2042dc910b726c2fc5b8c11221ec4d8bd28c35c40912254508dd1a21422d4648d11ba2dc7f08b11a3045a8ad1a21ae4d91e1ae22c478a31022546e8d121c708508d118a384428b52cc6d9b213a3645a8b918230c35cdb16e384c7)
cert_38_70)

set_option maxHeartbeats 8000000 in
private theorem cert_38_72 : ClosedState 37 238 (0x20000000000000000002000000000, 0x1000000000000000000007c8220000000000000000000000000) :=
(br 103
(k 6 19 0x708a71462d45f8a10c91c24d84d8c91fc2fc8b0a11b6438d10e12bc2d44d8af1c2498c307310615a4f86f0fa21c628db186384c71563546b8dd)
cert_38_71)

set_option maxHeartbeats 8000000 in
private theorem cert_38_73 : ClosedState 37 238 (0x20000000000000000002000000000, 0x1000000000000000000007c8020000000000000000000000000) :=
(br 105
(k 8 20 0xa117e2dc4f8608d50de4c8344d9142528a90cf1ba234548a12bc2bcb90b71ba33c4f95616e3046796219e2d45589f1a231c5b94e16e2bc6e85d8c116e3146e9aa1aa2dca71724a8488ab19227c588b50f633c508c10953842544f94e1c22c4af1724286486e8bf12a29c638ab162324a114a16631c5895e354a30a31920952dc85172344d70b70b72d42d46895e28c2dc9f0c116e4684c8a114a588254b7146314d70d52e427c6b8b917e1b46094e1ae2c45195614a638428af1562dc3886713e28ccf24c24c558b514e33c2544189f214528519522c45c8d718e3446491611a16e29c468ab166578b90da1223e86f18a172384688fe35c2ac5a9b22ec89)
cert_38_72)

set_option maxHeartbeats 8000000 in
private theorem cert_38_74 : ClosedState 37 238 (0x10000000000000000002000000000, 0x1000000000000000000007e4540040005ab0000000000000000) :=
(br 66
(k 6 17 0x26ccf12e15a2c46b9521ae26c538d314230c770b11525b8790568d72a42b4d90761e4590df1b21cc3c89317230c4f0c316e17226c5699e28424c618b913c630d732429cbd0df1b225c6986f8e635c649b61b2628cb)
(k 8 20 0x6c89b09d27c508631b61662a46096e13e35c678a10be0cb2846f83f96e1b65f8d71725692e03f8fa2b4df112184578971761be34c6b9522cca7018c9717e2846495a03e8d72a43c8991626f8d32742a4731122e42b4c10d317e2ec5389716e598ea0a119625c3d87f13a1922243789b16e2ec9f1ae6f84f89b17632c448a71661ec549a619235c5d8d336419e2a4d31b235c3d962528304b713a2946c8a70b71566f8550d913a29c304bb14a2e4972f414a2ccd909f16e6084c99e628698750d72ec648b717e2cc2745e8bf09d3246b9be31437c679b24982f418a578bf1d42f9822ac598a50af2741b65285c8bd25c26c9f0bb12e499be0ea37c529a60d3186368630b22e4558db35c8d))

set_option maxHeartbeats 8000000 in
private theorem cert_38_75 : ClosedState 37 238 (0x10000000000000000002000000000, 0x1000000000000000000007e4140040005ab0000000000000000) :=
(br 106
(k 6 15 0x15a18a3644f8b71a629c8919e0f24c82e4df1322fc698f618237c5f8fe19e34c6b8b30bd37c3f8d924c34c6f8b12941be4f8ad1a646885)
cert_38_74)

set_option maxHeartbeats 8000000 in
private theorem cert_38_76 : ClosedState 37 238 (0x10000000000000000002000000000, 0x1000000000000000000007e4140000005ab0000000000000000) :=
(br 90
(k 5 10 0x5f8992c45d86994e3646286c8c518632469966156548db)
cert_38_75)

set_option maxHeartbeats 8000000 in
private theorem cert_38_77 : ClosedState 37 238 (0x10000000000000000002000000000, 0x1000000000000000000007e4140000001ab0000000000000000) :=
(br 74
(k 6 12 0x33c9310a35c658ad0d72a45e8558c51b62b46b8cb3643546c89714e1e45486a8c12f4528b31b66986b8db1a62ccb5)
cert_38_76)

set_option maxHeartbeats 8000000 in
private theorem cert_38_78 : ClosedState 37 238 (0x10000000000000000002000000000, 0x1000000000000000000007e4140000000ab0000000000000000) :=
(br 72
(k 6 17 0xc53046f8a713a1421f4618c517e5e86989714e2ec498c918a27461966166314730d335414e2ccd318a4a8a90c336434c618bd18a6d8cf)
cert_38_77)

set_option maxHeartbeats 8000000 in
private theorem cert_38_79 : ClosedState 37 238 (0x10000000000000000002000000000, 0x1000000000000000000007e41400000002b0000000000000000) :=
(br 71
(k 6 14 0xad142234528bd36435c6589117e2b432c9517215a319821826486d89d14a2c44f8bb19235c36c658d70ee4285894e1922e4cf37c304568c31662546c96a12629c5c8bf0df2f44a8ab1662dcd5)
cert_38_78)

set_option maxHeartbeats 8000000 in
private theorem cert_38_80 : ClosedState 37 238 (0x10000000000000000002000000000, 0x1000000000000000000007e41400000000b0000000000000000) :=
(br 69
(k 7 20 0xb70ad0c623c648ab13e2dc5e9762545a89d3046c8b10b116e2cc5d88d1b21b64285b8ea6f86d86716e29c5f8b31422bc6299e0a713e3988d10a2d4679a61423146c8b314e0bc4287513e2dc5689d16a15a364679a6234d5057976274448c90c51cc498cf12a3643648d1a636cd7)
cert_38_79)

set_option maxHeartbeats 8000000 in
private theorem cert_38_81 : ClosedState 37 238 (0x10000000000000000002000000000, 0x1000000000000000000007e4140000000030000000000000000) :=
(br 67
(k 7 22 0x5689b33c4b88f1122fc588bd1aa24c5b8ab16a27c1725e89f32cdf0a51aa24c428a911a2d44a83f8cf2dcd30bb0ad33c32c8f0aa2544882a8a51762f4b30cf24c33cd316a6c833c8b14e1be4f8951a62c4d70bf17a1545c8850ea33c528b71a6254598911ae6d8c5)
cert_38_80)

set_option maxHeartbeats 8000000 in
private theorem cert_38_82 : ClosedState 37 238 (0x10000000000000000002000000000, 0x1000000000000000000007e4140000000010000000000000000) :=
(br 65
(k 8 22 0x508ad1523243543986f192234b316a2bc438930d51665384487d11e2b45a86a8c92e4df05e9a62e45a8b330c628568b9132164308b310e27c214790df1723f8439b232410a248751b23988b0d30f2364971860b33549518a6786c8bd10a2444684595a2c4618b918a6d82844c8f22f4568db0cf14a3146d8d925c37c698d91cc2b47f0d92a44a85e8df3042544392618225c5791e30ccb0d91862845b8df15629c4b82d1a619e3147317219e30c8f1aa36cd7)
cert_38_81)

set_option maxHeartbeats 8000000 in
private theorem cert_38_83 : ClosedState 37 238 (0x10000000000000000002000000000, 0x1000000000000000000007e4140000000000000000000000000) :=
(br 64
(k 7 21 0x14a18233cc50364490be6289e1862347909d25433c910569823a85d87912a2846590a1b22ecb510e0c533cc90c11965e8608d913e274314cf1922d48b14e13e2844e87515a244538b5354304bf05d89717e6086c8bb1264e824cd923425c4789319629c5a90a2ac2fc4f8731922ac498a719e4588704112629c67906354d71b612e274528bb10a3543a8a11ae2ac2cc5c8c92b435c5d8ad2343245d8fe1765a8284cb15a324db0ad244df)
cert_38_82)

set_option maxHeartbeats 8000000 in
private theorem cert_38_84 : ClosedState 37 238 (0x10000000000000000002000000000, 0x1000000000000000000007e4100000000000000000000000000) :=
(br 102
(k 8 22 0x2645d8324cf19634c548bb1121126194e3642bc448bd16e2ac4c8c30c9132224630df2a46c9361521d42f4a719630c4b8811b24986f8b717a1622a45e94e32c29c279860bd26cdb1023648316a19e29c9106d90a2946f83508a18c3885e99616e2aca7102478678591862bc5d88116a2acbf02fc931b65e8cf13a2145787b1b211e29c6989b0f6364498af2c45a86f9525080d5274a730c3b8d914233c5b88310e24c6d89b1122a46985b9820563044d8671221d45597e2d4950608af16a294931362243c8db186364c5)
cert_38_83)

set_option maxHeartbeats 8000000 in
private theorem cert_38_85 : ClosedState 37 238 (0x8000000000000000002000000000, 0x1000000000000000000007f23e0000000138000000000000000) :=
(br 69
(k 7 18 0xc30670ea29c528a119221cbd16e35c35c4c89b11a2cc528ad16e2fcbb0bd0b22ec5388d1421426b8ae17a27c5684b8b33146386396e4985c95e17235cab0488a32cc528c908d1562fc5f0b914c3247711e26c508ad0a10ae6b85088d15a27c5b8648f61cc559266c8588c30ae244508791b2142499aa18e35c1622c89115c538b7126354dd)
(k 8 20 0x16e3242cca109b1c42a4648c71ec588588649361ecbf06398a5d8588c50bf18a64972186314468a510e2dc508629922ecbd0990c5172428c717a2d44e8b10b91925085090e1724685092e176529aa0f22a44b85e8d52e45687d2ac3542cc5d9722dc4f87d1362b45594e0b11b227c4b8871ac1585b06488a3d86c89926c2cc5895218e2a46b95618e539ba0b3314324c717e15e5d8598c512e618ab0b317e30cbd0991561f4518a73742fc5d8ab1ba6a92606c96625c569862ac5c8a70c911a2c42c8a73741724f8c53542ac3b8b11aa24c2745589730cbd0b31722f4a91764886a8c913e1663d84c8b119227cc30c531c498578a117a2ccbb0c314626c358931765f8509b21862ec7d07d1721923d86c9226e86e94e0b33546e8d917e1f45495613e294648ab35c8f))

set_option maxHeartbeats 8000000 in
private theorem cert_38_86 : ClosedState 37 238 (0x8000000000000000002000000000, 0x1000000000000000000007f23e0000000038000000000000000) :=
(br 68
(k 6 16 0x8f176648b73144e8b51522c45985d8971662c4bd1722ac35c24c2b8a122c3d8ad0d71cc478bd1562e4d90b314a2e4458ab1ae6a8324a313624cdd)
cert_38_85)

set_option maxHeartbeats 8000000 in
private theorem cert_38_87 : ClosedState 37 238 (0x8000000000000000002000000000, 0x1000000000000000000007f23e0000000028000000000000000) :=
(br 64
(k 6 19 0x224358af14e21c548ab2e45981165d8a9126648791661f44b84590e2bc568a518e2d4c505198622437887136294508c93643646289b1662ec559ae15235c538b30a92b4354649621ae4685996a224dd)
cert_38_86)

set_option maxHeartbeats 8000000 in
private theorem cert_38_88 : ClosedState 37 238 (0x8000000000000000002000000000, 0x1000000000000000000007f23a0000000028000000000000000) :=
(br 102
(k 6 16 0xdd18a324618571021922dc559262f46706d0f61d4528c91aa2045e8a113e2ac638f20bf364588a31664481bc408d9354638bf18a3245197219230ca9)
cert_38_87)

set_option maxHeartbeats 8000000 in
private theorem cert_38_89 : ClosedState 37 238 (0x8000000000000000002000000000, 0x1000000000000000000007f22a0000000028000000000000000) :=
(br 104
(k 7 19 0x5e8b710e518d50a318e354508d715a1ae578b722c668638d51ae21c3a881132538539ba18e2dc6e8648bf1ec6b9361725485e8a11b22d46689b1ba2dc910751763745b8731023546b8b523418e5f8408a71122dc9105e92226c638b71ae298ad1ba3643e92613614c4987709929c2e48d1ae4f85c8931ba3543648b1ae2ec8f)
cert_38_88)

set_option maxHeartbeats 8000000 in
private theorem cert_38_90 : ClosedState 37 238 (0x8000000000000000002000000000, 0x1000000000000000000007f22a0000000008000000000000000) :=
(br 65
(k 7 16 0x17e0c51e44e8599122fc7b0bf0dd364389360dd24c3b8cd17a0dd24c5e90231cc30b618a31c4d8a513e2dc30cbf0b229c8b0d915235cab0dd14e3346486489f18e6186197e1865597213622c538bf18e16c5c8ab1465682f4b9186364af0c714e2f4598539161ac2e4ab1226a82dc9315e364d1)
cert_38_89)

set_option maxHeartbeats 8000000 in
private theorem cert_38_91 : ClosedState 37 238 (0x8000000000000000002000000000, 0x1000000000000000000007f2280000000008000000000000000) :=
(br 101
(k 8 25 0x5c90e2cc5787516a2046e8c327417c6e91e1462d4628b31f4418cd05e9722bc598a31ae31c3a87d1a24b85a8c718a4d83e8d11623346b95218a3343a94a03e8c53246e8923346886e9624f86487d0222045e8971ae294a705c9623743e8b30c71ba4f8c31ae29cab06697a19a31cb10fa1ba558589362345c8688c927c374c50a718a154578ab2945a9420b515e688588ae2e42c4770da25c548d716613a2a4588d72f45f84e9561566c91209f2842f8bf1722bc6e9760a12943e8cd0d723c408628e621c4d8c71a220c6e8b515619a324c317e2ec93)
cert_38_90)

set_option maxHeartbeats 8000000 in
private theorem cert_38_92 : ClosedState 37 238 (0x8000000000000000002000000000, 0x1000000000000000000007f2200000000008000000000000000) :=
(br 103
(k 8 20 0xa3061902344990a3192364619062ac2d4548f62ec4285d8ab3541922ec578b51246693e1ba324658649062ac6a93619226c4c8bb156354a50c31723246c8ab2b407b324cb1562b44d89910230c668d11464b8568cb0fa16c5d8af18620c2b44c92e2ac6e8c70dd3646a926176294598d91565b85e8b90d617a2e4cb0d11ec5d8658d126c32c931aa43826cc91662ac618a313e1725d85d89f2a43744d9a23648f0558bb2e420cd90ce1724f89710e3348b)
cert_38_91)

set_option maxHeartbeats 8000000 in
private theorem cert_38 : ClosedState 37 238 (0x2000000000, 0x100000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
cert_38_1
(br 112
(k 8 30 0x810991ec4f8b90bd15a478730448b71b6284cd13e2ec568b925c1cc4b8ad172324618bb15417626ccd294334678bb1a226c5c8b72a423c951660b32545c8970f66c85b89517655815e748b73346c9260cb0ee608d912a468608d92c42ec628c115613c588bf18636cb50cb0ea254528a91b22cc1662b88f1a24b85a82d12e27c598e636c628cf15a41814a7499a0ea27c589822e432cd91923f8668c90fe2a45a8630d627c6d87317626c618579022cc6c8cf2445382dccd1b21b23f8cb1920ae2044787310627c688f22ac2dc910ab2d45890e07495e608d90aa2544986c8fe2ac5a8b117e3446d8cd22c294568890db1cc3d8a705b9824d85b8c914a478ab186254334b105b99a498d905d0f2254628751b6678cb2146e8d7)
(br 108
cert_38_5
(br 104
(k 7 19 0x9b17215e2f4508a71ae264738c31c6668dd0af19639c7198e0c13344c8e3106374334a70cd284618ad18a3a49106f10e23c4c8658fa19a4f8830cd2fc628ad1d2354719460a11ce668dd18e3146b9521ae2fc930dd234304638930f227c468c317e0cd2dc6d1ba5d8c9)
(br 101
(k 8 33 0x2c4568389061621d49b0c70e637c518611ce3145a8c30e21648d0d31a43d82e4a317e1cc7d0df0ce4085a86f91a1c634c870e720c638f20ce2e4398db1821bc2c4830ee1ae3f8ad17e1ec5e8c322437c5e8670e61c66287b18e2e493034c7f21c628b51ae2fca10b91ae31c568569a60f236c569120bd34c6b8b928431cb50b52fc970c71062fc398ad12e1422ac7396a3146194a0a517e38c628c11461dcd326431c558971722f4629d21721fc638a316a34c748748e31e41e45092e0ae1ac5c87f1c63048905c9be408628f61a64c8c30d7294af09717e2b4528df1821a637caf0c24f83f89710226c5e8b50b515630c5e8a51721fc6b9be3a42d4c723c598558c516a678b70d316e2bc3c89f1ce33c39cc11d25d82d47398e4a8d5)
(br 74
(k 7 19 0x1463a45586e8ca2845d8bf186294588bd15a39cd30850e92d46b8ab1022c47386b91e2dc528bd17e638b90e714211e3c8d30d30d22443c87111e2ec378e7142328b50db2046384c97e18e2fc6d97238ccd03c8710f61bc738a716e2fc618e3334d5)
(br 107
(k 8 26 0x748638cd1ce314648ad0cd16e31c6e90a2ec9306e92639ca30c71723f82ac5f0ea28c668b516639c568b90fa2ec970c91d22eca113e176284588b91ba4c8328dd18e2049b039ca30e62ec6723c39c668c51722cc5d85b94257830c5c8ce2bc7494a0ea2dc55881166294508c51724682dccd36c284698ab14a1545986d16e30c748b51462bc6e8c71ce36c669161a62c43f89719a19a5988d13e2e42e4a31ce2b46d90e132314558a51462d43248b142334638dd1b6418cf)
(br 103
(k 7 14 0x28c63807a1b4612844c98218a17a698a51aa374638f218e2e4608a31923744c8fe0c1142698c71561824f8a51ce428558e71ba182508c514a2045c8bf25c0d32b46493631c4289914a39c618dd2ec304508a70d321c528d518e30c6d96a1a625c458698bb2842f4508dd1924d8698e912e21c6492618e3146e9662e43245d96a1923145c93e136528568e930ca9)
(br 61
(k 8 23 0x5c86f1322fccd18a31c36c5887737c50831c5b9826e86d9063544986a89f16e3146d88309f146328ad1ba2645f96617e284628d510628c6e9c61062cc378a11c63748f0c7106284458a906a11c478931662fc628d51b673836c5999a37c568c71c6374bb0b91be3542c8e317e2c439c8f106374c305b8ce16e2245c9be3047189f17e0a719cb30c112e2cc4f8b72ec37c7190e2646e9921ba2fc6686d8ee15417c850c502217c9f12e29428c4f8a91ba4984b8c113628c2f8671521bc5989f17e214ad0b30e6154428df14a488609ce30c294548e31ba2fc6f8c319a4586098e09b13e608579462fc6f90e13e264598650d61b45d8c3324d30244b314a698b90a917238c629ce28437c578b31b6438498b31c6648488db30c36cb12f426431cb30d512e1d48711a1b63045688d114142668a918a3546d94a1061843b8b61422cc628ad1a64888f0d51b64486a8cd14a23c7f16230c304c917a374e9)
(br 63
(k 8 25 0x569821562b87310e698df13e334548608df19a17a4d84d90e2a44f9b61b61cc608d3156354a30e71a63348b02b8c537c5291e1be27c5191a0d32ac538ad1522f42f47394623c34c9f11636ce30b913e36c448e718a1b6668d314a578568b516215a738d50629a66f8a924c334718df1b62ac36c8f0c129c39c7198a0633045188f19a4b9760ad1aa36ca10731563545c9261be588af1ce5f8448a71ce2b45c86f8ae0b439c5f14a1be36c738e323c579860c624c558871be2fc17e719721862e4910e31c45d8d531c244738b518e2b44d8411161c42d88f0d31362ac5a88d21c31c608f22c4dd0d513210a558a504b9a631c930791a62bccd0c723c17c508bf1622942d8a92345e8c31ba748c9)
(br 65
(k 8 22 0x2842845e8dd13e1bc1625090e0a1304748ee2fc194389266988f0bd1563a4df0749a62ac6f87911a1a6548a50d32cc5f95e15e244528610f23545888b0732a4c30749a63545888f1662fc568df31c0c1224d315e1846f8731aa31c618618a218231c7d12223c29c499422fc34c539462cccd0d318e30c31c6491e15a6f86f9aa0e216c508b118e499c615a1362a45509e22c4b8d51561c65185898e23430c568410c625c528a11563546491e1a65986992611a294af17e3146e9ce17a2cc2cccd11a26c528ab1862fc568e71c637cdb)
cert_38_16)))))))))))
(br 117
(br 113
cert_38_21
(br 112
cert_38_23
(br 105
(k 8 21 0x27c6397a15a5f8a906897a1325788d16e3586086b1b62e4e718a0e92345b8bf132538890af1ce30c458b911229c548c716e5282bcc510629c5e89918214e2f4910e7224459aa17a31c538c314a17a3c8d52c436c548c717e244508b113e18a448a51a25985f87f0ea29c588c118a354354e7156438314d51ce30c6e8db1722dc4f8b115a2943746d8b12cc36cbd21436c5c8d10d128c558b713e1b63148b132244589921621d45c8990ee2cc438e71122dc6a8a71923a4cb0588ad18a578cb10a2dc739ae06395e27ca70ee1aa4186a9961aa2b4b10cb0d631c4a88315e2c46a8c514a5e8ab0b115a314d724c2fc588c116e1527488713e39ccf)
(br 103
(k 8 23 0x18627439c658bd1d4428146688cd186158792944a84b8551b61ec3983c8cb27c7d08310a294608e235c1a2274658c11ae182408a51621583047109a3445f29c39c5f8971a230c4f8a71b220c4e8db2d413a4f8d11321d4408850791dc748db14a4783c85f0fe35c1c4951862d44e8e719a1548b04c8ee13e22c5d97a3445285f16a2542c44f94e35ca90a512e29c3e8850f6274618a916a27c6d8e937c2946f8bd09711e3c89531414a6f8e91526383b8c111e2d44f8e7102102538c51ae5585c8c10d23a44f8bd0f614e1d4738c116a658629ae364930e90c60cb2647f0b21e45487489d19a2d42d91637c2f4af18e15e1fc4c8a916a31cd10bf1965d8608b114a2a47491e35c4983446d8bb1524c9b239c8704a8a30c636c4586f1ae1d47497e17e478c509932c5383494a37cb7)
(br 101
(k 8 26 0x264378bd1ba3544f8bb0b11ae364748dd2340ac3c8971762a87389f1ae3885e8ea1aa2847488e1ba354748e711a0564f8971763f839c6b1621643f8971d2264c30b11aa2f42cc8718627c7494e16227c4e8c30c316a3b85a9aa1767385a9664484f8c31765684e88d02f93a5986315a21c6b86e8b5284364438890de234790ea264b70e714230c748ad16e2d46b95216e27c598c30d515a408c10c1162538d92bc27c738ad17a2dc748b5152638508b518e20c3f8890b52043a85a9522ec5e8971ae6f83e8e916214c518990df2bc619720c72a44f8bd19a35c3187d1aa15231cb506729c29c4f86119a2d4c10bd37c2c45a9864982d4811662ec5b8871262842845888714635c9f1ce12639c3f8bb1dc5c8539821ce35c4e8b52a439c5a98e4787389f1622ec6f8b50d92a43a8548df2745c86f87d16a2cc931d22f4c9)
(br 107
(k 8 26 0x314af2545a86b05d8c519c810b21b42ec628991dc31c748fe2746086393e13e2d46294e0de6d8234a10952bc6286295627cb905f15a264748bf0b331c29c9f1b64586d8a514e3045a85598a28c1d25090213a4f91e05629ccd07314a16a29c950b527c4c8a308d2ccb105992a166738df0c713a2ec628ee16c871920b3274188551161762dc5f8c921c4f88d1ce6c8638c916a3043545c92a16a3e8df0b111a37c5393e1b65b8cd0b916a6c90a1922247489515a2ec2ecd90c72945c85b8ab3142dccd07b39c588588cd29c930c11922e45a8578d626436cb30ae15e538cd1261d26c8669ce13a438648ab31483)
(br 102
(k 7 20 0x156324618b50dd156438db0fa1a236c6e8bd1924f82c86d15628c4c8951763546d96e0bd28c748b71923547f0449662f4688bb25c344e70b317e3542ccc30fa264388810db1fc508b523c23c649720dd2cc6c8bb0ba1d44087d0fe30c5e926166588408ab31413e1ccd51ba30c30cd1089132374688ee1826285e9662fc0ea3396a1865894e0b30de2d4e91922f4498a718a2c46d8d118628ca5)
(br 100
(k 7 23 0x354b315a36c5f8991a22a43146a8d117e5d8751d231c790ad17e264468df08d31c670a330417e2f8751d24e8738d91aa314638a91d2488638df17e2ec7491e0ea28c3a4bb0e7314569261b63a44c8bf2ac0d11e4338921d4628e72e42742b8b518e2c45c8890ea2644985694a2a4558e918a17e5185f8e72cc39cd922c2147389f13a36439cad17e2a4b7)
(br 61
(k 7 21 0x1b6374490ac498c313a5383746189d29c6288710a3645f15a1b62f46c9061a211c2a8a9126304618d91ba3b86d8650b22a43747710e29c4e8b123c4f828cbd1b62c4618e937c36c6296a1622f4314749be3446e98e1162844f8c51122546c82f88b30cd50dd13e2b46d8d92dc14e6f85d0d22b46a8508d11aa3b86a91e21c294b51822dce70dd16237c6d87318e3a44486d895112264638fe2d439ca116e30cbf)
cert_38_31)))))))))
(br 116
(br 110
(k 8 28 0x25c2c4b70ea334478b90d91ae4e84e8af0f625c608b91e42f4a10bd1823646185e88f0f24b8c516413a2c4e51b235ca30cd18a598728c10ab2746686698a136274588fe4a8264cd1ca2c4248c113628c4b87f1b24383f8c32b4334e104a9b2334708e516e5a86c8ad1462d42f495162274729121ca2545e94e19a26c558e11ae54830cd90f223c438991922ac548cd19e394334bf1c22cc810a913616c588bd17e1622f4970ab19e2fc408e60b12dc7f0b128c568c119635c6c9261ae1d4498c514e2fc728b71661664e8a91963848d0c51522bc678cd1ca19a598b51c232c850a7152364679220c11566c8910fe24c4e8a71522d45b8e519e2e4598e119a4585e8d7116324578bf18a6d8d5)
(br 109
(k 7 24 0xd31822fc3247f10e25c5189b11e35c708c70d317a304af16618e1d4708e315a35ca90a71aa264698c913618e628e10b12b45990a0af1c26390217e314314d3192468a50d32241c24e996132284408a511a13a418bd04e94a479b21a6254478a515231c3e8e10bf3142bc6994e2cc6792213a324608c715218e478e117a1563846996e1826b8568911c2364af0a533c8b)
(br 108
(k 8 26 0x17c19630c688be1e4970e617a354a309d2cc5d85189b1623545e906314354c709d1ae2cc728b90f62943788d18a3b84e87118a2cc3c86b8ee30c2d49b18e5b8628e511a31cab0d716a314528d51ca2e4930598c7354558b518a394ad0b91622346385b95630c378638fe354910c31a22f43c8bb0fa09b17a2ec0d2dc418619561cc2ac9109d35c6391e13628c558b9166234568a917615634c6188d1bc2dc3c8bb1364785b8b314a6b8c122c13a28c1f89735c728ad18a1ae478bb04e94a2d46289911e5b91213a224598d10d22f4378830b3136478c71aa2d45d99a1ae31c378c113234c35c4e8b12dca10b514620c4e8cb0a5394144ab17225c6385c9ae34c35c6391a1ca31cad182438e7)
(br 107
(k 7 16 0x638568b50b51724a8891a2698284c71a64e87709d204284649820a7182274c71ce224498d32141a625cb11322ac6a8cb06f14e638b30d324caf0688c31245097a1a61421a4c70fa1a63f86395e15e4986391e14229cbd22c2b4e304b89217c458c91722fccf)
(br 105
(k 8 27 0x10614a32c5f8ad1aa498678c71e4294658fa1fc29c738a52843545292e2ec4c8e109b0ea2945087b1522e46086a92e31c7092a19e2a4b70cd18224c5f84c8fa2dc678678d517e5c8669423b84c8b712e1745d8c117229c3f8ad14a55831cd50c72b43e8b514a2a4b10b51ce1bc5b8588a72a46285f17e33c910c13442e43547386929c3e8771362c431c518911522d4538c50ea418678a50d22e4970de264708b71a23348b0c716a254548c50bf29c3585f90628c378af0b53543143b8b919625c549321aa2fc5a962152708d121c29c738c51aa294658b10c51ce3347d02bca7254588c5152569121aa2944b8314951525786f0a321c738cd06f1461a45485495a304cf1964285887f18215e39c5b95618a298990ad14a5f85393638431c5787b0ea26c448931222d4709aa468e5)
(br 103
(k 8 24 0x13a2fccd1823943946510a3549b0324c126c738d117e394658fa31c0c21b4588cb1063945f9361cc6892e1962fc418ad1ce6182fc4b8d1186158618ce0e526c851c64c8186658851a228ce519a52830c5c8bf3046a8e729c31c588cb14a3945d8c31c6548668e718e29c619660e518239c3b936192094a71c631c394cb0c112e214318e514631c7f0cd12e16c4c8a52a4930658b317e2c44c8ad1aa4d8e50b12a4738d11c631c5390e0428e50ee2cc7199a4d8a7196264152668c118e29ca109916232c5392e5785e87d12a25c638af14224c548a71c65b8638a716e2a4718c31ce478638c11861322c4970b920c528e516e3348b)
(br 101
(k 8 19 0x11e38c5f99a0ab1cc4d86d1862fc5d9ca0719562e45999a2f4478871e4648598c917226c538c31523449704f0e717638c4a8ee18c7f0e52343445f8831362343f8870528ce478528a911a39cb71421723847396632414a728430be5593a1ca2745b8a117e21c5c8e131c31c23c9d0c919a3f87310e20c4c84a8c71a22a44c92e16e39ca50e529c6196a0718951525286915620c3e897394890a7176394314c313219a598890e12745a85b8e11524b8468cd0ae1fc4e8990ba384ab1c657839c5088d1561a45f8b931cb1)
cert_38_42)))))))
(br 115
(br 107
(k 7 22 0x953043388714a27c4986789f1024e813a448c315a254c119a4586092e182334b50cd176508b3146176334518b32bc28c618cd23c19a688c31963848311a17633c5888113e32c518c3214718468570d22ec618871263345e827cc11ec28c668ca25c388ab1c6698db)
(br 106
(k 8 25 0x304708810bb13636cb91560b937cb30bb0bb2e4558af1660b937c608ad15614886274348348af0bb1e42546d97233c628e60db37c5586920c65825c5786b18229c5592a1c43c83a96620c438a51162b4679a61721e4608811ba1724f8b124c17227c6d9be1a637c438b70da2b4488c21be34c368e6314659120b337c3389f15622c5b8bb0a11562dc9115a2bc628cb2341722ecdf05c9762acc11a61be34c8d0db18a33c910c116227c629123746590a0b31061fc4d86b12e2ac4489337c8f1920e61dc478cf162284418cb10227c3c88919237c5599a116284d1)
(br 105
(k 8 26 0x7d19a2d4658db1be4d8c109f19236c6590a1b65486f8b71962ec538a917252818e33c5d8ea2cca110a1b43245993e1923c8cb15236c970cb14e2a4598b52b4578648e314e26c31c5395a294658539661ac578db1be4186189f15636c418691522cc5a8e31722b43889b14a1e4950bd19a3042f87f0d612a1663a8ee1664186f93627c37c5c94a32c578e30b314a5a91217a1e44a8751521f42cca1095294649a205d0de36c4d97a38c37cb906d97a3d8c914a1822dcd11522d45685295e33c910bd1562cc3789f0c316a5b8ad1be33c718cd22c19a27ccb0cd14a304a715a0a2294b90b926c418cf0b91827192617a36c448a51562d4688718ab12224c6d8a714a0d66896e2b45d8af1be1be5c91a19216a4f87f1721823788d15e33c6d8df19a196234599a21961f46f8bb11633c68926438e5)
(br 104
(k 8 22 0x1cc3187d1ca31c1ba2fc3f92618e4f8c91361ca27c4e912294709960bf14a2e470996304648bd1ec1d4638a517a2ccb70c91262dc5294606b0c6608bd1663242f4b714a384910598891462bcb716a304318bd19a3848b0a51922f45a8cb33c2fc304c7106334408a519e2c4709421962dc358c10d23146e8751c218e28c528911725f85889f1963e86399e2f45991e0a51364087f19a33c5e85988313e29c518bf0722e4cb11e43822c358a513a29c488a3102314709ca468db)
(br 103
(k 6 19 0x1765c8751463144f9be31c668e316a19a648629ca1ca32cb10c719a2eca10e31be5e85886396a21432c6f1421964b8df1863845c8a723c37c8b0ad1961966f88b14615a508e31ca2fc87)
(br 102
(k 7 23 0x2745c89f14630c28c5c97a31c12e6587b1be1c44e88711e2f45c8a31ba548588c318e17a548618bd1d430c5e8b923c628d208f2a45586e89b17230c7296231c628bd1e426c5c8b128429c5487717631c508dd18a488b505d8b71725e8c51ca2a4519120a22dc4f86b15626c4489117a2e4728a125425c5889b122254508b90cb27c3786911228c4e8bd0df1122844a9062bc6e8c720406324c5194e1dc408bd18e17a4d8a1172648e3)
(br 100
(k 8 22 0x3386186f06d0f61f44388932c4f8e139414e4387291e2844f8e10bd224c1023c750f61f4e518e314730599ca38c628c71e41ec598a11821822b8610fa224708c519642831cc11ca588478bd13e154508630bd10e284318dd0ae2fc4f982314708a90bf1667291626c31c448c516229c7287b1522cc910a315a22c198b90f61f4628609861ca6589b25c19c3744b8a117e27c709825b8658b71821f44387505b0f22a48f0e509a22c5f8be116568a518a498728c716238c31cb71362945196a09b2b4db)
cert_38_51)))))))
(br 114
(br 103
(k 8 26 0x2649b1962d435c9513a1a24b8630f21a21e4668dd1b63983c8db2cc2d4578cd0f23746b8db20c3445a8d71b6528ab0750be1865a8cd1ae19635c730b53441b62accb15e418dd2041ae568b519a294688c527c35c418b30e61a22d4a523c2146585319a156578b50d12944f8d72a427c3f8d109730c568ab132374d90d90992bc428ad0ad294b10d1196364d50cb0fa2945d8c51865f86e8db14a35c6a8b10d736428c6f8b70b63645a8d72cc5f8cd22c30c478790a225c3a8bf1b2354578dd0c1334638d724c1ba6c89b15e164668a91ae438176658dd1562cc730be2c4438b50cb2942cc528d11f44f8cd02988732c9318a2fcc9)
(br 102
(k 7 25 0xd517a2fc32c4a8c51b627c578bf14a182558c730c478658db18a398708a70b734429c7d0bf1a4830528d132c5b8ab18a384609521aa5c8428a508f2bc5e881172354990b9132344d70db17235c5596237417a5b8cb0cb11e26ca91725986d8b91a22bc6b8b32241964a8af15220c4b8651661c24885f91227c558c71622e46b8dd24c3545c8dd166648e3)
(br 101
(k 8 26 0xe32bc35cbd13a25c5f8a51361b63e838cc31c40be0a4c31561867186194e3142d46295e4482c8ab1121b65384f0e21946286c8c52bc4d86e15625c4c8df13a2f4528c31b417a4488312e27430c4b85f26c388628fa298314991b22a42a86d9061f4718a517e3d86b8bd14a2d48705f1c6294ad06b3443644e8690fa29c3649b17e25c4c8d12dc2f4529761b218c3988914e38c4d8bf15636c6b9aa31c38c558688a92dc38c870ab3541d4d70971ae3647187d11e3d8bf18e4a82345389730c528bd1762ac36cd70bd12e2d4478af15a344890ab1f430c5b92a1ae6c86890e598538791761a43e8c50c525c2747717e21c47830c2b0f23145488f2acc90d10e61be25c5e84730c304bf0c126c17e5b92a1467184a95616a2dc6890e0b330cad04399226cd518e35c93)
(br 100
(k 7 22 0xdf27c364830ee1c6438a50df182548a70c31ba3647b05f0ea38c6e8a914e5182f4b91c21dc608d90f6374990df1c2172314bd0ee478b30518bb17c3a8b31724b8b50e317a23c6f829c8918628c4e8b92fc558bb166498718c510e3745991a04f9723745f8a514e6f85f88f10a3144388d14a29c599462a4314e31562d48b0c314e3045986f1c223cc70518a716631c93344374608b518e2e46f8d116658817c7192621463887156364d5)
(br 106
(k 8 21 0x16a38c6d8bf0e31b61764d97217e384688db2441c26889b0b238c2fcb90b917e5d85f8ca37c930e31ae3846d93e1222d4538e113a36cab0971721844f8b1058926558c70b920c6d8e12b436cd907195e364a50e113636c558a515e3648d0344b915a35caf0ab15a35c5892631c11e234d11563485788f1ae718b71b617e6c9161c61e46c8db14a3045a8d705895a1e4388e124c24c579a24382e44f9ae25c2689d0c222c708791622dc3845d97e1762dcab1b63645292a0bd27c4a8ad16a22c2fc6f92638c11e37c932ac689121c227c2c4ab04c9ae36c6c8e32543046d87922485)
cert_38_61)))))
(br 113
(br 101
(k 8 21 0xd31aa5b8c317a3742fc5e8fe1a6364af0d31b23146705b9b26486e8c5102324688a717a3543694614211a5784918628c408a70d9264730d31b219c3c8db1462c43a87f14e2f4a90af17a314c10c533c2a45c8bd0dd1722f4a11361725285286517a19c3b91217a2945391a6f85b88914e2bc568a117a2fc6f8dd2ec234698a317e17e5e8bb08d0f62fc328628de17a3f93e1a6418b71b66386c8cf17e30c5b92a1a230c588c50bf1be608b70df1823f8b90df1a2304c715a354649261b23746f86c8fe2a4578c90c91ba2fcbb0af31c8f)
(br 111
cert_38_62
cert_38_73))
(br 112
(br 110
(k 6 16 0x2cc6889f0b5166458d71b66988f0cf18a36c4c89711e2546899a12a2ac5389d15e2a4458d113e2c4598d724c2d48105e9a6334538cf244166698cb18a3248d)
(br 104
(k 6 15 0xad37c698698b317e2ec751aa1be34c910d324c34ca50d32d415e2c44c8a917635c568b916a6f8529a6438c512a17e30ccd)
cert_38_84))
(br 111
(br 63
(k 8 25 0x14a2e4bf0ee0bf0ee2ecbd0ec2986b05597a2dc2e4571a62b4830629a63985582f4b91623346c9862a48f1361762dca114e10a34c539ba0e6688618dd1b22144b8a314e344529021ba20c478a51a2498448b717e1cc528ab2d41725e8dd1a2364c70b919a31c5e8a71561564487310e1b22248d14224c5a8dd0a1344d505e8d519c3145d8bf1463348b1a63745b8c335c10e5e8d111227c5c8c711a364228d707511a6e83d8571ae3748f0549625a85e92616a6199618a1b23448310a2b4548689361721dc618d918a478c714a34c5b99e1aa3142fc5887d23c6186290217e2ac8b1761aa4685f8cb1622345716e1cc638cf10a13230c669066d8c9)
(br 109
(k 8 23 0x1aa1b21e4a50658f230c3a8af2a4324688d50aa1d4528731662ac6993a09f0ea2ac5291e34c5794214256825c668b119c0ea6493a1e4508ab1a63e86c8971aa27c4e8a31562ec698771862bc588d12643542c45714e344548bb19e488628bb16e2bc6886497e1764887d18e33c6690e18a1766a8ad0d9274558688e61aa2b8cf18e3348b0c51aa2ec5982288719e364991520da2a4b11220cf2cc5b9a61a6538af1964282b8d51b22cc294668b31b22a4851620cd1923c8671863647705499a364619962bc689020651362b42b992344364bf17617e364518bb1a2398d50d530c6988115e2dc8d0204a110a668a91562dc688d91922ec1aa508d92345682acd92fc2fc5587d32c8906c94a0c5294730fa21c488991a628c4f8d514e2cc2dc8d15633417e6c8a71664783248b1a62d8c30c532c83)
(br 105
(k 7 18 0x1961ec678bb06797a4587d099136354678d72142143a8a513e2dc6487d1962b4b10571622dc558b31ba5086a87d0d514a2ccc5176284568dd19e488558a116e2fc6b8ad19627ca704b97a2c42acd515a2dc6e9121aa2ec6b8ab16e374358cf21c17a5c8dd3443745b81945192e5e8ab0bf2946a8cf24c15e5c8ad0f62ec4988916635c4c89f14a3742e46e9aa1662ec588c92dc8d)
cert_38_92)))
(k 0 0 0x0)))))))))

end Case37

namespace Case38
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 38 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 38 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 38 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 38 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 38 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem cert_39_0 : ClosedState 38 238 (0x440000000000000000004000000000, 0x80000000000000000000000080000000054000000000000000) :=
(br 68
(k 6 17 0x354609561c4588a91c20b63849112a28456837cc91623047b06915e518c30d73446c8488671823545a8bf1a230ccb)
(k 8 28 0x608a92845a8a30ca2b4628c306b8bf284659161062dc6892e27c5e84f8d517e35c2e45f8c51a24b8c31e43545f8df186498708a315a294618f61262f46a8df1963148f0e11ae28c5d8c31a2294384a92bc294c70628af2e44b8ab18e294508d507332c870df15a1ec478d712e32c608c70e10d230ca50c32a4304d115e3f85b8d50f624c6199a1c20f6344a11522c42ac6f8a9354354cd2542a46686512a2bc6f8d71965982fca11722f4688a710e2cc568cb14a2545a8609c26c82bcd51561ec668e11763042ec8f0c321c4a8d916664817a668d92dc568b918616625c5114e19c558d71be15a30c830c11be64852952314294568410ee19c248c118a658619a21ae384c715e48816e2b4629222fc6b99624c578df0c12842ac60962344294a90ab17e6c8c90a115e2a4648d13548d))

set_option maxHeartbeats 8000000 in
private theorem cert_39_1 : ClosedState 38 238 (0x440000000000000000004000000000, 0x80000000000000000000000080000000014000000000000000) :=
(br 66
(k 5 14 0x1aa558d118e16e708cd14a314384648c515247863982186294ad0bf3643245f8ad14a2bc468df18e598cb)
cert_39_0)

set_option maxHeartbeats 8000000 in
private theorem cert_39_2 : ClosedState 38 238 (0x440000000000000000004000000000, 0x80000000000000000000000080000000004000000000000000) :=
(br 64
(k 6 16 0x1a23843d8a908d28c2b46a8cd1764586095615a6b8648ab21c3045192e15e35c3491236426c6a8bf1ae6586b97a1966186b8cb1523142b85c92e1922847b112354df)
cert_39_1)

set_option maxHeartbeats 8000000 in
private theorem cert_39_3 : ClosedState 38 238 (0x440000000000000000004000000000, 0x80000000000000000000000080000000000000000000000000) :=
(br 62
(k 6 16 0x31c428a3152344344d514a1a24b8548c92cc31c688a712219c518a9186384890649be2dc668d518e438598b91a231cc108517e344c507096e28cbd08716e354688bb18a2fc6b99617e294608b91222f4468e1192344d9)
cert_39_2)

set_option maxHeartbeats 8000000 in
private theorem cert_39_4 : ClosedState 38 238 (0x440000000000000000004000000000, 0x80000000000000000000000000000000000000000000000000) :=
(br 103
(k 5 13 0x2cc5d9363144b8d90b31923e8890a92945a8548c921c618d7)
cert_39_3)

set_option maxHeartbeats 8000000 in
private theorem cert_39_5 : ClosedState 38 238 (0x401000000000000000004000000000, 0x800000000000000000000d0140000000200000000000000000) :=
(br 72
(k 6 19 0x3c8d315a2646e8c71822145384c96e12e374a50b728417a26cab142374830d30fa15c538c72542e43e89b14e37c508ad1a6468b108d324548cf)
(k 8 22 0x790f61546088f0cf1822f4568dd1d2448830dd2c41ba3c8c12042ac608e915a1fc5d8cf1ba5086e96a0891723395219e304638970d62fc748a1162698508552641e45e8dd18223c4c8d3083284588b70b71ba4d8fa1722f45687313e32c1724d8cb1e42a8a31d21322f4dd0792d42d4638b31426982d4792ac8709907916a438354b71ba33c7d0dd2043044c95616a4499215a29c608ab1760be3041a93e1422d43e8b217232cdf06b18e33cd507d2c42ecc90588ce5486a8bf18e2a4539024682ac5f94215627c9b0be28c3045d8ab06629c248aa15628cb718e2c434c678a31763a46e8fa32c850b31062ec208b5112176508b70bb10632c5c8d32c432c5d8293a4558dd2941e4338d50bb3243e83c9420f62844d8bb34c34cb10b318e32c5594a0c717633c672a495))

set_option maxHeartbeats 8000000 in
private theorem cert_39_6 : ClosedState 38 238 (0x401000000000000000004000000000, 0x800000000000000000000d0140000000000000000000000000) :=
(br 69
(k 6 19 0x509aa1743797e34c478b314a2446085f97608734c5293220c5b8354ad0ea2143e8b316e294970b91d227c5d8a12a46e85c8a5176374ab)
cert_39_5)

set_option maxHeartbeats 8000000 in
private theorem cert_39_7 : ClosedState 38 238 (0x401000000000000000004000000000, 0x800000000000000000000d0100000000000000000000000000) :=
(br 102
(k 5 9 0x830e227c488b70b31422e49b1620b91622dc638ce3d8bb)
cert_39_6)

set_option maxHeartbeats 8000000 in
private theorem cert_39_8 : ClosedState 38 238 (0x401000000000000000004000000000, 0x800000000000000000000d0000000000000000000000000000) :=
(br 104
(k 5 16 0x668bf1960cd2dc5f9121ec518bb0ab31c3748510218e2dc528ab264468638a3172488950ab14a3f8bd)
cert_39_7)

set_option maxHeartbeats 8000000 in
private theorem cert_39_9 : ClosedState 38 238 (0x401000000000000000004000000000, 0x80000000000000000000050000000000000000000000000000) :=
(br 115
(k 0 0 0x0)
cert_39_8)

set_option maxHeartbeats 8000000 in
private theorem cert_39_10 : ClosedState 38 238 (0x400000000000000000004000000000, 0x80000000000000000000059550000004555000000000000000) :=
(br 72
(k 7 20 0x1a635cc51ba196438ad0e91ae508b914e31c35c638cb2ac2ac5186595a2cc4d8a718a35c6e8b939c5b83749914a27c748b72a4142374d316e32c6288715235c5c97a0c134c5d8ab1061ec5c8dd2c435c374e916e32cc30b314a2ec388ad0b626c34c6510630c508ab1962e46b9b60db39c6188310e2a44f8d30cb2846e86e8db2b4578b7156718cf)
(k 8 20 0x18638c5f8a331c0c5294d318e0d324cad1462bc5e8613a43a420c7189b11632c6518e0a51945583d1721b634cb50db20c578ea1ce38c6d89b1c46e84786588f2944d8da11e1fccf30434c374c116a13e23c6e97617a2d838cd31ba45828c439a6182678bf17230c9b0c11866d86089f0aa1743a8c72bc15a698c12cc5b9520c516a1745d8871b62f4d306d94a26c3d8cf1d26082b4d31761cc618e917e548608c52bc34ca70d3374558b916e35ca101947190e1bc3b8a315a698528dd14626c699821d239c6d8dd2a4b103388319e2ac6e98e1d21d25288707f1544f8e734c6d86386d2ec3745589314e20c5f8c519e36c5d94608b17636c719a631ca90bf1b62ecaf16e0112d42f8af18e33c418a514238c17c698af2ec6e9821a61ce608830f62fc558b91ba588374d335c99))

set_option maxHeartbeats 8000000 in
private theorem cert_39_11 : ClosedState 38 238 (0x400000000000000000004000000000, 0x80000000000000000000059550000000555000000000000000) :=
(br 74
(k 5 13 0x548af0da2c4628b51c66984c8cf1ce2a439c911722ac6b8a50b92f4c70b114232c368b92fc2a4b7)
cert_39_10)

set_option maxHeartbeats 8000000 in
private theorem cert_39_12 : ClosedState 38 238 (0x400000000000000000004000000000, 0x80000000000000000000059550000000155000000000000000) :=
(br 70
(k 7 19 0x196338af1562ecc707318e2d4678a51b638cd30d328436c5c8cf1422dca90a115e19e5b98204d95a28cd3172304dd05698e294398a112236c518af16633c2bcc115618e304519522dc6e9d20e334c608a9172374739620b931cc3)
cert_39_11)

set_option maxHeartbeats 8000000 in
private theorem cert_39_13 : ClosedState 38 238 (0x400000000000000000004000000000, 0x80000000000000000000051550000000155000000000000000) :=
(br 111
(k 7 21 0x1562b41c44a8bb16a1a44d88f2c46982ec951560f44b8a716e1945a8db0e32b4a10bd18a2d4930c335c3145a8ea1462d4638bb1ae2cc558db15e4c8830b315e2e4a90ab08317a618ad18a35c698db0b11b62ac970cb17a35cb30e32dc5385c9524882ec6715e26c508d30f617225cb11b6468e9)
cert_39_12)

set_option maxHeartbeats 8000000 in
private theorem cert_39_14 : ClosedState 38 238 (0x400000000000000000004000000000, 0x80000000000000000000051550000000055000000000000000) :=
(br 68
(k 7 19 0x34c5c8df0db19e2b426c3486514e698e718631c26c468c316e31ca91745a86f85a8931b6698cf28c1b6338738db34c6792a0df2d4698991462a45585a982186508e72c423c4c8b315a33c528a11722ac6d9ae1be35c698a114a2dc718c32bc12225c4d84d8861245d10638c6b8b13742c4368971462bc528db18233c36ca916e2f46e9d20b937cbf)
cert_39_13)

set_option maxHeartbeats 8000000 in
private theorem cert_39_15 : ClosedState 38 238 (0x400000000000000000004000000000, 0x80000000000000000000051550000000015000000000000000) :=
(br 66
(k 7 17 0x2a415222c5f8a134c638e32b45b84b8ab16631cdf06b96a2cc6785514a2dc5f9321ba2dc558cf1c639cc51b60d336c5d8578e72a4448990db33c638dd09f1b62e9820cf2246189f11a2fc538c71ae2cc34c5d8c7166568c51ba7485a86998639c748db0d32845f8698c111e38ca51ae588cb)
cert_39_14)

set_option maxHeartbeats 8000000 in
private theorem cert_39_16 : ClosedState 38 238 (0x400000000000000000004000000000, 0x80000000000000000000051550000000005000000000000000) :=
(br 64
(k 7 16 0x5d8718cb1b6428458db184518718db19630c9105d8c31ae224359a6588639ba06d18e23c4b8b112628cd32f41ba2b4638bb34c3748b04b9a650874962548af0d72e46287482ccbd1626e8b91962ac374e718a0be678e30e70be3749915e608718b90b21724c85c8c32445d8db18a2a42545d8ad14229c428a918a5888d15e3a4df)
cert_39_15)

set_option maxHeartbeats 8000000 in
private theorem cert_39_17 : ClosedState 38 238 (0x400000000000000000004000000000, 0x80000000000000000000051550000000001000000000000000) :=
(br 62
(k 7 17 0xb134c5f8d718a2ac599460970e623c448a11ce699962e45b834cdb06d8c62cc718b72441462ac9105e20c2e9ce12e6785908f15e26c508ab1ba5d86e8e72c4c10c512e32c3988d1a6172408911322844489310631c6b9be0c7162314d31862ec418428af142608b717a374e9)
cert_39_16)

set_option maxHeartbeats 8000000 in
private theorem cert_39_18 : ClosedState 38 238 (0x400000000000000000004000000000, 0x80000000000000000000051550000000000000000000000000) :=
(br 60
(k 8 24 0x1562e42885f1ae34c5f8c51b62c42e4890b518a429be2ec38c738bb0c30e62046b9425685188115a2bc24cbf2641566f96e0b10ae22c298830e638cdf1a61be4082c4df1a6448971762645b9960bf1b632c5d8c534ce90931462442645b8a715a2c4518c51ae34c24c5b9126f8e70c31c639ca90d3146264548a112630c7196a1ac7497a0b132c6d8b915e0af36c8d1021b64c89f16e3a45e89b1be6082a45e8c534c608749722546b99e05e9462b4d315e39c588b91d26e8c7)
cert_39_17)

set_option maxHeartbeats 8000000 in
private theorem cert_39_19 : ClosedState 38 238 (0x220000000000000000004000000000, 0x80000000000000000000400000000000000000000000000000) :=
(br 101
(k 5 18 0xad0bf2c45c89b19e2a437c4d8a922c618c11921dc5b8a711e1422e47d12e16e6c8d3)
(k 8 26 0x17e2b47f0f2244688c309b1ec4a8b314e2dc37c5b8a5186344488ad2bc37c6286b1ae2e4708b11821d435c6f95a4982c4df16e16e5a84995a4486f8b718a4b8538af15a31c5f8d31ae4582b46296e1ec5d8b10de2d4708bd1a26c86b8c50df1a22e4ad19e558608b71222fc2f85b95a34c8f0a91362cc538b718e3846285e8bf1be3d82dcd9224698a108f18e2f46f92618a4b85e9561b25785899e30c870c717e29c6783a8b537c4b8608df2a433c5d8bf2542ac629160ad2ac528a7186688d71b24186f86f962244558608d12b42d4568df1a234c950b935c2c4678c31ae2646f90e12a5986b9b24286889911e1d4528c114e2fc31c6290633c2cc538a11762fc6992a37c2dcd70c11be5882fcb73648105f95e2846289718e35c19e6f8c10ae3146892a21c48835cdf182428bd1b23e82b46996e24c4488315615a4d87b1822f45f8b9176344c9))

set_option maxHeartbeats 8000000 in
private theorem cert_39_20 : ClosedState 38 238 (0x210000000000000000004000000000, 0x80000000000000000000420000000000000000000000000000) :=
(br 63
(k 6 18 0x19e2ec578a710e2fc2dc678cd0ea2fc810568b73148b1ba1762fca91a62cc2cc5f8bb09e114678a924428c5d9261462941085715a3646288d2542cc6c88f19e3344a8a720c6f8c9)
(k 8 25 0xcf23c4d8d31462dc5f8a70d32f42f4910bd2ec6e86e8bd15a2e4508d91962ec21c5b8f25484e8bd15a3143c8c914615a5d88f1dc1ba348d91423245f8c12cc33c5d8b337c2cc488bf16233c5d8d92bc2ec3485895215c6a8668c114a28c648ee192598c324c23c5d8bf17a33c668a30a711e354930d919e5785f96616e33cdf0a7374810bd1aa374538a916628c5d9561be284588ad10e0cf1cc318d3186264498ee1022b86794a15a6a8c90a51aa598b90cf3646e91216e24c628cb1222845c8ad0df28c17a668d919e5585b9663242cc518872fc2b45f8bd34c950cf1b237c6a8951520752ec4a8ee2f45a8c91ba468658d50d31661646290e1bc2b4b71be23c15a438c10f61bc3e8a12fc08728c3d8b7314598df15a2fcaf1b23348b04a8a118a3c8c11860a31821ec428d9116628dd2bc678679be32483))

set_option maxHeartbeats 8000000 in
private theorem cert_39_21 : ClosedState 38 238 (0x200020000000000000004000000000, 0x80000000000000000000430210000000000000000000000000) :=
(br 106
(k 6 14 0x19a2f43e8dd0f220c2b48d18618e508568c717a284970b1176548378b514e2f4549361ae2cc438a70ce4485e8a110e33495)
(k 8 25 0x679362744787b1d22fc2fc3f85e8b528c5090e2ec3a43a4bd29c618e70398e91863648716a29c29ce71ae3348b0ee0e92f45c8bb0ee22c6c92e14e2d45c8bb12e35c618d91ce1dc8d0d913a3046685f9ba1dc739021be1bc6c8e917a25c5c8a11861ce2f47491a2d4a908712e35c5d8bd16a3346e8d92b414e2b4d909d2a44d8791022844b8d70de334468991ce374b70cd19e162538b508d1763643f92e19e1bc3b87f15a4386794616222c3c8b51ae20c5d88737c28c668c10d239c6f97e1ce2c45d89d15a5486696e4a8588971421bc608cd0e22a46c86696e19a4a8668fe2f439c5890e5982d4bd1d22ec738538e91ce4a8438bd2cc14e264cd15a2d4b71862a4679220b529c6b87f12e37c738870ee0bb2c4538a313a3046c8e925430c508971be54856897132284738dd2dc2d46f8b72cc8905697a3a416e458671be3a8374b7224538bb1ae39cc7))

set_option maxHeartbeats 8000000 in
private theorem cert_39_22 : ClosedState 38 238 (0x200020000000000000004000000000, 0x80000000000000000000430200000000000000000000000000) :=
(br 100
(k 4 11 0xbf1622d43688f0ee2ec4d8568e72a45e8df)
cert_39_21)

set_option maxHeartbeats 8000000 in
private theorem cert_39_23 : ClosedState 38 238 (0x200400000000000000004000000000, 0x80000000000000000000430230000000000000000000000000) :=
(br 102
(k 4 9 0x598e91562b4738bb0b729c61895)
(k 8 26 0xbb069152264338be15e4585916e0bb39c578c10d70721e85920c15e468bd1ae3044c8b50cc14e2f88b16a2dc4f0c117a2d4549260bd3a45d8af0bb1f4608d11ac16e4e85b95e1f4608a90af22c5d0a91762bc5b8810d71d24c8bd1823a8dd08d15231c5e8b31362745b8f20821547386d0a23740c85d8c51523449705d8d11dc6285d0d43145e8c71a2308688c51ce468689561cc5a95a0b339c748c514e2d46e8af2c431c548c117a1d2598c51562dc10c499ae37c2ccb1284126568a913a166588bb2941325d8c518622c5886d0c62a45a85a8ad14220c3b9560b52a4628e615e2d4b316e1666b90e02f98a344e90d11d45a88118218a5885786731c6b90a05f102188ad0c31662e88313615a5b8568e6234739b218a1764e86d0fa2b4578b317a1b21744b0ee0ac0ea5d8c51663648d04695e6085696e4a86b8c10f2374738811a2254438c307d31c5b86395a36489))

set_option maxHeartbeats 8000000 in
private theorem cert_39_24 : ClosedState 38 238 (0x200000000000000000004000000000, 0x800000000000000000004356700200051c7000000000000000) :=
(br 88
(k 6 15 0x39c6f86f19e2745285f89718a37cbd0da1cc6b84b8e918a39c25c739be408930c51362f45f9160c52f4498e72a437ca7)
(k 8 20 0xdf0d106b2645295a17233c6085c94a2844c9ae15a18e6b8ba04c9ce6f8c11422b46b8c32fc37c6b8cf0752ac37c458b91561d45a8d72642fc4b8d728453867976518638738d11ae2fc8b11e1822b4930fe0be5d86395214a508df0ad1be4e89736c33c6d8c71ae22c35c5a91e1ae2ac9d18a18a2d4a70a11562ec6d8b915a31c5a88b1ae4c9d20568c518e478d72844996e0bb1a25686b8e92742ac5b8cf31433c6289310619e5086888317e2b4a31765285294e578688358c51ce274579760d12f4558991ce23c528b728c19e578a116a2dc7389935c23c39c7714a2844d828cc135c4b8b71be6d85a8b7152264618d117a1ae538c53a48d0d719e1ae7487486515a5e86b98214e19e518db0a31dc639a21ae304548bd0e65f86f8c11ae31431c618db2b45486b8ad26428c638db1ae5f8b739c81))

set_option maxHeartbeats 8000000 in
private theorem cert_39_25 : ClosedState 38 238 (0x200000000000000000004000000000, 0x800000000000000000004356700000051c7000000000000000) :=
(br 89
(k 5 11 0x35c738b71be2a45e8c50c116e25c749b618a5783a4d11ae36c6282294a1b650946182314b1)
cert_39_24)

set_option maxHeartbeats 8000000 in
private theorem cert_39_26 : ClosedState 38 238 (0x200000000000000000004000000000, 0x800000000000000000004316700000051c7000000000000000) :=
(br 110
(k 7 16 0x3a88b12e0ea518b308b16626c5f8b91a2528588ad0ea5089d0c716e274588df1524c85f8e21d216c4b86909936c7f0c514e28c5f91e0a914e2b4bd15e24c6289d14216a2f46196217e689060ad1d236cbd1822dc628b91be31c6191a1a21042fc771b61822b44c8a112c3a4538a517e308608ba1d229c8d0c123c30cc50a72c481)
cert_39_25)

set_option maxHeartbeats 8000000 in
private theorem cert_39_27 : ClosedState 38 238 (0x200000000000000000004000000000, 0x800000000000000000004316700000041c7000000000000000) :=
(br 72
(k 7 20 0x2bc638264c31d26889b11e35c20c5189d1422e46b89b36c14e4e8da2c435c3b8c50b6374810d72cc35c5c8db1362cc5a9561b62c4598bb37c5486b8b51662c43987f0da1445588118e2a4e70518b31d2628c318e5b86f8dd18e2645989b1465e836caf1422dc588731be39c5485197a5f8cf)
cert_39_26)

set_option maxHeartbeats 8000000 in
private theorem cert_39_28 : ClosedState 38 238 (0x200000000000000000004000000000, 0x800000000000000000004306700000041c7000000000000000) :=
(br 108
(k 7 20 0x5387518a294618a11ae234398678b71562342c4c30cf36c8f05393223cbb099142518518ad16e35c9b0d125c2b4528b90ae31426cb70b71d25385f9ae4582fc6b8be28c186538bb1b6344588bf1ba228cf0c240833ca31d218a6b8db05e9465d90617a2fc689660bf14e2dc6793a488e7)
cert_39_27)

set_option maxHeartbeats 8000000 in
private theorem cert_39_29 : ClosedState 38 238 (0x200000000000000000004000000000, 0x800000000000000000004306700000001c7000000000000000) :=
(br 74
(k 7 17 0x264d72e47386f89914211a748652f42e45286516e2b83a4c72b42b46f96218e5484c8b11262b45b8a717a3a45c96a0bb16a37ca71721ac418a515e31c739a219e31c578d71522dc588df36c0b91466b8771d220caf16e39c688bd1be6086d8b117a314b30e715a18c6d8a90e62cc5d8a114635c2c4c116e1462dccf2fc2e42f8ab16636c628d11ce2b4d9)
cert_39_28)

set_option maxHeartbeats 8000000 in
private theorem cert_39_30 : ClosedState 38 238 (0x200000000000000000004000000000, 0x800000000000000000004306700000000c7000000000000000) :=
(br 68
(k 7 15 0xe70df3445086d8d72d45486f99e2fc5b8498af15637c738b33042fcc30d72b416e33ca115e2b4618c73a41326b8df1b62fc618a714a3a45986b95a5885b8c316a1ae3a4451ce2b4d906c9d217c17c99172099034518db144588df136284dd)
cert_39_29)

set_option maxHeartbeats 8000000 in
private theorem cert_39_31 : ClosedState 38 238 (0x200000000000000000004000000000, 0x80000000000000000000430670000000047000000000000000) :=
(br 67
(k 6 13 0x1be628891862645f8e91b617e2ec6189515a2d4739b21b236c5a8e71ae6786f89912a284538b31b21be5f86f99e146364ad2f433c748af18614e458b32c41dc748db13614e264bf112364dd)
cert_39_30)

set_option maxHeartbeats 8000000 in
private theorem cert_39_32 : ClosedState 38 238 (0x200000000000000000004000000000, 0x80000000000000000000430670000000007000000000000000) :=
(br 66
(k 7 22 0x39c5f14235c9d0ce2bc3b86d0d917e37cdb0a71462ac578c32241cc518ab14a30c568e72dc598c70ad10e28c678b131427414e158aa2bc598c70db15e468ad186364629d21721be6d8d916631437cbf16e4a8748b11b62dc619261b65a86b88315a1ae5c8e91561b63a44095e1d436c8916224c2dc418b116a24c9516630c628e73043a45189515a15a37cdb344314408b314a15a4e85992618e448d10d136cdd)
cert_39_31)

set_option maxHeartbeats 8000000 in
private theorem cert_39_33 : ClosedState 38 238 (0x200000000000000000004000000000, 0x80000000000000000000430670000000003000000000000000) :=
(br 62
(k 7 17 0x1ba29c678b31b6224688d737c16a22c438a112e2645d9ae344558dd28c30c6d8d70dd16a314b10d7224689d214618e7486f9521b23444a99e5f8678d109714e74829c6e8ce4c8c70518ce22cbf2f415c5a8b118a2cc478db1be6082fcdf0af28c1d48f0be304e7)
cert_39_32)

set_option maxHeartbeats 8000000 in
private theorem cert_39_34 : ClosedState 38 238 (0x101000000000000000004000000000, 0x80000000000000000000686040000000000000000000000000) :=
(br 65
(k 5 13 0x6588f12e17c4f8a118225427c23860912182299ae31c1ec448b112e3143e92218e438d5)
(k 8 25 0x4088b35c698c51ca2d4274698b518a19c790f614a284628629663f8c70b31ae2c4618d125c1f45e85e8b527c298c51ca31c3d8b3162478528b913e274639561662c45e95a11e5484085a91e28c5c88b1562a435c6194225c3d8ad29c2cc618bd18a0f62b4a718e2ac23ca925435c6989714e31c568e5156314618728c327c1625b8c71ae2b4628a20c52dc638d71fc2c47d152488528b90be3146087b0c316a2e46b94e34c5183393e18a638ad0c706a294a92341662b4a518e166558b10c725c2cc9f17632c850c30fa2c43d8408b12545e89d1422cc34cb90b927c31c6991a17631c851ca6a8284c317a34c3546b88e0bd30c698ba1ec29c4794a31c3946b9221aa35c950d71aa32c850bd17627c63956122568c1224294488c518e17c5387f11a2f45083288d16a2f4d70971762f46387b1f49906b8da2ac4e8950d71aa238728d51ec32c4c8d50b4618b30d515234c5c8c71ae2648d0c72b487))

set_option maxHeartbeats 8000000 in
private theorem cert_39_35 : ClosedState 38 238 (0x101000000000000000004000000000, 0x80000000000000000000686000000000000000000000000000) :=
(br 102
(k 4 11 0x3545a8991962ac2ccd10f61fc31c598b527c5e8bb)
cert_39_34)

set_option maxHeartbeats 8000000 in
private theorem cert_39_36 : ClosedState 38 238 (0x101000000000000000004000000000, 0x80000000000000000000606000000000000000000000000000) :=
(br 115
(k 0 0 0x0)
cert_39_35)

set_option maxHeartbeats 8000000 in
private theorem cert_39_37 : ClosedState 38 238 (0x100000000000000000004000000000, 0x80000000000000000000607ae00000181ec000000000000000) :=
(br 69
(k 6 14 0x11e738ab31c6a8d11421c631468986384548b10bd186284e50e3152304708bb1622841c213c568d524c308e52cc39c7094e578628511522745e8c314a384b7)
(k 8 20 0x568bd304728b518a29c638338b114a3848f0608c31c2638529ca16c8d0e518224c394b318e3c85f8e7162384608d10e518e558c32a43245588d11e2d4628d50c51c2638478e711a538b328c3943948111e2347187098e30c9f0c918e1722943c8bb29c54860986384a105d8e11022acbd07098e2fca10c71767393a0c11a25d8ab1462cc5382e48d1862a46298e3849504998e28c344568b916238c7297e27c24c5f8e31c427ce10d12ec2cc478730ee2b45f8a31762e4738e129c18e509861ca30c7195214e30c689564882745a881156638e517e314618639522947096e1263943944990227c304950728c7324911c608d16a6393a28430cb106388f1ec4883b1c639ca70c91421dcb70258c131c7295208f1c6728711ce304ab0599261cc3786516227c568a90ee708728c10c627c4e8c92ecaf))

set_option maxHeartbeats 8000000 in
private theorem cert_39_38 : ClosedState 38 238 (0x100000000000000000004000000000, 0x80000000000000000000607ae00000180ec000000000000000) :=
(br 68
(k 6 16 0x1ce4685d14a2542dc9d17a0e230c6d05598e5699218631c1d85b0c32443b87b14a18e458b338c394b117e1822ac718b71ce68830c529422f4739aa095304e1)
cert_39_37)

set_option maxHeartbeats 8000000 in
private theorem cert_39_39 : ClosedState 38 238 (0x100000000000000000004000000000, 0x80000000000000000000607ae000001806c000000000000000) :=
(br 67
(k 6 14 0x394a11261b43c85b8b516229caf3246a8314649ca1b4e30568a9192639ce1aa324bb05d99238c5486718a39c588d530c5f8e1)
cert_39_38)

set_option maxHeartbeats 8000000 in
private theorem cert_39_40 : ClosedState 38 238 (0x100000000000000000004000000000, 0x80000000000000000000607ae000001804c000000000000000) :=
(br 65
(k 7 15 0x18e18a2c4e5152344254688a52dc3449f0598c715a2bc559923444f94e0c32bc2bc930c921c2b4628a21525086494e27c689c60c538c368b113a2a4688ad10e5f85087512627c4e8bf0bf394d50c916e2a431c528731a228c5886d192608d539c18a5789f0c52cc27c8b146708bd)
cert_39_39)

set_option maxHeartbeats 8000000 in
private theorem cert_39_41 : ClosedState 38 238 (0x100000000000000000004000000000, 0x80000000000000000000607aa000001804c000000000000000) :=
(br 102
(k 7 19 0x156384598790d639c648528e11aa394598af2541c22ccaf1ce438688bb28421c3193e1662ac638b91422945d8b51ca2a42fcad13e39c930d517e3847b05296e17e388344b32d45e8e71aa384830bf13e2d42f8bb1563247082fc932dc16e498ee39c910bb1a227c5e85996e17a5f85b9c2448e3)
cert_39_40)

set_option maxHeartbeats 8000000 in
private theorem cert_39_42 : ClosedState 38 238 (0x100000000000000000004000000000, 0x80000000000000000000607aa000001800c000000000000000) :=
(br 66
(k 8 21 0x2cc558538c32342a45d31c528739a211a2bc3446d324324618b316a2ec6885789d1a239c3d09d17639c550d11522846b0da6a8648619c6192728a51aa1ca689021862d46889f2c42344e8770de13a578d50af1ce538a331429c344e70af13e7286398a488648a715e38c438b10c31921bc689ca354950e51a21a2314c90b5354528bb24c192638b30be1dc5186f15635453972166324738d518a38ccd0628c3142578c91aa25418a578ee2c4688a73843542d8871762a45289319a1022a4e116230cbf)
cert_39_41)

set_option maxHeartbeats 8000000 in
private theorem cert_39_43 : ClosedState 38 238 (0x100000000000000000004000000000, 0x80000000000000000000607aa0000018004000000000000000) :=
(br 63
(k 7 21 0x4e8c510e2b44f8ab14a1862fc468a116a274478b3182294499ca1ca688294e525430c578911ec146628ad1062ac618a912a2944e89f3843044a8a52ec24c5582a4bf16e528af1c207294a5f8b715e1a4511761c23445f0da17e3d82d4b31764f8e33341462ace11861222ac5a89d16e1a47098e27c5d89507098e478d114e334e70c511a20c5f89314215638ccd12a5e8c9)
cert_39_42)

set_option maxHeartbeats 8000000 in
private theorem cert_39_44 : ClosedState 38 238 (0x100000000000000000004000000000, 0x80000000000000000000607aa0000018000000000000000000) :=
(br 62
(k 8 20 0xe5304708689561c227c578b517a34431c3b14e738608bf1ca294890608d617c394ab0c71ce4886389f14e458e11a2718394639c6244578719ce3847b04f9c616a528e11424e828c4486b1262745598229c314608d139430c5186b0de548bd1c22ec8104f893186384c723c18638c3b8bd16a19c4e9ca304c90c717e18e2a8638da2742743f0c71e43946890a314718638e522c18e5a91a384739aa1aa3946489d17a1c25f89f2e4324b105b97a3943d89d172354638e118a38ccd)
cert_39_43)

set_option maxHeartbeats 8000000 in
private theorem cert_39_45 : ClosedState 38 238 (0x80000000000000000004000000000, 0x800000000000000000007087d000001413e000000000000000) :=
(br 109
(k 5 19 0x15a32ca912630c2144388b0a21c4468a516e30c4b8618b91663c8dd13e24c639ca38c5d8d7)
(k 8 24 0xb50d218c578b717e27c558c50c32c47085e8e11ca518b30dd1ca35c618c717628c930a519635c618a30c51967287098e478608ad0e523c659721162fc6586d0cb0da38c6391e12656824ce518e2eca30c715e2d4728dd27ca90b70e22bc708e30bb2c4568708ad31c304498c31c631ca91d42fc4f8499ca2ec638588bb1c63845c99612622c6394626c6b89d1e41627289f1ae2ec548c714613e38ccb0e52e45b92e0bf31c728b316226c14a728dd1c6304589961145c8638e515e28c498b917e3086098a29c2b4498a32a432c718931562c4578dd2ec0bf38c498c50f228cc1196374e11ae4882a4e31760559ca548e332c588e107098e394c50b11c2618658e31c26e8b91ae468314588e11726586586b0ea27458893172568af0cb172384dd07098e7186397e1622a4c31ae4385c8b10ad0b21823c8638ea27c489c60752e4558e30e622c3c8a30bf2a4e10c11c238cdd1ae32c85))

set_option maxHeartbeats 8000000 in
private theorem cert_39_46 : ClosedState 38 238 (0x80000000000000000004000000000, 0x800000000000000000007007d000001413e000000000000000) :=
(br 111
(k 7 15 0x658bd1c22fc628db12613a1b43a8db1ba438c70551c22f45f8c7186478658b314e2ec5189f2e40e228c6d8ee23c4d88b12629c6e8c725c13a29c729962f432c8b146384498bb18e36c8d0b91562ec4d8a71c2374638cb2142f45b8a71961663849d1560a932c5f8bd23c162628bd25c32cb917637491)
cert_39_45)

set_option maxHeartbeats 8000000 in
private theorem cert_39_47 : ClosedState 38 238 (0x80000000000000000004000000000, 0x800000000000000000007007d000001403e000000000000000) :=
(br 68
(k 7 15 0xc70bb1be2dc4d8b336c5582e4ad1ba23c0982a4e50da29c5895665836cc738c374e10b11c229c3a8e30b22dc384c71262ec550709ca38c6e8b1176618d70cb12235c4e8a313e2c43745e87618e578930d717a5a8b916e37cc1)
cert_39_46)

set_option maxHeartbeats 8000000 in
private theorem cert_39_48 : ClosedState 38 238 (0x80000000000000000004000000000, 0x800000000000000000007007d000000403e000000000000000) :=
(br 76
(k 5 15 0x38c4b8cb11e2bc488891ae1dc518dd17a6082745c98a2f4518bf1762ac708dd37c38cb7)
cert_39_47)

set_option maxHeartbeats 8000000 in
private theorem cert_39_49 : ClosedState 38 238 (0x80000000000000000004000000000, 0x800000000000000000007007d000000401e000000000000000) :=
(br 65
(k 7 16 0x5e8458294559ca658dd2a45b8b10e51be36c4d8a317631c6585d17e3c82f4df2646b85f8711ae14a35c3089331427c5e9321ae27c548c718c5b8df3043046286195a32c598dd1be708384c709d14a2fc5685491e2dc4998211e4b8d71b6374e3)
cert_39_48)

set_option maxHeartbeats 8000000 in
private theorem cert_39_50 : ClosedState 38 238 (0x80000000000000000004000000000, 0x800000000000000000007007d000000001e000000000000000) :=
(br 74
(k 6 17 0xb116a2dc578d713e1ae4e8911761c623c579521765e8618d725cc10c30b31122445582f16e658af1622ece50e10bb1563944d9861ca2c4cb0e12245a9be16a234598bd1c2638728b712e2145f8d713237cdb)
cert_39_49)

set_option maxHeartbeats 8000000 in
private theorem cert_39_51 : ClosedState 38 238 (0x80000000000000000004000000000, 0x800000000000000000007007d0000000016000000000000000) :=
(br 63
(k 8 21 0x7188316a2945f8631ae2546586b8e30ba32c8b0e3196308659121c64e89f30438c358c112217a4a87195a1b632c8f05697a2ac4794a12638c7517e6382a4c721c1566089911e2d4578850d62445c89b18636cc50498ab19630c4a86593e2fc5b8dd304e10708d22743146e86b17228c4d90a36c658608b71b632c7509b12627c4e8dd1b631c790bd1b61166591225c1966088913e25c5286b1362e46d92a7285e8b917622c4d86d8bd22432c6d922196538c716e384df)
cert_39_50)

set_option maxHeartbeats 8000000 in
private theorem cert_39_52 : ClosedState 38 238 (0x80000000000000000004000000000, 0x800000000000000000007007d0000000006000000000000000) :=
(br 64
(k 8 25 0xbf0bd3847289f12e608608ab14e28c2b45f871146708920bd18a608db0be2ac4b8a71742b4728c311a27c4b8a50e11c4538a618227c358a31b6428728c12dc36c708b715629c9105b9ca4d8990608910c625c629ca27ccb06089915a3a85f1965c8638e10c10c62e4e5254152618510be2344e89315e2dc3849514629c14e729962644d872972448528a717226c5b8e113232cdd16609b0fe21c458c336c728931ba15232c728dd2445388d17a17a4c88912a2e45b8c71c26f84b85b9ca1222a44e8891ba0ec4d8db1ca17a559be1be394850db2bcb108b18625430c9316e2643b8830e131c6d8dd38c28cd7)
cert_39_51)

set_option maxHeartbeats 8000000 in
private theorem cert_39_53 : ClosedState 38 238 (0x40000000000000000004000000000, 0x800000000000000000007815f000100415c000000000000000) :=
(br 70
(k 6 12 0x1ba16e488b514a23c16e6e8c51562ecb10ad16a2ac718c5304374df1861ae2942bcb10609263c86188b0c2488df36c31c718a50dd1222ac528c51c62fcc11be5081d4c114a284628bf16637ce1)
(k 8 19 0x2f46d8ab18226c1ba1ec568931b615e5b8b51c437c568b71ba4e9620973042dc6d8dd172588ea0e32f45789d14e5282d46f8c53746386f9ae1be1ec628b717e29c5698636c790a317226c3d8628af14e2fcb10bf2dc52838c9318a558db06b9261ec6e8ab1b64f9421b60d626c3d8e330c23c6117e31c5b8a70e31662ac6b8a11623746d9be0c6629220c32b41865f8ad1566f8dd1462dc6d8d70dd18e2e4358a517e509160df1762b44e8a70c6244c514a1c6638718b935c1c62ac4e89b2e4c30d714a6d836cbd18e5990e0569c63745f87514e35c9315e1b6588588e31822946b94241836c9314e2ac3c8608791be2ac8f13e1be2e45993a1562e4a115a0e22e45990e17e3143a8b322c37c6b8db18a30c2cc5093a29c910b31561e4628a120c3045e8b3294e1))

set_option maxHeartbeats 8000000 in
private theorem cert_39_54 : ClosedState 38 238 (0x40000000000000000004000000000, 0x800000000000000000007815f0001004154000000000000000) :=
(br 63
(k 6 14 0xe626c61982284438a50c135c26c619b61823145e8e30c32b4b90c51865785b8c32fc284284a315636cdf0a11ae274274510ea294598df17e234e1)
cert_39_53)

set_option maxHeartbeats 8000000 in
private theorem cert_39_55 : ClosedState 38 238 (0x40000000000000000004000000000, 0x800000000000000000007805f0001004154000000000000000) :=
(br 108
(k 6 16 0x1462dc618d71821c22946b91e1363745283c9822e475030cbf2dc5c8611c22946e8a718a18626cdb24438c6d8ab18a2842b4e11ba30c6b9161221cc4586f16a3846b8a5186468568b7186438628e11ae37483)
cert_39_54)

set_option maxHeartbeats 8000000 in
private theorem cert_39_56 : ClosedState 38 238 (0x40000000000000000004000000000, 0x800000000000000000007805f0000004154000000000000000) :=
(br 84
(k 6 14 0x619721b2314e30ea18a5588d1623842dc6d8dd0b7364588e12742dca314a2cc16e6e8df1c2274508c318a294bf0e117e2844f8a510626c718c318a37cc1)
cert_39_55)

set_option maxHeartbeats 8000000 in
private theorem cert_39_57 : ClosedState 38 238 (0x40000000000000000004000000000, 0x800000000000000000007805f0000000154000000000000000) :=
(br 74
(k 6 17 0x24c508e3304348af1be0d71be498af14227c5487b2fc24c5b8db10e468ab0588e32845798a0b924c5786b0ee1ec5682bcdf2fcc30bf1865286b8c5186294bb0c517e30c7098e18230c588e316635cd9)
cert_39_56)

set_option maxHeartbeats 8000000 in
private theorem cert_39_58 : ClosedState 38 238 (0x40000000000000000004000000000, 0x800000000000000000007805f0000000054000000000000000) :=
(br 68
(k 7 19 0x1722c4df14e31c31c550c62842ac7f0b31564685c9461625a8a90a91be6d86b9860a31766b8ab18e2e4598a91be2fcc10bf186186609b215236c2e48b1be6e86b89f0fe2bc508bf0c130c538a50c11862846b8ab14e2e4479261ae2ac4f92a1622f44791a0d93048306d97a2e48708b0b22f4538c30df1d4418a52ece1)
cert_39_57)

set_option maxHeartbeats 8000000 in
private theorem cert_39_59 : ClosedState 38 238 (0x40000000000000000004000000000, 0x800000000000000000007805f0000000014000000000000000) :=
(br 66
(k 7 17 0x1c26d8bf05c9c26b88914e08a22c5396218a2fcd913e18e2242c8930f230c30cb9152364ad0708ea284628db0db2a42846d91a2c4c106d95a304628bf08f384910479c21b64685d13a36430cbf0c52c4b70ad16e30c508d918a2945c861982718b30e11b62dc5f8c50c517e4e86b8bf224384b91666f8598a917e36471871972294dd)
cert_39_58)

set_option maxHeartbeats 8000000 in
private theorem cert_39_60 : ClosedState 38 238 (0x40000000000000000004000000000, 0x800000000000000000007805f0000000004000000000000000) :=
(br 64
(k 8 23 0xdb1c626c548bf0508c72dc4785b9c62a4c50529c614c3185b8e61e4618a911228c186569c2468639ba1b61ec23c529c22749107713638c6e8bf18a5c838cc51762e4519620b736c3288d1761c2618dd2f40c638c618a92145e9821ba2ac418db0a12e4d70b70a53042846e8f617e35ca30c12343046d91216e314708db20c3045b9626c836c4588d1462ac5e8dd2dc6092e1ae1422dc608773843045898a1b635ce31b24a85088d15a29c718e11ba17a6b85e91220cdf)
cert_39_59)

set_option maxHeartbeats 8000000 in
private theorem cert_39_61 : ClosedState 38 238 (0x40000000000000000004000000000, 0x800000000000000000007805f0000000000000000000000000) :=
(br 62
(k 7 23 0x5e8dd15e2a42fc5c8971ba6f8618b50db1c25e96e0d737c578c717a4882e8430f6144558dd16618e7187094a4286e8bd0da204418db18638c548709722142e4970db1ba4486e8bf2842844d8e117e52830ce11c636c950c31b63745c8ab2443746d96a12e374bb1be6083046d8ab2145786917a152304a31be62838cbf186204438a91b6284608b91ba28c2fc5a8b91c25985f8e31ba2e45990a35cd9)
cert_39_60)

set_option maxHeartbeats 8000000 in
private theorem cert_39_62 : ClosedState 38 238 (0x20000000000000000004000000000, 0x800000000000000000007c20b00000051f4000000000000000) :=
(br 71
(k 6 15 0x1be0a72ec5a8b713e174629860ad304508ab2bc6c86f9ba0d5364608b71ba708708c31be5f86f8b51aa6987084f9b234cd7)
(k 8 22 0x8d132638699ae09934c5696218e35c618b116429c31c7f15e5d86b88d1c234c5c8bb1aa4f84c8790da30c568638b31622746189f1c2508690c12bc27cbb17a5f81a26395a1623145d98213e6a8ea18e35c698b51363544f8bb1dc2fc2fcc10f226c508c306294a27cd30c116e274490c72d4384619620c52845e9763d8314578c32fc5a89f1aa15e30c5886f16a31cbb1ae3449706393e384538708c31765f8598bf1862c45295e2a46986a9ae458ab0a118a2b4708a50b31363f8ab0a1156538d517e17e34c6b8ab27c2fc4d8d725c2fc6b8a71a2459b20ad14e6c8d30b11162bcbf3741662d48d15630c2d49b1760f2548770b72bc2844d8ab1a24b85e8af1b22c4538b30a71725586c8af2b46e9161b22f43b8c71422dc6b86b8b72344b8b51fc3546e8b734c31c618b713e2b45f8b524cdf))

set_option maxHeartbeats 8000000 in
private theorem cert_39_63 : ClosedState 38 238 (0x20000000000000000004000000000, 0x800000000000000000007c20b00000011f4000000000000000) :=
(br 74
(k 6 15 0x26c598c315e3445e8ad1aa182354578a71a235c3544b96e1625a89f0c123cd30bf1322c45a8ad17a35cbb0b515a2e46295217a1a24c8ad0bd2e45a8a937c1766a8c115a2d4538d71be344d9)
cert_39_62)

set_option maxHeartbeats 8000000 in
private theorem cert_39_64 : ClosedState 38 238 (0x20000000000000000004000000000, 0x800000000000000000007c20b00000001f4000000000000000) :=
(br 72
(k 7 14 0x30412a7088d1521945e96e2b40bd30cb90be2a4568d316e6f8568bd3741ae6f95613e2543b86f8ea38437c990d715e2d4b706b8b737cab186688608b711a2cc6b8ad1722fc5d8e131c27c508c11a617a5f8dd0a525c3a89518e384d9)
cert_39_63)

set_option maxHeartbeats 8000000 in
private theorem cert_39_65 : ClosedState 38 238 (0x20000000000000000004000000000, 0x800000000000000000007c20b00000000f4000000000000000) :=
(br 68
(k 6 18 0x1bc5b8ab37c638a50f62a45a89b1860932fc6b8c32e4708d306b9be29c4c87f13a0b737c9118e6886b89d16e2f4618a916a2b4d50b716a254538bb18e2fc6b9b21b21d44d8c31a6354dd)
cert_39_64)

set_option maxHeartbeats 8000000 in
private theorem cert_39_66 : ClosedState 38 238 (0x20000000000000000004000000000, 0x800000000000000000007c20b0000000074000000000000000) :=
(br 67
(k 7 16 0x15a0ad1762c42ec951525e87513e6f86f95609519c6991e1c226c558c3162314b70df1c2294af0931421a62ec970d322434caf16e2b4d505b9a6354628ab17a6e86a85294e17c294698730f6354b705d9aa37c5692a374d9)
cert_39_65)

set_option maxHeartbeats 8000000 in
private theorem cert_39_67 : ClosedState 38 238 (0x20000000000000000004000000000, 0x800000000000000000007c20b0000000034000000000000000) :=
(br 66
(k 7 19 0x176284638470b2374598ab2e4df16e2b40fe4f85295a1a62886f8ea0d64884c92a30cd10df18e374d90b7162364698bb3042e4618dd3141762e4df1823643582d8b9254698891a26a8608a71863142b4b70c11a6478d91aa7081b25b962244364991762ac4485d92a284528b90df1722ec7095a354d7)
cert_39_66)

set_option maxHeartbeats 8000000 in
private theorem cert_39_68 : ClosedState 38 238 (0x20000000000000000004000000000, 0x800000000000000000007c20b0000000014000000000000000) :=
(br 65
(k 7 17 0x1a2284c11b21b25b86c97a1b22b45e8d50f64786a8d916e3449713e0d92dc6188f3141a2578c30fe274568bd18a4984889f176364628e131c1c26385b9b22c48701e4d92dc6a9ae3742f4618a90b515648835cbd1a2288dd0bd1563748705d9aa3746c8d11d43648f0b51862a46e8fe25c6385e95a6f86c8df0f631c37c6c8dd2442dc629822ecbf)
cert_39_67)

set_option maxHeartbeats 8000000 in
private theorem cert_39_69 : ClosedState 38 238 (0x20000000000000000004000000000, 0x800000000000000000007c20b0000000004000000000000000) :=
(br 64
(k 7 16 0x30c559be35c37c528c3166688e10ad0df344548e12641be6896e23c3846997e1a230c5b8b10f234c274951be60831cc11a237c438bf20c17235c7098e1dc5d8850bb1b4308a93141726f8d31822bc30c688931d4628ad13e0c32ec6291e1be34c6290e2dcd50c51ae344528b113e1ae37c9511213e5b84897e1662dc5f90e6c81943a8851aa6f8d30d3244438c51b22fcdd)
cert_39_68)

set_option maxHeartbeats 8000000 in
private theorem cert_39_70 : ClosedState 38 238 (0x20000000000000000004000000000, 0x800000000000000000007c20b0000000000000000000000000) :=
(br 62
(k 7 19 0xbf2bc509ba35c63827c5885512a2acdf2e42bc508e11be6085b8c71821ec4d8d314a25437c4587b11e2a44a90e384448dd364384528d918231c4385c9ae1ae31c9f2141b226c2d83f2dc6e8b914a2ac25cc30b937c538c72d41061ac4587b1c26c8851866282ac589be30437c6b90616a4a8c51c26885085b9b221c27c6b90a1b45a8d33541825b8304b71422ac911ba1ba2845595216e31cb51aa2e4bd)
cert_39_69)

set_option maxHeartbeats 8000000 in
private theorem cert_39_71 : ClosedState 38 238 (0x20000000000000000004000000000, 0x800000000000000000007c2030000000000000000000000000) :=
(br 103
(k 6 14 0x5e9be31c1826988f1ba30cb11321a631c358b117a4f8368bd1ba5f86f8bf12e3147092a1a637c6186f9521cc4c8b30fe31c5e8bf12e438d7)
cert_39_70)

set_option maxHeartbeats 8000000 in
private theorem cert_39_72 : ClosedState 38 238 (0x20000000000000000004000000000, 0x800000000000000000007c0030000000000000000000000000) :=
(br 109
(k 6 22 0xa125c688b311e2fc368b91221fc4e8ad0c117e6c87098e1c233c3648d172354850ad12231c4e87f19e2ac4d8d11c24182bcc11b23842fc6c92a132528ab22c354870c71c2364a91ae18e3546b8c31b25d8dd)
cert_39_71)

set_option maxHeartbeats 8000000 in
private theorem cert_39_73 : ClosedState 38 238 (0x10000000000100000004000000000, 0x800000000000000000007e0000000000008000000000000000) :=
(br 108
(k 6 16 0x17a438a719e1ec6d88514a35426c6f8ea28429c6b9161ae2ec678a119629c830c117a488478db17629cad0db17637ccd)
(k 8 23 0x15e1a62bc679be2fc2543b8bd0d529c508831b61be5f9521be17a3c8830ea36c24c9513a284578da15e29437cc119e488598871562846f8a515e274548e60a92fc1ec498a713e698ab0df36c579161be29c6a86187307a2343d9a6294ad0679be17e19e4a9aa19e578a509536c4e8538a91b6568c32142f45b8db10a284538b3186648618d31b637cd706f97e33c3a8c918635c6d9720fa35c4e88517a29c35c538d32b4529761562cc2f4730bd16e3682dcbd2442dc6105e29c34c6f9522e42e4bb18665813e5e8cf1b6698b9162324dd05789d12227c3a8a917636c2ec5f8ee176468bd16232c26c5589f19635c9537c2cc578a51ba699a21ba29c29c509522bc2a45e8db1dc5685497e17e30c4d8a11aa3685f8ad13a408368df26429c6a89d10a2645286790636c5692a1ba29c5e976344cd))

set_option maxHeartbeats 8000000 in
private theorem cert_39_74 : ClosedState 38 238 (0x10000000000000000004000000000, 0x800000000000000000007e6040000001368000000000000000) :=
(br 108
(k 7 18 0x608df19e354368cb15a4786a88f17a26c7d06b8de2ac258ad0b319628c4d8fa1423c92a19e3a86b8d50d527c810ad17635c558b906f8d71724e8d317c28c7521c2b45c84a8be1d4508ab2942f433c570ad1966a8510bd37c1863e8d52048d06489f15a4e95214e628438bb14a3545a8a10df2ac37cad0d731499)
(k 8 20 0x628b332c1922fccf1622cc628a324c5e81cc5194a2f41aa398b714228c931a219e2c43d1ae6980ca678c53046988717e2b45e8a704999e2fc5f04f98234c752ec18a608d31e43042ccd30c51662dc518d711e5295e17217c5b8d113624c5d84e8d720434c710c91ae27ca10cf1764c85e8bb1d435caf0b9166569be0b334c618b906193e1d4598a315a508d70df1ae6886f9763141622ec9f264b509319633c5e8498a117a6985189f16e2e43a8cf37c37c698f20d337cd10d31be344618b91665a8658cf314950274bb1ae2d433c5f09f17a2d46b8ea608308a31423444a8bf10e35cd31aa0ca2d42f8d11aa2843a85a92a35cdf0c51761eccb234234598bf0ab1f43546996e19e1966f8d325437c6989f34413a6f8d319e5081d49514e28c6a9721a6354518bd16e5285d8bf14e2dc21cb92b42b42289f1822ac2a8a11a22dc5295e06534c1dcdf2d4a9))

set_option maxHeartbeats 8000000 in
private theorem cert_39_75 : ClosedState 38 238 (0x10000000000000000004000000000, 0x800000000000000000007e4040000001368000000000000000) :=
(br 109
(k 5 10 0x438b714a36412a6f85b18a3c8508c52742dc558a517a34ca904a9be2945b8c528c12a6f8d319e498d7)
cert_39_74)

set_option maxHeartbeats 8000000 in
private theorem cert_39_76 : ClosedState 38 238 (0x10000000000000000004000000000, 0x800000000000000000007e4040000000368000000000000000) :=
(br 72
(k 6 16 0x1a64089b1662fc1665795a1a65085d97a0c51866b8bd1666c85185b88734c5f8ad18a18c6192a18a3645b9962a4364db0b517a14e5983d8b51661f48f0ad2045d9be0df11c5f8c51ae688cf)
cert_39_75)

set_option maxHeartbeats 8000000 in
private theorem cert_39_77 : ClosedState 38 238 (0x10000000000000000004000000000, 0x800000000000000000007e4040000000168000000000000000) :=
(br 69
(k 7 19 0xdf1a61423044f96214234c438b90d32b43549529c354548b12dc2045c8d51d434c5985f8b337c2c8b924c5785f98a1665a817e6098a37c348b517a23c4e89f19634cbb0ad11e3544389d1262844f8b712a29cd70d71822b4508a91662f4ab0df096284488b117a1aa698750bd29c628d71522ec559b20d31566f8a91762b4578b513e35cd10b915e1dc628b715635cdb)
cert_39_76)

set_option maxHeartbeats 8000000 in
private theorem cert_39_78 : ClosedState 38 238 (0x10000000000000000004000000000, 0x800000000000000000007e4040000000128000000000000000) :=
(br 66
(k 7 19 0xa515a2d44e8c91866085d9be18237c590df19224c3b8b118a30c6d1a61a61a64082e4c11a6368df33c2ac508b71a6294304b916a14e5695219e2042c86d14a2d4618a70d71f45488b15a314d90c11563245f86d1721be6c8c50df33c950df1a61ec678a318a6882c46f99e2844085385915634c9513a30c5a8d11523146c84589b1d4d50ad0df1b4628a30b923c2b4518ee294294b71ae6d8cb)
cert_39_77)

set_option maxHeartbeats 8000000 in
private theorem cert_39_79 : ClosedState 38 238 (0x10000000000000000004000000000, 0x800000000000000000007e4040000000108000000000000000) :=
(br 65
(k 6 15 0xbb186354538ab1266b835cc11b25785d9962cc0851e4d933c5b8d106890a24c578a91b22cc6a8bd0bd32c569be0c937c6c8a517a35cdb)
cert_39_78)

set_option maxHeartbeats 8000000 in
private theorem cert_39_80 : ClosedState 38 238 (0x10000000000000000004000000000, 0x800000000000000000007e4000000000108000000000000000) :=
(br 102
(k 8 21 0x6c88515a10a37c568d90cf2a49b0ad1b6528810ad1022a4698db27465837ccf17618c2c8d319620426cad1864c8658a728c33c2a4a71321944d8a52846886d8bb1822dc548790699b62ec8510633c2b41b94221c538c31b25784c8bb18636c328a12d433c318a315e30c6886794e364c50a30e61ec6a8bd1a25f833c5f8c317a1442d8f234c2f8c10699aa304658a32746886c8db29416c408a51b2628b5254304518af0c11a43d86996e36c6f8678650e62bc5387b14218c5e97e4982fcc114a29c4e8db1be33c91)
cert_39_79)

set_option maxHeartbeats 8000000 in
private theorem cert_39_81 : ClosedState 38 238 (0x10000000000000000004000000000, 0x800000000000000000007e0000000000108000000000000000) :=
(br 110
(k 7 19 0x2dc4d8a70b318a274af0a31aa29c608b11ae49836cd327c1ae698cd19e488598b514e2c4568b91923145e8cb1ae438ab0c119a2dc6d84f8ab13c34c5989f16c334910db2a45c9021a629c678b523c34c538b11a22bc669160cb3348306a8d734c3b88719e468568a31ae304458699521a66a8b919634485)
cert_39_80)

set_option maxHeartbeats 8000000 in
private theorem cert_39_82 : ClosedState 38 238 (0x8000000000000000004000000000, 0x800000000000000000007f22a0000005c38000000000000000) :=
(br 66
(k 6 12 0x27c598dd1720c52bc6d05f8c5142618ab15c26c374ab0b6548548ab166498a704d992354588991b2688648a115a1aa588b5156374bb0c90b73445a8cd1b229cd7)
(k 8 21 0x688c91aa156288dd18e1720be508a717635c4d84d8bb17e6a85c9560a728c4d8c537426c618c7172354558bd364870bf0b235c6a8274d11ae3349b0d72ac35cbd0bd15e374bb2240b9224d518a3746b9660dd13a688d516a2fc6286c8a118e314870bf1aa448b30d51123245708719231c5c8b210e324bd09b30c21c579763d85b8d505713e2a4c30c71ba354bb15611235cb31f42dc588dd0dd19a2fc5b9521122b8448772f45383b8c713a3744f8cd1ec688a325c2844d89f09d17a688648bf15e2245a89f1366a86a8d10b6334449520af3545e8c72ec6e86b8579761f4538c710e3346e9562cc9306b8a10c217e35c791121864c8750ee2cc5185d16e5e86a8bd1ae1445b8ae17e1c4538b9164314930498a32f4588b718e2bc2c46b8933543985d0ea2742ac6b8fa26cd10af13629c508bf0d52e43e8c50b931cbb0d50d53441e4990d514e3a9ba3348b))

set_option maxHeartbeats 8000000 in
private theorem cert_39_83 : ClosedState 38 238 (0x8000000000000000004000000000, 0x800000000000000000007f22a0000005c18000000000000000) :=
(br 65
(k 6 14 0x35c6a85485315a35cc918631c3242d8c7264344c511615635c618ad16a3146e9760f62a45597a2cc3146b8bd1563442ac6e916354d9)
cert_39_82)

set_option maxHeartbeats 8000000 in
private theorem cert_39_84 : ClosedState 38 238 (0x8000000000000000004000000000, 0x800000000000000000007f22a0000001c18000000000000000) :=
(br 74
(k 7 18 0x1863346c89909b2ac5c86394e1763644f88315615e284419a224c344a719a17e449aa1a22845b8c514e31c750c30b9144344d50d12842e4c51061aa4c82b4bf1a2354539622ec5b8b52f40af2ec5a88310a1d4378c517e31c5389913e26cd11b22dcd7)
cert_39_83)

set_option maxHeartbeats 8000000 in
private theorem cert_39_85 : ClosedState 38 238 (0x8000000000000000004000000000, 0x800000000000000000007f22a0000000c18000000000000000) :=
(br 72
(k 6 15 0x1662dc558a712a1ae5e86289715630c4a8b32e44981d4ab13e2d44485a9ae3141d44496e1ecd110a0b31625e8d11861a25c8652fc35c6e8b91861ae49992186324599520539a22e4628dd22cbb)
cert_39_84)

set_option maxHeartbeats 8000000 in
private theorem cert_39_86 : ClosedState 38 238 (0x8000000000000000004000000000, 0x800000000000000000007f22a0000000418000000000000000) :=
(br 71
(k 7 20 0x114c530c4d8a31922a44f85884e8a10b224425c9916a618891aa2ecbd0c913e2246a9262ac5983d8b5156354599061163543e8c30f62ccc70d50ca24c4a8b329c324488a712a26c559ae17e35cd90d714e3544d8ab1262ccdd)
cert_39_85)

set_option maxHeartbeats 8000000 in
private theorem cert_39_87 : ClosedState 38 238 (0x8000000000000000004000000000, 0x800000000000000000007f22a0000000018000000000000000) :=
(br 70
(k 6 17 0x5e8a9176374508b316a05f97a618dd1665c8af06e97624c4d89d12e20c5e8950ea224598a93546b82c4dd0b62546b83c8d51ba448650dd1ec4882c48b2e45f89d3440f65e85387510a588951a22a464864906354d9)
cert_39_86)

set_option maxHeartbeats 8000000 in
private theorem cert_39_88 : ClosedState 38 238 (0x8000000000000000004000000000, 0x800000000000000000007f22a0000000008000000000000000) :=
(br 64
(k 7 19 0xd73246c8bd1122dc35c8d05d98a548b112e10612c5787b1622ecc30c32b4558458ad14620c3247509b1aa4c8629622f42bcab0c91f435c5e91a6885d8a31923445586495a5c8324618c51ae3649d1161aa35c648f21b2438648a918a4c86491e1b22b4649726e8374c51ae1ba648970d914e324b90bd08220c4c86d0fa3146b9a2214549220bd3146b96609b1422a44a8771323744187b1aa324498c71e4cd)
cert_39_87)

set_option maxHeartbeats 8000000 in
private theorem cert_39_89 : ClosedState 38 238 (0x8000000000000000004000000000, 0x800000000000000000007f2280000000008000000000000000) :=
(br 101
(k 8 22 0x58887274508368650de5e86b8b918a3646190231c418508dd15620c538d716a3243b8c723c2ac5088f1462e4668c92a430cbf05e8b9344588870ca1564d8bf0b11562e4c31ae4a8638d71b209d2f46895626c4086c8b12542f4a922423c3e8870cd15c41866946284648d706689d3646494e192548c327c35c638b91ba5d828c618bf0ea31430c8f19a5e8d914e3743b8558a71462e4668772042aca91764885c84e9a23746c8810ee1624a8a90dd27c638d7176468628668dd1ec3b8d70ca1ae4488d06694e4f9660b314e2a4bd04497a558a313e3346892e17a0c52c45f8f625c6b8b31120472f4218571023142c9722ec29c3a8811866e8c713e3348b)
cert_39_88)

set_option maxHeartbeats 8000000 in
private theorem cert_39_90 : ClosedState 38 238 (0x8000000000000000004000000000, 0x800000000000000000007f2200000000008000000000000000) :=
(br 103
(k 7 17 0x2bc3d8b91a22ac618558bd1aa314598cd28c1926e8d515e146408c51863a818a298373246a8cd1562cc61936136374bb0b9186438688b915e2cc6c8cd1864f8648d91862e44f8bb23c2cc5589b17a21c618b917627ccb0dd11e26c538c51a228c970b918a0ea6587b1122dc95)
cert_39_89)

set_option maxHeartbeats 8000000 in
private theorem cert_39 : ClosedState 38 238 (0x4000000000, 0x80000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
cert_39_4
(br 112
(k 8 27 0xb915a2d45e9823643043b8b710e20c3647315e2d4430d91ec688db19a16a488658c31b61723645d8871565786d2040912ecc115e2dc5c8db294116304369b23a4b30c10af2944a8b717e1b25995219a498458c115a2ec5387916a1c4508af1722c45b8c31b63a48f0cb12a29c628628a61b232c570529823b86c8f624c5f8c31a236c668c91fc3644389b12a184628a115224c4c8db33c18a28cc10cf1e45a8628d92bc748b11662fc618db1a24683c874952304334b71b644826c2b8ab3042bc7b1a22fc6d86d8b72944786689514a3446d91233c19e5d9b232c850a315e3a4598c51226e8d7)
(br 108
cert_39_9
(br 104
(k 8 21 0xc5176608a517220429c6b8c31962ec628e61323a4658a717630c850c115639c5f8db1fc1b62ecc119a458e31aa24c6e85d8cd1323746b8ad18238cc70a51721b6608dd0851ce2245c8e331c538538c70ee5d85d98a488628cd10a2345f8bb14e32c2ac4989931c568d528c3045b8608d62b4748d50dd18e3549918a16e508b12a41ae39ccd18e18c558c507e072244719060d2224498c51945c85586693e36c6289328c1ac428c51ec5f8d50cd10238c6a9421822844a89f1ae3346d9322ec2646a94e578c9)
(br 102
(k 8 30 0x931ce2bc5b8df2a4588b50ca1a636c7110a13624c698f21cc2bc698c10c11a65886090a10a2c49f2042c4418870ea3d85988512634ca505b8e71724d85c9262d46b8773246184b8b329c304bb0a5176204bf0570e639c5a8c90c51ce2e4c10f22a4619220b912e6f8628a53045f8c32841dc2f45a8b11726f8e70599be304850e20ee294538f612627c6d8b328c618608db1522c42c87d14e1cc3d8a52dc284bf2242bc1c4508bb24c6985f94a13e438b71921dc294488a110e3243b8f61022a45b87b2245e9d211236c3b8c308312e36ca10b31b6438578a9182528a716239cd50670e92bc488e71862ecc70b91222c4608bb10631c304738c71ec3a4a51aa4c82dcb30db2e46a8e90a71862fca106f17e34c4d94a1aa2e44c8bf05f13636c892041a6508890d236c3b8b70aa2042dc911ec1ecc70d339c31cb518a14a28c639764a8e3)
(br 100
(k 7 26 0x7d18a29c248791726f8d31ce578cf1c619e38c3995213e1ec578b9112284418c31b434c5896a14220c5a9320b626c508af0d61a62b4718f6428738678e616c6a88315e37cc10479be304bb12a3a40952b4609a63a4b30578e9304ab0d315e2d4559ae1be1be4286b0b70e63d8990b51ce608ab1d218237cbb19e488488e71d22acdd)
(br 106
(k 7 21 0xa115e26c548810fa1b63c8b10a11620a130c6d8f21d436c8109f162549be3a4678dd18e2b41be31c8b1821be31c790932a43045c95e4c8638a10db37c6291a05c9be31c670df18e3c86918233c89099142304718db162428cb05489b1622fc6d86f10a224629be4a8e7)
cert_39_18)))))))
(br 117
(br 113
cert_39_19
(br 112
cert_39_20
(br 105
(k 8 28 0x748c516e22436c9902fc6b0be5e8771122345b8991b65183746d8c528c5b8c12cc146628e717e5381ce2fcbd1b6518e916e31c790a735431c62825c7f1aa3146397a2645f8891a256836ca3182314314ad1aa4d82dca70b7354354bd06397a568db0db1825985b8a72fc9506d8fe1d45c8a91863444489318a5085f8468bf15a2845c89b2942d8bd0bf14e3c8b31b6588618d51ce2945b8dd1b61623547d0d50de2dc9515a1b65f90a18e3045c8e71662c4538e932c126588b31ce22c638c535c18a578ad1863a4588748e729c2c4528a72fc598374db1622fc5393217a39ccb0c535c5b9220d5172638a90db24c31ca71ae478344771b61b63789b0e61b626c7b0db23c5b8b11966482fce91461fc508c314a2dc4787d08f0fa2bcd519636c738478db15e648638db374870539d236c5f89b17a1ec36c4d8bf2143887918a13629c5f9461522fc8f10e39ccf)
(br 101
cert_39_22
(br 100
(k 8 28 0x34414626c5f22436c558e71d215c6889b1d42cc368ab14635c6387d24c1a22645186f1061d43e8a52bc478871ae31c6b13a2c431c2fc3a8c71aa39c2e8e92bc6b86b9562c4518b30fa304810ab11e15e408871ae628248751562d46395217e31c528e92ec2ec5f8c72f418a5188711e37c588629022fc37cbb0bf2f4638688b31ae4486b9562a4910bf3342745286b19a39c388d71262d4558a31362c437cbd18a5c85f8c715a3346b86396a1ae31c6f0bf1f4438d50d50de31ca918a4a86b8c51ce6c84985988f17e408ad16a37c738770ad31c2cc990c71ac3149518215a5496e1a237c39c8913a2bc588748d11be31c8112a18e5e8689760572bc5d8bd36c31c5d9523648d)
(br 106
cert_39_23
(br 102
(k 8 19 0x1ce2f433c6d946146284568bd1b64086b8b514a2646d8bd1dc688e91ba15a30c6d8bd1763f8528ad14228c3d83186d0ee3f88117a26cbf0c515a1e44c8711862047487f176344970b10d726c748db17a16235c7d0cf0aa5a8dd1864986d86d8fe39c6e8bf18617e688e90bf14a2b4589024483c8891d22fc618631321a418a428d90d2224748bf2043147492625c738dd2dc28c6b94e1ce304568db18a2dc29c5b94a1a25f8b92541ba5286f17a2c4558d70d726c4485b8d724c2245889121c34437946284344970c11f41d23396a17e4a85b8d129cb3)
(br 60
(k 8 24 0x29ccf17630c304e715a1622e4df05f1424e8608314a3182678a913a1a26f91a16233c6889d2fc37c678b918a4a8678ad1ce1dc558a7186284890569a22e4344750ad2346289519e4885389518a7482ec4e8af0c22ac5698a1bc4c8db1722543a48d0c115a458df35c35c4586298636c8708b0be1ac4d8bb182314688950d12fc26c5f9ce1626b8fa18a2ac688cf1ce6c8748d91ae29cb30b30df304448991862fc748a914e2b42b4628d70ae29c449b25b86886894e15e30c6892e21c5b8c118a1dc6c83b8a70c23446d83b88325c810db16e1625f8a32cc314458b91be2646d8c11523448d37439c5d8cf0e71ec438678b10ca1a23a8e71765382c45089933c6c9060e933c6b0cf1a2164748ad1762ac770811b22b45186f92a1c43d97e17e33c911ba1b25986f9825e8c7)
(br 61
(k 7 21 0x1065e88d1d216223c4d83909629c3189318614e30c609d22eccf0cf09919e5389b0d620c578c7344528ad0ad17a1c43f8d113633c2948d13a37c5886792a21c4286892e6d8528609b624c368b10b122c36cd137418e2485f15a30436c8b1421826786d8cf23c33cc32fc3a45689b146264374bb1a233c6d9b20db2646f82f91a2b44a8a517e22c6382aca3344234528bf0861cc499220bf344c139c37c678bf1b6364b7)
cert_39_33)))))))))
(br 116
(br 110
(k 8 25 0x23c608ab0e52442dc599420b52445f8b711a4f83946c91a2444f8b528c08232c8d15a2442d49f0da3f8728d91ae0ee2c47d27427c608bf1ca2cc5b90238418a658a11b26685989f1b229caf0cd0cd1f4618a733c2fc5b8ab15e2f4598c326416a728cd0cd27c4e84e8ee2f45982a8e113e1fc5594635c2d46b9b230c8309113a2043f8a113217e28c830bf234568ab2a4284588b91822f42fca30bd1823f891152102678a51ae498588658b11826c8931522dc728b919a458324e519a0d21d4468791dc4f88b15a2fc658d71b243817a5b88b3946c8d70b116a518498af334334b30d717e6092e0cb16a23cd9152394678658b521c4c8538a915e2fc728cf25c3944e897182408b71c217e6691219a31424c4697e35c6c8c30e522416ccf1963848507d17a3245988b1ae6d8d5)
(br 109
(k 8 19 0x18e3043247f1462fc3148d16e384162498a115e384d30c517e2c4518e11a633c910c71c618e568568c5244529521222fc5d8a51ae3846391216233c5f8ad14a2dc2bca925c2243b8b9142264678c91c62ec528d516635c870a917e27c468b11a61766a86398a18e6486787f2547085191213e25c5d95a2cc850c51c235ccb0b913e21c35497196244d90c712227c4688714238431caf1ae2f41ae4e8972dc364cb22c3145f8a51462dc18a529b21ae2441e91638483)
(br 108
cert_39_36
(br 76
(k 8 26 0x618a112a38417e3c85f13e354718c709313a1ec7190e284cd0a91ce25c3c8ab0ca30c718a71aa24c508d112a5d831c488a913a39c0d2b438c708a513a04f31c669961766a96a0bf1aa6396619a1963349d0aa19a6a88d18a29c528ab1c25c8b104e8791ce2dc5a89317238ccd2f43345d8c314a2745e87f1522c4688e319667831c5a8ce18e3c85b93a19a33c910c31c25d8d1196648668950ee1fc678a914e19e29c5d9922ac5b8e1162578d70d513e1fc3886b1423145f86a94e1dc1eccb0bb14a3343b9121962fc970bf0ee29c2a97235c25c5c9622dcd3)
(br 75
(k 8 22 0x1ae0d531c608951462f45896a29c29ce517e0e716a3e8bd1621c64f8bf1ca618528a717e2b45e8e51fc1ce639520bf14a1f4a91c62d4cd07d1862f4638e719a1ac5d8810e22242a48f17235c5399e1ca0b5394d51521c62d4cd0e314e678d72bc2943f8bf0d727c31cad0c717e304a90c311633cb10ad1762a4af1ca6982fc5589d3945485e8c32d42a44f8370de2d4cd0c72e46b8549a66582ac6a98e2bc728cd2cc38c528750e52fc498b3162162698af0bf1622bc7199e0bf32c6797a5b8d1)
(br 107
(k 7 22 0xe70d1214508698c728c1624f8d11f4578588c71a24a8638c31923f8bd06998e2bc930c71a63441cc7515e0c72cc698fe1a6498c3244528698e718627c5e8d114a538408d50961aa388619422945891e15a558688609a6284618bd156448448a70ea2dc528930c72cc2dc9d17a2ac8b0509a2224408951922f43244e8ab0ea2046a89312a638b720c34c538a51922f4cb06998e2245b8c30fe29c870539722b4e30578e628ccf)
(br 105
(k 8 26 0x18a354538811822bc568a919a17e7081d4629aa3846392a19e3845f94218e18e344a71aa1a27091a0c52fc538c31ce33c7f0c512a3447386a8cf28c5790a0bb2fc31c6794e28c9f0bf18a304568951522e4408e715e33c910d51c22bc3f8bf0a723429c8512227c688ee12617c5a8ad14230c398950cf27c689621a231cb703c8a51761f4a71ce13c3787f13e2c45b8d119a3848b0bf0ee2bc4f8a316a29c3c86106b204348204d514a4a8a10bf3843141c8690d63848d0c72dc33c5c8bf2c48707b19e3545386b13e2d43883f8b638427c679762dc284529160e729c679221761dc3f8e12bc1b4678d514a22c2d9524785a8e10aa1aa294690cf152468d10cd1aa39c810af16a1bc6a92a0e11aa538c70f622c2f89f19a294ad1821aa5891214a2fc668d105d94a39c9f0812246285f962658e5)
(br 103
(k 7 21 0xc114a2cc5c87290e354408728731ce688bb0a51ca2fc5e98618621c518b31422e4418e21862bc738c91fc3045c8a114a498344bf18631c578c91722f4738fa3342946a8af08d24c5e8811c65483d94e0fa30cb10cd15e38c448a717e192508d114a5b8728bb14e1f4618e317a39c8f0618c9394cb)
(br 101
(k 8 22 0xab1762d45f85e86d0f63f8538c70738c73344e8e119230c5e9564a831c6723c17e4e8bb14e1d46284f11e4084e85f1422f4708c30cd18e5a90618e39c4786f0fe38c538bb1863845f90e13a3143946d0f61fc2f8bb1c631c38c4e8a5192559220871862445a86511e20ce518e045394810bd254152729563848905b8ab10e1fce507393a38c4a8551ca1bc538a117e638e12342d42d49d11a1bc19c8f0c719a2d8638e51e431c5a8fe598639720bd0ea2945099a31c5c8e127c0ea1ec4387117a5a8c30de1865087907296a30c508bd2344f8a90e52cc5c8e119a458b1)
cert_39_44)))))))))
(br 115
(br 106
(k 7 27 0x2cc3187310624c4d8bb15614c3a87d1b61762ac990ab13220c498db2542f45c92e2042cc5589f1265483a87110222c6d91a374df0628970be1ac418d70ee1f45e8952ec5b8ab1be374c119232c17a5c8af1522945b8b31962b4648548b329c4588509b0fa37c4988f196438cf34c2e42f49513e2ac568b11162dc6785c8d31b62ac6590a156608c91ae448698951ae1e46f8ab0d32642aca915a2246499a17e2acd1)
(br 105
(k 8 27 0x608638c91c64f8cb0bd1963244994a30c4089b0e32bc1c66088115e3242ec5e9721262bc650bd1c65293209932c718af1265484995a1363243589912635ca30bb0d72f44d89317234497077126324138631a2294368af0af12e294810c1254568498a32a4910e30a61ac5c8a312e5385688114e2bc4f87b13632c4c8e32cc2f41fc4495a24c2b448861254518b90e32cc3245a93e35c538a923c32427ce31362cc568a70a720438c5386b1465286095230c6590a0a32f428c9b13e16e4786d0d1214649b60f62ec4d8cb19a29c4989f1b66f81cc6396e30c5d8931b615a408a70d114e5285a93e2142b4a91be32c718cd22c2d45e8d114a224718b911e1a22f44885f15e2945c8ad18e3d85b9b60b72cc3888f1b62e45690a37c36c99176468598c918e14e2944f9961b6294548c92644b8c31be1c6668d721c37c528b51c6678e5)
(br 104
(k 8 25 0x27c5c8bf18e658408a52dc608528599021dc338bf17a14a2f45f8f6304204608fa384a315610a28c5f8c50922bc5594e146548334608ab28c3188509d2a4648fe1ca334588810cb1664e8c50a33045f90606397e608a315626c708b11664982485f19a2dc394668ea3045e8e10830ba2c4ab19e448328dd15e15e314588891723745e99a324678e126431c588af12629c5b8668a91c226c750b914a4c8bd08513a3345c8a717a3d85b9564a8608e11662645e8cd0751662fc3f96e0c6314a70a7166558cf244156669ae0b71967291a0b10a62045f8692cc608608a910a15c750c72ac2d45b8a535c5e8e119a458db)
(br 103
(k 7 24 0x1be38437c648e12541c26f8cb2642bc750e11f41964c8e118a324638e21964285e8c919a3c86594e28c1964c87518e2bc518a725c334648bd18618632c492046b8e307119a27c498bb17a35c7196a0e137c518c51c6468718e12ac32ce51621ca324538bf14638c638d71c24786394a1462945a8a71ae394558c31c62c489)
(br 102
(k 7 21 0x13e35c5e8558cb17627c418dd1865882acc50fe1b45d8bd1361ec568dd1864c85e9461be32c6194e16a37c538e517a5c8538730b110e1d4c304f996558c717a2e4518dd2a40d22e4e513235c518bb0b92f46e8c70e52a4910a715224c3b8a30c127c2c8d710231c7291217a29c5c8c715a1444c9921822dc618831262ac548a70a926430c639924a8e3)
(br 100
(k 7 19 0x5988f394638394a31c630c708cb1ac394af1621ca224618e30f224c1d84b1622a4569020cb3947b13618e1cc5b8dd1c2394658bf13e16e2245a94660811e729962dc4085794616e2fcc124431c728cb0c30e66083a8b318e3685f92215a19c2789117e548a70e52c4718bd2546d899)
(br 61
(k 7 16 0x728df16a374718c71b610a25c518b31be18c5786f9c238c810c507295a37cdb16e1cc1ba3387d1c23145f8a532c559222641c230c519be5c86f8c71ba3944c9761c618e568638f216e3a8bf15e27c518ab1761763945585d94a6282f4e11562ec4a9220bf38cb91ba37cc1)
(br 62
(k 8 19 0x5d9be37430c629c20c537c990e516a18a2dc910f21c22ec2f89d16e21c4f9123744c99616a28c578bb0951ba2444b8ea264374a90dd274384891561ca6285299637cc106f92a2bc4d8a71ba2cc5e89f18a588708c30e111224c558a330432cc515e1ba4c8b30e137c18a608e11be254729222c4810970fe26c5789d11e1c4588bb1ba162274cb0c51ca3c86f8c71764482a4c51ba31c5d8bd2443946290a6d85b8c30ea2c45784f8871c2638db1ba718d7)
cert_39_52))))))))
(br 114
(br 104
(k 8 24 0x30c6f8cf0f62ec5086193a0b93245289f1aa5186b8e10f63247f0a519a2d4618b926c2946a94e14e3846a9520bb0a6428299061a4568a71ae1ae408672c46e8648d713e33cb30af13e2a45a8a1146354b70af1522e45686b0569aa6b87513630c608b31621865b8a70b1374930e11ae1c26a85094a1aa6484d8b72c4304b525418e294c31c21ec6e8c90e137c2ccb719e4886a85914637c5c8b308314629c599622a45b8c30b7136294dd19a45828c328c333c33c518bb15c648df1c216e2ecd50a50ee3846f8d5144294678e61aa14a508772044e842966166214608ad0ee294649ba17635c6f92a4685c83a8b11ae6f8a71823546e86a8c7172374418b322c0b137caf16627ce105d9ae384950c119e4884986f14e2ec3e8e11ba468cd22416e4d8951463546486a8fa19a4084d8c31824688932c1863f8cf16e2844685b90619e4887b0b722c51889172374d9)
(br 103
(k 7 22 0x32c4285b8c10d71665196218a1f4c90b71866c8274cb1822344a8b71b6374b50c516e2cc6e8d91ae2d43091e1924386c9aa13a6f8398d714a2ec518d906088a3e8df19230c5790218637c5a93e0589366d8bb182364648649962946a86c97e508658c111a2cc5b8a310a23c6e8b110e2941d4248b11663749b19a182314648cd1ba21ca113e2d46a8af2a416e5f8dd1662a46a8c31ae4986d8bf0fa24c388a31523746f86f96630c89)
(br 102
(k 8 24 0x32c3846d9422f436c508dd1662c4870791ba314548b31863047d1ae0f6374598a51fc152658c31c21622a461982182599361b62dc618508c632c598b11024282dc3f85914e4187315614e598c51864b82cc528db18e658771ae1cc508b10a1384384bf0a11b65e8628771c2348598a50e22b4a91ba488598619822f49f0c513631c5f8d72e418229ce11ba284568598e11a4304770ea1c25f8b918e35c930d532417e384c30c31c2348d50c11aa548b91261b6598619924a8538d50af1b6708d70fe448e3)
(br 101
(k 8 22 0x558d71aa2b45f85e8a317e408d90ab0a135421cc72345a8508d91ae36c750c516a3647d055869284618518c32b4a503987f1be4d8a317e2f4144c314a4e8468b517a2ec5185593637c3e8bf18a6083f8df17e2d4628b718215a6192a0c31b65686193a14e2745d0a72345e8bb1be1b62ac608fa31c790c10e31864d8a716e2745a8d517e0ee529521b635c528c115238c5f91e0a51be28c3994236c718bf0459b22f46d9861865486198212e2fc6b8db1f48903b8c10ce25c6f98612e36c4d8672ac2b46f91a2a4538468511c626cb708d1f44784d8971822044797a11a274548a711e52830c452fc2fcc7244314618ab030c2b21c3b88d2745f87b1be1e430c5f8bb14637c8902b0f24a8438a50e22248f04518a4899215a22c5389d14a2a46c8c912a2dcb3)
(br 100
(k 7 23 0x7505c88728c4f8ab1aa20c5d942364718dd0bb17e38cc504e9be354558e318a17638c791823647d0d918a29c7186b1565482845388f37c358d51522ac638d92bc304c305f8a737c910d915e27c5d8bd1825a82eca10ea2ac718b916a1c637c9106f9423e8af0d531c5486f9864982fc5d8e10731c2448af24c6188f0e30b66e8c523459830cc113a2ec5c8d50e1186468b51b231495)
(br 106
(k 8 24 0x4d8b11be5c8db1061b64b8ab13a20416a37c6d9261363d87090220ca10d71c22dcad0709260bf3846d9424587194e0a124c348bd16a17a35ce309b1b638c6b8bd1763c82fc931422f4b91f4284558c717e20c538b715a5785589314e2b42b4b715e5482f46d8b926c26c830e222c3787b1c623c568a91c26c85f8c10a12d4708a91b231ca508b1522d471835c93142558a718e14e2fc318d91b63e85f8c7294890e31b620c2a4558db1c65b85595e364870708d72e46d83849313e284bf16e1762c85b8e12042dc6f9821be384791121c6548d925437c5d8791021ae448a914a2bc638e11b24685089b02b8e10743e8b231c2e4638db1824484986f13e36c2188912427c588bb1e45485c9c616212c4e89f0f236c608a11c62a49506b97220c508c717e578608791523848d1b221c85)
cert_39_61))))))
(br 113
(br 101
(k 8 23 0x9b1563c81e48714227c3f9a60fa3145e87f2a46085e8b71b63144198e18a31c5f8dd2ec2fc5e8a9176314608698a51422ecc716e4c85d8831523043c87f17e36c6892e33c1a23e88318e2ec5f8cf18626c6c8a917a17e3748d37c1ba2fc618b90ee194df1a63644b8b70229a6528bb18e3046d84c8532b4679220bd18a1145f86f14e30c648ce18a608c71a64783f8bb18e2e43749112e2a46d8ad14a3546186e8d534c890c117e2446786c9be3445b92a1be3046c8d30ee25c538a50bb3141be31452972224c70a718a1e44189b14a568699aa36c29c528d33748b)
(br 100
(k 7 23 0x9b2744a8db0da2ec628a50e235cd90b731c1aa6c8c70fa2dc8d0b70fa4285b9a233c31c2f45b87d0e64e85518a33c6d8672d430c638ad1422944d8d5176608dd0b718e2746d8cf18a3742289b18619e23cb50d91f431cbd15618e5286c94e548304618a731c5c8d51ae498508850f61aa3049b17627c2846b91e2e4d30b517a224688a10fa1d44385b1ae34c5285e8c31c45c8ab0ab36430cbf19e37491)
cert_39_72))
(br 112
(br 63
(k 8 20 0x8b254578851ba2b4598750dd2dc528679220a712a2fcad1ae3046786b91a16628c4a8d1182529a60a71862ac4395a35c3e85694a374bb06b98241833c5c87916e1b42fc950b618c418b31ba6098a1825a85189b19e22432c9d1a618a3445494a14a29ca106790a2846592a17e1525b8bb24c2045d8cf1523446d9221ba5a99a1762b46586599a34c678679666c8598a70ee26c468d10b32b42a4bb17e09534c730792d46b88f09510a2d4679726f8c9)
(br 68
cert_39_73
cert_39_81))
(br 111
(br 63
(k 7 22 0x3346b8891323643b8ad17e1963146c8cd14435c5f8990ee2b4448e21322b43189324432ca90d718e5d85c8c71ae32c4d8d913e1ec6698614e28c548d316632cdd0bd1763145096a1ba3345e8bb146284ab0d71ba2a4618bf1565b84d8b91662345d8cb33c0ea6589916e29c2ac5b9ba34c398d718e1ba2b45187312234c4d90233c5f9a218a2fc5d8991a233c638b71561965088d0750fa224509666d8c9)
(br 109
(k 8 24 0x3445484d91213a2cc8105b93630c3a8c91663544f85b284324578791862847d19e19e2c4598d51a24c8638d52ec3143b8750fa32c136508cb204668d517633c870790d526c348af2ac2cc3686515e344548cd0d5162284570b115e3243d8d5204678c717632c850890fa354334b30ee10a25cad1a21a25f92613a264508c31b234425c699022ac314cb1522ec679221922ec698bf16632c4d87515e2743e85f8af1662ac4e9261921f4578ab2a42fcd90c933c8f0c51363246189f19e3645b8a30d52ac5d9061aa2ac478a918e0d530c6993215e588a119e4a84c8d517623c518af15618a354a11963348b0811422b44b85f8ad364344cb19e3548d)
(br 105
(k 8 22 0x5c89b15a35c5b8c319e2f410e204b114e33c9706a8cf2e47d1ba3443249f0810bd25c5689f1a23745b8b314e508628bb1a23744f8b7192204314ad14e1ba3e8cf2443746784b8d72f4568d52242fc6a8d716626c2c46a9121a24886a94e33c6590a1122c46188b1021125d86497a4c85e8cd18a3744d8bf1aa29c4f8cf24c1ba6885b97a33c2f467972264438679922bc324d52340b12bc5e9aa204668931422b4688a70629621d4568811423445392e2244f8d716e4a85989112a27c648cb0cf29c5f86e92635c8f)
cert_39_90)))
(k 0 0 0x0)))))))))

end Case38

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


theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro p hlo hhi r hrp h3 h16 hx
  have hp : p = 36 ∨ p = 37 ∨ p = 38 ∨ p = 39 := by omega
  rcases hp with rfl | rfl | rfl | rfl
  · exact solve_one 35 (by decide) (by simpa [Nat.shiftLeft_eq] using Case35.cert_36) r hrp h3 h16 hx
  · exact solve_one 36 (by decide) (by simpa [Nat.shiftLeft_eq] using Case36.cert_37) r hrp h3 h16 hx
  · exact solve_one 37 (by decide) (by simpa [Nat.shiftLeft_eq] using Case37.cert_38) r hrp h3 h16 hx
  · exact solve_one 38 (by decide) (by simpa [Nat.shiftLeft_eq] using Case38.cert_39) r hrp h3 h16 hx

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1.result
