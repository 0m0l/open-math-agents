import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Proof of Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H3.R1.H4.R1.H4
-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4

def F0 (P0 : Nat) : Nat :=
  match P0 with
  | 47 => 0x3fffffffffffbfffffffffffffffffffffffffffffffffff7fffffffffff
  | 48 => 0x3fffffffffffdffffffffffffffffffffffffffffffffffeffffffffffff
  | 49 => 0x3fffffffffffeffffffffffffffffffffffffffffffffffdffffffffffff
  | 50 => 0x3ffffffffffff7fffffffffffffffffffffffffffffffffbffffffffffff
  | 51 => 0x3ffffffffffffbfffffffffffffffffffffffffffffffff7ffffffffffff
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
  · have hall : ∀ y : Fin 238, (0x3fffffffffffbfffffffffffffffffffffffffffffffffff7fffffffffff : Nat).testBit y.val = true → y.val ≠ 47 ∧ y.val ≠ 190 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · have hall : ∀ y : Fin 238, (0x3fffffffffffdffffffffffffffffffffffffffffffffffeffffffffffff : Nat).testBit y.val = true → y.val ≠ 48 ∧ y.val ≠ 189 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · have hall : ∀ y : Fin 238, (0x3fffffffffffeffffffffffffffffffffffffffffffffffdffffffffffff : Nat).testBit y.val = true → y.val ≠ 49 ∧ y.val ≠ 188 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · have hall : ∀ y : Fin 238, (0x3ffffffffffff7fffffffffffffffffffffffffffffffffbffffffffffff : Nat).testBit y.val = true → y.val ≠ 50 ∧ y.val ≠ 187 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · have hall : ∀ y : Fin 238, (0x3ffffffffffffbfffffffffffffffffffffffffffffffff7ffffffffffff : Nat).testBit y.val = true → y.val ≠ 51 ∧ y.val ≠ 186 := by decide +kernel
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




namespace Case47
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 47 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 47 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 47 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 47 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 47 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem cert_48_0 : ClosedState 47 238 (0x400000000000000000800000000000, 0x400000000000000000051291200000000000000000000000) :=
(br 102
(k 7 17 0x518d715217a2bcdb06d9463a4910af17e15e2fca318a2f43189127c36c8306f8d728cb106d95e2147b0af1b635c448b1172498e70db17a0973a45c95e31c36c548df18e4786f96239c9b09b17a37c588e717e344c307490236c3a4af10a2445e82bce91b64f869186598e3)
(k 8 22 0x1961b6578911ae0db2846b8b514a38c8f15a1c61bc488ad1ae4b86d8d51c625c488d7132438658d715e30c549061722fc658c50bf1e44c88312235c5285c95e4585f8c314223c5e8c519635c4185a8bf21c9306d96a196588ad26c32c6d8c30b52e44b8d528c20c5a8bd0ea35c488db04b12236c619621c6294619361722c46d942558618bd1ae15a5089111a2e435ca3136598618db12e224488af14a2ac6b8bd18a5b8e937c32c6a87d1c62dc5e8a512a0991c62f45b9961ac528ab21c6e8c302fcb912a3546e93230c558a522c4d8718e9204738738e916e294598951ba488618e71aa548418618ab0e223c348b71122d4df0b5122748d514a2a4b10851961d43e85c92a1cc3a48114a1d24888b1ba6b98e17e2e45489b0cb21c488244ab28c12c5c859122458e311e35cd1))

set_option maxHeartbeats 8000000 in
private theorem cert_48_1 : ClosedState 47 238 (0x400000000000000000800000000000, 0x400000000000000000051091200000000000000000000000) :=
(br 105
(k 8 19 0x6d8bd06295628c7489f1b6448658e317e334748fa17a204558e71d21565a8871c6488314e91c62cc6f8791ce4687489317a39c3a4892942fc3d8871563a4468b31ce5086f8cd30c6e8488db0f62cc719520fe1ec4189f18a25c5e8cb0618810f6509162cc518749360f6204528d71d24885e8c30ea2cc628911ae5495a0cb1d238c9311a22c0fa5592220c5f89b1b625c5685e89b16a3349f07d10e1a4a50bd19630c559422a4b10bd186374548e31ce294c7)
cert_48_0)

set_option maxHeartbeats 8000000 in
private theorem cert_48_2 : ClosedState 47 238 (0x400000000000000000800000000000, 0x400000000000000000051091000000000000000000000000) :=
(br 93
(k 7 21 0x5085089b1ce5286193a1d232c910df1d24a8750db26437c658cd1d23d835ca51362747387d1861964b9261964f8af0e92cc548ab0638d72c4b707493a38c6d87919637ca306994224c6184910a35c3d85096606c6588f1c62d44b8a32b423c618ab142688dd)
cert_48_1)

set_option maxHeartbeats 8000000 in
private theorem cert_48_3 : ClosedState 47 238 (0x400000000000000000800000000000, 0x400000000000000000051090000000000000000000000000) :=
(br 96
(k 8 26 0xe71b61a6628d51d2558e30ab18e354718a5106274588e925c244749a21962ac748d122c162738d30c721c4e91e334344738c718a3547487199a578688cd0e91a2578d51c64d8558e91a25d839c669a636c36caf0d12ec25c3683d176658658db2c46a93e0d129434cab1961b632c6891a1962344d8791d24386d9aa1964c8658db2d432c6993a5082d46d89b32c32c6d8e319a2d4af1aa518314d31b61a22244f8c52bc5d89b0af1362eca114654838c468d52bc7389118e2c4518718db314438518b11764d87393e5b8438b11321cc458a91a21e4518e937428c588810f626c5d85d94a27c284e91b63446e95a0d331421cdb15a2646e84b94215a3a49b0a11965585096e1a632c6d93e598df)
cert_48_2)

set_option maxHeartbeats 8000000 in
private theorem cert_48_4 : ClosedState 47 238 (0x400000000000000000800000000000, 0x400000000000000000051080000000000000000000000000) :=
(br 100
(k 8 21 0x6f8e71222d4748cd08f0e638c358c534c4a8991aa0e711e2d4719a624c6a8e919a4d81b43d8e318a698b727c34cab0d31be24c4d8951ce3a466916074912314738d32045b8831821a6558629161822dc738911562d45e87726c34c6093e18a2ac749425786686693639c558e32fc03a578d31162ac719860852b4668b715e10e2dcc11325981d2398f61b4618ab1a638c4b86f8b712e38c770b727c3a4b50b513a498668df264254508d32ccbb06d1ce6e8d1)
cert_48_3)

set_option maxHeartbeats 8000000 in
private theorem cert_48_5 : ClosedState 47 238 (0x400000000000000000800000000000, 0x400000000000000000051000000000000000000000000000) :=
(br 103
(k 7 23 0x1fc3c88f2844d95a3a46e8c51c6698c706995a354748f61aa3a42d48315227c409162ac24c126698b51c434c9b156518db16e15a3a44c8db1ce374bb19610a2ec568e905d9a63146a88715232c3e8b71562645a942608508bb0ee24c4a8b717a648d7)
cert_48_4)

set_option maxHeartbeats 8000000 in
private theorem cert_48_6 : ClosedState 47 238 (0x200000000000000000800000000000, 0x40000000000000000043438f988000000000000000000000) :=
(br 84
(k 5 14 0x2f45a8911b2658bb12a2ac6d836cad26c354658bb122538112738bd126658951b62ec4e8872c4598d7)
(k 8 22 0x24cad11a1bc4e8df11239ccb02b4e726cdb0db23c1ce668df1aa35c449560bd12a2b4df1ae11e35c9d2ec0de224739962d4354648892ac6b8bb27c32c448db1d22544b8d70d71aa5d8c91fc15a6c8891ce2c44a8bd1b60ce274ab0db27c2f4588cd22c36c4a8e7162468fa0ad1ce658658d712a4f86a8e71ae5586f8ad0fa274bb1ec2b45e85e8ab1ae4e8df1b622436c4b8d72c4364648bd12a2b46b9763c84f827c3c8991d26597a2746c8db0e70f22744f8e92ec559420b135c6c8e913e1b6668d528c32c5e89d1ae2ec35cb108217a36c771b2334348748bd1be3f8710ab1d24689f0df26c37c748cd28cb30d51be1aa3646597a1aa5a82f45a9d239c4493616a37c6b87497632c738f619a244448d71b24986a88912a39c498b50cd2cc6b93e17a6d836cbd1963346a94619a2244a87b0b31ae4f8db2c4a7))

set_option maxHeartbeats 8000000 in
private theorem cert_48_7 : ClosedState 47 238 (0x200000000000000000800000000000, 0x40000000000000000043438f188000000000000000000000) :=
(br 95
(k 6 14 0x4f99239c5a86d9361b64b8b319a1be558658db2c4334e90458e916a588db152364738ab28436c738e929c3a4a3)
cert_48_6)

set_option maxHeartbeats 8000000 in
private theorem cert_48_8 : ClosedState 47 238 (0x200000000000000000800000000000, 0x40000000000000000043438e188000000000000000000000) :=
(br 96
(k 6 19 0xb335cb51961ce4c8cd11a2a41ae5891e35455835cb11563a4648d51fc6d8548c919a354930cb1aa4d86b8d51ce32ca109317e354a306f1022745f87f0f219a588a31aa2cc4c8ab1d2538df)
cert_48_7)

set_option maxHeartbeats 8000000 in
private theorem cert_48_9 : ClosedState 47 238 (0x200000000000000000800000000000, 0x40000000000000000043438e180000000000000000000000) :=
(br 87
(k 6 18 0x18235cdb1aa2ec4484093627435c648d51fc2fc5d88913a3b8cb06089536c6a8cb22c1826d8a31aa4985d89d1ae4f8b30df17e32c6d94e1aa2cc6d87510a274588598970fa37ca71565e8d9)
cert_48_8)

set_option maxHeartbeats 8000000 in
private theorem cert_48_10 : ClosedState 47 238 (0x200000000000000000800000000000, 0x40000000000000000043428e180000000000000000000000) :=
(br 104
(k 7 21 0x5585589b1ce18c3b8831b22243e95e1563a43e8891221dc3a89b2ec2146f8d528c668648ad10a4f84189b1ce3348711e12a274448c90fa3346c8a31d25f85f8e718220c478d515e508739660f21d24489111a1a42f49315e17a5985e9465386d89b14e1f4478ad11a2cca9)
cert_48_9)

set_option maxHeartbeats 8000000 in
private theorem cert_48_11 : ClosedState 47 238 (0x200000000000000000800000000000, 0x40000000000000000043028e180000000000000000000000) :=
(br 110
(k 7 22 0xb121c2f46d94e1aa37c688cd1b6458658f61be354a30df1dc28c6a8cd1a22746f8b31fc5686f83b8d12cc930509b63548f0d117a4b86d8d126c196538d115a2f45a89512e22c32ca31aa4f86a8bd2a42f46f8cb214354588bd0cb24c37c971461963547f0b31326d85a936418d90e90e23443a4b315a37c4789b0e912236c6c94e264ab0d916634415a6c95636cbf)
cert_48_10)

set_option maxHeartbeats 8000000 in
private theorem cert_48_12 : ClosedState 47 238 (0x200000000000000000800000000000, 0x40000000000000000043028e100000000000000000000000) :=
(br 91
(k 7 24 0x3a43b8ad19224c3a48109e2ecd9112234738df1b61924a83c8851d237c97032c9d364b31520e22244a8db1ce324324ad1764f829cd71b637cc10b51b6364a30ad1121ec378e71ae16a35c4b93e0de4a84494e6a82fc748a114625c5993e6e84f8ab0ee264508d712a3046d8df1d2364af)
cert_48_11)

set_option maxHeartbeats 8000000 in
private theorem cert_48_13 : ClosedState 47 238 (0x200000000000000000800000000000, 0x40000000000000000043028e000000000000000000000000) :=
(br 92
(k 7 20 0x6b8af1ba37c318b506224c3686f8dd1dc5e88b099116234748d913e2d4668df254364850d70fe2345a8df25c32ce70bd0f223c5d89d19a39c6e8df29c1be5388512a39cd10e71b623c5d8d114e35ca90d910a29c2986b95a1a4468e71be374b7)
cert_48_12)

set_option maxHeartbeats 8000000 in
private theorem cert_48_14 : ClosedState 47 238 (0x200000000000000000800000000000, 0x40000000000000000043028c000000000000000000000000) :=
(br 97
(k 7 19 0x13a2b4156284d11b26a8c11321a43044c8ee17e2742b44310a39c609021a23544489d1324686c8cd1b65386a8dd10a1ec7489320c6586d8d10ad23c2b8c114224c5d832c9d0e62dc6088117e2eca727c1aa5688d12e264538db1ce37ca90609ba37c748d90c1334739661ce3a45f8cb19a21c598dd0cd1ba4b86f90a1025386f9525886e8d1176264588df11627cb9)
cert_48_13)

set_option maxHeartbeats 8000000 in
private theorem cert_48_15 : ClosedState 47 238 (0x100001000000000000800000000000, 0x400000000000000000607000000000000000000000000000) :=
(br 90
(k 6 20 0x648e32bc568e116625c3a86f18a0c52bc9310e1924d8d30d718e274358e727c27c4494e39435ca10af1a6284a30e7142394a5)
(k 8 22 0xe31ce33cbf19230c39c6886888324c648e11c619e6185d8cf22c6294a0c933c708c31a238c628e517e4d826ccd1ce3846285d94a2342fc8715a1a2678c327c17e334728c510e3249328c2fc2fccf11617e4b89b0bf34c2fc7f0e73142942086313630c728c50922449f1465385f8ad10e3144d8c914634c9d03449f1121d4bf11630c4d89d10632439c678950c61fc728c929ca10c319239c418bf18a38439c648cf24438c6792619e144378c517e538408a71924b8628cf27c314a31425785f8e51a211a2fc3c89115e25c9f192192458e318629c708a113a598618e711233c5087d18a192538751a62fc4f8e131c2fc4b8af18634c638628c729c648689363844e8314932ccab0e713a294718a312618e558c90830fe2ac6495e27c2bce10e12fc30c698bf25c5985f936394b107394e32434c618c916242829c9f1d4418688cf162408b30a731c3449513a0753444a89713a2c4518cf294d7))

set_option maxHeartbeats 8000000 in
private theorem cert_48_16 : ClosedState 47 238 (0x100000000000000000800000000000, 0x400000000000000000607a8b000000002000000000000000) :=
(br 95
(k 6 19 0xd11262cc7199a39424c7298a1f432cb70cb13224c718589ca2ec7f04f99a3945b8d125c334728c51562dc4b93629c334a3142384314728bb132244658a10da2c47195e19a568e7)
(k 8 22 0xe526c13a669121ca1dc9506a97a478669a22443347084b8e52ec18a6697219a39c398b92d4cb05c9ca5b81964f8d63846484d8e11a24b8b70e512e3145b92a39cb305b8b913e354e52841727285e99a27c438668e11a24b8d528c0d614c488971367294e07912e1144c8d104d8d12cc5d93e668659ca0cb394a10cd1926a8e31ce4082eccd0b31a23145b9ca19a3944d8d528c648fe0b517616c318933341fc4f8b7394344739061ca3348b1c60fe254689aa0cb1227294e16e234538d528c7d04f89b1922e4628931a229425c6896638ccd2ac38c738b911a3245a89b13e0b53346288f1ce598a12b40e72644088f0f21bc649762d4176394629922644e8e72cc166668e516a25c4488315a4f8e10cd1ca324bd1c61ca334334991c627ccb0718ad11e1925e891166314e529c5b8a10e328c1963147199a5595e0d5394b1))

set_option maxHeartbeats 8000000 in
private theorem cert_48_17 : ClosedState 47 238 (0x100000000000000000800000000000, 0x400000000000000000607a89000000002000000000000000) :=
(br 97
(k 5 10 0x6485d8fa2fc468b31a20e32145e94a2b4314688a5254e5)
cert_48_16)

set_option maxHeartbeats 8000000 in
private theorem cert_48_18 : ClosedState 47 238 (0x100000000000000000800000000000, 0x400000000000000000607a89000000000000000000000000) :=
(br 61
(k 7 22 0x8112a1bc628e72cc2d4688c92ec2cc770d135411e6695619a14c8b0cd1ca3247f0e519a2ac334689764383948116a2ec39c5d8d51923f8ab17a14caf0648af394a715a19a2bc6a9460af18a7286888d1c22d4cd0d528c718ad1f45882ec7199a5c86688d15a314394911c22c4334708ad0ee2c4598c50a6578e72fc15a2945e883394c3)
cert_48_17)

set_option maxHeartbeats 8000000 in
private theorem cert_48_19 : ClosedState 47 238 (0x100000000000000000800000000000, 0x400000000000000000607a81000000000000000000000000) :=
(br 99
(k 8 21 0x1f4668b317e2e42986593217e264b105a93a22c398e51923f8658e723c1ce324668631062fc3f93a13a18c2387d19a4592e0fa264728cd1722346292a1762644b8b71ca2d45893e0bf19a27ccb192204204448c513e418b31c61322c45a8531ec234728c519a3241f91616220c6692a5784388b0b51bc3247f0b920439c468b923c2d49f0648fe2043e8952bc264bf2842c43e8c51c62fc6689f11625ca308312e1f45f83e8fe234629aa1ce3545d8e513e1ce478e330c142324d518a0b44b8e30c92d46586193e2545c94e19a2345887d1063545f8738cb314458658fe29c324b3186558e1)
cert_48_18)

set_option maxHeartbeats 8000000 in
private theorem cert_48_20 : ClosedState 47 238 (0x100000000000000000800000000000, 0x400000000000000000607a01000000000000000000000000) :=
(br 103
(k 7 20 0x73936668568bf3942187d0ce30c4683e8831662342cc5d936324618fe23c658728cd22c58819a408951924d86310630c3e81d8831fc458b10649ca508cb2bc17e294619ca334162728cd2bca304194230c6a8738c923c30c95172334c70b929c172588d11762f4528bf1925b8e3)
cert_48_19)

set_option maxHeartbeats 8000000 in
private theorem cert_48_21 : ClosedState 47 238 (0x100000000000000000800000000000, 0x400000000000000000607801000000000000000000000000) :=
(br 105
(k 7 21 0x26c811161ac4b87d16e28c5088d18e5c86689f1a24284d8499aa27c6896219e48830cb112e23c538d11ce2ec7081fc5d94239c6796e1e41b4b919a5285d8c70d61d4498b12d410a16c3d8a5204458579122443c8a10d52c4124429ce344ad0ad19a1dc4d8cb1722c46a8c72ac3544f8bf13620c538b91261d4488d114a628e5)
cert_48_20)

set_option maxHeartbeats 8000000 in
private theorem cert_48_22 : ClosedState 47 238 (0x100000000000000000800000000000, 0x400000000000000000607001000000000000000000000000) :=
(br 107
(k 6 22 0x648d31860c734c2386b0de18c6193e2cc448951321a63f8930d322c718a509f16615a458e31ce294a70d316a1ac3f89516624c538e314a354a30913445e8cf)
cert_48_21)

set_option maxHeartbeats 8000000 in
private theorem cert_48_23 : ClosedState 47 238 (0x80000000000000000800000000000, 0x400000000000000000700fd1000000000000000000000000) :=
(br 101
(k 7 19 0x488e10c311a2fc70952374394ad0c70fe3943945f95236cb50dd18e25c558f21ba58825c379ca4c84e8dd1622b46393616a2647096e1ba384548b123c314438751b614c1b8ab0fa2647085b8db1563591227c10e2c4469be5c8e304c8b32d47087d1ca374bb)
(k 8 27 0x1b63746389504889b1b63b8950e24b89306d86b25c4989518e3745a8a923c3945c97e29424c6d91a1ca3744689118a36c528bf126458890971b62ec638890a61725f8dd126438588b912e1ec5485890e2345288f16a428528bd18e3146d89b0db224458dd20c36c7289b09b14c2d8c70d62243d8b509b1b6438618db22c5285989713631c83126408638891061cc26c8112e24c528dd1fc36ca71c26f86d8c31c2374718638db25c478910e52642f4478e30db2d49b09112e5c8638c31ba384a50b917a4e8638dd27c1ba394c31c63845e8db2cc30c4e8e31b65f87294e1be4996e06e9622ec418a50ea24c448911322fc6d8e137c5b8a713e38c6295617a18672837cc32743145c8bd0f6374a906115216c7f02cca91be618a7136274589162ac36cb50598b937cbf1c656830c6d8b112e6f8ad112294478b716a1c2628e307096e6386295627caf))

set_option maxHeartbeats 8000000 in
private theorem cert_48_24 : ClosedState 47 238 (0x80000000000000000800000000000, 0x400000000000000000700fd0000000000000000000000000) :=
(br 96
(k 8 24 0x7312630c9d0de3946e99638c18e588e125430c2c44c8fe384378e520c1c25497e0c72c4728e11ba478718b117e07d32c719261ac38c8f29c0ea4a8910d61cc728bb1123743d86e92606192a479061ba538bf2dc3845d8a717e528498bb11222c528a711e558718c711212a498ab2d432c3a8911ca3842aca514e628314cb14e24c5a832cc513229c708b52ac9f0c32841c61e44e861152658c30b61d438cb111e25c508ab14a568708c30c720c31ca911e2ac448c512e27c5389915a578df)
cert_48_23)

set_option maxHeartbeats 8000000 in
private theorem cert_48_25 : ClosedState 47 238 (0x80000000000000000800000000000, 0x400000000000000000700fc0000000000000000000000000) :=
(br 100
(k 7 21 0x30cc10830ae2445f8e131c658608bf17a2d8718c119c3c8638c11323844485b8e120c730cb13e2f45f9163144d8658c72d43045b8cb0de2644d87293e314394638b12d45e92e1c62fc2fc398991627292613e12e1ec6088f13e2f4e529c2fc538c51ca2ccaf0e316a568db)
cert_48_24)

set_option maxHeartbeats 8000000 in
private theorem cert_48_26 : ClosedState 47 238 (0x80000000000000000800000000000, 0x400000000000000000700bc0000000000000000000000000) :=
(br 106
(k 7 23 0x2ec558c51cc309822f46d8608671022f47f0bb25c37c8706f8db24c5088918a4585d936053899304bb1be4e82643f9822f44e8f223436c8f0bb1c221c588a711e3746295217e3744d8e10b929c448b12141525d89b17e29c478c51722744095e2b4648cb)
cert_48_25)

set_option maxHeartbeats 8000000 in
private theorem cert_48_27 : ClosedState 47 238 (0x80000000000000000800000000000, 0x400000000000000000700b80000000000000000000000000) :=
(br 102
(k 7 25 0x15a4b8dd18e23ccb1922c4428498f61ac5a85a8df12a314648fe21c324af0a9062952394cb0729822b43b99221ca71aa0a914e374469961cc5a8c715e4f86e8e50a91ca14c6388f0d6659062f43244f8c717a2bc9b04b8c732c4d88311e1ec6a8bd14e2b44a86289b17a31c4a8a70e620c9f2ac27c2d8671be1d43f8d51625c86189517a3543b87f16a172538ab1ba5d8e3)
cert_48_26)

set_option maxHeartbeats 8000000 in
private theorem cert_48_28 : ClosedState 47 238 (0x80000000000000000800000000000, 0x400000000000000000700b00000000000000000000000000) :=
(br 103
(k 7 21 0xc30ad1aa37c5c95e22c508e10e5214658558b919622c70872962284648fe1ca37c4a8b9112166468cd0e22ac5889f1162945e8a12d437c5c8851663846690e0d51724d85887b0af20c328bd1161e4950d524c4f8cb05c8d65a84a9662ac509762fc718c7)
cert_48_27)

set_option maxHeartbeats 8000000 in
private theorem cert_48_29 : ClosedState 47 238 (0x80000000000000000800000000000, 0x400000000000000000700a00000000000000000000000000) :=
(br 104
(k 6 17 0x728c70e5224394668fe3844789b19e3245c8bf32c29c668658cd15e1cc9f14a1522ac5f86918a499820ce2ac608931221fc468bf15e32cb70ab3545e8db)
cert_48_28)

set_option maxHeartbeats 8000000 in
private theorem cert_48_30 : ClosedState 47 238 (0x80000000000000000800000000000, 0x400000000000000000700800000000000000000000000000) :=
(br 105
(k 8 23 0xab1865e95a21c648cb1b62ec16e688c117622c5694e1b63449705d9722246d8871963242e45694e1b6559361a24285e89b1962045588d19e25c9f03447529c5589b10237c468cf06497a5685e8db2e4a10bb09b07620c3c8c91a25e85d93e2e4a50b91362ac4f8bb38c2b4468e31a208f334439722ec2ecab0c130c508568bb2f42e45d94a36ca90bb1522ac4d8ad0c933c4f8e32bc38c678ad0e32a432c7713e2f42eca118236cb508d16a192508cb0d11d4548bd13636cc706f8ea2a45a89f11a2bc37c851c6122234b715a598e5)
cert_48_29)

set_option maxHeartbeats 8000000 in
private theorem cert_48_31 : ClosedState 47 238 (0x40000000000000000800000000000, 0x4000000000000000007800fe800000000000000000000000) :=
(br 87
(k 7 21 0x6a84189713629c528bd1c25d8598db1765687b0ad1f4384528b12240b92c42b89b2143d8890fa2b44889514e2cc528813441726f8ad16a354a10384d72e45e8d528c35c5a8b31c2344384a327c36c6f85889f344354a31c25b8d9)
(k 8 24 0x1b238c568b117a6b8174568db35c4d8df06e8ad08e1ec348a536c4b8df2f42945689b1c238cc11aa51835cc117a3845086b8e136ca706d97a2a47087b0dd30435c871b21ae2d4ad0d914a3849513a29cb304997a23c7187088526c3646d8de06d2e47306c97238c5090e3044689d0d92441744e92a1b2598ad04984c9362d4c1374384508d91b61c24d89129c6f86e8b11be38c708d528cb70709ae36c1b66b9820e1354718db15a374b70db16e3845286e94e5985b8b911638c6a8bd28c9f06a8ad35c38ca314e1463845a96613224c518a71663842f43189d204488dd2dc36c528e13047d0850db24c4f8bd15a0df35c6f08315a4586d8fa0c638c6d92e2dc708c113610a2f4708c11362545694a1c6384a70b117224c6d89d13e2b44d8b72846e9760e11425d8d516e23428c89102244568c10e135c162498b93740ae26c5c8b13743e8911ae384b30d729c142204b71c235c9f0b3294d1))

set_option maxHeartbeats 8000000 in
private theorem cert_48_32 : ClosedState 47 238 (0x40000000000000000800000000000, 0x4000000000000000007800fe000000000000000000000000) :=
(br 95
(k 7 18 0x9b15e1dc4e8d914638c3044685c9361146f8b31b238c931ba1ba5286e8e129c214528b91b228c718dd27c2c46b9520bb24c1ba608ee37c578f61263646087d10a1b240830493254b70931162044d87b11a06e4f8451821aa5887914a2eca10e11be29c228a513a2bc91)
cert_48_31)

set_option maxHeartbeats 8000000 in
private theorem cert_48_33 : ClosedState 47 238 (0x40000000000000000800000000000, 0x4000000000000000007800fc000000000000000000000000) :=
(br 97
(k 8 21 0xbb16e1723849d0e11c635c6f8bd24c3788b070972304a308b1be20c608db1024b87191210a1dc5d8a91b61ec518991be4a8608bd1be4d85991a136174408a312a2e44e9a20e128c38c548991c25b8518ce1ae2ccc127c0de518c11a22345994a0e135c4d88115238c3c8db0c1294384b30e11b63644e92e2342cc3b893344a70d70de1e44085c8db2f436ca70850ce264418730fe2eca52b42b4518b71be1bc448e30df25c6c95e11635c718df14a384bf)
cert_48_32)

set_option maxHeartbeats 8000000 in
private theorem cert_48_34 : ClosedState 47 238 (0x40000000000000000800000000000, 0x4000000000000000007800f8000000000000000000000000) :=
(br 98
(k 7 19 0x708bd2dc6e830c8517a3045a9361822f4719461ba37c37cbd182508618e316a45838cb71be36c384a31821be5e92e0c32dc5a8e323437c9105c96e28c8f0618e12dc518c10e12846e93e1822a44489d1ba1ba30cd907d1222a44e8dd1dc2dc8d06c96e5097e0d91b6374b70db1c25188f1821864f94e186244ad0df1866882dc6f89b2045c8a311e364af)
cert_48_33)

set_option maxHeartbeats 8000000 in
private theorem cert_48_35 : ClosedState 47 238 (0x40000000000000000800000000000, 0x4000000000000000007800f0000000000000000000000000) :=
(br 99
(k 6 17 0x1b6294468d71a21b66a8e3050946354468e32644885d8db2c41ba344a32541aa6b88d23c36c719821c623c688b10dd1c6468d51b65b8428af17a234c306e90a2bc468e317e598e1)
cert_48_34)

set_option maxHeartbeats 8000000 in
private theorem cert_48_36 : ClosedState 47 238 (0x40000000000000000800000000000, 0x4000000000000000007800e0000000000000000000000000) :=
(br 100
(k 7 20 0x1a25d88717e3743445f8dd28c458970e324c2fc3587d1aa31c6e8e327c478990dd17e384a105088928c6a8c111e37c6386f9a20a118c688e127ca70a711e3747198a1ba38cbd05d9a224c468c30ea27c3e8c511e17e314a31222645e8d92bc3745f89318e21c478e30d118e38ca72c4304518c70c725447859176344b309f15e2ccb5)
cert_48_35)

set_option maxHeartbeats 8000000 in
private theorem cert_48_37 : ClosedState 47 238 (0x40000000000000000800000000000, 0x4000000000000000007800c0000000000000000000000000) :=
(br 101
(k 8 23 0x2f4c318a09930c6d8d12bc41815e2a986548618e312e3545e8792b430c538931b22f44c96e15a348648db2d416c648c11a2354338830f23e85a8304b51863646f86f29c5688f1a243824cb518238c5686495e36c6c9221b611a2dc5498618a578d126c17a618910d226c5a84896e24c2d4891aa0932d47d1a22b45493a0c130c5785795a1f44e8a91065185b89712237c418a915e36c2f4348c515e28c548d126c4c8c103311a1bc3487b15e3446a9925083c8970b622c6f85690e1aa5189311e364d708d10e37c488d716a2b4324bd0a91a22b45e93a1b65185696e5986887313635c2045a8d7284608e315a5d85e8db10e35cc706a9122843a8508a92dcbf)
cert_48_36)

set_option maxHeartbeats 8000000 in
private theorem cert_48_38 : ClosedState 47 238 (0x20000000000000000800000000000, 0x4000000000000000007c20bf800000000000000000000000) :=
(br 93
(k 7 22 0x8218c168590e21a4488af1c234c4486b8d31c2364408a715a244ab06c97a2745a8d31bc35c6a89b13a26470972172264448731622f47b0911c22244d8b91a643837c6c8b935c5a92a1aa5186992e1b234c9f0b91a6598dd)
(k 8 22 0x2344d889132254548e111e3746a86c93e13e13e558d511a3846e86b9521cc4d86c8df28cbd0358952444f8d72e423c468e11ba16e22c6f8910b71cc498a3136294bd1721ba6990609d364558e10d31ae5c88b204384548dd1aa2e410e5586517235c6a89b11a5e85c8d712634c689063f83c86b12a2f41c25b8b927c6e8971a21b22445e8971aa344a314e2ac7d0b70d109d112364ab1321725389b37c6a86b9521ba5195a0910fa384b717a2044685c883122234708de1ae5581565e9be3c86f8d329437cad13e0a517a5b8d528c538d92bc16e698df14623c4586b8d125c34c9f15615e1be4283d0f21b4a71523745e8ad1325881c45c88d1a223c910ce1ae21c7f12e1b21ae374bd0ce3c85b8fa17a374850d72a44a86b8d12b43445e9460d135c4b88d1c2364af2cc1b229c589a62b44b8df172354b5))

set_option maxHeartbeats 8000000 in
private theorem cert_48_39 : ClosedState 47 238 (0x20000000000000000800000000000, 0x4000000000000000007c00bf800000000000000000000000) :=
(br 109
(k 1 1 0xd9)
cert_48_38)

set_option maxHeartbeats 8000000 in
private theorem cert_48_40 : ClosedState 47 238 (0x20000000000000000800000000000, 0x4000000000000000007c003f800000000000000000000000) :=
(br 103
(k 4 10 0x2a46f8ad2145e8698e12bc34c9313e1aa5a8d7)
cert_48_39)

set_option maxHeartbeats 8000000 in
private theorem cert_48_41 : ClosedState 47 238 (0x20000000000000000800000000000, 0x4000000000000000007c003f000000000000000000000000) :=
(br 95
(k 6 14 0xa726415a2596e2045a88d1b66c82b44e8d716a34c0d1be2c46d92604f9b22ecad11a1f4708d714a274ab0df1b2578cf06e8ad16a6c879112384a3)
cert_48_40)

set_option maxHeartbeats 8000000 in
private theorem cert_48_42 : ClosedState 47 238 (0x20000000000000000800000000000, 0x4000000000000000007c003e000000000000000000000000) :=
(br 96
(k 7 21 0x14a5b97e21433c528d9254438254b720c6a8db0851a64b8d109b106364688d52bc33c6d91e12636c2544195e28c36c970cf23cb10650e21f433caf10a25c688d529c5d8b306996e3846893a0d32dc6795214a21c598a913a2ec418d1162568df)
cert_48_41)

set_option maxHeartbeats 8000000 in
private theorem cert_48_43 : ClosedState 47 238 (0x20000000000000000800000000000, 0x4000000000000000007c003c000000000000000000000000) :=
(br 97
(k 5 15 0x13a3745c8b116e25c20c8705e9062c46e92a1624789b1262fcdf0af1663844387f11e29c588cf1be608d1)
cert_48_42)

set_option maxHeartbeats 8000000 in
private theorem cert_48_44 : ClosedState 47 238 (0x20000000000000000800000000000, 0x4000000000000000007c0038000000000000000000000000) :=
(br 98
(k 6 21 0x851aa0990f26b89717e0a22044f8e1274558851a6374468d50b3254479b217e28c3287910e23c214971aa2ccc10d92b41a61f44393e254418c115a35ca909310a2b4384d91a6182374cf2d45c8c3)
cert_48_43)

set_option maxHeartbeats 8000000 in
private theorem cert_48_45 : ClosedState 47 238 (0x20000000000000000800000000000, 0x4000000000000000007c0030000000000000000000000000) :=
(br 99
(k 6 16 0x37cd71a62dc678628cf20c4c86b97a23425c6b9220bd18a5b89917235c9f16a17a2d45b8d92ec3645797e17e6d8e1)
cert_48_44)

set_option maxHeartbeats 8000000 in
private theorem cert_48_46 : ClosedState 47 238 (0x20000000000000000800000000000, 0x4000000000000000007c0020000000000000000000000000) :=
(br 100
(k 7 17 0x16e23c8504d96e136568dd09b16e5186b94e14622c388911a629cab3641cc698a311e0e65888b0c511e4d89114a25c6d96a0a32dc5a85b11634c2745a8ad26c1a43291e15a2fc3e8cf29c24c973046182d4851b235cc70d917e374bb05b8d718e6c87d11e27c6785b96a16e374bb126344bd)
cert_48_45)

set_option maxHeartbeats 8000000 in
private theorem cert_48_47 : ClosedState 47 238 (0x20000000000000000800000000000, 0x4000000000000000007c0000000000000000000000000000) :=
(br 101
(k 6 18 0x11636c358d51566c82acd91a6488a918225c678df0328971aa6c8df16e4681545b9b2304990df2e437cbd0ad1262044c88d17a2e4618dd19e2dc438c131437cc7)
cert_48_46)

set_option maxHeartbeats 8000000 in
private theorem cert_48_48 : ClosedState 47 238 (0x10000000000000000800000000000, 0x4000000000000000007e0007000000000000000000000000) :=
(br 95
(k 6 23 0x37c468950678d521c5088d0b90d22c8d70ce1be448750ee204850a11722a473122324354a30d71aa344970df2ec34c688ab3342ec5c8df1aa2c46d96a19a2ac6b8b51a236caf06f96a33cb3)
(k 8 22 0xdf1a62a46d8a50c90ee3546d9422544d86a89719a2244f8dd29cbd0cb10e26c4e8dd0c919e22c258490b21846d94e27c3444f8db25cab0d51925186a8c91fc6b86986994221c6e8db2d437c6a8ab16a12a36ca71ba1a66789f0d335cb10950ea26c6d8a704599e6a8dd1ae1565886d8cb28c35c9d0519be35c6892e1b65a9720b11562f45486d1722d4df19629c4b89f09d1a2518dd2ec2e437c851021dc478658df25c33c5c8db29c2c4d70df1a635c9d0cf28419e6f94a19635c32c9d2ac1ae6f8cd2644f8b50689562e44e8a713e518d92bc32c37cdb1920dd32c9f05e996438698db1a232ca30df2c44a96605c9be34ca90d71b65a8c906e8a934c9f06a9a6588678d712a1ae418b51022f4648cb21414235cd30ce2a4408cb19e4889b1321be36c4f89b1ba2d4970db12a2ac548b91aa51833cd316226c6e9761ae2e4478bb17a26c4c8cb2bcb7))

set_option maxHeartbeats 8000000 in
private theorem cert_48_49 : ClosedState 47 238 (0x10000000000000000800000000000, 0x4000000000000000007e0006000000000000000000000000) :=
(br 96
(k 7 20 0xb10ae3644789719635c4e8a31ba0951aa678dd1ae5485f8d716228c6c8d31764f826ccf1461f46994a1522746c89f14a3d8658bf2ac0cf214d70971464d8691ba5b82accd1ae2dc528d92bc17e588d92d42d45f89516e598df)
cert_48_48)

set_option maxHeartbeats 8000000 in
private theorem cert_48_50 : ClosedState 47 238 (0x10000000000000000800000000000, 0x4000000000000000007e0004000000000000000000000000) :=
(br 97
(k 6 18 0xcd1ae4e8b119e2244c86794225c5b8b910214e34c5d8af16e2fc6793e36c1aa4e8c116236c688b717e4a8668b11b62fc428b91a2468274699aa32c5d8af2f4364b3)
cert_48_49)

set_option maxHeartbeats 8000000 in
private theorem cert_48_51 : ClosedState 47 238 (0x10000000000000000800000000000, 0x4000000000000000007e0000000000000000000000000000) :=
(br 98
(k 7 19 0x658a11321b46d88d14a2e45e8618971fcd90a314a33ccd1aa3740a32fcaf1ae33c4c8678cb1224f86512e18c4e8518cf2946a89b0bf1263644a966374c109f15e2fc5388519a21c6e8c91b65a8518890c62cc4189b1ba354b7)
cert_48_50)

set_option maxHeartbeats 8000000 in
private theorem cert_48_52 : ClosedState 47 238 (0x8000000000000000800000000000, 0x4000000000000000007f00002f8000000000000000000000) :=
(br 95
(k 6 13 0x3146d99230c3d8d118e2e46a84a8d10f631c5c87529c36ca908519a2a45c8d31ae528498d919614e3549d1522b4518991ae30cab)
(k 8 22 0x3744e8678d23544b8cd1a618a32c448d30c31922343d8891a6354399421023646b9221961223249711a0c92747b10623c35c891aa49820cc3254678cd2f41aa3646b8c709326c3d8770c71a65086993a6294a0d21cc438d719a6886e8cd1ae28c508cb0d10f61a4368951aa264528d92f46994e0971462544c8d530c488a519e334538d11ae374a90659a21c4244891521964d8d514a36c36c6c94209132cdd0cd14a3546d8d7122538990cb33c1ae344bd34c32cc32ac186678d712e1ba5386790628c344d311636c374570a718a2f46b8c31a6374730c31a629c81034c931b2628bd1ae374a50c515235c408dd1a230ca10a31a635c5e8a91ba448688c32743446789910630c6d89d1ba5595a1aa1aa33c619520652f4618d528c354950cf23428c618d11a63749d0c31aa50819cc31aa2ac990dd19e528678d529c29c668dd13228c528972b4b9))

set_option maxHeartbeats 8000000 in
private theorem cert_48_53 : ClosedState 47 238 (0x8000000000000000800000000000, 0x4000000000000000007f00002f0000000000000000000000) :=
(br 87
(k 7 20 0x17e35c569a2234448a506a9a23148b12a33c3244488d1aa20c3a8a518a18a4b8952044c8a90bf30c33c3988111e2fc688951526d8274c9152344cb0c91862a46b86a9462b44489914a0a7094db2841ae0fc6a8470d602c398cf344618db196558558d317e264538a913a32c6286a9465c8d9)
cert_48_52)

set_option maxHeartbeats 8000000 in
private theorem cert_48_54 : ClosedState 47 238 (0x8000000000000000800000000000, 0x4000000000000000007f00002e0000000000000000000000) :=
(br 88
(k 7 22 0x26c5188f18e6887712e30c36ca10d11a625c6d94e12e29c6197214226cd50c31964284d8c32541b4338b9186254668771aa6e86e8d512236c990dd1a21bc32c910ae2f43446e9722646a833857132354ab1a64e819cd112a2f4668c31b61b64c95a0c70ea658851aa5f819cd10b23243d8a314e1d4428d318632c6d88d0d12f4af0578d519a6d8a31ba2e46994a1aa3344a86f1222f4618bf14a374a9)
cert_48_53)

set_option maxHeartbeats 8000000 in
private theorem cert_48_55 : ClosedState 47 238 (0x8000000000000000800000000000, 0x4000000000000000007f00002c0000000000000000000000) :=
(br 89
(k 7 18 0x528dd1722f4cd15a34c33c910c314a2446c8b92642f46789911a3644b946093186668af1a66d8488db29c36c658dd2ac32c2b86712e196558911a6294568db1365881725e99630c568db1b25082f46e942264568a519a244699ae142264658b131c30c528b118a36cbf)
cert_48_54)

set_option maxHeartbeats 8000000 in
private theorem cert_48_56 : ClosedState 47 238 (0x8000000000000000800000000000, 0x4000000000000000007f0000280000000000000000000000) :=
(br 90
(k 6 21 0xce17a2ac4c8f21ac638871262542e4a318a26c5f8d71aa18a6485595a1aa2f4af0d52841ba658d5192588db)
cert_48_55)

set_option maxHeartbeats 8000000 in
private theorem cert_48_57 : ClosedState 47 238 (0x8000000000000000800000000000, 0x4000000000000000007f0000200000000000000000000000) :=
(br 91
(k 7 23 0x344448cf18a3642a45188312a2246c8cf2ac33cb90d91262744b8a919e408558d218a3644a8d72941a65e89510e2948d0c52fc17e6893619e2f45c8a50d92ac4d8bf1a653828cd117a24c538d919e34c3746892e648628cf1360d1324559022344a8a90d12e4528d92bc33cb50d111a284699b60dd344548bf14a2745c8950c62ccb10b11ba26c498628b91623248112a13a5498619230c6c8c517a2e4528b31b62c4c7)
cert_48_56)

set_option maxHeartbeats 8000000 in
private theorem cert_48_58 : ClosedState 47 238 (0x8000000000000000800000000000, 0x4000000000000000007f0000000000000000000000000000) :=
(br 93
(k 7 24 0x2646a8428b11921bc4788310e11e699a236c35ca50439a24a89b0d51a22144a8990bd2ac5494e33c518cb0a11a22c46d95a112344162354d11324a8a915a5f817e6895623c4c8571522c4408cb1b61b4679220a911229c6995e21c3b8a115a294658c32e4354558b11b62fc5c96a19e598dd)
cert_48_57)

set_option maxHeartbeats 8000000 in
private theorem cert_48_59 : ClosedState 47 238 (0x800000000000, 0x4000000000000000007f0000000000000000000000000000) :=
(br 111
cert_48_58
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem cert_48 : ClosedState 47 238 (0x800000000000, 0x400000000000000000000000000000000000000000000000) :=
(br 118
(br 114
(k 8 21 0xd124cc917235c4d8e10d51c2344a304f9726c8c10c117e224688af0bf1ec489960a312e2d45e8d135c528d51823644f8df2b43845f8d51223644085799625432c438c91ae2948b1823e81c26c946304658df15a59835cb91921be598cd082224708a5196618468c31062fc7098e11e1cc4f8991022cc648c11462944d8c318e35ccf09b17a264608e10e1244384618fa11e578598e12542844e8b31823447092e1c25884a8d127c5696e19e3245786493a16e24c7d1022cc6189518e1865285287917e4f84f8a51a24b84a8c914a5882c45088119e6b8df1a22dc6195a13e2b4b52ec2bc4788119a37c5f8c91721964585f8f633cc5)
(br 112
(k 7 18 0x1ece92bccd1b22cc3a49b05f99a3645994633c2bc678c916a314658a319a6086c8cd1b62bc448b91a22f4509520cd1b22b8c512a19a2748719e2a41ac679823247f05f9d21a43e85f93e20c4784d8bf25c658d116a14a2d4ab2ec6186096206b1463243a87d166314c12dc6e8d7)
(br 108
(k 8 26 0x468a11a6374bf0568d52349b0bf1d23446992e23c638a512a0511aa1ac4083f13614c428df2fc9306597e304529320852fc4d8a518e3a44a89d07b2e4658971825985f9061962743a8cf172106284688b919e468528ee1d22449712a142264bf2ac374698911822ac4a8a51664f84c8831a23044a8a115633c6e9760638fa5f8c10d117e558b90bf1ba4f897136354a30cf1723a434cc10e21dc408bb1ba26c34c5d9562544b8a50e91062ec4d895284b504287513631cbf14a20c1e88d0c725c6f89d0cf11e37c6a9422d4a90c1065922558bf0ee17e4186892e28c498cf0d21261c47d1522ec304488b31d22ec558772942fc9f2dc2dc27cab0761a63d86b0a22b434c9b1023a46897a1421b43a8970fa1a46a8dd08b2fc4a8428530ea2546a93212622c6e8d512a214608bd2b437c698cf1763b85593a1824685d96a648248851a22fc3d8d513223c4f87d0e217e498c9176668e7)
cert_48_5)))
(br 117
(br 113
(k 8 24 0x5784f0de1fc6996e37c3e834479244678e10cb19e3846893e1ae3148704f8912dc6f8d10df2f4598d9254314558d912e37c6b8b714e264709461a218e35cb918a3848309d2ec04793a234c512a5b8bb18e2f4659920c52dc5d8df1a22f4578559b215e5185791e1ae4c86588b1ae2dc9f2b42446b86b93a34c4b8a718e33c6f8951c25f8648d71a615a6586f8d72a44b86b94e2ccb1023cc918e5b8df19e2c4518bf0bf1be5696a0bf2543e85f90e20c578df18a2b4598d1304314c3)
(br 112
(k 7 18 0x30c3b8dd0ab10632ca90499622fc618ab2242fc810a31b2354608dd25430c608b517e1aa4a8b11464f85a8bf162508608b51be2fcb30b319e1822cc951aa1522545993e5b84e9761661ba5386586f152438830ee34c4b8cd1be2542545894226cbd09d17a5785f8df16e2d46c99219a28c6185d0d60bc4e8b315e16e29c6792218643860906324c50bb14e2dc6e8b50ce2a45e8678df254b9)
(br 105
(k 8 24 0x284558931522444589f14636c688338c71ce2a46299e18a344ad0c71d227c688db25c3544d8cb2bc3446d8cf18a418549861222a4628a31d231c3446285b18e27c5491a32c6a94e19e2346d8d115e31c5089120418a568ab1221ba5189b0de32c4f8cf18e15a20c4d87b10a3546886b19e498688cf1aa578db2f433c6a87912e2b44f8c710e5883446a887314738c71b627c5b8b119615a5599215e24c658b916e1dc738c735c2dc6e89f1b62045886289f1ba5e8cb1ae5986d87f14e33cbf)
(br 103
(k 8 22 0x1b239c658d11be18235c4f8d914632c850749723048d0b91b22ec950e7196508618cb14239c6890e0d137c748631461a429c518f61461ec710a70ee20c7391a1d24f8cb0a719a21c378551ce4d8409261ce1e45d8d1284bd0af146264368db1163342ec951ae29c4f83a8791460d41e8870c627c6d88b09e1fc3688d26cb10871622ec4a8d72a40a930451863254748d91ae30c4d8d11ce5f8538b9112234738659261ce4384590617239c8f0d72ac3049f15211228c418e72fc32c4c8bd16216c388e72846c8db2d42e4738a113e2ac3a48f0e929c4d8a91a26384d8a719a3045c8c71ce37c1be4189b14e2a4bd31435c388c51721ae2fca710e36c4688f19637c3149b1763a4b7)
(br 99
(k 7 19 0x5e8990cb2fc648b319c2cc39c749621d2448db0db1d25391615636c6e8b31aa4d82c4649161549f09f1b629c4d8991aa4786f8e91963545a8ab17a374374892841923396e16e2246a8d71d2628a908918a0e9354a113225439cb10c529c5e95e1b63a4458c516e1b64f89b152374b90d53442e4588599ce344549861863545e8991d22e45f8d11ba324bb)
(br 98
(k 8 28 0x2f4749361ac4a88306495e21cab0630821f4348c10ee1fc468ab1d2354a30559921ec5e87712a19c4d839cc920c4e9160af1566489b0ee304749260d519224caf122274368df23c6c8dd0e91922bc4a8a30e71dc3247f11621c558d92cc0ee5e89b0fe23c278d50df1aa2b44995e1be378dd0af20c6892e0953240af324489024d88f1ba2cc15e648dd234354ad08d1aa2b4971825b859885136244418c11d2374b50559aa24c6f8bd1ce5083a4811b221c518931ba20c21cb330c1666e8af1463546c84e98639c39c9129c1d4408a71222b4a909115e37c739721d2254438510d23742b4c30ad25ccd0d90da15e2787b07b25439c5592619239c910d916a22c488cd1ce3785b8e729cd7)
cert_48_14))))))
(br 116
(br 110
(k 7 22 0x2cc5a85991e2543649318216624c4a90e16a1ec648c10cd3147f12e0972cc9b16219a728334e51722f4cf0d91ca33ca70629ca5b8668cb0a6364518cf1ae16633c648991fc4d8b720c12e2344a8c114e1ec628cb1366c8b31622dcc306289514a32c4e9b23845b8911ae558648cd1ae30cad0c119e2c429c3892209c568c308525c558d71965f8648b31ae6d8d5)
(br 109
(k 7 18 0xc534c5e8a50d912a31c790c71622545d8bd1923f8638bb1a633c911c2142244678bd0c526c36487196324638e122c3845f8b119234c9705b9b234c638cf1c62c46a8e128c34c6c8bf18e578314d92b46b8b309517e31c6b8d318a2ccc1)
(br 108
(k 8 24 0x9335c468c51aa2d44e8b91960d335c628599861dc6586591a3549f0b90b922c688b525c2cc9b0d7264254528b92ec0961cca518a2d435c651720cb27c9d0a51dc13a729365b834cd71ca26c658990d31ca26c4c8c51725b834cb7196394628b51363f8d520c2ec5b8b931c1dc2b87b11e3443949f12626c468d528c23c1ca30c638c53045d86b9162dc6593e1dc4c8508c7196244498a31162e48d0b91ec4d94e1a21944e8d511a20c5c85d8f60e22e48b0b91064d8529325e8658c71322d46a8bd176668528d116e19a488971822e43149f08d2f43346392a19a31c9913618a3349d2ac27c2ec990bb25c538a10c51aa468e517a568e7)
(br 96
cert_48_15
cert_48_22))))
(br 115
(br 107
(k 7 21 0xc11dc2ec6088f1e46e8608e12045085d92a27c32c6190a0630e62ec619823348b0619823349d0c11161c4658a71a230c970448991622dc53982334af0cd08b32c32c55912284b517e1823344c8bd14225c4e89f18a374831c60bb3045a8bd15a38cd305a9a6598db)
cert_48_30)
(br 114
(br 103
(k 8 23 0x1b236cb51a216a6e87905a9ae3745b0dd1bc344568930f22246d8c11323547d06f1ae28c418d11ba2246d90e27c374b10b126c35c6087715a528688d51b23048d0688b716a2a4af1b22346d8dd03a9962345b8d51ba36c9b0af0db26c4287715a354b10ad1aa304a528435c318dd1662c4658bb0b11661e432ca91ba4d85994a5f8688a3142224478951ba1a2588c113e2fcc90af0d11ba4d86491a2fc6098a1ae3044a86c8c11522fc8d14a6186186e91a1ba508a513e23c6a8db31c214578d51622cc378d71ba324cd)
(br 102
(k 7 20 0x6587d132354448950b32f42f44492638421c498991c22f429c598d125c4489514a31cc30cb0c12a44789914e2c49b0db12e344478871623746b95a14e2f46e8c71aa4f82ccdb1362045e8b11aa384af0db1522244f8dd3141aa6d8b32e4354658d71ba5f8608d51ba648e3)
cert_48_37))
(br 113
cert_48_47
(br 112
cert_48_51
cert_48_59)))))))

end Case47

namespace Case48
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 48 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 48 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 48 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 48 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 48 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem cert_49_0 : ClosedState 48 238 (0x80001000000000001000000000000, 0x200000000000000000008600c00000000000000000000000) :=
(br 118
(k 5 15 0x6585913e438dd0a91c64587916210e1443d8c515e27c688b71122648319a2b4508c9)
(k 8 22 0x5489f0e90e63246e94e0a735c708ad1863346e8c922c30c7088b132394950c323c07a3ac4e8b91521c46694e32cd105499613c4f81d44087d15a648eb1ba538539a23a4930a71960dc4288713235c4f8a11723146892e0e12a44f8b91ba30c4a8eb1a235c4c95e1a229c648ad1ba35ca30d1196384628b91ae30c394950e5186324348d72a4344a309f18629c6b8c527430ca12943a46e8d714e14e30c8515a19a2a44f92615a3746b92e0dd30c548eb12e27c578a71ae4a8618eb19a4e86b8e12941344b8af1d64c8759ca588478af1c224c518a115a394b50891ba23c728991c23245887094a5b832c629622a45087d14a2dc358d10a51523248f16a1ec2c46589f1d22746e8c924c2b4528cb1a21f4a31c26383845c95e1d23f89d16e13a538c518e14e2bc4185f21c2bca31920e120c3587519232c548c710e29c5a8a323c28c9909d284e3))

set_option maxHeartbeats 8000000 in
private theorem cert_49_1 : ClosedState 48 238 (0x80001000000000001000000000000, 0x200000000000000000008600800000000000000000000000) :=
(br 94
(k 6 22 0x1423745a89f1ae344458891021a24e8639521a24b8b10e325428ca51320c912e20c3e8a93a45194e14635cad1ca3ac708cd)
cert_49_0)

set_option maxHeartbeats 8000000 in
private theorem cert_49_2 : ClosedState 48 238 (0x80001000000000001000000000000, 0x200000000000000000008400800000000000000000000000) :=
(br 105
(k 7 22 0x1421463e86b1121b4668448cd13e4788515a30c0ea548e30762046186b29c4a8eb0a93a46b8288811d6688254548cd0d2344a718e38c930ed26431c718951325b8518c90f61464f86b09f1747587192a528528e32e428c3a8a9102294668c91da2b4bd)
cert_49_1)

set_option maxHeartbeats 8000000 in
private theorem cert_49_3 : ClosedState 48 238 (0x80001000000000001000000000000, 0x200000000000000000008000800000000000000000000000) :=
(br 106
(k 5 14 0x4f8e11a21a21fc3c8cd22c5c8871ba31434ca51322bc4b8ed)
cert_49_2)

set_option maxHeartbeats 8000000 in
private theorem cert_49_4 : ClosedState 48 238 (0x1000000000001000000000000, 0x2000000000000000004ab744980000000000000000000000) :=
(br 107
(k 7 17 0x428cb10e25c7588313612e5e8648e1186374679161d62c49509f0b62c45e94e0c32c4418c911229c5e88b10e3ac9909b1ba2c4708ad1864e86388b1122d4648c314e274759420b132c509461ca3ac4d832ce530c30c99146274a505f1962b4528a31922d4116448cf1925e8749621d433c5894e284af)
(k 8 20 0x124639863740e5374b31c274831c479ba32c708ea18e51832ce50e131c31c438ea20c384e92541c27289b11623c4f87498e1ca31c61883254ad07098e4e830c639262144f8cb2c42846585986d11e27c708b13943a49d15a0e919625ce51c25a9920b52c43b89d11e7582d4758dd13638425c9f32c384c706e996384b10e112e224ab01563f9d66e9461d64c89d1d25e81424d88712631c3b9d23ac3245a8972c4324a30c712e458991c21622647595667831c31cab0b22c424cc3142274dd19e19e5689f0568a117a748690e6274c929c31c5682b4cf384518eb14e52819230c790aa384e511e21c538c71ba1ba384e90e1294a90b11122f430ca70b30ca25c5395a1622649514a08d10e30c539d20c65689919267830c5299e3246e9521922a44b8830ea2944f9421662d4cb0cf1d62f4508a52acaf))

set_option maxHeartbeats 8000000 in
private theorem cert_49_5 : ClosedState 48 238 (0x1000000000001000000000000, 0x2000000000000000004ab704980000000000000000000000) :=
(br 102
(k 6 14 0x8733c5788f13e0ee2a4b30e91d433c708bd11e27c9514e1863a45995619e30c538570b31ba4a8eb0e11ca30c53956568a50e11ba2bccb04c9362bcd7)
cert_49_4)

set_option maxHeartbeats 8000000 in
private theorem cert_49_6 : ClosedState 48 238 (0x1000000000001000000000000, 0x2000000000000000004ab504980000000000000000000000) :=
(br 105
(k 6 12 0xe10451ae324bd0c91ac3ac748e102198e5492a0e126c478c917a678498cb17a334b10cf1965584f8eb29412a2b4e9192334a709f14e334b3)
cert_49_5)

set_option maxHeartbeats 8000000 in
private theorem cert_49_7 : ClosedState 48 238 (0x1000000000001000000000000, 0x2000000000000000004a9504980000000000000000000000) :=
(br 109
(k 7 20 0x6491a24caf1963944184687127c4b8ab0e523c598748bd19235ca90d717a4e835ce50aa2f44e8a91664c82a4e51d63246b9860fa35cc704b8ad19e508931961ba5e86b95e5186186194235c35c950d71544c8bd152528374679d63a4d3)
cert_49_6)

set_option maxHeartbeats 8000000 in
private theorem cert_49_8 : ClosedState 48 238 (0x1000000000001000000000000, 0x2000000000000000000a9504980000000000000000000000) :=
(br 118
(k 7 22 0x1962a417a598cb1061ec97136192458458550ea3945493e13e4383e8831ca26cab09f0f21cc418c91122a48f0708ab1d44594614620c3a8e5264324708dd2c433c438c91a64e86489b1ba384b50c90679364b8e519610e478729561cc5a94236c36c558791362c44f8ad073284a509b07492e5988f1422ac438750fa20c6585989f0ea264548bd36c2d4a314a578578648e92142a8a509f1d47084f166394cd)
cert_49_7)

set_option maxHeartbeats 8000000 in
private theorem cert_49_9 : ClosedState 48 238 (0x1000000000001000000000000, 0x2000000000000000000a9504900000000000000000000000) :=
(br 91
(k 7 19 0x599ca3ac28ced10617a374e10dd1a64e8428931a63845589917a6689507687d16627c4c9c228c4a8a10993744e93618e24c5e8750dd2743489710617a3e8a11a66486d88f0c620c648cd12a24caf0ed13a28c6487098e254578d32c41ca6e8e12d41cc348cd15228c6994a29c0a336c538d33ac708cd1ba2f4d7)
cert_49_8)

set_option maxHeartbeats 8000000 in
private theorem cert_49_10 : ClosedState 48 238 (0x1000000000001000000000000, 0x2000000000000000000a9504800000000000000000000000) :=
(br 92
(k 7 19 0x1863a44e8708ea3b41da599560e5374709323ac31ca719e1c23947695a27c33c538a313e528728eb1d2384679ae0ed19e30ca110a2ccdb0ed1b62b4498cf1ae29caf0e5146254528eb1b61bc4f8af1ae0dd3ac9d12e5b85b8dd1d233c758d714e26436cab09315e5699a1d23ac678db166294d3)
cert_49_9)

set_option maxHeartbeats 8000000 in
private theorem cert_49_11 : ClosedState 48 238 (0x1000000000001000000000000, 0x2000000000000000000a9500800000000000000000000000) :=
(br 98
(k 8 21 0x7493629c3a86e93220c458e119e3b48507596e33c6688b0992ac3a8a71da5086b8e91ba21c408ab14e33c6695e0af26c758831da3a4638679565887087699e29c4e8ab18e3a4a302e4d73ac4f8991da2ac638cd29435c6e8e10cf28c6686792e2c4cb0ed14632c6b95218e35c528ed19e19633c769462a4ad04f8a33b46b8428a32c41ae4f8ea1da31c6b8cf2344a8991721d628c6394a1d2539a61a628c418b90ed11e374659321425289d1d235cdb)
cert_49_10)

set_option maxHeartbeats 8000000 in
private theorem cert_49_12 : ClosedState 48 238 (0x1000000000001000000000000, 0x2000000000000000000a9400800000000000000000000000) :=
(br 104
(k 7 16 0xed0dd11e32c769ca1da6384789f19a31c950c315616c3ac851d2538768eb1b624c3aca7146528748e533c3ac6e8db1d25a8528ed0b31566e86794e334bd0ed1560b33ac5597a2d4af0ed1ca24c518ab0ea204638b914a29c6996e0eb2844087d1da19e578cd3141422244a8cf17a2b4e91ca1b4578b718a36cd7)
cert_49_11)

set_option maxHeartbeats 8000000 in
private theorem cert_49_13 : ClosedState 48 238 (0x400000000000000001000000000000, 0x200000000000000000051551900000000000000000000000) :=
(br 99
(k 6 18 0x3a84910e254479521ac718df19635c2a4e90dd0bd154348a926439c748cf1ae2b46e9221863a4ab0c310224c738691c645837c3d90e244738a50cb12239c5292a1165687d08b23c2b4d72c42a4588e9156374b7)
(k 8 24 0x8f12a748b32a4d31be29409530cdf2d46d82ac6d9be6584a8871c62d44d8284499be2cc3b88716a38cab0fe1be4b86f8ab28c6d86f95214657832cd327c7497a1c623c6e8971422ac1566989112e3745a90e1f437c6b8db2940e9114d32bc7398a0b319e3a46b8cb34c6f8249121a637c34c6190a3a46b8cb2845a86b8910ee39c5088f1b62d4679321a662828c3288919635c499a637cbd05e9a637c6d8cb12e2d49f06f87718a1bc6b8cb12e5d86987f0e6254628cf1b639c99294186699ba568314df2dc1be2d44e8b715e14c5494a0df1a63a4679422dc890db2ac218971c61be1322a4518cf34c408e92f437c5d87194a3a43e88515e39cc50619a66e8f216a3145187d0cb14222c428bb0fe1dc628d72ac7486f8d32745b8718b51ae19c3f8e92f421c4d8b51ae4f87191e2b43d84a87718a2d46b90225c0d621c629a61be38ca116a23c4e8b712e35ca51ba39cb1))

set_option maxHeartbeats 8000000 in
private theorem cert_49_14 : ClosedState 48 238 (0x400000000000000001000000000000, 0x200000000000000000051151900000000000000000000000) :=
(br 106
(k 5 13 0x37cc31ba2d437c870b325c4f8e70df18e3a4ab0dd14a27c628cb1b639c850cb2c45b8af)
cert_49_13)

set_option maxHeartbeats 8000000 in
private theorem cert_49_15 : ClosedState 48 238 (0x400000000000000001000000000000, 0x200000000000000000051151800000000000000000000000) :=
(br 92
(k 5 9 0x6f8dd2f41d26f94236c738314638e337c749620a916a26c5898e498af)
cert_49_14)

set_option maxHeartbeats 8000000 in
private theorem cert_49_16 : ClosedState 48 238 (0x400000000000000001000000000000, 0x200000000000000000051141800000000000000000000000) :=
(br 100
(k 6 17 0xad17a2bcd304f9be4982b4df1a62d4448e330c37c699621622f44288916a38c4b8b715e2e49b0a110a2444989f0d23145789b0fa25c679761be1ae2b4548e713e3d8b915e10c368e322c0852b4d32cc6e8e9)
cert_49_15)

set_option maxHeartbeats 8000000 in
private theorem cert_49_17 : ClosedState 48 238 (0x400000000000000001000000000000, 0x200000000000000000051101800000000000000000000000) :=
(br 102
(k 8 27 0x16e1d22dc9b0731dc36c5088d13239c6b8b520c438930b71362189f0da34c1d236c890861d25b91e1aa36c6f8d71a61b48106d91e152408d50e913221c6f93e2dc7b0e91be2dc4388d106354114499425985c8bd1ce35c6d8d524436c142748db2bc418bd1721122e4488a92cc6993a1b6152598284d52246984787310e39c7b13a244c30c313216c3898e1a61bc5a8b71b60d63c8d70c30db1a46b8bd0de21ca11220b336c618d3274638992941866f8d51ce2e46b8c71262dcb10b71d21d25986d2ec294448b91d2628e3)
cert_49_16)

set_option maxHeartbeats 8000000 in
private theorem cert_49_18 : ClosedState 48 238 (0x400000000000000001000000000000, 0x200000000000000000051001800000000000000000000000) :=
(br 104
(k 5 13 0xe917630ccd0390b21a4548c319a35cc70ad2e46a84a8ad374718c9)
cert_49_17)

set_option maxHeartbeats 8000000 in
private theorem cert_49_19 : ClosedState 48 238 (0x400000000000000001000000000000, 0x200000000000000000050001800000000000000000000000) :=
(br 108
(k 7 20 0x2488734c3749704d8ce6685288111e3544b8dd18e3c8548971ba354688cb2341325b8a913e2cc5d8589a63444b9061aa1b4448971a237c5b834c9310e2dc6a8d129448895152374a11460a134c254688c71e4234448831622ec6e93227c519560e62accf04d8cd1ba3c96a0ea124188cd16a2846897208926c4384389b17634c668d5284488df1ba648e7)
cert_49_18)

set_option maxHeartbeats 8000000 in
private theorem cert_49_20 : ClosedState 48 238 (0x400000000000000001000000000000, 0x200000000000000000040001800000000000000000000000) :=
(br 112
(k 6 18 0x21c408931d42488f0da6c8cd06295e2b4548971b62cc8905e9b2334a51721b2334528850ae0d22e46d91e32c688c91fc5581b4cd2dc2ac618b92c46b8dd)
cert_49_19)

set_option maxHeartbeats 8000000 in
private theorem cert_49_21 : ClosedState 48 238 (0x400000000000000001000000000000, 0x200000000000000000000001800000000000000000000000) :=
(br 114
(k 8 24 0xcb16a384930658924387b0a913e384830c91c235c8b0b91ae3447092e1724d8548b91b23846f94a16a1b23a833116274678c51c2558618a91a2384478a50f626c428970b92ac628c91fc12226c529962a4688d91925082e49314233c6a8d91961865586490a26c628e11f4354354649062a45c86591e24c4d8991b2384af0c91a223c658ab093284578708d11f45289b13e5d8628c91a226c6c9623343644d88715e21430ca519e2645486591a2ec4b8c919a5984b8ab1c23146c8548932844c89d15a5b8324b315a314658b514235c32c9b1625e835cd11961625589b186384c7)
cert_49_20)

set_option maxHeartbeats 8000000 in
private theorem cert_49_22 : ClosedState 48 238 (0x200000000000000001000000000000, 0x2000000000000000004b02b98f0000000000000000000000) :=
(br 107
(k 5 18 0x18a4a87d0e23346d87f13629c2bc8d1262b4528558950de26c5388319a458629023647489f)
(k 8 23 0xe93746f8cd0db1ba11625c3484f97237c4186f0dd314950689d22b44d8fa09b18a374af2146c82ec3e8af34417cd915a1ac29cdd1063c8344af2441766f8e91ba36ca119a1a23a46d8af274bd0328972f42bcc50d915c4e87489715a26c689ba14e3a43789f1b62bc850c337c668568d10d620c4f8df0df1b61ac4489f19a5392a4681dc4d8a72f4748970bd1d262836cbd1764a8314df1d24e8629b227c22c4e89b3743145e99a4081ba538971be5e86d90a21c374a10dd25430cad0bb364374cd264274508cd0fe22c6c89915a1764b8dd0c50de2344a85d87492e1fc811160d11861593a2646c95e09222c628c319a1cc4494e1863645d8a71be4f874883132284558cd12a14e4f8d9112429aa17a3146c85e8689ba2246c8c50dd2046695a264176628dd1a2224669aa1aa5385e9be1ba4d86e8bd1b65c8334d5274a5))

set_option maxHeartbeats 8000000 in
private theorem cert_49_23 : ClosedState 48 238 (0x200000000000000001000000000000, 0x2000000000000000004302b98f0000000000000000000000) :=
(br 115
(k 6 18 0x771e4a31aa07d18a538d70ee3d8518b912a2845685f1864187f06193a438628c322c3446a91e1a2498618d11b635c970bd1862044789526429c5d8d718a23c6f93618a204458a31865786d8d110235c9f)
cert_49_22)

set_option maxHeartbeats 8000000 in
private theorem cert_49_24 : ClosedState 48 238 (0x200000000000000001000000000000, 0x2000000000000000004302b98b0000000000000000000000) :=
(br 90
(k 4 14 0x9f3446e8c315a35c628db1ce3a44d89137c9d)
cert_49_23)

set_option maxHeartbeats 8000000 in
private theorem cert_49_25 : ClosedState 48 238 (0x200000000000000001000000000000, 0x2000000000000000004302b98a0000000000000000000000) :=
(br 88
(k 6 16 0x738cd10e214628e91aa1b2578d70df1aa2ec6b8cd1ba408578dd1ae4e8468c51b23746a8df25435c6f93e18a284668669360da5c86b92a5286a8831ae3644c8cd0d527c6194e0df274b5)
cert_49_24)

set_option maxHeartbeats 8000000 in
private theorem cert_49_26 : ClosedState 48 238 (0x200000000000000001000000000000, 0x2000000000000000004302b9880000000000000000000000) :=
(br 89
(k 7 22 0x6895e1e46a97a22c4488f1d237c6183745f1164e827cd51be224498e915e2ec6d8dd284354458851d236c95030cdf274b506d9861aa3a4a71222ec9913609f354748951261e46e8db2ac14e1944a93a1d23c87f1b666839c5e8f26c86a86a942254618dd2943546e8a30fe176364991363a4b1)
cert_49_25)

set_option maxHeartbeats 8000000 in
private theorem cert_49_27 : ClosedState 48 238 (0x200000000000000001000000000000, 0x2000000000000000004302b9800000000000000000000000) :=
(br 91
(k 7 22 0x3645c87f12618c428b515a6b88f1320668ee6286d94e1c435cb90b91ae5694a2347384689d0d93146f8b5089132568e7204458538ad0cd2945a8972542346c8b90ea37c5a8ad27c3146c8891d239c5a86b95a2344f94201a0ee22c4398a1a47386c942112298a71ae254d50748ee6e829c2e8d514a3644899a234508991be39cb3)
cert_49_26)

set_option maxHeartbeats 8000000 in
private theorem cert_49_28 : ClosedState 48 238 (0x200000000000000001000000000000, 0x2000000000000000004302b1800000000000000000000000) :=
(br 99
(k 6 22 0x1ce164ad13621c3588918a3a46a8368711be2f44c8b91d25086a95624c36c6a94e1ce29c628e9234314950c51aa5b87389514a5986d9ba18a6b84389f3448b)
cert_49_27)

set_option maxHeartbeats 8000000 in
private theorem cert_49_29 : ClosedState 48 238 (0x200000000000000001000000000000, 0x2000000000000000004302a1800000000000000000000000) :=
(br 100
(k 8 21 0x3b8db0c52344c8892bc344518d71be2647911e21c2f46286b17236c568d72741b61dcaf1be15e274628a32b45a8b926c37c39cad11e2e4748d724c2bcb718e1d2234738970df1ae6d8739122745b81d4ad16e2e4448d71d2638638b724c31c578e73448b0638d72b4738b70e7234518bd0e71ae2dcaf1aa4f84686f0fa2e44f89b1be5886889f14a36c4d8b91be5d8748b117a39c6b99a0ad1b639c79364102688db1d22246c8b718e22c3e82dc793345886c94a2d4b3)
cert_49_28)

set_option maxHeartbeats 8000000 in
private theorem cert_49_30 : ClosedState 48 238 (0x200000000000000001000000000000, 0x2000000000000000004300a1800000000000000000000000) :=
(br 105
(k 8 23 0x23c6a8db18a244618518830ee3a46b9321ba2b46a86498a1a2418d70d5204af0c711e35c738d11b64682f47511a3a46b8c51ba4d8638711022646888f12236cab05c8d12bc6b8c71564a85e8d724c36c689121a2438648c5186354558930b91ba36c4c8d52f46b90a1d235c6493e10e2ac4489315e30c6289f284192068db2dc3143587f0c528c438b711224c3749b2943544c8e71b62545b8a513e5382244a8a728c5b8d518e2946496617a354458a70d718e3c88707495e29c638a52544f8b30c5284b1)
cert_49_29)

set_option maxHeartbeats 8000000 in
private theorem cert_49_31 : ClosedState 48 238 (0x100000000000000001000000000000, 0x200000000000000000606895d54000000000000000000000) :=
(br 61
(k 6 16 0x1323542e8a910220c32c9b1c613226cb305799a25c9318619a19a34c6195225cc705d8813346a8d91862a4638e31f41966682cccd1a623cc712630c8d05d89319a5489f1463545789b166344e70d111a39ca7)
(k 8 22 0x1a63642cccd1c63441666696e1a2728c70ab18e1a409f2ac448bb334729b230c4b8e106697614e55871116384d51661aa738e3264354708e70991ca3845d99a4886a9461ca07915e5985118e1a2448e1334718638e11a230cd50c31aa29cd9234334708d106a99a394bb1661ca31c790cb1c239c8d0708bb334af13628c2ccb71a64e81bc3f88f112344638e13543a8b70891aa38c6399a1aa22c688e10e732c3546598638c8d13611e24c6c8910ea1dc11e659060fe21c6c9022645389b1a2354e50e713222c4789b1ca38c5b8430da25c688bb1a64e9520e72cc478b714e2bc728e30c319a2bc5b8e52a45189d0d9112394538410c3154488e31a239cd528434413e234cd2ac4b8738d109523c8118e18e538a10e538c23c3186913e31c718d114234c9d04f97630c538a13547d))

set_option maxHeartbeats 8000000 in
private theorem cert_49_32 : ClosedState 48 238 (0x100000000000000001000000000000, 0x200000000000000000606895d14000000000000000000000) :=
(br 90
(k 7 20 0x19607f3945783f8d927c4c8e11ce598b71c630c39839ccb1863846892e0cb13239cb312e30c468e31ec264718d10e32dc3e8688cd16e38c8d0d24485087d112344d504c8d11aa7293a0e719a658991c238c6a952049274c70e51b231ca7)
cert_49_31)

set_option maxHeartbeats 8000000 in
private theorem cert_49_33 : ClosedState 48 238 (0x100000000000000001000000000000, 0x200000000000000000606895d10000000000000000000000) :=
(br 86
(k 7 20 0x930c31a6488e103540d2bc428d912e2645a8e51265d86a8cd1c25987b0e50e731c498cd22c29c6a9a219a19a598971a23846a95619a364738a715625c9b0c716a2ac4d85f1ca3443d8d327430c698c716a24c2d4a70c33449f06f1321ec3447293e24ca1)
cert_49_32)

set_option maxHeartbeats 8000000 in
private theorem cert_49_34 : ClosedState 48 238 (0x100000000000000001000000000000, 0x200000000000000000606891d10000000000000000000000) :=
(br 98
(k 7 19 0x11e408cb1063843349d0de13a27c7096a34c718659520e330c7092a19a39c4f8e11a64c87389f15e274708d326c152698469961d4408cd11e1aa4f8830c3264718658a912a2bc4193655838c831c23343c88d13622c26cab0cd18e2ac488771162647193a5b8708d528c34c638344d31ca31cab1362dc5a8e11ce538618891c2274408669561ec34c9b0991ce34c4d8e120cad)
cert_49_33)

set_option maxHeartbeats 8000000 in
private theorem cert_49_35 : ClosedState 48 238 (0x100000000000000001000000000000, 0x200000000000000000606891d00000000000000000000000) :=
(br 88
(k 7 19 0x1963f88d16a384c7022ce716a638e123c31c3f8350be5586c8d11a632c5b8e7204394718f60e731c688ab1c22bc6993a1ca39c9b0d91a6344a3039c8d186638e52cc3944d8c315e34ca107098e364698e31664f811e7398e38c6892e0e131c598e7354344628c310212a7385f126394ad)
cert_49_34)

set_option maxHeartbeats 8000000 in
private theorem cert_49_36 : ClosedState 48 238 (0x100000000000000001000000000000, 0x200000000000000000606881d00000000000000000000000) :=
(br 100
(k 6 15 0x509c62bc2bc8116232c5986513a1662ec8f3941864786a8a72344c8b716a16a4e98e38424c298770fa394388991c226c2cca11ce38ccd0cd16a3844e8a718a344ad)
cert_49_35)

set_option maxHeartbeats 8000000 in
private theorem cert_49_37 : ClosedState 48 238 (0x100000000000000001000000000000, 0x200000000000000000606881c00000000000000000000000) :=
(br 92
(k 7 21 0xbb0e25a86693618e0fc4093e0c91c44d8cd22c6c8638e31f4364c50e319223c5886d0fa17c4b86f13a284314951ce5b85a8e71aa518588d534c31c5a8c91b25382ecd51363946c87d13a31c5b8e32a424c538991622cc718d913e558638c91ce19253829c6381a4c8ab13e568e1)
cert_49_36)

set_option maxHeartbeats 8000000 in
private theorem cert_49_38 : ClosedState 48 238 (0x100000000000000001000000000000, 0x200000000000000000606881800000000000000000000000) :=
(br 94
(k 7 24 0x4d9ca718cb0e31cc1925b89f1ce38c6a8c51a232c2a8af2743545d8c51b2548578e71ec2246c8c511a3443d8cb0fe354739021b227c688d51c239c970b711229c6a9420e51b25b9721a219a5d87b18a32c6a8b91c6558384bb2b432cb10558d50de18c2ec7709e2e43a87f196668d91c64a8668b915629c568b11a2498a3)
cert_49_37)

set_option maxHeartbeats 8000000 in
private theorem cert_49_39 : ClosedState 48 238 (0x100000000000000001000000000000, 0x200000000000000000606801800000000000000000000000) :=
(br 103
(k 7 26 0x2cc638711a62ec619421761e4698c92b43e85690a0af0fe4c87d18631c9507d18634c810d515a254389120b62cc3d8d31362144591a1a61bc6487d1163948f08b1a62644693a25c658658a111e31c3b86693225c4695211a23c4e8b309e2a4638971ce30c648cb2c46880a62149b14219c4999a5e8578b31a23245e8d51765182b4d31921c43d8d129c2c42e8930d2264264811921f431ca70ad12e1dca917a5c8e3)
cert_49_38)

set_option maxHeartbeats 8000000 in
private theorem cert_49_40 : ClosedState 48 238 (0x100000000000000001000000000000, 0x200000000000000000606001800000000000000000000000) :=
(br 107
(k 7 22 0x1b231c6188d0b115e3e86392a22c31c4588d1864f8d30c91aa518648bd29c4d8d10d91a63446a91218e2244c8d519228c810c917a4e8b70d31aa2f4ab0b51a21dc4989d1422bc648bd2b4126638d90b727c5e8ab2e4718cf)
cert_49_39)

set_option maxHeartbeats 8000000 in
private theorem cert_49_41 : ClosedState 48 238 (0x80000000000000001000000000000, 0x200000000000000000700d45c40100000000000000000000) :=
(br 61
(k 7 16 0x9f08f3943f8bb1ba31c578578c71761e44094a2dc37c8d0cb1be2dc3f8bb1364886487294a234718bb264678728d307e1e42c87f14e1d42cc638dd2a43188f19e1ba25c478cf09e4c95a0a532c6389b14e2dc678bb27411e294569a637cb9)
(k 8 18 0x18638c6d8a715e0478e11265b98e36c32ce50a333c34c7295e0b734c7294e648bb0e519223c6e8af1c6254538df18e2dca502ccdf30c5b8bb1c233c37ccb0e5324394a715e19e32c991c6588698e50c92945885894e4f86f8dd19234c61822cb31023845288f14e3246e8b13941a6648e527c579520df384394639621c2458638f219e4884b88f0fe2444d8b726469834c6786d12e6399208b31c728991223846e8df126528698c929c3946995e0d31861046588f3246d8e128c19630cb30fe29c4789d0be25c6e8c71be5495a04a8e1264348a7102394588dd37c5b8db0d31be374a313e1be34ca50698df1862743b89512e324cf1b6394ad0e10e22ec478df2a4b9))

set_option maxHeartbeats 8000000 in
private theorem cert_49_42 : ClosedState 48 238 (0x80000000000000001000000000000, 0x200000000000000000700d45c40000000000000000000000) :=
(br 80
(k 6 15 0xc31326483d87f10e374648cf1c65c8698b914e2545d8db2dc324e50c91ba528728bb1c63746796202186b18663992394ad0c91c6394a90b915238c9f)
cert_49_41)

set_option maxHeartbeats 8000000 in
private theorem cert_49_43 : ClosedState 48 238 (0x80000000000000001000000000000, 0x200000000000000000700d45c00000000000000000000000) :=
(br 90
(k 6 24 0xbe498972cc3f87318e254678bb03d8970fe2244d9ca4c84b14665831c39863132658e32c409711e659ca31cc91722841321fc5d87314a25c478b132c718b91ba31ca913e19628c5095a2bc708db)
cert_49_42)

set_option maxHeartbeats 8000000 in
private theorem cert_49_44 : ClosedState 48 238 (0x80000000000000001000000000000, 0x200000000000000000700d45800000000000000000000000) :=
(br 94
(k 7 19 0x254d31ba32431c648ea1fc6d8e30d32742545d8dd1b65282ccd337c1162746d98e37c1fc599a627c2e4648e31ba529460c91721cc5a8d61543945d8c91fc3945a90225c6e8950bb37c548e32642d45d8991be2e42845c94a6786f94e18e34c394638f61e43f8598e512e3848b06d98e4d85c8db28c37ca70e11162e4a92b437cb1)
cert_49_43)

set_option maxHeartbeats 8000000 in
private theorem cert_49_45 : ClosedState 48 238 (0x80000000000000001000000000000, 0x200000000000000000700d05800000000000000000000000) :=
(br 102
(k 7 19 0xb7324658678c316e4c8648e518e32c810d31724e8950cb1ba1fc6f89519e2e4910c318e2c4648dd17237c4395218e5a84d8d3152578638c315a2a44891209b324588dd1062545c8d329c08f2a45886b32c578c914e2446991a1962dc698e516a29c5c93e0d32b45a8dd2845e85b8cb0da1ec6e8b919e5d8e3)
cert_49_44)

set_option maxHeartbeats 8000000 in
private theorem cert_49_46 : ClosedState 48 238 (0x80000000000000001000000000000, 0x200000000000000000700d01800000000000000000000000) :=
(br 98
(k 7 20 0x2d47185892e15a30c8f11237c30c648cb16a38c9907295a2d471825ce52646691a16a4e85a8cf18e488618e328430c639b62e437cbd0df27c37ca50478cd1166589f1122e45e8e30e331c37ca50e32c4a9030ce52b4a708d19a2f45389f12e1fc719760c92b4af)
cert_49_45)

set_option maxHeartbeats 8000000 in
private theorem cert_49_47 : ClosedState 48 238 (0x80000000000000001000000000000, 0x200000000000000000700c01800000000000000000000000) :=
(br 104
(k 6 20 0xc911233c4685514a2043f8b11060d32a45993e13e4a8cd1b66582d49f12a244578a50b32c413e4a8db1922c4750c9166508cd2dc1223347296e5386697a19229417a4086b11e294468c7152698e116a518c5)
cert_49_46)

set_option maxHeartbeats 8000000 in
private theorem cert_49_48 : ClosedState 48 238 (0x80000000000000001000000000000, 0x200000000000000000700801800000000000000000000000) :=
(br 106
(k 7 21 0xb115a1022c47087329c2ec5c8e120c1c24188b18a32c3a95219636c678fe19a34c5c8f612a2e49912e19634c4490e1b6334628b123c34c4489915a1be4b84c91a1be548872cc204708c511229c5e85d97219a2e4a927c5082e4d31522644789d18a36c7094a06d81a698bb0cd2c459871102384508972dc0db29cd33241062dc5386b2ec5988b1922c4628971ba578d1)
cert_49_47)

set_option maxHeartbeats 8000000 in
private theorem cert_49_49 : ClosedState 48 238 (0x80000000000000001000000000000, 0x200000000000000000700001800000000000000000000000) :=
(br 107
(k 6 19 0xd5334698698e3214568cb0d519629c5791217a2dc4a8b115a24c6a8af2644f8971462d4508a51863846e8db)
cert_49_48)

set_option maxHeartbeats 8000000 in
private theorem cert_49_50 : ClosedState 48 238 (0x40000000000000001000000000000, 0x2000000000000000007811bb82000000c000000000000000) :=
(br 80
(k 6 13 0x3146d9be2dc2dcd50629c62dc6d8871124f86a88918a374af0c50d52dc3149f2ac29c5786d93e1ec4d88b1262d46b952334334628b717a374488a92b410c6e8ad0bb1ae5c8b1156334a5)
(k 8 20 0x2f437c5886a92a5d8dd1360e13142d46e97a2544996e0bb1266d8e31623143847911253825c5a8932e43b89b0db254538dd18a224af0d50f62244c8a71c66685c8890f63345b8e31621b6498708ee176334718d71125790607911a3744b9b61ae2543b88f3845a88914e2c44186e9c60e118a5b8d51c629caf2042e45b8930ee0e33546d89b2bc24c5388d13a2bc891ba0af2dcc506a97235c708a716238ccd2ac314374db0d519a7089b0df1ba36c6295616e36cb51ae5486b8d50d52bc6e86b99a3142bc4c89320c354628df2c41266d8b70f622c588c51be35cbd0578c519a6d8d51ae5495a10a314578354af1261e4b70c529c35c629521b6568718d72f438ccd27c2544d8331aa0d5214b91ba2f45a8cd0dd1b67187196215e1444f86f11a2c45a8d72a4a5))

set_option maxHeartbeats 8000000 in
private theorem cert_49_51 : ClosedState 48 238 (0x40000000000000001000000000000, 0x2000000000000000007811bb820000004000000000000000) :=
(br 63
(k 6 20 0x579c2284498dd027cd52e4548e10be2243d89714e2bc498dd36c588d714a14e5e82345e9aa15e2e4b711e22c4985c8b718a4f85092e7189b)
cert_49_50)

set_option maxHeartbeats 8000000 in
private theorem cert_49_52 : ClosedState 48 238 (0x40000000000000001000000000000, 0x2000000000000000007811bb820000000000000000000000) :=
(br 62
(k 7 17 0x35c6d88115e2dc6e8c517a24c5385d85e9722bc488cd18a3748905e8932e42ec6291229ce113612e27c498a71561c2668dd18a2f44d8f21b635c2ecd505b9b66686a8f21aa7090609b14e6d8dd18a37c6b9521ae2845785b89b2f4e3)
cert_49_51)

set_option maxHeartbeats 8000000 in
private theorem cert_49_53 : ClosedState 48 238 (0x40000000000000001000000000000, 0x2000000000000000007801bb820000000000000000000000) :=
(br 108
(k 4 9 0x5c89b0fa21c708dd0ab16229c4d8dd284528d7)
cert_49_52)

set_option maxHeartbeats 8000000 in
private theorem cert_49_54 : ClosedState 48 238 (0x40000000000000001000000000000, 0x2000000000000000007801bb800000000000000000000000) :=
(br 89
(k 4 9 0xdb37c38cb70cd2b4588719522ac708d9)
cert_49_53)

set_option maxHeartbeats 8000000 in
private theorem cert_49_55 : ClosedState 48 238 (0x40000000000000001000000000000, 0x20000000000000000078019b800000000000000000000000) :=
(br 101
(k 7 19 0x5a8558db204388558df16a35ca90d510e38c4b8f216a448548891b238c4a8ab2443545b8488af2ac0f25599a5083c87b102224458971b221c6f8b523c25c6b8e324c25c498e32f42dc7193206b89a1c40d2b42bc5a8871ae354bb0c50931b65b8bb15a19a5e8991524e82ace31b22d46b8318b52845d8bd1322b4254a92941b64887910e2645d8d915e294b3)
cert_49_54)

set_option maxHeartbeats 8000000 in
private theorem cert_49_56 : ClosedState 48 238 (0x40000000000000001000000000000, 0x20000000000000000078009b800000000000000000000000) :=
(br 104
(k 6 22 0xd52b44a8b72ec488a90709621dc6295e0832ec5b88d1ae458811121ec6e8578d729c3545393a1aa5089f14a3346c8374498d92dc5296619a294cb)
cert_49_55)

set_option maxHeartbeats 8000000 in
private theorem cert_49_57 : ClosedState 48 238 (0x40000000000000001000000000000, 0x200000000000000000780099800000000000000000000000) :=
(br 97
(k 7 21 0x1be32c6d89f0df1964a8658db12a4882242f86f18a658930fa35ca90718b937cb30498d737c658bb1664e86d8c51562148d04289316a35cdf19619627c9d17609732c8d2647084188d1c2172558559122cc3847f08527c5a95a1323844489d1c621ccd0ad0fa2cc6689f0ee36ca50a50ab1c60ac1e8db19a25ccb0a500e1dc5986912a224668e1264af09d102294274cb34410235c528ab2b4a705585d32cd9)
cert_49_56)

set_option maxHeartbeats 8000000 in
private theorem cert_49_58 : ClosedState 48 238 (0x40000000000000001000000000000, 0x200000000000000000780091800000000000000000000000) :=
(br 99
(k 6 14 0x5c8dd2dc5e88d0669962dc5c94229420c5c8d12b422c5088313624c7194e16e3744095615a6186e8d11c62acb31c2166384b1)
cert_49_57)

set_option maxHeartbeats 8000000 in
private theorem cert_49_59 : ClosedState 48 238 (0x40000000000000001000000000000, 0x200000000000000000780081800000000000000000000000) :=
(br 100
(k 7 25 0x1a4618591024386f0ee4e8d51c606193a658df1724b8d10df29c3845391e1a2528428bb18a2f49f09f18a23c5c8d9126578658931c223c6a95208932cb31ba04f97229c3d8dd14a6f8478491c6294cb22c1ba5d8e32c409732cbd1762c4528d51722bc3549f0e32a46c8dd284668c7)
cert_49_58)

set_option maxHeartbeats 8000000 in
private theorem cert_49_60 : ClosedState 48 238 (0x40000000000000001000000000000, 0x200000000000000000780001800000000000000000000000) :=
(br 103
(k 7 20 0x37c990e21e4354890fa3446e88f0c31ae32ca508914a1e4498d91ba5086b8af1ba4d86189b1ae224508dd2741b26588d1ba26c5d8d714a4384388f1ba1965286193635ca90ab1ae3646e89b2c41a43e8a510a3746d8ab0ab1162bc2987b2a46c8871362c4b30c31323546d99a0af132294cb16620c4485291e284588dd18a648688dd1b6324c7)
cert_49_59)

set_option maxHeartbeats 8000000 in
private theorem cert_49_61 : ClosedState 48 238 (0x20000000000000001000000000000, 0x2000000000000000007c003d800000000000000000000000) :=
(br 94
(k 6 19 0x3646f86f92a0ab1ae6c93e1be4589306f9ae2cc708dd0ea2e437c9513e2d4a51360dd3646f89313e2e49906b8b737c9d0d91be354a30b714a3743e87f13e2e44d8d72a41762ccdf284374578e11ae588cf)
(k 8 22 0x1aa5d8b73644981aa374a934c6c95e1a64e86a8dd1666886e8d71a2354a104e9ae23c5982acdf374b10df30c37c34ca10d51ae374a90509aa36c688d72543a8e12e41aa4886f9862bc35c348a317625c558af132274b70b71aa7085b9ba1762844e8dd0ea2c46b8354d32bc7097236c850558db354708c31a21261946d8d910a5b8b91624186c86c8ab1c25b8dd1661265c8c30b912623c6189d0d93743649f2c4254618d12bc8106a9a637c6c86f94e26c6e82bcd31b237c6a8db2cc37c499720dd34c688911b635ca10698d91665b8df1ba1be5c96230ca501c457889294338991ba20c6d96e2ec508a906a9a65c8c31fc0d11e4df1b2186508578d934c2846b8af1ba1d4418951b6384b90619be2dc37cb91060d90e6234518e12dcd72c47d0d91be30c6a8b91ba1be2ec910c31aa508688b725437c30ca114e588db2d41266f8d31422c4cf))

set_option maxHeartbeats 8000000 in
private theorem cert_49_62 : ClosedState 48 238 (0x20000000000000001000000000000, 0x2000000000000000007c0039800000000000000000000000) :=
(br 98
(k 5 16 0x1a625434c4a9321a64f88f13622c4b8a50d91a65186a94233c142519621b23746b9521b25a8c3)
cert_49_61)

set_option maxHeartbeats 8000000 in
private theorem cert_49_63 : ClosedState 48 238 (0x20000000000000001000000000000, 0x2000000000000000007c0031800000000000000000000000) :=
(br 99
(k 5 11 0x1a22e4df1462442e4b30d32dc2845c9522d42dc518a516a5e8e1)
cert_49_62)

set_option maxHeartbeats 8000000 in
private theorem cert_49_64 : ClosedState 48 238 (0x20000000000000001000000000000, 0x2000000000000000007c0021800000000000000000000000) :=
(br 100
(k 6 12 0x364b70d914229cbb1ba1b2548354d918e214b50c71a6478628d71aa2dc6e86889327ca30c709d0a23444896e154bd0d333c34c8b)
cert_49_63)

set_option maxHeartbeats 8000000 in
private theorem cert_49_65 : ClosedState 48 238 (0x20000000000000001000000000000, 0x2000000000000000007c0001800000000000000000000000) :=
(br 101
(k 7 19 0x588c319e3145e86a8c30fe33c6f8bd16e192469520bd37c6c92a05e9be3648715225c4a8c50bd27c6a8db28c3746f83c95630c5e84896e528588a512e2dc678bd2641ba6f88311a25c618a91aa36c8b0628a31ba6c8a10c52a46f8bd12a264619120d134c6c95e18a23c4c8b11422f46f8dd2ec05094a26c9f1062dcc50ea2445e8db1be344c7)
cert_49_64)

set_option maxHeartbeats 8000000 in
private theorem cert_49_66 : ClosedState 48 238 (0x10000000000000001000000000000, 0x2000000000000000007e0007950000000000000000000000) :=
(br 106
(k 5 16 0x5e89d12e37c6e8d111623c668a70cb2ac4c8d702f40d34cb70d91be4f885)
(k 8 22 0x1362343e8831a222c518871ae1961263643887d2944b8a32ec4a8dd06c8971ae3749b0d728c688659161964188f2b4274324518bb15a19c6c94a2543a88712e5982144b95a2546e8a31b635c648a91fc1b62cc438971a2254568d91ae6f93e04e9be598dd29c24c6c86b8ad12a6582a46f99e5981ae56976428a7136374ab06e89f1b63444285999e35cd31b257815a2947713a1fc2b936344658dd0bb14a4784d92a19c0db19cad126274548bb1a25588706e8d132c568d909d33c4c89b10e57834cad1be2944789510e374558bb29ccd0668a929432c890df27c3346d12634c19a448830da1e44989923c4b8c91ba1a637cb32dc2ac5982b4670be5287710e19224c558cd2dc4d8dd0dd2a434cdb06e96e578d90df16e3446e92e0b734c6c93e1262546d8850b71b65289b0df2b44b89f1ba5381a23245599629c599be334578d3274bd))

set_option maxHeartbeats 8000000 in
private theorem cert_49_67 : ClosedState 48 238 (0x10000000000000001000000000000, 0x2000000000000000007e0007940000000000000000000000) :=
(br 88
(k 6 14 0x6f9b224c28c6c8d30ee354851ba1b26b8478d51be528364cf1661be528931ba35ca715e1ae354b70d91ae344568d527c2ec3b89315a3344d8a715e374bd)
cert_49_66)

set_option maxHeartbeats 8000000 in
private theorem cert_49_68 : ClosedState 48 238 (0x10000000000000001000000000000, 0x2000000000000000007e0007900000000000000000000000) :=
(br 90
(k 5 15 0x16e538a312623c6894a25c368d51663741262ccdf274578db)
cert_49_67)

set_option maxHeartbeats 8000000 in
private theorem cert_49_69 : ClosedState 48 238 (0x10000000000000001000000000000, 0x2000000000000000007e0007800000000000000000000000) :=
(br 92
(k 6 19 0x1e4418b537c19c3c87515a28c5d8b51ae6c8931ba2bc5b8db0df26412a2b4df16221c458d11ba2bcbd1360d119e6f9920cf37c9d)
cert_49_68)

set_option maxHeartbeats 8000000 in
private theorem cert_49_70 : ClosedState 48 238 (0x10000000000000001000000000000, 0x2000000000000000007e0005800000000000000000000000) :=
(br 97
(k 5 14 0xd515a15a4c8cb13628c6d897033c951a2668bb1ae354ab0cd2bc5986696a0d5364b90cd1b22ccb1)
cert_49_69)

set_option maxHeartbeats 8000000 in
private theorem cert_49_71 : ClosedState 48 238 (0x10000000000000001000000000000, 0x2000000000000000007e0001800000000000000000000000) :=
(br 98
(k 5 16 0xdd19636c6199a3643643f88d1362bca5172079364970658c33349d13e344518d509d1ba5a8b1)
cert_49_70)

set_option maxHeartbeats 8000000 in
private theorem cert_49_72 : ClosedState 48 238 (0x8000000000000001000000000000, 0x2000000000000000007f0001fb0000000000000000000000) :=
(br 86
(k 7 17 0xb634c688a30d11a628c8b18a648314c914634c558b51ba35c9b09b36424c6c8d31ae4c819c6e99220c458d31a235c8d0c912234c324cd1323646e94e09711231cc9186344558d927c18e4c8dd1561ae31c9f0ea0a3324d10c72342b94219a33c3186f1ba19a558a107527c33cc50d928c6b94a0a112630cc910628c6c8911a22d4668891ba35ca9)
(k 8 19 0xc512632c4f8db12e33c6a83b8d70d128c6389519a3744d89914227c6a8db2d46c80f21a4cb14634c4888f344678891b21ae4c8db1aa0d732c6a8c313e23c4c8d31b6364a12ac3641944d8890b63543d88b3146d86d8c92841923646a98a36c9f06789513e629a65282ac438cd344374d906a87d31cdb0c919a354558d927c156254528750d127cc716a36ca10c91b236ca31a653811e658933244a8831b60cb314c30b527c1e44489314e2d4688dd2846a8618cb2ac12e648db29436c558c31aa374a3083156294468a109b1aa1965287d1064b89f10e6c8688c91ba30c6a99a35ca9))

set_option maxHeartbeats 8000000 in
private theorem cert_49_73 : ClosedState 48 238 (0x8000000000000001000000000000, 0x2000000000000000007f0001db0000000000000000000000) :=
(br 93
(k 6 18 0x11e26c658d7186204678d50d52ac2144d8d729c324a515a1a223c678ab1aa3386d07b14235c6d8a5156354b508f1a233c558d52a4518dd)
cert_49_72)

set_option maxHeartbeats 8000000 in
private theorem cert_49_74 : ClosedState 48 238 (0x8000000000000001000000000000, 0x2000000000000000007f0001da0000000000000000000000) :=
(br 88
(k 7 24 0x1921b4688c732c1a24e8b52144687919a2942546286d14a374a11b20c50bc204669864d86586287b284528dd1b2518d31aa1a212a31ccb11e26c2b8d52ac1a6688dd2ec3246586d18a34c518d91aa4f834462996364a90558cd1a6508851b226ca707d1021dc528571863144e95a1aa30c628ad1764c8558d51b234497)
cert_49_73)

set_option maxHeartbeats 8000000 in
private theorem cert_49_75 : ClosedState 48 238 (0x8000000000000001000000000000, 0x2000000000000000007f0001d80000000000000000000000) :=
(br 89
(k 6 17 0x204468ab1aa30ccd1963741aa668dd1a61d4a104999a20c658db2a433c910cf106244569b21aa5186d8dd29c354528911a626c569622ec354658a514e2c44e89b17634c9f)
cert_49_74)

set_option maxHeartbeats 8000000 in
private theorem cert_49_76 : ClosedState 48 238 (0x8000000000000001000000000000, 0x2000000000000000007f0001d00000000000000000000000) :=
(br 91
(k 6 20 0x1466889b13e364628b111a35c1e4338ad176374459021a24b8db06d16234c5d8dd294374a70cd2542843b8b113e15c568a71ae34c6d93a1423644189b1122d44095618e3346e8d30c92ec930db1ae54824ccd18e364b3)
cert_49_75)

set_option maxHeartbeats 8000000 in
private theorem cert_49_77 : ClosedState 48 238 (0x8000000000000001000000000000, 0x2000000000000000007f0001c00000000000000000000000) :=
(br 92
(k 7 17 0x6e8c90bb1064c8688b31765882f8c71ba23c6a8b330c374ab16a42831cc90c91ba4c8618d22546a83793e1765594209530c4189119e19e4b8a71ba162408a318a344d90b319e2ec558a31b217633c950d91922ec9f294192428d90c61ba528992b41866c8cd1a2548428d90c929c508a51562ccb7)
cert_49_76)

set_option maxHeartbeats 8000000 in
private theorem cert_49_78 : ClosedState 48 238 (0x8000000000000001000000000000, 0x2000000000000000007f0001800000000000000000000000) :=
(br 94
(k 8 23 0xcb27435c9719e354398cd18e2646c8d306892225434873132364638d512e5186289712a1c45187716e364a50d3146354b903287319a2d46388d32c688b713234c324699462e46a9420cf3446c868972354a704a9a22943443192212c328d51463343a8711062e4538668a31a62e4a118e364ab0628c92942143686b1065589919e354324a70992d4519761563346a8b714e2ec274931b235ca90d119e29c638970c91a24984b9463642e4ab0d12845495a1461b46a87712231c628668d332c354bb0c52a4b106699e2c4468cb1262d45085a8d51725589715a2dcb3)
cert_49_77)

set_option maxHeartbeats 8000000 in
private theorem cert_49_79 : ClosedState 48 238 (0x1000000000000, 0x2000000000000000007f0001800000000000000000000000) :=
(br 111
cert_49_78
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem cert_49 : ClosedState 48 238 (0x1000000000000, 0x200000000000000000000000000000000000000000000000) :=
(br 95
(k 0 0 0x0)
(br 96
(br 111
(k 0 0 0x0)
(br 115
cert_49_3
(br 113
(k 8 24 0xc931c3b4a31162dc36c9912a354294468d116e20c4a8d525c354678ed18e36c4a96a11a2545b89713236c8f05e8a31d6294c912620c31cb512a4d8648eb16e2546a8d11b62946993a1422dc758c91b67286d96616a2943f86f1a2174438e516e3544185093a5383f88f1422d46a89d0a12cc67986196284468c911e274698950ed33c5b8bd2a410e3646588d1da4186b1b61b6498cf0b528c20cb70830ea5e89b2bc33c658751061cc758c30c319e5a8bd1da18633caf2c40c728cd31d633c5b8971ca1425a85b8cf1064d98a0bd2dc20c970fe23c679c20e530c648bd19e1662bc8d0cf17a428e11b61b6384438bd1ca4a89d18a344e90438fe3ac5a8728c710e314538e92844986d95e34cb9)
(br 108
(k 8 22 0x35c4d88f1ca33c33c4c8850ea30cab0cb19e3b4b518e0cf1ae2f8768ea518728d716a34c6386b8cf13e5192a18633c7684191e1ca558c716a28c4f9421ba384688e91ae5e83846888f156728ed12634c3b4c70e62d45186897a52817c8116a1a44c8ab14a2c4478bd19233ca707d0da3946786391e2ac4986794e568438b51d21da4d87d1a229c6485a94230cb30ed19e2b4538b31c21023b49f0ed294689720c3394749b60a513e2c472871146768d11b62e4698d72dc3846b88f1ba3a4c50c51a62f4378b111a1664a8598b9186508cf0b331cd5)
(br 106
(k 7 23 0x35cdb1da3846293e274344970eb264398cf18618a344ab0e11ae30ca90a112a30c688a929417a758c719e374a70dd14e2ac688891ca1e46d96a18a3b45589917a30c538dd19e5786e8d71062dc769620618b527ceb1b63b4578d11522c4538c72cc1da5087695e1ca428a71ba5c82cceb1ba36cd304f96635c618dd1b629cc9)
cert_49_12)))))
(br 118
cert_49_21
(br 117
(br 113
(k 7 20 0x6787917a2ac598c70bd21c528b113635cdf0df1662c46c8d31ae2d4a305393a22c698d923c1b233cbd1ae578558bd0de2d4c50d315e2144e88f11a37c5a8c713e18a4a96e0d93145c8b117a27c618df2ec1ae27c638d92dc588a517a6481226f89b1a62645d90e23c468c315e25c5b8c71b2324cb)
(br 112
(k 7 24 0x30c6690e34c6f8cf0bd0d23645d8dd29c1664388f17633c618fa1be2c4930b32241aa538df19e3745d9561764b86a94617a578678cd1ba4d81d45388b0ca5e84914623c6f86a9622246189b1a62bc9f0cd1fc30c4f86193a224428d92b437c6e8b30b32542ec7d0cd2245694a09728c388bd12a354668dd19e6284289b19a354658d316627c4996e15a16e4f8d918a6484e96a17a37c6e8c31921922f4568dd22c5a86f8b7254b9)
(br 103
(k 8 26 0x772f4a71361be5287d1ae2344c8d91e41a2538951ce1ac418931361be408990a512a1142b97235c448cd22c1a25e8d9172578688b930c23c6b8a508226c618890da1366f8cd3143a46b8a713223c2e8950d121c5d8af18624c9d0a31b23444788d18a2bc529421a21dc4e89b18a35c669562d40db37c749166386b87d14e26c478c313a2d46685398a2947396215e214318a710236c749a60bd1465886d0aa25c6c8af18637c5a82546190e2bc748bb0ee4e83f8c3284cb)
(br 101
(k 8 25 0xb11b20695a3345d8d50568d519a588d90e22ec488e927c3744388f1d239c7d0568b11e46988b2041763c88b16e0b122cc72341763c839cb122c2c47d2543647487f1263245d92e0cd176364950b727c334810d519a39c7d1221ba4c8d32cc01a568e71662444989b1ae2ec890639ba1aa31c9f17611631c4c92a3a426c9719a5e813e0695a324328891d223c6e8bd09f25419a5b88f13e5987d0e234c9d16a0cd2c46a8b513a2b45d86387f2cc1fc668d71763e86b91a18e5b81e4bd1d235c638b715a2c49f06e98e21cd32843746489f11e25c738b51b2354a30b10da2044a8bd14235c254dd1766f86b8dd09f1aa588811b25782cce71aa21c5a839cb310e4e8334b31ba498970d927cc3)
cert_49_30))))
(br 116
(br 110
(k 7 20 0xa67287b0bd1964989b0cb19e2c4648c51fc4a8971b21726b8a30cf29c394ab0b50b51ec4d8b119225c519662b41ae4d83249b114328598d7234234a1122224568e11964285e8931963641d4d715a384599020c514e2acd930c6a8db)
(br 109
(k 6 17 0x18e3645e8b71a626c364af1c233c34c5b91a17a28c4b8af1c233c950af19e2ec648e12b40f22443894e274568bd19623c5b89b192384c50bd16e2bc468e10c72b4719521726b8b3)
cert_49_40))
(br 115
cert_49_49
(br 114
cert_49_60
(br 113
cert_49_65
(br 112
cert_49_71
cert_49_79)))))))))

end Case48

namespace Case49
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 49 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 49 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 49 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 49 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 49 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem cert_50_0 : ClosedState 49 238 (0x400000000002000000000000, 0x10000000000000000047560a000001000000000000000000) :=
(br 101
(k 6 16 0x3e86b8df1a26687588911e324678de19a1b44e8d126c35c6788711e37c8307492a1b46486510e3446b9720e6106324eb0ae29c748cd2fc2e45f8cd08716a2fc2b8cd142759462945b87595a172558db)
(k 8 26 0xa11a207726c5f89f0fe1a24b895192758b501dc9b10622c3f89717e758204cf3345a95e29c6b9d20748e714e6889f0ea3244989d1725f80ce15c439a27595e1d65982049b0aa1a44b8950eb1a2324bf11e2cccf0eb2c42cc348b9142056738a736c15e26c5c8b31b67594a2a4a30e719e25c3f8b10cf1a22c4a30518b10aa25c759721a24a8850ea224678e70ce4583f8c920c668d70d124c3acb308b09635ca51d26f8758669b63243589d16217220c2e4a716a24c5985c8e2214448a914a1126b85893a6f9561d205295e2fc549d66d8d703b89b13e1fc529d635c749a204d95e37c5f9d62a4678679ce5181726f97e344478a710a27c4d8a512e35cab1422ccad06b99233c334e90cd26435ca90459be33455871132518a11b61d22e4af2dc0eb12e1ec4f8791ce7499e2a4588db0db132598d714e1b62cc6b95e2b41d2679be1d62246b8df19e6883ac518a7344528cd2acbb))

set_option maxHeartbeats 8000000 in
private theorem cert_50_1 : ClosedState 49 238 (0x400000000002000000000000, 0x10000000000000000047540a000001000000000000000000) :=
(br 105
(k 7 17 0xd11921a2738eb0c90c91fc6786795a518a90cd19e6d86496e1b62dc6b8a919e334bf0d10811ae344e72240bf344679d62ac4f8b7112528758db19e35c669620b719e7396a0e62bc528cf1d623c5b8cd17e36c93033cdf1a2448a91623346d9761261a2568bb16a36c14cb7192334a10d11723accb)
cert_50_0)

set_option maxHeartbeats 8000000 in
private theorem cert_50_2 : ClosedState 49 238 (0x400000000002000000000000, 0x10000000000000000047500a000001000000000000000000) :=
(br 106
(k 6 14 0x6f8cd1b61ae344468db2ec37c6892e0db3346f93a0d12cc2cc4f93612627cad3ac3ac538bf1ae36ca10df1ae3345c9521762a46b8db1ce2e45f9560a13accb0758e725c678bb15224c6d88f19a32c5f9a60bb39cb7)
cert_50_1)

set_option maxHeartbeats 8000000 in
private theorem cert_50_3 : ClosedState 49 238 (0x400000000002000000000000, 0x10000000000000000047500a000000000000000000000000) :=
(br 72
(k 7 17 0x468b50bb0ea2cc4f8ad3ac1be7587d112648a91422dc0be5587f12e324688a30df2ec4e9ce1d62ec4e8b713e23c508a93345887588f10626c738b714227c4e8cd3541e44785f1661443685a8ea2944988d0d510e264698cd1362d4eb15a2dccb0b31a209d3ac699ce1fc668d51966d8cf)
cert_50_2)

set_option maxHeartbeats 8000000 in
private theorem cert_50_4 : ClosedState 49 238 (0x400000000002000000000000, 0x100000000000000000475002000000000000000000000000) :=
(br 99
(k 6 21 0xd32dc458648b71564d8cf1d6738234509ce3544f8ab0e72dc3888910e2ec528cf2b46f827c699d6658658991be3244489712634c6a8cd2fc5387588714629cb906a9d6578d7)
cert_50_3)

set_option maxHeartbeats 8000000 in
private theorem cert_50_5 : ClosedState 49 238 (0x400000000002000000000000, 0x100000000000000000474002000000000000000000000000) :=
(br 108
(k 7 22 0x2dc6d8d10d70e63445a9360d72dc5f972176588ad19e1d22dc5a8758de2ec9f0bf23c33c6f85d15a1bc5b8758e92e4688b525c2fc6a88b1b61545a94608b1d6748d11b652836c5d9d22fc588cf19a538334e910e3ac4f8cf15a0e935c6894a36c3444d9724a86f8970db17e21cb91462d4528a72743ac5d89b16a23c4b89f16e294ab0eb1ae648558eb13e2dc679220ce638d3)
cert_50_4)

set_option maxHeartbeats 8000000 in
private theorem cert_50_6 : ClosedState 49 238 (0x400000000002000000000000, 0x100000000000000000470002000000000000000000000000) :=
(br 110
(k 7 20 0xa13ac3ac738db31c478990759963a45b88f22c598758e91a24b82fceb2940f227c5f8b90e2758c716e33ca305189f10e25c5f9d64a8758e917e36c7386d8bf2946b8cf2a4538698eb1b633cb50eb1ce29c5285b96a32cab0eb18e2dc5c8d31522acaf1920ad1a2264eb08b3a4678d318e6c83444f8af12a2a4698a51b2758e716a33c91)
cert_50_5)

set_option maxHeartbeats 8000000 in
private theorem cert_50_7 : ClosedState 49 238 (0x400000000002000000000000, 0x100000000000000000460002000000000000000000000000) :=
(br 112
(k 8 24 0x10e2344a8ce0892fc4991620c648cb05b84b1ba17c528810d21cc4a91213e2549334c37c389d636c156354cb17226c398a10c929c4b8e71a636c9d0951263ac4e8d315a344658db21434c6f8b910e1be568bf0e63ac6d85c93a26c374a52a42843d89f12a25c558dd1ce3ac4e8851b65a8e90971d637c3a8691a61966a8bf1a217e34c6889513a4485b9360a12ac6a8a911223c4e94e66821c2b9be1b43b8e716a17e3544e88f16a344851b61be668e90e92a437c6694e58827c4786b224658c91260b3224689be39c5a8eb0a11ce4e85b8df2a4668db0d31be5892216e37c558d10ab1cc3c8eb16627432c7493e29c548e71ba5d80f6538530ae2c43788311223cdf1aa34c4f8eb1762d4d9)
cert_50_6)

set_option maxHeartbeats 8000000 in
private theorem cert_50_8 : ClosedState 49 238 (0x800000000002000000000000, 0x1000000000000000003b60064a0000800000000000000000) :=
(br 105
(k 4 12 0xb10f62d46689f1b231c679da35c6a8e5)
(k 8 23 0x63972518394a11766a88d1ae1721446b992146668649961766f9260cd3b4448bb1ae4382e4539aa2341122e499136234508c91aa769a20cb17237ced1ae3947b0688cd176274649da25c6b92a19a2ec7296a1961ca648a30ed344a50c90cb3b42846389d364288d116a35c9f07688d142688c90c91cc3249b07b1361946587510a5c8448d11422644e9b21a21b25c94e04a9be31cd11b25d8728671962bc3a86493a172114368711be398729162ecd50e53341da6a8d11963346c93e1ca1d4649ae5583988919626c468c90cb1b2538950ee1960ae19c3b87f0aa6c8d1176214ed0c914e26c6c8a13943646892e1be26c408af1762547293a1be5286896a35c0b93b4d927cb10d11ca2845c89f18e35ca9008c3988514e32c4c8c73645d8a50cb27c5187b3b4ad0d91761965a8950d91bc1ca6586f274364728d722c2a88d1463244d8cd14e1ca548d10e525ccf))

set_option maxHeartbeats 8000000 in
private theorem cert_50_9 : ClosedState 49 238 (0x800000000002000000000000, 0x1000000000000000003b60064a0000000000000000000000) :=
(br 71
(k 5 10 0x1a23244389b1a6364334930d9162558208d9102114298b5196728ad)
cert_50_8)

set_option maxHeartbeats 8000000 in
private theorem cert_50_10 : ClosedState 49 238 (0x800000000002000000000000, 0x1000000000000000003b20064a0000000000000000000000) :=
(br 110
(k 4 8 0x18e34ca315a354ed07d136728cb)
cert_50_9)

set_option maxHeartbeats 8000000 in
private theorem cert_50_11 : ClosedState 49 238 (0x800000000002000000000000, 0x1000000000000000003b2006480000000000000000000000) :=
(br 89
(k 4 8 0x34c548cf1ca19a394c91561ca588d1)
cert_50_10)

set_option maxHeartbeats 8000000 in
private theorem cert_50_12 : ClosedState 49 238 (0x800000000002000000000000, 0x1000000000000000001b2006480000000000000000000000) :=
(br 117
(k 5 14 0x15a35c648648d728cab10e32c35c5a8d127c5086f8ad29437c6489f1365882c4cb1ae294cf0d119e698ed)
cert_50_11)

set_option maxHeartbeats 8000000 in
private theorem cert_50_13 : ClosedState 49 238 (0x800000000002000000000000, 0x1000000000000000001b2006400000000000000000000000) :=
(br 91
(k 7 22 0x3346f8758e51da1c46a8b32741da6692a35c6e83acd92b413621c518eb1ae2acd9192254a10769b22cc6e89726437c6b8dd2a43ac6c87d1da3346b93e1ca37cb90334d91be254568a31aa768e51ba33ca70eb1ba52833cd91be1be648769262a45289f1ae588728a11d6698698d711624c5089b1be374b501a44093a29c479b234c3d8dd1d62843b48912a19a498c913227c3b4ab14a2e4cb)
cert_50_12)

set_option maxHeartbeats 8000000 in
private theorem cert_50_14 : ClosedState 49 238 (0x800000000002000000000000, 0x1000000000000000001b0006400000000000000000000000) :=
(br 109
(k 7 20 0x1be2a43ac6c8a91922e49d0d51ae34475017c9737c8d0df1aa2e4a512a33c3b4548eb12a35c5c96e1da20c5c8a9192364a70eb1b233cab06c9d63b4528a11662bc5495a1b23246a92605624c364568a90da33c6b8d13ac5c91e374274568d91522e4c70689be364cb)
cert_50_13)

set_option maxHeartbeats 8000000 in
private theorem cert_50_15 : ClosedState 49 238 (0x800000000002000000000000, 0x1000000000000000001a0006400000000000000000000000) :=
(br 112
(k 8 24 0x14206d2dc6f8eb2a43985b8df1ca4486f97224c2dc6f8a91a233c759360499be2dc890ee36c6788d1d6334769560a90ee6f8d719e34c758ed2c44f85b8df1d65a85b89714234c688cf1d61625a8cd23c1726f8eb1da2d44b8a913e4c876899142126688b51521d44f8d728c3b46d895112334334ab19e5386d8a915627c668b51463ac538ed2b4284498ed2cc1a26f8a315a3ac17c3888d1a23347695633c4f8a72ec19c4589f1b633c698eb1da2eccb04585b0be26c5387f0de1ec3c87116e728d319e3345685912e2cc408991a227cd5)
cert_50_14)

set_option maxHeartbeats 8000000 in
private theorem cert_50_16 : ClosedState 49 238 (0x800000000002000000000000, 0x100000000000000000180006400000000000000000000000) :=
(br 113
(k 7 24 0xb91a635c6c86b8db1da5887d0578d33b4448bb14236c6c90e25c32c508b51b63d88f0b51da34ceb1ca1421ac6b8eb10e2b46d94a17237c6c8758de1f44e8458d71724982ec8b2545285c8f60f6364b52641d63b4ad14a3949f0ad15e2e46d8971ca6e8658db1d63646e86c8dd2bc3649d09d2942ec9f2ac21c4785a9262ac4c8950d32744f8ed0991ba1ec971b65b86586d1da31cc90eb16a204478dd132284568ed2cc324cf0db1ae2ece1)
cert_50_15)

set_option maxHeartbeats 8000000 in
private theorem cert_50_17 : ClosedState 49 238 (0x800000000002000000000000, 0x100000000000000000100006400000000000000000000000) :=
(br 115
(k 7 23 0xdb2d4688c719222c32c4690a16a2cc7088b23c4f8d513218e3949d1420b924c4f89919633c116729923546e9461a2558728dd196344648708a119233c689465382ec6d9be0921d4a311627c508d118e548e30b91c628c498ab1c232c678d52b415a638df1ca2ec2ec6895238c344ab1ba578d70cb19e35c568db1761d4649d61b62b4508d71ba3ac718c9132354b7)
cert_50_16)

set_option maxHeartbeats 8000000 in
private theorem cert_50_18 : ClosedState 49 238 (0x2000000000002000000000000, 0x1000000000000000000d3804c00000000000000000000000) :=
(br 105
(k 6 20 0x1ba1646388719e2aced152304668d10559da33c578d12c415a768b11822a45b8cd2544b83b4af1d21dc688d63242bc648d118e25c528ab29c0af2a4529d23acd50748ad3b45b8cd1821da334a71923546791e1623a4df)
(k 8 25 0x830be294458b71aa2ec3a45d95e21c3549f38c668dd06488713e3546e9c63a48f0dd254142718dd26c1d66a8b51923a46e86a8dd0ea578374e31123247f05786b3ac9d2cc11e204638a53ac748951ba68831c358d13a431ce313619a374bb0c72941d25093e2ac5b94e0dd344668a713a1d63343a8bb13a2acd50689aa3744a89f18226c5594a0c73a4b30d52dcad06899a31c3446a89d14a38caf1ba0d131c771560579aa669421ba38cb53b438c142669da26c598ad1a229cb106e9d622c3ac7493e0eb274538b12dc718758e3354528c91da6583accb08d15a38c4a874976274af03042b2bc971ba1ba3b4b519a0d12bc659666782d4e31661e44a87f15a31c678a91da1da5885892e0f2668768c71526484a8c906233c719963a4df))

set_option maxHeartbeats 8000000 in
private theorem cert_50_19 : ClosedState 49 238 (0x2000000000002000000000000, 0x1000000000000000000d3004c00000000000000000000000) :=
(br 107
(k 6 17 0x16637c4c8c11120a131ca70a718e3983a4c11be3f8769461be344649561d23746f92e1125a8cf0df1c65d8429a61822cc719621423046888916233c8d)
cert_50_18)

set_option maxHeartbeats 8000000 in
private theorem cert_50_20 : ClosedState 49 238 (0x2000000000002000000000000, 0x1000000000000000000d2004c00000000000000000000000) :=
(br 108
(k 6 26 0x16a0ee224658450b22d44086b96e2ec4b8c72940ee3446394a4882ec608b5196748eb27c1ac3a88128432c6b8d119e5886593a3344a86b9522ac1ae749360953a4a71920b132c748d737c23cd5)
cert_50_19)

set_option maxHeartbeats 8000000 in
private theorem cert_50_21 : ClosedState 49 238 (0x2000000000002000000000000, 0x1000000000000000000d0004c00000000000000000000000) :=
(br 109
(k 6 17 0xeb176204688b719237caf1b21c6508a703049716e668df2c41d6374af05b9d6508a71aa5686a8ad32c2bc5d87b14a38c699da18e304d70eb1ba32c438a71aa2944d86a9da35c8d)
cert_50_20)

set_option maxHeartbeats 8000000 in
private theorem cert_50_22 : ClosedState 49 238 (0x2000000000002000000000000, 0x1000000000000000000c0004c00000000000000000000000) :=
(br 112
(k 7 21 0x33c718d13346b8d50cb1aa4e8338771d6568718d11d64c86c8d126c2844b8d91462444c8d127c7485b9da10a364bb0b719a38c6a9820cd2743c8850cd23c354c11462ec6b8ed2ac3b45d87712e3044a8811d235c6791a13a2ec718ed2d4334768b71a62d46086993e344c90ed19e2d4b30e31a6364db)
cert_50_21)

set_option maxHeartbeats 8000000 in
private theorem cert_50_23 : ClosedState 49 238 (0x2000000000002000000000000, 0x100000000000000000080004c00000000000000000000000) :=
(br 114
(k 8 26 0x166428cb03e8ed2cc2e8c719e1963b49b2943b46788722432c8b0b316a16a468df2640f26588503c99616cb32544b83446f8e3122224638ed1ae4293e0cf32c32c6b90a27c7694616614a658cf274192658df18233c5484d0ca1164a87193635cab06b8df1da38c852ec11a6594e12231c748cf1520cb3249903b1521cca712a38c5d8659561a24b8648ed1c65a95e099182658c910e33c768e333426c4f8a314e2ac4b86f13a324d90e312e29c6c88112a2346b84694a6d813a518bb1663445f19a7084b87b18e3046686596619a538e11da5b8eb)
cert_50_22)

set_option maxHeartbeats 8000000 in
private theorem cert_50_24 : ClosedState 49 238 (0x2000000000002000000000000, 0x100000000000000000000004c00000000000000000000000) :=
(br 115
(k 8 23 0x518cd2b4578e30bb1c631cc10ed19a2c4790c11c62cc748b12043349b08b18e36c3b8811664b832cc10d23b43c8890c115e568811562cc698db2543043c8971462bc6f8eb15a204598db1d24c8588991da38c32cc116626c6f8d32742c47587699a34c6d9421822b4418d71da2842745d9c62c42c4408d31da578db166538258270d22b43b86f1be264408eb18e34c598d71b65486d8e3374284588a712e374518af0fa19a4a860952264598db196648608ab1d621c4e8a9116166448a30ab16625c4e94e26ce50a315a3b42b4a71920cd2c44c8ad192658649ba3a46b91a182324478cf15a284e1)
cert_50_23)

set_option maxHeartbeats 8000000 in
private theorem cert_50_25 : ClosedState 49 238 (0x2000000000002000000000000, 0x100000000000000000000000c00000000000000000000000) :=
(br 98
(k 8 28 0x37c3c8b70e5204418e71aa0d919639c9d1aa5386f8a21aa324a90d92845686c8e50d529caf05f16e3646599a2c435437c8311a3344e91e1be2dc668d91c228c39c8f14e1c26a92e29436c65832cdf39c468c91aa384749661aa688394cb14a264568b31a2354ab0b30d51c225c738d9204588709061aa3641f87f294294a9156758758e119a37c4f86a95614e548758e12b42bc738d52743549b0eb2845297602f9ca3ac588b31761d44790a284658d51ce344e30e71c6384758df33c1aa5289f14e254648cd17636c728748eb2b4d30e71c636c699ae0eb364658659221223ac6595e34c558cf1b638cdd)
cert_50_24)

set_option maxHeartbeats 8000000 in
private theorem cert_50_26 : ClosedState 49 238 (0x4000000000002000000000000, 0x1000000000000000000f1912c00000000000000000000000) :=
(br 103
(k 6 18 0x6f8eb08a528a918219c668b31623544f8294eb1663546d94632c538ad03c98228ced0579d63b4608a713a2cc638dd1aa2b48d)
(k 8 21 0x1d2244638bb3543a49913e42836c639ba0db3748f11a2e4699260df18e4986f97228c2ccd31a40362444f8c11726a834c749aa46827cd51ba6382a4dd10624c518c12943ac812bc508204639d237c4c831cb3234578bb1a63accd0e91ba34c37ccd0e92bc508a31762b46a9960528b934c4d8b3182374e929c36c638a50748d23ac1987b13e1d46f8a52cc3ac638cd0d2478334e92646a8334e932c50824ceb2b45396e0dd1aa759560dd14a24cd313208a378304d320c3c8518b3224294449962e46a84f8d51121aa528b90591462e47b25c2145786d90232c5c8659463548d0264773044088f1962243d8dd0822e46a94215e3744f8b9112354ab04f8b71963a45994a204478d510e569da0ed34c6081d23b48b34c4b86521c1da6991a26c37ceb0479da2cc6589b1d6668768eb28420c6987588b0fe1b46088a1e4498748d528c3ac7493629c6695e1aa2bc5389f106334a90ed2acb1))

set_option maxHeartbeats 8000000 in
private theorem cert_50_27 : ClosedState 49 238 (0x4000000000002000000000000, 0x1000000000000000000f1112c00000000000000000000000) :=
(br 107
(k 7 18 0xcb0ed19a5086f8eb23c4a85d8a50d22e49319e0d514a758ed28c3ac6e8a11b64d8334eb1da5589f0df31c3ac7691a29c102758ed1be31c6095a1da0953ac769722ec3ac5d9263546f95e0ed196558dd17229c609a60813ac768769a62acb1)
cert_50_26)

set_option maxHeartbeats 8000000 in
private theorem cert_50_28 : ClosedState 49 238 (0x4000000000002000000000000, 0x1000000000000000000f1102c00000000000000000000000) :=
(br 100
(k 7 28 0x16e2cc810621142c8870da3b4eb1be35c6589f0eb11a1944f88f0be3b44086d1ae458950348d72bc4d94a2ac4c8db19e06d1b66f93a09313e6f8579d6234971421be2344e88f0b61b44a8b310a1266589719e27c508d528c5386f8b91461be2cc6a95e254508cb34c37c5789f0ba33c518a11ae29ca9)
cert_50_27)

set_option maxHeartbeats 8000000 in
private theorem cert_50_29 : ClosedState 49 238 (0x4000000000002000000000000, 0x1000000000000000000f1002c00000000000000000000000) :=
(br 104
(k 6 12 0x758df1aa1ae478648df162354af0669da538e908f13e34c578a71b6598758ed12a2244f9761da1d6354bb14e2ccab05d8ab3acc70af10a23c4f8ad16229c598d51ae36ccf)
cert_50_28)

set_option maxHeartbeats 8000000 in
private theorem cert_50_30 : ClosedState 49 238 (0x4000000000002000000000000, 0x1000000000000000000f0002c00000000000000000000000) :=
(br 108
(k 7 22 0x1723ac6b8dd1b62ec35c758758ae36c6a8d31ba31ca50748db29493032cd70ee528e91b64a86e9320d5294758dd25c1aa7594218e3a46d8d72a43a4759460e913e6a8df19a32cad0cb19a35c508eb12e28c1d6528cd2b46091e0dd3a4a715614a35cd106e9121bc298a914e354c9)
cert_50_29)

set_option maxHeartbeats 8000000 in
private theorem cert_50_31 : ClosedState 49 238 (0x4000000000002000000000000, 0x1000000000000000000e0002c00000000000000000000000) :=
(br 112
(k 7 20 0x25c1d6678d726c4e8678cb13a1ac438d71dc748ed1b61366686b8cb2842dc768dd1162844b89d19e4f84b8791b226c6683d89b3ac4e8d528c13a1fc5c8cd3645b8cf29c304768b719e20c758d51d235cad06b9823acb10cb0ee2dc4b8eb15a29c3c9661b20ad204650659823648905198229c3c8ee19a4d85c8b714e334769161263749d1660cb3046c93e5d8d1)
cert_50_30)

set_option maxHeartbeats 8000000 in
private theorem cert_50_32 : ClosedState 49 238 (0x4000000000002000000000000, 0x1000000000000000000c0002c00000000000000000000000) :=
(br 113
(k 7 21 0x1a62149f11e33c6b8648d71561744a88f19e4587f12e3ac3ac4f8d718e5b83388b21c1a66a9523b4274709d212a2dc768cf3041ae338758d722c3ac9d1821ae548ed2b412e124548b934c7589919e35c5b96216e3543f8c11d231c5689f07590a549660d32e435c871c22dc558ad1d62742844f9363742dcc11663b4bb)
cert_50_31)

set_option maxHeartbeats 8000000 in
private theorem cert_50_33 : ClosedState 49 238 (0x4000000000002000000000000, 0x100000000000000000080002c00000000000000000000000) :=
(br 114
(k 7 19 0x851b25c8cd196136364718cb12233476942324324658658c726c66956142364418e91c65485589f1d23b46494e19227c76864956374678a90ed28c6c8a72bc156334850ed2841147495e15e5396219a688284b70ca27c769c20cd36c748e318e19a558971da33c2c47495e3447091a0b72843b84f1963447687d1562bc6f8db1ba5d8eb)
cert_50_32)

set_option maxHeartbeats 8000000 in
private theorem cert_50_34 : ClosedState 49 238 (0x400000000000000002000000000000, 0x10000000000000000002a656ca8000000000000000000000) :=
(br 115
(k 6 23 0x1ac2f87d0661d4688971162846e8344c118e418870c72b418e6087f0d624c468bb16a374a30b51a231c498751422b46e91e26c5389513e0a332cb90c118e28c418b91ec6b8cf)
(k 8 22 0x1dcb91a22b4cb1c20d132c6e8ad23c2d46b82d4cb2b46e8d122c3846b86b8a52d49b03a48d1c2638e50e1304678f60cf2d4608638cb23c688d720c32c33c6c96a35c569260679d21b4478912e4468e51823449706b926344728c129c3a43844b95a0e917c7714e20c6b8529320ee26c691a21963448d0f615a3642b49b11a344930fa2546e9761722d44686092e1a225cbb1ba4f872865982374374d92842e4568bb182364678498e11ae33cdd0c71824b8678bb1c23746b96a19e2d43788d1a22ec6e93e518374708cf30431c6b84d8c72d435c5b0fe0f633c469226586091e16a1dc4487d172374638d726433c33ca51ba2549d06e91a2246b8b90c11723d8d128c1b26587d1a22ec6e93e5586c8e50d912e2d4749461ca25cab0d927c3947498229cb1))

set_option maxHeartbeats 8000000 in
private theorem cert_50_35 : ClosedState 49 238 (0x400000000000000002000000000000, 0x10000000000000000002a256ca8000000000000000000000) :=
(br 106
(k 5 14 0x4c8d12ac5c87913e21c748ad1b21d24b8a11620a12ace7)
cert_50_34)

set_option maxHeartbeats 8000000 in
private theorem cert_50_36 : ClosedState 49 238 (0x400000000000000002000000000000, 0x10000000000000000002a256ca0000000000000000000000) :=
(br 87
(k 6 19 0x1721a2728791ce1ce5a8dd1d21aa172156374538d528c91106234438cb1d2608438e516a3a4a105c98e4e8608dd2ec1a2608e51062d46e93e1962ec3c8c113e2d46e8932943545d8dd1a24b8d9)
cert_50_35)

set_option maxHeartbeats 8000000 in
private theorem cert_50_37 : ClosedState 49 238 (0x400000000000000002000000000000, 0x10000000000000000002a256c20000000000000000000000) :=
(br 91
(k 6 16 0xe51ba1aa294748e11ba5084d8e91766c870836483224748b10a11ba5d88525c304e70971ca3749f0d91761cc708991ce3546e8890c71e4ab0e52542b47389d1ba4986c89b1aa3a4588e128c394638e91b2578d7)
cert_50_36)

set_option maxHeartbeats 8000000 in
private theorem cert_50_38 : ClosedState 49 238 (0x400000000000000002000000000000, 0x10000000000000000002a256c00000000000000000000000) :=
(br 89
(k 6 16 0x23472972214568e70d72ec3946390625c394ab14e3746a8a10cb0e92846a86593e6086589d1762144089112a3946b8a506a9825086e92e39caf)
cert_50_37)

set_option maxHeartbeats 8000000 in
private theorem cert_50_39 : ClosedState 49 238 (0x400000000000000002000000000000, 0x10000000000000000002a246c00000000000000000000000) :=
(br 100
(k 6 18 0x598b90b32dc3c8598cf26c354728b71b2578354af16e2747090a1b2384558e522c3642bcc110a1dc970579ca3845b8cf13a4785b8dd19e3849f0cf2d414e5b8b524c14e5786b16a33ce9162344738d7)
cert_50_38)

set_option maxHeartbeats 8000000 in
private theorem cert_50_40 : ClosedState 49 238 (0x400000000000000002000000000000, 0x10000000000000000002a206c00000000000000000000000) :=
(br 102
(k 7 18 0x5b8d504789d2dc739b22546884d9d238412a4e976087204728931ce1643e8c716e2546c8d12bc16e578531aa2c4688991c223c448e7304304398951323546c8b11222ec9f09311223c4b8e71822bc23c9f1ae354a30449820e62549b0469d221c8108d24424ca109131cb30e71ae2ecb5)
cert_50_39)

set_option maxHeartbeats 8000000 in
private theorem cert_50_41 : ClosedState 49 238 (0x400000000000000002000000000000, 0x10000000000000000002a006c00000000000000000000000) :=
(br 105
(k 8 23 0x1d22ec2b4448cb18e25c930f618232c5d93e1ae558558bb1ba3048d07b12e2346e8d915a33c910b51823743b87b11632c3049f1562442d46094e518738cb0a235c6e9660a71d25a8c712e2cc870e92bc07a568b511a21c6e8af1561823d86c89127c5985987f18e4494a09f2b47485794a2ac95032cad2944a8870ee39c3048d0c129c578ab0dd1822ac738952cca11ca0b51662ac39c9f304c90c11d227c27ca3126668478ad126334518568fa1564a8a10e92bc2b46096632c7290a18222c4a89f0a114e254ab1ca12e2ec49895294b1)
cert_50_40)

set_option maxHeartbeats 8000000 in
private theorem cert_50_42 : ClosedState 49 238 (0x400000000000000002000000000000, 0x100000000000000000028006c00000000000000000000000) :=
(br 109
(k 6 20 0x1ce34c23c4e8e916e1e48511a35c4a89902dc773046a8e728416e669360d5334608d32c4354ab08d12a344588ab19e264748d52041061cc748d1304a50c12b4708cb08714a28cb9)
cert_50_41)

set_option maxHeartbeats 8000000 in
private theorem cert_50_43 : ClosedState 49 238 (0x400000000000000002000000000000, 0x100000000000000000020006c00000000000000000000000) :=
(br 111
(k 6 17 0xd714e2cc4389315e264638c90b11b65b8658d91ae3946485996e448588c91b65a8364cb16e35c6992a1aa2946588714e25414a5588714e22c518d51e4728b518e324b90991b65d8638d91ae568e9)
cert_50_42)

set_option maxHeartbeats 8000000 in
private theorem cert_50_44 : ClosedState 49 238 (0x400000000000000002000000000000, 0x100000000000000000000006c00000000000000000000000) :=
(br 113
(k 8 23 0x911723743045c992172358af0c915a5086e8c90d619e488af20c2d4648cf2543246f8d315e15e4186f92a2846890e1be2d4990d327c2bc508d31ba1a64189d1be2545a94a192558568e715627c4a8cf1a6374b30d117233c528cb11e2644f8ad0c727434c578c71cc32c578aa1a6458dd0ab15a428d50c737c284558e71ba33cb31f41c4678cb14a2ac6e8df2dc324608b716a16e5286993e39c6896208d172578cb11623c5b8cf1066d8558b51be2dc398c715a26c2dcaf13e374bb)
cert_50_43)

set_option maxHeartbeats 8000000 in
private theorem cert_50_45 : ClosedState 49 238 (0x200000000000000002000000000000, 0x10000000000000000041462ee20000003000000000000000) :=
(br 87
(k 7 15 0xad0c135c738609021be64838cb9192468568d712a1823248d16e4c867895126234649461922b4e90c11a21c4518c91222b4748b727c35c4f8a3172264428e31be5889d05c8b11c66b8d12841c6608c91a22b45b89913a528d9)
(k 8 21 0x668e71b65b8cf0b51ce2244389313637c569ae04d90a39cb919a38c6491a1b637cb10748d11c6678d919a0e3324b70569166b93e1ae2c4468e31a2508688cf1621922dc4c8d719a459460d922c588e913a2342744599e192364a315a2846894a0cd1622d4568e905b88a2b4b905a4286d92622c508e70931623449f0d71623446794637cc10df0c135c10a24c6b97238c668b11b26786f8d739c830990891925b88d15a19e4e85b8cf1a27186b95219a2b4719620b71c6428931066086d8b719e7390208b35c3b85889923c2dce90d72a4688498b11ce344c115a1726f88305696e71835cb11b23a4568cd1a21dc5b88d1c64f8c912e3f86c8930cf1824d8304cf17237ca30d11c62546d90e32428c6b8e90ea2345093e1a22a4568c9182738fa1ce36c718719ae2341ae36c6726c6486793a1723249f0d717233c4287728c344738c9304ab))

set_option maxHeartbeats 8000000 in
private theorem cert_50_46 : ClosedState 49 238 (0x200000000000000002000000000000, 0x10000000000000000041462ee00000003000000000000000) :=
(br 89
(k 6 16 0x8508a2c4cd14a23c468608fa38c688e70cd2741145887d16a3447389d1c64f82dca110a39ca30d7182578df)
cert_50_45)

set_option maxHeartbeats 8000000 in
private theorem cert_50_47 : ClosedState 49 238 (0x200000000000000002000000000000, 0x10000000000000000041462ec00000003000000000000000) :=
(br 93
(k 6 17 0x3095e1bc368cd0749364e86d94a19a4686f8b90e23a47d0e92dc35c5b94215e6886f8e91c64f8738cf0ee344719561a233ca30cf1ce6c8a9)
cert_50_46)

set_option maxHeartbeats 8000000 in
private theorem cert_50_48 : ClosedState 49 238 (0x200000000000000002000000000000, 0x10000000000000000041460ec00000003000000000000000) :=
(br 101
(k 7 23 0x33c6b8990cf1dc39c830fe2346689509912a5b86b8b721c33c910b724c7186b8e32b416e26ccf15a364af07d132234718d92ec35c5b89b1ce324608910e3234388588d72b49f08d15a334738bb28c19a588b713e2d4719420b91ce588d70c21c4678b51060ce4889319208b2e46493a6f8608df1ae0de4a8811162d4718d90b52dc748a12243a4648e71be10221cb51322dcb3)
cert_50_47)

set_option maxHeartbeats 8000000 in
private theorem cert_50_49 : ClosedState 49 238 (0x200000000000000002000000000000, 0x10000000000000000041420ec00000003000000000000000) :=
(br 106
(k 7 19 0x15e5d8cd13a22415e688b324c2ec4d8ad27c4585d95219a4b826c6f9ce35c568e919a5884f8d71ce344c10599ce3a4578771a21a24590e0b3324438890d62c44089719a2ac6b90a13a334448ad1022c4a105d89222c5088918237ca51b20358a91560695a3246b84e9661ce2cc6b9425b827cd910624c378b30b32245087109f234458458d92c4cb)
cert_50_48)

set_option maxHeartbeats 8000000 in
private theorem cert_50_50 : ClosedState 49 238 (0x200000000000000002000000000000, 0x10000000000000000041420ec00000001000000000000000) :=
(br 61
(k 7 24 0x1b26b8d11be1b2344971ce1be39ca30d116235c6c95e33c1ac2284d0fe1943689119e2544b8d91be3345689d1522c4db0590e22444a88b0d927c448a914239c6d96e0d736c1c89f19e2a43b8b71c6364689760d71be428af12a1c6508d1294182324af142364688cd1767484d8cd15a39c26c6f93e38c2d4cf08d15a578114672dc2d45b8e3284cb0b11762dc658d70b722cd5)
cert_50_49)

set_option maxHeartbeats 8000000 in
private theorem cert_50_51 : ClosedState 49 238 (0x200000000000000002000000000000, 0x10000000000000000041420ec00000000000000000000000) :=
(br 60
(k 8 22 0x354658610cb19e3a46b8d515a6f82946b8e91924d832cb119e6f8d522c37c748d515a32c550db1b21be678950aa39c6a8fa15a3543e9761761aa3889d0aa37c990cb13e1be2c4cf1aa19e354bb23437c5c87513e39c408e919e6885c8a51d225c678b11ae548146468711526787d15a27c688991923547386a92632c2b46a8e72c46f9821822ec5c8d71925586b86d13e37c648649021924c8cb0bb15a22c498a91ae6a8c12dc32c648e910e35c6d8d50db1624b832c6a9b224c648d712a36cb719e668334748a513a2bc9b1960e7224748991762945891a1d22646d98237c35c6d8c11d23244c8a51be5b86d8b118235c6f9520b73346f8e72acb3)
cert_50_50)

set_option maxHeartbeats 8000000 in
private theorem cert_50_52 : ClosedState 49 238 (0x200000000000000002000000000000, 0x100000000000000000414206c00000000000000000000000) :=
(br 99
(k 7 21 0x172324498d11023543e91615a3446a8ce1922e4748d71aa4682e4672442b46f87709e3446a8e32643a4688689aa2dc7394210622c738e30b927c3248d0d52844c8569d21724995e1ae234748b70da2646f8b52cc19c458a116e35424c4f0d6244324af2942b4358810fe24c739b61be24c738db2ac5485c8e933c3444c8871b63a4bb)
cert_50_51)

set_option maxHeartbeats 8000000 in
private theorem cert_50_53 : ClosedState 49 238 (0x200000000000000002000000000000, 0x100000000000000000414006c00000000000000000000000) :=
(br 105
(k 6 14 0x35c688c719e10a284578c91ce3448d0c90d7304509021a2304b315a1c631c688af192528cb02acad31c598c91826a828c498cb35c3f88d14a33c254af14236cb1)
cert_50_52)

set_option maxHeartbeats 8000000 in
private theorem cert_50_54 : ClosedState 49 238 (0x100000000000000002000000000000, 0x100000000000000000645147c00000000000000000000000) :=
(br 93
(k 6 13 0x548a11c2638d305a8e131c6993e1a62a4508fe18e34c5395a2541aa5387716e2a43547f0b51bc5689b1f434c4b89b33c13a639460cb34caf)
(k 8 22 0x1925b93a2146786d89309a33c8b1ae3542d4a713214e2d46b88b09d1ac6788123429cad0d716a33c738d527c7098e0ba16e31ccf0c716a568db06a98e2446d8d71c22945891a1b64a84989719e1625693e698568658e11aa6980ca09c71856274c72d4648fe0a115a2d44f8568b52245288112a6986d8cf0db2e44089d0ad13a3549f1ce2dc4c98e3247d06a98e34c31c698fe0658a71b65a8e11aa638d322c18e7392e33c568b11923d839c7087f31c384b906397222c4889723c3e8708d32746d86996e29429c9516207734ccf13635ca90c70951263846d8d7162468b70c933c172638d3274528698fe0b51ae2543b9a61ae638e71363e8698c727c6a9460a11aa36c284990db29c2846d9521ec1c6158851260a11921594e458cb19e638638a91622846d89519669824cc719e26c4e8b31c632c9f038cb531c698cf1525b89704298e26c6d8d528caf))

set_option maxHeartbeats 8000000 in
private theorem cert_50_55 : ClosedState 49 238 (0x100000000000000002000000000000, 0x100000000000000000645107c00000000000000000000000) :=
(br 102
(k 7 16 0x324478449661921ec4396a06f10e354b31a64680cc810ee2cc33c7b11a32c9b0891061a4498d319e31c2ccb516e4f8378b50fe18e478d525c2dc6488d1062d44a89b264264738d50f631c6995a38415e2344989931c5a8a316e384698cf136548e3)
cert_50_54)

set_option maxHeartbeats 8000000 in
private theorem cert_50_56 : ClosedState 49 238 (0x100000000000000002000000000000, 0x100000000000000000645007c00000000000000000000000) :=
(br 104
(k 5 14 0x598c915a1ec5d88b08115a488539462a45286991e38c678d5)
cert_50_55)

set_option maxHeartbeats 8000000 in
private theorem cert_50_57 : ClosedState 49 238 (0x100000000000000002000000000000, 0x100000000000000000644007c00000000000000000000000) :=
(br 108
(k 7 15 0x16e254528b50bb18e4b8d70b719635c5a8fe3442946b8cb16a3448f05a8cd1365b8d527434c2e89b1a21ec5c8ad1aa5886a8b11ae13a5a8658bb294568658c70d62ecb927c13a5b8d518e5185a8408bb2945c8ad18e538e7)
cert_50_56)

set_option maxHeartbeats 8000000 in
private theorem cert_50_58 : ClosedState 49 238 (0x100000000000000002000000000000, 0x100000000000000000604007c00000000000000000000000) :=
(br 114
(k 7 18 0x1923444799e192658418cb11e6384c88318e1fc4e8b12cc3346396e0cd2bc4989d1c63646a8d125c0af3246889b13a598b11b238c5b96a1c62d46487191624c448c71aa3e8638d9136354b90b711e2cc5a8d91a233c9f04c96622c4f8cf12e528578a11722cc5b8d912e5184b8d517231c678af2ec38c3789f132284638d50c91962d47187f0f6578bb0d518e3e85a8d120c324971362a45b8d90d528ca7)
cert_50_57)

set_option maxHeartbeats 8000000 in
private theorem cert_50_59 : ClosedState 49 238 (0x100000000000000002000000000000, 0x100000000000000000604006c00000000000000000000000) :=
(br 96
(k 8 20 0x24c4698e33c28c468c735c38ca513a0d111634c3f8b90de15cd727c19e718d72a440824cad0fa1d4638e516a1fc33c3b94a36415a6b89317633c638e71ca4f94e0e729c3e89d14a36c39c429ae1ae36c7f1ca4185c8d91422ec4b8a326c24c5a8d91ca38c739620e527c4e8b11b659814e4999e2cc6388b1ce35c5a89d3242cc6d88b0ee324418234e31f435c6794e16638c3b8bb26c324a10e711a35ca90d71365886793e12a2d4378651ce1f4408b128c6c95e07717625c9b13e1a43a8a91a220c738d31c6668e1)
cert_50_58)

set_option maxHeartbeats 8000000 in
private theorem cert_50_60 : ClosedState 49 238 (0x100000000000000002000000000000, 0x100000000000000000600006c00000000000000000000000) :=
(br 110
(k 7 18 0xb719c2885b8fa3046b8d90334c112e598b724c364538d72642cc5a89912629c608d92bc16e668d71b22d49f08d36c3046b95216e35c6c8cf2e4394488a71523646b8db20c2e46c8d71962cc35cc10b72243948d1b6408668db1ae568d5)
cert_50_59)

set_option maxHeartbeats 8000000 in
private theorem cert_50_61 : ClosedState 49 238 (0x80000000000000002000000000000, 0x10000000000000000070098ec00000006000000000000000) :=
(br 96
(k 7 20 0x990b71ba538539621c22c44b8e323c2eccd0a711220c5c8dd1c64e85d8dd12e548254488891021fca712e2ec2e9a6196324728a710e23c4c8cd1523545c8659a64f85d8b713e3946e8d51165084c8571a629c4081d4a71765488b0bb274a30cb1ba28c6996a1962c4394408dd29cab03f94e2546e8a315638caf0e31c228c698ab16a568df)
(k 8 28 0x2e4e502ccdf1ca658d52743945b04919c204498e10df26c418f212a11e1f8e617632c8512e22c37c728fe1262e44a89911a2c44088b1b65a86a96e1ca6486499a1921ca598729721721fc4a8e1192588b527c334a1072996324508b7116334334648e527c6a9461ca37c2e49d1021ca5889519a19a354a10bb11a2546e8b313a2e49f29c3946695212e2ec468871be32c0972cca73244988b19a1be3349505d9aa254428db19a5485d88d1b65a85b88d19a508448a927c729a60cb34ce30d31aa0e534cb31c63843942f87f1aa36c4c8e11c66585887199a1aa5d94e1c63846d8d526c32c4b8b31a62d4548e31ca4f8a31ba5586a8598cb34c34ca11c65682dcc919a2ec6a86d895204458e30354b91ca374bb192204489661ca37c6989519a374719061622e4728e31b64d8668dd12a38c6993e1b6394648b11ba334a70599a63946e8cd1aa518698cd1c636cad0e31a636c6e8d52acaf))

set_option maxHeartbeats 8000000 in
private theorem cert_50_62 : ClosedState 49 238 (0x80000000000000002000000000000, 0x100000000000000000700986c00000006000000000000000) :=
(br 99
(k 6 19 0x34c8917636c28c598971762743f88711a36c6e92219a2d4719420e32dc810a11a636cab1c21a62dc6488f13e37c709821ba34c608cd16a384a90c11562a4468d31b637cad04d8a938c648d31b63946e8ab09b2ccaf)
cert_50_61)

set_option maxHeartbeats 8000000 in
private theorem cert_50_63 : ClosedState 49 238 (0x80000000000000002000000000000, 0x100000000000000000700886c00000006000000000000000) :=
(br 104
(k 6 14 0x2acb51622344c87292a2e46399611a36c448c71521fc4f8cd0b329c11a6595651829c478ab18e5195e1562d45182ac7510219a348e515e194a70b228427c57932608d5)
cert_50_62)

set_option maxHeartbeats 8000000 in
private theorem cert_50_64 : ClosedState 49 238 (0x80000000000000002000000000000, 0x100000000000000000700886c00000002000000000000000) :=
(br 62
(k 8 20 0xcd0d514e2243f93a204162668bb1e46886895e1a23746a9460be374438b713e1be19c5791a204518db2d429c6a9a61563544e8b10791a65d9822b4354688db1a62cca10d119a1a2518d314227c34cb52a434c6e8db19a3446098e09932c578ab1ba2845d8db15230432c4e90629c638518df1b62ec6e8c723416e658a71ba26c6d8c7204e50d30da304598e51521962dc398a91a63446d96a64834cb7102274548af18e2b41926090e1d4468b113e2cc4c8ab1b6374e3)
cert_50_63)

set_option maxHeartbeats 8000000 in
private theorem cert_50_65 : ClosedState 49 238 (0x80000000000000002000000000000, 0x100000000000000000700886c00000000000000000000000) :=
(br 61
(k 7 24 0x4e9722545b8ab0ba204b315a26466836cdf19a27c699961a619a5d8db20c4d8c90549a637c8f1ba19a192658648fe37ce50bb19a3244786f8f2284598e51962045594e0791a66582846b1b629c3f8cd28c6a9a21a22a44698e19232c478ad16e1ca538688c91fc6e8b538419a2a44394e3247089d1a631c6f98205a9823e89f0be2045d8db1721824e86d8c91fc468ad1962644d8ab1ba384e3)
cert_50_64)

set_option maxHeartbeats 8000000 in
private theorem cert_50_66 : ClosedState 49 238 (0x80000000000000002000000000000, 0x100000000000000000700806c00000000000000000000000) :=
(br 103
(k 6 13 0xdf1aa3343549b0e127437c7192a1c6384649021a63247191218e6881d87d1263944d8cb1aa3344e94616223c4a8cb1c6384688df13a538708b11c631c6595a0bb13e6f8d30d32045389b162344b9)
cert_50_65)

set_option maxHeartbeats 8000000 in
private theorem cert_50_67 : ClosedState 49 238 (0x80000000000000002000000000000, 0x100000000000000000700006c00000000000000000000000) :=
(br 107
(k 7 21 0xd134c34c1362491219a498f22043441d8599022dc6703c99a34c7f1161a234c971462846e8e10d113e2d4708b13042ec678b31a234c7090e0de204518b71962544f8d321434c68853982418db0cd13e28c598d31b6578e3)
cert_50_66)

set_option maxHeartbeats 8000000 in
private theorem cert_50_68 : ClosedState 49 238 (0x40000000000000002000000000000, 0x10000000000000000078006ec80000000000000000000000) :=
(br 62
(k 6 13 0x2e48b1c66f8d50df19233cab1661a2354a30db1be33cc10304c9284498af1ba36c6b94e0d72e45085c89d2645989511226c6089f1a2374bb)
(k 8 23 0x6885d0f61b46f8db1ba24c5c9ae04a8d13045c8931c66b89d27c2e4c90609c63846b8db29c1be5c8c111a1ae2d46093e274649560d73046f8c92cc1c21a26b8c10ce13a2ac6f2143545589d16a2e46d9261825086893e374bb06f88b1bc4787b1662946d86892e2345a8831421722944889b16a5581ae5c9aa3449f1ba3246c95e18222c6f8d10db1ae374bb0d1182538b313a1ae37c458d92ac35c5c8dd1b24f86895e16223c708a914e648d528c37c648d915624c6d86e8d1234374558d728c294710b11ae458304d716637c558dd1b64d8598689be3046b95227435c4d8ab1162d45d8d927c6a99e1aa36c5c8dd1a232422c6a8db1ba6786c8d119e324af20419e518db0e620c4586b92627c558df0d73543646d8b11ba37c4e9720df354609c615235c5a8e314e384689660b935c558831c6234598a71ba3645a95e3247f))

set_option maxHeartbeats 8000000 in
private theorem cert_50_69 : ClosedState 49 238 (0x40000000000000002000000000000, 0x10000000000000000078006ec00000000000000000000000) :=
(br 91
(k 6 20 0xde1fce11b62bc6c86a8fa1b2558b512a2ec15e6d83d1761b4709421724e838c579aa3044a8b527c354a307094238c6c94e37c6e8cf0931c636cb3)
cert_50_68)

set_option maxHeartbeats 8000000 in
private theorem cert_50_70 : ClosedState 49 238 (0x40000000000000002000000000000, 0x100000000000000000780066c00000000000000000000000) :=
(br 99
(k 6 15 0x16624c5d8304dd26c17c719320c928c6a8a517635c8b0dd13e5383749b192418374c11aa3247f06e99235c7191a0d7192374c10d115e35c6e94e2ec519421b629c4488d19e35c598bb192558598d51c65b8e1)
cert_50_69)

set_option maxHeartbeats 8000000 in
private theorem cert_50_71 : ClosedState 49 238 (0x40000000000000002000000000000, 0x100000000000000000780046c00000000000000000000000) :=
(br 101
(k 7 16 0xdb11a26429cc91c60fa35c679561c636c638bb1ae4986b8c91c6344950af1a232411a578c10fa244a50db29c5a8bb0db1924e94212a3446a8cf1761aa324a128c3243249519e36c6c9161c62ec4c89316a3446a8c70e3244890d71822ac4a8db2cc1b21949d0fe1bc478cf1b62bc228e312a264b7)
cert_50_70)

set_option maxHeartbeats 8000000 in
private theorem cert_50_72 : ClosedState 49 238 (0x40000000000000002000000000000, 0x100000000000000000780006c00000000000000000000000) :=
(br 102
(k 6 15 0xd70fa374648648c71c25086495e19e2c45587b1922346b96619e2044c8c91424a85b8dd29c3249f0911822343f8af14e1c44a86a87d0d22bca1132658709a21c2448e3)
cert_50_71)

set_option maxHeartbeats 8000000 in
private theorem cert_50_73 : ClosedState 49 238 (0x20000000000000002000000000000, 0x1000000000000000007c0006c00000000000000000000000) :=
(br 101
(k 7 19 0x5c8c712a2b46c8dd2bc172698af15636c4c8c72442b46a9421a637c688b11b231c671921423244a8699222647319e15a364688a119e31c648991fc142568cf1be6082c4df0b13046d89915629c688c91aa3748d05795a3546989516214a6f88f1323646e8cf192458638df1562b45886e916324890c11322dc6a8d91a6374bb)
(k 8 24 0x13e26435cab1b627425c4588112224c448db11e3444c8a11a614a35c8d13a638e10d31ae1a65286c8ab2243649b1262741c24384f1b22ac9112a1b6274338dd12a4b86e8d312225c7093e1ae4c84994e5b8558d318e2dc4c8a51b65a837cd712223c3e8af16a3747086f95a2546d85b8d31a22b44c8e127cb306a9b21723846c8db0991fc4890a2543646b8771225586d8d92bc1726a8c71c24f8a11ba5d83446c9be0bb1b26b8df10625c3296e2a4364688d72944e8a10699be2dc6c95e1be2444c8a12d46d9620d51c2568950e127c588db1ae6786d8e11a625412a5285d1023646a95e29c244508418db3544a90e33c2946c8a11c25686788b12636c2d4478832bc1d44194e2cc569620b9354bb1be60834c6c9aa07d19e6986707d0e634c5c93a1b2378950d327c6e96e0fa3643688d19e10e244528d51b6498a1304c9))

set_option maxHeartbeats 8000000 in
private theorem cert_50_74 : ClosedState 49 238 (0x10000000000000002000000000000, 0x1000000000000000007e0006e20000000000000000000000) :=
(br 96
(k 6 15 0x669262146a88b12e2c4254468971aa20c364679361b25288935c334cb0cf2e427c5c8a915620c6c95a2d46e8df)
(k 8 21 0x6d8d71be5b80d32dccf2146c8cb1ae3442dc8b2b410a24c6887311e6f8d91ba3546b936136374698cb27415a698a51b23546b94215a3646a8d716e4f8688ad1ae3646588f13a354a30ad15219635c649120cd16e568c91ae37c7b06f1a636c9d0b72946a86c8931123546b93625c16e6f8569a635c3987f1b24f8a10b71aa518dd29c19c3c8668e61963f88b1aa25c688d70b71ae364a31521b26486493a3742dc3688f1ba354688a91ae4d86c8c927c334508a515a1fc3348b1ba1be4e8d510227c6b89729cab0519be1463544d8d736419e6c8e61b635c6e88d14a3f835cd91a24b82b4cf1462dc6d8d72a44983a8dd1aa35ca71421960ea3245699e26c6d8dd274b90d90b9214478678d911a3348b1a20d534c6d92616e3346b8d528c3649f0d316e5083348b0f236c334a70ee1aa2a8d72ac33c698df274b10d91a62943d8dd16e1b234ca712e1ba334a108b1a6194b113a36cb5))

set_option maxHeartbeats 8000000 in
private theorem cert_50_75 : ClosedState 49 238 (0x10000000000000002000000000000, 0x1000000000000000007e0006e00000000000000000000000) :=
(br 89
(k 6 14 0x5696e3746d8a719e6984f8db1622b4df0d3192344679220cb37c6993a1a24b85c8c91a2354a30df2d437cc1)
cert_50_74)

set_option maxHeartbeats 8000000 in
private theorem cert_50_76 : ClosedState 49 238 (0x10000000000000002000000000000, 0x1000000000000000007e0006c00000000000000000000000) :=
(br 93
(k 7 22 0x991366b90a11617c87037cb92a44d8990e63046705f1263b8608df1a632c5c8d92943644286b982244658fe09333c548812dc5a8658d1334204348d91321824686d19a2d46892e1be2dca303688b10232ccf27416e32ca512e1d44e8d116a4f8608ad06628c4987716a364364cd1a227cab0a512e2ac4f87513a334a70b51a2598dd)
cert_50_75)

set_option maxHeartbeats 8000000 in
private theorem cert_50_77 : ClosedState 49 238 (0x2000000000000, 0x1000000000000000007e0006c00000000000000000000000) :=
(br 112
cert_50_76
(k 8 27 0x6c9b635c6e8cb1a20db2644489d0cf1b6334374d111235ccb2ac24c6a8d10dd1e46b9520410a61dc4d88536c6e88b1a2079126649521a24f83741e89710623c548d7324a50d128c5586e8d12646c95e18e14a4d89306b9a25586b8dd28c27c6792a0ab19e689522646d96a0db264468a51ae5686586796a21c548db18e35c528d51923f85788515233c6a8d90d929446827c490be22c638d932c4a84c8d52acb90b90ea35c458cb13e2ac498559122944a8cd0cf2b4d30689723341b43b9961a21544e8cd1aa438344af1962ac6c94e15e2e46c92a12a1b65589d1aa4d86d8951a65286d96a1a2569620a315a5489f1b6264638d71962e448834c4b8893345288d1362b45c9625986686e9922c42c4af1ae5b8558d712224c5187714e36c2342e48b10e2644889313e31c6b89b3545b8dd2ecdf))

set_option maxHeartbeats 8000000 in
private theorem cert_50_78 : ClosedState 49 238 (0x2000000000000, 0x1000000000000000007c0006c00000000000000000000000) :=
(br 113
cert_50_73
cert_50_77)

set_option maxHeartbeats 8000000 in
private theorem cert_50 : ClosedState 49 238 (0x2000000000000, 0x100000000000000000000000000000000000000000000000) :=
(br 94
(br 97
(k 8 28 0x7192a1dc0ac9119e6f87d1321e45489b112284748d90e309a1ec408891361c65087492e1d24f8738e32acbf0e91b25286c8cd1422c44c8c729c3a46f8ab0d91c4528a735c31c518bb19e1da6986f9522fc5289f15e3a4ad0d319e38cd10e91c62ec6b89b13a29c558a115a34c638d1354364398971462bc638ab16a0d93a48b122264718e73741226f8cd1c62bc218d11ba3b4509661da39c548b319a3646a8d736c2d4598d71da2945f8e319e204448991d2374688d51b66581586c90a2444f86993a09f142344d525c768e31ce2ec5a8e93843646b86b8cb17e528c70e91961d232ca711a2646391211226c6593a1c635c9f06593236cb319a25c38c911da384e5)
(br 118
(k 7 25 0x6d88314e35c738b31921243c86d8e216e48899142344cd09b19a244d90e131c146334d919224c598e937c3646f95a132284708d11b63a4cb0df19a3446c8db2c41dc4f881126364348dd1ce2b42b46b88914a1cc288af1ec2ac6e9462c4668568cb2846d9a61462d4638b91d226c658db33c2ac688850921cc378c91ba2d432c558d11923f8a113e7186f8cb13e2dc2dca10cb1f4588a318e364e5)
(br 114
(k 8 28 0x16e37c378e71ae2243d89d1aa1dc5f82bce316e354638a710e35c2dc6f8b51ae4587b1c43543d8b716a39c6b94220418e2dc5c8b538c9b0c70c91ba4586e8c92842f8748f637c4d8d528c37c208d513635c970e31ce354748dd2ec3a4718731be22c3089b1ae2ec5094a1921ec4d8bb2cc3a4598e33343545d8b714e1aa468cd09d1aa334a118e13a31c66926294599b61122d4738df1c62fc354a11d25886d86d10a25c6a89b19a1cc29c6d9161b6498599121aa5089f14a2ece10b71463543c8970f6324588e91c236c6b9b21be1c65b8648db2bc6c836cd52846e9220d72646a8e91c62243c8b51921aa4e8718891925f8718bf13635ca50cd2cc2d4598d51c61ac648892446f86d946658eb)
(br 113
(k 8 21 0x4a8651aa2dc15e22cd70d721c830358d72e44a86f92646826cd711a3ac6f1c213e1044886b9521ae4589d1d65586b8eb18e27c5b8890d51ae558e12ec6e818e3395a354a106b9be3acb30951b2374b504189d0f63845498e7386c8e113a244508eb1ce588758d10e235c6e8a933c1b235c638891ba4582e4df1ba31c6c95e2d42ac6c8eb1fc2d4758d91ba1c49905c9be4e8b70eb142528e12fc2dcc90bf0c713213e438b1136758d117623c6f8dd1aa294558b719e658e9)
cert_50_7))))
(br 95
(br 98
(k 7 24 0xdb1763445485792e23c2cc9312a2b43243789916226ca50e7186264388d5274df0688a939c6a8d731c53817ce71b6748354639d222c5d8a11da2cc4a8d734c13227c689d2284548d31ae2ac6199a1a6678688db1ce6c8498d915e6e86f8db102284588d92dc39c2744598e3244b8bb10e374618d338c16e3743c89520430c9b1ce33c4f88d19237c3743d8e216e508718c325c2a4508c929c768bb1627283945d90233c518b31aa38ce1)
(br 97
(k 8 24 0x508ad11e26438c6f8ed1ca598478dd26c2b4ab0ed1ca38c4d8e7274214748df1ba2747292e1c6384768e50e52d49f0851422b4a50e11c6394568dd29c678679520cb3946f88f16625c394cd142196528e31ba648508cd16a1e44c8e91d62b439c749522ccaf0cb16a3b45b8771d2294598951523244d8cf1561da3a4ad1c229cb10e510a33c589ae0ed3346f9aa0eb294468951ae3746788f13632c708c91aa2c4d10ed16a1da344b10b12a44f86a94e33c729a61d623c3949d1a23342dc4b8a32a43ac870eb28432c9f0e5196374509561ca4d8758ab1ae588d314e354739b20f237c648a90b13ac6c8d514a152568d71c238cdb)
(br 116
(k 8 24 0xd3334758e504e9aa3e8668b726c6b8dd0dd12632c4e85d18e1dc31c9f13635c990b31ca1f46e91a1322744b89b1ca2dc769721ba26c4488d10235c598ed13a31c508cd1aa5184e8d318e1f426ca312e1aa1f47f23c34c5d89713a1ec758678fe33419a3ac0d264ad0568e51fc4b89b1ba28c31cb929c3ac698a5112234728cd13635c6e86794631c4c9520e234c3b46989b1266a8eb19635c6e8e50fa36c34c6d95a142538568d325c5485094657834c4b93e10a548d51022bc6d8e51da2ccb105499a2b45888d11e354598b93843945d8a71c27182ec658e131ce70771121e44f8ed0ea29c5d8b319e2c4548d71ce354d1)
cert_50_17)))
(br 97
cert_50_25
(br 98
(br 115
(k 8 19 0xa71ca38c22c4e8a110226c678db31c598ed0708991723b4cb2ec3946389f1662eca90cb19a264598d11c62a45d95618e2ec588d119233c728b91da578d509f0be2a4688e91c61c22c4438e922c20c2885b0f21fc9304f89d2ec9718e18e25c3c95a14e32c7683d1622b4668a9126558728e318e3546894214e22c718c713e2c4498d123c2e4af3041026a8ad10624c6085993a18e508b93ac3ac608609062c42ec4309b1621e49315e29c4f8db1c66b85889d0d21ec3f88b12e2a44f8bb12631c568af1d21522bc4f8cf1763ac748ea1761fc4f8e9264df)
cert_50_33)
(br 118
cert_50_44
(br 117
(br 112
(k 7 17 0x1963645a8cd09f2dc7185c8b111a2946999e1522c4698d515a3747190619e2d45689d13e37c6a8dd1c6558718ad12e3744e90219e334568d50cf23c4b8dd0d319e4f832cb721c5185195637c588c91fc354418b110e2d4518e3192598678df196374bb)
(br 110
(k 7 15 0xdb1a231c2bc9b11a254658658911a61964789b16a2e46893e1262dc4c8db146294b30931a22dc4c99a3643646883313e1dc59895146558658a916a2e44c8e915e3646d8364992ac2746c8d115636c9b08d18e344b320c3046a8791d233431cb719636481)
cert_50_53))
(br 116
cert_50_60
(br 115
cert_50_67
(br 114
cert_50_72
cert_50_78)))))))))

end Case49

namespace Case50
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 50 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 50 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 50 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 50 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 50 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem cert_51_0 : ClosedState 50 238 (0x400000000004000000000000, 0x8000000000000000042db16100000000000000000000000) :=
(br 101
(k 7 23 0x7496a23c5b8db1aa1e47084799a19a384758cf2a40de728cd1d633c449361c23ac3947597e1d65a826ceb33c970e919a17e3aca90b51c43c8891c24e836ce51d65383a4eb19a1e4448d52541d225c549d620c4493e0e526c5f89d16e21c4f8db26424c5f89f1aa5182a4eb19a1d64d833ceb2746d9620a119a1cc1a8d53ac7288916a33cb307294656827c508b50ea20c569d6384668db304334a5)
(k 8 24 0x17e254e93ac2ec498e719e3ac14c368e50fe3ac224cf0aa0af3a4971024d826c5a8eb3a47092a0733843ac9b0965f8b30679d2508b10708b73a4a933425426c3844f1422c47299a2647584587d1426785b96629cc10c113a1bc578b11665183845d8a113e2bc5999a29c12a748b714e39cc11465287485f0ea2d4668e10e11821c4b30e119e4985496e1ca3a4890678e13043c8678cd2bc5b92a1ce3ac4a8b11d233c6694219a2cc588af0fe5f9aa1423842846d0eb1762a4e702bceb28c5b8d51423846794e1d22dc3947594e4e8669061ca3344d8cf1d2448758cd1c239c9517e19a284a50eb1d22bcc136c0b71767487092a2c4cd0e736c3a44d9aa29c1c26697e1c22fca1166558758bf03e9d62dc6d8a117e384d51562cc6786d88b0db2a4508791462ac538b3304ad))

set_option maxHeartbeats 8000000 in
private theorem cert_51_1 : ClosedState 50 238 (0x400000000004000000000000, 0x8000000000000000042da16100000000000000000000000) :=
(br 104
(k 6 14 0x2ec6a8b30fe24c354a710a0bf3a49d15a13233c5d88514e24c6a8b32bceb0db1d6146508e73341c22bc5999a558738eb116354558cf15a2cc658e9176334c1)
cert_51_0)

set_option maxHeartbeats 8000000 in
private theorem cert_51_2 : ClosedState 50 238 (0x400000000004000000000000, 0x8000000000000000042d816100000000000000000000000) :=
(br 105
(k 7 17 0x599ce3545885995e1824f89319e1d65f8738eb1b64c8a90758db28c1b64a9823842f942176344126228d13ac6085f19e568688bb142224678e70e11a26089917e2a46694a07f17e758a51a223c358b11122d46a9960c11aa2cc359ce558e5)
cert_51_1)

set_option maxHeartbeats 8000000 in
private theorem cert_51_3 : ClosedState 50 238 (0x400000000004000000000000, 0x80000000000000000429816100000000000000000000000) :=
(br 110
(k 7 22 0x2fc5a8891b62c434ca31321b6548a70e114e344749160ea1e43f8a71122c4388a92bc28c3f8b114e344970a91961963f8b50d2264708bf16223c3588914e4f85a89f1d224c5187f08b17e578db0db17e5494a1262545189914e1ac5896639c5b8234368750fe1c4428810d22243e9b62cc759ca2ac23c23c728ea1ca198891522644287491625c6a8a71ce1a636cab16e608cf)
cert_51_2)

set_option maxHeartbeats 8000000 in
private theorem cert_51_4 : ClosedState 50 238 (0x400000000004000000000000, 0x80000000000000000429816000000000000000000000000) :=
(br 92
(k 7 22 0x7281b64d96e2fccd1d61d6658729121b632c4b87296e5081fce51966a8428cb17e354990eb1d22dc398bf0d22243593e16e36c758890e62fc9505f8eb36c6a95e29c3545489714e21c748bf2b45587594a1ca598538751122144689d0d62ac498b3116354708cb3441aa738eb15632c5f8e534c3947583895e1a2308518932142fc728d122c34c890851464c8518eb27c39cb30eb294dd)
cert_51_3)

set_option maxHeartbeats 8000000 in
private theorem cert_51_5 : ClosedState 50 238 (0x400000000004000000000000, 0x80000000000000000429016000000000000000000000000) :=
(br 107
(k 7 17 0x728db16e16e344bb12a1ce394970d13343949b0699ce558ad1720db394394c115e2e46794e0c11a6738e527439ca50e51722ac6593e0db394738d11661ce3946d8b3304304318ab166334689761824e94213e2941288d0aa344e9)
cert_51_4)

set_option maxHeartbeats 8000000 in
private theorem cert_51_6 : ClosedState 50 238 (0x400000000004000000000000, 0x80000000000000000428016000000000000000000000000) :=
(br 108
(k 7 20 0x689d26b8e514636c678eb0eb21c3946796626c528e10eb1463846e94e19e25c6b9522ac1ae3443887d1022e4e91ca0a62246892e2b46796e1d62cc708d319e6a8728eb146146548679661d6568ab2fc2fc678951aa2a4588bb1c235ccd)
cert_51_5)

set_option maxHeartbeats 8000000 in
private theorem cert_51_7 : ClosedState 50 238 (0x400000000004000000000000, 0x80000000000000000420016000000000000000000000000) :=
(br 111
(k 8 27 0x698d10d11ac7588119603c9165f8e529c214468811c40f632cbf21c19c2c8fe24c39c728d528439c508d11a64485f8eb0bf28c28c5c88932c25c508d51ce5383acbf1aa34caf254354728b31ce2244c8cb2d46783ac791a628c388b30698d11d6398a31ce354599421a240857895224750a71421c25a8a31ca5d86a8eb17633ca905f1162643a8eb1c233c5d8a12942fc708e71425b85c8b71c21dc1964994a12a478d510e1d47382cc4325c6799a0951461d4669a21c439c448751aa508a91722cc274598b91525f8688b929cab03f97221c2b8810de2dc498bb14a1a65584f16633c33c991422a47295a1a6344284950e22dc408570d11561384c882394658558d61965389d0cb294d70708b315a2e4670cd1ae21c468972fc35c510b31b4518d50a32a44c8a519e6c8e9)
cert_51_6)

set_option maxHeartbeats 8000000 in
private theorem cert_51_8 : ClosedState 50 238 (0x800000000004000000000000, 0x800000000000000000f0c94420000800000000000000000) :=
(br 102
(k 6 13 0x689da1ba5285c91208518e749422443a49d1b23ac1a2438dd1962543196e1d237ca904e8eb3a465891142224638b51ba2a49f0689d2364ab)
(k 8 19 0x658df0b9142344418a32341b2688b90f62ec509320891426c87b1362ec811a61a64a80fa638b92643c8711421ec4095a1a252817cd11b20ed1246b12a1b2344590d91d4508759522943b46f86b2b4db0408b92644689b1a236c658548db294dd075876942234528768930be34c9d1ba2a46d9961da21c374990d31b25095a5881962646e9a6768658b51da36ceb1760ed374a313a2849f0529a613e2ec9918e1a64e8578dd2341f47f1360db3ac6388d1a6548588870ee2445789d18e36c34ca908518e3e95a0cb12228c4994a1d45d8ed344e9013a448350fa688db14a6f8e914207695e2e4d11b2244528a91d21b26e8a128c4f87487d10e284ad2ac1b227c4a8a53ac768df0fa2c43589904c9d6548a31a22e46e8759d213a294548db15a2e4748dd2acb7))

set_option maxHeartbeats 8000000 in
private theorem cert_51_9 : ClosedState 50 238 (0x800000000004000000000000, 0x800000000000000000f0894420000800000000000000000) :=
(br 106
(k 7 17 0x698d918e1623a4af05c9da37c749361be4885c8d90fa4585c8d30b25386f8d32541d23b4b911215e638b51b24c8638df1a62ec4a8578be5289f0ed1d236ca10ed18e27c488af0e22d4538769161d25095a11624c3a47695e16c508db2ac27c638d914232c6f8ab3343b4b7)
cert_51_8)

set_option maxHeartbeats 8000000 in
private theorem cert_51_10 : ClosedState 50 238 (0x800000000004000000000000, 0x800000000000000000f0894420000000000000000000000) :=
(br 71
(k 6 15 0x34c9d15a2c4e910a06993a2ec639d26689516a1a62c46389516a2dcd10d128c2a45a88919a22c4a9ba0d13a4d50b519a3a4df0db1d222c508b7162374ab)
cert_51_9)

set_option maxHeartbeats 8000000 in
private theorem cert_51_11 : ClosedState 50 238 (0x800000000004000000000000, 0x800000000000000000f0894400000000000000000000000) :=
(br 89
(k 6 16 0x274669b23a4449da2542745b9a210e698a90d11d62a4dd16a0a10da104448713b4688d31be6a8748d11ba558758dd2c43ac588a116a19c448d513a2ac9f)
cert_51_10)

set_option maxHeartbeats 8000000 in
private theorem cert_51_12 : ClosedState 50 238 (0x800000000004000000000000, 0x800000000000000000f0814400000000000000000000000) :=
(br 103
(k 7 23 0xd909319636c5d8e9284398dd06c8792d43e8d10b52dc748bb2643645a8831763a43993a2341327592a1d23744a89711a1bc6d8bb0be5889b0eb2943ac7689b1b62c4528d51a21b23444189b2743c94e1622946e8eb34c2d46a93e0d33b4748b52cc0e61587917634c2f8a513627c5995203b09620c3d879132768e914a1cc34cbb15236cad1561421d46a86b1762244d8a9156374cd)
cert_51_11)

set_option maxHeartbeats 8000000 in
private theorem cert_51_13 : ClosedState 50 238 (0x800000000004000000000000, 0x800000000000000000f0014400000000000000000000000) :=
(br 107
(k 6 14 0xd51be2ec850e92bc6e8cd0e91aa334a105d11a1dc518a511627c6e9321323a4d10b119a344d30678b13ac6e9b22e4344db)
cert_51_12)

set_option maxHeartbeats 8000000 in
private theorem cert_51_14 : ClosedState 50 238 (0x800000000004000000000000, 0x800000000000000000e0014400000000000000000000000) :=
(br 112
(k 7 19 0x9916e36c6f8d10731022dc6895209337cab0d327c33c9b06592a758698df12e224758db156538ed0ad1da334498d12bc1aa1b4499a61e4768af2c424c578eb1da5984089316234c538d12ec37c4a8ad16e1aa53869962126578db1da5a82bc6589537cb90d11622543a8891aa2845c89f19e36cd7)
cert_51_13)

set_option maxHeartbeats 8000000 in
private theorem cert_51_15 : ClosedState 50 238 (0x800000000004000000000000, 0x800000000000000000c0014400000000000000000000000) :=
(br 113
(k 8 25 0x8d1ae374758d312e224458588bb1d62dc3c9320db3649d14a0ad14e36cd92d412e6592a0552b44b89d0ea254528dd0b71f45a8db2441642c4528d6274374698cb2645c87524c2d45d88119634c758ad14a35ca30d333c196588dd1724f810e6c8ed2b44f8d71465086c8b51ba24c4f8cf1da5986e8d71b637c8f0438a111a274d91da2c45c86e97635c6789f2ac34ce11d21962842b4a50b9244408e90b60cb1d25c92606591a29cb927c518d91b6384c7)
cert_51_14)

set_option maxHeartbeats 8000000 in
private theorem cert_51_16 : ClosedState 50 238 (0x800000000004000000000000, 0x80000000000000000080014400000000000000000000000) :=
(br 114
(k 8 24 0x4984584095e25c668dd1d22dc2ec458dd0a2384930389264f9720669c26a8b71d233c5d9422343846e8e90fa37c679222cc16e5c93a1aa2dc598e91ba3b4b10e106e9565787f14233c4f89d16235ca9024c589c22ecd51ba5385b8b90499421c4288690d620c448b10de6a8cf14e2a46e8d736435c6f9c61aa38c678dd11e2744d86f9722443849515e27c5986c9525a82a46f8fa28c3888912a234498679222bc718e919a6583a4b9162234538951963346e8e11c6638eb)
cert_51_15)

set_option maxHeartbeats 8000000 in
private theorem cert_51_17 : ClosedState 50 238 (0x800000000004000000000000, 0x80000000000000000000014400000000000000000000000) :=
(br 115
(k 7 22 0x5a9c21ba32c6d9721b6578910a71225188d14a2645082e4cb1b64e8d11d61023ac5a87f1b613e36cb90b92942948f0df1324e8a11ba5486e8d11d6274b31ae1aa384cf1c63a476828c4686332c6f89b1562ec7588314238c748e51c236cc7)
cert_51_16)

set_option maxHeartbeats 8000000 in
private theorem cert_51_18 : ClosedState 50 238 (0x10000000000004000000000000, 0x8000000000000000060c825c00000200000000000000000) :=
(br 114
(k 6 16 0x27c67926364718c319a1d23447d14239c2cc5d85f0de1765a84f9864c8e105d9aa28c4e8d11c239ca70a316633ca90990f62d4558b317633c748e123c2cc30ce91b21ce30c6393235438c679521a21f4439763848d)
(k 8 18 0x27ce31622d4538c735418e718e70d9274b70a504f9c629ce7156354a30e116e4c834c549ce274718db19a354529420e719e638d33441aa718e706a9c61f46d95233c588678d52dc688e1234284668bb1aa18e5a8a51b62c40c72dca110a294588b52742946a89b2ac09d19a638b12dc5a8e30da354a31a27486a8e316a28c36c6a9321a66882a9d26181c64999a1c238c6a8b736427c5b8d921409b19c4e9c63a4c70709b224ca509d30c1d26389f16e508354e328c0d9136679c2106718d51865486c8e905e0fc2f86f11e27c31cb516e4c8678cd34cad0e91523647385687113e35439c9b1563447096a16a538730e92ec34c538b71aa364a32cc31c3a4738e3334698498c316e384518d32b4b9))

set_option maxHeartbeats 8000000 in
private theorem cert_51_19 : ClosedState 50 238 (0x10000000000004000000000000, 0x8000000000000000060c805c00000200000000000000000) :=
(br 101
(k 6 17 0x1ca38c5288f1b654830ce50be2946792239c1622645399e2245288f1aa5a83a4688732d4618a1162294548e11b64e81c61b45a81a6c95a1ca2a423cb31c6294568d528c5c89f0599ce2d45c8d115a394d3)
cert_51_18)

set_option maxHeartbeats 8000000 in
private theorem cert_51_20 : ClosedState 50 238 (0x10000000000004000000000000, 0x80000000000000000608805c00000200000000000000000) :=
(br 110
(k 5 12 0x1ce394364991a22a45684c8cb0fa26c618ad23c6d84e8cf2dc3945c8ad31c708d5)
cert_51_19)

set_option maxHeartbeats 8000000 in
private theorem cert_51_21 : ClosedState 50 238 (0x10000000000004000000000000, 0x80000000000000000608805c00000000000000000000000) :=
(br 69
(k 6 18 0x5684289314223ce912a29c688d31c2638b71963643a428cb90de32c598d10cb29c478e13940ab31c748c31c6428cb1b26e8618c712638c4f85489f1ba658e916a18e5284f94e0831266396e738cd)
cert_51_20)

set_option maxHeartbeats 8000000 in
private theorem cert_51_22 : ClosedState 50 238 (0x10000000000004000000000000, 0x80000000000000000608804c00000000000000000000000) :=
(br 96
(k 7 24 0x11e2346c8bb1ca35438cb50fa3844e8ab13e1c63a49b19e26438c4f8e119a3a46794a11e1b47387d1ca2646a8cd09e2ac4f8b728412228ce70e32845a8c719e3644e94e0c719a27ce7136284a906c9ca3a45b8d52cc1c66c8e918633438ca11a628c5989f2b415626cc711e274708e91622ccdd0458e323c394cf1b225438cad11a27c5089d186374cb0679c63a4db)
cert_51_21)

set_option maxHeartbeats 8000000 in
private theorem cert_51_23 : ClosedState 50 238 (0x10000000000004000000000000, 0x80000000000000000608004c00000000000000000000000) :=
(br 107
(k 6 16 0x384718d306c9c238c9506092a3985b9221c2344851d23546d8ab1721d21862946991e354688dd1c26386c86094e1c65b8e90e92ac398d327438c6c89d0d92dc538991a6518cd)
cert_51_22)

set_option maxHeartbeats 8000000 in
private theorem cert_51_24 : ClosedState 50 238 (0x10000000000004000000000000, 0x80000000000000000600004c00000000000000000000000) :=
(br 111
(k 7 20 0x5389b0c71b65084d8db32c6c8cd08113613c388d11aa11e508379b20cf1ca3d8790a21b46893a54868889176354a306d96a2a46c8d50e2224508bb294698dd1ae18e2044987093621c458d71a61a62346388b2946e86e94619e36cb52b4204498e51523546d8b50db2b4c30d919e24c488e11763445186e9521c2508468ad0e6274a72dc1ca2ec8505398e3847294232c2eca519a5c8e9)
cert_51_23)

set_option maxHeartbeats 8000000 in
private theorem cert_51_25 : ClosedState 50 238 (0x10000000000004000000000000, 0x80000000000000000400004c00000000000000000000000) :=
(br 117
(k 8 25 0x1be4e8db1322c86b9c62d42d46d0db1be4085b8cd1b236c950df1b63a4708d90ea498d505696e27c3189910626c3e8b51b638c6b9521aa35cb114a1b67386b8991ce2d4658e11be1d4718e923c364a30e334c13a428cb16239c698a31b238c8d0b51c237c5c8e91a6334738e322c214738951521be23c930e91c6448b11c263839c2b8d7196448e911a092334b10fa23c3343e88708e29447926598708b914a1266f8c71c65d824cc71a628c71883166274d1)
cert_51_24)

set_option maxHeartbeats 8000000 in
private theorem cert_51_26 : ClosedState 50 238 (0x10000000000004000000000000, 0x80000000000000000000004c00000000000000000000000) :=
(br 118
(k 8 27 0x668d91562045d87291a1823942cc4f8fa1443b8d51ce38c850b31563685d8b71c61ca364891ba3c85d86f1aa38c3b8e719e3a46e9220b71e49502dcd913e398e11d21dc4985b11e39c254bb2642dc738e52c42146c86e8e32ac498870b72c47293a16e3546686091e1ca4a8870ee0ee334708e52747185b96239ca10399423645d8e109f1aa2ec9112a33c24c728f21c62ec708e52747394e344394c309b16614e2cc4298227c6195a01594e2cc558b11762144f9822b4d30d335c2b45986c8a10ee4d82dcd929c4f8e31a639c6b8c31a2334729160e73043044d95a1ce458d51c21a64e8e519a2ec7486a9865a8668d714e5c83e8c30e22644d89f1aa2d4448ad1723a4df)
cert_51_25)

set_option maxHeartbeats 8000000 in
private theorem cert_51_27 : ClosedState 50 238 (0x4000000000004000000000000, 0x80000000000000000017d12c00000400000000000000000) :=
(br 103
(k 6 15 0x1c6608df0e32b437c750d61362ac6994a20c304529320a9394318ad16238ccb0df13232c930719362946f8eb1062b48f0e73b4182758ed29c39c588a91063b4b3)
(k 8 19 0x6684b97218c4185a952394cb083294172658eb1d45d8a70df2cc2944781a6548b932c9f15a13e2b44789b1d415a638bb20439c931d63945a9c616638c3045a93e1e4334638a91462bc9305498e3d839ccd1d416632c7199a31c811ca34c7584f8e7294e907d0da1c4304850f21261ac2887916a448748e3204102334598e527c9117617239c7b06099624c6f85115e2245c8e71761763c94a1be3a4498e32b42ec2b4668bb24c728af1ce508a73b42e44d8a31c632c4184984f9c62e4d30ed12237c519ca17638c4d8d32a42e4528e516a638768811261dc3c89b152294718b31ce748718e91a623c728972b4539321522e4528738af3a46089b04f9a64c8718a916a39cb30e527428ca115a31c3044c8b918e539560af30451866956092334c71361da39c990e72943b4b91420ed13e518e51722ac739c61362bc668e30ed284539961ca2ac4d8a719a31c3b4cb2b439c6589b2ccb1))

set_option maxHeartbeats 8000000 in
private theorem cert_51_28 : ClosedState 50 238 (0x4000000000004000000000000, 0x80000000000000000017c12c00000400000000000000000) :=
(br 104
(k 6 14 0x10e3a4698a308311e38cab0e71d238c930cf1c63a874962394394990eb1ca28c698ab29c39c668e33b45d8df)
cert_51_27)

set_option maxHeartbeats 8000000 in
private theorem cert_51_29 : ClosedState 50 238 (0x4000000000004000000000000, 0x80000000000000000017c12c00000000000000000000000) :=
(br 70
(k 7 20 0x2ac4089b0c22e46099a2645885584e99a2bc418b339c5d83a4358a3334ed14e0853044c827cab3a44582d17231cd30bb1a63042ec9d38c32cad0749562b45d87498238ce50ed1ce758728a515e3ac4c8e733c2ec69869956264608e30eb33cd1)
cert_51_28)

set_option maxHeartbeats 8000000 in
private theorem cert_51_30 : ClosedState 50 238 (0x4000000000004000000000000, 0x80000000000000000017812c00000000000000000000000) :=
(br 106
(k 6 16 0x2ac1c44087d1da294739d215e214639621c6508a70c71d237c9f0d30eb29c3047591a284768d12441d6578a116638cad0a90753ac468991a638c39cab18e5d87489f0ea2445786f1421d23c8b12e434ccb)
cert_51_29)

set_option maxHeartbeats 8000000 in
private theorem cert_51_31 : ClosedState 50 238 (0x4000000000004000000000000, 0x80000000000000000017012c00000000000000000000000) :=
(br 107
(k 7 19 0x6a87185326c688af1963b41965290634c18237cbb12234c659321c64e86f8d31c64f8418d331c2c46389f1be32c768d528c3ac738af13e2b4518ed13234c3049d1a24687688113227c318e729c15e608e313a20c658d133c3543b458946274639561d627c608e31aa274b9)
cert_51_30)

set_option maxHeartbeats 8000000 in
private theorem cert_51_32 : ClosedState 50 238 (0x4000000000004000000000000, 0x80000000000000000016012c00000000000000000000000) :=
(br 108
(k 4 14 0x1ae2b4668d3176528b316a3a4538e50d12ac6a8e7)
cert_51_31)

set_option maxHeartbeats 8000000 in
private theorem cert_51_33 : ClosedState 50 238 (0x4000000000004000000000000, 0x80000000000000000014012c00000000000000000000000) :=
(br 109
(k 7 19 0x5684c95620420c388a70a71a439c990c628ca50ab19a3944e8a314e2445685926c19a3c8e513a32c4d837c79294699420a3394698a50f6354639621ca28c668c714a1964e8ed2e43b43f8b119626c479d20a51564387b0fe1964b85591e0b93b4729422746f9820cb39c558d319a2b42ac9b1623a426ca518e548699a21ce6b8698cd1ca13231c9b0ed24ccf)
cert_51_32)

set_option maxHeartbeats 8000000 in
private theorem cert_51_34 : ClosedState 50 238 (0x4000000000004000000000000, 0x80000000000000000010012c00000000000000000000000) :=
(br 110
(k 7 21 0xd31d63a43a49b1ae20c34c7488116a2a45c93e1a64c8db0e91962bc931b21be4b8678db1ca2bc4b89f1ae3ac8f0b91ae36c678c713225c8d0cb29c394e31561562bc668e93043346087f0f21c4718970e52ac758d713e588748a50ea26c718ab13e29c32cb12cc34ced)
cert_51_33)

set_option maxHeartbeats 8000000 in
private theorem cert_51_35 : ClosedState 50 238 (0x4000000000004000000000000, 0x80000000000000000000012c00000000000000000000000) :=
(br 112
(k 7 21 0xd935c4386c94e12e33c6c8eb2b45884389b1d62cc4b8dd19e488930d91ae5086593e19627c599da3a42bce70468631ce6086c8e70de3b4990c10661743c89d1323b4538e221c364eb0e71322244292224c4f8dd2ec1964985d9121e433c579363647199a3441822b4bb15e3ace50e71ca3ac5d8991422c45396a0e526c508b10ee2046e8ed1ae33cdb)
cert_51_34)

set_option maxHeartbeats 8000000 in
private theorem cert_51_36 : ClosedState 50 238 (0x4000000000004000000000000, 0x80000000000000000000010c00000000000000000000000) :=
(br 97
(k 8 26 0x32cb30d925c478e91360dd12e26ccb1d2364910871ca1744193a1d61021fc678932bc6c89b2341c23747496a4c8708e511626424c4096a4f8658af0ee26c2f9421ca3345988313227c748eb2a413e2a4e91325286f8cd12623c7587591a01a658a52b43ac668df1323a4a31a61ce3940f8a311e3747594e0d31ca7487495a28cab0759663843b8d30cd2a4b10729223ac3a8729461ca4f8b12e4196728eb38c27c438b31962b4538ab1726a8708e71c66b8578e51522944688f0cf14a4889313a2646684c8b11aa518d91ae38cd107d0fe37c588cd0df23c568d31aa374db)
cert_51_35)

set_option maxHeartbeats 8000000 in
private theorem cert_51_37 : ClosedState 50 238 (0x1000000000004000000000000, 0x800000000000000000bd61cc40000000000000000000000) :=
(br 101
(k 6 15 0xe519a6d8c30298ad36c619423ac1ca619120ed1bc2789b1222a46693e2746886692a0a13947589d1a23b4cf0e529c5282b4669d63b4b1)
(k 8 24 0x1466d8e53b4458428d71ca2849f1561ae5b811a2dced1ae668ab2cc2dc394d717615e668ea0893b4558e51ae2dc8102dccd1422aced1ca2cc8f0a11663a4559a20e511e27c3e88d36c35c5c8830de688ab1364c8728e91ae54810a6b9b63a44587d152344769d605b88d1a26d8bb35c6689b1663a49505b89b1766b82dc5999a2aced1323449d0eb1da26c6b95a15a2742e89b13219a7288130c1da2ac5c86b0ee26c749421d63b4af0a11d26686686f13222c5b8951362e46b9761b63a44589b1ae30c9f152274a50394c3176294558b71d66894e09b13a27cd715636c5b87d1423b435ca513234435c3b4870ed27c7291e17636c768318d12945595a15214c378b711623c6d8992540ee748d11ae6187694e6787586f1062546d8334852b4528a716e3b43346b8eb394b1))

set_option maxHeartbeats 8000000 in
private theorem cert_51_38 : ClosedState 50 238 (0x1000000000004000000000000, 0x800000000000000000bd41cc40000000000000000000000) :=
(br 105
(k 6 14 0xcb0b3156429da35c1b62f8ad1ae1da2ac6d9622a45d93e30c4a8658a1156196668eb12a2a45c8c31a25287689514a2b46894e06d8bb0aced2642ec4f8870d63343b85691e29ccf)
cert_51_37)

set_option maxHeartbeats 8000000 in
private theorem cert_51_39 : ClosedState 50 238 (0x1000000000004000000000000, 0x800000000000000000b941cc40000000000000000000000) :=
(br 110
(k 6 11 0x1964687498626c768769321d63b4b10ed0af1962c4750be22c6b94e12e1545395619a2a4688d72dc26c558e91b635ce5)
cert_51_38)

set_option maxHeartbeats 8000000 in
private theorem cert_51_40 : ClosedState 50 238 (0x1000000000004000000000000, 0x800000000000000000a941cc40000000000000000000000) :=
(br 112
(k 7 23 0xaf1762c44786f1a632c6e8d712e19a374588d72a45986b8e91d432c748ed1661d46e86e91235c810d726417635c5699e1ec7494a15a274588831d63a4698b32542c4598bb13a1bc2b46d1d21a63a4a512a4f835c7690a2bc6e8a912a2ccb709516e334599861d219e4d89f1622746186915a3745985d8cd2dcab0af1ae2dcb908f1d63b4e5)
cert_51_39)

set_option maxHeartbeats 8000000 in
private theorem cert_51_41 : ClosedState 50 238 (0x1000000000004000000000000, 0x800000000000000000a941cc00000000000000000000000) :=
(br 90
(k 6 18 0x72996274758a30729864a8e910e1ca3b4b114e27c196768e11d2698a10e9196528b70eb162678528e9156688db)
cert_51_40)

set_option maxHeartbeats 8000000 in
private theorem cert_51_42 : ClosedState 50 238 (0x1000000000004000000000000, 0x800000000000000000a901cc00000000000000000000000) :=
(br 106
(k 7 20 0x3b46b8cf19a27c548e11ca1ae30c890750ba25430ccd0cd1f45c9421422bc5c94e1ca27c438a71a22cc4c8c32ac14e2cc9f1ca5a82dc6b9362ac318871c233c910b91c2344a50eb19e394558ed2c45d83ac8534c0fe2dc6b9422144f8b114a254698d11866d8698c31ae36cdd)
cert_51_41)

set_option maxHeartbeats 8000000 in
private theorem cert_51_43 : ClosedState 50 238 (0x1000000000004000000000000, 0x800000000000000000a801cc00000000000000000000000) :=
(br 108
(k 7 20 0xc31da2344c8e11ba2ac35c559162841326b8ed16a2aca315a2e41962d4409ca35c4c90e1ae374bb0749ae2ac5a8d3294089136558ad172768dd1ae2946194e17635c588c31ca2accf0cf1866a8679b613639410e2eced2845a8c31b6274538b919e35cb7)
cert_51_42)

set_option maxHeartbeats 8000000 in
private theorem cert_51_44 : ClosedState 50 238 (0x1000000000004000000000000, 0x8000000000000000008801cc00000000000000000000000) :=
(br 113
(k 7 21 0x378570c63ac7287596e23c16e4792a1aa438970ed16e3948d0d514e2eca11b60b73645084899629ca50a712a2ec6993a16a29c7295a33c33ce10d310e3b4568971ca36cb11d207d394678b114a19e5389516e16a4789d0e52ccc3)
cert_51_43)

set_option maxHeartbeats 8000000 in
private theorem cert_51_45 : ClosedState 50 238 (0x1000000000004000000000000, 0x8000000000000000000801cc00000000000000000000000) :=
(br 115
(k 8 26 0x1122144a8971422e47596e0721444586910220c518eb1ae1ac9f0d31a23b49d05c8d71d43599617229c5089f1aa2ec458eb21c748768d11ae3a435c9f09f2bc5186993a1aa35ca90a71a2658698d71aa3aca12941ae32ca930c3b4688af12a1ae34cbb16e3ac344a91864c832c5916e21c35cbb1da0cb134990cb1f41146b1d25885d8951163743d8cb186204e10e91ba2c45288718634c668d50ee1a2374a70a91a2334a12ac3842646d1ba27c6685d9623ac509ca0d528c4e8d71d22ec4a8408d115617c449a61ac1ac289160a53b45899638472922095152344d31ba334728b1076962394438a732c196538ed22c2aca30cd0fe22c689d6116244758a90fe1dc5194a083344548d712a3345895e30c7091e1c22dc758a313e3a4698689565a8618790fe29c25c588bb186438588e119625c7d0971861fc3686b122478b516e28c1fc748bb284e3)
cert_51_44)

set_option maxHeartbeats 8000000 in
private theorem cert_51_46 : ClosedState 50 238 (0x2000000000004000000000000, 0x800000000000000000f2815c00000000000000000000000) :=
(br 92
(k 6 18 0xdd2cc2548d13226c528d508712a354374b514a26c9f1062b4354a90df31c3ac768d529c4b8769a21b225c338a914e344ab0eb2c437cd3)
(k 8 20 0x3343a8af196244449423a43544a88115a37415a509da3a4334768af224b30ed1be3a4cf07599e4c8768759ba1ba19cad0eb1361744f96a0cf374990ed2949d07599e37c3f89b126274528ed19a63832c598cf3ac748a318e274669520579ba354df1da3a4ab0528d53ac7694e0ed3ac334b515628c5787712a31c549621da09d0fe568e919e2a4598a718e18e33c871463b4eb1960c73b46e8cb334d10950669122ac6e9da1ba19a768c716a528568cf24424c99033cad12a6a8a52a41d2479a205f0fe344529d225c6786795a264b10eb1aa17c5089912e27ca734c1aa33ceb12a3a432c7496a1d2358748df1dc6e867897142254b10cb1d233c6a91a1d23744086a92a244548b111a3349b0748eb16a3b89519a13a598a10d626c6a94a0e919cc70df2ac69833ceb29cd9))

set_option maxHeartbeats 8000000 in
private theorem cert_51_47 : ClosedState 50 238 (0x2000000000004000000000000, 0x800000000000000000f2015c00000000000000000000000) :=
(br 107
(k 5 16 0xed1a61a62c46393a1b25089f0df2cc558b90df264364a515a29c3b45988d3446a8cf)
cert_51_46)

set_option maxHeartbeats 8000000 in
private theorem cert_51_48 : ClosedState 50 238 (0x2000000000004000000000000, 0x800000000000000000f0015c00000000000000000000000) :=
(br 109
(k 6 16 0x1aa1d63b4a10ed2c41465088f196234890dd1aa4c86f8a114e234578ed2446386f8d91aa31c6e9361aa2dc9f07696e2646a8b118e52827c5b9d63b46f8c714e568759521da5c8d7)
cert_51_47)

set_option maxHeartbeats 8000000 in
private theorem cert_51_49 : ClosedState 50 238 (0x2000000000004000000000000, 0x800000000000000000e0015c00000000000000000000000) :=
(br 112
(k 6 17 0x19e35c6d8af1a23b4668b106699e3b4408d510a2447595a26c2b46a9661ae3b44b8d527c3b4428951ae2cc6a8972dc7486c9561b22746d8ed2d43acb9)
cert_51_48)

set_option maxHeartbeats 8000000 in
private theorem cert_51_50 : ClosedState 50 238 (0x2000000000004000000000000, 0x800000000000000000c0015c00000000000000000000000) :=
(br 113
(k 6 16 0x12219c3a8970ba35c4a8b70ed3ac37c758b11ae294688e127437c528fe09537c7596a13e2544e8cf14e2c46b9523a42d4748eb13e29c2e4a91c2638db)
cert_51_49)

set_option maxHeartbeats 8000000 in
private theorem cert_51_51 : ClosedState 50 238 (0x2000000000004000000000000, 0x80000000000000000080015c00000000000000000000000) :=
(br 114
(k 8 29 0x598a21aca91b21e46d8ed1c21da3848509d1be21c67922224344971ae067952274cb1c236c768d12541a2658df1c22143d8db1b2578678679061ec6b8e108327432c790de36cad0df19e17c4289b0f62bc7088912e4c81c23d95a3646890216e37c6b8489322242186f92e26cb909719a3b46b8e127c3346b88d1c2638408991ae1ec32cad11a31c3785c92e518548d10d92cc708ad10225c6394e11a20c538b31da334578d92ac1e4558d71967184d8cb14627c2cc8d15a2ac718c73a42cc2386f19e1be3a837ccb20437c4d89516e4c8e11d20f63846795a1c22b47495e1c24f8db1da5a8eb)
cert_51_50)

set_option maxHeartbeats 8000000 in
private theorem cert_51_52 : ClosedState 50 238 (0x2000000000004000000000000, 0x80000000000000000000015c00000000000000000000000) :=
(br 115
(k 6 17 0x334cb0cd2dcb10eb36c508ab1321d6528e91a639432c6d8cd1623a4698a514229c759521be3946d86f91a37476972384718d7)
cert_51_51)

set_option maxHeartbeats 8000000 in
private theorem cert_51_53 : ClosedState 50 238 (0x8000000000004000000000000, 0x800000000000000000f0017c00000000000000000000000) :=
(br 105
(k 7 19 0x3b4678a71b63746b85388f1565683f8b1126224558cf11e29c6d93e15a36c6a9460438af3a4b115a29c478a925445812a588cb15a748d928468833cad10e3443ac768ad1a25889f14652823ce91021c43a4951521f4558cf1ba1d25689f14e294508db1a25a83a4d7196344528b51ba36cb9)
(k 8 26 0x953ac8b2d46d84c8692b45789d0759aa528cd1462ac768758ed14a2bc6e85589914a3ac4792a156568cd0ed28cd10d50d519e758a72845487686d8ed3ac468ab0ed2b4509620993b45a89f11a1f4418a714a1da758bb0d11d6588a10529d66d9721623ac6d8768d51ba36ca314a1b63343b48d14a2144f8dd1a25c8758d520cd702946a8cb14235c5c9be339b212233432c3b86923c428668d52244589708b1d440815e6596a4386593236c6c8cf0769963343a881112264348db1b225c950d51623b46695a0ce3acb90ed35c1322e4b502a2a46d8cd19e2bc6b93a12e36c3f8b719a32c3345a97235c9f07699633c6c8d51ae2c42bc5890e10e2c4890eb16233c348d723c3549f06d15e2a4308710fe23c3488913233c9d08b2b48d07d0d619a24cb508f22c3544993235c6c8ad176508668d91762a46d8d512e5186b88b1321f41b8bb10e2b46c8cd2ace9))

set_option maxHeartbeats 8000000 in
private theorem cert_51_54 : ClosedState 50 238 (0x8000000000004000000000000, 0x800000000000000000d0017c00000000000000000000000) :=
(br 113
(k 6 16 0x1d635c538751a21ae56832c7489d17635cb92346789b1b21d23446b8d9284768d309115a28c4f8db2943a46b95209b2643e8d316e3ac688a519e36cb5)
cert_51_53)

set_option maxHeartbeats 8000000 in
private theorem cert_51_55 : ClosedState 50 238 (0x8000000000004000000000000, 0x80000000000000000090017c00000000000000000000000) :=
(br 114
(k 6 15 0x1a213657893112274468ed0b71d2344b11321ae344768e92e41a26a8d71762e44d9421d236c768d732c32c688a11ae53817c6b972718eb)
cert_51_54)

set_option maxHeartbeats 8000000 in
private theorem cert_51_56 : ClosedState 50 238 (0x8000000000004000000000000, 0x80000000000000000010017c00000000000000000000000) :=
(br 115
(k 7 18 0x5a8db19a16e748126224758db2d4cb1da488a31761ba468a10d31a21dc5194a1d22ec6d9c608d0be658a11d63444089f1c62945d8a315636c6e9520591026889b1523ac698e92bc0cb12a1fc490b63ac4892617c6d8658b71d24482d46d9263b86d8eb20c32c5a8eb1b6548ab176284b1)
cert_51_55)

set_option maxHeartbeats 8000000 in
private theorem cert_51_57 : ClosedState 50 238 (0x8000000000004000000000000, 0x80000000000000000000017c00000000000000000000000) :=
(br 112
(k 0 0 0x0)
cert_51_56)

set_option maxHeartbeats 8000000 in
private theorem cert_51_58 : ClosedState 50 238 (0x400000000000000004000000000000, 0x8000000000000000004011fc00000000000000000000000) :=
(br 102
(k 7 19 0x738db16e15c6a8711761123a4388bb1ae1dc4d94a0e92bc4286f1ce1c45d92a3643647906a95e1e4749720f2488578771ce294418b31262ec6c8598b72446993a17608a5986f1121b64089b11e25c738599a624c1e4698870de35ca52840b736c790b71b64e8e71a65885d87112a284738911623546c8db2d40e21e43e86d23c4088d0970ea4485b90a2445a8a112a708e3)
(k 8 23 0x2ecd30b32943e88913633c738dd1c635c364d506988919e39cd91c635c659420d51ba748ab1221dc738e319e2ec3649b0ab19e4a86588f15e24c4d8ab1c62ec830749a63645d8d528c6f86c8d329c1d26993e5a8db05d8f2154718d51062346586786c94a104408991ae1e44888512a27c254e934c5389d1ba09b1766c8d31ba38c6f8db2d43746b8d328cad01242095a1764c829ccf1c44287b112284498ab16a6c9c21b22ac364708db1c65a86992e1ec4489b0cb0f62248111e0cb2843d86b1d22743e88f1c236c6b94a39c6e8d52c40a11566c8dd16a4583646f89f32c538ab1e412e2d46f89332c4a89916238c6e93a0933646a9461b2578e71b635cb9))

set_option maxHeartbeats 8000000 in
private theorem cert_51_59 : ClosedState 50 238 (0x400000000000000004000000000000, 0x8000000000000000004001fc00000000000000000000000) :=
(br 104
(k 5 12 0x5b8cb0d92bc3347f11e16e3348b08f2ec1ce6c85b99a2eca314e38c6e8d5)
cert_51_58)

set_option maxHeartbeats 8000000 in
private theorem cert_51_60 : ClosedState 50 238 (0x400000000000000004000000000000, 0x8000000000000000000001fc00000000000000000000000) :=
(br 114
(k 6 19 0x35c4388d156354448b31b21a2488cf0d51c24d865883112264488ab1c22ecb513e1b24082846788915a658b31a23f8344d71562bc5b8cf1aa3643649b1f435c598d114626c6c97205f1365d8b91562dc6c8d52c42cccd)
cert_51_59)

set_option maxHeartbeats 8000000 in
private theorem cert_51_61 : ClosedState 50 238 (0x200000000000000004000000000000, 0x8000000000000000042039fc00000000000000000000000) :=
(br 90
(k 5 14 0x8b0e70d513e20c930c2384b31723746c89d08f2c416e658d9172538db)
(k 8 23 0x658d90364b7136234b31b62eccd0d912637c6a8dd05b9b224c478df1ba598af1ce5284a8599222344787d13e2bc6e9c21b23741d4d52642ec5789f1c232ca1036ccd112374498952dc1ae5b89f2cc3787d1323846f8a50e11ba5d85d8b72847393a196364364b713a27c738db0e735ca706b8b311a3a4578d91ba254cb0792ec6a8364d713a3544d8e91b6374991c21aa28c578d929cb10e71062ec3089b0fa26436ca50db1b4708df1ba0519b62745d9ae39c6e8df1963b8a709d1621c45d88313629c6f8dd27c3348b2e41622dc749962445d837ccb1763c8db1ba1b25c837ccb17636c9f0599aa36c6c94235ca90d91b616e4687d05b8e12ec5c93228c0e9354669763846e90237c6b83c9960cd32c8b13e1ae3746a8db132384b103b97635c6a8b111632ca10cb1623a46d89911e2ec27cd70d716e508df2743844b8dd1b623c4f8384b72846f8d72a4ad))

set_option maxHeartbeats 8000000 in
private theorem cert_51_62 : ClosedState 50 238 (0x200000000000000004000000000000, 0x8000000000000000042031fc00000000000000000000000) :=
(br 103
(k 6 14 0x162204364891ce0db2c47d11629c2dc5794a37c3648d0a51062ec748df1ce4c8348659622346c8a713e35ca90891262dc548e71b250829c4b85508239c3399636cb5)
cert_51_61)

set_option maxHeartbeats 8000000 in
private theorem cert_51_63 : ClosedState 50 238 (0x200000000000000004000000000000, 0x8000000000000000042021fc00000000000000000000000) :=
(br 104
(k 5 12 0xea2546f8dd2ec528db19a1d239c3e89d1763346e96619e2eca70bb1422744189515a28c6c95e1762bcb9)
cert_51_62)

set_option maxHeartbeats 8000000 in
private theorem cert_51_64 : ClosedState 50 238 (0x200000000000000004000000000000, 0x8000000000000000042001fc00000000000000000000000) :=
(br 105
(k 5 13 0xd50f6384748a51ba24c6d8d10a51ba5c8a10d12b42c4cf)
cert_51_63)

set_option maxHeartbeats 8000000 in
private theorem cert_51_65 : ClosedState 50 238 (0x200000000000000004000000000000, 0x8000000000000000040001fc00000000000000000000000) :=
(br 113
(k 6 11 0xcf16e3845d8d90b71be52820ccf1a22c4b50df16a5186c8d12b41965b8df19e3447f0cf19637c6886796a2cc7d)
cert_51_64)

set_option maxHeartbeats 8000000 in
private theorem cert_51_66 : ClosedState 50 238 (0x100000000000000004000000000000, 0x8000000000000000066011fc00000000000000000000000) :=
(br 103
(k 6 21 0x7b1b62ec3b8a111e698dd0b110236c6e8891261e44e87511e25c468a51f4598669160a5334b713216222c3888f16e2ec528992a46b8cb)
(k 8 23 0xdd364354d311a23c668e70cd1aa2d42c48f1362e46e8db2a405492a578b51362e46e9aa384bb05b9b234c478cd22c354a30cd1a6364588bb1aa36ca105d99a34c9f0d5172364354588d92344f87097636c364dd2041622a44389713e658d31b62ec19a5d8d31063745089f1b66a86a91a3f84e8930a93844c88d0d32c4364738b11ba408db0dd1a636c588b93547d08711e1b63f8890cd2745886993e06a264bb05d9722d44d8af11e384e71ec0fe39c6e9b234c1ba5d8b91b66a89f0708bb2dc5a8d51a623c4f99a1ce354a12940a9354709762dc6c8990cd2e43549b13a1724f8b11ba5582344e86c94a224b71622645d8dd0bb0fe25c6e96a1b23345c9aa0d53346c8b72843346c95e384739661b234c364b910a0b7364a514239c6a8db35c3346c88d05a9aa204468dd1fc3344389f2743846c9a62c434c6e8cd1c2528698b11b236ca106a95e3746695235cad))

set_option maxHeartbeats 8000000 in
private theorem cert_51_67 : ClosedState 50 238 (0x100000000000000004000000000000, 0x8000000000000000066001fc00000000000000000000000) :=
(br 104
(k 5 11 0xd715a2ec668598528fe2346b85f17623cb708d11e34c588bb28c678d5)
cert_51_66)

set_option maxHeartbeats 8000000 in
private theorem cert_51_68 : ClosedState 50 238 (0x100000000000000004000000000000, 0x8000000000000000064001fc00000000000000000000000) :=
(br 113
(k 0 0 0x0)
cert_51_67)

set_option maxHeartbeats 8000000 in
private theorem cert_51_69 : ClosedState 50 238 (0x100000000000000004000000000000, 0x8000000000000000060001fc00000000000000000000000) :=
(br 114
(k 7 20 0x16a274b70d119e3748f1aa1a23645891a38c5c85c8cd25c33cad0cd11a2c46a8e319e438658cd1062dc4d8b116a3546c95e0cd33c6a85f0f62245c8e3284184588971422646e8d91aa2b4718b91a24082cc611a20c23744088d15222c6a8e311c3445a8811c61984e9061a24b8fe19e354568e316a3749f05496e364688ad16a2e4718d51f4344bb0d128c1c6668dd1aa2ecab)
cert_51_68)

set_option maxHeartbeats 8000000 in
private theorem cert_51_70 : ClosedState 50 238 (0x40000000000000004000000000000, 0x8000000000000000078005fc00000000000000000000000) :=
(br 101
(k 6 13 0xdb2d46b86a8a91b635cad0b525433c6a9a21b23444c8b72343544986f0d51cca105b0d21bc4188d12e3646b9360db2d49d05a9aa2644b87311e224598d919e488e3)
(k 8 23 0xaf0ab1c6136508891c25d8dd1b206a9422ac7095e15635c9f10e25c27cb70e122c6c84b8e31ae1ae4c8792b46e8508af13e6f9720499722144788d15e26c6c8b13546b9520dd2ec3646e8d71c25c86b95e0af3546e95a4183845c89f11e1c2438af1b26a8db2d435435cad1be0af2cc6c8d72a426ca133c2ec6a8a713227c468b715e16e2ec569422a436cb519e1ae29c718db2c46c86c9ba4082c4dd10e36c508ad06d96a6a8d701c86f10a26c6d8d915a6a8dd1ae5c85b8d71aa364af1fc1c26b8b71762ac36c38c3f88710222445942116348851b226c468991ae0932e4bb3543645a8a11ae354cf1f4354708df0f6374588cf0d915e3846f87926435c418cf1665d81666e8af2dc3c8578b91665a8708df0e6438d90fe498708df1aa35c8d04697637c5b85d8b32d46e8cf23c2d46e8e125419e568df27433c5b8bb2842ec6b94e28cd1))

set_option maxHeartbeats 8000000 in
private theorem cert_51_71 : ClosedState 50 238 (0x40000000000000004000000000000, 0x8000000000000000078001fc00000000000000000000000) :=
(br 102
(k 6 16 0xb11c23446a8d704e96e6585995e1722c46892e0fa2e4678e124c1d4678d71662c45c93615a2a46a8b31ba35c8f0d10e21a43447d0de2bc4082ccb711e354a91c2468890cb1aa184498cf162344709421664f8e3)
cert_51_70)

set_option maxHeartbeats 8000000 in
private theorem cert_51_72 : ClosedState 50 238 (0x4000000000000, 0x800000000000000007e401fc00000000000000000000000) :=
(br 112
(k 8 29 0x19e3646983340d32c6b8d111e15a20c4488b1ae0df1a6204428d12b44589d1961e434c8711220c548d733c34c5288310e1a26588f1126689306f8cd33c478d726c6c95e2ac0d32b44d8d70cf32caf12a24c538d527c3644987310e2a4688d71a627c3546c94e2bcb106c89711a37cad06f93e20c558a91e46886790e0a73543a89111e27c4b92a13a5889b2cc35c488a715a0f235c55952284598668cb24c5889f1aa264b705699e27420c8912e15a344ab1261a23645588f1c410a569021b233469893294334498991125b86c8d12cc3645b94e27cbb068926214578428e22dc2eca712a1a234c568b72842843d89715e2dc538ea176588d90d32746d96a1aa35c5a8db0d92bc5b8930df2cc1be6c8d529c37c6c9761be3646a89314e1eca116226cb9)
(k 7 15 0x6c8ab0d70ea28c4f86c9565986889711224c6786794e1b25986b93a27cb70d315635c1aa5586f0fa34c6d8cf11a6889b1465d86b8d31322cc19e6694a2ec4f95a1a226c5b8bb15e2644e8cb1b65a817c208951421e4448cd1b26a8970d632cb9))

set_option maxHeartbeats 8000000 in
private theorem cert_51_73 : ClosedState 50 238 (0x4000000000000, 0x800000000000000007e001fc00000000000000000000000) :=
(br 110
(k 7 20 0x1c236c36c36ca51262a4668d92bc33c689560cd1a6708df15626c6b95a0cb1a633ca515629c4a8d714626cb31621262344488f13a35c588830ea1c237cad1362bc35cab0b128c4c96e1a22b46b8db1622dcd506993a36c668b10b12cc538ab27c37c7085995215434c658cf1a2368528cf1ae3c86590a24433c4a96a0e124c2cc7513e668891b6364589020b31aa27c669be384b9)
cert_51_72)

set_option maxHeartbeats 8000000 in
private theorem cert_51_74 : ClosedState 50 238 (0x4000000000000, 0x800000000000000007c001fc00000000000000000000000) :=
(br 113
(k 8 21 0x1b22e424c6c8dd12a5986c96e0b72346d87f1ba2ac35cd313e172254688dd2cc850d528c3743f8df0f21aa5189f1b635ca90d31b24e8698d12842dc698b90ea3544189d1b628c5489f0d3284a50d9176176354ab0dd1e4374b30b714637ca50db11e1e44f90a20c6b8a12b437c6999e1be1be374a71b21be3647096e1be3647f12e1a64e8364d526c678538b91a633ca10d31a2528db2d41ae3546888715a36c5989f21409d2dcd71aa3846d8dd1a66c8698b5045244568d91b6508fa0b71ba6c8d31b633c3646e9521ba33c2dc7d14a23cb52c429c34c7f11e27c4b8a119e37ccb)
cert_51_73)

set_option maxHeartbeats 8000000 in
private theorem cert_51_75 : ClosedState 50 238 (0x4000000000000, 0x8000000000000000078001fc00000000000000000000000) :=
(br 114
cert_51_71
cert_51_74)

set_option maxHeartbeats 8000000 in
private theorem cert_51 : ClosedState 50 238 (0x4000000000000, 0x80000000000000000000000000000000000000000000000) :=
(br 94
(br 100
(k 8 26 0x28c5d828ce31da3a47396e1761b44284f16a34c6786b13a3147693e1da33c6d94e1d23b4698db2ac1ce608a31a633c6286c8eb19e388ab16e182509521461dc6d8a71562dcad07593e29c6c8ed19e2dc364850ed2b43aca5156176509661d629c5b8cf1a66583b4eb24c1e4758b31da364558d31b61ce2dc548db3047199a18a2b4678b7142224314bb19a18a478698cf176284a51d21d232cb505b8ad3846788729cdf0659be27c538e71a63b4558cd2e4182738e318a264658ed1be24c1825388b13e28c5d9421be5c8cd1d63a46c9ca1461be428e31d61be28c658e52746d89b0b71b66c8758e718a548ab0eb1b228cad0e3142528cf0b71be668364791ca22cb32fc1be768cb17e36c7189f1823a4d70bf1661ac558ed18a32c688c116e1562dc6b8cf18a304a91b6384dd)
(br 98
(k 8 20 0x728eb2b4748db05c8c33947594632c1ce32ce51d62cc6d8a52741ce728eb15a0b939475942548d51561d228c478b91aa2c4618a919e274528ab2bc3b4678759662944f8dd09719e3546e8f236c618e534c3945189311220c6d89914a25c558d30eb284708dd2ec15e33ceb1a623c738ed34434cd70bb1a6264508a310e1fc7485d91639c34cb311e172618618ed0f622c7587711e2cc568d125c2cc688c31a61e4749261ae21c5c8c332c679be1161ca508811362c422c851c21ca4f87092e29c6e8cf1b61b6548ab2fc2fc718d11aa2cc418e11761ca2fc528e125c75817ca315a538ab1ba3a4d9)
(br 97
(k 8 25 0x39c5589f14e28c4d89913a284528cf1a23546d8738ed16233c5685695e1822b4851ae2643849f0af2ac6a9a61ce1d44287f14636c6a8ab0db1ce4d8af1a233c4f8a51663b4cd1720a71ae264e72a4384768cb13a26c4c8a91b65a8558831c227c5788516a26c518d13a43a4708cd1b6354679b20fe7180b22b89319a354a11b2144468e70a125c3547196a1b25583a9021ae548d31322bc2acad1723a4df07393632c3c88919a3846b8b30a927428c5989b1024689909b0ae3a4598cb25c2644b8ed17236c709261c635c7093e12e39c6c8e11b65387495e11a2cc768932b4e5)
(br 118
(k 8 26 0x688a116239c6b89b0cb136384748e730432c6b9ca1ca538668d71964f8668e512a27c739661c20c123c2289d146294438d712a2cc5c8d1334538e51b6578708b314221c4d8e72ac2c4dd0518c11242f8750811563c8cd0e736c4a84a9422c4729a60871361fcc10e521435c698f22dc6d8728d7136508e90e529cad0d30b725c3587f14e28c668609c2374748d11ca2c45c9b20e712a698931963a46689b142384538e51b236cb50e910621c6c8dd1ce35c5a86993e26ccf0498b3284558991723645187719a3a4569be1ce37ce3)
(br 113
(k 8 29 0x1d23945d8dd1062c43b85d95a384478990d71723748b13e1b222c688dd2cc2dc558fa11e3944f8b90fe1724588321c2ec4c89d0e61f4438d11c25083b8b715623ca30e51422ac5c9361be3743a88310e1b25b89b0b727435ca91d227ca50b11c21d24d88314a1dc6f96a1be28c5a8dd13e2ec7492a0dd3946f8b51363844e92633c1b2374518b522c364ab0ad1563e8870df2942d4b11423846797e39c33c498850fe2a45c89b1763846c89f3ac1d6518b91521d62a46f9161e4528dd32c2dc748cf10e39c658d11d637cc1)
cert_51_7)))))
(br 95
(br 100
(k 8 28 0x10a2ecd51960ab3945c89f12a21c478cf1363845d9221b24c86593a39c116768e31ce5b83745c9ca39c718ab16e2645d89b0e7132538d528c52832c6e9ca384538b117636c4e8a51ce548d107d13236c688ed14a39ceb08f142234678db1ba2a4388e114e2ac768a51723545195a1aa3747289d0e51c65387594a36c4d8a91ce384c70eb1ce1aa2b4558a308a3c839cd91122ec8b1ca598708ab1762741b25b93624c5c8cf0e12b4468dd18e1ca548a314a38ccd0d919a274638b11b6374678d11c26b85c8db1262ec3449911e17248853136364668a51462a46b8498db2b435c7096e6f84f86f8be0cc5088b13a2a422c729461aa538e31c21be28cad16233cc5)
(br 98
(k 7 28 0x37cd110a26c5a8bb1a612639c578a31765289d18e2b413a68889234508a90a11524f86892e3640c715266899166344e914627c568ed2ac39c578891b22645089f35439ca70910ee1ec4788510220c468e91a62844b86c95626c548ad36c39cd70af16a36c4b8c71b26e86699e0af3a4768b52c41b2568508ab28c588e71d2374e30578b13a4718a11b237ce507499a394e1)
cert_51_17))
(br 100
(br 98
(k 8 27 0x1aa4f95215a196718e11ce394509161e430c708e30de34c7293a0ad274698a9102354a70359be4d86c86c95a18c688c31ca29c548d528c27c538991aa36c6b95615630c6d89f1ce38cb50450f220c558a31363846d8d51ce2d4538d31ae5c82944d8b510e30c409be29c5c8ab1c639c931d20d71be4e8d31aa1f45a8a91ce2041ca4f9724886c89313675827cd30f22445a8a71ce394b10e51be2d4448c314a2ac6b8b10e53a46a8eb15a36c8f08111e2ac618e91a62b44f96612629c6b8a10c2244738b31ca7686f89316634c508a51d614a4d8e31aa36c6c8e12ec14e2ec408e91c62c4e51ce3ac364d513e1ca27cd30bb3b48d0699be2d4738ed1b6394cf0df1961e4588b916626cdd)
cert_51_26)
(br 98
cert_51_36
(br 96
(br 111
(k 0 0 0x0)
(br 99
(k 8 24 0xe339c448b718626c871ba34437439c6e96e30c468688d3294a30e72541c6294ed1865689f0718911f4478af13a2345c8a70e32b42b4cb13e50821c519da39c508d31a22b44f95608d3b45789f3a41a63a4ad12a3644f99e1ce374568619d22bc4f9521d26d8468ab1362e438ca111e3b4658dd1ce728394749862bc6c8dd14a36cd703d8831a6748d91563b439c8914e23c6d86d94a1b6548748db1ae5786c8db32c36c9f1321d235ca316e1ce729621322a4588d91a63746d8d71866a8e1)
cert_51_45))
(br 97
cert_51_52
(br 99
cert_51_57
(br 118
cert_51_60
(br 117
cert_51_65
(br 116
cert_51_69
(br 115
(k 8 25 0x4a9a62dc658728d31961aa32ca33444e83c85f13a1bc498811be38414e6a97636c2343c899102354cb1ae374a906a96e34c5d94209b14e2dcd51ba3446594a166344728db10632c4885b8ee1fc32c871361ca34c659261a637c7287f1ba26c5d8d528c344970e527c2ec6d8d116e3746a8e129c2ec418a31ca36c34c7288d1d44f9521a65286a8b313e1b44c86a9461a65283b0d626c728e1284b90e52c4047922728d314665834c4a99628c2c8af1ba4c8698e50fa374a90d3294394b11363842a4478a510e6f89f17636cb50d113a1e4448910d32a46e8e503a8b132c930a91a2518728b123c2047293612a23c498e51365585d8d52846f99a0cb3946f8cd1a628437c698cb1a22c4a507299637cb533c34ce3)
cert_51_75)))))))))))

end Case50

namespace Case51
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 51 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 51 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 51 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 51 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 51 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem cert_52_0 : ClosedState 51 238 (0x20200000000008000000000000, 0x40000000000000000004001000000000000000000000000) :=
(br 94
(k 6 18 0x142394758d51c63a438c469361a637ca50b51364a87593a1d6354448b51c426c468c51be3546b94e1a6548c70b514a5185a8d70de34cb11a208927c5b88d18a344e1)
(k 8 26 0x1c237ca50c9254408e31b233c37c728c91b2368739da0e53243d8d91da468294bf1d633c769421d62544d8611164e8738b919e3b4a30e716627c3947391633cd507b102234758e312a3546c94e1a637c578e917e26c4a8e311e29c3849f1922846789d146364a90599923b4468e119e354d107d11a254368af1521da39ca519e2742e48f0e71be294b30a52845196214a3b45088119e2c45386f8cf3241da39c679ca4b8a31a2354b50b914a37c6c8e51aa29c4d8a135c1b22047494a1cc718eb19e2344a8a11922d44e8e50d92a42d47294e344b70d31ae1b4468df0df2d41b4e91a2394394a309d0ae2047588d2dc394758df3242d4698d11ae6a9261a22e4708df1b22a4758d71aa638458e51a63b46a8e71ae204718369361ca5389d0e31ce35ca915e11a3244f8e328426c508d714a5184e8e32dc39c5b96a1ae34c768e124cc5))

set_option maxHeartbeats 8000000 in
private theorem cert_52_1 : ClosedState 51 238 (0x20200000000008000000000000, 0x40000000000000000000001000000000000000000000000) :=
(br 110
(k 0 0 0x0)
cert_52_0)

set_option maxHeartbeats 8000000 in
private theorem cert_52_2 : ClosedState 51 238 (0x200000000008000000000000, 0x4000000000000000060413f800000000000000000000000) :=
(br 116
(k 6 20 0x2645388116636c5b89517a16a3f85e91e274718e50d31b2548408b311e274718e517a508e10d333c34c728991362f46d8b71b2384930bd1c63844e8e51ce5582543e9a6364af)
(k 8 23 0x1a62d4e30b9394508728e61f416a1f45989d3549b0e52f45282d44d9ca364d706a9ca364a30e51323645e9561c635c3f8a936c1aa1c4528b319e5e835cd324c5c81267288b35c5c94226c549be10a2846c8bd0e317234c6c8db35c3645e8d726c2e4a329c1aa598a509913a5c88d12e0d32e45989d1ca4a86f8e526c1726f94238c37ca90a11ca33c6d87913238cab0b50ee2cc4b88d156394588db1ae498a339c39c5987313e33c588d71021aa1aa33ca90da1a44c86f0ea1f46b97236c36cbd0bd1aa5687910a2742f4a7142364af0db1ca2541ce5e8e528436c9f1521ce6c8738d314a4b86c9460e335c739361ca5396e0971ae568b70fa294738df05b8a52bc738d71b25486c87f1c62341b4970b71be438ea11a2947708d1be39c8b0d91724989f0cf2cc5a89d0d929c5184f8b71ce38cbd093394e1))

set_option maxHeartbeats 8000000 in
private theorem cert_52_3 : ClosedState 51 238 (0x200000000008000000000000, 0x4000000000000000040413f800000000000000000000000) :=
(br 117
(k 7 18 0x14a2344d8e312a162384ad1be0cf28c568b712433c3d0ad16e3849d0db27c19e39c990fa2dc6f9421ae384ab0cf1b65e8678b73a437c7189513a3a4709660f22745b8e129c2bc4e88d11e35c558e909d0e62345294e2b4d5)
cert_52_2)

set_option maxHeartbeats 8000000 in
private theorem cert_52_4 : ClosedState 51 238 (0x200000000008000000000000, 0x4000000000000000040413d800000000000000000000000) :=
(br 97
(k 7 16 0x17239c748d90b51d239ca10b926c4e87494a16e34c5a8cf2c433c5a8811b2518738d71c637ca90e529c1be20c468b719e728eb2b4364748a511a274758ad14e6a86b8d51c639c6f9b60ad1a633cd51b639c748851c2364af)
cert_52_3)

set_option maxHeartbeats 8000000 in
private theorem cert_52_5 : ClosedState 51 238 (0x200000000008000000000000, 0x4000000000000000040403d800000000000000000000000) :=
(br 104
(k 7 20 0xe10b51a635ca90e515237cad0de10e2f46c8d52342cc5e8cf2644a82644a8b51526f8e92ac4e8478951ca264588b327c34c6b96e11e0ec2689510617c4e8b726c26c5a9461a65387087910a274538b31b2578db0990991d4678771123643543b89f0ab29c4c88325414e3a91a09628c4687d13636cad3ac2bc4287293a13a538d91362c4c3)
cert_52_4)

set_option maxHeartbeats 8000000 in
private theorem cert_52_6 : ClosedState 51 238 (0x200000000008000000000000, 0x4000000000000000000403d800000000000000000000000) :=
(br 118
(k 7 30 0x11634c3b87f1062a45a88f12e3944e8e319e508850a110a3986186f1a625c7d1ce1be394b70b512e16a52833cad1cc4e84e86d162478548db064728e724c25c369361ca4f85b8ad10233c739b209b14a568e52cc364a30e51b226c3648f0e62cce10a11b2538364a913a25c5a8db1c27486c95e0e5274618d70e61ecd1)
cert_52_5)

set_option maxHeartbeats 8000000 in
private theorem cert_52_7 : ClosedState 51 238 (0x200000000008000000000000, 0x40000000000000000004039800000000000000000000000) :=
(br 98
(k 7 23 0x7189d0a30fe344479d63b41c66c8eb35c1044b94207d3acab0569d62647694a0eb1a235cbd132438264bd10a2844f89526c5a83b4ad34c10a364b711e26451871942294c304b9d6264478ed1a62ac930d92a41a2758d31b2214af1ce0eb2041d89f0ae30c4d8651ce2643acbd1a21123ac8f1a66f8568a916a3447089514629c4e9660a53ac718ab1ce37c39ca913a344618364eb1c6408d714e6a84c8ed1aa294288871023443545298635cdb)
cert_52_6)

set_option maxHeartbeats 8000000 in
private theorem cert_52_8 : ClosedState 51 238 (0x200000000008000000000000, 0x40000000000000000004031800000000000000000000000) :=
(br 99
(k 6 18 0x6d8ed1a213a2046d9ae1ca5585b9ce38c35ca11d21ce35c3f88d1325e86b8a53140d22943f8b32846b8ad1863b46a8d126c0c3274a315a38c478e90e21fc4f8cf11a5c8a91be3ac6c8e1)
cert_52_7)

set_option maxHeartbeats 8000000 in
private theorem cert_52_9 : ClosedState 51 238 (0x200000000008000000000000, 0x40000000000000000004031000000000000000000000000) :=
(br 95
(k 7 17 0x428e718e38c729d21d22a4678b51b2518b10638d738c678ed1a6294ad0ad0f627c748e514a5386c8e71d61fc768d336c3a4528e71ca172678d72ac1d2264549ce6f837cb91d234c768d92bc2bc598791b6364738e909f1ca5284590227436ca715a2d4d502ac5f2bc6c8a313e34c6b8b53441a24c8ab1523b46787695a29ce1)
cert_52_8)

set_option maxHeartbeats 8000000 in
private theorem cert_52_10 : ClosedState 51 238 (0x200000000008000000000000, 0x40000000000000000004021000000000000000000000000) :=
(br 100
(k 8 23 0x27ce50b918a498748e11be294418890d316a4a8ee07524c429360c5354748d31c2344ab12e29c37c74942068926284479ca3ac5a8d528c354d90df1d238ced0364d538c708ed1be548394850e124c768a10ed2a4b30c510e25c428a51660ea3449b1d21da3a4a70e9284558b91b6364af0b5132364364c512a1d2508a71a6384688ab2dc344558971a621c5989514212a5c85c96a36ccf0469ca38c7489b1c22dc2846895637c548d91d66383844d946354688ed1be0db17c5095e38cbf)
cert_52_9)

set_option maxHeartbeats 8000000 in
private theorem cert_52_11 : ClosedState 51 238 (0x200000000008000000000000, 0x40000000000000000000021000000000000000000000000) :=
(br 110
(k 0 0 0x0)
cert_52_10)

set_option maxHeartbeats 8000000 in
private theorem cert_52_12 : ClosedState 51 238 (0x400000000008000000000000, 0x400000000000000005438ed281000000000000000000000) :=
(br 83
(k 5 13 0xdf15a05c9c22c4758d137c4c8d52fc4d8344eb28c598a1)
(k 8 23 0x1061f4688e110e1d4568851c62d4d502444a9ce3acb31c2344384689261d639c508e11264d9a60df2cc3887705f0ea1e46b13a24c1aa4884b10e24c8f0d526c5083acd50e2568e30d32e42c8e10b1172384739065582cc951ce1be4c89b1a61aa384ad0d32e45084188d0e6224508b927417235448883166344df1ce384ab02448b0fe1e45588321c3b8b538cbf013a599d66a824ceb2b45c93e1c634c2c47089f3444d83acd51be5981723888f12e1ec448b31a6384689be354bf1320e33ac708970ee184598df13222434c7097e5695e0d317e2c4eb1c2027ceb2b4478851326992622c132758e12bc738e33743ac10e25c5a9d639cdd1662c45f8e304f8873ac718739560eb27cb517e2c4d113a354a3022c3a8b90c637c7f1c22242b49b1666984497e25c1ce7586d112384428b53441a62485f0ea2ac4c8df0eb2fc438dd2bc4e839cd327ca5))

set_option maxHeartbeats 8000000 in
private theorem cert_52_13 : ClosedState 51 238 (0x400000000008000000000000, 0x400000000000000005438ed280000000000000000000000) :=
(br 84
(k 4 8 0xe11ce698df13a294518a7)
cert_52_12)

set_option maxHeartbeats 8000000 in
private theorem cert_52_14 : ClosedState 51 238 (0x400000000008000000000000, 0x400000000000000005438ed200000000000000000000000) :=
(br 91
(k 6 19 0x2ac7081cc559ce384d310a37438ca90d32d43a8af0d328c0fe698e32cc4b89313a1a6374438890e62cc4c8a51ce1be5f89f15e28cd10689be5389b)
cert_52_13)

set_option maxHeartbeats 8000000 in
private theorem cert_52_15 : ClosedState 51 238 (0x400000000008000000000000, 0x400000000000000004438ed200000000000000000000000) :=
(br 116
(k 4 10 0x2fc538d113a294458a11722d4eb)
cert_52_14)

set_option maxHeartbeats 8000000 in
private theorem cert_52_16 : ClosedState 51 238 (0x400000000008000000000000, 0x4000000000000000044386d200000000000000000000000) :=
(br 103
(k 7 19 0x29c6e8b91d210e2c45a8811c639c3d93a284344971a61a64f82d45886308e7586e9a61a64f8d513a518699521022a44b89914e354688b50689d6518b90c234c6e95e1a6284548b9162344ad09f0e222c5f8b9162344b30689be34c508e92dc34c34c9f10e28c568b30af38c93)
cert_52_15)

set_option maxHeartbeats 8000000 in
private theorem cert_52_17 : ClosedState 51 238 (0x400000000008000000000000, 0x4000000000000000044286d200000000000000000000000) :=
(br 108
(k 7 18 0x1664a8570eb1c21ec698dd1a24b82fcad1be34c990d51c63849d05c9aa4d8758e313634c4c8dd0d52fc9f0e31ba23c2b8971a2254384eb1a65584e8d116626c5c89717e354a30709be3ac5182b48b2fc4d94e1c633c5186e95654815a6f88f13621ce11ba3aca50a73a438c5f84587914a4187110214a3445f92e1ec4f87d19e34cb7)
cert_52_16)

set_option maxHeartbeats 8000000 in
private theorem cert_52_18 : ClosedState 51 238 (0x400000000008000000000000, 0x4000000000000000004286d200000000000000000000000) :=
(br 118
(k 6 16 0xdf1b22b43d86f8b321c3f8598e91c2498488a115a3845992e1a64d86c95e1263a44d88911e2e4738e316633c9f0d32d40f6698d91721a65986995a26c719461be588384d91be538d1)
cert_52_17)

set_option maxHeartbeats 8000000 in
private theorem cert_52_19 : ClosedState 51 238 (0x400000000008000000000000, 0x40000000000000000042869200000000000000000000000) :=
(br 98
(k 7 26 0x2f87d1da698d10699be354688cf12a59837ceb24c7189d10e23c1d6599363844f824c599d63b44d875962384af1d20cf1662c44d87d1223a4388771a21fc439d63b419e20c499d63b47495e1b44e8d528c16628cd30de26434c6892e2844388f13627c4e8e11d239ca50e32a437c699b20d51d233ceb1b25386a8cf1c66e838c6a9d634c4f839ceb2b434cd914a1aa53875966558468a11ba384b7)
cert_52_18)

set_option maxHeartbeats 8000000 in
private theorem cert_52_20 : ClosedState 51 238 (0x400000000008000000000000, 0x40000000000000000042069200000000000000000000000) :=
(br 107
(k 7 19 0x1e4d91be1b237c628b72745686f92609d3649b0689be4887185b8e937c8b0df15e1943e8cf11a26c568d125c5085c8e9294344328cf0d125c5c89d0ed2cc508b10fa5382445089d1663a4df2ac6e8598890dd15e2dc931362c4628ab0ab3445c8d934c2dc559ce1be3a4b5)
cert_52_19)

set_option maxHeartbeats 8000000 in
private theorem cert_52_21 : ClosedState 51 238 (0x400000000008000000000000, 0x40000000000000000040069200000000000000000000000) :=
(br 109
(k 7 22 0x2dc5983f8b71b220ca311e08a2b44288f1bc22c8713a38422c4188f0fa2747094e3b42e4398a30a629c598ad0651a62545b9361d6378ed1b2578748a315a39cdd0539d634c5988f1a23b4628e72c413a758d30409d6458758e90de21c628831da3f9261461467585695e24c628cf24416e698d92a434c5b87495e274528e11b213a5395616e1ec598e11a225423c81112244364ab15233c6e8b10eb2b45287594e5f839cd313a6a8d7)
cert_52_20)

set_option maxHeartbeats 8000000 in
private theorem cert_52_22 : ClosedState 51 238 (0x400000000008000000000000, 0x40000000000000000000069200000000000000000000000) :=
(br 114
(k 7 21 0x1bc528b50a22342dce71ba1ba3849714216e4989f0b71ba3b4468b512623c4b8b31422c4a709710229c588e31422347694637c35c6d9aa0b73646a89111238c358a11ae16e3d8b116627c738dd14a28cbf0b716a29c528e33a4284718a31ba628eb)
cert_52_21)

set_option maxHeartbeats 8000000 in
private theorem cert_52_23 : ClosedState 51 238 (0x800000000008000000000000, 0x40000000000000000040079600000000000000000000000) :=
(br 108
(k 8 27 0x26cb71a24e8710eb1da4c88110e1a24b83b4b72144488d1c63743743787191a33cad0599da37c358b11ae26ca90df16e5c8398eb19e3445c89b1ba6185b8871c64f8e7026c9d1ae1fc4f96e2b47187110e39ca105b89b1421a44f88d17c568e712e5182c4cf0d2204468e31ba1bc0e2568b727c6182f1425385b8750ba2a4568b919e39cdb06d95a1b66f8e723c15a758dd0dd29c6f8c30df1cc3744e90e2e410e5693e28c7395608b0f2274438df106768d31b639cd5)
(k 8 27 0x12e2dc4389916a6989b1862045c8dd0eb3a44e90a0d31d62d44a8b91166789d0b71d21644c88d30c3b45888113a38cad13650833c7489d284a31ce1da2445a8b90fe29c758950853744489d1ce528428e71722a43aca50eb274db0699d21a6568a50e328caf06e9d65586d8e70eb30c5189d19e294748b11565987383ac70946578ed3442d45886995a2945c8a30db1d2344af0588e33aca11ba6b83845887311a2e46b8e314a30c7695e39c1a2384af1ce558e937c2246b8e717236c1022d4528d73acb10a312a678a90e115636c358b31122743a8cf1862c4d10eb1a2384739d215a38c5a8a919e344dd23c1c22cc679a639c508698d1166284748c32bcd5))

set_option maxHeartbeats 8000000 in
private theorem cert_52_24 : ClosedState 51 238 (0x800000000008000000000000, 0x40000000000000000000079600000000000000000000000) :=
(br 114
(k 7 25 0x518df2a41449d0df1c21d4690c31c46a85b8d51c20be39c6b89d2e48509d25c468b50b71aa4086c9121aa4a86187713a33c9106a9561ec3788d16e39c679420b31566c8cf1c21c2508e727c30ca50b716633c559621aa30ce90c31aa234588e914a2d46f94e10a39c588d912a2d4dd0d71be30ce30e116a2a4718951be39c678dd1d2478eb)
cert_52_23)

set_option maxHeartbeats 8000000 in
private theorem cert_52_25 : ClosedState 51 238 (0x800000000008000000000000, 0x40000000000000000000069600000000000000000000000) :=
(br 100
(k 7 24 0x2a4d91ce374448951c2344b713e1861ec708db2b437cb914e05b9d64e8a71ca558729421c227c688eb15a39ca30e51be528728ab3541a24e88914636c538ab142364af0eb14a39c728d11b6598518b315e1b6458d135c2ac3c8971a236c7099e14e2844688719e18c768c338c37c578d71d639c6e8569c633c8f)
cert_52_24)

set_option maxHeartbeats 8000000 in
private theorem cert_52_26 : ClosedState 51 238 (0x800000000008000000000000, 0x40000000000000000000049600000000000000000000000) :=
(br 101
(k 8 26 0x354728e910e1122c4b71ce19e164b927469816e7588d1aa6c8ed1a234c9f0eb1ca508a50688cf17ca30eb1ce3b45c8a51ca1aa394a11465a87486c8893444f83a94a1d23b4a10b52e422c5a96e4d8618e90ea1ca5b86c93e33c718a11d63443b45c8d12d4970b91ce38c4b8b50e2394528a31121c62e4a114e3546892a06196a3a46a9ca27c5c8e30a516a354b119e4886785b8732744d8d30699d2528b512a37c5889f1ce5483447493a38c588a112a244528d513e2e4518e72ac1aa5c8c31223ac5387b1d22a43b4d10689da528ab0558be518d92bc1b22ac4493a354db0d911a2944a8d137412a548b91b6284468ed1aa7083642b08a2a46d8891c62e46e84712a1724b8459ce1b2678618891725a8d31c2156294749ca47821c9d1c239c678d51ca2ac508dd0558be384a309d1ca284970619ca37ca50559ca37c6c89b1162345289713e5483946f88b1b633c2b1c2478548d12bcc9)
cert_52_25)

set_option maxHeartbeats 8000000 in
private theorem cert_52_27 : ClosedState 51 238 (0x800000000008000000000000, 0x40000000000000000000009600000000000000000000000) :=
(br 102
(k 7 22 0x4f89b1721dce91c2768a31d610a2845c99e1d628cc91561a6264758a130c0d626c618e5214508618c91061dc519da4e81c25b8d515a2545c8d321428ca10eb142384ab07096e4d94e0a318626c709da5782244d9da142324c316a34cb303b4a32bcd11be0da33c5588f0b72cc468a10ed27c3b4b91ba1be5687686b1ba30c5094e6c8e30e90a73946e8df0e52541863449d1a64f8d917238ccb)
cert_52_26)

set_option maxHeartbeats 8000000 in
private theorem cert_52_28 : ClosedState 51 238 (0x20000000000008000000000000, 0x4000000000000000046214fe80000000000000000000000) :=
(br 68
(k 6 15 0xd33545a84f9ce598c91d22bc3247094e0b53ac698df35c0e727c548fa2545383f966164478a115e3a46b9620d52e4d9)
(k 8 21 0x2e4b50ee38437cab0eb1c2578a11d235424c5287512e19e3a4408ab14a3549d2cc16a39c5c8911ae6f95228c6e89b1a61d61d639c6e8ab1264a8b31aa26c6986f9525881aa488e92d4254c91ae1aa33ca109519e3249d0df1a635c6a95219e5186994a1aa2bc518d31525894e19228c3ac6f8b933c37c931d22946e86f1a60e719e758d51ba3a4518d32c437c699360e737c698d52a42cc6e89314233c748a919234ca727c1623acb30e11be2c49f0e123c4d8a71a635c528e909b13e6e8c90e109532443855172294398971a6558759460b113e29c6a93a1cc4d8d71d2549b215636437c931d22d43ac6f89f156364a71ba16a3ac5c8e70be284b11ae4681d4528d50da254498d30d528c374d92c46486996a09311e18c3a8d92c4a703d8713ac738e914e27c6f99e3841ce698d919e548538df0e72c439ccf1d619e7485919259837cb335c8b))

set_option maxHeartbeats 8000000 in
private theorem cert_52_29 : ClosedState 51 238 (0x20000000000008000000000000, 0x4000000000000000046214be80000000000000000000000) :=
(br 98
(k 7 23 0x599be3a46a8699521164088319e3746b85988119e3546b95e2541222ccdf27413a6f8d30c92bc6b96a08b0ea12c324af16620c6b9be478ab02f8b51626f9421a653826c678e71226f8d325c518e111a1d234c328c91be35c234a30a7374d9)
cert_52_28)

set_option maxHeartbeats 8000000 in
private theorem cert_52_30 : ClosedState 51 238 (0x20000000000008000000000000, 0x40000000000000000462149e80000000000000000000000) :=
(br 97
(k 7 16 0x37c6c8c917226c4686f95609137c6c8e919e35c6a9521aa2cc1a8ab18a1545493e3743ac5c8c51aa5186b8c51ba5881ae749b25286787593a2843c8d729c3743c8e91ae26c4b8a90eb28c558b91aa3245296a1d613a6787f14e32454850962364af)
cert_52_29)

set_option maxHeartbeats 8000000 in
private theorem cert_52_31 : ClosedState 51 238 (0x20000000000008000000000000, 0x40000000000000000462149e00000000000000000000000) :=
(br 91
(k 6 14 0x2ccd31d60b33ac698b11223845493e0219d2529b20d93a47589d1c227c6e8b129c364528b51262549b0e91ae374738b512a558438b10eb2545a8d71ba678c5)
cert_52_30)

set_option maxHeartbeats 8000000 in
private theorem cert_52_32 : ClosedState 51 238 (0x20000000000008000000000000, 0x40000000000000000442149e00000000000000000000000) :=
(br 113
(k 6 15 0xd5192364364b11d609b2bc5b92a39c628314d31be364a90dd13639c6a9461ba3246a8d30cf28c7594e19e39c628c30c519e549160d33146a8a71be2bc890df1aa34c3a8c316e5c8e9)
cert_52_31)

set_option maxHeartbeats 8000000 in
private theorem cert_52_33 : ClosedState 51 238 (0x20000000000008000000000000, 0x40000000000000000440149e00000000000000000000000) :=
(br 109
(k 5 19 0x738651c61dc4489b0c91ce4f8e917233c588488c51122c46794e2dc364588cf2bc5184598635c6e8d5)
cert_52_32)

set_option maxHeartbeats 8000000 in
private theorem cert_52_34 : ClosedState 51 238 (0x20000000000008000000000000, 0x40000000000000000400149e00000000000000000000000) :=
(br 114
(k 8 27 0xcf0e2204971be1fc738d51b62ac718d90679162ac4e9521aa448558558fe1943791a08d16a37c3f8c50461592a15639c468cf13a21c398d923c2ac4e8cf0e621c2748f1aa1564a87111236c33cc31c6498548e312a3544888d0e92d43885498639c9b0cf152254558e31aa5182acc91c62a46a85592636c3a455986538d70d519237c468e318a33c33c871ae15228c6f8cf1ae5594207d1123d86912e1d4174678e9192498648cf13a30cab0c31d2364870d91d2244951b635cb30438b511e26c6f8d71ce30c2b0e71145094a16a364548c30ab2342d4548fe152508cf1ce5b8eb)
cert_52_33)

set_option maxHeartbeats 8000000 in
private theorem cert_52_35 : ClosedState 51 238 (0x20000000000008000000000000, 0x40000000000000000000149e00000000000000000000000) :=
(br 118
(k 7 21 0x2e45a88f0b11724d8970e61a65186d8c318a5786f8d3075204398e30af3144b94204896a25c3a9be4e8cf1660df2e4588b313630c7393e09f37c950d31be22421c749421e4398c50b525c4885c9361be598950d311a4f8244c52bc6194a354244628b33947084e88b0ea3845184f96623c698b1364364628cf1c22c4b7)
cert_52_34)

set_option maxHeartbeats 8000000 in
private theorem cert_52_36 : ClosedState 51 238 (0x20000000000008000000000000, 0x40000000000000000000049e00000000000000000000000) :=
(br 104
(k 7 23 0x13a2d4dd1c23a4ab1aa39c728d31921be1d46d8c91aa394709260df24c698cf11e548648771b638c6e8e71ca4d86f8e71524f86a8e528c364728c911a1bc4f8d529413a324549be34c728a306e96a5294e3b412a6f8d91a63245a95e0dd16a698d91da3943b4af19e36cb70a516e2ac718dd1aa618728d914a0a5394b519216a518af16e354708db13e34cb3)
cert_52_35)

set_option maxHeartbeats 8000000 in
private theorem cert_52_37 : ClosedState 51 238 (0x8000000000008000000000000, 0x40000000000000000438865e00000000000000000000000) :=
(br 106
(k 7 17 0x748dd0fa1d2374a113a5385095a09d3a46886b1ba1a248830ceb2b4af0eb1d2558324eb1ca224508c326c15e284e92a42b4cf07494e142558ad1ba3ac578a927c6c8538e911e284689620eb29c618d30eb1d2588d1061942568619363748b03788911e6487d0ba1425889d1522b4b3)
(k 8 21 0xad14272821c490ea2bc5b8568a31522dc830e50d128c578ee1ca2646d8be1ce394913241a2234e51ce4d814221ce71ca648d60851427294e0c939415a26cc939c6191e0728921d45095a068892738d91b6518b729439cb100dd2e45b28c569ca39c39c3e8a52dc394738568dd1223587391e284c30e73445887399e4586c8739623246e85b8c926c538992ac106678e5162132438548d61626d8d908b07a2a45789f39c11a1cca70d239c618af10a2ac5c9921ce33c5c8d30d32047286199222c6d91e0fe18c3d8831b614c3588f1522ac7393a7481b65688d1d26487d1ba14e418e71420d12b4678a723c19236cad16e2344489314e4d8324ad16e1ac498a729412a748738db2b42b4a514e589d60d30522544c90e1ce618a50e726c50822c498cf1a2738e5324538b90e713a1fc558c33a40d273839cb73a46c9461d2364af0d13acb3))

set_option maxHeartbeats 8000000 in
private theorem cert_52_38 : ClosedState 51 238 (0x8000000000008000000000000, 0x40000000000000000430865e00000000000000000000000) :=
(br 111
(k 6 14 0x3446d8c324c508618dd364738e91aa1ce2846a8db1b23a4ab0d11d2354b10d91d25c8538a10fe2dc2189d17239ca50e715a3a4b3)
cert_52_37)

set_option maxHeartbeats 8000000 in
private theorem cert_52_39 : ClosedState 51 238 (0x8000000000008000000000000, 0x40000000000000000030865e00000000000000000000000) :=
(br 118
(k 7 20 0x33c748d51ba344c306e98634c7d1321ba1f44192a1b23444a8e71022cc4c8be1d220c738e61ba3a45b8739861a65890e18620c910568a734c738748b130c8d08b1a60be1d4a91664d856875122344598991aa528df1ca0dd136468951ca33c599721a62e4528d91ce344af)
cert_52_38)

set_option maxHeartbeats 8000000 in
private theorem cert_52_40 : ClosedState 51 238 (0x8000000000008000000000000, 0x40000000000000000030825e00000000000000000000000) :=
(br 102
(k 7 18 0x4c8550c61ca36cc9061992358771a229c36c9b05b9ce20ced0ed2cc3b4a50769262bc738ab142748578ad0e236cd50ed0e91aa30c678831cc6d8c91ba39cd90d51ce36c3b4c30e73647491e1da2545287299229c3b4d513637413a749721aa6c91a1a22ac598b91ba33c648db14a354478e91ce30cdf)
cert_52_39)

set_option maxHeartbeats 8000000 in
private theorem cert_52_41 : ClosedState 51 238 (0x8000000000008000000000000, 0x40000000000000000030025e00000000000000000000000) :=
(br 107
(k 7 17 0xc919a0c91b634ce92e4324b31ca26c6a8648a71da34cad0df1d2234698509861424d9560e919236c6992614230cab1aa2cca30758a1192568931be3346d8ed2941ca618731362cc698c9156688748d51a234c7687491a294344ab2bc126748ad0931dc30ca10e52ac092334930e5284a30e92bc6a96205c91a748dd192294d9)
cert_52_40)

set_option maxHeartbeats 8000000 in
private theorem cert_52_42 : ClosedState 51 238 (0x8000000000008000000000000, 0x40000000000000000010025e00000000000000000000000) :=
(br 113
(k 7 18 0x2844d85d11e728af1b22a4324e7132344678508d91ae39c26cc92b46f827cad1d233c4c8df1862dc688e727434ced0b910e16e21c509221ac748990830f61aca90d3364728d72341ae568df166264748c30e92e430c831d61ae3ac7391a3b4678d30b328c8b)
cert_52_41)

set_option maxHeartbeats 8000000 in
private theorem cert_52_43 : ClosedState 51 238 (0x8000000000008000000000000, 0x40000000000000000010021e00000000000000000000000) :=
(br 98
(k 7 20 0xb10509aa344679d639c3447590e0e93ac698d519e598990b3106284910509a6518758e712628c6d8ab166528558d51b6264698931522849b0748d517c5086a99e578688b11b6194508e7136294cd0b31d626cb7053932354549ba0e53a4568a516e2644d8578a13544e8dd1b21d26691a0ab3ac6e8d51b66b85989b102234498eb16e35ce3)
cert_52_42)

set_option maxHeartbeats 8000000 in
private theorem cert_52_44 : ClosedState 51 238 (0x8000000000008000000000000, 0x40000000000000000000021e00000000000000000000000) :=
(br 112
(k 0 0 0x0)
cert_52_43)

set_option maxHeartbeats 8000000 in
private theorem cert_52_45 : ClosedState 51 238 (0x2000000000008000000000000, 0x40000000000000000053179e00000000000000000000000) :=
(br 106
(k 6 17 0xd712e38cb518a08737c698eb2bc34c578d724c18a578972344184f87d1123146b8b32741666f8d318a35ca9011c4b9421e4419be34c9b0d71d2314ab0509d2174a70eb1da5685489d1ba3b44f94a1a635cb9)
(k 8 21 0x851ae34cb10852d4498489da0ed1726f93a0971162e4498e71ae6f85a9d25085c84e8dd16a20ce31da284b70768971ce3a4df1a62e49b06f8e711e768b50df33c6e95a0e71d26f8d315a0e93b45899e35ca90d31522244c837cb938c748748e333c9f0df1d23744986f8e92d413a6f8eb2dc37c758d32b42c4678d31ae38ca90e327cc505a8d724c508e71522042b4738dd1ae6789f13a1ae629460b11da7584f8a30d639c478b734c6b94a0cf16238ceb1a60dd19e758a9314568ed1ae53839c679be2b47489f0d30be25cc50e728c2c45a93a2943a46e94e5581e42f8419d624cb114a3744789f0dd112284548e71d27186f8a93b434c528ad1da5395e0e72e4718e90e91ae33cb510a1ce5680c45a8cf0822dc3a8e91626f8e331418a3a4df1d64f8a714a0c51d26f8eb2bcb3))

set_option maxHeartbeats 8000000 in
private theorem cert_52_46 : ClosedState 51 238 (0x2000000000008000000000000, 0x40000000000000000043179e00000000000000000000000) :=
(br 112
(k 4 8 0xee2b4518cf3ac69833ceb1a616e29cad18a4f8ed)
cert_52_45)

set_option maxHeartbeats 8000000 in
private theorem cert_52_47 : ClosedState 51 238 (0x2000000000008000000000000, 0x40000000000000000043169e00000000000000000000000) :=
(br 100
(k 6 18 0x354628dd0234df2849d02f9da314738dd2bc14235c568c537c931462e4374970228a912625cdf1a64f8a51563a44483b4d329c598e3)
cert_52_46)

set_option maxHeartbeats 8000000 in
private theorem cert_52_48 : ClosedState 51 238 (0x2000000000008000000000000, 0x40000000000000000043069e00000000000000000000000) :=
(br 104
(k 6 20 0x1d63844f87514e568e91aa33c1ba294628cf3ac9d1161d634c2b4c514a3244889924c3ac8d0679d6274748d528c588a916e26c6b8ed)
cert_52_47)

set_option maxHeartbeats 8000000 in
private theorem cert_52_49 : ClosedState 51 238 (0x2000000000008000000000000, 0x40000000000000000042069e00000000000000000000000) :=
(br 108
(k 7 18 0x35c37c438eb2cc688c51d21d2558748cf1ba2e44d8971a22046a9460c53a44d8b31aa0a13a49f1565286b8631662745188f1a2294428cf2c42741a628cc50c21ec4d8891ae284e91262e45894e0b11ae4e8e92a42745c8eb09714235cc51a25b86f8e114e648e7)
cert_52_48)

set_option maxHeartbeats 8000000 in
private theorem cert_52_50 : ClosedState 51 238 (0x2000000000008000000000000, 0x40000000000000000040069e00000000000000000000000) :=
(br 109
(k 7 20 0x518a92b4708d91a226c3ac689661be2cc488d31c23646891e25c2dc9f0df1b239c5895e29c37cc90569d634cdd0d90b722c4c86112e1b2518911523b4a50d935471825c4c8570ca6f8ad11634c5186f8d923c6a8dd16e628d7)
cert_52_49)

set_option maxHeartbeats 8000000 in
private theorem cert_52_51 : ClosedState 51 238 (0x2000000000008000000000000, 0x40000000000000000000069e00000000000000000000000) :=
(br 114
(k 7 19 0x5a8d71926f8418b3152344b724c6c85b90a3a41b25b8c916a628708649662444489712635ca70a9192314324538ed0e6344628648fe0f49d28c0c9364a31d21924f8ed16a52827ce91be55836c6b8b924c3b4408b321455834485294ad05c95a314548850971f455859912204528c939c1061c4991da35c688d91d267833c9310a19e6c8c90cf2047485395639c384890e919235c5694a468eb)
cert_52_50)

set_option maxHeartbeats 8000000 in
private theorem cert_52_52 : ClosedState 51 238 (0x2000000000008000000000000, 0x40000000000000000000029e00000000000000000000000) :=
(br 102
(k 7 22 0xd10ea2c46d89f1361da3444d8e12dc0a7274e51a23ac9909f1a23aca30ed1a61a4738dd11a2648f0ed0db24c5794a1ba29c4f8d125c508508af1a639cab0db2d436c528ab1ba39c729920a72dcd90971563b4df0db0eb1b64987b0df23c768a10e5162568af03c96e2b47294a1ca6487596a598728eb1ba39c518e133c15e768d91b61da5289d0af0c22ac6994e33c7086795a6a8e3)
cert_52_51)

set_option maxHeartbeats 8000000 in
private theorem cert_52_53 : ClosedState 51 238 (0x4000000000008000000000000, 0x4000000000000000007106be80000400000000000000000) :=
(br 110
(k 5 14 0x1022a44c8ed1ae33c588db1d229c37c748eb26c3a4ab0e927c37cc9)
(k 8 23 0x16a324688e91d62545281d63b8e73542b4418e72943a475962083224549921a65a95e1ce2c4748d3037c758b517c3a8e92bcc924c0eb354b31060af354d30f624c528699922d46892e1aa2bc418951262a4748d10af1be354308b50ca23c2ccad12a2a4c926c1d26f84b9a6344990528d517c248610d11d2354528952cc9d0648b337c3b46886534c7493e1ce2a4688eb1da264cf0e71aa26c34c7688113a39cc92841da4983a4c92bc3b4cf1422746a9460df1a6598b114a1ce2a4498b126c37cad0b31a63b8a319e6d83b4af1522b42f8691d21f42c4408ed19e6a8990d519e6d8699921b6324568d126c4e89f0e913a36ca50c9284a70d30d11ce20c7489513a13a538cf3ac5186994a1d65083ac679aa204528d11ce27c5a8c92bcab0af16a22c6889b0508771da75946162698116758d31a2274ad1aa264309561da2b44c94e36cd7))

set_option maxHeartbeats 8000000 in
private theorem cert_52_54 : ClosedState 51 238 (0x4000000000008000000000000, 0x4000000000000000006106be80000400000000000000000) :=
(br 112
(k 3 6 0x14a578ad1aa33ceb)
cert_52_53)

set_option maxHeartbeats 8000000 in
private theorem cert_52_55 : ClosedState 51 238 (0x4000000000008000000000000, 0x4000000000000000006106be80000000000000000000000) :=
(br 70
(k 6 17 0x3ac7688112a27c5a87599e23c4c8699a20af3ace70679d634c5789f1aa5584c88f1ce2ac578cf2c413e698ed0ae2043444f95621c2c4759162d44e88f132384739d21421da5788f12e3443ace713a33c7099219e35cdd)
cert_52_54)

set_option maxHeartbeats 8000000 in
private theorem cert_52_56 : ClosedState 51 238 (0x4000000000008000000000000, 0x4000000000000000006102be80000000000000000000000) :=
(br 102
(k 7 17 0x1da1a63846792639c6b88f1a23ac4b83acad1d2294ab0991a62c4528951c24d8768cf1d65182b47913a294518531ae34c559b60eb19e518ad29c2d46d8ed11226c3a4d11d61b6528d309f194558b10529d24e8a715a33cb3)
cert_52_55)

set_option maxHeartbeats 8000000 in
private theorem cert_52_57 : ClosedState 51 238 (0x4000000000008000000000000, 0x4000000000000000006102be00000000000000000000000) :=
(br 91
(k 7 22 0x6681e4e11da7588d1022744182b44e8cf24c578ed11a374c90769d6324419421d63849b1320af3ac3749b106384769d21d2528374930c633c4189914a2844e8c929c1ae758cd11a25c4c8a50da19a708ed28c3747093e2c46883ac6f87b13e2744d8ad24c428751322c4688a51da598324eb0a719274883166264688a50e91a2518a12ac214db)
cert_52_56)

set_option maxHeartbeats 8000000 in
private theorem cert_52_58 : ClosedState 51 238 (0x4000000000008000000000000, 0x4000000000000000006002be00000000000000000000000) :=
(br 108
(k 6 18 0x1ba36c3ac598d1192558a115206991a1b4e90e12b4508a91ba334a71be1aa1f47093e16636ca31ae16635c458931a22144489913e36c4b8830db1ae538759921d6508749465b8e7)
cert_52_57)

set_option maxHeartbeats 8000000 in
private theorem cert_52_59 : ClosedState 51 238 (0x4000000000008000000000000, 0x4000000000000000004002be00000000000000000000000) :=
(br 113
(k 6 21 0x384368ed0fe21c6e8992dc1563246b99e2dc3a88712e1b4769461321fc9b11e35413a26cb710e22c6a8ed19e568374d910e26c9f0509a63646b9523a415a7586d1521dc5a8dd2c41b25b88f12e33c6989f1da598e7)
cert_52_58)

set_option maxHeartbeats 8000000 in
private theorem cert_52_60 : ClosedState 51 238 (0x4000000000008000000000000, 0x4000000000000000000002be00000000000000000000000) :=
(br 114
(k 6 15 0x2dc678dd1922a45888f1d21c23a49b1c61c25185b8b5152234588811a2324478e91da5387199a15a3a45b8a114629c3a4c91b2558eb)
cert_52_59)

set_option maxHeartbeats 8000000 in
private theorem cert_52_61 : ClosedState 51 238 (0x10000000000008000000000000, 0x4000000000000000006102fe00000200000000000000000) :=
(br 70
(k 6 17 0x57936374568d312a2d42b4508b924c34c831c2768a30699da28c7494e39c0d629c508e134c34ca316e24c7499e1be34c758a50eb2b46e8ed1aa6886f88f0972b45b89514e3446a8571ba1cc1ce69946294a9)
(k 8 22 0x16a1ce4a83acb512e2b4388d7132498e11a61d22b4738758d325c3346995e6d81c2668d311e2ac498a113a35cad1d20ad19a1b4e71d25199e1d634c35cad0ea274679a215a28c558e11a61ce384cf0cf1ce688d527c15a708e929c1b639cd32a42e42e44f89d106538a50d136c1ac4b88714a274538731022e4698831c25683a8cd1aa3849b152284748539ae6f839c4895e35c67824cd51d2538831a638434c678e11dc1a65989713a19a37c9319e13a538e11ec34c679521a64a8334b30d52a44a8b51721aa5393609d2844d825cd31ec538e12b42bc5987110229c678d30611223783349b0f61ac679263849f1a27682cc4c99a37c6787592e1d63b45c8691be3c87695e34c3a4738eb2045a8679561a62cc679a21a2518558b51724e8598a313a3846993e0cf15a2543a9262843a4a329c19e384df1a65496e13619e518e11563b4dd))

set_option maxHeartbeats 8000000 in
private theorem cert_52_62 : ClosedState 51 238 (0x10000000000008000000000000, 0x4000000000000000006102fe00000000000000000000000) :=
(br 69
(k 6 17 0xeb35c4688f13a29c4f8a91b60d724c508b937c2dc3b88f13e24c4a8b50da2e44e8d11c23a4ed1ba0ed1b6698eb1462245a8931d2738cd)
cert_52_61)

set_option maxHeartbeats 8000000 in
private theorem cert_52_63 : ClosedState 51 238 (0x10000000000008000000000000, 0x4000000000000000006002fe00000000000000000000000) :=
(br 108
(k 7 18 0xb22544992e294708d510e3ac1aa768eb1c21dc4b8a52cc0e11367695a3546f8db2a42743686d9121a4468a515234c378a1166538dd1ae1da35c2b88113a1da5488919e0ed274a10cd136538d32dc33ca30e11d619e4b8950da2a442887146284528d31ba558e7)
cert_52_62)

set_option maxHeartbeats 8000000 in
private theorem cert_52_64 : ClosedState 51 238 (0x10000000000008000000000000, 0x4000000000000000004002fe00000000000000000000000) :=
(br 113
(k 7 18 0x1d64e86f1ce3747696e3646a87588311e22c5a8d51da39c6795a36c34c5b86b16a1d46a8db1ae33ca90d91ae16e33cad11e15a2d4851aa558558b71ba3549f04e9b234ca10769d634cb90931162a44b83a8cf28c5c86a942538e9)
cert_52_63)

set_option maxHeartbeats 8000000 in
private theorem cert_52_65 : ClosedState 51 238 (0x10000000000008000000000000, 0x4000000000000000000002fe00000000000000000000000) :=
(br 114
(k 5 12 0x8b19e6f8e917238c16a7195628c528e706b19e1ce4a8ab10a3643e8cd1da598eb)
cert_52_64)

set_option maxHeartbeats 8000000 in
private theorem cert_52_66 : ClosedState 51 238 (0x40000000000008000000000000, 0x4000000000000000002003fe00000000000000000000000) :=
(br 116
(k 7 19 0x1b239c4987d0d320c368971ca3ac3b44c9362047085b8d32e45a83944e96e3b43d8950852245c89b1aa2d4519660b52cc478e51d639c519423742cccf04489f16e25ced19e1da24c679661024784e9321664d8e1156364af)
(k 8 22 0x36c4f8dd1a23b4b708115629c6b95a15a2acb12143846b8698db3b42dc6e8eb1562b46b94e498538db10223c6b86d8d72945186d93e274344b11a40df3b46e9a62ac758d72841a21e44b8933b47085191e0892dc468d31324d8ad0689da4f8699ba2843b47094e2c4af0569b61b44a86d96e37c698dd2e43746b8a70a73842e4ed0759ae1645c8db15a3442e45690e2ac3ac559325b9b20891623b4b71be1563aca30d7274569ce1c23ac5a8e717235c3846b92e2c42dc568e712a2e49d13e0ad16e708b51d635c6986d1622e44f94e0d92b4a10eb28ccf0d913e3ac6b8db1da1b2578768eb29cd50b7162264768e71a226c538eb39437c2c8428eb2243e8d907696e4a8650ed2e44781fc7915634cd50d50d92dc5c8b12742545b8b91da538728b133c1ca6d8d51ae34c6c95a1da3ac3b8890d227c588d315a33ca10d709336c538eb16237c971461d636cb506a8d93b4af0eb344b3))

set_option maxHeartbeats 8000000 in
private theorem cert_52_67 : ClosedState 51 238 (0x40000000000008000000000000, 0x4000000000000000000003fe00000000000000000000000) :=
(br 113
(k 0 0 0x0)
cert_52_66)

set_option maxHeartbeats 8000000 in
private theorem cert_52_68 : ClosedState 51 238 (0x8000000000000, 0x400000000000000007c007fe00000000000000000000000) :=
(br 113
(k 8 23 0x354568cf24c3547712e1a2588d70679a2244468871123845687103f1c2234389561c25495e06896a2c4d328c6d86f8d311220c4a8a313236c9b1b208712a224679a23845681126f9a24d8990d31be35ca905a9a2244548ad1cc1ba699460d31ba688e11465389d1b615a6c96e0698952d44695e1a6518678af1463a834c6e96a1dcab06e962438991b635c6c81563746b9a26f8d92dc8106c8df2b46989516a1b2428354d31be3646d95e59833c4c9a637c598b11ae364a10d31be06a8ad1e4df2d437c6990628c5389d13236c6c86989d1b63645996e3f86988511a2a46e8b714636c6c8d527c0b735c5a87534c6a8ad0468570ca2643787534cb10b52544f89d1c236cb9)
(k 8 21 0xb70d51a2598688fe166538d93841b21565b893122688e10d90254ab2c46c9aa2a45b8e12e42e44e9061aa3641a234cb11222b48b1264086e8549aa2e4b50d9142354548b50d512a2d4698f61b24182d4b126c498fe0f22d4698831c224c488b715a599be1b20d512a6c89d0d92bc4c8b716a418d306988311e18c558711722546c9c25680e6568af14e708811322d4b31a21a6374508d11b223c6a8b316a358374e111e22c408d51422d4384d1166438438af1a62cc29c6f8d315e7093e28c5899e1122645283e8830e6344d9172374364cf026ca11021dcd92cc589ae037caf2b44a9c2374588831462ac384b713a2946a8d91ae2e4db))

set_option maxHeartbeats 8000000 in
private theorem cert_52_69 : ClosedState 51 238 (0x8000000000000, 0x4000000000000000078007fe00000000000000000000000) :=
(br 114
(k 6 13 0x9b1623647187194e0d710e26cb91ba364ab0b91c64f8384b928c37c719660d5364428991661bcdb020c9314e2d4d12dc1ba588db16e1ae5985b932284cf)
cert_52_68)

set_option maxHeartbeats 8000000 in
private theorem cert_52_70 : ClosedState 51 238 (0x8000000000000, 0x4000000000000000070007fe00000000000000000000000) :=
(br 115
(k 7 21 0xa5106284359a63844e8e316235c36c6b8d510e2c47096627c2d4ab0548db1c6354d328c1b66996e05996e699a21a637c6a8fe1a62dc7d05c8d50ae1f42946a88d1c63587f15a698df1ec274528b511e7286f8d31421bc2d48b12a38c7085889f2e434c6a8ab1c63445895e1723843847b0e222c558e524c3547194635ccf)
cert_52_69)

set_option maxHeartbeats 8000000 in
private theorem cert_52_71 : ClosedState 51 238 (0x8000000000000, 0x4000000000000000060007fe00000000000000000000000) :=
(br 116
(k 8 21 0xd135c39c7708920c708dd07096e35c17c689625185b92635434c6b8d116a4b8688b726c728e30d31b238c7291e0d31c25b8e51ba38c6a93e0b7364699b61ca39c5b89d13e3746b9560398d52d4d31b21b22d4a50fe23c3746a93e38c7286c8b535c3646a8e52ac34c728ab344a70184478811aa4688334c728d11ae39ccf0d91ca1b23546893a16a25c408b11562444d82d0da4f8e31c21b2478db19e39cb30354cf16a23c4f89b1c235c6d9a6364af)
cert_52_70)

set_option maxHeartbeats 8000000 in
private theorem cert_52_72 : ClosedState 51 238 (0x8000000000000, 0x4000000000000000040007fe00000000000000000000000) :=
(br 117
(k 7 19 0x6d88b12a27c738df0991ae36c4a822c699d2588d9146678d51a219e0d537c9f1ba09d344678d72ac35ca31b65a8528d116a22c6e83a4b93644e8d506d972354689560e93446a8d327ca70b91a616a5182e4df1465389b0d127c6c9c60df33c5a9c2033c468ee6b8e12e4738e915a36c4d8a114a37409935c771c628c6d89b14239c569b227c2946d84e9b227c6e94e5b8344af16a23c538e31ae1fc35c9d0e11ae3e86b94a36c6f8d916e2c4b3)
cert_52_71)

set_option maxHeartbeats 8000000 in
private theorem cert_52_73 : ClosedState 51 238 (0x8000000000000, 0x4000000000000000000007fe00000000000000000000000) :=
(br 118
(k 7 19 0x479d22b4718698d933c6f86992e3541d2698b926c10a698891ce354718db19e0d49f0136738871ae374b534c6c9460cf34c718b91b62c46e8679b21a64d8588db1ba4f94e3841d21b42d8e3142698df1721ec528a91c236c6c95e0cf1be50897106384748a513e35c1425c8d71a6539662dc68828cd71a22dc678b51aa37ce5)
cert_52_72)

set_option maxHeartbeats 8000000 in
private theorem cert_52 : ClosedState 51 238 (0x8000000000000, 0x40000000000000000000000000000000000000000000000) :=
(br 96
(k 0 0 0x0)
(br 93
(br 101
cert_52_1
cert_52_11)
(br 94
(br 99
(k 8 29 0x1722448b19e374768a91b61b65b8758d32641ce374ad1723b4950ad2c43ac768e32bc16e2bce31da34c34ce70db1d634cc526c1b62e47695a4785b93a0b938c588af1ba3ac9f0a119e1c64c839cd32a43748d0dd2e434c9f0d331434cb128c3aca70518911d67386998a2bc538b913a3b45494a0dd3b4719b20e31723746c8db14e5686c8e328cbf0519ce3ac428d92ac126758e517e2844e8ab152364d508706788718a7586122c2186d13a39c558931b26f838ca10f6354768df18a36c1c44896216236c6291e1723b49d1ba1da518448b9254374698450a6224308d518a2549f14e2a4558698dd1725b87294a658e10ed1ce2fc718d91be384cd0df15a374558cb0cb2e469869962364d7)
(br 101
(k 8 27 0x6a8e51d2334a116222c3b47296610e394488e11662e48f0ed0912cc4e8e519a3a44687496a4b824cdf1aa25c7486a99a4a8698cd3443a42745c88a3446a8b5112384bf0729d2354758729da2543acb91a24d8728d517e5181e44e88b1a62e44b9d6224688ed1d24f8394890ca3343b49b1a20e5114bf0769a64f8a32941726f89f1a61fc5185996a354ab05f9c22045a8eb0eb27c748d10d126c3a47294a1a2354b129c394708d317e1d23f8890911163b49d0529d25a8699a227c384a72dc394708791d222c2247097e1ca2fc9d0e513a5b85f94e1d25889f146548729b60a316a24c749d62fc5c8b713e36c6a8ed33c1aa2845a8a73ac6988f0518d33ac9f16e1225f8db19e6e824c4789f19e3447689b21c728790bf28c6a8b71522ac6e9c612a36c7488713a28c5388d1ca33c6e8e13140791166f9422e4668499ca36c4d8a7162314558e91ba33cd7)
(br 102
(k 8 24 0xeb0d512a364578df1ae274ab074956478588d71be3b46892e1a635c678ed1a2598749360d713a558cf12e19e3b4b31363a4a10ed1ce1b44b8b319e354759461be3a4a50eb1da34435cab13628c5094e1a23ac7489913635c698a32fc1d2364af1322044e89717234c1a22294633c3b4b32dc2ac6c85f94e34c1945596e7086b87497228c388a716633c3a4eb0e916e2ac759c22c49304e9462c45088511e3545f8e10d11c26f82cc2b2d4679220953b434c5c8cf13a3643f8a32dc758d536c1c25b8e91422c46b8d51ce29c4c8a51d6728e3)
cert_52_22)))
(br 95
(br 99
(k 8 23 0x8715a3ac6d85895228c394508eb1aa29c6c95614635c758ab1b62a4a50e939c294728a91ce29c9f0589d23546d8a71162e4768458a715239ccb08d28c9d0d915237432cb926c152658eb1b234c6b8dd1aa6882b4438b93b4528ab13a27c749321da1d668885172394508dd0dd27c568e71b64a86e8b11d2274528749ce0e9274529aa344910d11b63ac5889b1a62344289515a3644c8b91ca1ca6a91e0d132c2b4d91ce6f832c7489f1a65c8d91ae37c758e71ca718728e71aa38c568991523746f8568a71566c9921aa3b4748758e92c43449d1ca1527384186f2ac364c90e5254b30ed1aa3a4508c90dd2646c8d715a0ab364df1c6668e1)
cert_52_27)
(br 101
(br 99
(k 8 24 0x1aa344448e51a626c2c47292a1ca34c4d88931426c628a72742c46f8dd0dd1625586f9365086c87f13a2244d8589a64f83a4ab112374738b124418a344ab1aa2c4a31c60c514e34ce91c657818a249ce37c6b8a11aa3645794a14234c34c718a115e628d10e7234528d91ae354a90b11aa3446b9da1ae3a47387690e31457874942598668ab1b234c508dd0ed2cc364628cd1665286c9525b8738d712a37c748db1c63b434c6a8ed2c46e86e96e3348b02bc952c42549f0b12346b8e91c639c768b73ac13a12a468633a4758df1c613a2bced1ae1d23b4b31462a4528d91a65c8e1)
(br 102
(k 8 27 0x2d43a8c51a65583a4b72946b8dd0d916a478970558dd14a3c8d312e4f8699263ac374628d316a344a707924414a2344d9d23844b89312220c398a705314e758d10e923c7393a03ac631e49f11a23c4887310624c628d313a5886f8eb13a2ac708d71d25084f8c528c13a748e11a235c588d92bc14e314b70fa344528b51ae1ae498df0eb2c43ac7494228c699660a72cc588d31c22d4579aa16227c6c8a312e15c6b8d516626cdb07482f2dc6888d1360ab1664892629453871142314759ca0b71fc2dc578e12345286892e14a4784f87f14e1c4910b324c5087293628c5a8db16239c629860b71be6c8370a61ac2dc9d0ea24c3889b0de2d4698af1b65c8e3)
cert_52_36))
(br 99
cert_52_44
(br 97
cert_52_52
(br 98
cert_52_60
(br 100
cert_52_65
(br 102
cert_52_67
cert_52_73))))))))))

end Case51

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


theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H4 := by
  intro p hlo hhi r hrp h3 h16 hx
  have hp : p = 48 ∨ p = 49 ∨ p = 50 ∨ p = 51 ∨ p = 52 := by omega
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact solve_one 47 (by decide) (by simpa [Nat.shiftLeft_eq] using Case47.cert_48) r hrp h3 h16 hx
  · exact solve_one 48 (by decide) (by simpa [Nat.shiftLeft_eq] using Case48.cert_49) r hrp h3 h16 hx
  · exact solve_one 49 (by decide) (by simpa [Nat.shiftLeft_eq] using Case49.cert_50) r hrp h3 h16 hx
  · exact solve_one 50 (by decide) (by simpa [Nat.shiftLeft_eq] using Case50.cert_51) r hrp h3 h16 hx
  · exact solve_one 51 (by decide) (by simpa [Nat.shiftLeft_eq] using Case51.cert_52) r hrp h3 h16 hx

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H4 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4.result
