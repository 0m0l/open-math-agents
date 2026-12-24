import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Proof of Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H3.R1.H1
-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H1

def F0 (P0 : Nat) : Nat :=
  match P0 with
  | 26 => 0x3ffffff7fffffffffffffffffffffffffffffffffffffffffffffbffffff
  | 27 => 0x3ffffffbfffffffffffffffffffffffffffffffffffffffffffff7ffffff
  | 28 => 0x3ffffffdffffffffffffffffffffffffffffffffffffffffffffefffffff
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
  · have hall : ∀ y : Fin 238, (0x3ffffff7fffffffffffffffffffffffffffffffffffffffffffffbffffff : Nat).testBit y.val = true → y.val ≠ 26 ∧ y.val ≠ 211 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · have hall : ∀ y : Fin 238, (0x3ffffffbfffffffffffffffffffffffffffffffffffffffffffff7ffffff : Nat).testBit y.val = true → y.val ≠ 27 ∧ y.val ≠ 210 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · have hall : ∀ y : Fin 238, (0x3ffffffdffffffffffffffffffffffffffffffffffffffffffffefffffff : Nat).testBit y.val = true → y.val ≠ 28 ∧ y.val ≠ 209 := by decide +kernel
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




namespace Case26
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 26 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 26 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 26 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 26 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 26 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem cert_27_0 : ClosedState 26 238 (0x401000000000000000000004000000, 0x800000000000000000000000d0000000000000000000000000000) :=
(br 102
(k 6 18 0xc91724d8a10e92346a89d16218e2e45989d1424985091e2a42cc508bf20c2fc639320e92cc478df14e4a8b504d8b12dc5f8b327c2cc588a11a2528bb)
(k 8 25 0x2ac6e83e8dd1a660826c5399234c890b71921a6598ab2642ec5891a11a324588dd09b176234288dd17e32c608ea12c3985d8cb11e1ec608bf22cad0589a633c2c4dd09b2ac9505b9923749d04d97e2ac398951824f85f8970de1643f86710223c2dc2b87b1d234cb31822542fcbb14e2746f8dd2842b46e8e91262545889d0e62aca30dd15a2c44a88514217e5b9a20bb19e648dd18e548598bf15a254658c111a31c6784d93e3a4d50a10aa3a44f8a31562ec658c92d422c31c9b0e611a2c47f0f628c4a8b50cf17e5582b48b1463a4a70cf24c3a4518df2a45985f8b31d22aca12e415a4b89316a234508950ae3546f85087711223c6a96e3445c85c8d32cc4f85a95212a15c5a8d30d6558dd294136374518ab1723a8b713e2c44e8b51a23a4bd))

set_option maxHeartbeats 8000000 in
private theorem cert_27_1 : ClosedState 26 238 (0x401000000000000000000004000000, 0x80000000000000000000000050000000000000000000000000000) :=
(br 115
(k 0 0 0x0)
cert_27_0)

set_option maxHeartbeats 8000000 in
private theorem cert_27_2 : ClosedState 26 238 (0x408000000000000000000004000000, 0x80000000000000000000000151000000000000000000000000000) :=
(br 86
(k 6 21 0x2241665d8c912e2c4718c3284284790bb16228c3c88d16a30c638c91c6408588c926c324870bb0fa30cdb12a1b64f87194e1862cc718d31b64e8628c92a45c8bd)
(k 8 30 0xd512e26c4988b324668b116e5084b8e31624687190a18624c578db106192538d3274598ab05b8cd2849518e28c1a6588a31ae3545f8af15631c648f20d52844a89d19235c579120c3254639960d50fa38ca10d5136468a313a29c448950b125c658c71562cc6b902192192408bb19610e24c6694236cb50cb1b62c4698b31aa62832cab0ab2847188d18a3544b8d716631c1ec4a8c71663146a8e31ae448fe17630c718ab1963146b8b515e2cc9f09313638c36ca10cb25438cb715e16238c9f0db2d45585897635ca507b11e22c618a116a1422d45912e3541e8ab0659622bc638c312c668b314608a31ca718a09732c598ab294649721621ae558508cd24c3a8668c71ae2d4871063242e47195e2cc5b8588e328c324a72f40a13545e8b130c6488f1b6314448578b126c408a50fa25c38ccd0a32e45984b8a51722cc6d93a35ca9))

set_option maxHeartbeats 8000000 in
private theorem cert_27_3 : ClosedState 26 238 (0x408000000000000000000004000000, 0x80000000000000000000000051000000000000000000000000000) :=
(br 116
(k 0 0 0x0)
cert_27_2)

set_option maxHeartbeats 8000000 in
private theorem cert_27_4 : ClosedState 26 238 (0x400000000000000000000004000000, 0x80000000000000000000000059c48140000000000000000000000) :=
(br 84
(k 8 26 0x349a6314688db0d333c144a30d31462ec550be18228c5987a08734c5d85f0a410e698c10fe33c790bb1a236c598fa0a339c34c5d95a2244a9060ee21c5987f19e2548d0569a6224588c51a24b824cd33744f8344c12941666989f14625c588d11c64d836c688dd304af0e708f14a39c579a65e82144a85714a699861262f45788b13620c628d11ba7485686990e10434c5d8ba1e43248512a314688db06d9825786989326c6184a8dd3a411e6997a508374688a5304b7)
(k 8 25 0x6515638c2494a14a4486592e33c3145d86594a1963a48912e2645396239c6482544589b1761e47f0cb1764b8cf10232433c490b614a33c8f0a51ce29c2d855264314678b11024495a0e710a2545f95a15a6586292e1b4b31ba12a2c4142568b11fc368c91b62bcbd34c176658d319229c156738c51cc3a4468d21924486493e11a2ec4f95a33c39c3245f0e71963a8e31163e834c4c9ce25c388cf15a3a4870e72dc34cbd0bb18a1bc7488d17a2ac458cb16e508d104b9422c4629b612e2ac4683c98a2146d8e30fe3a41964b8e72b4688558e70fe2f4748e31a22dca129410a2f88b14a1d232ca116e0da7185b9a24d85b8a50a12ec4383992e39c448c50cb27c418c91d2192344a70d126c5e95e16e1d4468b11ce344698ad3743a42f4871321f43249b16e38c628cb1b627cb330415a6e8b110627c628e319e36c304588468c13145785888512a3144c97a698bb0588ab1d2374d330ca3))

set_option maxHeartbeats 8000000 in
private theorem cert_27_5 : ClosedState 26 238 (0x400000000000000000000004000000, 0x80000000000000000000000059848140000000000000000000000) :=
(br 106
(k 5 16 0x1364387f0f222c7194222427ca518a33c588589ce374688db)
cert_27_4)

set_option maxHeartbeats 8000000 in
private theorem cert_27_6 : ClosedState 26 238 (0x400000000000000000000004000000, 0x80000000000000000000000059840140000000000000000000000) :=
(br 99
(k 7 19 0x1a22cc448c31a638c6e8164871d233c4286e91a354c10519a2234678d51d238c6993209b39c5f88b0c23546e8990e71a6658d118656834ccb15a28c4c88d11e224344bf14e354b106890a2bc6592a19e38c6a8dd1d25b8678e91961b4498d517e3746892e1ce374bb0d31ce2cc7186195a2bc4d8569ba3546882b4d31ba2cc358d11364b95212a374678991860ea568a919638cbd)
cert_27_5)

set_option maxHeartbeats 8000000 in
private theorem cert_27_7 : ClosedState 26 238 (0x400000000000000000000004000000, 0x80000000000000000000000059840100000000000000000000000) :=
(br 90
(k 8 25 0x18231c558c50d31762a834cad196304328558e7224628e60ad176324930e722c3f8d2196578658c115a438719861922ec970c11626e83244a85934c358c726c1a626ccb1823245786b12a1a6418891863146e9d209534c3588718e3a4bd0ad1d20cf34c8b0d618e4d8972a44f82c4749a627c5d94a0cb15a39c7489517a2ec719a63044b8dd15e1a66183a4d32a4a10cf0b11022b4608ab1863a4d313e2eca306e8cf34c1ba4c8b131c4489b1425f82c45f98e27c648a51c66a8db)
cert_27_6)

set_option maxHeartbeats 8000000 in
private theorem cert_27_8 : ClosedState 26 238 (0x400000000000000000000004000000, 0x80000000000000000000000059800100000000000000000000000) :=
(br 102
(k 8 25 0x5b8e918628c34c748871620b72bc278a31d221c699366083a48d1922dc588d318624c5e93a36c1823387f14621c21c7d13a29c5d9660c911a608e90e92146d9420c21a4388d31b63443c8698c31921c42dcdb224950d11ce2842287492a13a13cb713e548588548b10f620c2d8bb0da2ccb7142478738a713e224508db0b723c2ec418871263a44489f2bc6892e0c125c598688e7126254548b127c5b85d91e6282748908f1ec248510be314608e70b71349905487918a26c5896e3a4688a10b12ec3a46998216e344990a117624c4d8d11d24b94a0a10ae314578973a44f8c916e264bf0578448c91662d84b18225c6d8430ca07b3a46d8fe164539421b6478b113239cd50e917e30c4c8d51b65a84d8e91662fc3a48d0de2d44a8bd14e0bd27457932638e3)
cert_27_7)

set_option maxHeartbeats 8000000 in
private theorem cert_27_9 : ClosedState 26 238 (0x400000000000000000000004000000, 0x80000000000000000000000059800000000000000000000000000) :=
(br 92
(k 7 20 0x1ba2b42a8611c630c588bf12a1a24b8274b306a9662fc7b136264358e71623447199a0e331c668711ba33c648c31022845296a31417a6e8598bf3343c8b518a354a30b50d6254748639462f4628a52a4354db0668b5136518cb19238c6a8a112e374548bd18a578748c714e28c2cc518e71c632c4e8c711629c4d90e25c3a48119e1b62846686b26436ca50a519e36cad30421c518d11aa3a4ab)
cert_27_8)

set_option maxHeartbeats 8000000 in
private theorem cert_27_10 : ClosedState 26 238 (0x100000000000000000000004000000, 0x80000000000000000000000417c04571300002000000000000000) :=
(br 82
(k 6 16 0xee30c418c93043046515617632c8112a2dc34467889334718678ab19222c3e85f15a0cf214390851fc668d13942ec618729a22dc6586599a38c9f07297e1bc458e319217e1dcc117639c5b8d3274214eb)
(k 8 17 0x11226419a648bf182578418c7192568930cd126192728d32ac334608c926c19233c43845176394ad0cf39c6594e1a63242b4608bf1327385786917e26ce5196408558cb12629c6087f0c7132324cf23419e2ec3e88d1ca648678eb15631c348bb196234cd0c90ea1dc698cd11a608669064a8758cd17e39c5b8cb0991d6254569561763944a8ab224d10cf0c7324334728c72b4468669163ac196648bf15a5d85d88b344698668d139c156428e73049d0cb0cb17e344cd0cd18226c7284d1d630c389560c732c4d8d12dc13a224cd1827382dc991824186686f1263946395a1ca33c6388311a32c7594e4f8458ab1861ca4d84d88b1f43249d0638cf136568ab14e468618bb12220c4e92a32c5b89913e344e3))

set_option maxHeartbeats 8000000 in
private theorem cert_27_11 : ClosedState 26 238 (0x100000000000000000000004000000, 0x80000000000000000000000417c04571300000000000000000000) :=
(br 61
(k 5 11 0x19a0cd2eca511a264394678992fc718eb0c930c638ad)
cert_27_10)

set_option maxHeartbeats 8000000 in
private theorem cert_27_12 : ClosedState 26 238 (0x100000000000000000000004000000, 0x80000000000000000000000417c04571100000000000000000000) :=
(br 81
(k 6 15 0x4585f15e3343b9921a61fc4b87510a30c638cd2fc18e5f8c917633c698952742fc6388b3942fc6490619a1d46988b18617e688e526c324638a50fe344e30af1ce31c5d8e50fa214a7)
cert_27_11)

set_option maxHeartbeats 8000000 in
private theorem cert_27_13 : ClosedState 26 238 (0x100000000000000000000004000000, 0x80000000000000000000000417c04571000000000000000000000) :=
(br 80
(k 7 19 0x1922bc439ca12a344cd0c71a624c5d95a02f9ca648d313625446893196344810c71ca4e86697e19a34c418a71767385f8c10e2174304e714e1dc418cb27c254689861a62ec34c5d97e32c648689ca334a50bb1a2294b70274d11a631cbf10632ceb)
cert_27_12)

set_option maxHeartbeats 8000000 in
private theorem cert_27_14 : ClosedState 26 238 (0x100000000000000000000004000000, 0x80000000000000000000000417c04570000000000000000000000) :=
(br 84
(k 7 23 0x7b176344738a10a70ba22c5d85b1221c44a9c619e6586796e18e3586993a13a3447199a1962dc618e320c15e2743f84332c719561962dc318871261ec448ad0ba1d44c881142274608d119e29ce504b95e2ac2e8c11c62846193619a234a30d109e2ec6988d19e25c5b86599a52834c6892a274528831362b4eb)
cert_27_13)

set_option maxHeartbeats 8000000 in
private theorem cert_27_15 : ClosedState 26 238 (0x100000000000000000000004000000, 0x80000000000000000000000417c00570000000000000000000000) :=
(br 98
(k 7 18 0x1c4ab1c634c4d8c30911a639c4589932c2fc71838cc739c394af1964082245689d122264e51a6418c90810fe20c638e318613a488bf192264b706390a32c5b8c915e39ca70d319a38c6386696e2bc6487b24c19634c539561966386d0f6274608c91c64a82bcc914e344668c73ac1d63b8e719a31c578638af20432c9314e548668eb10626c648c313e38ca30e31862fc738b71523aca5)
cert_27_14)

set_option maxHeartbeats 8000000 in
private theorem cert_27_16 : ClosedState 26 238 (0x100000000000000000000004000000, 0x80000000000000000000000417c00170000000000000000000000) :=
(br 94
(k 7 23 0xeb1ce5d87586d27c528670e63946687f17e0cd116678e3176324850688c919e3043f88a17c9d068881192294cf14e27c728bf28c3ac29cc91ca3344486717e38caf026c453347296e0a33ac7398a1d6204148cd0eb1fc2a9961ce0b7114cd2a417e7583a89f1ce234cd1462a4658e32ac19e608e51966187584d0ea19c3986113a11a6687f1963142ecd116e4a8658468a933c3348316e2ec4087b1a214e5286695631493)
cert_27_15)

set_option maxHeartbeats 8000000 in
private theorem cert_27_17 : ClosedState 26 238 (0x100000000000000000000004000000, 0x80000000000000000000000417800170000000000000000000000) :=
(br 106
(k 8 26 0xd10eb192344678e72b42bc568e71a633c911c609331c718d12344f83f8d31a24e85d94a2ac3ac738a50d61c46895215a31c5587f11627c4e8a50f2234758e319e3e85d8e333419e668c91c62a48311212607581a5d8cf2bc950a91a631c538951062246892e0e52bc7397e0d31d627c418bf18e38caf30c0a92ac408c918627c3d8bf2bc7398a05d9d63340d0921f47286b0bb14e5487b1c624c6197a19e39c698bf1161cc4b8c51863249b06389d1c65786395224c688bd0e518e5f8a514e39ca1)
cert_27_16)

set_option maxHeartbeats 8000000 in
private theorem cert_27_18 : ClosedState 26 238 (0x100000000000000000000004000000, 0x80000000000000000000000417800160000000000000000000000) :=
(br 88
(k 7 22 0x6711617c658c50cf15a26c658c534c224678971262a44a8d31063144d9821a6344648c51ce528628d12fc2ac648c11522944d8d11a64e8e30a517e7287297a09d15226c5299e31c4a8971822b4648c53ac3ac4e89114a2b44b8bf1322dc628e31a24f84b8cf17a3ac3ac9f28c31c3d88916e30c7587294a27c718a30e532473942192344628cf17a39cd5)
cert_27_17)

set_option maxHeartbeats 8000000 in
private theorem cert_27_19 : ClosedState 26 238 (0x80000000000000000000004000000, 0x8000000000000000000000053ec02fb0500000000000000000000) :=
(br 78
(k 5 12 0xf218c399965a831c679965688d0c118a538af0ad15e264eb0791ca29c468af18e548d3)
(k 8 20 0x31c7511228c498cf2b4728d118219a0ba3443a8c52ac678698e513614c758c919e569960324a326c4795e32c558c50eb2b46993215a06b08e2d4a30c711224cad3246087589112634c68996408324ad182314394af0eb1a630415e6289b3948120c2b4314cb1022244c88314634c668d1234324344c106588f19e488853143046288119e5586591a19a394ad29c18e668478d12ac568698c71a2334c910e0d1334698871ca2b47593228c408344c92bc32c408831324684486591e394688c51d6539520651d633ccd0be0ec264288e513c196324cd00d17c1d8648511d6278720d12a43449115a3a8698548991a2324e519e3b8678af23432428c659a2304538a905a8a932c6889b1927290231c7d04c86f1923accb0cb192608314648cb304668cf11a3ac304448eb2a4a71464f8688e50a315a4c88d15631c3942b4c916a2a48118a0e53247594e19a3ac558c520c7b))

set_option maxHeartbeats 8000000 in
private theorem cert_27_20 : ClosedState 26 238 (0x80000000000000000000004000000, 0x8000000000000000000000053ec02fb0100000000000000000000) :=
(br 82
(k 5 9 0x3244d9461ca1ca559961922bca90cb0ee1bcc10a916a2bc9f0cb314394ad)
cert_27_19)

set_option maxHeartbeats 8000000 in
private theorem cert_27_21 : ClosedState 26 238 (0x80000000000000000000004000000, 0x80000000000000000000000536c02fb0100000000000000000000) :=
(br 111
(k 5 10 0xa511a19a27c678c71d6658a314e34c2a44d8a713a314e5)
cert_27_20)

set_option maxHeartbeats 8000000 in
private theorem cert_27_22 : ClosedState 26 238 (0x80000000000000000000004000000, 0x80000000000000000000000536c02bb0100000000000000000000) :=
(br 94
(k 6 16 0x1a609933c3f89d1ca344369362a441946304628df0758c11561585f1be538324a31123143acab0ab2344185f19e29c31c67936264ad)
cert_27_21)

set_option maxHeartbeats 8000000 in
private theorem cert_27_23 : ClosedState 26 238 (0x80000000000000000000004000000, 0x80000000000000000000000536c023b0100000000000000000000) :=
(br 95
(k 6 13 0x679922745a8c51561d62745a8a534465828cc91a23ac6905699237c628cb20c0a33445a8cb1927593218a31c648991d637c4398219232c528c51ca18a344649822649f)
cert_27_22)

set_option maxHeartbeats 8000000 in
private theorem cert_27_24 : ClosedState 26 238 (0x80000000000000000000004000000, 0x80000000000000000000000536c003b0100000000000000000000) :=
(br 97
(k 6 19 0x9719e3ac608568a911224c590ca1bccb0ea2bc3146599228c394758d329433c8d11e31c3347289d26c2ac668a314a1364e8410d61c4608732f43acbf)
cert_27_23)

set_option maxHeartbeats 8000000 in
private theorem cert_27_25 : ClosedState 26 238 (0x80000000000000000000004000000, 0x80000000000000000000000536c003b0000000000000000000000) :=
(br 80
(k 7 14 0x1c44d8d30698c52f45f8d12042a44d8d11024f82b46697a2fcc30810de17c990d31a2314668bf2341ca2246889b31c618c517e64834c558c92f4628e520c2b46089f18a37c758c32942244b8d30bd1a21bc344ab18a19a3249f0d32944b98237ca7)
cert_27_24)

set_option maxHeartbeats 8000000 in
private theorem cert_27_26 : ClosedState 26 238 (0x80000000000000000000004000000, 0x80000000000000000000000536c002b0000000000000000000000) :=
(br 92
(k 6 15 0x26c758cd1322bc6184c9ca29428c608a534426c304d114a314a70418a514e344488be0c2344488a31d481075102244418eb146314618a51ca5487294213a20c3d86b1d618c648d118a29c6797a19e344bf)
cert_27_25)

set_option maxHeartbeats 8000000 in
private theorem cert_27_27 : ClosedState 26 238 (0x80000000000000000000004000000, 0x80000000000000000000000536c000b0000000000000000000000) :=
(br 93
(k 7 21 0x314cb17237ce511a0be3b821c628531061e4318cf1a625ccb22c32c4c87d10e5483b93e28c3a8bd15e0a53046288d17a2e43d8cd0cd1be3143c93e53834c4197a2646686693e18237c628c3294a10df1161dc3c8c51423acbf0549962fcc7)
cert_27_26)

set_option maxHeartbeats 8000000 in
private theorem cert_27_28 : ClosedState 26 238 (0x80000000000000000000004000000, 0x80000000000000000000000534c000b0000000000000000000000) :=
(br 109
(k 7 19 0x2f4468a617a2343b14a2043488318e37c30c418c51ca37c5386194a2e4394538632bc3945c88314e31ca30c725c394649421924989d2b42b49904e8a711a30c6398a2fc648d1172658314e511a2fc758d31322bc6f9561ca2ec9f)
cert_27_27)

set_option maxHeartbeats 8000000 in
private theorem cert_27_29 : ClosedState 26 238 (0x80000000000000000000004000000, 0x80000000000000000000000534c000a0000000000000000000000) :=
(br 88
(k 8 24 0x5485310e658c315a33c32c5688b12211230c5d2ac32c678e51923ac830ad1222a48d12e15618c4384888d0a23246198a25c3e8ad1ca498608e50cb2ac4b8cf0cd3aca702b467996324eb19a394619361522f4678e526419a659a219630419a659d619a3ac304a90a61743894e2f42d4679324f8648d119627ca500f8931862a41d8c714a658c10c318e5693a0c7186568cb36c2a42f4eb18a1524b85493a31c5288937c19a31c6495a37ca10db13a24c4d8c919e25c668d11ca5c819e458c732c50824c4c9964f8a917a1acbb)
cert_27_28)

set_option maxHeartbeats 8000000 in
private theorem cert_27_30 : ClosedState 26 238 (0x40000000000000000000004000000, 0x800000000000000000000007914041d3000000000000000000000) :=
(br 80
(k 7 19 0x28c3444e9961c4719921826e8db03f87326c538a317637c6486b8e314631c7d0d227c6d8539ba0cb26c6d8df244bd06f9b638c648dd06b97638cbd0fe26c26ccb1a25286f8bb1b65680ca5e9963446e8db1926686089b17a32cbf)
(k 8 26 0x678c711623c669921863c8db07720c344972cc0c332468996578578c31ae518678d12b419628c4299235c33cc11b60a30b6244378c730cad05f10233c6b86b8cf13e688aa0852b4830598ad0fa21c6389919e618d1334390334c92cc5786f10625c458bb1b6166344c110231828cc315e1a236ccd0ad1ae28c579063f83444f8bb324a70c90cb2cc6786b8db15a4c88b0fe0ad0fa36cc30c61c4649821b6538679a2528518ad1ae1b6609ba1920d13248916635c30c649226f830c608df18e19466891214344930c132c538af26c0cb20c5994a37c4f8bb0c313e648d715a374e3033cad1a2618c913628c538dd0cb1a2374a50cd36c324e327430c5289f0db18638ccd0658e313e4499219a324408334d719260827cd7192348ca2b41c64c8c91661a438c7d102244dd2f40bd32cc31ba26c678c10fe29c2f4618f637cbf))

set_option maxHeartbeats 8000000 in
private theorem cert_27_31 : ClosedState 26 238 (0x40000000000000000000004000000, 0x800000000000000000000007914001d3000000000000000000000) :=
(br 98
(k 6 17 0x244c912a26caf17e2846e8991b617e2ec508db28c3745f8c32f43746d94e3340c3034cb11e29c5e95a1ba608378c917e374e3)
cert_27_30)

set_option maxHeartbeats 8000000 in
private theorem cert_27_32 : ClosedState 26 238 (0x40000000000000000000004000000, 0x800000000000000000000007914000d3000000000000000000000) :=
(br 92
(k 7 17 0x6f8d118e38c598718c91be2fcc307f1ae15a38c6e8c924c478af26418c378648b31c64989110e4e822ca31222cc6b8dd1262b41ac9906b30c4097a1463046f9420f2284669b610222c4c8c11ae36c30c5f8db2f4508d12942ec6d8531c631c668971ba17a6198a17a374528609863449b)
cert_27_31)

set_option maxHeartbeats 8000000 in
private theorem cert_27_33 : ClosedState 26 238 (0x40000000000000000000004000000, 0x800000000000000000000007914000d2000000000000000000000) :=
(br 84
(k 7 17 0x678cb1b622c518990dd1f44f833c2b1ba23c4f8a717a324608e3334334324dd11233c9106f8e33244d8db06190a3c8cd0d132c6094a1be2b4314af10e1f417cb309d24c27c629921c6668dd20c126618dd17a36cb90df18228c418d119626c5e8cd172508d7)
cert_27_32)

set_option maxHeartbeats 8000000 in
private theorem cert_27_34 : ClosedState 26 238 (0x40000000000000000000004000000, 0x800000000000000000000007914000d0000000000000000000000) :=
(br 85
(k 7 25 0x6e8cf0579521f41c84b0e621c5f86f0c62546687f1422b4cb1ae1ba6481fc5f99637c518d715a1c609cb919e618618549c633c478dd1724d861830c578cd0accb0fe2b4508bf17236c6e98a02e986224cb1ba36c568619c618a5f826ccb1c61fc6d8dd2949d0c315a2845c8dd1b60c332c5c8bf1b6528df3041c6658719262141c6648df1ba508d71b61366294e18236c6286310228c448c918633cc7)
cert_27_33)

set_option maxHeartbeats 8000000 in
private theorem cert_27_35 : ClosedState 26 238 (0x40000000000000000000004000000, 0x800000000000000000000007914000c0000000000000000000000) :=
(br 88
(k 7 17 0xcf1b61b6538629461562ccd704995a688688c719e334990d71b62e4418c928436c9d0c119e4d868871192374bb0a719222c629c611638c6285188b3744889b2f438c4189b12235ca90a10ee314598e317a36c559be1422f46b97e0db19e3346b8d121435c5f89b284a5)
cert_27_34)

set_option maxHeartbeats 8000000 in
private theorem cert_27_36 : ClosedState 26 238 (0x40000000000000000000004000000, 0x80000000000000000000000791400080000000000000000000000) :=
(br 90
(k 7 21 0x689be0c332433c91112658324c30ba27c5c8df0f65984b8370b21bc6f98213e30c5586f0f62e4a50619962b4124cf13e19e578a50c51666093204930c9b1ba093132274c319223c568bb1ba314e30659863744f8cf2fc3146488f1a233c528b90b92ac4d89f1ba38ca90cb1321dc559ae1ae21c6589328424c688d719e58837c408bb1526189318221c4f8c90c30f627c7d1ba5e8db)
cert_27_35)

set_option maxHeartbeats 8000000 in
private theorem cert_27_37 : ClosedState 26 238 (0x40000000000000000000004000000, 0x80000000000000000000000791400000000000000000000000000) :=
(br 91
(k 8 27 0xdd186254488cf1b61262e4578c718a374e30498c30fa2e4488c719e36c5f19a2bc0b85d11e4c830c9918e37c3788f1220c13746192633c6d8af1d42e4488628d12bc810598cf11e488751b638c4c9961322444b8b519a2046d84c9964e82cc9315e1ba4186699624432cb52a432c608db1c61743d95612638c628cf1b6588578831b63043e8b11ba5d86e86096631c6f8c52f438c4f89d0ea23c6e8c50cb2ac598c10f233c5897e17a1a2374cd176244718bf0e32ac6d94e10218e2bccb1761ba5e86e9062a45c8db16229c26c539562fca1)
cert_27_36)

set_option maxHeartbeats 8000000 in
private theorem cert_27_38 : ClosedState 26 238 (0x20000000000000000000004000000, 0x800000000000000000000005ce42210a400000000000000000000) :=
(br 80
(k 6 13 0xad1922f419c1bc7935c708384c508d17a3d8c92fc17a24c6898e3ac4189506498e244bf1a64384e8b51a62ecb10d729c1523246b8eb2b49f)
(k 8 21 0x1262644789505d86911a5b8cf1062c42f4a33ac1a65b8c51cc192344b51b22cc758758a90ae2cc4698e33c910c50609923ac4199e25413a3c86d0d633c4a96e4d84786099e364689c2037992204c71c2568708b71a633c418a31fc2dc1844788b32469831cbd1a6468831c24387586793a28c4c89108217c314830e219e314890f60eb2f4950bd0911a64e8c52dc1d65e90e5f8698698e131c34cb717e5384c8b11d633c6388b13614633c708d117e4a87515a1263648d0d918e5e8688e11b234c3f834cb118e468bd0951a24c90a17a419ae07597a6785698e18e448678fe18e4285e88514634c6384d10220c870d90c9214d70758c1214a70c906790a6985e8b509e1fc549b21921cc6993a31cb71f415a648c517e3447085e8d714e1a43b8b70bd33c709d609d1d63e85912a3846288d0eb2b4d90d111a33c628852cc2545f8c52ec9f))

set_option maxHeartbeats 8000000 in
private theorem cert_27_39 : ClosedState 26 238 (0x20000000000000000000004000000, 0x800000000000000000000005c642210a400000000000000000000) :=
(br 111
(k 5 11 0xad1a21d65b86893e2743649304986f2f46c94233c6985f8ad1261e44d96a08716e5f8d11a627cb1)
cert_27_38)

set_option maxHeartbeats 8000000 in
private theorem cert_27_40 : ClosedState 26 238 (0x20000000000000000000004000000, 0x800000000000000000000005c642210a000000000000000000000) :=
(br 82
(k 6 13 0x28c598bd0d927c538d31821ae1bc628c117a1cc7588d2dc2dc698a7274314518d72fc2fc758b11a66f82245e8bf1be26cb71162cc518c9126344b5)
cert_27_39)

set_option maxHeartbeats 8000000 in
private theorem cert_27_41 : ClosedState 26 238 (0x20000000000000000000004000000, 0x800000000000000000000005c6422108000000000000000000000) :=
(br 85
(k 7 16 0x758d30fa2745e8284449ae2c4df06f9ae33c4e95a2946c8648c50d61be418cf0bd18a6b85e90e5b8628a51021d6364890d91dc37c758a518a5b85911a33cbf0df19e1f46b86c8d1274428eb29c17e6c8a919e3ac3acd70eb2b4990648d73ac314d91be4f86c9c2192122498bd0eb1063b87f06496e4d8a51b2384b5)
cert_27_40)

set_option maxHeartbeats 8000000 in
private theorem cert_27_42 : ClosedState 26 238 (0x20000000000000000000004000000, 0x800000000000000000000005c6422100000000000000000000000) :=
(br 87
(k 6 17 0x678d12f45b84189d1be4686f8eb35c538d30d11ae34c3048d3841ae758d31be5286f8d32ac37c3889d18e34c3197e1be34c638ad1c21a2528bf2d434c6f8d718e2aca10709d6294548df1424f86f8d313e5d8d9)
cert_27_41)

set_option maxHeartbeats 8000000 in
private theorem cert_27_43 : ClosedState 26 238 (0x20000000000000000000004000000, 0x800000000000000000000005c6420100000000000000000000000) :=
(br 97
(k 6 12 0x5e8cf37c0f2274852dc3ac6f93e18e6486f879162384629261be4a87594a0932dc438bd19e37cc10c110e254338751c233c6f8608ab0ce384b517e5786f8af0bd18a4f8990df304bb)
cert_27_42)

set_option maxHeartbeats 8000000 in
private theorem cert_27_44 : ClosedState 26 238 (0x20000000000000000000004000000, 0x800000000000000000000005c6400100000000000000000000000) :=
(br 101
(k 7 22 0xc90eb17637c548891a230c5b97a10e1dc538df1122bc5b8d11f41865e8df20c6c8c70a915e304648d123449818e5e9221e45486915e344238bb1061f45f8a7162324a10638d914e5f8a11522ec2fceb0458790349f1262bc6795a1be3643b8a716e558d30d31866285e8df1a23646286996e0d13046c95e30ca5)
cert_27_43)

set_option maxHeartbeats 8000000 in
private theorem cert_27_45 : ClosedState 26 238 (0x20000000000000000000004000000, 0x800000000000000000000005c6400000000000000000000000000) :=
(br 92
(k 7 19 0x32c2e8af1c20cb264578ab2fc648578ea15e5385796e13230c6493a1222dc618e10a913a30c2149137c7585b8ba1d66497a1a6274268610ea324458a729432437cbf1822d44c8e114a2a437cc313634c37cbb2541fc5e89b1062ac528af1c21be539421922744187f0ba1ac528a715a4982bc708bb2b45b9ae17632c508bd1d620c4986f89108a154688c91d6458a513a2dc1be4294e588638c91ae1d45898a18a384538a50a134c5a85d9be2f4b3)
cert_27_44)

set_option maxHeartbeats 8000000 in
private theorem cert_27_46 : ClosedState 26 238 (0x20000000000000000000004000000, 0x800000000000000000000005c6000000000000000000000000000) :=
(br 106
(k 7 20 0x1522f45587f0f222c37c5e8c119e488d70b90d612a35cdf1a61a62ac658d121caf0df19234c9d13e0c31725782746b9862e4df196324628e12842741a65788d13a488c913e37ca50cf13e35c990609a6152284558490de234c90ba22c3f8df13e5386f8d32cc5681f46299223c708ad13e2846f9b20e12dc618b315622c2e87f15e1ac568df19e5a8578cb0ca2f45c8c911a22c4887918a35c598990c32745a89f15a364bb)
cert_27_45)

set_option maxHeartbeats 8000000 in
private theorem cert_27_47 : ClosedState 26 238 (0x20000000000000000000004000000, 0x800000000000000000000005c2000000000000000000000000000) :=
(br 110
(k 7 24 0x658bd0f23249f0659b22042ac8b1364186f8ba2bc708d30df1a61e4679221a637c870df1a23146992a1b237c3544f95e2f4a10bd19e21c5b9322d42f46c8c90bd21c4f8e11aa51828c648b53646f95a0ab37c518a916a2dc708c519e588568b117a3146a8c92e41962ac5c8ad1626f8589b228c7094e1a62e45b8a512221c4f8a71561a65185595e5f82c4658951726f9861a637c5889f0cf17e518499162a4b3)
cert_27_46)

set_option maxHeartbeats 8000000 in
private theorem cert_27_48 : ClosedState 26 238 (0x10000000000000000000004000000, 0x800000000000000000000005e6c040f0080000000000000000000) :=
(br 80
(k 5 10 0x1be1861dc649a22e45f8a71d60cd1262acdf1a62b4688eb2a41566f8cd0cd2945485f94e3acbd)
(k 8 20 0x324324ad0ad32c26c6682e4970ee324ad10a3682644e893156334cf14626c528518c919e32c4789337c37c498a31362c86f8b90b24b9b20d31d40f23a88f0ba2342f8c910e6784389112e3245189d0f62ac498d937c8104e97230c608c915a0be428668751d624c4d897364698a32543046584d9be33426c6595a34c518658df2ec304668cb15624c4d8214cf37c528d92bca9028cdf19a2446993a18c132328721be3346789a13a2446786318419a6f8cb22418642871196478750cf2941966f92a1562bc4a926688648d905c8d32bc6c81e4af1dc324a933c6583999a0cd3646588118c2bc5c9260cf1be28c6995a4a82e4cf1962243b8eb2aca70668ab3444d87d1862e4364ad05d8af37c618cd1364382b4699be4a8578d31562544d8ee1721dc438cd136548758950ee2245d8af19a26ca72f42e4668669a21462ac950558c9254a7043976408578a71362ac758d32f4bf))

set_option maxHeartbeats 8000000 in
private theorem cert_27_49 : ClosedState 26 238 (0x10000000000000000000004000000, 0x800000000000000000000005e6c040f0000000000000000000000) :=
(br 79
(k 6 14 0x12e30c648bb1b21ec468d10af0fa3645d8a3156254df0df1d6364ad0eb1b2294648bb1a25e8579420cb1924e8648bd2a43f891176284a705e9d62ecbf)
cert_27_48)

set_option maxHeartbeats 8000000 in
private theorem cert_27_50 : ClosedState 26 238 (0x10000000000000000000004000000, 0x800000000000000000000005e6c040d0000000000000000000000) :=
(br 89
(k 6 14 0x1a22b4478c92ec2e82ec5494a1fccf0b90a533c6188f1e4518658ad21c364678d325413e33c791763245e88712a1a43f8a329c4b8304ad1be33cbf)
cert_27_49)

set_option maxHeartbeats 8000000 in
private theorem cert_27_51 : ClosedState 26 238 (0x10000000000000000000004000000, 0x800000000000000000000005e68040d0000000000000000000000) :=
(br 106
(k 7 16 0x34c6f8bd19a12e1ec668c30ee344790b323c34c688cf0ba1ac668ab1d630c4795a19e48875830c609b23ac790d613a568ab1222a45e8df27c2f46897e0eb32c5e8a90bd24c34c6781d0660dcb321c1a6668eb1be2f4548b319e2e4a7)
cert_27_50)

set_option maxHeartbeats 8000000 in
private theorem cert_27_52 : ClosedState 26 238 (0x10000000000000000000004000000, 0x800000000000000000000005e68040c0000000000000000000000) :=
(br 88
(k 6 15 0x6c8952b46089b33c5e8698cf0d91b45c8d1182334498ab3543546888710a2542f46c8952ac3b9be19e2b46a8931562f4a70d517a37c33c689764f8428cf1822ec4f97e06d12a27c3b8d31a26f8c317e3aca1)
cert_27_51)

set_option maxHeartbeats 8000000 in
private theorem cert_27_53 : ClosedState 26 238 (0x10000000000000000000004000000, 0x800000000000000000000005e6804080000000000000000000000) :=
(br 90
(k 5 14 0x37c758d915630c5c8598eb1866a8d319a19a5683c89d0fe3446994225c2f430cb11725f86f8cd1a6364af)
cert_27_52)

set_option maxHeartbeats 8000000 in
private theorem cert_27_54 : ClosedState 26 238 (0x10000000000000000000004000000, 0x800000000000000000000005e6804000000000000000000000000) :=
(br 91
(k 7 25 0x5e9225988f1561962f4a70d633c608970a717a304698971922948505e87937c770911d625c67885172304750669962ac608a50bf1dc7f1860f22f4810df0ee2043f8d517a32c6989717230c930d31d6214a10cf0c64c834c758df25435879192244668668df29c29cbd0bd284a90791225786f88519e334548d5186588758df27c2fc558830d630c758612d4324668c118637c3287116a33cbb)
cert_27_53)

set_option maxHeartbeats 8000000 in
private theorem cert_27_55 : ClosedState 26 238 (0x10000000000000000000004000000, 0x800000000000000000000005e6800000000000000000000000000) :=
(br 98
(k 7 18 0x1862e45e87f14e192758af07f15e33c418c910a3c86c8eb2ec1d620c268d62cc6a85d19229c6795a0eb2dc658c31b2344cd05385f2743c8b7172354679320b32ec4a85f19a2746789f0832b46a8d93042ec358c91862bc6a87b2fc2cc5389d15e334688bf0c327c6a94619a3445e8570de1dc2a8bf1aa28c4f96219a3047587596e2c4b5)
cert_27_54)

set_option maxHeartbeats 8000000 in
private theorem cert_27_56 : ClosedState 26 238 (0x10000000000000000000004000000, 0x800000000000000000000005e6000000000000000000000000000) :=
(br 107
(k 7 19 0x2dc4c8c90c13146c8628911a25a87d0930b22045c8d123437c6c8d12943046586f0fa30c5f8b727c2dc6f8d316a2fc950b71965084088f12a21c4f8c51425684a87b13e538ab09513e3443d86096a24c558d32c42545f8d11be2dc678c514e4d8314d917629c588c310e12630c6487b1024f8ab28c37cd5)
cert_27_55)

set_option maxHeartbeats 8000000 in
private theorem cert_27_57 : ClosedState 26 238 (0x10000000000000000000004000000, 0x800000000000000000000005e4000000000000000000000000000) :=
(br 109
(k 7 19 0x3395a234618c519a1b25286f8ad17e508b90cd18a29c408b928c11a668d31be12e5085194a2e46c95e0b91b2578a518a1be32c4494e254598628cd28c6993a1b234c990ad0df2744c8a3196558344df19e334528c52c4364364cf10e254528b11a230c648bf27c294308bd19a3144c8b92dc2e4648bd08929c698b30df19a2e4b714616e4f853962548d7)
cert_27_56)

set_option maxHeartbeats 8000000 in
private theorem cert_27_58 : ClosedState 26 238 (0x10000000000000000000004000000, 0x800000000000000000000005e0000000000000000000000000000) :=
(br 110
(k 7 18 0xb11a233c69836cd31d62c4519662e436cb50eb31421c598751625b8338d316e5e824cd31d6314538ab19e2dc6587593a1d62dc750bd10e2d44b8cf2448106a8b73ac9f19235c32c558971522c4498d317a608658ad0cf2a44d8c11d6126314bd14627caf)
cert_27_57)

set_option maxHeartbeats 8000000 in
private theorem cert_27_59 : ClosedState 26 238 (0x8000000000000000000004000000, 0x800000000000000000000005f3040874480000000000000000000) :=
(br 85
(k 6 14 0x32c489a233c518831863ac6b8b904a875344618659121942e4a116e11232c619ae5e81264a8d228c618bd1126385c88319626c4e85c94231c6b8d329c35c618b919e31cd5)
(k 8 19 0x618c715e6491a12a23c5d8cb3145182ecc51d6254658cf244136648479a2176658d72241ba32cc912a30c3a88d030cc9314b718e24431c5b94e0d1324a31a64e81a25d8d718e1ae51992254758dd06881b0de244c90c724c618bb1a63ac4a96e0d73246e94e50830ccb0ba0d118a6495e1923ac6e9421065b86294618e2ec5194e5c8244c30ca1bc6289516e34c758698eb0d13243288d0ea30c6b95e1a632c4989113a21c3986b9861865c8eb284344628c308f0ee488bb1061d4a304717235c5d8931061dc6594e5e83245c8689765783e8dd1d62446989519e5385e8b928430c6289118e34c9d3541925786a8d11d621c970d50ce1aa234758973242bcbb1a4324658d520c3247d0c919e344910af106174358870ce244b90eb3743745c96e1962e44897a0c31aa3c94635ca9))

set_option maxHeartbeats 8000000 in
private theorem cert_27_60 : ClosedState 26 238 (0x8000000000000000000004000000, 0x800000000000000000000005f3000874480000000000000000000) :=
(br 102
(k 6 18 0x17a2e49511e24c648a318626c6b85c91a0762f4911120c935c698951723443f8891ba30ca10cf1a24b8c50c335424c658c3112314a9)
cert_27_59)

set_option maxHeartbeats 8000000 in
private theorem cert_27_61 : ClosedState 26 238 (0x8000000000000000000004000000, 0x800000000000000000000005f3000874400000000000000000000) :=
(br 79
(k 6 14 0x2ac6a8c509d12a35c344c51861d4468759aa578374490ea344558d519a35ca907915e23c6b8ab1d631ca10558cb1d66386b952538628d71d62744186494e1a25496e18a1bc658cf186374bb)
cert_27_60)

set_option maxHeartbeats 8000000 in
private theorem cert_27_62 : ClosedState 26 238 (0x8000000000000000000004000000, 0x800000000000000000000005f3000874000000000000000000000) :=
(br 82
(k 7 24 0x192498451ba1fc3b98a1762c8628c634c4a84499e20434c4a8d726c34cb70d71ba324eb0dd1d620c448b71ae5484089104e2dc6993a07591627c2d87b0ee628a91362eca30690f623c4a8659ae29c15c4a87f0d229c5b94228c758772f43246b8b73345586786e976284418cd1566a8418cb1921745e832c8311a25c5b8d31d619c95146274b9)
cert_27_61)

set_option maxHeartbeats 8000000 in
private theorem cert_27_63 : ClosedState 26 238 (0x8000000000000000000004000000, 0x800000000000000000000005f3000834000000000000000000000) :=
(br 90
(k 7 16 0x1a23346286792631c274548b9186648618ab1a23248109b18e1a24e89f16e468758831863245497a093196648951722ac5e8dd186578668dd28c13e324490be334d50cf17a3544d89f29432c758c735c2f44d8d51ba1cc4f8d70bd28c5c8a528435c528cb172374bb)
cert_27_62)

set_option maxHeartbeats 8000000 in
private theorem cert_27_64 : ClosedState 26 238 (0x8000000000000000000004000000, 0x800000000000000000000005f3000830000000000000000000000) :=
(br 86
(k 7 20 0x34c9b186678eb16a224398bb18e33430cdd1721a2374698c31d62eca103b8870ea33c458eb0fa344c91a62e49d0759921a26b8890c31d65086b9164f8498cd1a62e4678832ac1a2648ab11a31c6b8dd13e2eca7015cc519e1dcc91a6204668951762e4558dd2941d65c8691761bc698831863146b89311217230c679221ae3ac5c94a1a253828cd111230cab0ab1a23aca10af2a4bd)
cert_27_63)

set_option maxHeartbeats 8000000 in
private theorem cert_27_65 : ClosedState 26 238 (0x8000000000000000000004000000, 0x800000000000000000000005f3000820000000000000000000000) :=
(br 88
(k 8 23 0x8d19a1962ec2b87b1862dc3b94218634c950c51927581a247877284a30951a63347593611a2545b85f0d61dc668d125c22c688b90d6254dd0b713625c478eb146334a506598a3446e9520f20d625c759921a2374a918e28c9f09516e34c618c70ae1a2288850a327c324288632d430ceb0d12a49d1aa1aa26c658a50d527c638b71d6374284b90689425194e0d332c478c31ba2a4448a31aa19a5c86b09f18e2546e94e214ab09b0d618c3b8c31ba29c2d8649725685c8d119a2d42b8671d61dc6a86a9a61d6628468b5142314891521563aca70c52b4bd)
cert_27_64)

set_option maxHeartbeats 8000000 in
private theorem cert_27_66 : ClosedState 26 238 (0x8000000000000000000004000000, 0x800000000000000000000005f3000800000000000000000000000) :=
(br 89
(k 7 16 0x6699e28c488eb06e9965886e9420b1214508cf2dc33c5b8b524c15c3b87b16e28c588c51d65e8498a135418a3543a8bd2744983acb119a24c5492226c354a119e6182e4b1146354498cd1964b83144d9623ac4e8c316a3544986185d16a2dca117633c9f0488c32846a8eb16e334698dd35c314678668dd2a4284618b12f4ad)
cert_27_65)

set_option maxHeartbeats 8000000 in
private theorem cert_27_67 : ClosedState 26 238 (0x200000000000000000000004000000, 0x800000000000000000000005f8c2c231000001000000000000000) :=
(br 97
(k 6 19 0x36c568578a11b210c6791e06e95a688d916e2642b88914233c608b51dc3345f0771a4214668d91723582946e8850d62342b9a23645b89d19e408688cf09d1b62843a8cd19e344bf27c33c83)
(k 8 23 0x6088710a2e45a8992f45286b13a26c1462b46e97a36c6997e1a26488f0d11561d45c81f4459b61a23f8992b46e84c8831a63248706f1562346987110e2fc4192a0921ba458d30ea2041a236ca31a620c952944e95e19a344970db1a626c569120c12fc4087119a2e44d85f8be20c3b87b10e07f2fc3888d25428c8f33c06897a578344bd19a2fc5f1a63742294617a17a348a317234c528833044794e06e8a51b65e8c916a2e4a315a1723249714e17e2d4528cf23cd90bd11e19a324bf0ea364418dd0fe36c3446e8b519a2fcad0bd19e28c5786f3045393e0559b23046997e0bf294378ab1022344a8971a6334db0ab32436c9f0d91b65a8af1ba5b86e8cd06d97e5e85f88f3441fc418b919a528890dd3642f46888927c17e2e4db2dca1))

set_option maxHeartbeats 8000000 in
private theorem cert_27_68 : ClosedState 26 238 (0x200000000000000000000004000000, 0x800000000000000000000005f8c28231000001000000000000000) :=
(br 98
(k 6 14 0x2bccf1862dc418c10ee46820c95146528810dd19e4885b9920721d44d83f0fe2ac648d92f410230c4195e2ac2e88f1b2334ad)
cert_27_67)

set_option maxHeartbeats 8000000 in
private theorem cert_27_69 : ClosedState 26 238 (0x200000000000000000000004000000, 0x800000000000000000000005f8c28231000000000000000000000) :=
(br 60
(k 7 19 0x17e568d62dc3440d93a1a222c5b89a34c3745f8c20d12145088616e4a8a70d12246785386d1421dc568c31ba2dcc50d11b62846799a0c519206c3d89b0da30cb70bf2b4679b20cd36c6c89d18a34c6185b8ad17e408a319e528334b715a3444a8dd18633c3746794a5c83144699e2b45b8dd1b619e528c3106324c1)
cert_27_68)

set_option maxHeartbeats 8000000 in
private theorem cert_27_70 : ClosedState 26 238 (0x200000000000000000000004000000, 0x800000000000000000000005f8c28230000000000000000000000) :=
(br 84
(k 4 8 0x31434ca51363445e8cf0d119e4f8678db18a2f4a7)
cert_27_69)

set_option maxHeartbeats 8000000 in
private theorem cert_27_71 : ClosedState 26 238 (0x200000000000000000000004000000, 0x800000000000000000000005f8c20230000000000000000000000) :=
(br 99
(k 5 14 0x3446486b1522246d95a2dc1a24d8dd2e45086d8cf1a24784698617a628a7)
cert_27_70)

set_option maxHeartbeats 8000000 in
private theorem cert_27_72 : ClosedState 26 238 (0x200000000000000000000004000000, 0x800000000000000000000005f8c20030000000000000000000000) :=
(br 93
(k 5 10 0x294628a70f2334a30a518a3646689717e568a90c919e5b8dd)
cert_27_71)

set_option maxHeartbeats 8000000 in
private theorem cert_27_73 : ClosedState 26 238 (0x200000000000000000000004000000, 0x800000000000000000000005f8c00030000000000000000000000) :=
(br 101
(k 7 24 0x4f8591162ec408710fa21c6089919e3243744f97a17a29c6c8c9234264538730d2364648b725427c5e8d3176568c70bd18e2ec648ad2e433c970b71b2324569520dd2f4348cd13e2a46094219e2f4418a912219c648a115a2e4668c72d433c4f85710e25c5498615a30c5c8b515231c3e8a118229c89)
cert_27_72)

set_option maxHeartbeats 8000000 in
private theorem cert_27_74 : ClosedState 26 238 (0x200000000000000000000004000000, 0x800000000000000000000005f8c00020000000000000000000000) :=
(br 88
(k 7 23 0x16a30c5c8951766584e8ad1862046d86997a18636cb50f619e2b46c8d322c4d8a51925f8cd0274cf32c5c8a51922b4668db23c3644089516a4b8a909718636c5e88737412a658bf16a2ec548dd14636c9f0dd11223c5c8d314a3342a49f1b61965e94e0d31b630cbf13e2e4468d91ba17e5a94219e2f4648cd1ba628478bd18636c5d8c519233cc7)
cert_27_73)

set_option maxHeartbeats 8000000 in
private theorem cert_27_75 : ClosedState 26 238 (0x200000000000000000000004000000, 0x800000000000000000000005f8c00000000000000000000000000) :=
(br 89
(k 7 18 0x6c8d11ba518c11961465e8528c518232c4b8fe09717e6e92a19612a314bd112294a70a318212a6589716a2246490e1822942f49915229cdb0d91621fc6d8609a21966e86e8811b236ca727c3346c8c91a62a4528364cd192628628cb254608db0c917e3749f2dc2f44e8470ce32c4b8cd16a3444686d8dd27c528b7152364a106599a374688c11b628432c5f8571a22c49d0b72942246d8b12645481b26696e629861a2374c7)
cert_27_74)

set_option maxHeartbeats 8000000 in
private theorem cert_27_76 : ClosedState 26 238 (0x200000000000000000000004000000, 0x800000000000000000000005f8800000000000000000000000000) :=
(br 106
(k 8 29 0x132578b71520de2dc9b13a1743142443789b2bc3a87d1322a4638f21922644d8dd1ec2dc688629ba4a8831b21b22a4688991ba20c5691e18a31c568dd10615a6c8d125c2644e89512e30c41966106324c10bd09d374638d915a23c4d8658c317a3e80f25b93a2f43e897176324b327c30c478b713e20c5e8549223645994216e34c688b318e18e4f9160ea27c3f87b0b330c608a10c32b42a45692234489065976274268dd1922dc548570b722c598c10b315e20c5497a26c344891a6438438bd1521921f8890fe23c378711062445b89f18e558344ad1562f45b8b313e2446e96a0c327c2f4448a110e1345d88f2cc568b51322ac4b99a13e2ec638a911e1bc698b312a31410e6591218a5087b1ba588648b70b71665d8971862845889b10610e668dd0dd136224648831a62c46c95a5284a8b71022443e8c5152224698c1136374418ab0b31123343e8950e64f86e8c52c4a7)
cert_27_75)

set_option maxHeartbeats 8000000 in
private theorem cert_27 : ClosedState 26 238 (0x4000000, 0x80000000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
(k 8 24 0x3248515e32c6c8708ab1ae588648d7162334618e12241b24a8891ae30c658d11c24084986890a204448cb1b23849d0a310635c35c708fa32c5b8cf2643347098212626c608a31b232c6b8c32f437c5b8d11aa1e44c86a90626c6586490e126448648cb1a2384810b11be2dc708d72ac0d51561bc9b2dcd90688df26c5d8cd304182378cd1c25e94216e3044b88313a32c4c8d71be59832c890cb10e27c790d2344678d70cb1764c8d91661a24e8c3294156324af1261be354378fa2f42f49d166384638589ae1aa31c6693236437ca10df16630c6c94a18e6097218627c5b88f0e233c448d10931c23c8b90668b71725794235ca90688b935c1a26b879196264598bd19e304548be172458d51063641ae3788338435c498e12846395a057972558bb19e32c708c10cf264418578cb2242ec7095a3642ec6b8d5172304708d928433ca917a19e6196a16e16e28caf1722ac658ad19e334c5)
(br 112
(k 7 21 0x748b70b71d22eca50e215e2dc648b114e36c7b13230c4e81e42d86d17625cb723ccd0cb15a1763a8b116612c3989b17a23c668a136412e668d9166518578e9156156448678ab1d24b8b116e17a27c588a51561fc678c91b21cc9b1720832ec6795a1764e87496612e519820b91a2578cf1b228c364b30b3284294bb16e5485d8a511e2745c89517a324548d915630c6d96a16e2c4568c516a6e8d7)
(br 108
cert_27_1
(br 111
cert_27_3
(br 107
(k 8 24 0x648c311e22c4d8970fe29c2b4b318a37417c458750752344a8618da3445e8588d12ac4d8dd31c508a51b63342ccb70cb1d21565e8b90cd25c344c714a5789f0cb15a3a434c4c8be30c4d8a119a156458558e91924b8a513e36cb505a8be39c458af1ba3346d8579722542e44088b1ba36c99166126568698b91b66289f28c31c4586512e34c398990d3204738a51661a64a85889928c6e97615e19a458bb18a29434c5d8f21845589714619a2acb51ba418cf)
cert_27_9)))))
(br 116
(br 112
(k 7 19 0xbf18a2cc6e85e8d11c66682ccc119a182498dd2ec17e608cd1a24b8558cd18632c1ce608cd2ec5b8a11fc3345f88111a30c4a89b156284648d51ba518a70d134c6d8234558c53046689312e2643349b13a0e718a6090234c6d8719421b638ca314e578718e718634c6a96215e2dc408a71ba2f4558b11a2354608e30ab39c2b4538b51c63446e9762e4a9)
(br 110
(k 8 27 0xb317e26417e628bd13233c8d1b632c2ac9109325c156468990e515633cb112e1ec8b0528b11fc388bf0cd2347d05e9823143149111a538539ae0d717a5387b0de2b47289312e6c86c8cb0d93ac598972042c45e8cf1b61bc3187b0b32345f85e94e5186b8cb17e314388cf0eb2c422c378991ae2fc628971d6598c926c1a44d8d915a2c4648cb19a3ac729420cb2ac458a510e284668c91723944b8a308519625c668e52cc5687299e4e82fccb1ca2c44d8971b236c7588b0bf29c508d714617e32c7297a4f819a758a5162658931ca2e424c6912e2845e8991ae5b83f89914e334658679362fc24c6498a17a4f8b70c92844e8d92bc33c5e86b1b61365388d15a20c5b8cd1b235ca90c1136254568831662fc4b8c916e264364af0bd15e3246b89f17e518cf30c186759aa0993144b89d10e2c4528e50cb2dc758728d92f46a8b915236cb5)
(br 109
(k 8 27 0x3ac1ae0693220c438910bd2fc498ab0c11fc6986b8608c915a758871a63548d0c115a14e22c4991a1fc6990a11a1cc5c8910fe304698d52542fc538d31aa508538b91a6354a30a70fe304698499aa4b85e8eb3646586a8c91962345e8bf1a64e86c8c71c6264b70bb17e29c508cb19e2b45b93e0d92dc6785e86e1162ec550e62fc364971ae1b24289113a304304711aa1824f8a31c652834cc719e294568bd11a2fc5b96218e3045b8b11962f45c8d314a35ca90c12cc0e22cca71061225f8a516e324c5)
(br 108
(k 8 21 0x16e2d47289b1aa344658eb09516a3146a8da1741aa638528d724c6f0698e525c638b91361dc7595a04f0da3ac4c8b935c6588b15a3146a91a18a2d42786f15a2e4518d51a64e86b8c31462ecbd0c316e24c5d8b10c31ae598ad1361863046a8c717616c598910a61c4209421862ec5e8b318a2dc5a94a18e314cb27c2cc2d44c88d1aa31c9f0b726c4989517a2eccd09d15a2c4638cd0cd26c468bd0bd1364f9561ae2645b8b914a394568bd0698912ac758d71722f48d0e515a2f43193612a3944694228c5494e06d0d722c178430ba1f4588b3196274728b51423546988a0fa35c728d524c1ae229720ce2746a99a418e7)
(br 107
(k 8 25 0x2b4488d11261a2558bf0eb2643049b0fe1223047393e1d632c6091a0d515a30cc71a22c4a10cf1a23e8658d5192344488c10c1284950c70e22ac618c90fa0be2847f17e15a378498ab18e4a85899e32c850c716633c7389312a3546494618239c5988d0fa1fc4f89914633c7589b1965382b46499e35434c9315639c24c9f1325783ac689122c42f8c70d11fc578a313e5a8758b52dc224498d316a4182b4c70ba2cc678bf2e420c284eb1962aca50ad38c39c4f8cf16230c3f85514a20cbd)
(br 92
(k 8 22 0x166738c918a12a1b42989d0c916a21c7199a1962f98e1362645289d14239c648d32dc2ec5b8c708e394498a525c31ca70e32a429c669d61962a45a8c114a324698bb14e3e8698c918e568658a71a61ac458758cd12e22c4e8c912a4d8759061765999e14e304758cb15225cab0cf1a632c33c911d61264b8c51ce58863897176204528c11562b47387399e5f8628c7162324a30b118a2d4548e50b11562fc9707388b34ca7142324598e3354394398e318a3245386695217e4e8a31ce354bd)
(br 90
(k 8 26 0xcb15a6383344c98e5982b44c98e324e30e31664a81924598e34c9d0b319c334658b31fc31c698991ec1121ac498cd1a66390e1666886388b1a21c64a869132174b704a9961ac4187b11218e648d11c658838caf196314599861261ac32c3f8c1186274b31623449706f15a30c314718fe1923e8af0af114e507d1a22542287315a19232c9d0e738c2e9761062dc4d8970fa2c438c8d0ba548394b316e2ec618b118e4f839cb31ca20c3987b1122742e8c10e51ce71831c5f13e58942196334628d13ac304618af13e3347597a15e38c628d113e2c4758c31a6518668e31ca3047583f8cd2845989f294122498af0af26c18e498fa3ac4486687f13e508b10af2f4d5)
(br 89
(k 8 22 0x6484688b0b632c5086931c6282fc728c72443d8d1142234678648cf26c7199a1ca19626c5699a22c638a11024e84e8569422fc4987b09d314e70e7192334bb0418810de21c9f18e2c46488b18619a4e98219e2847394e1a22344c8b118629c628b719232c639d619232c668c113629c758c31a24b86689b1d63944e8c118a18e33cb10d127c17e33c852947194619a1a448897186192658669d619a508758a32943aca717638c950c713630c4b89d1ce334d5)
cert_27_18))))))))
(br 115
(br 113
(k 8 27 0x23cc72b4658699560ad2d4649221a63f8568cb21434c49889156214598ad106518638d30cb234a90d316a508a505696a2f47d0d327431c6996e18a32c5093e30c6b8314c71a65d85494e36c192699722c4708658c710230c4388b1261e42944c96a324294658b9244548b10cb1f4384bd0a910e2e47095a17e324698c72842d4458870fe264698408711f4a30518fa1fc5c89314208c4e94e60815a5a8e131c538ab17234c5b8608b72ec4f8d71b6578dd)
(br 107
(k 7 22 0x688cd19e36c628830ab14e2ec5791216a408658832143ac408831a627c990eb19a50836cb519a518a50eb2fc70813e4198a204688d309f142448eb0d310220ca7146608dd09319e56875893176204b10d31322844187d0d316a1ec678d514e5d8db0bb2c46e97a1aa3445086b13e1a24b89b12629c518cf0d32b4588dd2cc1cc628cf16636cc3)
(br 112
(k 8 25 0x2d42cc9113630c37c9d09b1661e86f8b525c37caf0578bb17e1f4e51be518358532941a233c6287e1542ec8914a2744b8c32143946f84292e2cc830e51be324810e517e3245194e1be26c488b31461ca538630ee1be4e86592e2d4ad0c5192344bd1aa17e32c648d52dc16e728df1865083d8a71761dc394528f22243146a8b51141dc448b516424c618a31964080713e1765b8911a21ca37c689423f84f8728de196328910912242449d10a2b45e9820492b45f8a1126354658bd0e529c68956182244428b51422745e8d11aa37c6796217632c648ad0a3214192599221aa5384f8bb2f429cb115618257864942548dd)
(br 110
(k 8 23 0x658c9244598668b717e4c88d0d11b6508df0cb16a37cb10a71421dc5888b18e324518df30429c6d872932324468df2b42b45a8ab17e1ca6d8990a61fc668c11964286f8cd20c2dc7287918224c558831b61ca4c8cb1be29481037c812cc5b8631421cc468cd1821ca1c45a8c12645188314a182538668c12b49d0df35416a2944088712220c3f8b113a728df19a354608599265c8648d11822c44688319a1622cca71be354324a50b32e4a90c716a2c4458b71721922aca9099192608324c71ca488d51a25e8638c117a32c6d89914a2fc669861222d4668ab1821fc6189313a20c4f89b1aa2e4324a90db29caf)
(br 106
(k 8 24 0x37ca70a72cc648790a72c4344598fa1b6324498bb07e37c8d0b9192244628d10c51a24591e0d11b62eca7172314648cb1a6528538d318a2cc9d0970be192478cb0c11fc588df0b314e3149d2a43141e44e966324314649524f8758df1721be598c92843044e85918a23c688b70fe244448b91520fe4f8db1a65e8698c10c12e4528b11d62846893213e2044c8b3142324688cb2fc37c698cb18a3ac548264c11be2a49f0df2c4ab0628bd3ac558c91a613a34cb31724d85e8c91d62ec4f88913a2645099a0c53ac498a70eb17a548758d32745f8cd1b6568548d308e20c668871a218a3248f17e1524c86295626c4f85488b2b4af0b119a2f44089f196344cf)
(br 91
(k 8 27 0xe51d62d43e8758b5204394850a71a24684f8c916441831c688a73245e86496a20c891be34c6d829cc917e394758db2841a24293211232c26872922234418db1be5886d8911ca2c46f8bf19626c7597213634c4c8830f63accd0669622846f87f1a631c758db1a24b85e8659723346993a1d62e4728b1106608728cb17e1d44c8c711236cab0689922e4728729323047589d1b620c4695e1361c4508771b613a58881182618274bd16231c6184c9961ac32c698db1ca538eb2ec1d66d8cb1a234c5794a16231c4e86691230c6987288d116274b31323043944787f19a5c8334c11a6394a717637c93)
(br 89
(k 8 22 0x37c379961be122658c51a220c8d13a1923443d85328c0911b62f88b25c758d11742a4274468b932c3d8df18a3a834c2692e2a4298d113a314394cf0eb1a26d9320b532c234a30d11b62e4728ba146678478fa34831c659be1be3e89d2c40da698659d61d63e824441855314328eb11a28c5c8cf1a66f83e89d192344679621be324c72040de274a31be2c49b0e50c70ea16ca90c72343948b09316231c679be1ca698488db28c34c638638761444c936568344698db11e1d45d8e5172518b10679464d86f94e1464e8728df2b4bd0cb1be2743146f8db1a24b88127c146688c915a2ec37cdb2fc34c638a91be1bc758bb1b613a2ec830df29c4f8688c92c417a698c92e4a105888f12631cdf11a18a568cf0e51d63145687527437c9b0eb2843946f97e2f4c3)
cert_27_29)))))))
(br 114
(br 117
(k 0 0 0x0)
(br 112
(k 8 25 0x274c31b618227c3286f1222941262495637cd70b53440c31a2428d9124ad19a1ae3444789f15a3646a8c919a2d427c5b26436c518ad1a2334649420d915a1dc66986304c504e87b1323344f98637c9b0ab05e17c418ad1b63346089b1ae548304d719a36c628b52c435ca705c9863145a8a11be324bd06f95a35c5c8a10d720c518a70d72a46289b0df2ac6c95e0a31be3044489f24c2b46f8c51822648517a1ae5285695e18a538518ad1821dc5e8df16a5897618a304304971aa26c26c950c11be5585d8a327c5a8648892443145d9621726197e0b92bc5e8b112a1e4354488691be36c5e9421863545a89711e3345092610624ca707d15e36c628cd11e4c8609521360ec5384d1422fc6d9562ecb70588bf304478db1be1fc16a4992e093172608df26c4e8d109325452837c932a4568a7146364b3)
(br 108
(k 8 27 0xd11624b8951261623449b0cf1c631430c4889b0ea658c927419e6586516238c6295618a2ac7193e37438c7b09b0e63146e91e16e32c6291616a1f46b89113e1ec890b71a22743e85f8d726c2fc6496632c850d71ba2c4628b72641825b8c91322c45989f19e35c628dd20c324458b11821ae4c89b18a344a30bf16e16e4f8719565081589316630c5b8450ea1ba2e87193e1363749d1ae548658d11ba38c30cab18227c5094a1862ac458931623045b8b31a217e4e8c52e430c6287f19e2dc4c8b936c2ac4989f0f623c4c8851ae2dc6589d0dd2946d86498a2cca706894a2e46e95a1ae2cc628c90408565f85f9720e61f4538811c65b84788909e374b515a36cbd02d49b1065b8db12e1ac4a88f13e1ec498e31920b92fc719421962dc478e322c5489915a33cd5)
(br 106
(k 8 23 0x16a0e21962fc7d1be344679221e46d8cd07111637c6b8db19a33c6889f2241224f8d116e1fc344af0c722c6f87196a0c92acbf06594e669420b7284558df1762fc448c91a24a85f8bb15e2ac6b8b50db2246f85f94e344970578cd2845588f1122546f8cf1a219a38c2e8df19e4884896a35ca906694e2fc6b8d12c42bc588c116a2844f8e31221f46d8cf19a4c80fc6f9922dc588970810fe25cb51b619636c488b51c6558324ab1765f93a15633c638af15226432c5496a18e2bc3d8ab16e17c5f94237c5889726c0a9034cb0f225c4089f13233c638d109f1262aca116235c5d8db2b411623c4895e17625c4886f1ae224478b124c17c668b117e3246f94216a1fcad03f88f2ac688d72a42c4609365c835c658de1ec36c910d22bc5d85a89919a18c7d05a9c618c4c8a718e2bc588a926c5c8bf2f437c5f8cf0e332c38c8b1321964d8d10d12a417e50972172324bb0af2d4a5)
cert_27_37))))
(br 113
(br 109
(k 6 18 0x6c8d718e11e3643e8911063446a8e1142264ad0b717e2a46b8a32942bc6c8b711a3446a86c94a3849d0bf18e678609622cc558dd)
cert_27_47)
(br 112
cert_27_58
(br 111
(br 109
(k 8 21 0xb717624c6584e8d51d63444f8952c4354498d91d65385b8731222ec668eb284334688c50ee3646a9460920ec5f85719e1c46a8890e62844e8811d659831c629922c4408cf0932cc2cca10bb1863446791a29cad07595a32c2fc5388d274478811a613a508d112a2dc518d92bc19e1e45395a2345b8891023545d8648d919a354a111e3ac28cb10cd1d6598508bb13e3ac478d92bc3546297e1b22bc758b11262045993a52825c348811d6648d912a2cc628a50b32b46889119a28ca90668d5244448b1102284678d316e2a4354a515e3acab)
(br 108
(k 8 22 0x658c716e35c678c513e1ae4986e87117e244328b719e224ab0c319a3146b92a1ae5082c48b28c0c623cdd17e35c648b719e53825c910cb214408930e626c6b8a119e5986588d18e3146e8a114e33c4a8a32e43745589b12a2e46b952152314598d11422dc32c688752ac314358cb1a22acbf0c318a3446e8cf2e43143a89528c2e46794e4e8628cd1922442acb712a29c6b83796613a5497a0bf324558cf1722cc1dc4489f15626c5496e18a1924487b11a33c598d72f48309f1862346789517a2a44e8c913613e25c4789b284498c735412e24c1d8831021dcc511a354314b30409ae5b86b8c92a429c598b72741aa184c528c354659722ac5e94a17a324678bf1461a2458c50b11562fc9d0dd27c23493166166508678bd2a4ad)
(br 95
(k 8 24 0x6882e49518e214658d31922444497a26c26cd50950e62bc2b86f1aa34c758c92746185c8d31aa3ac6186a8eb244648688c71aa3246993a25c254a71365882e4658671ae15c7597a1ac638cd0c728c4e8791861721e4619621722c46887929cab0688d32f46489b1d630c6b96e17a2c4758c90ee5286187318e2e4418a32d430c6886891e31c3449d3142c43586f0eb244418a71a61626287594a1d6558cd2b423c758890cb2c44886b1ae3145a8a314a2b4bb06197a1ae528ad16a334b3)
cert_27_66)))
(br 117
(br 107
(k 8 25 0xdb182224314810fa214698b918e2fc5a8c90cd1b6304648b910e518658b91b64b83042087710632ccf0ae1826d8bf0c91ec4386496e4a83045b9b6364a10c90d92d4324a314e4f86d8538cf2dc639560b717223c538c936c6c87d19a4c85389b13e21c698c918e2e43046987b254628658a318a508cd2c42c44c8833542c4438ab081314ad05b99a354638d916234c468b50c916e3645a8db27c4d9661b22e4568cd0fa29c588cf1b65d82c46c92a36c298c906d8c91b23c9163342c46496618a568b507f2e4a5)
cert_27_76)
(k 0 0 0x0)))))))))

end Case26

namespace Case27
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 27 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 27 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 27 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 27 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 27 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem cert_28_0 : ClosedState 27 238 (0x440000000000000000000008000000, 0x40000000000000000000000000000250000000000000000000000) :=
(br 86
(k 4 12 0x5f1161865288319e264608d91423146a8df)
(k 8 30 0x18e33c6a88d0c91863641d8b92ac2dc66966182364678b90c31e47094a1561cc438b71a23046388d19a1563b87b144384688c319a3248b0b926430c648771a23845c93a1c2344668c90ab2346c95e18632c648b92f433c6c8e115e2cc4695235c186344cb0890ca2345995e1863b85b9b21223345493635c830d719e30c810e119a3446485b9861860e8608d51321f8364b7186438af1ae5386a8cb1323645c8e10cb3045e8c91fc33c5585590e29c688af0d522c3646890635c7d0c10c32dc4c88b08529c6c8578c320c558cf1ae4f82f4c31ae2646a8c937c304658691121fc6789913a37c6484d8b71b2578a91c23346b864916182364a709b2f4a106f95229c6a8ab0679b2384448712842849d0d51be2244e9721725289f19631cbf0559720f2408890ce2144689910618e5f89d1be09f2fc5c8e11a22dc469522f46a8d728c11e5b8b91be2fc678cb0b92acc5))

set_option maxHeartbeats 8000000 in
private theorem cert_28_1 : ClosedState 27 238 (0x440000000000000000000008000000, 0x40000000000000000000000000000210000000000000000000000) :=
(br 90
(k 5 15 0xd72245c95630c750be21c458bf0b91864d85f8cf2843649f0ab29c30cbd)
cert_28_0)

set_option maxHeartbeats 8000000 in
private theorem cert_28_2 : ClosedState 27 238 (0x440000000000000000000008000000, 0x40000000000000000000000000000010000000000000000000000) :=
(br 93
(k 6 14 0x8f16a22c4a9922643e8478ad1321ec148c71864184c9461c22bc648c31a41a46194a2fc384528b517e4f8b3)
cert_28_1)

set_option maxHeartbeats 8000000 in
private theorem cert_28_3 : ClosedState 27 238 (0x401000000000000000000008000000, 0x400000000000000000000000d0000110400000000000000000000) :=
(br 79
(k 5 19 0x4d88910a2a8951761a43e8dd08a25c4885f8bb1ba1ba4089b2d41826997a19e374a916e3346f8b3)
(k 8 30 0x6e8c7102354438d12fc608911922dc3d88911e11628c971963a431c608cb116324d305d8ad3243d8230d623c658c71d2344518bf26c22c33cc916e214a70698dd2b46a8cb1464a82fc731221e4698374991a2468870c126c4a95606f2fc5d8dd18217e4d84894e17e5b86991e1a621c3f8cf1765589528417e3a4558f231c659be19e2fc378c105b97e3042b87b17616e4d895122508e90952ac4b8df1a6598488bf1921f426c8912e1c46a8e91a61926e8324ab1a6374950d51661044487511a2ec6e9424182dc4397e3242fcb30dd10c374638620bb19c4588f20c6a82ec672344b8568911aa2ec6e9423a41aa6493617e6f9520e225c408dd106244548d11be1be5b8a31d25e829c5b87117a34467334374428c915a1fc518678ab21c2248f099176374408cb2546a8970ad1aa28c538bb17e3a49b19a0e63346a89b284b5))

set_option maxHeartbeats 8000000 in
private theorem cert_28_4 : ClosedState 27 238 (0x401000000000000000000008000000, 0x400000000000000000000000d0000110000000000000000000000) :=
(br 82
(k 6 14 0x2d42d4a109512231c608a116a558d119a1d22343f8831360b4558952ec2f4608cd16a37c9f0d51963a43489f2cc548dd)
cert_28_3)

set_option maxHeartbeats 8000000 in
private theorem cert_28_5 : ClosedState 27 238 (0x401000000000000000000008000000, 0x400000000000000000000000d0000010000000000000000000000) :=
(br 92
(k 6 13 0x2fc658a317a354668358e918e2f49b14a0e9124518a719e37c6392e2cc1943a8df14a1544b95619e2fcb50cd1662ac95)
cert_28_4)

set_option maxHeartbeats 8000000 in
private theorem cert_28_6 : ClosedState 27 238 (0x401000000000000000000008000000, 0x40000000000000000000000050000010000000000000000000000) :=
(br 115
(k 0 0 0x0)
cert_28_5)

set_option maxHeartbeats 8000000 in
private theorem cert_28_7 : ClosedState 27 238 (0x400200000000000000000008000000, 0x40000000000000000000000059800810800000000000000000000) :=
(br 109
(k 5 13 0xc515e1d4408b307b19e438629560f627c4c8a923c4d85792e254738c3)
(k 8 27 0x6e90638c2ec608e91ec6785e8a119e1dc7393617627c26cc1186324748fe31c3245492a0bd0f6508c713e3245482ec7d1ba3143a87710627c5286b0bb1923f88118e608e925c1823344d96a1dc4a82b8cf09210c308ad0fe13c4a94a2a42ec6492e31c7191e0c52847391a0a912e334648c51ba508639ce458748608cd27c678c70c116a4d82f4ad1d24b8284ad0f63f8668410ad1d233c670bd1f4288a923c4a8e32242847389f1123746393217a19e7385e8e71124d8e30cf13e6087391a314304b51323a4a306298231c738158c7264478cf14a5984f8e916a22c598e317628c3485a8e71c64882d42b18e27c569321ce2d4748c71e439c749361d25099604b9422646289f3045984185519e2cc5494a18a468648fe31c4a8659d20b31821599a0a33045288d13e1824d8c512a5a874986374870c10fa176294748a326446895122374508c92ac18a748cb1ba28c5e8e719238caf))

set_option maxHeartbeats 8000000 in
private theorem cert_28_8 : ClosedState 27 238 (0x400200000000000000000008000000, 0x40000000000000000000000059800010800000000000000000000) :=
(br 95
(k 5 13 0x7911a264548810c525c638a316637428c6595e36c2d49b)
cert_28_7)

set_option maxHeartbeats 8000000 in
private theorem cert_28_9 : ClosedState 27 238 (0x400200000000000000000008000000, 0x40000000000000000000000059800010000000000000000000000) :=
(br 83
(k 5 15 0x748ad1c60fe26c4c87d0b66082d4a123c30c890cf11a244418bf1d24b8304e728c638af19a182598db)
cert_28_8)

set_option maxHeartbeats 8000000 in
private theorem cert_28_10 : ClosedState 27 238 (0x400000000000000000000008000000, 0x40000000000000000000000059a40010000000000000000000000) :=
(br 99
(k 7 23 0x438b72b4599ce33c6a8c31a22ec4c8e90d11d230c4d860946264678bb2ac39c8d0e91ce38c678a511223c5587193630cb50c3254182739ba0a512a28ccb2e4538688e3106354748689963743a46e9321ce304a51721aa4695e09d1ce2e4748d516a6588109d0da55873068932354559162ec5989b0e71725197e0d12bc738a31c62e4748bb19e54810e718c339c6e8619462d44b89517232cbd)
(k 8 21 0xb738cc918a3745686e9760be2b45d86916a314719463a41cccf0569921ce518ab1d243816e20ca117a214c90da2d46893609914e6e8d110626c374a30d11ba5e8e32bc26c678b51922f42eca716e2b49f04e8ad1762d4e71362bc6899612e156748a310627c5b8c519638cb30a110a1a4748e316611a4b8d136c39c678e31b619e468dd1d25c82843887d1362343b90e1e44486f16a3145c8dd19e39c688db35436c738d11962b47189b0a1136314468cb1ce5d85088f18a32c6895e09716a678d11b62bc9f294c1))

set_option maxHeartbeats 8000000 in
private theorem cert_28_11 : ClosedState 27 238 (0x400000000000000000000008000000, 0x40000000000000000000000059a00010000000000000000000000) :=
(br 102
(k 8 26 0xdb0e6324489661b65e8771a221c1ec358db1822dc6895e1924a86d8304b717236cbd0ee12e2dc598db1722546895e2a4488c726c1823a4bd0951a25790610a2042ccbd10e1aa2dcdb0b930436c3287320c8f06496e7384d8b31d2244bb07117636c488bd1ce26c4798617239c398c90fa20c448bd12a08d2143288712a598608aa17a478598970f62546d8d10e65b8a918616e2cc9127c3547489b1761d26094a0649825d8b30ce21c548951aa08d3a4648bb12e1643a4a91b626c4a8852bc7381843988911e6a98615e3042088f12e1845e89b11230c21873294a1030ca116e2282e8971ce1dc3985621c488d118e2e41cc638c326c3049f29c1a25785290a0a53a4548bb284648b913e2dcbf0a917e0be294639762e4739320d51d236c672d40af0d62945490236cb3176284488991ce628e3)
cert_28_10)

set_option maxHeartbeats 8000000 in
private theorem cert_28_12 : ClosedState 27 238 (0x400000000000000000000008000000, 0x40000000000000000000000059800010000000000000000000000) :=
(br 105
cert_28_9
cert_28_11)

set_option maxHeartbeats 8000000 in
private theorem cert_28_13 : ClosedState 27 238 (0x400000000000000000000008000000, 0x40000000000000000000000059000010000000000000000000000) :=
(br 107
(k 6 17 0x408bd196448bb1563242b48f08f1564b8c534c668658e91462ecb317233c6e8748ab1a21bc1665c8ab15a468dd1a6334c7)
cert_28_12)

set_option maxHeartbeats 8000000 in
private theorem cert_28_14 : ClosedState 27 238 (0x104000000000000000000008000000, 0x40000000000000000000000410000010000000000000000000000) :=
(br 90
(k 5 14 0x27c488a512e22c4e8e50e52cc2cca30cb16627ca715a2e46a8db)
(k 8 26 0xcb18a2f4af1822fc32ca50991822945f90e17e2bc9305092636c6488f08d2747289914a59832c4987119e468a11922f43e88917e5b86d8eb14a2f4970609662f4628eb17e33cb90c91721843e8cf1122fc3245f96e5183acbd0eb1b633ca507624c3d88d1325485f8450bf2bc2fc990eb2dc4382f1722cc2f4c119e538539ae18232cd90b319232c5f8608911723646591a1b24c85f8c129c5b81c86b16e264a90a51964e8d72ac2e4548990b7116328458a71dc152758d92f46484c8db0fe29c458d914c6b8538a91ec3946c9124183ac9313a29c3d8cf1ca28425cbd04b97a334650b31ca2f4c109d182448d71b24084e8e50e636c758b70292bc458628fe11632cbd0bd25c6c8d70b717e518598bf16e538728a710236c6b88b2ac9f0cd13a1fc558c114e3946c8c91ae56825cd91461c42946290a184364759122443645e90233c4c8ad0b33045b8c930c3acd5))

set_option maxHeartbeats 8000000 in
private theorem cert_28_15 : ClosedState 27 238 (0x100000000000000000000008000000, 0x40000000000000000000000617a005d1f00006000000000000000) :=
(br 79
(k 6 17 0x13a598931ce33c5d8688e719e6088b05d8bf3346595604693620c6599a578689ca30c7182cc4c8e7334418e30e3394658c30da22c32caf0af2442747291e628196558af314448711822ec718c331c26c478931ca38cad)
(k 8 19 0x438d10bf2644789b13a39c39c728cd1a233c4d95a0c73144886691a26c7184284d9962cc458e31224e8d12ac2ac618d125c0c515a1591610c4e85b19619630c6282ccc91aa33c6291a20c5f9ca3343242c8cd13238cab07199a3949b2bc192598344bf1925586391a30c24ccf0771661b4718c32bcc10c71a219a3044d88911a1cc4289d2ac4b820c618c131caf0c31a247824ccd12e3444c8c32cc2746a8ab38c3344b8c333c186264af1a2729020cf3342ac5f8c53942bc458c61561ca598ad0bc2746791e0ca21c6799638c15a729860d51c632ccd39c1a24e92e1a222c4b8c319e234579823247f0c91ce19a3949918610a31c4b8e724c324d51221d415e394991864084d86f18e38c268d11865686889911219a568e52acbb))

set_option maxHeartbeats 8000000 in
private theorem cert_28_16 : ClosedState 27 238 (0x100000000000000000000008000000, 0x40000000000000000000000617a005d1f00002000000000000000) :=
(br 62
(k 6 11 0xaf17e568c515623438ccd0ad0bf38ce505798a15a468718e26382bccf18e19a7393e10227c324e518e39cbb)
cert_28_15)

set_option maxHeartbeats 8000000 in
private theorem cert_28_17 : ClosedState 27 238 (0x100000000000000000000008000000, 0x40000000000000000000000617a005d1f00000000000000000000) :=
(br 61
(k 6 16 0x738c91a20fe3944c8c919e224418668e526c4b8e72bc5683249b1c631cc107299a3142bcc119219a6a8870c520c7184e9ce598378c71ca18c738c92ec2ec6788f10231c718d51362ccc3)
cert_28_16)

set_option maxHeartbeats 8000000 in
private theorem cert_28_18 : ClosedState 27 238 (0x100000000000000000000008000000, 0x40000000000000000000000417a005d1f00000000000000000000) :=
(br 117
(k 7 16 0xc50c72b4590578ae228579021823682fc851ac3446392632c2145788d11e22c6593a33c2bcbb0234b315a2ec5f99a33c458c319631c9f0af1a21a4608cf0ee32c6489906795e32c8d12e3f8578cf18e354344851f43446785797627c7b)
cert_28_17)

set_option maxHeartbeats 8000000 in
private theorem cert_28_19 : ClosedState 27 238 (0x100000000000000000000008000000, 0x40000000000000000000000417a001d1f00000000000000000000) :=
(br 94
(k 6 15 0x3146893a5f88b0388e517e2249b0cf17e20c9d11e38caf01c88b1aa314af24c3946287595e1fc9f0bf0fe344970758ee3946a8ad0cd19e3546892e39cbb09f11e20cc30e51d625c448c91862eccb)
cert_28_18)

set_option maxHeartbeats 8000000 in
private theorem cert_28_20 : ClosedState 27 238 (0x100000000000000000000008000000, 0x40000000000000000000000417a001d0f00000000000000000000) :=
(br 84
(k 7 18 0x6788b1a220c6286d0f613622c4388f106314af1260931326692e3547381d44e8971ce658bf1123446a9560d119e7298607d0e22646a8bd394e30408992ac4988f1aa0fa2645691a17e398c319e6385e87511223c4389311a2b4688c31aa2ac628c73ac2bcbb)
cert_28_19)

set_option maxHeartbeats 8000000 in
private theorem cert_28_21 : ClosedState 27 238 (0x100000000000000000000008000000, 0x40000000000000000000000417a001d0e00000000000000000000) :=
(br 80
(k 7 20 0x3888b0638cd2fc5488b24c2685f10619a478c90cf2f419e5f87510639c7185f8fe2f4c10cf0c926c718830d51ecaf0931ca31c548e31925d831cad17617e6084d0fe1c4578831ce38c1ca6697a4f8324ad17e2f433cd530c2a45e89b1863243a85e93a33c4399613e33c608bd1261aa3f86a8c72a42bcbb3ac0de14ccd1ce19e39c5f8cd354718c10cf274b3)
cert_28_20)

set_option maxHeartbeats 8000000 in
private theorem cert_28_22 : ClosedState 27 238 (0x100000000000000000000008000000, 0x40000000000000000000000417a001d0600000000000000000000) :=
(br 83
(k 7 18 0x324568a111a20c688cb0e6244479ca17a2bc508e50bb1f45f98217e678354af19e30c4b8ad0ea1923487d0932fc2bc3d8930d22fc8d1966386386919639c688638e7304ab0c118633c739660e5344658cf18e2449f05e8c71322a86a8bb1f4618831a22fc608691562cceb)
cert_28_21)

set_option maxHeartbeats 8000000 in
private theorem cert_28_23 : ClosedState 27 238 (0x100000000000000000000008000000, 0x40000000000000000000000417a001d0400000000000000000000) :=
(br 81
(k 7 17 0x5e84d13e2fc3e84d88b182324eb04488b13e21ccf16639c8d0e70e733c3c8c30fa3ac429421022cc6086517e39c7195e2441d4728739822fc6198e1a239c638c915e4e8648c32ac3944d8c915e2cc618eb18e244c50c50e33944b8bb1a2548d5)
cert_28_22)

set_option maxHeartbeats 8000000 in
private theorem cert_28_24 : ClosedState 27 238 (0x100000000000000000000008000000, 0x40000000000000000000000417a001d0000000000000000000000) :=
(br 82
(k 7 22 0x9d0ce1b4408cf17a0be234628873446a86793e2b471822ccb19e2343f87919a2643e8d11aa2b432c6697a1862fc9f39418a344bf17a22c718689461a2558c330430c718688bd116354e529c17e688c339c39455891152334bb06897e2b4438751121a24e88f1261a2224a70cf28c6a87b18a2eceb04798a344344e51aa126758679861d6538194cd1864f8e30bf28c3acbb2cc08b1763b88f17a678631ce29c618d51c62cc334598c332ca1)
cert_28_23)

set_option maxHeartbeats 8000000 in
private theorem cert_28_25 : ClosedState 27 238 (0x100000000000000000000008000000, 0x40000000000000000000000417a00190000000000000000000000) :=
(br 90
(k 7 22 0x1ce1ce528731d619a32c2d885142274348e3132324628e72cc334bb0eb19a4b8394b31d64f8c10cd2b414a21ce512e2cc4f98618a354a30931963144c86584511e1d4870c115a4683788d15a398c30693ac4f8cd31c24c5d8bd1962447589f0cb31c354598bd13e38ca10d528ca7)
cert_28_24)

set_option maxHeartbeats 8000000 in
private theorem cert_28_26 : ClosedState 27 238 (0x80000000000000000000008000000, 0x40000000000000000000000534c03c90f00000000000000000000) :=
(br 86
(k 6 13 0x4b8eb18e1324386391a1bc6781a658638d319e4d86984d8af10e2d44488331c658c506988931c8b1526486f8a91ca2bc6483b88d3acdb)
(k 8 21 0xc932c4d8658c51a23b87f0931163147b0c921c136334649964c8334cb25c4f8d306786698a3446999637c729722041d6344b51721be34c728c719e344910cb3244e8550df204122658df25c17c9f05c9964a9660eb132498891a239418a2f8c92cc4386493e0eb19a6591634c32cc72a41a62244f8c719e658e506f92a1a63f85312e2349902ccb519a27c638e532c690c5132548751d65d834c6289b37caf05c9960fa2e45f0b91920fa2f8750bc13a598b915e1a24c8751921f42bc7f11c4682e4649663b86f8e527c5d9b60c719a19a6886f85f12227c6987f2a4628699321a227c8932c1ca27c4c8cf32c3444a8be3149b1b65580d2658df0cb1a24b966254668264cb1be36cab0d126c3ac729761be5783accb1b62145487297625c5782345f2cc4097232483))

set_option maxHeartbeats 8000000 in
private theorem cert_28_27 : ClosedState 27 238 (0x80000000000000000000008000000, 0x40000000000000000000000534c03890f00000000000000000000) :=
(br 94
(k 5 9 0xc719e36c1923a8c519e36c9b0de15a21c638bb1526f89f)
cert_28_26)

set_option maxHeartbeats 8000000 in
private theorem cert_28_28 : ClosedState 27 238 (0x80000000000000000000008000000, 0x40000000000000000000000534c03090f00000000000000000000) :=
(br 95
(k 6 13 0x1d631c678c90cb27c558394df19631ca910234433c648db1a25c86886596a2e45d89f1924c82e4df2bc32c6489319e2acad)
cert_28_27)

set_option maxHeartbeats 8000000 in
private theorem cert_28_29 : ClosedState 27 238 (0x80000000000000000000008000000, 0x40000000000000000000000534c03090e00000000000000000000) :=
(br 80
(k 5 13 0x1be314438cf13e17a4d8569062ac37ca90bd36c37cb30ad2fc2b4c9)
cert_28_28)

set_option maxHeartbeats 8000000 in
private theorem cert_28_30 : ClosedState 27 238 (0x80000000000000000000008000000, 0x40000000000000000000000534c01090e00000000000000000000) :=
(br 97
(k 6 13 0x314df15a15222c6d8eb32c36c728bb26c2b432c4b8db3145d8eb1dc394438db12a3ac508cf2cc26c2e89519e2ec6d8812e43a86782eca11722043f8d315a6f97a18a2044c8a11d65f8568cb0ca2e4c9)
cert_28_29)

set_option maxHeartbeats 8000000 in
private theorem cert_28_31 : ClosedState 27 238 (0x80000000000000000000008000000, 0x40000000000000000000000534c01090c00000000000000000000) :=
(br 81
(k 8 21 0x388389d62741d6408a107f1dcdb0639b6488832f44485685e8bf33c658891d630cc90c910624c658db25c224728eb13a36cb30cf2641dc418931963946d8bf166224a909d19e3943e88319614c3acbf0bf2a46d87589d0fa5e9a21d637c5086786734c22c5e9922b46d96a0eb1865e89910632c548c91662fc6f9720cb22c3a8b90b92f45993e16a36c509561ca0c4758cf1962d4bb0c91be34c3d8ab19e15a4d8db0649a2234b313a1b634c5997227c37c638d320caf)
cert_28_30)

set_option maxHeartbeats 8000000 in
private theorem cert_28_32 : ClosedState 27 238 (0x80000000000000000000008000000, 0x40000000000000000000000534c01090400000000000000000000) :=
(br 83
(k 7 17 0xcf15a17a6d8698a30ca1cc5c99219222c408eb0ba214679661a6688669961961d4568cf1022f4c30649962bc5e8ad1be36c2cc39922204759ca07537c6585f0fa2b4648cf1025f82546f86919e658c31d62fc458b31b6558668c91722f49f0cb1ca28cbb06f9762cc5f8c319233ca1)
cert_28_31)

set_option maxHeartbeats 8000000 in
private theorem cert_28_33 : ClosedState 27 238 (0x80000000000000000000008000000, 0x40000000000000000000000534c01090000000000000000000000) :=
(br 82
(k 7 19 0x4c8bb32c638db13633c758264678af106518699962542f89b10a6886f8cf0f219e3449d1b634cb90eb1721f46794e17e33c146758891222a4df1a25e86f8eb15e31c488931862643f8ab19e344c506f9723142fc8117a4f84588512224c758890911d6394d319e264578bf14e32cad0bb15a2ac628eb11630c5f86f89936c4f8a710a508488bf1d619c5c8639763443f86f8d327c26cab1ca36cb5)
cert_28_32)

set_option maxHeartbeats 8000000 in
private theorem cert_28_34 : ClosedState 27 238 (0x80000000000000000000008000000, 0x40000000000000000000000534c01010000000000000000000000) :=
(br 91
(k 8 25 0x2545c8648d12cc2e4648d113e6587f06599211c344b322c3943689d16a18c3f87d1be34c669260be31c728931921f48305e9a2164728b30c70fc3e89d0de1722f8df1964d8648df19a19a4989b1963944094e0c91d42c8b33ac2344e8851ca1c4408750c929c31c9b1d62d43e9460be2d47589d1964c8698eb17a5d87285f16637c5d85112e31c759b618e1d46488d106274af07510220c4c8af1462ec7586693636c599561963243a89910236c3244097a5686f89719a224758c918e2ec599861b61c4648b30b32443e8990da204558d12fc1a65e86996a264598a7102274728db0d32b45f8ab1863aca1)
cert_28_33)

set_option maxHeartbeats 8000000 in
private theorem cert_28_35 : ClosedState 27 238 (0x40000000000000000000008000000, 0x400000000000000000000007b9414f50100004000000000000000) :=
(br 63
(k 7 17 0xab0ab3346799619a478a50d12bc334578dd1dc2745b8264c316e658dd20c19e658651024d833cdd13e1c44a88918230c3c8334cb0c313a6889f1824185d1362bc5296613a1666689b1026d828cc113a2946686f0d12bcd7)
(k 8 21 0x264678d713a0cf2cc2dcaf18e46830ccb0b70ea2746d86587b10e36c4d966104a91ae558498db0d71a2468ab2b40499a25996e2b45788b15631c6b9ba11a13a33ccb13630c5582a4b7196598ca18633c528d70618563446d067856558c71223c86188f18e2946d8af1ae1b66e830ccb2aca70c31a21a26b8dd22416636cb718633c35cad08d186558598d726c234478731b62ac4394a1ba35ca70931122640109304c30c6b98e6086185b89d11e31c4499611a264db06588d132669820d11861dccb1cc16e618cd1b62a45390e1a2528618b718e3049b0ab12226c6389d1a230cd70479962cc6b8c72bc24c3b8af15635cdd20c344678548d123c2ac6e8ee1ba4189b0609ba598618ab15a6b85b94e51830c538db1ae334850db2bc8104793226c678ab0af19e374558ad35c35c668dd1b631ca70d11222ac668a52cc9f))

set_option maxHeartbeats 8000000 in
private theorem cert_28_36 : ClosedState 27 238 (0x40000000000000000000008000000, 0x400000000000000000000007b9414f50100000000000000000000) :=
(br 62
(k 4 9 0x518334db2b46b8264538751026e8d119e294c1)
cert_28_35)

set_option maxHeartbeats 8000000 in
private theorem cert_28_37 : ClosedState 27 238 (0x40000000000000000000008000000, 0x400000000000000000000007b1414f50100000000000000000000) :=
(br 111
(k 5 11 0x1ae548d10d12bc4c8678d730c6d86b95a186408688cb22433ca5)
cert_28_36)

set_option maxHeartbeats 8000000 in
private theorem cert_28_38 : ClosedState 27 238 (0x40000000000000000000008000000, 0x40000000000000000000000791414f50100000000000000000000) :=
(br 113
(k 5 16 0x548ad14e26c6188b11e24c4f8b32ac6b8c70890ca27c5b87d1b631c6b8ad20c608dd)
cert_28_37)

set_option maxHeartbeats 8000000 in
private theorem cert_28_39 : ClosedState 27 238 (0x40000000000000000000008000000, 0x40000000000000000000000791414d50100000000000000000000) :=
(br 93
(k 5 17 0x689ae2bc438a716632c4085d0ea1f44a86511a11a4d86589909929c598890e2528dd)
cert_28_38)

set_option maxHeartbeats 8000000 in
private theorem cert_28_40 : ClosedState 27 238 (0x40000000000000000000008000000, 0x40000000000000000000000791414950100000000000000000000) :=
(br 94
(k 6 16 0x1ae3788d1c61ae29c4d8cb14a2b47198215232c890b31964886e9020c135c719860b33746685499638c618ca085146618b70fa2346b8618da31c488f219638c6b93a1862b45d8b316e294df)
cert_28_39)

set_option maxHeartbeats 8000000 in
private theorem cert_28_41 : ClosedState 27 238 (0x40000000000000000000008000000, 0x40000000000000000000000791414950000000000000000000000) :=
(br 80
(k 7 20 0xdb2f4a315638cdd1321c62acd706d97a3044c8df26c35c558b71ba63835cab1261a4438891362646e99a1c62f46f93e0db3044c86093622c6e84d8db2f46f8668691122645688d1be6594a0a932c6e86d93237c5b89b1461b65395e09b2946e99e1ae1ec318c114631c4f89315611c4188d19e19e658a717a2dc35c71936374bb)
cert_28_40)

set_option maxHeartbeats 8000000 in
private theorem cert_28_42 : ClosedState 27 238 (0x40000000000000000000008000000, 0x40000000000000000000000791410950000000000000000000000) :=
(br 98
(k 6 19 0x7185585d0ea344718591761c65193630c13a33c548a30ea264378df26c3488f1e42dc7184c88130c6f88f1a24187d15e37430c508a911e33c6e92219636c578dd2f431c5586911e33c608679321e46e8cd17a3448d)
cert_28_41)

set_option maxHeartbeats 8000000 in
private theorem cert_28_43 : ClosedState 27 238 (0x40000000000000000000008000000, 0x40000000000000000000000791410910000000000000000000000) :=
(br 90
(k 7 20 0x489261ae3188b17630c6286890620418237cc319e4c830c8b0be2ec6896609911e658931663449b13e0cf1a26594a044986499c637413e6b8df13a194408c51ba38ca10689961dc5d8dd14238ca70e318629c5989309121c3e8dd13e5e8db)
cert_28_42)

set_option maxHeartbeats 8000000 in
private theorem cert_28_44 : ClosedState 27 238 (0x40000000000000000000008000000, 0x40000000000000000000000791410110000000000000000000000) :=
(br 95
(k 7 18 0x81142244528c71ae13627c668c51062cc538e318e35c2ccb53041dca908517a2dc7198619e2f44987118238c6186189d09a2dc328cf24409c4e84d0be194609126585e87109a2dc478891561cc3e8d714a314df04489130c3e88114235c498c51ba578718a71be1943887d18a374bb)
cert_28_43)

set_option maxHeartbeats 8000000 in
private theorem cert_28_45 : ClosedState 27 238 (0x40000000000000000000008000000, 0x40000000000000000000000791410010000000000000000000000) :=
(br 92
(k 7 20 0x5b1b62f43586d96626c628d106e93a23c4a87193e24c518c31a21d438c5e93618a5582acdd19a5f96e1ba35c618ab0ea2045f8e30bf1c64d9820cd344628e31ae36c6186513e1ae57932068946304368db0db1ae5490a1ba5e94a17e26c688ab186374bb0528ab38c2ec5598623c628990ab2cc2d8dd1a26f8b5)
cert_28_44)

set_option maxHeartbeats 8000000 in
private theorem cert_28_46 : ClosedState 27 238 (0x40000000000000000000008000000, 0x40000000000000000000000791410000000000000000000000000) :=
(br 88
(k 0 0 0x0)
cert_28_45)

set_option maxHeartbeats 8000000 in
private theorem cert_28_47 : ClosedState 27 238 (0x40000000000000000000008000000, 0x40000000000000000000000791400000000000000000000000000) :=
(br 100
(k 8 21 0xdf17e2744386f93e374374608cb17e2cc439460cb10a2f85c8ea334af0c11ba2fc7d0cb18e33c5f94238c32c608b92ac32c6f8d119e1c63746f9422fc4e8b319a54838cc11960c332c9d1a22a42fca315e37ca70b31c62e46e97a1ba33c558e319617233c990cf2544898a1462e44f86f8cb13a244c51661c6548cd18217637c990a91ba314af14e31c8f0638c124c6e8b3152264374cf0a11ba3e85d8a314e6886586f19a3449506d1ba33cc523432c5187d1862bc438dd0cb1661f44189115c29ce302fc711a25197227c6282e4711962444c8b3176478619563348b06188d19e658df13e166344a717a1be3143789f19e4c8e31825a8b1)
cert_28_46)

set_option maxHeartbeats 8000000 in
private theorem cert_28_48 : ClosedState 27 238 (0x20000000000000000000008000000, 0x400000000000000000000005c6631310000000000000000000000) :=
(br 95
(k 6 16 0x6297a3846b89d11233c35c4e8c716a33cad18605e9226c8eb11e1d64f89713a30cb70629b231c489320873647589d2ac3642f4568b52444385b1566f8628b508630ca50758e12f46c95e1b23ac4c8a113a294a7)
(k 8 22 0x5e9be17a2cc1be5e8fe22c518de0bd3ac1d65e9be0f8a90689be16e274378d713e758a90cc1a2758df16626416e758ca2a4470c51462f45b12e06b9be5e8d10df2dc3e9060b73ace1013a618c737c4d8832f44c8e12840eb24c428a917a518df1865281be26ceb1163846186f9661fcbd0bd1be5282dc8324437ca912e284af0df0e127c3288318e0e13acc50639d626c6f8af19e508990688991c21fceb1be5295a0bd10a2944986d0de23cd715a31c7082b45b8a51c25e8c518e16e4193e0b71a23c9be18e2dc970c71ae2cc6f9426c818e759a2284548c31b21be3ac6c96e53816e27443897106628b31c230ceb1be364ab06185f132294599be3641e4688c310623c488418be2f4b702d8551561ac618ce678c70c71362442f8951463846795a19e2ac5687d14a3846c8c729cb5))

set_option maxHeartbeats 8000000 in
private theorem cert_28_49 : ClosedState 27 238 (0x20000000000000000000008000000, 0x400000000000000000000005c6630310000000000000000000000) :=
(br 96
(k 7 18 0x136678c71c216a3143f88f0da33c4e8eb2dc618870e119e2543b8a710e31c618b72bc314638b711e20c4e8af19e4b828cc718a33c294ad1d612a578d92840fa1d43789d28c9909315e18a5088705094a3ac438a72646c8b72fc598df)
cert_28_48)

set_option maxHeartbeats 8000000 in
private theorem cert_28_50 : ClosedState 27 238 (0x20000000000000000000008000000, 0x400000000000000000000005c6430310000000000000000000000) :=
(br 105
(k 6 17 0x2cc9919e17c4198a2dc708304cf1a21ec418950952dc3a8911325a88902f87f3045189313e528529562bc548df)
cert_28_49)

set_option maxHeartbeats 8000000 in
private theorem cert_28_51 : ClosedState 27 238 (0x20000000000000000000008000000, 0x400000000000000000000005c6420310000000000000000000000) :=
(br 100
(k 8 24 0x6c9363444a8a91563ac18e5e8d928c31c678b708b21c418691565685e8a315a22c6385690e33c3f0ad16a1b43e89719e2ac530d919c1cc698970fa2446785e9363884d8970e61846885187e0d12dc3a8b5116258871563d85e8ee17a1d65b8ad1b21b4930244c72f42b44e9261dc6989723c22c6889b0a90fa2746b9d62ac628d327c18e498d90fa274a708b0ee24c438670b61b43988f12e2445386318e5f8698d90639b2568bd2841ae4f86c8a31a25b86c92625c35cab05b9d6364871222d4850b515a31c3a86792a22c4e82dcbd23c428970cf13a22c5e8c71364985389515a34ca11d62fcc103049d31cc3)
cert_28_50)

set_option maxHeartbeats 8000000 in
private theorem cert_28_52 : ClosedState 27 238 (0x20000000000000000000008000000, 0x400000000000000000000005c6400310000000000000000000000) :=
(br 101
(k 7 18 0xa90bd19e1a4548b72544c8d905f94e2a44d8758d927c4889919e344ad0c317e57830c548671122dcbd1b2344830bf13612a31cc11323245394225c26c6198a34c34c4b8df17e17a2fc9f15e2a43645694e3446194a0c5364698af19e37cab)
cert_28_51)

set_option maxHeartbeats 8000000 in
private theorem cert_28_53 : ClosedState 27 238 (0x20000000000000000000008000000, 0x400000000000000000000005c6400210000000000000000000000) :=
(br 92
(k 6 15 0x1862649519615e5e8b514a3143a8578df31c53834c688bd166314b735c1be4a88718e35c628a71564f81a6608b724c6587d0df14a5e8af1ae2ac4f8e12fc196758d316a2fcc9)
cert_28_52)

set_option maxHeartbeats 8000000 in
private theorem cert_28_54 : ClosedState 27 238 (0x20000000000000000000008000000, 0x400000000000000000000005c6400200000000000000000000000) :=
(br 88
(k 0 0 0x0)
cert_28_53)

set_option maxHeartbeats 8000000 in
private theorem cert_28_55 : ClosedState 27 238 (0x20000000000000000000008000000, 0x400000000000000000000005c6400000000000000000000000000) :=
(br 93
(k 7 18 0x1b235c538698c91fc16e6c8da37c6185a88b2f47085e8e111634c538df27c2f45a9462fc2fc6f95614220c538810f621c384bf1562d431c5a91637cad0ad12a2f42f44a8a716e2fc491be7586f8eb1722fc658d3142364af1620853844b8951422643d8b119230c5c8d314e37cc1)
cert_28_54)

set_option maxHeartbeats 8000000 in
private theorem cert_28_56 : ClosedState 27 238 (0x20000000000000000000008000000, 0x400000000000000000000005c6000000000000000000000000000) :=
(br 106
(k 7 21 0x6c8d31be4d89910621c598cf1ae1be34c9d0b319e2e4698d72a42d44c86d18a35c6497617237c6189d0ea3145a8d71661721b4bb25c1be4989d19e558ad05c9061726f8551221725d84a8b916e274488d125c2c8ab05c92a2ac5b8cf34c568d92bc2e4648870d9254568699121522b48b17a33ccb0c313637c488ad156314648cb19e3845a8d928410e428930b92bc37ca116e32c678ad29c1c2608cb0871a2488a715a2e4a5)
cert_28_55)

set_option maxHeartbeats 8000000 in
private theorem cert_28_57 : ClosedState 27 238 (0x10000000000000000000008000000, 0x400000000000000000000005e6804050780000000000000000000) :=
(br 108
(k 6 14 0xd52546489112e37cb31763340ce678890fa37c4d8bd19a2eca90cb1822f4648df2b432c37c951021722e85e91e24c32c5d95a34ca702499a1b4618791822e41e4df10e25c37ca911a2ccab)
(k 8 19 0x5c93a0ad25ca90ee3446488f0568cd37c458eb33c0cb33c5e95226c4997e0931aa1ecdf112204458eb0df1d65f86f8eb2e4a70758df2e4648678c91aa2b4cb0eb15a334bf2ac1aa758df1a21be354bf2cc1d66589117a37c4b8830cf196558354eb1222fc5e8df24c33c5e9361be2f4b32dc17a1f44687537c2f4eb10a22c6697609b13a2ac3b88133c3a8831660970c61643b9362e43a8cb1665d8418c912a2f4ad1be6084b8751921e45f832c6793a304cd10a03293a6688317e5e8911a218233cbb30c2b45f87f0f621c6187710233c598d11261664d86694e0d52dc3788719e196498d12a42b45388f1923043f8b31a24a9a606889337c608b71865e8cf0b709716e5e8cf1a226c4595a09b10632c498bd0ea204df04b95a2f4d3166548448930f625c4188d15230c658d133412e568cf1263ac5c89116653833cad089186658a70f22e4488d31664e8668df18632c6889d2acaf))

set_option maxHeartbeats 8000000 in
private theorem cert_28_58 : ClosedState 27 238 (0x10000000000000000000008000000, 0x400000000000000000000005e6804050700000000000000000000) :=
(br 79
(k 7 19 0x548b306532c5d812a4489334c3684b8d12ec548871b23ac3e8224d31d65686c9865e8608cb0d92b46895e0871243a897166254df05689217c4587517619630c5d8c92f4a70bd1a234c498bb14e5f81e44d8c915e5e8df0eb2a4b7)
cert_28_57)

set_option maxHeartbeats 8000000 in
private theorem cert_28_59 : ClosedState 27 238 (0x10000000000000000000008000000, 0x400000000000000000000005e6804010700000000000000000000) :=
(br 90
(k 6 14 0xbb0c9176364568971aa538c30bb2fc37c6a8bb2cc2fc599a21aa37cb909514e3245c8ad1a24e8538b3176344d3)
cert_28_58)

set_option maxHeartbeats 8000000 in
private theorem cert_28_60 : ClosedState 27 238 (0x10000000000000000000008000000, 0x400000000000000000000005e6804010600000000000000000000) :=
(br 80
(k 7 17 0xf632461883136126478678b71867585e8930fa2344a8cd0ee1d4d30c90ee354668ad1521fc4d9be1a620c648df2cc34c619b217a2cc648bf12625433ceb0932a46c86c9be4f8698970f6274418c307b3345f86999e1be6c85e93e5383acd515a32c5b8669be1be4f95619e34c6f88b1662fc4f87f0ea2dc33ca71b2578618df1aa34c354b30d3364b5)
cert_28_59)

set_option maxHeartbeats 8000000 in
private theorem cert_28_61 : ClosedState 27 238 (0x10000000000000000000008000000, 0x400000000000000000000005e6804010200000000000000000000) :=
(br 82
(k 7 15 0x69853996334578224bd1aa364579420d532c4e8872ac678678d31d61ec5595a15e34c548699022cc6c87d14e2ac5c97615e354679a20cf32c4d87915618c5c8d513a3646f98217634c6896a0fe344438af126304208578ad10e678658df2ec32ca90b517a2ec4984129c9f)
cert_28_60)

set_option maxHeartbeats 8000000 in
private theorem cert_28_62 : ClosedState 27 238 (0x10000000000000000000008000000, 0x400000000000000000000005e6804010000000000000000000000) :=
(br 81
(k 5 13 0x364df17e2cc6882ccdf2744f86c94a2ec6085f88514e364af0a91665b8d5)
cert_28_61)

set_option maxHeartbeats 8000000 in
private theorem cert_28_63 : ClosedState 27 238 (0x10000000000000000000008000000, 0x400000000000000000000005e6804000000000000000000000000) :=
(br 88
(k 0 0 0x0)
cert_28_62)

set_option maxHeartbeats 8000000 in
private theorem cert_28_64 : ClosedState 27 238 (0x10000000000000000000008000000, 0x400000000000000000000005e6800000000000000000000000000) :=
(br 98
(k 7 23 0x11a5789728c258950b721c648cf3ac07f234c11d62dc2dc810fa5d86088113a1a4648cf2b4688910b71861645699a0b33acd50a319613618c3c8cb1d45c8b31aa17c678cd2942e44e8b31825a83c8c316a28cd90d90c1136194bb18621c648d119e4f82344287916626cc10599822dc3c92e2b4678651aa5f82dc679d62fc5782dceb28c4186794a18624c5189d2d44f8c91b2508b1)
cert_28_63)

set_option maxHeartbeats 8000000 in
private theorem cert_28_65 : ClosedState 27 238 (0x10000000000000000000008000000, 0x400000000000000000000005e6000000000000000000000000000) :=
(br 107
(k 7 20 0x6791e3643043d8d91a24d86786d234314678ad1a24a81e4568750fe608d10951b26793e37c2b4468951b244822c5699e3646892e10a24c518b720423ca10df2ac13628cc515a2242ec9311e2d43d8cf156344a50b71861ec34c9f14a33c5794e1b233c498ab1462bc5d8531862fc689721be24c578c317234c6293a19e6a8b1)
cert_28_64)

set_option maxHeartbeats 8000000 in
private theorem cert_28_66 : ClosedState 27 238 (0x10000000000000000000008000000, 0x400000000000000000000005e4000000000000000000000000000) :=
(br 109
(k 7 26 0x2fc33c5f8df12a24c5787b0be21c8f18a30c2b4618bf204548698d91a2254618c50d918a344478832b49706c95a1f46189527c23c5e86d12a15e4b8791a627c6293a1be598648a112a30c548bd0bd2cc1926f8bd274a70c528c2b45189f1661be508a729415a4b8cf1661e4628bd1521be33c811465b8b908d166324658b917e1be5686f93a172528a32ac588d7)
cert_28_65)

set_option maxHeartbeats 8000000 in
private theorem cert_28_67 : ClosedState 27 238 (0x10000000000000000000008000000, 0x400000000000000000000005e0000000000000000000000000000) :=
(br 110
(k 7 20 0x1522b4628b519e2cc36c6794e19a314408cf1665b86a9463246b8599820eb32c508bd112294498a714636c5481fc5a8f228cb718a3246b93e1d6558568b719a33c508c119617a228c50f22cc2cc830da16e5486594e1962dc609461d65595e1d65c8b1)
cert_28_66)

set_option maxHeartbeats 8000000 in
private theorem cert_28_68 : ClosedState 27 238 (0x8000000000000000000008000000, 0x400000000000000000000005f32408b2080008000000000000000) :=
(br 80
(k 7 18 0xc906197a354a313224c6383246a9866b8891ba2d43245e86b16a374ad0649863546b9360c90ce6189b1ae3ac5a8dd18e658354c929c2f4638eb1ba1f4bb0629923546b8dd1d628c4489914e1f4af0c51ba32c5a8c7136354a5)
(k 8 26 0x28c6e88910a21c4999212c5485c8c51643a8538d11ba418628c911e374679d61924c8d518e03a92a344298970c51a2648dd32c6782e45f0ea2646e8cf1aa5193a0c9124196418be1d45a8860d51d414e498be3383a8bd1d6374bb0571021ec678628d11d65d8629263742e42f46d0bd2142e46a88d3ac258dd1262248306e8c53244a88d32c17c3a8991022346a8eb28caf0bd18e2044288d13a2244b89113228c6e9ae0b93543a8cf1ba0eb176628dd28c4882d4bd1ba658d7294106688951aa02f92e104a91a22043c89313220cc50a92445a8d706b8993145a94a4d82bc538cf0650de1cc7593619e25ca31126489518e2ec1ac6b8d11225e8dd0dd294ad0991aa35c498ad18e17233c638dd1322046a8eb1920be2546a952192568d7274324758dd15a2e46b8860bd1e4568d71ba3a82a4638be1d4678ce2ec192628dd12a264324ad2bcc3))

set_option maxHeartbeats 8000000 in
private theorem cert_28_69 : ClosedState 27 238 (0x8000000000000000000008000000, 0x400000000000000000000005f32408b2080000000000000000000) :=
(br 63
(k 5 13 0x3445f0ea264508d713618a6186e8d72942186189b18a2842f46797229c528d51e4648eb)
cert_28_68)

set_option maxHeartbeats 8000000 in
private theorem cert_28_70 : ClosedState 27 238 (0x8000000000000000000008000000, 0x400000000000000000000005f32408b2000000000000000000000) :=
(br 79
(k 6 11 0xc5124508758cb3741d62499e28c374a50679965c86389b19e3ac5c98619e374bb0a514226c5d8659862e467826cc9344af)
cert_28_69)

set_option maxHeartbeats 8000000 in
private theorem cert_28_71 : ClosedState 27 238 (0x8000000000000000000008000000, 0x400000000000000000000005f32408b0000000000000000000000) :=
(br 85
(k 5 19 0x1a2374931860750be0e42489f1ba1a4548a3344618d714a658a10c3354284bb0c31ae354af0658be29cb9)
cert_28_70)

set_option maxHeartbeats 8000000 in
private theorem cert_28_72 : ClosedState 27 238 (0x8000000000000000000008000000, 0x400000000000000000000005f22408b0000000000000000000000) :=
(br 108
(k 6 14 0x6494e2b432cab14a09b324628b918621c21c5c88314e33c568b627ca91ae2f43f8558dd15a3245e8c31322846a8c518e3c8a3)
cert_28_71)

set_option maxHeartbeats 8000000 in
private theorem cert_28_73 : ClosedState 27 238 (0x8000000000000000000008000000, 0x400000000000000000000005f2240890000000000000000000000) :=
(br 89
(k 6 14 0xeb0d52bc3e97618a418dd02ecbd1aa508991ba6b835c8305a25cc304917a26c2e8a314a35c5d8a919e4886289117633c5c93e1ae2843e8cf1aa25c519b209d35c3c8d919e244ab)
cert_28_72)

set_option maxHeartbeats 8000000 in
private theorem cert_28_74 : ClosedState 27 238 (0x8000000000000000000008000000, 0x400000000000000000000005f2240810000000000000000000000) :=
(br 91
(k 6 13 0x3e8b918e2846285793e18e374830a91722845a97a0d128c558bb1423aca70bd1761d6518d1156374619ae19235c35c258d11e4518ab364344488890d125c104cf1561ae6c93614635c468c717a33cb3)
cert_28_73)

set_option maxHeartbeats 8000000 in
private theorem cert_28_75 : ClosedState 27 238 (0x8000000000000000000008000000, 0x400000000000000000000005f2240010000000000000000000000) :=
(br 95
(k 7 14 0x2f4648638d51ae3644d9a209d2443589b14a628224d517a2cc658a524c1262e4648bb1243a8c521c7585295a1362e4658b51321b2498ad18a0ea488eb30c1ae1d4d118e32c428a51862cc6c8ad2ac26c688931661cc758c515635cb7)
cert_28_74)

set_option maxHeartbeats 8000000 in
private theorem cert_28_76 : ClosedState 27 238 (0x8000000000000000000008000000, 0x400000000000000000000005f2240000000000000000000000000) :=
(br 88
(k 0 0 0x0)
cert_28_75)

set_option maxHeartbeats 8000000 in
private theorem cert_28_77 : ClosedState 27 238 (0x8000000000000000000008000000, 0x400000000000000000000005f0240000000000000000000000000) :=
(br 109
(k 8 29 0xd12bc338d91d60af1242f8751b227c8f0c91b23144888317e32c2a46291e19218c578d9194350bf1b2314678578f2288578d90ce2b46285a1d623c3a8d90af33c1dc3a88e0ea2bc6789627c658760eb11e648bf19630c6c887122254628ae15e18a2a4488eb17c2445489918a30c758d90cc3147512a0f8730c317e2bc310eb0e6254468d918a33c33c2d0c91d63e8861926385f81a43e8920ce1f44188f1a23a887324628c72742bc6c94635425c538d918a21c3e8911862ec758d5284314638d914233c5d8eb29432c7595603b93633c4c98a3545d8ab15e3447590217e354528ab1423acb30a914e344468b31d65b8b1)
cert_28_76)

set_option maxHeartbeats 8000000 in
private theorem cert_28_78 : ClosedState 27 238 (0x8000000000000000000008000000, 0x400000000000000000000005f0200000000000000000000000000) :=
(br 102
(k 7 22 0x27cd90d21b2498b516e33c2acdb1221a22d44089119e2ac6d8a61ae2dc678db18c36c590ab1322946e9061a2448d507d1b60e42c89f18a33c5b8892cc0ab1b4d91965c86d89b32431c4c8c50ea1663f8cf1b26186c8d12f45882acd91962f4528c91862ccbf)
cert_28_77)

set_option maxHeartbeats 8000000 in
private theorem cert_28_79 : ClosedState 27 238 (0x8000000000000000000008000000, 0x400000000000000000000005f0000000000000000000000000000) :=
(br 105
(k 7 23 0x12e3746a8cf1b60be172234678bd1022495e2ec314408db2646686795a0db1725789312a2b4668d129c3746794a1a265867895102334568629322949b08f19e36c668a714a4f835c659a23546e8cf1b6558668bb0cf2444f8d71ba36c4c96614e24c4b87517627c6e8cf16636cb70a51ba1ba6785e92e1ae374ad1322cc2ccb715626c2f4d52241aa324af0d118a498cb0d52fc870c51ba2cc568a509712a204648b71862b45997a508b1)
cert_28_78)

set_option maxHeartbeats 8000000 in
private theorem cert_28_80 : ClosedState 27 238 (0x200000000000000000000008000000, 0x400000000000000000000005f8e08011c00001000000000000000) :=
(br 61
(k 6 17 0x5b8d10af1163643b89d16a27c508d123c3248318633c344578cf26c3644d8cf31433c2ec9511224c4e86793e26c6e99607d0d227cd118a2ec5c8a109f32cbd)
(k 8 22 0x6597e344cf1663646d8608930b31a2448cf1b619e36ca112e6680da5f89936c408d12b42fcbb04d9b630c4c88916e2ec658d92bc2ec578d915634426ccf23436c5d8d115e3642d4cf25433c658b50ea3443587709f1a24388312a284344ad09510e2d45b9562bc3445b8cd3243446489315e2b44689936c9d0c10d12645b89f17e16e3587f12a32c2e832c50966498890c33642b46089d16e1fc30493112364810ad1962dc8d37432c4987516a25c518c31922ec6885b93e19e36c4b8bb1a24784a8ee20c578dd2e43245f8cf1a216620c6489f19a33cc109519e24c4d8c932c1b61dc4a89722c6e8d12b432c32c9f15a1665f94215e19e659725e83746491a344328688cd1065687718633c3646e8cf2f42dc5e8cf1463249b31415e334c10af2b44f86791e15a2f4bf0d110a2bc3287512a2cc4b94619a5d8648bd2e43646698a1a22cc5f8cd3747d))

set_option maxHeartbeats 8000000 in
private theorem cert_28_81 : ClosedState 27 238 (0x200000000000000000000008000000, 0x400000000000000000000005f8e08011c00000000000000000000) :=
(br 60
(k 6 16 0x15a3745988310230c344569320c53449b0dd3641b26e8c912e3045c9961b615c598d113a5f827c4b8992344e8cb12a2fccf0d1182374458971421d45988315a3246589d17e364bd)
cert_28_80)

set_option maxHeartbeats 8000000 in
private theorem cert_28_82 : ClosedState 27 238 (0x200000000000000000000008000000, 0x400000000000000000000005f8e00011c00000000000000000000) :=
(br 99
(k 6 14 0x344ad1721062cc950fa192344618d633c2e46491a1665082e4cb0fa5e85698a1962dc628c319233c6d85b2d42b45e8c51ba5d861)
cert_28_81)

set_option maxHeartbeats 8000000 in
private theorem cert_28_83 : ClosedState 27 238 (0x200000000000000000000008000000, 0x400000000000000000000005f8e00010c00000000000000000000) :=
(br 84
(k 5 21 0x10e20c3e89b0fe2244995a2ac598c31a233c4689505b97e6e8b918a08b32c6e8db2f45d8c7)
cert_28_82)

set_option maxHeartbeats 8000000 in
private theorem cert_28_84 : ClosedState 27 238 (0x200000000000000000000008000000, 0x400000000000000000000005f8e00010800000000000000000000) :=
(br 82
(k 6 19 0x3146e95e3344b9863645986e8c118a25c419460c528c6086b1063644b8cd2f44d86d99e19e36cb50dd2e42bcbb0ad1762cc5e8689465f833cc1274548c7)
cert_28_83)

set_option maxHeartbeats 8000000 in
private theorem cert_28_85 : ClosedState 27 238 (0x200000000000000000000008000000, 0x400000000000000000000005f8e00010000000000000000000000) :=
(br 83
(k 7 17 0x1a24a97a33c19e5e8dd3341965e8cf21c33c5e8710a9214bf1b217e0d22fc6c97a1f44182f4cb37432ca917231c9f0cd17e1d4548608cf27c639862ec18633c4087916a6095636c32c548b90cf172498db1b2126364b50d919a27c9b1765b810e6d8b30fa3446597a33c33c970cf2fc374b71862eca3)
cert_28_84)

set_option maxHeartbeats 8000000 in
private theorem cert_28_86 : ClosedState 27 238 (0x200000000000000000000008000000, 0x400000000000000000000005f8c00010000000000000000000000) :=
(br 105
(k 7 27 0x952f4af0ce27c6e8688c524c1283446e97a3244f8fe2ac678344bd18a33cc118e0f2304638c9156568a90cf23c1ba5e8ad18231c6794a30c4c8608ad2fc33c4f8ab1662e4648c71b62645693612a5385796e0b72b45c89919265836cbd1822645987f16e2ac578bf18633c32c6e9523142fc6794a5086e8cb15a33c8909f0ba1f44788912626c3a8a71962fc528c319e34487)
cert_28_85)

set_option maxHeartbeats 8000000 in
private theorem cert_28_87 : ClosedState 27 238 (0x200000000000000000000008000000, 0x400000000000000000000005f8800010000000000000000000000) :=
(br 106
(k 8 25 0x5691a3442bc8f0ad26c324548fe0cb2b48b1260d32b4549021f42a4658b3274314698a90b72cc3987d2546682ecaf1261f4478a91a23742bc4992a334a50dd18a6089902e8a50f21fc4a89d2b4648d116619c6691212a2b4618d311e0c52547f0fa264448dd13a13a6886889922c548cd21c31444825cad10621c5988d11e37462952152638cd2841325785d89524c5481c87b28463956176334658890c119c2ecd110231c5494e18e3345b8a72d40d325c498cb136568bb0930fa284568d11964a85d8af1961bc4190e10653856887176548cd2f41bc598671062943e8bd19a30c2a85691e264468bb36433429c3c88330c6e83a8dd14a5786292a14e3144787511225c5795632c85)
cert_28_86)

set_option maxHeartbeats 8000000 in
private theorem cert_28 : ClosedState 27 238 (0x8000000, 0x40000000000000000000000000000000000000000000000000000) :=
(br 118
(br 88
(k 0 0 0x0)
(br 114
cert_28_2
(br 112
(k 8 26 0x1923a45e8b316e07d2145e9366082ecc13341d25d8cf1122cca512a0cf13e2ec748c51666085b8f24b82b43b8cb3046691636c5082f4e916621c6289f0ea1121dc438bf10a408c31222943c8d108910e2344f87912223c831425786694e0749122dc5d8c916632c6798255814c6d8c3334568ab16632c9d02dce9334a91720cf2b45c86590e10e26c3c91e1662ec9f0ad29c55897142156224508bb20c549b21162fc618db2d42e45588716e32c4a87910a244568a914e2745a8bf1a230c6d94615e2dc6489d15a6e8d7)
(br 108
cert_28_6
(br 111
(k 8 27 0x4c8af12a22430c5d8cd14a34c448b31964782ccc311a3543e8db132224830599b635c658bf11a30c2cc6191e2244b0548b330c4689514a2249b0af0ee32c3989b112318628d528c2bc3b88f1662ec5f9c629c1b6598af0cd1a62f46b89523c658649122ec2845498a38c354a30a129c7b07b17e26c518a91661f46d88d1aa18c718cd1124b8284579aa314518e31a632c5e82f47910c30c228e31b632c628d31ec3242292e1a6668b521c32c5287b17a3346485e8b330cb90b309936c658698a91ec448e305f0f228cb90e31323548709b16a2ccc31923f8428791b62d4578e327c32c5788113227c6b8bb1b634c509560bd34c6d8bf0d32ec618e32b42f44e8d5156264c708917638c5e8b319a31c518ab18a5b8e9)
cert_28_13)))))
(br 116
(br 88
(k 0 0 0x0)
(br 112
(k 7 23 0x1763147186097e2746e8d50c12cc3146a8e726c53839cbb166374538e32ac6182ac4489b15a2d45d8bd1861a4529824f82fc5c87d17626c468b51862cc4b8dd304a316e2845482b4bb1c623c3f8ab196374468b318a2441ce6093e17a2ec428ab1c623c6e89124c3143788315a39c5b9360e3334a913a284518a72bc6d83d8971a22fc608b71aa36cd3)
(br 110
cert_28_14
(br 109
(k 8 24 0x2f44886495a1aa2e46b9322ac18e3a8991c635ca905e8a91562b4eb1223645f8d52342fcc50cf21c1722fceb12e38c5d8d51b214e38c4b8c92b4628cb2142b4608eb0fe2643890606497a2b46b9d63646a8e326c1d6538bb12e304468bf18a2ac35ca91c65284d89715e3143acbd0bf32c6a93a0b926c3b8690ca38c3a8a513a31c628d528c1d66b85717e26c548870bf294538d51b25081525f8971ae758d90d731c4c8c50c72e46790217e26c5c8cb0e22945d8c70fe3649f0c509a28c4789f15e33c608a115225cd30d917a14c2f45f19e31c4f85e9421b23e8a712e2ec698e32dc304b3)
(br 108
(k 8 27 0x35423c6688708f134368c5176528b71462e4354668e51f435c5191a1a63945b8b51363ac35c5a8e5136204b917616e6693e1a62e45b8e510a3546692216a34c468c514a354728b3264334688a3176354438e50991ae5b9261aa2ec6b8b71a6394a105c9aa32c688b716a4b8618b71ae234669520ce34c6a8b310e2ec488c31ae638618b71a62a45d8b911a14a234388eb0fe32c5b96a31ca702e88d394538eb12e31c132344673345d89b0e527cab0c31aa2a4518831721e4468d707914a344970c31ae26c5d87b27c2e44d8a529c7597a1aa31c5389917a334688e52b42945184d8d314a284728c327c3b8870d329c5587d15a31c31cb9176608e7)
(br 107
(k 8 28 0x19639c6a8d10fe23c4689112618e3b8811321a2324608cf2cc5f85a8d126c1d62cc890fe2444c95e0b539c498af1862cc2d4c71964f82646196a3544087f12639c648ad2841f46a9461ce2845788b19e2b469822cd51a6638c927427429c7595a28c4889919630c508c91aa2d46890a13e2fc738931aa3242d48f15e1ce27c9d0b517e2bc7d20c1862fcd119e3ac4894a15a27c528d12ac1a25a8c913a2bcb70a70b318234c3591a2fc6787594a1dc4e8851aa5c86189f0d2274358730a233c4d89704b8564184b95e5e8e3)
(br 105
(k 8 22 0x5d8ab14e528750e71f4578b718e0ea22c9913e14a1443887d10220c5b8bf0be35467857912668668d11222fc204cf14a468204af1ce1ce33ca70a711a2fc5f14a20c354418a717e4988b0af27c6895a19639c468cd0bb20439c2a87511e538c72e42fc688ab0ee2e4758d50a92bc2e49131439c6a8cf0fa2bc4689f17e15e39c4f95a1aa2e4c526c0812fc568eb24c7385d8bf18e5389b0ee1ce44831c93234c108d14a32c3448f0468ad24c6594e13e518d51865a85f8871862bc658c716a20c3b8b71463ac31cc10c719e5381026791a2b44189b0ea32c73952508e5)
(br 92
(k 8 24 0x31c31c991ce1ca1f4930931ce5b83345f08e1dc970cd1963149b0659361ca358810f61dc4889723c1266689b1ca2047187912e39c5a8628cb2cc9f03599a234cf0b51ce334bb0e319e2ec7287293639cbf0cd18a31c718e717e19e469821822fc4f8cb12e2ecab09919631c5a89719a09732c9f1562eceb04e99239c408bf28c1162645999e32ca50b5146214758758972945594e196204428bb19e27433ca50679d624c5f8c72347386394e38ca90e50ee33c7587592e1965286689727c518e30eb29c7397a19a1f45f8729322345a8b314e314d5)
(br 91
(k 8 28 0x6d03216c3985992218c4c88919e324cd04499a23cc712e1d4394648fa0cf1666693a0cf334738e32bc344558bf0ea1f44b8678811163949d1c6548729761c633c1b49d1520c238c4e95e25c38c4b926344bd04e9921a272872976518324c719a2f431ce309724c264831ca3445196a0b51a27294e1c62cc5587d17e2742d4910cb2bc31ca317a324c50c919a2046789309d2a4518a71767584d86691e16a418bf1c619620c4d8bf1c6628d10c728c3346296613a2d4eb14e4f8578971122a45f8751ce6182f4cf07618c638b513219e5d8af19229c4f8c31ce2cca1)
cert_28_25)))))))))
(br 115
(br 88
(k 0 0 0x0)
(br 113
(k 8 23 0x708bb30465830cc11c2528990e11925183846189d146324659823f832cc727c678d709f19e698698870c92844b86494635c678e129c1fc4e95214210e17c3c8a11926089b132384ad0294e118629c4a9822e46d8d713a2a46995e1a6384648bf0da2ec638d715a5b8ab0c52cc314568c919e2644b8a11722545d88916628c4d87094a2ac698db2d417628cc115a27c13a244c71c25b8a918a2cc5c8d72f418e4189f0c921c428b71021a6448698a324434c950c913e29c6792e264548ab15e35c1826398a2cc2fce11b63e8dd)
(br 107
(k 8 20 0xd5196384688758d11e43345d89d1d64c8758e11a23345d8d21d62ec608711962748914636c32c608b715a33c6d8a31c2538dd0c113636cbd04c9763144d86917e2dc518669562745383c8bd2547094217626c658cd1a22ac4687d1461765786d96e16e304a70c12f43acbf1ba41832ceb2cc1ec384518b210c4488505f1bc538991961e430459879142758bd1b63749f01245d97a6098616a2342d49f16e26c344971562642f4b315e28c28c4c9223acd3)
(br 112
(k 8 29 0xc92cc3284e90e3145e87b0f2214678548bf1fc2cc831163045686f94a166274568a51aa304a30e517e33c5c85e87f1ca5294e1be4b8548a50d63045189714e5d87286f97e28c568d11924d8304569ca25c5d98619e2fc598c518219e458a91a25785d8a90a92fc5986f92a344ab0cb0cb2ec408cf1be26c304af0cb28c33cbf0d118255832ca914a2f4a727c15a728bb17a1ca6f8cb192354b70df13a294628c319e508628b317637c528ab1a25a8dd)
(br 110
(k 8 24 0xc704c97e2244a8831aa5783189928c5c8d10df294124518c31121445c94e17e5483446488d1aa32c7513230cb70d11b63247d0c91a236c970d10e536c4590e0db152518c31062245c8b71aa344bd0e50db22c6a8a919a37c810688bf31c72881116254418db14a30c4c8a92ac2a46f87293a1be408b912a2f42e464946132579661a236c578bf1522ac3f8890b32e43946f8a929c5e85e94a3249f0b314a2e4518ab1b62fcb504c94629c5b8b316a17a3244c9822ac528cd1aa37ca1)
(br 106
(k 8 23 0x5f254389723441c43e9061a2498598db1a22bc678c51e43444986b1b60eb0acb718a29c8109d16e172538cd15e344910d31b62e466992192508658c50f23446485792a29c2ecb3142548698bd1361f45b85494e33c6d95a0a91b63a8c50721e468868966284678cd22c2cc3c8c912226c2cc8b0ad14e1f49319e1666f864942448658bb1a622c2a4df10236c2ec930eb192578b319e344870d3041892598c50df2e4508cd03592a36c5997619a679320599a63447588326437c8914218a32c66952558bf05d94e25c578991a21e4438bf18a18a2ec8b156324508df30433c668b90af116244bb0d11062acc10bb2fc2fcc91b632c850539763446786d97e182344ab15a1a66588917217232ca9142314a5)
(br 96
(k 8 31 0x1120e4348650a21ac3e8791063243349310234ca70bd0c622c4088727c324c7029cd319a4a8d125c27c6485732c3446589d2d431c3e8e51022f47595a0ea18e224568cd16a698e51d6508394ad13e3444081d8931d634ca70fa19222c759425186589516a284649320e513e658bd0771961b4758e525427c438cb0d61b43e8bd29c30c758932b418e699425286386394a27c758668cb264ab06899630c698a72e427c658b7192264438ab0c922c3b82e90231c508ad2fc10a538b70bd14a1cc1283d0d23345c9a6264458529962fc729760a52ac688658ad0ee1ec930c617e4c8b91763347598a19227c5c8c50c52fc4b899176578df)
cert_28_34)))))))
(br 114
(br 117
(k 0 0 0x0)
(br 112
(k 8 24 0x36c668bd1923441562b4c113a6186f9661b630c668d51ae538304618791164d87f19a29c488b50d22b4354668ad1565486196637cb70649161862ac9b08917a5989116a1565384d8731665497e0d72e45288d1361ec598d110e36c1743d8c117e6185496e29c568d528c30c568a51522f46d85e96e16e35ca30c30ca1f4548a32fc9f0ad1ae2fc6886f9721ae334ab0d720c6185c94629c5286f96616e2f49f1b25786f8c91b62743244e87919a36ca711219a568af14a1aa6b8d90d51ae2fcb5284274648431362bc6c86185f1b22d44e972186328c117e62828c4d88718635c6890a37c5a89f17a08b2e46091e1565785c8b718627c62902156468ad0ad10e30c688bd13e448a70df11a344b30851ae2bc5e94a5d8b1)
(br 108
(k 8 27 0x3143e8b728c6888116a1963448d11e16e30cbd1b6244122558dd2b433c628e317a2044a88911a23c438d10ab374569521c62b45b8b515236c618d124c30c688dd294156648dd17a2dc618db1221862f46e94a5385f9aa1ba38c5a8d51b62dc9904997e2b4628dd10e2dc3246e94e2d46d8a52842d45387d13238c498bf142244d70ab192304448d51421fc468dd13236c658a50b721c36c8f1a216e2fcb50bf24c3746d94e35c8306b8e32844a8d10a71a22fc6b96a36c36cab1861b65e9360c31ae5f8e30c329438c831b61822fca713216e508ad0cf1b65a8dd05b97e2d4618d71825e8488dd1866293e0ab2dc658830f21b4608d113235c264b50b51923e8658fe1225e82dcbd16a3049f0c329435c528e31864a9662c40d6374488ab0f21dc448c12fc438831663446d8d70dd18252817a6187d28c458fe1223049f0d724c2fc418ab14a304689362d41f45e9aa18635c95162314b9)
(br 106
(k 8 25 0x1b65a8cb10235c5d871182718d107196a2b4790c61c64386b8658f211c4a8658a71567183f8c718c36c608ab1cca10658ad38ca519a09b142274638bb1643c8d711616e3347f1a21962ec6891a37c830bb1222b4538cf1a231c669321563442346886f0fe35ccb18e1a231c55916334890ab16e2b42f85512238c478df19e2946b8d12a4152418711c624c6b8811762646895e1c60ab24c7319614e4885590e2a45788f19a1c438c3e8cd1be5085d92a648264af1a22242444a89919a458b50bb1c62dc22caf24c2d49b06895e1cc3c89b1ae548bd05590a5297209b2e4648244b92bc5e8cb0c119231c4e84d11232c378d724c24ca119e2dc19e4d8f25f8b1)
cert_28_47))))
(br 113
(br 109
(k 6 22 0x578c317e16e16e5687714625c4f8a710a3844a9b231c4e8b90d91aa408568ab17e2e4688e12943845c9522cc6b86b8c72ec588dd)
(br 110
(k 8 26 0x17a2d4152699460d61e42887d1c22ac518a919e2f4910cb0a32ac5e8c51d45c8c90a918a25c5a8c93643646f8d11562645b8c918a1be5c90e07328c3c8910b637c498c319617a2dc6595e2e44e8378c322c68848887116558e10a31565a9060cb1566f8d929c2dc3589317a3145c8a514e17a578ab0bd0e23245b8af23cbf0d91a637c688990c323c4e8a918a1ec21cab1c21a65b8b909d152538c927c0ce294498bd152324d91be3846a95a1be364548c517221c698ab13e2b45b86c97e33c810a91023244c86595a24c314438772ac3145694a19e5382bccb1924f8bd2841863145e8d127c308a916a598b1)
cert_28_56))
(br 112
cert_28_67
(br 111
cert_28_79
(br 117
(br 88
(k 0 0 0x0)
(br 107
(k 8 23 0x5d8950b51922646d8ee0c61cc5b8d51663648d0cf2241dc530cb0d92dc6a857976264648498bb36c7b07b0722344b87d1aa518314d50a615c3488911a1aa3344c8c91ec5a9561122d42cc5b8de18a458811721562dc3688112e2e46699e0a319a2e48d36c6c89e12632c578bb13218a558db16a3649b0cf156164648710de1d46d8bb0fa5f825c5189d33c6485a8861f44c86d90224c3685b92a16e558cb1aa428278391761bc4289b1aa15c3147b12632c6c90609b3042d45c8c528c5982e4a32245f89d294224528930fa264558db0af2e4a70248c90b2334c512a5685c8c914e156324b51761846d98e1b6284378b312618c448cf0fa2b46c85b8ad1b24585693616a6386787d1923f84e8690fa224598ab1b65393e16e29c408990fa224d3)
cert_28_87))
(k 0 0 0x0)))))))))

end Case27

namespace Case28
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 28 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 28 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 28 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 28 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 28 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem cert_29_0 : ClosedState 28 238 (0x440000000000000000000010000000, 0x20000000000000000000000000000401800000000000000000000) :=
(br 102
(k 4 9 0xc90ee284578b10e62646a8d7)
(k 8 27 0x2945a8c91b2384638d11860e61ec6a8d926c354588e11923648b0511aa1e4648c30a618c6c95606c96a658c1162438678c31ae32c30c9b21414233cbb16a22c1b250956194588c71863842d4678c712e3448920c3045a86590e31c558891863848106a99232c6186512a1a4428890d51964c8b510e3647095e1825c8608d111a25c5a8b1132364648e118635c7f0b9156294588579aa264df09b1c2344608cf1b24f8618e11ae104638678e120c4c89f1be568678bb1961ac528b10cf14a5089f1c25f8678c912e15a384871ae2e4528df0b92645f89f13611a33c5590a2ecb304d88d284318691622ec3889516631c688e11862b46786193a2646f85889d2fc3649f2dc15633cc910226c5285d9a219e30c831661963448918e26437c870ab16630cb909b1a24f8b708719233c688cb364708458c30de1e44688314232cad1f430c4c8b31be35c35cad15e2fc6a94616a2fc648ab19e2e4c5))

set_option maxHeartbeats 8000000 in
private theorem cert_29_1 : ClosedState 28 238 (0x440000000000000000000010000000, 0x20000000000000000000000000000401000000000000000000000) :=
(br 83
(k 5 12 0x3546088b13637c314649561be304871860c3214ad13e364364b3)
cert_29_0)

set_option maxHeartbeats 8000000 in
private theorem cert_29_2 : ClosedState 28 238 (0x440000000000000000000010000000, 0x20000000000000000000000000000001000000000000000000000) :=
(br 94
(k 5 13 0xb319635c5c84c8c11c2358b51921926c8af146284638b1)
cert_29_1)

set_option maxHeartbeats 8000000 in
private theorem cert_29_3 : ClosedState 28 238 (0x440000000000000000000010000000, 0x20000000000000000000000000000000000000000000000000000) :=
(br 84
(k 5 18 0x5288715a27c40889172334608cf0bf26c20c5688919a2e44696637c5184d96a2f4628d7)
cert_29_2)

set_option maxHeartbeats 8000000 in
private theorem cert_29_4 : ClosedState 28 238 (0x400000000000000000000010000000, 0x20000000000000000000000059a20002000000000000000000000) :=
(br 99
(k 7 19 0x668a30e717c6182a4e710a118618cd12a2645b0e717e294730d21ce4d8738bf1aa26c398e91c62b44c8ca0b1152739060e733c6a8e32346082fce71362ec618e92d414a4292e0b33044e86717e20c688c33745c8688e70e72345c8518dd2643445f94a57830ca317225cbd)
(k 8 24 0x13e1645694a1ec5a99e20c6a8d11c629c73825c5c9b63447388f11220c5385088f21c628e92bc2b4458e31aa2444f8e7324192718db2dc0851aa5099e19e538d114a1a233cb71624d82bcd11aa36ca30c51b65985e84f8951aa3145c8d12bc12e3144a9b63a4688d52dc738c90738d11463a4b709517239c688db2bc9b026ce9182324318d12bca10398531366d8d11422c44c8e92945382e4e914618c2d8d51925f8178c51462944f8a70db2f40fe29c452845f8952cc1426a8b716239c68986166284588731864e8e33340770f62bc5387d3a46899239c3048d1622041ce6082f99a4c836ccd1a251829ccd15e1ec648d112a4886086d1ce36c718719221ecb7023cc13345f87b15e3247198a0c5214508e312218c408b10469826d87b08d18a578d125c5a8c319e0bf3343e87b13639c678a916a274598578e7314a52ec0ea598af14e1e45186f0b2244588508bd2b4264e71aa344dd))

set_option maxHeartbeats 8000000 in
private theorem cert_29_5 : ClosedState 28 238 (0x400000000000000000000010000000, 0x20000000000000000000000059a00002000000000000000000000) :=
(br 101
(k 6 23 0x15a26c688871722cc4a8438731664589f39c748bf05d8c1116738e919e1f44387327415a738e313e3145894618231c7912e2f4304a11aa1ce3a44688313625c5e887146354b50c71822644389f2bc2445c85518a6d8c3)
cert_29_4)

set_option maxHeartbeats 8000000 in
private theorem cert_29_6 : ClosedState 28 238 (0x400000000000000000000010000000, 0x20000000000000000000000059a00000000000000000000000000) :=
(br 85
(k 7 21 0x1923543c89f16220c438e918a36c3246a8dd2bc6782dcd51ba20c578cf26c354588dd10e2ece70489ce25c578d11366586d8d51a252982196254678bb1863a46a8618e92c45e98e176374438e711e1a2658db0d127c628d528c0da244db1a2184438dd19e1b63547f1d25c8e3)
cert_29_5)

set_option maxHeartbeats 8000000 in
private theorem cert_29_7 : ClosedState 28 238 (0x400000000000000000000010000000, 0x20000000000000000000000059800000000000000000000000000) :=
(br 105
(k 8 24 0x6094e2a45f8c913e428af0739823a4a50c120418c358e30e639c3b8c515e4483a48515e33c971660c1214578e71c65583042b0be2cc678e71923d82ac678db304748790c11d22ec679520db304749121822144496a478314598630f6428e70771ce3042f87927c5f8738e32d42d4718c52bc15e62956518528c114e23c15e159122c414a2bc5889222cab1922cc990cf192334c30e918618c7188f1662ac678a517e2c4c70478ea1244585891208f17c2488b14a304318c30ea1643e89939cad0af10a2fc548b30f22043048f09f2247186918633c5283a95a6e83346d8dd30427c608691b639c5894630c3044c8db2cc5697a0c52645987b15e1461b49f0871ce31cab12e1d22d47187909f2c4890b10fa314910c11322d4588c72f42d4638e72b4cb)
cert_29_6)

set_option maxHeartbeats 8000000 in
private theorem cert_29_8 : ClosedState 28 238 (0x400000000000000000000010000000, 0x20000000000000000000000059000000000000000000000000000) :=
(br 107
(k 7 21 0x659a61563c8a50d314a4786590a19a458a70fe3a4214ad023c8934c6696a0ad34c6692e2e434c9d19e0cd2c45a8588b52646d8c51662b4a30649a6334688b90e925c34c5d93a18a32c5c91a2f45295e18a6e834c618bb2c432c3e91a2445e8ab0b1294688688b92bcc706997a314314b516e33c6d8a114a34483)
cert_29_7)

set_option maxHeartbeats 8000000 in
private theorem cert_29_9 : ClosedState 28 238 (0x400000000000000000000010000000, 0x20000000000000000000000051000000000000000000000000000) :=
(br 111
(k 8 26 0x1466188f08f1665c8970588c32e43144b1aa488990b1234264408c52bc528658a517e254579b613a2c4458a312e2bc698d71ec538254b115e29c30c9113234c2e47b12e0bf2c4538a31a6718b51b6438718b32a412a25c599221d4578db1aa1aa418c70bd29c2bc990db2946b9560e22c4518d31b60c32f4870f622c2e46a9563f8194cb10a3543c873166234334c30b11a42e4c5085294548b515e4f83145489116a35c618c71c6428bd2b416a6188f12e354254af14e162558bd0bd1aa3c8d7112264398cd0c336c5986d94a31438ca90d72b4a10c714a1a6628a716a2a4558a315e5d8618b91aa6481e43a89d1ae428bd0db176508ab18a5b8e9)
cert_29_8)

set_option maxHeartbeats 8000000 in
private theorem cert_29_10 : ClosedState 28 238 (0x104000000000000000000010000000, 0x20000000000000000000000410400100000000000000000000000) :=
(br 81
(k 6 17 0x3e86b11e35c4b84396208f2f460956324418e50e52dc19c5a88f1ca36c6494a3344e8608c92cc334548c12fc2946d89d1623349f)
(k 8 24 0xbd11a394678c90e517a29c2a92a3343ac6691e15e2f4539260b52cc970af19a2fc648729664c84c8c90eb30c468759365683e81fcc12344a87115e264659561666b83888713623c3b8cd18235c498e515a6c83045f0921f46286596a1365796205113635c58892334a90e509b1623645587f186228cf0eb1b2438710d923c598d71b6418728711d61b21b27288a1e46686b8bf2a41d6548d913625c8f0c12cc810cb19e324668c116a2b45788f12e1963346296635c9d0b112e1dc5e8b50e517a2647917e30c2f4558fe1563aca919235cb70bf0d63344e8a71b21b2658758cd1961d84b8e51b24085f8f619630cab0eb2bc6d8759624f84b8d90bd166758930e52ac5887b1b60fe25c4987b15636c679521624e86196a35ca50b71d62f46d8669522cc2bcc11b235ca1))

set_option maxHeartbeats 8000000 in
private theorem cert_29_11 : ClosedState 28 238 (0x104000000000000000000010000000, 0x20000000000000000000000410400000000000000000000000000) :=
(br 92
(k 5 15 0xcd1d65486d13e274538b5182364304b31622b4678d7)
cert_29_10)

set_option maxHeartbeats 8000000 in
private theorem cert_29_12 : ClosedState 28 238 (0x104000000000000000000010000000, 0x20000000000000000000000410000000000000000000000000000) :=
(br 106
(k 2 2 0x2f4eb)
cert_29_11)

set_option maxHeartbeats 8000000 in
private theorem cert_29_13 : ClosedState 28 238 (0x101000000000000000000010000000, 0x20000000000000000000000496000000000000000000000000000) :=
(br 96
(k 5 12 0x222785f35c568bd18a1a64f82f4c3166378618791422e4558a518a34c5694e1ae638bb)
(k 8 24 0xb517a2e44a8a51661dc4b85989517232c254770d72345d0d11961ae408571722ec758fa14a2cc5c8570d22a45e99a0f222c5584594a234658bd0b319c8f08b12a2cc728cd2843942f4970aa2ec348ab1720a65287729c12a2d4a716e12a1f4528a323c5489931432c5088110e19a458d711a26c4a87b17a166518628e514a2f4ab27418625c759ae26c728b318a2ec658b519a4284e8c514e2dc2dc628a70d24785b8e515626c758fe0d71944d89d0f63145c8fa1d65e90614a14c3b89b132234328810f632c558c3172314729a6166274698a50bb12a1ec4088d18a2f48f152264508e53542745c8770da0fc2743b883196284698b92dc5e8e51aa5882345c99a2d44b8e509918a2d4b717a1366a84b8eb1666185a9a61722cca50bd2c42dc334790f61ac588b914e22c7294218a30ca327c334558eb18a1ac688a7162284548bd1ca5686a8b116635c3146a8d72344a8589861a6478bb15a28cc7))

set_option maxHeartbeats 8000000 in
private theorem cert_29_14 : ClosedState 28 238 (0x101000000000000000000010000000, 0x20000000000000000000000416000000000000000000000000000) :=
(br 115
(k 0 0 0x0)
cert_29_13)

set_option maxHeartbeats 8000000 in
private theorem cert_29_15 : ClosedState 28 238 (0x100000000000000000000010000000, 0x20000000000000000000000617a05117e80002000000000000000) :=
(br 62
(k 7 17 0x1766a84b8ca0cf3942d0cf16e2484b8ae23c3544c8cf1b4334728cf1421dc6a912176284810729923444c8811aa33c9d18e0ee22c468891422044e8b518e578508cf15e2dc31c5d91218e409860cf17a668c739c3946397e0bd1aa728c717e344e3)
(k 8 22 0x33438c9b18e18e38c728ea05b99a31c790c93946892a0e518e334cb0cd39c2d4831c64e8638e719633c8502ec9b13a23c718d11ce669020e50e521c7399233c4d84d8b310e38ccd0953444091216623c3387f0e62044a8350a22242d4e30b50e6638cf0668c72d44e8510ce204679ce468678728c719e334890ca1dc2cc438cf2346888305a99a7393213639c668811a26a831c408e7234718971aa33c688bb30c11e3544e8e30ea5a8e50cd13a2d4338930d239c4097618e618728c71ce2cc6196e5082ec6586d12638c6799a3943446492e19a348c32f4334264468e30d23244993609b334324679ca31c890c723c2f48304b9ca31c478e319e658728e309d10626cd517a23c6590218633c4186693619a4489d11e0cf394c91765095e0d13346a8851321a25e8e71861aa2f4af18e38cbf))

set_option maxHeartbeats 8000000 in
private theorem cert_29_16 : ClosedState 28 238 (0x100000000000000000000010000000, 0x20000000000000000000000617a05117e00002000000000000000) :=
(br 79
(k 6 15 0x1a21b42b86b17a1cc3f8cf1c617a498498cb28433c618d116621ce518e18e1c4418b713a2f4618e50cd344b50e718638c4e88917a32caf)
cert_29_15)

set_option maxHeartbeats 8000000 in
private theorem cert_29_17 : ClosedState 28 238 (0x100000000000000000000010000000, 0x20000000000000000000000617a05107e00002000000000000000) :=
(br 88
(k 6 15 0x2bc2f8b51965085792619224c8f0af1964e98e16e2d4719ca0c9394638bd1a24b86184d0c626c6889d0fa21c739321ca5f80fa2d43f9ce32c5f98e4f8728b519239cd5)
cert_29_16)

set_option maxHeartbeats 8000000 in
private theorem cert_29_18 : ClosedState 28 238 (0x100000000000000000000010000000, 0x20000000000000000000000417a05107e00002000000000000000) :=
(br 117
(k 7 17 0x2f4498658bd2742f48d0bd1162cc618b50cf17e4f8b718e17a6a94217a5783589319e2f46590a1aa33c5a85a8d52f4359061a2354308af1862342f4470472dc639021aa27c4088d15e33c5b89718e30c648fe0fe3244088910a1964c8bf186234b10b517626c6885099e2bc618638d52c45f86a8b52747d)
cert_29_17)

set_option maxHeartbeats 8000000 in
private theorem cert_29_19 : ClosedState 28 238 (0x100000000000000000000010000000, 0x20000000000000000000000417a01107e00002000000000000000) :=
(br 98
(k 6 15 0x38c5a8e7196428668e512a16a4f8da1842783346723c16e668e50b32044c8f216a20c688b30da2f49d05a93e2545989916e24cc70e71922f4498c716230caf1aa1923445e8b118631ceb)
cert_29_18)

set_option maxHeartbeats 8000000 in
private theorem cert_29_20 : ClosedState 28 238 (0x100000000000000000000010000000, 0x20000000000000000000000417a01103e00002000000000000000) :=
(br 86
(k 6 16 0x13238c6899a3941f46698e0678b31264d8d1334718e5106408b10c709318e668e50cf1363346495e5087289b162344628cf0c92bc2bce730c394bd08b13e31c668c31a27586186b1623acbf)
cert_29_19)

set_option maxHeartbeats 8000000 in
private theorem cert_29_21 : ClosedState 28 238 (0x100000000000000000000010000000, 0x20000000000000000000000417a01103e00000000000000000000) :=
(br 61
(k 6 15 0xc316a21c3f873394638e70e51061ca448354e52842844c9025786893e2fc17e6385f9ca38c648c32c439431c7917e628ad0c715e2743f8cf176324628d115a2fceb)
cert_29_20)

set_option maxHeartbeats 8000000 in
private theorem cert_29_22 : ClosedState 28 238 (0x100000000000000000000010000000, 0x20000000000000000000000417a01101e00000000000000000000) :=
(br 85
(k 7 20 0x24c8b15e32c4a8c50629ce354648aa1841925787d0f222c4b87f16227c569ca0c712a27c4b9961ca5984691e1fc568d519238ccd06498e2cc12a6287d12e6588727439c4a8e334432c2743f8d1192668b326411e3544b8af1c66697a0fe344498669021a25e9d60810e2264cd19231c3f8eb11639c688bd2dc2dc6389d19a1aa6887f0d1264bb)
cert_29_21)

set_option maxHeartbeats 8000000 in
private theorem cert_29_23 : ClosedState 28 238 (0x100000000000000000000010000000, 0x20000000000000000000000417a01101c00000000000000000000) :=
(br 81
(k 7 19 0x4e8c51262f45585f12e38ccd0ab39415638ccd1ca4f82ecc918a2ac7298e18e24c4a8b50c7334a104099a3944d8e71765f85f8810fe2544f8a116a2f47195e16a3145e8d130c1a22f45f99a2bc619d60b71a2728b51d6588d5)
cert_29_22)

set_option maxHeartbeats 8000000 in
private theorem cert_29_24 : ClosedState 28 238 (0x100000000000000000000010000000, 0x20000000000000000000000417a01001c00000000000000000000) :=
(br 92
(k 7 18 0x6684698e19a2d46d16233831cb519a4581c6508cb31c32ccd2742d4718cb2142cc418b111618a4f86d08b1f45a8d53941962e8cf08e1ca4086489d1f44a8850ee196478d525c394628e710a33cbd0e32b40c61c4cf18e2d4628638c52dc3b8658cf18e1ac5a8971624f8ad3ac354388bd11a3ac628b11965583344c895274728668da19a31c8f1d60ee3e97616e1f44c8bb09b214bf)
cert_29_23)

set_option maxHeartbeats 8000000 in
private theorem cert_29_25 : ClosedState 28 238 (0x100000000000000000000010000000, 0x20000000000000000000000417a01001800000000000000000000) :=
(br 82
(k 7 19 0xeb19a1662fc850fa1aa5a8758b530c4b8950bf2c42d43988b1864f85e8bf1262c46a9460d5394e30bd1422c4618e32dc2145e88b13e2644b8b516e3346a8b32743ac728bf2e40c919a429ca2dc5e8d12ac3544a8ab12e2e4508bf0fa2dc649761d630c648e31aa628e7)
cert_29_24)

set_option maxHeartbeats 8000000 in
private theorem cert_29_26 : ClosedState 28 238 (0x80200000000000000000010000000, 0x20000000000000000000000560800000000000000000000000000) :=
(br 66
(k 5 15 0x4515a5c8cd0b919a4a88b16e2944f86d96a16636ca9192304618cb)
(k 8 26 0x3d88b1961c4ad07d1561c4658d51b6224a306897a408930db1a21d4498cf1aa32c6492219e2ac5b893106192688d52942cc5694e19e29c688b314a36cb90ad156668344c715624c448689063543b8db0c929c23c5b8ad18e5992a12a31c418649a25782886514a3543c8a31922bc558cb19a24c9909916624c6d8eb1963245385b94a33c6f93e19a3246d89511615a5989f19615a6393603b89e3a8279160fc2f85599a1b631c448d12bc3249f14a2f436cb92a42b4638cf0e21964087b07b28c4f8498cf2444c8a515e3244d8db2d4294668b90ee2dc5a8cb1661722f4a915619a538244d51962d49b2ec29c5e86691e20c6482248f1562f49f0b719229c5492a2642545497607a3246892211231cb51be6083b8b71be2bc458a312633c6d8eb1723346486094e0ad2e46693661827ccb14611e3485c9021fc468ab0bb30427c5d8d1334618cf0b937c87))

set_option maxHeartbeats 8000000 in
private theorem cert_29_27 : ClosedState 28 238 (0x80200000000000000000010000000, 0x20000000000000000000000520800000000000000000000000000) :=
(br 114
(k 0 0 0x0)
cert_29_26)

set_option maxHeartbeats 8000000 in
private theorem cert_29_28 : ClosedState 28 238 (0x80000000000000000000010000000, 0x20000000000000000000000536e0000be0007e000000000000000) :=
(br 111
(k 6 13 0x498cd19e22c9117611658832cb11122ec8711e1622e4950478eb2e42ec4d0e2254498cd2642dc6688b1262649f0bd04597a638e516a2646289f11e334a1)
(k 8 23 0x23c679962dc5c8314eb0930da18c3486f16e5a8cd1ca33c32cb92b43ac5c85f8c92d432cc519a1962cce519e1661e4678b92b49b0394b316e648bd17217a26cd12541a2598cf0b717a344cd09b18a2cc3996a19e344eb2640b51723449311a1cc4588932c1725996e2f409c990b715a7593a0c91a25b85b99631c32c8b0b71923442cc890521c4eb27c1a2638cf032cc722c950cb2745c8e50c519e7586287599e144359362640669120691619c4c89d172394b704a98e274398b91d64f9620e52dc2ccad18a2646685b9d62e4a10588691d61bc3589932c284758bd2dcbb0659161622f45f8c723c3246593e2e42dc9918a2ecc10c91721d62dc399420e631c610b13343949b0eb1963c8bb04d9ca1e45e8b31d61dc9903b8cb22cc130c1622f43b88f16627c618c53ac15a324cb1862e4759ca334172314359965d8728bf1862745e8cd0992ecc10cb34487))

set_option maxHeartbeats 8000000 in
private theorem cert_29_29 : ClosedState 28 238 (0x80000000000000000000010000000, 0x20000000000000000000000526e0000be0007e000000000000000) :=
(br 112
(k 6 11 0x26cbb16e3043049f0b31363047911e1be23c648d119e304910c1176274498b119e13a3949f1a24585988f1be2e43896a0ad37c87)
cert_29_28)

set_option maxHeartbeats 8000000 in
private theorem cert_29_30 : ClosedState 28 238 (0x80000000000000000000010000000, 0x20000000000000000000000526e0000be0003e000000000000000) :=
(br 66
(k 6 15 0x31c668e53242b44e8a1186314b918211e304410bb11a2b82dcc919e2ec6092209b1e421c4f88a4c83588f2c42b44e8b10c519e4d86793e2e4eb0bb136324628c310e708cb)
cert_29_29)

set_option maxHeartbeats 8000000 in
private theorem cert_29_31 : ClosedState 28 238 (0x80000000000000000000010000000, 0x20000000000000000000000526e0000be0001e000000000000000) :=
(br 65
(k 6 14 0x5c8b13946385994222c22cd11c21862b4358870e123c5f8a10bb1ca4c8b71a2608638e10da27c4e8991722ccbd0ad0c726c32c5e9161964f8bf182344eb0b913e2dc5986915a1c43c8c7116384df)
cert_29_30)

set_option maxHeartbeats 8000000 in
private theorem cert_29_32 : ClosedState 28 238 (0x80000000000000000000010000000, 0x20000000000000000000000526e0000be0000e000000000000000) :=
(br 64
(k 7 16 0x1ca2b4588334932d43c88b32c6188507299633c911661862f45f98e17a3344f8cf13619a50865962196618c51a27583ac9f16e22c5e86290e2e4638c33042cc418b10a11964589305899633c5c90e334df06198237c37c4309d126284490c11e41186f8e5244428728df2d4e1)
cert_29_31)

set_option maxHeartbeats 8000000 in
private theorem cert_29_33 : ClosedState 28 238 (0x80000000000000000000010000000, 0x20000000000000000000000526e0000be00006000000000000000) :=
(br 63
(k 6 14 0xb71822f44c89b0cf384668df0b919a1be3587717a22c638c104e9ca7098619e2fc5c8c119a3844d97615a3046f89f1722dc4985e8a61a233c830b119e4789b176758c9)
cert_29_32)

set_option maxHeartbeats 8000000 in
private theorem cert_29_34 : ClosedState 28 238 (0x80000000000000000000010000000, 0x20000000000000000000000526e00003e00006000000000000000) :=
(br 87
(k 5 12 0x31cc91c239441870936254ad0e1162314c11761a22345c8871323344a8e123c30c628b111e2d4df)
cert_29_33)

set_option maxHeartbeats 8000000 in
private theorem cert_29_35 : ClosedState 28 238 (0x80000000000000000000010000000, 0x20000000000000000000000526e00003e00002000000000000000) :=
(br 62
(k 7 21 0xbd1ca31417a668e53242bc6f89d2c41be5989914227c5886b136274678648fe1e45e8c310a708708b115e418d10b51121ca3c8b30b519a2487299237c7085a8df0ce2c45f89b11e2546686d19e4899616a194638b117a0df31c669425d837cb315e33c588ad19a16623c638af17e1fc9f09b19627c598bf2045e840942344eb)
cert_29_34)

set_option maxHeartbeats 8000000 in
private theorem cert_29_36 : ClosedState 28 238 (0x80000000000000000000010000000, 0x20000000000000000000000526e00003e00000000000000000000) :=
(br 61
(k 7 21 0x1a238431c3a8790fe2fc3248511625470817cad274508568cb2044f9ca12621c3989519e1ca4c8c91c227c5096a1c22d4348c92dc274618a111e344c11720e132c5f8af1862844a88f11a31c679be13a2643449b0fe24c568c5192758284b312a22c3b88318e3ac608cf16e30cbb)
cert_29_35)

set_option maxHeartbeats 8000000 in
private theorem cert_29_37 : ClosedState 28 238 (0x80000000000000000000010000000, 0x20000000000000000000000526e00003c00000000000000000000) :=
(br 81
(k 7 16 0x93324658e10bf11a2644d89d394394608b7192688658c31826683245f96e204708cd186508df0cd2d475870976089344428751ca2b44e8df0df16e708bb0bf1965a9661d63346f8bb106394648648bf31c324ad1865e83e8870d1324638cd1be1a2334cb09d18232ce10832bc9f)
cert_29_36)

set_option maxHeartbeats 8000000 in
private theorem cert_29_38 : ClosedState 28 238 (0x80000000000000000000010000000, 0x20000000000000000000000526e00001c00000000000000000000) :=
(br 85
(k 7 17 0x344b1176254344c71ca182344e10df16223c3449515a30c388b7132384679960c732c4288f0fe2b419e3c867264758e115e4d8708d11d659830c7295a32c608478c1284598344cd2645d98a0ea12c37c609423946288d13618219c5187d1be384cb1d62cc9f0df15a34430c6f883112384810d119a5b86687d11a2dc7088912c598c504598e384668d1254bd)
cert_29_37)

set_option maxHeartbeats 8000000 in
private theorem cert_29_39 : ClosedState 28 238 (0x40400000000000000000010000000, 0x20000000000000000000000791000000000000000000000000000) :=
(br 82
(k 5 13 0x38c2b8af0df15e38c649561c63249f19e2fc4e8638bf17633c9b1a219e548b5)
(k 8 27 0x1be5086d19e31c5d88111a32c1425c85c8df204284ab2546884996213635c6d8b12d438c344508cf1961dc3f92a0f633c8111a1725a95e1963445a8df0db1a22ac8d0ab142254af19e4882acb711a2c4578e33342ec1a86f1363042b8368b51b6328c711a3343e85d92a33c990a113636c36c9119a538578991be33c334951820b719a5c8cb2ac4d8b10cb1c6538d72a431c1260699638c6d8cd0e31725595a0c71062a4cb1be35c5d89914e2c424c4195a3449d06b8b924c6687712e29c5d8af15a304bd0a119629c19e658b9244304950f25f80d10acd725c538db19a2e4608df19e31c29c3f8d71be31c679562fc890578b924c4886891a1424c8538cb17e448c112a15255992172304508c917e36c37c6d92623435ca90d7126224348950fa33c588bf1523348b0ab126304649c61765e8608db26c2ec718db29c6590a06f8832e466942214498a71922bc5a8b718e1b6568bf19e2f49f))

set_option maxHeartbeats 8000000 in
private theorem cert_29_40 : ClosedState 28 238 (0x40000000000000000000010000000, 0x20000000000000000000000793400007e00000000000000000000) :=
(br 94
(k 7 19 0x488b919216e324718b92746e837c2986716a2745c92621c5d8b71ba5085d9821722dc6e8618b91ba3045a8c92cc990618c92cc30c6b96a20430c9d0b32ec334b71ba19230cb925c3049f0618b937caf0b71ba2e45789f31424cb1)
(k 8 26 0x24c4c8c513630c3185d92a22c09933cb51763449704c99e1e45d9022341243a85f11a1c44a8a11a226c26cbb27418a194619922d48918e19e30c5788118e26cbf0cf11a21c448c70d125c4a96635c6699616a166334c30cb19e2fc509922e4c10648c32bc408910679963445c93a0c53244a8932642e4a10cb19e598d737c6e8508c312612e2842b8651a233c398c518e264cb0cf0de31c6087f20c264b905098220cdd0930b62546588319e1e432c99182598df0c50f230c5c8dd1665f96e05c8dd19a6896e3041ae5d90a0bf2ecdf18a5881bc8d172374458af1be30c1866f8c11425a82c4931965b85a8dd1864d82c4931761dc5089b1ba3249d0af1423247f0b916a284578fa1ba599c60c33046f8508c32dc6e8930c118e374bf04996e3043b8bf19e37cb30df38c9f))

set_option maxHeartbeats 8000000 in
private theorem cert_29_41 : ClosedState 28 238 (0x40000000000000000000010000000, 0x20000000000000000000000791400007e00000000000000000000) :=
(br 109
(k 6 14 0x374678991162dc63831cc526c5785792a1c620c6789917a5982dc991362ec598af2e42e45086f0ba2bc718dd27c6f8608cd15e37cb1)
cert_29_40)

set_option maxHeartbeats 8000000 in
private theorem cert_29_42 : ClosedState 28 238 (0x40000000000000000000010000000, 0x20000000000000000000000791400003e00000000000000000000) :=
(br 86
(k 7 20 0x2646186f1a2224468c703433cd703488903418e619324187705a9a2254668791121862dc6893225cb313e37431c668cf12e2846e88d1be186579b61863746b89f19e6086d8dd18e2dc4f89314225c30caf18a5e82343f8df2bc5989f16a2dc6e9c61c65886e8d116222c6689709316238c8318236cb9)
cert_29_41)

set_option maxHeartbeats 8000000 in
private theorem cert_29_43 : ClosedState 28 238 (0x40000000000000000000010000000, 0x20000000000000000000000791400003c00000000000000000000) :=
(br 81
(k 6 15 0x38c26c618993142fcc10c334430cd70d72b435cb10d11862fc628bd2bc314338770f631c718658e321c6087192e34431c6895e2ccc90c91662f47189b1ae31c418bf0bf2dc3e9ba0c31c46088115a344418af1ba36c9f)
cert_29_42)

set_option maxHeartbeats 8000000 in
private theorem cert_29_44 : ClosedState 28 238 (0x40000000000000000000010000000, 0x20000000000000000000000791400001c00000000000000000000) :=
(br 85
(k 7 19 0x1ae37c678dd15e2ec61836c639362ec578a311230cc504e8950ee164598ad32c3f8c518638ccd0dd19e35c4d8df2c42dc618df1ae5c82dc679361bc588c31be608314e308a2cc2e93e0ca2ec5089115e1f42c87307e31c598cd19e2e46e85518222cc9)
cert_29_43)

set_option maxHeartbeats 8000000 in
private theorem cert_29_45 : ClosedState 28 238 (0x40000000000000000000010000000, 0x20000000000000000000000791400001800000000000000000000) :=
(br 82
(k 7 16 0x1862fc3e8b105c90a2845f98237433c618b919a304588dd2b41824188917228c638c9166688648b90be3342bcd716637420c5c8b32b4990c917235c5f9be1862ec4589b13221c4f8c9172374688db1665a830cad1822ec3184c8c317e518df2f41c63745f8b317226c5890a2f49d)
cert_29_44)

set_option maxHeartbeats 8000000 in
private theorem cert_29_46 : ClosedState 28 238 (0x40000000000000000000010000000, 0x20000000000000000000000791400000800000000000000000000) :=
(br 84
(k 7 26 0x33c4588917a6581a44e88d0ca344cb18a21c4f8498861ac458dd324314b10cb30433c648af17a5f86f8af16e16e5e8c138c182718d129434467824cb737432cc90ee19e1dcbf0d117e4e86e93229432cdf1c6598658931ba38c324b314a5a8718c517a24c5f9720e33041422ac3c83733c719962d49b0e31823745589316226c3c8a516613638c8713e37c629b610a2f43489f1262dc4387d1a236c658659663142fc9b15a518d7)
cert_29_45)

set_option maxHeartbeats 8000000 in
private theorem cert_29_47 : ClosedState 28 238 (0x40000000000000000000010000000, 0x20000000000000000000000791400000000000000000000000000) :=
(br 83
(k 7 21 0xcb0890920c332ce30891863289d3245a844952304196304c314221c7199a1c66f81bc418791921d44086b30c5d8df1ae688608990f638c9b0bf1862744589b1663442688929438cdd06b902304418a313a24c548dd1be38cad0df15a1be7193e0a132c6086099237c5d8dd2ac1a2374df1ae2646087195a1ae558bd2c41761dc5689b274548d10f62ac4f8bf1822c46e98a14a2ec508bd1ba1ba628629522c4db)
cert_29_46)

set_option maxHeartbeats 8000000 in
private theorem cert_29_48 : ClosedState 28 238 (0x20000000000000000000010000000, 0x200000000000000000000005d7600023c8000c000000000000000) :=
(br 81
(k 5 11 0x2b46297e2d4344629921ec408658c915a314b106f18e37c970b135c1be3449310a2f4b7)
(k 8 21 0xc718234461830c5e9825881763acc91ae1e44a8bf18625c5896e18a2e4638bf3046893a04a8d1304bd0d133c4e8d72bc2e418e628d712a3446096e30c3accf15e4d818e244618d117e33cb724c30c678c90ce3acbd06788d1726095e18e33c1726095e4296a17e0c732c6098a18e21c4a87598a468af06093a234678af26c19e6096a0c7304659a22c46b9421a22dc4b8cf0d116e25c6792a13a6183445c97a33c7107b10e2dc4a88b1e41721e44a8d72744b8d119e488cb0871a22dc4e8470d61d64889708723cb105d9720cb18e4988f2f46885a87712a164b1284df0c109b182638588d713625491093274344af19e19633c5790a0eb18e5b8cf1725a84285317e1bc578b52842243a89d19e1ac638a106b97e344639162c4df2b42746385c8c318e2fcc50af23c6f86f88b11e26c4290e1be3a86f8eb0eb2c44399e1be16a344629d631ca106398a3446f8b935c81))

set_option maxHeartbeats 8000000 in
private theorem cert_29_49 : ClosedState 28 238 (0x20000000000000000000010000000, 0x200000000000000000000005d7600023c80004000000000000000) :=
(br 63
(k 6 13 0x758af0ee28437c5a8b71d62e4ad0a31422bc568df19e4282dcad13a28c6886f91218e5086f9ae2ec2dcb51865e8c9)
cert_29_48)

set_option maxHeartbeats 8000000 in
private theorem cert_29_50 : ClosedState 28 238 (0x20000000000000000000010000000, 0x200000000000000000000005d7600023c80000000000000000000) :=
(br 62
(k 6 13 0xcf37c3ac678df16a568a31962041965e89b2345b86f8470ee19433c6b90a1ae4e8689461be5a8b72c46482f4eb16e2d4c5)
cert_29_49)

set_option maxHeartbeats 8000000 in
private theorem cert_29_51 : ClosedState 28 238 (0x20000000000000000000010000000, 0x200000000000000000000005d7600023c00000000000000000000) :=
(br 79
(k 6 16 0x3accb0639726f88f0bd2dc2e41721f46898e1965789d10a2dceb1be1be5095a0fa3ac4a87316e5f87596217e0d12f4eb12e2546f8af28c2e4c5)
cert_29_50)

set_option maxHeartbeats 8000000 in
private theorem cert_29_52 : ClosedState 28 238 (0x20000000000000000000010000000, 0x200000000000000000000005d7600003c00000000000000000000) :=
(br 89
(k 5 15 0x6b8d111e33c5f8c50ea49837cbd10a33ca10c116a568950d110e26c5a8d728c37c6b92e1be4f8bb)
cert_29_51)

set_option maxHeartbeats 8000000 in
private theorem cert_29_53 : ClosedState 28 238 (0x20000000000000000000010000000, 0x200000000000000000000005d7400003c00000000000000000000) :=
(br 105
(k 6 19 0x16e25cdf2e4648eb1a23146796231c478b30df28c33c9b0cf2bc24c678af2d42e42d4b1136324598c52543246789311a2bc5b8c717e3ac9f)
cert_29_52)

set_option maxHeartbeats 8000000 in
private theorem cert_29_54 : ClosedState 28 238 (0x20000000000000000000010000000, 0x200000000000000000000005d6400003c00000000000000000000) :=
(br 108
(k 7 16 0x3acbd1820df2dcb111a05b0fa3ac4789717a5b8d31a24e86f92a1be508324b70bf1923f88d0b724c458d10bf2c4508589be5683245696e25c608a11a62545e8d11662ecb506b88f15a21c598c72dc9b02f4bf2dc4387f12e31c628d312a26c18a5694237c9f)
cert_29_53)

set_option maxHeartbeats 8000000 in
private theorem cert_29_55 : ClosedState 28 238 (0x20000000000000000000010000000, 0x200000000000000000000005c6400003c00000000000000000000) :=
(br 112
(k 6 17 0xc111623c6789b13a1f46b8d30d317a4a833cc10c52dc2c49112635c43835c8f19e4a90a2846882d49310a23c5089d1822bc6894615e2f4628eb1a235cad1b20eb2b45b8c31a234c9f)
cert_29_54)

set_option maxHeartbeats 8000000 in
private theorem cert_29_56 : ClosedState 28 238 (0x20000000000000000000010000000, 0x200000000000000000000005c6400001c00000000000000000000) :=
(br 85
(k 7 23 0x258c317219cbd1261725087d19625c678b10b918633c629d61723446b95e065344648c50c525c6b9461be1be758772743ac9b0eb1be3445c86b0c517a5196e1be3146787f15e27c4d88d34c37c758d111e1f44f87918a1d4678a115a5982b46588f2dc4b8689be26c699b21b2708214df12e3846c8c90bd1be5b89d1a6234bb)
cert_29_55)

set_option maxHeartbeats 8000000 in
private theorem cert_29_57 : ClosedState 28 238 (0x20000000000000000000010000000, 0x200000000000000000000005c6400001800000000000000000000) :=
(br 82
(k 7 19 0xd912607718631c6886d11a5b8c11923f8428629b224c698eb05e4e86c8932d43ac708c11b21d64995a16e16e4e8e10e23047597a1a22246387d12a35c3846b8c72b4558d92bc1a6628bd0d92b43445e8e12dc598c31724f83aca313a31c408af1222c4608b51865f8578bf1923646286889b1862f4c1162508428d71b21123649316217a4a8af0c70f65089f15634cdf)
cert_29_56)

set_option maxHeartbeats 8000000 in
private theorem cert_29_58 : ClosedState 28 238 (0x20000000000000000000010000000, 0x200000000000000000000005c6400000800000000000000000000) :=
(br 84
(k 7 19 0x1c2364648d315e0b71f45c8a5112384578c12f42dc448b91a62bc9d0b119231c5e8658c927cc512a1923146589517a678678c11161c24f8d91923145195a18e2f4708b912e364b50c910e2ec758ab15e2e45e83387915e3249f1b23845185696a5083a8cf0b72b45d9660ab32c678b51766f8d7)
cert_29_57)

set_option maxHeartbeats 8000000 in
private theorem cert_29_59 : ClosedState 28 238 (0x20000000000000000000010000000, 0x200000000000000000000005c6400000000000000000000000000) :=
(br 83
(k 7 20 0x6889516a2fc759be3043444a99e0d333c688b917e648bb0cb26c6c8e10d9162384678679be568324b915e3ac238d911234437c6c95a1be508e12943443f8851d6274648708df2a45c89b27c1422b4df13a324468a52ac2b46f9ae0d937c608d72cc304c3)
cert_29_58)

set_option maxHeartbeats 8000000 in
private theorem cert_29_60 : ClosedState 28 238 (0x10000000000000000000010000000, 0x200000000000000000000005e6804150500000000000000000000) :=
(br 87
(k 6 19 0x32ccd0d10ee20c5f95219a458910499be5e8c10cd1a61a6488970d32640ea6990623c6088b17e0d333cdf0df1a65e8eb2b419a678931a24d833ccd17a2ecab0678c30ce3043b95a2f46893e1a2518d9)
(k 8 18 0x1222fc2a48916e2cc12629ca91020a924c89186344cd033ca716e668a905913e558c90d11dc608b32543ac60889186254688438bb102344cd1661926f8d3274254698c30bf0de1ec619822046f8cb21417e33ccb0bf19a34c258b7112324618cb2147595a0b71a233ccb06f92a498758df17e4f8990759264d84989f2ac0931be33c5592a538a9196429aa16630c558a30cb1aa25c518df254478324ab1d619a4387b2b41d65684e8f625c498a30ae35499033cb310e3ac618d5274568a91324f8d30eb1924d8bb0df3041be598ab10a2444c89b14e2ec833641aa1be354b314e334890d91a63e8eb02ec5f19a354ab16e3881aa3e9d623c224d30d32dc9f09f16e2cc2dcd30ee4a8698b71aa3acad0ab1762b4668d513e688598d31a227c548eb2fc21c6c8c10d925c4184f9223445d86590a2fc698ad30cbd))

set_option maxHeartbeats 8000000 in
private theorem cert_29_61 : ClosedState 28 238 (0x10000000000000000000010000000, 0x200000000000000000000005e6804140500000000000000000000) :=
(br 88
(k 6 13 0x27c6988917e33c4d89d0d31b23ac6f8ab0cf26c4e8cd3541be6a8553441be5e8d915630c6086c99e4a86187717a2fc438df1d6568668a917637cb7)
cert_29_60)

set_option maxHeartbeats 8000000 in
private theorem cert_29_62 : ClosedState 28 238 (0x10000000000000000000010000000, 0x200000000000000000000005e6804140400000000000000000000) :=
(br 80
(k 7 16 0x19e24c448c90ce23c4b8679861dc688598ab10a2546a8b737c274678cd15a7586a8759562fc4f86f9a22b437cb70d530cbd09f1a237caf0bd16e30c518d117e3acb10df19a2ac30c571362c4478388971aa5682b4cf27cd9)
cert_29_61)

set_option maxHeartbeats 8000000 in
private theorem cert_29_63 : ClosedState 28 238 (0x10000000000000000000010000000, 0x200000000000000000000005e6804100400000000000000000000) :=
(br 90
(k 6 14 0x1be1be688cd0d530c2f4b706f9262f4a70bf19a34437cb3186364a10d11be3acad0eb10e2c46486195a3445d8d32742746c8bb26419a508a715a344970b718637c4b92a17e608688a11b229c288df0be25caf)
cert_29_62)

set_option maxHeartbeats 8000000 in
private theorem cert_29_64 : ClosedState 28 238 (0x10000000000000000000010000000, 0x200000000000000000000005e6804000400000000000000000000) :=
(br 92
(k 7 18 0x22c4b8cb0cb33c3f8951a22a4599be3ac1a229cdf1d6578658c919e344369760b337c7596a19e2ecc10ad1921865d8b50b53445986f92a12a5e93a10e1ec4d8a706790e26cad16a3ac5d9b20870fe6f8eb08b364618bb13a2dcb1)
cert_29_63)

set_option maxHeartbeats 8000000 in
private theorem cert_29_65 : ClosedState 28 238 (0x10000000000000000000010000000, 0x200000000000000000000005e6800000400000000000000000000) :=
(br 98
(k 7 17 0x16633c29c850cf16a3449713216e2bc658991a24487593a0bf15e33ccd09d12629ceb204344538bf15e28c4e8cb28416e32c2d8931466692a27c5e8568991021b43e8bb17a27c669b215a3ac678bf35421c4a97215e27c4a89719e1964c8b90319022dcbb1b2608618eb17a3444f8b91aa2fcb1)
cert_29_64)

set_option maxHeartbeats 8000000 in
private theorem cert_29_66 : ClosedState 28 238 (0x10000000000000000000010000000, 0x200000000000000000000005e6800000000000000000000000000) :=
(br 82
(k 7 17 0x37c6a8d30b930437cb11461b22043b8eb2b4628628cf2cc68826c408a9214b70d12d42dc6688718a2ac6897a0a71be698a91363446a8cf18a4f8588c51823ac5e8771be0d32b46293e2a4558b51b2578338790f620c4d8b71d61d6598b51a21be579420cf3045b8af14e37c5186f9662c4bb)
cert_29_65)

set_option maxHeartbeats 8000000 in
private theorem cert_29_67 : ClosedState 28 238 (0x10000000000000000000010000000, 0x200000000000000000000005e6000000000000000000000000000) :=
(br 107
(k 7 20 0x18a3449914e2246784a8d31122e4688c52c423ca30cf16a37cad0d915a3443d8932943046f8b51162144c8a31721be568771a6364af04599e3645d8c30c32d46892e0d137cab0699621a237c9918a2d4314af1465f84a8771a21b2344a51122ac5b8b117e508608b11262846284a8ee1ec2ec971b21b2528ab1a24d8314538b514222c4d9b22ec618b915637c6993a162314d5)
cert_29_66)

set_option maxHeartbeats 8000000 in
private theorem cert_29_68 : ClosedState 28 238 (0x10000000000000000000010000000, 0x200000000000000000000005e4000000000000000000000000000) :=
(br 109
(k 7 26 0x2b42b8cf0a91cc2b43990a1b21b218c3789f1be21c4992e34c6187317e328668ad1b2478478cf0e62cc519420b337c5b8cb14229c6185495a44819a3395a2dc598a9146344a50569be364830598cb37c6c8d31862fc629021be2a45b8d31864c833cad0cb2142b89b17e23c398668cf2844885694a364af0a511234c294af0862ccbd0a91be33c4c87f0b71e4458af14629c659560b7334698a717e254558c31a23145e8ad2c45c8d7)
cert_29_67)

set_option maxHeartbeats 8000000 in
private theorem cert_29_69 : ClosedState 28 238 (0x8000000000000000000010000000, 0x200000000000000000000005f2e00a60c00838000000000000000) :=
(br 76
(k 5 14 0x5f19e04e972314c30e631c5097a3740ee3146e9865883589728c1ba648cd364344ab0c319e374eb)
(k 8 18 0x1865c85c95a3646e8cf06793a224508951b231c688cd05d18e1d4398cd18655996192314658d11ba19a4f895095244344970438c732c3b93a1a2254638639965586588715a374629d65886882886719a4483accb2c41a2658c716e508ad03895631c648b715a368c507519a2b4c30c319631c678951ac244758ad0e630c669261a23b97a13a1f4688ab12a25c31c508d9126254dd06e8d61ba16c4b992568558c90d22b46387312e5e8cd0cb16225c5b8dd3aca30cf0cb1a224c66891142648dd0ab1965e83c9461462ac488cd16e589520ee22c678648791a2284448a311630c30c951566584b8eb116254428c32c43444e8951461cc558c32f432c5e8c91ba1dca91b25782849d1b21f4668eb1620cb2c4488b719a27c5497219630c499ba19627c588930fa1acc70b91d610c5e9120cd13e658dd16e4a82f4c31ba28c4995a13e1ac668a31d6688688c933c8d))

set_option maxHeartbeats 8000000 in
private theorem cert_29_70 : ClosedState 28 238 (0x8000000000000000000010000000, 0x200000000000000000000005f2e00a60c00038000000000000000) :=
(br 71
(k 6 14 0xeb09318e2f4cb12a3442f48b12236422c3ac4f8c932c4c8d12e4324cd0b93743443a8bd0ca334ab0950ea2accf)
cert_29_69)

set_option maxHeartbeats 8000000 in
private theorem cert_29_71 : ClosedState 28 238 (0x8000000000000000000010000000, 0x200000000000000000000005f2e00a60c00018000000000000000) :=
(br 65
(k 6 16 0x18a5c8ab0dd3444499619e2bc8d1462a45686186b18e33c348af1d61dc468a301acc32e4990eb2b42b4a92f40d1172558a932c4c8c517a6c8b7)
cert_29_70)

set_option maxHeartbeats 8000000 in
private theorem cert_29_72 : ClosedState 28 238 (0x8000000000000000000010000000, 0x200000000000000000000005f2e00a60c00008000000000000000) :=
(br 64
(k 6 13 0x688d90d10ee314638d92e4334a90c519619c2f499146618688cd0ab2e4548cf2442345487919a2b4dd045972334b704a9a21dc428971861a25b8658cd1a26286295a1862dcdd2c430c6288f0dd2c43149116e33ceb)
cert_29_71)

set_option maxHeartbeats 8000000 in
private theorem cert_29_73 : ClosedState 28 238 (0x8000000000000000000010000000, 0x200000000000000000000005f2e00a20c00008000000000000000) :=
(br 90
(k 6 16 0xd10c631c33c9519a3ac4f8a115a3743ac5089526433c758dd2a424cb704a9963ac638c91522dc4f9620b11a233ccb15e2dc6197a1ba2c43588119a2f4324d115a3aca3)
cert_29_72)

set_option maxHeartbeats 8000000 in
private theorem cert_29_74 : ClosedState 28 238 (0x8000000000000000000010000000, 0x200000000000000000000005f2e00a20c00000000000000000000) :=
(br 63
(k 5 12 0x16231c2f45a8dd0ee20cd102acbd22c338dd19a5c86899e1722f48f0933ac2c45b8b518e508c9)
cert_29_73)

set_option maxHeartbeats 8000000 in
private theorem cert_29_75 : ClosedState 28 238 (0x8000000000000000000010000000, 0x200000000000000000000005f2a00a20c00000000000000000000) :=
(br 106
(k 6 13 0xc318a3644b8c719e24430c5c8d918a4f82e4c31a24a8629620da2a43f8890b1344638c31d6558678791b227c638eb186458cd)
cert_29_74)

set_option maxHeartbeats 8000000 in
private theorem cert_29_76 : ClosedState 28 238 (0x8000000000000000000010000000, 0x200000000000000000000005f2200a20c00000000000000000000) :=
(br 107
(k 7 19 0x1ba25c4889918a186244274648691025097a23c6a8d10224bd3444c8c313a374ab1d60274810ea324399b23d8c31ba334468bd1a22ac4a96e18611c668d11561862ac438bd0c42ac99146224468dd12a568478c91a228cb50d118a28c558cb1d6364af)
cert_29_75)

set_option maxHeartbeats 8000000 in
private theorem cert_29_77 : ClosedState 28 238 (0x8000000000000000000010000000, 0x200000000000000000000005f2200a00c00000000000000000000) :=
(br 89
(k 7 17 0xd51ae18a20cd91720f23ac4e86c9ae33c910cd126468758b92241aa37475986364558c717233c449320d935c658758751125e87f0f61ac5b8b91ba5083547912235ca90659262845e8eb1521224e85d1aa35cb507596e354a30dd0bd30c458a11ae28cad0d90dd19e658d50d52ac32c6e942196758ad0dd28c9f)
cert_29_76)

set_option maxHeartbeats 8000000 in
private theorem cert_29_78 : ClosedState 28 238 (0x8000000000000000000010000000, 0x200000000000000000000005f2200800c00000000000000000000) :=
(br 93
(k 7 19 0x344af1960cb1a25787d1d6548910d519e2f4951ae0890c23ac4887f1321bcd118633c2bcb92ac19223c338990e630c8b18a2bc2bca9172508648ab1322f432c911d6156508c32c422c6296e28c22c5c8cf2cc264508bd1665a8dd)
cert_29_77)

set_option maxHeartbeats 8000000 in
private theorem cert_29_79 : ClosedState 28 238 (0x8000000000000000000010000000, 0x200000000000000000000005f2200000c00000000000000000000) :=
(br 95
(k 7 17 0x758448c53246c8c30d11ae31c448c52743446192a186314488932b42747596e1a22dc4e8cb2a422c3987b1961964a8c716a2b43f8c30c3264b905510a2d4398c31520cb21c428b52746c8c716e3ac3acad18a588638c90e62d4498eb18a35cbb04c9a23644e8c51861ec448458bb2542ec910b5186224933543ac5b83149d11e4885119a3543d8891762a4b3)
cert_29_78)

set_option maxHeartbeats 8000000 in
private theorem cert_29_80 : ClosedState 28 238 (0x8000000000000000000010000000, 0x200000000000000000000005f2200000400000000000000000000) :=
(br 83
(k 8 20 0x1d632c598950af2f4338911aa1a2668a10cf1aa3acb90b91421a4458cb1324f833c689722f44a8668bd32cab0dd11e25c6a8eb1721d64f85c8d50962846e8344a1264ab2c41b42089115220c4c8b314224c518bd36413e548b116a2f4688d51b22e4c90c913a2d4518cd1d63645989911a1f46e9ae10628c6b8648da0ec3446c956374364498c91164f8649625685987513218c438cb1ae2f4264ab1ba5d8648991522545e8a31622b46c8931963acbf)
cert_29_79)

set_option maxHeartbeats 8000000 in
private theorem cert_29_81 : ClosedState 28 238 (0x200000000000000000000010000000, 0x200000000000000000000005f8e05021a00000000000000000000) :=
(br 60
(k 7 18 0x6d95a32c324751a20cd2b46589715e33c550cb15a15c3b88b12e27c618688c3334648ca0db334448c91421ac4996e2ec33c8d0668af17e2c4469b633ca506595a1d44286891a5e8618618ce1dc3444787d1944285e8e229432c8d16e6e8c7)
(k 8 19 0x2b45b86c8bb19a33c9b0d11b23743442dcdd23c8d0751322745d8cf1ba1ba33c9f05d96e449961ba3345692619e6183745a8668da244638bb32c6d8d11a413e25c3b88b18e2eccb0c315636c4995a418558c31ba31c5786d96a34436c6e89d15e234448c3196569020e21fc4484d04f99e204388ca1963e86c95a3746d84f8710c61fc6d94231c364af176344bf031c479965a8ad1b625c11627ccb19a374870cb214b104c89d0b22e44f88d12e6586d8dd10e24c3f8d10d127c6c95a1b25597a1722ec5e8364ad2bc2745a8b727c488c709916e5f82bcad3442d4b13241b6092264af1ba2c45c8831120931dc419862fc19ccd1b25683388b13a3645d8dd2dca5))

set_option maxHeartbeats 8000000 in
private theorem cert_29_82 : ClosedState 28 238 (0x200000000000000000000010000000, 0x200000000000000000000005f8e05021800000000000000000000) :=
(br 81
(k 6 13 0x5e8c919614a5f8bb16203f932234bd1b26e85f8872d44b85f8dd16a30c6d8d127c344ab0b11ba1a26d8ab334374b7)
cert_29_81)

set_option maxHeartbeats 8000000 in
private theorem cert_29_83 : ClosedState 28 238 (0x200000000000000000000010000000, 0x200000000000000000000005f8e05001800000000000000000000) :=
(br 89
(k 6 17 0x11636c3c8cb1320c91b6204498cb334b70cb1764683c9ba06196e1bc3e89b0fe668a517e2d42e8bb17a3449d1561a2374c7)
cert_29_82)

set_option maxHeartbeats 8000000 in
private theorem cert_29_84 : ClosedState 28 238 (0x200000000000000000000010000000, 0x200000000000000000000005f8e04001800000000000000000000) :=
(br 96
(k 6 14 0xbf16e6d8cb13a13a40827cbf1b6234cf0fe1ba1fc5697a17a6882f4db19e32c6895e0bd15a658cd1ba36cb10cf13a334689720bf36c588b513a2846187f1362dc5e8b908f33ca5)
cert_29_83)

set_option maxHeartbeats 8000000 in
private theorem cert_29_85 : ClosedState 28 238 (0x200000000000000000000010000000, 0x200000000000000000000005f8e00001800000000000000000000) :=
(br 98
(k 6 13 0x5299a364438234cd14a598c719e324b70c91a22bc5e8c318e568648d10c91b2578791865185696214a33c588b916620cc1)
cert_29_84)

set_option maxHeartbeats 8000000 in
private theorem cert_29_86 : ClosedState 28 238 (0x200000000000000000000010000000, 0x200000000000000000000005f8e00000800000000000000000000) :=
(br 84
(k 6 18 0x5b8770b717a6c8c90cf25c2f4871362ac688b31b60ee25c688931663246c94a0d11b64596a0db30424c688f22e44e8d9106244dd0499161e42dcdb1721ba4e8c112226c6895a182214648db12e588688bb19e628c7)
cert_29_85)

set_option maxHeartbeats 8000000 in
private theorem cert_29_87 : ClosedState 28 238 (0x200000000000000000000010000000, 0x200000000000000000000005f8e00000000000000000000000000) :=
(br 83
(k 7 15 0xaf1863145c8833042f426ccf0e230c3b88932c0890f65f99e2e4628d11ba548bb0d10c530c529661ba1c4448d11262342243e87312623cb10dd1a25e8b90b91a2374c30cd16a23c428650b21f4448d92cc9f05e8dd304ab1b61ba30c408891163444d86896636ca3)
cert_29_86)

set_option maxHeartbeats 8000000 in
private theorem cert_29_88 : ClosedState 28 238 (0x200000000000000000000010000000, 0x200000000000000000000005f8c00000000000000000000000000) :=
(br 105
(k 8 27 0x1b62f44689b12e2a4628498dd1b62085d1863a825cbd18232c4d88f15231c5f0618db1323586d8bd1a22e89218a488a719e14e33c638f215a2f4bf0cb0ad17c4c9620bd1262ac6d88d31c538cf22c1a21dcc517e2644189b196374478db06297a32c9316222c539461822b43b8a7196448344bd11e2ac4486895226c608c31623246d8bf19e29c9f0dd1b63446790e0ee36c6e89f08a1b44089311221c478a718629467836caf10e27c4d88f14a30c548a719e3a8cb2141a23146097a214478c71962644f8891b629cb30cb166294678bf1b6324b7)
cert_29_87)

set_option maxHeartbeats 8000000 in
private theorem cert_29_89 : ClosedState 28 238 (0x200000000000000000000010000000, 0x200000000000000000000005f8800000000000000000000000000) :=
(br 106
(k 8 27 0x2f44c8d10b713226c658b31ba5d8688c70b21744c8c30861fc408bd126364ad0bb05d0d42846891a1cca915609313632c6e8b31b22a4bb0d918a344ad0d91522b45d0b318a2b45083c9b21746110420c568568fa284478d11ba528638cb15a284314b70bb23c2387306f1562dc5d0cb3649114e15e24c3e8cb0c715e568d932416e31cad1ba30c598a72d42ac568a717a668628639423645d96219a2dc649820c52b44d8811a21e4458b30c525c588a719a448618831622842cc628fa19a448dd19642824c6189d0f2568910ad1ba1bc6395215a5a8b119a2f41d46385917a578c90c92ac0b2174468212745e8ab14225c5a8c92cc608488b129c9f)
cert_29_88)

set_option maxHeartbeats 8000000 in
private theorem cert_29 : ClosedState 28 238 (0x10000000, 0x20000000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
cert_29_3
(br 112
(k 8 30 0x32c5e8870a72244d89505596e2f45f8cf18a1ec3348f12a28c6590a14e21c67922182244438cf18a1ec6892e0d11962acbb19e1ec5e8b118621c538891662549d06090a2f4a90ab19e2fc3d88910e30c6890217a2c4db1421461cc5989b19222c3a93e1823446286697a1a24c87518621c3d89b15604b9d228c6199a4e89f2bc32cad17206790e29cad1462444d89f0da1dc5c82d8ce3045d83509b13e29c518a91821e45d8ab11421c678bb1d432c850ad1724b86097a3342b4a10a917a304831626c823ccd1b22b44f83a9821b25c8c91fc2c45689f17e30c6d96a0af334598d919e1665d8598cf2742ecb52942c4568c91226e8d7)
(br 108
(k 8 25 0xbd19e1946392e3744c8ab04b8c72e4478b31461cc37463897244510bd18e344588dd1463e8790c710e2cc678df20c5b8144588b92ac3e8a91ba4d8678b33541a237c6392e3a45983c8b317231c6f89111a558dd294374bb0bb1823443988d08b156344469361664889d15237c5c8cf1ba5086a8cf13e2e43f8bb1ba1aa33c4e9061a22ec6e8f21cc508b306791620c598dd21c2cc638dd1524d97e0e91661bc9b1422eccd05b8cf1cc2dc2b8c11762fc9b048966438770ad1821dc8b0cf25c4e8dd15637cc909b04d95a2c45f98e2443b8568b31622ac9713e1d2304598c72942cc5590e07d1243a8470cf22c850ad254d306591e1fc4d8478bf1ba26c6090628c4b86e97617626ca114a136648a92d43a45a87115a37c6e8bf05588a2b4749721ba2e4588bf2841a62e48b142488cd17617e4d86e946538e7)
cert_29_9)))
(br 116
(br 112
(k 7 20 0x892dc5f8a511e1fc5d89d0bb2ac6a8d11c666828ce719a2ec4d8b918a14626cbf1663246e98217a13438cab0f61c64388b15217e28c478e718a4086290624c6589914216a314b113e3745395e36c17e498cb15e2dc4f8bb12e2b4334a518219a2bc5f90a36cd3)
(br 110
cert_29_12
(br 109
(k 8 30 0x1161d43289b1924686090a11a3c8893ac4b87597619217e4687129415e29c4489b12e2145d9d63e817a458753ac991a631c34c950c73541565e8c71726c8638639561fc4d8cb17e25c608d320c1d64689b17e33c538d91aa31c364758c713238c4d952568719620bd176528e316226c6589712a33c698c71ae5b8568eb1522f45288719e17e34cbb0ad1e46b84992e0bf124718bb2bc6585b8a53648108b17e304438a512e2bc658b71a638c9f09f17e15e2f45f9d62dc6484297615a35ca91962c435cb91b2354a10eb182598194bd18e35c588d31aa518698bf14a21c4d8a3182324c5)
(br 108
cert_29_14
(br 107
(k 8 28 0x1a230c698eb18e2485f0ea0d319e4a8d12244185890e1a234c6791e0d3186588d51a24b863875192344930c70c70fa344b12042b4688e711226c679161922543ac9719e344609660f620c3a88711a2fc458ad166204738c91a64e8588c119230c688e728419230cc716639c6a94616634c6893211633c2c4eb12a5282bc7398230c598d114632c5a8c9142538618b30de2bc658c913222c538a51a2558588cf13a2ac508a51325b8638cf0cf2744b89916a18e598a71aa5c8344970ee2c45688d12a2846489d2f42b4e3)
(br 105
(k 8 28 0x1ce5b8b91aa30c5d8bf2942d46887f19630c5f94e1843b82e8811d63545387519e5484798e0c232c408c72ac23c368750d230c408c719e3546691219e2fc558a51163545a8750639ce4482d4931ce5389b23414a5d8b7156224538c316a31c9505f9761b43b8c70bb1f43a88911a29c9909319625497024c5b20413c538271164d8d10f618e558eb2b429c348c71323345d87715219e2ec4c8c710632c8904999a124468c72545a95e0ad17e344930bf2bc2fc579321aa3b8568d12ac6589b2c42fc6a87117220c4c8a50bf21c6185788719a4a8d10ab1aa294a731414e7398219a3443a8cb1322c424cc516a18a2d4a70e715a30c588c517e5285a8a50fe334b727c31c4a85f19a26c6289f10616a578770cd2fc538c31aa518738cd09f1d626c3a88933c6282c44919a4a8678c52e4314538b91dc2b4738c319a45829ccf15e2fca9196428e5)
(br 84
(k 8 27 0x5885586d11223c588cf32c7188317a1961842082290220c588fa1c65682bcab1c6628729720bd1c624ccd39c394d10972d4538718e714e394418751a2234559822ec15e38ce70933343586a85793a558bb12e2e4608b531c354558d10ee21c5a8ad18a31ceb0cf15a0cd33caf1761aa638c10c739c29c738bb2f431ceb2840de29ccf1062b4408cd0cd2f46383a8cd1024c85e98a2c4bf0e316a29c5d8d11623944d8d528c08f234678990ee224cd0e519e38cb91a22c432c7297e18e508bb0b518e7596e1262ac428bb1ce1ce6a8e30eb314a5)
(br 83
(k 7 22 0x6a8cb1861cc354890e3294688578c32042d48715a3144f8628c92ac324619667286185d8e31ca6482f4c91a2528b516627c558c530414a4b86d18667819e458971aa32cbd16a196304b30f221c478c318a1861dc5e8c52943549906a97a314af1767586a8cb1a2304568cf18a5f822c4f8b51a221ce505d9a2324c119e1822d4af28415a39c4682d0ba678c91aa5c8398e315e30c3e88f17e1ca6285e9d6354a3)
(br 96
(k 7 20 0x508bd33c30c678bd1062d49f067986528a30ee2fc3345f8d12ec38c6786516a578418751462744f88114a2b4598cd1a24b82f42b8a22cc648b50e31362ec3f8b52bc2bc6d14a3444192a0a1192718d113a27c669ce106558618a512e2f4358771ca28c4189f17e2acb10e31462743a8a10e32342c44692a20430c6f1662fcc708515e39c71873962254528eb31425c5a8e518a1dc638e31ce2fcb9)
cert_29_25)))))))))
(br 115
(br 113
(k 8 23 0xb71966385388f16e2ec5885518e284c10c51825684f8a51c20b723c5383f3045c8bb2142b4598bb1962c4308608c626c708cf1b6488ab0c70ce2ec5884794226c2fca51b65a826c7098e21c5d8609422ac5389f1b63247f0fa0bf18e2c4c113e18e5686389f214538cf0f24e829c5d8e226c5b87d0fe2d47087093e2ac598db28c36c6488d13a2cc2f8cb09510e36c8f0c7314528274c12c47086593e2aca90b111e30c384c714e2ec4689b12a2ac6789f17236caf1ae05a8a3324468b71062244991e2ac5c84786d0fa3247f09527c578cf1ae698dd)
(br 107
(k 8 25 0x2ec0f25d92a29c678811a200d1e46085d93230c610c11d6314448ad19e294538c31b46d8334688cf1e4609220c12c42546894a29c7f0bf1562dc618ad19a4586d94618222c6d8d11ba384870eb18a3443146e976176669421763344089914e14c658c31463ac6d8dd2142946a8b70ab0dc4d86d90a28c12a264bb1b63f88912629c304a11a2374830628e1304668eb14636caf0cd15a2bc5b89514e176508b114633c6193a162304688bf15e26c708a516e26422c8118a28c6d96a0d516e2746297633c688bf14e2ac568dd1b65e87596617a1f43f8cd16a23c438930b316a4c84c91a26c578098569661dc458870c2488a310a3acd3)
(br 105
cert_29_27
(br 109
(k 8 27 0x12629c2948b10e18c3c82b48b23c324850fe192468c51a21be394638eb1ba3445f8bd0e6488324658d1176249620bf37c23ccb0bf0d224c6595a5486f8d51a22f4950bd10e30c6e8d5192344759661ca37c618bb1964c832ce517a22c5986f8f231437ca91323acab07289215a4587f1aa4d8728eb14e30c5d8bf0fe5c83ac7295a37c5889b156578638bd10e30c3f88510632c458af1522fc688689d62cc5c8d520437c6a8e527c30c468bb1962a45389b11e0dd394991d63442b44d8d12cc32c9f0cb37c6a9461161fc3149113617a518bf1522cc6e89f1723246a94218e2242a8851be2c45c8d11aa3acb7)
(br 106
(k 7 19 0xfe1e44f8bd19e122558b91962cc374508a71662b44a8d10fe2e4a90568b13ac6f8cf22c1667586f9522643ac6f96226c5f8b91ba5d8758a717a2a45c87918a2642fc538c52ec344508370da558dd1be608304eb324083254368dd17e29c6297634427ceb1361d64788b09b18a5595e1762e45089917a33c478ab1522bc6f8c93340e21fc3792a10c318c50ab142314479521ec4f8810cf15e3345d91626c204eb0eb2cc2ccc91ba32c85)
(br 84
(k 8 21 0x5f89308f0a624ccb0df15e24c9f047996384c7023c6399a394cb31432c6e8304639963849f1be588264931621cc5f8d11c23746396a1ba31cc90cb04c9962fc649ca0cb3946396a20432c3a85f1a24885b0bf37cb30cb10221c32ce519a458394cb0cb304478991be12a1d4488c733432c258af1a22ccc52ac5e8478dd16a224688bd0bd1a26085e9561823846898e089304cd28c3846888d0c73244f8b30ad2d46f8cd0df182374ab18a508638c115e21c6f8ab1622846e9760ea32c4484194e192458659621be2b4689260fa1643f88116a2f46f93e244558bb14231ceb0d112623c24c5d9962cc6285d94227c5e8eb2e43442fcb511e2c4648c71823ac37c9503113e324c50bf2e4a5)
(br 110
(k 7 23 0x18e598bd1422446084c8b30c21f4488cb28c5a8689121fc6f8b90b330c27c344b327437c728a320c3345c87f0f61cc6f8a31224985a8611221cc518c90fe30c9b07319628c6f8608cb2445094e19230ca50e514e37c608831862845e9620ce3946089906885924c4c922196518a52ac31c588e517227c304ab1be578e1)
(br 83
(k 7 21 0x3d1563145c8830c22146183c8890fa26c498ab0c12c4709ca1a23044488d0d230c6486092a23c5c86093e33ccd0cb0cb2c4344810cb27c559d60eb32c528831a22e46093a0d1304568c51923844e97a1c227c498e51622ac658cd37c32c3d88d1563ac5e8df1725d8344668c3192608df28432c628bb19259837ce519a32c618eb0fa23c568bb0df19a5e8e10c92cca3)
(br 82
(k 7 17 0x2fcc93ac5595a18e324c10bd18a20c3d8cf1ca24c559be0bb304678df1a2324e10931362fcb506297633cb90df27c1a23acc7132384b70728c91d6568c10e51d6468b730c3241fcd11263ac5a86897a2dc3447287f1124f8bb1be176709461be1a45d8638e1186608b10bf17630cb91362dc9d)
cert_29_38)))))))))
(br 114
(br 117
(k 0 0 0x0)
(br 112
(k 8 19 0x688344c320435c9d0224ad30c8513e3546f84a9b2186364498284df3543646192e26c4e9721462546d86f1622e4c50df1aa27c538c511636cb50d51be5e86c8bd19a0fe6b8d518a37cc10c119a2f44982f86b0fa2e46d8bd12628ca10c11724d8508db182558df2dc1365c8a714633461837c930fa15c619121be2d43c8a914630c4492a3043049118a0a91ec5c8c315e25430ca320416a6a8c51824f97e0a737c518ab182294c906d97a24c6f86f8c12fc518d92cc37c5185198215e29c4e8a32045986092e2943046f9562dcbb)
(br 108
(k 8 28 0xd132c608314688bf11a254cb1825a813a244cb1826194e284186608cb2146e860862992284688b31ba518628dd38c1964e8d11822cc9b1261862fc274719362cc458d10bf1c6498851820c12fca309b284b70bf0ee20c5388d126314688871c626c5a8d71ba548608a110a34435ca32c43245a8dd1ae4c82745388d32c608c516e1ba5195616a1dc628a7132284588dd2b41863783f0fe2b4679b60c130c558b10be3146d8ad2e42e4628ad16e17230c8b13236cbd09915a25c2e86916638c38cbf0bf33c6e87195616e38ca90c12f4374559464f836ca11620fc288a911a2542848b0ee25c0fc6d9261ec568e303a8510ae0fc3797e2b4718db1964885f8db0bf1723e89d15a38c9f1322f4678c93543245e85e9822c46e86d9321723445995a354a5)
(br 106
cert_29_39
cert_29_47))))
(br 113
(br 109
(k 6 16 0x2b431c5f9b233c344618d53043644788719e384b70af1961d4508d11aa3648d15618e3846a94618e324458e114e548679622cc6b835c479aa5d8dd)
(br 110
(k 8 25 0xb70e62146a8790659be5089719e2742b49518a2f4648658ad0f21bc3f87d13a26c6487314224c4b8df36437c6a8d328c3645e8911921925183c93a3845794a09134c6f8cf17a3246c85b95a1924a8698b713e37c568e1112354a32a41962acdf1b25384a8770e21945b8c91722f46886f8a316e4e8a919e3147096214a1844d8d115a354488cf12a1be5896a0950ea244678ab0c632c6a9be618618b719e31437c6992a1a6438b90ab10e2d4628a919e5890212a25c518871525986c8d3196196488488d323c364af09128cbf)
(br 106
(k 7 22 0x2dc598a713634c2592a1be3c8670bd1565d85b8c50c633c558d72a409537c608cf1525e8a7136164658d32bc5a84b89b08e23c508591560ea1bc410fa1be34c5092a1ae2f45591232c254a90d3384679222b41762f8490b623c488a915a1bc6b99208a34c7085d8971e44982ecdf35c2549119232c8505b9a62d4568c914237cd90d91be2144e86c95e30c558c927c1c25b8df14e244508c11a22cc578c30c6314558ad16a324a5)
cert_29_59)))
(br 112
(br 110
(k 7 26 0x1d619619a4c86792220c5a8b117a3ac6295e12a2146a87f16a3ac688cf23c34c579260cd2b46a8cf25c24c588eb1aa5185487910e2f4658a315a2c4b70b714e36c6785495e508699360cb1d65e8b50fe29c6d8b114a3543acb70cb28c6293e15a2c44a8a31aa3445a8d3274558498731961a64e8759421a64b8a32cc648d70a312a26c5588f12e34c324b33043546589d0c513c27c9110e2546887f19a1b65a8b71ae19635cc12043acb9)
cert_29_68)
(br 111
(br 105
(k 8 24 0x2f4678db18a2fc2e45e88919e204af1aa2ec1725e8c91aa35c5d8af1ba36c990bb0f63245b8cf1162046e94a06b9121ac4797a1c45c8c31aa1f4668cf14a3744c8db2ac36c628668db2246485b9ae4285589319e3246b8cd1a253833c6b102112458a719a34414a33c61112558dd2b42f45f8c50a70be3243889518a6a8bb05f17a314af0ad1a24486d8d52045296218a1722ac6a8c51765e8db0ee1aa4b8dd0db2645396614625c4588116629c3d8ab19a24c6e9961b6344478334852cc6586494e2c49f)
(br 109
(k 8 22 0x5d89f09f1a2264758c312e2ecb109719a3aca309f1624a8688871d624c678a31b2538354791162ec759421420cf234268b10e2264508eb186648651a22546c95e0bf1b425c759261144a8d119e192344a72b430c568cf196224688eb20c186508cd1962bc6886296231c2c4ad2043ac3ac8d10a254508c517e2445288915a204668d92a4294418d514e21c5d8af1d6558628d91062fc448cf156234688871d65b81123c86f3344b8a915a0f2508408730d61fcc317e3acb3)
(br 82
(k 7 18 0x7e2ec6786785b1061ec598bb314538649ba25418e7595a17a5b8ab0bb15a254198b317e5c83145688b3245c93e0d724c4083f15a3744a89f1561925c8bd16e176628cd28427c6386d12a2a4538ad17220422cc917a374559b21ba284374b519a3145b8bf0dd2ecb1)
cert_29_80)))
(br 117
(br 107
(k 8 26 0x6d8b11363641e4608cb14636c3e8b52043b8668d922c3142c8b70db1e45c8772340da2045d83b8f22e44696e3049d0c90ee32c5c8db0db2948906c94a3241944493a1f4628b121c14e6d8a3136274648b11b21dc14a304b714e2d4588cb204850bb19a11a5c8b126428c970a51762c4378af1462643e97e34c5685b862946214568d314e5582ac5b99a2945d89d1b2194698b52cc192568cb15636cc70cd13a2e43d8528b72ec628228b216e4986d9022b4658c70c51722243487b116234ab07f132364b116a508408b3116364638bf12633c658d320c192628639361fc4687d1322d44583f8570ca1f45d84f2ccd5)
cert_29_89)
(k 0 0 0x0)))))))))

end Case28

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


theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro p hlo hhi r hrp h3 h16 hx
  have hp : p = 27 ∨ p = 28 ∨ p = 29 := by omega
  rcases hp with rfl | rfl | rfl
  · exact solve_one 26 (by decide) (by simpa [Nat.shiftLeft_eq] using Case26.cert_27) r hrp h3 h16 hx
  · exact solve_one 27 (by decide) (by simpa [Nat.shiftLeft_eq] using Case27.cert_28) r hrp h3 h16 hx
  · exact solve_one 28 (by decide) (by simpa [Nat.shiftLeft_eq] using Case28.cert_29) r hrp h3 h16 hx

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H1.result
