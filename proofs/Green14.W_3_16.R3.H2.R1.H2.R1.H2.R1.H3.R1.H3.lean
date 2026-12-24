import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Proof of Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H3.R1.H3
-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3

def F0 (P0 : Nat) : Nat :=
  match P0 with
  | 32 => 0x3fffffffdffffffffffffffffffffffffffffffffffffffffffeffffffff
  | 33 => 0x3fffffffeffffffffffffffffffffffffffffffffffffffffffdffffffff
  | 34 => 0x3ffffffff7fffffffffffffffffffffffffffffffffffffffffbffffffff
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
  · have hall : ∀ y : Fin 238, (0x3fffffffdffffffffffffffffffffffffffffffffffffffffffeffffffff : Nat).testBit y.val = true → y.val ≠ 32 ∧ y.val ≠ 205 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · have hall : ∀ y : Fin 238, (0x3fffffffeffffffffffffffffffffffffffffffffffffffffffdffffffff : Nat).testBit y.val = true → y.val ≠ 33 ∧ y.val ≠ 204 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · have hall : ∀ y : Fin 238, (0x3ffffffff7fffffffffffffffffffffffffffffffffffffffffbffffffff : Nat).testBit y.val = true → y.val ≠ 34 ∧ y.val ≠ 203 := by decide +kernel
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




namespace Case32
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 32 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 32 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 32 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 32 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 32 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem cert_33_0 : ClosedState 32 238 (0x440000000000000000000100000000, 0x2000000000000000000000000840400800014000000000000000) :=
(br 89
(k 5 10 0xcb30c324cf11a1be4d8658d912a2fc6f95615e438bb0af1b24f8ad)
(k 8 28 0xbb0c65082dca10e2254679b2294324c30e11822343648512221c5b8921860bf1426c8c9114304e108c3244688718a2dc4d86616e324618d21b2324628a110a30c4886190e3c832c648c318223c708df2ac890b71764c837cab182224478cb1863144d8e619e1d45d8991c230c6484d8d519230c790cf1364683046a8d92846194a1823245286792222c3b89a23c5f8df0b51be264609124182dc911922543b8bb1322843488f0c321c398e127432c5b8d51826884286c9563146493e0cf2dc608d51be18633c9b2a430cb904e97e3045c8650e11963c85c9be2644187091a2ac438d528c32cc70a5186344438e111e264608659be3144f8c71923f8708b718e2e46f95a08d3242ac870c91a2488c50cb18631c629122e43445c9323842645c9461aa3245d8c310a4f8708c92a46c95e172314528d512223c4d8a311a3046f8c916a2acb1))

set_option maxHeartbeats 8000000 in
private theorem cert_33_1 : ClosedState 32 238 (0x440000000000000000000100000000, 0x2000000000000000000000000840400000014000000000000000) :=
(br 83
(k 5 13 0x17e274488ad112354638d10d126c314af13e30c30cb3)
cert_33_0)

set_option maxHeartbeats 8000000 in
private theorem cert_33_2 : ClosedState 32 238 (0x440000000000000000000100000000, 0x2000000000000000000000000040400000014000000000000000) :=
(br 107
(k 4 12 0x9b16a508c31c2344568871722c44f8cf)
cert_33_1)

set_option maxHeartbeats 8000000 in
private theorem cert_33_3 : ClosedState 32 238 (0x440000000000000000000100000000, 0x2000000000000000000000000000400000014000000000000000) :=
(br 102
(k 2 3 0x2dc6a8d7)
cert_33_2)

set_option maxHeartbeats 8000000 in
private theorem cert_33_4 : ClosedState 32 238 (0x440000000000000000000100000000, 0x2000000000000000000000000000400000004000000000000000) :=
(br 64
(k 6 24 0x990ae0cc398d71421e430c690c32344f8164cb1864489b1a2384568a30df1ae30cb90cb2fc6a84d8a317e234a919a1a2384c7085152324b10cb16a29cd9)
cert_33_3)

set_option maxHeartbeats 8000000 in
private theorem cert_33_5 : ClosedState 32 238 (0x440000000000000000000100000000, 0x2000000000000000000000000000000000004000000000000000) :=
(br 94
(k 4 9 0x1823145089b0c332c32cad18e364334b7)
cert_33_4)

set_option maxHeartbeats 8000000 in
private theorem cert_33_6 : ClosedState 32 238 (0x440000000000000000000100000000, 0x2000000000000000000000000000000000000000000000000000) :=
(br 62
(k 7 22 0xb71122ac598c719e176364a50ba186388658b7156284850af2643449f1be196244ad1921be3647089913e2b45b8d12a4196558ad1c22cc438b71a2608528ad1820c4538890c92344c8d13542b4508cb35c304488bf0a22a44598a1862dc6299a19635c6c8c918a30cbd)
cert_33_5)

set_option maxHeartbeats 8000000 in
private theorem cert_33_7 : ClosedState 32 238 (0x401000000000000000000100000000, 0x20000000000000000000000d0000000000000000000000000000) :=
(br 83
(k 6 19 0x7121c668b11362b4608648df2444a8b916a27c7482488b34c34c6489513a21c5a87b19a37c5c8b12846e86e8bd1363a4c70dd17e5182ac5c8ca27cb3)
(k 8 25 0xb719c4589d1665f8951d219a2fc5b86693a22c4a9421162a44e99e0d52843b8c72e40b711c6f8670e61dc5497e20c638990cf1548705b94220c911820bb16e508c118e1dc658b92943544787319e136448990b72144e895106244748c114a17e5d8c71963c86089b0cf32c40899162334528bb1525a84289d1621dc4389513210e6086f895166528b517633cab0671162544185c86226c558b50f22945889d142304749ba1ba1ba26c589563a45a97a19e2945c8cd16e2cc6e93e04e92620ca116a2b44a8dd0bb26c1dc5a89517626cab03546f19e338c117e598b10df16633c913241d24d8a119e2244585a8c724c488ab0dd0ca3f84d93e254142608e91362fc870c11d21322848712a1fc8f04a95a304748b504e2c43c86091e0ae388cb214d3))

set_option maxHeartbeats 8000000 in
private theorem cert_33_8 : ClosedState 32 238 (0x401000000000000000000100000000, 0x2000000000000000000000050000000000000000000000000000) :=
(br 115
(k 0 0 0x0)
cert_33_7)

set_option maxHeartbeats 8000000 in
private theorem cert_33_9 : ClosedState 32 238 (0x400000000000000000000100000000, 0x2000000000000000000000055a84606000015000000000000000) :=
(br 116
(k 6 18 0x19a31c4c8750b51843f8ce18e3348b0871924e8668c721431c6689f0b22dc368a71aa488498d528c0a119222859126668c711632caf1a215e1fc45873172274588a31a231cc10d11822bca905b99a528db)
(k 8 23 0x668c70c739c2646a8668a2254478ee0b931ccb04a89931cd10cb1c65b8ce0a30f629c598b113620c618b731c669161c63446590a18e18666821cbf19a354419a21266493a0738ce638cd0e70b33344593a5480a91623d86b0ee23c5c8e7354cd2846d8638cd1b639c3d86593a22c32c6d932244618669a220c32c890669aa548354cd284334c92bc20c5a8c71b62346a8b30e71ec2cc0c8330ae22c5a90e10e538b10e710e2cc6a8570fe2d45393e08739c5a8db1663886a8db22428c7196e0ee2bc738991c6668738370e62e4288af10e274418b523c1b6578c71462dc59952091354658cd2846498208b1aa1544698e0d119ccd0cd172598668b31062fc4393a36c18e5a8cd1b63444195e0db2bc2a49f0fe31c5c8cb304126668cb1c65094a0469722243a8b31b66588503391230c930db1722fc4689129436c668b92a436caf0af1b6438428752dc0b930c6586f1162942b1262cc264cd284df))

set_option maxHeartbeats 8000000 in
private theorem cert_33_10 : ClosedState 32 238 (0x400000000000000000000100000000, 0x2000000000000000000000055a84406000015000000000000000) :=
(br 93
(k 6 19 0xa91a23348b07498e334418b31a2254618db16e2a49d0d117e1ec598991ce338468e714a578264cd19636c548d123c4f8459c61462bc598e310639c658a51be60816e6693a37c578e3182344c9)
cert_33_9)

set_option maxHeartbeats 8000000 in
private theorem cert_33_11 : ClosedState 32 238 (0x400000000000000000000100000000, 0x2000000000000000000000055a80406000015000000000000000) :=
(br 98
(k 6 14 0xbe288b714637c36c5d89f2d4438bf05a94632c6f8b30663a45f8ca0cd10e2945c9824685a8db29c648334450be29ca10a31663a4176668d52346486694e344af)
cert_33_10)

set_option maxHeartbeats 8000000 in
private theorem cert_33_12 : ClosedState 32 238 (0x400000000000000000000100000000, 0x2000000000000000000000055a80404000015000000000000000) :=
(br 85
(k 6 14 0x344508b50b7196488bb1b618a2245d8cb1b6578e910e1d22eca51922ccc105893a22c57899142294598b71763a4df)
cert_33_11)

set_option maxHeartbeats 8000000 in
private theorem cert_33_13 : ClosedState 32 238 (0x400000000000000000000100000000, 0x2000000000000000000000055a80004000015000000000000000) :=
(br 94
(k 6 16 0x6593a6f83349d18219a488b91cc4f8618db29c334e718a0df32c718c51a2304671360c3274338c11ce3a44d8db2a43345489118a36c718831be5786f8991c62e4304438cb284578c913639cb30c11962e4c7)
cert_33_12)

set_option maxHeartbeats 8000000 in
private theorem cert_33_14 : ClosedState 32 238 (0x400000000000000000000100000000, 0x2000000000000000000000055a80000000015000000000000000) :=
(br 86
(k 6 16 0x1963445c8c91d227c5981664388d39c5e8b11aa2dc4d8b91d2344c71b61922e45e8e91b66f8658d11b62fcbb)
cert_33_13)

set_option maxHeartbeats 8000000 in
private theorem cert_33_15 : ClosedState 32 238 (0x400000000000000000000100000000, 0x2000000000000000000000055a80000000005000000000000000) :=
(br 64
(k 7 23 0x560b44a8511222643a82290e2b415a34926186518c51661aa3248d1b62acdf06715e2845889d1ce3547199a19a6886684915e16a36c558e60b3274338af24436ca91ce5e85f8b51861be38c8d1ce1ce568d50d5132548739622f4c70578b309a324478c513e1bc2cca11223444d99a2f4588a715630c658db3a417e3348b13a19c5786f98632436c649d22acbb)
cert_33_14)

set_option maxHeartbeats 8000000 in
private theorem cert_33_16 : ClosedState 32 238 (0x400000000000000000000100000000, 0x2000000000000000000000055a80000000001000000000000000) :=
(br 62
(k 8 19 0xad1321bc6f86f89d15628cb306898e1a2428bd07398e668a20c937c5b8c70ab344618da1be28c638669322c44d8ad1b6448738a114634459833445214538ad18e1ce588df3042f4688638df304a50468a331c6f8ad0df284648db38c3046f8cd0a2224528324452bc2bc6491a2f47198a045244688b10de12c5284f0461945686f9422f44d9960df19a508931ce19c6185589f12226c7390a344638cb35437c598c91ce2ec3986f8bb2b46288b1c65f8304c91b620c36c5591a294304d11862fc588d518e32ce9)
cert_33_15)

set_option maxHeartbeats 8000000 in
private theorem cert_33_17 : ClosedState 32 238 (0x400000000000000000000100000000, 0x2000000000000000000000055a80000000000000000000000000) :=
(br 60
(k 8 22 0x7d16a2b4e732c748db0cb294344a116e21c6a85794e6082acc30c626443820c5f9866a8b71b62b4749be0b71a22bc488d51b6608df1d26287489b0ca1cc3a49d0d5136508990db244688c118a38ccd032c528db2d4569be1c636ccd0b515a2fc528e32a42bc5598a39c5d9021aa36c3a44999a30c3a46a9be1be36ca50619be3346087510e2bc73942146629720af1522d44f8a70da408b70e2244738c11c62ac5d8d132420c32c930de1be4386593e1be5586f85114a618688af13220c71871912324950e91be538e70619be2bcb918a5e8c7)
cert_33_16)

set_option maxHeartbeats 8000000 in
private theorem cert_33_18 : ClosedState 32 238 (0x220000000000000000000100000000, 0x2000000000000000000000400000000000004000000000000000) :=
(br 63
(k 5 19 0x529b224c618d711e2445483394215a3a8569722bc2b46298232c69818a2e8923048d1be1be688c9)
(k 8 32 0x17e33c628b916e34c2c4970ea31c25cbb0d21e41c233c6492a314890b119634c8506596e2c425c8b10635c8d0ad17e37c5d91e11a324910cb0bd234388e11822b4af0628b931c4886f1c234c4789719e17a578d71be4d86b88b15a34c708cf1621a64293e18a15a428af1be5186f8bd1c21c25688d17635c2b49f28435c4f8bf1162c44d8e117a32cd90c11be27cb308b1a625c378a113e33c7085091a16e5f8bd1662bc6f9560d722c6f8e11923046c8bf09117e5b85b8af1be2fca3294314528bd1562cc678b117637c6b9521be1be2fca511a27c478ab18e384a704999e2b4708c918a31c31c8b12e16e37ca314a2e43149b0e129c33cab1b25a85a8c516e2fc578a51962e45389f30c2bc4288d18a2cc638c906395a4f8d30df254538c30c118a2f45194a364d106b8a72c45f8a9186364344a518e2dc15a2fc2f8ce22c1a23392a5a8bb04696e2b4c90ad14a2cc6389b3142dc528ad38481))

set_option maxHeartbeats 8000000 in
private theorem cert_33_19 : ClosedState 32 238 (0x220000000000000000000100000000, 0x2000000000000000000000400000000000000000000000000000) :=
(br 62
(k 6 16 0xc70bf18e37c3894a234328b50a52146286f92e1b26b86f8b51ae3145e89f1a218a118d92543845a94e182648cb)
cert_33_18)

set_option maxHeartbeats 8000000 in
private theorem cert_33_20 : ClosedState 32 238 (0x200000000000001000000100000000, 0x2000000000000000000000430aa8000000000000000000000000) :=
(br 115
(k 6 18 0xc90d517c2888b1561562cc628d218237c6a8ea18a324bd0db2b436c6893a1665086a8af16636c314c90db1aa189021b6324bf0af142528598bd17e29c648db1f46186199a0b3354bb)
(k 8 22 0x6299236c1b66689d192528324cd1463487496616e12c519020b71d24291a1a230c9f0649d25782cc618648cd06c188ee1863444789d1061bc668c21d24f89b0cd14a4484d88f12e254378891a24684a88107a234b73543642bc4f9aa18a4088b0531d220ca50af1a24695a0d227c418951b61aa2a871116344468668d11b6408334e92cc6c9ba1aa29c468b91661ba314a51922aca90668a115a6a8af0c909627c6914619a314510cd114354578c92945388d1521666e8fa19a21c6e8308c90ee3a46e98a16627c458dd106388a71520e9354688ab14e334548dd2345c97a06c96e13a2ec6c8622f4770a10b71d23a8ab192448689465f8688314a716e36c7509f354418ad0d52943746a877152234bd0b7324224518c91a25f98215e214498a11ba354558c30d12345f8498c52f4374a70bd17e354b30bd112254548dd14e23c619723a4df))

set_option maxHeartbeats 8000000 in
private theorem cert_33_21 : ClosedState 32 238 (0x200000000000001000000100000000, 0x2000000000000000000000430a88000000000000000000000000) :=
(br 101
(k 6 19 0x1ce3549f1b21b22c88b12a1165987394e1d439c5d8fa166748af09d12228c578830de1f44488b1b22546a9ba2842344595a37c0ca538ad1aa2ecbd0c311a37cc1)
cert_33_20)

set_option maxHeartbeats 8000000 in
private theorem cert_33_22 : ClosedState 32 238 (0x200000000000001000000100000000, 0x2000000000000000000000430a80000000000000000000000000) :=
(br 99
(k 0 0 0x0)
cert_33_21)

set_option maxHeartbeats 8000000 in
private theorem cert_33_23 : ClosedState 32 238 (0x200000000000000000000100000000, 0x20000000000000000000004b3a81c07000007000000000000000) :=
(br 104
(k 6 13 0x598b50d51d25388f1361ba19a618b518e528244498a50366a95e18e2bc5d8cd1a45c8214a71762d4668dd1be4686a92a1d24f82485f0ea1b44e89511a27cc9)
(k 8 19 0x13e588c708b13e5a86590a05a996458af11e4687496616231c5b88d3145d832cb116e4a829c9f12a37c5a82e986314438bb0df1d22bc4f9624e84e84e8831c4314910c71be5884e8970512c44686f16a4482ecc51962444188d16e4a9aa0e931c18e658dd18a28c4b96223c3b8578c31d22d4d505c8b531c5893e0d52c44a8871ba27c5d966508748cb1662746289532409d32c508930ea2144d8b127c5a8c505d96e3146a86f16a3b83145b8d51123389d0e22e4a70b516e314950629662dc970da668374b310e25c4d8b517237c628af16e1663a46e9760bb354c708b1863347486e966508598c53240bb354b31be14c588c719220c5c92a5282c44f86b32c528bb18e2cc6286a99a09d2bc528bb0c5334588cb3a422c5a87518e18a31c9119a2543a44b8cd1062546396611a2d46294208a2cca537418a578930c52cc4f8b532481))

set_option maxHeartbeats 8000000 in
private theorem cert_33_24 : ClosedState 32 238 (0x200000000000000000000100000000, 0x20000000000000000000004b2a81c07000007000000000000000) :=
(br 108
(k 7 21 0x29ccb1462043a8931aa0a32946a98a25458832c5393a18c29c371644d8970d5126186538851222c42c897136478870628a72742745890a2945184e9222543288712e598d10b71663344f8b51723446e94220c32cc906a8ba374bb)
cert_33_23)

set_option maxHeartbeats 8000000 in
private theorem cert_33_25 : ClosedState 32 238 (0x200000000000000000000100000000, 0x2000000000000000000000432a81c07000007000000000000000) :=
(br 115
(k 8 22 0x618b717631c670cd18a4e81645088f18610c3589318a588cd22c31c588c91664f8d10df1424386184a9661c45a8b916e32c8504a9aa37c3a8b113e22c618c72bc24c5d9461623146686a9a22541cc598b927ca70d110e30c6f8bb12a284638c90bb28c830629622e4668d50a11624f82c92a344648fe1a220c51868916116508c312a5282887518a18a448599921c432c6a8c50ce2d4638c6254668b70d519a2d4688c916e314590df18a6186a8b714a30c628cd28481)
cert_33_24)

set_option maxHeartbeats 8000000 in
private theorem cert_33_26 : ClosedState 32 238 (0x200000000000000000000100000000, 0x2000000000000000000000432a81807000007000000000000000) :=
(br 94
(k 7 20 0x1a22c4468b518e16a2746394e1661bc668bb204334738831923888513606f24c6499614e74829cdf19a1c4428e92e40bb19c4e96622c5c8c71d2628658c716a1c4628d11726e8638cb13e3744186a91a2e4748c528418a6f8e92943445c86894e0970ca4d8a73a4638629ba294af0d510626c6586f97219627c639420df3245c98a15e6e9221d229cd9)
cert_33_25)

set_option maxHeartbeats 8000000 in
private theorem cert_33_27 : ClosedState 32 238 (0x200000000000000000000100000000, 0x2000000000000000000000432a81803000007000000000000000) :=
(br 86
(k 7 17 0x31cd11162ec3746a8910af344590c921c2ec689d2192478748d51ba344344912f437c748d52c411e5b8bb17a374d90cb3341066389d176234458bd1b22c46f9421d23344d8c93143746c8bb1aa5186f8531721ac6e84194223c2e4b71d2528324c715e3546f8831722f4478b712628ce7)
cert_33_26)

set_option maxHeartbeats 8000000 in
private theorem cert_33_28 : ClosedState 32 238 (0x200000000000000000000100000000, 0x2000000000000000000000432a81802000007000000000000000) :=
(br 84
(k 5 13 0x5b85d1661ac6e8951be2b4748c91624e85b8e71ba2cc8b)
cert_33_27)

set_option maxHeartbeats 8000000 in
private theorem cert_33_29 : ClosedState 32 238 (0x200000000000000000000100000000, 0x2000000000000000000000430a81802000007000000000000000) :=
(br 109
(k 7 20 0x648d10d11ce298dd0599be3746386393625c5c8ba13a2bc8113e1d26c8748df11a14c490a50c31923a87491a3747112a0921be344750e92e46c90a0c91a26f91e1ba518578930be28c4b89f08b15e3446f8e913e3749b16212e39c8f2b42b4cd047881364428c31ce29cb7)
cert_33_28)

set_option maxHeartbeats 8000000 in
private theorem cert_33_30 : ClosedState 32 238 (0x200000000000000000000100000000, 0x2000000000000000000000430a81800000007000000000000000) :=
(br 85
(k 7 19 0x3343a46a8c93442746111623c354b50d517a36c4588d1765681aa4b8ce22c4e8cd0cd1a24d88d0fe6284288f1162a46d8d92dc166748b516e6e8688d51165182f4d11d2374599be17a20c6e8b319a1aa4f8d9284334498831021aa598851be36ce70c519217a688689362846e8d92bc37c5489f16a39c354cd1b2374c30d51d21c43f889122214278d919a0cd3549d0d93143348f0d92dc738748d130c21c749be36ca7)
cert_33_29)

set_option maxHeartbeats 8000000 in
private theorem cert_33_31 : ClosedState 32 238 (0x200000000000000000000100000000, 0x2000000000000000000000430a81000000007000000000000000) :=
(br 95
(k 7 21 0x6d831cbd186408cd10a2244882f4df1963a43a4a92742146d8d92dc1a23a4448c719c1d45b85b95230c9d29432c5b92a16a36c689ce0cd3a45b88b196508598d1102294a306c97a2a43f8344bd1b22dc5493a1b2448a11461d22dccd2ac26c6f97616e284408590fe2ac528e710628c7495a0ab19c21c5e93a2ccc909d0e628c6f8851ce1a25a8cb17616e6686695a3248f0cb1b2374568a51423a4b1)
cert_33_30)

set_option maxHeartbeats 8000000 in
private theorem cert_33_32 : ClosedState 32 238 (0x100000000000000000000100000000, 0x2000000000000000000000607e8000f8000fe000000000000000) :=
(br 68
(k 6 17 0x314c916230c4689f17a2fc3946913616e2d4628e518e2cc518bf3342444d85986f3345d0b717e0ac2889918a528458a312e2344d9c60cd2844c89f14a19a4e8669467385f8c91866082dccd18227c3989714a32ce1)
(k 8 21 0x2ec9716a1b4738a10d25e83c85d93a28c9f0a23443445d8658a3274a504e93e1e45d8931363244b96638ccd08f0cd192348b30c919a344970c51dc5f84d8d108f1ac5f8de0cd1a22fc971722b89f0cd0de27c5f8d10b317626c5f8c90de348520c91a24b88d0d617a4f85a94a1f816a4b9962e44d8c519a344550bf16626c688c506596a2e4669161385c8e31925082dc6884e8d62f8790f4519ca09317c5c87309f2341ce689422d4648c53042dc38c9f14626c5f8b30e51824888f30c28430c648b3162488458b51822e42a84f8a3166348c323433432cb51423a8468ee2fc2846484f96a2fc9d0668d21cc5f8c912230c299320cd04e458551822dc2989917e49838cb91622cc5f92e384c7))

set_option maxHeartbeats 8000000 in
private theorem cert_33_33 : ClosedState 32 238 (0x100000000000000000000100000000, 0x2000000000000000000000607e8000f80007e000000000000000) :=
(br 67
(k 5 13 0x6089f39c5b839cc7314278a50c92744785d97e394688e1)
cert_33_32)

set_option maxHeartbeats 8000000 in
private theorem cert_33_34 : ClosedState 32 238 (0x100000000000000000000100000000, 0x2000000000000000000000607e8000f80003e000000000000000) :=
(br 66
(k 6 14 0xb30cd17a2f8739721ca3344c89716a30c2cc629722e8a50c510e2345a8c318e2c430c528cd3944d0bd13e30c528d138c2fc3b8a510e7082fc4c8b51c6668d118e498cb)
cert_33_33)

set_option maxHeartbeats 8000000 in
private theorem cert_33_35 : ClosedState 32 238 (0x100000000000000000000100000000, 0x2000000000000000000000607e8000f80001e000000000000000) :=
(br 65
(k 6 17 0x16a1c61244b8b90c71723045887a2cc368cb27c16e7297e18e304588b31961ca5f86d122268c905a9963444d88b1663046493a23c31c648d139c708bd)
cert_33_34)

set_option maxHeartbeats 8000000 in
private theorem cert_33_36 : ClosedState 32 238 (0x100000000000000000000100000000, 0x2000000000000000000000607e8000780001e000000000000000) :=
(br 87
(k 7 19 0x3142e8cb1ca38c588b50f221c2cc658c91624b8648bd1c63146191e16a25c5e8c911e418668b511e2f45d88b24c16a658c10b5324214598c11745d893093162739220cb176448931ce2f45993211a264648b512e2c45e8e326c32c598bb1ce20c5e93a0de2c4718e518624ca30cd192304618b3176274a1)
cert_33_35)

set_option maxHeartbeats 8000000 in
private theorem cert_33_37 : ClosedState 32 238 (0x100000000000000000000100000000, 0x2000000000000000000000607e8000700001e000000000000000) :=
(br 83
(k 6 23 0x5f9a2324244428831162845a89911a2cc5b8d113e16a438c50c51a24785f94626ce517213232c5f89318663811a7289b324608e312622c4c8bd2bc2fc5789f18a738e1)
cert_33_36)

set_option maxHeartbeats 8000000 in
private theorem cert_33_38 : ClosedState 32 238 (0x100000000000000000000100000000, 0x2000000000000000000000607e8000300001e000000000000000) :=
(br 86
(k 6 18 0xc51323942f88f1bc588bd0c517a38cc90c7166114728bd20c4d8669263445c82f8b91263447297618a39c7194a132384368bd18a5f86489b1c2344a7)
cert_33_37)

set_option maxHeartbeats 8000000 in
private theorem cert_33_39 : ClosedState 32 238 (0x100000000000000000000100000000, 0x2000000000000000000000607e8000100001e000000000000000) :=
(br 85
(k 7 16 0xc50b31822946288511e25c498e333429c488c316e1962445288f1623048d06290a4f8ad39409732ccd1ca1c4394a51c2324438b72742fc3a86f1a227c478e71c65e87389313e38c7289d16230ca30891ca38c4c8a51ce1c25f8ad2ec324668c51c619a6589b132274af)
cert_33_38)

set_option maxHeartbeats 8000000 in
private theorem cert_33_40 : ClosedState 32 238 (0x100000000000000000000100000000, 0x2000000000000000000000607e80001000016000000000000000) :=
(br 63
(k 7 18 0x688bf39c5a85f9422c4599820e32d47098e18e65829cc723417e638a31c24e829cc70be24c528ab1a2568568738ad1c2638bb2bc2cc538718e114e638c316e6286286589317c5a8e7132156288b70d125c3145b8bb2942cc5b8cb0e623c5d8da38ccd0688a11322c4851961a2314b50c3294568598a515638ccd0c318e3145895e728c9)
cert_33_39)

set_option maxHeartbeats 8000000 in
private theorem cert_33_41 : ClosedState 32 238 (0x100000000000000000000100000000, 0x2000000000000000000000607e80000000016000000000000000) :=
(br 84
(k 7 18 0x198b71b42e8e30c72345e88f0bd12639c638e33342fc558c33143345e8c51c65c830cbd05e9862fc8539419a1bc8911e24c6295e16a3945e8e1284314668931a2568708af19a3144585f9563945b93a1ca3149b0c71c2344a7)
cert_33_40)

set_option maxHeartbeats 8000000 in
private theorem cert_33_42 : ClosedState 32 238 (0x100000000000000000000100000000, 0x2000000000000000000000607a80000000016000000000000000) :=
(br 106
(k 6 17 0x19a3949915221c508728e31922cc7f0bb27c4d85991a3842f44996a29c2ec4d859932244538a116a2c4af0bb12e2fc668a911a2d42bc931c26383845d98e618c5)
cert_33_41)

set_option maxHeartbeats 8000000 in
private theorem cert_33_43 : ClosedState 32 238 (0x100000000000000000000100000000, 0x2000000000000000000000607a80000000006000000000000000) :=
(br 64
(k 8 18 0x7286386a8c72a4428a714c3342e8e31563243488a0cd19c6f0638f219c528a716618e7189d066942729320718de668e514e31c5885993a578528529222cc589861ca30c638e30c72bc6a98a07293218c5786f126668c316638c0c43289b14a30cc505b8c5334b9162658418e305230c518a90d51c6668a739c2142b8c51ce16e728e33440ae2b44784714a354628d11c6669c20ea2dc448e519219a5d85d90a057334728e1274628c309d18a578b11a239cbd)
cert_33_42)

set_option maxHeartbeats 8000000 in
private theorem cert_33_44 : ClosedState 32 238 (0x80000000000000000000100000000, 0x200000000000000000000070afc400c80001a000000000000000) :=
(br 85
(k 3 5 0x32c598729621964f8e3)
(k 8 19 0x384428e50bb1961bcb517e2cc1623948b1066e85a8dd1762cc3888f24c192638e51663846087097a1666e92e0e31761765e98216a2ec608bd1ba728790c117e429320cb38c5e82dccb39438c5998e2ec31cdd2441862dc5c9961865889906e996598bd0cb17a374e1274196384c71ba1763745c96a3945993e0c91862f47188f13e609521c61c23245f88b30c2dcb111e2cca104599638c4a8dd17e30c22c7517a1864784e88716a24c718609524c82e899162274468c311e2e45f8dd2dc2ec6e8e1284a508d1c61846084288d11e2fc5c8e52a41d4630cb1662e44788d10a374e10a91c221c599162d42fc728b92dc1ba6088310e2e4728e11664e8658e11822ec548c730c18c5f88913a22c324a91c62d47085d98623ca128c254418dd1321ba274e10708e528c398911322544b8ea3242dc6e8a32244989f11e1465985988f1ba27ccb0a317e31c4b8cb13e374e303f1ba2f45488718631c708b32c47d))

set_option maxHeartbeats 8000000 in
private theorem cert_33_45 : ClosedState 32 238 (0x80000000000000000000100000000, 0x200000000000000000000070afc400880001a000000000000000) :=
(br 86
(k 6 15 0x304e51262d4718c917e08d22c5a8b7196254728b112e1165998e099034598e118221c4993a1ca2ac609421161d4308890fa2ac394b30c624c4e8b528c166324c71ca2fca9)
cert_33_44)

set_option maxHeartbeats 8000000 in
private theorem cert_33_46 : ClosedState 32 238 (0x80000000000000000000100000000, 0x200000000000000000000070afc400080001a000000000000000) :=
(br 87
(k 5 11 0x304e31722cc324e508d16a5185c8ad13e7080c720c589c6374c11466189d06e9825d8ab)
cert_33_45)

set_option maxHeartbeats 8000000 in
private theorem cert_33_47 : ClosedState 32 238 (0x80000000000000000000100000000, 0x2000000000000000000000708fc400080001a000000000000000) :=
(br 109
(k 5 10 0xc70e518e5288b0599465486388b1662a49d0598b9394ad17e1562ec598c317e5e8c9)
cert_33_46)

set_option maxHeartbeats 8000000 in
private theorem cert_33_48 : ClosedState 32 238 (0x80000000000000000000100000000, 0x2000000000000000000000708fc400000001a000000000000000) :=
(br 83
(k 6 15 0x2fc3b88b38c6e8cb06f0aa2bc4489d12e22c9516e19230c65962116528bd15627c0ea36c709461824188b16615a304cb0bd2742746e97e17e30cab13e0bf28c429422dce5)
cert_33_47)

set_option maxHeartbeats 8000000 in
private theorem cert_33_49 : ClosedState 32 238 (0x80000000000000000000100000000, 0x2000000000000000000000700fc400000001a000000000000000) :=
(br 111
(k 6 17 0x24c4b8ab16e1d45684487513a24c4b8dd254458c70b710a2b44b8c716a17a558e51c25884c8e12942cc568b11ba2f4910dd2a4384528dd2841c2658b917a2a45094e2bc32cdb)
cert_33_48)

set_option maxHeartbeats 8000000 in
private theorem cert_33_50 : ClosedState 32 238 (0x80000000000000000000100000000, 0x2000000000000000000000700fc000000001a000000000000000) :=
(br 98
(k 7 17 0x17e30c5d8a50df192548728bb17a2d4458a91624b823ce529c7185d8b517237c588a730438c5f8bd1c22ec6d85f14a1945a8609526387089717629ca10c310e2fc4686f97a1c4528598ee1ca538b5274384438a11722a45a8e511e2c438ca519229c5e8b327c304548b119230c5285998e2d437c9d13e578728cb16a38cab)
cert_33_49)

set_option maxHeartbeats 8000000 in
private theorem cert_33_51 : ClosedState 32 238 (0x80000000000000000000100000000, 0x2000000000000000000000700fc0000000012000000000000000) :=
(br 63
(k 7 22 0xe11962644e8658ea21c6e8b103c8831726592a1b41be6095224c244348b514621c728df14a1c24e9160df1ba29c95156162458a31262945498612a196458a11ba5d86593e14a2fc5d8dd142384c70c314e3944a8ab1762e4478992bc384528431862acc50df14e22c548bb17e3144c9b615a2144884988318a32c7098e2ec10a244c1264478a91460873043c8a325c20ca113e29c558db1ba718c9)
cert_33_50)

set_option maxHeartbeats 8000000 in
private theorem cert_33_52 : ClosedState 32 238 (0x80000000000000000000100000000, 0x2000000000000000000000700fc0000000010000000000000000) :=
(br 61
(k 8 20 0x2b45d86198a7286d88b0ea2843146d8d26f85d8df1862345998e1322cc4184c95a2445086f9726e84e8608ab11e2cc5f8a10c1214528a93942a4df1ba7085d8c70c12a42ec550c118e2d82fcc122c27c8512e23c518619c229c558db1ba71827ce10a914a3746d8993942e4628c337c6386297618e3845489f14636c6e9c63f8508a711a2b45e8970b21ca2fc5390a1a45c8709be27438cbb0dd1c6558911b65b86f84b9ca22c6e8e318e18a294498731ba31c5992265825ce315228c6e8bf15e27c708bd06109117c508618e11d4e517236cc9)
cert_33_51)

set_option maxHeartbeats 8000000 in
private theorem cert_33_53 : ClosedState 32 238 (0x80000000000000000000100000000, 0x2000000000000000000000700f80000000010000000000000000) :=
(br 102
(k 7 20 0x2a8b70d20ec264578ad1422e4649ca2c42bc4b8a131c31c728588c116e558c91dc518bb0558771ca608ad1be31c518b92a424c3f8590d61443a88d13229c628b514212a558bb1ca4f8638588c711e618910a928c5d91212224c588c714e30c448a11523045184c9764e8558c71762dc2f8b91925e8e3)
cert_33_52)

set_option maxHeartbeats 8000000 in
private theorem cert_33_54 : ClosedState 32 238 (0x40000000000004000000100000000, 0x2000000000000000000000790100000000000000000000000000) :=
(br 106
(k 6 18 0x509b2158508510ca1a4438d719e228528d72b438c6d8cb0c65e85f8e316a36cc119a16e26c32c6d96a2f45f8f22ec6383c89f1b621c6b8c111a33c890c119e31c669321962d4718bb13e1c44689513237cc9)
(k 8 23 0x30418a5489b12219656865982558d90cb136364970cb2dc10a364c312e314488c7052956658cf1e4264528891b238c5b9ba15e18a448910e313220c438df16631cad1520dc5b8cf1ba468658609c62b43f86313e36432cb715237ca106090a182364718b70723486d11a32c32ca50ab1964e8658a514e2a4a118e5f86d8dd16e1862acc50cf2a430cd90ab18a2a45b95a18a3746197e40832c2b0a510e234558cb19e3747913e19e568db2d430c6e9760dd0ac364450bb1e432c6c91229c578910cb1c65086d96a27c38cad18e6b8568b70d72ec2dc971421c65a8c30b312e2b4539821422fc448ad1ae3146d9965e832c378991ba1584c8df0e23c89f06e8cf156228ea08d32c5488317637c6e8d92842cc6e97a11a314388bd1ba27c619c66484c8c719e224558dd15211231c6e8b3234408678b7186608c90cb284324bd1ae38ccd))

set_option maxHeartbeats 8000000 in
private theorem cert_33_55 : ClosedState 32 238 (0x40000000000004000000100000000, 0x2000000000000000000000780100000000000000000000000000) :=
(br 112
(k 6 15 0xc130c6f85697617630c6091231436c6f93a1822acb516e17a3246297e17e5085b9aa17e30cd70d91be2846b8bf05e8f65b8d520426c3d8431921dccd)
cert_33_54)

set_option maxHeartbeats 8000000 in
private theorem cert_33_56 : ClosedState 32 238 (0x40000000000000000000100000000, 0x20000000000000000000007915000c180001c000000000000000) :=
(br 65
(k 6 16 0x658c113e33c33c6493219e3246f0cb22c6f8558df13a6d89b06f86f1b6428af2e436c468658c32ac4f8c938c2644f88b19e5086f8cf1322e4ad09b1722fc638e31925886f8e31663242c48d17e2b4dd)
(k 8 22 0x1c6568cb19e1ae6d8bb0c119636c630cd19e3746389f0f60c62e4af31433c588db03897a6b8b314a3346e9161963044a8b11c6294458d71420db18e21c6295e35cad16618e6e8568c51166791a06b93219e5087932c9b06495e2f46586d8dd2243c85992238c6b8588c921c2ccb90dd1724283744d8cb0ac3c94217a3146795a6f8428cb0cb172172314678b31966495e1823745c8af15a22c31c67962509460e3192628dd0b113632c6f0cf22c33c668d71622945c9425f83d88b136244172224718db182254b313627c668c70bd1b6438f233c38c6f15e166314718b93241d46f8cd18e33c2bc8913a324628bb23432c578df0f61cc638c119e518648a30df2e4bf30c28c568dd0e61be6586597e18a37cb10659be5986f8c510e2bc6b8db38c32cc90648a332c468df1826183349103c996508b126cab))

set_option maxHeartbeats 8000000 in
private theorem cert_33_57 : ClosedState 32 238 (0x40000000000000000000100000000, 0x20000000000000000000007915000c100001c000000000000000) :=
(br 83
(k 7 17 0x658c11061965786b8e638c6d8658c319a36cab0c9186628dd0314c312e2ac328db32c9d0db1961cc588bd0529b635c6e8b11c64c8c52b41666085e95a4f8649be18a37438cab17a22c588649be27ca10cb0c53043046294237cbf0c51b6374324c717e30ca3)
cert_33_56)

set_option maxHeartbeats 8000000 in
private theorem cert_33_58 : ClosedState 32 238 (0x40000000000000000000100000000, 0x20000000000000000000007915000c100000c000000000000000) :=
(br 64
(k 7 16 0x18a6d825ca518a4c89114e15633cc30c331c29c528ad15e25c314a12f458837c419862844b8d72e41866597e186314468a717e1ec678ab3243245599a0e237c32c468db1ae28c6f94a1be5c8658c32642fc5c98a17e588c938c1926f87195a2e4dd)
cert_33_57)

set_option maxHeartbeats 8000000 in
private theorem cert_33_59 : ClosedState 32 238 (0x40000000000000000000100000000, 0x200000000000000000000079150008100000c000000000000000) :=
(br 90
(k 6 19 0xc31122544584895635c4d9960c314a2ac4499635c5889b10e2e47195e1be304bd13e18232c679421826e8658dd1be1c45088713e314a70ab196568db)
cert_33_58)

set_option maxHeartbeats 8000000 in
private theorem cert_33_60 : ClosedState 32 238 (0x40000000000000000000100000000, 0x200000000000000000000079150000100000c000000000000000) :=
(br 91
(k 6 15 0x10e2fce31b633432c5e88716a2fc791ba19636c609060e332c609861c62f4678db1964c85f8e317a3744b8c12e436c719461ba1c65e8db27c334b10c11562d45388317637c6e8ad13e2c4a1)
cert_33_59)

set_option maxHeartbeats 8000000 in
private theorem cert_33_61 : ClosedState 32 238 (0x40000000000000000000100000000, 0x200000000000000000000079150000000000c000000000000000) :=
(br 84
(k 6 15 0xab17a7184937c2146f9821824f830c8528c1be5185f9563345e89b1162e44f9420c1214578871421924f99e17a2fc518a118633c5896e19a1727188314633c2bcb32b41ba36cbd1425a8d7)
cert_33_60)

set_option maxHeartbeats 8000000 in
private theorem cert_33_62 : ClosedState 32 238 (0x40000000000000000000100000000, 0x2000000000000000000000791500000000004000000000000000) :=
(br 63
(k 7 18 0x2bcdb19a1062ac6e96e284568428a111a294478ad1ba1865b8af38c0c3214c115a598284b70d226c598a51822c4bf0e313e2b4378c516229c264af0ee294264a117e26cc70618b3304d70ab0ea2744d87119a2043d86092a284718ad16e65818a5485b214508d71966f8c9)
cert_33_61)

set_option maxHeartbeats 8000000 in
private theorem cert_33_63 : ClosedState 32 238 (0x40000000000000000000100000000, 0x2000000000000000000000791100000000004000000000000000) :=
(br 106
(k 7 20 0x4d86f1622d42b86b8cd12e6d8a719232c55829cdb0cb1be559121564a87186f9563045c8bf16a508508b91ae5485d89b17a2d43885e9b64386d8ab17621c658830ab1b625c5e8d72343f8a92b438c3c8bf0d236c668b11521822a4a10a12e4b70db1422dcc70b916e36c5a8c71822bc648719562ec9f0bb13232ccf)
cert_33_62)

set_option maxHeartbeats 8000000 in
private theorem cert_33_64 : ClosedState 32 238 (0x40000000000000000000100000000, 0x2000000000000000000000790100000000004000000000000000) :=
(br 108
(k 8 24 0x146718bf3744e8c304a9863247f0c31ba4088f0b717e0ee29c4c83a15a3146d8c30ee3745106e4881cc3d87706e4888f12a2d4618da3541565b8db1863749b0db12a19c518d515a2646e94a1562b46e8c50c31ba368cf22c30c38c5686e25c6e8568c51ba38c5111e2446a8618dd33c3145a8c31b4890ab192374678c321c16e5f8e31ba26416e558c3304568718dd1e4678b11963546d90a19e30c6d8ab27c17e618a70f2182438658fe27c5489b1322b42fc972cc0bd2fcb718228c6e8b51aa314598ad1b65c82dc548b12ac2389919233c38c8716619e36cb517217e33c4c9ba4184d84d8f22443289717e2e43987b16214a598a7132374458528cf20c4e8e335c1562dc628d72fc35c9d19e16e33c6d0cf1ae38c9f14a2b4a1)
cert_33_63)

set_option maxHeartbeats 8000000 in
private theorem cert_33_65 : ClosedState 32 238 (0x20000000000000000000100000000, 0x20000000000000000000007cac8000180001c000000000000000) :=
(br 82
(k 6 16 0x5b8bd18622c11a2f4648ad3044598e16e6c86c9661b22844c90a37425c6e9560da24c6e8991062fca30bd1ba708284c112e2ac588dd1c2364af06895e364638dd13218e5f8c90d928cb5)
(k 8 21 0xc71b234c9b17e0b72fc3c8971224c80ce304bd31c698d92845985c89318222c244388691724c8638d9192304a12b43146989717a588478c317a688314c11a6364e10ad17e3145886289712a4c8c31a23a8598b11322846c8d312e428324c11a60ad2fc3889b19225c4489316634cc70c11a618a5f89316209c2394212e708d12341723245d98e34c34c851662c4324ad0cb16e6c93e095162344830e11e44d8708cb234508971a6364af0d317230c5986c95e25c5b9ba0d32dc568c702dc6197e2b49310a2f49913613634c5f9b20c124c2b4c72841262fc6c96e4b8384b71122f4508d118a30cb10618b91a2608ad2bc25c6888b1862bcdd2d417e648851321b26e8b10c918e0f25d93e17e31c6e96e06e97e4c8c906f2dc6886e9625a86e8cb10e27c4a8ad1b231caf28c16e25c478c53642d4479a60ad11e3744b9b234c5e9360c5364698d127c2f4a10cb2bc13222c318c5364bf16630cab))

set_option maxHeartbeats 8000000 in
private theorem cert_33_66 : ClosedState 32 238 (0x20000000000000000000100000000, 0x20000000000000000000007cac8000100001c000000000000000) :=
(br 83
(k 6 18 0x3045c89718e30c31c8b1a221431c9f11e234708d31ba1822dc2dce10852ac5087091e5a86c8d318631caf0b71c217e6989918e518b3)
cert_33_65)

set_option maxHeartbeats 8000000 in
private theorem cert_33_67 : ClosedState 32 238 (0x20000000000000000000100000000, 0x20000000000000000000007cac80001000014000000000000000) :=
(br 63
(k 7 22 0x31c458a31662ec4d8e10639265a85a90a1c2468ab06c97e1643386c8ea2ec388b513623cc50ad1c218e629721b2304384c70e6244468931725b8628e117228c5d89110a2ac9f0e118a61830cc111e28c5d8d92bc1465285a96e1744c89f186384469a214e2bccb19217e2ac4f8c934c15e658a51723145b8b5186324dd)
cert_33_66)

set_option maxHeartbeats 8000000 in
private theorem cert_33_68 : ClosedState 32 238 (0x20000000000000000000100000000, 0x20000000000000000000007ca880001000014000000000000000) :=
(br 106
(k 7 20 0x34c4686d06c93e1b4568bd1e45c84488311a32c5c8c91fc2545b89f17220c971ba1c2154a50d31b2578a10648ab34c1a6069b21a64c92230c16c6c8d316e15e4b85d8af1fc294508af244649821a63244b94e1ba2dc5e88913230c558b914232434c578c323c4b8a71c25a82546088334c5c8bd1761a66c8b50992444f8cb214254d1)
cert_33_67)

set_option maxHeartbeats 8000000 in
private theorem cert_33_69 : ClosedState 32 238 (0x20000000000000000000100000000, 0x20000000000000000000007c8880001000014000000000000000) :=
(br 109
(k 6 17 0xc108b2944c84c8c71e4708a30d512e28c890b72543544b89f1464887090a16e468b116610a234bb15e1b2558dd)
cert_33_68)

set_option maxHeartbeats 8000000 in
private theorem cert_33_70 : ClosedState 32 238 (0x20000000000000000000100000000, 0x20000000000000000000007c8880000000014000000000000000) :=
(br 84
(k 7 19 0x6a8dd0fe29c638b50d92dc18e2dcad11e18cc90dd0fe558638b523418a6c8c71a6324354a10c729c9f0254bb3546e8c72bc31c709721923745586493613e3245b8dd244354af1725e82dcd518e3144c84197a608638dd36c3542e8a712a2dc558b50fe324629861b618e4686c8c72bc364578c31724f86e89f324a50d30ee2bc6c8bd18636cb1)
cert_33_69)

set_option maxHeartbeats 8000000 in
private theorem cert_33_71 : ClosedState 32 238 (0x20000000000000000000100000000, 0x20000000000000000000007c8880000000004000000000000000) :=
(br 64
(k 7 15 0xb715a15e344648b731c2b45b8b911a2ac618a317e5286988f1862fc5c85591a16e6e8af0d32c4364a51b65a86388517217e458b516230cc50549a61ba3244788d15a1bc9106f2bc34c5d8b71b65a8628cb176428c31a26a82fca315a354628b717230ce1)
cert_33_70)

set_option maxHeartbeats 8000000 in
private theorem cert_33_72 : ClosedState 32 238 (0x20000000000000000000100000000, 0x20000000000000000000007c8800000000004000000000000000) :=
(br 103
(k 7 16 0x15a3245a8af196284628d11aa1aa234478c11662ac498c90c510e3747094226c354af34c618428b512634c458970ad2344c85e8ea3846d98e1a2324708d327c16a374850629923846e9422bc5e8d512a1c234c9f0c730ca9)
cert_33_71)

set_option maxHeartbeats 8000000 in
private theorem cert_33_73 : ClosedState 32 238 (0x20000000000000000000100000000, 0x20000000000000000000007c8000000000004000000000000000) :=
(br 107
(k 5 18 0x9f1620589a23845c90a698ab0952ec4d88d14a30c6d96e2b43146489131c678d5)
cert_33_72)

set_option maxHeartbeats 8000000 in
private theorem cert_33_74 : ClosedState 32 238 (0x10000000000000000000100000000, 0x20000000000000000000007e4d04140500010000000000000000) :=
(br 79
(k 6 19 0x4b97a2ec5781f46c88f0f62ac578b11921dc6197a5989910e26c3246586599e36c2f46d86b0ce5787f15221cad14e28c304b7)
(k 8 19 0x24c5f8a313a1be2f46709b16637c6c85597a4b836ccb18230c5d8b31320b32745e8fa1be3046586d92e30c8d08d1325f8ca19e3645990e0db3345e8bf18232c850b317a34c4385e8cf1462746c89b37c9503a8df17a1b65f8cd25c2fc468c11a62cc12e6c8cb1826792a17633c0e4bd19619e6d88d21408533c5e9b61c4338830cf32caf0631162cc870cd15e2fc992b41be5e8618cb36437c8b05589711e668df2542fc6f88f1a65686f8cd0be30c5186195e34c9d06f97a5994e06099e37c951761dc5f8bd0649be34c4c8831822ec5f8bd09736c3e8ca0db19e4b893112578568c114625c5d8d3154304698d917a20c498db1be4284b8bf0a2334698890e62cca72a433c2f46f92a33417e3984b1823342f8c32142b4608ca0d32fc6790e2bc364618cd1a62cca72c41fc648559be2ec698991460df2aca916217633c6487f11e214548d32b417e34cbd14624c334cb1322a4970b1304b7))

set_option maxHeartbeats 8000000 in
private theorem cert_33_75 : ClosedState 32 238 (0x10000000000000000000100000000, 0x20000000000000000000007e4d04040500010000000000000000) :=
(br 92
(k 7 16 0x608550c10438ad22cdf0da428608d91940bf196459be24c6d8c313628c608b32541be2ec498b322c2f8d925c17a6f96e1b22fc3c8b31323246186193a1d4a70db1b224c19c5f8ad11a678550db1462245986f1265382f4df2dca9)
cert_33_74)

set_option maxHeartbeats 8000000 in
private theorem cert_33_76 : ClosedState 32 238 (0x10000000000000000000100000000, 0x20000000000000000000007e4d04040400010000000000000000) :=
(br 80
(k 6 16 0x2f4254368771922dcdf0cd12a4b8b90df0ee34c9d0df2cc6786f8d32a43246f8bd1561bc5885e8a92dcad0cf1621dc538c319a1be5495e1463243789311e26c4b8b319e30c699b20c912a2dcd31b22bc4687714e30c9f)
cert_33_75)

set_option maxHeartbeats 8000000 in
private theorem cert_33_77 : ClosedState 32 238 (0x10000000000000000000100000000, 0x20000000000000000000007e4504040400010000000000000000) :=
(br 107
(k 6 16 0x13a6798234c6f8931923645c88d12a1b22e4a70b71722bc128cf0d91b4248ab2c4364658cf0cb2b44b8c311a2ac2b4af27c37c578b90f2508db)
cert_33_76)

set_option maxHeartbeats 8000000 in
private theorem cert_33_78 : ClosedState 32 238 (0x10000000000000000000100000000, 0x20000000000000000000007e4504000400010000000000000000) :=
(br 90
(k 5 18 0x2c45d8ab15a2fc438931522f4538668d925c34c9d0c12e434ca115e30c6f8db)
cert_33_77)

set_option maxHeartbeats 8000000 in
private theorem cert_33_79 : ClosedState 32 238 (0x10000000000000000000100000000, 0x20000000000000000000007e4500000400010000000000000000) :=
(br 98
(k 6 18 0x35c5c94e2ec3689f36466836cd919a1e45192e07f15a1f4368bd13e6c8f619a448b717e186678668d92bc58812e658a3364b305c85d1964685c8772646c8b313e2c41724296e17e28c598cb254c1)
cert_33_78)

set_option maxHeartbeats 8000000 in
private theorem cert_33_80 : ClosedState 32 238 (0x10000000000000000000100000000, 0x20000000000000000000007e4500000000010000000000000000) :=
(br 82
(k 8 21 0x2ec658c115e23c2e44d87919a368890cd0ee21c478c115a2bcbd0cd3146b82b4df15e35cdb06d98a51833ccd1ae1b66f8890fe4a826cdf1ae304228ad1462ec438c509b1b635c9736417a324df18a3342dc568c532c1dc438cd1ae4e86d95e5385e8679722bc6b9520bb18a0e43d98217a6c8a727c3643f8c510e23c6789d1b61b2578578cb28c1fca7152598568c9196124364628f218c4f8b317a2dca10df1422dc5186f10633cb109f16e1dc5e8a114636cb5)
cert_33_79)

set_option maxHeartbeats 8000000 in
private theorem cert_33_81 : ClosedState 32 238 (0x10000000000000000000100000000, 0x20000000000000000000007e4500000000000000000000000000) :=
(br 64
(k 7 24 0x2944b88716e1d43b85291215a2148d1522744a89314212e5e8a716a1b62ec678b932429c6d9326f85e8950aa1f46487b0f21b4678871520ad22c6d90a2345a9a60f236c4e8cf0cf1562fc5b95a156284548cf12634c5a8bd2bccd0678cb172254df1762d45e84f94a334d90d913e324438a719e0cd32caf08b1865a98a0d918a4e86c91625c5c8628f22146786c87710a13a349762fc2ec5a9a636cd7)
cert_33_80)

set_option maxHeartbeats 8000000 in
private theorem cert_33_82 : ClosedState 32 238 (0x10000000000000000000100000000, 0x20000000000000000000007e4400000000000000000000000000) :=
(br 104
(k 7 26 0x5686d214508671ae2ac5a8b90c61d42e49516224cdf0b512a6682b4588a31562d45c9be3349d0be29437c668b51722946d8d72a436cd31661be35c558b319e1be578b516217c669160830ea2c45f89513a24c4d8a31ae36c058191566f8d321c4f8c5)
cert_33_81)

set_option maxHeartbeats 8000000 in
private theorem cert_33_83 : ClosedState 32 238 (0x10000000000000000000100000000, 0x20000000000000000000007e4000000000000000000000000000) :=
(br 106
(k 7 24 0x1b234c6f8cd1ae4b8850d724c2c48f18623437c698b110a4d8428df21c334ab06f92a32c5f88318a2c46b94219625c608c51625282f44b99a32c3587f10e2cc418b11022fc6294e0b1254628971b24c85c8b316e284668a71ae548698cd1562c4628cf15235cad06c99a1d4568c516221c548c11ae1666f8d327417e6f9a21a62a437ca10f2264618d91722b46b96a0cb0fe6c89716a35c9f)
cert_33_82)

set_option maxHeartbeats 8000000 in
private theorem cert_33_84 : ClosedState 32 238 (0x8000000000000000000100000000, 0x20000000000000000000007f2b00286000008000000000000000) :=
(br 90
(k 5 8 0x33ccb14e19e31cdd0c328428cb90c31462245f8c7192628678a716224ca9)
(k 8 19 0x17a264af12a36433c33cc310225c468c71aa518cd0dd14632cb3047897124458cd1321b24a86a94619220c428cd10e3597205998a1d42c89310a21cc30cd12e234438931925e82f4c32546a8cf244186638d911224c5983986711233430c931aa2ccbd28425c4d87b116354598658d92bc3145997a1b231c498498c92f4a10a30b61744a8a12e4a50a106d1123a847891254428c70649724389706498a374408cd1b225ca30c51ba284b31aa1923146686b1660b30acc30c3254438d526c142374c315e334518619362546a8d9264114638a112a3643245189512e354b9294b10c31aa1aa598628c914615c3546b0de4c89514a0c50ac6396214630c4a8d514a264b905c8d530c4989b21cbf064893122364a10c62fc2cc458a31925c86c89912a0cd2cc6c8b92944d8c71aa6e86e8d521ca703749317a6685c88d126192538b317a186488cd284a9))

set_option maxHeartbeats 8000000 in
private theorem cert_33_85 : ClosedState 32 238 (0x8000000000000000000100000000, 0x20000000000000000000007f2b00284000008000000000000000) :=
(br 85
(k 6 18 0xcf12a26cd915221c5287d06597a448679462645885489319e6a8af16a06d1d42486b1162a4599ba0cd32c6e8b11b25082c4dd132354a7)
cert_33_84)

set_option maxHeartbeats 8000000 in
private theorem cert_33_86 : ClosedState 32 238 (0x8000000000000000000100000000, 0x20000000000000000000007f2b00280000008000000000000000) :=
(br 86
(k 6 17 0xa916a678c7172364488a70c92945f8c51662f4458679561922f45c8438c522c429620a917a24cc91662aca1)
cert_33_85)

set_option maxHeartbeats 8000000 in
private theorem cert_33_87 : ClosedState 32 238 (0x8000000000000000000100000000, 0x20000000000000000000007f2a00280000008000000000000000) :=
(br 104
(k 7 17 0x678af19a2fc6c9362f417e2bc431ba33c8b0568b533c83126192192508a711a24ca309b19a3744389511a24c5e85897e368588af1063645091e19e2c46e883126548679220c61dc638dd11a6a85e89116a1e43745a8de2fc13a2443c8732545a93623c578cf0ae16a5483287317a4384c94e1061d458899354ab)
cert_33_86)

set_option maxHeartbeats 8000000 in
private theorem cert_33_88 : ClosedState 32 238 (0x8000000000000000000100000000, 0x20000000000000000000007f2200280000008000000000000000) :=
(br 107
(k 6 14 0x1263446a8568d1324314324651022243b89b11a2d4cb0d11aa26c6c95e1a229c5a8dd1964181a43c9a22244c9561122ac6c96616a23c418c5196264284659661ac2cc911ba2acc3)
cert_33_87)

set_option maxHeartbeats 8000000 in
private theorem cert_33_89 : ClosedState 32 238 (0x8000000000000000000100000000, 0x20000000000000000000007f2200200000008000000000000000) :=
(br 91
(k 7 22 0x6886d2846c9360b412e1f4438ad05e1ec5c9423586c8a31ba22c750a11724684288b11a2d4508519723b86897e2f45286c8bd12a294a71521b22fc3587d16a254548ad14a2f4830c91a237493012c7b14a1842e8c517e20c399b2344d706c84f0c222c6e8a7344678a51ae558374648f624c4a8a917e31c274468d917e254548832e4c3)
cert_33_88)

set_option maxHeartbeats 8000000 in
private theorem cert_33_90 : ClosedState 32 238 (0x8000000000000000000100000000, 0x20000000000000000000007f2200000000008000000000000000) :=
(br 93
(k 6 15 0x22c578b315217e4a86494a1165c86b9861863144886294a2e45994219e2e4ad1461a233c4596e0af3445f88b0d1284448a3186558344b71422e46a85e8ea1362947718a5a8dd)
cert_33_89)

set_option maxHeartbeats 8000000 in
private theorem cert_33_91 : ClosedState 32 238 (0x8000000000000000000100000000, 0x20000000000000000000007f2000000000008000000000000000) :=
(br 105
(k 7 19 0xaf2644d8850fa1324a84c91a15e2cc9709712a22c5f8b31ae374ad0b30bd1665d8dd19e4886a8cf28c264679560ab2f46e8cf24c3144a8ab12637459942196284498af10223c3145c88f33c558dd0ab3548914e0512ac5c8dd192688558951aa1bc4888d136156438a30c51a24b8991160c518c688ab1442b45c91215a314b3037972314438d12fc6196217a24c3d8cf176254558d7112374b7)
cert_33_90)

set_option maxHeartbeats 8000000 in
private theorem cert_33_92 : ClosedState 32 238 (0x8000000000000000000100000000, 0x20000000000000000000007f0000000000008000000000000000) :=
(br 109
(k 7 18 0x274b11a624c6c82488b0ea3444794e0a73245f89111a2c44c8d12b46785385b1062345f8b12940a72b4528871a2648d92bc089186668bf1aa2647913a25c418669a62bc569661aa2044c8d316221c5795606295a24c68892334a90bf0d62c42c8a912a234418a71a25b8458b715630cbb)
cert_33_91)

set_option maxHeartbeats 8000000 in
private theorem cert_33_93 : ClosedState 32 238 (0x8000000000000000000100000000, 0x20000000000000000000007f0000000000000000000000000000) :=
(br 63
(k 7 18 0x589ba36c30c3348b0f26c8488ab17e364b315a0b3364428d331416e6e94a2ec1666c8851a623c538bf2e424c6d96a1b2638a10950d32c4448b518e1b6468b912e2ec509960b72c42fc2fc418ea264328b714e558c711e36cd10791a61124d8698db14e258599561b64685c94214229c870db2d46e8558bb10e36c638dd344d50d91a22dc4b8dd1a630c344b51966b8c9)
cert_33_92)

set_option maxHeartbeats 8000000 in
private theorem cert_33_94 : ClosedState 32 238 (0x100000000, 0x20000000000000000000007f0000000000000000000000000000) :=
(br 111
cert_33_93
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem cert_33 : ClosedState 32 238 (0x100000000, 0x2000000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
cert_33_6
(br 112
(k 8 27 0xb719ccd07319a2b4528b53045882dccd0891d2608d10bb154850659822947f0c119a23c4a8ab0e62d4438c506e1823f82d45706e154328b710e314490cd1363a45b90a3c832c568e93046691618632c1565d8ee1fc4a8ad0c133c4393a29c598608a716e1ec5f8b328c3345b8b52a4274db0990e908b09e36c688ae32c850ce0ce3a86d94a2d4438608a5314508a72bc2bcb90c91562643d885152304254648ee27c5288717a24c668b906495a508a71622d4d904a8a516a23c5d8c51b66683b8b51760dc3d8a7364619021666e8d7)
(br 108
cert_33_8
(br 103
(k 7 22 0x15a3a45f8bb16639c4d8568e91525081ecad1d24488d0b310e3a4a30ad1ce3a45090a38c628dd156698388bb1ba2645a85a9162943589b1ce638b90ab16e2ec428c51163a4638a31961d25285e87711232c628ab14a4f8b91aa608568bd1726d8d7)
(br 110
(k 7 22 0xa91a638ca31aa2d41a631c4889f1861f434c9d28c8b0b910e2cc9b156284528d70498bd142698b91c6568569a22dc2ac21c488a91561dc46946146458b30e71e4688ad1aa6082b4d30aa18e3c84f02d4d318e568e61a64889d1560ea688c5116408508af17a748b10d51ce2dcc9)
(br 107
(k 8 22 0x17a36c668558bb1b6334990e91ce32c590c21d23e86d92a17a6185e8590f61943e89510e39c6d8cd24434c368c30d32f4638cd1b63c8618e90d31d229c4d8c30c22044896a3346d91219a508d10df1d25b86f85315634c3298a1423443d86108b1a6428cb0c71e4478e716a0cb34c6f9121a64e95a16e3342bc559262cc37cad12a3a4689920e9274334811a6224528748d3244244ab2c41961fc488c31d22c45a8c511e2ccd327c1a22cc6198e334b9)
(br 105
(k 8 25 0x3a4408c90629562cc9918636c0cb24c7496a1ec4f8ab1661566287498636c890c91f43a4324c51b6488518df0ab3a42d48123404496a3144894637caf1ce324950328812d44a8870be2ec3d8e30369be648b3156314739420519ce2d4cb1d238c5988d1423242843e90e15627c5d91e056538db1be60838c62861156244a31be23c6185a8811c6388518df1863c8e90df1d2508598db14e608cb2142d4578e712a2642f8bb1c62cc64828ce71422ecc118a54839cb30e62d427c8912a12a2d481089182428a71be0c51fc739421022845d8631d24785a8bb24cad04889637c4685f13630c438690e3196408c90c12b41fc4d8cd116509621be32c32c9b0c31ce3c8db0df25432c6087316a30c4a93e24c5887395a08123c3d8791562cc850c12a437c3398a5e8468e30fa1cc3189310e2d4618db16229c7497e15a28c358a715e38c4d8449261d22b4a916230c2c4950ad2f4c7)
cert_33_17)))))))
(br 117
(br 113
cert_33_19
(br 112
(k 8 23 0x6c8a31ba314698649661b223c5786d1162146294219a32c6c88910e324770871be146628c925421c698d511e2b4668df2c42c4428ab19a1dc6c8cb07710e2c4518c52544485e8870ea4e86f97234ca70b10ca0ea17c5592a17a4684e8b11a63e86095a166364589423249f0c115a37c648608d527c538b92a432c608b113e1c42c48f13637c2c48310e34ccf0678d52546284a86d1a630485142324548ad0a927cb70ad18a15a364af0cb1e43149d0ad2dc548ab1ba5d82cc9d1623043b8629422dc3148d10a2e4668d330c304568d911e2e44a8df1aa1be538b70c515e678578b32842dca9294374538d509f2dc588c317237c2dca114a2a4b504388f0c632c698b133c568b317a30c648668c329c29cb51462ecbf0b51aa27c538570ca1962cc9509f16a284378fa2fc2ecb70b72b42fcc30bd34c16e5099e1aa2b4c50c51762cc5694a15a2ac5a8b718a334dd06599e2f4568c52bc81)
(br 105
(k 8 33 0x1fc498d10c70e21f4738db1d22046889712a20c2e8cb2bc36ca30bd1925588f0c51a236c6088f0c51e432c912cc18e344bd16636c478c927c354748c712627c608db17232ca706a8a718a2445f2a436c7489314618a318ad0d514629c748c716636c970bd1664f9620d12f4598a71722c46d88f1d231454916162354488950b12a45c8c50b918a3c8738c52cc8906385d1723447397a23c55895166224588e918a508608e91ba0a7254549aa1e42cc9111e2842a42f88b1422cc4f9624385c8c51d22c45686097a1822b48f0490be20c468e90ea204d5196428588c50b122c24c6295236c32c2697a1aa374b326c3a4448c51162cc608cb11e09f2bc910c52ac254851ce6b86a89f11a23c6d86a94e35c648e92dc39c6d8c713e374c30ad1ba28c748b718635c5397e10626c7488f17e39ccf)
(br 103
(k 8 24 0x1462545c996196608bd0c11962a81025a9963045c8770ea3344f9863a430c528d70bd2d41965a8c1254710cb1ae2c45f8c304996a30c7491e3e86595e36c2fc5789f1462042bc5a8c117a2e4a51ce6884289d1862d45e88312a28c14a428bd3442f41b94239c4b8bb2342945d8c309e24c358971462d41ec4488d254438db1d26f825c689d232c5d84b8cb194668bf10e35c1ae748cb2c4518a51be4d81726b93a25c408bf11223435cc11be2942945f92a28c2fc518d91d25096e1be2dc618cd12e25430c7b17a1624d8388b70be254a31a26285e8db13630c628d11623a4c70d71422fc68851136364738831be5582fcbd11a2540bc5f8bb12a12ca51360b23489f10214a254b118a35ca9)
(br 107
(k 8 25 0x2d46385a9222b45d8628cd1b223c5a8e92942cc8d04998e3645996218a2745a88d1622585988b1922d45692a10224c458b339c3a45885892a364668c91ce3d826cd919624c5686c916254294e91ce5b82d4cb0a513a5b8af18e1964a8c51be5382dc4a89b0d2628b514e324598e92ac39cbf02998a3343e8b11b23a432c668c523417e6c8d51d25b8b52841aa4487916e324748b31be6082dc5d92618a2245994218e2cc770bf1926c8599ce438748c936c24c6d84309316e4a81cc4d96e2c45a9b232c850a71be31c6486d96a418638af11626c20cb51b20b52447396e36c6484695a2ac9f03649f2dc448c514a2b4588c715e13e498498af1b253827cb716a50897176334b9)
(br 60
cert_33_22
(br 61
(k 8 21 0x1b60c1374638df29c3045b8a313e358ad0b117c304569062ec3148f0db26c14a36cdd18e7483a44a8850e2304439b627c508ab2f43144f8bb1626c83a45f16e1dc5085492216e4484192a18e2ec508dd27c17c6e96216e6c9aa0be27c5b8d53243546e8a10fa2b43549716e14218c6f92a13625c5d89d1aa5e86c86b1d2538c332c1925b87d18621432c9b1ba2c44b85594e29430c509aa3a4cd06a98a36c5189f1161b65e8c704e9aa31c5c92a2b4608cd19214e31c479967382c4c10ce32c39c6f9161d2638658830ee324bd19a2ecbf)
(br 62
(k 8 22 0x28c4d8d21ce23c491860df234334d50e71aa4089a0c51426a8b515a26c290af06622c508569a22d43a89b294354950499aa37c5a94e1be1266a89b0e72845686d13e22c4a9620df344638b12fc2b46395218a354638c316628c31c538af18a488bf19a6e819cd50e62a4bd0c3152344358af11e2fc598df3042bc4f8a718e37c14e3a962334db0d513e2146288f0bb25c3046194e2bc5a8c70c736ce907399a12a26c688ea1be354344671ac36c328bb1245e87398215e748bf3240612ccd51ba2fc568e91b61ba23c5f97639cd90739661aa144518c9254368a115a22c2fcbd09b1161543888d1762845e8598922b4578c927c2f4588dd0fe324578bf176748748dd364cb)
(br 96
(k 7 23 0x6a8b11ce21c6d8dd0b11b63f86d8d114239caf0d51ba2f45888b0fe3a4688438dd2745a94e13e2c42c8b517a284cb0e711628c3188311a2d429ccd1b6344951720b13546e8b31b614e5e9521d23346d94a19639c668dd10e2a45a95a0d52ac518cd1ce2946888b31415a36cd10e718a668b50e732c8f0d514a22c4a8b91ba2a46d96e0cd14e428a11a215228ca51ce2c46597e1aa3a4658b31b6648df)
cert_33_31)))))))))
(br 116
(br 110
(k 7 24 0x14e2d4d919a24c558e117a09f334b71922e42e4d70cd3945186c95e3045681fc8b18a3347289b1321ca5384b9c235cb305e9ca304498b31622646b97e14e2441124f8a71362442d4588fe1f4d917e2dc4c9860a9132324e519a16e528bf1661ca2887111a24c658c31722f46b99e12e24c5f8a90bf17a2ace51b217a6b8e116613e619020c52fc3f8a315e2f4648b31ae6d8d5)
(br 109
(k 6 18 0xc718a3042ec8b17e25c35c648d51763f84f8d72341722c4d518a698638c91ae538528ab1aa5186793638429c698971ae5484b8bb16629c5588f1363846995e2dc658558ad0e62f43546993617227c608bd294d9)
(br 108
(k 8 25 0x35c698e518e314618618b31724288906993a3944b85990a24c638d52442dc598c518e354cd0de2ec23c6a86f17221c26c9d12e24c6896a1763342246a8e52d4599320b927c2f87f0de21c35c8f16e16e4e8d31ca5084b8b1176354668991a219432cb50d111e24c5d8d51f42d4890e519a2dc5d942314314b929408b294b718e35435cb30a524c2944e9721a22245c89d0b7294b520c13a5b88f176314638d528c3145a85c8c522c30c4f9421ec2e49b29c2dc618c719a2746b95218a2a44c85b8c31ca32c5d94a14a2444e8a913e2143a8bb3345895610e25c638b1172294538d11ca56835cb71aa09b35c6190212e3781ecd720c2eca51721ae1ec4d94e3143342f8a5106558ad2f417a538b11561ca2f4830bd1bc5c8a50b51a6394a10a728c498bb1a2608e7)
(br 107
(k 7 29 0x2e44993e2844489d0aa1dc618bf1660c33045a9a21c44782745d12634c588c91963f84987f0f62cc618cb2342d4588ad13a32c648771f44c82e49f0fe1b4478971322d43e8c90c72b4a70d12dc07524c5098e344811360b511a538931862dc659160510da688bf1625286895619222c5986992629caf0c938c1c4648a513a1a24b8b12f422ccf)
(br 105
(k 8 21 0x304b50b116a5687b0e122440827cc715a334478cf1d44385792e39c32c3989718e18e608d117e538588cf17e3346890a0c733c4088b13e3445688515e334344e708929c7091a152334588910ba2d46388d12e1ce448a71c26a86389f1ce2a45f8ad073234668638d51ec3348b2643542b4cf0cf1aa548bf14e234354b126c2b4608811122ec588d52ac1d4638cb10e2dc32c3907518e4686b0c226c0ec6394e19e458668bf2642dc6a9625c82bc2f98e2ac2bc870cb2e4608791a2628e5)
(br 103
(k 8 21 0x2ec688630668c926c4c8c215a2e43088317e398668c91c4394264850da1cc478de1363447d11a30c162728cd22c4983945f9362646892e0c926c588cb06f1aa2343388728426c970e51322347d0e519a458c32bc19224c729422ec31871172274668ad0ad1f4c70c31422b4478bf0c72e43544689724c688728bb186529521527182bc2f8de1c43445f94a17e4984999a3240e23b97260818e508c11bc186729021ce5289319a14224ca91c6354a30e51622f42fc3688714a4e88311a2e4638a10cd17e54831ca112622c5294638cb7)
(br 61
(k 7 19 0xa529c6287d1422a4438658491462c49b15e2ec2a4718730b62ec439861aa324658fe1862fcb339439417a539922cc6289713e2bc5f9822e41ce438738e62bc152738cb17246893162354728729866384f8b30ee2345e8af0af25c618c9384196324990af23424c5295218e5983944f8c21bc4c89717e2a49b1c238ccd)
(br 62
(k 8 20 0xbd25c7088f11217a268d50bb324388931a211e3546d15238ccd0cd16e2a45a86517a2bc388d11860bd32c618c514e294688d51e410a7189d0e31b4288891aa2285f8ab1a230cbb15a0c620c5d8c315e344c93941a23144e84d9121b4508d533420c548a511a19a338c90bb19a27c451a215c569ca0a9394e3204344728770a338c38c5e94e314708bf3042fcb10d515e3946684187111a2dc3a88138c3b82bc5b1624c86187116a5382a44d14e20cbf176384c7)
cert_33_43))))))))
(br 115
(br 107
(k 7 25 0x14a5d8c522c2d8cb15a2541425d8cb2242548513e2c4689821761a44487b12633ccd0c113a30ca705d8d1304668dd10a274658a716220432c9f1fc2844e8c519e29c498b124413a5d8ab19629c678b11a24b8b31c617a25c5388f1322b43445588b122224950d1204598608bd27c719a618234c668c51120be418688cd2643048b0d327c598e32bc2ac4889d16e1623f8af0bb17a4c86993e1765085d8cb25c528ad18a5a8db)
(br 106
(k 7 20 0x1222fc3846d8c537c648cd1960b917e608cd0b927c5e8dd1b637cbb0b11ba29c668c92a41522ecdf2cc13a6f8bb0bb2a4304931922cc8715a1723043e88304e184318ab15a2a41e489081152538cb0991922a4b30c1176439a61563845f85d8ab16227c5f9062cc3044a9a632c6690a1523145585489d1624a86b11e29c5682ec752cc6e95e1322c4598a1196384cf06b0c21e4d1)
(br 105
(k 8 25 0x1921a2318cb1823343346089906338c3b0db0b23342e4d11d42bc668d10c909a344a71564a85789915636c418a72042346f8631262bc4a8cd1062ac658c12244586095a0d11162647188928c6586d1be2b4b30c11b6344558cb1022bc4c8b31c64f8608608911162cca71261c6408db0cd1c64c8ab0b31c64495214e15c1e4438a319217c7516637c6683046487a204598e327c3388b1122b4a10518af09a22ce3196264568c913e36cb50c10b532c234b312620c558db2ec1b65b8c113e1b62e47516637c1e44a859906334358990ab27c890ab0be23c5495a5e8568891261fc4188d0fa2542546497a36cc705f1921923a8930c9204358608a91025388530c10208f166648bd284668b90e2568669be2ac618568af15628c6691224c324e313e678e5)
(br 104
(k 7 22 0x274608a516a23c648b917e384639961922645089f19a184468b711e2942fc7f14e518538bf1ba2744883e8a3162324c71c24987285f19a578418bf18a27c132658b1152668e11ba558658659ca23c5f8811563144e96614231c5f88d1ca2c45b8528c71622fc4e8e51d429441956384598cd22c05f2cc588b5394638599163145c8bf156384cf0cd2f42cc298a90fe2ac5c8b5132438db)
(br 103
(k 7 21 0x324ad15623c658cd0c72c437c728cd0f632c851c61c631c5c8308c724cb50b32f45f85e8cd2ec2e4428b516231c314af29437c8b0728c712e569420ad37c638bf19a39432cb11424e89f0df1162ac708c31621be07337ce12147191215a38c8705a99230c30c5a94232ca3)
(br 64
(k 8 20 0xcb142728598c71424486189717e4c8394cb12e31c910c72a437c5289713e2a46e9c21be2ac728a71963842cc538a91724b86589d14a29c6392227cc50c71421b65485b0a92445186f9c23e8628c71b65a8384c738c31c518b512238c4c8db1725782cc618ab13a25c5789514e2dc638db37c36cb51ca2a4719620b719c7285196a18e578b31b664831c6f9162e4648ab0a91b437c9d0aa0e137c790ce2cc31c6492e1ca37c9116a1b64c97a07293228c498b932c2acb117a38ccd)
cert_33_53))))))
(br 114
(br 104
(k 8 22 0x30c770fe3844895e1762d46f8ad06a9425789120c3047305d99e30c5287916a4d8264af10a32c8f06199e274418ad1c223c608568c118e384a51aa5182f8af0d6314638528911066488f1ae26c6f8d529c13a428a115e2b4478df1aa3846b95211e106678d52dc2dc608bb1921c25193e0bb2643a88118627c4d8b714a5c8518df15a2d45c85d9c219e30c6d16e3348b02a4b90da31c6790a2bc50870906294538d50c71866b90e04d8992845a99e37c638b919a106648e11aa35cb10529962b4668d70cb1764c8b918231c3247094608520c9f0a5196334a71362c4b30a10a10ce2d4548a726c5987714a3244f89537426c528b31462e44e8cb18608f2dc678f2374d9)
(br 62
cert_33_55
(br 112
(k 8 24 0x36cb90832b42f45489914e3985e91628c3d8ab1821b62d4710d714e2ac890d716a304950db27c2f4a10870ee2345e8b1314648cd0a907918a26cbd1062642b4518ab2846f96e18a25c5b84d9522e417a6f8d718a45850877156314a30891aa538b52fc2ac608db132182468af16e2d4c30d91ae3543d8a313e2ac6286296e18a5f8518d9156224c30c31b22a46289f1566485f8db18a2bccd20430c6285c88b17a3144e90a0de2246293218a568a30c517a5b82f4c527cbb0c115a254538a916226c6f8bf156364b3)
cert_33_64)))
(br 113
(br 62
(k 8 23 0x12e2146989506d98e32c4c87f152254a516e37c0872b4bf13617e5087b10a36c4a8d33642bc598bf1b208a5881626f88a4086996e36cdd0df1ba2fcc30d90b61d45289b18637c2fcc711a2ac588db2d42fc4f8a90de26c5584f8ab16221cd308518e26c7911a1526e85688d1625a8c331437c6c8751822144c8b10d921c6d8c31a627c4686d8c313e4a86c94a14a2043898e314d102c4b714229cd31b6364e10a5063986234709823146c87090a254364991ba2dc19e608b71ba1624286c92a5a8cb2f42dc538b318a27c6d8ad156374688df18614a29c6d8b313e4286d96a2f4d506996e37c688bd15a29c18e3c9422c437cb30c318e4889709f2bc678d51b66b836c558a91e46a85b8d53043745f8c119e488bd0890c63146d8ab14e25cb51a230cc9)
(br 111
(k 8 28 0xea32c598bb19e23c688688bd1962eca11a625c6c89b1ba0c310633cbd10a34c4b89b1ba344910bd1ba3446589719e364950dd1a24686c8c71a61d4488cf1a23742ecab26419e5e8d918e09a204a1176374ad05d8b3114638af10617a5697218e32ca70d51421946e8ad19e1ba4a8970bd244538d71b25482445c8dd19c3747917634c344970dd1b2538c71865b816e4888b0ca1cc4a8559ae5e85e9720439162dcbd2343d89718e32c5d8a71a65f84c89514e2dc548d528c2ec6385496e2fc2fc6a97232c618fe0ad19e2545f8bd19c354678c717e3c83288f1122b46e8bb2ac112338770ba1ac3a8ad2bc354a314e5a823c598bd16e2ac4885118617a4c8338912d46c8578971b22c88a17a364688dd146568a92c431c2844a86586e2dcbd1ba2e46a8374792d432c5e95e12235ca90bf2c4a5)
cert_33_73))
(br 112
(br 110
(k 7 24 0x13e3341b6668d32bc32c568a918a3982bccb22c234668930f6324588c514a354548fe0d5166698cd19e4b8870d509b2b46590a0cb1aa24c438db19e699060cf10e6987f162314b70cd1a62a4498c916e2c4a30cd29c6b8598cb15e3146b8b1304558b50930bd34c5a8c91ae408b9)
cert_33_83)
cert_33_94)))))))

end Case32

namespace Case33
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 33 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 33 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 33 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 33 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 33 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem cert_34_0 : ClosedState 33 238 (0x440000000000000000000200000000, 0x1000000000000000000000000080000000024000000000000000) :=
(br 102
(k 4 11 0x1664d8b11c21ec498bf1862846a8d7)
(k 8 27 0x6a8c117a25c5782bc6592e30c91176324498688d51824688909b11a2f46287b19624c354791b22e4448e128432c618791223645d88d18e384609021aa3045c8b718637c5f93e18237c509621c21e44b8a12b41c25c87b11e25c658bd1823143048d15a17230c890bd37c588d528c1b25c8e1136172408b70b1234438910df19624c588bb1c2364a10af1c25185c98a1b24f8c32ac324578d91c22dc478c113e1c25186191a2fca90368931b2324449c21bc468c309b15e30cab17e156488578c93546590a1422b45e8508f23044b86190e3442fc8d0bf3844f85c8c118e30c70956196384608c321437cb10af314648fe15a1b4488bd14232c6f9ae0af344568670f621c30ca91122e430c9f0891862e4ab0cb2fc6c94a18621c4f893112214578c71962345f8ab0e1294234a90e128c6f8d72cc3845b879166364354731821925e88d0af2242cc9115a30c384c70b135c35c618bf27c2ac61936538b5))

set_option maxHeartbeats 8000000 in
private theorem cert_34_1 : ClosedState 33 238 (0x440000000000000000000200000000, 0x1000000000000000000000000080000000004000000000000000) :=
(br 65
(k 6 18 0x8f1622fc6a8cd0ba1943846291a1c22a45887b19a3249108713e528708c11362446588f14a5588918e19a324528a92cc32cd70e116627c5388f10e2dc6a8c72b46f8b5)
cert_34_0)

set_option maxHeartbeats 8000000 in
private theorem cert_34_2 : ClosedState 33 238 (0x440000000000000000000200000000, 0x1000000000000000000000000080000000000000000000000000) :=
(br 62
(k 6 17 0x384c715214235c549be2f42e46f98217a24c4f8c72b4324608d72143845f8ab1222a4c50931462044a8c532c384648b312e2943486f09624c568c71ae27c8319a1722fc649aa18232cd9)
cert_34_1)

set_option maxHeartbeats 8000000 in
private theorem cert_34_3 : ClosedState 33 238 (0x440000000000000000000200000000, 0x1000000000000000000000000000000000000000000000000000) :=
(br 103
(k 5 13 0xa92845f9363642fc6c8c91f4438558a1152528ad1863145a8d7)
cert_34_2)

set_option maxHeartbeats 8000000 in
private theorem cert_34_4 : ClosedState 33 238 (0x400000000000000000000200000000, 0x1000000000000000000000059940400000029000000000000000) :=
(br 109
(k 5 13 0xb319e2244a8a934c0b334c528e3284428ad304408af1960565c8d5)
(k 8 25 0x2b4529a631c15a698930ee39c579021d238c6e8af1362fc558c92241d26992232c04b8ba3a45d89309e569a65083a4558891c62846e8cf1926998a19e30c6e9720bb34c4383a4d31c64b832cc739c214458971765584b98a26c53826c438c90b62ecd327c5c8dd2c4126698bb1d21c6374b11562dc31ccb15e09115e29c749a6628b919e518738dd0d62e4748b10748bf2b45987399223c3a46b1621d221444895166508c50b138cd32a42c4d5015a438911f42c86b112374628b1176738538cf11a2a46e90a1c631c628cf2dc39c538ad1463a4468b727c19e3e839cc90d639828ce721c2dcdd18a4781ba3e8c539cab0c916e2ac7196608533c378e710e3a4598b718a056538ab2842847388f0e911621c6288f156678b718e38c34cb10e727c38c74952528568258a50b22b46519e1564d8558e6144468528c5284599960a133c638cb14638c3597214217c7385d1662c4639aa608b5))

set_option maxHeartbeats 8000000 in
private theorem cert_34_5 : ClosedState 33 238 (0x400000000000000000000200000000, 0x1000000000000000000000051940400000029000000000000000) :=
(br 111
(k 7 21 0xb10db1761763e8970ea5086a8bf1a628c9503b8be24c85063962468508db1a64484493e2cc2ecb71961762c4508d316636c4398a17e112588732942bc31c3d18a1544a81593e1244e85919217e144478c5156529720b317c158c91262943549b1c62dc5c8a313e54834ca116229c4388b12e2fc5b8e318e073274c90c914a34c8914627c324a92b45a8e9)
cert_34_4)

set_option maxHeartbeats 8000000 in
private theorem cert_34_6 : ClosedState 33 238 (0x400000000000000000000200000000, 0x1000000000000000000000051940000000029000000000000000) :=
(br 94
(k 7 22 0x648ab19636c1ac618db0ee18636c609361ec304890910fa224678dd27c26c6e8099821446189f23c628cb04b8a919213cad0ee30c628db2842b49506b12a36cab0db24cd305189b156608a712630c448cb1c6254c70d316e578b90d31262cc718cb1561cc518ad37c748b5)
cert_34_5)

set_option maxHeartbeats 8000000 in
private theorem cert_34_7 : ClosedState 33 238 (0x400000000000000000000200000000, 0x1000000000000000000000051940000000009000000000000000) :=
(br 65
(k 8 27 0x2cc4f99232c558db0cb1ce1b45494a26c2ac2f84f116174588db1666a81521b43a8c5304870de1ec468a511218a1846593e24c4a8cf0251462343a86513e24c528a712a568659d218a38c648a115a14a4f8952c42a4bf0a11262f4739b66985e8b10b317e32c5895a25432ce90e91ce498b71aa136558cf31c0748ca628bd192698ab17e38c6a95e196314328a717e2cc718751920c90ac7b12a2345588f1260db304b719e09534c6d8bf2b43049b073982518af18e5d81c4d33745a83247115636c458cb1763a4df)
cert_34_6)

set_option maxHeartbeats 8000000 in
private theorem cert_34_8 : ClosedState 33 238 (0x400000000000000000000200000000, 0x1000000000000000000000051940000000001000000000000000) :=
(br 63
(k 7 21 0x1221462f85d15a27c678a51b61b627cb902f8ad10636c289820cc1822f9122ac718678ab0ee24c71021c5292e2ac4d8a710a6094212a479a60b318638cad0d6254458ab17e638558b914226c244509a62746389519e2fc618af1aa6582345097234c4289b15a294618db0b93142fc619526f8294639be23c31c559961be32ca30db3045486993e0cb31ce71ba58834c9305f092428698c11222d8af0d327c34ca11963745e8d53a45a8c9)
cert_34_7)

set_option maxHeartbeats 8000000 in
private theorem cert_34_9 : ClosedState 33 238 (0x400000000000000000000200000000, 0x1000000000000000000000051940000000000000000000000000) :=
(br 60
(k 6 24 0x14a1b6378738a51fc4f88f13633c2d8628d218a32c6d90a21c74833ca51d239ca10a11ce26cb914e35436cb730424c2b4c319610e29c6a8bf2e4418b718a3a4df0bb1d224c739920e31926f8e919e39cbd0b73745a8c7)
cert_34_8)

set_option maxHeartbeats 8000000 in
private theorem cert_34_10 : ClosedState 33 238 (0x400000000000000000000200000000, 0x1000000000000000000000051140000000000000000000000000) :=
(br 107
(k 7 26 0x2f45b8c3166184578e913632c16632c749be508790a10e91ec6189b2241d2699221423a4ab17628c528dd18e1a619c478a51122b4618611222143c87f12e18e34c9d14227c738dd1925885b8a50c21fc488a31962c4c50d31be26c558bb196284830a517a30c6e9722d4678db)
cert_34_9)

set_option maxHeartbeats 8000000 in
private theorem cert_34_11 : ClosedState 33 238 (0x220000000000000000000200000000, 0x1000000000000000000000400000000000000000000000000000) :=
(br 63
(k 6 14 0x508568b72bc2dc518c11dc658b31be2e4628688c118a2fc8305c98e344438af0ca2cc3b8c118a5e8d705e93a284468a5166344658c51166c8c9)
(k 8 25 0x1ec488638cf26c2dcdf0ea23c4586588918a3b8254bd21c2dc6388d1be1922dcb927c6b834c9f1ae264678b310e23c628c11c2508638bb11e17e438df04717e37c9f1222dc7095a19e35c4a8c11922fc4f8b71c213e569462941be588bf18e384234b714a2cc5686397a5783a88f1822cc528c518e146568c90df15a31c9f34417e5b8ad05696e3d85690e234588951422f42545b93e344709b216e37c3a8c915a2f437c5b8d327c33cd70b71ae294569462e434c6b8b7172578cb21433c35c5f90e28c5d86b9721ae3645c93e304a716a18a2dc638a51162244285f8f22445d89f14e32c5a98617e2f4568751ae30c698df1a229c5a8b92ac2b437cd11563645b85b98a16e2b4639921be608629c22d4810bf0e21ec558d108733c32c770cf196428a518229c5c85e98a0b92f4678c531c6b8638bb15621c538ad0d12145f88115235c529be2d483))

set_option maxHeartbeats 8000000 in
private theorem cert_34_12 : ClosedState 33 238 (0x210000000000000000000200000000, 0x1000000000000000000000420000040000000000000000000000) :=
(br 64
(k 6 15 0xa515a3346a89d15625424cbd0cd3146c83146e8f21ac6a895146538d30910ea224568c91fc354c30629762cc6c8bd1be28caf)
(k 8 27 0x364598c50f6166354931ba19a458950b712a3b8668991221624a94e1765e8588c916e6f86797e0df13a678b711a2e45e8dd1aa244a90668c51ba498d917e44824cb711e3645d89d0d519c3645d8e21ec4c8cf0bd37c2243b8991222a46c87e4385b86d0bf3043b86f92a12a2c45384e14c6c8d5196428678a912617e438d91122e46e8bb2ac254628cd17a2cc6f8b12843246e8cb16e568628b91ba2c44a84a9262b4314a1156354a30679262146c8b30b32a433ca12940b7314871562b45f8b11221be5e8d92bc1dc628b71662fc6a8ad30c29c478af19e19e468bf15a2f4d30489662c46c88f0d519a458438cd33c22c6c95e1625c84a8669162c4a70ad2fc3745b8d51222b4a90bf15a5584a8b317e2c4368a937c648fe1962f432caf0cf21c568678cd1622b47f07115e284b318219e2e4df0771665d86098a32483))

set_option maxHeartbeats 8000000 in
private theorem cert_34_13 : ClosedState 33 238 (0x210000000000000000000200000000, 0x1000000000000000000000420000000000000000000000000000) :=
(br 90
(k 0 0 0x0)
cert_34_12)

set_option maxHeartbeats 8000000 in
private theorem cert_34_14 : ClosedState 33 238 (0x200080000000000000000200000000, 0x1000000000000000000000430200001000000000000000000000) :=
(br 98
(k 5 16 0x6b92618c258850af0e22844784b1723348b0ee30c6883888f1a2418e71be1465e8c7)
(k 8 27 0x304870f62dc5c82e4530d635c348e918e4185c8e91823f85c8fa0a517a6087110637c7385e9a23a46590a16e2947391618e2ec3e8e71064685d85d9a235c6091e13a35c5292a05e9724e8a51823a46f8e724c1326f8b719635c498a51d25786f837cb90ba36c8d0fe2ec6b85e92a1be6093e1d22dc5788513a32c6087b08d18e5e89f0bb17a688e72841ce2fc8b0be2bc17c850c12841a4751ae17e5b9461ae1be3a4608772f45c85c8e92343046b93639c5185c8e92bc274468df1d24f8c729c1823448d1ce2fc6b88512a274ab0bd06097a5385c8a717e1d44a87716e4c8a51426681965b87f0e21f44987b0de2ac9d19a2ec36c991422345e8e71a26c81164a8570ca294638e70c723c28c251823f828ca111e364578e7234668519ae29c304304a714636c6b936588748c10c12946c8bf13a334738cb1be618b5))

set_option maxHeartbeats 8000000 in
private theorem cert_34_15 : ClosedState 33 238 (0x200080000000000000000200000000, 0x1000000000000000000000430200000000000000000000000000) :=
(br 84
(k 6 17 0x254618d11be182344991362e453849869136304a50a70ea4685c8872f437c6888d10e1749f08d14a21cb118e3145a8d7)
cert_34_14)

set_option maxHeartbeats 8000000 in
private theorem cert_34_16 : ClosedState 33 238 (0x200000000000008000000200000000, 0x10000000000000000000004b0a90000000000000000000000000) :=
(br 106
(k 6 20 0x152158748bd19a1cc328ab11220ca70578bd114498c7196374448de1d22bc1c8c714c274448c70aa3e88b0459d2224c506293a234459b21164d8990911ba20c4a9a230427cdf)
(k 8 24 0x1162a44a89915a31c5b8598c719c30c548f618628c5493e658598548b118e1bc3e99649819a5b8c3182658bf1be31c4c8ee19a2dca10df18e29c5f9b60df24c508bf34432c508ab126154608c31a223c4585f90e0d1274498dd08a1544a8ad116304618ee31c2fcdb0b718e4f8668d117e518a73a42b41666e8bf1b63449d18e154af0a315a264458a90ab27c7482cc950aa5f82a95e17e2544c8a91dc3346589f1d25386d98e1162cc6582fc8b1547486d1526f97a1962dc334a711e2ac374b118237c528659865c86e86897e0ee4f86895e2ac5385498e0a72f4588bf1663444f8c119a6d85e89f14a36c748d10da2a4df20c14e5e8dd16e30c5c8cb0b710e254688e913e2b46d8bd19a0c49d1166c83744889d1522e46384b10e26c3a8ab16e498a10e92f42dcaf0748cd2745e88b364c5))

set_option maxHeartbeats 8000000 in
private theorem cert_34_17 : ClosedState 33 238 (0x200000000000008000000200000000, 0x1000000000000000000000430a90000000000000000000000000) :=
(br 115
(k 6 19 0x152244d11aa24c6689d19631c618b709b17a4f86698a36c334488a31b6538458a918a2245089f1b619a4d86f94e588628c314a304658a92e4354628c70aa578478410b224c688a10a9132558db18a2bc83)
cert_34_16)

set_option maxHeartbeats 8000000 in
private theorem cert_34_18 : ClosedState 33 238 (0x200000000000008000000200000000, 0x1000000000000000000000430a80000000000000000000000000) :=
(br 100
(k 0 0 0x0)
cert_34_17)

set_option maxHeartbeats 8000000 in
private theorem cert_34_19 : ClosedState 33 238 (0x200000000000000000000200000000, 0x1000000000000000000000435ee0440800038000000000000000) :=
(br 98
(k 5 12 0x1ce1ce37cb307494a3b81944d8e7324368c322c5482cc619be3a4b111a1d2638ab)
(k 8 23 0x39c3a45b8c11925982e46d8c937c748d10a119c0de3a48b0ce13c3d98e3582845b8c1192598ad0d60c939c6d9161183e89d0b91923a4689be13c5685e11621c1789d063966304588738d63785c8c91666f8761ce1261f4588de162324df0088d62cc6890e2b4470df0df16e1b44e8ad1d2344870c915a3a46d91624c5f0c11be3a439c568a93242746f9663b86f8739a22c45d86d8c711a2f8274c90d22343d8ee2dc5c8c126c166648911823445d89d0c91d2344df23c3242344d8b31ce6f895186192638e90db1863a45b95a4f8324e72fc1666887511a254508b717223c36c5d8d126c6181722a9be588324528e71866f8ad2fc2fce90ad16e254748931622345c98e578304e71be24c588950b72b42cc39cd112a2c45b95e30c324588c32fc7490a14a1d4428c111a17c5787d186176478b10e72b42e4588ad27c2dc618ad2fc749461a22b46088913231c2886096623c24c609362e4ab))

set_option maxHeartbeats 8000000 in
private theorem cert_34_20 : ClosedState 33 238 (0x200000000000000000000200000000, 0x1000000000000000000000431ee0440800038000000000000000) :=
(br 110
(k 6 17 0x1a237c5c89315e23c2fc608d122c112214c31822cc3488d1362e44e8ee2dc1dc468b11be4a85f8b316236c6f9520c317e2248515e24c5c8b127c294548911621d44698a11a2ccc7)
cert_34_19)

set_option maxHeartbeats 8000000 in
private theorem cert_34_21 : ClosedState 33 238 (0x200000000000000000000200000000, 0x1000000000000000000000431ee0040800038000000000000000) :=
(br 94
(k 7 18 0x2ac648751ce2ec3e8c509d1262ac598e737c17c459320d636cbf18e10a2349f05919239c3c89f17e31c5d85d8d1264ad09914624c629ba1a23744c8688ee22c648c512a7486888b1262cc264db13e3a4a106f92636cc103997e27c6e89b18a31ca9)
cert_34_20)

set_option maxHeartbeats 8000000 in
private theorem cert_34_22 : ClosedState 33 238 (0x200000000000000000000200000000, 0x1000000000000000000000431ee0040800028000000000000000) :=
(br 64
(k 7 18 0x18e5288d12a37c2dc598638b32bc3487d0b727c518913245d837c7399215e5d88d18e6282cc629925486491e073942294548951922b44d9be24c4f8a311e588314c915a234548a5186344e90ab0b337c4989b1760be24c568950fa2ac2395e18a638e92f437cc10b31d22c43449f1321262cc6091e2f4dd)
cert_34_21)

set_option maxHeartbeats 8000000 in
private theorem cert_34_23 : ClosedState 33 238 (0x200000000000000000000200000000, 0x1000000000000000000000431ee0040000028000000000000000) :=
(br 83
(k 5 12 0x5e8dd0bd3a4608810dd29461874889126294738c32bc3046f962162304a30579d22c4c506e9be3a4c7)
cert_34_22)

set_option maxHeartbeats 8000000 in
private theorem cert_34_24 : ClosedState 33 238 (0x200000000000000000000200000000, 0x1000000000000000000000431ea0040000028000000000000000) :=
(br 102
(k 7 20 0x1123496e27c931421422c48f0ea39c39c478d616e5285b92a08f24c739922646882dc931421760ec148591461d48f1ce176648991dc324738ad1a236c1661ec628c2344518c11323b8738db2ac9b0e917224c6d97a12627c39c770e21ec518b91322f44a94e0e92f4bf)
cert_34_23)

set_option maxHeartbeats 8000000 in
private theorem cert_34_25 : ClosedState 33 238 (0x200000000000000000000200000000, 0x1000000000000000000000431ea0000000028000000000000000) :=
(br 90
(k 0 0 0x0)
cert_34_24)

set_option maxHeartbeats 8000000 in
private theorem cert_34_26 : ClosedState 33 238 (0x200000000000000000000200000000, 0x1000000000000000000000431aa0000000028000000000000000) :=
(br 106
(k 8 26 0xbe29c3e86f0b2116278df05d88f1522345f1041f4408931162e82344c95e22c330ce16e314448a91163582dc9d1523a4458991be31c791ba15e5082745f1422cc3e86d0f222c548dd16e324950a10d62244a8e911e1b45e87d0bd2ac4c8a71523749105b8a90e622c618c71561f47381a0c723c578911ce3395a0a116e29c9d0ce0bb184338c91325788b0b714e2a4910e911224c4c8c92b429c598af15a5e85b9ba438598a90992ec538910b219c6e84995a1321f4458ad15237c638f20a6438ab26c39c4989b0c52bc538a11ba5886f9821d2324598c30c32341f4ad0e72a42cc589422f42446f92a18e2545d95616629c6f9824f818a538bd0e72bc548be112314589424282cc8d0e23a45e8990b311230ca7162668b5)
cert_34_25)

set_option maxHeartbeats 8000000 in
private theorem cert_34_27 : ClosedState 33 238 (0x200000000000000000000200000000, 0x1000000000000000000000430aa0000000028000000000000000) :=
(br 108
(k 7 21 0x1d24e8ab1522e4508ad0ea2643a45c8db09e2b4a50b926c37817a2f88b1b62cce90c52dc6686e9325386a86b0b211c508ab1861d4648b317a1f46e90e2c468829c5696e3742f4991762c46897e1622a4358570a51863b85b8f62b45d8a711a26c4c8dd08d2ac6885b97e4784e8bd0ba0b3274810e91aa468b912a1aa548558db11a334ad0a72c43344a8b91b62c4a127c5a8e7)
cert_34_26)

set_option maxHeartbeats 8000000 in
private theorem cert_34_28 : ClosedState 33 238 (0x100000000000000000000200000000, 0x1000000000000000000000607e8154180006e000000000000000) :=
(br 86
(k 5 8 0x1ce3946388d0a527c5f8c30950ee2fc2f8e3126324af)
(k 8 21 0x5f99639c4c8e33341663249d18a6382ec649964a8334e721c14a23c368e11322545d99a31c689260c51ce2eccd18e0c732c9d1c6558638cd22c1222243b8951c238ccd1862946892e0c31762fc30c4c92e31c29466916314314ab32c0952dc4c99a344933941761761cc4796e196378e303c8d132ca50629965599a08933439887186638e50d111a314478c724c9f04e98e3340f26693e394709420cd1a2294e70c7116344931ca16e19a5985f11e30c718e11ca5094608b19630c4491a32448822c8d1225589707299a4c8648ee1664a85d895274394618b7192254489461962649f0cd13a2dc618e12847195e13a324618951322fc18a5789312e2845289917e344e51c2588144368991125b85991a1c432ce11c6132324558c31c6384c707199a384e70448e3334a50e31c20d21e424c3291a384578891ce15c7199a628708e3344588658e31922ec6885d94a186518b139481))

set_option maxHeartbeats 8000000 in
private theorem cert_34_29 : ClosedState 33 238 (0x100000000000000000000200000000, 0x1000000000000000000000607a8154180006e000000000000000) :=
(br 106
(k 6 18 0x394638c30c21a24089d0e218e3942b0d11862386895615430c6f0c315a26468891126458e705d81a668688c3234628e1)
cert_34_28)

set_option maxHeartbeats 8000000 in
private theorem cert_34_30 : ClosedState 33 238 (0x100000000000000000000200000000, 0x1000000000000000000000607a8154100006e000000000000000) :=
(br 83
(k 5 14 0x2844882bc5d8da648b719608d19230ce52944f8bf06395e24c6495a0c7394c50d528c738e1)
cert_34_29)

set_option maxHeartbeats 8000000 in
private theorem cert_34_31 : ClosedState 33 238 (0x100000000000000000000200000000, 0x1000000000000000000000607a8144100006e000000000000000) :=
(br 92
(k 6 16 0x32c771260a513a5b8c527c38c7292e28c31cbf0e51c627cab0c539c3946497619223c3b8b11c6314558cd22c38c19c4e8e318a1c64598e2ac8d0bf354538e1)
cert_34_30)

set_option maxHeartbeats 8000000 in
private theorem cert_34_32 : ClosedState 33 238 (0x100000000000000000000200000000, 0x1000000000000000000000607a8104100006e000000000000000) :=
(br 94
(k 6 15 0x3845b99a3944c83448f1123144693e30c12a39c5b99a558a705c9ca3348b0e524c3245d8e114e264498d517e1ca618551a24b82dccd1ca3146186892e3547194619a324334b711a2fc24c4e9c2314518e3186578ad)
cert_34_31)

set_option maxHeartbeats 8000000 in
private theorem cert_34_33 : ClosedState 33 238 (0x100000000000000000000200000000, 0x1000000000000000000000607a8104100002e000000000000000) :=
(br 66
(k 5 15 0x6a8c509521c528b91a217a2e4770ab27c5f86294e1aa3244a8b91a2408a115a32ce5)
cert_34_32)

set_option maxHeartbeats 8000000 in
private theorem cert_34_34 : ClosedState 33 238 (0x100000000000000000000200000000, 0x1000000000000000000000607a8104000002e000000000000000) :=
(br 84
(k 5 14 0x1ce2b4408d50c630c32ca10d62fc39c5f9562e42fca30ab0e21e44388114a344508b91aa728e1)
cert_34_33)

set_option maxHeartbeats 8000000 in
private theorem cert_34_35 : ClosedState 33 238 (0x100000000000000000000200000000, 0x1000000000000000000000607a8100000002e000000000000000) :=
(br 90
(k 0 0 0x0)
cert_34_34)

set_option maxHeartbeats 8000000 in
private theorem cert_34_36 : ClosedState 33 238 (0x100000000000000000000200000000, 0x1000000000000000000000607a8000000002e000000000000000) :=
(br 96
(k 7 22 0xe124c408a31c61165287719221c728c30d11c64686893e29c2cc538c32843245f8a71c2638468d11c229c9506692639c638e51c21dc5c8e30ab29431ca7314384718d12a42fc548c913e5884989712a3245389f1a25e8b5)
cert_34_35)

set_option maxHeartbeats 8000000 in
private theorem cert_34_37 : ClosedState 33 238 (0x100000000000000000000200000000, 0x1000000000000000000000607a8000000000e000000000000000) :=
(br 65
(k 7 17 0x728e71821ce294688852fc3943a8811222848f0c50e5344344e327c31c950389ce3249d0d12b4394389aa1262ac738d51c66684e85b1562545b8c517e16e728cd2bc334719c20e1334428a313a264548c51c65e84e85d11627c5b89917e1d47084e8a115e384cd0a90ba264629ca1ca7184e97a658b5)
cert_34_36)

set_option maxHeartbeats 8000000 in
private theorem cert_34_38 : ClosedState 33 238 (0x100000000000000000000200000000, 0x1000000000000000000000607a80000000006000000000000000) :=
(br 63
(k 7 18 0xe70d225c5585395a30c4a82d88b0da6a86a8ad17a2fc658568bd30c4b8598d521c2fcb10cb284688a539431c598c30e322c4f82d0da2442fcd117a608598973841a25e8b30a51263545e8a11dc2f4508d514a2b44189327c09d2cc528972dc2ccd114c24c5e88712e354728de3842bc348711ca12c3b86d13a1ac7098a18a27c5986b142518558af18a738e33345a8c9)
cert_34_37)

set_option maxHeartbeats 8000000 in
private theorem cert_34_39 : ClosedState 33 238 (0x100000000000000000000200000000, 0x1000000000000000000000607a80000000002000000000000000) :=
(br 62
(k 8 22 0x12e718e10fe2c4498bf12a2e45582b4c317e2c4558e70619c63545f8ba1aa41823ce71c44989912a1ce4b8b91c2638384c72ec658638d50c11923186492a174324930bd1aa2d8b918a18624c9109112a2644987f12e2585c89f12e3548b15a1aa2fc628b9176558618bb17e528578ab14a25c5d9961962845c8992a432c578a31aa314718ab15a27c810a90b629464906728738bd0ee354448951ca31c418a10c711e27c931462b4608658c71322f4af0d52ec648e11c6668b5)
cert_34_38)

set_option maxHeartbeats 8000000 in
private theorem cert_34_40 : ClosedState 33 238 (0x100000000000000000000200000000, 0x1000000000000000000000607a80000000000000000000000000) :=
(br 61
(k 7 20 0x718234b917e384c711e65866926182538bd0cb17a3046389719a344e50cd2843946388712a294518528e138c5e8fe1c6384d50588ab17e23ccb1260923347090627c2fca71422f4af0b91821021d8870cd24c31c688cd20c5389914a152304508fa3543345f95e18a708bd39c3546586394e30432cd12ec3942a8e119a2bc5d9920c739c728284812bc468bd1961d4588c50629ca5f8d51c2618b5)
cert_34_39)

set_option maxHeartbeats 8000000 in
private theorem cert_34_41 : ClosedState 33 238 (0x80000000000000000000200000000, 0x1000000000000000000000700fc004600007e000000000000000) :=
(br 96
(k 7 18 0x2fc588991c62a44b832c6e8bf14e7288b1c6368c5142196196208b71861e4508b918a0de5d85f8c529c394628c7176168b129419614a368c323c6508b14e2844c8c5174186508324a11ba548a7122264bd0c71122c4648658c52945b8a1079112284a717a4f8df)
(k 8 20 0x6f88d2e45b83945c8db324628e117a4482dce524416e2e4e51be2242e4bb0971ba324db2641b66f8c71c22449d05f8dd2e46488b0c936c9f06d9be186638b31920c72f4649ca1be7094205097a314658e131ce30c90b3284718e112226436c4c8e137c870c51ca3245c8db1221be4b86598e1963286288b18631c648ba1ca6e86f8c727437c638c927c719621b631c5f8c90c73143245c8df1864785312221c37c991c218623c708c9284384e3294192728df11a2ec5889d14a3846285b8df30c7185b8649362e4972bc11a224e51be1c2314a50df27c37ca10e52c437c5c8c92bc7194e1ca0c32ccdf0db2fc37c6491e1be3844b8552e437cdd0708db37c9d03f19230c7088f29436c658b10aa4f837cbd1922cc7088f2841b66f95e196384c70cb38ca9))

set_option maxHeartbeats 8000000 in
private theorem cert_34_42 : ClosedState 33 238 (0x80000000000000000000200000000, 0x1000000000000000000000700fc004200007e000000000000000) :=
(br 86
(k 7 15 0x2cc658e1394638618bd18e5485987517a3c88f0e51be2fc7089b15e4c87094a1be394709421965882cc610de28c368c31522c4c905489b3245b9c61963846182a4c324c2c4728cb29c5f870922196244709c61c25286194237cc1)
cert_34_41)

set_option maxHeartbeats 8000000 in
private theorem cert_34_43 : ClosedState 33 238 (0x80000000000000000000200000000, 0x1000000000000000000000700fc004000007e000000000000000) :=
(br 85
(k 6 16 0x17a568468cb1ba708db0e517628c4d8b724430c608bb2c41b65e8b11c2304a10df11223c6e8e129436c508bb314394638e11ba2c4618bd0cb23c4486598a1ba4f86d9425485d8df1c24c85f89b18a578e3)
cert_34_42)

set_option maxHeartbeats 8000000 in
private theorem cert_34_44 : ClosedState 33 238 (0x80000000000000000000200000000, 0x1000000000000000000000700fc004000003e000000000000000) :=
(br 66
(k 6 20 0x5c88712e23c5389b1562947089f37c5b8a30284a3394c90368d62cc298b10aa2244b8c936c324ad04d8ab1b6728df1866e8e308b13e324718a71861c65686f1ba608cb)
cert_34_43)

set_option maxHeartbeats 8000000 in
private theorem cert_34_45 : ClosedState 33 238 (0x80000000000000000000200000000, 0x1000000000000000000000700fc004000001e000000000000000) :=
(br 65
(k 7 17 0x31c36c8d13a2f427c9728c28c4c8bb18a6083145e8a73046d8992ac2cc2a86b1422ac8f0559822cc6d8e511a2f44d95a17a3946086d12e24c5d8a52dc3945d85c8b1182628b30ad182238608d60f22348f0c11325599615232c478b31560c4568bd18e6f8728a706237c4e8b71962c45c8bd3742f4548b312e2b45588d19637c6e9c20e5324598bb162384af08511a2746d8ad19610a478ab0c12dc528e115e374e3)
cert_34_44)

set_option maxHeartbeats 8000000 in
private theorem cert_34_46 : ClosedState 33 238 (0x80000000000000000000200000000, 0x1000000000000000000000700fc004000000e000000000000000) :=
(br 64
(k 7 19 0x418af10e264508a513615e4998a6f8618a90be25c448b71721723b85c9062c46489f394394dd0c511a2845482bc7528c528648b7394c71c619232c2a45388b2b4378e31321523945f0c927c3944998a37cc10628c11927289313a2cc6f8e31ba7086d8e11ba314384df08b14625c488a90c63246e9ca1b65b86f8b71b6224358911ba5c8728df264394558a71322cc628c315a4d8708539562645b8df304bd)
cert_34_45)

set_option maxHeartbeats 8000000 in
private theorem cert_34_47 : ClosedState 33 238 (0x80000000000000000000200000000, 0x1000000000000000000000700fc004000000a000000000000000) :=
(br 62
(k 8 22 0x23c5f8bb14a32cdf0b314e2246485592226c4c8bb18a196244649020c9314970cb1be569ca0bf394578ad1922ec5890631c5086394619232c488b105f1dc08a249021ca2fc7518e6e85889d1222146486589d2a437c811ba708e306294e2ac568718ab23c5186488f30c708dd0c31c2284548651623747704f0da38c384628ee5f8418b115624c5f86b1423744b8e131c1ba7297637cc10519ca38c1466e8e31062842e899192608478a329c374bb1b6314bd)
cert_34_46)

set_option maxHeartbeats 8000000 in
private theorem cert_34_48 : ClosedState 33 238 (0x80000000000000000000200000000, 0x1000000000000000000000700fc0040000002000000000000000) :=
(br 63
(k 7 20 0xc114609737c6e9861be30c4c86d23c304374c31dc3746289b1cc314930e51be1644d8ad1224586f93e0bd28c429b61b6374830c10d228c4d8991225f8608db0db2c44989b0c11622e84d8ea136528bf11e6382985883e1a43689f0d623c3943589f2044881ca3c98237499172274cb0c30ad17e6389f1b63744889d146718728e318e22c488df14236cb70628bf17223ce51be3745b8e313a32c509c20e13942c89113238c588b918a578c9)
cert_34_47)

set_option maxHeartbeats 8000000 in
private theorem cert_34_49 : ClosedState 33 238 (0x40000000000000000000200000000, 0x1000000000000000000000785de00e6080020000000000000000) :=
(br 62
(k 6 13 0x1762f4648e113629c5f8c530418e5e88115e264528e112e284719460618be608af1322846d8649c64286d8c518618a4086d94e38c30c8d12614a2846d8c525cdf)
(k 8 19 0x578324629be304b90b117a2e4930449c23244a8e31ec2e4db18617a3042fcc311a192144af1b62c423c5c9c238ca30b918624c3d8df0c52c417a518df36c9b0648931c65c88d1c21721ec9b1221b638caf04a97224c7098e5081926388f17e38c709461866087094237ca70db15e37c7189106f97a24c718db2e4a903d8c71c25094a0c32e46d88d12e384528a709738c478628b911e324c10e312a2ec468a71c236cdf21c1c230c5287e12c4686517a2c40b92fc3b8c3384649822641c25c8c513630cdf142182538608651be29cdb0a71862bc6f9c642810e18c3b8bd2e4618a912238c4a8a73244686f8a325c32437ce314a508528e318e2e45e89136c1be5c8a114e28c4688f12a709020bd11e2bc639721865f85c8bf1be1cc6f05f97a348508db1324b85c962294182314bf1b637c30caf1427085e8a11522144085e8f221c4c8db11a25c579c63247f))

set_option maxHeartbeats 8000000 in
private theorem cert_34_50 : ClosedState 33 238 (0x40000000000000000000200000000, 0x10000000000000000000007859e00e6080020000000000000000) :=
(br 106
(k 5 12 0xb915e224348c7284458bb0579424686f8db25c7085d86f0a712e2bc5d88f24cbf)
cert_34_49)

set_option maxHeartbeats 8000000 in
private theorem cert_34_51 : ClosedState 33 238 (0x40000000000000000000200000000, 0x10000000000000000000007859e00e6000020000000000000000) :=
(br 79
(k 6 13 0x314718910bd26c548c30d524c314638e315e354a306a9722246288f1366f82e4a136c38c324df11e52830cc914a0b44989113636ca7091126294318c71c630cbf)
cert_34_50)

set_option maxHeartbeats 8000000 in
private theorem cert_34_52 : ClosedState 33 238 (0x40000000000000000000200000000, 0x10000000000000000000007851e00e6000020000000000000000) :=
(br 107
(k 7 15 0x2544588910223c2e49102f46311e1fcb92643546d8c70e125c3089124c304a306d97a2e437c810db136608c70d528c7094214623c6f8bf1865284986f14a0db2f45c9424386f8e317a21c5c87f0db24c354a30b913e5f8608e11be2fc5e89b1266190a1aa2646388718238c4d96218617a304a115e36c638e31262c4a7)
cert_34_51)

set_option maxHeartbeats 8000000 in
private theorem cert_34_53 : ClosedState 33 238 (0x40000000000000000000200000000, 0x10000000000000000000007851e00e4000020000000000000000) :=
(br 85
(k 7 20 0x116254499be304bf14a708db0df35c35c7086109a36c448c11ac1be204528c11261e4e123c0c6116498c112e7087f176234548db3541f437cc31b64d835cb9176234709421b6384c70619722944087d16236c1aa5c8fe2344d88f1462fce306b9720d72e4a91023046388f17e4f85f8931223046194e1b6304c5)
cert_34_52)

set_option maxHeartbeats 8000000 in
private theorem cert_34_54 : ClosedState 33 238 (0x40000000000000000000200000000, 0x10000000000000000000007851e00e0000020000000000000000) :=
(br 86
(k 6 20 0x1c65d8719821c2304db0c111638c3f8df15e2f4a31aa24c284538931221fc718d52ac2946d8ab1ae6386086f06622c2f87b18e35c498730d71943c86908b244528ab1be618304db1c63546b95218635c9f)
cert_34_53)

set_option maxHeartbeats 8000000 in
private theorem cert_34_55 : ClosedState 33 238 (0x40000000000000000000200000000, 0x10000000000000000000007851c00e0000020000000000000000) :=
(br 101
(k 7 18 0x648db18612e1e4348bf2341f45f8bd15248871932186368628970c61b4608d720436cc711e0b2528950528af1863146d8d711425c648db1e4478c71ec15e36ca13541f4348df11a25c3249117e1826188f24c11a294318bf38c608c312a35c24cd518e15e629560db2bc6189312e35430cab17a35cad)
cert_34_54)

set_option maxHeartbeats 8000000 in
private theorem cert_34_56 : ClosedState 33 238 (0x40000000000000000000200000000, 0x10000000000000000000007841c00e0000020000000000000000) :=
(br 108
(k 6 15 0x304c312623c708db1c61aa5486b9722843546d85c9424f836c718a711e608cb29432c6086094e0bf30c7187e21c4b86f13e1ec7088f2ac25c508d51c22f4ad0b91aa324b1)
cert_34_55)

set_option maxHeartbeats 8000000 in
private theorem cert_34_57 : ClosedState 33 238 (0x40000000000000000000200000000, 0x10000000000000000000007841c00c0000020000000000000000) :=
(br 89
(k 7 24 0x15e384568df17e04b8bb304e10ca1e4578df15a4985e9b611a3845f952264588304659262c45e89917664832cc329411a618618fa0d47088b14a11a0e84d29c5182f47909a2fc5689312a194589ae0bf30c569b219238c528a31b61866c8569ae43830cc11462ec6f8ad1b64f8568c112635c6d86b99627cab0c115a2ac51899196384c7)
cert_34_56)

set_option maxHeartbeats 8000000 in
private theorem cert_34_58 : ClosedState 33 238 (0x40000000000000000000200000000, 0x10000000000000000000007841c0080000020000000000000000) :=
(br 90
(k 0 0 0x0)
cert_34_57)

set_option maxHeartbeats 8000000 in
private theorem cert_34_59 : ClosedState 33 238 (0x40000000000000000000200000000, 0x10000000000000000000007841c0000000020000000000000000) :=
(br 91
(k 8 22 0xc30e30ca254558d50c24884b89518231c619720af0de3184d046234a115a1c62f4608a10bd1c65c8c51cc36c5688d0e638c6593217a23c568a11866c8458db1861e45c8991822f4708d90b91b63046c9425482546d8911864b84d8bd0de1a4488730f6508ad11e4f82ac22ce115a2ecd50ea30c4689918e1362b44b8c332c9308d1860972e45d8c11863849b1c627c6a9461023047188f0e62345589b0ab1c24889f1421c25194e1863145e9be15a36c2e86d13e37c398c71362645e9661c21c232c618c50ba194911be1c22f45389f14630c598618b92446590a1c6468618df1c632c950e117a1c4609525f8b5)
cert_34_58)

set_option maxHeartbeats 8000000 in
private theorem cert_34_60 : ClosedState 33 238 (0x28000000000000000000200000000, 0x10000000000000000000007c0000040000000000000000000000) :=
(br 65
(k 5 11 0xd11522946b89d17e3541446e8d50ba21cb905119e3646b88b11e32cbd0d931c2f4378b715a374bb)
(k 8 27 0x2ac5f8c31622e42e45e8bf1ae1622f43f0963d8d90d926c26c790558b12e46a8d71f42544c8b937427c588dd2cc3744784f8bb35427c6892e11c3745718e17a3d83d97e4685c87911a1f4588d91a23742e45893e4585f88d1aa19c3a87b0f234c4d8c71762c46e8b31424486e8d917a35ca90dd152274508950bb17e3d8790b914234c9f1ae5385e86a9422ac1e48b1362c4688d91ba1322a4588be1765390e17a2fc6b8d528c2844c8c30a211c3e8ab0d51862ac3e90e1e4518658bb18e30c751ae2cc810d90e226c5786893e204538b11ba5686e8c31a62e44f8d912e17a598bf2dc32c598d918e28c4c8ab16e2b45f8d729434c2ec6a9722945b8dd0ea2b46c85c9a215e2345c97a32c850c71ba344658a91aa1ae5e8688bd17e144b705297e2a42a88710a3546e9721ba618fe12a21c568bd18634ccf))

set_option maxHeartbeats 8000000 in
private theorem cert_34_61 : ClosedState 33 238 (0x28000000000000000000200000000, 0x10000000000000000000007c0000000000000000000000000000) :=
(br 90
(k 0 0 0x0)
cert_34_60)

set_option maxHeartbeats 8000000 in
private theorem cert_34_62 : ClosedState 33 238 (0x20000000000000000000200000000, 0x10000000000000000000007c8a80040000000000000000000000) :=
(br 99
(k 7 20 0x16e32c6c8c10f636c568a70c52e417a2fc5c8ce398648bf17617e4184c94227c4b8db21c3044e8db17e3e8284468ad1926089d2943243789714a2fca30d92bc36c4e8ad1462ec648288db20c2f46d8ee2bc8b0608a313a314649426885787b17a6185088d18a3044b8b7186598e1)
(k 8 24 0xd92dc30c5f8b10fa374970cb1b2374364b726c0bf2dc4b8c5364ab04b8c50fa2144a8b11aa384d90c53048f05f98236426c708990e62e4618a91ba5b8db1dc18a2fcc108d12e3844a9b22ac2ecdb1ba4382b44389b1b62545b8d53649f0ad12e2dc19c6084f12a25cbf0629b2558db13e30c6e9661b22b4558bd13e2cc6d8b12840bf2b44b8a91622144a88f1c2274649b2304598a129c2fc658c313629c648ad11618a27c4a8751621f4438c1142384598db364a506e8b116629c5b9b214e2dc4688f15a609021821dc6288b1aa27c4e9a216e1f44b8dd0ee2743146e89d23c16e6c93e1821f4508b115a538338c109e1f4628c91ba1cc658951722841825b9361dc4589f13a5e86c8bd1ba274338a72fc830b714e3143a8ad17e36c0852ac9114e25c528c513e1742acbf0dd1f43983a88514a3748713636c508d51c26c8c91fc18a324538b717a35470982518af))

set_option maxHeartbeats 8000000 in
private theorem cert_34_63 : ClosedState 33 238 (0x20000000000000000000200000000, 0x10000000000000000000007c8a80000000000000000000000000) :=
(br 90
(k 0 0 0x0)
cert_34_62)

set_option maxHeartbeats 8000000 in
private theorem cert_34_64 : ClosedState 33 238 (0x20000000000000000000200000000, 0x10000000000000000000007c8a00000000000000000000000000) :=
(br 103
(k 5 16 0x9716e4d87315e2343e8991863147084288d17a34414e6494230cc11563546e8b5)
cert_34_63)

set_option maxHeartbeats 8000000 in
private theorem cert_34_65 : ClosedState 33 238 (0x20000000000000000000200000000, 0x10000000000000000000007c8800000000000000000000000000) :=
(br 105
(k 7 27 0x6c8af1221ec38881136264328b90fa152254599ba0bb264c50d528c2bc890d5324508c70638af1ba3a8e10951ba2fc910c520c6494a083354518670ca2846394e2c4354578a710628c3a86087632c374b30b71aa4487b1420be628b1214294638c91c2314d102945898a3745f89911e2eccb16e192518638c53449f0a310e2dc6a8bb162294ab0b71822fc4f8c91aa678b5)
cert_34_64)

set_option maxHeartbeats 8000000 in
private theorem cert_34_66 : ClosedState 33 238 (0x20000000000000000000200000000, 0x10000000000000000000007c8000000000000000000000000000) :=
(br 107
(k 6 18 0x3144e8bf364698db2dc568c718615e2946d94615a344458970ab2bc3e8a31921926991e06c9a62742d87919228c5d96e2ac5e8ad18636c850e115e2941946d8e11723145d8bd1462fcb720c678d5)
cert_34_65)

set_option maxHeartbeats 8000000 in
private theorem cert_34_67 : ClosedState 33 238 (0x20000000000000000000200000000, 0x10000000000000000000007c0000000000000000000000000000) :=
(br 111
cert_34_61
cert_34_66)

set_option maxHeartbeats 8000000 in
private theorem cert_34_68 : ClosedState 33 238 (0x10000000000000000000200000000, 0x10000000000000000000007e44010e1200038000000000000000) :=
(br 105
(k 6 12 0x508b11b22fc284568c910e2545d8a723c2b46188f1b64485e8771be36c4288717e35c2b4951a24b8678a7176364a5)
(k 8 20 0x1b21dc9d32c19e32c4a8bf2e43b8931b22f4668d71b66f837c9713609925c8d0bb192438bd1861ec25c6886d33435c618bb2243248f2b433c5e8568cb0c517a4b99a2ec2b45d8bf37c1be4e8ad19e6b85e8df17e264668c51ec1b625cad22409512e6698635c5d88b19e1946f91e0d91766f97253824c2c85305e9264488f17215a36c8d37c30c6d89317a668d92bc186264a71262fc688cf0d715a2645c8bf37c33cbb02f9be4486795e0bf1ae2b43e89d19e6f8cd22c2b46587b11a2243348f13619a2c8871722ec3348b36432c5e8bf15e21c6b9b65582e4df19a35c6c8378d91dc35c470ae0d137c5f0d90ee244688c31ae4a89309536c19a6f94e314b10d919a36c648bb0db1b43b83345d8ce568569620cf32cc504999e314448d92bc6894a1be196254648cf3343346c95e12a1be1ec45889172538af0d92946b95618633c658d72b4324528cb162314679a20c90ee224569be1d4628db2f4a1))

set_option maxHeartbeats 8000000 in
private theorem cert_34_69 : ClosedState 33 238 (0x10000000000000000000200000000, 0x10000000000000000000007e44010e1000038000000000000000) :=
(br 81
(k 5 11 0xd10f636ccd1a61626f93a09537cb90d11b64b8688c50d711e578bb29437c5788714a2144b8c317e2ecab)
cert_34_68)

set_option maxHeartbeats 8000000 in
private theorem cert_34_70 : ClosedState 33 238 (0x10000000000000000000200000000, 0x10000000000000000000007e44010c1000038000000000000000) :=
(br 89
(k 6 10 0xbf2b4659a61a622c5d9b21b2254970a117a32c498d912e6f834ccb1be2ec5888929c1626f8490da3445f9560bb1b6568d110e314a3)
cert_34_69)

set_option maxHeartbeats 8000000 in
private theorem cert_34_71 : ClosedState 33 238 (0x10000000000000000000200000000, 0x10000000000000000000007e4401041000038000000000000000) :=
(br 91
(k 6 16 0x17636c678c31a63242fc4989514e17c6b8cf23c33c538df1123d8c517219e2bc629421ae26456836cdf19a4586d19e17a5d8a12ac34c368bb18a2e4a50a7176314a30489a622c5189518a33cb3)
cert_34_70)

set_option maxHeartbeats 8000000 in
private theorem cert_34_72 : ClosedState 33 238 (0x10000000000000000000200000000, 0x10000000000000000000007e4401001000038000000000000000) :=
(br 90
(k 0 0 0x0)
cert_34_71)

set_option maxHeartbeats 8000000 in
private theorem cert_34_73 : ClosedState 33 238 (0x10000000000000000000200000000, 0x10000000000000000000007e4400001000038000000000000000) :=
(br 96
(k 6 21 0x12a324cf19a22c658668de1ae3d89912625c12e24c468ad16234ccf1b252835ccf1b25c835c5c83933c358610ea224b70b716235c658a5172364c506b98a2eca3049916364ab0c52cc26c598ad2f45a8df)
cert_34_72)

set_option maxHeartbeats 8000000 in
private theorem cert_34_74 : ClosedState 33 238 (0x10000000000000000000200000000, 0x10000000000000000000007e4400000000038000000000000000) :=
(br 84
(k 7 23 0x658b307512a3642a88512e6788b1a61a637c5997e085364730284cf116648bf1a617c5988929c32c2ccdb0b321c3986b17e5786c8df142324498d32f41666f96e1b219e4b89313629c5b8d12e437c698db16e344a50db17a2fc1b66f96e558344df2c4192678ad1662245e8df3042b4248d328c5a8d7)
cert_34_73)

set_option maxHeartbeats 8000000 in
private theorem cert_34_75 : ClosedState 33 238 (0x10000000000000000000200000000, 0x10000000000000000000007e4400000000018000000000000000) :=
(br 65
(k 8 21 0xc12f4528db06c9722b4364558ae1e44b89b0db1962e47311e6f83646d9962b43a8a10bb25ccd0bb0f21546990e0db37c5d86c8df22c488a315234c6694e10a24c3588f12e32c508d91561364a8b911a1423348b33c2a45b8b910e2f4518cd1b257867887152254368af2c422436837c890ca5e88f0fa2b434c9511a116364cf0870aa25c5e8d92bc589660ce21c3b87506599a2b4af1b60b915e2acdf33c13c5891e19e599a21821f46798a15e37c3687b1a222433c4a8c518237c771b66b8b5)
cert_34_74)

set_option maxHeartbeats 8000000 in
private theorem cert_34_76 : ClosedState 33 238 (0x10000000000000000000200000000, 0x10000000000000000000007e4000000000018000000000000000) :=
(br 106
(k 7 22 0x7717a3642e4618ab2545986c8670e43646f0b11ae37c930bf1361dc508d718a2cc6c9161ae4b85c8df0d621c4b8c11ae418910b910a68820c8b0ce5386f93a32c37c418c116229c488d72a4152678bd186254d308b13a2ac6888717e30c6b95a1b22c4368bd1221e4608568cb1a64e86c8cf2841dc6f8bf25ccd0971161845c8a10f229c2f4679221a6548d718a5b8b5)
cert_34_75)

set_option maxHeartbeats 8000000 in
private theorem cert_34_77 : ClosedState 33 238 (0x10000000000000000000200000000, 0x10000000000000000000007e0000000000018000000000000000) :=
(br 110
(k 6 17 0x498b71462cc6d8cf10e35cd319215a344518c1334254a71622ac2646286d12226c448ad16228c458a91721b65e8b3156578b5)
cert_34_76)

set_option maxHeartbeats 8000000 in
private theorem cert_34_78 : ClosedState 33 238 (0x10000000000000000000200000000, 0x10000000000000000000007e0000000000008000000000000000) :=
(br 64
(k 8 21 0x498a3324a112a2b4df07b1266b82f48914a25c5990e1be304ab0d70d7224528cb0cb1ae3d8570a6234b90649be6d8608770a62243d8ad16636c6596e0db166698d714e6e86c8bb16e2243a86092e274438dd3341be658bd0d336c498b91460ee1544b86911a194538891265986d869132224498bd3346c95e06b9966c8c11ba36c284528af1b26698a14613a24c358891725785e8ad23c558dd05c9be3746990e35c2bcb318a6886c8569a61d4648951462dc609862d412e37cbd19a3645c8c118a2dc6b8d11862d4d5)
cert_34_77)

set_option maxHeartbeats 8000000 in
private theorem cert_34_79 : ClosedState 33 238 (0x8000000000000000000200000000, 0x10000000000000000000007f2a802e5c80060000000000000000) :=
(br 77
(k 6 15 0xc50c528c4b8bf1b2254b118e1423646589519a19463986097146589ba24c6a8344c911a24c6a8d92bc07932c408d92544c8dd0791325884b11228443865986354ab)
(k 8 23 0xd9192478970bd1922e43b8af0af1964086498e6181126286517e648c706c8c73243c8bf11a2c82fcc312c32c7505c8c915e31cc321c6a8648bd0f221c2c87511a688cd22c3646886719a4a81dc6a9a24c8314b915e25430c590ea15e344a10b92042fc638f625c3448d0409724c88906198a25c469621f417c4b8530ee1d48719a354a30638a13241aa5f87310e688670c91a2658cd1b24985f8c30af1863384b0fa08132c2f89714624c618bf3343342c49710e1f4b90c7264344328c30d13644c87d23c0f44e84b17a31c618cd354ab0d117e28c2f4668971322acb9126146438730fa1a26a8c50b115619c6289318e25cc31923f84b86c8c32bc3c88919a2e4438d513224c688c70c71721544b8d512a5183389713231c438b92acdd))

set_option maxHeartbeats 8000000 in
private theorem cert_34_80 : ClosedState 33 238 (0x8000000000000000000200000000, 0x10000000000000000000007f2a802e4c80060000000000000000) :=
(br 84
(k 6 18 0x4e98a2f45f98617e5588f09d3446a86191a1a2314891260d515e64879156508558991422346c8c31aa4a8558fa0bd2fcb91ba1921d4558951ba354a3)
cert_34_79)

set_option maxHeartbeats 8000000 in
private theorem cert_34_81 : ClosedState 33 238 (0x8000000000000000000200000000, 0x10000000000000000000007f2a802e4480060000000000000000) :=
(br 83
(k 5 8 0xa32e4658931361966e8d506a99a2e46e8870d526cab)
cert_34_80)

set_option maxHeartbeats 8000000 in
private theorem cert_34_82 : ClosedState 33 238 (0x8000000000000000000200000000, 0x10000000000000000000007f2a002e4480060000000000000000) :=
(br 103
(k 6 13 0x1ec1722f4cb324618d10c31a25188d1aa156668638d50d62343c8951862ac669360c917a658b911a354a70c917230c87)
cert_34_81)

set_option maxHeartbeats 8000000 in
private theorem cert_34_83 : ClosedState 33 238 (0x8000000000000000000200000000, 0x10000000000000000000007f2a002e4400060000000000000000) :=
(br 79
(k 7 16 0xb13642e4588c50ea1f42e45899233ccb1261924d832cc917233c618d92bc136248752a4162478a90549964d831186354ab0cb11a2644d8c91522bc3a8891265082e4589962645787719233c548c50c9284469a20cb13a334dd0fa234108a11aa3244986595233ca7)
cert_34_82)

set_option maxHeartbeats 8000000 in
private theorem cert_34_84 : ClosedState 33 238 (0x8000000000000000000200000000, 0x10000000000000000000007f2a002e4400020000000000000000) :=
(br 66
(k 6 14 0x931320af3145c9920c930cb114e2ac0c32c4b914e2589f0b113e2345c9a2156254dd19e1622fc5e8628e22846886899e3a8cb)
cert_34_83)

set_option maxHeartbeats 8000000 in
private theorem cert_34_85 : ClosedState 33 238 (0x8000000000000000000200000000, 0x10000000000000000000007f22002e4400020000000000000000) :=
(br 107
(k 6 15 0xc90d2354448d104a8a1132224d1186558d906c8bf112254bd1564e89f04d86b18a284d1196364af0d11863644f8811422ac6590a37430c5f8991ba2ac668d528c2844389f1ba2aca7)
cert_34_84)

set_option maxHeartbeats 8000000 in
private theorem cert_34_86 : ClosedState 33 238 (0x8000000000000000000200000000, 0x10000000000000000000007f22002e0400020000000000000000) :=
(br 86
(k 6 14 0x19c24c6e88113e648d718628c2fc619521862acbd0c92842ac3244593e28c498af17a6886e8c317e28ccd09317a087324a311a30ccf)
cert_34_85)

set_option maxHeartbeats 8000000 in
private theorem cert_34_87 : ClosedState 33 238 (0x8000000000000000000200000000, 0x10000000000000000000007f22002c0400020000000000000000) :=
(br 89
(k 6 14 0x569b22a46786198a32c668314cb1b21b4428ad17e354b11121ae2c41ae498ab162658a915e2b4a10bd1aa284a30d513233c498c30cb2844493e1422f46a8af1ae0d511a668d727ca7)
cert_34_86)

set_option maxHeartbeats 8000000 in
private theorem cert_34_88 : ClosedState 33 238 (0x8000000000000000000200000000, 0x10000000000000000000007f2200240400020000000000000000) :=
(br 91
(k 7 20 0x6b92a3142d86f10a2346e8bf15a09b10e448cd0d71ba408c30892b4344730c31a23a86e8c71e42747b0c50f21cc378bf186429920a318e5e8af1ba33c4288d18a30c3b89d2e42fc688b919a35c2b49b3642046e8c31ae548324518c7314364648731522ac8512a2b45e88d172508688c51ae274344b91b24f85c86b8bf136234668951ec368cf1ba5385f8dd19e224b3)
cert_34_87)

set_option maxHeartbeats 8000000 in
private theorem cert_34_89 : ClosedState 33 238 (0x8000000000000000000200000000, 0x10000000000000000000007f2200040400020000000000000000) :=
(br 93
(k 7 24 0x2545f2bc6d07a2143788d34407c578750de214d705e8c918e6887d2846182f4d717e568649960872643b8cb18e1a24a86f0af2ac618a12e42845786f1122f44289317e6286a8b11ae30c9b0af1a22c42e4a10c91dc4989b19619230c6f1564f86b8c318e5b85c8cb17a30c6499e17a2ac508ad16e35ca71461aa598dd)
cert_34_88)

set_option maxHeartbeats 8000000 in
private theorem cert_34_90 : ClosedState 33 238 (0x8000000000000000000200000000, 0x10000000000000000000007f2200040000020000000000000000) :=
(br 82
(k 7 21 0x628a928c368c705898a658b311a3640c52c4cb1ba5c8951561b22cc638950f62fc559ae0491366484d87911a24cd90d90ee5c8b327c314649421b22e46486e8b927c5f94e1ba324bb0d70f62546389b17e2ecb70b71762fcad06289f13631c539922e44a8bb15a2cc468ab33c374568731122c46489b0c927c3246f0f6264518ab16e33ccd)
cert_34_89)

set_option maxHeartbeats 8000000 in
private theorem cert_34 : ClosedState 33 238 (0x200000000, 0x1000000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
cert_34_3
(br 112
(k 8 23 0x2942fc62895142748a718616e1b44d8970e916e3d8a70f22ec8f1b66682e4cb36417622c4d87b1966c95a1b2294598c50ad33c648fe1b254823ccd28c15a5d8bf1b65885287f1961dc4b8730f6314448b91563a43a4b314616e548b13040af334331563645d8b319633c2ac448cf1361fc3b8ae196364678f61962544391a344568478ab12a2a4a316236c830d912e1e44a8e91b60c53a4cd1560fa23c3b8ad1565d83a88512a518a70d92a4619023745a8d7)
(br 108
(k 8 25 0x2b4538830751ec2fc678b91923f85690e23c3244a8831223a46e8cf11e458698bf19e07d19e5f8df1922048b24c32cd106a8df2fc304d31961f4479361be20c488e912a354688c111e26ca10b91623245f8df2a415a374bf19e304688e91964287486990e24c378a91a22846e94a0b924c4a8910c720c6786389519e1582e4df1965f8689825580a4508de1a6438751022ac498e91be1425281887317e4d9660e2244678c114e2fc688ab13a182274558792847485f8cb14e244608cf1a20cc850ad0f25296e0e90ee528c911e2045885289b16e23c649262345f8c712a1ec688ab19e374bb0df16e2744888717216e4d8ad0ad1f4548e91a25e8658d31aa29c4388f1ba1965f8ab19e1825d8b70b72f45993e12229c3889d1723442cc3e8d11724d8538f61022cc9317617a478598bb28437cb10a11622eca53345a8e7)
(br 104
(k 7 22 0x164254338631ac5488711e16e2a4751ae2b47180f2368c52ac4088511a32c5c8d515238c638a51ba2b4c11b63a431c4a8731063a45f8c314a1721ec408a52bc2f47493a2c46b8e333416e3c8e90c3334588ad19232c718a928431c6688d0da2ac418691822fc31c9b06b8c52843b9221564f8af192374bb)
(br 102
(k 8 22 0x5e86a9720443c86d8c71c41365c8770d22cc648a216e3542c86d12a2345e8c23a41b65c8c309d324748951ec1726f86b18e2bc738d50af1262f45c86b3a4146578db12a26c6f8d71ec810bd16630c5b8791aa3a4910bd1861ec468af1d229cd30d50f223c7389b10617a698b31d20e90acaf2843a46d88d1460be2cc8f0e9204368c70e916e1b46392a5d834c5197a1aa508e702b0f2538738a313e2048f17237cc10a718239c39c538a3126478c71ae2746a9620b1172498af17634c608910d32847398a1922cc618d30a25f8498af08936c4d87918635c268910b31761dc4d88f12e35c6d8af186508b1074942608c72945a8e3)
cert_34_10)))))
(br 117
(br 113
cert_34_11
(br 112
cert_34_13
(br 105
(k 8 24 0x4288d1aa16e354911d218a36c3a8e918e344870d52644783446d8be1d46290624c18e3248f18a2cc418e92942946d8831723446492a0d517c5b8e710631c6d89514a5383545f0739463a84a9265e8344750be3a4608ab1862a45b8d506a97a2a493112568314a31aa324638db0a91b631c870dd1262a4ad06a8be5393617a174648c71d26586888112a244548ab1122dc618db0bd2cc31ccb14e3247493e15a1d4438599462bc5c8b71d223c2f4cb12622431c5994a3146194214e3542f88d15a27c6d96218a1dc5388512a18a31c3e90e264558b716639cd705f16e36c5e8dd2fc29c5285096224c6d8871462fc304bd0c126c4f85195639ccf)
(br 103
cert_34_15
(br 107
(k 8 25 0x132508458f23041dc649123a42cc518c90f6166458af14a116378e924c264b115a1961aa508991ce2b4314a507f2c422c6489e1761cc478c91bc749021ce2cc3e8991620fa1843789915a3a4810c509e23c568b21fc910b7182224132588b71fc3248b1be4a8508931d2324578911ce6d8304b71be28c578ad0fa32c588569362fc9f06298237c4e8bb19a36c7494e04e916334c5132244578bb12a37c5f8e915a27c6d9561d23541547f14e1844d8c531c0ea294498fe1bc648df0a30ee2acc50a73a4830598a72dc6288f10e24c3147d0a71ec4d8bf1622844489f0bb254739b218a3241b21cc358c52742e8db12a5b8ab0953a4314a70de1761dc990c7294669720db13e364b70da2c43e85b86d0d63044f8c60d92dc930c11624086093637c658589aa428b5)
(br 63
cert_34_18
(br 65
(k 8 21 0x364498ad1421a211c2e8930ee4389b3546586888b27c2ec688d91362c44597e0ab22c668b929c354668b919632413a658c919a588ad15619a2ac930b32ece70508ab17e6888b1722c44d8bd1d229c6c95e1d2304c509509f1a22b84709f1dc4384c93622c28c4d825172538d509b2bc15e7498a6e81766a8b910a254344870b315c258be1ce3446a9161923747506e89517c930bb146374c514a1923549f0bd176568e937c1d23246a8b11ce3148b0a719c1aa0683e116314af0a12ec5498e2d43043d8a310e26c668b10a32642fcdd1d20e922ca70a513228c538ab1663a4df0b917a2c45389931cdb)
(br 101
(k 8 27 0x8f06c93a39c6a8ad1922541e4468950f61d46118e5b8374589661ec3e8e71aa1cc5e8e929c14e7487b14c1223382cc8d16e3c8c918e378738c915a38829c598cd13e32429ce90348b0374b32dc244a711e2c4638749764982ccb70fa1bc3d88f08f2c42c4648d527c354931d231c31cbd2a43543e87b1261b22b43a93e3745f8c715229c5e9360dd29c2ece715a1ce3b8c716e4c8568e71aa1ce6689f28c2643b8bd14624c4d8e71521f43348b0c714c4785e8d6364b905b8910f64e8b109d29c4982e8810a22e48f1d26182a4459ce31c22c9f14624c5f8bb1921ba3a8bd0dd14e2a49537c3546e8b30ca2c43a85b8d52545f88b0e929c2e4c71b257813e2a8a911626ca70c21d417a538e70ea18c4d92637cc10e915e1ec3a49f1322dc568c119a30c31c589aa508b5)
cert_34_27))))))))
(br 116
(br 110
(k 8 26 0xb7394708c112a07091a294932cc6586688916e2ccaf0e51923145f8cb2c4618528b1192334708b71864b857897116224394b11664c8498af16e30c658bd2ac19e729522746b8304a71561ec2ac7f0a51564589713221c5889d15224c728cd364384538d7186568728cd1ae364708cf2e41866c8c913a28c314e519e186568af03f9263944c8c314633c4b89d15e598cb1c2428668e50e519a3245886e29c708cb11e2f46c8d70e51b24386b93a19a598ad20c12e618bd1822746685389d2cc25cb11562e4548b71ca4082dccb126224244e51b20c52945e986122578ad0f61ca30c4589d15e558619ae156244a31624f82a4bf162324598d736c5a8d5)
(br 109
(k 8 24 0x6c8d30c717e304708d72ac3644e8d30bd18a558fe089192254c718234c830d91c24585f8c11923846b8bd24c1aa4285d1261b23f8d70da438548d91963846492e17e384468c118a324b10c133c3247095a1922b4458e31c232c6b8bd1b257834ccf17a3546b9421b21ae3547f1a64f86288d17e384698cf1c635cb70a119e2f4648b71a65d8608d916e1b25585b92e2744f8a90c52c4708e31ae5284f8ad15e1fc648e111a314658a517a18a3845296e35c810cf1ae31c3b8af17a2ec4f8b11aa518b3)
(br 108
(k 8 23 0x5b8e51962c4638c50d70b718a528a118e3542dc698850ae14a30cc518e3545987a4f8528618f2344458c11522845886991e21c6a8639720a717223cc51aa4f91a18a05b9565289916225c658c712a35c6986b90a2e872887142344658912346a8fe1421fc6a8c71621ec6086a8d722c478658e51ae418991522ec7d0729a6294ad09712a3046a89f1ae2e45b84f91e14e5d8d10d12645697a17232c3187118a234508b11a22b4698d527431c24c5596e18c388bd1aa0c73148d0a515a2f49904b0ca1cc5088d12a17c3d8d51fc2cc870fa122688bb3345a8e7)
(br 107
(k 6 23 0x6195a2545387f02395a458a30b10588cb1064f8931562e44a9a62fc5190a17228c428e71863247d0d32745b8990cb16e324af09f17e2545894a38c6a8cf0d11865e8b5)
(br 105
(k 8 21 0x39c658990c12545c8e10cb19a384264658e11a22dc739761762a4638a111a2dc7094e3045f8c212a39c6088f19638414e6391a2fc5d8cd1a23b8708d50a91423845b94e2ec528cd0e1344890cb1c225c518b706f19a368a911a1ce568ea0af1061fc708d531c5f8ad14a344b10d51122c46189906d2343f8a70af21c528cd1a262821c318a9354568a51ce3448508d0d12dc618af18e3041943687d10a31cbf1320bf3044c8a129c314b10d11625693e07123c5f8d50d52c45285886319a2a4750bf1aa3d8bb0831262343b88f14e1649f33c5a8e5)
(br 103
(k 7 24 0x39c2a88b0e61e45e88d06198e3f87d14a2fc4e87290a14239c6a8bd1925186492a13266831858986344970bb1620de5084590632c6495e0bf1961e4509ca25ca90c938c17e428a10508ee498428932545e8c919a60814a3b98231c588c910632c5e8d51ce334b90e518e23c4587291a2843946690617e518669661ca334931c65b8618b90bf14a27c4584f972608cb1ce2bca7)
cert_34_40))))))
(br 115
(br 107
(k 7 21 0x224619823343345589b16e374bd0931ba32c568ee1763344c89314e4b8a319e2c4408608a51c224cd10810fa224538a319e2f423c5e87d1c228ca10c12143846892e3744e9062bc22c538731122645193e2cc7184c8c114e2dc4387f126344478a313e1a23a85e8fa30c3448507f1122b42e89314e488e334c5a8db)
(br 106
(k 7 23 0x3044e8e110624c1766f8c117c1dc5386620436c6288922c1326093e1be508b70bb17e3144c85d8df27cab0708bd13a284df2cc27c599523246582ec9b11e324658224452cc549a60b334cad0810fe274488730f2264448a115a324cd05989217c4f88b19a0c53248116e2b46e95e1a6384658a133c1e4d1)
(br 105
(k 8 28 0xcf102648cb1c62e4468578cf2442f45c8719822dc17a6795a334a108f16e4c8df05685d19a5e8af18e30c438cf1923f8324a112218e1fc3689119a568df17232c4c8c31c618e579360e33245c94a1c655818220cad17226cbd1c64489304d97a33c648cb1c64f8718b915e24c388cf13632c3e871906294bb06f99e224488bb0891021f4468df0fe2ec9f15a53828c5b8731561b46397a29c649b60390762244f9c629c468ab18632c6f8ad19e428658519c6224498db0a317a36cb907d10a2e44694e5486f8a312e2b46786d99232c538e310a5984f875152304658830bd244468a50b3192508358af23c16e5e8cb14a31c5995624c2cc873445a8e5)
(br 104
(k 7 23 0x658a91462745887110e284274438f623c678e108311e294678771c215e598cb18e0b328c8909914a468598af2a433c5986b1524f8a107f21c589ca3143942e4548a524c45832c3c8be2e4258731424f8a308f1321cc5090613e284518d6204c117a162164638b71423145e89110e1963045b8c718a2c4ab083162578dd3345a8db)
(br 103
(k 7 22 0x37ce11861c2588a30e515a648648e527c324418bb18a30ccd09b13e2946387f0fa2ac3788511e234458b3186314709421be2cc4688518a30c6589d146284a70c90bb27c3b8931c230c508bf2e41861f4478a7166518df1722b45f97a15a718b5)
(br 102
(k 7 25 0xb10e63743687f1ca31ccb1862dc3146188d10e2e4a717a19214e2f4b718e4d8638f6172304830c728c162658c917a28c9103a899162609761622ec518dd1122f4638c32740a329c4e97a26c638c917227c3d863906204729420a70fa37cb1132132418591222dc518c317631c5e8628c71625095618632c30ce52b430c468a718a2ac5d8b12bc5a8e3)
(br 90
(k 0 0 0x0)
(br 61
(k 8 23 0x518731522144b88f38c3247f0d614e38c3e89912e408c51222dc5589313e3742846085e9322b4478518bd2fc3246d8c5182428649ba1ba186608ad1b61d8cb04b88b1c43c88513e36c398c5122378608ad10a2442944799619638448956278384c11262645689b1ba36c6590617a284b73943046d86507a2044687318623c6e85b8e326c658e131c3842b44c8b717e7289d18a5786e9720bf15629c2b88f2a4152628ab1c24088d1ba18a27cb905497e31c6297a284df0db1321825e8911c618a6589d18e374bb)
cert_34_48))))))))
(br 114
(br 104
(k 8 24 0x708950931aa5686b8e12a433c910af15a418b70e123410632c488bb2bc6b8c11c25081062a4cf102508d70cf30c638e126c31c4088b1c223c608d50d51863b89b0771aa4194618635c678ad11e1924193e1921ae4c8911461e41843a9062a44d89f0d52dc619721c22bc408cf1163243845088d1923985787919231cb90820af2ec8306495e384468bb15a518468951ae4d8679525882646799223c35c8313623432458942384a50c91063844786791a1c25189f18e3045b89b2cc1c22e44787912a2346b9be28c2c4830a32945489f1222cc6a8c12241b46a8b718633c2e89514a11c578709062cc4686a8cf16e26c468a5284870cb16e26c478b115a2e4d9024cb71524d8c915a2c4598678b31624189114a364dd0588df26c648bb1822444688f1b230c7098a1821825b88913231c6b8771422c45c8dd1c2668b5)
(br 103
(k 8 20 0x22c5686f16e19a4c84c8830991e43a832c9b294568374991fc470498a31326088b16618c7d06e90a2bc598930d23548d0af196628498cb1c46f8374588d52ac32cbf1820cb2fc3b89f15a2bc6e8991f43048d0bf1ba2cca51ae54828ccb15e27c1d49710617e498bb19a648648c113e2c45b8db15a2ac6e8d73641965186907908a1c43e85b1562ec498d526c36ccd08d29464826c579962b4a91b25082dcb315a25c418cd18236c508d51ae1ae6c90e0cb2a4608d715a31c6f8c519a618b5)
(br 102
(k 7 21 0x628990e12bc6b8dd1122e44f8c90c113e3247b0e120c314c30cb1c23044b8b90db17241832cb730c6b93618a3845b8d71aa18a4f8dd29c0db1e4618c532c578b90c31c24a8488e11724995611a2fc5381dc469962fc6b92232430c479125984f8d50e223c2b893112374304a718e1fc4c8d72b426c628991b6384b10af1ae3544c85c93627c6386b95629c6286a8db2c4648e1284374658d71b61864d8991c2528e3)
(br 110
(k 8 24 0x4c966324638a71b226c5c98212a2c42e49910e29c2f48d0b92a44d87d14a35c2f49728c1b6608648e328c638f60bf28c608d7126478648c537c11a244548b11b6608af1c635c6f9560d71562fc628a226c6d89127c17a31cdb1561fc718b11b237c6b95a0c92fc308911b2304304d70c136c5690a0c91625789310a2cc5f88f1222b46b8d920c3246c8c10e32ac810628c12645f88d0f622c5584c87916628c5e8608e222c850bd2042f47195217a538ad1be5b8b5)
(br 65
(k 8 21 0x5c85f11e2bce32a41aa304e317e4d8991ae142314478af384354314479c617226cd711c18a7189317e4684f8990c11723789318a144708b11923f82ecd51c6324628e131c2e45081764d9021ec538d91226285c9c60e33146a90e13223c268931762ac6a98e18a26ce10650ea2345497e5b8628d7136176468b70c111a3f8608b727cdb0c11aa2dc548af18e5682284d85e2b42dcaf0d72ec2d8bf11e15a35ca532c1725585f95e1dc4c8c91263144f8b719618a6d8ad37c2dc5f8b119227c3846b9b6598b5)
cert_34_59)))))
(br 113
cert_34_67
(br 112
(br 63
(k 8 24 0x658bf19e23c6a8a514e10e1d44b8731aa142598b114a19e32c66916214df085126142214498a32c46586d94e698598db0b31d4538a91aa214810cd1a221c5286599e2a45895e1aa2b4288871ba1be418508a91d46d85490a2446686694a1aa36c669461a6334930a91b65796e0b137cb90cd1a21dc578db1562dc408b3172618588cf1b66b86e8cb14a35c1ae4a88d1aa2945683912e678df30416e5f86d8cf186668b91ae6284e8951120f435c4d1061143a87d11a28433cd512234c568a50a714a34c618d72c420c698911621d4528a7186598c53645a8c9)
cert_34_78)
(br 111
(br 109
(k 8 22 0x578c90fa1921e4698ab1aa4e8891321966c8618ab27c628688af1aa5186986a8ab26c4686d13a2244c84b9922bc6c9420af0e626cc91622843448111a30c5f95a1b230c284628bf0ba4d8af1a633cb709b11a2fc2f86686e1b22fc530c928433c9f2943643b8cb11a2c44b8cf06c9925287d0a51b2578d30cf21c508b714653813e21cc91362fc468b72745883688715a26c810be294448ab146344a90811262fc4486289d1563e89914a1965484995a29c578cf2cc28421c6187a1b4578a51562dc518ad2ec324568af1623443245f8f63543e8628e61b42dc5f9122cc6784e8d92941ac5688114a5d8cb21409b3244088d18e2fcad0bf314698528c518e33c468591a65b8a30d92ac31464976176234698bf10e2dc5694e18a2fcb308d32c83)
(br 105
(k 7 20 0x648c61366287d14a1724a86b9021723245d8cf1262344d8ee1764c82ecc91a23a82544188f18a2e4668992f46a89b15a3745291219e538408ab14e2b42bcd119a32cb10c51361c45f8b114e294658cf1ba5981d4449a233c5d8a71665b8628b10b2254374479a224c3146e9762dc538cf1864f84f88112a1926881d4a3176224338cd12a5e8b715a2cca1)
(br 90
(k 0 0 0x0)
(br 65
(k 8 22 0x2ac649a236410a374d122c3244a9361a23646a93e2942e4648a311a1924d8a533c3645f8d11923f86e926192374678ab13e538144c91b22fc5c88b1026285c89f18a28cc706c9922fc2fc8513e33c5588d14a254374a90c929cb70ab1023243547b12a33c628930d91564597a102374528a70d12dc364688b616e3449b1462acd706495e0ee2ac8513628c5286898a2dc5384c9ae2f46e9761722ac338570ee31c4b8bb17e24c408a911a11a5e8a51ae6586e8b71563544f889176598678579a21ac5388b18e2f45f8ab1762ccad0d919e29c32c5e8e22043a82acd924c4d84d91206c92a264ab1ae688a31662b4cd)
cert_34_90))))
(k 0 0 0x0)))))))))

end Case33

namespace Case34
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 34 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 34 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 34 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 34 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 34 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem cert_35_0 : ClosedState 34 238 (0x440000000000000000000400000000, 0x800000000000000000000000080000000048000000000000000) :=
(br 68
(k 7 19 0x618618ea17c478a10cb182284590cb1865e8619521865686f891146364618cb1f42cc618d929430ce10cb11e28c538618a24086f8cb2bc2e4648e110662832caf34415a5c8a1196204538d135c30c6898e1923447088314e31cb1)
(k 8 30 0x1a22f44f8b50911a23844d9721a22dc658bf0ee31c418af14e22c468b50c3244510cb28419230c9d1c228c7b06b9723443987b16e5486899a31437c5b8a9196478398a91462e46498216a1864888d1520b924c658c516a288e10a91ec344970d12bc60868942438618cb1c22ec2e4618fa284a50931762745a8a51522846b9621ae334658e11823242747b0cb1822a48711a29c5785c94a59812e508d132c648c116a3345c89f1166a81365089d2dc658b51722f4648a51661aa4f8a71462c4709b217237c16a4b9260be5e89f0f6284618b70688be10e508a916237c6c8b7274478618b91be364a50cb12e35cb31aa5685f8d518e2bc6f8b51623146b86a8c10fa3145c8b11c235ca10e11b2528c32ac284568c51723246f8bb0d91ec2e4a30df2ac618c70bb2c428cd709f33481))

set_option maxHeartbeats 8000000 in
private theorem cert_35_1 : ClosedState 34 238 (0x440000000000000000000400000000, 0x800000000000000000000000080000000008000000000000000) :=
(br 66
(k 6 21 0x618bf1021346389f1662ac29c6689d12617e6c8599523e8af0bb0a51e45487711629c57881284448bd0d123c2f4a30c7156588d70c937c384468b31b23045095a1563644d8c11a26a8cb)
cert_35_0)

set_option maxHeartbeats 8000000 in
private theorem cert_35_2 : ClosedState 34 238 (0x440000000000000000000400000000, 0x800000000000000000000000080000000000000000000000000) :=
(br 63
(k 5 17 0x364568b3156384618619521862ac790cb11e28c598a51b22ac6a89f2246385598237c31cb119a1c2628c9)
cert_35_1)

set_option maxHeartbeats 8000000 in
private theorem cert_35_3 : ClosedState 34 238 (0x440000000000000000000400000000, 0x800000000000000000000000000000000000000000000000000) :=
(br 103
(k 5 13 0x9b2844e86491a0c91f48915a2945a84d8a316e2cc87186314638d7)
cert_35_2)

set_option maxHeartbeats 8000000 in
private theorem cert_35_4 : ClosedState 34 238 (0x401000000000000000000400000000, 0x8000000000000000000000d0140000000000000000000000000) :=
(br 80
(k 6 16 0x438d313c2cc6993a19e4887912a3a425c648a70d45d86a906156304468a722421c528d51162742e84d96a17e448c1176568b102f176324498a719e21c5296e17e2dca9)
(k 8 24 0x374648cf0c912e3a4750b11d2408df0e90fe28c2584f234324568cb1763547b0cf1461ac6a8568b91ba3e8e91621d2698df24c19e648bf1a6598568c1162244538a316a37c3d8588d63a4598dd1a64e84d897122374698698fa1ba518b327c3743a4638a30fa33c8d0b527c0ec4e8f22442fc6f8c714627c9716634c27c599aa1aa1c4538dd1d228c6f8d324c870c917e37c4e8b52a437c608e91a613a5989517e5585687519e2445383317e28c26cab0bf1e4658e92dc1f4328b715a1a63249b0ab0f2438698ab2542e49d16a16e4f8a91d25e82d49f17a21c698610cb1be5689118e1d24a86596e2cc3a4ab1ba5282ac52892192274568a519e5b8cb1521462b4488a237c1a45b8971223a85c8b719227c568a90c7234528fa2f4374e909715a27c499a64483388b14e2545a8cb0cb27431cb10bf17a698d50b5156354a509f1d25986e86b2ec83))

set_option maxHeartbeats 8000000 in
private theorem cert_35_5 : ClosedState 34 238 (0x401000000000000000000400000000, 0x8000000000000000000000d0100000000000000000000000000) :=
(br 102
(k 5 13 0x3a45b9361c44082e4671ec5085f8b916e4985b92216e538b50b71624e8bb)
cert_35_4)

set_option maxHeartbeats 8000000 in
private theorem cert_35_6 : ClosedState 34 238 (0x401000000000000000000400000000, 0x8000000000000000000000d0000000000000000000000000000) :=
(br 104
(k 6 14 0x6e91a2c4498a319a2dc1724d8b11e4418bd1d21822f4588951ba2e45f95618221c5f94212228c7485f90628489)
cert_35_5)

set_option maxHeartbeats 8000000 in
private theorem cert_35_7 : ClosedState 34 238 (0x401000000000000000000400000000, 0x800000000000000000000050000000000000000000000000000) :=
(br 115
(k 0 0 0x0)
cert_35_6)

set_option maxHeartbeats 8000000 in
private theorem cert_35_8 : ClosedState 34 238 (0x400000000000000000000400000000, 0x800000000000000000000059940200000051000000000000000) :=
(br 105
(k 8 23 0x5295a234358478cf18e2bc568c13a419e1fc498cb28c5289f156164314608a519e749120c115a1a4491162e8e30e918a2cc4f8a51ba2b4458bd1c64a85189f16a314748a509b13e4a88b0b52ac6792215a2d44f88b15e2ac4a8c51c6648374ad12a294488a31d2234314930c927ca90c70c518e3e8911360d6314a519258826c611d21dc488af192314234678ba2ac6e8e312a15625cb1284314498cb14a27c558951ba18232c3f8971562cca10b512a22c5592208b3144f8491362ac4b8c712a1d2509621d26790e0a92b4648e905b10e2ac5494215a498dd30c142558c313e2bc548bd1661524789710626c4a84a8c3224739b612e33c7487316636c548c71c6374bf)
(k 8 20 0xb319638c4887499e19636cb50dd1b62a86d85197209715615c449b628c911d23a84b8a11ba2cc2b99215e32c718cf31419e16cc915a28c558b318a374a702c996324378dd17a2ace70568db38c3f86b0e63a4a50cb14a26c518e91ba588648b11161ac3a8cf1b616c374679465b86d8dd11a2c45b8c9136294a90af1922244d86d8b9244588e719e6a84d8cf1ba2746185c9461724a82c8d620c27460912196748618b91ba2345a89b1d2548224549822cc468951963a4af04a922528518e92ac6a8a70e91562a4bf073996354528c317a25c538b92c4c7))

set_option maxHeartbeats 8000000 in
private theorem cert_35_9 : ClosedState 34 238 (0x400000000000000000000400000000, 0x800000000000000000000051940200000051000000000000000) :=
(br 111
(k 7 23 0x6d8b92c42f43b89b166314314d32442ac7d0911a62ac4f87b1b64a8628d51d42e4ad0ab0e626c5a94a1562f45c8d518e2d46d85892e388244718a513e36ccb12634c8d06997a1f4558db18a17a598d520c5f84e88d12e36c628bf2a45785f8c5172648588b929c31c38cbf1aa1563145d0ab2542acbd1b62b4648b104f12628c718951b6699121962546d8c51aa0c534c890891a65885894a2fc2f4a91923f8e9)
cert_35_8)

set_option maxHeartbeats 8000000 in
private theorem cert_35_10 : ClosedState 34 238 (0x400000000000000000000400000000, 0x800000000000000000000051940000000051000000000000000) :=
(br 93
(k 7 20 0x18a3240ee1248d0f637c458c914e39cc10b51a6478930d312630c6f8a90d61967486996a528568bf146324498610da39c5a92e18234c9d06b1b632c568618c91f439c950659a65088f2c43a4c709717e30c6d8e91924f83a44e95a28c5f8b51b61cc648951ce678dd)
cert_35_9)

set_option maxHeartbeats 8000000 in
private theorem cert_35_11 : ClosedState 34 238 (0x400000000000000000000400000000, 0x800000000000000000000051940000000011000000000000000) :=
(br 66
(k 8 20 0xc115e32418e7197a0c13242245a8a91c65184d88f1522845d0511c64a8bf15e698718a711e2cc5e87b1362ac34c890c913434c950a9192388c737c294608c91a61824486988f2b423c648c12ac30ca71421a63046397a588738d317e26c578bd36c33c548b519209f34c64912182528ab0d32741566996228c5e8b318e748cb0ab1161a431c711c625437c5a8a515e3087492225c608db0db284324b11ce32cd505689517e38c3b9a631c608599923a4dd)
cert_35_10)

set_option maxHeartbeats 8000000 in
private theorem cert_35_12 : ClosedState 34 238 (0x400000000000000000000400000000, 0x800000000000000000000051940000000001000000000000000) :=
(br 64
(k 8 24 0x2d4a133c448a512a1bcad1c6698c705590a608568c121c0cf34cad18229c3046491227c508b939c3045d89f12a284af17e0cf3045a8550da27433c9115e27c508950a32e46199618e6a84a8a31222cc3a8ab1a616656830cb515638c6990e6f83789311e2d4618638c311e354608910b22b44b90e2e4196699421c637c4f8932acb108d1ce2845589f17e33cc50559be34c578e31726d82fc589a614e6086995e0c134c8716632c5c8c718a354e90c10d515a4389f12a33c648b118a3a4dd)
cert_35_11)

set_option maxHeartbeats 8000000 in
private theorem cert_35_13 : ClosedState 34 238 (0x400000000000000000000400000000, 0x800000000000000000000051940000000000000000000000000) :=
(br 60
(k 7 21 0x8f1524989704496a2ec3f8c517e2ac679d216a23c4b89f32c32ce71ba324d30628fa192328738e22dc3a48914226c5588f0a133c6d8628cf0d626ca50cf1ce2c46d88911a6598216233c6d9aa19628c738a712e5c8718db1622441b65a8c3162288d316e31436c558d316e314890bf1b62dc658d321426cc91723a4df08f0cb11e448870fa27c548b71ba1c4374c10d31564a8719421a67387198a15638cc90df2e434ccf1d25e8c7)
cert_35_12)

set_option maxHeartbeats 8000000 in
private theorem cert_35_14 : ClosedState 34 238 (0x220000000000000000000400000000, 0x800000000000000000000400000000000004000000000000000) :=
(br 63
(k 5 21 0x5289110e194698c719e2ec4696e2843a85f9322cc608a91961962645588f18a568638c52f46f8c9)
(k 8 28 0xcb17a1962f46388f1761e47b1863142c4930679261723148b17623c2ec7b1a63849d0b517e30c678b11c23144e9120c523c498971622e4709420df254658d31c23244c89716a2245088f28c28c499a217e2dca505194219e34c93116408688c52cc2c44c8df172234d708d1722d432cb11863845289d29c1823449511a3845b8a518e2fc5d85b93a35caf06b0df2c42d45d13a29433cbd0f231c698698b728c6485c9ae32c8504f17a2fcd90bb11e1ec648c51ae548548b51a2314708bd1be22c5188f0e12bc2fca10bf1be5295a0bd28c5f8b718a234538d71921ae5482c88f1a23845a8a31be264ad0c534c5c95614e2dc448e11a631c31ca51520c12945e8a928437cad18631417c4a8c519e29c2c9a20ad2c4d70bd364164598b714e5590e1562bc438618af24c4b8a51621be538e11923642ac6197e31437cd70cb34c83))

set_option maxHeartbeats 8000000 in
private theorem cert_35_15 : ClosedState 34 238 (0x220000000000000000000400000000, 0x800000000000000000000400000000000000000000000000000) :=
(br 62
(k 6 19 0x2945e97e0ba2045389715634c5908d1562b47512230c2949d18e37c6b8538972e4254488c714a688c50bf3642fcc9)
cert_35_14)

set_option maxHeartbeats 8000000 in
private theorem cert_35_16 : ClosedState 34 238 (0x210000000000000000000400000000, 0x800000000000000000000420000000000000000000000000000) :=
(br 65
(k 5 15 0x5c8c3166254508ad1ba2c42c49f0bb15a3745890e1b2578579a613e34c558c31fc628c9)
(k 8 24 0x1962ec1cc4c8c91ba3b8c31b21ba2dc9f17a0b933c6c8bd1aa3749716a17a2b4df0d92bc1624f8c318a37c649660992dc578c316629430c750a319a33c619621aa2cc619222ec1664e8b127c5a86c9725386f8b515a2cc5e97e19e2fc4b8d516e29c518af2ac334398af1463046f8bf1662d4538c51921466c82b94a15a2dc629aa1666e90216628c568d912e19e4f8bf0b311e1ec528ab16e2fc5194e1b2578579760dd28c478ad186588df1923f84a8c91b2134658628ca294364658bb12e2bc5f8b31be2c86f8bf15a364430df12e10cd505d8fe1cc678d924433c5f8f62e41d45d8bf29c27cdd0a12c4890b31ba2f4518b7192264d305a8b11924f8bf17614a25c7f16e196364a72a42ec5e8891622a4618318c3314124458bf186598b519e16a2f430cb336430c6c8b71ba558679a64383546f9562dc5f85c99e16e2fca11a6374244568d919225c69912146588af18632c85))

set_option maxHeartbeats 8000000 in
private theorem cert_35_17 : ClosedState 34 238 (0x200080000000000000000400000000, 0x800000000000000000000430200000000000000000000000000) :=
(br 95
(k 6 17 0x7b1d23048710a2dc3048b0d7224274668fe29c2f4970e71a22f45a9322ec2d48f05a8532644486317a1e45092a09d0bc5a8bb294254618d71a239cab)
(k 8 24 0x2344a8ce22cb90cb304348738d919a32c790cd20439c669322840c72e4a11ce478234d708d23c388950d227c7387d1322846590a1ce214659be0cb0ea5186f93e18231c4592a284668991b236cb504f99628c23485182186748db0b91ce32c6b89f10a36c8f0e71863a44b86919a36c7f2c409a2043c8d9234348950691fc658cd0c11f41dc6693230c2543c8c329c6f84a8a10de5a8ab27432c4286592e3344684b89f08e5c83d92617225c5a8531963782f8c715e14c498cb1f46d8318df1dcbd0588d72e44987b08d1561e43d94631c408c317a37cc50c10fa364304738b913e36ca70a11ce174429623a45b8df22419628cc10ea2ec6181d24a8fe30cb11ce31c264bd1be1b65a90e1762c4578bd0a730423ca316a334738c52942643a4a710e28c304468c31c42f4db0a11bc1f47385b0e61dc6d90211a1d48914a364d1))

set_option maxHeartbeats 8000000 in
private theorem cert_35_18 : ClosedState 34 238 (0x200000000000000000000400000000, 0x800000000000000000000433bc0822000155000000000000000) :=
(br 87
(k 7 16 0x1be264468a511e0e93144c9ba12a244469061922b4498991ba4e83f89911e18c5d88d1925885d942132658418c9116314c70711222f4468c915a2849f0c91261744f8a31327383a49511a294418e71be2ec3b8749321ba6394e14e2ec97)
(k 8 21 0x18e1322b44e9761be3244c9160bb1866f9260ce3044e88b15a478e90bb1d2304628df2dc19c5887f1862ec9706b0ea2f4458659522d42f47708b0ea2d4830cb23c32c458a916a2f4b10cb30c568e927c0c719c4e996304629421ce0b1314739163045b8e928c16e628649ce25c508c31d25284e88f0b50a22445e8e911e39c9f1be1be39c950a91622545e83393e39ca10618ce4b8314a116e1a4588e71be2548b1826a8658629761864e86a8bb1fc2ec4e8ad1ec2ec6192e0e22a4568991aa2ecdf0e727c354a316e19637cc11d2438508c50ee32c5e8c70c71164a8658b71865182544f9963145b8c721c2b4a53741be374a90ee2e4628c718623412a339222645d8498c51862e4b114a1964e8658dd1d22e42e4b127c244418a31762e4618c539ca7))

set_option maxHeartbeats 8000000 in
private theorem cert_35_19 : ClosedState 34 238 (0x200000000000000000000400000000, 0x800000000000000000000433bc0802000155000000000000000) :=
(br 89
(k 7 16 0x3a48b15e2d48d0b111628c314d518e39c9506716a39c9908d30431457899324324498bd1be30c910b112a2f4578c12742d45e8a71aa2c4738c927c2d46189d15e16a4f86e93239ca10c918e21c508bd186374a50c113a23c438c71be244a9)
cert_35_18)

set_option maxHeartbeats 8000000 in
private theorem cert_35_20 : ClosedState 34 238 (0x200000000000000000000400000000, 0x800000000000000000000433bc0800000155000000000000000) :=
(br 85
(k 6 16 0x1ba2a47507515229c951d22e43a48d1320e919c910df18a5686f8dd1821dc618b715a29c9d0e718e1aa4a8b911a2b44c9421ce2b4548c31422e49f0d518a518314d51ba2344c95e15e31cc9)
cert_35_19)

set_option maxHeartbeats 8000000 in
private theorem cert_35_21 : ClosedState 34 238 (0x200000000000000000000400000000, 0x800000000000000000000433bc0000000155000000000000000) :=
(br 95
(k 5 20 0xea1322a45290e1ec4f8ab15a1c4348b32f4748b718230c6e84e8a51ce37c5a94e324324bb)
cert_35_20)

set_option maxHeartbeats 8000000 in
private theorem cert_35_22 : ClosedState 34 238 (0x200000000000000000000400000000, 0x800000000000000000000433bc0000000055000000000000000) :=
(br 68
(k 7 17 0x15231c509ba37c5a8bb192294558638af11627c568a53a437cb30e91521fc4386b15630c638dd31428c498bb16625c4f86488d14a24c5d8c71d25785a8c729cb10dd1622ac539721622cc538c70de1645189113e18e2cc4a89f1746188d09113e264538c91fc5d82ccc918e579ce0751926088b0fe2741624589d27c4885489f1262c4ad0a13a4d5)
cert_35_21)

set_option maxHeartbeats 8000000 in
private theorem cert_35_23 : ClosedState 34 238 (0x200000000000000000000400000000, 0x800000000000000000000433ac0000000055000000000000000) :=
(br 104
(k 7 24 0x2ec5f8831723a46492a294378538c3166294770bf1ec2f4398b30864889911e17a2cc5493e31c2ac4a8a713e31ce70e723414e2cc930bf14a3745d89f2f47390e13a3044a8b50752fc2fca917627c639421be13a4c86b1d23242749f14a568558c31763146a8df28c0951841a9aa37c4e82c95a264264ab0478a71242f8b328c2cc9f04c8f66084c8a5284af0e714e264528b30a12fc1789f18e12a244328a718e274af0bf37489)
cert_35_22)

set_option maxHeartbeats 8000000 in
private theorem cert_35_24 : ClosedState 34 238 (0x200000000000000000000400000000, 0x800000000000000000000432ac0000000055000000000000000) :=
(br 108
(k 7 22 0x3a44c94e32c5a89315a2f437497192196324bf0cb18a30c5c8a71463a4b70bd1862cc6586597e2dc9f0bf2843745b8c906e8630ea0684916a5f8c52246885f8a7112244508a912a24c6889916e2cc254bd21c18a3747f09e2cc5a8b91a220c648ad17a5285b8ad0fe18445830c5990e368c912e3145e899354354598bd2c43144f8a717e5d8e7)
cert_35_23)

set_option maxHeartbeats 8000000 in
private theorem cert_35_25 : ClosedState 34 238 (0x200000000000000000000400000000, 0x800000000000000000000430ac0000000055000000000000000) :=
(br 109
(k 8 26 0xc1152458d113e2dc6f92a2ec17a4a8fe0ea2545e92625c2bc9109f1924e8688b913e2dc8d0af0af2f45c9320992b45f8e9172344a50c11522e47383a8a51ce6891e1b22e4364a50b9274a70a71d21be29c990d92743a45f94a4484e8a91b22943a46918e39c5e90e186234478a70ae25c3045e90e2942f43b0bd264639ba15a37c6888f0df0d42c85e8c711c3249f0d125c6c8639d217a4384e9ba4185b8e712230c5d89713e1ce5c8af13a3646e86e9061762fc6188f12620ca52842a4448951423742bcbd1821be6183790629cb10c11d225c5f8e71be294b3)
cert_35_24)

set_option maxHeartbeats 8000000 in
private theorem cert_35_26 : ClosedState 34 238 (0x100000000000000000000400000000, 0x800000000000000000000607e8001f0001f4000000000000000) :=
(br 83
(k 6 19 0xc31261ec2b88f17238c8d0c9186368369322dc18230ce518a2eca51ce14239c31c618da1a43d0e511a31c5a8b9174304628c72fc31c4587b17239c9f0b91924d8e1)
(k 8 21 0x3a8b70c63143b87b0a21b4688108bf2cc7199a1421323b8c517e1923f88f0f616e7387306713a3243988f2547098e0b317a2fc5b8791a22ec1bc5d8b7274cd0691321fc5a98e3849f06f1a22d44d8bf0a11162d44f87a0a13345d8d119231c2848b16a348688c517632c718c916a31c2ec6393e2984d8b918e2fc64966172314648c716a1922d46691613817e32c638ce0c719c690a4910c90bf16e508b513e2cc3f08b0931b42889111e1ec5d8b51662a8628b718e3247f39416638ccd08d16672839cc911e38c628e131c166668e518e3849f28c0cd24cbf18e324c10e517238c5a87f18a22c608a30b3324708e70bf2ec344398bd1ca2d4518bb11639c7093e06293a2f45d8e11a26696e528254bd16e31c3048d0c72cc4785993e2fcc3))

set_option maxHeartbeats 8000000 in
private theorem cert_35_27 : ClosedState 34 238 (0x100000000000000000000400000000, 0x800000000000000000000607e8000f0001f4000000000000000) :=
(br 88
(k 5 12 0xb911e6385b87f1b4394369223443946394616e648638d11924e8728c93044f8e1)
cert_35_26)

set_option maxHeartbeats 8000000 in
private theorem cert_35_28 : ClosedState 34 238 (0x100000000000000000000400000000, 0x800000000000000000000607e8000e0001f4000000000000000) :=
(br 84
(k 6 12 0xe30a73045f8b90a31862f45f98a0bf304668cb16e38c750e119a4585d8a311e2dc668e131c1ec5d85b8bb294458e12741d4688c11462ec538e31c22649b0c71ca384b1)
cert_35_27)

set_option maxHeartbeats 8000000 in
private theorem cert_35_29 : ClosedState 34 238 (0x100000000000000000000400000000, 0x800000000000000000000607e800060001f4000000000000000) :=
(br 87
(k 7 17 0x1ce17c658c90c7192334b70649662dc719261c6508498e3254196324c70b523c718e12c45e8668c90da1ec708bd1c62cc9d0b11ce26c728bd1c24f8488a1192394bb0589963244e86496639c5e8e11364c8498e313a3945e97e0c5324738e31962647094e0c7334628e31963844c8658e12c41ec708e3274a9)
cert_35_28)

set_option maxHeartbeats 8000000 in
private theorem cert_35_30 : ClosedState 34 238 (0x100000000000000000000400000000, 0x800000000000000000000607e800040001f4000000000000000) :=
(br 85
(k 6 16 0xbd18a07f1dc4e8688bd2fc7388f0b91ce3a84996627ccd1861c22fcc71c60b324c528e319230ce50c729c3946489d1a22e42bc9513e2f4b1)
cert_35_29)

set_option maxHeartbeats 8000000 in
private theorem cert_35_31 : ClosedState 34 238 (0x100000000000000000000400000000, 0x800000000000000000000607e800000001f4000000000000000) :=
(br 86
(k 6 15 0x648e11562cc5f81925995e1cc7085b1ce38ccd1863442945e8c317e5d8618c519a38ce50cd1262ec688c313a548728c313e274b1)
cert_35_30)

set_option maxHeartbeats 8000000 in
private theorem cert_35_32 : ClosedState 34 238 (0x100000000000000000000400000000, 0x800000000000000000000607e80000000174000000000000000) :=
(br 67
(k 6 15 0x619962845c9ca0de1c4588cb13a2e45f8950c316a2fc9f1322acc70b111e2ac738bf18238c4986392a274568bb2bc38c30c658d1394528bf1765b8e1)
cert_35_31)

set_option maxHeartbeats 8000000 in
private theorem cert_35_33 : ClosedState 34 238 (0x100000000000000000000400000000, 0x800000000000000000000607e80000000154000000000000000) :=
(br 65
(k 7 16 0x628ce7187512a1a21cc6587f12a2e8728c71621fc648c31b438c31c648b33944d8ab2741867295a0b518e314e51964f8314b50f627c598930c713a648a70c92b4af0b113e2cc718c90da284e717a3841ca4f86318e0a51326593a0b517a658ea384568638ab0fe598e33343143149114e21c6186189118a548710cb2bc3149b1a239cbf)
cert_35_32)

set_option maxHeartbeats 8000000 in
private theorem cert_35_34 : ClosedState 34 238 (0x100000000000000000000400000000, 0x800000000000000000000607a80000000154000000000000000) :=
(br 106
(k 7 21 0x1ca17e1a21c87513614c4786f18c598728a90e51a21cc478c6268688b5176254598c92742844c8831521ac5d8ab17e6384d8930de2445d8ab0fe0b92d44c8e24f83d8648c62ac4f8931c62cc5c8e729c7082cca112639c5489d29431c264af0b51722ac711361e45489f176384738cd22c2ccb118631439487)
cert_35_33)

set_option maxHeartbeats 8000000 in
private theorem cert_35_35 : ClosedState 34 238 (0x100000000000000000000400000000, 0x800000000000000000000607a80000000054000000000000000) :=
(br 68
(k 7 22 0x550d22cc538991860d630c8d0cb1221ec5d8c325439c4c98a27c1b45189115227c4c9622ac5f8e131c1c25789d0be1bc6885694e21c5f98213e2d4478a119231c628870658d630c5f9062bc4884e89114a2fc478d219631c64966192688478b513a38c5308f1542f4c106495e558ad0991a22d4528b32c4e50728e317e508bd1ce384d5)
cert_35_34)

set_option maxHeartbeats 8000000 in
private theorem cert_35_36 : ClosedState 34 238 (0x100000000000000000000400000000, 0x800000000000000000000607a80000000014000000000000000) :=
(br 66
(k 7 22 0x993947382cc8d0b113a578ab12a2a45387293213a132718a71523945d08d0fe29c4c8691b44f98e1820a731c8d13e618638bb16a1bc2ac9f17230c739aa1620e52bc4e8633245289f09f354619120c3394608e31ce6886495a13e20c5c8ab1a25e82bc558c3304e10a71320de6a853186384394bd14a2b4bf0bb12a2d46885082f8932cc5f93e0b51ca598bf2b45c8e71c6668cb)
cert_35_35)

set_option maxHeartbeats 8000000 in
private theorem cert_35_37 : ClosedState 34 238 (0x80000000000000000000400000000, 0x800000000000000000000700fc000e0001fc000000000000000) :=
(br 111
(k 6 16 0xe61ac4c8c71862cc2c4658c71b64b8729761522ec4889714a4984b8a517631c709360bb136588e122c172628c71c236c9f0cb3742f46394617a384b70dd1622e4a7)
(k 8 23 0x5c91a2f46e828830c64962638b9176374950638ce2ec2ec658a24886d08f1ca2ec3a9262fc1761ba5e8c930423c5e8dd394990e5064922384c726c1ca31c58996598638b527c17630cb70bb1ba22c72982508478cb0c138c394b318e0c32f46e88b172384598648e1394a10e51c22ec658932345a8638e116a4f9461c20c331c708c909a22ce51ba08215cb10e516a4f831cbd1422645f9c624ca50638b314a24c488c332c1265f86d18e6098a17e1b4648528a139430c5c8e11ba5d8498c50d226c5d8b92444f8b3064942244128e111e24c718c31725194e12a304458458931460e86389719222c6e8bd0c738c510bd1ba5d8728c517a5c8598cb12a374e10c71922fc5987518a368728bb12e538324c11662d4728e128418e5193e548324588b932c12e728c72dcdb))

set_option maxHeartbeats 8000000 in
private theorem cert_35_38 : ClosedState 34 238 (0x80000000000000000000400000000, 0x800000000000000000000700fc000c0001fc000000000000000) :=
(br 85
(k 5 15 0x5a8dd2c4728931c236cdf0c518e25c488df17a608394c128437ca70df1c2528a30c71b65b8e3)
cert_35_37)

set_option maxHeartbeats 8000000 in
private theorem cert_35_39 : ClosedState 34 238 (0x80000000000000000000400000000, 0x800000000000000000000700fc00040001fc000000000000000) :=
(br 87
(k 6 16 0x24cc12fc5886392a264304638d63244d89f16618e394709461b66f84a8dd1365d8324c11be36c478b31c2538498b31c2324c5)
cert_35_38)

set_option maxHeartbeats 8000000 in
private theorem cert_35_40 : ClosedState 34 238 (0x80000000000000000000400000000, 0x800000000000000000000700fc00000001fc000000000000000) :=
(br 86
(k 6 12 0x12630c5c8970cb186728498c31be608458b317a518318a317236cb50cb0ea38432c9917a182628729425486f8a31323946d95e15e718588e314e2f4c9)
cert_35_39)

set_option maxHeartbeats 8000000 in
private theorem cert_35_41 : ClosedState 34 238 (0x80000000000000000000400000000, 0x800000000000000000000700fc00000000fc000000000000000) :=
(br 68
(k 7 18 0x2dc8b31c29c3788f15630c658c718a6084689f1762a86e88d13e2e4599461c62345e8dd1c25482f4c11ba5a8658a32b423c7086594e37431ca30c72cc4f8639567286489b16e27c4c86094618e598bb1c65782a44588d13e2645d9ca16e638c936c18a3945489532c5e8c715a2cc558db15e384df)
cert_35_40)

set_option maxHeartbeats 8000000 in
private theorem cert_35_42 : ClosedState 34 238 (0x80000000000000000000400000000, 0x800000000000000000000700fc000000007c000000000000000) :=
(br 67
(k 7 23 0x1322e44f9962a45188b1260d64d82d4629962ec550cb18217426c6d13229c690cb1322f4b30c125c568bf0c717e6182a4c314629c4989b176224638ad37c31c529561ca30c5d89714a224559c218e284458b10c71244889715228c568891562cc709c619637c5f8c70c728426c89132384719ba1ba31c518e117e264598609c65782cc4698a2e4448e313225c508dd14a2f4db)
cert_35_41)

set_option maxHeartbeats 8000000 in
private theorem cert_35_43 : ClosedState 34 238 (0x80000000000000000000400000000, 0x800000000000000000000700fc000000005c000000000000000) :=
(br 65
(k 7 20 0x728c515a658bd1ba324588ab1420b73946f91611e2b4658bd25c0cc2f88b16e26c37ca71422a45f8b117a2544b8dd2ec2f4a30589961865b85e8ab1763887b192152518df31c18a728df1ba7085d8df1462ac7095e08d15e28c708a131ce3)
cert_35_42)

set_option maxHeartbeats 8000000 in
private theorem cert_35_44 : ClosedState 34 238 (0x80000000000000000000400000000, 0x800000000000000000000700fc0000000054000000000000000) :=
(br 63
(k 7 21 0x1761cc4b8c737c5389b0ad1622d45389f32c156548a518e2c45689b0df264e50bb2842844d89913e29c628a515a2ac6f8638c53948906f97632c8303a9965186f8cb2dc37c5b8cb0ab264448a112a25cdb0c31be32c6386596a25428c8914a26c1d46f8e51964c8db0cb18e36c873742a4438ab1422ec368b514a27c628dd38414a284539822dc568831461322b4cb1b6374e30384a90c629c498e3304394ad1321c25b8a31b6578c9)
cert_35_43)

set_option maxHeartbeats 8000000 in
private theorem cert_35_45 : ClosedState 34 238 (0x80000000000000000000400000000, 0x800000000000000000000700fc0000000014000000000000000) :=
(br 66
(k 6 19 0x1c23742a45f95a2cc3747096a1522fc5a89b1465c8284618a90ae25c4f87b1222e44d94612a5b8ad1c26482d4c738c38c2b45792a1ac448ab142174368bf0bf37430ce50dd2ec38cb914e608568df1926d8cb)
cert_35_44)

set_option maxHeartbeats 8000000 in
private theorem cert_35_46 : ClosedState 34 238 (0x80000000000000000000400000000, 0x800000000000000000000700fc0000000004000000000000000) :=
(br 64
(k 8 26 0x154b312a30c5c88316222c3f8a50cb26c1dc7510e28c5589715e29c5b9be1be2847185096e30c5498e1162ac3149b13e29c578bf1222846489718e2dc314649622d43245f9721962946390e7285c86f95236c3949914221c658b51c66e86f8c317232c2a4218a71623245a8b91ba31ce522422c324458bf196238658c717e2bc6e90e16231c6b0619ba558549321c63946598a37cc102fcad0ee314e317225c5b8ab1863244a8890bf18626428c6d11618a4185391219230c4d0ba23430c3d88b214438af394598cb1be374e1)
cert_35_45)

set_option maxHeartbeats 8000000 in
private theorem cert_35_47 : ClosedState 34 238 (0x40000000000004000000400000000, 0x8000000000000000000007849c0000000000000000000000000) :=
(br 106
(k 7 25 0x6c97e2ac2c89718e1a42fc7910212e1e4b90c722c364a506f14e718608c71b63f8c90c72645684c8c915a38c5c9121b638c648b921416e364bf15a6585c8a513632c649760c72844f89705e2ecbd07338417a304a114a2b45d8e121c2ac458931b638cdf)
(k 8 23 0xad38c5f8a11520ad16e2cc4d9c62fcc10a70bc2dc186718bf3044d0539b638c4d8ea0a730c508ab24c36c9d038cb71825f8db142234568833645183045f9422bc568b31b2294cb0304c336c7189914a28c5786d9961866c91218236c4d8ab15e32cc509310622c618af0c314a2cc579122ac32cc513e64838cb70c11c6548608ba1c6568618c71c425c9914617a628c92e430c648c515e0a50e26d8b718a274ad0c92e45f97619232c498b715a2ec17e324852e46286590e6f8558c517e1962fc628b70e67188913217e488628bb18e28c4491a25c618618a5364264718ad17e5c84b8ab304314619be1be2e45089f324810a71b236c558558a1144368c51722743046d8991b222c891be1b236c5385093a428448b911629c5b9761be5286f8b714a2ac870a11b2418508b917e2345d8df204e1))

set_option maxHeartbeats 8000000 in
private theorem cert_35_48 : ClosedState 34 238 (0x40000000000004000000400000000, 0x8000000000000000000007841c0000000000000000000000000) :=
(br 107
(k 6 21 0x9913624c598509c61343a88b1022243f85c8e229c4689113a0c32145d9c237c30c598e30e12e44f8d52b4264d90db15e364cb)
cert_35_47)

set_option maxHeartbeats 8000000 in
private theorem cert_35_49 : ClosedState 34 238 (0x40000000000000000000400000000, 0x8000000000000000000007855c00810000dc000000000000000) :=
(br 88
(k 5 12 0x176708b52f436ca10c52bc2bc930df3243047098e182324a50931c21bc468b313629c5a8ab18e304d7)
(k 8 22 0xb316a2445d8c114e18238c4c8731c42346b8bd0a23286189118e304c50bd12623c37c792e42e4618b312e29cdb0628db2f4e101dc6596a192598690c51e45398626c6b8b91b6384830df27c0b532c608c730c6286f97227c38c5c89111e1be4e9ae11a29c4189736c13e5e9c24481ae65835ccb1823d8c518e5e86587b18a648b90c112e274db13e384a10648db24c5095618a2e44785c98219620c9d0f619229c6088f2244d8e31ae0b92f4649423845982ec478df2e4598d71c24f8648c31c6559460b917e2246f8e11b65e8718b30a2658ab03798232ca10df27ca50c10e11ae4482f88b1321ec3b9661165a86b91e17a24c384d712435ce306593236c7093a2ac1b65e8931c637cb904598635c6d93e1b63846289f1c62eca105f1422ac2e48b0e128c5988f13e38c6f94a56832c718b52b4448a518e1b64f8bf19231438c328c91c2508628df2acaf))

set_option maxHeartbeats 8000000 in
private theorem cert_35_50 : ClosedState 34 238 (0x40000000000000000000400000000, 0x8000000000000000000007855c00800000dc000000000000000) :=
(br 84
(k 6 20 0x1662fc5388b182618618c52444d8db15612636cb91c211e26c709460cb2fc718db2842f4708a7196284ad0e117e36c9f0bf18a324558e32bc2fc658c91861be4f94a18a324558b3126588d7)
cert_35_49)

set_option maxHeartbeats 8000000 in
private theorem cert_35_51 : ClosedState 34 238 (0x40000000000000000000400000000, 0x8000000000000000000007855c008000005c000000000000000) :=
(br 67
(k 7 18 0xbd244c31b62e432c2e4db14a2f8ab11615630ce30e315a2e4518ab13e508468e311e1e45189b13a2844589f1561825c9ae0a735cb108d18a1361bc589422ac2c48b31c1c66b8b90cb1c66189b13e2c46d8ab37c3145585e9b62ecaf0db1be35ce1)
cert_35_50)

set_option maxHeartbeats 8000000 in
private theorem cert_35_52 : ClosedState 34 238 (0x40000000000000000000400000000, 0x8000000000000000000007855c0080000054000000000000000) :=
(br 63
(k 7 24 0xcb0971ae618608b312e23c419b61861ec890db10635ce315a3141c636ccb1422081246f0ba224468ad15436c9f1560c332c6d860889092274d70d738c870ab17a314418b331c36cb1038c4d1b61c4c31cc31c588ab18a578a50719963045297e1522645588913e36c528ad162314df0c1186708c9)
cert_35_51)

set_option maxHeartbeats 8000000 in
private theorem cert_35_53 : ClosedState 34 238 (0x40000000000000000000400000000, 0x8000000000000000000007851c0080000054000000000000000) :=
(br 106
(k 7 19 0xa72446b8db13629416a4988b15237cb905a8891b6274548a71924985c84e1ec3989a3841ae37c6d926558558db27c5786389704f1c218c6388b2fc36c538e12743845484d2ac3845a8bd1b64f87189f2bca10718db1725a8658e227c588bd1521fc708bb2b416a26ccb1be2a46d8bb162384558508db30487)
cert_35_52)

set_option maxHeartbeats 8000000 in
private theorem cert_35_54 : ClosedState 34 238 (0x40000000000000000000400000000, 0x8000000000000000000007841c0080000054000000000000000) :=
(br 108
(k 7 21 0x628db32c6085589918a4889b1262e4384ad0cb15a3846b89b13a2648d08d15624c6b95215a45832cbf15a0ea4689d1c61266b8c50ad1fc8913e1921c24e8ad1722f45989f136518608d71c61fc648bf28436c308a9132324709aa2c436c6185384d18c5e87f13e32ca50d51961966d90619609d30c5c8be1ec3888b0ab2247089f15a17a718a110635487)
cert_35_53)

set_option maxHeartbeats 8000000 in
private theorem cert_35_55 : ClosedState 34 238 (0x40000000000000000000400000000, 0x8000000000000000000007841c0000000054000000000000000) :=
(br 91
(k 7 16 0x328b11aa36c2c4508c518e2645195e3046c86c8d512e38c418ad11e304b909d18e3644b8c11722b4c305e97229c314639421b230cad27c08b034d518a2645d8c1186708628bd1c26f8508911b22744686295a37c6395613e18a23c718ab0ca384910ab12e3546193a2343846095232c3646287b11a1fc658a9284bf)
cert_35_54)

set_option maxHeartbeats 8000000 in
private theorem cert_35_56 : ClosedState 34 238 (0x40000000000000000000400000000, 0x8000000000000000000007841c0000000014000000000000000) :=
(br 66
(k 8 20 0x284448b31562dc36c6a8ab17a35cb90a92fc2dc7186b8d5284354891562f4c10d71c6304598bd0bf17a38c4e8f2234559b20e31e45587f1062dc3045c89a2fc4689f0910de294718e26182686f10e27c528d51562dc116558a913a23c5d89916621cb916236cdf0a11562dc35cbb10630c38c418db2e4ad09b0da1445789d0f62946a8ab14e2845b8568ab3042bc890fe1122bc3889b14e2ecbf0ab17e2e4c3384384448590e204e1345597217e598619262bc6f85f93e648cb)
cert_35_55)

set_option maxHeartbeats 8000000 in
private theorem cert_35_57 : ClosedState 34 238 (0x20000000000000000000400000000, 0x8000000000000000000007c8a8000000004c000000000000000) :=
(br 106
(k 5 14 0xb9186384538a10e118230c8716a1b22dc5d92e17a3788f05d8b53046c95e344558dd)
(k 8 25 0x2d4931b630c36c6198e3445e8c50c517a17e618a51b63247b0c91b63149b0628c717a6091613a3644b8c512a1923d8bb0ee30c5f84889717a4996e17e24c588b70bf25c6d8d111a4784684a9321d42786f0c71323446c94223ca71ba11e2c44a8a717e25c6e8a51162745a90617e30c6e82946197e3749914218a26c6e91e1b231c752042e42f45c96e254538dd18a23c5a8638c51ba509520bd142638b518a16e528dd28c0bf2dc5189711a344d92ac3042e46e97e2f447891055889364b718a1465295a16e2f431c5b8bd1066885e9262ac6e8d92bc17230c629823645386c8c5294418629460af3046c902374689c206297e284619821363145d8830de2dc448db1866385f8a722c4b8a30ad17a578ab1a23846e85f8a515226c518a717632c638970cb15a6e89518217e508e13648704a8c5304518bd15a1c2364af1b6374b3))

set_option maxHeartbeats 8000000 in
private theorem cert_35_58 : ClosedState 34 238 (0x20000000000000000000400000000, 0x8000000000000000000007c8a8000000000c000000000000000) :=
(br 66
(k 7 21 0x304518d11b66382243f1a213c558c310629c4a8e12dc2945d89516a268638a112a25c5390e0a131c558b11c22ecaf0c918621c6d8a10b51345c8da18e2346c8d11922244a8b505e96e418be0c33045b89315636c8f0708a73046c8bd16e20c558c92b43046c86d17a21c2b88f3546e8cb)
cert_35_57)

set_option maxHeartbeats 8000000 in
private theorem cert_35_59 : ClosedState 34 238 (0x20000000000000000000400000000, 0x8000000000000000000007c8a80000000004000000000000000) :=
(br 63
(k 7 19 0x2f43887314a244d918e0bb2fc6a8ab1b22d4c50244ab0f66c8a315e23c5488d18e2ecb70c117e31418a6096e7086c8c718a2fc498b515a418638e136c364dd0428bd304708bf18a374499861b216e2bc6a92220c63897186658c9)
cert_35_58)

set_option maxHeartbeats 8000000 in
private theorem cert_35_60 : ClosedState 34 238 (0x20000000000000000000400000000, 0x8000000000000000000007c8a00000000004000000000000000) :=
(br 103
(k 6 22 0x5f8c912a2f45388b146284378971a22d4588db0a111a25c7095e11a2b44b90e30c1d44c8851a23145a8c31c236cc71562246a8dd)
cert_35_59)

set_option maxHeartbeats 8000000 in
private theorem cert_35_61 : ClosedState 34 238 (0x20000000000000000000400000000, 0x8000000000000000000007c8800000000004000000000000000) :=
(br 105
(k 7 22 0x15e1b43b8b10fe314638c911a23c2946088d1c21b23845292a244548a11624386e8c524c1ba5286e9521346086d0ce2ec588950de2346c8c918e5b84786d1622443387718e314374528fe4c8378dd2e42d46a8c918a374ab02594a3646287916a2043388312222c182528b51b2508bb0b7254578e12fc23c708dd16e2c44487910e18a3a8d533c14620cdd1822545a88f0dd1726a8488fe162304cf19232c85)
cert_35_60)

set_option maxHeartbeats 8000000 in
private theorem cert_35_62 : ClosedState 34 238 (0x20000000000000000000400000000, 0x8000000000000000000007c8000000000004000000000000000) :=
(br 107
(k 5 14 0x6c88d17e2742747f1721b2578c31b65b8274d91a62bc4b8b30da31c649462b4678d5)
cert_35_61)

set_option maxHeartbeats 8000000 in
private theorem cert_35_63 : ClosedState 34 238 (0x20000000000000000000400000000, 0x8000000000000000000007c0000000000004000000000000000) :=
(br 111
(k 8 26 0xdd1a228c478cf27430c4b8bf1b24a8688618d91a24a8618ab2047517617a344478a31363746787518e2ec658d522430c558dd26416e5e8d11ba46835cbd16e25c4689b1aa2ec618cb19e4882f48319e1643a8771122644889b18e3545d8bf2d416e2acbd1965c8344831722ec4689915616e6c8dd0dd10e3a85d96a33c4890a1062ec5388f132234578b71561d44d86196a136518d91ba2446b9520489ae0dc3b8670ea354428731462bc6797a3646e8b92cc1161ac5d97a3446e84889b1ba6c85b8dd23417e5588d1d41765b9521262e4558a70ea374548b51762049919e5682cc8515e24c5f8cb1ae33cd30dd0d11d4698b90cb112344851b21ba344970d31a223c5e8d92541ba4396e1225685c94e186254538bb1225a96216e2ac6c8559723542f4951ba2c4364ad2941d45d8d70a920c1ae2dcbd244378970992fc3748d10a34c1565e8d51ba528cf0cf1ba5686e8852d47f)
cert_35_62)

set_option maxHeartbeats 8000000 in
private theorem cert_35_64 : ClosedState 34 238 (0x20000000000000000000400000000, 0x8000000000000000000007c0000000000000000000000000000) :=
(br 62
(k 8 20 0x7f122578a314e25c2f4c90870f62dcbf0cf15a1d4598bd284294588e11b62b49d0c31b6294649aa1aa5c8579a231428c3286f091284578bf083122468c51a2384c71ae3741422a4dd1a2304638911ae314558629621ae17c6e9720e10fe25cb71a232c6090a16e648578dd33c14a658c11566a9a618e1fc6288b1963544b8ad1ae0e635c698a50d525c568db2dc32c458910e620c468dd12e284bf0a517e3147087b2cc589b21b21724a8a90ea32c364910659722946c9621ba598ad1ae33c2b4518b91566885c8d9354df)
cert_35_63)

set_option maxHeartbeats 8000000 in
private theorem cert_35_65 : ClosedState 34 238 (0x10000000000000000000400000000, 0x8000000000000000000007e4440003800078000000000000000) :=
(br 82
(k 6 17 0x1be304698b90731323242c8b918a26c4799e19609c5c8c52242bcb10d3344490c11122e4518db0b937cb70d32841be248a1364284b5)
(k 8 21 0x4f8c119e698ea0bd30433cd305d9962f4770650ea35c6285218a1ec3b88f17e2b46b8760ca1d43e8c51ae388920bf2f48b1b61721ec458b31ae3144d8bd0cb1b62549f3642fc5d8bd1ae1922fc678bb0cf1763b8d71d42f45c836c458ca2e8d70b91c46892e0bf1762e45e88d0a23286c8cf1922f45d8ea11a2444789b1ae198570d433c698cb1b626c4f92a6f834c658698ea132398892b4608d917a17a1b63a8e2166364c52bc0ee254d30ad364a106b9b22845e8568731162f45d93e18237c5e95e314b10c118611e598b90bf1ec304971be0b312caf1b65a80ea298bf11e2ec198448991cc32cb91626f8d30b31b62e4b502b4cf1ae5c8270bb12c2e4711b62f42e4731662d4d918a4386c8b30ea2d46186c8f63044b8a11a61be3146c8b51a6579461a615e2f4c10608bf15e14c8913e36c34c5d8f22646192e2e42bc4f8b117636c699be28cb7))

set_option maxHeartbeats 8000000 in
private theorem cert_35_66 : ClosedState 34 238 (0x10000000000000000000400000000, 0x8000000000000000000007e4440001800078000000000000000) :=
(br 85
(k 5 13 0x3645f86c8db1a22fcdf0688bf37c8716a2946b83888914a364af0d928430ca30df19228cb7)
cert_35_65)

set_option maxHeartbeats 8000000 in
private theorem cert_35_67 : ClosedState 34 238 (0x10000000000000000000400000000, 0x8000000000000000000007e4440001000078000000000000000) :=
(br 83
(k 6 18 0x6789222c5c8659be2ec4888911e2ac18a248cf2941be6c8cb0ea294970df2c437c6d8972cc50836c599be364af0d911e5a8618bb0e623c3b89712a2cca3)
cert_35_66)

set_option maxHeartbeats 8000000 in
private theorem cert_35_68 : ClosedState 34 238 (0x10000000000000000000400000000, 0x8000000000000000000007e4440000000078000000000000000) :=
(br 84
(k 6 22 0x2e456891166344458688bd0bf1a22cc56996134648b91d42a86f92a29436cb507313a5d8a10bd14a6986f98228c37c698c11765b85b9620b937c6c8b11922cc37cb516e538d7)
cert_35_67)

set_option maxHeartbeats 8000000 in
private theorem cert_35_69 : ClosedState 34 238 (0x10000000000000000000400000000, 0x8000000000000000000007e4440000000038000000000000000) :=
(br 66
(k 7 25 0x37ccf0f62ac5b8db2e433c6d8a722433c608770e236c730bb18c2244c837ccf1b65c8da1b65e82f4df14e4a86089514e35ca906f8a92dc2494a18237cb10db1522945589d1ae6485f8c910e2a4588d734c0b733c6d9a6508a3037cb929c37c871a61be4b8a31762945e9b21b2304588a117a34c6d96a17e2ec5e98608912a2e4478d737c698a3186688cb)
cert_35_68)

set_option maxHeartbeats 8000000 in
private theorem cert_35_70 : ClosedState 34 238 (0x10000000000000000000400000000, 0x8000000000000000000007e4440000000018000000000000000) :=
(br 65
(k 7 17 0x36c518a912e1ac0db2b45589b37c5c8a9224538c30698a90ca1cc4897a36ccb03296e2d4538c32ec6882ecd30d137c5b8b116a29c27c5b97a2acaf0d114e284648b91b66b8c502acb91661dc5389b13e36c649be3145a8d31ae2ecd9)
cert_35_69)

set_option maxHeartbeats 8000000 in
private theorem cert_35_71 : ClosedState 34 238 (0x10000000000000000000400000000, 0x8000000000000000000007e4400000000018000000000000000) :=
(br 102
(k 7 19 0x1966d8c314234436c5595e2fc2bc970d11d43d8c10d60db1cc6184d14a264518c91a64e8a709716e2c4688bf14e37ca90658c329c5e830c97274688bf0c31d4698c12540af1e49b17e324508c309b34c2642385d1861d47d0ad1424e8648a104618ca70851424a99e0ad1be26cab02c4ab33c5289b29c618cb1062ecd90a31763446d8c31b22bcc5)
cert_35_70)

set_option maxHeartbeats 8000000 in
private theorem cert_35_72 : ClosedState 34 238 (0x10000000000000000000400000000, 0x8000000000000000000007e4000000000018000000000000000) :=
(br 106
(k 7 18 0x6c8df1ae1964e8a71a21cc628bf0659662e4c319e1ae2fc8b0d93045b8548df17a1864e8d933433c6c85b90e30c5f9a60da2945c8d11be2f44e8a72d412a5389b1b234c5f85f8a7224548d70cd14e37c6c99e16a2a4a11a232c85)
cert_35_71)

set_option maxHeartbeats 8000000 in
private theorem cert_35_73 : ClosedState 34 238 (0x10000000000000000000400000000, 0x8000000000000000000007e0000000000018000000000000000) :=
(br 110
(k 6 15 0x18a6584f89712a3042cc5a9a2354518d719e36cd30831b61b64b88d11e28c36c6792a344cd0db15a2a4688c917a3041b66991220c5a8b90bd1a23a8699aa32c85)
cert_35_72)

set_option maxHeartbeats 8000000 in
private theorem cert_35_74 : ClosedState 34 238 (0x10000000000000000000400000000, 0x8000000000000000000007e0000000000008000000000000000) :=
(br 64
(k 8 23 0x1ae15a134bb16a29c19e3b8cb12a6f8b90cf1762e45289f16a1c8428cb19e2e4610679762848b0cf1a61764688b1822fc518b52bc214578cf12a29c6f8ea18235c558a12a41be678b517e5982545984330435cd30c91666f8a90df16e528a722412a428608df32c598c313e2d4578a11a64e8156249be34c37c8917e1be3a8c33442b44a8658c92145488714a2dc618b917e35cdb0448db34c5b8a719e6e82e45998262834c5495e2544b8dd11e2dc16e568dd33c344750ad1ba5d8bf18a6686989514e3446f89f18a6a8598bb14a2d4628430c316a37c9d1a619e6486d0c51ae3e832c9f2342243687d19234c678bb1722346f89e3041f4528c50490ea4e88d1be3b85a8d51be4386f9b6334d9)
cert_35_73)

set_option maxHeartbeats 8000000 in
private theorem cert_35_75 : ClosedState 34 238 (0x8000000000000000000400000000, 0x8000000000000000000007f22002900001c8000000000000000) :=
(br 82
(k 6 15 0x314458658fa1b43d8c73246685c932192488ab0b91962ac668bf16a5486a88113629c638b31566c832cc512a1c4678691663645597a15616c5f8811222ccad)
(k 8 19 0x618c914e31c324618cd09b35c990d9254324324a716646819a5989519e618a7244688658c91a220433c518c51e43546792223412e3585d0f231c30ca327433c4e92a29c4c972196364498951862cc628d72fc1461d45f88318e2cc4d8d719a374cb0b311e2fc6a89b13e29c4a8d124cb50dd1aa13a20459879146244c303249d1243a8c327c24c6599a35ca90930951ba1d44d9b25584f87114e16a3546b9a222c4a8124d112a2d4459322cc18a648dd1665484f956364af0688dd13622c6c9921b2558b317e3141923749330c5c8688334c9156408770d9234598b91866795a05f32c6c8c90c318a488611a218e20c468d10d11dc6a89728c6682fc8b1aa19e3582891e2546893235c30c4b8d50e22fc33c991ae5981664c9863246787319a254689261923446a8d7166264b50d92bc2e4478b30e22d4498c71ae5583a8ab0ce3545a8af192334488d72a422c628b3152364344ab2b4bd))

set_option maxHeartbeats 8000000 in
private theorem cert_35_76 : ClosedState 34 238 (0x8000000000000000000400000000, 0x8000000000000000000007f2200290000188000000000000000) :=
(br 66
(k 7 22 0x3082e4618991e4cd0d91d44f8ad17e1b26b8678cd14e24c310951ae2b4678cd0b61ec510d50b31865c8d714a3886e93617e31c3686b1022e4c90559723346b8c912630c4c97a1925a8af1221863545c8bd0ea2d46b8a72a433c638a71262e4668d917a688cb)
cert_35_75)

set_option maxHeartbeats 8000000 in
private theorem cert_35_77 : ClosedState 34 238 (0x8000000000000000000400000000, 0x8000000000000000000007f2200280000188000000000000000) :=
(br 88
(k 7 18 0x1d46689f0ae2945a8971aa1ba3246586f2e423c4f885344214578b52641bc364598cb374468d11f43746c89718e3545c88b2542bc3549d16a16a428c72ac3745a8971562a4478cb12a6181166495e30c5a8c71326285c8cb11a2d4688688cb254578c52f41a26c8851862f4458a5166314ad)
cert_35_76)

set_option maxHeartbeats 8000000 in
private theorem cert_35_78 : ClosedState 34 238 (0x8000000000000000000400000000, 0x8000000000000000000007f2200200000188000000000000000) :=
(br 91
(k 7 19 0xf622c6e83b88b26c4b8c70af1ae20c498dd34426c568cf12e6c86c95611a334418bd1561f44a8c71e4344458c517a2545689719e488344bd0fa33c5588d2e4244688c90fa35c6297e0d92e4a50dd1721b2558750fa254a70dd1a231c528b91b21d49f03148b0961ecc911a2fc4a8c730c2ac5f88313e30c488d72a43646886293629cb1)
cert_35_77)

set_option maxHeartbeats 8000000 in
private theorem cert_35_79 : ClosedState 34 238 (0x8000000000000000000400000000, 0x8000000000000000000007f2200000000188000000000000000) :=
(br 93
(k 6 18 0x1023145285789313e1f44a8b91166a8cf16e0c5324bd1860c7344619ae28c2e4ad0b911a2dc619620ea2f4588a518a5a8dd)
cert_35_78)

set_option maxHeartbeats 8000000 in
private theorem cert_35_80 : ClosedState 34 238 (0x8000000000000000000400000000, 0x8000000000000000000007f2200000000088000000000000000) :=
(br 68
(k 8 24 0xb614c6e8cb172254688bf05d89f324689320c51722646e99228c688cb1f41a2648cb17e3a88f0cb1721a42e4d12f43145c8dd2d432c2e4bd0fa1d4478972442f4274cb1365486589f09b1522545b8471726e8c711a25c478314c91ba6882b96a26432cbd2c40831524a8b50ea27c588c7344ab0628bf2f4b30c91622e4518ab166374ad03745d9925787717a24c568b91162ac5999e17e1ba3e87b13632c3a8991a20c92dc6897a0a2244ad06897e558cf18e6c83c88b136324324930bf364679aa1263444088f13e2ac568b3176374d7)
cert_35_79)

set_option maxHeartbeats 8000000 in
private theorem cert_35_81 : ClosedState 34 238 (0x8000000000000000000400000000, 0x8000000000000000000007f2200000000008000000000000000) :=
(br 67
(k 8 21 0xb52ac5b87513227c4287b11a2e43b830c5593a0ec344770b922c3a8a91621a22fcad1765e8618b71621b41065e9726285582acd11765e8530a2234408a313227c5889b2242dc4d89f1866381f4368c52c45389f1862042d46197e25c498bb15e26ccb05e9a2274518cb35c1962acd11721645686891a2544c8931163146b9ba0d71966188111220c4d8a712a3445685c9ba2645581d8830e213a548530d71ac4c86b8b722c688a315a5e9b21723745b8af0f21a2374b507d1725384b8b52b44d99e1ae26448817cd124c35c4f13e2244589b16233c2aca71ba364d5)
cert_35_80)

set_option maxHeartbeats 8000000 in
private theorem cert_35 : ClosedState 34 238 (0x400000000, 0x800000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
cert_35_3
(br 112
(k 8 23 0x5b99a16a2c45e873152324c108f15a14e2dc548733347b1060a1334568bb11a28c4f8d125c23c3989713a3446d87f16a27c57857952528ab1662e44381964389f2cc548b11422d4558c1192334538bb364124458a11562cc5c8671921d44a88718a29c5f8c316e36ccf0ab19e2dc648d91622fc618d11b64486486c95617e3a48d0d91ec6185b8c323c1d25d8c31563649d0b7186588bd15219e5286c91236c1b45e8b517e0fc538a11522dc518bb2bc688cb2141666085d93a1762a85389e182458970c10da518b50a12bc3645d9522ac2a4578e92241d25d8af19232c8517e3446d8688a30fa1bc4a8c51b6668c32042dc588ad1926e8d7)
(br 108
cert_35_7
(br 104
(k 6 16 0x578c31b618a5b8d71ce2e4cd0a10c62e46d8810a32347498238c6a82bc911d25586d8e92246e8668b71863743a8102519221645f8b11865585191e35c7198e0cb39c558c31ae37487)
(br 102
(k 8 24 0x5d8b513e39c8f1ae244618950a91221c46b8f63242d44a8c71ae39c810c915236c4b8830f235c408910d72c49d0369d2508748bd1526986d85e92218e408d31ae284b30578f61c4488db0af12e36c619422c46f8e73541d236cbd14224c17a339461d24e8d71ce5c82845d89b0ea2a4e912a30c2d44b9262dc5c8748bb27c6997e06b2ec498c31221b6598d31621aa2cc4d89717e1ec6d87715e5094a0771a64d88d146354598599221422dc6d88f1663d8b91be6085d8a11362e4518c70c32c428c648b31726094e1262bc6986d9660579d2598b918236c5d9022843a43a49311e184a51ce628e3)
(br 107
(k 7 23 0x2b45e86f8d31661be4b8dd3241d25583a4c71a64e89715a374b10d32ec738648b113628c698c316616e5e87b12e2ec7384e95a3149104e87d11e3686592e374638f21762b4598e718a1ec638dd11e32c74902284244748c913629c588a3186314508ad0df2d43145891e0b534c810d32746e9121622b45e8c51be244738a121c17a30cc72e4678db)
cert_35_13))))))
(br 117
(br 113
cert_35_15
(br 112
cert_35_16
(br 105
(k 8 27 0x568d511e32c1963045c8ad1aa5e8d11b64983a8dd16e24c658c7102254478d5184354648951420ec478e91962684a8e7192354568a917a4c82e8e90d525439ca30a113227cad1923f8498d119220c3087714618e32caf0fe2646b0e915a25c31ca11725883747f1b63046a8b12cc2bc558690ea30c498dd1aa324166324a30ee4898a18a2bc738d10e71aa498dd0b118a2b8e916e5282f4751462ac568530c91fc31c8314a2cc588738d11ac3246e98a468518b711e3a4568a5126354354b11661d2628a922c1962c4638e935431c2d8e71ac628588fe2643749f11a36c3b84f966162578d10e91665291215a30c5189914a224588448db162578b706897a2c45c8b711e498e90b31522f4d51964282b46495e162498851962dc739ae1aa18e548c51a21663744194a1862cc659621562dc4f8b335c870608fe5f83a89f16e3a42e48f1022245f8a510e39ccf)
(br 103
cert_35_17
(br 107
(k 8 24 0x5b87b192498e71722bc3246a92a628e90951663a44988f2c42cc748cb11a37c5b8991923f8588e90fe2343d8b71724e828cb11222dc4e8991d22d4558b919a5386586f8fe2e45b88b11a16a5393e0c9162748ab0c918c3e8b90f6314c70c916e1724e8d51ce264658b51823348506499a3a43a44a8c51923f8598fa23432c4688b1662d49f12e39cd90cb15e2346086f8c1102354c510a18a2bc4c8e913e588598c1274538d909f14e364b92242e4478cd0b91f44489f0de2143343c88913e1b44091a29c4b8e736c39c6a8448910ee364af0da132364588f22e46d8cd13a31cbb06d96631c648bb1b215636c8913e5f8658b912629c628648a6194468d50a7264668bb1b619a2d4bf0c539c830d91ce22c5f8c11d216e538538c52c44f85f8e714e598738a7166558c709d36c87)
(br 102
(k 8 26 0x1325b8c31ba20c498951721f44685f8fe2d473832c5f8e71e4338ab1aa1ba6194e2ec1d24f8b90de0de4a8750fa37418c568bf1aa478990cb12a3646a89929c2344189320429c6a8810fa24cab2742fc539a21962ec4e8ab0bb1fc4994214e518748d51ce32c5d8a11321fc4b8930bb1f439c3a89328cbd06a86d29c5e9821860b53a46593e1fc6a88f12e1aa374688fa156354a706a88516a4f8931822ac5f8e9254648539465986c8b319228c5e89317616e2ec5e88311e1ec4993a30ca508f1ce27c4083396a1323545c8e729cb10a50ee1fc5b8d136c23c5b8810c32cc2ec5185715a3446194a2c4c5)
(br 60
(k 8 23 0x29c598e902bcc90ee6f8e911e2344387494e2c4c51761d252824cc318a3a44c8a912e1665788b068986428a337411a2e45b8590af2c42dc811326e8a519237cc10e914a2a44f8548991a26e82dcdd1923446f9825f83a44f97e23c468991622cc4b8a70c936c3a42986b1a22fcdd1f42cc6e8a91720b337c748ab3144b8578b31ac2bc6e8ea2fc1923a8a1274374bb0dd2c4bd0951823245c8650e218c4c8e918614e3e89714217a234338a11d22e44b8c90ae18c308991d45b9960bd3a45b8cb1b66c86486f899146324750f61be4a85897a1a22f46487718a4685f8a72945d837c750de30c4c8bb32c28c558db18a37c528c32242e45f8db1be30c6590a14e23c5e8c919615c7d39c2f45d8951d222c3245d8751063a46108b1523445d8c31741bc1a8a60a12a4cb0b330432c618551b21ac4b9121763746288b12a3646096e6a8c7)
(br 62
(k 8 22 0xbf0b317e37cc11761121cc5188d0ea1ac4a9a20bf2245d8c30e64e86f93e17629c448751221cc608dd354354608df17e5686a8df18e2942d8bb0d5284568a92c41266a8dd1822b45f8d13a43746d8c70d629c5f8c11622b4374688bf3a4850dd1262b4508e91b65c86d88d1d20ba1cc5188d12e6e89f0c11323445d9aa31c31c359722fcbd0e91ba174538d50dd1aa5e88d1726283985691207c4a85798a2cc6a86f8d527c2cc6291a2e42bcb11d2648648bf1ba25c2fcbd15a15a2ec2c4a71926a8569720af254539d2658648b915a2f430cbf1a21ba2946190e17e5d8db18a6c819c4b8911aa658a31762ac578a115a2cc618db18e2fc2fc4689f11236c639a20d11b6338c12f42cc4883108e234318a91866286588d18a2a4608bf324e7)
(br 64
(k 8 21 0x6186f13e2dc74996324186748578c91443a48912a13a2c46394226416a538a1196428df35437c6a98215e184468b50ee2845398a13a31c214498cb13213c4b85d1cc2fc448c71063482d07493a22c508ad104628950bf0e22246289d1be13e4a8aa16a1863a8c51825885694a6e83b86914a2cc6485595e1aa4c85587316630cc71ba15e31c9f17e13a2945f8e928427c7485f93a28c3a85f9ba449a20b73146486a94a13c1d44c8c53742dc488b3132324bf0bf2ec689b218a244618a91463242c4ad0a71963a8bf1322845b86f8c5304528418931326a8588a71aa32c8505d11218a4987713e234d139c3245d88f13e2243b86f14a284598bf11630c5b8739b218e6e85f8b3344db)
(br 66
(k 8 18 0x2e454830cdf274508bf15618628c5f8a51b66e82bcd117e2a42ac5f93a254ad0598df344638db0db264548344df274bd08d166324568b913e29c618c71a27484f8a71862344a8a516617a4b8e91ba344d906715e29c568c314228c6c9621b65a81b65f966166478c31a22f42345b95e2c45398232c28c588df14e30c5085794a0b12bc891522b45f8b518232ce70c918e2cc29c5889518e3086d0c91ce4f86f88715624c618ba1a227cbd0bd1a25a8649821a231cdd09d22417a599b232cd5)
cert_35_25))))))))))
(br 116
(br 110
(k 8 26 0x7285089912a384cd0cd1ca29c5987a19a32c730e518a1dc4a8a715628c6117a1ca334394751923687286591a1cc5188b0cd27c19a598f63c87296a0539262ac468e1184668af1922d4c10b519a5683c9b22a42f42f44c89b1966c8b335c324728b72242f43144f8ab0d71f45a9b22dc4798609d0fa324e519a1662dc9914a1423a89514e30c5e8578bd24c5c8cb1ae678668558c12a4288cb2fc28c5a8d71b2314728b704e8a5394cf17e384870334b3172678831922f45f83f8fa2a46b85c9b20d7364599862d4658e12141ca508668b119e2a4930e61663044e8a9214314cb1ae364364c320417e558af1162a4648d71666d8d5)
(br 109
(k 8 20 0xaf0af19e2e45089f1c2698bd0489ae33c4e8c712a3143149330433cad0c91a65d8698d50ee31c891961362e43a88d17a32cd90e10cf34c6b833c6b97e38c4a9822ec6c86c9aa4385d8bd13a2a45f82fca10ee4689b1c234c1ae4589b1a6448d905f9aa4f8608d92b42e4648e12c46590a1822fc5d86c9423242ec6d08f2a4364850bf11e4e89f1c6384a50679a62ec34c9d05798e33c99152294568b71c218e2e4678a521c628cb09b3646b9021a61a66286c92a27c2686993a22c34c8514216e528d71c63245e8ad1c2418b3)
(br 108
(k 8 23 0xb50be1ec618d506a16e2846b8b5186368a30a116632c698c710a314348d70691ae34cb51464f834cc707e2d43d8c117217c7285523435c4a84f9021ec608d51ca18a3948d0aa3e8d106596a26c50826cd72dc6a8d327418e4f83b87f12631cb716a2eccd0cd16e3444d8a70b927cab0728d118a598951722ec5395a16e26c4a8b90a62342e4d72f42ac658c7067334488638b11363547d13a156314638fe09f2ccb50e51aa6985c8a718e2dcd709b1ae2745a8cd1aa5e90618620c5a8608b535c3e84f8e523435c770a529c6a85b942156698ad18e448e7)
(br 107
(k 7 18 0xea32431c5c86392a1fcd305798e34c34c8f0671363a87b1725a8a711206a8da1ec468c31561f4c71a6458428c31722545a8c91ce354a308d0b32c45f98208b31c648ab13226c5b8d327430cbd0c116622c2e4a31ce224498a71a22b46a90e0952bc5e885116678e3)
(br 105
(k 8 27 0x354668c517e2dc6388d18618e4c87f0bb2841d4811a21522dc4587d11a39c3f8cd1025286a96214a344588c50e11626392a1622d4668d118a1dc708d528c18a6a87712623c354a91c22ecaf0b711a39c3988119a1dc708bf0ea24c478409a22ec9f0af17e39c2f8810ee2c44f93608f3542eca517239c5895a12623c3b8628952c42c49b15a27cab0e11ce6085789f1a239c608bf0fe4286284f98e2c4428628c71f44c85a8c52344a84188f10239c5d8cb2bc7087395a1ce6a9121362c42c87717e2345286311631c3789f08f28c2c46696e09a2dcaf0c115a23c5d8af0ee1bc5b912678e5)
(br 103
(k 8 23 0x14a1fc7288d11e136324468d11323b8b30d1166234851c617630c6098e1661845d8c70d530c528bd28c1922e4c71a2538394669362343d86318623c568a7146176638e31d4394668811262943887f18e28c468a71864f8608c71aa38c4c8a714a2cc728cd22c234618a517e39c568bb1463446a8e521c6585984084692a32c6493619631c7d0cb27c27c5e8cb17631c9909322c5395e18e192608cd0e51a43f8658c91f44586493238c32c599022542fc668c92942fcad2741ca4d8c318221422c4a8cb2bc528b91ce38cb10bb19a2544c8670c71764385d8c719a368930b11923f87d116344334a314e19a2045e95e38cb705f8a51865d8728921b439485064942518619160e5234648a72bc6a8b71c639c89)
(br 62
(k 8 20 0x17a2dc3683f89b18a2345793e2accd0cb1462945d8c914e2bce50e119a6082fc9d1823145588f3440fe244518c1394708c91a22bce30a51c63845c8ab14e2fc6590a0bd0c61ec4999a29c5d84789a27c304750a338ce706289d0ea28c648e111e24c7199a1825d826cb714a324558af13e28c5d9ca4082ac388bb1a2204e518216e4589f30c0ee314539821922145d8cb13e344e5224588718b7156156288668ca1c6548728cd234608c30831c630c388b719a7385b8c3172478950a910a244b11c263827c910910c43344908616c3687905d93e4286689a38c4e88b1861762ac6698e10a2744d8790da2f473891192448b118a384d5)
(br 64
(k 8 23 0x15e21c7387518621439c8d12a2ac5c8e105782bcb71e42dc670aa196348e7172628c71aa0cb314378951063542fca91362dc26c139464e8e1067106354478a318e1c4708ea38ccd0cd0a131c5b85f8a11d4708c32ec18e38c5d8ce1e44e8ad0b31262b4af18a64838c5d87317e354618e131c890658b727c3087515a2cc518e33440bf314538992bc2dca110a344618cb0b718e1ec4888713227c518ad1562946893a1422fcbb0cd13a64826c9f09a2843988f18a32c750d518e3242bcc50e22346886188e2fc893942a4628d50a61aa324689ca32cb1026ccd1c6344438a73143247098e30c31c750e7146448bb13a0e718461962394c1)
cert_35_36))))))))
(br 115
(br 107
(k 7 19 0x18219a25c5e8c3176254991261761362c46312224c618608cd214558f218222c7095e38c23c6088b1022b4719a627c5986588b0c21e43f8bb18a33c5989f1c25a85d8e319e518618a30c11461c4658931c6698518cb2ec34c7190a1466e8cf1aa448478811462ac598af196224538bf18638c628dd1c2418db)
(br 106
(k 8 26 0x5d8af0599a62f46d9323241b64c8ad17a36823c6489934c578f23743247f0d319e2c45c8cb20423c2c88118a29c578931921a63e8990c60b734c6f8bf2f4679220fa24c568a71961ac5989f0bb264578811ba4b8588588cf244539560fe70815e5d8b337c2ecd30d32f4559520c22fc1723a8a7162278631562f46e8c51c26085586b1ba3845688f18a1763c88316e33c4d8d30d32cc8b0588e119e2acdf0a934c5e8628991022f4699821be6e8ad21c15233cdf1a61625984d89910225c598e115229cb90951c234cc119232c6e90a28412a33c5e87f1962b4d30f21be2ac6d8790fe1b48b0569a62a837cb313617c5587f14e27c6590a17a2ac458c514e33c9116e15634c488a7304649121a62a44f8af11e2ac2aca715a2846499a07613c6286f0c6164d1)
(br 104
(k 7 18 0xb316a33c709960c931c2d85914232cb70b726419227cb719642823c5096e488578a50c914233c5c8b314a728b528c18e2cc5c89f32c27ca315e548ab1b60d224c3c8db11e0fc4a8448db2046485b8cb0fa21c6b06f17224c478950fa3a8e534c06d2dcd32f42e4638a915e34c5584088d264234a318a29c28c559222842e4308c517a368dd33417e4986294a2845785f8f6334334ab08f28c2fc508af12a334519322f4c1)
(br 102
(k 8 27 0x324c112226c558264cb1362ac588658a21ac30c851922e46e9ca34c186568df17234ccf0ab0ab162678dd12a408a304b9622544c8e519e34c558a327c30c698ad0be3943d8dd0cb2e44f8264cb204648df156548568c114e30c518a913e508508c91823942dc9b0b120cbd0b11422a4c70cb1a633c358ab18e5a834c9b1621dc3d87d10632c4f8a71ba31cbb0b119228c4f8bd0c9156548810c714e488519422e45d85c9a617631c5896a468728ad18e2546e8c114e2ecaf0910be2844d8b91be2bc4f8c719e196468590b916a3486f8cf26461860976628e3)
(br 105
(k 8 25 0x13637c2e4a31260c12543a8a31c61943c8c926437c4a90232c28c328790be204658c91f42e42e464932204678c711620c498a3234244458c919e22423cc31725282ec4d8db11222cbd0da1e4518c90bd1c63246d8891f42dc518891c6468cf28412a1ac4d97a55826cbd27c18228ce319231c4f8cf17632c6d96a1c62545d88d0fa20c5e85f08f17a5c8db2a411e2ac678890fa3044c8c32f45a8a91063246595a1be32c4c88d12e2b42e44c8cb1be31c81106254558db0b527cb30e316e3246d8990fe3046f8c31964284d8c90e22ac4f8c716e2645d8a91b637caf0498e323c468831761f43f89f19e37c578c31b6438e5)
(br 103
(k 6 17 0x750b317c428a115630ce518e37c708638e51625786f91616a24c398a51c6438b90930bf1724c8c303b09e4a8a11465d8638df1722b4bd0df0df1d4508b90e5214458a31861c22e4bb17a38c89)
(br 62
(k 8 21 0x659be0cb2a44d8af1262dc6e8c71767286589915230c6384c8a31264086392a37cc10db17e2cc618b12841827295a0ea13c588c311e25432cb31022846e9c21760e13046e9522446f8ad16627c6d8658e11661d44f8af1be2ec638dd142729120bb186508a91122fc708ad1661e4488951622ac4f88f0619ba244728a51763844a8ad304bd0598c737c568cb176092368248f238437c728c72442c4af0cb1761fc498df18e1e4578e1304c509317a15227c4286d142374629ca36cc90618c9102254750c62c4578c50528a316e608af1c2638b31ba36ce3)
cert_35_46)))))))
(br 114
(br 104
(k 8 29 0x14e1ec5985c90a2bc408c70af384668648c31963782f8a715e2cc478cd1964183e8650be5189b0479065b8418e115e2dc479521723244e8931665881f42f99223c588e1294204cf18217227c7087b13a1722888f08f1723684f87714e3248116233c628c71e4166618a919a3846f8b11763045b88f19e3148d02f8b930c4d8e10f6294638c519e2bc870cb0fa2e44789118e2dc6788714a384d504c89b14e428af1660d51bc931062344f8df19a6b8588830831624d86399215a2ec7d1821925285b8c71823c89119a35c6a86a9262a47094212632c548b91c21963a85d8cf284b504289d1662d4398a926c498c1192294669ba05f0ea204c90cb14e5088705d9923e8910752cc2cc6596a234354d709f10e2cce10e1166528dd2242d4588730f628c4d88316e1e42dca114a374d9)
(br 103
(k 8 23 0x6493213230451902192588658730cb2046e8df1e43746590a1361bc3745515625c8d06494231c5588d10a196408fa23c6a8578cb1b624cd70a11923145b8850c65f82c4dd1961925f8d52943746b88b1b624cb509b18a3346e8b11ae4e86b8a30a3294ad06092628c398b115622c284b71aa2b46d9b21b63645a8df1923149f0c90be374468ab13622c6d84c96216a3c8bf1be334b30991b21d44687d1561bc528c710237c668c517e618324c11ba37c4c8ad11e36c2fc850bf2945986b8c511636c478b32c46a9120a1146608b718e2746c8dd15e1b6374b50d92b459850912166374b10cb1b22d45998637c87)
(br 102
(k 8 24 0x26c5b9b62c46e8c916608f36c4f8b117a304558c91aa35ca917e29c17a658d50c93043486d8c12a4a10508b714e3c8d50d2182548dd1923886d84d9823746b8a10e227c2dc6e8ab166468690fe15627c5e8d72a4408c71923e8649321b62cc658dd2942dc398bd0bd2a4478af0d2264648830fa70826c408751626d8bf1ba35c388991925c86d89f15624c608b905f11e2e460952374598d72b409716e488a51522f43f86b32c648991c22fc304710e12b4304ab30c16e608c305f274708618da31c5c89f1ba628e3)
(br 110
(k 8 21 0x5e897126608638c928c4e8518d713a478df0c11be5c8518df1ae36c5f9161be2fca50df1ae1823d8db18e274629120c91be5589916236c830b31ae3645f8db27c37cb50a30db1c43d89f15e32426c4f98e508498bd0bd1c44585f8c12a43045e9422bc304b113a27c6f96e1c6274304c511231c35c719721421f4628af1c4528db0c11ec36c7191e37c4f8b51b2438388ab09a2946c87f14e2d45c8df16e5683247b17e1c4448a307514a4d86089915237c6b91a27c2ac5196e3643646493a192718718d91ae27ca10bd13e294598e315e37c870b71825686388b136294419b64282dca11be1c63646b90a1b24e8558e31b2294870d91be5885596a36c81)
(br 62
cert_35_48
(br 64
(k 8 29 0x1062fc4f98621c4689b1562bcc50c317e2ac5789f194314bb18e2941b2628e316a2aca106598a25c638a113e29418a658af15623c5914626838cc316a3885184c8b538c578ab22430c5f89b12e2945598205a9966189914a2acdf0c316e28c5d85b14a27c558a11825683645f88909a22ca109627c638bb15a304d505b98a28c558c11863646f9c20ab38c364e115e37c6a8cb21417e26c528873645d88f18e3845584798a38c214df15a5c8568b51823645c8991be1c46584f8ab172449ae0c31726c8549962ac2e4368ad156294a11761726b8c70b915a1a44f8cb18e2447090a18e579b61aa1b65086d96a1c66285097235c6c9621561dc508270d518a4f8608d509f1ec3b8c51be2688d0ab2bcc9)
cert_35_56))))))
(br 113
cert_35_64
(br 112
(br 63
(k 8 25 0x19e3745b816e18c5995a27ccf1aa32c4a9a616e668830c102dca11366986333c478a31562cc6e96229c334c50cd2a42dc6689711e15c318871a622c4f834cad19a1e46599e0cf2b4538ea3146e976079142678a915e2cc44833cad2ec2ccc52fc1a64286995e32c418a11aa6b84389f1ba2ac4e8b32d4214658cd18a2ccc3066996284558a31662945a8598ad314284668a518a2d4d536432c5b8870d3204558d91862fc628d736c2b45f8db15221c2a4891561b2528b116e1965d8d716a6f8c9)
cert_35_74)
(br 111
(br 63
(k 7 25 0x668dd12e1ba5588919e2dc698c717616624430c8111e35c374bb0811323b8891462dc6798a1ba33ca50618d93145d89b1ba29c5495a0953743386f0ae1cc558db10e2145b8971a623c448a517631c568c52c432c6e8b118e2245289915635c678bb1b65a8618870e2224628c71ae1ae5b8a515a19635c499662acbd0b310a1265d8a916a1665e8364bf21c538d71ba6a8c9)
(br 109
(k 8 25 0x364c50c917e548d118627c27c950ea33c2945f94e19233c8d0458c53245f86c8ea234618a9102344ad0c51862b44689b1a24c826c408bf196344538a905f15cc91b25785789715a3446a9620bf1244582bcc917e3a8990569922fc731222943448d2741e44e86f06f152294cd14e2bc6a96619a2fc548911a22bc648578c91d42cc9918e32c8509f11e31c6585f94e1aa599060c52cc5f8d134c26c628bf0f21643e8a90d120c5396e14a17e568d31664486c89316e2a4568cf19a2cc588af1a65585f8a519e2346188f1022b43146490629cbb0d91062046989119e31c5d8c31321a6628d514e2ac87)
(br 105
(k 7 19 0x25c4788d06797a458951661ba2cc810c3132374750bd1963c8628dd24c2b46b8c312e23c408950ea2cc6792211615a3246f1861864b86192a294b10b119e5582ac4797a2c45d87518a3246e9a20c919a658d7186374688ab19e4f85f8d112a3746b8ab2dc2c46888f0ea2946a8dd0b92cc678cb17e428528551662044b86e95a2342f4b10cf1ba4286e92a1ba5c8ab0b118a374d10bd1ba5b82589319e3743c9aa4485589316e2fc6186e9aa33c87)
cert_35_81)))
(k 0 0 0x0)))))))))

end Case34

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


theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro p hlo hhi r hrp h3 h16 hx
  have hp : p = 33 ∨ p = 34 ∨ p = 35 := by omega
  rcases hp with rfl | rfl | rfl
  · exact solve_one 32 (by decide) (by simpa [Nat.shiftLeft_eq] using Case32.cert_33) r hrp h3 h16 hx
  · exact solve_one 33 (by decide) (by simpa [Nat.shiftLeft_eq] using Case33.cert_34) r hrp h3 h16 hx
  · exact solve_one 34 (by decide) (by simpa [Nat.shiftLeft_eq] using Case34.cert_35) r hrp h3 h16 hx

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3.result
