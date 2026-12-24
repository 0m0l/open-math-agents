import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Proof of Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H3.R1.H2
-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H2

def F0 (P0 : Nat) : Nat :=
  match P0 with
  | 29 => 0x3ffffffeffffffffffffffffffffffffffffffffffffffffffffdfffffff
  | 30 => 0x3fffffff7fffffffffffffffffffffffffffffffffffffffffffbfffffff
  | 31 => 0x3fffffffbfffffffffffffffffffffffffffffffffffffffffff7fffffff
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
  · have hall : ∀ y : Fin 238, (0x3ffffffeffffffffffffffffffffffffffffffffffffffffffffdfffffff : Nat).testBit y.val = true → y.val ≠ 29 ∧ y.val ≠ 208 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · have hall : ∀ y : Fin 238, (0x3fffffff7fffffffffffffffffffffffffffffffffffffffffffbfffffff : Nat).testBit y.val = true → y.val ≠ 30 ∧ y.val ≠ 207 := by decide +kernel
    exact hall ⟨x, hx⟩ h
  · have hall : ∀ y : Fin 238, (0x3fffffffbfffffffffffffffffffffffffffffffffffffffffff7fffffff : Nat).testBit y.val = true → y.val ≠ 31 ∧ y.val ≠ 206 := by decide +kernel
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




namespace Case29
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 29 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 29 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 29 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 29 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 29 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem cert_30_0 : ClosedState 29 238 (0x440000000000000000000020000000, 0x10000000000000000000000000000000000000000000000000000) :=
(br 84
(k 5 17 0x6f8b31062b4708d51a21be3547095e186468d9142186678bf0c3172354678bd11a518b10d91c25a8d7)
(k 8 27 0xb70cb1ae2fc708d92344886194e27c0ca4e9561263645f8d71922acb10539a22ac790d9162186344e11ae2444f90a186334708c109327c688b12242fc658c110e3346b85b8cb2ac648cf2841046889316220c4b8790ae224608a11aa364ad089196196508d71b2578508b716630c659be19e2ec558c30c337c568d7204196304a119e27c598ab1122bc568df1923f86c89b15e30c5f8df1aa5183c8cf1a23645986911219e284ab17e27c344658b31b2578c329433c6089f176384618449921c2364a12d431c588ab0ab3545a8c30b12746f8a11ae1b237c6395a5c8658c104b89b32c539422c46c8658d92dc518c72f4176418630f6224678ab1961c2518cd172628608cf12e32c6c831cad13e33c6194a17a578126658f220c248d916e224458e114e2bca1156324324d50c937c284688d91823545e97211232c558b93147d))

set_option maxHeartbeats 8000000 in
private theorem cert_30_1 : ClosedState 29 238 (0x401000000000000000000020000000, 0x100000000000000000000000d0000000000000000000000000000) :=
(br 83
(k 6 15 0x1223044c8b71562c44e85c87b162374a10cf1a62fc3491a1821be5c8b321c2dccd0cd2f42fc5c8c711a3345e9361463345f96a1ba334bb)
(k 8 26 0x4e832cad1663346888916e1cc5189b1521365897e132304589ba126274548a30fa2641fc66891132274548a321c6791a0ad2fc638f20b319e5c8851ba2c42e4a316e31c6892e1d2304428991623445b8df19a374a10d1142304468b318e374a506693a1e4548499662441c4408a122c2b46f8b10f633c4892e2246e8204b30ae3749b32412e4587913a0d44289b18e1a21c4648e91ba31c5c90e1961e44d86b1be2cc6394a1162747489119e519561922b4688691562fc668dd2ec244678891ba1cc3e8a10891424d84d8c71622446a8dd25c2a4e918217e6886e8cd1365d8598bb294830cf1721e4588a51ba28c558e91a25e82346495a3a45889914a374294830c91ec558648b108a458910cb1561ec2888325c3b8598cb2142c46597e15a25c5f9266985d8a319a2e45f89b0a31765587494a25c2e4748d32742fca1152324b5))

set_option maxHeartbeats 8000000 in
private theorem cert_30_2 : ClosedState 29 238 (0x401000000000000000000020000000, 0x10000000000000000000000050000000000000000000000000000) :=
(br 115
(k 0 0 0x0)
cert_30_1)

set_option maxHeartbeats 8000000 in
private theorem cert_30_3 : ClosedState 29 238 (0x400000000000000000000020000000, 0x10000000000000000000000055914542800001000000000000000) :=
(br 116
(k 8 21 0x931322245683891a126508c119e0a1334678db21c354c307719e21c6a936176244b70d31825886a88f0cd21c810479a6304a508d122264608a50cf28469850906142194570639a622c6a95a0a534cb10a123c2146a9363f8468b118e2fc498bb18633c2146395223c418d528c1826989b14a2ec5b8c31aa3e8668bf1522b4588a118236c678d30d50ea33c6311e15e284678bf21c34ca50d530c7b059887334418991aa2dc678bf14a23c618ad1624f8cb)
(k 8 24 0x5d81d4568a313e6081961448716e608b11766389b102224598db19e7385d87d152294468e313633c1ce468930e62243289114a264ad0568fa2243186b0a226c6d962698698cb1526f8608b109334c304db19e37c830d30df18e34cb11ce5f839cd31be274458bb1061945288716e234638cb05698e37c658a31a6589861ce09723cb109309323c358750b2448bf06f92639ca90b31be2fc608e72042cc9113238ccd0548bf09216c4888534c30cdf1960e316636cad16e19e36c3990e22c21c8f13a2a438c6b1be39cc107f12e1966f8e72c41ce6089917e6694219a304528e312239c3049b17e2c42c46191e32c569aa0c1166738608c320c3b8719121f43287393632c16627c438931c6668d525c5f8294438b71161ec4d883304a11a637caf))

set_option maxHeartbeats 8000000 in
private theorem cert_30_4 : ClosedState 29 238 (0x400000000000000000000020000000, 0x10000000000000000000000055914502800001000000000000000) :=
(br 90
(k 6 15 0x17e1c433c4989b1ce548678cd17618647902304488618bf21c34c668619be508478d518e2bc4c89114218e4186a93a0da2a4890d528c609d21863a43049b17e4f8db)
cert_30_3)

set_option maxHeartbeats 8000000 in
private theorem cert_30_5 : ClosedState 29 238 (0x400000000000000000000020000000, 0x10000000000000000000000055910502800001000000000000000) :=
(br 98
(k 7 23 0x1462644f85d1d21846d9a62c4294bf032c91132698820cc2946f01b9a616c588b31f4418e70d31ce38c5f9761c639c6d8b13342641823a89610a3a45f0d32445b8cd1622885f8b11c632c488a5146438738cd1c62ec33c9110e2fc6f8db2d41825288516a244478871ce3345f8b72841a62045a8df27c478cb0df2945b8d514239caf)
cert_30_4)

set_option maxHeartbeats 8000000 in
private theorem cert_30_6 : ClosedState 29 238 (0x400000000000000000000020000000, 0x10000000000000000000000055910502800000000000000000000) :=
(br 60
(k 7 23 0xd339c468970d621ccb16a1c4304699b620c34c4b8b123c08f2d4589a625c890db2bc32c698b128414a699861a65f8d50d517e264498d31c666822c5794220c4d8bf112112238498831a64787d0a11c62c43887d21c38c6593e2b4df0df1b621c4b8c111e17e518d515e6282844989b3345d8d30d31823f86988923c3345190e16a23c568c11764f8c3196748c7)
cert_30_5)

set_option maxHeartbeats 8000000 in
private theorem cert_30_7 : ClosedState 29 238 (0x400000000000000000000020000000, 0x10000000000000000000000055910502000000000000000000000) :=
(br 83
(k 7 18 0x609a631c6a88719a18e264ad0cf24439cbb1b616a2fc438bb1ce3346d93617e5b85b9be18a2bc6a86d96a244438b316e304e90c11be354748cf16a36c718ad17e4f8738d51b62fc628c72c419a5a8c11ce33c3e8811222bc468b718a36c334b128438c6d8a10c72c4c3)
cert_30_6)

set_option maxHeartbeats 8000000 in
private theorem cert_30_8 : ClosedState 29 238 (0x400000000000000000000020000000, 0x10000000000000000000000055910402000000000000000000000) :=
(br 92
(k 6 12 0xe30d62b4678db1d216629c4b9421aa4d84984993a2c46a8e713238ccd0991c629c748bf1aa6f82d46a9be6183a4930b31221bccb1c628c32c4d97e37c32c6696230cc7)
cert_30_7)

set_option maxHeartbeats 8000000 in
private theorem cert_30_9 : ClosedState 29 238 (0x400000000000000000000020000000, 0x10000000000000000000000055910002000000000000000000000) :=
(br 94
(k 7 20 0xdb2846781593e39cc10d332c304790cb2c436c588c30cf12e39c609362cc4c8699965185298a1b621c334a11023146792238c5c8598910b319a4b8930c320c30c408930e220c5a9466f839c2889310a518a516a334618b1132244658b931c334e90890fa1ac4387b18636c3c8c51c637c6395e0519823a4cd18a31c6f8cb1c65b8638df0ca24c3c8af16a284618c51d236ca7)
cert_30_8)

set_option maxHeartbeats 8000000 in
private theorem cert_30_10 : ClosedState 29 238 (0x400000000000000000000020000000, 0x10000000000000000000000055900002000000000000000000000) :=
(br 100
(k 8 28 0x1666684f1be3145095e1663346d0c119c2dc6f89318a398910244b73346a8579be19c3a8871ce4d8448c50d63c82cc4999a37c9708118a244b517208f172668df0578653346f8f64f8608df0ea1545a8d52a437cad0b70b63049d0a91d26782187b0de1aa16c5b93a164388651361365a8e930c7184d89f1be2cc3046f8af1ec13e33cc11be478598a115e2d46293218225c3c8df0e627c6295a30cd305b94224c6a8e92c434c6f8598be24c3c8910df1ec368b91c630439c9f0d32645a8b715e3a4669160ea2d44d8b312e30c628df1c65d837c9315e2845d8cf1ce38cbf)
cert_30_9)

set_option maxHeartbeats 8000000 in
private theorem cert_30_11 : ClosedState 29 238 (0x100000000000000000000020000000, 0x10000000000000000000000617e02017e0007e000000000000000) :=
(br 96
(k 5 13 0xaf1663791a344738c90931423444f96a1c62cc9d09315e628770508bf3944489d16a3146487726c33cbd)
(k 8 21 0x39c5a8e30b51ce38c732bc19e1cc448bb32c31c728b7142598284c739c668649c643832c738a115e638579ca33c669161322e40de11c5b84f31c678e5234172658710be1ace705c98e334728ae0cb234578cf38c33c5b84a8cf2342bc2d06481a2f85b942299260b711a24c508e333433c5d972116728ee1762cc5b85a92639c16e468e72842dc5d8e533c8f033c5c89d2542986496632c2bc8d1c6668598b91c633ce526c0b51ca334cb1c61c4578b32743a8950b70f22bc6493619639c599321923343b8570ea264910668912cc4c89b16e2bc648e324cc50678c926c5989111624c394498cf21c2cc679421ca478e33441a26686298e3942dc578c513614c3f05d99a31c678d11ca3582cccd1ca508668e513231cb50658e33342927c19a394508952dc6786697611233c5a93e11e1b4628e32bcbd0344b73345d85b8730f24d8e717a2bc638688c7314bf))

set_option maxHeartbeats 8000000 in
private theorem cert_30_12 : ClosedState 29 238 (0x100000000000000000000020000000, 0x10000000000000000000000617e00017e0007e000000000000000) :=
(br 97
(k 4 8 0x2cc688c919e728378bb1ce6085088d19e638bf)
cert_30_11)

set_option maxHeartbeats 8000000 in
private theorem cert_30_13 : ClosedState 29 238 (0x100000000000000000000020000000, 0x10000000000000000000000617e00017e0003e000000000000000) :=
(br 66
(k 5 12 0xb918a7189b1a23944f8668de1c62ec5c8e50de3449304998a2e46197e1861bc628bf1725e8cb)
cert_30_12)

set_option maxHeartbeats 8000000 in
private theorem cert_30_14 : ClosedState 29 238 (0x100000000000000000000020000000, 0x10000000000000000000000417e00017e0003e000000000000000) :=
(br 117
(k 6 13 0x32c3b8bb02b334618cf1a216a30c668c51a2478334cf16a314689362fc1bc5f8c318e2d46893e1962ec4a8bf2f432c85)
cert_30_13)

set_option maxHeartbeats 8000000 in
private theorem cert_30_15 : ClosedState 29 238 (0x100000000000000000000020000000, 0x10000000000000000000000417e00017e0001e000000000000000) :=
(br 65
(k 7 16 0xcd16a32433c6396630433c5b89b39419a598c71364f8334678d226caf0cf30c2bc609ce166344448669ce31433c9f1ca238598c316a27c6891e19a39c678b916e30c4497e15e18e5a89d1a2324679c60e7142304cd18a324bd02b18e3245789f0d12fceb)
cert_30_14)

set_option maxHeartbeats 8000000 in
private theorem cert_30_16 : ClosedState 29 238 (0x100000000000000000000020000000, 0x10000000000000000000000417e00017e0000e000000000000000) :=
(br 64
(k 7 20 0xc917a33c0225b8c50ca2143a86b10e2647381590618a184508951ce2649309311a1d45e8a112a4783988311e2644688916e2747384195e4f82bc4e8b926c508491661ac6099e38ccd05b8c912a194cd18230c3c8bf2ec2f417a308c32bc4885793e3246889d142728508c91a22f42bc5e8ae11c618c108f314eb)
cert_30_15)

set_option maxHeartbeats 8000000 in
private theorem cert_30_17 : ClosedState 29 238 (0x100000000000000000000020000000, 0x10000000000000000000000417e00007e0000e000000000000000) :=
(br 88
(k 6 14 0x22c2bc39893264618bf10a31433c5b89b1262f4718c50c91362e48317e7284d863996214648c318a2fceb0eb27c0ea3089f13a0f46285310a738628c717e30cc1)
cert_30_16)

set_option maxHeartbeats 8000000 in
private theorem cert_30_18 : ClosedState 29 238 (0x100000000000000000000020000000, 0x10000000000000000000000417e00007e00006000000000000000) :=
(br 63
(k 7 16 0x2d43788317e314c70728cd274638be1a205a4f8498d12dc5f89b18e314b30a116617c4786f1a22345f8c733c234408b117a314579821823144d8cf17a32c689c616e3045f8c50cd1dc2c44713e2d45e85f8b115e479ce182264718c72ec194638b718a758c9)
cert_30_17)

set_option maxHeartbeats 8000000 in
private theorem cert_30_19 : ClosedState 29 238 (0x100000000000000000000020000000, 0x10000000000000000000000417e00007e00002000000000000000) :=
(br 62
(k 6 17 0x32c508c913a33c688bb05f204e50cf1ca20c498bb1ce2746298219633cb90cf2c41ce2e43a89920c2f87711a22c358bb18616e5a88f0c3394c70cf1a2214608c311e2745a8c718a324eb)
cert_30_18)

set_option maxHeartbeats 8000000 in
private theorem cert_30_20 : ClosedState 29 238 (0x100000000000000000000020000000, 0x10000000000000000000000417e00007e00000000000000000000) :=
(br 61
(k 7 20 0x19a23c162728990fa154468770ea2545e99e38c6282546799a3944e8910cd22c608d110e16a4f89918a598b906799a7381bce519e3446697e19a1225a87d17217e5885892a17e1fc5a93e15e32c9931c31c608a116226cc306516a30c588c712a314eb)
cert_30_19)

set_option maxHeartbeats 8000000 in
private theorem cert_30_21 : ClosedState 29 238 (0x100000000000000000000020000000, 0x10000000000000000000000417e00007c00000000000000000000) :=
(br 81
(k 6 16 0x6489b1661ca5b8950e52f4628478610be1f45e9722fc12a678b917e758758bf27c5d85d8b317e2744d8b939c15e6496a18231c4a88f17e2d4588bd18a3acc30c517638ccd)
cert_30_20)

set_option maxHeartbeats 8000000 in
private theorem cert_30_22 : ClosedState 29 238 (0x100000000000000000000020000000, 0x10000000000000000000000417a00007c00000000000000000000) :=
(br 106
(k 7 20 0x2543ac7293613630c7188d2142ec7d18a18a2ec8b0cd13e20c9d11217a1fc458cf1ce3348f1a219215e478891a25a8728cd18a33c910950cd0de324628e32bc739660cf3949307399a394628bd2e4394bf0bb12613a4787d13e3145f98e0c518e758e719e2fcb1)
cert_30_21)

set_option maxHeartbeats 8000000 in
private theorem cert_30_23 : ClosedState 29 238 (0x100000000000000000000020000000, 0x10000000000000000000000417a00003c00000000000000000000) :=
(br 86
(k 7 18 0x19e1921f46789112a638e519a0cd034991a2192264458911a2394668599ce5086285983b99e264688e33346a9360cf3046287910a3446a8e530c314688e319e19a394a111a274638729864f8648d113a26c669d610a304668e51d639c7197218a2144e8531d63346197e15e3446686f126394678b31c62fcbb)
cert_30_22)

set_option maxHeartbeats 8000000 in
private theorem cert_30_24 : ClosedState 29 238 (0x80200000000000000000020000000, 0x10000000000000000000000560800000000000000000000000000) :=
(br 93
(k 5 18 0x6683545e86716e2d45592a27c6593229c29c5e95236c678658df2cc1dc5a8cb14e36c5497225c2e4c1)
(k 8 25 0x2e46487919a33c2f46a8c919e518cb15a19a538678db24c638618a71b63246387d17a5484089915231cab05e8c92dc6f812e3ac7f2f4639462ac0952f47f192408cd19e06d33c6695a2a4539421d618e30c5e992264548d512629ca506d1be29c678ad18e5986783d0a11462ac4c8810ce2a86d0f22a41aa678c229c528cd0ab1b64991a1d6324538d515224c6691614228c2e45e9b63ac358791560ae194408a5146418ad0b714a334538ad0ba4a8669161723ac5e8ab0ce36ca9037cdb1023a8b71162a4508ad1d659853996448638cd1322f4408b91aa1aa538c93042f44988113226c538cf1be182528ab1462cc648db27c37c07e1b4db1461fc2f8df2e4558a515a3344f8c118632c850b30f231c418951921ac32cab09510a458608cb29c2cc6591e18231c558c929436c933441a2478891aa33c598a30d129c3549b1be57817c3c8a91964486692627c638cf19236cb5))

set_option maxHeartbeats 8000000 in
private theorem cert_30_25 : ClosedState 29 238 (0x80200000000000000000020000000, 0x10000000000000000000000520800000000000000000000000000) :=
(br 114
(k 0 0 0x0)
cert_30_24)

set_option maxHeartbeats 8000000 in
private theorem cert_30_26 : ClosedState 29 238 (0x80000000000000000000020000000, 0x10000000000000000000000526f0000ff0001e000000000000000) :=
(br 112
(k 6 17 0x1122542b8b71721be4985a88923c6085a92e23437c990608de2d49d0b311a2f45f8b513a2185d9621722f4468bf11e264598b509925c870870da2d4468991be2fc6590a12e2644688512a37c83)
(k 8 24 0x758c725419a304cb19e31c5e8c916a3ac1ac6789937c6293e30c1762c4618ee19627c648c712a3c92e13a0c32546589919e4b82eccb0e62d4638c919e4f91a0c52c46082c4cb18a3989f0629622d45e99219e27c4b87916a299161122c44c82c4cb1be30c5b89d25439460972099162658c9314930c10468952c4628c919e3945a9960cd18e588b930c2d44c9d61725e91e0b118633ccd1be394478970cd22c5a86f8b71322d4629d616a648c70b72f49b0b917a33c648c718a16e324c12fc0ea2c44684593e658bd0bd19226c9905c996304670b511a1b44c8cd1864782c44e8be3343a88b1266f8588c517a17c388b519231c2649713e23ceb08d1925f90e0eb17c16e648df22c1be5c8eb17a5d8728eb17637c970659723ac6287517e4e8c72cc18e5f88d19a16627c990b91ca588cb21417a2e46096e18a2f48f17e16e274469ca2cc6784c8cd37c83))

set_option maxHeartbeats 8000000 in
private theorem cert_30_27 : ClosedState 29 238 (0x80000000000000000000020000000, 0x10000000000000000000000526f0000ff0000e000000000000000) :=
(br 64
(k 5 12 0x5f8c904e89f3846489b3945985b9d61d6668cf0254b110626c4e9862dc728cd1c22ccdf)
cert_30_26)

set_option maxHeartbeats 8000000 in
private theorem cert_30_28 : ClosedState 29 238 (0x80000000000000000000020000000, 0x10000000000000000000000526f0000ff00006000000000000000) :=
(br 63
(k 6 18 0x3a9722745a99622c728c718a09f13a264cb3041626584e98231c264df18a23833472996478bd1021825f8658691062642c44a97225c5e8bf16e31c5d9d613a3945d8b518a17632c8517e708c9)
cert_30_27)

set_option maxHeartbeats 8000000 in
private theorem cert_30_29 : ClosedState 29 238 (0x80000000000000000000020000000, 0x10000000000000000000000526f0000ff00002000000000000000) :=
(br 62
(k 5 10 0xdf18e1963f8850df25c728b51920bb314c102f9622f4608b51921364085e8c9254eb)
cert_30_28)

set_option maxHeartbeats 8000000 in
private theorem cert_30_30 : ClosedState 29 238 (0x80000000000000000000020000000, 0x10000000000000000000000526f00007f00002000000000000000) :=
(br 87
(k 5 7 0xb51c26f85896e3043245a8c726c3ac6488d12a274bf)
cert_30_29)

set_option maxHeartbeats 8000000 in
private theorem cert_30_31 : ClosedState 29 238 (0x80000000000000000000020000000, 0x10000000000000000000000526f00007f00000000000000000000) :=
(br 61
(k 6 18 0x32c5f16e2f46786f92e2743946f91630c39437cb910216a324e11161b8af10a1923f8990b93346385f8b919230cc10cf17217a3f8c7192314eb)
cert_30_30)

set_option maxHeartbeats 8000000 in
private theorem cert_30_32 : ClosedState 29 238 (0x80000000000000000000020000000, 0x10000000000000000000000526f00003f00000000000000000000) :=
(br 86
(k 7 16 0x32c418eb1c21d64a8708751be1e45892e2bc20c628970c53247088122c324348b912a2bc448e51c233c8f0cf2fc394196589d62245c91a0e5034608c50e522c6f8af11a2fc930cb12a1fc648b715e3ac990729c2324b30c31be214758b70c931c18e6495e2cc9b)
cert_30_31)

set_option maxHeartbeats 8000000 in
private theorem cert_30_33 : ClosedState 29 238 (0x80000000000000000000020000000, 0x10000000000000000000000526f00003e00000000000000000000) :=
(br 80
(k 6 16 0x1be638b70254b118a6f8b7172618e519233c0c3324c70ae274408eb1be2dc7295a3045a86f9c21ca3ac6389b1925f86f8cf15a324b3)
cert_30_32)

set_option maxHeartbeats 8000000 in
private theorem cert_30_34 : ClosedState 29 238 (0x80000000000000000000020000000, 0x10000000000000000000000526f00001e00000000000000000000) :=
(br 85
(k 6 12 0xc519e30c5f88916631c33c5a9c232c32c3c89313e3845d9320df19a25cad05b2544989903c8c3334728bd26c658bb2c41d6568df0cf0fe3946299a2dca1)
cert_30_33)

set_option maxHeartbeats 8000000 in
private theorem cert_30_35 : ClosedState 29 238 (0x80000000000000000000020000000, 0x10000000000000000000000526f00001c00000000000000000000) :=
(br 81
(k 7 18 0x334648890bd16a6789313a17a5d86493e16e468394c92cc37c758648fe24c5d8811825f85a8b90b52cc5d84c99a65833c6189d2845f8b31262145d8cb31c2846595619232c2b8ab1021ec5f89d1662144d8cd1be3ac5c95a0e50e231cc91d6304af05087311e2345c9ca2cc3049d0bb214e1)
cert_30_34)

set_option maxHeartbeats 8000000 in
private theorem cert_30_36 : ClosedState 29 238 (0x80000000000000000000020000000, 0x10000000000000000000000526f00000c00000000000000000000) :=
(br 84
(k 7 16 0x6688f0ad1862fc7288f32c32c669160cb11a2f4e519a518658e11023ac438992cc32c608a117e3acc90238531d44c88b16a146708438b930c384df0df11e599260a312a1cc750fe30c498b316a3847598e186334638234e5112264388e132c31c932ac22c3884791230c498ab1921924a8bd1c23944196218232c3e8659661824c8a30c22ac618df17a5d831c5f116254668c913e2c4af)
cert_30_35)

set_option maxHeartbeats 8000000 in
private theorem cert_30_37 : ClosedState 29 238 (0x80000000000000000000020000000, 0x10000000000000000000000526f00000800000000000000000000) :=
(br 82
(k 7 19 0xdf304358e10ca6585a8bf0fa20c4a926224618cf13211617c3a88916a6489b08b16a324448bb0f630c609d6196324708cf1362ac4c8eb126568568c10f22244c8b50f62144a89f16e2ac708df284192568c115232c5b8e10e124c6f8af2c43ac6186f95e3843acbb18e1be4c8ab3143045889b1d637c4c8e115e0eb22c2f8bf3149d)
cert_30_36)

set_option maxHeartbeats 8000000 in
private theorem cert_30_38 : ClosedState 29 238 (0x80000000000000000000020000000, 0x10000000000000000000000522f00000800000000000000000000) :=
(br 110
(k 7 18 0x608cb0a3324388c306399232c498ea26c558df13217e2cc618ab2f4324548bd2241ac608971322b43e8951523945e89b0a92acb10a316630c608bd1521ecb90449462ac5994216630c648890e219a588bd20c2145489316a37c598cd2042f4e1)
cert_30_37)

set_option maxHeartbeats 8000000 in
private theorem cert_30_39 : ClosedState 29 238 (0x200000000000000000000020000000, 0x10000000000000000000000586f0b029d80007000000000000000) :=
(br 85
(k 6 18 0x2244b9c620c46899172334478e119e6c83146713a4285c85d19e4d87190e07519e334d910a5f8df0df19a314bd)
(k 8 25 0x7512a28c6586b17e3843647188d0fe334970d912e5d81325b8bb1fc4085b8b122c468e318a2d44185892e26c2d4588cd18a5199e19a196678c50cf1622b4628679462ec9706796e5f8ae13219a118470e31ac7084e9761962dc518cd1c62d46299e12a2d46285919a1fc970cb0ee0882744088511626c2896e384588cf0a41644a8b11925f84e0bb19e2c47093a1762c4648ce09b1925b98a20c33ca30408e12dc5d8c91625f8c60c93144c86b1c222c364628b933c1962e4cf18a2b8364658cd0ac5904c8c50ac2f8e118c56838cb71622b4bf0fc0ce274364628ee33438ce11165b8b916209e3143299e2586584e8d63245886597e3142fc851bc2dc6286c89d3841c26c91619658818a3396e22c4b9c60b132c3888313628c7199e4385c86c8e111a2d4cf0cf3148f05a9960c5274851766f85f83891617e2a84b8470ee364648e31465c8e105a8bf33c870a313638cc50cf2ecbd))

set_option maxHeartbeats 8000000 in
private theorem cert_30_40 : ClosedState 29 238 (0x200000000000000000000020000000, 0x10000000000000000000000586f0b029d80003000000000000000) :=
(br 62
(k 5 12 0x659be2ac5e8718b90ca364448519622747088f1362accf)
cert_30_39)

set_option maxHeartbeats 8000000 in
private theorem cert_30_41 : ClosedState 29 238 (0x200000000000000000000020000000, 0x10000000000000000000000586f0b029d80001000000000000000) :=
(br 61
(k 6 17 0x8319a384558c533c19e338288c51c23188d0c516a334270b5192234668cf25cb709d1362dc718cf1062acdf0b118a47838c368530de1c4668c916e4a89711e26c518851562b4bf)
cert_30_40)

set_option maxHeartbeats 8000000 in
private theorem cert_30_42 : ClosedState 29 238 (0x200000000000000000000020000000, 0x10000000000000000000000586f0b029d00001000000000000000) :=
(br 79
(k 5 13 0x5d8cf0de2fc4d8cd0cd2dc7088d0e1162334ad32c4285c82447f0c225c648bb16233c4d8e132cbd)
cert_30_41)

set_option maxHeartbeats 8000000 in
private theorem cert_30_43 : ClosedState 29 238 (0x200000000000000000000020000000, 0x10000000000000000000000586f0b029c00001000000000000000) :=
(br 80
(k 6 12 0xe332c2c4469466782c4cf31456833ccb15a28c388810e31c25e97e0bf19c4589d10e3145e9560d917228ccf18a5b8478991c22ac5b9be15a2dc5f8731be2249f)
cert_30_42)

set_option maxHeartbeats 8000000 in
private theorem cert_30_44 : ClosedState 29 238 (0x200000000000000000000020000000, 0x10000000000000000000000586f0b021c00001000000000000000) :=
(br 87
(k 5 10 0x264cb2c46286589528c2acbf0bf20c314409920e337c4f8991925e8d9)
cert_30_43)

set_option maxHeartbeats 8000000 in
private theorem cert_30_45 : ClosedState 29 238 (0x200000000000000000000020000000, 0x10000000000000000000000586f0a021c00001000000000000000) :=
(br 96
(k 6 14 0x478658b911a518334cf1c25f87190e20c568c90cb2c42b4718b71922fcaf0550ea214578b71624f85789f1c25e8df)
cert_30_44)

set_option maxHeartbeats 8000000 in
private theorem cert_30_46 : ClosedState 29 238 (0x200000000000000000000020000000, 0x10000000000000000000000586f08021c00001000000000000000) :=
(br 97
(k 6 17 0xb10fa2345687515e16a718cd16e16a19e1649d06237c7193e0e327c5f8b10cb19a458ae1dc28c6f8c115a19e5890215e33c6f88f19a628518ad18a55832c5b8b51024e88d0cb334629b215e364bb)
cert_30_45)

set_option maxHeartbeats 8000000 in
private theorem cert_30_47 : ClosedState 29 238 (0x200000000000000000000020000000, 0x10000000000000000000000586f08021400001000000000000000) :=
(br 83
(k 7 24 0x32cb51c208a2743589904e1d42d88f176194b70658e11764e88b1c6438c30cd1c630c5188317e2647b0718bb2dcab0cf2e438c5a8ab26c2346688517e588364b716233cc517a196214628bd3043045b8e111e32c718ab27c2c45f8b715620c4c8b937c2f4708c318a18a6088913a364af)
cert_30_46)

set_option maxHeartbeats 8000000 in
private theorem cert_30_48 : ClosedState 29 238 (0x200000000000000000000020000000, 0x10000000000000000000000586f08021400000000000000000000) :=
(br 60
(k 7 16 0x1865795a3844f8618659b22247199a1c22643348b1963648714e1c6234324711722ac578d918a5e85697e18a38c314a71722fc6498217a1dc5789d13e38c2647188a1c62f48512a2ac2c4bf09f12a2ac6291226c538628c9204df)
cert_30_47)

set_option maxHeartbeats 8000000 in
private theorem cert_30_49 : ClosedState 29 238 (0x200000000000000000000020000000, 0x10000000000000000000000586f08001400000000000000000000) :=
(br 89
(k 6 13 0x5e8e3182628bf06c99a38c708cb17e5b89d1be06c98a274b71be5585e87d15e26c5a8a715637c7193e19a1ac578a71c637c3e89918a1c24198618228c4c8df15e274558b70b7364a1)
cert_30_48)

set_option maxHeartbeats 8000000 in
private theorem cert_30_50 : ClosedState 29 238 (0x200000000000000000000020000000, 0x10000000000000000000000586f08001000000000000000000000) :=
(br 82
(k 6 17 0xdf03a22c4d8a711e3647198a0a313638cc52dc608b517e1c615e648951763045f95a0d92dc718b317e508258bb1c229c4c99e16e28c598d91762b4c3)
cert_30_49)

set_option maxHeartbeats 8000000 in
private theorem cert_30_51 : ClosedState 29 238 (0x200000000000000000000020000000, 0x10000000000000000000000582f08001000000000000000000000) :=
(br 110
(k 7 21 0x1225e8c311e1dccb12e3140925e8d92bc6f8658970ca1545a8b91be3348b16e0bd32c3189711e334608a516e5f8ad06308628c5f88d16a384668d9254186538c52cc17a2c4a315a3146f8d920c30c538bd17e22430cb11b24085e8c516e2cc618bf15a5586288115a3045c8b71664d838881112244708df14219637cb116a2b49f)
cert_30_50)

set_option maxHeartbeats 8000000 in
private theorem cert_30_52 : ClosedState 29 238 (0x200000000000000000000020000000, 0x10000000000000000000000582f00001000000000000000000000) :=
(br 99
(k 7 22 0x69284558a519c458678c5254264ad0c52e46485e8719be32c528b9192278678a516e3246b0b51723249f0c923c33c7195e1925f85c94e13223c5f8c519233cb10df196324b30b315a374c30c514a2b4558bf16e30c678dd1925d8e1)
cert_30_51)

set_option maxHeartbeats 8000000 in
private theorem cert_30_53 : ClosedState 29 238 (0x40000000000000000000020000000, 0x1000000000000000000000079150000de0001c000000000000000) :=
(br 65
(k 6 13 0xe311a2845d8b118a6084f8b10cf1ba498a12dc2343d8c5156374db06498633c6e8db08a22cb30c113e1ba4991e1826b86e8cf18a2ec4d8b31ae36cdf)
(k 8 22 0x19e658770be2f4478b912a11e31c4a84792e3345c8e319e5984a87511631c6785a9962ecb7010e25cb532cc916e1923d87716633c7193a1c60cd17e5b97217a30cc10cb1e4679360e3122658b717219416a6591233cab05c8c53042d46396e38c5593e19622c678e335c32c6287b0bd17e1cc6287926c18e33ccb22c5a86093e1c66b8314cb2ac5c82c8b918a5b9421423145e88912235c2f4628b71722cc618e326c16e5089d1862ec5591a6d82cc4d9821422e4b71c66e8324658cf18a488648e31724e89b12a35c374648c51722f4790e31562544f8dd19e4485c8ab16e508db37c1862f4b70d713e2fc378c5304304468911ae7186e8bd18a6f86e8e32243146f8d736c36c4d88d17e2dca11964282fc718c91ae33cc10bf0de25c508bb2dc36c628c937cb1))

set_option maxHeartbeats 8000000 in
private theorem cert_30_54 : ClosedState 29 238 (0x40000000000000000000020000000, 0x10000000000000000000000791500005e0001c000000000000000) :=
(br 87
(k 6 15 0x5b85911e31c678d71222cc658c51861be6489f0df1962cc4a8c30df196718dd19e1be4f8cd224224558b10ee26c4686597e36c7187196a35ca1)
cert_30_53)

set_option maxHeartbeats 8000000 in
private theorem cert_30_55 : ClosedState 29 238 (0x40000000000000000000020000000, 0x10000000000000000000000791500005e0000c000000000000000) :=
(br 64
(k 6 12 0xdd1365d97a28416e2ec6b972428649be182324c30b71862fcaf0df0cd1724d8bb15e30c5e88d1ba35cdb0c111a27c6d85596e2bce3)
cert_30_54)

set_option maxHeartbeats 8000000 in
private theorem cert_30_56 : ClosedState 29 238 (0x40000000000000000000020000000, 0x10000000000000000000000791500001e0000c000000000000000) :=
(br 86
(k 6 12 0x1ae2c47185996e23c38cc50e317230c8b0c117633c618af0c336c8d0ab11a1e44b8611ae33c45838c0d2dccb09f0c2204458df18233c6e8b11ae334a1)
cert_30_55)

set_option maxHeartbeats 8000000 in
private theorem cert_30_57 : ClosedState 29 238 (0x40000000000000000000020000000, 0x10000000000000000000000791500001e00004000000000000000) :=
(br 63
(k 6 15 0x2c42dcdb1ae2cc4d8678bf18a1ba2f49b3041363346b8ab24c448db0e62cc5b88b32c17a628b31b631c4d85b95632c5f85a8bd2bc6b9c60b92f44089515a26c4f8b71ba314678b11b66f8c9)
cert_30_56)

set_option maxHeartbeats 8000000 in
private theorem cert_30_58 : ClosedState 29 238 (0x40000000000000000000020000000, 0x10000000000000000000000791500001e00000000000000000000) :=
(br 62
(k 7 18 0xb712236ce3071922658bb0c32242e4750651362545d8c32344085b9421562d43b8274c51726f87b1c61c6388a111a0ab32cb33243141923f8550e63146d99630c4297a10a20c498cb142186284c91be608284e317a234c702d4c90e62dc599962b46d88118626ccf0db1962e4d70c116e31c4988d0c92cc24c6397235cdd)
cert_30_57)

set_option maxHeartbeats 8000000 in
private theorem cert_30_59 : ClosedState 29 238 (0x40000000000000000000020000000, 0x10000000000000000000000791500001c00000000000000000000) :=
(br 81
(k 7 17 0x2fc5c8ad1ae1f446826c63972314c30cf14235c8b0b11b617e5088d2dc36c718c51124f8508b91b630c6b9821562144f8df19e36c719ba1423747182fc930bf2848b11a6486786b8e32843e8951022245f8c518611a314c92bc2e45b89d1825982fc428792e4608e316236c6e85c8fa1822c46e92e0b93145888b1be324a10c91824f97a0b20b42189b17a1824687d15e31c6b8628e318e568508cf22ccb)
cert_30_58)

set_option maxHeartbeats 8000000 in
private theorem cert_30_60 : ClosedState 29 238 (0x40000000000000000000020000000, 0x10000000000000000000000791500000c00000000000000000000) :=
(br 84
(k 8 20 0x33cc10c91862544d8a113e6f8374df19e21c3e85e9362cca304f1162cc3c8cd11a2f44786191219a2343e8892ac2245987d17a2aca332c1963485d0ea2046f8518df15e508ab0ab15e30c8d13e6d832cc30ba2f46085e8630e21ec4087713e2bca110637427cc90c12344a9c619623c678a11062045c8dd1c627cad0a11721bc418810b32fc2044986f0ee1fc6d8871065589f061996648e327417a658bf10e2e4718dd0bf1ba6789f14236cb50559be304678a313614c4589310e588d7)
cert_30_59)

set_option maxHeartbeats 8000000 in
private theorem cert_30_61 : ClosedState 29 238 (0x40000000000000000000020000000, 0x10000000000000000000000791500000800000000000000000000) :=
(br 82
(k 7 22 0x3244588d13631c6b9561c45e82bc5a88911a21ca90d62046b99e1be5d833c458b5146274468bd12e26ccb0fa31c408d730c35c598df1764f832cc30ea2fc4f98218237cdb0bd17e36cdd0e318225c458cb067982224c31ba56837caf10a35c4d8db2c435c304639c62bc5f8b511220c678dd1160df32cc9162196324ab0df36ca1)
cert_30_60)

set_option maxHeartbeats 8000000 in
private theorem cert_30_62 : ClosedState 29 238 (0x40000000000000000000020000000, 0x10000000000000000000000791500000000000000000000000000) :=
(br 83
(k 7 20 0x2fc6b85f9c6334589423744d86f87d112374ab0cb36c32c6b8df1b6568668bf1b65b8718a9182598718d72743045b89b17e37c6e9761c636c6b93e1c62cc488db1626385b8c10e326c38cbf15a1b65285b8c127c1965493a182408ab18e35cc306d9062844f8bd15632c6198a19617a6088318e2ec3e8bf0d717e6186d8c33145989d0c32dca3)
cert_30_61)

set_option maxHeartbeats 8000000 in
private theorem cert_30_63 : ClosedState 29 238 (0x20000000000000000000020000000, 0x100000000000000000000007c8a00000800000000000000000000) :=
(br 99
(k 7 21 0x172648cb1a21922dc6d8d618219c6d8d117230c8703397a344648cf27c628528c112233c648850f62dc5c95a08704313c5c8c53044289f19e36c1925095a4182dcc90de2742e84f1521ac6c8ad0a1294172608fa2d48d08317a3444e8b51b236caf08d16a33c618b912e314b304e9722f46c8c92ec142314c113e2f4658bb1b23246d97e0c532c2d4c10ce32432cad0c120c2f46297e0ad3046895e458608328ad1166481c464936508af17e518e1)
(k 8 19 0xc92dc678a10d526c3c8751963142dc508bd1161d4628b921c2f46785b8cf25c6d8d528c548629620c320c5b88714633c6d836cb5284588cb2bc1c221c6795e2e46495a1b61d4628ad2cc0de3849319622c5786792e1b65a89d0db1d433c648db284274b90db2ccbf032c588ce1e432c8b1266e89d1c23546d82745e8ad3243245e94621c3043787f20c6d84e92e2c4b705b95a1c43f8350ee3744b89d0de1d45a8c52fc3845a85f92e284548d12ccd906c89b1621cc6596e2e41b4970c11b2578314c11b21944a97e27c5a8c30bf36c3545a8db1322e44f966374bb))

set_option maxHeartbeats 8000000 in
private theorem cert_30_64 : ClosedState 29 238 (0x20000000000000000000020000000, 0x100000000000000000000007c8a00000000000000000000000000) :=
(br 83
(k 6 16 0x18e1825d87512a2b415a4289310e5c86394227c5b8618cf2fc588ab1c23740b132cdd16e2d44e8a518231c508b31c26c822cd918233c6387093a2c43846e96e354a3)
cert_30_63)

set_option maxHeartbeats 8000000 in
private theorem cert_30_65 : ClosedState 29 238 (0x20000000000000000000020000000, 0x100000000000000000000007c8800000000000000000000000000) :=
(br 105
(k 8 20 0x2e49110614a628cf0a518a33c9306e9aa1ec950950f23145d85d16a31c990bf1063844a8c913250853893132324638dd19e4d85d8a71ba33cab0649962dc4686592633c9f0cb18e27ca909516a314609a21ba3445a84d18e2cc4f8cf142364708bf2bc1962844894a1a2578951322ec548d92c41066a8cb1222c46789f17e12a3d8c918e3448b06e92e294538b50bb1ba5b87d15e2c4679120cf1562c46489f3146e8508931925a8b70a52fc2d4529c22cc24c9514e0a1374af1aa518598b918229c5a8b70da1744a8b10c51321e4508810fe2ac548a727c3545a95e32c85)
cert_30_64)

set_option maxHeartbeats 8000000 in
private theorem cert_30_66 : ClosedState 29 238 (0x20000000000000000000020000000, 0x100000000000000000000007c8000000000000000000000000000) :=
(br 107
(k 6 18 0x146498384b71462ac8519209d0ce214698992dc2444a8b31422c443946384d906996e28c4e8bf1862e4bb0a11863445889f0da1f45294e16e28c618a71a22ac3889726c6d8708c931c1a65b8d92bc6783145c98e568d5)
cert_30_65)

set_option maxHeartbeats 8000000 in
private theorem cert_30_67 : ClosedState 29 238 (0x20000000000000000000020000000, 0x100000000000000000000007c0000000000000000000000000000) :=
(br 111
(k 8 24 0x2c4548cf0ea20c5682a8a119e19e688a91363648712612a29c658a31522b46793e0af374a513219e2544e8a51b25b8569ae35415626c3b87d1ba6a8cb1ae2dc5098615a364b30a710e2844e8671ba196488951aa0564f88315a5c8588cb14a28c4a8b70ea15e448b905c8c32ac5b8af1462543990633c2cc519425e86b8c30bd1224186f16e224658ad1ba5d86b8d916e33c528bd10663821c528d72f44c8598d3132358ad0ad2e41aa5c8bd1ba5d8418d912e638488811ae114528d917a5b85699e3f8688dd0c3254528990c31d4678a318e3545d96a13a1cc578c31961c417a5c8ca25c1465e8ad25421c618ea2cc5a8bb0ab16e528c71a635cbf)
cert_30_66)

set_option maxHeartbeats 8000000 in
private theorem cert_30_68 : ClosedState 29 238 (0x10000000000000000000020000000, 0x100000000000000000000007e47014e8480000000000000000000) :=
(br 63
(k 7 17 0xad17637c428ab19615236c6c8bb1be4b84988517632c13a6688b1142c45d8b91d4470ad1722fc588bb10a2746783c89d0d936c7509d17c570cf1b628c6688513a23c558ce0bf204588ab10a1cc4e8658df0f6234448b133c8705590e2c45c8db0fa2144e94e31418a32cd91be6b8c9)
(k 8 21 0x33c6f8b11b6074328890be192194498a31b62c40df1d49d11616c5899e2346690e11e2546d85d8ab15a658c31dc2e4568c919a19e3346593a1be28c3b8498a311a3a88510c3287909c1b2678df1b628c5886590a15a2e4650ea1b86f9421960cb2ac5d8c91466f86f8bb33c3a8ae1762ac5088312a22c2ec419be19e4788519c1764e8a112218632c8511a1b25886f92a1be254588e615a458db35c156364468df1ae5686b88910a5c83c9460cd2ac498a315c2e4408851326186c8cd1965d92e1be0f236c6b9722c46186584e8c32b4478659422241e4b11526686f8cd28c1866b8cd2eca70cf1b619a548224bb1b65589301e48537cb10df1122ec334ab10233ca714219a5197e06b8db1964e88136466821c6d8a10f224c9d1721ec408a325c2e48917e33cc5))

set_option maxHeartbeats 8000000 in
private theorem cert_30_69 : ClosedState 29 238 (0x10000000000000000000020000000, 0x100000000000000000000007e47014e0480000000000000000000) :=
(br 87
(k 5 14 0x1b6568cb1862fc588a70db12620c4488717e5499a08b2b4588ab142274659be35c62835cdb18a518d9)
cert_30_68)

set_option maxHeartbeats 8000000 in
private theorem cert_30_70 : ClosedState 29 238 (0x10000000000000000000020000000, 0x100000000000000000000007e47014a0480000000000000000000) :=
(br 90
(k 4 8 0x518df19a14637ca10d729c5786b8c318a5f8db)
cert_30_69)

set_option maxHeartbeats 8000000 in
private theorem cert_30_71 : ClosedState 29 238 (0x10000000000000000000020000000, 0x100000000000000000000007e4701420480000000000000000000) :=
(br 91
(k 5 12 0x678ab17228c448611221b45d8c505c8c937c669160cb3346f86f9b635caf)
cert_30_70)

set_option maxHeartbeats 8000000 in
private theorem cert_30_72 : ClosedState 29 238 (0x10000000000000000000020000000, 0x100000000000000000000007e4701420400000000000000000000) :=
(br 79
(k 4 9 0x35c4a8ad0ad2bc588a112e2dcdf)
cert_30_71)

set_option maxHeartbeats 8000000 in
private theorem cert_30_73 : ClosedState 29 238 (0x10000000000000000000020000000, 0x100000000000000000000007e4700420400000000000000000000) :=
(br 96
(k 7 22 0xc31720a32fc6789d1ae2645c8831b232cc507711a2645c8d713a30c6c8cb2141625f8931863a85d87f10624c5c87518c1cc4489d0c61ec5c8c319433c428cd18a116358830ea2445f8ad1464b8568b908a24c428d72a4648678658bb15e20c2598a23c32c6482d0de2c4ad07530c9f0cd17e28c4c8650ea25c5c87d13e5b8628c313e2443287d16e5a8df)
cert_30_72)

set_option maxHeartbeats 8000000 in
private theorem cert_30_74 : ClosedState 29 238 (0x10000000000000000000020000000, 0x100000000000000000000007e4500420400000000000000000000) :=
(br 105
(k 6 15 0x4982dccf284428951961b635c6791e1be538334618bb102568851523046589511a448568c11262146d86795232c971b20f6304b5)
cert_30_73)

set_option maxHeartbeats 8000000 in
private theorem cert_30_75 : ClosedState 29 238 (0x10000000000000000000020000000, 0x100000000000000000000007e4500400400000000000000000000) :=
(br 89
(k 7 15 0x678bf0c11b2498db0d921c3046c8d316a36caf0b915a33cdf028cc5304698db0d32b4478cf1be4f837cb515a19c6489519e5086f8d91762d4698cf12a1be4f8a311253833cd915a2fcc30678612b44a8c52dc2e42c89f10e36c648cb17e2dcab)
cert_30_74)

set_option maxHeartbeats 8000000 in
private theorem cert_30_76 : ClosedState 29 238 (0x10000000000000000000020000000, 0x100000000000000000000007e4500000400000000000000000000) :=
(br 94
(k 7 21 0x1d4428cb06992e304388bb15e5b8b50b330c37c668bb2ac5487d05b9a6334db0cb1be1d42cc9711e17c3592a2c46c8658df0cd2dc3e8db1625386f8cb1121be1ec970ce1a65b8618bf1b6538b128417e2cc4887b12a4b8609161a63046715e2a4508731562c45393e019c8b12e2a4bf37c6c88f10636c5b8c91865c8c5)
cert_30_75)

set_option maxHeartbeats 8000000 in
private theorem cert_30_77 : ClosedState 29 238 (0x10000000000000000000020000000, 0x100000000000000000000007e4500000000000000000000000000) :=
(br 82
(k 7 18 0x13a1e44a8d715e2d46d81b65789d37ccf06789516a2ec6b9be4f8679421be3645d8890af2b43d82ecdf27c6d8b529c15a6c98a0af37cb70df1b227cbd020c6509327c2298a2343d86795a2a43e8b717a2d46c8df3043246786b14e2bc5b8930b725433c5d146364d30ad1421cc4a8d91be2146d8c513a2a4b1)
cert_30_76)

set_option maxHeartbeats 8000000 in
private theorem cert_30_78 : ClosedState 29 238 (0x10000000000000000000020000000, 0x100000000000000000000007e4400000000000000000000000000) :=
(br 104
(k 7 20 0x19a20c6d8cb18624c468bd0df2fc698508af19e6b8152558bf0fe20c4589313e35cdf1a608b37c658cd224950d316235c4085897a30c6590a2946283349d0cb17a2ec6291233c6b84789f15e35c3f9562948716a2cc17a15c568cb152274678b537cb9)
cert_30_77)

set_option maxHeartbeats 8000000 in
private theorem cert_30_79 : ClosedState 29 238 (0x10000000000000000000020000000, 0x100000000000000000000007e4000000000000000000000000000) :=
(br 106
(k 8 25 0x12e33c4188117e31421c6287b10634c468c117e598d11be0628ea4b97a1be4f8364b313a1ac698cb24c24c5e8c529c0821643187b13a24c538832cc3f89f1a237c5e8c12a43644989d18a58815a249662c4628c1294254568590ea30c6089311e2fc538b12e429c528c51823446f8b913e4c830c5e8b929c628618b91822046297e3446590a1a22fc618d919a34c5c96a08313e6f84e99a2b422c6697e32cab0b118a33cd70b117a17c4b8871862d45c89f18a35cb7)
cert_30_78)

set_option maxHeartbeats 8000000 in
private theorem cert_30_80 : ClosedState 29 238 (0x8000000000000000000020000000, 0x100000000000000000000007f2a00aacc00000000000000000000) :=
(br 77
(k 6 16 0x1ba334b119230c3289332c2acd106696230c6493e33c6a8408d5314354c704b122324678a910625c638cd1aa518688c713a354b5)
(k 8 20 0xcf19a458670388dd0dd2644a98632c324912c44986a8630da2043f8cd19e264334438833446384a89709521c3e8cf18e30ccb0618b919c458c7106204679ba19a499560c90cd192588d1112374cb13236432c5e87530c30c9309117a1946384b0ea1626e9565083146c9922ac618c712e1f467832c8b0f26e8cd0dd20c244648439ba3344b962354a30a106e8c92c4cb04a9a231cab106354314c305c9966789305887f19e6589328c9f05e99630c6e87510617a30c254cb0dd102648f2548678508a917a618d10618f24982245497a33c6a8751863744c95631c2ac9f0c5156374689060bd1e4a32d40d132467996214508671b209217c3a8a11321926396a035972648831b21ec40875122518ab0618cb3246c88512a1d44f8ab12228cb10c53542e44a875106264558d52a49d))

set_option maxHeartbeats 8000000 in
private theorem cert_30_81 : ClosedState 29 238 (0x8000000000000000000020000000, 0x100000000000000000000007f2a00aac400000000000000000000) :=
(br 83
(k 6 17 0x668364dd19a2a4cb12e31cb11262f42e4cf0ab13224c4189119e6886e8750ee1ec508c71725a84188719a264549aa1a2196334b119e2a4428b50ca3549b0d91724e8658a90ca1f4678831721965089316a3549f)
cert_30_80)

set_option maxHeartbeats 8000000 in
private theorem cert_30_82 : ClosedState 29 238 (0x8000000000000000000020000000, 0x100000000000000000000007f2200aac400000000000000000000) :=
(br 107
(k 5 13 0xc92f4a10c72d44a8d11363546e8619560c730c6c93a1962843f89327c364a7)
cert_30_81)

set_option maxHeartbeats 8000000 in
private theorem cert_30_83 : ClosedState 29 238 (0x8000000000000000000020000000, 0x100000000000000000000007f2200aa8400000000000000000000) :=
(br 86
(k 6 14 0x6498e508853446c83a8cd106558931020b932466881156518629861263645c99e1b2214498a913e1d4a70c918624c4a86493e1a24c8911ba29cd7)
cert_30_82)

set_option maxHeartbeats 8000000 in
private theorem cert_30_84 : ClosedState 29 238 (0x8000000000000000000020000000, 0x100000000000000000000007f2200aa0400000000000000000000) :=
(br 87
(k 7 22 0xcb1aa23c5889b1ba1dc4c8a11862a45e8688dd22c1622f8559421a22549b19c3444b09b1a22746a86a95630c4986895233c9f0c51ba33c5a8991422044a8bd1aa518458bd20c2d44d8a3142274659ae0d73445194e1a222c5084714635c448dd14e568d9)
cert_30_83)

set_option maxHeartbeats 8000000 in
private theorem cert_30_85 : ClosedState 29 238 (0x8000000000000000000020000000, 0x100000000000000000000007f2200a80400000000000000000000) :=
(br 89
(k 6 16 0x1ae3346786189713a5c8650811561ac5c8d9264354a30dd19e19c6b9520cd2a46c93617a2ac4c8cb22409319a5e85d1122a43a9963645c8dd1465086b8cf24418a618d92b432c5789314229c9f)
cert_30_84)

set_option maxHeartbeats 8000000 in
private theorem cert_30_86 : ClosedState 29 238 (0x8000000000000000000020000000, 0x100000000000000000000007f2200a00400000000000000000000) :=
(br 91
(k 7 17 0xc91a235c35cab16a2545082f48b28c18e33cc92741a2284c91ae364af0cf13a3142842b4d112a244518ab1b2334811ae4d833c3587b1ae648b517a2ac7506e98a31c5c89530c37430c6688128c2f8951b23441b44a8cd14630c6c89d26cb1041893344678b11463646b94e0b918e274619922c4314618b912a518a70ea4f826c569b21865c8bd0c2224b3)
cert_30_85)

set_option maxHeartbeats 8000000 in
private theorem cert_30_87 : ClosedState 29 238 (0x8000000000000000000020000000, 0x100000000000000000000007f2200800400000000000000000000) :=
(br 93
(k 6 16 0x13e2dc539a235c598c719e26c314c308b2e42e4b11961162bc6885f1862e4658b719e31c3a99212a18c6b89913e29c6285c9665a8dd)
cert_30_86)

set_option maxHeartbeats 8000000 in
private theorem cert_30_88 : ClosedState 29 238 (0x8000000000000000000020000000, 0x100000000000000000000007f2200000400000000000000000000) :=
(br 95
(k 7 20 0x344b711e35c638d517a18a31c3449713a1b2488d51921b43649b2c4224344438952c40ce5e8cd1aa458c70cb1b24985893a0ea274b709d1aa618d72ac1564589d1121fc368c712a0fe224b90f25184e89510a3144489b1461a22f4ab1960c6328d92bc1aa688b91865a82e4bd1923445a89519a35ca90af1522e44286b1961d45a8d72ec22c5886d12a2a4638cd1222ec558d72b40d71c4488ab16e2b4d92cc2e4638bb15212a2a4b11b22b4a7)
cert_30_87)

set_option maxHeartbeats 8000000 in
private theorem cert_30_89 : ClosedState 29 238 (0x8000000000000000000020000000, 0x100000000000000000000007f2200000000000000000000000000) :=
(br 82
(k 7 16 0x12a33ccb18a3540ee6789b1aa31c548bb0f664822c638b51760ccc91aa29c5993e0c5324598d71262143249f12a29c6a9ba17a354598d7364568b704f86d17e658d915a15a25c6e9462dc5d96218a2ac35cd916626424cc906912a1cc5997a2d4a1)
cert_30_88)

set_option maxHeartbeats 8000000 in
private theorem cert_30 : ClosedState 29 238 (0x20000000, 0x10000000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
cert_30_0
(br 112
(k 8 26 0x251321b4c119a2844382ec668a13145b85091e578182668912bc5d8b70c11963445e89323c8504f87b1923a45985d95a608cd22c24c334568cf0d632c6d91219a5e8668e61662ec4989f1b633c8309f1e46892e0cb166608cd10e2845793a2ac2b4748a110e3444f8bf156314b10c10ee33ca91720ce1764b87710623c32cab0468ea20c3e89911e3345e8ab21c498c936423c5d88d1722ac6d8c317e5a83146d8bf156428cf1b218a36c5f8cd25c27c5596a2e4364870a132c1966c8cd1763044f8db1d4688c91fc25c598669161e44e8cf17227c5a8af1d236ca70c517229c6687b16236c314af0629824f8bf1862ac5b946182364508791d22243d83a4c127c548b70872b4588d11b65285b8b11926e8d7)
(br 108
cert_30_2
(br 104
(k 7 14 0xad1723745b8e91b616e27c8d0d71d22fc588b913a1825389918638ccd0569ae244578e719a26c658bf0992ac7198e19a354588c708f1d221c9b1222e4498ad1423246b95208b31c3349d106304468c917e3145389f156374bb)
(br 110
(k 6 17 0x28cc72e44b8af05c9163c89b10222428c6a9220489a62d44d946354a905e9462446a89b0b2608698930b235c598609521a64c8911aa38cad0569a633c358d7284748b10970af26c7486d12239cc9)
(br 107
(k 7 17 0x31c528bd0d31d22f43989d1664c8db19a0e937c669421b6314508e918e488508e920430c508748d3274658a31ce568cf05698e3346984e8bb2ac334bd0d32442b4970ab14a4d86993219a5389f142588328ab1a63146786991e1be3145a8ab27c2d4c30df2b4588e93242cc6689919230c6586196a2b46789f15636cb9)
(br 85
(k 7 21 0xcb1261d45a85f85e2bc528a116e2f44c83a8b130c2bc5093618636c830b513236c5393e3a4df0e30bd28c4686d932284284910cb18a588a50a5162748c334c0e239ccb10626c598bf186638718c311e2bc488a71d25d8c9)
cert_30_10)))))))
(br 116
(br 112
(k 7 20 0x398dd1064488f0bd1525587b13a3446a8e333424c5c8ad11a15c6289113a18a2c45d8b928c6185d89d17a4f8b30738bd2bc6196a077134368a30be27c168790fa2744684f96a3f8a5192374c11b60d13345b8ad14e2946a86a96216e4a85894636cd3)
(br 110
(k 8 27 0xfa23c6a8c53ac668668de1ca3ac358d519a3248b0eb12a334a90e519e5c8668a30b922c870cd17214e5493211a22c4c8cd18a2e46590a06697e33c458991921589320c2f44990236417a6c9ae1b23945f86f18a2bc2348514622c2fca90458fe2bc991ae558758429b2264588758a71aa5188b10233c649861b22a433cb916218a478c926c3246b8b9186568758bd13622c4c8c31b6132354628cb2bc588a31ae4f8518c317a29c29c8b12633422c9b0db1ae548e5172608678bd0f63346089b0af2a43acb114a2b43349f17235c6c94209e234678550f2264618611ca29c334628991ca2185789909e394370cd15e2642b09315e32c648fe0af314468e513230c8514a2ac214658c319a3ac8b0c90c2518d72cc1866c8b319a3ac2cc871ca29c334578c327c2cc7294a3545c8a91b65a8678e51022f43e8b10b119a2f4af1861ca29c448c3106334b50eb284558c914a35cb7)
(br 109
(k 7 18 0x35ceb0c713a35c648fe3545d85c8578873ac1aa2f8e32ec659320b90ea468638fe1ae27c5690a354658de2fc598d90438d73ac6c9360c71962c4bf0752f44a8478e317624c3e899136568a51ae5485c88510e32c6b8d917a294718529762cc6a89f142538758d914a2f45896e1561066c8c1136324c50bf1621222643c89b3544a88f11a3ac578b70c133c29ca113e2a4d3)
(br 108
(k 8 27 0x30c528e50bd1762b42f4b51725387b0a71863948b0e51964d8628bb24c1ca32c4894e2ecab13a0c31ca479661a616a538931ca32c7f1a22642345a8bd1aa2eccd0b50eb15c698d10e630c34c4d8eb16a30c5f19a16a4996e1aa204548d11563946188d0671666589914e16a394558a511230cb70b72e4870c31662542cc990811d65285c9261a62e49d0d314e489ae09335c728b72c41865387111224c5987718a1f45689d1622e45d98217a2ec628b70fe3945585593a14e268d528c1fc478a316224c4d8b90c31a25b8d30609ae2dca71ca2b4669421621ac208510e232c488c118a2e4618a70fe21c5d8b31461a62e42f8a70d62cc668ad2844c8b70d31865598e12631c6985b8fa3946a8ab09318e35c6a91e126394638d71322ac6a8fe0b719ccd1d61ae4e86b97a418e7)
(br 107
(k 8 30 0x2dc7d0de3046989b1323247380e65789b0f623cb11461bc648992541d6589422d43ac638cf2cc2c44d8cf2b42cc810eb13634c6387f1961bc3acb319e4f831cb113e39c568b319e2846492613624c5b8b116633cd10eb19624ca50c116a1ce4f87594a2b43449b196538758af1463245b89f10229c688a51ce558738a516633c5a98615e24c2c88119e344739aa0c331c34cd10b70a22946b0b714a3aca70d324c678689561a224cd522c31c498b10fe1e45b89513a2642846589319e458d51ce344870b10fe24c6185c8b113a304c70ee254688538c71861ac518952d43446a89d14a24c8b1964284d89f13230c2c8431021ac214a70991923f8931a239c5b8639a6418648c338c1fc3b8c319e2c4bd)
(br 105
(k 8 25 0x15a538d510a3144881dc2799e3149b06b0b624431ca31362bc5f8cd23c20c538c51fc1aa2a42688f33c629121723345f8c11aa14e26c328851aa244579521ce354c718a498354cf18a1266396207929c6788f1422a4738cd18619e589161722c4638498a723c23c639864a8304669262bc738c312a314b503c94e314668628fe22c588639262045c8831ce4c8588bf18a19e3144a92617e5188f0cf2a4a507392622c3e8c30bf23c588ad19a6886688911e344588a51d6658608bf0ca31c6189118a2bc314cb0c52643446796216251833c5897e1fc738c51965284989b18a2646196a4f87388b0af2245887398e1a24787388d18e2c45693e1aa5186294a55827cb519a33c5886392a12a3347397211a23c4a8cf2943446395614a334bf1863acb70739aa10c5785f19615a448b719a27c678354af1262e44f8cf0ea4086594a3442b46a97e0ee26c669825d8e5)
(br 84
(k 8 21 0x6a88d0cd2f44c86691638ccf14e23c29c478d50d663824cc717a394578cf32c354bb06f14e19e5e86510a39c638812fc3047288d19e2fc568831423542647198e618354c319a39c334bf34407932c578d5394498bd1722fc2fc9d1a22ec11a6586593211a1a8471aa6395619e29c4a8c31aa2b43548711e2ac639d60e50ac2fcc712632c354eb2c41322f4cb17630c6396a0bf31c558b51723346a9460559ca3ac3a87b0ac3c8e31622d46a88f1261d65e8e70e3304a5)
(br 83
(k 7 18 0x18a618cb17e17e488731163442cc678b717e30c659d612a26c4489111e2f43c8991965782f4eb1ca1f4528cb0ad2fc5997639c344618491d6244578cf1666083acb70f624c578c10e52cc3ac6094a38c3acd50d11aa4f8bb2d413e1fc5f9a20e332ce519e5086a9721c6354a30cb14218c2e4678d51d61fcb30a11723948f0c130c5f84c8c32ec2b4628b32acc7)
(br 85
(k 8 26 0x1962d83083086f1322d8b717a38ccd0bf1962245885b13e1e4718991922f4af07199a19a2e4568af1aa324e50e50b238c9f17a15830c629ca3345b84f10c19a3945c90a324658408428771845b0e31964f8b10dc1c6668e517a338728cd22c1c6668e51960bd3345f16e19a598c91fc1ca38ccd12a2b4910394c52fc6483f8bf13e6587296619a5b88b2742f44c89d16632c7189516e244d10cd1a2274488990fe38c5c8bf15a5d84e8890af234478ad0bd214354950af2445c89916e2cceb0598bf1aa6288d0911ca3348b0d515a3145d932132314b71d6324394588c930cc70659ca528324e51762fc618b917a3ac308e719a354a3)
(br 82
(k 6 14 0x508679d62741a25f88b304628719260c317e728c527c2146a94613e394418c912623cbd0e32d40ee23c5f9ca658b70c939c3245a89f0fe2dc568e71822fcbb)
cert_30_23))))))))))
(br 115
(br 113
(k 8 26 0x9d0b716232c648b62b4508608cb0c12b47098e36c31cbb0619825385f8b70e131c5384497636c648fe0b114e608ad0c11962ec7f0c71c45e87b22c11a5d8c90f21d45888313628431cc30fa29c4a8db25c6785b89516229c314bb0da1762644e8a71fc4689f19636c850659822845d8649362b44c8a71c233c6d94619613a1f8609420639066097a18e32c4f88911629c1e8db28c4c8ad1c254814a5f98228c428b70fa2244d8a912a36cb51560e131cb30278b117e30ce10fa21c598cf0b528c4d8ab13e36caf1ae08d3244a88314627c678af1ae698dd)
(br 107
(k 7 18 0x4a87314a3144188b1467585d8c50bb18c2748314e30c1325d97a608dd0b118a17a3c8931966687588b12a24c6795a0952ec4c8bf126334538c514633c6d95e19a36c708933443344b87516226c538db13a384618a32842ec658eb1a2314678db2d43acb30558c13445d8990f61e425c538cd1fc4787515a28c498599363acd3)
(br 105
cert_30_25
(br 109
(k 7 19 0x5d8c71860a71ba23c528b1394a91320bb13a2c4e51aa2dc890bb3ac0a92b4eb11224cc90588ad1666f8e5176324c5106344314648cb17e2ec6a9720da3ac5497a0ab13a628c31ba2e45f8eb19234411a758df1ca5785f8b92a45e90218a2e45486f9ca27c528b31ba2f46494217a2344188f14a26c2f4a713a17a5087595a2bc2ecdf18e354a3)
(br 106
(k 8 27 0x6581e49f106334bb03c97632c9711e2dc558a71260eb196588cf11a24c6691617a708dd1a21961d4668659561165d9521160fc708991261e4678cb18a528758a719e384ad06711638444847952344569660549d637c8b19e3746690e0df19e4a8cd14e2b46282a48b2cc6e95e1d62ec1e8cb0409d637c7912e2cc5c9362fc18c4589b0de29c3e8c51322cc498d114a3846f8bf2740a929c5c87f19a2dc3e8b117a5d8931c23746884097e17e344a51be6082c4448c5182758cd3241a23146f9d6384558628632ec344b3059976344709721725f89b19637485)
(br 104
(k 7 19 0x668e518e2a4709960cd32c5b93622c16e21c7099622c5786324c2dc5f8812cc32c394338e117e4a89b0e519e2fc7f16622c394458b11ac2dcaf23c1722744199a4c82d43588712a2fccb16e19a458e111e5586697a314758294cb18a3946389316e07e458bd3041126685f8a51966084491e14221c6290a2e4498b30cb1664e84a8a116621ca90c12bca7)
(br 83
(k 8 22 0x6f8c10b71ca668304b11ca1862cca91c2658cf0df19e25420ccd2742f42e8410c22346f881166384334cb19e518708e517a2cc328df1ba5d8384a91be2743747093e25437cbd14233cbf0b117a14c5b8c119e19e5c8658cf1ec448658c11120fc230c31f433c6691e196334970c1172518b33ac17e3c8c30bd1a44485b1763acab0ab1c20c32a49d16e1a44a8df17e1823346589d17e5187097233cad0c11ba334588679d6578568c11721a4708cb0cd24c598bd314384608410a62842ecc30e12ac7586f92652837cb11022fc678dd14630c33cb915e2f49b)
cert_30_38)))))))
(br 117
(br 109
(k 7 18 0xa9186334588b93043446187d0d92bcad1560cf2bc428a937c1a2324af0bf2145e8d91a64083647519a4e85e8618ab15e468b10c317e528951be5083346890a284578d30c91626093e0853046f966052982508971762b45c89519a15a4d8b314e34c638df2dc214698b917a2bc4f85b99e172538d915a37ca306089d19a508af06b2144d89514a25c5f8c90fa29cd7)
(br 107
(k 8 28 0x1461bc951221ec0f64895e17233c8f12e15e2444a8bb12e2a86788f0c5254408d51c42bc568e312e28c2c46a8c91ec678fa16e3345685b9c63548d0cf1923546296a10238c6c9361c66f86c85313638c4c8b929c18a579561722ac7198e19629c6789d11a204608d5132364669161b22545a8cf1822c4bf06c92a1c46386c99e2ac6290e16e3644a87111e31c5687d1362fc578d51be2d4608cb21428c5f8570961c63246c8c51ec6a88719e3048306c96e38c648ab2cc2dc2dc4c8f6234364af15a1f4458971662fc668c70ad2c4658c11be2d4a103c93a38c274b90c91fc608a316216a678b30cb29c9f07198a2dc5f8c11622345687b10a18e2cc5f8c12845a8264258bf18cbb19e5283245695e32c09518cb114e1646084b11e1ec850a72acd3)
(br 105
(k 7 23 0xc62cc9f1825e88d14a23c374a31320fa23c648c71963747b06e9464a8d50c91aa374b70508b1192638e10f62a4ad0d519627c568dd22432c6a8dd1c6428678ad1622246a8dd1661bc9b04a98e2c4538e319e5c8448a719e38cab06487f1625e8cf11238c3b8ab17229c112338911ba2bc3a8c9354608678c12845698a18e2c44088b1c227c2b4a90d52acc30ad192254d1)
(br 106
(k 8 27 0x9217c6e8c7116254468992bc1ba5790a364374528314672b46489d10e4786e9621866686c8892a43743f8751be18a5884a90e2a4448cd1a24b8e10d918e2ec6e8b132c162658771760b2578df27c374658c30f612a4f8618a921c708b119a314a70951121a4318bb0c93441244588f21c468c319a09d32c5788314e3242b93e598688dd0fa3846c8c7196314124669660fa3845393e2a4bd0dd0ad1ba5886f10e2746f8c511218a538bd0c52cc6c93610a0bd2cc950a723433499122224548c90a726c638ad2ac26c5386b19a27c618cb1ba5a832c4386f2744683287118e488b514a25c4482f8ad11631c9b0dd27c7086496608932ca71560c91222eccb15e4a96e0ee2bc708bd1ba314588c91a237cc1)
(br 104
(k 7 18 0x37c5d86f9225e8af18e16637c5c88f18e2bc8502fc5597a2bc3e8dd13e6f92a1566286f8c1284304c30538730e233c4189f1ba6f90e1be2644a891176548d908119a3045d8af1862a44695a0c7186568d929417a2bc5a8c737c18a5795a38cc9)
(br 84
(k 7 22 0x32cb117e18c4789b1121ec388708b5164162658df2545d99e2cc2f44897218237c5c8bb30c17a6f9560619963046c97e20c4894219625c588659c232425c429be172234428e316223c6f94e2d49f0df3742746c8e31ba568c7)
cert_30_52))))))
(br 114
(br 104
(k 8 26 0x648d716a2b416a5d8c118e35c5692620c35c418c922c15e459022dc6e86791a0952ec6482e4d71924988d1ba15e3246e9062a4b10cf10a20c608c716e3d8638c119e2dca119a0b92dc678af1c22a4638d71925984a88f15216c378ad19e19e508cd32c1c24a87f0d62b4418a10f6204468a919a1c237cb119e2cc9d05c9021bc3c88d19a1746b8498a115e33c478d72c49b0b111632c568951ba6c8578c9196364324658ad1062bc638d724c1ae608c71662e49b0cb27432c951c261833c638d92b4658d50d53244e86596a1062d4c10cb19222c6c9423747094a0619024d8e11763046388f1b26286b84e9862cc6e8c50dd31c32c5096e2eca7)
(br 112
(k 8 24 0x18a2546f8bb0bb2746d8bd0609262744187b10e3146d9622a408b2e45486a9121f44689d19a30c850df1522d4668db24c6c8c92ac36c618c529c172224478c119a11c548df1b6428d92b4304648970e22546d94a18a2fc364ab0db19a2b46290622c2ac3e8db24c648fe15a3645f8c119236c36c6c9720d92e4609620fe2ec5f98a12e538d528c29c6287713a1f46f8d712a30c518ab1b62b49f0c51622ac6c87d11a3242f4df15a334a10ad1763141ecc314a35c314a31b25785e830cc11be36c9310e18237c9f1522ac4e8a512a28c5685a8911522945d95e29c6c9660872e4618af17a2441f44a8df19a30c9313e17e2c46294617e5086a8931865385f8c32ccb7)
(br 108
(k 8 26 0x17e0696a2f49715223c3f838c6b9522f48b1263746086d8a912623c608bf1ba4d81365a996354498a51c636c6b93a0a93743d87d18236c6585f8dd26c30cbd28c19e2fcdd126588304c914a35c588db2842fc3e86b12236c508d71823745889d2e43743d87d182354508db05f9364889516238c6590a1722c44789506212a2a4679962846d9560e3304478cb1b62ac1646d9865382f4c31222e4718dd17e304c50c50c536c678ab1ae16233cdd20c2fc2c8cf0fa21c2fcb50bf11e33c831b61362c4a10c51422e4ab0a71966196e1562e45888f182284628cf1ba5685f8cf15216e4e88f1560c332c951c61c64d8bd0c928c32ca505c96e32c9715a29cb3)
(br 106
(k 8 26 0x38cb51763244188f17e33c4a88b0719562ec6491a0bf2ac4f91201a5b8811820e332c4989d13e2045d8c11ae1e45f92e0b717e488bb18233c6d8328952ac409360c91c66594a1c6324af0b71be35cb10cf156274448e310e2c46089f1be35ca90e31ae36c588a915e2fcbd0e31b61962f46091218238c6d92616e588a929c32c578a519e31c4b8bb1ae1e4588579261fc38ca92b41562ec2f8e315a27c478c91ae498bd19a1ae549721561c64a85f91215235c4d97232c85)
cert_30_62))))
(br 113
cert_30_67
(br 112
(br 110
(k 6 24 0xb311c2b8d50ee1ac498b70b325c678db0ad1a236ccd16a1964285b8b519a458698cf2a4648499460cd36c368ad13e22c598669262f45495e19a588ab1ae17a32c628d7162608b9)
cert_30_79)
(br 111
(br 109
(k 8 23 0x12e3342fc911360cd32c3e8d3132558cf0c917e19a488931a215633c9b2b434ca30bf0bf1624b8a31562046794a1a22b43a94e14e214568cd0fa244529520bf1a221cc91462ac6c95e0ab1e43986789726c334d31522bcb30490be294568a718e2acbb06692e1f46a8b315a31cc309d0e626c678991a221c324af12230c4a8831a62ec598a3156354538a527c3442c49b14627c4e8a516629cb7051869132224498d910a4d8cb1521f44389113e2bc558629a62dc3145b94a19a254c314e2cca1)
(br 105
(k 8 22 0x32ca50cf18a3345d8952e45682ecbd19217e628b30d71aa518ad1ba33c910c517a33c9314e1765786a8ab12e17c408a716e15e2dc558a7254528ad2c414a628d71561b45c8dd0c515a374b326428c4889512e2dc5d8ab0c52c45681e46697a5986e9961ba5791209119a5c88309a1d4538d71261943e8ad0b915a2bcc50ad2246e8558b71ba598cb21430c568dd19e3242bcc526c2f4578930a617c6288b122156448771062fc478cb0b929c6e8c934432c588c90c91ba5288f0dd2ac314b319e29c9f0c916227c6888f1262046e8ab15a18a5186e96e2546182c4c50fa2144c8cd11e2ac6e8b712a5c8a709f15630c518951ba29caf0dd2cca1)
cert_30_89))
(k 0 0 0x0)))))))))

end Case29

namespace Case30
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 30 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 30 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 30 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 30 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 30 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem cert_31_0 : ClosedState 30 238 (0x440000000000000000000040000000, 0x8000000000000000000000000004000000000000000000000000) :=
(br 62
(k 7 21 0x6b89b14e33c5f8b71aa334649261a23246a88b13633c850b719e508518b72bc1425b8d118e2e4678a33042845d9be18626c458b9046548324b918231c678e117626c214608bb1be5088d0d5274ab04295626c4f8e110e3446b8af11630ca50559361946788917624c1c89d1aa2dc568d717e65832cbf14a2e4648e11a26c8b3)
(k 8 24 0x17632c1ec991aa37c638d90d733c4d8ab0518ab35c6f9721726481aa498970d637c7089d2e46797e1ae21c6c8e117e0e25d93e0932e4608bd1b233c648bf0c937c65912334136558d914e156658cf0df21c568cd1c2508708648bf18e2f4668e1224384a1196364af0c911a2244e8b519e334659860ab10e20c668e128418e398b910656832ca115a2e4890b927c6c8c32945982bc810e126c5d88f19a20c648d518232c32ca50d523423c538cb27435c668c91764586b8cb224196578bb2846c9a21a22645e8cd1822ec518d919e2b44e8bf186384598df2dc30c678c11b23245b8cd1c21725786f8b719e5f86f8af19e4d82bcd50e12dc448c11be508b116635ca9))

set_option maxHeartbeats 8000000 in
private theorem cert_31_1 : ClosedState 30 238 (0x440000000000000000000040000000, 0x8000000000000000000000000000000000000000000000000000) :=
(br 98
(k 4 7 0x2e45786591215e3245c956334688cf)
cert_31_0)

set_option maxHeartbeats 8000000 in
private theorem cert_31_2 : ClosedState 30 238 (0x400000000000000000000040000000, 0x8000000000000000000000055914522400001000000000000000) :=
(br 88
(k 7 20 0x39c548971b6478911a60e7304830e726c1a638c870da3286194e18e25c6995a27c1861443485b0de25c8f22430c38ce711205a638718c7234334518e31be34c448a23e87189d176304638df1222b46d93208f11a2443e8c332c4b8c11b6748698c712e24c448748fa27cbf0a91323a4d504b9a63346f8659aa2143346194e39ca1)
(k 8 21 0xe710e2fc698669b60b5186658cd07d36c698cf24415a7388519605390e7394614e408cf0e610e36cb51aa196468698571062dc568d527c3349b1be6085a8df1a61a638cad1aa36c990d31c61a62446d96a186244678db2b439c6d8cd11a2b44d8cf304196338d337c89033c4795a698cd13a1a633c448b71b6608214569a61d45a88312e4d8669aa37ca902d44b87b0c2214ad1c629c438db34c19e438bb1b618c3d8e73045b8214ad18220c4887b11a39c6189716e548bf09b1b66a830cad16a6f834c5d88f0ac354608a91144089312e1a65a8bf0c1264cd28419a35421c4c96a1823a85497e182538b72843545f8990fa25c4e86092216a30c891421b65690a1a625ccb3a4274698db14229c738c30669d239c5b8931366a82285f1ce37c6a88b12626ca91220a93a46d93232c7185188914e264658811d21c63a4668991462048d1aa1d24d8718e92a46f9820d52344b8d31ce30c548e327caf))

set_option maxHeartbeats 8000000 in
private theorem cert_31_3 : ClosedState 30 238 (0x400000000000000000000040000000, 0x8000000000000000000000055914522000001000000000000000) :=
(br 82
(k 7 16 0x1062ece711a3544b8bf0df1aa2346389717e588488a91c65a8cd0a91222c4659861be32c7189916e448658df0f639c6a8c317e2bc3585d99a17621c578cb1ce6086a96e5083045b9421d4448991262ec4e8bf093142588e31ce6d834c6f8b728434c6a8c31c6318638cb14437c6d8e3304438992b4196698cd0cd0421f44488310e2dca11b63042ec618d52b4e9)
cert_31_2)

set_option maxHeartbeats 8000000 in
private theorem cert_31_4 : ClosedState 30 238 (0x400000000000000000000040000000, 0x8000000000000000000000055914502000001000000000000000) :=
(br 89
(k 0 0 0x0)
cert_31_3)

set_option maxHeartbeats 8000000 in
private theorem cert_31_5 : ClosedState 30 238 (0x400000000000000000000040000000, 0x8000000000000000000000055910502000001000000000000000) :=
(br 98
(k 7 22 0x18238cd31ce2ec6684689105a12c5f86d12e3e86990e1a636c678e712e2c45f8cd15c182698bb19a2dca10e317e244678e722430425cb10da1f4428ad1761ec498bf19e19e4c8698bb19a508718e719e2fc891946f834c5d94221c4c86f8be234738db05f0f61966f8e719a36c651c62a434c668df1b62a4718b7304a50df3541942b8d53a40b134c7398236c5f87b19e354a704f9a63a4468bf19a28c5b8e7126578b3)
cert_31_4)

set_option maxHeartbeats 8000000 in
private theorem cert_31_6 : ClosedState 30 238 (0x400000000000000000000040000000, 0x8000000000000000000000055910402000001000000000000000) :=
(br 92
(k 7 20 0x37c668e919e36c63831ccb1ce56836c870d61ce25c9117e23c6a8c71d25181d26388b1462fccb26418e37ccb1ce528638cd1b64d8658e72c418e658e719a2a49d0c71962445189f11626c4b85f9be57837ccb1ce25c578cf1c66286f8cd1d216c4b8e719e18c4d8c30ea15e3042286308419a328751ce2d49d28433431caf18a33c6a8a9136498b3)
cert_31_5)

set_option maxHeartbeats 8000000 in
private theorem cert_31_7 : ClosedState 30 238 (0x400000000000000000000040000000, 0x8000000000000000000000055910002000001000000000000000) :=
(br 94
(k 7 21 0x6f8588e323c30c6d90e1be548608c71ce4d830cc70a11843988515237c6d95a1a631ccf0db0e716a478e31be18e6786195a32ca30a11be32cb70d31461b6668e30a91b65292619633c6d8568db34c990b112633c6588716a3345192e1be38c6189b1b633c7397219a7486989118238c6d8b92bc1ce608a11be3a46d94e1722bc748e31ce628b3)
cert_31_6)

set_option maxHeartbeats 8000000 in
private theorem cert_31_8 : ClosedState 30 238 (0x400000000000000000000040000000, 0x8000000000000000000000055900002000001000000000000000) :=
(br 100
(k 8 23 0xa902f91e4f89716e1822c4618a916a7385b8ee33c2dc5d8c31522886f8c11aa1be304a70ca1be2ecb70d3176679420a916a2ec738cf19c9305091e25c3d8890a129c4986519e2d46993a0e734c6f86f8b7126274398c12846a8e32b41a6568b714215a1ecdf08f1d4669160cd284428ad1622d4619d219e39c6a98a16e2ec3689119e3043d8d513e1426993211230c548591ce29c4e8668d316c5b8408d31ac488668e63043a41343e889204698e714e2a49b0c322c37c4b89d1aa22c9313e314af0cd126274748e319e5c839c5b93618c288e90df1ec3689909b1a65782bc9b24434c748d619a33c9318a38cbd0cd1421be618a918a2ec678e71c65f8b3)
cert_31_7)

set_option maxHeartbeats 8000000 in
private theorem cert_31_9 : ClosedState 30 238 (0x220000000000000000000040000000, 0x8000000000000000000000400002220800000000000000000000) :=
(br 81
(k 6 18 0x5e8c917e2ac678850ea35c5886f96a1ae3e8678c90be2c4208870fa6283f8d118a508608b116a35c991c21a237c5f94a10a5b8d9)
(k 8 28 0x2743788d1be304b717a34c5f8cb1620cb33c6f8b918a3246b91631c264588cb18e37c3d8d123c05f8c634c95112314b121c18e5b8b11be13a5c88b19e3449f0df19e1722c4851a22f42f4870df1962dc9f05892a4585b8cf11232c8d11e274af0b919622c578910b92645886b8b727cad0bf17a2745785b8f22b44888713e34ce105a8bf37c478688c52b46b90608f33c638bf11a26437c6290e19e344af0d127c708498cb2b4a104e96e2b427873196154d90790831141486b8c222c688478bf2d42d46895a16a638589be15a4c82d46718e2645f87728413e5b8cb3642d45f9c2408214791922fc438771ae3145c8d32ac21c5f8d71b2274448a10b91962ac99116344678e11a6314648fe1922d427ccf1562f46f8d318a35ca90bf0ad1726b8991561924285a92a172638c51c232c37c6b8a91c2364568c521c7d0608c71be578688d320c35c871c22d435c628d32dc21c5b97e1a62fc9d152364a5))

set_option maxHeartbeats 8000000 in
private theorem cert_31_10 : ClosedState 30 238 (0x220000000000000000000040000000, 0x8000000000000000000000400002200800000000000000000000) :=
(br 89
(k 0 0 0x0)
cert_31_9)

set_option maxHeartbeats 8000000 in
private theorem cert_31_11 : ClosedState 30 238 (0x220000000000000000000040000000, 0x8000000000000000000000400000200800000000000000000000) :=
(br 97
(k 5 12 0x578a11821e44389f0df2a4658d118a1821e44e8c518e528b3)
cert_31_10)

set_option maxHeartbeats 8000000 in
private theorem cert_31_12 : ClosedState 30 238 (0x220000000000000000000040000000, 0x8000000000000000000000400000000800000000000000000000) :=
(br 93
(k 4 8 0x13e2fc708bd0751626f8d70c51ae6c8b3)
cert_31_11)

set_option maxHeartbeats 8000000 in
private theorem cert_31_13 : ClosedState 30 238 (0x220000000000000000000040000000, 0x8000000000000000000000400000000000000000000000000000) :=
(br 83
(k 5 19 0xcf10627c5887d1562fc5782fccf274708c31a61be2dc5a8e11a2528c71ae13a6c8bb0df16a548b3)
cert_31_12)

set_option maxHeartbeats 8000000 in
private theorem cert_31_14 : ClosedState 30 238 (0x200000000000000000000040000000, 0x8000000000000000000000435714427100000000000000000000) :=
(br 92
(k 7 20 0x8d0de36c5d836c7718e2ec7393618e588638fe182368658e71761fc308b118233c9f06796e2d4638bb1624982c49f10a2746d8fa08d33c6691619e22c468b11062143e8e919a36c638bb25431c36c7389b13a378610e70c24f87d11657836ccf16e2bc6b85a8cf254608cd1764c8a30e718e36cc30c70589964a8831462645d8b71d26f824cd718230c7389d11637ca5)
(k 8 20 0x1be27c678631865889312231c1263a835c5399e448df0931121627385d1be4087712231cb51b61be2d44d82d45b9ae608609b632c7490a17e31c2c8c31021b44589b08b18631cb50df1ce608db1d23e8678c70cf0813a4b1028cd733cc10a71866d91a0d70ea204468e627c29c3a8d724c1966794618241837cb11466d8588870fe1545b8833a429c6f8f24a82fc4192a35c196678df1d235c638db2d433c33ca70ea20c618db1be6087489b19635c7d26416a16a4f88111226c3b99e16e2645887f1266b8588830fe3a4950678531066b8b529c6d85f8db186578792741ce27c5f8c711a658df18636cbb0d717e2c41964e8b11462d46786094e30c5f93e26439c3047396e23424c8911e1c45f86796a264810a7132234951b666839c6b9b616a638930df2541dce9176334a5))

set_option maxHeartbeats 8000000 in
private theorem cert_31_15 : ClosedState 30 238 (0x200000000000000000000040000000, 0x8000000000000000000000435714427000000000000000000000) :=
(br 80
(k 7 18 0x30c5c8bf0712547487708103e2246088f0ee4e85196e08f2e46091a678e705b92a1843e8bf1ce2d4c70c71462243b89916e3a4df0b124c2e4418b11ce30c6f9b61961be588e92ec1625a87117630c6d8e711a66836cb91d22bc458c1106334a5)
cert_31_14)

set_option maxHeartbeats 8000000 in
private theorem cert_31_16 : ClosedState 30 238 (0x200000000000000000000040000000, 0x8000000000000000000000435704427000000000000000000000) :=
(br 100
(k 6 14 0x1ce35c35c5a89b1ce63839caf22c4e8bf12a0b522ccb06715e5b83188d16a32c2d46b89519a2fcb10df31c9f0cb17e5d8a3)
cert_31_15)

set_option maxHeartbeats 8000000 in
private theorem cert_31_17 : ClosedState 30 238 (0x200000000000000000000040000000, 0x8000000000000000000000435704407000000000000000000000) :=
(br 89
(k 0 0 0x0)
cert_31_16)

set_option maxHeartbeats 8000000 in
private theorem cert_31_18 : ClosedState 30 238 (0x200000000000000000000040000000, 0x8000000000000000000000435604407000000000000000000000) :=
(br 104
(k 6 17 0x1824f8cf11a324e709d2bc638578d219229c3a8a31062e414e6f89d2642d46091a42837c510c623c4e8c7172498304e71922645c8cd18e528579863a439c608e928431c348cd14e5d8b3)
cert_31_17)

set_option maxHeartbeats 8000000 in
private theorem cert_31_19 : ClosedState 30 238 (0x200000000000000000000040000000, 0x8000000000000000000000434604407000000000000000000000) :=
(br 108
(k 7 25 0x33c3b8d11d229433cd708313640835cb71646d81904a0c42a8cd27432c1781b0d6344678bf1763c8748cb07f1761b4b70b521c2c45a90a4f84e88d16250833cb724c26c498db32413e3c89d10e2d44992a28c0db274b71463a42a8bb29c598e7)
cert_31_18)

set_option maxHeartbeats 8000000 in
private theorem cert_31_20 : ClosedState 30 238 (0x200000000000000000000040000000, 0x8000000000000000000000434604007000000000000000000000) :=
(br 94
(k 8 33 0x3a44c8c91be2c4bf0bf10a11c3b8650cf1c44e8c1082124528e70e91ce4a86f07305420ccd16208b28c4189910a274db29c12a2344289934436ce713a3d828c529a20bf22c468550b2194348711ec4e86f9ce3247f0c11461e48706f1d232436c7497e20c5286d90e5782045889d19a538750e913218c6090a1a2648b510e39c529360d128c318c90e620c6689d19e488518950c91a25787f14a5c8294d117249833c3c8670c63345887528c608931be5081ce339be6382fc870e23a43f88d0e91ec4d8930cf2445c83398e334cb0539d232c6387f1ce1d26f9761466c8b3)
cert_31_19)

set_option maxHeartbeats 8000000 in
private theorem cert_31_21 : ClosedState 30 238 (0x200000000000000000000040000000, 0x8000000000000000000000434600007000000000000000000000) :=
(br 98
(k 7 24 0xf25b8e71161b43e86312a31c182678c71be5886394e12639c5899a30c748d103885b14e20ccf186344748cd1ce468304d719a18c348931a23a46193a19e20ca10539ae31c5b85b97209312a6b9461ac3b8cd18634420ca11d25281bccf0a11462c4df1d25e8234668ee1b4508d112a1ac418bd1ce28cd90d90a537c469761ae2545b8630ca16e468b10a315e164378bd11a1943689522c10a2e4af16e4d86888b1ae4e8bb1ce648b3)
cert_31_20)

set_option maxHeartbeats 8000000 in
private theorem cert_31_22 : ClosedState 30 238 (0x200000000000000000000040000000, 0x8000000000000000000000434600003000000000000000000000) :=
(br 86
(k 8 26 0xe711a1c4368771062c46386388d0d6448324c51ce5b8c30e70ca23c468c91fc1ac499960af31c659020511ae6392a0b7314cd08b16a3044189319a30c9f0638a339c5b8cb16a3046689f284314669d21621fc748b5136314314c92741722c4608c723c26c638fa3345b8e90511d2468668b7284db0c518e30c528cd1d2688274cd18a1fc438b91d231c4a85c9be344bb0db1763a46489d11e22c668d70df1ae588509a24c83c8e736431c688930c5106324528770c631c3f95e3043449910e2845d8cb1d2364bd)
cert_31_21)

set_option maxHeartbeats 8000000 in
private theorem cert_31_23 : ClosedState 30 238 (0x100000000000000000000040000000, 0x8000000000000000000000607b01007c00006000000000000000) :=
(br 98
(k 6 16 0x1ca2d4cb17a5b839ccb1c2638639461c22f46495e18e58866877106324910cd10639c578a316a26c708b127c2bc28c3b8b117a2bc6902215e2c45e8a61fc651861c62c4618e12fc598d5)
(k 8 26 0x728bf1c633c5c8c70570cf2fc32c7910e38c9d0c92bc3945f8af2846181725d8731c616c6492e30c5087190e1722fc4e8c317a418648bf1862f4af2641763341ce2992e2fcb70e230c3346195e21c334830ac204184728650a64b85e94230c2845c87719a1765f883264390578b7172728cd22c1c65c8911ce2fc57832c3598e2847199a0bd1c65787710e728c30b922c8d02dcbd0da1143b8cb11a2844c99a19a30c679ca07712a6685e9ca214288a11ce1b4af26c1d4448e31ca0e526c3b8c711e38c6f17e17a6186691618e5c86128c0ee4c8e519e224518af10638c2349b09928432c7286d19a39c468729365c8c327c3247f07313a1fc578cf11a1c4718c313639c172728cd186459aa05b8cb17e5e8871aa38ccd3840d62046489739c678658c317e4c8a31aa0c933c5f8c73947096202b883274c70673342f4719aa0871866586f1063245c8d5394334a30c71ca3846693e5a8b3))

set_option maxHeartbeats 8000000 in
private theorem cert_31_24 : ClosedState 30 238 (0x100000000000000000000040000000, 0x8000000000000000000000607b01007c00002000000000000000) :=
(br 62
(k 7 19 0x519622342586b12e30c6a84e84e8c526c448a30ea2346488f18e3542dc831c6668e10a10ea30c1788f11a354648649ce32cb50b11aa2e4bf07195e2e44f8bf14635415e2d9063146186a936192284678d519a458b5394334618c71aa1aa2646392a1aa408b91c21aa5f8708d539cbb)
cert_31_23)

set_option maxHeartbeats 8000000 in
private theorem cert_31_25 : ClosedState 30 238 (0x100000000000000000000040000000, 0x8000000000000000000000607b01007c00000000000000000000) :=
(br 61
(k 6 16 0x31c28c589ca1ca508d50ee1ca458e105a98e4f8618d518e718618d51c262825c648af394bd099186384718bd18a1bcbf0811c228c718c914230c5f8bd39c18e354b51ce2745f8cd1925d8b3)
cert_31_24)

set_option maxHeartbeats 8000000 in
private theorem cert_31_26 : ClosedState 30 238 (0x100000000000000000000040000000, 0x8000000000000000000000607a01007c00000000000000000000) :=
(br 104
(k 5 10 0xb716a324619ca0cb27c738b71c2394cd0619ca16e66891264598e3)
cert_31_25)

set_option maxHeartbeats 8000000 in
private theorem cert_31_27 : ClosedState 30 238 (0x100000000000000000000040000000, 0x8000000000000000000000607a00007c00000000000000000000) :=
(br 96
(k 7 19 0x2545f8e118a0c52bc7386797e1dca310e1ce3144386d17e3946690627430c6791634433c688e519a30c9f0618c933c9b07710e2fc6888b13627c419421c23244d8871ca5a86789f1365c8728cf17e3446497613a28c578830da2143a8e516a5e8b3)
cert_31_26)

set_option maxHeartbeats 8000000 in
private theorem cert_31_28 : ClosedState 30 238 (0x100000000000000000000040000000, 0x8000000000000000000000607a00003c00000000000000000000) :=
(br 86
(k 7 19 0xfa2d47187b0de3243544b87218638c6491638422c7096208712a638e51621ce6a8e119e46818e2eca115e3240d26419e428e72e41ce2bc3186911a2144b86d33c708d50fe2c49b0e112e33c418b919239cbd0c33141065087b1163046686f11e26c6288d16238c708b927c394668bd1c6688b3)
cert_31_27)

set_option maxHeartbeats 8000000 in
private theorem cert_31_29 : ClosedState 30 238 (0x100000000000000000000040000000, 0x8000000000000000000000607a00003800000000000000000000) :=
(br 82
(k 6 23 0x9718622ccb1a27282dcd11ca2343587712238ccd1c2186334c90c316e5087289125438c658e127c3345f87f19230cbb1721722d4688e31866a8354bb2b4588c516639c1ca38cbf1c22ec618b517a324c1)
cert_31_28)

set_option maxHeartbeats 8000000 in
private theorem cert_31_30 : ClosedState 30 238 (0x100000000000000000000040000000, 0x8000000000000000000000607a00001800000000000000000000) :=
(br 85
(k 7 20 0x1ca1621fc718b91ce2f4648d53143545c8b10cb1ca2546a8b93145e91a1ca3348b0cd3841722c45e996384648d526c274728cd136384ad0cd1c21bc458b917a26c6498208d116728bd18a3047394a1c2184378cd1ca38c649760e71d46286294a1bc608bb12a38c6a87f11e688648344629962bccd1723845d8ad1c64c8b3)
cert_31_29)

set_option maxHeartbeats 8000000 in
private theorem cert_31_31 : ClosedState 30 238 (0x100000000000000000000040000000, 0x8000000000000000000000607a00001000000000000000000000) :=
(br 83
(k 7 22 0x2bc458871062ac4d8d13942f46487d15e1a23c887156608910e50d220c3e8851222546a9461825f85f99e1aa2645d8c10e320c5f897156638688c918639cc502fc8517a7283689117e2ecc118a52812c3d88b354468d117a3244886194a17e7385e8e718e5d9420509761244587f1562b4e50bb304368c512233c11a618bf31c9f16e17a38c6386a8c7284438c52d4598e1)
cert_31_30)

set_option maxHeartbeats 8000000 in
private theorem cert_31_32 : ClosedState 30 238 (0x100000000000000000000040000000, 0x8000000000000000000000607a00000000000000000000000000) :=
(br 84
(k 8 25 0x588951322f43789d3942247388d0bd1563289518a1b47199a0e3196668b123c4880f272889162659361ca51833479056678729a219e22c4b8e10ba3444d8c51866a82fce529c33c6689b0cd1c6274728432045888d1c21065f8418e11ce29c4d8bf18a578688e52acc10e511e33467897136344ad0cf15e26c5f86799630ca10cd1aa29cb50cf196314558b51ca38cb905f8e7186609761a2186728b51623043f8e310e314708d50bf39c5d94a19a2fc51883186284538679a22ecb7)
cert_31_31)

set_option maxHeartbeats 8000000 in
private theorem cert_31_33 : ClosedState 30 238 (0x80000000000000000000040000000, 0x8000000000000000000000702f00083f00000000000000000000) :=
(br 86
(k 6 17 0x458cb38463831c66986224b1089106348971220c72c4678f219a3944d92613632c668c12e43343e89b23c2c42f88b11e31c8d0579261f43d88b196384629921be3147089b2f418a2d4c71c2718b3)
(k 8 23 0x5c8bb122304378bd1c63841226592e1ca38c2ec4692218e2ec5e92a33c4b8df1c2588314b9182254304b51be16a37ce10df12a1765a8e12c431ce327c324498e31c26e811e6f92e21cc30c713e1d43288919a2f4438c31ba2c417627cc119a33c638790b9224618468c32c4729964e8678c30cd1ca588c90649622e4dd1c22f49b05f8e10da27cc10bb13e2d44d9be32c2e44e9ba42831c314b113e608df0df384831660c32c4638b51c218e7182d49f0cb274648c32fc5e84d8e137c599020c72d4728e117218e384368c517a25c3a85c90224c24c629222fcdf0cb214718c90b116a224488bf1c63248f1fc30c638c50c516a708bf0c71c233c9109310626c6190232430c2ece119220c7298213e718b31f41863245f8e112227c3187d18a608628b937c5989d2bc24c3c89b17e30415e608df1967085a9921967184b88f18a2fc4d97a2cc7b))

set_option maxHeartbeats 8000000 in
private theorem cert_31_34 : ClosedState 30 238 (0x80000000000000000000040000000, 0x8000000000000000000000702f00083e00000000000000000000) :=
(br 80
(k 6 16 0xcd18a2e45d8891ba384df020cc730c3d8e312222c5a8e11ca37c6e95a06498e1cc668bb30c5a8c51be27cc105d9825f8b3)
cert_31_33)

set_option maxHeartbeats 8000000 in
private theorem cert_31_35 : ClosedState 30 238 (0x80000000000000000000040000000, 0x8000000000000000000000702f00081e00000000000000000000) :=
(br 85
(k 6 14 0x19a26c24cc50cf32c6e86f8cb3843143945d8c716a4988f0cb27c6f9820c72c45f8cb12a2ec679220ba3343e8951023744d8e11be508182234c719e23c6f96226c7086f8e12f431c6f8e513e384cb224598e3)
cert_31_34)

set_option maxHeartbeats 8000000 in
private theorem cert_31_36 : ClosedState 30 238 (0x80000000000000000000040000000, 0x8000000000000000000000702f00081c00000000000000000000) :=
(br 81
(k 6 15 0x30c3946e97e19e1844595e2ac6086f87312e2744d9c21ba26cb90bf19631c3e88d19a37c5c93e13a5a8324e50ea234488cf19a2d46f86189b2e42e49d1565e83e8cb18e718b3)
cert_31_35)

set_option maxHeartbeats 8000000 in
private theorem cert_31_37 : ClosedState 30 238 (0x80000000000000000000040000000, 0x8000000000000000000000702f00080c00000000000000000000) :=
(br 84
(k 7 21 0xbf3946287289115a27c5f8e132c3944389312e224384791422545c8ea16a394cd0558b916a2441187d1c2658bf2340ce1fc4f8c532c6e8e112e588394589962fc629920dd2acbd0458c50a2234709964e8668c110e374648558b906e2244388d1ba7286497a518668c916232cc308f1961dc4e9c60e13046f8911ba5d8b3)
cert_31_36)

set_option maxHeartbeats 8000000 in
private theorem cert_31_38 : ClosedState 30 238 (0x80000000000000000000040000000, 0x8000000000000000000000702f00080800000000000000000000) :=
(br 82
(k 8 23 0xdf0bb2a44f8658a31561d4358812fc394950fe37432ce11361ba5c821c468bb32c7289b1062e47096218e384e30c11521d4718728fa2fc288e1324304a107198e22c548bf19223c518b91ba26cbd0659ca324608df2b423c5087517a38c5f8830bd28c394a9176374c30c117620c6f863962384308608792e4384910cb2a4618c93143047286495a384628df2bc17620cc516a204288c31621fc4d8751ca1ca5c8659c20e132c628e32a4304bd1ba2bc9d)
cert_31_37)

set_option maxHeartbeats 8000000 in
private theorem cert_31_39 : ClosedState 30 238 (0x80000000000000000000040000000, 0x8000000000000000000000702f00080000000000000000000000) :=
(br 83
(k 7 22 0x17e648dd394488af19e20c2f4728dd1921ba2447288128c5f8c53041ba728cf19a5687290a0e53243089115e12a2846498633c8f0cd1c2588394478478af1621f4728bf3042bc5495a648c51c24982c4cd1ca4d830ce52946f8608dd09225c6288919e1262b44a8cf11a1cc4899a558608df27c28c2e85f0de2745f8ad38c1c6608df1ba5d8b3)
cert_31_38)

set_option maxHeartbeats 8000000 in
private theorem cert_31_40 : ClosedState 30 238 (0x80000000000000000000040000000, 0x8000000000000000000000702f00000000000000000000000000) :=
(br 91
(k 7 26 0x1c62ec9509511e2043a88b1ca20c618cb21427c891721c62e48d0e31c225c910e11924d8394b91824e84e8e328c3843849b0da20c324971ba19238ca32f4196728e31925f8709be1ba384648c118623c5f9421ba334648a310221448838cc124c4d8e11be394a70cb1723746f86f9c2176488608c31c25194a1c618c4889d1161925387197a1865095a1c6304304a509b18624cc91be578b3)
cert_31_39)

set_option maxHeartbeats 8000000 in
private theorem cert_31_41 : ClosedState 30 238 (0x80000000000000000000040000000, 0x8000000000000000000000700f00000000000000000000000000) :=
(br 109
(k 7 20 0x9b0ea234428bb1be32c37c638dd2442fc5e8dd15a548548a717e2f45d93a0bd2b46f92a2bc5b8728629361ca4188f11a2f44e8bb2c42a44e8bd11e2dc518dd17e50830cbd0891962a4588831ba728df15e2fc811c6324146274578851622ec629ca5c8b3)
cert_31_40)

set_option maxHeartbeats 8000000 in
private theorem cert_31_42 : ClosedState 30 238 (0x40000000000000000000040000000, 0x8000000000000000000000791510070400000000000000000000) :=
(br 80
(k 7 20 0x36c1ba36c5c87f26c9915638c13a374db12e2ec2b8891c61ec6097a0b71b62ac5d98a468628190e62ec6389716e2f4cb0b72b418c388658c511a4d8831c65786094e1c62bc5c97e1b62642fcbd14e374cd0dd1c61c65393e172374df)
(k 8 20 0x17622c668ab18a26cb919605796e2b44789715635cb90419b638ccd19e40835c5795a3146689f19e44824c6397226c20c3b8b913631cc519e18638c5c99a17235caf26423c32ca31322dc498bf09327c2e4629362acc106b8c516e36c850c124c5f86d8e32bca70cb146204348304e320c678658a71c6668678e32345c8388810811f4348cd15e2e4bf0c51c62e45f87b2ac182334c315e2ac418b926c6b95217222c558810e326438ca913633c29c5b8db1ae609ba12e2dc5d8ab11223c498cf1b626c6e86e8b92042fc8d13e2b42e46e8e3264538619ae6f86b8a91722fc2b4810df196264568579ae29c890bf10226c478c71a41c6618d71723c85c86b10e2bc3089b25c36c5c8a911238ccd0bf09930c4b86d90238c3d8d727436c38cc32ec32c478a313624c5b8e33041326d8e31522e44b8bf0b722c6b881374bd))

set_option maxHeartbeats 8000000 in
private theorem cert_31_43 : ClosedState 30 238 (0x40000000000000000000040000000, 0x8000000000000000000000791510060400000000000000000000) :=
(br 88
(k 6 16 0x19e31c5d88d19a2ac28c5798a1c6314630cf1ba35c7f0a315a3348b0af19a38ca70c111e25c5c8bb26c14e6097e06b972374678cd2644d93a17e3146e9be1262bc6f88717a234418bf19a35ca9)
cert_31_42)

set_option maxHeartbeats 8000000 in
private theorem cert_31_44 : ClosedState 30 238 (0x40000000000000000000040000000, 0x8000000000000000000000791510040400000000000000000000) :=
(br 89
(k 0 0 0x0)
cert_31_43)

set_option maxHeartbeats 8000000 in
private theorem cert_31_45 : ClosedState 30 238 (0x40000000000000000000040000000, 0x8000000000000000000000791510000400000000000000000000) :=
(br 90
(k 6 16 0x548c132cc30c31f44389f1ba1ba30c9b0e32ac37ca71ae13635cb10c31822a45b89b17e35c718dd2f4598db)
cert_31_44)

set_option maxHeartbeats 8000000 in
private theorem cert_31_46 : ClosedState 30 238 (0x40000000000000000000040000000, 0x8000000000000000000000791510000000000000000000000000) :=
(br 82
(k 7 24 0x1061466b88f18e32c4386189b1b64b83c8832b4558658659c64687188b1563f8659be0e32b46f8c129c0c32649715620caf0c317a29cbf0af17e588568a717e38ccd0b90de1fc478df17a3345f8b11ae5482e46d94632c538b1274334718bf37422c6f8a91362245d8dd1724f832c450be27c6d8b91065a82f45c9b63746684f98e2fc21c4d8ad1566584196a508b3)
cert_31_45)

set_option maxHeartbeats 8000000 in
private theorem cert_31_47 : ClosedState 30 238 (0x40000000000000000000040000000, 0x8000000000000000000000791500000000000000000000000000) :=
(br 100
(k 7 22 0x24c1726f8c51cc6e87b1c61be2643b86f8e623c6e8e322c2ec6299618a2f85f8c517224c6e95e3341966f94a0b937c1965d98a1762a85c8e238c608cd1ba3e8c70cb15e33c6287d13a3345291a19655828c719822345d88f18a2646f94e0e332c608df1460fa2543b88f19a37ca512654827c851962a45285f8de0bb13e428fa1964e86f8cb13a31c408d219622c8d19a196578578bb1022e49714e618378df13e29c478718be2945e8b119e5a8b3)
cert_31_46)

set_option maxHeartbeats 8000000 in
private theorem cert_31_48 : ClosedState 30 238 (0x40000000000000000000040000000, 0x8000000000000000000000791100000000000000000000000000) :=
(br 106
(k 8 21 0x2e4b71962fc5a87f15637c1c6558cb1ae548508ab19617236cb50cb2a49b0bf0fe2ac284df16a3047189b1f42ac658950ea1dc4d8930611be2dca118e152588992bc334718af29c1f46f8a718e2d431866956136608990ab2a4678bb23437c638bf17632c5882fca12e41ec6f8f22a4a504a8ad16a2045b97219633c5394236c528d71361ec24c508af19e4c8528d71365485c8a5136588cd22c36c35cc10d72c45a8a91c60c62a4a50cb2bc8705d9c62ac35c5d8ab304638af27c2ac5c8991be2ec2fc6f8bb0821e4668fa1524a9921c62ec528a119224c4389b1ae14231c578c919e4c83f85b12a24c678d70e231c6089b1f420c508a911a26c678d722c31cdb0af17e5385c97a32c85)
cert_31_47)

set_option maxHeartbeats 8000000 in
private theorem cert_31_49 : ClosedState 30 238 (0x40000000000000000000040000000, 0x8000000000000000000000790100000000000000000000000000) :=
(br 108
(k 8 33 0x30c3888118a1ec5e8d51922e49d1b619628c5c8bd0d636c9703a98636c5c8c10f633c549120fa3046a8a919e468648b9254478930c938c08a24c4a88f19e354718c918a518e62b416a28c379962e4478931c64383e8871723146d9421266e8990951722f44487f11e2b46a8c91ba284a50cb1721b4378bd11e3749b04c8bd1cc438b718636c4d86194a538658c111e21c3987b1ba2f47189313a2642f49b0c329cd70851ba38c3d8b50d724c6a85b9421ae4d93e1b62e45f8cf0e623436ca713627cab0db13635c5286b9822644785c89b2dc2fccf0650f62144788713a2344c8a914a33c719aa4182fcdd12a2b4558cf0d22944189b172588b3)
cert_31_48)

set_option maxHeartbeats 8000000 in
private theorem cert_31_50 : ClosedState 30 238 (0x20000000000000000000040000000, 0x80000000000000000000007c8a00000800000000000000000000) :=
(br 99
(k 7 19 0xa12f45b897146324112344911423149d1b61725685b8db1f4678468bf1423645e8d12bc2dc628d106097e244a114606290e5086f172568c91b652838881122344284c919e1a2578d927c244418cf18a1f45c8bf0bf0fa4787b1322b4398db2d42746c8c510e5d82d4b718221c2bcdb30c598e1)
(k 8 25 0x30c5a8c90e133c951960c914a36c931965f8a10bd17e41833c2d93a22c658991b628433c5a97e28c8f04c8e6184458a321c12608c3192a1646887d1421ac6d8cf146384658bf11e57810a468e12bc648b52b42fcb104e8bd116418cb19233c588db15a23c5186188f1465095203e9465f8b119e1d4568cb1aa62836cbf0ee21c658af1863546297204896e4e8791822345084e8792ac478e10d516e4386e897192314358cb15618a5086291a36c4397e17e314358ad0c52ac3d8a11aa3849f0b70c61cc6087b11e16e438951c2354bd0631022f44788712a234508e11aa17e4f8ab1a23748305593a5484f8cb12a589b22cc1b221c6196e2e45589709d2fc314618bd2845889f166374bb))

set_option maxHeartbeats 8000000 in
private theorem cert_31_51 : ClosedState 30 238 (0x20000000000000000000040000000, 0x80000000000000000000007c8a00000000000000000000000000) :=
(br 83
(k 6 20 0x33ca11262a44288715e608e109d36446864887186384b70b51c233c638af2b46e830cc10d92dc5688d061982648971c25282ecc13543846e8c31422c4678851aa4f82b4d92ac2d4324568af31c468ab1ba688b3)
cert_31_50)

set_option maxHeartbeats 8000000 in
private theorem cert_31_52 : ClosedState 30 238 (0x20000000000000000000040000000, 0x80000000000000000000007c8800000000000000000000000000) :=
(br 105
(k 8 19 0x33c438c112e548649421422245d8bf18a2d48d0b51aa3743a89116e4c8628bb16a3743c8cf2ac1ba2fccb16e33c9f0c913e224418c10912dc5a8488b52fca508d10a1e46489f1562246c85a8bf294a70a914e2dc374b50d53245d85f8a11021bc6489f2443046a8911922a44f8b72949506798232c214a512e5881acb715632453879162314d10d50bf25c244b716a324689720a516a608cb18a2dc41832ca511a4f8e131c1726a8a11c233c588bf05f9ba384a514e27c688c71b2578b3)
cert_31_51)

set_option maxHeartbeats 8000000 in
private theorem cert_31_53 : ClosedState 30 238 (0x20000000000000000000040000000, 0x80000000000000000000007c8000000000000000000000000000) :=
(br 107
(k 6 23 0xbd17e20c6485b14e132698b905e9a2578e10689b2528c50792043645397630cb702c45f93a6c94636c384c719e0c917a314c72b4598d5)
cert_31_52)

set_option maxHeartbeats 8000000 in
private theorem cert_31_54 : ClosedState 30 238 (0x20000000000000000000040000000, 0x80000000000000000000007c0000000000000000000000000000) :=
(br 111
(k 8 27 0xbd254638bf1ba1564c8810658cf1a22545b97a264518dd0fa34c890bd15e2046591a17a2dc4689f196214678971a63746a9221962344b87d13e3746985597e31c6a94a19e32c488d71b25482f4bf0aa174658a915e20c528b71ba31c688688c727c6a85b8d11aa2644f92a5c8558a917a35c538b71ba5d86b89717e1ec658dd16e2042a4910dd17a4a88f0dd2bcc301bc3986b2e46887b13e30c6e8a91224a8ab0d11d42543a8471f430c6890a1a223c811b20bf2e4688d925c5386e9461b2529621962f46a82c42b2e434c558d50ea578a71b231c2f46394a1ba5d83c85515e2445d986508558b914e2ec29c5d9161b24489f18e18e2e4a50bd1765885e94617a31ca119e56824c5e8ce5a8b3)
cert_31_53)

set_option maxHeartbeats 8000000 in
private theorem cert_31_55 : ClosedState 30 238 (0x10000000000000000000040000000, 0x80000000000000000000007e45001707c0008000000000000000) :=
(br 108
(k 4 7 0x6f95a35c2ec628c329c40826c79182558a9)
(k 8 20 0x136498af0df214658c50a72b4334648d3176228668a91a46b8c30cb0cb33c538bf17624c4c88506596e21c5681f2f41966698a17a618d725c2b46489905690a5d8bd0ea3146f98219a34c608678bd1b6548628a91b633c4195e0a933c34c448a925c4688512a36cad0b715a33c5d9be19e25c4687b0ea24c6d9ae15a31424c5f99e2dca70ec0ca0ca4c96e0cb33ca906698a2a4678791365782bcc11926b8a70678c132c304628772145e95a16e2b429c578cb33c3d9be1a62bcdb0b432c33cc10cd314538b70cf0fa234448b72b41bc334648cb33c3d8b737c2bc33c4d8a62dc790cf1962dc618c918a428568c116e2a46f90611625c498db35c1865e8db21c4905b99630c6786087b2b44a8d70cf0d317e618831265786189717a2241987b17e35ca720429c568cb18621c3d85692e1365e8db18a2fc30c37cbd0f230437c9918a578e61be33437c450f635c334658c92b44686f9361be32c6b95e304ab))

set_option maxHeartbeats 8000000 in
private theorem cert_31_56 : ClosedState 30 238 (0x10000000000000000000040000000, 0x80000000000000000000007e45001707c0000000000000000000) :=
(br 63
(k 4 13 0x34ccf14e1cc5788b0f63645595a35c648c5)
cert_31_55)

set_option maxHeartbeats 8000000 in
private theorem cert_31_57 : ClosedState 30 238 (0x10000000000000000000040000000, 0x80000000000000000000007e4500170740000000000000000000) :=
(br 79
(k 5 12 0x19e0cb314bb0c52bc4b8a91be102538609b212a3147308d1ae558678a7049364ad)
cert_31_56)

set_option maxHeartbeats 8000000 in
private theorem cert_31_58 : ClosedState 30 238 (0x10000000000000000000040000000, 0x80000000000000000000007e4500170700000000000000000000) :=
(br 78
(k 6 14 0xc1196224cf13e182628c30c310227c458ab1765683646195a5386c9ae0cf18a30ccd1b2578578a72f432c628a712a26c3f8c91ae6d8d3)
cert_31_57)

set_option maxHeartbeats 8000000 in
private theorem cert_31_59 : ClosedState 30 238 (0x10000000000000000000040000000, 0x80000000000000000000007e4500160700000000000000000000) :=
(br 88
(k 5 11 0x418931562ec698c317a334c10c517a35cad0238af1365586d1a62ecdf)
cert_31_58)

set_option maxHeartbeats 8000000 in
private theorem cert_31_60 : ClosedState 30 238 (0x10000000000000000000040000000, 0x80000000000000000000007e4500120700000000000000000000) :=
(br 90
(k 6 12 0x5b8ad12e15a364618b717a6085f8c514e398bb1be17a21c3f89315225c4f8d91825586c89317a2ac538bb1a64e8db)
cert_31_59)

set_option maxHeartbeats 8000000 in
private theorem cert_31_61 : ClosedState 30 238 (0x10000000000000000000040000000, 0x80000000000000000000007e4500120600000000000000000000) :=
(br 80
(k 6 15 0x33434c4a8c31b61dc628a72f418a668d30f62f4ad0ad16e2bc1ec6d94e2544f9be06592e33c3b8a73346993a15a2bc428c913a2fc6595618a30cd90ad16e34c6d8df13a5a8b1)
cert_31_60)

set_option maxHeartbeats 8000000 in
private theorem cert_31_62 : ClosedState 30 238 (0x10000000000000000000040000000, 0x80000000000000000000007e4500100600000000000000000000) :=
(br 89
(k 0 0 0x0)
cert_31_61)

set_option maxHeartbeats 8000000 in
private theorem cert_31_63 : ClosedState 30 238 (0x10000000000000000000040000000, 0x80000000000000000000007e4500000600000000000000000000) :=
(br 92
(k 5 14 0x6c8c10c135c35c6c95e2f41966c92e2645f8a10cf17e5b8c903799e32c5f8c91762c4df0c11be5a8b3)
cert_31_62)

set_option maxHeartbeats 8000000 in
private theorem cert_31_64 : ClosedState 30 238 (0x10000000000000000000040000000, 0x80000000000000000000007e4500000400000000000000000000) :=
(br 81
(k 6 17 0x971726f84915e1b65a86b9563146c835c5c98a364c106189306a21c288ad17236cd919a2ac314cb1824e8538d72c4364548df0df324364c30c52d45b8b117e4f8b3)
cert_31_63)

set_option maxHeartbeats 8000000 in
private theorem cert_31_65 : ClosedState 30 238 (0x10000000000000000000040000000, 0x80000000000000000000007e4500000000000000000000000000) :=
(br 82
(k 7 20 0x36c5699a17a0e4368751721b63c86d8aa2ecdf07511217c4e87b1b66b86289d1522ac648fe1963146b8d92bc32c6b8bb0fe3146096e079364498db0db2f4628b710218a5789d29c1146d96a18a1f4448391361ec548df176204314c916e2d45686f8b729c9f09312a29c3e8b510e3344d8b734c37c538b515e3146d9620df12a364cd16e1b65e8cb18a2e427cb5162508b3)
cert_31_64)

set_option maxHeartbeats 8000000 in
private theorem cert_31_66 : ClosedState 30 238 (0x10000000000000000000040000000, 0x80000000000000000000007e4400000000000000000000000000) :=
(br 104
(k 5 13 0x1ccdf19a3144e8811722ac15619c4f8db0a22046b9be4a8d306d95e35ca50b914a5a8b3)
cert_31_65)

set_option maxHeartbeats 8000000 in
private theorem cert_31_67 : ClosedState 30 238 (0x10000000000000000000040000000, 0x80000000000000000000007e4000000000000000000000000000) :=
(br 106
(k 8 20 0x1b2568b918219e4d8df0df284284658871b254830cd91be4f8b50a91be2fc5a8c51fc2d45c8bf0b912a5e8d724c2e45b8c529434c3089f1be2d4348ad17a2946294e1b237c5e8ad16a3343d8a1172294628d72c43046b8bd17e2c44b85f8bd29c5a85c9421ec618c514a32c850b119e254284568b519a35c549161162687710e19a2d4a70df27c4b827cdf1fc528cb2ac36427c538850f619c3a8c530c4988b136304558d716234c9d04c8a912220c679be688b3)
cert_31_66)

set_option maxHeartbeats 8000000 in
private theorem cert_31_68 : ClosedState 30 238 (0x10000000000000000000040000000, 0x80000000000000000000007e0000000000000000000000000000) :=
(br 110
(k 6 22 0x678c532c33cb714e2045486d94a25434cad0d327c688c916209515a3446d9a65e8669462d46b8579822ac598b9)
cert_31_67)

set_option maxHeartbeats 8000000 in
private theorem cert_31_69 : ClosedState 30 238 (0x8000000000000000000040000000, 0x80000000000000000000007f2800ae4c00000000000000000000) :=
(br 85
(k 6 17 0xbd03a89117215c953444486592609732ccd07936407512e5e8d132c5f09533c4183c891142154374af0ca214698cf26c2e46e8cf06e9624d8851a617c419320ce63827cb10da22c5487f0b13443a89318e26cd5)
(k 8 20 0x1ba18621c418dd1e46c8324cb132314468d51b23444189719a518c70d90791b2548c727c186324448d928c6e8d118e33c6a8334cb0c33544188f18e3449f0790d127c6391a17a3446a88b25417a354648891a233c6689f22c339325c836479196324638324b91aa2a8324b922c498890cd17230c3a8d52f46894206199628c4198a1ba678811aa2643249b1260b918a354c93443546888111a26461942364af08f192314378d919a18e4b84b92226431ca30619961ac4b90e0dd1b231c378c932c25c669464f811c3c88d1a2658a30f625c618bd0d123c344811b25786e9520d108e4686f12e244578689423245f1aa04712e6e88d1022844788719a324628d526cb10628b92f412a628932bc4c85791233c4d86e93e0508c51324b8af10e5c89b19627c688892c4d3))

set_option maxHeartbeats 8000000 in
private theorem cert_31_70 : ClosedState 30 238 (0x8000000000000000000040000000, 0x80000000000000000000007f2800ae0c00000000000000000000) :=
(br 86
(k 6 18 0x31463992344668dd0ee20c4c8911421a24586c84b86f1ba3644988b3249b0cf13226c6e9a606b33c6e8d1116224639021a23646388923431c25c6394608e4f89b18a588688c719e33433c499362f4ab)
cert_31_69)

set_option maxHeartbeats 8000000 in
private theorem cert_31_71 : ClosedState 30 238 (0x8000000000000000000040000000, 0x80000000000000000000007f28008e0c00000000000000000000) :=
(br 93
(k 6 17 0xc51721a24d81aa5c8c922c499322f41925c8bd196588628b92845586295a06497232c618c515a26c418ab22c430b914232c628ce13630c6d18e19e354418ab172548dd)
cert_31_70)

set_option maxHeartbeats 8000000 in
private theorem cert_31_72 : ClosedState 30 238 (0x8000000000000000000040000000, 0x80000000000000000000007f20008e0c00000000000000000000) :=
(br 107
(k 6 15 0xd118a1dc6e97628c658d91921965e8344318992f4648650e627c618cd1ba31c6295a0c92f43b8a313627c3a8cb18a364af)
cert_31_71)

set_option maxHeartbeats 8000000 in
private theorem cert_31_73 : ClosedState 30 238 (0x8000000000000000000040000000, 0x80000000000000000000007f20008a0c00000000000000000000) :=
(br 90
(k 5 10 0x1ba22433c6a9a21863344c8892c46286897a15a2e46687b186314c90c935c67)
cert_31_72)

set_option maxHeartbeats 8000000 in
private theorem cert_31_74 : ClosedState 30 238 (0x8000000000000000000040000000, 0x80000000000000000000007f2000880c00000000000000000000) :=
(br 89
(k 0 0 0x0)
cert_31_73)

set_option maxHeartbeats 8000000 in
private theorem cert_31_75 : ClosedState 30 238 (0x8000000000000000000040000000, 0x80000000000000000000007f2000800c00000000000000000000) :=
(br 91
(k 6 18 0xd62443187b1ba30c458bb0ea1725086e98a18a2f8b50679a624c3988719a3442e4689462d4314678a91a65785c8d32541e4699425e8324498af344318870d1284618c526c6b83246b8f26c8b3)
cert_31_74)

set_option maxHeartbeats 8000000 in
private theorem cert_31_76 : ClosedState 30 238 (0x8000000000000000000040000000, 0x80000000000000000000007f2000000c00000000000000000000) :=
(br 95
(k 7 20 0x1ae4486b18a34cd1186578c719636424c6c8d118a31c6a9461b2344a904b946354549220ae3246c817cc325c438d504a972698c518e5886c8cb1a23544586c8d12c422c668ce31c224548c719a364991ae558688d510e2ac498d718a5d830c672d45b8b3)
cert_31_75)

set_option maxHeartbeats 8000000 in
private theorem cert_31_77 : ClosedState 30 238 (0x8000000000000000000040000000, 0x80000000000000000000007f2000000400000000000000000000) :=
(br 83
(k 7 17 0x2844989116a33c5e9a23642f46a8339421f40f24993e364459920458d215441859132688dd146364d70dd0be1b4b709b0c922c638dd2ec1a2558c71762a46c8c916e5f8668d11922dc4f8cf34c1a2354c90d134c588870f635c508dd1b2578b3)
cert_31_76)

set_option maxHeartbeats 8000000 in
private theorem cert_31_78 : ClosedState 30 238 (0x8000000000000000000040000000, 0x80000000000000000000007f2000000000000000000000000000) :=
(br 82
(k 8 22 0xd732c648dd0fa1965784d87710625c3d83a95e22cc5022cc93143f8d927c19cc70d91ba2acad14e0932f45686c98a2bc539422dc2ac6b8dd1925d85e86489f1766589b12a3745b8a734c32c32c6c9362ec468629a633432c6285718e364a106493e4785f14e588648a70fa2ec6b8b116e5f825ccb0c21cc638d909717e518831762045082ecc927c158ab1522b42acdd16e5c8374bb1923145789f142364638cd17e172559aa0559963546e89f17e13e5c8ce5a8b3)
cert_31_77)

set_option maxHeartbeats 8000000 in
private theorem cert_31_79 : ClosedState 30 238 (0x8000000000000000000040000000, 0x80000000000000000000007f0000000000000000000000000000) :=
(br 109
(k 7 21 0xd112a3146a8bb0cd102548d90cd28c1e4458d31763146a9421a62ec5085096233ca70d511634c5d9560c7314298830e62c44288b1222ac5d8a90752fc5194a18e2244286487d2941e4559021564c88d1620f2508669162a45d8c31a25682644987533c658b11522143d88114210a4782b94a2fc23c679a228c558d92bc1f4438a118a33c5d8a71a65b8b3)
cert_31_78)

set_option maxHeartbeats 8000000 in
private theorem cert_31_80 : ClosedState 30 238 (0x40000000, 0x80000000000000000000007f0000000000000000000000000000) :=
(br 111
cert_31_79
(k 0 0 0x0))

set_option maxHeartbeats 8000000 in
private theorem cert_31 : ClosedState 30 238 (0x40000000, 0x8000000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
cert_31_1
(br 112
(k 7 24 0x12621c28cbf1922ec688c51b630c5b99a0791921bc8517a32c4e8a31061ec748628b72bcc10238811362dcc127c558b90ad19621c668c10da2a45c8971062843d89314626c5e9b210e29cb109d172304558c31b65a86d8688db2bc32ca113617636cad0c11b226c568d127c2ecb72941966c8fe2cc314378ab1666e8d7)
(br 108
(k 8 26 0x1a626c2f8731261623e85892233417c488bb0fa1d2668748dd2c4990748cb12e2ac4996a1223a49919a31c8705f1361822647517e32c850448c71e4df0a719e25c6f8cd17621c5f94219234c3e88718e25c508dd07710e31c430c716a3f82c4d324cad06e8ab304a30cb19a2d43289b142264498c708713e37c498cb2b42d466912374a50658f23043d8e93542fc488a314e23c4486915a2d46e8e919a2943d8d327454815c6a8c711e3c89d1821921925d85d10e3a4678a928419a3c89d0b625c931961965f84d8c11422fca71465b8638c112e2845a8cf0bf19e3e84b94a08f304528910fe1c43e89718e1943d89319e2fcd3052942334638ab19e5d8749ba0bf1e4df20c19e608df0f62dc5685a9462a42b4549363a4bd0438ad162354319963346e8bf1460e932c9d0bf1cc67821c5f8f2304ab09d284354678c724cb91660bf2dc4884713a2142dc63926688e7)
(br 104
(k 7 26 0x508991d232c528db11a1d22fc4188d0fa3142dc911322c42bc7387327c3285794a30c39c9d0a7284cd04e9422fc618d72ec09f18a7386f14e184748bb136294c12ac1b62b87f1462c4618bf06e19c5d88f0c1274628d72a4648ad0cd14a5c85c9c60f236cd51ba0dd17e2c46b09b1643285f8dd26439c4987517630c4d8dd1f4478518bf14a274498b1176558d715a38cc7)
(br 110
(k 6 16 0xc331c698488a117a3547195a08928c698448570d234c910b21125b89b15a1ce3c8d53042acc90ab3a4588b3)
(br 107
(k 7 21 0xcb17a18a23c9916e1f46d8cd0cd18a3a4910a50e92744b8cb2b42b4538930fa2dc628c311e3346d8e20e92b4558c51b6334638f239c3a45e8ad0f62443289d0659be528af18a3346d9120ad11225c539a63a46389113a1225d8cd1b6408cf09718e294618b51462743e88f18a093132698c72ac5389b1ce3342d44c8d308e2acbb13e588618890af1122f45892615a398cf18a2ac7499206116a2044898e3342d4a31b619a5789f1565c8b3)
(br 60
(k 8 24 0x13e6583085d1122b4478e72845388d1360549aa32c478ad30c5b9be25c1b62744c91e1a4538df087102264548631ce29ca10d525c498e333425c438650d61be528669ce19628c618d51d439c630588c30842c8751225089d2e430c4e8a90fe2bc37c6b12629c518b912e1827397a1be25c4e9560b137c668991c627c7397e1be304718a31722bc5598a06b334428bd18632ce902bccd1aa39c588a926c568c506695e748910df2e45f8bd1c62acc90a31926786f8e90e319e23c690530d626c6688913433c2c469136294850a530c7386795a1be648314df15a5e827ca50ab21c3a8e71d2659a618234c4b8bf1d233c24cc90648e7304699520a534c6095a1ce38cc51865d8c7)
(br 85
(k 7 23 0x354678db03188d0be2246d96216221c6d922264d30d3182264518d5106638428910e625c518d53a41aa24c678db1d22f87526c1b632cc11a657834cc11d22d4bb0d315e4e8bf0c110636c4c8bb17e1827494a0cb2c4638e916a6f8358cb10e20c7385d98a2fc588d51be508158450bf37c4d8a11d25c832c6f87118a39c5f0d31be508870ea38c38c6294629c5c8e92f45984789b11224c628af13e2cc718d517e2e4c9)
cert_31_8))))))))
(br 117
(br 113
cert_31_13
(br 112
(k 8 28 0x18232c4a8df0ce2f45a8ad18a3543544a8ad1922d49f1ba1ba3142449b1322b4b70bd1823245d8cd1be33cab0bd2fc33c5e8930ce2745a8c50a92dc6e8d91aa2b46590a1562b45e89d18a19e5b8b1284374648cb17e2b45e9a61a627c5e84f89d24c3c8991b25784f8b718a1743787b15e618304af13e354558b519a364618bb19e37c830cf17633427c5d96e2fc5e8568bd16e5785d8cf37c810678cd24c618791520e61a88906190a4c8dd15e1be418d31761ba27c678bb2ac6c94e18a196578a70af1ba34c4f8a715a5b8658b714e618ab05892a5f8bb1923f82dc498190e218c6698a2545f8df19232c558c313e354408d928c598648bd15e28c568b11762a46c8b52e424c428a10da2045e85d8bd29c5185e89314e2c4698812bc6f8c91b22cca5)
(br 105
(k 8 24 0x5c8a117a36c1e4508db1d2408314b915e22c688c71ce3545491a10e1fc6d8c311231c5086391a588608c71622e4688e929418a578c70e926c4786891a22c738cb0d118a498a91122c4ad0c70e91ce36c688b918e5783d8891421dc548db21c4686a9164a8608db1d223c678608c7354ab06d98e2f42b8b11962b45486d90e0ee4493215a3146888b1962acc90670ee254648e71223a4458db19e5b8314c7093254448851322dc7388b35c374748cf1ce35c20c4d8cf2c4688c91864f82a4589aa23c314679821d236c7392a18a6b86b9321ae31c6095619e39c9f0619aa39c688e929433c7496e538b30a708e1dc658b718636c358bd1ba33cbf)
(br 110
(k 8 26 0x6d10e28c578590ae254358df1a214228c6f8d10ee32c319161b63446c8fe0fe2643b8390e237c364471a24485a8bf1b23449f0d124c24c6687707f254238df16a36430c9f29c12a3a8a119a2642c48b1823446d86094e15e5293a08b10224c6a9963446d8af26c3444f9720458c332c6a93a5b8538930fe27c6a88313637c5c8d92a43045f8870c129c5c9561323043b8af1260bf1143c8931a22ac5c9161b62bc5184729c2aca10a72a4bd0a50c626c6a8a70a730c548d909b2ac354b731417a3a8418c312437c568d12845b8b5172638b3)
(br 106
(k 8 29 0x2b4748c72d45d8e70488c70f61ac4396e23c748c21362dc7102b42b2dc7f0531ce1fc8d0b50fe2bc4685328431c3343c8a50d23243586d0e231cb71ce22819c278b526c3f85d91a31c5286d1f42dc578d91624a88b1be1763649905316a22c4188f0b72844d8991d237c6b95215a2646f8e92f43a44a869176364738df15235c648c73141f45d8df116314324950e724c24ca113211a27c5d8b52a4ab0c51361ac558df17a24cc10e709113a2ac628a112a5788314a264458638af23c749a205693e314791161a4388a515e284638639a218e2ec6c8cb2042ec9905516a548c11be618344e90ca1dc4786b162284344950fa1a27385598a18a618d91964285a8bb049244438651622544f87d0af314738478591562bc5e83924c2d4a90e73343a43e8a519a2ec329861ce3146196e538b3)
(br 85
(k 8 21 0x214304cf1b21ae22c568bb1323a46c8d123c3f8bd08b1922f46d88113217a4a87493a23c688d92bc1766b90e10a1dc6b8518c61a25e87f0a921c2bc7d2fc16a4e86099e2e44a87f15a3346c8a91764f8568bd0ea3045f87f1b633c5d9ce116304568990ce21c39c8518a19e5789f2843446788912626c5089f0bd2a45685e9763a46d8d737c598578df1ae24c468e717a1846787498a17e508628bd1925d8b316a6386385e8e73445a8d718a33c17a6f926364478db19a19a4c89d0cf1322144f87310e26c5a8e918a1a46f9822cca7)
(br 84
(k 8 23 0x658ea22ccf16a1b220c95126126254d111a36c2fc498691962444197a3242ecc503e8bf32c688a718a2ec618db39c176678d11b630c629722b42d44687912a1645d8c918236c568911725b833c5a8bb2fc5c88710629c4883e9ce0bf304d113616a648ad27c16e4a8bd1062e4688c512626ca505b99e17230c488c113e6588d1b62b4688e70db21c3b8c51060cb2fc7397a508b30db1923444a8c50b130c568bf0bd1ce2c465895186314678b7172278b31d26f8d7)
cert_31_22)))))))
(br 116
(br 110
(k 8 28 0x2b0f20cb1c4308728cd17e288b1114348728f630c6b8659b20bf2bc658d921c22c488cb21422c5f8911621ec6190617a32c6c8d7186408669c20ea1fc7088b19235cab0e51562dc548c51923849b0d929c364668b718a254548a71ca384b505b9ca3346b8d913633cb90578e52dc5f8c31b217e1c4418b73144d8b90d92ac5a8b114e3849f15a1922c4438bd17e0ea558cd13a2e45a8e130416e2a4cf1962c45e8a713e294568c11b2508438d736c598d5)
(br 109
(k 7 27 0x5f8d30c526c4b8a70b71721b4991120f21cc6588b1361fc4b90a0d93145f91a0fe2745b92a33c5e8e115e15e32c628b91362fc7088f2c43545e8750d92dc709021a65482e4d92b47187099210a364678ad17a5d8d706390a2f46b82548d2bc35ca91b260825c6a9b23046b8e11c65282fcc11a62c4658d91aa5086b86b97225c508a50cf22c588d51c2518b3)
(br 108
(k 8 26 0x3949b0fe1863d85b8d31dc20ccd11a2ec6a8274b71aa34c468c321c1ae30c3986111a3345f0f232c7291e0398d71a630cb718a5287b1822346a9221061dc4488f136394408cb0d71a62d44d96e09b2dccd17635416c4d8d51ca2d45d9724f8468d731c0d717cb909f16a5d8c704189b034b709d16e2e45286b2f46892e1ae3344f8e5122314638b72641aa31c8f08f2344e8638fe18e3345d93e394a10b70d730c63835c15986468c517a16e2e45a8c50f64f8d528c1bc5e8cd1aa25c478bb1ae5486988d16a0d62ec4c8bd11a2f85296e1822f49b0f616e4186b92214a30c970a518e2347294216e518a929c2644686f0f627c6286394e394398bd2b432c3a8c11722ec528971062a44d88f1ca2f4518d12ac34c4f8d518e2ac548638451521b45e8ea284688e52c4598e7)
(br 107
(k 7 22 0x2bc5a8cb15a1964f88b0d334431c8109d22413615e698992c46892a1166786087b13622c438608c727c678b529c11a29cc7192344ab05f11627c678d516a518344c11621c46a97e1162fc4e8e70ee2545188715e2ac678d520c2c45189d14e528b70b113e20c518ab1821846797217271833c8b1a22c44a89d14a5e8b3)
(br 105
(k 8 24 0x1aa3345087f1221aa3a86691231c628688cd18a1526a8e12343345b88d15e31c6292a18a3544088d13e1d44786294e18a448e116e528688bb18a31c4b88b12a17c3c8a51421ec3849f04f152344528e1234ad0c715a20c538950ad27c628c31c2354b50c71aa15e328970d529414e0695a18e354b526427c618ad19e2fc29c5d8a909a1ac318c5294709821ce33c5388d1961aa29caf18a3846093618a254668d111e2ec4c86593629c32c6694a304ab0c71aa18c528cf0bf19e234708cb14a2d48704689531c528fe22c6886b0a517e2d46793e25c32cab0cf26c6096217e25c4588d0e72ec4a8cb156314638b714a17e4c8638972c4b90558b93146786a8ab0fe2c454881234354a703b1aa268128491e427ce70b90de25c618e722c284951c22942c4678691062947095a1ce354b50cf132384588a5224314d1196428e5)
cert_31_32)))))
(br 115
(br 107
(k 7 24 0x23c4f9823343e87312a2344084a89f1a230cb10cd1a223c890bb1c2314498771022545b8cf1a22ac2d9220e116232c6198242816cc119a24c418cf17e4e87f06899a4b86686d13e2447095e28c718658b715e2b4304568af1264a89f1c66981cc608ab224368698d11f41d8bf18a384518972d4598db)
(br 106
(k 8 22 0x32c5b9a61cc668930db19a2ec628df2e45082b4539a6334810cd14e24cb10cb15a1fc5f8791722846294a17233ce11ba1562444589311e196384790cb1444387094e17232c668e1234508628cb2946e9520cf34c2788b18a5786993a083152538b71c224c628b917e144314730f22bc508df1ba608628a716e2e4418bf102284314538a11062e4c115e0cb2a4ab27c1a6538b118a36c669920791362bc628db37c1f462879172384c119219e698cb2142543c8bf03e1842c8a9172688b3)
(br 105
(k 8 31 0xdb1923346087b11222c5d8cf08b1925688119607b2843588b17636c658b925c0bb1b6508ad2f46492224c6885e89512e344648db2a416e5089517633c4787f1b625c8308919a3445489317612e6391a1923044689719e2043346795a37ca706491e17c3588d0f22446586495a1a2448bb10624c1924a8bb29c32ca91be2e4a505697a344548cf1761dc4a8a70bd11a668db2ac254568590cf152488bb0bb284528db1925a83344988b2b4658bb0bd2d44a8a71b637c9b08d16e2e45a84786f1724a822cc90d6488bb0fe33c254a50f220c559c616e3445286510231c19a4099e38c558df2bc284658ab1521524888d14a22c33cb518e14a418af12e36c8706d8e32dc568a71821a236c679120db2dc6088911a33c3c8ea30c658df21432c3f8af0ee2ec418688a915e2eca5065156204a71362d4304c919e37c294e327c598e5)
(br 104
(k 8 27 0xc91722743986489f0fa274678af0f23849b0c122c1a4648f617e384830cf17e4682d4cb11a478394af17e2d4668c116e5185b88f19e384910bf18e26c22c7096a2dc2fc708af1442fc638751f431c6086915e1d44d91e4985a8b71923942d49b10622c518e108f1c25794a0c70ea33ccb2c41e44e8cd18222c678b11c25084d8bf18e2245a8659261cc5185a94a23431cb10b5146478e12ac27c488af1062045185b9ca3343948d1562fc678b129c32c558cd0cd1ca4f8708b9106518c91423745385597e54831cc1314244518cd1723242f87f13a2fc678e12f4598db)
cert_31_41))))
(br 114
(br 104
(k 8 26 0xcb1c257833c7910231c2d8e126c2dc7f0b71c22e4268d51625186785895e354830cf1723545b9520bb3545686105d9aa398a913628c6f8cb16e304930c9102354a704d8cf1066b8b723c29c6689b1c223c588c519e4682644988f1366f8a716e2346b8c319e3348b02b8b714e1ec4195e0c71762a4cf0f637c498cb26c1266386d102348c119a384a10b90fa31c708bb1260cf37c690e12044a88d0d635c5488f14e32c608cd22426c5c8358c515233c5d992384136418850d631c648e12044785c9ae1925383a8813349f0658921d432c708be1cc4d88d0c3314418cd11e29c384a106598633ca91720e131c679623549d09f19626c538cf16e35cb50b91822d4548b114e1be4988b1926e835cc316231c35caf196196648d506598629c5893a196508b51c21c2324b91ba528b309b1ae2c4568b311224c30ca5052982398a30d725430c518cb2344c8a118a374d9)
(br 112
(k 8 25 0x37c36cbd0bd1623548712e29c628cd06f8d518229c93146284142498fa14622c6f11a0b924c508cd1522349518a03f24c3d8c525c162318790a628c3387b0de1145386b0ee5597e07b2fc558d71b2314438db2d4284428bd0bf2bc5185f94e1d46c9021ae1264a86b9161ae5888915a2bc6c8db1363147f0db12617c5e8cd1563549d08917a30426c770b92044b8990771323045a8ad10e4a84b95e2fcc30608ad30c558d50a118a30c448a71525f8b51be4f85c85c8a11525f86f1861dc304ab1b23144e8a53241365e86a8b512e4982b44d9721948514e14e1b65e8952042045c8c52bc2d4568c51aa4f8668c526401a6a8c51be5096e1ae29c6186091a22c648bf1363144b89d1321be2fcb90c111a2f44b89d1364989f16e5d8b3)
cert_31_49))
(br 113
cert_31_54
(br 112
cert_31_68
cert_31_80)))))))

end Case30

namespace Case31
lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 31 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 31 238 s :=
  reject3_sound (by decide) (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 31 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 31 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 31 238 s :=
  branch p h1 h2
set_option maxHeartbeats 8000000 in
private theorem cert_32_0 : ClosedState 31 238 (0x440000000000000000000080000000, 0x4000000000000000000000000080200000000000000000000000) :=
(br 83
(k 6 19 0x186274598c11922442449f0d7186438d91be2dc30cab1aa2d43246a8c11be3e86197e3142c4608d11ae508508e118a30caf)
(k 8 25 0x5289912a23c569660c92cc8709d0de334528f635431c598e122c08730ccb1b2344830d91a231c6588319a3849306f8d130ca904899232c32c6196a1ae2d88d09320c408e12bc2b4408b51a21c2498688f620c20c5a9163346a8d927c2945a88d0ca3645989d12a354458c7066324324810cb1b2204311c25583249f10631c528cb1a22a46f9820e11a224c6395a3546f864916364408cb08112222c418a510a31c6695e304182214638930ee2741d86f1243248b2ac7d06b8e131c6f9620c92ac498831122d4458771a2384568c11522c4669420b33846886f0f2254658af13e1962bc731161aa32c4c8c120c5086a8e12ac6c8df2dc30c5c8e10462143d88b156156384810c32a4588c117a5185187315629437c7b1aa1aa408cb06595624c668e116e2a4a118e2c4bf0cb0a310632caf0f62fcc5))

set_option maxHeartbeats 8000000 in
private theorem cert_32_1 : ClosedState 31 238 (0x440000000000000000000080000000, 0x4000000000000000000000000080000000000000000000000000) :=
(br 93
(k 5 12 0x1421ec4a8bf1921c224c5f87b1cc5b8709561c2618c50ab1c2264348b32bc14e708ab1862fc9f)
cert_32_0)

set_option maxHeartbeats 8000000 in
private theorem cert_32_2 : ClosedState 31 238 (0x440000000000000000000080000000, 0x4000000000000000000000000000000000000000000000000000) :=
(br 103
(k 4 8 0xa9294638c31462dc628d7)
cert_32_1)

set_option maxHeartbeats 8000000 in
private theorem cert_32_3 : ClosedState 31 238 (0x400000000000000000000080000000, 0x4000000000000000000000155a80407e00002000000000000000) :=
(br 111
(k 7 19 0x12a10e314668b7166508710cb24c32c770c913a1d4638b71663348b0b3244334578bf36c2847189515e2dc5f8c919631c9b0c719a2246a8c91b626c629621665d85a8bb16e224598af1b64f838c648d524c578cb18a418658931b626c648bb18e2cc469021322ec6288719616630cb90b52246487318e2c47f)
(k 8 22 0x4385b3542ccc91a22d45d86893a1c45c86a91e264498e333430c5c8e30b71c64383546693226c428bb12a1ac598e72fcc70b318e32c418bb1ce3242cc39ca11121423c85d8e32746396e06696632ca116a26c4787118e15e284b713a439820b73042cc6595e1965c8c91aa6286a8d10570b21b4478950ee34430caf1322e4498e3334638304cd18e1c6448811222646a8d11667382cccd314658bf1f40b32dc6a99a192176314cd16a39c658478c5344c11c64f81a2284cd2ec488314c132c2ec9b0cd30c5f86698e58830c5d8b7284498498791424285d9222544c8cb15e27c3349b17e39cdb))

set_option maxHeartbeats 8000000 in
private theorem cert_32_4 : ClosedState 31 238 (0x400000000000000000000080000000, 0x4000000000000000000000155a80407c00002000000000000000) :=
(br 81
(k 7 17 0x89089176288608ce2444c99a16e2ec598db39c718718db2d4314669be1ce2d46d93619a344488db13624cb909b0e6204718c51665f8264bf13a21c598df19639c5b8e3182638688b917e1be3c8b530c334608c71c620cb1)
cert_32_3)

set_option maxHeartbeats 8000000 in
private theorem cert_32_5 : ClosedState 31 238 (0x400000000000000000000080000000, 0x4000000000000000000000055a80407c00002000000000000000) :=
(br 116
(k 7 22 0x598bb3346386691624431c448912bc31c6a86390e12232caf1a24e85a8c51a22ec6398209b122284af18a254354bf1122743b8d118631c850b50d52bc5c8c31964f8db057893334618db28c5882dc488c1334688bf18a30c658db20c304639020bb11e1dc4a8870e21444d8c5146668c11a232c618c71923f83045c99a31c5f8c319636c7d)
cert_32_4)

set_option maxHeartbeats 8000000 in
private theorem cert_32_6 : ClosedState 31 238 (0x400000000000000000000080000000, 0x4000000000000000000000055a80407800002000000000000000) :=
(br 82
(k 7 15 0x16a3342647193a37c38c6585097e21c3e87124c1862dc578e3334738bf36c17e6f8e30ea39c6189d1b65c85f8c318e39c3f9620af16e418710c61cc488df18e2e46d98219a304418af1ce2fc3c87f1c6628578cd18236c588bf0db2d47393e0b7334e9)
cert_32_5)

set_option maxHeartbeats 8000000 in
private theorem cert_32_7 : ClosedState 31 238 (0x400000000000000000000080000000, 0x4000000000000000000000055a80403800002000000000000000) :=
(br 86
(k 5 14 0xbf16a30c4e8911363a4648b937c294738911aa30c22cb11d2638638c5162518d10b31c62fcbb)
cert_32_6)

set_option maxHeartbeats 8000000 in
private theorem cert_32_8 : ClosedState 31 238 (0x400000000000000000000080000000, 0x4000000000000000000000055a80403000002000000000000000) :=
(br 83
(k 5 13 0x5d9923146886495e28c5a89b172608688c331c6d84a8b713a28c5d8b318e36c5a86d9423a4df)
cert_32_7)

set_option maxHeartbeats 8000000 in
private theorem cert_32_9 : ClosedState 31 238 (0x400000000000000000000080000000, 0x4000000000000000000000055a80402000002000000000000000) :=
(br 84
(k 7 17 0x598e30b120c1666691e2d4628618e72ec36c5988318a24c468d5116568638cd2fc37c568c51762449f0df19a23c6286695e2fc5b94218e39c6a9a2091334688bb1b6748578cd1d22ec5886f1022345286d93e31c6f9820d537c668e91a230430cbb15e31c37cbf1624d86f8c719a304a3)
cert_32_8)

set_option maxHeartbeats 8000000 in
private theorem cert_32_10 : ClosedState 31 238 (0x400000000000000000000080000000, 0x4000000000000000000000055a80002000002000000000000000) :=
(br 94
(k 6 19 0x2cc6f8951b60a93346f8e320c588931960b137c5a89115228c638e71b66182dccd18e154609360b11826693e2b4334e906d87933473972314688c90c319239ca7)
cert_32_9)

set_option maxHeartbeats 8000000 in
private theorem cert_32_11 : ClosedState 31 238 (0x400000000000000000000080000000, 0x4000000000000000000000055a80000000002000000000000000) :=
(br 85
(k 7 19 0xe716614a6d8590c20c25886d93e3a43a4d10db1962949d0d122c32c6d95e2141aa4888516e2546d8438c32c4244a71c61b62648313619630c9f1d26f8344438b32444d8bf12a1d232c5f8932c44c84894e2f4c70c115e29c2f88b18627c418e31b65a82f4589be304748db0c117a5b84f8db16a738e317e5185b99218231c6188516239c718df0c92d43246893e36cbb)
cert_32_10)

set_option maxHeartbeats 8000000 in
private theorem cert_32_12 : ClosedState 31 238 (0x400000000000000000000080000000, 0x4000000000000000000000055a80000000000000000000000000) :=
(br 61
(k 8 29 0xfe2742187711e26ca110a24c5189913e1c4588d11c60618cb2845c87f19c4e85c89b17e154870c317e4589314e27c518e937c37c668c312227c1122a4cd3a45195e0bf3346f8811c632cbb0991aa2c4528e31662ecc70549be6d81be3388b1722ecbf11a14631c288991a22ec7186a98636ccd1bc17e3383a49337c688344cd1be578cb0df1222bc2745b09223c4f16219a5d8e31462b48306592226c578c314a1862fc418e937c5d87194655821c5c9be62831c558bf344598c31962ec718ad14a29c628db39c13a19c3486f0e6294328b937cbd05d8e3234478811a227c38c5d9062946d86d8de2ac6386394e2c42acbd1be608508810b91ac4c89d12a29c5586f8ab2ec3545c85c93a29c429261aa3a4b11c615639cc10b912a4f8ad17a344c9)
cert_32_11)

set_option maxHeartbeats 8000000 in
private theorem cert_32_13 : ClosedState 31 238 (0x200000000000000000000080000000, 0x40000000000000000000004b2a85503c00007000000000000000) :=
(br 81
(k 5 11 0xb3374648ad1263a45a85f9a21622cc7493e1a2668bb)
(k 8 19 0x224688d515a2d4264508dd2ec26c4c8b51662b837cb30b32ec5a86f8bf31c6b19c0cd1aa598c92dc6f8c315a21c5a93a06a9662846488f15a37c2cc5710e2d49d0d51be1266882ccdf204204630e91862d46a8ee3742b4c719c4306497631c618891ba18e49820c499aa26c478bb10e2645f8df1126895e09d21c32c6e9d21a2274c90d51022bc6188915a498cd22c274638c90e919a37cad1422fc0499126a98637c5d89b17e324b30bf1d2334d10ad186224688690d5284488c72bc9f0ad19631c31c428bf15a324df0ad18c748930e92042246e8bf19a4d8658cd234354308df1924f96218e334658618c71ba21c4b96609719a6e8c72c4354bb0d51d22743a8dd1122844c8b111a578354b30d621c5d89918e284b70b11a23543746a9762dc749be3247f04d8731161fcb715a116438931a23746184e89917e5985b8b525c3a4658d513258844871102234598911621849f0d52ecd9))

set_option maxHeartbeats 8000000 in
private theorem cert_32_14 : ClosedState 31 238 (0x200000000000000000000080000000, 0x40000000000000000000004b0a85503c00007000000000000000) :=
(br 109
(k 6 16 0x1923341d4618910da1c46c8d11d25685f8dd12e4083888117e45837c67116448578d91764c837c8510e2ec9d0dd19a508b7)
cert_32_13)

set_option maxHeartbeats 8000000 in
private theorem cert_32_15 : ClosedState 31 238 (0x200000000000000000000080000000, 0x40000000000000000000004b0a85503800007000000000000000) :=
(br 82
(k 6 16 0xd93a46e9662c42cca11462d4578df1922b42b4368df1d23644c8b736c4083697e0b1186568a1136194438b716a2fcc7)
cert_32_14)

set_option maxHeartbeats 8000000 in
private theorem cert_32_16 : ClosedState 31 238 (0x200000000000000000000080000000, 0x4000000000000000000000430a85503800007000000000000000) :=
(br 115
(k 7 22 0x162598890da1dc508c318e36c2ec368a111a19c4e8d616e2846d8c90da31c618860da3242bc4e8db0e22c85e09d164368c311223c3249915c668bf1a21b6344b502b28c0e232cc709617c4189d1b6568518a110632c5988d1aa1aa4e86a85f19631c5a88608d3244e8d516a2b86395a16a448244cb15e36c638a12c481027c1d32c6d8a11022ec6a8b719a344648fe1922fc5789d186354a5)
cert_32_15)

set_option maxHeartbeats 8000000 in
private theorem cert_32_17 : ClosedState 31 238 (0x200000000000000000000080000000, 0x4000000000000000000000430a85503000007000000000000000) :=
(br 83
(k 6 16 0xb71961aa598430871b66189302b126418e914a1ba6c86c8db2d43445a8db14a2ecbf0d11862ec658db1b22fc9f0cb17e20c618d913e588588b51a236c6188528c2cc578db16e20c5d8bf18628ce7)
cert_32_16)

set_option maxHeartbeats 8000000 in
private theorem cert_32_18 : ClosedState 31 238 (0x200000000000000000000080000000, 0x4000000000000000000000430a85103000007000000000000000) :=
(br 94
(k 7 18 0x1dc4389b3446d84c8b11b253819c2b2fc6583444d85f19c4588d13a74837c648d113218c2b0be2cc6587388d10e5d86d922388688c9196334930e71aa244388c91963649f04c8c939c438971be1fc498e91a232c4f8d51765685f8a70d23645994a09922c388d10d11b65a82d467244428970ad3646a9ba0991be39c6704c9b639c348931963745391627cc7)
cert_32_17)

set_option maxHeartbeats 8000000 in
private theorem cert_32_19 : ClosedState 31 238 (0x200000000000000000000080000000, 0x4000000000000000000000430a85102000007000000000000000) :=
(br 84
(k 7 19 0x30ca721c598db11e26c2e8cb0d61ce36cb117a37432c6a95a16e7493a0922dc5f8b514e3745e83740d3a42fcd10c316e6d83545f15a36c5e8c339c8b0bd18e2fca504e8df1ce244d511e3a45b8b317e2ec638db0b3374a1)
cert_32_18)

set_option maxHeartbeats 8000000 in
private theorem cert_32_20 : ClosedState 31 238 (0x200000000000000000000080000000, 0x4000000000000000000000430a85100000007000000000000000) :=
(br 85
(k 7 21 0x17a09d3a46d9662d4264668d92b4688830c715a4488f0c71322146c8b716a274dd05b9b22ecbf09317a2cc6d8e91326f8344bd1b22145a8db1be4f86c8bf30c2b46689f11e2dc5f8bb1b6508284d510a2fc6e8db1b2234af0b717636ca30bb1062cc6387116e2d4668db39c2ec6d85e8bb1b64e8990d12fc7394e16e3542585b9d217e618910bf27c5d86e94231ca9)
cert_32_19)

set_option maxHeartbeats 8000000 in
private theorem cert_32_21 : ClosedState 31 238 (0x200000000000000000000080000000, 0x4000000000000000000000430a85100000003000000000000000) :=
(br 62
(k 8 21 0x18e32c5990e0b51863388b15e32c548ba374354598af11a2647386a99616a538d61962b4bf07f0b31262bc458ad1aa658c30751aa6e89b06e91627c6397e1ce30c638dd2a4b10659622d4738d11565185f8b51ce2a4a506e8ab17e2b4638d519c2cc348c722c5297a12e374378c315224c688618dd21c428b513a2942cc6593239cd90af1a22746c8bd1ba6d86a84798e36c32cbd1a20d52f46395605e30ca70ad2fc2d4a30569862fca53a40ea364af166354528b517a27c39c8f19617a32c598d524c5f87389110a354b10cb11623c348d914a4e8e9156648738b51a210e3744b8d12cc4986d0672f47486889f2ac27c5994636ccd)
cert_32_20)

set_option maxHeartbeats 8000000 in
private theorem cert_32_22 : ClosedState 31 238 (0x100000000000000000000080000000, 0x4000000000000000000000607a88900e00006000000000000000) :=
(br 84
(k 6 14 0x11224c3699a394718d5093162274738d52bc38c9b15a2ec254468871262844e8d11ca6083f8af0e532c5889b12e344568d530c33449881182354c5)
(k 8 24 0xb711e448c918a2d46586d1c66681cc668891c64e9ca1366a85b80f05e9963248307296e39c5d8811c62b8668369961ca5d88119c0f2669c219a2884d9aa344971821961c24b842936274739660e13343a8d10851ce648c11021a2468d52442cc45897102214488c10e52ec6a9261ca5886a89116e23c468b31626181c20691e30c458e318216a3242ccc125c38c618cb2c423cd508d16238c6a88b18a498728c11aa2545a893244304718e10cd1ce598b11aa4d82cccd274af0708c51ce60825c5996e13a418c1126668478d1244344b51aa176196668d52bc718668c5106344409ca2c49f0e50e51c6578bb17a30c6888f0b31861749f1aa56826c708b51a239ccd09d19a3545b9ca30c39c718b5126274729825082ec568d511a0ce688af1ce38ccd0d517630c649ca15e39c5d8d13040c339483102344668cb27cab))

set_option maxHeartbeats 8000000 in
private theorem cert_32_23 : ClosedState 31 238 (0x100000000000000000000080000000, 0x4000000000000000000000607a88900e00004000000000000000) :=
(br 61
(k 6 18 0x3242a4509762c45e8e113617a5582ec6a99a3947711a0cb2ec718e127c4782eccd18238c648e139c0ce658d51ce26c708c11262c4af0cd1aa2ec6486f11a23c394af1c239cb308f11a354c315a1ca2ccc5)
cert_32_22)

set_option maxHeartbeats 8000000 in
private theorem cert_32_24 : ClosedState 31 238 (0x100000000000000000000080000000, 0x4000000000000000000000607a88900c00004000000000000000) :=
(br 81
(k 6 17 0x738a916a3847199a30439c448e31a24b838ccd24c1643c8810c222c688631525e8c516209d334608891c6558628d13942ac408b51ce38caf07291a23c5e98616621c488ab15e2c4718811ca30c9f)
cert_32_23)

set_option maxHeartbeats 8000000 in
private theorem cert_32_25 : ClosedState 31 238 (0x100000000000000000000080000000, 0x4000000000000000000000607a88100c00004000000000000000) :=
(br 95
(k 6 19 0x304cd1ce19a39c5d9521763c8618e11ce578971620450ea2ec7099a39c378c3162488728c31b438c729460e13349310a09b15e608650d61e47288f0f6344408b115239c7198a1ca39c558e31a25e8729aa0e1334ad)
cert_32_24)

set_option maxHeartbeats 8000000 in
private theorem cert_32_26 : ClosedState 31 238 (0x100000000000000000000080000000, 0x4000000000000000000000607a88100800004000000000000000) :=
(br 82
(k 6 15 0x4f8e317e11a728c10e528c384608bd17e5584b8298c52fc438e31c2354a902fc4b9961c43f8b315a27c608c9394c30c50a918a4e8872dc334498a313e384718c1142354b505f9c6324e7)
cert_32_25)

set_option maxHeartbeats 8000000 in
private theorem cert_32_27 : ClosedState 31 238 (0x100000000000000000000080000000, 0x4000000000000000000000607a80100800004000000000000000) :=
(br 99
(k 7 22 0x668cb2742747509d11e2bc518932547286f1c610238c5898a304274324b718a3348b08b13a4b8ab0b12fc568d50c115a3544b8c918a3f8334b717e24c5885895615e6a9520bb3246588706495e25c568e61d4324d50f611e3247189718a4989f1525a85b8b51aa2842f89f11e618e1)
cert_32_26)

set_option maxHeartbeats 8000000 in
private theorem cert_32_28 : ClosedState 31 238 (0x100000000000000000000080000000, 0x4000000000000000000000607a80100000004000000000000000) :=
(br 83
(k 7 19 0x30c9118a2fc5e9ca1862f4558c930430c2e8c118a2fcc70c910e2345e8c11c65a830ce52dc39c6a8bd0f2234568b50d232c638e327c1867285f98225c639521ce3544388d09139423cb52842fc4888316a234628639860d53946399239c324c10ad17e304388a912a314932bc18a609360bf304728c50e32bc39cb30c331ca306088706223c304648bf2ac3c89f15a2cce518a528e1)
cert_32_27)

set_option maxHeartbeats 8000000 in
private theorem cert_32_29 : ClosedState 31 238 (0x100000000000000000000080000000, 0x4000000000000000000000607a80100000000000000000000000) :=
(br 62
(k 7 19 0x7f17a2d4c338c4a8a3156314708d103c8671c21d44497a3146889d1823247199a1422446689315e2dc38c648af1944489d0c920432c648a7182558488af1a24f8a303183b0ea22ce31562244e88113e28ca53942345286285b06e1b442891142304e515a5f82ac5f9ca334738c3354324b105a8b710227c629c62ac588cd05f10224c669aa1c639c5497e384c7)
cert_32_28)

set_option maxHeartbeats 8000000 in
private theorem cert_32_30 : ClosedState 31 238 (0x100000000000000000000080000000, 0x4000000000000000000000607a80000000000000000000000000) :=
(br 92
(k 7 22 0x6484188f1221dc458e72dc4082cccd234708638870ee304728bb1c64985b8b51821ec408e512618e3e8e125c09d2cc628e3334609361c22d47287098a1f4a30394b7334628728fa2d4638a327c394a50e518e5f8729aa1ce1745b88d17e294708d529c1843a8e717e38c728a72f4334528bd1c6394ab0e71762fc3188d1c2354ad)
cert_32_29)

set_option maxHeartbeats 8000000 in
private theorem cert_32_31 : ClosedState 31 238 (0x80000000000000000000080000000, 0x400000000000000000000070afc000780000e000000000000000) :=
(br 81
(k 6 16 0x708cb11631c7186396e1543848d0c122432c4693a192374709362d431c6e976182324718c71c24f8648e51c232c5f9861c23945c8bb1861925f88f1822d4a1)
(k 8 20 0x11a3242ecb30bb1c62cca105d9ca4c832c619ca0648da4598e3041ca658c13142e46297a4b81c623cb7196639361ca31c718a10cb3049d05b9761744a89917218e384649960c931c9b1c62cc9f0b7196304708a118a26431c658c1244324638bd18a284970cb2742ec7089d17a2649f1365882744f86f16215c5f9962842445a91e26c2846388911a718e1132438728bb16627c31cbf1362d42dc4a8991722d4469c60bb22c4d8c31c6234e12142445c8c50b91222d4970e11c64f89513232431c9b13a2ccaf0619621823846198e394719ba0b113e32c508950e12dc378c313a0e1254bd30432c6089f13a2846e9ca4185f8628b932c588c708b13e20c659c626c1ba5b9664085b85a8c938c3947191616e2fc830c711e3745898626c2244c8911ca384bd17210e26c5a8af16e2449d0e116a3949f0639962fc578c3314a5))

set_option maxHeartbeats 8000000 in
private theorem cert_32_32 : ClosedState 31 238 (0x80000000000000000000080000000, 0x4000000000000000000000708fc000780000e000000000000000) :=
(br 109
(k 5 12 0x30ce518e2743745189511c3888b0e529416e728bb16620c5f97a0b72f49b072996628c9)
cert_32_31)

set_option maxHeartbeats 8000000 in
private theorem cert_32_33 : ClosedState 31 238 (0x80000000000000000000080000000, 0x4000000000000000000000700fc000780000e000000000000000) :=
(br 111
(k 7 21 0x16e4b96632c448990f22e42ccbb1c22fc1c2458af1b64a8588bf17636c910b11c24d8598e128432c588e11b64f8628a11322e47094a0952c4728c73742e45b8e116a27c638619422946d9460a518a15c4a8bd1862cc4b8dd1142f85c8f2384830588b932c5e8c70bd18a36cb315e38481)
cert_32_32)

set_option maxHeartbeats 8000000 in
private theorem cert_32_34 : ClosedState 31 238 (0x80000000000000000000080000000, 0x4000000000000000000000700fc000380000e000000000000000) :=
(br 86
(k 7 18 0x30c30c598b112a4289117a15e3848b19618621c578dd0c6244c70639be32c5e9361ca508628cb18e2bc5c92e0cb3145788b10e30c5c93a0850a64d8c332426ce30e318e32438c9b1b65a83588d14215c3088b16a384648bf1c61864e8648e32f4a3)
cert_32_33)

set_option maxHeartbeats 8000000 in
private theorem cert_32_35 : ClosedState 31 238 (0x80000000000000000000080000000, 0x4000000000000000000000700fc0003800006000000000000000) :=
(br 63
(k 7 17 0xdd1722c4608a313e0a332c8b0609ca418a10659ca2844d8af36c3046e9761ca374578c70e52b44d86e9766186d98a0e518a4489716e2b45c8831ba2945e86d9461ba31cc337c2945b8b91022544f8df1ba32ce106087623c4c8b714632c4f83144e982418db1ba718c9)
cert_32_34)

set_option maxHeartbeats 8000000 in
private theorem cert_32_36 : ClosedState 31 238 (0x80000000000000000000080000000, 0x4000000000000000000000700fc0001800006000000000000000) :=
(br 85
(k 6 13 0x32c618dd0fe1961e4b104911630c5f95a1c230c608bf2841fc588dd16e6d8708df1962345a8db27c2f4708b115e2fc9b06d9be4c8728e117e36c6589117a598e3)
cert_32_35)

set_option maxHeartbeats 8000000 in
private theorem cert_32_37 : ClosedState 31 238 (0x80000000000000000000080000000, 0x4000000000000000000000700fc0001000006000000000000000) :=
(br 83
(k 7 17 0x17e30c5e8c510a19636c599ca0cb3045985712a2e4bb0c12ac6e8708db1ba2fc5c9221865682b4e51821825e8619ba2e4970629ca3046e87298638c5693a0c31b6284429ca1ba5d8e10e51765f9461ca38c5d8b91921ca5189d1665789b05899636c5b8bb1722f4df)
cert_32_36)

set_option maxHeartbeats 8000000 in
private theorem cert_32_38 : ClosedState 31 238 (0x80000000000000000000080000000, 0x4000000000000000000000700fc0000000006000000000000000) :=
(br 84
(k 7 19 0x99186658811621622bc5d82c4df2cc3949931437c5697a2fc1967291e38c32c4a8bf1ca2f46f9820c117e728bd1c6558096608df32c728e31b64f8398bb1961824f8ab1862ccc70831c62cc639ba1822145e8ad12a29c4b87f16215e718dd142708708971ba12e5e89f1c617a638718e119627c5f9825181626598239417a3a97e18632cc50cb1c636c9f0db18e4a8dd0cb384a50629963846e8e318e36cb5)
cert_32_37)

set_option maxHeartbeats 8000000 in
private theorem cert_32_39 : ClosedState 31 238 (0x80000000000000000000080000000, 0x4000000000000000000000700fc0000000002000000000000000) :=
(br 62
(k 7 22 0x156294cb15e21430c991ba196518658531d44489d13e2dc36cbd0bd1923f86d96a72816e6d912244508a91461c6618bf16623c7098e0c31c2728548db2d4c50b72c4394558558c72c4358950a91ca1fc6e8951922945a9962442c44893a192418718cb14e2044e8af0fe2d4a304196e2ac618cb3842dc7087319220c5597e0a5162658631c2629820750f221c6e8b132c2ccbf0e62bc4189914230c6d82946189214a25c75314df)
cert_32_38)

set_option maxHeartbeats 8000000 in
private theorem cert_32_40 : ClosedState 31 238 (0x80000000000000000000080000000, 0x4000000000000000000000700f80000000002000000000000000) :=
(br 102
(k 7 21 0x18230c4b8b50e51fc5c84c8a927ccb17a0c532cbb04f8b932c5e8a60b513a658b10cb27c6b0589522643586d12a1fc728b518e2dc5d8bd1dc568438a117237c5b86d12a2f45d87713e418c90a917a518648b10b91925e86493e4d827c638e532c2e89517a1624d84c95a558e3)
cert_32_39)

set_option maxHeartbeats 8000000 in
private theorem cert_32_41 : ClosedState 31 238 (0x40000000000000000000080000000, 0x40000000000000000000007851840c180003c000000000000000) :=
(br 112
(k 7 18 0x6b9122e46192636c0df24cb32442ac950558b30f44388d1b64582acc11be3546b8db12a4b824cb926466836c491163344a85e9722646a95a19a36c478b91665786b8af29430c6b8af17617a3d8ab1322b4528db27c214568c31b61b65c9460cd3546f8498db2e43245c9462b4a1)
(k 8 20 0xc909317a658911621967184b9b606b8ce568cb1c435c558cb19a1923341d43896636c7192e0931b62e4bd1923347187121c17a24cc11761c46d8ab1c64f84f8ab1922cc658ee0ab32c5c97e0cb35c6d8cd1662acad05f94a324638ab0ca38c5695e6181925d8cb1b6578bf1862744885c8891b62b49706d8c325c770cb1922ec5f92615a38c508d51b62ec5886a95e438578951ae284498a51b632cab0b918636c568d727c156618bb19636c528bf1625986d8c31922e438cab0b9284589466f84a88f13e13e5e85189513e2c4bf0cb186186528bd13e4b8ad1b60cb14a2ecc9162508618db1925582bc509be21c638cb354669161be35c38ca117a19235c588c11223345e9261765686b8d51123345e89115e318ab1321662244c8ad0c91dc578bf30c8d))

set_option maxHeartbeats 8000000 in
private theorem cert_32_42 : ClosedState 31 238 (0x40000000000000000000080000000, 0x40000000000000000000007851840c080003c000000000000000) :=
(br 84
(k 6 12 0x438b11aa38c70823ccb1c619a378e12ac2ac718e128c2b49f0db1862ac718b313e2c47095e0cb1be2ccc31c22545897e05595e658c117e508d7)
cert_32_41)

set_option maxHeartbeats 8000000 in
private theorem cert_32_43 : ClosedState 31 238 (0x40000000000000000000080000000, 0x40000000000000000000007851840c080001c000000000000000) :=
(br 65
(k 7 17 0x4f87315225c4e8cd17e618d50619722b45f97615a3545c95e28422c2fc6689d0ca2b4438af30ccb0890e11bc4f8871962b4df0c31aa2ac6f85c8c113e30ce11221be30c470c1234384a135c384668c10c1172294c309913e16430c6f15418c508e122cdb0c105c94a274df11a2c45086b8df2a45685891636ce3)
cert_32_42)

set_option maxHeartbeats 8000000 in
private theorem cert_32_44 : ClosedState 31 238 (0x40000000000000000000080000000, 0x40000000000000000000007851840c000001c000000000000000) :=
(br 83
(k 7 17 0x6d8e10a32c4718910cb2946a86198217a2c44886d11a2bc5290e15e2fcc91be0df354378a31c635c6d8bb0df304639421c214c4189314638c528791222c4618c72b4384588bf182324294468d510e35c6f8e12842fcc32ac2846b8e117e5486a8db0e12841c2488c32fc30c6094a2f42fca90bd18e6b8638d72b49f04389f1062cca51aa3245086b95a2a49d)
cert_32_43)

set_option maxHeartbeats 8000000 in
private theorem cert_32_45 : ClosedState 31 238 (0x40000000000000000000080000000, 0x40000000000000000000007851840c000000c000000000000000) :=
(br 64
(k 6 17 0x6d86b8c91c4182528b11762fc6489115e2b4a70b917638c558db0e232c5691613229cbd0bf1ae5488d0d511a25c488bd1922e4df0bf1762245c84311a2b4488bd1aa22c6f82246a97e37c5e8ad1ec3548715e36ce1)
cert_32_44)

set_option maxHeartbeats 8000000 in
private theorem cert_32_46 : ClosedState 31 238 (0x40000000000000000000080000000, 0x40000000000000000000007851840c0000004000000000000000) :=
(br 63
(k 7 23 0x1861b64b83b88311e27c334ad1aa398811c61c6528950e314a438a10549861cc458811b655829cc311a24c4a8a11aa38c5586194a608408a11561aa458c119a5c82344e98624c3d8ab13e1863986690e254568e314a2e432c8b2cc2ac4c8cb166638468ad1ae2242e4e314e29436cb3065952264c32bc5886b8a51aa28432cab1262b42e4b316236cdf0db1522c4508cd15a3544f8a71be708c9)
cert_32_45)

set_option maxHeartbeats 8000000 in
private theorem cert_32_47 : ClosedState 31 238 (0x40000000000000000000080000000, 0x40000000000000000000007851840c0000000000000000000000) :=
(br 62
(k 8 26 0x7185b10e14c318651065789505494a558b311624c4889d0cb15638ccd0e30ca2344b89d1ae2945598628c1ae38cad14618c6f972186244458db1662acc706b865116214528fe234538c71be6a86588118e354718b9116186468db2f41526f8811262846586597a27c6a8b318e5f8558c31723546382b9662fc284910bf1c432c5f8d515620c408b329c6f98217238c468c315615625c6f8af186304a70b91aa3a8659321563345789f172598bd3240933546f8a92fc6d8cd186304304458a91be5985f8b31b630c5697213e36c5992a29436c990bf35c304598b928ce1)
cert_32_46)

set_option maxHeartbeats 8000000 in
private theorem cert_32_48 : ClosedState 31 238 (0x40000000000000000000080000000, 0x4000000000000000000000785184080000000000000000000000) :=
(br 90
(k 7 22 0x4e8c114a13a6b98623c4f8a71c22ac2c8659aa2e41aa324cb17230c384d71f435c2f88313e384ad0619262f4478a70fa2b4e30c31aa35c708b90d538c4f95e1aa2e4608e315e21c3789f1162eca10930ca2ec538528e328430c9f2fc1c6648e11ae2fc4f92a18638c32cab1ae548db)
cert_32_47)

set_option maxHeartbeats 8000000 in
private theorem cert_32_49 : ClosedState 31 238 (0x20000000000000000000080000000, 0x40000000000000000000007c8a00920000000000000000000000) :=
(br 81
(k 7 21 0xd92b4688b511e1cc438c532431c5389916a5085a92619e31c971620bd26c4c8872dc6d8324d937412e6c8811622a43d8c112a20c448b50dd2dc6d94a1823643e88f15a29c6e9c21921925b89d1a22f46793e09f364ab06d8612d4638e11ba364af)
(k 8 23 0xe11963243549b0e61f4438b117a24c1966e8e12ac688db05e8f2274658711a22c46d86718a5b8628ab27cd9027485126104c917a1f4378c51b22bc7098e0810b213c38895324354539861ec10453926344628cf18e36c5485a87912a344678db1522ec6292e1a231c678db2bc324b106489b1163646d9aa31c6290e1362d4548950f624c588af19e7098217619e314c914e1f44a8871b626431cd113e0b531cad09f1b657841895192234678db354558b11c2374a10c50b718a364284708c50be4390615e284708dd36c2bc708c509e1bc3a8d9254374628d5324384618c918a58814e649b22ac708b12b42dc708c32f438432c709b22f4618c927ca5))

set_option maxHeartbeats 8000000 in
private theorem cert_32_50 : ClosedState 31 238 (0x20000000000000000000080000000, 0x40000000000000000000007c8a00900000000000000000000000) :=
(br 89
(k 5 12 0x304d9384428a511a1822f4bb0ad1c22946395e18e2b45d9422ac678dd)
cert_32_49)

set_option maxHeartbeats 8000000 in
private theorem cert_32_51 : ClosedState 31 238 (0x20000000000000000000080000000, 0x40000000000000000000007c8a00800000000000000000000000) :=
(br 92
(k 6 15 0x3146a8b512a36c6f0608c72ec358c91b63f8b70c118e4e822c4e98e4f8bd05e8b531cad0d512627c5b89d2bc558dd)
cert_32_50)

set_option maxHeartbeats 8000000 in
private theorem cert_32_52 : ClosedState 31 238 (0x20000000000000000000080000000, 0x40000000000000000000007c8a00000000000000000000000000) :=
(br 95
(k 7 19 0x4383849717631cc117212a3686c89519c22c608e616e2ec6c821cd92b46d8c71e41626c8e12f40de29c5b9825284589737417631c6c98a1c25b8dd28c384608dd1b21f43647096e2f4528db2d4364ab0e117632c6e8d92bc678c3)
cert_32_51)

set_option maxHeartbeats 8000000 in
private theorem cert_32_53 : ClosedState 31 238 (0x20000000000000000000080000000, 0x40000000000000000000007c8800000000000000000000000000) :=
(br 105
(k 8 23 0x9913629c6786e8c524c3642d49316e374950bf0bf1aa184951962d4638b71ba2647094a0bf2944187916a2ec4c8dd1c2508508cf2a42fc4b8a710221c608b712632426c6e99e31c2fc4a8b71ba529461aa1aa374a919e31c6c95e18e33c6e8a51465986c8dd0792345995618a2dc708cf15e364b10b11aa1fc438c90b73744a88f0a516e2c4708a711e324a30831625790a0c932c5b8649462a4578e115633c9f05388f2d4508cb18231c6289f162384d10d518a1fc3d86b1262dc438bf18e374528ab1a2324b9)
cert_32_52)

set_option maxHeartbeats 8000000 in
private theorem cert_32_54 : ClosedState 31 238 (0x20000000000000000000080000000, 0x40000000000000000000007c8000000000000000000000000000) :=
(br 107
(k 6 21 0x388811c22ac47895214628bb17e1a64e88d09d2946d96e2b426c5d8e10bf2645886c8bf29456865112284558b31b65181725b9a631c2dc9d0f2364af0c72f4678d5)
cert_32_53)

set_option maxHeartbeats 8000000 in
private theorem cert_32_55 : ClosedState 31 238 (0x20000000000000000000080000000, 0x40000000000000000000007c0000000000000000000000000000) :=
(br 111
(k 8 21 0x4a86e95215e3a8ad1461764f8a51b22646b82ecd515a364b313a31c21c4f8951a22ecb70bb1ba2b4658d91a231c5b8fe19631c4b8b71062746e8d314a35427c528d31763544c8a1254b90ab19616e32ca50b92b45987517631c518cf2f41b22acdd0ab3444b83e88534c4c8ad1522cc5d8bd2c435c3c86b93219c4e87d07710e25c6b85916e418751ba15625cb119e61828c4a9a21f44c8b918e2943c8bd1862ec6a96a0f6254528b117a28c6384a8a715631c619162ec294d31662d4bf)
cert_32_54)

set_option maxHeartbeats 8000000 in
private theorem cert_32_56 : ClosedState 31 238 (0x10000000000000000000080000000, 0x40000000000000000000007e4117740000000000000000000000) :=
(br 89
(k 6 16 0x19e2b4a119636cd30ad0ba21c5f8ce0cf34c2b4df22c34c5392e0b133c6f89114a2ac4b8a712617c4f8871366c85b8bf28c37c698cf14e364af)
(k 8 22 0x19e5699a3542c432c5489b142679560df1cc3549b0d61d4bf019ccd1a632ccf17e3b8368630ee34c6d8a51ec19667837cbf1ec2fcab19a45836cbf152294589261be32c6d8d314a438658cf23c2fc37ccf14a224558d911e53837c498a11a6354bf06f996558d925c364d703c88b32c3387311a2445f8589a62949f0df1a62fc6c902156364658931b61be2ac4396229c6b8fe0731562946b89936c0ec4488d10626c6b8b133c36c5f88716235c270d714a224588fe24c33c5f8d711a278678a516235c5f94e0830ea2645488933c438bf11a24c810679be3348b0278990f60b45889b0ce2346b99e4f8d92bc36c538d91625183c8b10a91b6698d70cf1a62a45f8d71422c4df06699e354478ab0f2368810679a619e6f8930679a637cb10d321c668fe0cf34c6f8cd22c3344c8a51363549709b12635caf06594a35c6a93e0d736c538b128cb7))

set_option maxHeartbeats 8000000 in
private theorem cert_32_57 : ClosedState 31 238 (0x10000000000000000000080000000, 0x40000000000000000000007e4116740000000000000000000000) :=
(br 96
(k 6 15 0xfe35c3989714a1b4408cb05899e1f46a8b71ae5485b8cf19623c3347912e28c950bf1963348b04986d196678658930f61c4a51aa2ac9f0d5364598df)
cert_32_56)

set_option maxHeartbeats 8000000 in
private theorem cert_32_58 : ClosedState 31 238 (0x10000000000000000000080000000, 0x40000000000000000000007e4114740000000000000000000000) :=
(br 97
(k 5 13 0xd516e2ccc115e284698cd14e1426d86995a1b251885)
cert_32_57)

set_option maxHeartbeats 8000000 in
private theorem cert_32_59 : ClosedState 31 238 (0x10000000000000000000080000000, 0x40000000000000000000007e4110740000000000000000000000) :=
(br 98
(k 6 11 0x15e20c658a517e196498b308313e0ec589461422b4528cb146264618af334538528b314e14e4f86d15a334d9)
cert_32_58)

set_option maxHeartbeats 8000000 in
private theorem cert_32_60 : ClosedState 31 238 (0x10000000000000000000080000000, 0x40000000000000000000007e4100740000000000000000000000) :=
(br 100
(k 6 18 0x126678b73346285f10a244518d30df13e29c488d32942944f8df1ec28c6c9021b2314b30cf1be2fc5b8b33042fc668b71ae214488a314e478628cf0d91e46691a1be3148b)
cert_32_59)

set_option maxHeartbeats 8000000 in
private theorem cert_32_61 : ClosedState 31 238 (0x10000000000000000000080000000, 0x40000000000000000000007e4100700000000000000000000000) :=
(br 90
(k 6 17 0x4993e2bc3888f1162ac6b8d912a25c354bf29c3541eca90da1cc4789512e3346b94230c30436865186628db)
cert_32_60)

set_option maxHeartbeats 8000000 in
private theorem cert_32_62 : ClosedState 31 238 (0x10000000000000000000080000000, 0x40000000000000000000007e4100600000000000000000000000) :=
(br 92
(k 6 14 0xcf16630c2d44d8b30da28c3e88718636c5386d95a6c89906592a2b40ce4a87b0d66c8b714e21c518c917e2ccdf)
cert_32_61)

set_option maxHeartbeats 8000000 in
private theorem cert_32_63 : ClosedState 31 238 (0x10000000000000000000080000000, 0x40000000000000000000007e4100400000000000000000000000) :=
(br 93
(k 7 23 0xc11b2628b719a116364348c31221364987f17e32c631ae0af304698d91924086b9560d925c4088708b2ac628458c519c6b8c32b451822cad03910e23c499360d7304b71923b81921689b314658d31224f86c86712234cb505a9b234ca70d716a548548c919e19c3b8b714e34c658d713e2d4df0b71ae0ba5696212e21c658608d931437c8911e18a4f8b919e29cb3)
cert_32_62)

set_option maxHeartbeats 8000000 in
private theorem cert_32_64 : ClosedState 31 238 (0x10000000000000000000080000000, 0x40000000000000000000007e4100000000000000000000000000) :=
(br 94
(k 7 27 0x732fc3a891176354df1821765987b19a448598fa2c423c2fc931223885998618234c3e8608ce23c438d50d31765b93e0cb37c698b319a19a4b92a13e6c8b50354d9254418890ba204648cb1862ecad06a8b337c2b4619b21be2b4970d91765494e19a25c4a8ab17e1765b8a70bf2a49b0cb16e2ccdb18a08932c6d8b30f62b44f86d94e314a502fcab0ad29c528b716632c649be36cb9)
cert_32_63)

set_option maxHeartbeats 8000000 in
private theorem cert_32_65 : ClosedState 31 238 (0x10000000000000000000080000000, 0x40000000000000000000007e4000000000000000000000000000) :=
(br 104
(k 7 17 0x2ac598ce34c4788119e1a6204648c319a2ac598fe19a2ec850df19e334910439562045d8d310a2cc678cd22c284d506a9be334698d72a419e2b4df1a6334558b30da2fc6295e0d72ac478d31925a83545a89506121cdf2e416a1ec5c9be34c2c4cd166314a3)
cert_32_64)

set_option maxHeartbeats 8000000 in
private theorem cert_32_66 : ClosedState 31 238 (0x10000000000000000000080000000, 0x40000000000000000000007e0000000000000000000000000000) :=
(br 110
(k 6 19 0x33c6d85e9a635c6489b122304688b10db1ae5486995a1a6598588c916e518a705b9520da2c49310e25c458a718a2cc6095e2ac5a8b9)
cert_32_65)

set_option maxHeartbeats 8000000 in
private theorem cert_32_67 : ClosedState 31 238 (0x8000000000000000000080000000, 0x40000000000000000000007f2280228180000000000000000000) :=
(br 97
(k 7 16 0x1722fc5a8ad1aa2ac35c6c8bf18a1224b8d50ea5e83144d8a218a19c3b8621d4388860c528c4c85916a2ac658bd15c3144d8658ee1cc6b8c912e3f8488c91b226c5f8b51aa4984e8ab15a2fc6a8d72a412e6e8a9196314b10d917a24c5898e1ae244548bf18e2e4b7)
(k 8 22 0x3446e8a90668bf1ae3749318e36412a224bd1ae4b87f32c09518a6597a3546e8d11922b4830c91b22a4324bf1a24d82fc3d881324668dd1aa45832c6889b0d62f44389116a2043d9920c917cd71123744b8cd28c32c488cd1362744089514a3742b4688c512e334a32c409331c3d9a23642b46886917e5e8a51ba1ba31c5f8a517a588649aa538638dd1a222419a688791462446c8d726c4a86e96229c5f82c4bf102244668a31ba34497152294b706c99605f0fa224cb122688688dd18e334568d635c364348791ae53835c668d9344364a716e4d89906397a1a44589910a1f4528ad1ae5f83c8a912e2b45e86897e2644488518e334374a32c417a488d70ce2a44185396226cd52ac34431c9d0fe1bc6289909728c2f46888516a204338c717e6485188d0ae2b4448bf1b2374a506c8bf22c2d8d12dc364d508b0f23643f86b1322dc6e95606e916688991aa32463825cbd1b2374a329cb9))

set_option maxHeartbeats 8000000 in
private theorem cert_32_68 : ClosedState 31 238 (0x8000000000000000000080000000, 0x40000000000000000000007f2280228100000000000000000000) :=
(br 79
(k 6 17 0x31c32c32c238a510a6289b18e648569ae1925a85a9a21723646b96e1ae5486189b1ae6a831cc91b22e42e4711aa538658850d63644d8d514e588668d71aa2d4ab)
cert_32_67)

set_option maxHeartbeats 8000000 in
private theorem cert_32_69 : ClosedState 31 238 (0x8000000000000000000080000000, 0x40000000000000000000007f2280228000000000000000000000) :=
(br 80
(k 7 19 0x314639962644b96224c6b8d506399214c4c8d5294314344659622242b8d71aa4f8b50628dd2c43e8931ae25c4889519a2645a94618e354c304e8d530c6e9520c73246896e1223341688b1522dc618d50d527c529561a2374294b11222d4548b7156538528d514e2acb9)
cert_32_68)

set_option maxHeartbeats 8000000 in
private theorem cert_32_70 : ClosedState 31 238 (0x8000000000000000000080000000, 0x40000000000000000000007f2280220000000000000000000000) :=
(br 87
(k 7 20 0x1ba32432c438951063545a88915a2fcd109b1aa4f82c46288110627ccb15a264498d117e3548b0629923744689517e5182d440883196688dd2ac6185389f18a354558891ba5c8688b90ea374618a91562345296e1a22242d4ab13a6b8d9)
cert_32_69)

set_option maxHeartbeats 8000000 in
private theorem cert_32_71 : ClosedState 31 238 (0x8000000000000000000080000000, 0x40000000000000000000007f2280200000000000000000000000) :=
(br 89
(k 7 21 0x2944d89d0bd244558ad05b8c52fc668ab11a5885584185f0c22ac388c730c5886f2644086291217e35ca90b137430c3288d11225c6e8d732c30c6a84e9522dc489421963145e89719a2a4a3065946244619721321c4508890c31aa5c86b9562c45193e1b21c435ca11263545c89f1225386a8bf1ae364af)
cert_32_70)

set_option maxHeartbeats 8000000 in
private theorem cert_32_72 : ClosedState 31 238 (0x8000000000000000000080000000, 0x40000000000000000000007f2280000000000000000000000000) :=
(br 93
(k 7 16 0x6a97e35c5e8a11861a2284628813241a225462932284658b315a5c86a8b31863149f05c8bf354568b319635c5e94e28c17a2f85e9162bc2bcb913e29c518a12ac156688c91ae5b85b8cb1862e42e4c90de13e558c517e5a8dd)
cert_32_71)

set_option maxHeartbeats 8000000 in
private theorem cert_32_73 : ClosedState 31 238 (0x8000000000000000000080000000, 0x40000000000000000000007f2200000000000000000000000000) :=
(br 103
(k 8 24 0x2e43c8b51ba324cb1a22b4618cd0c31962545e8d61846384f8cb1ba31c408d115a558324cb10a1a2578d526c1924d8bd1521ec6c8dd196204558d524c1961ec638970d6648ab17a2e46c8d51ba254a706c9561bc408cb1ba598578c31922f46e97609b324558d91022a4598d10971ba538bb19a518648bb1a226c2ec772dc1ba5d899027cad3249b0b918626c538d6136374d10a32cc2e4598bb2dc8d0770d21ec628d513630c3549f12e1b2558b3176136374d119a4585c8af17a294598cd13634489)
cert_32_72)

set_option maxHeartbeats 8000000 in
private theorem cert_32_74 : ClosedState 31 238 (0x8000000000000000000080000000, 0x40000000000000000000007f2000000000000000000000000000) :=
(br 105
(k 8 24 0xad1ae378c91222344a86287f25c2c4871263443d8dd0cd1262ec458d51ba2cc24c992ac0bd22c7f19a324408b129434417cb11662ecaf0b91922b4688b329c17a5c8ab0ee3345d8b114a35c6e8b32dc2f43b8b71062fc6b8af1262c43246a8d725c6e9861162546b8a716e334598b103f8c915a5e8b7162528618d72ac6e946093354648ad1ae30c6e86e9662ac539361a2234668771722ec538951661a22545995e1925b8c32840ca628b316e35c498a717630c558d127c1025685d8851163344b972374cf)
cert_32_73)

set_option maxHeartbeats 8000000 in
private theorem cert_32 : ClosedState 31 238 (0x80000000, 0x4000000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
cert_32_2
(br 112
(k 7 21 0x5791e28c5499a06732c648bb14e1dc2ec370da214588a916a2f4669b215e2f42ac3e8e918a428cb0de2a46c85b8c51122a4314449063a4771721725a98219a1622b45987b12a4782d4af11e1dc4d8b11966086c9723247f0c10f22b43f88517222c2b49509516e548c514e2845f8c31b667815627ccb364668db0fe2845a86c8cd1b6578ad19e528588751226e8d7)
(br 108
(k 8 24 0x1365b8b90de1c4638d10f6234cd05e8d117232c910962c44a8a312627c344992ac22c668b90cd1624d8a90b927c2dc4f8a921c2a4b30b92ac26c469465f8bb08d33c28c4a8bd15621c4d8c116223c4e8e93741362fcb71ba33c4a8d50ab12a4385b8cf24c4689d1be19e569920d52cc448334b726c4f8a911e344588a311a32c224548b31325f8bb1ba33c830dd15627c568830c117e4d8cd1923a45d8bd1525a82243286592a2cc3049b18e558d51722344f8a916a2b4588dd2942b44c87d19e27c4589105693e2ac6e8c72943a44d88b24c3a49509b1ba2b42b47d23c24c2b86f11a2643e8dd1222fc2549f06096a2fc599064383245f8e917c2485706a1d24590a698498e905b0a21ec478dd21c22c9b16210e518910b92cc20c368e917e5b8cf176538e7)
(br 103
(k 7 23 0x16a20c6494224c2e8bf0e62145d95a10a748ab1ba38cd30e931c264538bf12a2b45d8cb1b626c618c528c36c5088d1563245d8a31aa608348730b330c4a8a50d518e28c4a8a51ba4d84d8a527c1162ecd32fca906498231c6e96e172448d7)
(br 110
(k 6 19 0x5b9922447385a873152518590f234430c3a8951ce2f4558b91821362ac8709917e2b44a8a91665186a9262dc6b98e38c1e4408519163042f445922182509a61a6628b10a115e2ac3b8b114e2f4e9)
(br 107
(k 7 26 0x192598611961e4428cd0649be34c931721be39c668c918a2e47312a0ae1cc9b1d22d434c8f0c516a2e45893e1be34ca70bd126324748b11725587488f1565b8db1a21be34c2e4ab1d22946486d92634434ca72bc23c5985e90e17a3e85994a2ac2e4618d124c2e46895e37cc70df19a31c698668b918a3d85c95636c738668db2cc5385996e51819a3d93239c618b118e18e34c6d93a24c344ab16e5d86f8d30a11a6488e909116a2845599234483)
(br 105
(k 8 24 0xc90c92cc4888116a2ac4786f8cb16a2047389f1222aca502d4650fe23ca51222544d8af1b62ec408ab3a42ac6d8c91660c52848d1021362947d09b1764886f0e715636c8f081156244748db11a4f8df3042cc5a88108111a608668e923c559460ca3046d8e91561824684388d1c64089506f98a244668c11361be508e912a2fca52c417e508ab0f236c4a8e711e2643a4528e711e348588bf14a3a4648c51ce2a8628e3162518588b518223c628de428244519ce214498b51d21be3a4588b5284628db0e7022598af0a31b63a48f17e5383b8e71c62543a45d91e24c3044d8e327c2fc408b511e26c499422bc27cc52a423c648cd1be61817e5085f92627c6594a1bc19c2b87d1d23148512a0fe738b507b23c5395a12213e2cc4d98237c658ad1860be324478f2092334258db264588c50db14a314930db1ce2b4618c52a4bd0e91862945a8ad17e196294568c32c42ac990c324c3045894e38cc7)
cert_32_12)))))))
(br 117
(br 113
(k 8 23 0xc112e2cc618c71ae2dc2c48106b86d1fc5f8a10b72bca50608b73145786094a4283c97616e2ec4f8d923435cab05898a294c90bf102324538ab13e31c7d06b96e3045887d14a2bc6993a32c2fc4c8d91c218e4f8af1262ac3149d2b42fc568bb37c32c698931c230c6284e96e324558c10c719637c9f2e418e5c8990a61bc31c7f14a3641be5697e0c72b45c8cb18a3e8b31c23045597a1561ac678a717e19e418d91be27431cad0971be31ca11862a4b50c908527c3148315e29c20c538c521c618c11a6364d1)
(br 112
(k 8 28 0x1662c45f8bd1ba21c4784b96e1664885f8fa1622dc9906e8aa354ab09717e33ca9087186364588c50a92dc850d516234c618ab16e23c5f8cf29c32c354b318a304830b31222644288d176364af0d919a314374bb15e568568b7196354679be0c52ec6a8dd0dd244598bf0c52b4810ad176374578b714e21c598b11be116548c11fc2f4608d31be2ec354ab15e2fc618b70bd2b46793e08333c698911621b46f88f17a17a538ad15e162598d929430c598bf19a19a628b12841766285d9662045389f10a364a30bb1b2314c9027c93354608cd19223c628c315a2fc6c96a1b233c33cbb15a174538c90a72f4b9)
(br 105
(k 8 24 0x2844f8c11a22cc3b89719221c5b8fe2fc2bc6d89b1322fc3f8b718e192264ad1ac468a91d217a3247494a3543a4528c713e36c5f94e0c72f46d8c11863a42a4d510e1ba3548515e3445386394a2dc9308712e1bc3f8af10a29c5e89f142234598db2c407b1724b97a2bc6885794e1dc2bc6a8712cc3a46a8b12a46083b8af21c20c4d8510ee498a11ba628508c113e1627488f10214e1644189f17a468b715e2e4558db1ce678628770fe24c428b71ce2ccd7)
(br 103
(k 8 26 0x9b16e2244089f0c118a458a309f2ec35cb50b51b46d8cd1a230c2d4a106294232c234b50b7146428659ce36c8f0a319a1dc3c8db2641c4738b910223c5a8c10b71867483347710a13c4088d1ce23ca11ae19a284448991be2bcdb2941a2014a31721ac748629ae36c3146b8db2942e4e713a30c1dc618cb1ce4f94e0b735c68868936304458a10b91a239c8f14e36cab0b717628c688cd11a264738db36426c5c8cb0a31323644e94e19a28c3390a0561e43188d0cd02e5c8d125c3a4658a71b24f86596a14e1cc519821022ecdb06f8f26284e8c116a204930518f224c668e9294bd0508de3643689918618a2746689911a3c8110cb18a5e8318c31363346b8be36c4f84d85f18612ca70608db1e4a52c4224688e71b2116344990f23a4264738cd2846d8b10428561e4bd06316a30c4d94a5f8498d918632c4c8bd1622845f82fc468c33a45889b2945a8c51ae5485b8bb1623a4c7)
(br 107
(k 7 17 0xe91ac3d8b108136c17cb309f1721bc4c8df1fc136338af31c31c668db0e237c648ad1722dc9307393e24c6588d16a28c2bcdb1be5383546d9262b4448b918e29cab0db1923345897e16e36c5c86f14e37cbb0e910a2d40ae5b8b92744387b17e2345882d44e9d22c45f88911a4f8c913228c739b209b204638638b124c518e709b14624c773142645a86b0e21fc4f8b312637c46824c7529c39c6c87731483)
(br 60
(k 8 25 0xa50ea1646498a6c8db15e18a2dc368c3176264468c61b236c529020b73645891632c4f8658368932dc6485b9b66683b88d146162658528cd1724588116e6e83146691636423c438b914e6d8fa06b05e15c408e91765689b16e324528a313e1866697e13a36c498af17629cab06e9b62c4618c5196548498c91621621d4a70dd32c3746290227cc10d906b1024f830c4922c2b8930499862c4a90c310632c6e8531225d82a45d84d98a3742b2dc609aa1623146a8dd0d513e224659161aa178649b6196314a90dd19636c810628ee2946d8d524c558a70449625f8e937c3146d86d8ae32c3146d0df1aa27c6089d18a4086d8c529c32c3e89911e284558db2a45f86d9767385385d86511c378539ce14e4f86590e18a2ec710fa14e5c84989f244528dd1b21b227c6497e1b2324ab19a15639c749825e8c7)
(br 61
(k 8 21 0x2742c4548a516a2e45d8ad31c2345c9a20cb11e29c2c83515a5886a9521a2279163341be658ad19a2ec3a4a716a2ac5c8d127c30c6e9460ab3444d86f10632c588c70d11f424cad172116518a52f43a46e8a90df10e14c5086d22c4f86e9a23342bcbb2fc32c5e8568d127c518bf1562ec27c5e8a51ac669920fe3244b8a713e28c5c8bd1a21ba354bb3641be374c710619a4287710e1be648e90c915e2e45e8c72942146f8c914a5f8348b110a2645792e6d86f85915a15c4b8a317e31c548c319a32c36c638a3186334688c91fc3545e97617220c3e88f19628c6194e2ace70d119a2745a8db14a39c36cbd0bf3246f9820a51ba748771a220c1dc6888d1ac738ad1720bd37ca30d52ec3545e9b22d4c5)
(br 98
(k 8 20 0x5089713624c3a8d10d51862bc35481126344e91ce37c2dc25c6891a15e23c4593a2e45a8a50da15e4999214a22c508618ee37c5a8af1a2438274529662bc469061d220c498891a21aa294c30da3346c95a1d2344618cd0ee192598d90d125ca30649a22247387116e2e45086a9021ba2dc619b25d87498e186354688b50d22e42745a90e31c2e4bb146538448df06a126638af14e30c31c6111a28c31ca10c32b4669621623a4568bb18e54845824cbb19c638ad083126588689463a4bd)
(br 96
(k 7 20 0x12c408c91b632c9f09319a36c7484d9ba2d4508cb1464385a91e11e27c5a8a919630c6d8ee16a28c688bd142738324b31ce36cb706d8be0ac5897e1d239c6a94a16227c328751b62944688716e5781ce4f88321c5b8dd1d21ba2247497e0e710c3096212630c5b8e728c354af14a538688cb1b65c8df)
(br 92
(k 7 20 0x5a828cdb196738c30e717a6f8344e71bc3446f8e917a3b88511e1a22ec970db1be224618d11962ecc70a313e2d46c8e929c36c538df19222c6396e1b639c3588913a3645b89718629c7494a17a31cdd07f11230c5189917636c649560e72643a8df11629c6588d16e1b63449f1563646e8c72bc18e658d11762ac618b715e374538d914a4985d89d1b6294a1)
cert_32_21))))))))))
(br 116
(br 110
(k 8 28 0x728cd17e2dc7094a2bc368851821b21b2588c117e384a30d91ca33c910e51222bc588c511a384608d92a42dc5488b0de30c6c8bd182384970af19e2a45192a05e98632c3f8c1364378b735c30c22cd91ca2444b8e129c364538a512232c578951522dc728bf1c235cab0b118a3249b06092632c518af0cd192394850e51c4214970953846b9661b2394518d70cb2c4488658c92bc35cab18215e394b327435c6195a19a2dc518911ae26c628d914e2b4708cf2e41ca5e8931b232c598e12043945986695e2a46089b15a35ca10d918a2a44a8e51822e45696a0fe2f4458c91ae6d8d5)
(br 109
(k 6 17 0x318d5156538711622fc5b8c509713e33c5e8d73042e45b976182314a309b14a35ca906498e33c4589b16e2fc5d8ad2bc7082c4c512a284578b71c233cd30ab1962f462827c6a9721c4448911963045589720cd9)
(br 108
(k 8 23 0x569aa2f4408e51962dc1a6204b718a3341865b922304568d5126528608bd1161ec5d8c710217a5c94e19629466830c0d23c2f46b12619a548ad17631cab08d10231ca30cb0ea21c4085e9721ca5a85b8cb2942045289329c970d517614e608c70a52044b8b909722412e618cd1725e8ad0cb2ac234a327c3346586192e304538d10b91025b93618a2d455828ca517a22c5a89b0ae5b8811aa34c9d0cd1222e44f8471aa16c328971362046196616e2cc1365b93a28c4a83c89d1822442d8d310a2349f0c113e19c4488d2942349335c22c568b71aa1aa5288d1ca2ac35ca92c43346a8d3182314728669722d42545489d12e354870b116632c6a8cd10e2d49f0d326c518478d113a27c589561562a4668711025e84f8698be16e228d11266b84594e418e7)
(br 107
(k 7 22 0xc11a62544787d0ce23431c29c9f142324448d106e428790d1182234910d327413a508fe2dc6a8a50d1136234738538d30fe3449f16e30c528892d429c4e8d3126418698c714a2344a8a711219c498bf166518698b50cb16e4f89317e2b4648c10c713c598890b31825395e08517ccf0af13a718bd)
(br 105
(k 8 22 0x1c2204a90fe19a18c5b8c21642d4658b71c233c7398e0c717e32c6108d18c3f8a51023842a4bb0ec18e068b511a33c658d50fa294668870cf126304468e11762044f1342fc50833ca9234708ee16a24c368c70fa234568cd22c3545d8a50bb1aa2d46094e31c950469822ec7085396a28c1c20695a4f85a8c115a334708bf3441462d49f12a2a4458771861aa668d12142dc2f8cf14222c2dc9f1861863546395a2ac19e528ad234658a3136344b105c9161723b8950f61824684693e30c0cb27c65172354a51a2628e5)
(br 103
(k 8 22 0x3044a8971ce13a378830ae3545f8609a231c728408b11422fc7296e19a38c588570cd2dc6a95e0d5284668710ee2c45e88f0a11aa2045d8cb26c5f8d12a42f46394e13e2844788330c1dc6182c4af1862fce51ce468738791aa2a42a8971062347282c4e518e29c3c86912e39c6095e2dc669161ce3342844e8a90a91c44b8de2043948314e19a4a86695a2dc2cc668a72bc719120a317c458a10cb10a2844a879192728cd16e39ca50c910a27c408cb17e2f4568e71aa29c608a5077234b9)
cert_32_30))))))
(br 115
(br 107
(k 6 22 0xcd18229c6282eccd1823b85b0709824a82ec61982334658cf1fc33c4c8e1244428618cf2741823c8591222844c92e17a5a8a315e19a688519021464f8b31c615617c478970d12cc5389f1c6698db)
(br 105
(k 8 34 0x1764d8a11c63044b85d9562d4648df0c91963544689718c1565e85f10e1e4368df1922bc354850fa20c17a3591e1ec4b8bb1426d82acdb10e284418cb12e40871841061164648718661722f45d9b61762bc6a8c11022ac478cb1ac3b0991022ac5a8bd1b62e44f0c91c632c38c8f1aa3348b0af1be1325d8a111a38cb306097a32c508c916636c7193e12e27c598e3192304a30bd19a3544b8df33c1365e8c916a33c658b91aa5286d83b0b612c3e8ab1c632c418c117616637c5d94222c18215879254678a505f0f24f84a8a51564d94e11a1846a8a715e2cc668bd1b654818ccf0cf29c598a11322a4ad09914a22c548bb14e324c30c916a36c3249519e2b45498e17221c458af12a0c11ac3f92212a468a91421822545587f15e5384796a688e5)
(br 104
(k 7 22 0x2644f8b31420891ba2cc628b119c9b0b72441ca264669963f85b95e1964187b04889516a2f4668af2dc8b0cd18e27c4488b1222cc479561222bca70728b31623344f9965485b8cb2e417c508b515e14e558b70e60a65e8b930419a658cf1ca2bc638991664e8408af122284668b50a62fc13a4c88713e204b909b15e1843f8bf1925b8638912ac5e85e9820af3945e85717e538264cb1662fc258a72a4a30bf1726a8db)
(br 103
(k 8 28 0xad1ec37c5786d192418cd13a214468bb0e12544588f06695a37c6189d13e32c5d8b126c192568cb1be38445885176598729020b31c2394ad28437c658b31ca22c6185b0e6558e30ab13e22c508bb2d42b45a8df1363345d85d8b52846194608515e384ad1be32c4e8a316a528658e11361bc4282eccd1d44e8631021dc618b32e437c5c86b11623c518e316a1925297a1be2b415e5698626c3946f8b92cc5088f16a28c2d4ab1c64485c8a50da1e4408e111e284659aa2fc37ca7)
(br 106
(k 6 18 0x112284708b91ba2bc5f8c50b313e2fc458a9136314df1923346585f9b6172172428970a922c2e47502b2346d8910629823c89919633432cb116e26c6e97619a2846e8b714a3049d)
(br 61
(k 8 22 0x6486584a37c6e8bd09917a384b3085166374388cb16a3584b8950bf32c478dd1d4284568bf17a3086185e9663245c86f95e0dd3946f8b91665194e1522fc578a11c22144d8b51722ccc50c314e2f44a8af18a37cc10a91722f44d8a10e52cc4a8ad1162bc5a8911463049d06f982374374c313a1c227c6e8b932c648fe10222c5e89510a1fc4b883072274629c613e21c658911362ac398a31861c6598df1c2638618c71ba2fc5e86e8bd12432c598bd1843b88b13e1cc2a4a308f1ba5386e8bd18e1cc298831c4152728bf1be4884c8a313632c2c88f18e3c8b919238cdb0df16618237c5990628c4c86d97a1be728ab0db2d46385a879132394cb1ba5d85d85c89f1ba2accb11e26c638c119238ccd)
cert_32_40))))))
(br 114
(br 104
(k 8 27 0x1422b43544c8b915a2546395e244106578ad1c218e354bb19a1d45a8cf11a45820caf17635c708f60cb3246b8e12cc384468cb16633c8f03f8952bc468b5166304508ad196498678d72a4384384bb16a2cc9f05999a354578b514233c5d96e0429663044f87320c648418c92446686f04596633c8d1c21923844c972618618e13142d4678a11761cc5488f1662e432ccd2742dc658a116a2344487b13a23c4086f8bb106234709aa063986568df1aa6b90e1ae3842844087f13a3988711e2a46488d19e10415a5d9062dc668b3126314b10b51062cc6b87b0de32c304c30d516a438bb13e2dc6294e1c2092384af0961c22d8588e11762a87090e1f45c87093e0b9324709861865386196e3045494616e13a1dcb31260b92dc8f15a254dd0b719616e43899162374d9)
(br 103
(k 7 21 0x518d518236416a3d8d91462546a9961cc5286d9ae2ac3046b8b51aa2ac4c8c523436c6e8b11b23145f8cd22c2bc6a8a118a304668d72a4152314af19a2ac5a8d72b4314668ad1ae4e8628a912a2246a8dd37c314668bf1ba5b81626e8cd0a6548bb1b61cc578cb1923646b96617e224468ad1ae2cc32cd902c9962b4599322ec6098618a304618b31ba324c7)
(br 110
(k 7 21 0xc135c71812e5e932304b30e3172304930c12fc294588cd1263644c8e31ae5488b1be0b928ca118a1ae3045f87d1022844888714a22c598df1c6538608e31ae2e46f8c92ac324568911563645c8c51c62fcaf0609b62cc6488b146314c70df1b65a82f4539820c41c85308222c5a8710ea2c44c8a118a274578cd18e37cb7)
(br 108
(k 7 23 0xc530c718db1c2204a711e14e6b8304a724c3848b12a15a2d4478e3192186528bd05a9964392e3541ae608d527c304448650f638c6489d17a2046d85e92e2b44f9460db304628c920c196618e313e2b4708832cc3044e8bd1aa2b4b90c91aa30c6597e04932c708b312a38c6482d4199964e8ad17227c5485c97e5583046297e2f42446a8bd25c2584e8971e4244618de0931865f96a38c30c87156264b70ab15a2dcb1)
(br 98
(k 8 19 0x5b9c22d46585b99a16a32c28c650bb2746d8ad30c2f45088519a2d49f0c31c231c5c8cd0e31d46b0b513e30c6f8cb0e11bc668ee13a2047189f1be1c6284b70d21f46587090e41838c5090e1be38c9f0b90de2f4973241c2618cb1920d4368a116e36c638c129c304518708c91021944488316a3e8cd1865f85b8cb1b63343d88918229c638e317e478618bf1822846d87199a5485b8651962b43d88915230caf0af1c25887085f8ca23c284588e117e5789d1861c6668508cb3048d)
(br 91
(k 8 24 0x2fc309aa334268cb18c17e3844d172278668cb1524585c8ea1c66f8719b6087384718cd1b61cc6596608d1b6658b91c64e8488c110a2e43a8db09722c4686593a6182ccc11522e46f8d51c636c9f0b318238c152658c11c237c7d0e236c6194e0db30c668cb26430c709760cd07624c610ca1344f8750e236c6f8c31322ec7095e156638668af2c42fc5489d0bd2cc468bb18e2ac4187094e2c4718af28c32c558c111a28c7086097e0a932c6d8c129c4f8b117637ca1)
cert_32_48))))))
(br 113
cert_32_55
(br 112
cert_32_66
(br 111
(br 109
(k 8 27 0x24ccf14e1f4629922fc488c32b4354639621624a8618c519e4c82c4c9122364688d51a630c9f112126364658c51a64e830c4d9622744c8711225986887313a364a305687d12a334628a30b6638628e60c53242d07618a2b8668e2224488b113a2cc2ccbf2942646a8d30d216633ca517e28cab0ad13633c4588713227c428bf0bf294688b315630c6c95e1863346895218a31c4e8950d92a45796e0c51aa21c3e8c7324488d31662ac8105689122c368af15634cbb0d50d519a1fc850ea3143548110e1662b86a8c5274518ab12a29c548bb08114e2ac5994a0a725c5295e2dca1)
cert_32_74)
(k 0 0 0x0)))))))))

end Case31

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


theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro p hlo hhi r hrp h3 h16 hx
  have hp : p = 30 ∨ p = 31 ∨ p = 32 := by omega
  rcases hp with rfl | rfl | rfl
  · exact solve_one 29 (by decide) (by simpa [Nat.shiftLeft_eq] using Case29.cert_30) r hrp h3 h16 hx
  · exact solve_one 30 (by decide) (by simpa [Nat.shiftLeft_eq] using Case30.cert_31) r hrp h3 h16 hx
  · exact solve_one 31 (by decide) (by simpa [Nat.shiftLeft_eq] using Case31.cert_32) r hrp h3 h16 hx

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H3_R1_H2.result
