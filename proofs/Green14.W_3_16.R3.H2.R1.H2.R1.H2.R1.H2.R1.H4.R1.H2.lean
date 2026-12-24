import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Proof of Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2
-- Credit: @GusEllerm

/-
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2` (single unequal reflection pair at p = 21).
Lane-parallel bitmask unit-propagation engine with mirror folding adapted from merged
`Green14.W_3_16.R3.H2.R1.H2.R1.H1` by @bigdegenenergy / Michael Siebert.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2

def P0 : Nat := 20
def F0 : Nat := 0x3ffffdffffffffffffffffffffffffffffffffffffffffffffffffefffff

def Sym (N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ ∀ x, x < 238 → x ≠ P0 → x ≠ 237 - P0 → c x = c (237 - x)

private lemma F0_ok {x : Nat} (hx : x < 238) (h : F0.testBit x = true) : x ≠ P0 ∧ x ≠ 237 - P0 := by
  have hall : ∀ y : Fin 238, F0.testBit y.val = true → y.val ≠ P0 ∧ y.val ≠ 237 - P0 := by decide +kernel
  exact hall ⟨x, hx⟩ h

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym N c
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
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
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
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15) :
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
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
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
def foldM (g _M m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) (tiles g F0))
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym N c) (hf : Fact N c v j m) : Fact N c v j (foldM g (tiles g (low N)) m) := by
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
    have hFx : Bit F0 x := (tile_bit g (lt_trans (by norm_num [F0] : F0 < 2 ^ 240) (Nat.pow_lt_pow_right (by decide) (by decide))) hj (by omega)).mp hF
    obtain ⟨hne1, hne2⟩ := F0_ok hx hFx
    rw [hs x hx hne1 hne2]
    exact hc
def step (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let r0 := Nat.land (foldM g M s.1) M
  let b := Nat.land (foldM g M (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance g M n (step g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let r0 := Nat.land (foldM g M s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g M (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step g (tiles g (low N)) s) (step_sound hN hj hn hs)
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
def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance g M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance (Nat.add g 1) M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance (Nat.add g 2) M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance (Nat.add g 3) M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 560 z.size))
    let off0 := Nat.shiftLeft 560 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 560 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 560 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 279) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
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
  let s0 := advance g M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (g + 1) (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (g + 2) (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (g + 3) (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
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
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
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


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 238 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 238 s :=
  branch p h1 h2




set_option maxHeartbeats 8000000 in
private theorem closed_20_0 : ClosedState 238 (0x440000000000000000000000100000, 0x2000000000000000000000000000000001000000000000000000000) :=
(br 82
(k 6 17 0x8d12e658e117a2e42245c8d718e384ab106364364708b92cc5f8cd0b91b24f85c98613e30c5c8d92d430c558e127420cb1)
(k 8 26 0x15a498b31821ae3b8708bb284658709563546c8c90e11ae32c6497a1c21ae4789517a3246c8bb1665782cce11b23242ccaf19618e234328a7166274588c91ae55922156628cf07093a214488659122bc668c91aa31c334648c719e258599820cb192488bf13a2ec638e12ac6286597a3e8558bb1ae3046796a0c91223d8cf0cb12231c678c51ae558658bb2bc810bd196224408a716a33c558c930c15e3d8b315a2646288f14e1fc558b71626f8648cf0cf1422b4498fa2c466856966126578d125c3647088f1763041f4ab0ab11a1a4418e112e2f4499421822ac499aa37c304558951a25886194e4d86a8b711e304538b518a2b42dc6897637c6186199e1a26b8364490ea5593e156274448991aa3145e8b307091a20caf1be35ca3070946244598c115636437cbf1aa1aa508488972c46686a8c11662ac378c326cb9))

set_option maxHeartbeats 8000000 in
private theorem closed_20_1 : ClosedState 238 (0x440000000000000000000000100000, 0x2000000000000000000000000000000000000000000000000000000) :=
(br 84
(k 5 15 0x15a2dc4488f14a3545c8cf0c315a33c930b937c608d70e11ae5186b8bf1be4d8c5)
closed_20_0)

set_option maxHeartbeats 8000000 in
private theorem closed_20_2 : ClosedState 238 (0x400000000000000000000000100000, 0x200000000000000000000000007e084920b50010000000000000000) :=
(br 62
(k 7 15 0x2dc9b1222ec2f87392e32431c5b8c91ae30c8f1960e71d23645d8ce34cb10b715a11e588588af1b2659120921b4398711523a45b8c315e35ca50cd3542ec6a95609b2b45b8649561cc26c668af16e488569761362ec559d2354c1)
(k 8 21 0x1966b86c8d31ce2f4498618cd1ae1bc7388d1a2548688e91962f46c90a08e1ac688cd22430c688cd1b248839c6b92a1a624c6587f2344489119a588548ad1862c44996a1ce5d98e0bb34c748c91ce1b227c5d8af32c6892e0853345687f0cb18e2bc5888710a334d312e16e32c4b8b11a21ac739b20669865b9521a62a4668d11ae74830c7399635cb529417a31c7904934c4a85106c89217cb10490c7214398b724c32c748930da344971920d314a1d4488971866596a1a22c45a9765586386c8c312e334630d919a1965a8ea19a4383346381a0d91e457892344350d918e25c364739361ec511566a83a4d31aa3345a8b116e0d61ec748d515e6183646732c688448d115e2dc528cd35c354688cb1ae55825ccd1626491e06895e2f43b88714a364698ab1aa2c4548c726c16e34c668c726c891ce1765684f8bb1362344b8d115e364559961122acb50d30f22d44b8cb15631c578d123cc1))

set_option maxHeartbeats 8000000 in
private theorem closed_20_3 : ClosedState 238 (0x400000000000000000000000100000, 0x200000000000000000000000007e080920b50010000000000000000) :=
(br 98
(k 6 18 0x3a47534c6694a39c688b71ae3245a88f1521a6608d502944934c5b95619a354950c11a22ac738cb1ae2a4bb)
closed_20_2)

set_option maxHeartbeats 8000000 in
private theorem closed_20_4 : ClosedState 238 (0x400000000000000000000000100000, 0x200000000000000000000000007e080920b50000000000000000000) :=
(br 64
(k 7 20 0x659223a4588890c925c1622489e15a3c815a249a626c688e91aa6084d8c310a25c688ab0da2446b8e9126354c70c11aa398588d718e6681d4d319a324738d72a41aa39c9b1862546986685b0fa31c4a891182748699965782acd30cb23c2c8cd1ae19630c6a8a91225686592a5a8658cd3142b46589516a1d4558c51ae31cbb)
closed_20_3)

set_option maxHeartbeats 8000000 in
private theorem closed_20_5 : ClosedState 238 (0x400000000000000000000000100000, 0x200000000000000000000000007a080920b50000000000000000000) :=
(br 110
(k 6 17 0xbd2b46a8ab16e3a4648748b7304588638c11e42ac4f8e91ae2c4648fe1ae30c6392215a27c748d11922945892e1ae34ca90d33143646995e1d2364568a916239cb5)
closed_20_4)

set_option maxHeartbeats 8000000 in
private theorem closed_20_6 : ClosedState 238 (0x400000000000000000000000100000, 0x200000000000000000000000007a000920b50000000000000000000) :=
(br 103
(k 6 18 0x294304b518a2344a8dd0f60d6254628cb27c5582b49716a2ac6e86d3243a43a46e9a6408e71861ce3243647d12a374528c32241f4398c314a2d46c95235c30c738dd1ae5d8b7)
closed_20_5)

set_option maxHeartbeats 8000000 in
private theorem closed_20_7 : ClosedState 238 (0x400000000000000000000000100000, 0x200000000000000000000000007a000920b40000000000000000000) :=
(br 76
(k 6 12 0xe91ba5b8cf0f619a364af07b1a2638638cd112354739621b2658739821923146888316a3346b8c72ec33c39cd91922ec244658c92dc6b8dd1d231cab)
closed_20_6)

set_option maxHeartbeats 8000000 in
private theorem closed_20_8 : ClosedState 238 (0x400000000000000000000000100000, 0x200000000000000000000000007a000120b40000000000000000000) :=
(br 95
(k 6 18 0xc71023546e87b14a224688698d92a432c5d86c8bb2bc738a526417c748c7152264b116e1a64a8c50d93241a22ece916e3544d99a0c71e4ab0d512e22434ca51863346e8618dd2c42a4588d3254b5)
closed_20_7)

set_option maxHeartbeats 8000000 in
private theorem closed_20_9 : ClosedState 238 (0x400000000000000000000000100000, 0x200000000000000000000000007a000120b00000000000000000000) :=
(br 78
(k 7 18 0xc31d22bc2388d1ae2243447499a16e2b42bc3d9d21d24b86d2ec6e83d8e73641b27486e96e354619560c331c6c8e72d43645b86b8b530c398688f6334a50bb1b22ac6188133c364638cd1a239c6197a1ba39c448b711e608d3)
closed_20_8)

set_option maxHeartbeats 8000000 in
private theorem closed_20_10 : ClosedState 238 (0x400000000000000000000000100000, 0x200000000000000000000000007a000120a00000000000000000000) :=
(br 80
(k 8 20 0x7913a3042d8e9364628e707512a314408970f639c6c9763741aa608cd0e91a24c86690e1d26e84698a2946c95e1aa25c448c51a226c7386295e2943d97e08d304408e9126334478890c12946e86098a1d22146297e1d2589a60bf34c364438b6192314548c11fc0d324c4195a3049717667821c5f8e71ba568d50763a434caf1825a833c5a86786e19e0d8631ba24c26c4988f16a548c534c5b97a0ad16a3a45888734c608c519e2545b8d532c6b83c86488730439c6e8d719e4886e8cf1ae4e8b11962f42ec649a6354ab)
closed_20_9)

set_option maxHeartbeats 8000000 in
private theorem closed_20_11 : ClosedState 238 (0x400000000000000000000000100000, 0x200000000000000000000000005a000120a00000000000000000000) :=
(br 113
(k 6 16 0x659a610e1845f8cb1a2638324970e61f4678b71a22d4528ad0d323c638af30431c5d8ab1ba4c832cd318e2f4688508b715e344c10c71ba30ca91563549b)
closed_20_10)

set_option maxHeartbeats 8000000 in
private theorem closed_20_12 : ClosedState 238 (0x400000000000000000000000100000, 0x200000000000000000000000005a000020a00000000000000000000) :=
(br 92
(k 7 26 0x608b503c9b231c6092e1fc479960631d227cd91aa4d8d11ce334344738d92bc32cd70d91d2334688408a233cbf0c73740ce304548af234528d512a2f4378d717e39c7b0639961cc6893227431ce30870c23443588f13a25c4d8e319a588c906c8e726c678e31965081e43b0fa3a4288991aa1cc5f8d71c6558639861d2334c5)
closed_20_11)

set_option maxHeartbeats 8000000 in
private theorem closed_20_13 : ClosedState 238 (0x104000000000000000000000100000, 0x2000000000000000000000000410000000000000000000000000000) :=
(br 91
(k 5 16 0x132668b1172274508ab0cb2fc2fca917a19e518c91ae0e52c44c8bd1921f46695e30c2f4b5)
(k 8 32 0x35c5f8c506b91a6087905f1363f89f19619645855832ca529c3087d0921dc6d8a91162e4508d70a73049106b97215c4f89b28c3145488b13e26c3887f2c42c46087589e2945e8294d928cc31aa09b3646284d9ca3ac2f4628ab27c30c6289a1d66d87f19642830ceb14e1fc728d91ae5685f8b114222c658c51865787299217a36c488428ea284658d7204314478af1923944f8b9274314196759622b46a8b9192204870588bf394cf02d86d1162e4c111e2645f86f1ae32c618cf18a1ca538db06f0b63145f95e19e3946b93a18236c5c8a70ea35ca32cc2cc728d719228c548508d73045686597a3543145e95e33c364c325417a408b117e07930c5f8db1823945f19e1824587299217e30c758a32cc9705989f15e274728eb31432c990c52546c8cf0fa2a41f4a33342c46a89f0d9162618588b31864a8bd0b328c538b915236cb5))

set_option maxHeartbeats 8000000 in
private theorem closed_20_14 : ClosedState 238 (0x100000004000000000000000100000, 0x2000000000000000000000000416010000000000000000000000000) :=
(br 94
(k 5 14 0x608c3162314418bf02f95e758d10eb2946c85d94235c5c8e7)
(k 8 22 0x2ec3b88f10e33c508d109318221c5d94e1a62bc498cd1823449b0d10b5354638cf2cc2d45c9c609b1c62cc2ec6396a2e40d26431c699ae16635c2cc718510be254408a1354304688d733c4389b13219e5c91a0d734c668e318e2cc3349b0d31aa29c6787b2344c9ce19e35c3b8931661ae508e70d7304718e52c434c3d8c113619e538e51c62c45c8d927c34c718e715204b034991621622646785f172468698c729c3043d85b13a25c5893e5f8498c115e2ec688cd17e1a24f82bc0d2646c9d60f63045d8738831aa5389111e35c23c6a8fa0cf176069323ac3acb10d31764d8678a727c3acbf30c35c758bf0d718634c9f1161a229c679aa2e4718719ca0eb034990eb1a2668d907198233ce70cd2cca5091182204618d11d611e2fca50d120c22c608af1a2598738af0c24d85f9c60a731c6c8c30c134c6889b23424c7584990a588619ca17e38c9f0b515e2fc698eb274c5))

set_option maxHeartbeats 8000000 in
private theorem closed_20_15 : ClosedState 238 (0x100000004000000000000000100000, 0x2000000000000000000000000416000000000000000000000000000) :=
(br 100
(k 5 14 0xcd1d62f44b89d162344718cf14e31c2d4c31ae0b931c8d)
closed_20_14)

set_option maxHeartbeats 8000000 in
private theorem closed_20_16 : ClosedState 238 (0x100000000400000000000000100000, 0x2000000000000000000000000416010004800000000000000000000) :=
(br 94
(k 5 13 0x1b22dc518f2274678669822fc718668d91827283d8931467583f8bf16e508e7)
(k 8 25 0xcb2dc4a8e70cf22c3a8c534c0be1945887719630cb71ce6c8628f21b2428589ae1622a43188b1b21dc4a8c530439c678c10d61dc478d70e73641b21596e4f8408cb18a3643644b93e2c4b90d11ae1ae2acd91a64e8678d311e24c628628d3274274b928c35c368e713a1fc608b90e713a28cd11265a81a60691e2544e8d118a39c5589f17e6a835c658b518a3545c8c3364b309d0c534c32c4b8f221c3445b8cb1a63648d1aa0f22749f08f1225a8cf182668698d717216e35c5c93e1ac6588116624c5f8c119e0ee1cc5a88f196364cd1aa5085f9c60719863b84f19a3446c87f05f9861c82fcc31a23a8659161961444687f1b23e8990bf1c63343c8992cc6a89d1722c42cc6196a2842fc6687f1722d49f39435c4a88b06a25c6c8d50d930c1a230ccf1aa3b85f9662d433ccd0bf1ae2c4438c116a3546993a3143146a8d728c2845a8951a635c628c32dc35c6c8c52e4eb))

set_option maxHeartbeats 8000000 in
private theorem closed_20_17 : ClosedState 238 (0x100000000400000000000000100000, 0x2000000000000000000000000416000004800000000000000000000) :=
(br 100
(k 4 11 0x33ccb10a2845e9ca3ac33cc10b5334628e7)
closed_20_16)

set_option maxHeartbeats 8000000 in
private theorem closed_20_18 : ClosedState 238 (0x100000000000000000000000100000, 0x20000000000000000000000004b6091c04d00400000000000000000) :=
(br 64
(k 6 16 0x548cb12a23c2bce50d2668c30ab1522bc618eb3146385d8c318e314d50a31aa688688688be1d4658b72c413628c658d13342b87b176264618b118e598658c51ca5c84f8b313a344d7)
(k 8 19 0xd90a21a43a830c8f3143e8b90c72ac4f8578771b2394498bb05d8ea3949509d18e3147d0c52444f8b51726a82bcb50eb10e20c4a8c5354314639560b93646596e30cb30c51961b232c4d0c71b232c728eb0be1ec4b86590a5784a8b710a2d43946295e3f85c8b71a64e83a85f13632c5b86993a2ac618b91f43549f2c40be1bcd51b22ac0ca3ac599963546c8832d44f86c93a13a354378b33142d44e8b71563acb92643643546196a19658830cb51aa18e588fa0de4889303f8b72c42dcb5156354950ab1aa30c9906c8952dc5a8d5156264598c72e4d702986f0fa34c691561d62acd509316e2cc410d51961ca488a21aa1fc658af16e2286a8e51523b817c7589732c4e88726c1e46a93e16e2a44b8b51762bc4e8c71aa1965c9326683f85a8992cc6a89d0d71ec7586a8c31ae1663145d13a4786593e1ae2d46996228cd1))

set_option maxHeartbeats 8000000 in
private theorem closed_20_19 : ClosedState 238 (0x100000000000000000000000100000, 0x20000000000000000000000004b6081c04d00400000000000000000) :=
(br 100
(k 7 16 0x3145b8d71f4638758d50ee31c598758d518e428638b32045d85a93235caf0d718e30c5b8728991765783b8991ae2dc7d134354658970fa28c328990de2e43d8bb186368d10af0da2543b8d716a3946893a13224431c9d172394cd)
closed_20_18)

set_option maxHeartbeats 8000000 in
private theorem closed_20_20 : ClosedState 238 (0x100000000000000000000000100000, 0x2000000000000000000000000436081c04d00400000000000000000) :=
(br 115
(k 7 20 0x638c516e2ec4d8831aa668598c718a5781e4cd15e2cc910428c52ac638fe18a2cc638d716e4e8638f61523145789d1862dc6b8c71f42cc658af2c4196638d3132334b506289d1aa668d327c35c6a94618e334c906299a34cb9)
closed_20_19)

set_option maxHeartbeats 8000000 in
private theorem closed_20_21 : ClosedState 238 (0x100000000000000000000000100000, 0x2000000000000000000000000436081c04d00000000000000000000) :=
(br 70
(k 8 19 0x2d4d319a2ac6c8c70d71ce2044c87715e3346a92a1aa2dc354b519a27c7d0ab19a39c4c98a1ae4d85b8e718e23c409720d51ce1843f8951561ec408b71322e4c709310a1dc348b9146354638911a26696616a3641fc6b95211e2acc515e18a2bc6c9220af3149f10218e22c4c8d711e2bcb30cd1b26899607f13a17c4798e364688d304798e628b90d72ccb106a8d7364638e730c13227455851122668d1152364588d50b330c5a9ca0e515e2d4b31aa1aa248690b31aa488658d11b44787d0e52044e8b919a1ecc9)
closed_20_20)

set_option maxHeartbeats 8000000 in
private theorem closed_20_22 : ClosedState 238 (0x100000000000000000000000100000, 0x2000000000000000000000000436001c04d00000000000000000000) :=
(br 103
(k 6 14 0x738cd0cd1d632c9516e23c6b8598d72742bc6b8e723425c6a8c311a39cb10991ce3346193e34c34c668e71662644689f1ae31cb909d15e2e4318728af234c9)
closed_20_21)

set_option maxHeartbeats 8000000 in
private theorem closed_20_23 : ClosedState 238 (0x100000000000000000000000100000, 0x2000000000000000000000000416001c04d00000000000000000000) :=
(br 113
(k 6 18 0x5d8c305c9ca4f84c8970e22a44789f1623545593a0c33946395e35c196728a31ce1bc5488f15e2c46b8fa12e2bc6b8c91fc2bc648649ca35c8d0c71aa324618b71762542c47d0e518e418b92d4688cf)
closed_20_22)

set_option maxHeartbeats 8000000 in
private theorem closed_20_24 : ClosedState 238 (0x100000000000000000000000100000, 0x2000000000000000000000000416000c04d00000000000000000000) :=
(br 96
(k 6 18 0x9b33462926598eb1a638c6185598e27430ccf0e518a4f8629ce1b227c57877136394758d319e588598b112228c408758af2545c9ae1a20fc2f8c50971c6598c317227cb50cd12a1ac3e86913639cc9)
closed_20_23)

set_option maxHeartbeats 8000000 in
private theorem closed_20_25 : ClosedState 238 (0x100000000000000000000000100000, 0x2000000000000000000000000416000404d00000000000000000000) :=
(br 95
(k 8 24 0x1521523884990219e4e8558fa354698558671022a43d87f1ce35c639320cd132498e726c33c688d32c42643e8d31ca2a45895e0669322c46995e13a33ce70c118e4982e15234c6b8cd0cf24c33c588d31ae394770b12bc73906136234398651ce35c6987d0d71ce608e50d32c49f0d31ca1f46789915e3ac5899604e8c7264cd1aa3944d8b11a63449706318e2ac698b11ca1523949b2e42bc598c70de24c5883a9a247833ccb1262645889b0be2ac334b31d635c4e8e72dc3946b8e71a2354c30c719e35c619c60931e4638589821ce4e8d31ca1a6394af16e126244618e71aa38c6993e2a4c5)
closed_20_24)

set_option maxHeartbeats 8000000 in
private theorem closed_20_26 : ClosedState 238 (0x80000000000000000000000100000, 0x200000000000000000000000057601f803d00000000000000000000) :=
(br 94
(k 6 14 0x10635c6796634c34c598d72542648906992e1ec3f8cd10e5c8d10cd1aa33c4187d0e22eca30d51462e4698891a24d86b8d327c1be5989b1aa2ecb70d719e37cad)
(k 8 24 0x5983349b0bb1964f8d70cb2044188513a2cc3349719e5888d1a60df0a233cd519a34c1a62bc6788d354b32543ac37cbb1462cc698cf24419e2dceb1964c81be6a92a334678eb04a95e19c5b93232c16e2cc95136418870490be3346592e12e3ac4c89b1dc224224678ea2648106f1d62dc9f1461a64e9721622cc7595a0eb19a354a311a32c698d70b124c2dc6b85987a1c42688d19e3349106b99a3ac5986b0ea22c334911262749b0d31d64f8578d319635c5892a688334cb0eb2dc32c6b8eb0ba2dc498771765181e4cf15e4c8698d12742649f0b31a24b86589f19a5c85889f13a2ecdf15a5a84c8759a21a61d4658b70d1234409721be33c7589f2d4568f60668bb3ac6899628c578518612e43d86590a1a220c3d8b92dc5683445d99a5a85888515a2dc5a9be3f86585d8d315a2cc4b8993542ec4b8ad16628c4f96a1be2cc4e86a8cd1664a8810e234c6784e8b32d4578ad3ac7d))

set_option maxHeartbeats 8000000 in
private theorem closed_20_27 : ClosedState 238 (0x80000000000000000000000100000, 0x200000000000000000000000057401f803d00000000000000000000) :=
(br 109
(k 6 15 0xd51761724e8d71961be4c8759620d52744c9261a24b87d0d12341aa4e86a87a1342f87f1be2c43e86891a22c65922075856518d516e2ec6b97a17a354ad)
closed_20_26)

set_option maxHeartbeats 8000000 in
private theorem closed_20_28 : ClosedState 238 (0x80000000000000000000000100000, 0x200000000000000000000000053401f803d00000000000000000000) :=
(br 114
(k 7 19 0xb10b11dc4d8a31b62e42c46d8d117227c790cf24419e598cb2242dc6f93a1962bc588db204056518911762245997a33419e688659122044e8cd1462f46d91a0b30da26cd11b61ec6f8cd19616e22c578bb1b6469061962f45189d172334ad0cb1762544d8570e6274678cd1f41022c4264830a21e4469a236c568cd196428eb)
closed_20_27)

set_option maxHeartbeats 8000000 in
private theorem closed_20_29 : ClosedState 238 (0x80000000000000000000000100000, 0x200000000000000000000000053400f803d00000000000000000000) :=
(br 100
(k 7 19 0x3544f88d0ea0a312e2e4d319a678758cd17a4485796211a224378cd0fa214418b91022f45889f1d6728588e50b52cc25ccf25426c518b70bd224668af10e16e32cb119e4882d4568b73ac728cd14619a679261d615e2b4b30711a228c569260c63d8578ad19a27c890e519627c5110e458758d317a27c4488d12622cdb)
closed_20_28)

set_option maxHeartbeats 8000000 in
private theorem closed_20_30 : ClosedState 238 (0x80000000000000000000000100000, 0x2000000000000000000000000534007803d00000000000000000000) :=
(br 99
(k 7 17 0x6696232457820c658b32c4648d319a15e6892a16e32c669221be32c668d11924b86893a1a61d4178cb1b611c4895a1a60ad3245a96e1ec6f8cd0cd32c8d06696e37c6586695a2ec9b01bcb31363346799227469833cc92b4658df17636ca30db07d0d3106244ad16e2249b1762c45a8df0bb13a2d44d92a17cbd)
closed_20_29)

set_option maxHeartbeats 8000000 in
private theorem closed_20_31 : ClosedState 238 (0x80000000000000000000000100000, 0x2000000000000000000000000534003803d00000000000000000000) :=
(br 98
(k 7 18 0x394891761e46383ac578c726c3ac5892e2ecb30df196418cf0b30c732c930cb16637c6b8bb26424c9d0d53443445d93e1322b47289d1ae31c3f88b17621c498c91a26d8448c919e0d53ac648db19e598d11ae5e81964598e3944e89f17a2bc5d8cd1ae36c688d52343546f85d92e3ac6789911a1be4e89f19a32cb9)
closed_20_30)

set_option maxHeartbeats 8000000 in
private theorem closed_20_32 : ClosedState 238 (0x80000000000000000000000100000, 0x2000000000000000000000000534001803d00000000000000000000) :=
(br 97
(k 7 18 0x578cd0c91d6334ad0ad28c2b4518f21d62dc66912196428658ad19a28c990ad274698668e526c5d8d70b312e33c5d89d1624a85787292e3ac4986f8eb1e44e8bb1ae334c50b11021be4b87b13632c758db14634c6497207b1766f8ad14636cbd)
closed_20_31)

set_option maxHeartbeats 8000000 in
private theorem closed_20_33 : ClosedState 238 (0x80000000000000000000000100000, 0x2000000000000000000000000534000803d00000000000000000000) :=
(br 96
(k 7 19 0x1a630c5184488712e1ac4f99619230c698cd0cb1ae5d8758c32f4950c319a24c518d32741622dc648d317a4a8c31123e85187b1d6244458931ca1bc6685f13a354d10951d614c3448916a334518c30c621c3e8c92bc5c8658d50e217c728d11d66285e8c931c22c6289d1ca28c5e8c912e2bc698c7172568df)
closed_20_32)

set_option maxHeartbeats 8000000 in
private theorem closed_20_34 : ClosedState 238 (0x80000000000000000000000100000, 0x2000000000000000000000000534000003d00000000000000000000) :=
(br 95
(k 7 16 0x1d60b310630c9d2f43ac6d8af24436cb51263943acc90951326585b8d51a232c5d89927c2ec648cf1a232c6d9720db37c758bd0fe3246589319e5685d85d1022dc5a8cb15a2e43b8e51d61d632c9f192608608cb1a22d45d87316637cc7)
closed_20_33)

set_option maxHeartbeats 8000000 in
private theorem closed_20_35 : ClosedState 238 (0x40000000000000000000000100000, 0x200000000000000000000000079c1440812e4010000000000000000) :=
(br 63
(k 5 10 0x678679ae2ac5286b8e318e2c47315a1666d86d8b11b25782acc115a5c8c9)
(k 8 20 0xbd0491aa1bc638fa1cc6c8990d535c718af02f84c8b5234244bd32c14e3c8970511f4468b5176609860bf3546c8d70d71761f4c716238c39824c1a8bb16215c2697e26438c5d8c12f43786b8c92bc7b2842ec32caf1223046c8b10e317a3546c8b32942d4608609962ec63986568354658c1324458d704f2945881bc718472fc6b88d2845a95615a2f46b88b18e166418971b23545886c8bd29411a568d717a31c5995e0c135c579422acdb06598614e294718cb17622c588e2186578324558aa1861c84715e1c47d07b15e508578cb18e1e4419b614e364598c31965690a0af16a2ac5f9aa30430cad2e41963646a8b317a6d8bf1922d432c6a8c91c62fcab0af16a35cad0632e48f0b317e1aa468851b622c16a3245d8d932c990bf166588588a515e264599120d91921f4cb1822246d92e1963644c8c923c1b65a9421761c46d89714235c6c8b12b4cf))

set_option maxHeartbeats 8000000 in
private theorem closed_20_36 : ClosedState 238 (0x40000000000000000000000100000, 0x200000000000000000000000079c1440812e4000000000000000000) :=
(br 64
(k 7 14 0x1562642e4588659562f4649420ab18c5e8fa1aa2c45e8ab2ec38c710a116a5683e91a0fa2bc358bf1561d45e8568e20ad1826591a6182b49911a2ac4488f1ae2c4428a1192678478af0c70f225cc30af19e23c4b8d715646822c8d13235c710fe2c4db)
closed_20_35)

set_option maxHeartbeats 8000000 in
private theorem closed_20_37 : ClosedState 238 (0x40000000000000000000000100000, 0x20000000000000000000000007941440812e4000000000000000000) :=
(br 111
(k 6 14 0x32c4c8db1aa35c7187197a2c45382bc991222945988f2e42c4718a70db14a224cb2ac3246a8971b62e42e4ab2841866d8d71422c45c8bd1c6568678cb19235c7f)
closed_20_36)

set_option maxHeartbeats 8000000 in
private theorem closed_20_38 : ClosedState 238 (0x40000000000000000000000100000, 0x20000000000000000000000007941400812e4000000000000000000) :=
(br 98
(k 6 17 0x658c118e2645c86f1be1b23f8bd0cb1825388f1421b62e4638bd24430cad16233c2045f86518e23c5e8b9162364af)
closed_20_37)

set_option maxHeartbeats 8000000 in
private theorem closed_20_39 : ClosedState 238 (0x40000000000000000000000100000, 0x20000000000000000000000007941400812e0000000000000000000) :=
(br 74
(k 7 17 0x1aa0de6b89119211a528528c119e568ab1720b335c528ab172184d905d9422bc6c8b31c62ac5c8fa0bf32c378b91923f82ec598d933c718c90cf2445c8ab2d425c5a87b1b224c5d8ab0f232437824ccb2fc5c8ad30c324528b91862ac6598e1422bc658b513230c568cf37c31c3c88d16a2bc6785f8af30cc5)
closed_20_38)

set_option maxHeartbeats 8000000 in
private theorem closed_20_40 : ClosedState 238 (0x40000000000000000000000100000, 0x20000000000000000000000007941400812c0000000000000000000) :=
(br 77
(k 7 14 0x14a25c598578d91821c6639422542946a86f1663044795608b14e5f8bd1b6588df0c716636c1b8e317e2ac3e86b1be6186186f1c637c538b312e2bcbb0d518223c4b8d917e2f4619720c315623ccb1be2fc5c8c115e2c4c5)
closed_20_39)

set_option maxHeartbeats 8000000 in
private theorem closed_20_41 : ClosedState 238 (0x40000000000000000000000100000, 0x2000000000000000000000000794140081280000000000000000000) :=
(br 78
(k 6 13 0x559be1be648b10df11e2cc950bd1061cc488c918e2eca10df2e43546f8b31762e4db0c31263546c8bb1b6568568db0b62acc50528921d4628a11922fccf)
closed_20_40)

set_option maxHeartbeats 8000000 in
private theorem closed_20_42 : ClosedState 238 (0x40000000000000000000000100000, 0x2000000000000000000000000794140081080000000000000000000) :=
(br 81
(k 7 20 0x993143888112a36c6f86f0f22b4c304b88d17c5089b10223c628e330455867966106204568df12e23c598ab2e435c5987f11e1bc6f8cf09b32c718c705f1c6608658c11c65586386f15638c6793a5285c8cb14a25c638930f61bc598cf14e28471992172364628678810f632cc9186578648a515e2ec2e47d15a3645987b1263046d8e306589718238c3d8bb26c649425e8d5)
closed_20_41)

set_option maxHeartbeats 8000000 in
private theorem closed_20_43 : ClosedState 238 (0x40000000000000000000000100000, 0x2000000000000000000000000790140081080000000000000000000) :=
(br 110
(k 7 24 0xdb18a1f43f86d8972343c8c71660b11664686d24c4a8c90a723cc11be1922cca30b317e528538609262444b88f11a314bd02f8d717a6086494638c6f90a0d73045f86094e274588df18a448558e317a36c810a30fe364718df2b42b4448911262c44d8c51c62fc6c95e1be3046286f9563644d8bf15a5c86f8b3182364558ad11636cb5)
closed_20_42)

set_option maxHeartbeats 8000000 in
private theorem closed_20_44 : ClosedState 238 (0x40000000000000000000000100000, 0x2000000000000000000000000790140081000000000000000000000) :=
(br 79
(k 7 19 0x6a8b514a2846d86c87f16a0d93549b0ca5c86d8710fe23c498ab17e0bf154b50c329c6f9821aa2ac538bf13a33c5a9761aa2645a8df17633cc90b928c1c637cb919e2945a8c3192364af0bb142244678af11e2d45588114e2fc6098a19217c47877126204528a716a3646d8d717e6e833ca51c62843d8c111e354538b51ae374ad0d51822ec354a7172314304ad0bb1c650871946374bd)
closed_20_43)

set_option maxHeartbeats 8000000 in
private theorem closed_20_45 : ClosedState 238 (0x40000000000000000000000100000, 0x2000000000000000000000000790100081000000000000000000000) :=
(br 102
(k 6 17 0x7f18a132314cb1623245983749315a3144f88329c030449284bd24c4f8bf18a2c45c8b326c32c6d8b312a1f4378c717e354648cf18a18a5c86493e5586585718e2fc648850ea2646289d0c126c67860956618e3)
closed_20_44)

set_option maxHeartbeats 8000000 in
private theorem closed_20_46 : ClosedState 238 (0x20000000000000000000000100000, 0x20000000000000000000000005d64120032b8000000000000000000) :=
(br 94
(k 6 15 0x528af1a21a22fc611d61d6498344af1b24a85b8d1274344b50ad1b21f44e8d72c437c479421422945a98218a1fc4388d16a5d85f8b70fa2eccb0a10b316e2bc689be3acb9)
(k 8 21 0x6f8d115a35c37c6083acd10ae20c3a8d91be29c5f8b92b417e5698a5282cc538a11a22d4758d937c6b8cf182314419621a635cbb0b517e1b23149d0af2344186f8c118e3145f97234c0af35cd10af11a5c8bf18233c598c5254b70bf0ea2cc5a88b15e1421d45699e20c6b8d906998235c6c85395a5882d4b919e304810608b92b46f87b0d92c46791a16a30435c5a8c119e4e88d0bf1064a96e0b73645898a3e82b46396e3ac678a70698d72dcb909514a2bc3b8d71761d6569621be31c6794219e284758d317637cc10a10d222c5d98a07596e304a5364870cf18234420c6c8df29434ca70c119e2b43f8bb2842e4538d116e3648d0b91a6629961a22b43e87716635c37c3acad0af17e2d4c12c431c2b4d919e2346086c97e1ae7596e19e3accb09d14222c598951b232cc523c1d656819e6997e2bc6c8b30d310e3aca718e344c10eb04e9ae2d4d90cf34c608bf18e5b8698bf32c93))

set_option maxHeartbeats 8000000 in
private theorem closed_20_47 : ClosedState 238 (0x20000000000000000000000100000, 0x20000000000000000000000005d60120032b8000000000000000000) :=
(br 106
(k 5 14 0x698b91662249515a3645a8698b524c5285d8d327437c6c94215a538c1)
closed_20_46)

set_option maxHeartbeats 8000000 in
private theorem closed_20_48 : ClosedState 238 (0x20000000000000000000000100000, 0x20000000000000000000000005d60120032a8000000000000000000) :=
(br 76
(k 7 20 0xa12b4628ce06b1a232c3d8a71e4638569422543ac8511a6c8364ad1962e4428cf22c2dc678c50d62046893a07a3ac5b8a705e364c10c10eb274509620b92b4658b11d62546089d17a2dcbb0d111623c5d85f96236431c6b87d1623648719e6f83d863972294498c52d437c608d916a294d5)
closed_20_47)

set_option maxHeartbeats 8000000 in
private theorem closed_20_49 : ClosedState 238 (0x20000000000000000000000100000, 0x20000000000000000000000005d60100032a8000000000000000000) :=
(br 97
(k 6 15 0x2e485264df14a1ae354498bf17a4e82c4830f21d45986717e1be5e85e8d5274af05f9722f45788b1aa5a86b98e29c2d46f98217a1dc758af0de29cbb)
closed_20_48)

set_option maxHeartbeats 8000000 in
private theorem closed_20_50 : ClosedState 238 (0x20000000000000000000000100000, 0x20000000000000000000000005d60100032a0000000000000000000) :=
(br 75
(k 6 17 0x658c1176182588b50d92bc5982d46197625418c6197e2bc589720af34c6c8618b93045288f16a6a80d62cc2c96220c308eb2e4508c71963546c820cb91b23548719e6f8d1)
closed_20_49)

set_option maxHeartbeats 8000000 in
private theorem closed_20_51 : ClosedState 238 (0x20000000000000000000000100000, 0x20000000000000000000000005d6010003280000000000000000000) :=
(br 77
(k 6 15 0x1aa3ac6086c8df1aa35cad0568d731c6f9a21822ec308eb31425c6a89d14e5c8698d917637c5095e1b2254418cb1be3446a8c711a1b257875972304b704e8d731c608d50da2bc688d90ca2e47597a18237cc3)
closed_20_50)

set_option maxHeartbeats 8000000 in
private theorem closed_20_52 : ClosedState 238 (0x20000000000000000000000100000, 0x20000000000000000000000005d6000003280000000000000000000) :=
(br 100
(k 7 19 0x4195a2dc17e7586d18e234538cf1863446a8d32741625b8c31aa34c850b71622fc6986d14a2b433ca718618e428478c70cf17a43885284c11960c532c2345889b12630cc11a22e49707d1d631c6789318625c5e86194a2e4b504e96e25c638a71421bc5f8c31725d8628a718e2e46b8538c118e5686396a3448b)
closed_20_51)

set_option maxHeartbeats 8000000 in
private theorem closed_20_53 : ClosedState 238 (0x20000000000000000000000100000, 0x20000000000000000000000005c6000003280000000000000000000) :=
(br 112
(k 7 30 0xd32dc6087d1725f96a33c628d515a294508891362746b8d91761b22ec5f8eb0f2538568c12bc6885d8d315e1f4870d515a2f45b88717e1643645e98213a2b4af23c15a758d309e1e4438d71760ea2ec4e95e408354d31b23ac568bb20c2d44e89b0d620c3c88717629c6b8d905b95a35c8f1a234c7f067982354418d70d92ec568d11722bc8b06b9a61a6248830d722c5786996621c678678871ae3f8bb2341066a8c11763ac97)
closed_20_52)

set_option maxHeartbeats 8000000 in
private theorem closed_20_54 : ClosedState 238 (0x20000000000000000000000100000, 0x20000000000000000000000005c6000003200000000000000000000) :=
(br 79
(k 7 18 0x2f4628cf2b434c5f99617e35c990528d33644a85287115a588991c22f46296e0d33acc90314a532c971aa30c0d134c7596e33c658970cb2846a8d92bc16e688d91ae294478cf132354619be0d13ac6f8a10da324458c302b25c6a8c517e29cb90b11b23244e8d512e34c708648c31726283a88514e2bc629422fcbb)
closed_20_53)

set_option maxHeartbeats 8000000 in
private theorem closed_20_55 : ClosedState 238 (0x20000000000000000000000100000, 0x20000000000000000000000005c6000003000000000000000000000) :=
(br 81
(k 7 18 0x7f1824b8af15a18e6b8df0eb18a34c598df12e1d46b99e1d633c6b93215e37c758970af304478a70ce2b4b506b95a25c6786b8d329c2b45289530433cb532416c3d88108231c578d31a20a5344408eb2d43ac698950b66084989d324b70a51be17c3487d0ee1fc4786493619e344af0c914a5a8b72f434c5b8df1ae314294d912e2649f0bd18e35c35c9d1be2b44f8b52ec34c6b8d90de3044b87b14e27c5d85796e708d5)
closed_20_54)

set_option maxHeartbeats 8000000 in
private theorem closed_20_56 : ClosedState 238 (0x10000000000000000000000100000, 0x20000000000000000000000005e614400871c400000000000000000) :=
(br 64
(k 5 10 0x16e49833c438b332cad0c116a196549aa27434c4e8c110e2dcbd0ab15217a4e8b51ae354df06f9962f4b9)
(k 8 19 0x35c116498d919e5886d3545d8c90c909316e2ac5897614e23c6f8d317e3c8c32f42f4618b30a721c5b8bf1161662ac6c8bb24cb50bd0a72d46c8cf0cf324750bf1d629c196448cf14e6a84d9be2d46b9521122f42f4c304f94e26c711a61be304cf1662ec9d06c94e1b4678c11663ac5e8bb0699b24e84e87318235c9b05b9d633c22c539aa1946086d0a726c4e95217a29cdf2b42ac538b10ea1162cc8717a16e33c458b50df29c6a95214e30c598bb2746b85e89d26cb90d90d914e2fc4789b2b4608d70c12743645c8ab1be5a8c91fc1b2354758df2f42ec538731d6548cf033c3d354b10bd1aa2c44d8eb1765c86f96a16a2e4d70679a637c5986f9d623c5a95a418658d90eb1b237cbd0bf16a37c4389d14e6a8658b50b717e5e95a17a2ec398650ea3644e8a730c3545a8ad35c2b46b8d91be17e6a98233c91))

set_option maxHeartbeats 8000000 in
private theorem closed_20_57 : ClosedState 238 (0x10000000000000000000000100000, 0x20000000000000000000000005e614400071c400000000000000000) :=
(br 87
(k 5 13 0x608df16e35c2dc698b50ea35c4f95a33c37c5e8d32742f44d9720c12b44e8df17e1546b95219e658d9)
closed_20_56)

set_option maxHeartbeats 8000000 in
private theorem closed_20_58 : ClosedState 238 (0x10000000000000000000000100000, 0x20000000000000000000000005e6144000718400000000000000000) :=
(br 74
(k 7 17 0x1966a9662ac3c89d0b113a2b4cf18616e33cc90b11662b4c106799624c2d87f1ae5f82dc931b25a86a87313a304558b11362fc5a8d72a40b1034cf1ae3045a89d1aa0fc3289b11e2fc379720d91d45b8b509e5e8588bf1a62dc2dc6597a2d4df)
closed_20_57)

set_option maxHeartbeats 8000000 in
private theorem closed_20_59 : ClosedState 238 (0x10000000000000000000000100000, 0x20000000000000000000000005e6144000718000000000000000000) :=
(br 70
(k 6 13 0x1ae2fc588af0d930c364cf0d32cc5d86b8871aa25433c4a9522d42ecd92b43646a88f19e5c85f8bb0ea2d4c90cf0ba1aa5c88109f19e4a9be13e2f45f8d71262eccb)
closed_20_58)

set_option maxHeartbeats 8000000 in
private theorem closed_20_60 : ClosedState 238 (0x10000000000000000000000100000, 0x20000000000000000000000005e6144000710000000000000000000) :=
(br 75
(k 7 16 0x1b229c3ac6a97a2ec5789d0d52d43d82f91e17e254a908916a2fc3f89d17629cad0bb2ac2ec4389517e5c8548b513a2f43f8569a66081d44a8c12b4364699522ac4e86f1721b234ca71d667832c9517e1ec488d510217a32c8713e2acdf)
closed_20_59)

set_option maxHeartbeats 8000000 in
private theorem closed_20_61 : ClosedState 238 (0x10000000000000000000000100000, 0x20000000000000000000000005e6144000700000000000000000000) :=
(br 76
(k 6 13 0x5f8cf1922ec6f89d16a1b22ec608c335c1766c95a2e429c5688d17613c499960cf22c3b89f1961c42d4811262a46c95e1962bcb7)
closed_20_60)

set_option maxHeartbeats 8000000 in
private theorem closed_20_62 : ClosedState 238 (0x10000000000000000000000100000, 0x20000000000000000000000005e6104000700000000000000000000) :=
(br 102
(k 7 15 0x32c6c8c312621c478bd15616a4b89d0cb1b224ca90a91a616e478eb1b237c9b09b1522f4b10698892b44988f17e30c658d92bc2f46c8cf1be2a44d8d30d932c33cbf1260c32543e89d19e114588bf2ac2b44996a19e24c559922eca7)
closed_20_61)

set_option maxHeartbeats 8000000 in
private theorem closed_20_63 : ClosedState 238 (0x10000000000000000000000100000, 0x20000000000000000000000005e6100000700000000000000000000) :=
(br 98
(k 7 21 0xcb2bc6789505995e33c89020c359225789519a168578b5234378608cd16e3ac6c8cf2b42bc6b93619e2bc3793a09310e658c319e1bc7592e0bb1361943498233c6493e1b22546b89d1021b2304650d911435c690c127c678669963887586b1362e44f8c119e35cd50cb19e3ac6a8b51725381662d4389822ec930389262b4378c32bc6a97e12e2744a8cf17235424c3e8811962e4c126430c6a89317e2dc6597a19e2545986a9d6334b1)
closed_20_62)

set_option maxHeartbeats 8000000 in
private theorem closed_20_64 : ClosedState 238 (0x10000000000000000000000100000, 0x20000000000000000000000005e6100000600000000000000000000) :=
(br 80
(k 7 21 0xd533c1525f8c91a61d43f94e1aa4b8df1b22743ac4e8d31be5986f86f1923345587d12a1a63ac9f0df29cbd0cf1b23243786493a2f4ad0ad13237c3f8cd2d42fc6986f99a2b47596215a2f43c8b51aa3246f8698df2c4b70b30d31d45f8b516e16e588d92bc3546f8b114e2dc658bd1922fcb90eb16e2bc5c89d16a27c538c91b26286c8b91023142745c96a1be2d45c94e24cd7)
closed_20_63)

set_option maxHeartbeats 8000000 in
private theorem closed_20_65 : ClosedState 238 (0x10000000000000000000000100000, 0x20000000000000000000000005e6100000400000000000000000000) :=
(br 81
(k 6 17 0xc30bb2b46085d8eb186628314618ad3645d8df2740ae29cc51be5984d97218a24c6588d0d72b4a11a60eb1962e4c513a34c6f8d92bc204cd0d71be5485d8d91725586289b0ae204558a10f62e4698df1665b8d5)
closed_20_64)

set_option maxHeartbeats 8000000 in
private theorem closed_20_66 : ClosedState 238 (0x8000000000000000000000100000, 0x20000000000000000000000005f2240ec4100000000000000000000) :=
(br 89
(k 5 13 0x18632c6e8a30d52e4448c50991d635c9119e12e32c6e8c71aa3ac528911361ba4c8890cb314b1)
(k 8 22 0x4687d1d633c4a89914e354364659560ab14e244851b21921b26891a1b23246888d18e6597210a234638cb0d52ac6b91217225c758d71923f832cb91861726390204d93a648791ae1aa2ac658cf2e435cc32a43644d8ab0ea2446b86e99619e3544d8d714e4f94a0cb22c4e8991020cb30c5c8dd1aa5482e45499225c678d528c30c6a8dd26c6b8458b919e19e4487918e25c1ae4589d27c6e8d5136528d11d662830c3c8649466283893a17228c8111a2643548f0c535c22c4a84913e16c478cb1ae688688d711a2544c9360cf0ca104448713146889911a35c5c8dd2a41166289913a1ec408d52946c95e19612a30c2e4812bc3f88511a0c532c9114a0b92bc970af1963b832cc51ba5484d8a512e23cd90b935435462832c453249f09f1d61b25c8d52743246288d3441b2234cb17218c528c929c1925c8c51aa344c706895e29c3b89f18e364629320d91863a89712a1b24e8570fa2146a8c72acb1))

set_option maxHeartbeats 8000000 in
private theorem closed_20_67 : ClosedState 238 (0x8000000000000000000000100000, 0x20000000000000000000000005f2240cc4100000000000000000000) :=
(br 93
(k 6 14 0xaf2542bc991ae1a21bc448cb26c1525c8cb23422c911661a21d4358991862ccb10cb18a33c9f14e2ac518dd)
closed_20_66)

set_option maxHeartbeats 8000000 in
private theorem closed_20_68 : ClosedState 238 (0x8000000000000000000000100000, 0x20000000000000000000000005f22408c4100000000000000000000) :=
(br 94
(k 7 15 0xc52bceb0d519e344a3075254638628750e2618579760c71523c867192658488991aa224678bb1d65986889535c1925c8b31aa32c5d8d712a538618c50eb2cc468bb19629c689620ea25459865186274638d91d6172688a717635cab0cb12a1a43d8d70d72aca5)
closed_20_67)

set_option maxHeartbeats 8000000 in
private theorem closed_20_69 : ClosedState 238 (0x8000000000000000000000100000, 0x20000000000000000000000005f22400c4100000000000000000000) :=
(br 95
(k 7 18 0x1b2588af0b115e35c6a9a231c2c46884593a1164c97229413a618d11622146b8a52a417a688c314a2a47592a1863446b8951d62f42f46c97229418e339965582f4659561d634495152538648830f626c4289716229c758cb0cb1724a84589530c5285e9524882c44b1062342f8eb0bd1123acab14a5981f4990d62cc6b8ab2ec3645e8b317630cc5)
closed_20_68)

set_option maxHeartbeats 8000000 in
private theorem closed_20_70 : ClosedState 238 (0x8000000000000000000000100000, 0x20000000000000000000000005f22000c4100000000000000000000) :=
(br 102
(k 7 18 0x29c639a235c3649919e354ab14a0cb11e1f4ab1123146e962324294628cf11215633c912cc2ac588951663249b09912a20c4389b19e618658c319234497065962294628dd19e3246193e15621c448c519e30c6a8d71ba548a3)
closed_20_69)

set_option maxHeartbeats 8000000 in
private theorem closed_20_71 : ClosedState 238 (0x8000000000000000000000100000, 0x20000000000000000000000005f20000c4100000000000000000000) :=
(br 105
(k 7 17 0x1a223caf1220ea2bc4688718635c6e8d519e5185993615e2ec6793e12a27c6894e0973245e8cf1721ec4689b17e29c6a8af19a5286889f17622c679560fe324438d108629c4689b19618a26cb30c51663543989b14e21c5f8d125c3145c95e27c1fc40895294b106690a254658d71a22ac344b10dd18a5d8598688ea18c6788f19a196528ab2f489)
closed_20_70)

set_option maxHeartbeats 8000000 in
private theorem closed_20_72 : ClosedState 238 (0x8000000000000000000000100000, 0x20000000000000000000000005f2000044100000000000000000000) :=
(br 91
(k 7 17 0x19234c6c8d711a2443349506c8662546388d0de34c9d09d33c1dc408c71a233cb90890fe334638d91761ba688d30dd1924f8952c435ca90d70f626c468cd18e2c46994a1ae364ab09b1a62245886c98a136334c31d6598548d715627433c950bb3146386b94a1ae5997a15622c598d316230c4a87d1921b24d8c51ae3acbf)
closed_20_71)

set_option maxHeartbeats 8000000 in
private theorem closed_20_73 : ClosedState 238 (0x8000000000000000000000100000, 0x20000000000000000000000005f2000004100000000000000000000) :=
(br 90
(k 7 20 0x3743988d29c5f8339d62dc1a22e46a8f25189901d4d10f6224cb0cb1a25e95630c344398d51921fc152658dd14e1cc4c9562dcb10cf1722344489917e35c6e8b71860ce5892a31c1a228c6a97a4e819ccb3144f8658cf1aa3746289514a27c30c3d8bd1aa294811322e4af0b91861d43f88919e2bc35c9917e37433ca3099314b30bf172324598c51ba30cbb)
closed_20_72)

set_option maxHeartbeats 8000000 in
private theorem closed_20_74 : ClosedState 238 (0x8000000000000000000000100000, 0x20000000000000000000000005f2000004000000000000000000000) :=
(br 80
(k 8 24 0x3341a25893628c1aa2c4d114a364af0d52e40c52c46b89f22c4a87f18e2444b8d119a0c52c4b91466584d88909635c4f86599a28c6a89114a19a32c6c972558628a317218e6589f0c7294eb0eb1962ac668d72a437431cd708d1aa66891146598658b313e28cb50911ae13a364638dd26c558b90e62347586b94a18a588b32dc214344b116e1d4538ab1ae3145a8b3146374bb0d10d215c5a8689222e4378d51ae172254638a71ae558268570de5982ac792942ccb71765e8688b71722ec468951ba2cc628628b916e2ec558b32f4d3)
closed_20_73)

set_option maxHeartbeats 8000000 in
private theorem closed_20_75 : ClosedState 238 (0x200000000000000000000000100000, 0x20000000000000000000000005fa180500e10000000000000000000) :=
(br 102
(k 7 21 0x348bf2dc658d5176598c105d8ab2dc810ad1662fc2986f1822ac6e8ee18a4a8658751261bc9f0c31f415a2fc5d89f12a5b8ab1fc18a478511062746e8bb1aa21c4f96218a1fc9709f176648588598d92dc4f8c90e22fc9b05889f19cb50d71aa2044a8770fe1aa4b8b113e3745f82c4672d4890ab1aa2d4a1)
(k 8 24 0x35cb71621760d46b89f1922fc0b21fc6496e2ec1a8bf13e23cd907f18e21cb12b41a6588b71aa2ec2c4438d72a46c92a0639262bc6c9aa2c4378d32841a62dc6492a2c4478bf2cc1ae31cb106395a2ec509aa2a4192354d718e4a8b31f435456835cc92dc6590a0c91b22243496e16e5f8a10de1ae548bb16634c9d0d71b21422cc6c8d31361b234caf3542cc578d923c2246c856916254598c72dcc50a912e2ec6386a87b10a31c1f89b35c3143e9a613c3146b91e1fc6c8bf13e5582544389f35424ccb17e3642fcab04d84d0f2284cb18a588b337415a35c5988f1ba2fc8b0ce3144f84f8a1126314b11b2142364358b117e4e96a1ae34c498cb18a37435c658dd17e17e5a9620c51ae588c913e2dcaf0d31263146e95a608658b718e3544f85f85d10e2c49d1a616227c4387d196568698d93142fc3b8c716232ca91561aa608374d52ecc3))

set_option maxHeartbeats 8000000 in
private theorem closed_20_76 : ClosedState 238 (0x200000000000000000000000100000, 0x20000000000000000000000005fa080500e10000000000000000000) :=
(br 104
(k 6 16 0x5d93a18a284af0ea23c6e8c70c51522d46e9226a8c119a364154ad1361864f8126579aa1d4558b513e2fcc9)
closed_20_75)

set_option maxHeartbeats 8000000 in
private theorem closed_20_77 : ClosedState 238 (0x200000000000000000000000100000, 0x20000000000000000000000005fa080100e10000000000000000000) :=
(br 94
(k 7 16 0x698c90fa20c6c8bf0bf27c12e21cc51a21a2498314af2744d8639562841843b8831265689f35417e2c42845893e244648b334c34c9b12a6585f8cb0cb1f43546286f10e1fca109f3743b9520931a21a45587513e3746713a31cb50d11aa2bc558cd1922ccc1)
closed_20_76)

set_option maxHeartbeats 8000000 in
private theorem closed_20_78 : ClosedState 238 (0x200000000000000000000000100000, 0x20000000000000000000000005fa080100e00000000000000000000) :=
(br 76
(k 7 17 0x27443871136334548af3543345f8d72b46e8cb0d91ba3344a8bb18e32cb708b1663644e96a196354318cd1ae26c35c6e95a1ba5a96217e3441e4dd0dd17e1dcad15e5e8588b713a1ec3f8a10dd2f4688689566082fc6e9a22dc5a8cb11231c588bb182334c3)
closed_20_77)

set_option maxHeartbeats 8000000 in
private theorem closed_20_79 : ClosedState 238 (0x200000000000000000000000100000, 0x20000000000000000000000005f8080100e00000000000000000000) :=
(br 109
(k 6 12 0xc917e35c374991562c4c10850ee20c618d116219a31c5893615e4c8488831ba24c5f97a284ad0d91322b43a8d310231cb7)
closed_20_78)

set_option maxHeartbeats 8000000 in
private theorem closed_20_80 : ClosedState 238 (0x200000000000000000000000100000, 0x20000000000000000000000005f8000100e00000000000000000000) :=
(br 103
(k 7 21 0xd9182134668ab2dc378971b60bf2743c8ab19a24c378bb1621f4d7106116304498d732c3042c44f9961bc4b86597e2ec4c8ab16e3349505a8aa1f43485f1620aa2dccb0e23346d9420a917e658db2f42544e8d917a578d31a217a628c7)
closed_20_79)

set_option maxHeartbeats 8000000 in
private theorem closed_20_81 : ClosedState 238 (0x200000000000000000000000100000, 0x20000000000000000000000005f8000000e00000000000000000000) :=
(br 92
(k 7 24 0xc70679962b46d8c91fc3786c87f19a2b4678cb0d22644a8890cb31c6496e1b633cd306d99a192638850d64d8678d72a41a66583195a1e432ca913a5e8c50628cd2dcab0478c72b4d10cb30c2dc479ba13e324688dd15636cb50678510ba1a45688915e1fc4c8d335c668c31ba2a4628d113632cc1)
closed_20_80)

set_option maxHeartbeats 8000000 in
private theorem closed_20_82 : ClosedState 238 (0x200000000000000000000000100000, 0x20000000000000000000000005f8000000c00000000000000000000) :=
(br 81
(k 7 25 0x3245d8950254329a221c3a8c92bc5d8d91965e8579321f427cab0d125c2bc34cbd11e1ae558d131413e344bd12a104448ab11e35ccf0d118a6683288f1922646689b1a2314c108919a204478a11b62643e8d712a32cb30cb17a264598971b2192668db2d415e6b8628270826689f0ea2d46796e30c0fe1f44c8ad2f44d88f1666e8d5)
closed_20_81)

set_option maxHeartbeats 8000000 in
private theorem closed_20_83 : ClosedState 238 (0x200000000000000000000000100000, 0x20000000000000000000000005f8000000800000000000000000000) :=
(br 82
(k 8 22 0x34c4a8d13145985999a20c24c448b706691e20c518d53144b98618a24c4a86b10626c4b8d11ba6c86699e16e1863345b91e1ac5989b12e20c678678cd284db0c318223c6c8cd0fe33c2bc3e9b658836c850d12842b8af0d12544b8ad1625f86a8870d633c4a87516619e5889b17e36cc70c513624c3d8ad18e1825885b9b26b8608509ae2446a8d90d72c46d8cd2d40d53146385d1ae5788f0d10ee364ad12a136344db0d125c35c598d51f46685897e648374b70b33546085797e0d72dc608d51066286d8d13246993a126374628d90dd2dc2fcdb1ae5485f8630f63246d86b1261326e84c9661bc2fc568fa26c5a8d90d115a6289d1521825085698e5e8364b719e254588c509620c364d712e34c35cb518e10635c3d8b12846486e8cf2f4b9)
closed_20_82)

set_option maxHeartbeats 8000000 in
private theorem closed_20 : ClosedState 238 (0x100000, 0x2000000000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
closed_20_1
(br 112
(k 7 20 0x1b22645b8cb1763146701d4cb364668bd16e30c791ae19a3645d95236c0a52dc748d13346c95e1b215a678a917635c9d0b91321fc3d8ab0e21f44486691e0ca2e4558a526c628b106292e598b70b72a4648b53043145a8e91862e43d89b15236c334628b91b25786194e1b236cb309516a558b71ae5185b8c9122314dd)
(br 111
(k 8 24 0xa32e4cb0e30971bc6b8cd20434c658c31b226c539620d52a4598b11c417e658bd1b22cc518418bd30c698d71ec172618cd1020cd30c719622b430c6a96a13a2b49709514620caf1a635c870528b90fa21c618a318e3c89d1a62cc6a8d70a517235cb52ac354668d91661bc10a588952ac6b8ad16a5082cc8514221c618af15a294334a913232cdb0db16219c6684b97217236c5690e19a3645c94213628c950b91a6538b51ae15a2cc3a8b5162334c30b93545492219a2c44386b12a29438ca91222bc5e8ab14235cb709717e2bc508811322a46a8b90bf19a2e45796611e418568d528c5b98a1a61a65885f18a264368a90f62bc5a97615e2b44b8d91422245b8b918a2ecc90699622b45c8c315628c15621cb913634c618a332c32cc50c935c5b8bb16a19a2dc5a8c51ae36ca515e4f8e9)
(br 109
(k 8 25 0xa517a508a303d8d111a5792e09710a1fcaf14a4885c93e1bc08917ca30fe18c6183b889146354618b123c628930b70da2945c93609d2f44996614a274478d520c166608d51a226c9708f10626c1683f27c354a11c66687186b9421f46286b9661824b8e913e2b4bb17e39c1823a4970ea1ec2bc871062cc304890e923c6185e8c5166304a31ce6985287b0b62dc518599a62fc5d8d733c093124508e734c488698b317a4389d0ea3545c89b16e2fc528d71c65583a4d329c2accb)
(br 89
(k 8 28 0x4e9b239c6e8508cf10e324478c70da374d30bd1d231c6789311a35c6e8c91fc39c21c4886b10a224468ab0da698931ba31c4e8e925c364a30659a6364af0cf1b2324558e72e4324698a112e214638ab0fa1b2578cb1322dcc10608ab192698e91ce33cc5032467364558c118a274739aa18e35c4b85110e13a4888111a34c1b45e9821361a46c926354114498d71125099a08310a31c558510da6989d0d92bc6e8e91ae1d2668b918a5282446713a2043546698234c6e8e729c234538cb18e33c6b8cd0ad1b2498c51ce374bb0d3182182264bb38c13a3247389b364638e90d92bc628628b7334528dd1a638cbf0cd0d21ac388ab1021cc658b91c6274c3)
(br 83
(k 7 20 0x15a3545a86d1323746492616a38c3d8ab1aa1a6588992146c8748c31ae5e8638c31721ac6993a126688e70d533416a748bd1ae344a10e71a22646a8bd0d318e1cc4d8b51a22e4e30e91a65086999a608748cd1321b2204b91821825a8639a218e718d528c38c6c89b19218e6887b1ae3346183d8e327c738dd2ec10e698e7192264748bf0d23346b88f19e2e423c5c8c119e518d517a374c5)
(br 81
(k 8 23 0x304d3126364558951760bd31c3689f1ce33cdd0bd1a616c608bb12a26ca90e7176254991ae0cb156698d91825a8488bd0d31ce35ca9196618698b51763744887b1563043749b0b520c6b9d21b239c618d32743044c8cb1ae364af0e7132254678d72dc1d24d8911762744b87498239c4c8d7334234658830b721c748bb04c9225588f0ab30c3045b88f1864f8739522b4d10d31822ec4b89f1561ba5a85e8c12bc689c61b2334638a91d21bc6b8c30e92d431c4e869196344739321b25597206b9122a4488cf34c668bb069996608b71a23a457866972628d5)
closed_20_12)))))))
(br 116
(br 112
(k 7 24 0x16e34c2dc6294a36c548658a921c3d89d1721a64b8d50cd15232c648d11fc34c810b71ba354688c91725186994e2ac344354d318a5f8c30cd0fe2c46289d13216e3148114218a5195e09d156374368771a2668d32ec598e71c60812b43e8b516616628cc512a1a6528b90af13a2ec4b8950952cc528b124424c579ba324c1)
(br 110
closed_20_13
(br 109
(k 8 23 0x18e364698bf14215e3646485c93234c9d09d1521fc608e313e2ec2a4bf15e13a648d3214354b309b1262843e8af1a6408cf0bf13220c4287716633c6a8a719226c4f95a15a2fc678d51a65882fc539d628c6a8d92941dc648910c22e43e8650ae21c4f8ab1461822c4d31b2468274679d634c6c8e318e5b8cb0b71721d46a86c8bb192428d7106176558a10d51ae2dc9d0b70ee0bc328ab19e354a30a1304528cb2f426c2dc7f0be18e2e4790d923c468698c722c1266990e1b234c9d1821a6354a30d317e2c4549221b2528b315a324c5)
(br 86
closed_20_15
(br 83
(k 8 22 0x18624cc51a20e518e618d310e4687f0eb2642cc4a8bb0eb1a6629aa1b232c32c728d530cbd06a8730f61a44385d24c3f8bd2d40fa728c70931964689518211a5a87291e2f4c90d11823245a8bd35c1861bc3f8bd182354e51ae12e35c608bd36435ceb0eb0e61a46c8c11aa5a8628ab0fe32c608c334ca507d11a394638771aa1ae5e942192344658bb18e1cc6188f15621c6b9c61ae38c6c8c71922f4609721922f4458791422e41a25e8b914622c408d719630ceb18e2346a8468870963ac2b8c1186698b333c38c6b8cb1a22f42ec658ab1163f8cf1922cc629ce1161e4508d31021ec738cf0d30d717a5086318a2ac6198217a5d85d972354718509ca0d12f46a9d61722ec6a8eb2d49f0c511a1821244c8951a6558e30bb1a62a44388b18a18c228933543445e9ae39c354698bd2e4649361ca3046986a8c11a2508991722f42f4a91d60c3294688a911a3547386333c304e30d531c18e2f875314bf)
(br 82
closed_20_17
(br 80
(k 8 24 0x3348d1b21ca2e4468cd32c5a85b96616e2bc6c8b316a4c8668990cb1042f86b1ca364c70eb16626c398af1722ec498cd10a19c698c71325f8758b913a2bc5f88511632c639ae09315e5a8d70fa3445c8678cd2cc5f85f9366a8698d11aa35c2dc4d8b917e728b30d33641fc6a8d33ac1f44e8630b62dc728d71b23446996a588678c71623543e8d11362dc26cbb19635cc90b11aa2d46b8a919e344e30c716e1fc4583e9622fc68838cc719a5a8a91a63546b9ce12a38c438b519e2bc738d708b1366498219a3ac5a8851aa1aa2fc5c96217632c588b933c718699ce17633c498e53049f0cd13a344478d519e1ca3545c9460ec758728d527c5887596a35c27c678d7304bd)
(br 94
(k 8 24 0x758728eb2a46a8e319e1c633c6695e19a2bc758b918a3c8758770f63f8758b919e1ac718b11964285f8cf0f6314718e516e1ac9d1ae3640f2274b719638c6b9561ae26c5b8cb1c64a8578cb1ae33c5b9921d61325889313e1fc558d909f32c970d516e3644788519e3246b9a20d63147187b1d618a4f8d111e25c3accf1aa518718cf39c13e758c91ce33426c4c89f1b233c5b95e1364e8e31ca2a4334cb2ec23c738e31ca3545787190635c39c9d1d65a82388311e2ac3645892e1965a8d11ae1a25d8688d528c678e730c1ce4a8649362ac19a4a8d125c4f8579ae394c1)
closed_20_25))))))))
(br 115
(br 113
(k 8 23 0x1c4ad17636c598931961ec7098e0b124c2c49d17629c2b4648c317a2ec873043046588b11a0c7304ad16a5484487d10e33c3a8b11062cc6b8b91b6578498ab1522d4578d719e698528750fe1f4448b314e2ac16a3244598e29c6d95a33c658d7214304324510de2cc5e8751ae3846587095a33c950588c9304698cf18e182548ab16a2bc598db25c0c517e254bb304990bb1961bc628ad15e1e44c8e126c4f83245e8873041366395a2cc558b11ae3846d9421921bc528a90c116a568990ea2ac598e11ae0b731c5d97a27c384af1b6518dd)
(br 112
(k 8 28 0x12a182354931961ec4b85f8c11ae32c689561aa2643c83b8bf134658921a2394a305d98237c588971a22746a8d72a42d45f8911962546296618a3944e8b319e1966f8d720433c6b8c118a57824c5597e33c688cb0cf2544e8c509d19e3e8fe18a264518d51ae32cad0cf15624c6a89d16a35c628b12944386a89910232c3f8870f628c529721be1c43d8a515a2ac4989719628c548b90b92ec6b94e0bb37c728d11461522c48b0c52bc37c658fe254394ad1ae4182bcc11ca1fc568df0df0df194498ab1961be2e44f0cb1e44a8b315a3442d14e10e37c4e8d514a344679224482545d9be304628628e514e4487297220c6897a0953045682e4e528c678cb30c2e46f8b315e30c6b8bb1aa32cb70df1aa1ca4587f1561be4b8d10d128c314af15a35c9b0538b3394678b914a2d4568b73241a2728df19e5082acb113a2f4dd)
(br 110
(k 8 27 0x4a8e513630c638a11ae36c5f86589b18636ca70cd27c5285389b1b64e826c6598e36c538cd1ae27ca30608b724c5189b14e14645849186264ab05f8a7304518d72a4196638b11b63945389b1ae568d50618cd2c44886314a28c448ad16e284728a91aa31cdf0bf0db3946a8df19a35c608ab18632c850c714627c6f8498a32ac528ad1b6438728ab18615630c638c915a354a31a25e8558a913e2645e8a31b62fcb50b718632c498df13229c5e8b10469623449d1b614237ca30db2d46b84e8b5254b30ab13e2d4668df16629c3044c8c91b6214c30b319230cbd1aa3449704d8e5324438931822c4528c312a1ca4f8a913a2d46a8df166334af07289f28c688c30df2cc2ccaf1aa2a4b9)
(br 85
(k 8 30 0x638d3344488b30fa254628cf32c2c434c499226a86a8b51763ac3f8f61964283acd50c71a6659120cd18e1c44b8911122546987d32c6a8eb1761aa628bd1ae5487597e1aa22c468c50bf1ae54834ccb3445a93e0629d66a9421661e4668d31221664489f19e2fc658668bb0e627cb50d517e549be0bd2444f88908a3445986a8d1314508b10b137c9b01623c99a658669be354990cb0bf37c6b89f1d66d86f86f96a27c3d8234cb19a2fca91d67283589509e2fc6a8cd0bd1fc3a8bb1ca37c3885a9d617e35c428eb1ca354a10688ce4c8db2dc35c5d8a1066996688c70c71a6344bd1b63946a9460668f21cc758b53945d88b1a62a422c5a8eb27c638669aa2f42f4669a20be508628a92fc2fcb70b11462445d8b71aa4c8df3042dc608c70b5182518bf0ea36c304698a32f46b8c50a119e36ce52943344a8e50cb0ee548890a92f4698d70e517a4d8a314e18a5f8c1085294c3)
(br 84
(k 8 24 0x6a8568d5334304758d315e6486a8c932c162658bb1aa2bc5689d26429c5789d0cd34c5d8649d63e87586f0fe1d63e8bb13a2bcc50d502247d132588c132c2c8c50c53245793e1a6304538c53446b8659b60c12046d8590fa2744f8eb3941166589f17635cb50658ea1b6628af186182439721b62b4618d319a1aa5c8d72f4192608d51ae36ca10c11aa32c4f88b10e1d6628b917a35c6d94a11a25c192439263942c8b514a34427c991b61b65e8418cb2e41a6234a71a22246d9421b63346598635c5d8d528c2344e8e51222c44a87b0fe25c3b8a509732c4f8db0cb1765382f46a8ea5186a942334df0a71823ac4e8bb1b60ea5c8b50eb344628344eb18a2ec6d8b51ca4f86094235c36cbd2fc18a334cb10e2bc32cc1083196518c312a2ec508608cb2fcc7)
(br 83
(k 8 22 0x1d612621cc119e1d6628334c118c418669a6093304698d513a20cad0cd182618a30cd14630c688c53243acdb0688c53ac679661b6354628eb1822ccb90eb1aa35c528ad0eb304bd0758933045e89b1aa17a304cd18a2e4648db1a64f8334911122f42f4a30de1d43d8c30bd18a22c3d9821aa334b90c117a3549f2ec192608cf1aa3146d8b30c12ec304d71625086588518626c3d8830b124c32ca50bd28c6d865966274274ad1d6728628791ca0da648cf07518a358a10c630c5c8bd15a5f828cbd12236c728cb1621463ac5d9721724f86a8bd28434ccd0db2b4df)
(br 82
(k 8 20 0x1a20c1344588d515a2dceb1961921c44685f16e26c6598e1a23045687d19e6986b87f15e28c698c90be1dc344bf2d419e758cb37c344698df1aa4f86089f1be2d4588bf1363ace50cb16a28c438d32e434c728df1d61d65f84d8eb17e34cc72840ea3e8bf0c91444682d17221c4c875942344728d736c34c274b909e304648870eb09e418db06d8c926c36cb91223443c88328c26c9f2f431c5b8cf19619e518c10579ca2749903c9465e8d730c3ac2fcdf1961be5789f1721166086598e354c5)
(br 80
(k 8 22 0x1be2b45985996a26c20ca30b71122ec2ec5c96631c4d8870bb20c729a609d1be5e8b11d66689905e9462b4598951726782c44d96e21c678599326886f8cf16e6a8388c71d6354c107f102334308751aa274448831a222c4389b1466b8758bb182628758bd172314678d50d53043acd727c17a6986996e3345c8b11323944585b87b17a26c5888b10a568d5182314c90689d63044d8e50e631c5c8d51925f82ec588eb2dc6f8d70df314438d51160758532f42b0f235c6a9461be354910d525c2cc5b8d52b42e49f17e324db)
closed_20_34))))))))
(br 114
(br 117
(k 0 0 0x0)
(br 112
(k 8 27 0xb33046d8df17e2ac30c4c8821822cc4c8b114a36c6f824956448619060ab3046a8a50ae1bc6d8df234354608609122ac6d8df1f40e620c4919a5686f87313220c6c8db19a2b45594215a37c5f8931423646b95e18625c6f8bf0fa2ac37ca12e43044986f9722b46c85e9aa35ca906195e2744889f16a24c3d8cd16668837ca11262bc6c8fe13e35c5f8688b917e6186f8d729c559020a92fc688284bf2c45c837cbf16a558b31b236c669160bf37c608609662e45299217a2244988102f9824b86893e29c5589d0c11a22cc5c8832b4bb06894224c6c8c91823342b4c30bf2cc9506195a3045f98a1362a4618b90fe22c418ad15e0f626c4f94236c628df0db19a314608bd1be4083c8b916a20c5691e17a24c6d8c32cc2846f8db19a558559765b818a618ad3644988115e23c528a11a22cc6f8b717616e2945d8c32e42ecc90b71725485c95618a2ec5994e354a3)
(br 104
(k 8 22 0x6786398618646832c308d90ee2ec6b95e18e4d94229c4e84186f13a23c5393e15e1d430c910d2122408cf3240b6154b719233cdd0dd1921922ec678830ca23caf09d15e35c9b2c413a33c6c8c730c648b116e3742349b0d72bcb3093176374598c90b3126364af1be32cb50578d92dc5d8d709b1ba3644a96230c4e82b89d10612c6199227c324b51525c86185690628c658608a311e32c8d1aa274638618610ea33c4e99215a354b10cb29c35c5c8c927c22c3d8d713629c4f8731b2508658a713e5a8dd294354648638d719e488a30a32945c8518c92bc19e518c12cc658d922430c578619362c4c506f0b32dc3b87f18e1d46b8b10b11ae468a113e374cd)
(br 91
(k 8 23 0xcb1c62fc4985f95215e488c10a936419e364cb1821b2628e32ac18a3549b1522c45785f9c622c5592a0cf244578e30b2304558b11b236cb50db18a26c488991b2334638c130c30c6288f1c62c46c95a10630c7186c97e1b25597216226c1f8990d9314638cf19a2ac38ca90cd36c30cb927430c678cb1aa2c45a8c11565d82fc6693631c3c87f0fa2445787b1263645d85f96a2b46097a0e32fc5c8c51022bc5a87197a186568cd0c53041b2419b62ec9f05f9aa1ec5488119631c4c8db1622ec6782a4cb1b62e46c95e1062c44896a0d52bcad05c9362d45f97a17a2ec354db27ca105c8793145f8a913e24c5a8a1162274638bd19a33c568af1166e8126308390f26088b18e2e42e4e312a172618910b91063649913a33c374ad0cd132658659b619a2e44d89117e364bd2cc18250826ca115e3646098a17a27c5488d374408cf16638c558d5186518718ab17e2cc4f8dd19e2f4df)
(br 84
(k 8 26 0x5f9be0fa2245e8c50df20c4687919a658d50659864d8618c911e2bc6a92a0cf17a324538cd1361cc468c532ca11ba0a518a658d536412220c66996374930d92c46b813c6687f11e3144188932c374df1aa35cab0df1aa1961964d8d511e5588d0c5284578b117a35ce30628890fe354cb17a38c5389f1ba07932cab12636432c7194235cb50679862f4378cd1b238c6e8d71be568618bf1622f46a8dd1ae1ae30ca50bd1ae128529923346f98218637c234af08d2442bc6e8c114e5086193e2941bc4f8df2ac6b9b614a33c6e8e30cb2ac628830e3324508d50bd14a20c6e93635ca30ab0af156718bf1b20ab37c4d8a530c6d8429821aa6689d1ae1ae2f4ad0d92d4b9)
closed_20_45)))))
(br 113
(br 109
(k 6 21 0x2fc3a94a33c17e4589b1061e4ad0b92144f85289916e2e49d1c215a2fc638e11b25786a8bf1b229ca11ae0af2e4709021ae384a30c91b225c5c8a11c235ca906a98231c6c9762ac15a294c12c4598dd)
(br 110
(k 7 21 0x314598b71862f41be35895274708b50cf15632c6c89317a2dc2dc9f112142708d528c2f44a8c50b727c679520bd3646f95a32430c3e8510ea1b25586c93e27432c8716e2b4648a917a33c628b31c2588164338d515a6f8d32e433c4f8a513a1fc448b91522d45e8c31b21b24a86f8cf17a598708cb2b437c6c9625786c8d311e144658659161b22d4af15625cbf)
(br 85
(k 7 20 0x1d6628df1a627461835c6188737c4d8e11d65e86f9321c25a86a8d30b51a64285b11625cc908719230c258810672dc678d72a43246b9721be2e49f06c8d337cb102c47937c6a94210a1e44e8991a63647084388d1a63846f96e284bb0c519224c688771be36434c9d13e2ec37c6897a1d637c5d9ae1be2f4a11c2354a30d31863241e46a88d172548b11321a62946c8990b233c6a94665837cbd1262ec6c89f14232cbf)
(br 84
(k 8 20 0x32c5d8c71b22f44f85e8c518e758678870fa1dc5b8c717a618df0b713e254518df2943543a8670cf3243649f0ee3046f92e0c714a27cc92346b8568bb032c9f1ac438d520c37c6a8bd23432c970cb2546b97218217a4686a8bd2e46389b0df25c6c8d72bc2dc608479962543b8af17235cd304b89513a29c3e9922bc364d50e62e46f8eb0b92f43ac428bb1b2324698c514e4f8d728408e16c6999e37c4b8af1b219e628bb17a35cb105b8cf1863ac851b21aa50830c832f4b505695e35c33ca10d52f4e1)
closed_20_55))))
(br 112
(br 110
(k 7 17 0xdb1d6568ab11224c6b8cf1923043ac678c91b6598548670f227c518ad1ae5b86b8cf1b62d4c50cd1d65882b4d31562dc498cb182324126698eb10e48824cd32a4588db2f43acb904999a27c698c50eb1a6598669160cd2dc6599e2e415a698eb1825e86d8a52a4af)
(br 109
(k 7 22 0x37c6c83a916154488a718a1be5195a1b22e4628a323437c648b917e29ca11a618a34c7d1ae1b237c37cc913e34c6b93a17233c5789f1ae3446494a15e30c4489d05695e408d110e32428cc50fe33c6f99a1be15a37c518d91a63444e92e21c37ca714a35ca90ad1161fc698a91ae264628b92dc2dc568d914e2746597a17e3345e8c912e32c6b9561661cc5286f9222a44e8ab18a2e4b1)
(br 104
(k 7 16 0x32c498af0df1aa4e89b0c913a2c4658cf28416a508c917232c9504189b37c6988f1aa568b314a0f216a5789310e27c6586f97626c5297a30c16a194409be1ae568d518633c9118a1962bc4e8ad14a6685c83595e3246686996630c498bb18a354a3)
(br 82
(k 8 20 0x5587b112354cb1d60f2304b916a28437c488590ea324758a316a24cb30ab2f42cc3a8c916a0eb1e4bd06f8f25c94e0cb1be678d913628c648eb17a1bc3d8872b4284658a919a2f45196e1be324508b50c9196538254568c934cbd16e4f85c8a719e6b8668eb19e19449824cc127c4d8b30d51bc5e8c914e6286b88117a3142e4a30d72ac28cb31a64e8658c511e28c498759662742b4df16a1a63344f8c52844c8d90d919e6b8a92bc1fc3989116a3646f8d519a2a4364d713a1b2274b90c52bcb1)
closed_20_65))))
(br 111
(br 109
(k 8 20 0x5b8bb12e2c44c86c8a32744f8428d9136234618bf2b42146c825cd93145f88129412e5886b1121fc6c89f1a628c5b8bb1d65083545f94a26c3c8d110e244698bb1d62c45094e09b3246187b17e224758d11222942d8b719a1d6588bb2a40f2548a7162224324a119e31c5f99615a3443d89919e17c5f88f13a2a4658730cf13a4682b4c9294518d92bc0833343787d1a62444b90a32c2946a942264538509d62bcb30d517e204638658c713a588990cd2a45d85b88115233c5f94a3acab)
(br 86
(k 8 31 0x13a3ac2d8cd0da648630e60d12bca312234c344970fe2245c86198e36430c3e8d31d6314b108515e4686c8c726435c5787717252815e628b918e648a51324185889b18e2346e97618e3645d97e1b22145f87d1ae5387588912e2e45389b1ba28c6b9521a22e4344a31621bc318bf1865e86287f1621845489f1ae1a23648b0e61ae758bb0c934c21c6e9461d65e9421762644b877186314668a51b2678618cf1762846b85883b3745e96615e344518a11662ecb5)
closed_20_74))
(br 117
(br 83
(k 8 24 0x314689aa3046e8264448b518a244d50d13043a9561aa638cf1722a46b8314cd1621aa498c719e1dc3a89130c6c81d4488811b22ccdd11e31c668669aa12a1d46697a1122587b1ae2a425ccf0cd30ccb024cd530c288bd1b233c5c8751620e22a46c8c332c2c44d8ab35c9f0b10fe32c688c319e27cd30bd1721166c8304cf2d46e8d70d12cc4d8d528c08a65865982112428608cb27c388658c113e3445e8f631c698a51861825597e0bd28cdb06d94609d2f4d506897a35c7b17e32c2fc688db27c5c86a98e374bb)
closed_20_83)
(k 0 0 0x0)))))))))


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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  classical
  intro p hlo hhi r hrp h3 h16 hx
  have hp : p = 21 := by omega
  subst hp
  let c : ℕ → Bool := fun x =>
    if x = 20 then true
    else decide (r (min (x + 1) (238 - x)))
  have hcP : c 20 = true := by simp [c]
  have hcM : c 217 = false := by
    have hne : (217 : ℕ) ≠ 20 := by decide
    have hmin : min (217 + 1) (238 - 217) = 21 := by decide
    simp [c, hne, hmin, hrp]
  have hsym : Sym 238 c := by
    refine ⟨rfl, fun x hxlt hne1 hne2 => ?_⟩
    have h1 : x ≠ 20 := hne1
    have h2 : 237 - x ≠ 20 := by
      intro heq; apply hne2; change x = 237 - 20; omega
    have hmin : min (x + 1) (238 - x) = min (237 - x + 1) (238 - (237 - x)) := by omega
    simp [c, h1, h2, hmin]
  have hn : ¬ Goal 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        by_cases hhit : ∃ i < 3, (a + 1) + i * d = 21
        · obtain ⟨i, hi, hne, hnr⟩ := hx (a + 1) d (by omega) hd (by omega) hhit
          have hci := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
          have hneP : a + i * d ≠ 20 := by omega
          have hmin : min (a + i * d + 1) (238 - (a + i * d)) = min (a + 1 + i * d) (239 - (a + 1 + i * d)) := by omega
          simp only [c, hneP, if_false, hmin, decide_eq_true_eq] at hci
          exact hnr hci
        · obtain ⟨i, hi, hnr⟩ := h3 (a + 1) d (by omega) hd (by omega)
          have hci := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
          have hneP : a + i * d ≠ 20 := by
            intro heq; exact hhit ⟨i, hi, by omega⟩
          have hmin : min (a + i * d + 1) (238 - (a + i * d)) = min (a + 1 + i * d) (239 - (a + 1 + i * d)) := by omega
          simp only [c, hneP, if_false, hmin, decide_eq_true_eq] at hci
          exact hnr hci
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        rcases h16 (a + 1) d (by omega) hd (by omega) with ⟨i, hi, hri⟩ | ⟨⟨i, hi, hip⟩, _⟩
        · have hci := hap ⟨i, by omega⟩ (by change i ≤ 15; omega)
          by_cases hP : a + i * d = 20
          · simp [c, hP] at hci
          · have hmin : min (a + i * d + 1) (238 - (a + i * d)) = min (a + 1 + i * d) (239 - (a + 1 + i * d)) := by omega
            simp only [c, hP, if_false, hmin, decide_eq_false_iff_not] at hci
            exact hci hri
        · have hci := hap ⟨i, by omega⟩ (by change i ≤ 15; omega)
          have hP : a + i * d = 20 := by omega
          simp [c, hP] at hci
    · exact hns hsym
  have hf1 : Fact 238 c true 0 0x100000 := by
    simpa [Nat.shiftLeft_eq] using single_fact hcP
  have hf2 : Fact 238 c false 0 0x2000000000000000000000000000000000000000000000000000000 := by
    simpa [Nat.shiftLeft_eq] using single_fact hcM
  exact closed_20 c hn hf1 hf2

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2.result
