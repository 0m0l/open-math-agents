import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Proof of Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @GusEllerm

/-
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2` (single unequal reflection pair at p = 18).
Lane-parallel bitmask unit-propagation engine with mirror folding adapted from merged
`Green14.W_3_16.R3.H2.R1.H2.R1.H1` by @bigdegenenergy / Michael Siebert.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2

def P0 : Nat := 17
def F0 : Nat := 0x3fffeffffffffffffffffffffffffffffffffffffffffffffffffffdffff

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
private theorem closed_17_0 : ClosedState 238 (0x440000000000000000000000020000, 0x10000000000000000000000000000000000000000000000000000000) :=
(br 80
(k 7 22 0x1823546f8691a232c4c8790ab17633c9b1263645c8364d51965f85d8d119221cb10489962fc5c8bb2d426c5a8b11a22e4d71c212233c7095a0608850c66c8b117633c658d126c498991be384b719a0b736470881172304688df1ae5486a8bf0f2264498d91c22dca7)
(k 8 26 0x598711ae30c6f9222dc2e4598711825486c8a917a3c8618d71aa1e44195a1be2bc598bf0e230ca50d10af1b230cb90d1294548e116e2f4166708832b47d0c1122344c50ab1b22dc5f8ad0e235c7093a1862fc548d518a3045587915e35c5e9460df16e4e89f0e63446a8ab18e2e43445b8c70da3c8ad24c334598ab0ab324568d923c156618d917e35c609960e1344628ab1963246089b13e2946f97609d1c25c8b70ab1f4294cb0d91964886b95a196628568b93045d86f9924b86a8ad0af3443449b0f632c32cc30c11562f4a3152364810d90e23146488b1062ec498e10d9126568bd15230cb50cb14634432c790d1384668578cb1c25b85c8ab3146c8ad1763249507095a3546f8c91822ac548638bb2545a8c50e12dc164708c52fcb105c9261bc418e118229c638a31961722bc7d0b91c2568639623645b9320c91f4418ad13221c1bcb51ae132528c7186314cf))

set_option maxHeartbeats 8000000 in
private theorem closed_17_1 : ClosedState 238 (0x400000000000000000000000020000, 0x1000000000000000000000000007c800cd4294041000000000000000) :=
(br 105
(k 7 18 0xa706788d3045583498a2cca107d0da36c3a8e719a408af03a445234558db1ce4d89309714e39c3f87718a26c314e919e488558cf19a3a42988f1ce2bc5994a13624c5d8cf11a1825987494a314a90e930c3045298e22c2ac6c8e918a24ccb)
(k 8 22 0xb336c648cf11e2947494209113a25c298692cc5288f36473821cd50a11ec284a511a668d10cd15233c418910d6344738db26c0e71a26089d19e3647488a1ce1666689b1a2158db29c2cc4185d1923a4468a50e91b62344d8a71063447399a364af04b8cf1ce608e90cf1ce598d10298d1324738db11a538648d91a233c5587d152478749365d82cc2e92233c2ace91721b24b86691e1563348b07396623c358cf20c5d8688e91725398e0358a5176284cd19e1a46d8d13a46a9261d21bc4b8830c115e468579221765482acc12846a8cf192628508930e90ca36caf17239cc30cf0c71b2748d10e90ce24c5497611a2944d887176668c30e91b22e4af0a119e29c5c8c311e738678bb314648fe1061726c8c70d93a46286c87d19e314328e718226c910e715e5d86c8bb1663046291a1825085c9b630ccb))

set_option maxHeartbeats 8000000 in
private theorem closed_17_2 : ClosedState 238 (0x400000000000000000000000020000, 0x1000000000000000000000000007c8004d4294041000000000000000) :=
(br 95
(k 6 13 0xb931c1ce33cd5156234d91a60a13a46a99a0d33a46a8d91a418e294e92a4364678db1521b25c92e0a93a46a98a0cd354c9)
closed_17_1)

set_option maxHeartbeats 8000000 in
private theorem closed_17_3 : ClosedState 238 (0x400000000000000000000000020000, 0x1000000000000000000000000005c8004d4294041000000000000000) :=
(br 113
(k 6 16 0x3045c86d0b92045f8d118e09b3046891a0c91b66093a19e2e46d860996344910fa0e73046895e17e36ca50bb3141422e4628cf1b6609521b6324d5)
closed_17_2)

set_option maxHeartbeats 8000000 in
private theorem closed_17_4 : ClosedState 238 (0x400000000000000000000000020000, 0x1000000000000000000000000005c8000d4294041000000000000000) :=
(br 94
(k 6 15 0x738cd1863642ac738cd31c698608c31ce598699261d234caf0db15e364678d32a43646088f15e34c3a4cd1664b83e8c71b65384b8d90d32743e893156244688a9324628e3)
closed_17_3)

set_option maxHeartbeats 8000000 in
private theorem closed_17_5 : ClosedState 238 (0x400000000000000000000000020000, 0x1000000000000000000000000005c8000d4294040000000000000000) :=
(br 60
(k 7 17 0xab1b621c468a50d23544d8608e90d2354cd1b20d13042acd9075234739761aa364468ab176294548af1b639cbf06a9b22845d86091a36c499960669263645088f3a4658c934c1ce608c519229c688bf38c2bc658d31c65e8c7)
closed_17_4)

set_option maxHeartbeats 8000000 in
private theorem closed_17_6 : ClosedState 238 (0x400000000000000000000000020000, 0x1000000000000000000000000005c8000d4294000000000000000000) :=
(br 66
(k 7 18 0xe91562444d8a51260d53a4558c90fa1a43547b0c9314b30c109e344af09b1662a4508c50ee1bc539b60c93346c97e182364cf0b31363343c88f1262fc6c87494a156314a10c52a4648af34c1b6314c11aa33c689c619a34c7188f30c1d2558bf1522bc618e31a2638cb)
closed_17_5)

set_option maxHeartbeats 8000000 in
private theorem closed_17_7 : ClosedState 238 (0x400000000000000000000000020000, 0x1000000000000000000000000005c800054294000000000000000000) :=
(br 91
(k 7 20 0x528c91c660820c5d87492e528c907b1921f46a8450e2508cf3641b2508304a110a274718d13246286e1822d8e70a10f2344bf06b1ce1f42c8bf1923a4628648e925c598933341a2668e71b62ac648432f426c658d50ea1f46486491a1926285b17a274748d92bc3446098e18e618214c119e36c718668c50fa2acbb1d219a6c8bd29c3a46a8c70c91763a46891e38c364668c11b6598678771a230ca10d92fca9)
closed_17_6)

set_option maxHeartbeats 8000000 in
private theorem closed_17_8 : ClosedState 238 (0x400000000000000000000000020000, 0x1000000000000000000000000005c800014294000000000000000000) :=
(br 90
(k 7 20 0x304418c911e2e4558d90ab1c42ac498e9083126469962ec718668911a620c659861763246099e36c34c6a84399e1767186683517238cc31b65083b8c31221a47186c93629c6d97a1962e46488f19a36ce70c9176334748668d32bc6d98a1a623c718bb19220c6287711a1a62ec7189726c3a4bd1b236c739521962ec6986910a1e42c88d18a39c618db1c62a4bf)
closed_17_7)

set_option maxHeartbeats 8000000 in
private theorem closed_17_9 : ClosedState 238 (0x400000000000000000000000020000, 0x1000000000000000000000000005c800014290000000000000000000) :=
(br 74
(k 6 15 0x1563645987b13a36c34c528a93146486c8cd2f4364b919e1a6364558b931ce905d8e913636c6888d3341a25498e2fc508e32dc1226c8b91ce2ec468bf16e30c718a118a2f4cb)
closed_17_8)

set_option maxHeartbeats 8000000 in
private theorem closed_17_10 : ClosedState 238 (0x400000000000000000000000020000, 0x1000000000000000000000000005c800004290000000000000000000) :=
(br 88
(k 8 24 0xd309319c4288f0d31a23648b18626c354a90d518e3c832cd31b226c478a91fc31c438d518a488db1760d532c638bb17e36c6196a0529963a44087734c6c8d516a508748d532466831ccb1aa738458668bb1e4428a90a215c3385f0b61ce6396e176136658c70d91522ec8f0e72dc649820ab3046a86a89b36c748428d519a314468a92dc3a4c70d31b231cbf25c182698db17e2d45d891186718638a119230c668db1c639cb90d31821c43f87915218e39c9105f25434c9718a38cbd)
closed_17_9)

set_option maxHeartbeats 8000000 in
private theorem closed_17_11 : ClosedState 238 (0x100000008000000000000000020000, 0x10000000000000000000000000414000000000000000000000000000) :=
(br 96
(k 6 20 0x1ae738db0ca1e4648738711b64b85b0e718e35ca911a26c35c5888910236c678e712a192539221ae2f4539061ae5f8c50c917e39cbb1b211a2a4628bf19239c7199a1862f44d9561b6324eb)
(k 8 24 0x34c638638cb1b65a836c3e8be1246799212e39c698cf35418e27c6a89311e36c4a87393225c5f0c2588738eb16a20c6988705f24c4d8cb0d327c34cb131435464832cd31aa3247398a558638cb0b133c3ac6796627c34c678c51964a98615618e6489319e2cc4a8ad1aa2c42c46a96a0be4c86a93e26c759ca36423c6b8771ca2544d8db1563ac2c4448eb192628d92dc1d635c490eb11e33c5f16e09217c5a8b725c3ac6c95618a35c6c93e1b26197a192354354ab17a1ca2745b83517a1442f46791239c388ab26c6c86a8c911a3d8598c71ca364cb0b50e232c973341aa3145f17a0cc4c8cb19a39cbf05f8cb3342fce517a19e3146589917e4d8db16216233c3b8e51b62f4b71ae364a90698cf1ce2f8b71960d3204cd1b21b21046697a2fc2fce50bf2ac1b22f45f16e618c92ec31c728bf15628c5e85693e32c5886189b16236cb51ae33ce3))

set_option maxHeartbeats 8000000 in
private theorem closed_17_12 : ClosedState 238 (0x100000000000000000000000020000, 0x100000000000000000000000004b40006e82a2000000000000000000) :=
(br 63
(k 7 16 0x1ca5f8d10c51ca6086b8608c72fc6c8d12c431c2f88114e3148f0851b24b834c7297e25c548c71ae6787289717e23c394d118a2b4214c119e61839467942364568c51863d8508bf12e7586a8bf0a731c10a36449394758812ac29c638d916235c2fc8d156658428d91422a467897196668c9)
(k 8 22 0x1a62946b8ad1b20c636c2298e32c688c90a11962c4648568db16215a4687b13a0d3284cf1926391e0d70d72c4c714e344568d51924386a89918e32433c648c72b42146c8c92c4970cb085196638d92ac344548eb06587719e29c6d94a31c6b8b915a3548306a8b118e698ad1a24383ac699420ce6591e1a25582b485196354972fc0d61ec638631921f417c6d1962a4a70eb156478870d91621ec418771b621c6495a2fcc506a952214488450e22946b8c515a3642fc6b87d19e418ab0f615a364870cf1aa478c90cb1923649730c34c6b8a71a220c628810d31a21ae538d91b6314a51620e631c6c91a32433c5288d30c2143a881162324ab0678c3214973042a4698ad0fa364628cb06398a34cab04394a688971926684e8ad18e284668b91922c46a8d906a97e284648ad29c29c6590e2543645c8cf1a2478428d919618e3e88f19a274ab0cb1b2274388ad1722c46092e3ace5))

set_option maxHeartbeats 8000000 in
private theorem closed_17_13 : ClosedState 238 (0x100000000000000000000000020000, 0x100000000000000000000000004b40002e82a2000000000000000000) :=
(br 94
(k 6 11 0x35c618558c91b63646a9d61863644e9ca31435c7588d0d9186394468b91d4a90490ea324468db1ca6085f8d117233ccd)
closed_17_12)

set_option maxHeartbeats 8000000 in
private theorem closed_17_14 : ClosedState 238 (0x100000000000000000000000020000, 0x100000000000000000000000004b40000e82a2000000000000000000) :=
(br 93
(k 7 20 0x1a225434c508d11023043694e3ac364668f614e3945f9561b2254728cd25c344278d91b63347d0a71ca33c8f0a11d6638538cf3241b2294d517e1a6264cf18e3247f0ad1a633c508eb1921a6479861a62845f86a94a5485289918623c668cf08f15a334971ca324bd0a718e2944b8bf12223c2e88110e324cb)
closed_17_13)

set_option maxHeartbeats 8000000 in
private theorem closed_17_15 : ClosedState 238 (0x100000000000000000000000020000, 0x100000000000000000000000004b40000e82a0000000000000000000) :=
(br 73
(k 7 17 0x6585e8951b62b4588d51a2324eb0bd11e2844a88d1a236c588d72a42ac4b8bd09933c428952ec14e2f46499e6082ecdb0fa2645886a9a235c5e97e19e1f46a8bb08f0de33c34c8d17e1f46a942214c70c918e23c5d8711322e4438a91a23ace503d9521a469831c8f2345f8ad1923accd0671d61b43f88f15231c3ac6999a18e334cb17a324c5)
closed_17_14)

set_option maxHeartbeats 8000000 in
private theorem closed_17_16 : ClosedState 238 (0x100000000000000000000000020000, 0x100000000000000000000000004b40000682a0000000000000000000) :=
(br 91
(k 8 23 0x2a46c8bd0791f43486b8ab12a224678cb1a64e85e91a052996548bd2fc2044486b196234cd0cb19e2a43b8610a91b223c538d71a6758ab1fc2f4558db1b234c5286d97e4b8759920cd17a2fca514e2645483640d23c679a20951d636c6794a0dc6b833ceb1a63649d1925085e85299a344344ab12e5d85f8b910e3ac6c8d139412e2eca51122346b98614232c334890fa13a34c5591a364c70679a635c4b8d91ca5886c8bd196324538e51a230c5f8b1314334728651d629c698c71962c433c8d0971625f8c51ae34493)
closed_17_15)

set_option maxHeartbeats 8000000 in
private theorem closed_17_17 : ClosedState 238 (0x100000000000000000000000020000, 0x100000000000000000000000004b40000282a0000000000000000000) :=
(br 90
(k 7 18 0x284658d90c923c354870cb2640aa14c8f075234628c10be2b43f926132728db0d71a234c648db0eb0fa6396e182284284ad1aa23cc30354588be638e51862a4324b71b64b8538c91322b43189716e31c324688d52746d9760991962dcd71ca3ac6d86a88f30cbd0a117634c628ad1a231ccd)
closed_17_16)

set_option maxHeartbeats 8000000 in
private theorem closed_17_18 : ClosedState 238 (0x100000000000000000000000020000, 0x100000000000000000000000004b40000082a0000000000000000000) :=
(br 89
(k 8 25 0x5a86385b0de184428b5234668156254cd1226286f16a3446c91e19a35c6d0a119a2acd51860f218e334b51a2364ad0d515630c970d12746d8628d51a25885a8c50e216c3185d13a5c8354cd1ae14e35cd90cd10e2346b8c91fc4e8c3294294558eb17231c668b11867282544499a31c0d2668c71d63f8970de1123385c8cb11235c6d93a30c688a72dc16c3c89114a3ac6d8b712e2c4728729865f84286f14e334cf0488cd2d4758bf14e3242d4508e517e29c5c8631ec408cf1b6294bb)
closed_17_17)

set_option maxHeartbeats 8000000 in
private theorem closed_17_19 : ClosedState 238 (0x80000000000000000000000020000, 0x1000000000000000000000000057c0803f20a0000000000000000000) :=
(br 102
(k 6 16 0xf63243544489d1ae518af0a317a478608eb25c658142608eb11e538cb30c18c3989713a224488811ae4983046487713a538731023ac274bd0a7224688af254568658ad17a344c709718e234578871a230cc5)
(k 8 22 0x2bc2bc6989d22c3b8578cb1ae36c8303a8c91ae608d523c234458d50ea35c4e8db28c0c132c478d72a4971420c10ba152368d523c3243448f11a28c471ae1925094e1b63ac6a95a1a63acc30659a213a29ca90ee35c344658a718636c649d6354bf0538a913a3046a9d635c698891861d62746992e5e86a8d71960c129c6b8cb1a2698bf21c344618c90d624c324bf06d8d729c36ca312e32c508c33ac7b0bd1aa1d65689315e2844e8324eb2fc618fa1261cc5f8528bd1aa35ca305785617c498d51ae758ad1a60d72f44e89325c14e608d515a6582f454982618c91fc152658448930d529c4b846889324508c33ac5f98a06310e3145e9820c5294469961823d8c30549a222c418c317a34c6d93a06891e5287d1862345e9460c32f43587d15e3ac3186f17e3143d8871022445188d196274ad09d19628c970ad0d128c6189d284c7))

set_option maxHeartbeats 8000000 in
private theorem closed_17_20 : ClosedState 238 (0x80000000000000000000000020000, 0x1000000000000000000000000057c0003f20a0000000000000000000) :=
(br 103
(k 5 9 0xa3196314eb19a324638568eb19a29c4c8d528418e648d517a3acd3)
closed_17_19)

set_option maxHeartbeats 8000000 in
private theorem closed_17_21 : ClosedState 238 (0x80000000000000000000000020000, 0x1000000000000000000000000053c0003f20a0000000000000000000) :=
(br 114
(k 7 18 0xa90649863f8bd14a25432c971421821862a4649962846d94e34414a2a4cb0ca33c578a11a24583144b8db132174cb1a233c638bd15e2b46691e0c12b43a8c915e15a344578c920c32c8f0c11862bc3e8ad29c6392618629c6d8ad17a2743e89907d17a548970c9284a30c90ee30c458c70c633c508bd18a5f8eb)
closed_17_20)

set_option maxHeartbeats 8000000 in
private theorem closed_17_22 : ClosedState 238 (0x80000000000000000000000020000, 0x1000000000000000000000000053c0001f20a0000000000000000000) :=
(br 93
(k 6 17 0xdb07735c4e8d30c12543acbf0548a50fa3146d9aa34c618d729c304698bf0fa234758c532c12a354a71ae32c488931a63145799a33c1ae334619825085e8db1aa5186d8a119e22c759ca196284c7)
closed_17_21)

set_option maxHeartbeats 8000000 in
private theorem closed_17_23 : ClosedState 238 (0x80000000000000000000000020000, 0x1000000000000000000000000053c0000f20a0000000000000000000) :=
(br 92
(k 7 23 0x578cf23c1d6688cd24c398770eb19a3d86690619a4384c9822745287f0cb3145e8498db15e2743188717a54836cd31261dc608eb14a2045e8758db2a436c9d29c32c6089d0d534c971ca0e52b4608a90f632c758db30c19e4c87118a3943b85795230c354a72ec394bf066982354a1)
closed_17_22)

set_option maxHeartbeats 8000000 in
private theorem closed_17_24 : ClosedState 238 (0x80000000000000000000000020000, 0x1000000000000000000000000053c0000720a0000000000000000000) :=
(br 91
(k 7 18 0xcd1b62f42bcb918213a3987f09d24c254d10bd1d64c86d92e1a222c638cd1d63045e9ca1a21cc6a8ad17a36c2d8759723247294e1822643e8cb2ec3044e8cb1d63546b8531862e44194a18e394688bb182508538890ea1f4344a11aa518688a317a394bf)
closed_17_23)

set_option maxHeartbeats 8000000 in
private theorem closed_17_25 : ClosedState 238 (0x80000000000000000000000020000, 0x1000000000000000000000000053c0000320a0000000000000000000) :=
(br 90
(k 7 25 0x3040e524c4587f19e1cc3c9964e8bd1ae34c1a6658499921dc478e517e568728d317a4c8132274649ca31ccb1ec2fc4c9d61ca3447596e0d31826887597e35c569461ae314638d32846d8628c71a2244508bd3343343f88d13a192678b718e1645786914235c518bd1b64b8478c91a22747287717e36cb90468c732c4c8e517e2f46d8d72a41722a4639962dc388771462f4bb)
closed_17_24)

set_option maxHeartbeats 8000000 in
private theorem closed_17_26 : ClosedState 238 (0x80000000000000000000000020000, 0x1000000000000000000000000053c0000120a0000000000000000000) :=
(br 89
(k 7 21 0x751b61b635c6499612636cad04698e34c6d8a91ae438638f61d634c568c935434c6399e0db34c758d50f62b4bd0569122746d8d519e17c3d9421aa2b4658db0d52a4c503f0522045089d0ea35c5e8c90aa5385e8b51ae1e432c2918a284bb034ccb11e648d717a28c5d8b518a102324c725c32c578bf13a2f4348ad1d6728658e51423ac950659a6394b90659ca204508c517a23c759860e531c3ac6d8e525c2745e8e528cb7)
closed_17_25)

set_option maxHeartbeats 8000000 in
private theorem closed_17_27 : ClosedState 238 (0x80000000000000000000000020000, 0x1000000000000000000000000053c0000020a0000000000000000000) :=
(br 88
(k 8 26 0x2bc638770d51964187f0548c73ac4687117a3446691619a4387587f2941d66598633c1d66592a0d50ce2044a8bd3ac2a9661966b8334d525c3ac6197212a1c4668d717230cbb1420c71ae2ec679965a82f4678af1b675932394224308d517225c598db0db39411a638b51963546691618e5d8a51865b8334cb1ae2f46485e8d71d6144358e51924a8658cd2ecc10eb12e2cc678b70b339416639462887122458cd1b61865b8cb31c30c4b8db1665083f8c51d6334648d70f224438897304ad)
closed_17_26)

set_option maxHeartbeats 8000000 in
private theorem closed_17_28 : ClosedState 238 (0x50000000000000000000000020000, 0x10000000000000000000000000780040000000000000000000000000) :=
(br 74
(k 5 11 0x1be1be5f8b718a1464086b8df1866086b8c111236cb10d92cc36c6f94a1be324618b72ac2dcad)
(k 8 22 0x1b635c2f49f0df20c2e45990e0d727c598db24c538a30a7324172498bd2ec608c50c117628c628b31b236c970c113a2e42f48712e13a519861162a45186193e2ec628c11be5b81ec5c95a30427ca31aa0b53546d8971462ec618c12dc8101f97626c6c8d514e36c628b705193a61881182172304ad21436c5c8a71ae30c30c971421be608c516244815a5c9a21ec598db17a30c6c8c50ad1ae428b714e16e5485c8a914e2244c8d91a2408a50b328caf0c30df1864b86b8df3042a44b8b31be304b70df2c415c448971826286b95e3247f04b8df2e4598a91ae3041be498a922448824cd5284126508df1523e8c5186142648508b718a30ca70c318a51824cd516628c9f0b918a5d97e0bf14e2dc851b23043045a8db24c64837c492744f86f8b713a36c6c8c9284284648c117e5186f8bf0ee2cc6b8db1b225c4f87d13a4d86f8bb2942e46d8c31023645a8a52bcab))

set_option maxHeartbeats 8000000 in
private theorem closed_17_29 : ClosedState 238 (0x50000000000000000000000020000, 0x10000000000000000000000000780000000000000000000000000000) :=
(br 102
(k 5 13 0x15a354398c514236c4e88109513a24c3b8a117e558b10ab2bc528d1)
closed_17_28)

set_option maxHeartbeats 8000000 in
private theorem closed_17_30 : ClosedState 238 (0x40000000000000000000000020000, 0x100000000000000000000000007940402f0108000000000000000000) :=
(br 73
(k 7 20 0x30c678d118e488690aa1e429c2a8af0cb112488bd0cb1f46799218215c328df11e1924e8cb19e36c33cad20c1925189f136304304a715e5f8568d50962742889f0e6124328a90c320c3c88b17e1fc4d8c70c3304b90b90fe1e46088914e324ab)
(k 8 19 0xd11be4388f19633c4586f93e18e32c608b90f237c678e311e27cad0b90db172344528de33c6c95e18636c678d514a518718c31b6539ae1461521f4628df29c608cf18e2f46a8718d519e4f81e4a913e37c4c8a714a3546391e087122658810c528c6388f1aa364af17214a254478a713e3445c8c722cc906d8d535c548c905c90a6f8cb19e1962743789f1be1f4679861ae32c37cc31b2578658c10d22e46a95a4186a8c117219630432cad30c2e432ce318e3247f0cb15e3645c8c118e33c6d98a0ad192718a51aa31c678db1ae4582bcb919636c679be15a1fc638659863040f2658e3324324c51be539561c63641fcb91823245486b8c933c33c5592a1b22e46f8bd26c294678b90a208a558658df1224e85587d06617c458af0d62e43a8cf20c2ac6494635c22c9b30c3542a8631524f8618c915e27c5e8df3143245e8a51361e4548510c30ea2a491042304304c529cbf))

set_option maxHeartbeats 8000000 in
private theorem closed_17_31 : ClosedState 238 (0x40000000000000000000000020000, 0x100000000000000000000000007940400f0108000000000000000000) :=
(br 93
(k 6 14 0x688cf1b60c63c83711629c6f828c579a233c628e313e29c5299218237cc306187d0b914a6f8cf214354608df24c2e45295e2b46590618235c718d515a37cab0df182324628a719633cbf)
closed_17_30)

set_option maxHeartbeats 8000000 in
private theorem closed_17_32 : ClosedState 238 (0x40000000000000000000000020000, 0x100000000000000000000000007940400f0100000000000000000000) :=
(br 75
(k 7 22 0x6f8d717a0df2accb0e21b25684c8d917a57829457996538569b61b21ec488750fa254718711062946d8af13629cc30bd1aa2b4a309312a2f4658ad2ec2e4478a31ae3546c86317627cbf0bd17e2b46f9820cb14626c5398636c558289c63045f98a18a23c718a51721be4f8659562ec0f26592a17e23c5e94617e6099219237c6289b15a304cf)
closed_17_31)

set_option maxHeartbeats 8000000 in
private theorem closed_17_33 : ClosedState 238 (0x40000000000000000000000020000, 0x10000000000000000000000000794040070100000000000000000000) :=
(br 91
(k 6 15 0xd90c31c61acb918228c678df0db18a32c578d9152304678df20c23c428bd1e4538c70c11963544e8ad1be29cab0b90c133c518e31be3145e85c92a172458c315232cbf)
closed_17_32)

set_option maxHeartbeats 8000000 in
private theorem closed_17_34 : ClosedState 238 (0x40000000000000000000000020000, 0x10000000000000000000000000794040030100000000000000000000) :=
(br 90
(k 8 24 0xcb0619963045692e23c438d106499623c6b8b91a2364af1aa07932c5c8d713a2b4ab02f88932c568d51562e48b07d15622433c6a95a2bc688b924c0c9274cb18a264568b91ae354559be156324618cf27c1f4628b91a24d8db0ab0f626c6f8831b23144f8d71b6538304830c624c61832c0d27432c9909b1f46f8db2dc13235ccb0d113630c2888724c6d9760970e211c4d84d0fa2dccb1ae27c5d8c91b65e82ac649263645e8890c523c2f8a70a71862ac7d15a17a4886c8c32bc6d9c61c6144314678c12443147917227c32caf1765f85b8d918a30c6d83e8c51a2678bf1ae1865c8538b738ca9)
closed_17_33)

set_option maxHeartbeats 8000000 in
private theorem closed_17_35 : ClosedState 238 (0x40000000000000000000000020000, 0x10000000000000000000000000794040010100000000000000000000) :=
(br 89
(k 7 19 0x1862ac5289f17236c5d8cf37c2ac6d8d11862fc6f98207d3242e87517a0821f4688832243c8db1ae1ae5286195665836c61996304268bd0c31566484e9a227c5d94e1be23c648d90ab0ea658db25c19e2accb0c33046b92a12e304648a71a25184f8cf1a237c6d83487f1be33c6d8bd30cad0cf0c32743a8db1a22f436c6893e32c518a715a5b8608ad14a32c5b8cf1a238cc7)
closed_17_34)

set_option maxHeartbeats 8000000 in
private theorem closed_17_36 : ClosedState 238 (0x40000000000000000000000020000, 0x10000000000000000000000000790040010100000000000000000000) :=
(br 110
(k 8 21 0x6089717e2bc6c86f8a917e5186d8fa19e2fc5c8e31be4985f8931723049b0df1721fc4d86f8d719e388bf082458608db2d436c9d0df19e36c6b8c92ac2f4608970fa2645f8499361825188b08516a5589d1be33cb70c116e264558c931c36c5a8c11be5686c89915232417e2889b22c6d9060c536c5f8c115617a5b8b31be38ca70648649661444389f11e4286389f24c538d93440b72e48517a3646485c8c938c2dca919e408518d910225c4d8db19e17a324b314e1be558af1a22fca5)
closed_17_35)

set_option maxHeartbeats 8000000 in
private theorem closed_17_37 : ClosedState 238 (0x20000000000000000000000020000, 0x100000000000000000000000005cc0a001e002000000000000000000) :=
(br 90
(k 6 14 0x354354bb0992fc3ac364bf136344b71b616e22c548bb1461d46281f4b725c3d8db172648488bf1b66183245f96e30cbd)
(k 8 23 0x2443a8db18230c35c4a8d11721b2304648631aa144b70a516e2646d8d7172384c71a64e8688b91aa2444a8c50b915230cc90ea3e834cb706289d2dc4b8a71a2518c30fa1d46a85b8c31722a4608c5142438c70d512e4886a89b1223ac368a11865d8c91fc12e30c4a8a91d63845c96e0d72dc639460b735c529923541ae6c8851923845086b8a11925486d17230cc527c06994a274c11465086d9b238418228c6487b1b25086b1c22ecc52fc0b735c6a9b2304618b91d631c2dcbf0b70fa224438c1324bd06b9463047089713a1b25f8a70b93244f82fcc512a3e83ac63946304538d7344618428d936c30c5d8d317235cd522c0d3354b318e2ec4a80d475976294598d7314314b70d51ae31c5b97a09f3546087b12a3445b86097a64818e1d4a113a2ccc116e5f85b8d736c8d05b8c71866b8608a331434cd50d51a625c6b8a314e224468750fa254628c132418e6497a09f28c5b862982192758b32fc8f))

set_option maxHeartbeats 8000000 in
private theorem closed_17_38 : ClosedState 238 (0x20000000000000000000000020000, 0x100000000000000000000000005cc0a001e000000000000000000000) :=
(br 73
(k 6 18 0x3ac192608c50fe1ec4c8d731c598870d723c234a713e13a3045188d0d22d45e8759c213a4b96e1226a8638c51ae2e44f84f96e698628c905a8c53045198e35c1422e4c11466985a8d323c5b85a8e129c6197e0bf304db)
closed_17_37)

set_option maxHeartbeats 8000000 in
private theorem closed_17_39 : ClosedState 238 (0x20000000000000000000000020000, 0x100000000000000000000000005cc02001e000000000000000000000) :=
(br 103
(k 7 19 0xd72142144689f1aa5086a8c117e498751b609d0c61f44589714e1d44f8a93ac4d8d71864a836cc11aa27c518d718631c6890e0d534cb30a30fa3446a8c31b65a8758c710e224548c11ae5e8284d30bd21c3986388724c3d8c512a35cc9)
closed_17_38)

set_option maxHeartbeats 8000000 in
private theorem closed_17_40 : ClosedState 238 (0x20000000000000000000000020000, 0x100000000000000000000000005cc00001e000000000000000000000) :=
(br 101
(k 7 20 0x3046a8bd0bd2e42f45187f14e1d43e8c91b25f834c9f17e2345e96e30c758db07597a3649503e85f13630c5c93e23c508870ce2dc2a45c98e0c9294a30b22f4468c13143ac4b8a119236c368d118a354cf05c98a2dc4a8eb17e2f4bb)
closed_17_39)

set_option maxHeartbeats 8000000 in
private theorem closed_17_41 : ClosedState 238 (0x20000000000000000000000020000, 0x100000000000000000000000005cc00000e000000000000000000000) :=
(br 88
(k 7 15 0x16e1323ac518d733c3ac3e88b1b2478db07594a3846b8c51b25f8608a319e1265b8d925c0c5214498d928c3144a9962dc6d8519a24f835ca32843144f8851225c8bb0c50699265f83ac9310a17c4892e364678a11a236cb50bf0da3843849f17235cbd)
closed_17_40)

set_option maxHeartbeats 8000000 in
private theorem closed_17_42 : ClosedState 238 (0x20000000000000000000000020000, 0x100000000000000000000000005cc000006000000000000000000000) :=
(br 87
(k 7 18 0x3ac31cc113a1ae6a85188d0e223c5b8d51ae5e8d90cf1b635c6889d3841a25b8db16633c658d51b24f86987d0f23ac4987597a19e2f49f1b6364b10eb1963043e8c71c21ae4e8852e41aa5b8870b21f44486099e36c6c92e11233c3646987d0de1d4a30d91825886a94e1745c8db2d4304688d51c22f436cb51526185b8871721724e8571861646d9761d6364618bd1c228cbf)
closed_17_41)

set_option maxHeartbeats 8000000 in
private theorem closed_17_43 : ClosedState 238 (0x20000000000000000000000020000, 0x100000000000000000000000005cc000002000000000000000000000) :=
(br 86
(k 7 20 0xd91221fc6287d17a28c758d70e133c2643788119e36cc70bd1ae1bc628d90d91d65f8a11c20bf364b319e4f8758e11ae4e86b8cf0eb3844e8384eb0de4f8bb1b25785e8b11a23641e4bf13a5b82f84d1c21d62fc7096e36cb50eb10a16c468c105531c1cc4387122c5a84e8b519e3e9920c91c26c9aa1922dc35c31cb71c27585f96a36c2bc7097632c608638b51b61bc9b1aa5c835c6498e1926c8c11c2354a7)
closed_17_42)

set_option maxHeartbeats 8000000 in
private theorem closed_17_44 : ClosedState 238 (0x20000000000000000000000020000, 0x100000000000000000000000005cc000000000000000000000000000) :=
(br 85
(k 7 24 0x4b10e35c4684c93e698648b515a1dc6889f1662645c9d63846c82d4931b24d83c88d15a3646d96e192364698e11a23549d0eb2f43ac5e8b910e2c43549f1b6364af0d30d73ac7084297217a579761923645d8b9166354a106d95a264498b909d1b65b97e30c2cc5c8db0d51b635cbb0d912625cc914230c5f94e1b22f4578c50ea2fc6b94a13e354578b71b62c44888f0f21d4268ad11a2fc538a119e2f4cb)
closed_17_43)

set_option maxHeartbeats 8000000 in
private theorem closed_17_45 : ClosedState 238 (0x20000000000000000000000020000, 0x100000000000000000000000005c8000000000000000000000000000) :=
(br 110
(k 6 18 0x1962ac5186d0ea33c6a8670c514219c648b112e26c539b21a63644d8a7166548db13a0b11926c95a09534c6c95e0a3364698db2d45c828c698c5364588af12e1165a87b1b65f8c3)
closed_17_44)

set_option maxHeartbeats 8000000 in
private theorem closed_17_46 : ClosedState 238 (0x10000008000000000000000020000, 0x100000000000000000000000005e4000000000000000000000000000) :=
(br 83
(k 5 15 0xdb15222c5d8bf17213a34c658bb37c598eb0df2f4334c51b21be528d70bd16636cb5)
(k 8 30 0x13c3a85d0d6608eb09310a2e44b8991124089d0cf166528248f221c6b82ec67982264438ee06f126608eb10e458d104e9a21ec4987516635c6588d14a6f8344659be6d83446b8bb37c758c527c6c8608891b6364bd0d11822e4438591022f44d8d90cb36c2f49f2ac10624c5e98237c6c9620df35c498bd1b22cc6d96a0bd14a6f8cb09717635c6895a36433c568cb2145a9a61b634c588629262643149b0991a6568628ad204314b50df16a5e8408eb27cb70490be1d4608970c51dc3149f09d1ac5b86996a1741ecbd1b62c4558d930c1a64e8851ae2943d8b11d62ac6089308b12627c368d10b62d46598a1b634cb706895a314c31b2518568db12e3145d8bd1a21a22d46d97232c618eb0d128c2145d8d12acbf0b717a17a3449b11233c4384098a364314448c317a4b8b50bb1b630c698d91a25686897e66865825ccf1b6364689be18233ccd17a2fc304658cf066344b916e35ca9))

set_option maxHeartbeats 8000000 in
private theorem closed_17_47 : ClosedState 238 (0x10000000000000000000000020000, 0x100000000000000000000000007e4041019009000000000000000000) :=
(br 63
(k 7 18 0x2742b4d312a28c68815a6a9b237c4a8a732c1426f8610e62744289b2e46b86c8d114e35c4289f2ec34c6b8ab1761764f88b14624c538811aa2e4b705c9be34c3c8d11425f8658a316e2fcc306b9b262835cd90d717e344df10a5a8c9)
(k 8 21 0x6293e26c35c5c8990f2538ab17a1aa174358c91ae6186d8b311a20c4c8d71a22b4648d50b314e354b90b314e2ac568d52f429c5688313224c448d713627c20c6b9563546d90e6f837c9f1963544c8930bd26c438d714e2842f46a8cf294619a6156264498db15a1544d8b30b312a264689a65f834cb31ae2945f8c30bf2ac408d528c32c37ca51561f4294bd18a14a2ac2f8b329c37ca30cf1b23446286294e1e45593e2fc2946b8b918a4986c9865d86b8c914634c6186f99e1465f8c506b8cf1061dc2f8a722c648a50f22746297632c850a51123541a65e89b14a28c508d71926f827ca519e2b4409760c922cb92dc1862ac688d535c6286a89f1666f86f8ad0a234c6a94e0c3172498c50ee5f8db0d91a636c344df284354b70d316e30c5f8db2f4b5))

set_option maxHeartbeats 8000000 in
private theorem closed_17_48 : ClosedState 238 (0x10000000000000000000000020000, 0x100000000000000000000000007e4041009009000000000000000000) :=
(br 88
(k 7 16 0x1425689311a21c4a85b8b311a3442849b0a12acdf1ae0d533c6b9b216e2fc6b8cf1aa3649f0571b21dc6b89316e5d86c8d719e1be5d8650d31cc3d8d529435c6c8c31a2354a30d71a22ac418db2d4095056459be3646a8b51765e8c5)
closed_17_47)

set_option maxHeartbeats 8000000 in
private theorem closed_17_49 : ClosedState 238 (0x10000000000000000000000020000, 0x100000000000000000000000007e4041009008000000000000000000) :=
(br 72
(k 6 17 0xa7364c50a514e364df0df2b46a8629621261a6508b11863146d96a1a21f44a8571021cc6c86f15a26c618db18a5e8698950df1a66a8491962246197e0df14e598850da35c618c514a5d8cf)
closed_17_48)

set_option maxHeartbeats 8000000 in
private theorem closed_17_50 : ClosedState 238 (0x10000000000000000000000020000, 0x100000000000000000000000005e4041009008000000000000000000) :=
(br 117
(k 7 20 0x4a94e14e14e3391619e4d86f94619e29c629761be3547716a3245682444d88b2f46f8b515a1fc448c31a633c3546f9621be5d84a99228c9f08b1a621437ca31aa1e46489f15a0f25d8b52dc10a2d4b114e1fc648bb19e5f8678c90cf2fc37c9f1aa16e3549b1462ecab)
closed_17_49)

set_option maxHeartbeats 8000000 in
private theorem closed_17_51 : ClosedState 238 (0x10000000000000000000000020000, 0x100000000000000000000000005e4001009008000000000000000000) :=
(br 102
(k 7 20 0xab18636c488a517a0d917a5393a2345d8a30cf156234588bb24c4086186199e2346f92a1aa1dc698bb19e13a30cad16236c8704e8d32b4588a51762f49b1a217a24c558bb1a25f84d8a31b632c6184a8db2b45d8b51622f42c4a51aa204b70678c31a2338791b221c368bf3141a630c6a94e2c45e8eb1b624c6f89b0758c31922c4851262f4b70bd1aa2843d8932fc0f25b98a34489)
closed_17_50)

set_option maxHeartbeats 8000000 in
private theorem closed_17_52 : ClosedState 238 (0x10000000000000000000000020000, 0x100000000000000000000000005e4001009000000000000000000000) :=
(br 75
(k 8 20 0x1b23ac5395a35c559961b628c4a9862943647587f14e30c6798a1d637c2f87f14a1be4f8d51461e4b705299e30c53879166354628d72e419e568931aa126598b918a5f827c3f98a26c5f8d715a274538c30cb2e45b86b9565d85689b1d62042b4a71062fc1566f90e1ec4985f8a713a5c8c50c515a4886f94a2dc2dc40869156364bb0cb30cbd0cb1b62945b85b8cb10614c3b8f230c5d86589317630c9d17a0e6294df1aa6682ccd51762fc2fcb910617e538618bf3145b8bd19a36cb5)
closed_17_51)

set_option maxHeartbeats 8000000 in
private theorem closed_17_53 : ClosedState 238 (0x10000000000000000000000020000, 0x100000000000000000000000005e4001008000000000000000000000) :=
(br 84
(k 7 19 0x1cc6d89519a3244085996e1be364eb0eb11a334254df33c1065b8913543545b8eb12e5286d8950e62fc5a8eb0b333c6696219e22c6a8cd1a629c6c93617e1bc408cb0eb324354b71b61a25293e06c9be1cc458eb3244b8d31aa3349d0a516e34c3c88b0e63ac4e8b52ec16e698cd1be36c37c5b8d529c5f89b1d65e81d49510632c3c8db0df2f4688bf0df2ec5a89b1aa5c8d7)
closed_17_52)

set_option maxHeartbeats 8000000 in
private theorem closed_17_54 : ClosedState 238 (0x10000000000000000000000020000, 0x100000000000000000000000005e4000008000000000000000000000) :=
(br 96
(k 7 22 0x26c5198a30c4e82149b0b122c208eb18a264cf04d90a32cbf1aa2cc2cc32c4098a3544c8a325c28c4187f12e334598f60d7214659521661c42ec599361463ac6798a2c49306b99e19e24c6a8eb3143d94a1662fc658a51b2558678c517e1ec558650f230c3786299617e3549313a364598eb2e43346287b1d630c418ab1362945d85f89b1622a4598751aa4985f8ee5b85b8bb1d61c45697a10a24c698c31b22ac758b717a5a8df)
closed_17_53)

set_option maxHeartbeats 8000000 in
private theorem closed_17_55 : ClosedState 238 (0x8000008000000000000000020000, 0x100000000000000000000000005f0000000000000000000000000000) :=
(br 83
(k 6 17 0x274db1a2648d712a3ac20c4b8bb2f4324a50bd2a43e8648bb12e1c45e8732b4344b50d11d62ecb90cf3546c8dd)
(k 8 24 0x678cb17e1c4458b711e35c0893248510e2545b8d31ae23cd10c919e6e8648dd196194478bf19e6286298636432c648991461b45b8c31a636c2fc618db25c6c8d10d112a4796218633c658db2d41cc678628cf1463243a9d625c618d91a618a3acb12f40b4698bd1b220c6b8bf0b51d620cd119e6a85e8cf1aa30c6d8d92cc33c5e82f8b7274478688d319633c9505f2643246e8cf18a1dc4c93e1a66a827c4e9a22246e8bf19e568b51b22ccb907518635c6e87d0b319e2346a8c31ae374851a63acbb0cb0ea3ac6b8b50b9354274bf0689aa15c4b87516a374b11b6364344758d51a63642fcb10ea5e8678d930c3445f8510e23745e8eb2ecab0c519e37427c6e8cf324698bb1561ba4c8758bb3546d8d907712a23c368d916e3545f8db1765894a0cf17e344c90ca30c6a8324cb1766289305f17e5e8b91b23742ec6d96617e36c0c93635ca9))

set_option maxHeartbeats 8000000 in
private theorem closed_17_56 : ClosedState 238 (0x8000000000000000000000020000, 0x100000000000000000000000005f4a0070cc00000000000000000000) :=
(br 91
(k 5 11 0x17e1f4618c51d633c344628c719e4d8314b10ea23475966274344628eb166508ab)
(k 8 18 0xc519e3acc312e3346a9460cf10e648c30c526c4883b8cb0d925c4a8c5146224bf0d5334a909d1aa0d50ba254c513a1e46695231ca106a8bf13233c9310a1866586a94236cb509116a1b6548eb0ba2343342e8eb0f2498468a30ea364a103c89d354658750da3149f0cd33cb308b0b51aa3ac9f0e6192638759322543ac5a8991b250863986186192458cd1aa43831cc517e3346c92e1d6364688b50aa25c668d528c32c388db1aa25c618d91d62549b0cb0cb30c6c84b8d91aa5086593e5996209119e65832c3a9a2364668852fc1b25f93207932c4b8851b6354b118605899624c489a236cb51d60933344e8751463644c88512a244758c32842fc3a82b962284b32ac354658cf0e616a638c50b12cc4b86a8c51a233ceb065883126688cf132354758d92ac2ac4f89716a31c678690e22a44c8588c52ccc310a3247f))

set_option maxHeartbeats 8000000 in
private theorem closed_17_57 : ClosedState 238 (0x8000000000000000000000020000, 0x100000000000000000000000005f4a0060cc00000000000000000000) :=
(br 92
(k 7 21 0x5f89712a3346a8d102287f0f231ccb1b21dc668831a23546193e1161a432c6197e33c6a9562d432c6a8cd156324a10792a43243b8a11d6334548ab2dc1a26486f0eb30c5b93a0cf1a2428a104a8cf22cc52641422acd506d0fe588a916e30cb3)
closed_17_56)

set_option maxHeartbeats 8000000 in
private theorem closed_17_58 : ClosedState 238 (0x8000000000000000000000020000, 0x100000000000000000000000005f4a0040cc00000000000000000000) :=
(br 93
(k 5 14 0x20c931421066583e96616a354b917e0ab2e46489f12a0bf344930ee26c6186498a172314a11962cc8b)
closed_17_57)

set_option maxHeartbeats 8000000 in
private theorem closed_17_59 : ClosedState 238 (0x8000000000000000000000020000, 0x100000000000000000000000005f4a0000cc00000000000000000000) :=
(br 94
(k 7 20 0x17e2246a8c7274628678eb0ea5189308719e264344759721d66388d1b24a83649d1464b821c638711aa4e8750458a233c388d511a4c98633402231c3c8731b25f88d19a0629166192e18a75868946588678d511e224488cd0bf1223acb92a43444487f0e231c588c31325a86885f8cb0ea334498b11b230c951aa17e3285518e25c1122c4619965a85c9d6558328931d6186628a319e12230c4e972598458b316a30cbb0b519a2fc558b31522ecb7)
closed_17_58)

set_option maxHeartbeats 8000000 in
private theorem closed_17_60 : ClosedState 238 (0x8000000000000000000000020000, 0x100000000000000000000000005f420000cc00000000000000000000) :=
(br 107
(k 7 14 0x1a22fc354a30c32442fc930b5264558bd05e9862244f8ab17e3ac9d0cd1123547585e9261b24f9661d6274558d11865b85085091632cbb04e8ab2f46a8a10d63ac668c91462fc97017a458bb12227cab16e688cb1d636495)
closed_17_59)

set_option maxHeartbeats 8000000 in
private theorem closed_17_61 : ClosedState 238 (0x8000000000000000000000020000, 0x100000000000000000000000005f420000c400000000000000000000) :=
(br 83
(k 7 24 0x5e8c913223c5a8cf0e621c669a21aa3acdb0649a236cc708b2ec1f4488eb19a6585e88719e334488a91764a8d70cf1b63246686699635c9f06a99236c4c8d728432c6386897e35c5d8990fa33c354a11b6558668d717a2fc3b9b217a33c6d9660cf2146c8c90d91a22ac5497a3ac2ac991425c8688bb1663646d8eb0eb1925c8689425b8688cd18e2646c8db0da25c548cf0a93549b)
closed_17_60)

set_option maxHeartbeats 8000000 in
private theorem closed_17_62 : ClosedState 238 (0x8000000000000000000000020000, 0x100000000000000000000000005f420000c000000000000000000000) :=
(br 82
(k 7 22 0xcd0970f63546389b13e2cc6698a07536c548990fa3acbf0bf25431c4d8bf1666b81924598a0dc4a86d0a626c468c71662fc6699619a33c598711d653836c3b8c71aa6287b1d62cc659420459ae628cf1b6324bb03b8bf314678a716618a33cbb1b25e8678509aa35c5d9560bf2a4538d71762847596e0831e4648679961b23ac9515612a5d85597e5c84286294236431c2a8530ae09c5d8951b26585d8d51663644b8eb2e4b1)
closed_17_61)

set_option maxHeartbeats 8000000 in
private theorem closed_17_63 : ClosedState 238 (0x8000000000000000000000020000, 0x100000000000000000000000005f020000c000000000000000000000) :=
(br 110
(k 7 18 0x324758cb0c9132618c71a219230c758a52dc364678cb29c27c2a8971ae31c678c32cc14e4a8971663ac2e8d70d7284284a316e294ab0458ee2dc658a518a0c50ac9b15218a2a43b9121423643f8a925c4a8d50c32645596210a2846c8cd1660b722c758c32c4559720cd19c4e87916e3543442c8771525896a0b719a688d91922e42e46489b2c435c588b92ac87)
closed_17_62)

set_option maxHeartbeats 8000000 in
private theorem closed_17_64 : ClosedState 238 (0x8000000000000000000000020000, 0x100000000000000000000000005f000000c000000000000000000000) :=
(br 105
(k 7 19 0x1563544c8c51ba1ba354a30dd2846486e8c925c1962ac6a962448498dd0c91ba24c9f1562fc368952942ac4c8a114a3344a8dd2e40c52445196223c194991762944485c8c51a24a8488891a2498354b91a25584a9ae5e84b8bd14627c558bb18635c528dd2dc2844f8cd12a344a70c51723245e8bb1366782f44791225c4f8a7176324528cf1aa3748d0c508d2246b8910cd2ac334cf0cd2e42e4bb04890a4d8a71ba284b3)
closed_17_63)

set_option maxHeartbeats 8000000 in
private theorem closed_17_65 : ClosedState 238 (0x200000000000000000000000020000, 0x100000000000000000000000005f80a00f100e000000000000000000) :=
(br 100
(k 6 15 0x1aa1bc7710635c35c698c52ac15e569160b91ae578f615e5d85d8c514a2ac8f17e0711a6568d527c35c6c8bf176354a30af17a608cd)
(k 8 19 0x172294518d90409b6668d50db35c3445c8d71ba2246c95e0d12ac568cd1a61a2214c30609a25297e14615e608d529c0ea6d89d14a3746c8568db2fc668518c119a2ac6a8b929cbd0ad0ad1a215c3b8db122618a717235c698af0d51a234c5f97a17a344a327c07d2f46c94e2b45c83545f0ea3645c95e1aa4f8a117e35c3449b1ba5d85e8d91563540d12bcbd1863646b0dd1aa2785d17233414a518c115a194bf1ae15e2044d8a114a2fc6b8b91863346e9761a229c698b918635c9f1fc1021ec2e8a13543786b8812ac5c835caf17234ca51ba15630c6e90626c304354a31ae364a70579ae19c2c88313634c538cd22c29c6a8d91ba5e98a17a2146b85f0d515a20c2b45d1b62e44f8d705e8923543449909930c3544502c354468991b62fc4f8421985e8af13e1b43705697a2bc8b14a0d12b46b8c517227c5f8db23c374558a51ae2e45f94217a3144c8d12ecc7))

set_option maxHeartbeats 8000000 in
private theorem closed_17_66 : ClosedState 238 (0x200000000000000000000000020000, 0x100000000000000000000000005f80a007100e000000000000000000) :=
(br 91
(k 7 20 0x284264591122b44085086b94a2ac4c8ad192354d90d90ab324668670b219a568a53143346a94e1b21d4508d528c0a71862849d19a2b4d90d6294bf0d70d914e2242e86911a2645c875146304791aa1b2568bf26c284518d90db1e44c82c8711324d86914e08d3146d8d52ac649763740d71042a8692746d86d99a2fc5c8bb08f1766485d94234c5193e15a2e4628c917636cc7)
closed_17_65)

set_option maxHeartbeats 8000000 in
private theorem closed_17_67 : ClosedState 238 (0x200000000000000000000000020000, 0x100000000000000000000000005f80a003100e000000000000000000) :=
(br 90
(k 6 12 0x2dc0d2743646e8c33146a8d108b31c6d80d7034d9274688c71b64f8428d918a20c5c8dd14636ca70a71a236cbf0d518e36cbd)
closed_17_66)

set_option maxHeartbeats 8000000 in
private theorem closed_17_68 : ClosedState 238 (0x200000000000000000000000020000, 0x100000000000000000000000005f80a001100e000000000000000000) :=
(br 89
(k 7 19 0x1ba36c17e428bd304324d51ae0d93546b8dd1b64f85f8a51b6374a10688c12f4428d314a27c6a8911ae3646d94e11e36c408c10d51b6428471222743e8dd1121744686a93e5784288919215c3786d86c83619417857112408468d51ae36c6e94e34c3647f07f102508bf2dc344608891423746d85717e204489861ae6383c81e44919a6a8d7142374bb)
closed_17_67)

set_option maxHeartbeats 8000000 in
private theorem closed_17_69 : ClosedState 238 (0x200000000000000000000000020000, 0x100000000000000000000000005f80a000100e000000000000000000) :=
(br 88
(k 6 19 0x6d91e20c3187b0c722c5c8bb1361fc3246a93e2fc116628b91b65785f8c518e5e8628db3042f46a8d7264314668d930c22c628c31662946a9ba17e3646e85b19236cb5)
closed_17_68)

set_option maxHeartbeats 8000000 in
private theorem closed_17_70 : ClosedState 238 (0x200000000000000000000000020000, 0x100000000000000000000000005f80a000100c000000000000000000) :=
(br 73
(k 7 17 0x36c4d8a53745a8d50b31aa30c5c93e14630c598b118a3f8628650ea2244085e95a2cc2945e9821862cc689aa578478db1663346a95605e99a3443a86b3044889f1a63546d94e06b1626a98e0331165785515631c5c8cd11e314c90568b1314598c71923543548b14a36c539ae0af344668d70af3146d86a98631c6e9761923741426b8dd192628c10ea30c6a83146499a3546b8a12cc1ae3748113e5d8d30c931cb7)
closed_17_69)

set_option maxHeartbeats 8000000 in
private theorem closed_17_71 : ClosedState 238 (0x200000000000000000000000020000, 0x100000000000000000000000005f80a0001008000000000000000000) :=
(br 74
(k 7 25 0xd62e44c9a22344f87b1b25e8d70c91fc58864976274528a106d8d12b4c706d946538344a315a34c538db2fc28c5f8c70b61c4408a713a28428ca5162364dd06d97a284648d71b25985f8a715a6686c8d114e104668c93141ba578bf19235c36cb3162162628cd14e2e4c106b8a52e4608bb14e11a6286499a0a62344f8d70ca5986b8db2fcb7)
closed_17_70)

set_option maxHeartbeats 8000000 in
private theorem closed_17_72 : ClosedState 238 (0x200000000000000000000000020000, 0x100000000000000000000000005f80a0001000000000000000000000) :=
(br 75
(k 8 22 0x374ad31c31c599aa15c3a87f0d324c354a70a71662546d9563643646d96e1b61bc4a8a709316229c793341aa5b89331436c6b86b98e5286a8d718a26c3e86a96629c4f8528b11b62dc6718e3346e9761662dc3e85b98a2ecc90c718a1343b8a714a3643e86d2e41626e8750a2184348810d310626c558a73543646e95a2642ccc919a2e4bd0db12a3744485d93e2c45c82b4d51322e46497a2cc6c95e0db2b45183d97a29c528c90db2dc5797e16e18a34ca30b52fc6a85399a2e4c3)
closed_17_71)

set_option maxHeartbeats 8000000 in
private theorem closed_17 : ClosedState 238 (0x20000, 0x10000000000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
closed_17_0
(br 112
(k 8 27 0x3047485689911a2ac609963142acbb1a20bb3649f0c118a2ec748ab1a2518cd16a1dc5f8608b31462a4b71b617e36c5c9621522ac6d86291a294688910c122c204558db1a25189913e0ea4d89d1723642a44c96e5781945592e2545488113a3446d86d8bf1563444e95e182528d9196428c30bb1b22fc6685d94a3442fcab13a07b13e6289b17e2ac6895e1b2304cb1861b25c8c91fc2dc4a8a10bb2a4528750ab1fc4b88b1060a91726c90e27c2ec9b18a2fc618db33c1422fc4e99a4984b8cf1722d45984e8b328c578db1d2538588c915a6e8d7)
(br 111
(k 8 31 0x4f88f19a19c4d87710e2dc628970d2354b109b12e334628d52445986189b196354628d719a25c598b7284354629322743344d8a112a6c8698244b312e34ca112a1e44c8e31b22c4ad0b31762b4618af16e4185f8b30e23645086a9362446b8cd2a42b46a8bf1765385b85098a32c314951262bc334a917e2646b86b8bf2ec7183e8a117634c62962528698d917e1425d85f8c52c4658e30d91c6568549863f86186196227c5488f0c3196508bb1b6314b50670a32c4348930ca30c658e331c1b2354970972fc3c8c70d9254354a119a1423644f8ab294628b30c30f2548990cb15627cb50a52742843b89916a31c718bf29c578ad2e428c4b87710623c298650671724a85198a24c6b85c932172598b714e2bc5697a12229c388d517e3145882dc9d12e3645394223c5c8d3176648e9)
(br 81
(k 8 31 0x15624c6782acc50ea4388d0c112633cad34c5d82ac569a636c3996a0e308a24c3f8db1062545488111e33c468ad16a6993e1562b43e89736418a304d31b22ec679d210e688638c11c61b65a8d11764d84788d16a27c6d8688c12a45d8608bd20c21c4689319e36cad0d116a4d9ce2dc2ec628931322f46c8c71a22dca707197a264738cb1a223436c468e93044f8b70d33146c95e11a2dc5d86d93a2447389714e2a439c5798231425cb116a1ce698e333431c36c719022345d8c10d32742f4c50c11c639caf09132c15e27ccd3a432c711b21ce5496618a23c638e90c719a2ec5b9620c72c4ad16633cd709b1ce1ce26ca91823a42cc438e315e2dc428f618226c8d07127c6b87195a1b2589ba0933743e8ad19a1ba334bb0a926c3a4628a93442ec6c8dd18a5585a9965f8344c71561ec6e8bd16a33c2546b8d10f6204a913e0952744799a1a25786894e39c6d8548dd13a5b8bf196618d5)
(br 107
(k 7 33 0x21c4795626c4988d12a30c568bd1921843f8dd34c0ad3a4490be3745e89b172254c70c720c688a70e924432c648d115a3744c8a70f6428a50c72ec6d8658c91563746d91628431c658b514a2b45c8a1136324284bb0d320c6d92e09734c638639722ec6d8d11ce578b719a0b53a45b8e71322b46e8d327431c748b919a598cf)
(br 79
(k 7 19 0x2ac719aa19e34c378699062f46e8628912bce906a8e3122668d31b259869869116122578551522e4719861aa154549b60b11922eccd0e70e26c8af2dc0af2945c8e3334d105a9362c44b8699160ec3d8db1a238cad0971b22cc468b71aa2fc5c86c95e1a62c44c89122c738699761b225c6a8fe344568bd1b630ccb)
(br 86
(k 8 20 0x18e618791c60b33642ec658fa30cbf018e438b7364748b12fc6d92e1aa33c2a86f13a264498d11b638c619720d931cdd09514e33cc904d8cb2445888339c31c6c8a106c8c71220699637431c6e8e30ce24c9b1ce36cb50b307622c488cb17629c25c4884d99e324571062e4324e710218e588db304364648638d925c5989116236c658c32f419e2cc5d9826284d8a11ce0a7304398cb18c4085d91e16249858916254304bd1861162c4c713218e264618cf2fc1042b883142304488bb18a2fcb30c1374d3)
(br 110
(k 6 21 0x2f4738d11623a433c5f9b231c498c30e9254364598c725c364638951521d49b0e90cf364589421b2354638d112a30c8507918e2fc6c95e1ce33c5f8c318e5a8c51c634c2dc6a8e720c354688b31863043a8b71ce38ca7)
(br 76
(k 8 19 0xdb1c633c33cd91522ec2ac7d12629c33c6887d14a254c70e914a2a41b6159822343a4c734c21c6085f1761a43d8d511e16a639620c73a41b22748732c3d8d51561a632ca52fc1965d88310e23c3a8db162254688d519e2fce70bb1ce32c678c511a22c438bf15231cb70d30ce1a64687b17e354738931a23a4c90558560cb1d25f87319e19c4a98e354588c91ce5c8488a71ce2dc5c8c92f419636c468c9304354c70db29c698e90d32f431c6596e364af)
closed_17_10)))))))))
(br 116
(br 112
(k 7 27 0x6886a9a637434c5996a36c34cbb1ce38c2b439c5697e274428bd14a2544d8b51ba34cc107b1c61cc5186f19a32c558bb0b51763349313a13a3b8db13e34c314bd14e18a29c2d8e726c334dd0e31a6588990e31125b95e15e2d4608e718a2cc648db20c2cc6a8d314e3745b8db0cd2fc658c305b99a3044189314a27c6a8dd14e5e86d8bd1c629cb525c3745e8b51763446a8e71c61a62ec6e8bf304304698d51ba4e83f8b717e509520bf304b9)
(br 110
(k 8 29 0x5f8b10aa1c46692e21429c830e521c36c9f0c526c3f8cb0a917e32c4a8bd1322c46d95e3643346586a8bd2bc4f8d923c1d6498bd1961965786690626c5396e15e3549d0bd1b232c4e8972ac3ac728d91561fc4689b162334ad0a91d62746c8cd19e5c85b8cb162364a10e532416e728758e51364e84904e99a3c8c515e29c324972cc2e4d70a91ae2cc17e2cc612c43144695615e35c7f14e1b63ac4b87f1522bc9319214e5e98217e3ac3f8af16626c6c8588611d65b89f0c11b63345494235c11a0bc7911e21c6c8db16633c6b94e0de558d528c15e2f42b0be2b45b84b8af1622ac75982324679861861d65e8d90a716e314cb1b6186598cd1522e4b5)
(br 87
closed_17_11
(br 81
(k 8 23 0x14a12a758b31763244286886f1861f46c8e31d6728678b309a38c6d8d111a3ac6496e192294728b713630c588db1c65e8648e516e38cc50c11d62cc618db2d417a26c67182314688e33342944a8db1a229c5a88f186314729a61a226c4488511a19e488c10ea38c508629662ec2dccd2fc3042a43e92a214728b318a1b4668e317e364c70d314e324618b316e2d46c8bf14a6b84b85e8612dc638b11ae38c1f4e508d17a1d4638d719a5f9561a62cc3c8e316235c6c8689ca14a21c618b71662c4c50d32d4314688b10f220cbd27c17626c850bf2846d8d91921846b8668ab17e3943097a1ca3646b8612dc6384f96a34c9d08f18e224418a517e18e618bb0d118234c9d0c71a2334419421a24d85d8e318e5b8d70bd1764f85e8d71c65a8618a716a344c9166738d5)
(br 79
(k 8 24 0x18e1b235c668ad2745386686f1762744c8ce17e33c6d8cb142218274c71962ec32c5d99a3f82d8711222ec758c713a2642e4d71b65a82d89b17e3343889117625c334ab1d632c6d9a60b91766a8cd12e274758ab0fe2cc568b51b2728658a71ca0a233c509662b46b87596a68835c6787d18e2d4d32c42ec5f88d19a344388970e534c588d70d92e4a506987d3646888d02293a2242c8d114a24ccd05296620c538a11a61b23b8290ba1f44c8fe17e4b8b116a19a2d45389b1d65d8689ca19611c5898e5b85c8ad0fe2946d88d16e26c6b8b11a232c679c61a6344558bf18e35c3445d96a38c588b339c0d2668bb16a16e38c658fe35c4b86b9b214e1946c89716a758ad029c7913a159562c4bd06b92213c3f8bb16e25c4c8c70b32d4468eb07290a1fcad17a33c2d4d51966186a89b19638c638cd0cd1a65285897e1a630c9116a2e4598b717a39cc5)
(br 115
(k 8 24 0xd10cf18a324658659a2284cd0508910ee30ca7156314668c910e608128c1126184970cd18a3043b86991e1f4468bd18635ca917e1a62fc9d0bf38c13a4389712a17e478cb1262acc70d31823342f46a8fa38c33cc30bd0f21a471936284639760c334c628cf19a26c4e8658ab31c7191213225c4e84e97a2945c8a71c62ec5f8c31ae5b838c9b15a17a3d8c910e2645d85d8cb1ae4b8b90bd1c635ca9099284b504e86f1762dcc72cc0ce2a43e98e35c678d11c65885e8cf0a917a3f8d10b119a478c91363544c8a50a534c31c588a928434c4c8cd1aa2f4ad1561a63444b8cf066538538b117a5b8bf0a10be34cd70c52cc83)
(br 113
(k 7 22 0x30c4889916e728bb17a26c394ad10a186678324e51824e84b9522346b8538a916e1ae468cf186638638bb1aa3944b89d16e26c5e8db1865a82d4489921545489b1862ac5b86197e35c6791e19230c428a91562fc6a8a531416a30c4289d0c62a46289b16e2b4e50b731c5e8b119e36c7d0c71aa2d4618ab05a90a2847d0c326c658618bf2f4678c91ae3f8d1)
(br 77
(k 8 19 0x19cbd19636c19e698db2c434ca10cf0d523c588d912a2f46589d2e413a758d31aa234bf0db1a2364ab0b517e35c2d8cf07925c4a96e0ad12a6986717a6185b8971aa2e420c498b71722c4bf14e196558679863ace505a86910e25c698ab17e2e4490d72843646994e608354368ad3645f8cf0cf3946d85b9d6598c50bf1720b71e4338d30da288658bd17e7589d0eb1ec0f25b912304142234930792dc5c89516a598598bf1524b85e8d30ee2cccf0d32b4cd0b51ca081354970538ea5e8678971722b4eb16e1a624c3b8b51b23443699a1ca2dca10931aa2644e97e19a33cb30bd3042845a8b730cbb)
closed_17_18))))))))
(br 115
(br 113
(k 8 25 0xa715e30c4b85792a0bb2e4538bf274c118e0d31462fcc11c235ca5061982384a104e9823844a8db1a62bc6b9521a6304678753243046586f1863246b8cf3145985f8c51662a46b8b92f434c519122343045d8c90952f428c890c11723247f11a2fcb706498228c5b85b9121464d8a115236c5996a1a62d44e8af1b630c708fa182588548bf0cb28c498658c51824b87512a1a62d4a11361a64f8c316617e5b8af0a91822bc4f94e1962f45796235c6d91e0e23145f8b5122384578bd08d16a3241483b0fa2f45b89b142274518cf31c6d8b12b4558dd)
(br 112
(k 8 29 0xdf176348394df0a52ec5306f8bb1a42987b1421e4130bf1762cc3495205337caf09119e2745d8aa0f21ca4e8890bb1ca2fca907e1ec19e6f95e13833cdf1ca274578fe17e354a30598bd37c729560bd37c7295a35c0e6498ab1122b46f8d70a52bc5189d1222f4c109f1aa2ccb70c51722a45e8b31be344b50628d7304728ad1aa1aa6f86a8bf29c3545e86d16a2b43c95633c2246a96e1be6591617a1822ace516633c6a8d72043044c8b719635c5d835cc116e32c7f1aa33c6f86f8e518a354678fa14e28c4d8df13221c5095a1be5e9060c13945b8b93241aa33c348a115a6f91a0af146728c50f62244e85c8c10ac588b319e2f4c305f9be2cc37c6593a3045e8658cf2442cca90679be538ab1ae4a8728c115e26c6b84389f11a2f46b9760bd3046588d30c3045d9462ac35c518bd2d42ec5a8df2dc6792e0af156588a91ae274dd)
(br 110
(k 8 24 0x668c112e2bc18e658771ae4985b8c71f4274638c915e4184b89513a284578d71b64587289915e35c9b0649ca3346b91e3546f8688c91621e46f8639422bc4a8d72cc3946397a13635c658b30b337c4e89917a36cc307d16a36c4e8304e52646a8df0db284a30e51b63244c97e18637c5b8991a2162508b50cb1822b43b88f0b120c5186397a30c7f2ac28c3b8d517e35c598df2a419a608e515a2ac598db14632c1587312e1ca4e8af0fa0fe344811aa1b62cca91be1ae3546d8cd284a70e51be1ca558c3294324618711aa32c4c8930549be588d11562f45f8d71b64686186f966284b9)
(br 85
(k 8 25 0x1aa32c0a732c791a66686a8cd1d636cad18a17a314970408832f44f89319e3147f06a8b311e758cd22c15a3c96215a314598eb0f636c4f8bd2d41226a95e0b122c6598e17a3346d84a8db2c4658af0eb1b65a9be0b518e224d11aa37c758a70d332c598db2dc314588df18e2dca10eb1b6354578cb18a5f84887110222431ccb14235c6d8d528c2b432c8f14e2bc3f87b1be2dc6786d9422fc4f8a31d6728658d30f23946b8c529436c418bf1ae2d4508c5146394354b10f25d8334d11262ec728c718a2bc2f4578d1294344728c72fc344698cd23c5a85f95a14a314438591222d4698c732c22c5e88315e3346a9620ba2b46694237cc105d9d634c6d8b10d1304628678db37c9903b0fa2bc518df176314728eb08929c508991ae1ca658cf1662fcc3)
(br 79
(k 8 24 0x6a8792e4458cd0cb16e6888f0d50cb1aa334eb12e36cb10589d6334678db3240d52c4cb0d52e4a909b19e2c42a86d1a25984d8b31022646d96a1d616e5a8791322a4bd05e96e32c4c8b519e37c649a60db2dc6f9ca1621f44a89911a2f4348db1661e4698758b9132658a92ec33c688db19222c3c8d31521025a85a96619e334bb2842f4478758db16a598df1962ec6a9461a63ac3acb51962c4509ae1a633c3686f8c93942dcbd1ae52832ceb1ca24c3686a976196264a32fc37c5c8b315e2d4648e50b92ec5f8d131419636c224eb034158d30c917a548df0eb1be5983ac0d1be2ccb908b19a2a4a10b30f234c354b92ec6b87298a5385b8d310216e688c50eb1a2658bb0bd1024d8bf0df176324548e5284c7)
(br 111
(k 8 26 0x354628628db1162ec6988f19633c729221aa36c5e912254618728c318a25c4e93216634c6789b11a568628d52841dc448af09517e3948f0f2294274598f65c84589b17636c7596e1961ec3488d16e31c508bd1b65a83548b1221f4468890f226430c9b0e517a2544888d04e264970c5172354af16e2d42546d8971762cc5b98e12a2e45d8b332c32c5d8b9294b104b9322cc6585d8972e40c25c8992542f46789b11a2ccad1a61b632c8916e31c8305e9d633c3145e8eb2ec5188b18e3946583787313625c728792c42ec628c71aa5085d8eb2dc32c7296a3f85a8891b6354698658bd2e4394a10cb1165890e17234c678d533430c468950ea224588db10e2ec6a8970c31b657832cc51aa4983a84d092598758bd12e21c6a8db2742ec5996a0d51d4a30d5284669520db2a4488a519e32c6989519a2b41e4578eb2e45b86a8cd284a7)
(br 77
(k 8 23 0x3145a8758b522c438951ca658758b51722f4578cf2b415a459b616a2f46b8db28c0ee2644497a21c498db0ad22c5a8d7196394d30a31962c46294a1b62945c9420951ca334cb0bd28c5797614632c4789d142224568b10b1334c30a31a630c478891ca3145a8bb19a284688658d12945798e17a2d4378751ae31c6786d95a2545c8bb186394b30d11162cc6b8af1122646d8c70db2d436ceb0991d65187594a1ca508508eb2ecb702c8991726586789928c508db1661d65b8c318a5f85e8c31a61a2314cb15a2e42e4b729c2f45c87910e2b44b8af16231434c8b11e17225c569661762c4a516e10e538db1422fcd5)
closed_17_27)))))))
(br 114
(br 117
(k 0 0 0x0)
(br 112
closed_17_29
(br 102
(k 7 23 0xd112218c5285c8c1374678710c136c196478a712235c678d513e5486889f14a2e4558fe14e32c688fa1962dc33cc11724d84886d98215a6592615a3743e86f1a232c5f92a19662829c791663142bcb90d21fc9706d9663448902c9963444f8c717e33c6d8c50d22244986095217e35cb9284344508af18a2ac6a8db12e33cb10609961d42dc690c119e528ab0cb1124b9860c33046a8b93242dc6a8cb18619626cdb1625e8e3)
(br 80
(k 8 25 0x1ae37c6e82444b8cf32c6e8df1ae38c6d96a0cb3546d8cf2b419e36c9b10e37c4898a1be36c35c871c658832c9b10e1843187f0fa28c4e8d90dd314374ad0dd1b258833c451aa6d8df2dc374718630ee364588c511618a3f8d72ac1f42dcd512e35c4e8df2e419c4b85f0fa26c588b719e2b46e9761c618a558db0d51a2374498c52dc2e46e9764f85487d1aa364418e318a22c37cbb0df0e22146c877126354719622e42ec9f156648558c519626c2acbb1721362e4b70d71aa4f8649c615a5898e0e3182648dd1ae1be35cab13236c374bb0dd0da1f4658e31ae638488c9314354b729c18e6a8cb1a236c35cc1083192678b109f2ec6e85d85f16236cdf2941966a86917631c608c9152192678c506926c324b90b535c588558cf126254518a919627c628b12dc32c648551362c46b8cf294bf)
(br 88
(k 8 21 0x3746482ccd71ba33cd10e31b233c488c12641ba689062ac304b506b99e2bc7f1b60e3172578d90d11ba498952dc2446a8d11061bc6d8d72a43042e8d5172164598d90da1fc2bccf15636c9b0599ba2ec4b8b71362bc688ad1ae354559460dd2bc428b715a2ac718db1666f86e89319e19e5a86f8fe2a43645c96e5f86f8d51ae304678db0d534437cbb2942bc648e3132136518d115a628718a31be2fc5a8890df2cc374bb1b65e8628cf1922ec6d8b717a264c7)
closed_17_36)))))
(br 113
(br 111
(k 8 22 0x2bc3c8911d63646883287911a3ac688cf14608935cab2f422c518851b2244558971a63acb10dd1861ac2f83a99e354b50dd16a2c46c8ab1d65b83e8891b22ac16e5e8f624cbf05197a33c558850d917e3acb71660b7344b50eb2c42d4dd1425685f8671ba2d42e89d0bd2442dcad13e1862442c8d11d62644f92a056508d52e417a364bf14625c2c43a8dd10a15cab0bf24c134498511b2374af0d717e3645e96e3544d8428d5142618cf21c2ac468a11d62fc568d70699722f49516a2dc6e97609f11e588d115634c3e82acbd1b24884a8bd156448b90d11ba2aca10bd17e2bc8d12e6586a8c31d635c5d8b517a12a2dc5e8872e42f4912a4344354ab13a2646c86896e3ac5a84f9721b22e4ad0eb2fca707595a35c6189f17217e438a30b92ec2f44e8970fa214468d11ae4598e1562dc6c8d718e3545c8bf1d612a07c388eb0da2e4bd0bd172548508dd07e1d4758d92c4a5)
closed_17_45)
(br 112
(br 110
(k 7 21 0x33c4a8db2a42c4678db12a458611ae3041ae498cb0d320c7f0c5166304970659662e49d0eb17a304af08917a1746b8b11a236cad0eb2ac4386d88715a2c47589512e3442a4cf33416620c559d633c578ad14236c6b94e12a3045c8751563446b8db15a32c850599d636cb519219a3ac6b8d31262ac588c10db2d45b8698d72a432ca7192354a3)
(br 87
closed_17_46
closed_17_54))
(br 111
(br 87
closed_17_55
(br 86
(k 8 24 0x16e2fc489b62d46b8d10a11a2758344c91b6518194c91ae3449318617e35c618932641266b8551863ac5a9561ae30c6386d12a3449d0850eb24c314c316e334830c718a35c618cd1621267589d26c2c44b8cd1ae32435c649461a22dc558cd20c5a9ba18a6986b8d113e19235cc716e2d46e94e1ba1fc5f8c51b25986b8bf0c222c6986d16a2cc6e9760db1a2648bb15630c6989b0d9264448c51666783746b17e10a648a719e264b90eb1b21ac6b8d3122344324689721a63246391218e35c698eb10624c4b9561d65d8559861a66786c96615631c6c8cf12e28c5f8bb29cbd)
closed_17_64))
(br 117
(br 84
(k 7 28 0xc11323443f8850851b2538931022342fc8f16632c32c679860b7214498d919e12c5994a31c6a8b90d520c19e458db2d436c9b06a9a64882e46d96e19e6583c8c73546893e08d32c6a8dd1b6304b10b914a2fc2fc7906e1fc6c8c71ba5d82fc2c8b918e658539823646a97a1223446187d17a33c5d8a13142fc688d510623c6589316a1c43e85b92e2f43449f18a648d7)
(br 103
(k 8 25 0x2dc12a5b8d116a5f8628db1a22fca71861b2274688db1ec2dc9705b93a2546d8b92641a26c94618228c668d12840e2314a320c0ac9b05c8bf18a5b8c110635c5194a27c2644e8a5102344344529461d43188318627c6c95e15e1a46188317e3646d8a11322e4b106d9463042fc4f84d0c62747b1623145c97a17a3142fca30e22844189f34c2dcc707b13e294618690db3043a81987b0d22d46096e2849306d90a16a3445c94224c36c5d02f96e6c8c518620c2144d8d328c6389f06d946304b123c2dc518bd1725d85e8bb16e2d46b8c110224c618b90b52c44d86193e12a1fc4d94613215c4d8a716a172498fa0bf2d45d89d0b11f44f8c1284cb)
(br 101
(k 8 24 0x3742f46a84a8d50e24f8c912e3f8fa13a2f46488f12e35c638b30d718e374930c92e46691609f2cc5d8ad1721e4a109f15e31c5088f12e35c649a605d81a5688f1ba0cd2749317231c2745d9421ae2e46392a5b8598b71922e45e96a13e2743c8af0b223c5c8cd16a25c5d8c71ae17635c468b518e5b9360dd3646b8458b52c4498c70b713a5086a8b118e244698af13a2d4b322435c6e8c70af1764a8a116e4c812a244bd27c5888f1ae1ae4585695e26c5a8990b133435ca11aa5185e8b51aa334388911b2126364254cd1224f8c713234c578d729c3743a8d90de29c4f88909f2544b8c916e0952c4a12fc29c588d7192608274b716a28c4b8a7132284234b315a2c4c3)
closed_17_72)))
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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro p hlo hhi r hrp h3 h16 hx
  have hp : p = 18 := by omega
  subst hp
  let c : ℕ → Bool := fun x =>
    if x = 17 then true
    else decide (r (min (x + 1) (238 - x)))
  have hcP : c 17 = true := by simp [c]
  have hcM : c 220 = false := by
    have hne : (220 : ℕ) ≠ 17 := by decide
    have hmin : min (220 + 1) (238 - 220) = 18 := by decide
    simp [c, hne, hmin, hrp]
  have hsym : Sym 238 c := by
    refine ⟨rfl, fun x hxlt hne1 hne2 => ?_⟩
    have h1 : x ≠ 17 := hne1
    have h2 : 237 - x ≠ 17 := by
      intro heq; apply hne2; change x = 237 - 17; omega
    have hmin : min (x + 1) (238 - x) = min (237 - x + 1) (238 - (237 - x)) := by omega
    simp [c, h1, h2, hmin]
  have hn : ¬ Goal 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        by_cases hhit : ∃ i < 3, (a + 1) + i * d = 18
        · obtain ⟨i, hi, hne, hnr⟩ := hx (a + 1) d (by omega) hd (by omega) hhit
          have hci := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
          have hneP : a + i * d ≠ 17 := by omega
          have hmin : min (a + i * d + 1) (238 - (a + i * d)) = min (a + 1 + i * d) (239 - (a + 1 + i * d)) := by omega
          simp only [c, hneP, if_false, hmin, decide_eq_true_eq] at hci
          exact hnr hci
        · obtain ⟨i, hi, hnr⟩ := h3 (a + 1) d (by omega) hd (by omega)
          have hci := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
          have hneP : a + i * d ≠ 17 := by
            intro heq; exact hhit ⟨i, hi, by omega⟩
          have hmin : min (a + i * d + 1) (238 - (a + i * d)) = min (a + 1 + i * d) (239 - (a + 1 + i * d)) := by omega
          simp only [c, hneP, if_false, hmin, decide_eq_true_eq] at hci
          exact hnr hci
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        rcases h16 (a + 1) d (by omega) hd (by omega) with ⟨i, hi, hri⟩ | ⟨⟨i, hi, hip⟩, _⟩
        · have hci := hap ⟨i, by omega⟩ (by change i ≤ 15; omega)
          by_cases hP : a + i * d = 17
          · simp [c, hP] at hci
          · have hmin : min (a + i * d + 1) (238 - (a + i * d)) = min (a + 1 + i * d) (239 - (a + 1 + i * d)) := by omega
            simp only [c, hP, if_false, hmin, decide_eq_false_iff_not] at hci
            exact hci hri
        · have hci := hap ⟨i, by omega⟩ (by change i ≤ 15; omega)
          have hP : a + i * d = 17 := by omega
          simp [c, hP] at hci
    · exact hns hsym
  have hf1 : Fact 238 c true 0 0x20000 := by
    simpa [Nat.shiftLeft_eq] using single_fact hcP
  have hf2 : Fact 238 c false 0 0x10000000000000000000000000000000000000000000000000000000 := by
    simpa [Nat.shiftLeft_eq] using single_fact hcM
  exact closed_17 c hn hf1 hf2

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2.result
