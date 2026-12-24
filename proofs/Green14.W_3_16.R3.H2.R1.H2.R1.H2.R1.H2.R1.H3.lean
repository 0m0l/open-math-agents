import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Proof of Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H2.R1.H3
-- Credit: @GusEllerm

/-
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H2.R1.H3` (single unequal reflection pair at p = 19).
Lane-parallel bitmask unit-propagation engine with mirror folding adapted from merged
`Green14.W_3_16.R3.H2.R1.H2.R1.H1` by @bigdegenenergy / Michael Siebert.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3

def P0 : Nat := 18
def F0 : Nat := 0x3ffff7fffffffffffffffffffffffffffffffffffffffffffffffffbffff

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
private theorem closed_18_0 : ClosedState 238 (0x440000000000000000000000040000, 0x8000000000000000000000000000000000000000000000000000000) :=
(br 81
(k 5 17 0xc716e27c4a8c51be32c678831ae1ae384ad0cb1a23849d17a0c724c5e8cb19e618ab0cb17a598d5)
(k 8 27 0x1c2568d915229c6f8b715e3245f8b51862ac354608d110e27c6b8c31be2acb906a95e36430ccb15635c9108f1822e4558b115a1e45498a1862e45f8e131c1725789333427c568d11c22a45c8c317e1826385794a2ac2dcd91f437c5b87b11e2b4628d719631c5a8d92f40e130cad1aa37c628ab19232c7f0c118a24c6a8c70f61c25686289f1263e8d90cd2dc192498e12e4990cb15e2e45f8a916217e5d8b51923846c8ab254192438a515222c4d8648fa35c558c7186314cf0d105a2043d8911321a2548d71621b24a86f8a91f4708708c31522c4688d51225686196e29c558b90b72f49d0e115e294468bb19e35c4c8bf1be2e4668c90ad172608ab0ad11a14c6b8bf2a4b30589062dc2dc2b8d71be1ecaf1b21b25a86889b0e237c6c8b71e415a344a51aa4c8e10bb1a2538b905b9062645c982172628ab0971162bc688d91c22acc909b1c25e8cd0b72a4a1))

set_option maxHeartbeats 8000000 in
private theorem closed_18_1 : ClosedState 238 (0x400000000000000000000000040000, 0x800000000000000000000000005c802548952009000000000000000) :=
(br 113
(k 6 17 0xe7304910d319e32c458a32145688d17e0c93045d86591a36c81156182528d50d317e28c5d8ab2c46880ea1f48714a568bb17e33c6898e1461ec1664389f39c3b8970e712e5287311a26ca9)
(k 8 23 0x4f9b21221cc4d869146428c719616e06598e4395a1cc4d89517633c6d9ce3540b26c8e909b13e21c598b71b639c639521524a97e0569b2214518b334c658d523431c438748d32fc2a4e711e588678db0cb2ec31cb10e90b327c588a917633cd30659a631c4d8b31b6354bf08313e2fc678d513636c399ce528ab0e71a61cc4f839cb31a633c34c8f1aa26c4f8bf2a41ce6088f17e354811760e72a44b8ad09e2ec6a90a0cf2b45b8d52541526c8b723434c7396212a27c6a8b117633c911d22acc905d9ce3640821b4408770f6354738db1a6608d917e42836c851b2468609221b2528c705189b30469962668548b11aa2443048105f98e4387311a17e5289f11e2b4558c93441961bc5f8cf34c2d8970c116e144588e733439c6694a1a61a6488811a22a4649762acc5))

set_option maxHeartbeats 8000000 in
private theorem closed_18_2 : ClosedState 238 (0x400000000000000000000000040000, 0x800000000000000000000000005c800548952009000000000000000) :=
(br 97
(k 5 10 0x698c92b45b9ce0ad31c668d3214558cb0672342a4658db11e2c4688cd156354a3)
closed_18_1)

set_option maxHeartbeats 8000000 in
private theorem closed_18_3 : ClosedState 238 (0x400000000000000000000000040000, 0x800000000000000000000000005c800548952008000000000000000) :=
(br 60
(k 6 20 0xc11aa1aa1bc438c111a2444a8d119e27c6988f3646585d8c50c92a4388db17e2c4688d539c558c30c31b22ac648cb3a433c6d8e30cf34c548951861a6738c517e1862fce9156528c7)
closed_18_2)

set_option maxHeartbeats 8000000 in
private theorem closed_18_4 : ClosedState 238 (0x400000000000000000000000040000, 0x800000000000000000000000005c800548952000000000000000000) :=
(br 63
(k 5 12 0x688bf1563a45498e19e3a4d318a1366a8cd0d30cb21c668c5156588c9)
closed_18_3)

set_option maxHeartbeats 8000000 in
private theorem closed_18_5 : ClosedState 238 (0x400000000000000000000000040000, 0x800000000000000000000000005c800148952000000000000000000) :=
(br 94
(k 7 19 0x102328790e60db34c6c8b70b73047493610a294364cf18e1e45b8e91b656815a3a9a63345b8e925431ccb1a208f34c6698618e30c4a8970f6588e30e70e630cb30599a6628ab02ccc125c26c851a212e2147b0da1e42cc9112a15a3445b8cf27c2dca91c62acc9)
closed_18_4)

set_option maxHeartbeats 8000000 in
private theorem closed_18_6 : ClosedState 238 (0x400000000000000000000000040000, 0x800000000000000000000000005c800148950000000000000000000) :=
(br 73
(k 6 17 0xe631cd90972c433c8714617e32cd51ce16622c588639365486a9860cb39c4088515a2346a9a231419e6c9920529d26999a18e718ab0589a62ac6489719a3a4bd)
closed_18_5)

set_option maxHeartbeats 8000000 in
private theorem closed_18_7 : ClosedState 238 (0x400000000000000000000000040000, 0x800000000000000000000000005c800048950000000000000000000) :=
(br 92
(k 6 20 0x6789b1463445f8a90c70cb19e31c6a92e18e2a48d13629426c951666c84d8cf1662a44b98239c6681e4d919a39cbd04b17a17c4389b1a238c738db146334b115605199639cc1314618c9)
closed_18_6)

set_option maxHeartbeats 8000000 in
private theorem closed_18_8 : ClosedState 238 (0x400000000000000000000000040000, 0x800000000000000000000000005c800048940000000000000000000) :=
(br 76
(k 7 23 0x18a38c518b10c72b415a1f4c710a2ec348b30da1e4548a308718e6c8d12fc1c66999a18a3445886510a2443347b1461a63c869902738669aa0871c66983b8cb2fc7394a059892698cd09631c718e90525e827c598a50ac638793043341826591a12c5f88b0e65c8ab0b718a3542ecbf1261b239c6a95a2ac5c8e917a344c9)
closed_18_7)

set_option maxHeartbeats 8000000 in
private theorem closed_18_9 : ClosedState 238 (0x400000000000000000000000040000, 0x800000000000000000000000005c800008940000000000000000000) :=
(br 90
(k 7 20 0x1aa0c719a2ec8f13674831cd51a630cad13e04594a658ad19a738698e72545185d8498951b254883196678db03c9b233419e4598e18e528672e42b4518b918636c6a9c61722c46d8e917623cc50d319e2645d8e932432c648e91061ac6c84588323c7189b1b619636c6794660833cc11460cc588931863a46d8619965e8ab)
closed_18_8)

set_option maxHeartbeats 8000000 in
private theorem closed_18_10 : ClosedState 238 (0x400000000000000000000000040000, 0x800000000000000000000000005c800008900000000000000000000) :=
(br 78
(k 7 24 0x39c418db0b133439c4c8b115a354658952dc548598e60e71d22f8db1522b4689761e417620c6d8d13346591a0c119a344599ce1e4910ad126344749921622cc3a4cd12a264518371ce36c2ccc10f22a42fc731925c8688bb30c3646d8c11ce11a5d8c3294364468c91021ec518a51761cc618e733c192609c6196364398911ce38c6d8c31765a8ab0b71ce36c668b11a230c658e31565e8d3)
closed_18_9)

set_option maxHeartbeats 8000000 in
private theorem closed_18_11 : ClosedState 238 (0x400000000000000000000000040000, 0x8000000000000000000000000058800008900000000000000000000) :=
(br 110
(k 7 23 0x3e88d10e33c618b31d21d21645995a2f46887484d95a3245e8d12143648f05e8d92546889106a1943643e8bd1526385f8b3214990d32746a8698d9294558b11ce1321645889119e2f4748ab2d42a4b705e94639c6889b0b317a568458971ce488b51623a4559821a625cc5)
closed_18_10)

set_option maxHeartbeats 8000000 in
private theorem closed_18_12 : ClosedState 238 (0x100000008000000000000000040000, 0x80000000000000000000000004b4001802000000000000000000000) :=
(br 83
(k 5 13 0x354618cf1d625412a2445f2ec4c86b8cf284698cb0c912a3945e8db2d432c618eb1a6628d9)
(k 8 27 0x16e3242d44c87d1a62dc42962638db13a07f2d49f0c218e448d909f136274758b71b2324c509919222c6b8891b6364ad07b1b61b631c419d634c658d9204354658c91322243146d1b236cb30c50c532c4d8d516618a2b8db0c72b46c92a18a1623545f18e0d731c8b1b249826ceb1a61bc458b7166324cf0c515a2d432c8f1062042d48907b1961cc5b8b528433c9b0d516a4f864966364759ca0ad0f2264eb1ca35c6c8c516e1aa5a85b91e0c53ac729925e8658c91062843145a91e1922044c8571425986388f16617c5092a354678bd1b261834c5f16e28430cc916632c6c9760a13546388317a17a3249b0d518e3d8728b717a478418bd0bd23c890d316e4e8639960f639467893192204658bb2cc6c85b89313634cc53342b422c4d9aa35c3246199e1366d8cb13a19e35c4c8db1aa5886489d2dc2dc3d8991aa32c5999a36497))

set_option maxHeartbeats 8000000 in
private theorem closed_18_13 : ClosedState 238 (0x100000008000000000000000040000, 0x8000000000000000000000000494001802000000000000000000000) :=
(br 113
(k 5 19 0x5a8c70c724c5385a90627c5b87117a2ec30c258bb28416a7293636c4b8b11ae33c4e8cb)
closed_18_12)

set_option maxHeartbeats 8000000 in
private theorem closed_18_14 : ClosedState 238 (0x100000008000000000000000040000, 0x8000000000000000000000000414001802000000000000000000000) :=
(br 115
(k 6 17 0x648cd16a314448e309b18a34c8116618a33c7b09530c34c6696e25c4c86993a1322cc4488b18a4f826cd51c65d8a7)
closed_18_13)

set_option maxHeartbeats 8000000 in
private theorem closed_18_15 : ClosedState 238 (0x100000008000000000000000040000, 0x8000000000000000000000000414001800000000000000000000000) :=
(br 85
(k 0 0 0x0)
closed_18_14)

set_option maxHeartbeats 8000000 in
private theorem closed_18_16 : ClosedState 238 (0x100000008000000000000000040000, 0x8000000000000000000000000414001000000000000000000000000) :=
(br 95
(k 5 13 0x7d12e3946689905f19a38c930db2f42ec728cd26c538568bd30c2f46a8b1314738ab)
closed_18_15)

set_option maxHeartbeats 8000000 in
private theorem closed_18_17 : ClosedState 238 (0x100000008000000000000000040000, 0x8000000000000000000000000414000000000000000000000000000) :=
(br 96
(k 7 22 0x2c47186f16a30c418b311239c6285889b1c633c9309316a38c6197a1c615c738b518e11c598c517a4a86788918e2f49f06b91a6d8bb0b31c62d46389519235ca11b219235c35c851762b46d8cd1224b85e8e71c6364638630cf17a4a85e96a314a70b11b65f8ab)
closed_18_16)

set_option maxHeartbeats 8000000 in
private theorem closed_18_18 : ClosedState 238 (0x100000000000000000000000040000, 0x80000000000000000000000004b40002c8980000000000000000000) :=
(br 114
(k 7 21 0xd11920bd17e51986184588678cb126548c50cf1262c49b0cf13630c830c3192234498a30de2f4628a91363348b0a331c2fc658d116612a618528f214a468c518e3247f04b88330c6288f0c22c45f86c88a31c810a517e32c30c6d0a63346486493a31c7d09b1665c86789317231cad1560c515231cc319a24c5c89b1924c8eb)
(k 8 23 0xdb1063ac698b90bd24c3786894a28cd70d105e9d64d88d1a60d1294a315a24c6a97e2ac1ae6c8eb0fa254468c11a62b4c30a31522f4c50bf1a61b22f45f89530c628ab23c2c42fc4489b1ae354a311e1a6568758d125c3d87586d1ae344569061824986a88312623c4d92a06112a4d87d14a2c44b8db1065c8498b11122145c8650b114630c529a6458428bd04d8ea758d3274cf0c11861aa5f8ad1b6314364498db23c558cf2cc1aa758678d518a698ab0bd156354db0c317a6b8759663f81aa618d315a6c82ccc11464286288d2e41627588d17e35c5c87d0d51663a92608d1d4990ad1322e46286a8d715a469162acc70c711a34428c758d124c5e8c53241722c45988d1ae758d90eb25469819c9531c628ab32c28c548c917a1a61843b8c926c7584e8771a63e86993217e4488d0970ee6581947734424cc50c51a259832c9d1a6478d915631ccd))

set_option maxHeartbeats 8000000 in
private theorem closed_18_19 : ClosedState 238 (0x100000000000000000000000040000, 0x80000000000000000000000004940002c8980000000000000000000) :=
(br 113
(k 5 18 0xc517a30c32c5489d15a2c4468931463246a89b1722cce515635c30c6b8c915a638d1)
closed_18_18)

set_option maxHeartbeats 8000000 in
private theorem closed_18_20 : ClosedState 238 (0x100000000000000000000000040000, 0x80000000000000000000000004140002c8980000000000000000000) :=
(br 115
(k 6 18 0xc318a0f4648650e22fc558a919a15a1bc5e8d71222946289317e334688ab3044e8548731861fc344a51363546b8ab166518658cf18631cd30a9132354528c51562cc5e8f60699366789d1322cc5e8b11c6314b9)
closed_18_19)

set_option maxHeartbeats 8000000 in
private theorem closed_18_21 : ClosedState 238 (0x100000000000000000000000040000, 0x80000000000000000000000004140000c8980000000000000000000) :=
(br 93
(k 7 17 0x9515a1ca32c2ccbf1921cc6893211e2547289934c2f45689517234c6c8d513219e3446a9924d85f83909a294318991b62cc4b8fe10a2546a88f17a1fca907f152638294678cb2545f86f0fa30433cbd0cb2a4598c739c33c6c8e50fa3444c8a915a1fc638c911e618ab0e71862ac3f8c715a2fce3)
closed_18_20)

set_option maxHeartbeats 8000000 in
private theorem closed_18_22 : ClosedState 238 (0x100000000000000000000000040000, 0x80000000000000000000000004140000c8900000000000000000000) :=
(br 79
(k 8 19 0x1aa2f43acad11e2fc668304d711e354c723417e668d91aa22c6b8db0cf2b49b0bb1fc35cb30c70ca3944b8790e636c6b9321b23345d85d94a36c729a60bf2346b8c70e234c528669161fc6784b8d72f4cb0bf0d72cc418a317a1821cc6b94a19a3acad1966885c8791062943f8d11362346b9c61a61a222cc116638c639ce0d91ce598a30cd1ce498e319620c698688fa26c34c4189b2b45e8668d310611c338d51c632c7394a18e2446689d1462cc73972628ab)
closed_18_21)

set_option maxHeartbeats 8000000 in
private theorem closed_18_23 : ClosedState 238 (0x100000000000000000000000040000, 0x8000000000000000000000000414000048900000000000000000000) :=
(br 91
(k 7 19 0x35c728a31361ae5e86c8e51c60fa4b8cb18a234b9072972638e71920b913a4b8bd0b63445187291a0512e44489726c648993343946b8c733c244588e511a698334488c932c7386486b12e314c719e1ca5c8a31a636c5e92a1a62544889b0f2324718c318e394bb0cd11236c67835c9d19e25c6d8992e4698c70649964a8c517e30ceb1560e532c6c8659721e4618eb0729964a8991c636c32c6c87d12a264588e31a64e85f8cd2f434cbb15635ca9)
closed_18_22)

set_option maxHeartbeats 8000000 in
private theorem closed_18_24 : ClosedState 238 (0x100000000000000000000000040000, 0x8000000000000000000000000414000008900000000000000000000) :=
(br 90
(k 8 26 0x1a21623646286b17a324b712a3947582f4d71ec1b22f46596e35c6888b1a64e8e305b9ca3f84788b0fe24cd50eb1c634c6a89329466835c758670be528a312a1aa35c9d13230c628cd2cc3944987b0fa0e51aa4793a2945997636c364668d314a344728c50d71aa334b30d31ae518b70d716e758db27c0cb2944c8d734c668b31c67384f89919224c6a88d1162545487d1ca36c718c519a5c811e069a622c5985f12a2643546b93e09f1621c44c87d0ac7f19a2ec7598e11e31c31ce71b61ce6b8638b31ae4f8c32b439c31c9313628c4e87397a314758364d71663ac498e717a36c6393e394c1)
closed_18_23)

set_option maxHeartbeats 8000000 in
private theorem closed_18_25 : ClosedState 238 (0x80000000000000000000000040000, 0x800000000000000000000000053c000fc0700000000000000000000) :=
(br 96
(k 7 23 0x698d711632c688d506f204628418c32144b8628f21f43342f8eb11234c618810fa3549505911e3144c8478c521c3ac42871082344438c509a3949f0cd22c4b8c70cb30c6b85385310a1ec698d118e3e9520d722c35ceb0f621c3a89919a324618c72bc1d630ccd0de31c5789506589a4c84a8c71f46b96209329c4a8c506694e658991ae34c3d92219635c20c6894e1ae588d32740b130c9318a31c3249512235c35c9d0c323c4b8af1a6568ab)
(k 8 20 0x15e34c1d635c6d98a54836cc5075996548d71a633cad1561d63341d66a90232c458678db19630c4593a1dc3ac688d72a4559620d518a344eb0ad19e36c689a618a4f8ab2cc3ac688691021d64c89f13634c6d83acd52cc264c31564a812617ceb314698152589d634c6299625c14e4e99a2ac6792206b16217c3a86d12a32ceb1a63343ac699520cd354658c529c688698cd14e3149f0d311e32ccf3241266586495a1164b8669860d32b4578b32545486593e08b0ea2a4ad1964280c23a95a4d826cc908e2c44a82f0ee3348115663810e27c4b8cd3ac6d8d11a62accb04388316231c48902264658648cb2a43b8759b62ac5995a3e82cc2d8cd12e12e5386d19e31c5599604c81a6588f1622cc2044c9522acad1d6728394678d711e3acad14e1ca3acc50a70ea21c32cad0eb314a918e0ad3246a89d10222c498c718a33c6b9662ac7b))

set_option maxHeartbeats 8000000 in
private theorem closed_18_26 : ClosedState 238 (0x80000000000000000000000040000, 0x800000000000000000000000053c0007c0700000000000000000000) :=
(br 95
(k 6 16 0xc91b6344758c310a0c9304af0d118e3146d87327c21c3b8c508f10236c648e518a4f8c32a4304d713619231499166182324498cf2b46a8ab)
closed_18_25)

set_option maxHeartbeats 8000000 in
private theorem closed_18_27 : ClosedState 238 (0x80000000000000000000000040000, 0x800000000000000000000000053c0003c0700000000000000000000) :=
(br 94
(k 6 17 0xeb35430c5f89719e568598e511623c4b8cf1ec1226d8952646b8cd04d8eb17e25c4895a63831c7595a354a913e0cd1ae6189f1d6344c10c11d62a4398669861a2478bf29c558314548892b4c9)
closed_18_26)

set_option maxHeartbeats 8000000 in
private theorem closed_18_28 : ClosedState 238 (0x80000000000000000000000040000, 0x800000000000000000000000053c0001c0700000000000000000000) :=
(br 93
(k 7 18 0xeb19a26c3b8d319e3945e88506a93229c448bd13633c7292a30c354658cf16636c728c32c41324f83892a1dc588c31ae2f46998212a35c4d8cd18a2cc304bd19e4886297e13a1bc6986593e1fc5e8c517e30c6b8db2a4558c7)
closed_18_27)

set_option maxHeartbeats 8000000 in
private theorem closed_18_29 : ClosedState 238 (0x80000000000000000000000040000, 0x800000000000000000000000053c0000c0700000000000000000000) :=
(br 92
(k 7 18 0x1961a63ac579b61aa688334d51964085386b1b62c4770679aa32c950d519624c5d85d8cb1b61b495162314990689964f8b30669aa5e8c30eb1a636c408c317a19636c2c8bd27c438b32a47286d8cf1a6394394c30d312e5e865952568bf0eb1ca25c328bb0591e4438d31861d6578ad0d12fcc1)
closed_18_28)

set_option maxHeartbeats 8000000 in
private theorem closed_18_30 : ClosedState 238 (0x80000000000000000000000040000, 0x800000000000000000000000053c000040700000000000000000000) :=
(br 91
(k 7 19 0xb31a606d81a6a9121aa4889909513235c264db1365e834c7592a10c4088b18623c638e53042f43f89119a31c6585792a18e4d8d5344558668cb0831325d8c70cd176448c31825886d8d30d32544289113a2cc7586699613a3d84d8eb2b432c6892e19a588758e530c6097215e3544888f02cc750ba6395a1f431cbd19a30423c608cd2c4c90d11121cc4089d0cd1f4418bd18632434c668bd2e46b8b1156394a70eb116394bf)
closed_18_29)

set_option maxHeartbeats 8000000 in
private theorem closed_18_31 : ClosedState 238 (0x80000000000000000000000040000, 0x8000000000000000000000000534000040700000000000000000000) :=
(br 111
(k 8 23 0x6d89b15629c6787716632c2e4790fa1722bc559121324e8448cb156274428b31a62f836c991123a8cd0c519a1d4ad06917625c558eb1aa16625c4c8eb1aa4e86a972172538ad19a548b70d50be1d4668cb1521d62645c9662ac2e4a716e4085b8cd0f22fc618bb0bb2a420c5d94e23c448ab2f419cc70871762bc17a618ad0fe36c6392e32c5482f46a96621c5793a26c36ca716e3943acc5156334b106596236c314ad13e29c5f8b718e056986588b714e5e8ab19e3348b)
closed_18_30)

set_option maxHeartbeats 8000000 in
private theorem closed_18_32 : ClosedState 238 (0x50000000000000000000000040000, 0x8000000000000000000000000780000000000000000000000000000) :=
(br 102
(k 5 13 0x10236c5885f91e29c3989d1aa0c32bcad14a284558d1)
(k 8 26 0x2f46f8db1ae2d425cbf1721722747d0bf1b64a8ab03b8752fc6b87b14e1be3e8d91564986d8b716a24c5591e17e2dc5e8db1b235c23c5c96a2ac8b0b7156254568b91b236cb30b916e43828c4d9721aa5a86f0f629c4f8ad16e2ac598db1fc2dc6a8730b722c1165b97a2fc5590212621c558db2342e46b84f8a71665f86f8d7304559121822e45e8b51321fc2f4ad17e2ac5b9860df24c468a70de21c618991362dc4f8a114a2ac6c95e0b31366189310e27c2b4890fa2546a86a96e16e30cbf0b729c35c5f95216e5092217223c5a8a51aa27c618b33440c124c439121e43048d0fa2045a89d14a2f46182e4750de23c2d8a52645686893e29c5b8ab2ec16e2b4970fe19c3786510e16e4f8a715e17c4487b17e13a518b11826282cc9f1522e44e88712229c618a318a294268991b223c23c4391a17e4a837cbf1722d4548991664584f9422acc9))

set_option maxHeartbeats 8000000 in
private theorem closed_18_33 : ClosedState 238 (0x40000000000000000000000040000, 0x800000000000000000000000079415c000114000000000000000000) :=
(br 72
(k 7 15 0x6d8a913627cbd0db30416a568db32c32cbf0b517e23c5889b182364598bd2dc0af2dc6d9963644989f1ae3e8538b308d15e2f45f9961b62746b95a1c62d44b8c12dcc30d71c61b66a86c8c317e2743e8792dc598c12e4558cf)
(k 8 22 0xd91962a46f89b33c5b86c8d714a2c45d89b18238c6d96a0db3649f0d724c1aa498c10cf1b66c8e30931664f9120cb1662ec8d1be33c3f8b51522dcad1560cf2c4498891662ac6c95e06d96635c71846996548548df16a6082fca92041965491218237ca30b725c0a2658d91b61fca50710d62244d8b309b2a46b8e32740524e8e314a304a706594a578529760b332c528d72b45598616614e304598df13a2ec4d8970db2046c85f8db28cc30448971766189b24c2246d95e15e5b86c93e1ae2bc408971b22c46d95a5e8548d70db12e2ac6188d20438c558c322438c4b8ab1ae568718b717e24c4f8c3136204bd0c30c32a43d8db14a22428cbd0cb234568b53645d87185d8cf30c3685b97e2ac5a9823e82b4d90792f437cb104b97a38c5287d15235c6089f1aa5f85e89f03a9b25f9361c62a46d8d70fa4e8354d92d45d86a8d70fa2d43082c9822ec599261ae2d45b8bd1663646d95e2acb9))

set_option maxHeartbeats 8000000 in
private theorem closed_18_34 : ClosedState 238 (0x40000000000000000000000040000, 0x800000000000000000000000079415c000110000000000000000000) :=
(br 74
(k 6 16 0xd91aa1263544d97e0b715a718db1622fc6c95e08d32c4d8a30a627432caf16e1c66f8658a51221bcad30c1b2618db1aa5c8718b711e204438510c333c588d91723044f8db2d45586f8b70cf2d43e8569862acbb)
closed_18_33)

set_option maxHeartbeats 8000000 in
private theorem closed_18_35 : ClosedState 238 (0x40000000000000000000000040000, 0x800000000000000000000000079415c000100000000000000000000) :=
(br 76
(k 7 19 0x608a31662743f9ae16a4f8659262342d46a8bb1be234418b113e36cad12a0b51942f43284f12e1a87d12a17a25c5286b11227425ce30fe29c4883a17a37cc10a714c37cbb07f2b4c316e0db12e2f4c317626c36ca716224c4f8b71aa364af0519ae1ae568af1be35435c6197630435c608db2d4b9)
closed_18_34)

set_option maxHeartbeats 8000000 in
private theorem closed_18_36 : ClosedState 238 (0x40000000000000000000000040000, 0x8000000000000000000000000794158000100000000000000000000) :=
(br 98
(k 6 19 0x8915a28cc313e0e330ca904b9865e88f0bd264588cf1361862dc6088f1762645894e1822642789b1621c65e8ad19e468618a917a27c4d8c116233c9109b36c0f25e8d92e433c588b91b2578ab)
closed_18_35)

set_option maxHeartbeats 8000000 in
private theorem closed_18_37 : ClosedState 238 (0x40000000000000000000000040000, 0x8000000000000000000000000794150000100000000000000000000) :=
(br 99
(k 6 15 0xd516224cd718a264234679861824f815a718990fe35c518b11b6419721865e8950c10c623c5d8cb1aa2c4bf0c30c3234588cf17e598ab)
closed_18_36)

set_option maxHeartbeats 8000000 in
private theorem closed_18_38 : ClosedState 238 (0x40000000000000000000000040000, 0x8000000000000000000000000794140000100000000000000000000) :=
(br 100
(k 8 23 0x14a2fccf1c609732cc50bb14a304718bf0bf1c42186f8ca1d4c30cb1822fc478cf2442fc5389d0c32445d87b0b518633c931f46a85d8c119e17e5483e8f623c468b10cb2d46a92a0e324c9f0678a52d42ec7d12e2c45f86598627cb30c318a234538911621ac4188f0f624c5989f1b2354af06f95e5c83047d1462bc6f8a509f1945c97a0a914e24ccb1be294478529461c63d86f88715e2cc719721c64f8658b309e17c4792a458618df0f62545c89f0ce3542cc6595e364991561863046a8ab19e2e42e4618a7264c7)
closed_18_37)

set_option maxHeartbeats 8000000 in
private theorem closed_18_39 : ClosedState 238 (0x40000000000000000000000040000, 0x8000000000000000000000000790140000100000000000000000000) :=
(br 110
(k 7 17 0x6f99e38c6d8c50931b6548b51ae29c28cbd0df18a2444d8d92e45585e8d91662d4ad08b0de1f44d8a517a38c538ab2fc2f46c8b518a29c4d89315637cc10af1565b85e89f0608c64c8c90e22cc578518b32dc36cad19e2acc7)
closed_18_38)

set_option maxHeartbeats 8000000 in
private theorem closed_18_40 : ClosedState 238 (0x40000000000000000000000040000, 0x8000000000000000000000000790140000000000000000000000000) :=
(br 80
(k 8 25 0x36c0db27cd51be5c8a706f94a38c538b91ae24c4d8dd19e5d815a6a8cf3644887b17629c468991be374b704e8dd2dc568df16238c6798a1ae38c438d50c225c3e893172374374b719e1c66286e94e2b45a8df30433c568831262dc538dd11a35ca91560ad1ae5a8af1121e46087313219e5d84893a38c6f8568df1822ec5a8cf2945599606f26c3e8990cf314548ad1c61c6608df0ee29c264609ae354658ab28c38c24c5d9361cc568b70db1964887198a1b66e8df0df1ae374498e32e42ec6e8b927c2e47189f182374a52f432c498b910627c6a82f4489824d8cf1ba13632c5c9461965b8b10b71ba35c528b92ec5598e18e2e42e46c9ba38c2e46e8fa1be4e8cf0cf3145e86e88710622c6c95e1762bc638cf1ba20c4c88b27c33c659522acc9)
closed_18_39)

set_option maxHeartbeats 8000000 in
private theorem closed_18_41 : ClosedState 238 (0x28000000000000000000000040000, 0x80000000000000000000000005c0000000000000000000000000000) :=
(br 84
(k 5 11 0x1aa2f45287d1d62c4598470b917a2c4568d7274558bb)
(k 8 25 0x578d91aa2fc146758d70930de294af17e5e82f4d10e21f46c8a511221c4a8a11a632c851ba1961ec4a8d51a212a4f8dd09f1064397217a17a28cd11b226c4e8eb2dc2f4498a31a62fc284519123744d8b712e33c7f0eb15e2844c8a51362e4638d517e5a82fc931b22dc678d51723743545c93e5984a88d14e1dc3d8bd0538bf1a234c5c88d2bc871b22145982fc951662f44291617a3446993215e34c3d88b27434c5f94a1a24b85e8d11a6519620b51a2174cf132284518c710e34c6b8d90d92dc658a50b51b23acb11660d32c44a8b718e354b920418e2645f8d32e43788917a2dc264508d32c45a8dd2ec17220c57916374758b50870dd25cb10b12045d83a8d717650821c318e62643a86519e4a89b0bd32cc30af0d116e2ec4197a0932f499166364102268712846e8638a11663649f0b90e620c4589b1ae4e8a30b917e5285f8b917a3acb119e568ab))

set_option maxHeartbeats 8000000 in
private theorem closed_18_42 : ClosedState 238 (0x20000000000000000000000040000, 0x80000000000000000000000005cc200070210000000000000000000) :=
(br 74
(k 6 16 0x508cf14e32c5c8750a7294568e10a53ac6c8758911c226c6a8d916e5e833ceb1963644f98a17a33cc305b9aa13a628c31422f453976091176658bd1162bc2bcdb12630cbf)
(k 8 24 0x6282e4cb2942e47b1b61920dc6886d1421bc6295a0c913e6888d136314489ae2a4708274568c71c2314b710632c15a5b8c712632cc90c93442bca51567583142d8871223444d8a918e5b8cb1aa2346d8628c72945085b94e2ac27c638648eb26c31ca50de2acad1c26c82bcd519233c36c4b8cb1a22e48d06d8c93546396e11a3a8528db274628418c90cf2143786d06d2846c8a918a3acad05c88712e578cb136324618b70fa2746792219e709821262e4608c706c8c11b62e46b87f1222dc578e12b46791a29c3644985b9822bc5c93a1d62b43f86f1ae5282dc6b9b230c348e10fe628ab2fc324548910c92dc2dc628ad17e22c688e1364498688c517e7582bceb116364a50c51aa3245b8a532c558c30af1c230c384b7304bd0468b93046c86f0c11b221c2798a1fc758cb12227c3043f8eb1aa30c5797a0d73ac6c8db1825684f89d19236c5397e2ac2fc648b91c230c6b8a731cbb))

set_option maxHeartbeats 8000000 in
private theorem closed_18_43 : ClosedState 238 (0x20000000000000000000000040000, 0x80000000000000000000000005cc200070200000000000000000000) :=
(br 76
(k 6 20 0x1a25b8cb18e1b2274548c314a6286398212629c658c712a1d65297e1c23143d87f1723446d8731363546b8931161bc4f822ccb1b22845d8db31c35ca92b45585f8c7186254658930de304304a11723acbd)
closed_18_42)

set_option maxHeartbeats 8000000 in
private theorem closed_18_44 : ClosedState 238 (0x20000000000000000000000040000, 0x80000000000000000000000005cc000070200000000000000000000) :=
(br 105
(k 6 17 0x324d51323446286c8d726c4f8678a7284578324c7132354448b909f1d44884f97e384a50931723145f8c913e2dc9504c8eb11a384b71aa324608cf142254628a5196428608991aa1423548d0cb2944a8d7172548ab)
closed_18_43)

set_option maxHeartbeats 8000000 in
private theorem closed_18_45 : ClosedState 238 (0x20000000000000000000000040000, 0x80000000000000000000000005cc000030200000000000000000000) :=
(br 90
(k 7 23 0x15a6089905e8630d62843a8d918e608d51723845695e05e9921ac9b0d31a23245e92a0c61ac5e93a0c6568991c25b8324c71fc2bc4687d1722846a8e129c6d829cc915a1d44a8d50b7106758c31b667834c6496e2e4618d50fe22c324a71b615a678a51d6548ab0d91a61fc639760679822b49315e2f4618b70a71266c8a517636cbf0b717e304698bb18e26c3047091612a2dc990cf2843f8a91562e4c5)
closed_18_44)

set_option maxHeartbeats 8000000 in
private theorem closed_18_46 : ClosedState 238 (0x20000000000000000000000040000, 0x80000000000000000000000005cc000010200000000000000000000) :=
(br 89
(k 7 19 0x6c9aa0bd2bc638bf3043645d85f0fe35c6385d8b52646d89f2b416a5f8bb10e1543387f17a2146a86c93e3acc506c9aa17e628eb25c304578d90e11a62345285b35427cb90d51c22fc9718636c950b91222545e8c11b631c5696e18e2dc4a99e2ac2346287d1222dc568cf1b635ca9)
closed_18_45)

set_option maxHeartbeats 8000000 in
private theorem closed_18_47 : ClosedState 238 (0x20000000000000000000000040000, 0x80000000000000000000000005cc000000200000000000000000000) :=
(br 88
(k 7 23 0x578b71864a8d11a63242d85b9ae24c32c488d72941b234cb71a220c9d14236c1d65f8d719e5684a86c8e12dc648891a20fa234850ea19c6d8698eb186678364b71b633c7b08e284b50d9192224758530c22e45089518634c214b52ec35c5b87516622c2e47712a0b72fcb510a29c990eb1b23445389914a35c970bf16e35cc50d91ae2bc608771762846297a2ac13a428cb1b225c528c517a35ca9)
closed_18_46)

set_option maxHeartbeats 8000000 in
private theorem closed_18_48 : ClosedState 238 (0x20000000000000000000000040000, 0x80000000000000000000000005cc000000000000000000000000000) :=
(br 81
(k 8 21 0x19e31c528d90cf1522c4508991363846b86c96e6285b8a91a23f83e85b1c22cc4d8a50fe5a8ab095324192638b114a35c758db156384378b50fe5686c89919631c388d70b712a31c698cf314314c90699822d46494a2acbf0951a233c264598d131435c7095212a5b8568eb17e2dcc91564f84d8911c22943b8b70e11823244d8b50b50d716c588c92dc508a71a236cd915634c9d0629d62fc45810ceb1f4254670ea2d44c89113630426ca10ee192638b70b5142548ab1625e8d5)
closed_18_47)

set_option maxHeartbeats 8000000 in
private theorem closed_18_49 : ClosedState 238 (0x20000000000000000000000040000, 0x80000000000000000000000005c8000000000000000000000000000) :=
(br 110
(k 6 20 0x2446294a0a327c3d88510e6c87f1b633c70832c5f9a6364af16e0bf34cb90689b25683f8c517e2bcb305189117e2bc1e89534c6c96a2ac13e698d91561fca905a9b2538c3)
closed_18_48)

set_option maxHeartbeats 8000000 in
private theorem closed_18_50 : ClosedState 238 (0x10000000000000000000000040000, 0x80000000000000000000000005e4907018011000000000000000000) :=
(br 90
(k 5 9 0x1be364668d50d51d62fcad1b60c91aa34ca71b62ecb70669be34c5b8ad1b6508ab)
(k 8 23 0x1447b146538950da3ac2a44088f14627c6a97e07513e6c8eb13a2fc33ca91b61be34c4685d14625ca119259824c678db1925989719a29ca50db1aa25c4a8508a719219c548eb0f61d44b89b1663545f92607594e2fccb1f41a6294369961b26a8a727cbd0cb0658a313a3ac771d437c950df21c32c5992e1b26681162a46781a658cd1a623c5f9aa26c33c658eb1be34c649420cf34c338699aa5284f8bf1be36cbd2b455813a34ccd17e1fc1ec892b42fca90df29c34cd506f95a354bd15632c8505e8bf37c6589706599e4285f94e1a6274548bd2b4559760df2fc2b45f8bd0c64b8a512626c518b30d91be2fcd506599e28c5e8d51b650828cdf1b23ac6d94e19e2fc3c89313a5d8ab2e4112184368791b6334cb0a915a334318cb1924286f8d31665e82b4d31d64786586317a334970cf1d61d637c6d95a3545c842992508758cd26c37c648a71aa2a45e93e1aa518698971d626c3c9762acb7))

set_option maxHeartbeats 8000000 in
private theorem closed_18_51 : ClosedState 238 (0x10000000000000000000000040000, 0x80000000000000000000000005e4907018010000000000000000000) :=
(br 72
(k 6 11 0x27c4b97a19a5f8659660eb3546696e16e2cc4b8bf2b43244e8b315a1fc6696a1b234c4f8a736c2b43a8b50fa29c4286996e5d8cf)
closed_18_50)

set_option maxHeartbeats 8000000 in
private theorem closed_18_52 : ClosedState 238 (0x10000000000000000000000040000, 0x80000000000000000000000005e4906018010000000000000000000) :=
(br 96
(k 7 21 0x32ccf10a2243a8b317a27c388931dc2fc5485f9664a82fc598eb24c3b8d917a274d50cf1262fc3d88f1362b4598631aa4b85e8bb2dc364a303b15a28c698750c62f42b49f13a3643e87b1aa528678d91662ec4e8a516e5c85b8bf2d4558df)
closed_18_51)

set_option maxHeartbeats 8000000 in
private theorem closed_18_53 : ClosedState 238 (0x10000000000000000000000040000, 0x80000000000000000000000005e4904018010000000000000000000) :=
(br 97
(k 6 19 0x13a668bf1a60cb334d51d61dca706a94e508b916e36c568b518209517e6a8b715a33cb30cf16a334bb15619a2fc598d90d517e4d8bb0bb1b2538ad1722acbd)
closed_18_52)

set_option maxHeartbeats 8000000 in
private theorem closed_18_54 : ClosedState 238 (0x10000000000000000000000040000, 0x80000000000000000000000005e4904008010000000000000000000) :=
(br 88
(k 7 21 0x6786788f1d66a85719a2b433c7589311e34c2b92a09b33c5f8bb1c42b47f1be0df254549b61be334618ad21c1824296e19e24c6c8bd1aa2dcb915618636c6a96a10a3544a86f8ae2e45b8931861aa5a8d91563aca10b51122dc478cd18633c6c8bd1b61b25c8678db186364a1156538698b31723042e4b71aa518428d9172254498479422d41b66f94e354a5)
closed_18_53)

set_option maxHeartbeats 8000000 in
private theorem closed_18_55 : ClosedState 238 (0x10000000000000000000000040000, 0x80000000000000000000000005e4904008000000000000000000000) :=
(br 76
(k 6 15 0x2a46f8872542fc9f0892ec588b505d9b232c5f8b12b437c538cb2841aa2c49530c2c46089b13e29c4b88b2dc37cdb15617e3545b89d14e36cb9)
closed_18_54)

set_option maxHeartbeats 8000000 in
private theorem closed_18_56 : ClosedState 238 (0x10000000000000000000000040000, 0x80000000000000000000000005e4104008000000000000000000000) :=
(br 107
(k 6 16 0xbb19e274518608d31be18c4595a3542fc5b93e15a4686c8bb2d41b228c539025c8458ad0ee508568a71461ec4d89f1420f65a94a36c588ab)
closed_18_55)

set_option maxHeartbeats 8000000 in
private theorem closed_18_57 : ClosedState 238 (0x10000000000000000000000040000, 0x80000000000000000000000005e4100008000000000000000000000) :=
(br 98
(k 7 19 0xa716619e21c498b91927582e4d91d62cc5b8d528c2dc6798226432c758d92b415a2ccd91922dc6793e16e27c408791665f81fc5f8a712432cb7032c8d192248b727c4d8b92ec3543645d93e1ec448ad0fe1b22f94a182274678930cb29424cbb14e364cd0d50cf2b45289b0d929c1467596e32c4f9421b630c5d8eb0eb2dc27ca119a5a833ceb16e35c668db2c43544f8cb17e2dcbd)
closed_18_56)

set_option maxHeartbeats 8000000 in
private theorem closed_18_58 : ClosedState 238 (0x10000000000000000000000040000, 0x80000000000000000000000005e4000008000000000000000000000) :=
(br 104
(k 6 17 0x15a6f8d316a2944d832cdf2e437cb11661be34ca10bf1622546487313627c528b91b65e8c30df1a65d86985e93e33c428d714a09337c9b05e9be34c5287f1924a82ecdf26435ca10d5152589122ac628cd)
closed_18_57)

set_option maxHeartbeats 8000000 in
private theorem closed_18_59 : ClosedState 238 (0x10000000000000000000000040000, 0x80000000000000000000000005e4000000000000000000000000000) :=
(br 87
(k 8 25 0x9d1220d734c33c4288910e22c6b8d137c4d95a3ac1762cc4e9be3ac6b9721be2b45c97a08537cb10c3126126598b117e2e46f8d73046c81665f8ad1626086f17232c6b8bb1b2628758c11ae2646d8d316222c6f86997a5b81a6568cf2cc688c50c52c46b86b972364a10698d70de36cad1a224c4c8bb0ad3045b8c50c115a5e8d927c344588bd1ae17c498c518615a608b70df2e46c8db2d42044d8db0d230c498569322f45886d9422d4628d91a2668ab0890db2643d88f13a3446b8931a60cb37c6993e0cf37c699663ac37c6d97a3145a8c11b22ac314689625285c88b12630c408bb17e314668d917a2d4a7)
closed_18_58)

set_option maxHeartbeats 8000000 in
private theorem closed_18_60 : ClosedState 238 (0x8000000000000000000000040000, 0x80000000000000000000000005f4242507000000000000000000000) :=
(br 91
(k 6 14 0x629420eb314429921f436cb10518d93146892e2344a8518951b236c8309d0fa22c3f883176344d705f0da2c45d8db1d65382c4d918a3ac4a8d12fc3acb3)
(k 8 24 0x6893a22c0813146b87b13e3acc9224324a10a132c468950408cf136344c936c1aa688db11a4c87589b14615e28c6b8689964086a93e264318a10ee2546d96a31c0cf36c689920519a2254cf1b65a85a98e19236cd50db2844c86d8cb27c344d729c35cd90db18a3247f0539921426d89d19e32c4a8a30508ce6c80748b10231c3d8cf13636c6a86489b25c7586d8c92843ac508d92bcc5294354324469a21cc344931b228c2d4538eb26436cc508b1f44a8224db1963aca52fc11e192538a11966d8448d525431c5f98a22c12a36c891aa31c31c6a88711a459a205f912688409923ac6a8a726c6c81b4d118a2946d8971d631c6a9461a23ac5f88b18e364990659b62546c8649a22643446d9464e9621aa36c1b66a8c527c6786b9b21aa589660a1102294639921aa538b317e192678db0cb1b6354b10d519e2944a8c50811b6588688a118a1bc41837962294658cf1ae428eb2bcbb))

set_option maxHeartbeats 8000000 in
private theorem closed_18_61 : ClosedState 238 (0x8000000000000000000000040000, 0x80000000000000000000000005f4242407000000000000000000000) :=
(br 92
(k 7 20 0x9f0d122c3d8890da284638cf32427c6494e2cc324810538c7106648b32ec4a8628c91a229c338eb1762542f8772c43146c8d116620c3b8a713e25c758c712a2d4a301584518e3ac41889324990cb0fe28c22c9d14e2ec2f877166364a50579762c44b8950bb27c649aa1961fc2b8531762543987b14a3544c8a316e1acbf)
closed_18_60)

set_option maxHeartbeats 8000000 in
private theorem closed_18_62 : ClosedState 238 (0x8000000000000000000000040000, 0x80000000000000000000000005f4242007000000000000000000000) :=
(br 94
(k 7 16 0x6486c8a517e32cc50931461cc6b9a20eb0da6886f2643445a8cb166448418d117e0fe20ccb16607b0b23ac6312e519720658d109c629722bc2b86f0ea2d4b102f8751623445f9d622432c628eb0be354678af1a25c8758b926433cd903a9d63646594a4a8758234629966b8a30d13245886a8c92e4a104e97235c508648d729c5789516a2fcb709911a354348b719e2c4688688eb2bcbb)
closed_18_61)

set_option maxHeartbeats 8000000 in
private theorem closed_18_63 : ClosedState 238 (0x8000000000000000000000040000, 0x80000000000000000000000005f4240007000000000000000000000) :=
(br 97
(k 7 21 0x1bc418598fa31c428b517e3ac658db0851962d46d88a0db1162c8c7106114518508eb16a4e8d70d53246b05984b0c22d4758833142c45088d16a3accb1aa4086487717e1ac598830c728c2cc9d2e43147f0c513a2cc5a8d51b25786b8d5106324428b51362042cc5a98a32c7586295e4986a8bf13232c20cb916a31c9505f0d635c658c71aa12e2544e8a317e5c8930c509d35c5a8c71aa2e41e875284bd0591b219c4d8b30ea678628d51b62bcbb)
closed_18_62)

set_option maxHeartbeats 8000000 in
private theorem closed_18_64 : ClosedState 238 (0x8000000000000000000000040000, 0x80000000000000000000000005f4240003000000000000000000000) :=
(br 86
(k 8 24 0x1041d45b8870da27c6d8c720c33c368eb1f41d45b8930b227c6892e6487706399230c378d135c10625c3acaf10a648678eb34415e649b62282bccf11231c758d71a246820cc918635c3449d0d7314990db19e5d82bcc92e422c3f8a30ee24c4a8bb1725f8b30518b718e26cc9142314688b31726c82bc428c7142648771663645f8bb172528358b916e33c6c8d716605b8d65c9a217233cc30d11d6508758d12ecbd0b30ee3645e8951a21a24d89d0bd2ecb1)
closed_18_63)

set_option maxHeartbeats 8000000 in
private theorem closed_18_65 : ClosedState 238 (0x8000000000000000000000040000, 0x80000000000000000000000005f4240001000000000000000000000) :=
(br 85
(k 0 0 0x0)
closed_18_64)

set_option maxHeartbeats 8000000 in
private theorem closed_18_66 : ClosedState 238 (0x8000000000000000000000040000, 0x80000000000000000000000005f4240000000000000000000000000) :=
(br 84
(k 7 21 0xb916e19e7583acc530c558b10c31262acbd0b113e6a85e8a517e24cc90d1192658d70eb0cb11a104328d5056196508d132459832cdb18a5f8648bf2f42fc6589519e618ab09b16630c678d12b42b44f8a519e5c8648bf15636c5e96e1a2354558a517a3acb11ae4e8bb)
closed_18_65)

set_option maxHeartbeats 8000000 in
private theorem closed_18_67 : ClosedState 238 (0x8000000000000000000000040000, 0x80000000000000000000000005f0240000000000000000000000000) :=
(br 110
(k 8 20 0x27c648c71460cb16a4f8c3274458cf1b2344468d702bc5093628cc91863acb709919e5986c8970be1dc618658fe196598b51aa3141142f8d5254b10b11b2166628990fe3ac5a8d519233ca506a91630c628c71b23ac5983449d1123643f91a0d620c9919e16633ca52e41b2344c90be1dc758758a1234498d71862cc364b114a568ab0b714635c678c90d91263444d8cf274559521b232c3ac6593e35c4989915e12a2a46c8990fa2dc4b9620d932c7594a2aca7)
closed_18_66)

set_option maxHeartbeats 8000000 in
private theorem closed_18_68 : ClosedState 238 (0x8000000000000000000000040000, 0x80000000000000000000000005f0200000000000000000000000000) :=
(br 102
(k 0 0 0x0)
closed_18_67)

set_option maxHeartbeats 8000000 in
private theorem closed_18_69 : ClosedState 238 (0x200000000000000000000000040000, 0x80000000000000000000000005f80a051018e00c000000000000000) :=
(br 61
(k 6 12 0x518ad214578a70dd0ee548d50d51ba6c8648d51ba5d8ab0354b71566c98a1aa35c4189914e2fc6d8ab1762d4c7)
(k 8 23 0x5b9b2344264489860bf364689120ad1925f86890230c4c9b62ac1aa6c9761aa2ec6d85b99a2acb30328d52dc4489b15a2acd70d91ae1ae6d8ab29c17e428d91aa2cc5d8d706d88a5394a0b31b63448534c3445a8d519a304a30618891b62f85f8d50bf1b634c8709a228d71563485686d94e2ac5986c9ae0d1214d3234166428d91b635c559060568991362acd918234c6897e16617c4d8d30de6a8324b71a62ec6a8ab15a6b86a94a14a538f21aa334378b71561862446b8a7146344648831566c98a0d11922944c8d32b45f8b31ae1a2324450d13043046490e1a2448528b30de21c418bb1ae628314490ea264448db1642fc6b8db29c3146d96e2ac6c95e0c9344628688c52945b82bcc52344c8c30d10de2fc619122ec354a70af36c558b531c18e36c5690a1322244e95e364628428d915e4182a4851b24684c88317e5986c9460db17e428af18a3645994a2acdd))

set_option maxHeartbeats 8000000 in
private theorem closed_18_70 : ClosedState 238 (0x200000000000000000000000040000, 0x80000000000000000000000005f80a051018e008000000000000000) :=
(br 62
(k 5 13 0x6c8bf1ae568a30db3045a8a705795a6386d9a61466e86b8b318a3745a8a314e668ab)
closed_18_69)

set_option maxHeartbeats 8000000 in
private theorem closed_18_71 : ClosedState 238 (0x200000000000000000000000040000, 0x80000000000000000000000005f80a011018e008000000000000000) :=
(br 94
(k 5 12 0x2b43543787b17e1d46c8dd2bc28c608d519a538698c91ba20c598a33141b6354ad1ba2fc4c8a7176638ab)
closed_18_70)

set_option maxHeartbeats 8000000 in
private theorem closed_18_72 : ClosedState 238 (0x200000000000000000000000040000, 0x80000000000000000000000005f80a011018e000000000000000000) :=
(br 63
(k 5 14 0x3144c8c31ba174438db1a218a344831662fcaf06e95e31c3d8ab18a13c6d8a30a329c36cbf19a5e8c9)
closed_18_71)

set_option maxHeartbeats 8000000 in
private theorem closed_18_73 : ClosedState 238 (0x200000000000000000000000040000, 0x80000000000000000000000005f80a001018e000000000000000000) :=
(br 92
(k 6 21 0x1b6344af0fa2246c89d1521fc668dd1ae136374628c71925b8bb05795a3742b4bd19a2ec6b93215a61835cad2945a86286e8bd364668d128c558528dd18a2a4c1)
closed_18_72)

set_option maxHeartbeats 8000000 in
private theorem closed_18_74 : ClosedState 238 (0x200000000000000000000000040000, 0x80000000000000000000000005f80a001018c000000000000000000) :=
(br 73
(k 6 20 0x6b86f1521aa448770d52cc308568fa0a91666a8c530c5a8cd14619a314c11720cd30c6b94e0a718a618af1b26e8324598bb1ae6a98e18e3146b9a60ad3543d8c118a29c518c919a5e8ab)
closed_18_73)

set_option maxHeartbeats 8000000 in
private theorem closed_18_75 : ClosedState 238 (0x200000000000000000000000040000, 0x80000000000000000000000005f80a0010188000000000000000000) :=
(br 74
(k 7 20 0xa717a33421cb306a8831663646d8992f4264539822344495e0d109624c238a911a6a8570c61ec6e97605f354608cd146628c905295e214408cd19215a34cbd2fc20cb90688d30f62ecad31c2fc688c91b65a8ab06290a2bcb7)
closed_18_74)

set_option maxHeartbeats 8000000 in
private theorem closed_18_76 : ClosedState 238 (0x200000000000000000000000040000, 0x80000000000000000000000005f80a0010180000000000000000000) :=
(br 75
(k 6 18 0x18624c599ba1862546e9aa1ba5b82ccaf08d12a29cd90b2374418930dd294c50d51ba1ba1d46c95e2cc518bf1525e8ab0b713228c4d8ab16636cc90c935c6382f4d92e4688cd)
closed_18_75)

set_option maxHeartbeats 8000000 in
private theorem closed_18_77 : ClosedState 238 (0x200000000000000000000000040000, 0x80000000000000000000000005f80a0000180000000000000000000) :=
(br 88
(k 7 17 0x638d515e35c2cc3f88f15e49834c6b8c71262498a09a1fc4788d0fa2fc6d94e12e29c6397a18a618578d7274314618db17a6686b8b31aa518619b21463044a8a518a3346184c8c12cc4386093a354dd0c71b635cb50d718e264618c51ba2bcb9)
closed_18_76)

set_option maxHeartbeats 8000000 in
private theorem closed_18_78 : ClosedState 238 (0x200000000000000000000000040000, 0x80000000000000000000000005f8080000180000000000000000000) :=
(br 101
(k 7 23 0x479b229c5a8a91ae234364538ea1862dc991ba15a2444c90e16221c6b8bb2cc3e8264d91522cc3e8d71ba448599461622fc478a717635c5a98e19a4b8374b10f21d45a8a31ae2b4668bb0fa4986a87d1323645f8ad1521bc668b718e1ba5a85a8cd18e4992a1622cc448bb12a24cc90d30d918e5b88314625c648c32e431c668b316a1bc5f89714e274548b92f42fc538a917a35cc1)
closed_18_77)

set_option maxHeartbeats 8000000 in
private theorem closed_18_79 : ClosedState 238 (0x200000000000000000000000040000, 0x80000000000000000000000005f8000000180000000000000000000) :=
(br 103
(k 7 20 0x1b6254628cd12630c5c8a51ae2acc10cd0f6304358d316a204468db1363145789512e31c5d8ab2dc24c4087d08e1fc6989b16a36c29cbd12a30c6884497e2dc254d91565184e8b917a20c498970750921c4950b11e45d84a8b92dc5785e94635ccb)
closed_18_78)

set_option maxHeartbeats 8000000 in
private theorem closed_18_80 : ClosedState 238 (0x200000000000000000000000040000, 0x80000000000000000000000005f8000000100000000000000000000) :=
(br 79
(k 8 25 0xc71ae01981a5b89512626c648613541ae5b9b209d2b4cd0d52ec32c3e86119a20c4d97233c3546b8cf18e1b25c94e0648bb32c7d0de1aa5397a16e33c6d89b04e9b25386f0cb2f4bf0bd0d529c4d8371962342dc5691e21cdd0d51522e46489317a31c6d8cf19a5a836c6e88d19a569a20c932c6a8b70e22fc6c8dd16a344b30678d11b6428930d72bc234b915a32c29c678a91aa5e8c90b719236cb53041a25e88f10e3046d8cf17e29c2fc950cb2bc5b8b31ae324d305e9a63445a8698ea1a23e8d70cb1a2678db16e17a5c8d91aa518ab)
closed_18_79)

set_option maxHeartbeats 8000000 in
private theorem closed_18 : ClosedState 238 (0x40000, 0x8000000000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
closed_18_0
(br 112
(k 7 22 0x9d0fa29c628c31422544c8a51a22d43699a17625c5c84b8bb14a2444a856916658990bb23c2ec9f16a24c2e4a314e26c589b20b70da32453893186668d918a32c5897a16e2b43b87519625c628a31d21d22dc6496616e54826cbb19e52826c4b8bb00e2f4e916e578648af2642bcb90e92d4c10910f22b4588a3374558d7)
(br 111
(k 8 25 0x6286a8cd1a624c6b86197632c6294218a354598a318e2bc9917e20c29430c6d8bf354628d719631c698f217e6c8618c70f63342843d8d5096438629461b64b8618d526cb105f9861ec6d8718db1963c8931461f4418b3132364528d71a64e82844d96231c578d718a334b703e88718a588a31662644f8cd16a13e31c7909f2bc22c508c51665284386b07e1942b8b314630c9d2e43146989b0e21f45d85d8f62dc314970bb27c5c9921c61a630c719421dc0d3294a11c6498d90e328c6487193e1b6324970c31922d45b89912a15c698b11c636c9d172568508c91b22e45b8528c716a2e4578b7254568cd0cd1a625cb12f45586488f14a36c38ca11721862345c8db2745d9520a32e4508d519a3246989b12627c6d8b70a12f45d8ab16a538e9)
(br 83
(k 8 24 0x16e28c6889b0da25c6a99a17626c5889717e2e4739b234c3646988f2d439c748af18a1f43b8b912e1326687390e3543345c93628c0a11b42b34c39cb10d31aa5a9821822dc6287497228c3d8bf1363546b8db1ce6786c8e716e3546b8c51a26e8324679822645b8b104b863116214c117e3e86093627c578d51b63445c8dd38c38c678dd30c558738518c33346e8d90c10f23744e96e36c628ab2f43547488516a3045888f060946364749321d23e8d30b12546186099e38c5d8ab0c32f4c7)
(br 87
(k 8 28 0x5a8b31921f46686197611e32c7b14a0d5176668d30cd1a65986d14a15c658668d32d4a106196a3243e8b3176488368d518e2549b1b236c364668c9344354e70d91a66e8374e912a32c6d8d11b24f86a9c61c62ec7488f132274508d91ba5b8478cb0ee2841a2508cd0f631c7390632436cb30db2d41ec6889f26c6e8142428b518e2b9d2364c106d99a234438a51aa38c4989f04f98235473966176658bf0cb1b6354499d2374688d925c3446d83049f1262544c99a19c6586098e19a32ca113a36438c648d1196364972e4136668d10f2374638e316a1d24a89913a2cc618b91b63646997a1a626c488e71422ec5a8d118e294658b935c558608810c12cc6583a4b314a1ec658d7234334b90cb25c1a6468c9284374b71a22f43a4bf1aa2acc5)
(br 107
(k 7 20 0x638cd1a60d32ec6e9320ce34c4c8dd2c431c790698d1176568e914218e4d8b719a48834c8111e1d22c4c71ba4286692e2ac648598911d23145593e0ce334b90d3274172638cd1ce36c4c8ad18a2dc4f8ab28c31c668d31565a8cf)
(br 80
(k 8 26 0xc133c2a45d8853243043287710a6986089d1523244391a3746a821c208651d233cc90c134c6a9661a61dc9505d86f0ee2ccc11aa24ce30609a62ece702ccc134c4d9b615a39c718db182354990db0c10ee214408991d21ec348e72ec4a8698d91aa598dd2940d314a56976588568e91ba26c71881162294608d51b65a86c8971623245a8e71c626c6d9720ad0922443f8990cf0fe599a638cbd05a86794a13c3b88734cc30608ad34c5d8cf13a19e294b512e2546a8db17230ccb0368771ce6089d1b61cc36c791321ce598e90c12a46e8bd19630cb70659a6324428e717618233c4b8c92442eca916e3545c98a2ac304648a51ba39c718ab19630cd10bd1ce10e2cc3f9a63246d84a8e723c4c86488f1ce264850d305e2cca5162354688c316a314cd)
closed_18_11)))))))
(br 116
(br 112
(k 7 21 0x5d89314a23c2fcbd16a1dc4a87b1aa28c558314af2dc6e86d1a238ccd0e70bd24c458b30e71dc4e8950e715a2f44a92e1ce518a50932d42bc2fc8d15a2245e8791361945a8a527c5c8dd1566085a8a516e1ec6a86a91636cd309711626c518e31b634c5a8d514e2e4558dd0cd2dca9)
(br 110
(k 8 25 0xd90658bd22c34891192468bf05e8b112e6c8eb1aa324598cf30c192468759862fc7d0619d60b133ce51923f8758b31962946c8c317e35c990d913e2cc6d8e517e6285787b0d620c3b8b314228c648d90fa33ccd0d91262844f8cf1162742fc8d08d0fe30cb30d91d66290a0cf2bc518c31623249b04a87f17a658e51d627c13e628e52cc6d96a1162d46289b1d633cb906c88b0c61d42b9862cc6d88d1ca2fc2c49b18a16628c579262745a8b93043ac668e51b61ca4689f0eb26c6b8d90d52d45c95a2ac19e5e87590a24c508b51b2354558d72a4364618a31161ca3ac5491e0c33ac7287f0f622ca51ae2843ac6d96a17e2d49f19e1b23acb91821b64d8ab29c2c4728c513223c5f8c91460cf2bc9b0af17a4b8458eb17e2244b8711363149f14e35c3aca105e9ca334759522acb7)
(br 87
closed_18_17
(br 83
(k 8 23 0x18625c758950c30ee6a8549a617e5e86a88917a3948f06a89b2f4698c717e1aa729760c53ac658d30bd224d10bd0e532c458d90bd1b25d8698d517e32c4598a1aa6d94a18e11e2f4d505d87f1a22686f0fa3aca51b65a8448eb0759963645e96a11e4a96e18a31c3946397e2f47583d8c71d65a8db0eb17a264418db3549f0d117a1d6528c71b66b85a8e50b52945e87b0b717a344d70a517a618619aa508ab06a8b5142728c717e35c689c61b231c6b8d50d51ae3ac3c93e2fc5e8698eb17e528508d918e5d9721a62ec368d917a344628d70bd3ac1ca498852fc34c458eb0f21c4368c517a2ec7287297e31c9f156608618c51462d4398d51ae2ac6d86198e2dc71830ce518e468b93241a22345f8c33ac6382689b17a4a8d51a618e2f48f0c111627c4488d1a2354a50c73243accb0d32dccf06198234c3f85e92a21434ca50be17a3e88f17e24c6a85d8cb1aa4f89b17233c1f4c9156314e7)
(br 80
(k 8 25 0xb917a6b87599e2b45986c8eb19e618569a639c16667976324718388b912a10c2f8e31b239c33ca31d636c5d893166324699820951c630c6a99e1aa738d72a434c738cf1723046d8c91761ae5e8e32941924686492a264698d516a1162342a8d323c33c698c91fc204698c92b433c569c608530c3a86f146304388d316a7386b8d52a45d98e16a36c638cf12a23426c618d71b236cb10e71d659835c770d61cc4189b1ce5c8639921ae548bd2dc19e35ceb18e22c2dc9d1a234c528c91b665826ccf11a2946488f1a23646a8b319631ccd0d519e2e4758d708b23433c6d95a16a234b30b316a35cc10cd1d62045d8931a66886b9961823345a8d51ae5e823cad1262e4658c1176638668b91820f4408d518e2cc6b9ce1722345e96e38c9f0c71961bc4d8cf1a2244548324cf18e608ad14a27c6c8b50d11922d4bb09b18e2d44896e3ace5)
closed_18_24)))))
(br 115
(br 113
(k 8 23 0x14e26c4c8314cb2a45086994a1a6518d717a2ac708518b714e2ec628b91522845e88512e608608a31a636c558cf2d417e28cc11a64e84f8cb14a2a4698a71c226c598ab1ae36c8b0d31723245e8cf156384890c113a18a528bb0618bb304bd1362ac6b86089713e204b71b62e4830c50c11462d4c71062e46989f14e26c28ce11562cc6b9260d3304428cb0bd16a4c8698fa29c1a6609421a6528a9166186708cf1b64a81f4538cb304b10588bb12a31c709822e46986396a36c6b81d4e12fc4d8cf1562ccaf07510a1f43189d18a32c548648af16a284418b316e28c3145a9362a4c71b635c558b1132568dd)
(br 112
(k 8 28 0x37c3c8d52744887d0b31764f86294a18a5082ecdf1ca29c459121ca2945f89120432c5187d0f23544889f176294509522bc394ad0df2c4558d70d512e2b437c8112227c528ab176344bd0971161ec6b8a30e524424c5c95e2ac5e8df30437c518a115e2ec658d72dc3046b8bb14637c558b71a25a8658d10cb1fc4b8ad14229c6a8ab19e35c8f0bd11e2fc3e8b10fe314568af19e0c1394810b928c508ab30c2e46f8ab17614c1cc458ab2a4518c3196344850e51be2ec548d70df1ca408cb0d51a235c528c117232c750df2842c4b71564c86f8e51422943946f9622444286189f17e32cc105f9ca37cb90df14e2fca90bf19e32cad08b16e5a8b31564a8304618a7166264e51362d4568b73242ac658a315e254dd)
(br 110
(k 8 24 0xaf1b630c5f93231c2bc4d8db2245384589b1b6324951aa1b63449d1be16e29c6a8df1ae36ca10c3294142638e518237cad0bf14e3546b8df2a41863346a8c11964c8770fa2a44586d942116438d72c41ca3449915222c394950d127437ca10df18621cb12cc2cc3d8e51162c4528bf13636cb506087d192518b31862241b62cce52644f86d96a1ca588d514a35c6897a2ac30431ca314a29c28ca916235c6683e8cd11e2646d9962ac6a9221a230c32c6096228c638af1362b44f8a51aa37c5484189f15a2fc618b12cc558d724c2bc28c9f0f615e418a115237c5e8c30df2ccb9)
(br 82
(k 8 27 0x31c224729a62644289115e10c3ac530eb186184699921a62bc7299e35c4987597e56829cd318620c7589311610634cd109910662877304116394ad0c53046b8d12c419234cc12d40bf31c729923ac6883247b0b2344678c32f434c5f8d13042fcb51ae1a26d9461b63145e85f1a633c589721122c4638d30b11ca33c5f8ea22c34ca708b30c2ecc532c1d45a8e518634c418c911617c176608b51ca324bf1b60fe1b45f98a2f42f4b91ae54811e459a22e428c688a10d32f4728b9176314c10c518e29c5d8cf172658db1ae0c9304af27c284638e51b6314498a319617a314a90a118a5c85e8d3172568638cb172314b10bb1a6579be17e33c4482f9922e44c8a10df17633cb10d32a43acad1961be629aa2ac304678728a7176658d50db18a264658a910224cdf0cf18a3ac459861b6344af0c11be3546b96234c9d)
(br 81
(k 8 28 0x3a99a1f44094e2646898230c568b90fe548548c30fa2b45c9ca17223c689b60fa20c6185683d9362a4419b623c4b8c10b93442e47588f394648728d119a36ca72f41ca4d8698a911220c728c3284658d10de334c70db19630c758c737c31c6484d8b91b63445397a1f431c3e8df18629ce52dc32436c3987d0f237cbd0c92843946d8912b41ca5e97259823cd11ca37c658b915a11e5486898217a638729665f8d70598d111e448eb0fe1ec608b717a35c6d96a0d3324618184248cd0f23acd31be30cbd09a22c448d103c97a5388519619622c4496a1a631c3486489a174658e51be5986497e35ccf1560c1192658cf1b63945a8659721722d4b30e518e33cbf1ae2ac3446788b15231c728ab1825e93e1a236c37c5a99629c36c6897a1a2668d70cf30c2f4c11a64e8d5)
(br 80
(k 8 27 0x6987913a1ec5c8eb0ce5e836cdf16e58836cbd17234ca70df1d63348111633c6a86a8db0db2e49f0df0c32e4588cf1aa22cb30d512222c5d89f0ee20c478cd1a6548698cf1b65a817a6f9862a44f8a717619a4c8833142dc3ac8313e22c588b316a30cd709908914e23cd30e235c4f8c516a354458df304162418950d329c5b89b18a68837c388a90a62244f9b6334688cf0df29c418c11d672837c5d97a214628cd16a3443a86f8b52cc548c11ca6386d8a919a1a625c458950e62445e94e344628b119e394c9026c5b97a3ac669a6274728c516218a33c6689930c30cdb0db2a459834c6789b31c668a918a36cc91821666b8759aa568ab)
(br 90
(k 8 25 0x3449332c24c5d0679963d8af056996408d70cb15a34cc91360d119e339d627c0ce2f9be18a32c759320c931c7296e36c0eb32c9315e2645b89f1a233c4589b1ae36c6993a1962bc498730c61dc6b89b04a8ce75833ccb1a24e8991b6588648cb0f6264488eb33426c5f8cd1ae2cc6289f18e36cbb0c71be22c1a4b31b619a4c832cad1ca3346d8b118e324810991b65f86397627c6b8731d65485b8df1d636c648a92f4558498bf1962b44c87b0d327432cb109f1267585f98a2ac728df30418a6583945f2cc1a4bb0cd2643b89f0d626c3446797e36cb9)
closed_18_31)))))))
(br 114
(br 117
(k 0 0 0x0)
(br 112
closed_18_32
(br 104
(k 8 28 0x16e6c81dc3f8811be2749b1ae5084d8d7176438c71aa136374930fa32c32c6394a0b718e37c5d94224c9f09b12621c3c8b718e6186b8c718624c2dc9f22c31c608d71863542c4608b5294a70830bb284658b518e0b5354931b230caf04998e1e4508a90e63644d8b508f18631cb713e3746792215e1325b8c716a374588a51860ea4e97213e33c35c8b18e2bc528d91964485a8d71822643f88f11a1ae364579262ec588b90b916a4e8dd0dd2dc2d46e93e31cb305986b126578c318e17630ca713e37437c8b324284638678c732430c5c96e3544f8b328c31c578b517616e518c90fa2446c8c331435c588b91662444a86394e22435c588991124689d13e374cd)
(br 102
(k 7 23 0x1522dc568c503196e31c5f8af182294508bd14e314cb13617a27c6a8b12642a48906a8b736cb91261826e86785316e27c2dc7d17a35c468a52cc558608970ea21c3e8c50c11b62a44e92220c32ca518e224678ad04b9964c8ab30c186608d5156648e3)
closed_18_40))))
(br 113
(br 111
closed_18_41
closed_18_49)
(br 112
(br 110
(k 7 18 0x3ac6988f12e35c678c918219e5884f8690f23ac628931623043348b2bc34c6786994a2543ac6990e3144b8569a2324b30b315a2c45196e2ac36c678d313e1625b8ab1ae5481ac548b31b6698eb0ad182578b71922ac4b8b12f416e758db2d43acb90cd1d62546286317a27c5a8ab1ae36ca7)
closed_18_59)
(br 111
(br 105
(k 8 20 0x4d8d518a30c678dd19a28c374618810dd284950c51ba4f86e96e0892f46289b19a284688dd2b45f84a8771aa1764c85e8d128c448cf2e4136628dd11e3543146e976176578811722fca50679aa3344a89316e27c6b8d129c5585c89516e344508c90be26c5386d8d12045682f8d528c2542f98618a2b8a51565882b45c99e2c45f8dd1aa35c358db0c51ba36c990b920436c8f1421ba4f8ab2cc2ec598a311e3343b8d713e3743245e88f13e2ec6e94a1ba498bf14e2accb)
closed_18_68)
(br 117
(br 80
(k 8 24 0xb711231c4886c8c71d4d51ae2646784b8871ae2445788118e184cb06193a6686588d0f6364618cf0ad3146a9621ae32c5b8b319a354a30cf15a2cc638c51ae2a4b50588c332c6b8771325c84e8af19e2cc589b61322cc5888d16a2e4668d91b66e8618710de12a31cc51ba2d45c8cd19e5286e8b31ae31436c678b92dc33caf0d718a6a86794a60863859887132578a3176364678c119a6886d87f12633c5c8cb0cf2c4629a61b224c6d8bb0fe33c3e8b909334c19cb51a2334354678b51a26093e0cb182678cd1a21fc6a8dd034c6719e658c11aa3449f0bb15a2646798e0c72b46094a1aa3746396a5e8ab)
closed_18_80)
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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  classical
  intro p hlo hhi r hrp h3 h16 hx
  have hp : p = 19 := by omega
  subst hp
  let c : ℕ → Bool := fun x =>
    if x = 18 then true
    else decide (r (min (x + 1) (238 - x)))
  have hcP : c 18 = true := by simp [c]
  have hcM : c 219 = false := by
    have hne : (219 : ℕ) ≠ 18 := by decide
    have hmin : min (219 + 1) (238 - 219) = 19 := by decide
    simp [c, hne, hmin, hrp]
  have hsym : Sym 238 c := by
    refine ⟨rfl, fun x hxlt hne1 hne2 => ?_⟩
    have h1 : x ≠ 18 := hne1
    have h2 : 237 - x ≠ 18 := by
      intro heq; apply hne2; change x = 237 - 18; omega
    have hmin : min (x + 1) (238 - x) = min (237 - x + 1) (238 - (237 - x)) := by omega
    simp [c, h1, h2, hmin]
  have hn : ¬ Goal 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        by_cases hhit : ∃ i < 3, (a + 1) + i * d = 19
        · obtain ⟨i, hi, hne, hnr⟩ := hx (a + 1) d (by omega) hd (by omega) hhit
          have hci := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
          have hneP : a + i * d ≠ 18 := by omega
          have hmin : min (a + i * d + 1) (238 - (a + i * d)) = min (a + 1 + i * d) (239 - (a + 1 + i * d)) := by omega
          simp only [c, hneP, if_false, hmin, decide_eq_true_eq] at hci
          exact hnr hci
        · obtain ⟨i, hi, hnr⟩ := h3 (a + 1) d (by omega) hd (by omega)
          have hci := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
          have hneP : a + i * d ≠ 18 := by
            intro heq; exact hhit ⟨i, hi, by omega⟩
          have hmin : min (a + i * d + 1) (238 - (a + i * d)) = min (a + 1 + i * d) (239 - (a + 1 + i * d)) := by omega
          simp only [c, hneP, if_false, hmin, decide_eq_true_eq] at hci
          exact hnr hci
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        rcases h16 (a + 1) d (by omega) hd (by omega) with ⟨i, hi, hri⟩ | ⟨⟨i, hi, hip⟩, _⟩
        · have hci := hap ⟨i, by omega⟩ (by change i ≤ 15; omega)
          by_cases hP : a + i * d = 18
          · simp [c, hP] at hci
          · have hmin : min (a + i * d + 1) (238 - (a + i * d)) = min (a + 1 + i * d) (239 - (a + 1 + i * d)) := by omega
            simp only [c, hP, if_false, hmin, decide_eq_false_iff_not] at hci
            exact hci hri
        · have hci := hap ⟨i, by omega⟩ (by change i ≤ 15; omega)
          have hP : a + i * d = 18 := by omega
          simp [c, hP] at hci
    · exact hns hsym
  have hf1 : Fact 238 c true 0 0x40000 := by
    simpa [Nat.shiftLeft_eq] using single_fact hcP
  have hf2 : Fact 238 c false 0 0x8000000000000000000000000000000000000000000000000000000 := by
    simpa [Nat.shiftLeft_eq] using single_fact hcM
  exact closed_18 c hn hf1 hf2

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3.result
