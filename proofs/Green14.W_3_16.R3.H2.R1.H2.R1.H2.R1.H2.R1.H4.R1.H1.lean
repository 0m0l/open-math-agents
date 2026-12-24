import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Proof of Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1
-- Credit: @GusEllerm

/-
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1` (single unequal reflection pair at p = 20).
Lane-parallel bitmask unit-propagation engine with mirror folding adapted from merged
`Green14.W_3_16.R3.H2.R1.H2.R1.H1` by @bigdegenenergy / Michael Siebert.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1

def P0 : Nat := 19
def F0 : Nat := 0x3ffffbfffffffffffffffffffffffffffffffffffffffffffffffff7ffff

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
private theorem closed_19_0 : ClosedState 238 (0x440000000000000000000000080000, 0x4000000000000000000000000000000020480000000000000000000) :=
(br 103
(k 4 12 0x548c11922643249510e3145689d0c92d4618d7)
(k 8 23 0x9316e38424c5a8b91b2578df1921c23246f89d182364a70751ae1e4498a115e3846c86096e1be304b918a324ab07098e2543b8a71b2354688c11be3145b8cb0c51725786b9525185c86b8c937c6583d8ab244708cd16e2b45a9861723044c8a916228c688a71c2314668618d11c2578c91b23f8558af0ee15e2347f0c31b2538a31623845b8558a325430c708931463d8558cd1864e83d9521726397e0912ac668e119211a194538cd1222a4708d92bc2ac5b98e15e518659ae196618b50b718e569060689ae3148519632415a6b8c924c274a117e30c156508992bc1566b8af186324951822d4bb0670e235c708ad1821b23d85a8bf1ae6585f8cd19229c6b9061623045c9461be2dc508e11b2578648c11625d8d125c24c6c8ab1aa3045886a96a1625f8710304b73646f8d7176344638f216e708508931762c45a8d120c5183c92a1a2618618c71825c86a8c12a49b))

set_option maxHeartbeats 8000000 in
private theorem closed_19_1 : ClosedState 238 (0x440000000000000000000000080000, 0x4000000000000000000000000000000020400000000000000000000) :=
(br 79
(k 6 17 0x2485f0ea35c688e118233c2e4990c31a235c608e12b430cbd1b2334344b70d12ec35c618d51be5386a8cf1c22dcbf)
closed_19_0)

set_option maxHeartbeats 8000000 in
private theorem closed_19_2 : ClosedState 238 (0x440000000000000000000000080000, 0x4000000000000000000000000000000000400000000000000000000) :=
(br 89
(k 6 19 0xc116e26c548cf0c918246832cc12ac304668af19e27c6590635c5c86588d16e33c990c11ae364668c90e22e49712a1ae2646c95a1966f8578d910a518668c92fc2bc6c8bd10a2344c94e182384bb)
closed_19_1)

set_option maxHeartbeats 8000000 in
private theorem closed_19_3 : ClosedState 238 (0x440000000000000000000000080000, 0x4000000000000000000000000000000000000000000000000000000) :=
(br 82
(k 6 20 0xa11a22a4438791322b46086196a1a2304548ad20c3449719a1566c8e1056942304708ab0ee1a46197637c264548d91c2598708bb16630c6c93e2fc364b1)
closed_19_2)

set_option maxHeartbeats 8000000 in
private theorem closed_19_4 : ClosedState 238 (0x408000000000000000000000080000, 0x4000000000000000000000000150000004020000000000000000000) :=
(br 75
(k 5 12 0x4889f17228c52824c712fc718509b610e588d707b11e2e46c99219238ccd)
(k 8 30 0x1aa35c5f84c8bf1aa3784887911a2646c8e31ae34c8707917e578730c31223b85c8af1ae38c698d917e3d8cd05a96234c6b8cd1b2478668b51c6364930b51b23545c9461421d4488d712a34c588bd126538498d331424c508a715e264db0611963145c8d90ab14e488e317e18a519661462446c8bf1b617e668d72a41d4548db12229c29c6d96215e30cb31b232c850b912230c698951962bc1e4b10b92a45a8d727c07b1b65999a1e45a8e312a32c6b86d8b31565f8b106b9662d49f2941e4338618ab2d43a82acbf14234c870891663346d93e1c634c619221b22e44f9961721dc6a94617e28c6592a1a66285f89f12a5285a88f18a294b1028c6d8da38c7929c7f05f8a1364718db1861c6588d718a5b85c8b10fe23c3347d16e1564a85e87110224c558d9132438e31ae28c5398e13e38c3e8b11862fc284d315e28c538c72ec354588911a61261ae618b117e3d89f16e142448509b22e4c9))

set_option maxHeartbeats 8000000 in
private theorem closed_19_5 : ClosedState 238 (0x408000000000000000000000080000, 0x4000000000000000000000000150000000020000000000000000000) :=
(br 86
(k 6 25 0x1a62543c88d0ee2d45b8c917e30c6c89116231c2245983b1fc438488b125c7182eca51866d89f0d328c38ca70db2745c8bd)
closed_19_4)

set_option maxHeartbeats 8000000 in
private theorem closed_19_6 : ClosedState 238 (0x408000000000000000000000080000, 0x4000000000000000000000000150000000000000000000000000000) :=
(br 77
(k 6 18 0x8713e5a8d918e28c5f8618bf2a46d8971ae2dc5d86c8db2b4538d30b72c41944384491e1d44f8b712e2b4c9)
closed_19_5)

set_option maxHeartbeats 8000000 in
private theorem closed_19_7 : ClosedState 238 (0x408000000000000000000000080000, 0x4000000000000000000000000050000000000000000000000000000) :=
(br 116
(k 0 0 0x0)
closed_19_6)

set_option maxHeartbeats 8000000 in
private theorem closed_19_8 : ClosedState 238 (0x400000000000000000000000080000, 0x400000000000000000000000007a120a90aa2000000000000000000) :=
(br 62
(k 6 16 0x31c1b2648c512233c638ad14a2543046299a39cb30638e7364669060d9304af1ae0be1ac6a8630ce1bc3b88f1ae33ce9)
(k 8 20 0x358830e601585f1221847b16a1d22b8489120ec469a633c738d52ac1a6748ad0509a633c389061a62a4478dd156608438cf3140f2244358ab1ae699ce1565c8cd25c254748d30ad19a438a912e35c34c748d514a35c7387323c5c98e18e1a631c910699d2354668f619a2a45e8951224c834c4c863122254258668b6748d5204083192669d22ac3249916a50820c629d2354478e73045c8d92bc13235c488c5106568cd18e0a52b47485698e6c8558d918e4787497218e3349715207f17a568ab1322245c8cd1d23145498219a2545288d0e21522e4a115631cd50d511a244698d712e3744c8bd12a20433469942364af02144b95a699ce59834ce915a0f61c4830749a631c3d89d19c2d47f0508ab0fe698c7244648b30d533439c5e8b316a35c4095219a31c3d8ab0a134c6b8c9122438648a91222f4598cd1ce3743344a8ab16a5095e2e4c3))

set_option maxHeartbeats 8000000 in
private theorem closed_19_9 : ClosedState 238 (0x400000000000000000000000080000, 0x400000000000000000000000007a100a90aa2000000000000000000) :=
(br 101
(k 7 16 0x3046a9562e42ac870430ae2044a8672346b86b88734c34c7708712a3145e8b91ae19c7b0b318215a6985a8493a4738fe0fa1822d4670b53141d22b4d31b22cc7390631c970ad16a508748c517a2e4608d910e1ec3b91e18e34c4c8c11b2578c3)
closed_19_8)

set_option maxHeartbeats 8000000 in
private theorem closed_19_10 : ClosedState 238 (0x400000000000000000000000080000, 0x400000000000000000000000007a100290aa2000000000000000000) :=
(br 95
(k 7 17 0x2d4698a532c4a8a10a12a42d4358a11dc354810831b2578638992e41a6438830fe32cc30cb1d2204638af19a3146e8b925c204288970e22a4b30e919631c408ad08d25c3a4a90cd1aa618b31ce3d86c8e92ac1426a8ad12e2a4c9)
closed_19_9)

set_option maxHeartbeats 8000000 in
private theorem closed_19_11 : ClosedState 238 (0x400000000000000000000000080000, 0x400000000000000000000000007a100290aa0000000000000000000) :=
(br 73
(k 7 18 0x324568b93642844b8a50e231435887156698d706c8ce5986a86a95614c348892bc1bc388d319a172748510e933c648b31561d22acaf2fc2cc548cf11e35c5c98e0b3204559ce15a1a63146b8c73a46a8668c518e2e4648d52fc2cce71ec16a2f45687f34c1723a44931ccb0d318e2045f8cd19232cc3)
closed_19_10)

set_option maxHeartbeats 8000000 in
private theorem closed_19_12 : ClosedState 238 (0x400000000000000000000000080000, 0x400000000000000000000000007a000290aa0000000000000000000) :=
(br 104
(k 6 13 0xc30951d2558619061d26086c8c723c364930c11063346c95e35c364618c70cb24c32c638fe196578dd1aa4386698a186568c9)
closed_19_11)

set_option maxHeartbeats 8000000 in
private theorem closed_19_13 : ClosedState 238 (0x400000000000000000000000080000, 0x400000000000000000000000007a000090aa0000000000000000000) :=
(br 93
(k 7 20 0xae668c91a62ac4b8cf17e11e2745487312a3d8579667484c8d916a33c4e8e712224ccb0659ce1ec228c919e1a4598e93040d917e3a4a50e6254628d70cf2445a9a614a25c5a8bf0e620c4a8811e44e87d1825686789915635c668d931c31c6c8c119a324d10294a134c638569263343a4af1ce618dd)
closed_19_12)

set_option maxHeartbeats 8000000 in
private theorem closed_19_14 : ClosedState 238 (0x400000000000000000000000080000, 0x400000000000000000000000007a000090a80000000000000000000) :=
(br 77
(k 7 22 0xb910a294568bd0aa2d42b4748511061564389534c3682d4448dd34cc30b512a2e46487b1d25f8254d339c354568c31e432c3e86597a30c599221d2678658bf3440d52fc4889517cc70599aa19e5c82f8b91661fc689862f4478c92a431c34cb317239c658bd1a2364af0d318e6b8364a1122254548d716a1b42845494a30c688e718e374bb0678a515a32c344af0a52ec598a917cc1)
closed_19_13)

set_option maxHeartbeats 8000000 in
private theorem closed_19_15 : ClosedState 238 (0x400000000000000000000000080000, 0x400000000000000000000000005a000090a80000000000000000000) :=
(br 113
(k 6 16 0x2b4598af0f22d4678c907398232c32c4190e2fc4c87912a2bc6e9a630c16a568b915e21c4b832c911ac678d311e30c6882f4ad18633c8331c32c6a8ad192498628dd15630cbb)
closed_19_14)

set_option maxHeartbeats 8000000 in
private theorem closed_19_16 : ClosedState 238 (0x400000000000000000000000080000, 0x400000000000000000000000005a000010a80000000000000000000) :=
(br 91
(k 8 22 0x10e15c678c71ba2446709109b21c2acb30c92643249730410e31c7388d304364608ce1b84b8da02b9b224c738d13246386b1964286c8e31821ac9d0c7132284738931961746c95e1a22ac4289911e2943a8498971922f45688f3646e8c71e46b82843689310631cd93a46283243714224c488991962741e46094a2b4628c70c938c6b8e71ba5d8344e911e1ec498d70d12ec628649821265999a12638c608dd0c12cc344e91421c62946e97635ca90498ab136344548cd364528e71c6374bf0cd15e274488a90cd1c6438b314232c6b8bf1d2374c3)
closed_19_15)

set_option maxHeartbeats 8000000 in
private theorem closed_19_17 : ClosedState 238 (0x104000000000000000000000080000, 0x4000000000000000000000000410000000000000000000000000000) :=
(br 83
(k 6 19 0x32c6c8d715a30c3c82f1821ca5e83140d23c25c458cb18a5286c8c112226c5f9561523ac6296e1821844b9660eb034609721863ac5c8b715a4f86a9461ca508cf)
(k 8 28 0x578b714a17a3643d88119e478162159062943e88f0ee364970eb1b22c49b06299620c4d89711e196528b51ca3646a93a1ca294478811920c92bc9719a364870cb35c3645e94215e30c6c8d71964286b95a36c274488971ca1b23947b1ae5586c8b51d63346a8db28c30c6c84e8911b22f4cb0cb2ac6b86194636c9f0cd1021e4568b51d636c4b8b10b528c6b8a12cc18a33c648ee2d43189510235c5689f1aa2c46d8e52242746a85b9620eb2f45889d16a3547f1ca32c14a7299e1ae32c871b60cf394758d91b635c9719217a2c4648b71ca558759663348b0758db1364b8c50c32445197e0eb3945887917e3646b86c8d728c4e8b519e354b90b318a36c2bc950c91fc5e8971ca2fc2f4518972ac2fc649222745c8cd304334628cf15e1323548b0f617e5585f97226c5185b9423645a8db18235ca9))

set_option maxHeartbeats 8000000 in
private theorem closed_19_18 : ClosedState 238 (0x100000000800000000000000080000, 0x4000000000000000000000000416000001000000000000000000000) :=
(br 99
(k 6 21 0x648690ba2146c8d718219222c5d95a2643e86b8f61ae4986b92a32c628eb15615e32c508eb1265f86497215a6786a8ad1822e49f)
(k 8 25 0x1862246499e0e62bc6b92a2ec254569c61923f8738d734430c679221a2498ab1666081243a92a3446b8c10da33c3b88b156284659a60fa214688ab11235c698750c117a344648cb1125d9360e70ae33c248ab186608cb1662ec1ae6097a1fc3e830cc12b4718d527c3045984b8ab10626cbd1422b4739b20c33246c8608731b22b4970c91fc598d10c90da18c3e8d920c4d8d513e13e5585d8d11aa509ca1ca3042b8af1c633c568bd1ce196344bb07f2ac2b45e8d125cbf05788b2f4488d718219e2045f8771323c83b8d30862443d8c31763646b8d52941aa5e8c112235c7d0c11a632c6b8cf254599d61d639c5d8bf1a630c3e8d110a3646a9460508ab364288bf294448cf1ce1f43947397628c718eb132324b701b9a62ec4f8b717e38c648d70d71664b8d90d528c5e8eb2e41843b85d0b318634c569b23243ace508b1824d8648c31aa518518e51d65b8b919639cc5))

set_option maxHeartbeats 8000000 in
private theorem closed_19_19 : ClosedState 238 (0x100000000000000000000000080000, 0x40000000000000000000000004b6186c81b2080c000000000000000) :=
(br 35
(k 7 17 0xb50e234c7299a09916a298d71ca568638638d3132668750ee35c1b0638713343f0af1062543888717c2bc3885f1342bc668751b22ec6d0b10d92bc3a8bb0354952ec598d933439015e5a96632c6b8d31b2498751ca16a5d8de15e1dc4984d182364698cb1ae3348b0c91b23542ccd708b0fc192578ad17c2e86322414a698b916632c668304b31a631c588bb2d49f)
(k 8 17 0x1aa334758bb06a95a2bc5586b96a1622049f176294668e534c334358811762743b83b8d317235c4a8e50c717635c2d14c2ec19a638d7264334d31ca0d82c4528b52b45985d13a2e46b85a9ca1b840895182394758bb1bc394578d722c630d916616a588970b524c558c914a15e3346991635c4f9960d522c498c11b212a34c458e52742d4558991d61aa31cb914a34c6593e1ca35c2d05d10e2045289f1322e46d0eb1a6668e21aa1b227c4c8b91962ec669a617612a35c5993215a698668bb1ac630d312627c31c590d63346c8b30cd22c34c6689f172368498950ee22c358b31ae13e3688a388658d71b213e334658d734c810d529439))

set_option maxHeartbeats 8000000 in
private theorem closed_19_20 : ClosedState 238 (0x100000000000000000000000080000, 0x40000000000000000000000004b6186c81b20808000000000000000) :=
(br 62
(k 5 11 0x2ec35c6a89d14a2545889f2d431c668971aa27c710c72ac12a5a84b8d722c4486f0ee27ccb)
closed_19_19)

set_option maxHeartbeats 8000000 in
private theorem closed_19_21 : ClosedState 238 (0x100000000000000000000000080000, 0x40000000000000000000000004b6182c81b20808000000000000000) :=
(br 98
(k 5 10 0x1921664a8cd13a18e2cc990af0de274608cd166264ab0b11023644c8c9196498a5)
closed_19_20)

set_option maxHeartbeats 8000000 in
private theorem closed_19_22 : ClosedState 238 (0x100000000000000000000000080000, 0x40000000000000000000000004b6082c81b20808000000000000000) :=
(br 104
(k 5 14 0xe518a3ac6586b96633411215c4e90a24c728bb0721c4758b115632c9f)
closed_19_21)

set_option maxHeartbeats 8000000 in
private theorem closed_19_23 : ClosedState 238 (0x100000000000000000000000080000, 0x4000000000000000000000000436082c81b20808000000000000000) :=
(br 115
(k 6 16 0x5689915e20c6a8771ae34c688639660c931c6b8cb1aa274688d319a4585997618a31c688f61a234c4c8cb1722ec6a8b327c2d4648ad1623146b94a18e2c4608bb166294ab)
closed_19_22)

set_option maxHeartbeats 8000000 in
private theorem closed_19_24 : ClosedState 238 (0x100000000000000000000000080000, 0x4000000000000000000000000436082c81b20800000000000000000) :=
(br 63
(k 7 14 0x5a86289519a344729a614a364608d119a758568d12ec364698d118a394588ee12e3ac4a8ab19a2042d4408911763ac568c52945886685a598598ab0ab394638b116a658668d318e2d44f8bb0b518e2c4cb09f1a2314588ee738c9)
closed_19_23)

set_option maxHeartbeats 8000000 in
private theorem closed_19_25 : ClosedState 238 (0x100000000000000000000000080000, 0x4000000000000000000000000436080c81b20800000000000000000) :=
(br 97
(k 6 14 0x1223542bc3f92a1222cc688e520416a728eb1a2658b10b118a3542bcad2641fca505a95e31c97017cb11922ac4b98e34c5d9ce35c6c86a8b516632c4c8598d71aa568728ad0b49f)
closed_19_24)

set_option maxHeartbeats 8000000 in
private theorem closed_19_26 : ClosedState 238 (0x100000000000000000000000080000, 0x4000000000000000000000000436080c81b20000000000000000000) :=
(br 71
(k 7 18 0x1ce334648d91962cc31c930c619a4a96a1aa2b4738af13e15a3189530c15e758a510621c5a84096232418e338af24c334950d930cc50659d63342e8458d225c5288118603e962638cd39c648fe1b239c659a21b2344759560fe22c4b8ab1022246189f1b2274568d12ec102364d5196294738cd09531cd30cb10239c22cb31aa2ac6b8bb0bb34cb9)
closed_19_25)

set_option maxHeartbeats 8000000 in
private theorem closed_19_27 : ClosedState 238 (0x100000000000000000000000080000, 0x4000000000000000000000000436080481b20000000000000000000) :=
(br 95
(k 7 19 0x1d64e8bb12e658af0470ee32c668af1ae264930759a234c6f16631c5684c8b116634411c6592631832cc719a2ec31c9714a1263b8b31fc728224cd1aa34c2387f0ba394c50c714a2743b8cb13e2ec4c9ce1ca2c4598d11d63545698613e394b9)
closed_19_26)

set_option maxHeartbeats 8000000 in
private theorem closed_19_28 : ClosedState 238 (0x100000000000000000000000080000, 0x4000000000000000000000000436080081b20000000000000000000) :=
(br 94
(k 7 18 0xd916a294738c1192394bb1721b26b8364d71c4688344d717623c5c8990721c49f027cd13346c8eb0e2254608c917235cab0771ce6286a8d714a1fc7285788325c4c8728d927c739861a223c2946193e2c4648c51ae6583444f9d61bc738d51ae3946186695e314bf)
closed_19_27)

set_option maxHeartbeats 8000000 in
private theorem closed_19_29 : ClosedState 238 (0x100000000000000000000000080000, 0x4000000000000000000000000436080081b00000000000000000000) :=
(br 77
(k 7 18 0x97364759ae1aa344bb12a2e43644e99639c35c588b919639cd30d32fc12a2c4d71a621c5d8bf3043546b8b11ce25c4485d1a22fcc30c117230c5a8d119639cc50689d6364738d30bd304ab09313e264608d51721aa314bf0c5172304ab1623ace506a9d62e4618e51b239cb302ecaf18a2e45a8cb3ac2f45a98239cc9)
closed_19_28)

set_option maxHeartbeats 8000000 in
private theorem closed_19_30 : ClosedState 238 (0x100000000000000000000000080000, 0x4000000000000000000000000436000081b00000000000000000000) :=
(br 103
(k 7 22 0x1ae4f84b8688b13ac3c85f17e1d65c8c926c3245f93239c6684d85d9a20dc6690e1841f4388eb1a232c608344a515a5f8248d11ce1c4b11923f87591e12e35c5f8e71d66186a8970b11d42c48510e3046685893e17e2c4a50a523c758e534c3244c89b0e230430cb10fa3442bcd717e448428af1aa14a6b86b8eb0fa2587287d0fe26c5d8af1ae6586097223c35c931ce14a698cd22c17e728cd2cc1725888b19a3046a8668e72cc3546191e324c7)
closed_19_29)

set_option maxHeartbeats 8000000 in
private theorem closed_19_31 : ClosedState 238 (0x80000010000000000000000080000, 0x4000000000000000000000000534000000000000000000000000000) :=
(br 85
(k 5 12 0x354488930f26686589937c334c31661be30c598d131c1aa4a97613e1fc6386b0b22f45d8df30437ce5)
(k 8 24 0x9319c3c922334678648cf19a1366295e0cd19c3c8cf15e3f86a83187915a30c499d60c33ac6495e3348b0158ad37c6692e079166758af35c334b70cd192728728cf19a354488618fe36c6b97a0ea1f43c8931321ac37cb912e35c6a8b719a2f437c771ca1aa6d93a0630fe4a8e516e30c1ac668b722c5e86593a1c46f98214e2744c8b71b62bc678c90eb26c3347591625c388669be2cc6b85997a4f826c6192a3345e87d1ae1aa5786a9261d65984d91639432c5c85b1126f8db0750be33c458cd27c4b86b96e5d86185b9762443989f1b61fc6f8890eb1be628c91ca528478df15e2dc678d71121ac3c87589f0f22bc728bd26c334678792ec6d96a04991e1ac6713a2bc45883176304618c916e3946786482c89523c608cf19656822c6087330c7589f176314bd08b0eb2b45d8c51264b8628830d62dc4987d1be0c915a4592e2ecb331c1666388305996e3548b0b71fc31c9d19a36cd1))

set_option maxHeartbeats 8000000 in
private theorem closed_19_32 : ClosedState 238 (0x80000000000000000000000080000, 0x400000000000000000000000057e00ae904a0208000000000000000) :=
(br 87
(k 7 18 0x1664988d13a2544b8910b312a2e4679d618a3346b8963442344c91e0b32046b86f11a15a759061cc166344d515a314758f619260833c689921f46688f0a61a24189d13235c5c8d51821b4a30d70699663145c95a304b50d50ea264758c118a09a22462906204ab)
(k 8 25 0x32c4a83246294e2844c8cf23c13a34c689964b8658629d634c931ae1aa32c12a658d51a2478cf2cc1b46b8991d611a598d513a33ca30cb18a1b44b86b9521e434ca32ac1c4758a115635c24c348c90b3234679965a80a9324758691aa344a719627493093244354771323146b8b50628d1192658d325c35468946122354ab30432c608891262746a8991a233c304548890a9314ab0a914e5181e4eb2cc324a11f432c11a33c4b996324b512a0d332c539561d634c6796612e19a498d514e314334a92e4810d10670b2264649720c929cc10cb23c6b8ab16a2cc628f6182324698990b91aa204cb0eb33c6b86988d12e598598892ac629061a619a2d493006996244971421ec478831821961b4a31663acad))

set_option maxHeartbeats 8000000 in
private theorem closed_19_33 : ClosedState 238 (0x80000000000000000000000080000, 0x400000000000000000000000057e00ae904a0008000000000000000) :=
(br 69
(k 6 12 0x5a8368893241ae7598a09332c518c51ae354c109d1a623cd10c90c10ba2b4eb2bc1aa608c52ac3544a8cb18a678cd)
closed_19_32)

set_option maxHeartbeats 8000000 in
private theorem closed_19_34 : ClosedState 238 (0x80000000000000000000000080000, 0x400000000000000000000000057e002e904a0008000000000000000) :=
(br 99
(k 5 13 0xcf0e2334548d118232c11a658c11664984985f08a1747b0cb2ac224498c52042d4688c51565089d)
closed_19_33)

set_option maxHeartbeats 8000000 in
private theorem closed_19_35 : ClosedState 238 (0x80000000000000000000000080000, 0x400000000000000000000000053e002e904a0008000000000000000) :=
(br 114
(k 7 26 0x1a22343789932c5688910a3342b4c118e1cc628a90549264e8a1172192334608c71ec2b4af06892623432cb313a5385989713a33c568b918e2bc628a120c408152468cd19e6591615a304548b90d11725794605499a658b319e558eb)
closed_19_34)

set_option maxHeartbeats 8000000 in
private theorem closed_19_36 : ClosedState 238 (0x80000000000000000000000080000, 0x400000000000000000000000053e000e904a0008000000000000000) :=
(br 97
(k 7 15 0x14e1d62e4cb14219e4c8d70eb2cc13a1cccb15a3147586799a4983ac728d71666592e1d63246691e11e35cc107295a2a4668a119e274c70cf19a1926385393a35ca304c9922a4668c51d63043244c91e578658c114635cab)
closed_19_35)

set_option maxHeartbeats 8000000 in
private theorem closed_19_37 : ClosedState 238 (0x80000000000000000000000080000, 0x400000000000000000000000053e000e904a0000000000000000000) :=
(br 63
(k 6 16 0x14e608a115a0c115a3accb1a2728cf0cf15229cb918a1722a419a658eb1562e43b88f26469865902314c309919e31472855906578488cf2d4638c9)
closed_19_36)

set_option maxHeartbeats 8000000 in
private theorem closed_19_38 : ClosedState 238 (0x80000000000000000000000080000, 0x400000000000000000000000053e0006904a0000000000000000000) :=
(br 95
(k 6 18 0x6486089d11a22c629ca3ac3ac6499e1d66b8608cf0e532c6b95618a4c8394a315a5982a4e51d6618758b51322b4a10d71923ac8f0e52e42e4d50c90c90c61f46287b166498810a928cc7)
closed_19_37)

set_option maxHeartbeats 8000000 in
private theorem closed_19_39 : ClosedState 238 (0x80000000000000000000000080000, 0x400000000000000000000000053e0002904a0000000000000000000) :=
(br 94
(k 6 14 0xad25c598d10d517e264679d63344e8a91ca30c34c689822d4354608d31025583d89116a2a4558bf1d6314c7)
closed_19_38)

set_option maxHeartbeats 8000000 in
private theorem closed_19_40 : ClosedState 238 (0x80000000000000000000000080000, 0x400000000000000000000000053e0000904a0000000000000000000) :=
(br 93
(k 7 21 0x1e46a893304628d30bd0da1ac628e519e4c8538fa0d5132394c12143044c8d21a63ac3e89319e3344c8c52441326091218a35ca90631a62a46287714e30c348e52e4132314538a9354b314219a354a307f19e22c548a71a6658254c11ca314548d71423acbf0698a324c558bd2d432cc7)
closed_19_39)

set_option maxHeartbeats 8000000 in
private theorem closed_19_41 : ClosedState 238 (0x80000000000000000000000080000, 0x400000000000000000000000053e000090480000000000000000000) :=
(br 77
(k 6 17 0x15e698eb3546b8c50d31d6648a10d30c53ac568972cc15a3245f9d61cc5d88f2f42b4b51a21a66586a8cb16a2843c9560c92b4658a331c344578a71662d4558bd1d6728394b917a2b4648c70c918a508b31562fcc3)
closed_19_40)

set_option maxHeartbeats 8000000 in
private theorem closed_19_42 : ClosedState 238 (0x80000000000000000000000080000, 0x400000000000000000000000053e000010480000000000000000000) :=
(br 91
(k 7 17 0x19a35c224ab19228c29c648971722b4bd13a1a228ce51321ca5087293615a2f4729663ac19a4686d0fa34c32cad04d9922e87f17a274334a31ca638728b913229c31cb31423046b86392e24cc308d1ca1d44c8d51ae274af0891963344c89b1ca31c18e5e9423acbb)
closed_19_41)

set_option maxHeartbeats 8000000 in
private theorem closed_19_43 : ClosedState 238 (0x80000000000000000000000080000, 0x400000000000000000000000053c000010480000000000000000000) :=
(br 109
(k 7 22 0x2f4b715a34c9d04e96e3f8538b335426c4a8d1166478cb1862fc15a2dceb196214628d51ca4585989d11e22c3c8d714e34c688d517e4882b4e51d635c698b71a24b8659521662dc4e85c9321d4508d31ae354a30ad1462dc618e50e2244688d71525786a8a90de30c5b86b8c52645f9761ca2a44688f1ae34c4e8d51762fc629261922a46585f893244c70e51a62dc5d8991423544d8c719235c890cb1ca28c6b8b715e3acab)
closed_19_42)

set_option maxHeartbeats 8000000 in
private theorem closed_19_44 : ClosedState 238 (0x50000000000000000000000080000, 0x4000000000000000000000000780000000080000000000000000000) :=
(br 89
(k 6 20 0x1be3246d8c30f22345786f8ab2243048310e22c37c6d92e28c24c4397634422c5b95a36437ca50c918653895)
(k 8 27 0x1723046188d10a2b4508c528c37c9b0df2943046d8c319a37c5e92e12e4486088917225c669060e62c45686b9be4385a8b908d36c528df1fc6a825cc30fa334508931522c4528bd1aa37ca70618d90ee1f4538db1246686f942558162449a22f46c8cd18a30c3345c9321b6428a30df2acaf02f9860be37c87156314668d52042f4344508ad1b62f4df16a3346b91609b1be428bd15e22c4384e91225c21c4b05f29c28c1f85f0c62f46f9021a2224578df17a498609561be5a8a52ec1722ecaf17a24c6a8a70971aa4d8628d52843346095219a558df2dc1462d46089b1a26b8db18a3343344389730c9506f9562843b86f95e3145b86918628c24cb90d518a30c37cab08c2ac508de0b924c3c8c32f43545c87511637c9b0b912616c3c8b51825886b8c12a428c618a9112354a70970ca18c298671462045a8c52ecbf08717a2d45484494e1bc3b8a5156304c9))

set_option maxHeartbeats 8000000 in
private theorem closed_19_45 : ClosedState 238 (0x50000000000000000000000080000, 0x4000000000000000000000000780000000000000000000000000000) :=
(br 79
(k 6 17 0x1ae344648df0c32cc5586f93629c6a8a10932ec2846a97e1765e85d8bd2bc6d8608991422bc6f8db2dc284b5)
closed_19_44)

set_option maxHeartbeats 8000000 in
private theorem closed_19_46 : ClosedState 238 (0x40000000000000000000000080000, 0x400000000000000000000000079c19e200e80250000000000000000) :=
(br 68
(k 5 13 0xe31962d46a8bf15e12217e7185d12e1cc598c11b635c5786a9725582d46d9262bcb1)
(k 8 24 0x35c5f832c6c94236c4c8c126c2646d92e2cc36c718b517e3645e95e0e32bc5a89d0ee364608971b6334ad0d519a1ae2fca90f23046c82a4af0f2364a12ac1c63e86c8e32746088d152048936234608971523e8590d61c4b50cb334568db0b31cc12226c2c89932c6d8ad28432c3c8c11b236c354a12ac38c5487b1263344c8d92bcb702fcd517a2cc9306a9522d49513a25c6b8598db264b90db19a2f45c86a8bf2dc1664c86f2b4b10264cb334608d916a38c2e44a86b0f6334bf0bf12a5982cc5f9521643c8d918238c25cb916a55832c559422e44a8c116636c4c9361723542fce316a196234ab1b2578b11fc09d1520bccb16a364609561b21b2354468af19a3e8a12dc1426a8d72e44c87196213619a5b89736c36c578bf16259838ccd1b62e45795a4180a220c3d89717a304b532c718b905c9426d8418db244668719661962cc3c8d91c62e4ab06f13624cd70db196364af0e32c487))

set_option maxHeartbeats 8000000 in
private theorem closed_19_47 : ClosedState 238 (0x40000000000000000000000080000, 0x400000000000000000000000079c19e200e80050000000000000000) :=
(br 69
(k 6 15 0xaf354719962f44b84b9363645986d9721b22a44d8b31ae38cbf16217e2e4568b51322c46d96e0db16e2fc589aa558cd)
closed_19_46)

set_option maxHeartbeats 8000000 in
private theorem closed_19_48 : ClosedState 238 (0x40000000000000000000000080000, 0x400000000000000000000000079c19c200e80050000000000000000) :=
(br 97
(k 7 20 0x2a4378970ee0ba418d70548771ae1bccb2345f8b90b31c62fc5c96e17a1e45f8b916e1664693611a35c668891724c825ccb16e1965f8658e326c438b91ae4e83048316a1a4388890fe0b41d8db0f23346b8184b32645c86b93a56822c6689d0ee25ccb17238c5f92a0cb2cc5f8bd132364af036444856658c11ae2e4ab)
closed_19_47)

set_option maxHeartbeats 8000000 in
private theorem closed_19_49 : ClosedState 238 (0x40000000000000000000000080000, 0x400000000000000000000000079c198200e80050000000000000000) :=
(br 98
(k 6 16 0x558891522e4152618ca16e30c5489508c30c5f8a10ea2bc7b0de244388559b60a915e658bf1822e49b0a10e31365b9321962a430c910e22fc5797a0c132c5e8e32b42bcb1)
closed_19_48)

set_option maxHeartbeats 8000000 in
private theorem closed_19_50 : ClosedState 238 (0x40000000000000000000000080000, 0x400000000000000000000000079c118200e80050000000000000000) :=
(br 103
(k 7 21 0x16c448a119a36c3185088a2744c8c504c8d732c388a10e62dc6686b9561ae4586c9062cc6d86b8b519a2844c8862788d0b70fe20c5083e89d142334628de0c11342d1b61b225c508862cc4c8461322cc418d71aa364af0d92c42a46b8c11b62244e86b8de164468b121c3046d8a118a1cc4c8b31861963546b8992a49b)
closed_19_49)

set_option maxHeartbeats 8000000 in
private theorem closed_19_51 : ClosedState 238 (0x40000000000000000000000080000, 0x4000000000000000000000000798118200e80050000000000000000) :=
(br 110
(k 6 16 0x3645e86c8e3156314730d91fc17a5b91615625c4d8ee334578578d919e438a105996e418890598e32dc7b0e31b235cad)
closed_19_50)

set_option maxHeartbeats 8000000 in
private theorem closed_19_52 : ClosedState 238 (0x40000000000000000000000080000, 0x4000000000000000000000000798118200e80040000000000000000) :=
(br 64
(k 7 19 0x314264b70a233c6b8d509718a33c6b8d21064388904d8a90e61fcb717a1aa314508cb22c3d89111a2646b86b99e1aa589b23741725b87b1323746b8bf1627186681599633c5895615e12e2fc318e312a26c5785790e2accb1321225686c9721962a45c8d92f4c3)
closed_19_51)

set_option maxHeartbeats 8000000 in
private theorem closed_19_53 : ClosedState 238 (0x40000000000000000000000080000, 0x4000000000000000000000000798118200e80000000000000000000) :=
(br 66
(k 5 11 0x1724d8931622f45786e89315e334558b12dc35cad0608cd3745e8af0dd2b46c96615a2bc5b8cd166618cb)
closed_19_52)

set_option maxHeartbeats 8000000 in
private theorem closed_19_54 : ClosedState 238 (0x40000000000000000000000080000, 0x4000000000000000000000000798110200e80000000000000000000) :=
(br 99
(k 7 18 0x16e36c6195a18638c990c32f45c85e8cb2744a86a8b71725086b9ba1021ec4a8d71b63546e8c318215e2846e9724d85b8c31c62246086b9724986099e1963046e8c510230cab1621ae374678678b12646585895638cb30cb142374628bd1c62e4bf)
closed_19_53)

set_option maxHeartbeats 8000000 in
private theorem closed_19_55 : ClosedState 238 (0x40000000000000000000000080000, 0x4000000000000000000000000798100200e80000000000000000000) :=
(br 100
(k 6 20 0x1962fc418851aa21c719523145e89716208d32c6a95e0c515633ccb1c65a838ccb22c1566588519e598b90679963145e8d51ba2e4990cb18221c578c50ca2045c8e330c354c7)
closed_19_54)

set_option maxHeartbeats 8000000 in
private theorem closed_19_56 : ClosedState 238 (0x40000000000000000000000080000, 0x4000000000000000000000000790100200e80000000000000000000) :=
(br 111
(k 7 23 0x18a33c6d86d8e32bc5e838cc31ae2846d8af21c0d2658e30fa1cc448d51b62bc679261c65685692e1c632c508db13633c6a9161c65b86a8a11b62dc4b87d1fc588dd025444952658d71aa36c24ca11ba2c45b95616e2d4678ad0569864c85a97a36c4b86d8e32ac448b12cc16a2acc31622845b8dd18a5c8254911122c4558598b717a5484e8b71565c8d518a35cbf05a8a932c5f8b91aa374c9)
closed_19_55)

set_option maxHeartbeats 8000000 in
private theorem closed_19_57 : ClosedState 238 (0x20000000000000000000000080000, 0x40000000000000000000000005d6018200e84020000000000000000) :=
(br 96
(k 6 20 0x2dc3ac438d311a588bd1662e43a8d50b116e33c970bf2bc34c6792226c17a5898634419e5a85b97a3444b8d50ea3c8a90af16a568df)
(k 8 19 0x15617a3646895e34c598758df2642cc890d915e5089706996e3544b9721b234c4c8a916a1ac508b30d516e274d10d13ac2cc3589b11e0ba1bc509ae5e8cf2441d4122698d92ac6f83e8a914224c6297a17a758758d31b237caf17233c8705e8cf37c6c8628cf2d42dc6b9d61aa5c95a0d7364758d311631437c9719e1a63ac2a8d919e5786c8cf1a62447596a5885682b43e97a2c48b19e0ab3645e89327410e23440899364498cf1fc1fcc51a60ab1125b8770ea2341d6568890fa1c43a9be34c679221b22f4698931225a8364ad284364af0b71222849705b8b137c6b8b52e4bf01426f8ce22cbd1aa34c6c8d118a05f37c678c52c40eb22c678b118a0695a2a4cb02c48b2f437c5b8d12741d64e8c51cc0e2194df1d63c8628fe2a45785b86f8761e45c96a354c3))

set_option maxHeartbeats 8000000 in
private theorem closed_19_58 : ClosedState 238 (0x20000000000000000000000080000, 0x40000000000000000000000005d6018200e80020000000000000000) :=
(br 74
(k 7 15 0x12e3145c86297e1861422444c8cf2f45c89737c37c4c88d14225c598d70d72e4628a93ac32c37c6597a2cc4d8cf0d72646a95a0cf17e3144689b166608488eb37c5c8ad2d416a2f4af13630cd105c8df1226a8d71d6314548a11a22d4d3)
closed_19_57)

set_option maxHeartbeats 8000000 in
private theorem closed_19_59 : ClosedState 238 (0x20000000000000000000000080000, 0x40000000000000000000000005d6018200e80000000000000000000) :=
(br 65
(k 6 15 0x17a4a8790ea1f4438b92bc5f8c50c10952fc3d8ab1ae758678d5152284d30d105891a698c317a5b86a8b719e5681365a8d718a5b81e4b72ac448cb1aa284d9)
closed_19_58)

set_option maxHeartbeats 8000000 in
private theorem closed_19_60 : ClosedState 238 (0x20000000000000000000000080000, 0x40000000000000000000000005d6010200e80000000000000000000) :=
(br 99
(k 6 14 0x284bd0cb16e4889919e18a1222dcbd1b23045985a99e1b24c89d172568508bd1726f8628b91be3ac4889d0911423646297a2d4bf06f8b92f4d7)
closed_19_59)

set_option maxHeartbeats 8000000 in
private theorem closed_19_61 : ClosedState 238 (0x20000000000000000000000080000, 0x40000000000000000000000005d6000200e80000000000000000000) :=
(br 100
(k 7 19 0x3645e96e33c9b0b524c368cb06796a55834cb523c5f8438d712a23c5e8bf19e488a104687d17e5b86f0d323c3d8d725c32c6a86991e35c179521362546a84f0da32c568bf0b115a2fc8f12e2a4c105691a2446889312e2245086f17e1b46b85086095a35c4491e6384b8c716a34c3d88f15235c558d122c31cc3)
closed_19_60)

set_option maxHeartbeats 8000000 in
private theorem closed_19_62 : ClosedState 238 (0x20000000000000000000000080000, 0x40000000000000000000000005d6000000e80000000000000000000) :=
(br 93
(k 7 18 0x1521ae628354cb2e45a86f86597e2d4ad0bd0de5786f8c92240cb21c2f8651225f8af1ae34c5a96216a4b83c8c10ad2c4548af1122644b8d32dc3046289716e35c5a8df0b22245c9861723246f8a917a17a3148b31c37c758d70f22bc638d90792f420c6595a508608910de2fc4b8758972dc5a8d30b931c9d0bd1421643549d0bf314ab)
closed_19_61)

set_option maxHeartbeats 8000000 in
private theorem closed_19_63 : ClosedState 238 (0x20000000000000000000000080000, 0x40000000000000000000000005c6000000e80000000000000000000) :=
(br 112
(k 7 15 0x1ae458bb1561ae354568b512a478678ad1761dc5e8b520c17c4a8b917e44835cad2bc4b83c8891a62d43e8a912e264b70c11062d4588af12e0cf304bf0bd16a5b92615a2ec5b8b92041a65f8b91523647589d0af19e2dcad1a230c2bc3a9763f82f4bb0d91764586795217a398970d91fc688468970ea5786a9562e487)
closed_19_62)

set_option maxHeartbeats 8000000 in
private theorem closed_19_64 : ClosedState 238 (0x20000000000000000000000080000, 0x40000000000000000000000005c6000000e00000000000000000000) :=
(br 79
(k 7 18 0x639d62cc6f8d92b4116758af1a6364cb0711d638469870897284bf07595a32c6f8d11a65886f8651c2364ab0638cb3ac308990c737c35ca11561b45f8b32e418e5c89113a2c45e8d912e20c3acbf1c234cb70eb17a6182ac5c9be364709aa0ca1d45f8c713a2c4698e116e364bb0eb1be1be274438c72e42f4bb0eb3646b8d30a119e709521d631c338610da25c618d309512e34c8d0d3284678ab152354c9)
closed_19_63)

set_option maxHeartbeats 8000000 in
private theorem closed_19_65 : ClosedState 238 (0x20000000000000000000000080000, 0x40000000000000000000000005c6000000c00000000000000000000) :=
(br 81
(k 7 20 0x6883ac6d13a2bc9310e0d1136508af0b515a4986986f3044399e0d92fc678eb12234c4b8871be4c8578df1ae34c628972c41d662837c7d0cf204b508a17e1443389115e1e4698b1274b706c93a34c7082dcd118a34cb52ac1826c8a112a37cbb0bf1a635c708ad31c3445f8d90d131c698b71764f8628d119e3044f8bf16e19e5a8d332419e648df1622645583a93e31c6999605a9a6678c716e3844f8d71be548d5)
closed_19_64)

set_option maxHeartbeats 8000000 in
private theorem closed_19_66 : ClosedState 238 (0x10000000000000000000000080000, 0x40000000000000000000000005e61040d0080000000000000000000) :=
(br 97
(k 6 17 0x6089d19a1ae1dc468811aa6c833c9d0f212e698831923045c92a19e2b4b30538871062fc4984d18223c5799a34c598ad0d6364bd0d919a2f4bb)
(k 8 21 0xcf3046a8d70678d532c6b95621c1d637cab0d736435c930cf21c4786f8c126411a678df1464b81124a99e35c9d2e4182254cf1b237c6b9361be1822e46588319a204cf2b42ac758d31aa1be354b906999e2e4458d90f65694e0cb2b4468df1161e432c8306595a2e44590e35c196668df1ae548d92bc34c3544688b152254cf14625c578df0cb1be28c608c92b4b3037c6995e32c598870923ac608d92b43044c8df196428c912609b196678ad12e126598a71b25286087d1a64e810a2948109a32c6c95a29ccd0cd2acbb0931723645982ac608d51724989b1663648f09b1664385c92e07537c758771aa20c4d94e2b41be569760a710e568b92bcbd0d51562246487710e25c5c8d711a2b4698659761a62ec6f88124c37c568eb2cc196678df0ca2ac448b91aa20433cad29c2cc578b90559be3545794e1f4758ad2f4bf))

set_option maxHeartbeats 8000000 in
private theorem closed_19_67 : ClosedState 238 (0x10000000000000000000000080000, 0x40000000000000000000000005e61000d0080000000000000000000) :=
(br 98
(k 7 19 0x204368a11166c86f19e26cd71d61b23245687f29c5986c87594e2ccbb065916274bd06a9d64387582a94612a33cc10eb2cc970cf1263ac5d8c31022cc438bd1b25786a8cf1322b45d97e1d633c4c8850bf2044a86d0ca14646889186364cd)
closed_19_66)

set_option maxHeartbeats 8000000 in
private theorem closed_19_68 : ClosedState 238 (0x10000000000000000000000080000, 0x40000000000000000000000005e6100050080000000000000000000) :=
(br 91
(k 7 20 0x14e264758c10cd1d62e4418c90da628608eb2cc35cab0d32f41662f4c126c508758830f22f41e4cd0cd3049705e85619c608b310a2e4758d72a42b46b8418b91ae628a90ad1743c8bd2bc35c34c5e95a1dc17a6093629c35c5e9263ac548ab2ec3145486290a26c578b31aa5181945097a34c598a30d3142324ad0b915a2845d8fa35c2b4cd37c1063b8a10ba35c438a71021e434cbd1521be598a329407a578d30f22cc608d71aa334c3)
closed_19_67)

set_option maxHeartbeats 8000000 in
private theorem closed_19_69 : ClosedState 238 (0x10000000000000000000000080000, 0x40000000000000000000000005e6100010080000000000000000000) :=
(br 90
(k 6 14 0x6a9263646685e8d92bc3a8b70d517e2dc37c6a97a508609ae2b42dc758cd16625c2e47f0b90ca438618b32fcc50d91d637c6988b12a2f49d0cd1b22f469976166354a5)
closed_19_68)

set_option maxHeartbeats 8000000 in
private theorem closed_19_70 : ClosedState 238 (0x10000000000000000000000080000, 0x40000000000000000000000005e6100010000000000000000000000) :=
(br 79
(k 8 26 0xd91961943d86f106264758d5304498df16a2a4508658c12ac24c4a8df26c1be34ccf3243ac5497e14232c3289b17e618254d516a34c6f8c914a2045183c8bf11a3244a99e5981aa159863246f86f95a294364b31522fca70611d63243e88b0e22a430cd9095274568758d91865397a1863045a8568b52cc2b49b0791ae5086b9522f46c95e17a1b4578a90fa2d42d47f1ae1a65286b9be28cb70b719e37c224cb15630c2f44e94e17a37cb316a2fcbb)
closed_19_69)

set_option maxHeartbeats 8000000 in
private theorem closed_19_71 : ClosedState 238 (0x10000000000000000000000080000, 0x40000000000000000000000005e6100000000000000000000000000) :=
(br 88
(k 8 24 0x10a23c4399e22c35cd519a19e5f83a8690ca164388790fa1ec5f8eb15e35ca70cd15a1ec438af1ae2e46188d22419a678bf1762746b9560af1b21fc3a88917634c8b19a1c42c8770da6f8568d31861d6538cd0d31d65f97a182126758bd06997a6f86f8fe30c950bf12630c37cab0d525437c6a8d329c679661b224c538bd1662fc3046a9d61fc6f8bb0d728c5793e08f2fc438d51d6174418ab2d42146a87f15e2d46f8cd2dc30c1dc2c8b71861b45e95e2fc6b98a1b21b26b889126334364a70cf2cc4a8c51aa2d4a5)
closed_19_70)

set_option maxHeartbeats 8000000 in
private theorem closed_19_72 : ClosedState 238 (0x10000000000000000000000080000, 0x40000000000000000000000005e6000000000000000000000000000) :=
(br 104
(k 7 21 0x5c8d515a35cdf0d734c1a628cdf1aa2b46591e1be4d82fc589be5585699e0931466f8d32741626f8bd17e17c5a93e30c19e1d4559be34cbb16609b11a2144e8a11626f8d3166448a504e8751aa33c4f8bb1926f8d31ae548194428b137c658d70df1a62cc2e95a0b91662488b2d42245f8cf1ae5086b952578c50589562544486593a294cd)
closed_19_71)

set_option maxHeartbeats 8000000 in
private theorem closed_19_73 : ClosedState 238 (0x10000000000000000000000080000, 0x40000000000000000000000005e4000000000000000000000000000) :=
(br 109
(k 7 22 0x13a508a71b23443888f136578b918a19e1ec468659323446486791e19a4486c9721b24d8952b437c658452ac6b85689917235c6296e0ce1e455885146274548d11ae528558790cd3646b8d320c334658a112a34c6297a0d11926f8ad0fe1e46b8c517233cbf0971721e45f8711a62544c88915a35cc30bd15a274668d11721be528c52c414a6f8d317a30cb3)
closed_19_72)

set_option maxHeartbeats 8000000 in
private theorem closed_19_74 : ClosedState 238 (0x8000000000000000000000080000, 0x40000000000000000000000005f22008cc006000000000000000000) :=
(br 97
(k 7 19 0x13a17c638d519a18a598dd0d919a558811d613a548cf06b11a10c5488119e3ac6a8cd28c21c548791463f8b903f89922c32ccd1421ae5493e0ce3746289b196172438c72c41ba3643d89718e458671aa32c2c8a91ae64835c6a8dd22cbb)
(k 8 22 0x1a23146e8d90bd1721dc192628b91ba4789718e344cb0f21d6374658a51b224422cc929c6783399a0a1354658bd09911225cb112233cb302ccb118e324549ba344324b918a1e4758971423346a946091314598791a20c503e658971aa2ccb10a929c9b026c6588b314a50c52f4538d135c32c6a8791ae0351e4639a20d73446c9121ae54822cd51ba3443c9723ac678678d11aa35ca32ac15229cc91a2354668d717a19228c3e8d91a23742889b1ae29ccb0a30fa1a25c8a91121b24d8d52ac2f4558cb18e324eb0dd172334cf21c14e21c4b89d0ca31c759721642c4d115215229cc9099334172638970ca1d4538a91926583a8eb19a3246a94619231c6a8d919a6782acc735c1922c4a71ba2a4a50a719e2444d8dd1963ac2c8d72cc9f0c90f621c5889f0648f615c4f9421aa4d8b90a1132558688cb13e2c4438d5156264598cf04c8c92945e8d5166628214c91425c916374bb))

set_option maxHeartbeats 8000000 in
private theorem closed_19_75 : ClosedState 238 (0x8000000000000000000000080000, 0x40000000000000000000000005f220084c006000000000000000000) :=
(br 91
(k 7 17 0x36428c4e89119a374b11421b25982c4c5294344668d91d62cca70518c90ee1b4d91d63146e88d1a26b8668c933c192244851422746c8b314a0f26b86894e2c43246893e4d86e8a31ae3ac5c95618a2846b8dd2ec19225c62916172558a111a1725997a16631c668648dd164144438b91423ac519021223247f1522ecc3)
closed_19_74)

set_option maxHeartbeats 8000000 in
private theorem closed_19_76 : ClosedState 238 (0x8000000000000000000000080000, 0x40000000000000000000000005f220080c006000000000000000000) :=
(br 90
(k 6 14 0x5083c9462dc528598a51aa4d86e8cf27c32cab068996214b118e0be31c4f93a19231c6a8d71662dcbd0c911e33c5c8d510e3445589f0d51924d8b11ba30cbb)
closed_19_75)

set_option maxHeartbeats 8000000 in
private theorem closed_19_77 : ClosedState 238 (0x8000000000000000000000080000, 0x40000000000000000000000005f220080c004000000000000000000) :=
(br 73
(k 7 20 0xcf324478cd14a18e2344c8cd14a18a409ae3543346789f1aa19a6b9661ae33c628b72f43143245192e334438d70628971d6488d72cc6387d112116244518b5152274468771663346394a27c324cf0a913a4d996196334ab03e8ab19e3ac668d522c3c94e19226c3b85f11a23c628d70d71565b8bd0b718e2f4a719611a1f49f3443545e8871563142f43285f0ee33c438b31aa30c294c522cbb)
closed_19_76)

set_option maxHeartbeats 8000000 in
private theorem closed_19_78 : ClosedState 238 (0x8000000000000000000000080000, 0x40000000000000000000000005f220080c000000000000000000000) :=
(br 74
(k 7 17 0x176688eb14e1e44c956294678459aa1aa14c67893132344c519a0cb3446e89f19e234b50a51aa2d43789719a33c658ab1225e81ba448eb32c6a8bd0bd264b10cb1422642ac6897a1766a9721323546e89f19e31c5c83748b2ec274a90c52c4c3)
closed_19_77)

set_option maxHeartbeats 8000000 in
private theorem closed_19_79 : ClosedState 238 (0x8000000000000000000000080000, 0x40000000000000000000000005f220000c000000000000000000000) :=
(br 95
(k 7 19 0xa914635428c4d98a1623549508f192334758d530c30c688891aa17c638c52d417a688991121a2314c90d53644d926294254618d71aa1f4638618d718e3ac6a93a1b24c8a90d9224364a30d924c5295618a30c648b114a3acb70b70d1274668d914a0f2264ab1aa5383445b8c90f20f4669162a4518991863542f4618d51324a8658d914e334ab16a5c82f8d71d62a43e85d0b12dc3d8a511224c17a258892acb3065916294bb)
closed_19_78)

set_option maxHeartbeats 8000000 in
private theorem closed_19_80 : ClosedState 238 (0x8000000000000000000000080000, 0x40000000000000000000000005f200000c000000000000000000000) :=
(br 105
(k 7 23 0x6588713230c629422246e8d506897237465956132224d70a118a374b30d518a21c5d8751a2254668c92c42ac5c8c902b2c46892e1663742c4ab1ae4d86289511e35c6e875166354a30c90cb2c4368931864f8648bd33c2f46586e97627c24ccf19215651865962528678c914232c6b8d129c33c4389512e26c6b8d114627c528b1126468428599422f4498ab0b325c3346493e294b70b918a28c538cb1a21ec6b89b0d123c528b30d12dcbf)
closed_19_79)

set_option maxHeartbeats 8000000 in
private theorem closed_19_81 : ClosedState 238 (0x200000000000000000000000080000, 0x40000000000000000000000005fc0200e0300000000000000000000) :=
(br 92
(k 6 22 0xad2f43f88311e344648b12bc1b65698e314668344ad25c1ae568c124c1b631cad1824d8a70c114e35c668bd27c18a609562ec1ae6095218a618d9)
(k 8 24 0x18a4d8d917a3446d86b8c50e22045487d1b23446d8bd29c17a35cad25c1926b8d91521c43e8db27c24c6d8629921a24783b88f1aa3148b0d11aa4d88306498a3444789f1b66986487913a2544189308e1744f9022c4324698ad136274d709308e1e46b8db29c4c83146895a4b8d92bc3041922a4d51826285e94e1e46b8db13225c6c9560db1925697e1a21a2698691ae2c42bc8b0d529c3e8950bd314354830c513e1f44a8c92345486a9262ac2b4558c917e4c98e1a2314488b11b61aa2944987913a36c608871322c4ad12e15e36c9f17e61834c628a90d727c4a8c3126264528bf304cf0d715633c4a8a70a7344304bf0ad1826299a0ad3443f8bd0d117e36caf19235c3786893629c408648a510e26c4e8a70b26283143c9aa548314d515a1fc648bf0d51325792a0c515229cd52ac1b6344ad25c4f8354ad1a21a45898612a1f44c98e33cbb))

set_option maxHeartbeats 8000000 in
private theorem closed_19_82 : ClosedState 238 (0x200000000000000000000000080000, 0x40000000000000000000000005f80200e0300000000000000000000) :=
(br 110
(k 6 15 0x6a89d1860c12f4a71b20bd3548112e18236c9b19a17e3644d8c72b4354618ab27c17a2fcad1b252834c6289f1d44585d1b22644d95e1b22f4468c519a1fc4e82395e15a4b8870d527cb104689916231cad182334b9)
closed_19_81)

set_option maxHeartbeats 8000000 in
private theorem closed_19_83 : ClosedState 238 (0x200000000000000000000000080000, 0x40000000000000000000000005f80000e0300000000000000000000) :=
(br 101
(k 7 20 0x2c46a88722c1aa5893a1aa468cd0870fe2bc3a8d318e2c49f0c31a62646394e2ec6b86a8971762745384913e5e83546b8dd3644c8bd1f422c2f4a719a35c3b98213a3345e87712e30cb909903488321c5d8532c44f831cbd15e5c8d71aa4a83549f11e21c3b8c712a18e304358d722c6686694e30c4b92612a24c5e8bb3243246a8c313235ca905884f0de3f85c85718225c8b1521dc4d849897162538c305397e2e4589b235ccf)
closed_19_82)

set_option maxHeartbeats 8000000 in
private theorem closed_19_84 : ClosedState 238 (0x200000000000000000000000080000, 0x40000000000000000000000005f8000060300000000000000000000) :=
(br 91
(k 8 23 0x15a1c44786917230c5584988b0f630c5c8850c9234324ab136628354208cd2046c89919232c348ab2ec3344692e374374a91a61922e46298e1ae32c4d86911a6786b8c512626c6498218a3746a8b91b21b2668438d7264314548d719e488489021e432c6e976538538cb1760fc4d8d31823245c85d99a11e568d918e0a72e4488c91a6364d727c2bc6c8a70d613a2bc4b89f1b2264851522b44d86918e6d82b4479b22146e8a90d935c678c11a631ca50d71362b43688112230c6785689f19e668d31920ca548dd182294bf)
closed_19_83)

set_option maxHeartbeats 8000000 in
private theorem closed_19_85 : ClosedState 238 (0x200000000000000000000000080000, 0x40000000000000000000000005f8000020300000000000000000000) :=
(br 90
(k 7 17 0x1ae6a8324c519e234528d51ba5b8678dd1a235c850cf1362f4548c932c32c5e89f1aa3446e9821b23546e8cd13e6186e8c319635c638d12b432c608ab19a1ac568c31ba5c86c8c30d62a46787b18e3442c86195a304bf0cb0cb3345e8d117e2b46e8a91564a8db)
closed_19_84)

set_option maxHeartbeats 8000000 in
private theorem closed_19_86 : ClosedState 238 (0x200000000000000000000000080000, 0x40000000000000000000000005f8000000300000000000000000000) :=
(br 89
(k 7 22 0x6387d354354cd1222c45e8334d51822f43e8710f21644894e2644b8cb1ae1b232c648650cb1923447d0d51825384d96235c2c93e0a732c609ba06e9166585e89f35429c6b8b51ba314c106e99631427cd50b23247f0c91ba314cd2543444087d0f2244658c31ba17a3749f1ae18a4d8991b2578bf06a99a31c388d70be234334618cb1322a4608d529c3247f1ba1aa3749f17e5b83746b9822dcdb032c688ce2485f18e35c5f8cd1b6374bb)
closed_19_85)

set_option maxHeartbeats 8000000 in
private theorem closed_19_87 : ClosedState 238 (0x200000000000000000000000080000, 0x40000000000000000000000005f8000000200000000000000000000) :=
(br 80
(k 8 21 0x20c668b51ba27cd515a0cd18e27cd512e618bb1322e467827c2c97a2b45d89909f2e4618639520c32e45a99e6585c8419a23643140d9ba578314d535c314638910b62ec6c8d70822e44b86c9321ba354ab19e5b8344669862d43b89517a2ec6786c8bb0ee31c6796e374a50cb11a1aa3447f1322ec32c498bb1a24f8af0d52dc6e96615a2ec6389f1b22ac6b8b70632945984e8cf19a264568a530c578d12fc1a25e8c319e2e46e8c534c2dc234618b72b4db)
closed_19_86)

set_option maxHeartbeats 8000000 in
private theorem closed_19 : ClosedState 238 (0x80000, 0x4000000000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
closed_19_3
(br 112
(k 8 28 0x25ce9146344af10e3245e8db1862ec5b85e8971462ec8f05e9d228c6d8c32745285f8a31b62dca90a317e1444b94e668648bb0f23345c85990e24c334a517a2a4519b21b20de4e8b90aa1d4568cf176314334a51521b2438c91fc132668d916633c568c31923446b91a0bb2b4548a50f62e4358ab1463343c8e90bd1322e4af05592e598c90652dc2ec6688313a28c528ad172479821864a815e4b99a3045c8a513a3646b8c31b65a83a44198229c3646497628c364a90a3176364af17e30c688d71b64d86083c99a344438a71b22345a89518a2e424cdb17a35c5f8e92c41d2608790da32432c408992ec5a8af1620b3304b715235c538d117e30c6d93e16625c628591622b4dd)
(br 111
closed_19_7
(br 109
(k 7 20 0x2cc850f20d12dc970b124c5085e85e99a25c3f8a3172608e30668b318a428931423a45484b95a27c718c32ec334558e305b8c13348d1862cc38c4888d0ee35c6892e26c5095e29c7385989514e1664485791e1762cc5792e166548a11361663346090e30c739a61a65f82f4d314e2cc5b87917e2ec5687d13635c5c99e11a1546285719e20ccb)
(br 83
(k 8 22 0x39cdd1aa1c4558b91363a45987399216e2accf0b319e4f82c45b88a2cc089354a117a324488d1166618358bd15c5f8509266685f83045596e33c8312e2b45c8930c915a2fc9b1ba0bf2dca10c91ec748b30dd28c739b21aa30c748749722b45e8cf1b22c4608dd31c156648871662142044d8cf1d419821cc10d61cc8f1d230c4a8af0332c42ac6b8b315e33cc519a18a2c4608850ee254599462fc5081cc4931cd30ab1b2284688bf15a1dc738a3186142364618e71565b8668c31b23249f0c726c6e9760bb39c4986095e27c508b11aa374e3)
(br 88
(k 8 21 0x1ae264488a309d122438b90b92341ce249b21ce26c4389f18a3746b8a30ce5a832ce71d23544d8dd3041466399a3243346e9861a239c6584898626c6b8c91ba5b82d45b89110e364c71821b26694a1ce19c4189b15a3146e8668a31ba3a43696e3449702748f0c65b8cb0d92b44a8639ce27c334518d91923e8ab0791926086093616e2b44a8650f22ac638d92646e976092274438a51ba25c32cb51d22dc628c32fc214638c31061a46089109a1e418e4988511a2544886d2045f84a8c118a4382f93618226c5a8950e221c9f0438d71249704b9d221c4d89518a5286099212a5d8cd34c1a62ac5a9223144384392e2fc518a50fa2745c8d1186374e3)
(br 81
(k 8 25 0x264638ad17626c488e70b5136658951ae08d2d4638ab122264d30dd19e2044788712626c6b9521ba23c348870fa224488951ae32c5693e15a244368bb19e26c3b89706d19e5a8568cf27cc106e9562a4498d716a27ce906398232c698bf1262046c95e0409a6568d917e2ec364c11d25986c8c71322cc378e719626cb90b915e3a45d85c8d72a4488cb30c2e43e8b31d221c3a4711222ec39cc11866684a8bb1720ee6186708524c39c8d0c127c3645c90e2b4d107395a24c5582acd31825a8d138c33c6c8bf136152214469a217e668718dd27c3046696635c344c32dc2cc4b8a911e32c718558e32d4678bb0d335c234ad172628d5)
(br 79
(k 8 20 0x26c4089312e568cb1d219617a438ad14a3546e8b33642045585699e35c6196a39c192698d92bc548698d50d632426c7499e2a473855887136194388891522e45991e17a6586594a0621646c8b32b4c10d51521322a42cc8114a2547b0b33044886b1b230ccd0d30f60ec258c916630c4d86c8d30f626c7108632c558a92fc334658ab15a374d10d90c91ec334a512e1b2598bf0d11b226c5f9d21526a8688af30c658ad1ae374b71c609b17e33ce919632439cc11521965b8479a211e254c31c6374bb)
closed_19_16))))))))
(br 116
(br 112
(k 8 21 0x146738dd0e3334598568a316a2cc538a52ec2cc5d8b11c63446a8a724c0b73347920428c588b3126204508a72bc29c6a8b115e2dcd30cd1aa29c698d11ba4284988516a3442e8af15a374598e321c1aa6985598217a2b4af18a374669161762cc4a8a715e314738dd32c3345d8b717232c408bf1122b4538d30e32946e8d125c6d8668bf15a314718e72641a21ec518e33346086294a0af334ab1623546e8db1a64e829c5f9a61662ec3789d14a608dd1c64f8668bd1c626c438a71a63545c8db1ba1ba1147196e19a5f86994217e688698b72d4a9)
(br 110
closed_19_17
(br 109
(k 7 21 0x931ae2445f8a10759422bc698c11b24e8304d70bb35431c7f1a6428cf0d714e2a44d87b112274718d52542fc538d51b25286c8eb136284678bb17e27c6095a1825985689b1663244787f15e15e4e8a517e588548d7162164718bb1b21ae528cf2dc1922945d8ad3ac6c8651aa2845f85f95217e4e8c11ae1d62ec6c9560a73ac951622dcbd0ab1a62fc4786c94a26c24c870d92dc6498a1922bc5f8cf1ae2f4cb)
(br 84
(k 8 28 0x5589313615e29c3a8990fa3644787f314124c712e28431cb906c9aa3143f98612e2bc618a12f45b815ceb18e2546a85e98622422cd333c6b834cd51321dc4b86a8d31ec4499a1aa32c668d7344224678ab1362745e8d51723ace50638911d62e4669aa1f46185d8b72f46b96a09d3ac3c8d30d3284488af1361ec3346789b1a64c8678d3132114871863143943c8871a22745b8eb2ac638d70d318e2ac5e8e52e4264bb2fc34c408d90da31c3f8b519a23c6b8d528c3145f8a31862ec2fc6599e0cb0a21f4ab1a61fc6789717e3ac5d8791865b8618d90f65e8619aa19e2fc3c8d510e3ace50b70cd22c1d8631b2394b51ae528628af0cb2043149914a30c638bf0bf18e204578d52745e86a94214a2f4b50bd2e46b9ce09d1422f4e50e731c394638c521c31c9112e35c5187294a18e5a8b919e71839c688eb29461893136186334bd15e35c176618c538c1ce718d731cc1)
(br 83
closed_19_18
(br 81
(k 7 21 0x1261f4324eb13a364558bb1a209d3647589b1c6324b70b719e598428af13a33c3e8e333438c5d89b16635ce70b71b23346498e08f2944d8d718e698668850ee2544d8599ce5c84d89d16a18e6b8e31a6508678a11821bc718d11923ace50e706894a678a117238c638d71a61d46697e06995e1f44796238c2dcc90c926c4e8a50af2fcc509f18e35c5888f1b239c4a8b519e618d5)
(br 91
(k 8 25 0x1c6638d31b232c5d8d114227c6b96a18e3646b8791421cc5d8d327416a6c93633c364bd09706a144368cf0ee264324891a266825c7199631c678cd1a2728668d913238c638891ca2743949b1ae34cab0a116238c31c9711e33c648cd09b1e46b8e70cd34c334ab2e43443c89310e33c33c589ca34c34c7287d16221c7f1ae39cbf0bf0913344d8c918e33c6b8e72cc27c408bb1a6132668b517e324638b33ac0d3364678bf07a2c44507f12e1a45f86513a158790be1964f81cccd12e1e4bd0cb35c7383f8cd13a1ac5e89f2d434c5f8d71962045e8cf2843344b8ab1ce34cbb0bf3ac2647596638ca506c8cb1362844f96a3446b86c8eb0be1fc23c9713219ca517e39cc30cd1d62e43689b16a2c4324758ab2bc2ac648b51fc3347593a106528bf0d92f4c5)
(br 80
(k 8 20 0x4c98e364498b901fcd5172638d727c688bb09f32c3944e8b91aa4d8638d715e2643887f05d96a3449f1365982d4c719635c689c619a1fc5d8729361d4478eb19634426cad1c667822c6796635c728cb1c619a5d94a13a354638670cf0ee2cc7f0d52bc388e31723944d97e1ca2d44d8eb0cb0ea38c7293e3545f8ad1ae5e8354718d70be2144a98e1c6294bb04d13e2ccd917e2f4c30d11ae33c5e8b915a3344d99219a18e3247f1723445a85a8bb0fe2043393e26c6b8d514a7386c8c719e1dc334568c72fc39c5a936394d3)
(br 113
(k 7 22 0x738b52544895e3145f86489d15a2c44d8b916a17e558d51661965789f3941924d86316a2e4738b315a32c5f9760bf18a7291219225c3e8af13a30c4f98e12e31c4c99e0c318a728c719233c738d72041922b46298e478638c30b529431c910e51aa408729321aa5d8970c727c678cb1923f85d8ab12e22c3c8af0a51fc31c991ae438d1)
closed_19_30)))))))))
(br 115
(br 113
(k 8 28 0x4e8c918a1845f86d0b717e498b50bb25c568a73042fc6d8bb14a1ec678b312e3845087331c31c5d8569c236ca31ae2a42c45489718626c4484196e18e5195e1322dc609a615a33ccb0a31062b45e89d18a25c5784d8a516e28c708cf31c558d71b63e85d8b70bf26431c7b05098e384ad19633c3a8a901e4e1304a30b7146578d31b63247f0d304e95a28cc70b71562e4af1ae30c588e12042c4528c312e29c2eccb05e98e13cad0c91c23d8a916618e518d71a62ac2545d95e36c8b0698d71b65b8e11322a46591a09513625c639922fc4c8b31122843044d8a12b42b4509060cb3244c8bd2a4578ab0ad18e2a43e8ab28c6b84a8ad3842bc618cb2c46d91e0fa16e3244b89515e34c630ea1924088d1662944c82dc5698e5e8b10bd2ec2b4a115617a548cf1ae36c9105b8bd0da648a10aa1e44e8a315e2ec588b91c24f8dd)
(br 112
(k 8 27 0x2f4df05e9be2744f8ad0bd1e4649160d13946f8cb13a2644989f14a2ac6a94617e1662e4a71aa3443686f926274448ab0c9294a90a91961cc5589d17a37cc11ae0c5182728cb1ae4182a44c89d1026f8c51822ac688d72bc1822b43084f394c30e51be3446a8951560a3394c3182324658d721437c728d11821825585f8ab1823547b0e50f628c9313e294394c50418931362ac5f9ca6185489f1a233c3c95e3247f026c9915e37c5f8a714a728528cf1dc3149319617e35ca90c12ac304629161be33c4d93e2cc37cbd2ec2b44c89309e214578791821ca418a31ae1725d85d97a17a4f86f9522ac314b31a24b8608a110a1fc4989715e2e4458ad1662f46f8d5196324b70bd0ab18a324e510a28c5d8a114a2a4688df2d414e2fc5e9be4786b8c50bb2145789d1860af304618bb1fc4f8d11aa0ab3045b96a37c679621622f4dd)
(br 110
(k 7 26 0xb532c6086589f0a231c318b514e1e45e8db15235c5091619236cbf0db1ca2945f86d94e518d506598e3944c8c926c6f8344649ca2d46f8cb0d11362845f9161b65185395235cb30b30a313631c6d9ca334658bd1aa35c8308b14e27c4e8a91be2d45b8b11aa3346095e1663445e8db23c31c318b314e1be4d8770df2045e8a31b62945f98614e30c30cb10ea26431ca30bd2a46b9560bf394668a916a3046f8c317a354b9)
(br 88
closed_19_31
(br 82
(k 8 23 0x34cbb16e2fc3acd10731463543b86119660834c518290d61945d8cb0f2608d527c2fc4e8c117633c7598e0659262243f92a2ec4f89d0f21d65f8d72a42a45f9be1223446b8a313e1e45d86f8eb0621e4638d72a432cd32d40770965d89b15633c9514e3446b8bf0d320c2ec9f1525e82fca91a23042f87913633c5e8bb09b2645a8eb3942f4698c711e2fc3b89313613a538cf1123acc30729be1a65b8991ae3ac1a65b8df1d65a8cf17e354619421a61d4538cf0eb394518d50cb1ae3ac5189318e6095a1263ac4888b0ea224688a708e15a5e8c10e512631ca90c12d424c538a930cc90639922ec6a8df0df3943248d0e22643545e9221aa428d71a22a42f4638a91763446b93a1a2519b603b8bf17635c911123449313230c20c618eb1ae548c909915217c498eb304c5)
(br 79
(k 8 26 0x19236c4588912e1c416c6588b0a61dc1a44b889146358591d432c6488d152172518950648eb0665399a4784e8db3544c87d03487912a264658a33046a9ae1d6678688db0ea1a2304d72bc3ac9b0c112a33c578d71aa2a44c8db2ac16e304d113a2a46d96a1822dc668ab1d636ce50729922e45785c9463545a96614e1a426c758d532c5985c9522d4bb0c111e29c3886919e35429cc91322a45c86993612e3445a9661a66b8e52f417a324eb1ca0d72a44a8c93044989917235424c6d8a92d4598758a91ca5185a9765f84085497e1b60fcc90c12f45d8cf31c1925b8d5152344668b504496e638d72841721587916624c4e8b718e1665a8af1a63946d8658cd2a4df)
(br 111
(k 8 27 0x2ec548e51721663948d0e519633c910fa3144c85c93a1725184e8cf12a29c728c326c0b31d45089b14e1592e12e28c5c89d14e33c4d95a1ca30c6287b15236caf05f8cf3546285f8a24985e8b319625c548a30a32e42e4e50c51ca30caf20418a758e5186186314a10d51ca4085097632c8b0244cb19e2fc9315a274578a31362846d96a172204498950bd29c658e50d517a2f87b09b1262045187585106c2e44b0d51d6144471963943b0c518632c2b8eb25c2e45699e1ca30c658eb1b6314730cf2d47f0c51b630c3945c96624417cbb0b91ca30ca916a32c8506a9522d42e8811461e4678a11a60e44c8c30c31662a45a97a558548cf1723144b99a1ca2fc758b519a36cb70156729522ec4a85913a314cb14236c6a8cf1a62e45b8ad19a448598db18a32c4483c8cd2a45c8cf0b928c33c5e96a1863ac658b91265f8538c51b65791e1663144988f1462fc668cb11236cc7)
closed_19_43)))))))
(br 114
(br 117
(k 0 0 0x0)
(br 112
closed_19_45
(br 104
(k 8 22 0x578cf17616a30c679ae19e6585b88b11241833ccb0c62543d86f1ae508658ad17235c6a8650d52d435c9112a408658d51522e49d0679aa204658ea0c135c6f93e374284358810ee1d45a89513e106548911860b937c3b8c30ea458dd324284658a31b219e6189d11237430cc923419e418dd1362d4648cb112065906548d70c924c4d91a16a3746493e11a5196619e26c5a8ad1ba1be468751ae07935cd50d51be2e46487518e4a86e93a58830ccf1121945a87b18231c6c8bb31435c4f8b13343344389313a234508891aa18631cc90c91ae4f832c2e8af194668c109231cb31ba2eca70c31661ec2ccad10e0c10de4293e22c538b114631c32c679923544e8658d72d43246b942374a5)
(br 83
(k 8 26 0xad0ad32c991b217a39879106334718719261ae20c3c89719a204719860db1c6659521ae36c718c70fa374a30e31ae1c656899112374c10c70db18e1346b8e330c6e9361962446c8db1425b84e89719a3747185e942304638890c1294bf0448bf126658c113636cd506c85624c354bf10a1966386696e374374c10cb17e6195617e3645e88515a3046685e98618626cab1ae4f86c8e317e3546686e96e1ae36cab2c42dc5e89f1ba6f8618d71ba38c6d8b1132186528bd18236430c6e98e1863346093e1ae519660cb146318df16621c5789b18227c568b71c62ac6a8bf1ba5d8638b312e364718658e317e3345d94214213c608cd0669aa32c608c62ec5995619a2645786530c38ca91be0c32a49f3242ec658db0db284248a919a12e0ec5f8db1222a4c3156324c5)
(br 82
(k 8 26 0x608c933c438b50ba2344e8890ac228234cb1b27186789d0fa1ec438951322ac719ae156324df0248e31562743a9965f84c8c32ec588518d90fe1566f8b117638c5f9661b26d8428d91ae2d45f9ba1ae30c608d512a3745f93e12e22c6a8830fe0cf20c6d98637c5d8dd2b41864286a99638ccd04d9963646d8cd15632437c568ab0e63246e9761925f9420c32b44f8c91ba0c32b4658c913e598bf19a37c38c5d87313e334648dd284374db2f4142718d519e30c5e8c90cb2cc4d865946132324bb0f61924f89d0c92ac5f85f8ab192264c116236cc7)
(br 81
(k 8 20 0xd72e4718418e317e2ac4388d19e62835cb9136374b1035cb920c3b8e30aa3145f95e172204678d713219e589b219e1f46295a0b72fc5889b1ae38cc10c517636c3d8731561bc2ac40899274638c115a6184686e8bf37c288ab0dd2ec21c5c8853142e463986304719920fa2ac5d87f18233c6f8c315a3246b93e17e1d4388a11ae37c30c6f0cf1b6274408e31424d86b98e324cb09517232c234c90b112a3d8ad13e36c2c4df0dd2dcb305f8cf30c4d8a11be21c5988d0fa2e4234db0db1926e86d8c31065b86e9c617238c9f1ae548d5)
(br 79
(k 7 17 0x6a8951361d46085098e1aa30c4d8751825b8bd1762ac31c30c8312e364559c619e2d4608db1062acb302d44d9b22acd517a334598c717638c6197e0b717e718db18e364559ba18230c678db1ba6b86e9921b62b46785a9661aa5c8b71ba324df)
(br 93
(k 7 19 0x6f8318df1924c8618df24c4e86092e1ae30c4b8c925424cb50649be5085a95a1421f46d8bd15e62830c9918a638648d716a33c5689d1aa6585a8c31261e4558c11425b8618d719e32c3e8df17a1c62e46794219e2f4970a119637cb50c517a578b126c162498cb14238c648ab18a156284648c52bcbf0b51b61f45e8c912e21c56867936598dd)
closed_19_56))))))))
(br 113
(br 109
(k 6 23 0xbf1723044c89118625c1824b88b1223446a8c30ea264a512a1823446a89b1724e8d714238416e6c8c128c31c4e8e11a2364af0c71ae548ab0a517e588b30ad18e35c6a8d91925d8dd)
(br 110
(k 7 20 0x324598df12a2745a87916e1b25685e89d1b232c6493e16e32c678871665882a4df1b2538658d915a32419c438c92ac708b71aa5186c8cb1722b4830d30e228c3d8cb1565f833cb11722f45a8264d916a5f8c9166458c30cf16e38437c7915a1c22e4870cb27c458ab17a364364b10ab2fc6195e0bd3646989b1a21b234cab0bf2bc5689d1be05f37cb10bf1565a8c319e4882dcbf18a384598cf0bf1ec4a82dcd31b24189f19230c2dc679be34497)
(br 83
(k 7 18 0x6f89d12a17e678d10d927c6486f8d91721946b8a32c435c6f8608d71be588b329437c6b8a51b22fc5d89d1925582fcc11be2346b87913a2ec6c8af2b41a23ac6f94a33c3e8b91922b4548d704f8ad3649d17628cb70b715a2fc6c9c212a2fc579860d3324268b30c222c4f8df1762745084195e2b4d5)
(br 82
(k 8 26 0x6587d0314970fe2445698228c648eb2fc4485f8971d6324c70c93440ad22cc51922fc689ae07f15a6c8cb2dc1464987916234c6893a18e3246b9520bf2b4658c116e16e4e8a92f425c7589516232c6988937c18a5b8d71be2fc3645b97a17e6495606c8eb28c5998a2dc5e9c217a38432c569b234c5f8951be4f85f8891a23245187516637c3446f956384b50d312e2fc34cc51921b2558e116a5086c8a11262744f8c516a37c5985b95a344d505b9d631c648d51ae27cc3)
closed_19_65))))
(br 112
(br 110
(k 7 25 0x599b61b64386d8fe1ac458d515233c4d8ab1722dc6b8eb075996284a70d316e5e8598b50cb2746d8a91aa2dc5e8a71ae4f8c91821d635c6d8cd31458834ccd03696e32ccf16a22c7589f1662e46085998a13e5e8678db29c36ca92bc304548a71a22c434c568c12bc5c91215a27c518eb0c519e538b316a2ac5e8c11a235c97)
closed_19_73)
(br 111
(br 109
(k 8 25 0x1364b98a2244a87911a528eb19a34418a429621624e8688c91aa294758b12fc19c3c88b1a22544c89311a2442f8a30c929c18a648eb1a2234589362743acbf2b42fc5898611e334518c31d634c6a8a72842b4688cf0d126c538a11d65b8448bf15a3ac588851462946197618a3443c85b93a334a90bb1522c4758cd2ac1d6344ad0b129c4a8bf13a1943448f152284558d92bc0af2a46c92e1a4388731a22c46389d0cd13a508549122ac3145492233ccb05290a19a498a109919a2c4970a12ac658a715e3acb3)
(br 86
(k 8 23 0xdd037847132244dd1262946b8d326c2dc638d113a6286c8d133c1a2314c91123343b87313a3743146394235c3746b94a19e35c9f28c2dc2c8d113e2746e8c71322c4eb0cf14622c4f8a711a2646e8951b2578688dd0630fa518731a6264679720d134c498990e22c44887314235c528499d631c6c97a0ce3244e8af18a24c678cd1d661830cc51a228c588d3172224678dd2ec2c42889118e1921ac5b9d628c3aca50eb30c5d8cd2fc35c6183599e18a4d8bb0d92bc518a11ba27cb30930be224518619361863249f12a2ec678dd166334b5)
(br 87
(k 8 25 0x1a225425c648771d65883c90e1963ac810c91aa518314c91ae354758650964588d06a9623243a8a11ae538990314478592244c88d14e6492636405f2c4d30f235c6487514e21c162688c90ea3148b126364bd0eb14e3546c8b91a61aa4d88b0c932ccf0498cb3244c88717e35c5c8bd1b25487584b102264548689721ae448cf14232c6c9560b9324378c50a61dc354bf0c92645889b1ae1925085e94e32c698eb2ec17a628a11521944a8d919e2ecc30354772e43a88d13234c298d719630c6c93e0cf1e4458a91b21aa33ca73742f46a8bf12e35c508d91ba30c2e46e8d927cb30d11722346a86499e24c5e8b30b12ac508588d117233c9f2d40ee1e44f8d13244e86e8d11a62745c9621ba5a88d1ae2ac548d90b92f4b7)
closed_19_80)))
(br 117
(br 81
(k 8 22 0x5898a25430462893136678628cf0f2344bb0930ee3044a8d134c4c83b8d111a3644c9561a23345698615a30c5889b36c36c35cb113226c688c32e433c468b515a344619421ae3244d88d1425b819e628c135c408991923442dc6d8d726c314b11b2578628d115e264508b72cc2b4688c91621625c8d90b12cc5d86b96e30c9f0c91b23445b86c96a16a3a8a52fc10e2d4b112633c4a8bb32c36c68866986364334b91761ae314b717e5384386d0ee2fc2c49f1661623f89712a1b236c6194e1b2528d316e6e8d5)
closed_19_87)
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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  classical
  intro p hlo hhi r hrp h3 h16 hx
  have hp : p = 20 := by omega
  subst hp
  let c : ℕ → Bool := fun x =>
    if x = 19 then true
    else decide (r (min (x + 1) (238 - x)))
  have hcP : c 19 = true := by simp [c]
  have hcM : c 218 = false := by
    have hne : (218 : ℕ) ≠ 19 := by decide
    have hmin : min (218 + 1) (238 - 218) = 20 := by decide
    simp [c, hne, hmin, hrp]
  have hsym : Sym 238 c := by
    refine ⟨rfl, fun x hxlt hne1 hne2 => ?_⟩
    have h1 : x ≠ 19 := hne1
    have h2 : 237 - x ≠ 19 := by
      intro heq; apply hne2; change x = 237 - 19; omega
    have hmin : min (x + 1) (238 - x) = min (237 - x + 1) (238 - (237 - x)) := by omega
    simp [c, h1, h2, hmin]
  have hn : ¬ Goal 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        by_cases hhit : ∃ i < 3, (a + 1) + i * d = 20
        · obtain ⟨i, hi, hne, hnr⟩ := hx (a + 1) d (by omega) hd (by omega) hhit
          have hci := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
          have hneP : a + i * d ≠ 19 := by omega
          have hmin : min (a + i * d + 1) (238 - (a + i * d)) = min (a + 1 + i * d) (239 - (a + 1 + i * d)) := by omega
          simp only [c, hneP, if_false, hmin, decide_eq_true_eq] at hci
          exact hnr hci
        · obtain ⟨i, hi, hnr⟩ := h3 (a + 1) d (by omega) hd (by omega)
          have hci := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
          have hneP : a + i * d ≠ 19 := by
            intro heq; exact hhit ⟨i, hi, by omega⟩
          have hmin : min (a + i * d + 1) (238 - (a + i * d)) = min (a + 1 + i * d) (239 - (a + 1 + i * d)) := by omega
          simp only [c, hneP, if_false, hmin, decide_eq_true_eq] at hci
          exact hnr hci
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        rcases h16 (a + 1) d (by omega) hd (by omega) with ⟨i, hi, hri⟩ | ⟨⟨i, hi, hip⟩, _⟩
        · have hci := hap ⟨i, by omega⟩ (by change i ≤ 15; omega)
          by_cases hP : a + i * d = 19
          · simp [c, hP] at hci
          · have hmin : min (a + i * d + 1) (238 - (a + i * d)) = min (a + 1 + i * d) (239 - (a + 1 + i * d)) := by omega
            simp only [c, hP, if_false, hmin, decide_eq_false_iff_not] at hci
            exact hci hri
        · have hci := hap ⟨i, by omega⟩ (by change i ≤ 15; omega)
          have hP : a + i * d = 19 := by omega
          simp [c, hP] at hci
    · exact hns hsym
  have hf1 : Fact 238 c true 0 0x80000 := by
    simpa [Nat.shiftLeft_eq] using single_fact hcP
  have hf2 : Fact 238 c false 0 0x4000000000000000000000000000000000000000000000000000000 := by
    simpa [Nat.shiftLeft_eq] using single_fact hcM
  exact closed_19 c hn hf1 hf2

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1.result
