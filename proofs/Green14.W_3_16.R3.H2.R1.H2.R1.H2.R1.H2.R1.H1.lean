import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Proof of Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @GusEllerm

/-
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H2.R1.H2.R1.H1` (single unequal reflection pair at p = 17).
Lane-parallel bitmask unit-propagation engine with mirror folding adapted from merged
`Green14.W_3_16.R3.H2.R1.H2.R1.H1` by @bigdegenenergy / Michael Siebert.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1

def P0 : Nat := 16
def F0 : Nat := 0x3fffdffffffffffffffffffffffffffffffffffffffffffffffffffeffff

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
private theorem closed_16_0 : ClosedState 238 (0x440000000000000000000000010000, 0x20000000000000000000000000000000000040000000000000000000) :=
(br 85
(k 6 17 0xc11aa0d51941c88f1825c85c8618ea22c678d7244304459921ae588608d52d42c4df0498c31d49b0b93143649f0c118a24c5c8df1ae2c46a8e1284304b30c116632c4a8d518a384b7)
(k 8 29 0x8d344708b317a3645486f0d13042f46693e18e3c85b8d928462817a39996304638d929435ccf0458a31a22cc851962bc5e83787319e3285b93e0cf26c45942182538c51f46480d926cb71a222ca119a324d50c9186224388e10b72cc33c648f6294638c52fc32c508c937c152324c30cb19e5089f182314688cd20418a428af0f6254618cb1a231c30ca52ec2f46c8af1a2324668bf0e11823549b0de284629721022945e87b18a33c648d50bd1e4658d923c364658cf11e1dc5386c93e324708658c922c5d8c52d42cc618b70c91f43c89b17e3342cc619721925e8688e1172508c70c337c5d8cb24c1ae518b71aa244528bf1b2304648df0a52ec5a96218232c3846096e1f46285b91629c6b89f1621b23d8df0d71963044d9461625d86f8c11b2648d125c24c3445c89316a2344c8d51b22f8cf0d71862d46a8c722c5b8678b72846f8618c10be35c4c966314ad))

set_option maxHeartbeats 8000000 in
private theorem closed_16_1 : ClosedState 238 (0x440000000000000000000000010000, 0x20000000000000000000000000000000000000000000000000000000) :=
(br 78
(k 5 14 0x708d719e284688d919237c6a8b51961aa364468df18e2cc5d8b116a3846b9562941d4a3)
closed_16_0)

set_option maxHeartbeats 8000000 in
private theorem closed_16_2 : ClosedState 238 (0x400000000000000000000000010000, 0x200000000000000000000000000598004aa155402000000000000000) :=
(br 66
(k 6 14 0xcd1aa17636c669821262246994a11e2d45f8d518a588738c117636c6a8a538c36c5f8699ce38c5895a15a3346a8e330c182669a215a354608d117e6382b4d318e344609ba19a3041824789b18a698d11ba648cb)
(k 8 23 0x479823544d8bf1622ec6186995a374e70478dd11230c538bf16239cd319a2e4719261d23545687497617639cb10548db24c9716a30434ce317252839cc11d22b4304a517e08f39cb51aa2e47702ec4f89b3044494a1ce34c7919e3a45f86796a2e42d4b11b6354619960ad1aa7389317e2ec162224e73046e99219e24c6183a46718234cb10cd1c62e4568cf12e528bb31c0e3294408ad1621623b8db34c608dd1aa0e21a4408e317e33c608dd31c648cd22c1a65a8c10dd0d60d4238cf0fa38c9f1b6334748930a917e2d4678db31427c498bf18631cb907d172334628e31ba588d528c2d439c628b527c498c30bb15223ca51aa19633c6d972176638498cb3a41a4738bb33439c6986b1b63145c8cd2c4648fe1163745c84f98236c748c3176324668608c72b4d1))

set_option maxHeartbeats 8000000 in
private theorem closed_16_3 : ClosedState 238 (0x400000000000000000000000010000, 0x200000000000000000000000000598000aa155402000000000000000) :=
(br 94
(k 6 15 0xb91ba2c4718ad1a2136334688db1c6608629963a434c34cb10e238c658c71e428c4f89315a29c6689b172314658d11d24b8658c31522944f8618e31ce4d8a71b65a8478770be18c748e3126344c9)
closed_16_2)

set_option maxHeartbeats 8000000 in
private theorem closed_16_4 : ClosedState 238 (0x400000000000000000000000010000, 0x200000000000000000000000000598000aa155400000000000000000) :=
(br 61
(k 6 18 0x2b47488913627c399a60c534cdd0c539c1b63a4ad30c12e26c398e71ba27c718bf34c638db1a252836c628a513e32cd31c63447497a2c45c82b4d33240a53a46192639ccd)
closed_16_3)

set_option maxHeartbeats 8000000 in
private theorem closed_16_5 : ClosedState 238 (0x400000000000000000000000010000, 0x200000000000000000000000000590000aa155400000000000000000) :=
(br 107
(k 6 18 0xa7162698c71a22ec34c5a8e715a3445d92e22c4d8db0c729412e23c618e71763146e9a631c790448b52b46590a324294830c716a204368a717639c748db28c668cf)
closed_16_4)

set_option maxHeartbeats 8000000 in
private theorem closed_16_6 : ClosedState 238 (0x400000000000000000000000010000, 0x200000000000000000000000000590000aa155000000000000000000) :=
(br 70
(k 6 17 0x15a374bf1362c4398bb0e7324d307492639c3a88512e668b90d319a3a4b50358cf136429820e7334679aa0f61ac6a8a516a3345f8749621d25c8c1176638698b91a236c749ae18236ccb)
closed_16_5)

set_option maxHeartbeats 8000000 in
private theorem closed_16_7 : ClosedState 238 (0x400000000000000000000000010000, 0x2000000000000000000000000005900002a155000000000000000000) :=
(br 91
(k 6 16 0x344891921f4538d70f6398b10a517a16c6d8f21546a99a1123a4668d11ba6386287719229c448dd0d51a233c6e936608bf)
closed_16_6)

set_option maxHeartbeats 8000000 in
private theorem closed_16_8 : ClosedState 238 (0x400000000000000000000000010000, 0x2000000000000000000000000005900002a154000000000000000000) :=
(br 72
(k 7 20 0x214739a633439cc930418a698dd2b421473946176374d110622c1ac5398607b14630c528c51ba698cd1ae2dcbd0cd2e4344618551062ec4598e0e73044f8c30e22dc3485a97a2b4e30e335474828ce71a627c3d8b71622b425ce90c111a3e89b0c713e5c8bd186658cf)
closed_16_7)

set_option maxHeartbeats 8000000 in
private theorem closed_16_9 : ClosedState 238 (0x400000000000000000000000010000, 0x2000000000000000000000000005900000a154000000000000000000) :=
(br 89
(k 6 15 0x5d8c71d219a4488d1ba1ce698122739a638c6d8e917624cad1aa2e43245b8e31b6374c10d318635c6a9960cb15a6986e98239c518db1c62e44897a1a628c448c712639cbf)
closed_16_8)

set_option maxHeartbeats 8000000 in
private theorem closed_16_10 : ClosedState 238 (0x400000000000000000000000010000, 0x2000000000000000000000000005900000a150000000000000000000) :=
(br 74
(k 6 19 0x688dd19e3a43a88116a35c5e83391a1ce528b90b32fc39cb731c1d25e8e70e91862a46496e2eccd1aa17a6d8e3)
closed_16_9)

set_option maxHeartbeats 8000000 in
private theorem closed_16_11 : ClosedState 238 (0x400000000000000000000000010000, 0x20000000000000000000000000059000002150000000000000000000) :=
(br 87
(k 8 21 0xa92543b8c51ce3043346089b1266a8618e72443147488518639c6a89b12a2ec658db0e91b66091a1ba3a436c6099a344374c52dc24c718dd1a6314488698db2343a4d50c532c314bf1a24b8344b71aa374718d30d11ce2ec629821a230ccb29412e608cd1362cc6987b1a236cbd06a99a3746386a87b126314658c72343349717a5c8488d117a3a45b9ae0cd39c5d8c3106234304b70ee09b1026691235c5c8599ba2fc628d11a664831ce91ce3246a8751ba38c2b87488f196618cd1b61b65e86e8db294b5)
closed_16_10)

set_option maxHeartbeats 8000000 in
private theorem closed_16_12 : ClosedState 238 (0x400000000000000000000000010000, 0x20000000000000000000000000059000002140000000000000000000) :=
(br 76
(k 8 24 0x10a39cd312a34428c3e88912a244528d138c176519261a2638d509311a1dc628bb29c1ba38c628891ce518d52fc304cf0374931ce698c71a2568374739461a631cad1aa304b30d316a2ec39cc1116374689920d516633c6e8c724ce90cd0dd24c3b85d9ce19a528ad17e5b8374d31a229c334738d128c2f8e916a2cc6497a08d1ce699b60b316a36c718ce304b90c919a31c468668b9192214548b32fc528b5073946698699b60e7304bb0b31922d44a8db1ba748448d12dcaf0568e934c668b71721a65182f4569a65985e9ba36cd7)
closed_16_11)

set_option maxHeartbeats 8000000 in
private theorem closed_16_13 : ClosedState 238 (0x180000000000000000000000010000, 0x20000000000000000000000000410000000000000000000000000000) :=
(br 83
(k 5 11 0x24c618e30ee1963445b8c334c34cbb0d51a22e49f19e324598c5)
(k 8 24 0x68833c658a3204688a117a224cd0558bf344628cd19230cc10d125c3446993a1822e4658c50c12ac34ca11aa4f8629c609f314618c91a663832cd11921f44e8b917a30c5f8e32dc2645e87f0b90d519e2f49912e4d8bf1c630c639760e326c31c658d125c5285e8f63144384789b27c38c991721a6608698c71c6508ad0bd1c65196a0b7186639660ad1421c44f8c516a1d46785a93a638d71c658834c2d9221664d83244c87b13a678e3166314810c52ac5f89705a98e314c10e32c45b87197657833c5b8bb33419cc70cd18e2843793a19a31c5895e16e688648b115e2cc4c96a38c1c61fc5d8bd30c5a8c91a2608d72542bc324c70c715e4e8a30cb18a588b317a2fc2745e8a31a616c4887b18a5a8c32343143d8e316a34c688cb0cb2345286687512e2044c8a5162354930334d324c628e32e42bcc10e328c6b86b8cb1a66186697a1a23346a8d71a65086297e13230c5e8d52eca9))

set_option maxHeartbeats 8000000 in
private theorem closed_16_14 : ClosedState 238 (0x100000000100000000000000010000, 0x200000000000000000000000004b0010000000000000000000000000) :=
(br 102
(k 5 17 0x3e84e9361bc478931d632c6c8b316a34c6885a8d111e31c728cb27c2fca50931aa518598a530427cbd)
(k 8 25 0x22c3e8d51ae0fa35cb915a2fc4c86b8b11321f44985497e13a35caf0c72b4518b31ba0811fc498b11526a9d626c2dcd90dd1d61ec5b8cb0d91aa588db2d43ac3a8891b22d4588b71961b2354951ae6186c8a918632c5f87316e6885688316a26433c9b0b11dc658db34c2cc488b916e15a2dc5c98e0ce374698b31b65a8759a24f84a86e9b22fc688d30d31a22cc658db2d409622cc7354a70689b222c6e8b91a6354658bf1b60a734c6b8b91ba354758c31962c46d96a33ca50b110e2443d8730a622c378950b732c568d116a2e44f85f94a1aa31ca71ba364759ca19e374458330b92742382fceb1ca518a513e1ca3ac6d96a35c6197a17e34c6e8b30ca1d42fcc712a1ba33ca71062d46b8678a730c1066b8b31d636c6989b19e3949f027cd935c3e8eb15a2fc6d8950ee24c728cf294146678db1ba35cbd0cf2bcc1))

set_option maxHeartbeats 8000000 in
private theorem closed_16_15 : ClosedState 238 (0x100000000100000000000000010000, 0x200000000000000000000000004b0000000000000000000000000000) :=
(br 100
(k 5 16 0xb318e468a517219e4c8d10cd26c394a70cd2b45e8d718636c29c368c30fa1cc668af136608b7)
closed_16_14)

set_option maxHeartbeats 8000000 in
private theorem closed_16_16 : ClosedState 238 (0x100000000000000000000000010000, 0x200000000000000000000000004b0fd0070191120000000000000000) :=
(br 63
(k 5 9 0xd90eb3944389718e097116548d932c5b8658629d62dca70a71d6204398a311a394a5)
(k 8 20 0x5686e8b90d93945f8c21962b4518db17e6283ac5d8921ca3a85f8eb32ca902fcc51ba4e85597a1365d85e95e1dc2e4930bf2a43145e92a5b83ac6c9522ec3643b8bb12a5b8e515a5283acbf03c97a5d82fceb1761c46294a1d6364b70d918a2dc568eb3943946c88128ca70629d63645f8758dd1b2728a70dd1b217e559461ca3642e4cb0b73aca92343145384a926394558b731c14e2bc8d19616c4d8bf0791ca1b24b8cb2f425c758bb12a528ad0970c52944d8bb2a46398615225c3749b1b21525e86294a30c30c5f89312e5385f98e18e2fc9d30417a314528a312e2fceb1821824e85395a0c51522bccb1262e460854897374759ca09d1722fc3c8a9394b70a91766184798e3e83740d0a90e21dc6c8b70d22745189b2f4568c50c51962dcaf0dd2ec364c10c51d623c3e8dd15a6186e8c51ca2dcab0cb31c8b))

set_option maxHeartbeats 8000000 in
private theorem closed_16_17 : ClosedState 238 (0x100000000000000000000000010000, 0x200000000000000000000000004b0fc0070191120000000000000000) :=
(br 100
(k 6 14 0xdb0492744b81ca2495e2945589d22c608a317618a61830ce51822b46d94e11614e468bb172274c70af18e2e46587d0e625c538bb1ba2f4b7)
closed_16_16)

set_option maxHeartbeats 8000000 in
private theorem closed_16_18 : ClosedState 238 (0x100000000000000000000000010000, 0x200000000000000000000000004b0bc0070191120000000000000000) :=
(br 106
(k 7 19 0x1b2578b90c325c3e8ab17e31c4983a87d2747286389715636c648fe1c43644e8ab0fa2e46d91a1ca3ac4a8dd0fe3245c8c711a538578c31b229c6d8bf21c30c468c513a5285686f18a184478a717a2e46e9521862ec4b89b1b6374558a71ca1765489d18e1c48b)
closed_16_17)

set_option maxHeartbeats 8000000 in
private theorem closed_16_19 : ClosedState 238 (0x100000000000000000000000010000, 0x200000000000000000000000004b0bc0070191100000000000000000) :=
(br 65
(k 5 12 0x1aa2bc558950fe324458c30c717e30c6a8cb12a1aa548a73ac6086a8c73643646487d17e374b7)
closed_16_18)

set_option maxHeartbeats 8000000 in
private theorem closed_16_20 : ClosedState 238 (0x100000000000000000000000010000, 0x200000000000000000000000004b0bc0070191000000000000000000) :=
(br 68
(k 7 14 0x578bf14e1f46198e17a3143488715a31cd905b8a711a6c94a0ca15e4a8d918e1b21bc4188717e538c530431432c5e9922fc11c4b8bf12a2b45e8a92bc3245386f152156658971f46c86c8872946e9ca1ca31c3e877192374d5)
closed_16_19)

set_option maxHeartbeats 8000000 in
private theorem closed_16_21 : ClosedState 238 (0x100000000000000000000000010000, 0x200000000000000000000000004b0bc0030191000000000000000000) :=
(br 90
(k 7 21 0x2bce51b21fc479961ca3ac6c91a1863a8a91ba354374578b705f25c4e8691aa3acbd0eb1ca364448470e61bc4187b12e324478d529c6d830ce51b21cc6e9761d636ca30db2e432c5d87f07111a354a71d62dc6d94a1b23ac6d9821961f45c8c515236cc7)
closed_16_20)

set_option maxHeartbeats 8000000 in
private theorem closed_16_22 : ClosedState 238 (0x100000000000000000000000010000, 0x200000000000000000000000004b0bc0010191000000000000000000) :=
(br 89
(k 7 18 0xc90c7192314ad1b21b23946483a8c9304950d91ba408578cb18a448728d918e1ca6496a0932343a8ab1061c430c951126a8db0ab1ca31c9d0b51d6374bb0af1ca31c6a9461b62246c8c10e53246194e1b63546488d13a5c86e8e51b20b91e46393a5b8628c716e30cbf)
closed_16_21)

set_option maxHeartbeats 8000000 in
private theorem closed_16_23 : ClosedState 238 (0x100000000000000000000000010000, 0x200000000000000000000000004b0bc0000191000000000000000000) :=
(br 88
(k 7 17 0x578cb0ab1ba2f4274568dd3242bccb22c4b8a51b62fc3ac658bf2a422c388a311232c7587515a294628bf1526182fc619d628c638d51f41ba30c950af274528971521fc518bd1b218e6a8e51b65a825c6198e3945f8d91b65b85187312e364b9)
closed_16_22)

set_option maxHeartbeats 8000000 in
private theorem closed_16_24 : ClosedState 238 (0x100000000000000000000000010000, 0x200000000000000000000000004b0bc0000190000000000000000000) :=
(br 72
(k 7 20 0x7d186314314618648c52343e89d394758588cb2fc08b32ce51d652831c6288f3945b8eb29c518bb15a0e511a17c0d1462b4639b217e2346286f14625c6488f1562b4539721b22e43e8bb15a2fc114e50d918e468eb2a42942fcc31161863888d12e0bf2946294e2a45c9ba15e3144585591a3745f8b91b26a82ec638b118614c5c9960d53946395e2ccb50dd12e3641d4b914a2ac378bb0b31066187f0af2d4c1)
closed_16_23)

set_option maxHeartbeats 8000000 in
private theorem closed_16_25 : ClosedState 238 (0x100000000000000000000000010000, 0x200000000000000000000000004b0b80000190000000000000000000) :=
(br 102
(k 8 23 0x1960bf2cc568cb24c7585f94a13a1fc1c44e87f244418c915e18e4b89514a1bcb70f63543145d96a16e3246a8fa17e2b46a952126364658598de0759662fc0d0ce1ccb70b72bc4383689d1ba3ac529ca0c21445c88709e1d4328a50f63647592a10e2dc2098e3541844a8911aa548658fa0f65a84e9924685f8511d62cc1fc438ad15e2fc930eb1665b87117611a6c84a9922a49b026c9d126364b717623c348d51d62fc5487d2f412a3942a96628c758579561ac528831922745e8bb0fa25c549820638e53242f88310e578639b23042ecbd1ba2fc89)
closed_16_24)

set_option maxHeartbeats 8000000 in
private theorem closed_16_26 : ClosedState 238 (0x80000000000000000000000010000, 0x20000000000000000000000000530d800301a4968000000000000000) :=
(br 76
(k 5 11 0x36c3a8af1265c8a90772b45d85d97e17e2ec358930ee628ab)
(k 8 24 0xe232c5f84b8cb1b62bcb90df16e31c4b8b515e608578c118e2f45b9920db32c648bf16a2e417e498e512e5787294a408294cb1922bc568b91d62f45d8758bb17a628498c931c910649962f4618510a62e469830c7584b0da164288db1ca1e4468df32c6486324c32c5e9763745f8488972bca90cb1822d4698498bd1ba5486e9ca17a5c8db19251825cc114a23436c4997234c0c90c6314cb394910c53ac2b4498db11a1825c86592237c6e95218a3946f8bd1d64081e4bd11a2443b8c91261d6324e51b65194e0ab1462946388d32c0eb3047d146334468df29c3ac358af15630c6f8cd2b4314728af1be32cb90ab18637c5a8b91965f8618cd19228c5c97a17228c538eb17a294db06f9822e46d8c93748709318a2e46d8bb1ba33436cc70629962ec638cd1ba548668db3ac176658dd1be2dc638733042ec6097a1be29c3d8dd18e3345a87d1825186d95e34c9d))

set_option maxHeartbeats 8000000 in
private theorem closed_16_27 : ClosedState 238 (0x80000000000000000000000010000, 0x20000000000000000000000000530d800301a4960000000000000000) :=
(br 63
(k 6 16 0x4b9722ac5d87d2f46385d8db32c19637c5d85314a5c86b0fa518cd07b1823ac274cb14a7282a4618b932c6289908716e5e95a2bc1522e4cb17a5a85e8e50cb2a46d8668bd37c17a3a8cd1d636c5d946538c9)
closed_16_26)

set_option maxHeartbeats 8000000 in
private theorem closed_16_28 : ClosedState 238 (0x80000000000000000000000010000, 0x20000000000000000000000000530d800301a4920000000000000000) :=
(br 66
(k 5 9 0x758db1322742bc608991565d8639465f8398a31861ca36cd319a538cb)
closed_16_27)

set_option maxHeartbeats 8000000 in
private theorem closed_16_29 : ClosedState 238 (0x80000000000000000000000010000, 0x20000000000000000000000000530d800301a4900000000000000000) :=
(br 65
(k 6 16 0xa932c6f832c6f98230c7598a2344c85499a19a698304cb1be34c668ab1322345295a36c152658bf132334408759b65c85d8a91be3346294e0db18e568a316e30434ca732436cdd)
closed_16_28)

set_option maxHeartbeats 8000000 in
private theorem closed_16_30 : ClosedState 238 (0x80000000000000000000000010000, 0x20000000000000000000000000530d800301a4800000000000000000) :=
(br 68
(k 7 16 0x8318e3942ec6e97a05a90e24c6f88d16e638b910212228ce507518a20c619526582046e8cb2a43345d9ca19a5e94e15a314258b714e32c3b8bd32417a3f8dd12628c4186e8bd21c394991be324db0c518e2ec6d83f875394ab)
closed_16_29)

set_option maxHeartbeats 8000000 in
private theorem closed_16_31 : ClosedState 238 (0x80000000000000000000000010000, 0x20000000000000000000000000530c800301a4800000000000000000) :=
(br 104
(k 7 16 0x1a62dc6d8911d61d6304488bf1ca3246294e10e548698cb13a2245a8db0c62a4648fe16e418990bd0d62344c8c917e10e638228c129c1fce528c2fc6487d18a2a42fc519821fc5b9260a52fc438c913234c5b8b51ca5786688d16a2f4698890892442f4528c711224c488bf28cab)
closed_16_30)

set_option maxHeartbeats 8000000 in
private theorem closed_16_32 : ClosedState 238 (0x80000000000000000000000010000, 0x20000000000000000000000000530c800301a4000000000000000000) :=
(br 71
(k 7 17 0x3ac394d3156146394d10c536c0f22245287316a324d31ba334728c52f4122304a90db3945e8728e2182688609d65383a8629121e43f8db11a25c488b916a33436c528c92a4759961ba18a344751b62a4648332fc1466d88515e24c628cd196324c305f99619c648bd0a91461d4698bd1926085f8c92d43045e8b525c34c3187b2b43246d8cb146418cd0c930cc7)
closed_16_31)

set_option maxHeartbeats 8000000 in
private theorem closed_16_33 : ClosedState 238 (0x80000000000000000000000010000, 0x20000000000000000000000000530c800101a4000000000000000000) :=
(br 89
(k 8 21 0x65837c9124c3c88d1b626432c6f9721726e8a90d114e2d4548991ec32c2888d0fc1a2658a31722d46287b06e89d32cc71a40fc688db13237423428c290aa3486b0d119634c6d972324110628bf1724686f9260db2e49909937428ca907e3242706d94629c4e8c92f41a62f4468a917e31c6494618a36c639be0c928c6f8b5152428698df29c28c6d8870de658dd20411a31c5f8dd17a6f8cb1d6618488c319234c4c86997a3acb706d9be394658c71920be36cb50af1be2fc910e534c5e95a18e34c728df0db1ca5a86f8b52f4ab)
closed_16_32)

set_option maxHeartbeats 8000000 in
private theorem closed_16_34 : ClosedState 238 (0x80000000000000000000000010000, 0x20000000000000000000000000530c800001a4000000000000000000) :=
(br 88
(k 7 25 0xdb19233454830c6d98a2b432c810c64982a4c10ce438df1ca1923acaf0c32e4314304c714a324428cd11a2bc5c8db20c182628ad25c32cb70c315e4c837ccb1d62bc9d17619630cdd0910df2a4568dd1ca1ca37cc70df0d65d89d2cc33436c6e9521824b8b90db3ac3ac7296637ca70a91ba3146d96a14e2b46e8db18e3145986e9762745a97a0fa23c728cd1062bc5a8c51b668820cc10cd1ca568b50c532c6f8619ba264394b31a22ecab)
closed_16_33)

set_option maxHeartbeats 8000000 in
private theorem closed_16_35 : ClosedState 238 (0x50000000000000000000000010000, 0x20000000000000000000000000780040000401800000000000000000) :=
(br 100
(k 4 10 0xd20fc5385512a30c598c11b217e304ab)
(k 8 27 0x2fc6f90a3641e46f8db25c3e826cb91fc3b8d50c11be25c618750ee2c46c8db24c0fa5c86d16236c6f8d528c1425f8d71b62f46187d0c31fc730b51323d86f8d716a1f46d8d91862fcab0c517a2ac9d05f8b525c588d71aa2dc6194e1422f43e8db1be2745a8a70a12ac9f0b71b63643d8d72a42144b8b51622743049906189f3045e8df24cbb0b512e2f46c8bb18a36c284ab22c26c5487917629c4f8b512a28c4589d1b25982e4d71b63146185c9b21865985c8b32a46095a0c12ac304ad1be17635c9d04a98237cb31aa468598df0f630c5c8d71aa688398c31b23445d83f9721be598a31522c42845c8b716a234ab2bc1be5c87311627c6a8b50f629c2d4459561724e8b307d15a2cc4588518a37c5596e1ae344599621521ec588851565790e1be304304629622b424c6d87911a2b4491aa1b62e4ab1421424e89f09f2a430437c7512a2b4459661aa5384f8b334489))

set_option maxHeartbeats 8000000 in
private theorem closed_16_36 : ClosedState 238 (0x50000000000000000000000010000, 0x20000000000000000000000000780000000401800000000000000000) :=
(br 102
(k 4 8 0x30cc10e61b6568589563544e8d1)
closed_16_35)

set_option maxHeartbeats 8000000 in
private theorem closed_16_37 : ClosedState 238 (0x50000000000000000000000010000, 0x20000000000000000000000000780000000401000000000000000000) :=
(br 71
(k 5 15 0xaf17a3346d8990db2b45d8b31b21762b46b8b93042e4b50db27c1825f8b932436ca707112a24cd1)
closed_16_36)

set_option maxHeartbeats 8000000 in
private theorem closed_16_38 : ClosedState 238 (0x50000000000000000000000010000, 0x20000000000000000000000000780000000400000000000000000000) :=
(br 72
(k 6 23 0x608df12e254628a10c11943983989535430c5b8921be5688f0a12d4688499321421cc6a8b51922dc478b329c1cca919a1664e8d90a114e6b86f8bf12a364628d72c42dcaf)
closed_16_37)

set_option maxHeartbeats 8000000 in
private theorem closed_16_39 : ClosedState 238 (0x50000000000000000000000010000, 0x20000000000000000000000000780000000000000000000000000000) :=
(br 82
(k 5 16 0x5c8871122b45588d16229c3d8d51921722acbb15e334688b5)
closed_16_38)

set_option maxHeartbeats 8000000 in
private theorem closed_16_40 : ClosedState 238 (0x40000000000000000000000010000, 0x200000000000000000000000007981003e4098000000000000000000) :=
(br 62
(k 7 15 0x628ab0fe2a4408d738c4689319e19e3245588d0ab19e488678e31565f85e8bf11a28c548d71b64486d8cd27426c458bd14e2a4a532c2fc668a31ba1d4638a718a36c32c6d97a30c3242f8950de3146d8bf38c33c718c31b6324a530433c5f88b18e36c1824993635c718a50db2f4d5)
(k 8 21 0x3146d8638db2344e86e97a18e36c2f96218a3247f0bf1cc5286c8bf26c136294bf1b6314718b12a46b82f4dd10e36c6289b1ae53833cbf1261c46d8a70e62f42f8c714a35cc30628c917a38ca906488f1c6548c510e2bc6b8cd2545583246d2343345e8c511e29c6792217a1b46493a31c14e21c6297a2bc558628bf33c29c4e88d116648d728419e618c917a1ec6b88f10e2ac2a4678bf26c35c8d14e19e31c5594252828cc914a2343f8bd14e274244378c52a4156648a914a508558a924c6d85e9ae449961ae32c668508bf1c628cc50c529c29ca50fe3245e85284a9462acc30dd17e35c30ca519a548538ab0c33345185f1c60c533c719422f46e936608658c117a2745f8b11c615e22c6c9361ae548498ab1b6508508db29cd5))

set_option maxHeartbeats 8000000 in
private theorem closed_16_41 : ClosedState 238 (0x40000000000000000000000010000, 0x200000000000000000000000007981001e4098000000000000000000) :=
(br 93
(k 6 14 0x18a29c5e8630e238c6d8648e32bc6b8dd0dd0e249829cc111a254648c530c30c7187115e3749b08d1ba35cb1)
closed_16_40)

set_option maxHeartbeats 8000000 in
private theorem closed_16_42 : ClosedState 238 (0x40000000000000000000000010000, 0x200000000000000000000000007981000e4098000000000000000000) :=
(br 92
(k 6 14 0xd51c63742a4bf0bf1f46386a9ae0b626c5586f0fa314638c130c23c5e8bf18e2846e86f2942f49d192186186608611aa5d8b1)
closed_16_41)

set_option maxHeartbeats 8000000 in
private theorem closed_16_43 : ClosedState 238 (0x40000000000000000000000010000, 0x20000000000000000000000000798100064098000000000000000000) :=
(br 91
(k 7 18 0x1422445f8af32c628e31ba0cd1aa4d8bd1c61c64887192a274498bf2e4172558a11b61426a88b0e324c4384e97a1fc679b217e142364378cd19e2349b06319a31c6c8cf24c4a8db17a38cc10d917e374608e32a42fc4596219a2bc468c730c304498d50b2284588dd1c62346d8609865383048d156374bb)
closed_16_42)

set_option maxHeartbeats 8000000 in
private theorem closed_16_44 : ClosedState 238 (0x40000000000000000000000010000, 0x20000000000000000000000000798100024098000000000000000000) :=
(br 90
(k 7 18 0xd917e2bc448d514a31412a374d926c458b106c96e3046a9c61ae33c588d50cb0fe609562ec6d82ac4e9962ec538d914a33cc902b94a2543e8c91c62bc5f867095136304b71b6618648cf0fe26c718a517e3646d8c32a41aa718d91ae21c648c31b62ecb9)
closed_16_43)

set_option maxHeartbeats 8000000 in
private theorem closed_16_45 : ClosedState 238 (0x40000000000000000000000010000, 0x20000000000000000000000000798100004098000000000000000000) :=
(br 89
(k 7 24 0x718618911c6498770bf2f43f87111e22c24c3b89508218c5e8d71864685b962182448608e31b635ca90c31b62f43386e8ee23c638d72e45786b88d1161c4678bd32c1ba2fc5e8db1565b8cb2743044a8cb19e2e44e8a93642f4718cb12a36ca30609522544585518e19616c3d86719a31c5f98628c558b93242246d846986324a7033c910fa16c558d911e1dc468891ae36c5e9961363745e8913045f8a713a5a8678b11ba36cbb)
closed_16_44)

set_option maxHeartbeats 8000000 in
private theorem closed_16_46 : ClosedState 238 (0x40000000000000000000000010000, 0x20000000000000000000000000798100004090000000000000000000) :=
(br 75
(k 8 19 0x10e35c578e6314cb0bf1962ac628dd364374930a10a13543147d11217e4e87f1ae7181ba35c0d3643544d8a11227196a0b7334448b118a3646e9b60b532c668bf17a3746d94a1aa36c6e94e15e2f4498891965d826c730db38c38cb70c62ac38cbb0bf1c632c5087f14e4998214a3746c8c517e1ba5e8d528c33421c558cd1c62f4528d732c288314d91125184d8e30fa29c319821c65d98618a2ac478bd08a186314478b513a2ac314a132c668dd0890c63745f8b1304c90609c623c26cbf17a28c6b8609861865286b8c32d431461976324b9)
closed_16_45)

set_option maxHeartbeats 8000000 in
private theorem closed_16_47 : ClosedState 238 (0x40000000000000000000000010000, 0x20000000000000000000000000798100004080000000000000000000) :=
(br 76
(k 7 20 0x609ba3546b8608c51262747d1761822eca51221b65a81ba6b94626c498bb16a5c86a8931ba2a45a8d92bc15e244d716a24c468d92cc18236c9b14e2c43987f1162ec578931223645996e1ba2345d8b31aa244718a531c36c528c118a2c46c8bb33c28c6d835cbd16e24c7d0d718a468c719e2bcc30679662e46a8a70cf28462857986364c909b18638ccd)
closed_16_46)

set_option maxHeartbeats 8000000 in
private theorem closed_16_48 : ClosedState 238 (0x28000000000000000000000010000, 0x200000000000000000000000005c0008000100008000000000000000) :=
(br 82
(k 5 14 0xcb2f46e8d30fa2642ac3d97e3ac5c89f0b917a548d50d52d4374b1)
(k 8 25 0x17a2c4911a635c4b8d50bd0d235c8913617a30c990449162443a8b71b228cbf0cf3ac1a25889914636428cbd122354950558910ee2dcb119e2646a8fa0932fc4b8770fa3443646895e26c344891ba33c35ca31aa34c9d0af19e3444d8a30bd15e26c688912542bc5e8910e46a96a1263646b89916633c6a8c327c2c42589319e1d4488d31aa3741d4af1561a234c498d51ba33c890d52cc2bcb5196428658c317e2dc30c5596a1c42746a9224186e8156489a6428830d3224578d505b97e34469899274244688831aa30c4c92a27c27cb316a5c85588316e2245886f1a628c5f8b5196374bb06c8e61b22f4311ba17a2c4559720951722bcbf1ba35c8916a33c33c6b93e5682dcb11462ec568568cf21c34c488bb1964289513230c2bc3b8531765a8d70b53546c810e489a619c578ad2e48108312e3ac588b50d21dc658251ae3642e49d0cf2b45e95219e20c5f8971ae34c5d8d50d32cc5a821c852e4a7))

set_option maxHeartbeats 8000000 in
private theorem closed_16_49 : ClosedState 238 (0x28000000000000000000000010000, 0x200000000000000000000000005c0008000100000000000000000000) :=
(br 63
(k 5 10 0x4c8a914a3ac2cc518ad1263ac6597a30c19c5e84114a2b4b905297a214b5)
closed_16_48)

set_option maxHeartbeats 8000000 in
private theorem closed_16_50 : ClosedState 238 (0x28000000000000000000000010000, 0x200000000000000000000000005c0000000100000000000000000000) :=
(br 99
(k 3 5 0x22c3386b93a172528b5)
closed_16_49)

set_option maxHeartbeats 8000000 in
private theorem closed_16_51 : ClosedState 238 (0x28000000000000000000000010000, 0x200000000000000000000000005c0000000000000000000000000000) :=
(br 80
(k 6 18 0x658d51261725e86e91229414a658d52bc6b8338d71221645e98626c2e4b31b20872f4688b931c162618a31ba3546396a0f231c5c89d29c3646b8cb17a5486886f1022c46e8b52b4172158931661e4d3)
closed_16_50)

set_option maxHeartbeats 8000000 in
private theorem closed_16_52 : ClosedState 238 (0x20000000000000000000000010000, 0x200000000000000000000000005c842004980c104000000000000000) :=
(br 69
(k 6 15 0x1b2628bb0a315a2ccd705e9ae1cc488e10eb21c698672fc60824c5e98a20c488c91a2304598e131c618518bf1022c41d8588bf274418d717a678528d71c23446c9b60d928cdd)
(k 8 23 0x628931363c8d111e1c2428a11920d7136324792946e85689b1a22844785b8e11a2264478b114a2f4eb1b63749d0e11ba26c528d709b19e6485e8dd2cca30dd16e16e1b4990b7294d30558eb2f4528b10b715626c479923745086b95a33c910a111e35c56856966384c70a509e19c5e88f0d3274648c50f631c7082b4b71ba34c508cf1923846392217a3146b836471274374a5192384a32fc618638d314a1d411e21cc52fc3acad1b60bd24c528a31b65082dc9b1a6648c330428c3ac5093a2b41a26b8cf244314bf05f98a3246898e34c31c4e8eb1462fc558d32946e8c30c515a1bc678d118634cc1204162628cf18e30427c488cf18231cb706098a2dc3a8c32fc364dd0eb18e5690610a26c61826cb714630c6389f1e42c49d1b609d2dcc917e0731e44e95a374608d32ec2ec176758c71363844193a0eb2dc56875244438d31ba2842ecbf06397e2ec6285d304b9))

set_option maxHeartbeats 8000000 in
private theorem closed_16_53 : ClosedState 238 (0x20000000000000000000000010000, 0x200000000000000000000000005c842000980c104000000000000000) :=
(br 90
(k 6 20 0x11e34458873136384d910a2846d85f8a11a2528509863242dc688b11862ec2f89b1925e82f4eb186374698518c317e508ab33c102518c11b6598648db17a23c7f0bd14a2645f8a11b66385586c96e36c648cf2b4374b9)
closed_16_52)

set_option maxHeartbeats 8000000 in
private theorem closed_16_54 : ClosedState 238 (0x20000000000000000000000010000, 0x200000000000000000000000005c842000980c100000000000000000) :=
(br 62
(k 7 17 0xb10e120c4c8c114a2d4688678d71748504d106294698b5186304a102e8ad14a758b518235cbd0d30a3294618e116a17c4197e1822b45e9720912145e8bf0b531c1562644f90a6996e06b9d6568b70b72442fcc11a230cc905b8bf34cdd06b90a284db)
closed_16_53)

set_option maxHeartbeats 8000000 in
private theorem closed_16_55 : ClosedState 238 (0x20000000000000000000000010000, 0x200000000000000000000000005c842000980c000000000000000000) :=
(br 68
(k 6 16 0x872b4418a11c26385e8b514a3445d8bf18a31c708d73643642f8870fe2cc5d8911a226c3e8b116a5181165f9b26e8cf06b8d11ba5186e96e2e4d3)
closed_16_54)

set_option maxHeartbeats 8000000 in
private theorem closed_16_56 : ClosedState 238 (0x20000000000000000000000010000, 0x200000000000000000000000005c840000980c000000000000000000) :=
(br 101
(k 6 15 0x2fc5c8698a51a26c8eb0fe2f46085699e31434c6e89b0fe2fca30eb17223c488bf31c1d65e85f95a13e2f4a50a531c8b05284595a6c86998e1fc5e91218a20c588d317e374bb)
closed_16_55)

set_option maxHeartbeats 8000000 in
private theorem closed_16_57 : ClosedState 238 (0x20000000000000000000000010000, 0x200000000000000000000000005c800000980c000000000000000000) :=
(br 106
(k 6 19 0x16e32c678d30db1963246294a0cf16cc31722b44f86495615a5d86c8e11862845691e16e6e8658c318233c6e91618234c9d0d91c22946e86484f23c6d8cf2d416a6c8db1722ac698bb2cc688d7)
closed_16_56)

set_option maxHeartbeats 8000000 in
private theorem closed_16_58 : ClosedState 238 (0x20000000000000000000000010000, 0x200000000000000000000000005c8000009808000000000000000000) :=
(br 74
(k 7 17 0x384528d514218c6889b1921aa2c4568db1823446e9b217e274588870c62cc5689313e344eb04289313a1eceb2dc364508bf1d665832ceb17e5c85b8648c510628c599d636c688b91ba364b518615a264264b916a12220cb71ba30cbb)
closed_16_57)

set_option maxHeartbeats 8000000 in
private theorem closed_16_59 : ClosedState 238 (0x20000000000000000000000010000, 0x200000000000000000000000005c8000009800000000000000000000) :=
(br 75
(k 7 20 0x428a10da16cc50932fc5583d0fa3745a8db18e18a6c94618e3643645c94a18a4e89b0fa1a44a8dd0d92d42d4368e10fa294628952fc6d96e176254398b91ba2845a8c31ae6a8364558b727c5c8bf17626c3f88f0a11722445f8fa36c618eb32c18636c2f8911f4478950db2d45c86f13a1723845a8db2fc274b70bf2ec2fcc90c510e34c61962608d1)
closed_16_58)

set_option maxHeartbeats 8000000 in
private theorem closed_16_60 : ClosedState 238 (0x20000000000000000000000010000, 0x200000000000000000000000005c8000008800000000000000000000) :=
(br 84
(k 7 25 0x7a1444d93e1fc6488f1d6628699aa2d41f4b70eb1a63545a99e05b9a6428d93742946a9821ba6d83ac851b23146a8bb10631c6993a0c711e648eb13e1921f4b7122374ad0c918226c658eb2f41ba428bd17627c3ac6994a1fc4b8d914636ce10eb1c22dc4a8699aa374b30ad1c23543846e9661ba6986498218e354cb17a36ca10cb13e31c6a8cf16a284648bd30c34c5689d17a3743545b9825c8d7)
closed_16_59)

set_option maxHeartbeats 8000000 in
private theorem closed_16_61 : ClosedState 238 (0x20000000000000000000000010000, 0x200000000000000000000000005c8000008000000000000000000000) :=
(br 83
(k 8 23 0xb511e2644189313e3844b8db1ba6c86c89313e35cd30d31b235c6e9661a668817c378b534cb90cf16228c4a86f0ea2ec418971a22b42b4b93046185c8c1126264678c31a6384c70698b51c2374a30b53044f8d52842dc608d317630c688b90d119e5a8b30b918627c7d18e7586c8c114234c4b8c31d631ccb0568d731c3049d1c23742dc7096a354354498b91622d4d30d91ba25c609965285a8750fa2645d8db1423243645d95a1c43649d14a31c698608431765c8569c230cbf)
closed_16_60)

set_option maxHeartbeats 8000000 in
private theorem closed_16_62 : ClosedState 238 (0x10000000000000000000000010000, 0x200000000000000000000000005e090205a401948000000000000000) :=
(br 92
(k 6 14 0x1664e8db1ba26c37c6e9463543546f8a71ba196518bd1b6548bf16e2b429c518bf25c3144b97619e2fc5d8b31be364c1)
(k 8 19 0x5533c4f8d31b61b4758dd0d91d66286f86c8cf2746983a8d52a4438c90d931421c678831924686a8c90d932c27c3a89b2746d92a5980cf3540d32c4d8df0ee3240cf32c6d8c90346f92a1ba25c6690e09d33c19e4e99a35425cd31ba5386c8eb31434c6f966568568508a91321e43d8df0cf2b4a71b61b64b8a30cf2cc25c518b324c6297e0d533c6c8d30cf27c33c6989b0de334418c92b434c971ba37cc10324cb1a62fc364348d32cc6e9160df254628658c929c698db27421cd5032c9f17e758df10e1f46e8d31e42b4628930ad29c6e92e19234c6c89d1b63743e9521b66683ac5693e374c12f432c508791b61d64a8df17a1b4264549263143145e8db33418a498cd1be15c328db25c1d6354548dd24c5e8df304b70bf0c52345484993a2f4658cd0bd1322fc6694e1d62744d8bd25c314b705f98a33c268bd16e3345395a374324348a937cbb))

set_option maxHeartbeats 8000000 in
private theorem closed_16_63 : ClosedState 238 (0x10000000000000000000000010000, 0x200000000000000000000000005e090205a401908000000000000000) :=
(br 66
(k 7 17 0x19e4a94e36c6297e364648a91ba19a34c33ca11ba3245496e19e2dc5f8df0df1aa548dd2e41b2314a71b62dc36c5b95234c6e97a0c9274364d3172374ad0cd1be274274ad1ba5d83a8cd1922b4328731aa2e44e8830568bf22c4a92e374698bd1b2608cb)
closed_16_62)

set_option maxHeartbeats 8000000 in
private theorem closed_16_64 : ClosedState 238 (0x10000000000000000000000010000, 0x200000000000000000000000005e090201a401908000000000000000) :=
(br 90
(k 6 14 0x5f8d329c6c8538c517e5985f8d92f42b86e97617634c9d1b617a2dc548bb1b66f8668c5166274648dd1b236c950509be364758db2e4364c1)
closed_16_63)

set_option maxHeartbeats 8000000 in
private theorem closed_16_65 : ClosedState 238 (0x10000000000000000000000010000, 0x200000000000000000000000005e090201a401900000000000000000) :=
(br 63
(k 7 19 0x6d8730d21b237ccf0d53143d85490e1be1dc4391a598971a63341b233c0d0cf3346286c8d31be5988d2b427c568a710e1e46d8c519a25c428759525b837c7b1362546a88d15a5c8628a716e3ac4b8d310a334bb05c97636cb50678bb14634c930b7214658b51be608c9)
closed_16_64)

set_option maxHeartbeats 8000000 in
private theorem closed_16_66 : ClosedState 238 (0x10000000000000000000000010000, 0x200000000000000000000000005e090200a401900000000000000000) :=
(br 88
(k 7 20 0x3ac2d8731163146993e0d33ac8719a1b22f43c8cd29c34c3e88517a548304cf14e3f8b50cd1522d4b70dd13a6d85a8db19a2dcdf0509161dc5e8db1662542547316a24c24c598ad3042dc6d952314bf0cf16e374bb0dd1b62146286694e354a307913a3ac518c512a24c5b8bf17636cb9)
closed_16_65)

set_option maxHeartbeats 8000000 in
private theorem closed_16_67 : ClosedState 238 (0x10000000000000000000000010000, 0x200000000000000000000000005e090200a401800000000000000000) :=
(br 68
(k 8 19 0x6789f19226c2a4851aa1925085993a13a25c5e8872b42b44f8b719e4a85d89715a2cc4e9726f86587506622c2e8a719e324498c50cb2ec509b218a2fc37cbb16e4c8568568bb33c5e8b316e3542b4398d51722a45997e37cc10b70df13c138d918a36c2dc79176274152498bd10637cc11aa6686f8d516e29c2a4cb1321aa2dcad0ad3041e4438db11a599a606b34c6088d12a19a6285b97e2ec2cc5b8d537c5c9620db19e6986d99a19e4286d9522e4dd)
closed_16_66)

set_option maxHeartbeats 8000000 in
private theorem closed_16_68 : ClosedState 238 (0x10000000000000000000000010000, 0x200000000000000000000000005e0902008401800000000000000000) :=
(br 85
(k 7 19 0x19e19e2dc6e8bd30424832c9511a6c8db05b8f217a354679166f86c8dd11a2b44490e15a3246d8d91fc32c5b8eb0fe24c6d92e0bd1b24d87b11a2b4438d512e2fccd0db1be1be5986a9963243acdd27451810a5f8b937c3b89d1b233c6d8a319a1fc438dd2c41be4a87f0ca22c588971822f43ac6f9aa4f86d96a19a37c5f89f172374bb)
closed_16_67)

set_option maxHeartbeats 8000000 in
private theorem closed_16_69 : ClosedState 238 (0x10000000000000000000000010000, 0x200000000000000000000000005e0902008401000000000000000000) :=
(br 71
(k 7 20 0x10a15c4911619c508b91960d44a8698eb29c4383accb1a636c679ba25c27c6d8a712a32c3688712e2844d8b92f414e658c9132176568c11d6668304cf19a36cb10539a6334508b912a5a84284f0e628c7588712e2f45a84592a36c6697e1a63344a89b1ba2f434cbf15a2e4d5)
closed_16_68)

set_option maxHeartbeats 8000000 in
private theorem closed_16_70 : ClosedState 238 (0x10000000000000000000000010000, 0x200000000000000000000000005e0902008400000000000000000000) :=
(br 72
(k 7 22 0x37cb31121cc478971a63541d634cd519a5b843893166314bf0cb17e2dc364c511a16e314b32b4334428d911e254628bf2c437c5b89710a334bb06a93e1ec428c509521c548ad1361cc314bf11e12a3642f8c511e4b82b96e16e5d8cd05f2c4bd08312a32c328b713a354698cd0b3196254bd15a37cc106294217e5e8850bb34c2f4c12d43ac608d312e2d4518b11526e8cf)
closed_16_69)

set_option maxHeartbeats 8000000 in
private theorem closed_16_71 : ClosedState 238 (0x8000008000000000000000010000, 0x200000000000000000000000005f1000000000000000000000000000) :=
(br 82
(k 5 18 0x3145f8dd0ee32c6b85e9462ec3146d12a2ac374990bd126374a91b616e36cb10bf354314648db28436cb5)
(k 8 25 0x344b12fc3e8c50ee36c1562fcd118636c9911a1b62345b8cf1923143b8d32742c44c8db11a33c6292a192192628d31623546d94618a3243449d1a6234830bf0ab13a6888d1a62644a86296214c890c517e22c358a31b6254314891761443a8d31322345593612a30c498991a633cdd0c918a18a5885892a156448bb11a6584e8bf156344518679320f21a2398a31aa314951765c8678db1a222433c6d93a1765c84e8eb08e2ec6989711a4d8dd2b428c2986917e3746186592a2b45b8ab11a3544d8991b62f4b50254cb0e62644684b16a2dc558771a6588db0438b72c46299226c2dc6987713232c4389515a3ac559a21a2324619aa5082f4eb19e2ec658d31122842ecb91b65984e8eb1761a22b4629122342b46489d2645985994228cd70cf186264688db11a2fc448b30d13545c8618db2846e8b70d51ba5885d97a35ca9))

set_option maxHeartbeats 8000000 in
private theorem closed_16_72 : ClosedState 238 (0x8000008000000000000000010000, 0x200000000000000000000000005f0000000000000000000000000000) :=
(br 108
(k 0 0 0x0)
closed_16_71)

set_option maxHeartbeats 8000000 in
private theorem closed_16_73 : ClosedState 238 (0x8000000000000000000000010000, 0x200000000000000000000000005f0a02708700000000000000000000) :=
(br 63
(k 6 14 0x204468d113229c658d50cb1b65a8338851662dc6a8db2ac3644689515a2dc628db0e6588c70931962a4568b73ac4b8c9)
(k 8 25 0xd10fa3ac3ac9510a274354668731d631c3e8752fca70499122743b8cd10e1e43e8d91d6192314bf0c919e3ac8d0d12441265f92a1ba3aca72dc13a0873246687912e3649b0d629c3e8950ea0cf24ceb1b61924696e354659021962146d96a0c51aa758cb19a2446c9660cd36418c4a8c532c2fcdb07d10e334489120cb3344e8c71b63545f8d92cc3346d9321922fc62897132254eb2c4036c932fc538c722c58992162668dd10224431cd10d118a4f8324628c71a2428931ba264eb0c519a4d8b50cd1b621c2d86b1a22d4cf0c519e2d46e9665684c86c9663545a8498d90f231c3e8b319a2144c84b15a3acbf09d0f22fc488cd1b66584c85712e1e46d88716a224428d52c4ab0249921a25b8b50c92fc588758891021f4589b618a33c6a8d92cc3244b8c516a244cb05992632c1ba498cb0ac448d5334a9))

set_option maxHeartbeats 8000000 in
private theorem closed_16_74 : ClosedState 238 (0x8000000000000000000000010000, 0x200000000000000000000000005f0a02708300000000000000000000) :=
(br 82
(k 6 19 0xd918e628b70678cd36c628c716e22446881122374ad0a716e7581b6498d93145b95218a588b507d0ea3ac4c8a92fc08b3244a8cd162628a718e2fc5a86495233ccb06c9b622c2f8c717e354ab)
closed_16_73)

set_option maxHeartbeats 8000000 in
private theorem closed_16_75 : ClosedState 238 (0x8000000000000000000000010000, 0x200000000000000000000000005f0a02708100000000000000000000) :=
(br 81
(k 6 16 0x27cc5152648eb0d914e2244086b18e344b11b61b63447595625c13a1e46e8eb32cb50628d13244a8eb14e2a45a97e0cf32c6c8db2cc668d5)
closed_16_74)

set_option maxHeartbeats 8000000 in
private theorem closed_16_76 : ClosedState 238 (0x8000000000000000000000010000, 0x200000000000000000000000005f0a02608100000000000000000000) :=
(br 92
(k 6 15 0x11231467992196588731021065386597e14e4c82c4490be2dc6e87b1b252866946354264528bf1aa344ab0cb0dd2c42448914619e3749f13219c6a86e8d52acb3)
closed_16_75)

set_option maxHeartbeats 8000000 in
private theorem closed_16_77 : ClosedState 238 (0x8000000000000000000000010000, 0x200000000000000000000000005f0a02408100000000000000000000) :=
(br 93
(k 4 7 0x324930c5099324659162e45a8dd)
closed_16_76)

set_option maxHeartbeats 8000000 in
private theorem closed_16_78 : ClosedState 238 (0x8000000000000000000000010000, 0x200000000000000000000000005f0a02008100000000000000000000) :=
(br 94
(k 8 21 0xbf10e05c90e4e8a732c4582e4679d64c8d90b919e25ca306894632c448951b21fc6788b24432c5c8678b928c3ac5c93229cc919a0eb3146a87318e29c4a8cd11233c930cf19a2c4448911b25486887319a2e4b70b71261d6628d119e2e4ad0b115a32c628eb2cc5d8364bf0c624c334a30d23ac6a85f873146364758d12e415c5b9661262445995a2ecab0690bf28c3f8891223345d8b316e1aa5596a12a17c29899112334538bf15a0a31ecb90a319614c448bb2a45a8b71b22aca5)
closed_16_77)

set_option maxHeartbeats 8000000 in
private theorem closed_16_79 : ClosedState 238 (0x8000000000000000000000010000, 0x200000000000000000000000005f0a00008100000000000000000000) :=
(br 97
(k 7 18 0x6e8a317e3547586596a16e3ac5f92203c9023acc517e5485f9721ba2e4990811ba2e4658b511a36c1aa1849313e1d46d9325987584993226c5499e1aa2ccc704a9b231c758992ac2ac5c8dd18e33cad0cb1b22dc3649112a25c25459891196428c70dd1962fc669562643ac6295a5885c8dd2ec1d4468c50b9204678d516a2cc1242b8810e233c9112e17e3545c9320b91e4a909715233c6a92631c2e45595a2ecbd)
closed_16_78)

set_option maxHeartbeats 8000000 in
private theorem closed_16_80 : ClosedState 238 (0x8000000000000000000000010000, 0x200000000000000000000000005f0200008100000000000000000000) :=
(br 107
(k 7 20 0x18a25c5e8950bd1662d45193a2ac1923acb71aa2f4618971462cc5592216a2ac599121b230c6e8b31563ac990488410e22744089918e1ec4d98a3745b8bf1563aca508517a2245995a1d65d85e8cb1921f4598991462ec7587115a538558ad14e26c4f8b7192364d1)
closed_16_79)

set_option maxHeartbeats 8000000 in
private theorem closed_16_81 : ClosedState 238 (0x8000000000000000000000010000, 0x200000000000000000000000005f0200008000000000000000000000) :=
(br 80
(k 8 22 0x6489f0fa1d4658648d10d212666873122354bd0a318e334334628c732c4e8bd1aa588298730f635c31c628930fa658bd2944d84d8dd1a25b84f8668d7344588991aa2946c89b16e558588648b12944688714e2dcdb0bd16218a3446a9462643b8db1ae2dc2dca53ac1022dcdb1ba35c6886b93a31c35cab1d61ac36c5b8ab2c42ac448b10d61ccbd2b41926d89f1ba234518950ea3ac6a8a716e3445e89119a35ca906b9d628c4889b1b61562244989f0ca1d45189d1d61bc488db32c354a92cc1524b8510ae334398eb1aa1aa364b31ae0d53145997a1ae638ab0db18a568628cd12e324558c71b25898619630c7586196231c6d8d10c71362dc6d93a1963446d94e0e65285b8db1865696a1861dc30cbd14e3543544f88d1221fcb313a1aa5a86189f166658618c53245286c8dd2acb9)
closed_16_80)

set_option maxHeartbeats 8000000 in
private theorem closed_16_82 : ClosedState 238 (0x200000000000000000000000010000, 0x200000000000000000000000005f81c3950e10000000000000000000) :=
(br 62
(k 6 15 0x27c6b8af1b631c5d95a17a27c639220af314558db13e31c4e8931e417a6a96615a31c6b89d2142543a8910598bb27c438713543788f15e35ccb0c51ae5486a8db3741ba6583a89d354568af1ae36ca1)
(k 8 20 0x35c6495e364c50628c935c27c3788310e324d511e36c6e82bcdd32c6993a0c51ae578cb1ba2ac4980346399626c3b93e1ba5d8db0bb1261c4478c918a154468ab1b6374d92b418a6a85696e36c18a6998e1b646831c931b2314dd1ae5483644b8c731435cb715224c2dc5593e34c6d86e96612627420c4e8b30d26a8d732ca104e9aa374468db17631c354c506e9aa36c6b95213a16e568c713e234c92541b22cc6498a2ac4a8a90b3284284cb0d731c0d9034b711e2ac6b8c72b427c559ba488418628dd1bc4886e89113e3085b92a284324ad0629aa578c70d51140a9354c534c31cdb0b718e6b8cb21435425c3f8af1222cc4f8c934c0e22344e8c932c6c8af16619c8b0cb1b24d8658770e21ba354a110e2eca91b65e8648364b71762b4d71a6314558c70951b236cbd1ba1ae32c32cbd2847b))

set_option maxHeartbeats 8000000 in
private theorem closed_16_83 : ClosedState 238 (0x200000000000000000000000010000, 0x200000000000000000000000005f81c3940e10000000000000000000) :=
(br 88
(k 5 11 0x1bc478971ae19623c638d51f45788d05e9aa24c4788d1ae2bcc505799635c35cb31b2354a11b61aa32cdd)
closed_16_82)

set_option maxHeartbeats 8000000 in
private theorem closed_16_84 : ClosedState 238 (0x200000000000000000000000010000, 0x200000000000000000000000005f81c3940e00000000000000000000) :=
(br 76
(k 5 9 0x36c5799234c1fc6d98e1aa5d84b8c91362ec5787b0e65e85e8bb18e36cb1)
closed_16_83)

set_option maxHeartbeats 8000000 in
private theorem closed_16_85 : ClosedState 238 (0x200000000000000000000000010000, 0x200000000000000000000000005f81c3840e00000000000000000000) :=
(br 92
(k 6 18 0x36c4687b0ce2144b8930e22ac6482c4c71b66986f18a09112a284658ab10a6b8ad12e31c698578a113e6d96e17a1bc5d8c526c2b45b89d12e15a5e9321322c4dd09713614c5b86f18a35ca9)
closed_16_84)

set_option maxHeartbeats 8000000 in
private theorem closed_16_86 : ClosedState 238 (0x200000000000000000000000010000, 0x200000000000000000000000005f8183840e00000000000000000000) :=
(br 102
(k 6 17 0x1663745c8db13e24c4386486b90a2e4659360e2324408fa1965885b8db1922ac6e92a25c1725b8d51562cc4a87d1623246e91a0d7364990204469665b8d7172254c50cb15a3544c94205c93e21c6d8fa264bd)
closed_16_85)

set_option maxHeartbeats 8000000 in
private theorem closed_16_87 : ClosedState 238 (0x200000000000000000000000010000, 0x200000000000000000000000005f8083840e00000000000000000000) :=
(br 104
(k 6 18 0x254698c918a12a2cc499aa2643245d89531c6d8dd0569aa36c6e91e1ba46819224c4e95e31cad2e43744e88b0ea26c698db18e438d919a0cd17a34c6395a4f84f89517621c5c8db2a423c628c7132083354af19a27ca1)
closed_16_86)

set_option maxHeartbeats 8000000 in
private theorem closed_16_88 : ClosedState 238 (0x200000000000000000000000010000, 0x200000000000000000000000005f8083800e00000000000000000000) :=
(br 90
(k 5 11 0xc718a264648b30c23640ea6c8a11963745b85b8c51a24a93a19631cbd0c51ba588db)
closed_16_87)

set_option maxHeartbeats 8000000 in
private theorem closed_16_89 : ClosedState 238 (0x200000000000000000000000010000, 0x200000000000000000000000005f8083000e00000000000000000000) :=
(br 95
(k 6 19 0x2a44c97a3246b87b1622d46995a0db2b49d0fa16234c3d8991ae508568cb0631923d8711b64a85a84a8b32746d86d1a61ac6e96e1b2374218d718e2f4ab0992ec081364b716a668d1)
closed_16_88)

set_option maxHeartbeats 8000000 in
private theorem closed_16_90 : ClosedState 238 (0x200000000000000000000000010000, 0x200000000000000000000000005f8082000e00000000000000000000) :=
(br 96
(k 7 15 0x4d90e36c498cb0b313226cdd0d7136478568b317a2846a8951a24f8658d30ee35c4d8d12fc3746d87f1aa2fc6895606a88e688c91ba36c468d716232caf06a95635c2bcb131419635c9d18a2c45f8db2d43745984e89f11a254669b63142847f09f192498af2dc152468991a216e4a89f12632cb9)
closed_16_89)

set_option maxHeartbeats 8000000 in
private theorem closed_16_91 : ClosedState 238 (0x200000000000000000000000010000, 0x200000000000000000000000005f8080000e00000000000000000000) :=
(br 97
(k 7 20 0xd92343e89315e20418a6a8b718e36ca106388f13e6a87f1263346d95a11e4884987f15a6086d96a1425c8d30a118e1fc579320dd2b46096204f3544f8d91b62e4638b119a374bb05d9aa2645a8d913e2e4588db2a41aa4f8b10b22845787f15a16e3349312e6586e86c96a2a45985719a344bf)
closed_16_90)

set_option maxHeartbeats 8000000 in
private theorem closed_16_92 : ClosedState 238 (0x200000000000000000000000010000, 0x200000000000000000000000005f8000000e00000000000000000000) :=
(br 103
(k 7 21 0xc119635c1a24e9161fc668950bf15624c7d06b982468558bf0d226c4988d2dc3445f88317a1a4b506d9822dc4193213e2d44985b9323448705c9822dc3c89310613e3045f9965085d8bd05f9964a84a90e16e4c8d111a2d46b95217a35cc50609362dc20c8b0c116e2745d8832345085e93224c6c95e18216a3146b952264b105c96a3346298631c17a314c116e2fcd3)
closed_16_91)

set_option maxHeartbeats 8000000 in
private theorem closed_16 : ClosedState 238 (0x10000, 0x20000000000000000000000000000000000000000000000000000000) :=
(br 118
(br 114
closed_16_1
(br 112
(k 8 32 0x831d231411e2485f294598b70ea608608b72a43647f06c94a2845e8b911e1945b8b1192314264588c51424187312a2a4790c10a11524c8b10b7182568750f61765591618a24c364559762f45b86d1524b82b474982364588c91662545286586e4e85b8bb0ab18a20826cbb17418a5d8f22c44a8bd1964283a45e89911a2e4c11b2578b51b616e2c4dd1a22fc2942945d9d221426c6298226436c5d91e2742dc951622d4cd18616e33c5c8b51b63747494e0c114a1ec5988b1525b8c316a2ec1d26095e364364568bd0fe2cc4e89516e658dd19e488274cd18219a578dd18a2e46c8608c51726586c966518d7)
(br 111
(k 8 26 0xcd17e5489d1562942bc6c92a244538d718e34c658558db2647182dc618fa1965586b0ab254538992c42ac619761b630c638d90db25c264b10db2747195a0d530c30c718d52ac5d8db2d41a6528a91aa36c408d70db2645a8b71626286a8c31662bc3545a8952ac4c85594a1322c49d15a29cb9035922186518590d72546684b8c52c42ac5796a1264c85894e2b4bd0910ee2346a8a91362bc6b85e9862ac7185e89915238c95059922334b91b219a2944b96217a2e4a70c51b25b8618d717a5686287f1b629cb528424c698830d31863d829ca116e18c4c8d718a30c8b0a104e0ec388ad0ca4d8b91766485987b12e112568d91522ec30ce30d7294658b10792e41e4468731863546b9461aa2c4ab16a4f8e9)
(br 80
(k 8 22 0xdd2bc658d11c615e4c89715a1b61e45a8ad13632c378b91a2528e70912dc678a70ad19e36cbd0ad2cc2ac718cf1ce648538b33a41f44184118a19e134629922d43c88b1b62645785a9d215a25c5a97e16a39c5e8db17e0f25289110a324c309319e36c738c329c5585396616a314cb07d15630cb134c1ce6a8e907b12e36caf0e92fc24c990e91ce608618832d4628748b517a3146d8971363044894a2c46b8619a26682dcc915a25c6a8830f23a44a827439966668910b30de1ec688cd1a60c90de5b8d10d63a4668a91a6449360bf1925b8952ac1b42b8931a61944c8ab12a2f88d14a2d45c8dd19e39cd9)
(br 108
(k 8 22 0x32c638bb0d225c568931322c4d306098e2244b8a915a354688cf2443446e8ad1262a46a9360fe1ac548931aa304638bb15a3446e94a18e2c46e87514619e31c7f14e1ba3d89b0cf2acb90a31a22e4568a71363a4bd0244cb18e558dd17a33c2acb91aa4a8678dd1a6176568991aa1264d85c9562c4bf09b1d22545c9661d20cb1363c8c11765589d14e2a45f96e1ba1ba4d87102f49b1065b9121764a8558dd22c468458ab0ab26c3892616e4b89d0a712a374679222c4c90c717e3441cc2f8a511a2d483162172234408a511e4d83a4b71024989f176668e7)
(br 78
(k 7 21 0x3742bcd10d1244528e331c1767388512e36c749820891a2578e71261a25f8748a9102194489660db2bc498d51ce518c11c6668b10dd1d26b8738bf1762dc4b8cd0f2234598db1ae5381b6668d70e20dc3c8dd28c608cf162294749721ae334688ab2f412e738af1162ac538bd1b65a824ccd18229c334bd172374689920e72d4498bf0c72e4578468733446a8739622dc6d86397a6582ec6d96a35c6e8c91d2568d3)
(br 85
(k 8 28 0x24432cb506989112a1f4619961ec7484d11e2ec6e9621d234c658b10da164428bb07d1121fc5d8570da488831162942d46e8d323c679820cb1ce2bc5f0ea3047497a17a294398791462bc4a8b11ce32c6b9b60c50fe39c478bd34c5d8c31ba1825a8cf10636c4a93e0e7304458a30bb2bc6185185d1061ec5d8c31d2488bd34416a36c5288312a30c688be1d49b0739a635c498d10a31221d43c95e2541762c4d11a6638cf0c115e6d8e926416a264528e711e33c2c8bb34ce30c11ae264628952cc2c42c4c719e2546d8e33542ec638911d224c3c8639322cc678cb1ba35c4d8e32dc36c32c688ea33c749720d721434cbd0d326c678930d32bc4a8c31ba3545c8d13241961cc738dd31cbf)
closed_16_12)))))))
(br 116
(br 112
(k 8 25 0x1a6264334a113e23434c9d0bd16e1dc6a94a374628618b718a5a8db17219a418b116619a518e71c608939c4988d13a3345e8c917213e314a51ba60816e5e8ad224738dd16a3145586691a19a4989913a19a518a116236c6995e18a0d12b4830e21e42f8931961aa508498d5196468718c52942bc699621c65b8c91b63f86988b16e27c39cc519a1ce648d51ba488354d329c334588e318a29c6e8b91663546d92a0bf304668870bb2944a8b916a29c5b8e30e72c46e8db1aa34ca9)
(br 115
closed_16_13
(br 113
(k 8 23 0x324e518e0c9162728c725c3247f0b115a458cf1420bf3946394635c2846b8972741f44a86f12e2c45c89d17e314c105b97a18e29ca12d41362e46194224c608d717632c810bf05a94224c6598e2546a9061862dc4d8b119e1862046a8e516221ca117636c304971ae2fc6595e08b30c338bf10e25c278a313a2ec16a618cb2bc6789b1ae448274568b1394ab0a712e16a638bb0b53945c8d72a41922c4e513a284578c10fe0a130c4c8b11925a8ad1aa18e2b46a8bb2a46b8cf2441862244388b0be2f43f89d17228c6a8ab13e2b4589ca36c6b8b718a528d1)
(br 80
closed_16_15
(br 79
(k 8 22 0x4c87f03c9725387d09d2b42b46c98e30c13a374619d62ec6396e0b717629c468db1866c96a13a2cc288991aa1a4568b718e26c5a98a0c316e6c893196314314ab12e2ec6d8eb34c0cb2343a93a1e43e8830314b32345d8ad1063f8b51321662ac628bb1964d82d4d93546999a06910231cd9126354a30c51a618a31c7d0dd2dc5a96218a37432c8d0fa1fc5b8a716a0b71766c97214e6a8db15a0b7364d703f8b712e2d46b9b232cc32943344b8ad16a2ac618c514e23c3b8a5176354638eb394364728618d72945c8cb0691723746c9d62ac2dc4d8e516a294558d53343745c9461d65897a08d18a36cd912619a394a518e05a8be2b4d91261dc3c8bb1ca3ac618c729c2d4358891d62cc6d88b2c4334bd30408134c7592614a30cbd13218631ca70c1176334b91622cc6599e0ab2f44986b8b51a6528408732dc34ccb0b52c4d1)
(br 107
(k 8 20 0x3645e8ad18e274304b10eb1f45c82f4671822544d8ad29c32c2349513629c6a84b8950fa5e8ad1b65a86c9060c932c6c85387d2f4568ab1aa4582f83d0eb1fc3887d1461b62f4b513a2b45594a0a5364558b11662fc6d8d522412a468b51922b44e8891b219e6a86c97a196254469621d65595e1b22f4528c909b2d4618b117e1b2578dd2dc2dc558890ee6982ccaf1b230c364a50b32245386c88b0fa3245a8951565b8d519e4885686d1622544885a94a3245f8ab34434c20c4d88d16634cd91a237499)
(br 104
(k 7 16 0x29c678bf0528d512a759460e524c910394751145693a36424c6c8bd19e458729621b2394b70d91ca17e468d516e54824c6c8cb2945588f15a394d309d1ca2cc2fc6991a224438229322445685f8d32a4758a3334354598c91d63345b96a1d615c3a89517620c5a8d318a1265f8ab152334c1)
(br 76
(k 8 21 0x31c930638be22c5b8a918625c22c6d9ba27431c4d9120be22cb32bc374d906388b12a3646d95e5a8578d51ca26c238cf0fa2a45d82ec0d3242b43f8a914a1f43b8a725c6186a8db14a5a97a16e1ac6184199e1dc374b32c42a4638711ba3242ecb516e2342dc5d91219e24c3a8e50b63ac6c9361d625c4997a314cd04398a26c378bb1862bc5b8cd0832d42b4b11ca69825c5d8c719233c6e92612e5e8b52e43644686a87f12e668dd09b1b61dc638892bcab0930ea2242d8771aa29c488c51a60eb2f4a90eb152588b30eb1a6578698cf2ec2bc3b8d331cbf)
(br 105
(k 8 26 0x9b11623c5f8eb2b46d8c30ad1aa1263645693621c6297225c234a315e08d24c5795211e29c6792215a2a43a8db0752e46c9021aa22c4889715a588578b122415a204314750be22c4b8db24c314af09318e2b4b11f41726a8c111e3645688b1025583287d04b88b11e6a8a717e2acad0ee5d8639960c519e458590e220424c6c98232c2fcbb17217e33ca9045926518ab294162338a51962ec6d8d918e5b86c8cb1622dc578db2d42dc3545f89b33c558bb18a668e5)
(br 103
(k 7 19 0x3943945e99a20c6e8eb0cb0e524c5e8bf0fa5b8648fe17a1bc3b84a9962b423c4397e5483f8d528c0792a4bf0d23543f8db15a528758c72341462fc529d6324a706e8d51b63249b0771923e8b719619a418eb2bc3945d8eb30c11a29ceb18e374728d50eb14e5288319a458548c70b72bc2cca30e51d6294659165882fc9b0c62945887f19217e1bc528c7234458c30c917e539820cd2f41764a8e51922dc208b12bc89)
closed_16_25))))))))))
(br 115
(br 113
(k 8 26 0x14a2642fca117a6086289b19e35c9d0990de32c5d9a617a3145899209d31c699120649422ec58982264658d72143046588313225c698c90c11962c48f0c71624f8e113a1a627ca12a428c528ab17e26c5096a36c17630cc11a65c8638c10da35c5e8890bb2645586b93a1625a89b17e36cb70d316a1a63e85b8bd324548cb0c116e32c7098e1a63049d0bd2e42d47097e33c911ba146374709660a317e324b518a32c5c8c30991460a4318c31222e4258a90fe1744e98235c588dd1b6408304699062746388717e23c384a313635c678b31b6374af0af0830a61c4658b716a33c6498e2c46b8db1323744d95a1a60fe2bc478bf3043149d0bf1227086296236c5b8ad1ba4982fc5d89d17a294498af15a6092a12a28c588c911e2b45f83045299226c428b934c5d8b313a33c6b8db1ba384a7)
(br 112
(k 8 26 0x5c8a517a1ca4e8d11aa0bf37c5d92223c3946892e2d41d4198a116a2ac4f8d528c2ecb70b91762746787514a314af1ae0fa2444a897095274478af1be2f4c10c516633c688d51be588728ab1423445a8b118a35c37c658b92ec5b87295e3f826ce513a1ec688b109e1ca1b4590662ac658729460c628c7906313a2c46592a428166679be394608cb2b43946885d93a1ca2ec790e511e4286895e35c2bc5598218237c4a89f1a26586f96e448dd02cccb37c72827ccb1be608af1ba176394bf0cb2b45e8d70df284a90399be394628b916617e5d89309325c678dd0dd17e5486a94635ca704f8953046f8a70bb13e29c6b9522b43145d92e1822c46295e2cc518a11a23748305689b14e194398bb0de1f4e50c12f4394ab11e2fc468a315e2cc508d719e61823c4f8a7166728b719633cc9)
(br 80
(k 8 25 0x7b192728cd15620c3946e8bd13e334c10cd17e35c588db12e1b64f8b916e7586d8b719a2e4df05f9ca2d4758cd112112558751be36c6a8d728c1be3aca30d12d46b8c92cc20c688eb17e16e37c568dd16a598c11921a25198e0d118e4f8910fe1e4518711062dc2f4ad19a11e4c8449362cc2645b9b62e427c5b8b317236c6694e16636cc916a394d30ad13a2d4608bf1ca3444f8dd1aa324628d70ad36c6f85c8d11aa3ac649665483ac5c92e2b4648cd10a254338b318e18e5183a8df132608bf1ae14e1cc6086091231ca930c0d33345e89910a274628b51ca568d50d11ca20c3a8eb1562fca314e30ccf)
(br 79
(k 8 23 0x2dc6d9be3342ec790790db2c45289d18a3f8334bb1be36c6e92e204648d10c919a2ec409a61a236c478971ba334678c93940df32c6d9723542c8810a7106588c911e1925989b1a234ceb0b317636c698dd0c92945888f2d41662ecb71aa3146e8a51625e8418c51762f4478688b132c2f4dd31c1623ac688d318e2346d8c932c3acd50cb18a5d8dd16a0c532c6d8bb37c729521ba36c5d8648cb1ba5c8b516619a3745d97a1722d4599d6354a30a50eb2dc23c3f8970e63946a8630b221c5e95206487a294a734c4c82c88f17a0d675899102688344cb28c344c70d31965d8538a91622ec6898a1a65a8df30414e6086093a36c5886d12e2f4678758d32d4528a318a374d705a9a21c46e8c7162224628bb17a36c6a8688b511e164368bb1d62f46a982394ab)
(br 107
(k 7 19 0x2d436ca51222c4334758bb2642d46089716236c810b519e2c46e89b1b6344950c51822c46e8cd16a2dc6793a0cf3ac668d123419e5d89b1a22ac6d9121b6354609461aa3045b87b0c636cbd05e91228c5b8c51625386d8af02b2745e8a319e344bf0b11963044495a0b53acb306097a3343a89910a2b45a88d05f106234688ab0e232c8914e21c759a618234cc3)
(br 77
(k 8 21 0x3144b8af15618a75832cb917e314d10689ca37c758d52dc3145287314636cb502d4d13946f8629d61d66a8952cc37c75889166374bb0ab10e28c4a8891662e46a85c8d52bc3acbb33c1b6759921be2bc5b89d1462245d8c933419e21c658932e44c85d1be1f45d8a50da2ac668b51ca6985d8e519e2246686598a13a3acd10bb34c6494e0eb28c6a8c50e52446789716a2543944e99a32428c6a89119233c448cd16a394d30759aa2dcab1765e825ce51be2ec6e8950c6324668bd1666183245b8b9196758cd18629c3acdf0c934c5a8699662f4ad)
(br 106
(k 8 22 0x6f8811a214e4e8698cb14e548750eb3141265d8d314e204688c91fc192538d31b6438264548671242345d8ea1f44e9660d32a47595a0eb344568c51763742b4b32bc3ac698b90fe324568db23c196758df1a62ec47922182344bf0a915e1ac568b10499763445f93207e3e8db14e1762888f1664a8628c11a22443acaf0eb1224a8cb2ac0b32ecb91962c46899e1322e4608db1a62b45489111e2542ccab17e374bd05792a2f4558b115217a478813342ec6d8d31122e436c751562cc3345d97a374688bf2dc2e4628db0c51722646d8b12ec314ab087156314cb0bd12a2e4b71ba34497)
(br 103
(k 7 21 0x658bf1243a88d1066887919a34c2ccb903a972334950b91a63b8518c519a5386595a0eb1243a8e507593a3b8cd2642d4698d107b23443866932648658eb10e31c618a715e588184638b313a5186b17630c698b115a5e83a8568d131c3acd30b91a63ac6590a478092408b10f2568df14616a3345e8b12ec688344752ac89)
(br 74
(k 8 21 0x5d87d15a2343445c96e2d437c1f43a9963946e8d11725885d86b15e06b24c5788316e164548b91441f94a17637c3b9320a91221bc6886917225ccb1324783447d0a915e3a8591323ac4e8b72fc1962d4669a23ac4c8bb0d1196589560dd1d4258910d62c4478ad16e16e66854976224a706f8bb30466832cc129c374890b131c14a29cc1196548b91ca15229cbf30c2e4688b70ee18e418ab08f2fc37ca736c2b45b8991be15629c568db30c36c6197e33430cb92f418e2c44886f2b41bccb16e3ac538bd2cc17c248c716e1262a45a8db2cc394639123345e832cc129cc9)
closed_16_34)))))))))
(br 114
(br 117
(k 0 0 0x0)
(br 112
closed_16_39
(br 104
(k 7 21 0x648b51ae26c4a8a716e354354a11960924386a8cb11e264498b709b284648d237435c6a8c10f6224478b51ba27c2244a8dd32433cc31bc15e2d4c919e35c458a3136374608649861ae264468752cc628fa2a42cc5b8b515e35c6c83048d0de26c2488118e324c319e488648a110e28c6589b1624e86a8b51ba3245b8df1465c832c6799226c478d718227435cad1722c46386789b1ae364a11aa11a35ca716a374a509f166374638a11ae2c4cd)
(br 79
(k 8 18 0x5e9c61b2558b30d936c374bb0499be116568ab1b26186d86517a1b64b8ab17637c629821b635ca908518a2f4598bb1526486188b0fa23c38cc51522f41f46f96618635cc11aa518628b316a324cf0db1861b6608c91be17a5d8cf2941ba3245b0c924c6287d14a2f45598e172354538c91ba1b6548c51c666838cd71be36c37cb90e332437c608c918a558cd0e313222cc70a51aa324cf2842f46a87915a38c2f4719721b66686a8e32a46e8374792ccb7)
(br 86
(k 8 25 0x4886a8db3345e8bb19e1fc608c51b238c6b8448c10fe3145e8d71c63e836c0d1823146c92e37438c6e8910a635c5d8b319e3046d96a04981a6587711e38c6e83f8b52cc588d72742d45d89718a3645b8b11ae33c6693204981a658b11ba2f46b8990c538c6c87196a16a314c128432c598790b32d4438d91ba3045e86e9c635ca90468cf1aa35c7d0c21c64c94a196354668c51c635c38cb529c36c6b88712e284588dd17a314df06d9aa294588dd17a25c6b89918e2ec6f9720f236c628df18e33c6686f1ae2e45586594a1b631c668c529cc3)
(br 111
(k 8 21 0x2d4448d512e37433c6e8bd16a274c91b616e2f46a8dd1c6234648db2a430c5e88918a3246a8cf12e3749106e9663145e8e30e31ba4885792e354990a913a24c4c8e31aa2f45a8b7284374718bf18a36cb10550d62546d8e30c9284618cb21430c628d51423242c43486b17e30c6a946142354618e613228cbb1665c86a8dd35c38c2fcaf1362cc498b71ae36c508cb1ba33cab0a10d2234648dd0a11ba38c658b61963e8d50bb35c6d84d8d519235c6e92e16e2f4588c92442c4ab0bb1c63546e8ab2e4810e31622dc6d8dd29c1ae658dd16236c538d51c62fc2acb916a2f4a50e30b518a2385b11a29c6b8d50c50d25e8618c525c5b8b31561aa5c8a51623247f)
closed_16_47))))))
(br 113
(br 111
closed_16_51
(br 87
(k 8 27 0x37430434cdd11236c3b88b0fe2ac708d1294384c70d116e1142f88f0ee2fc528751c21ba2dcd318e36cb50930e223c638890c72dc5f8dd2f4254678dd1a631c6d9661a63ac5e9ae1a63ac638639962fc33c6d8bf304708d72841ba2f4b718232cb90d10d634c458b51ae6a83445b9d620c378bf0eb14a7085e91e18e13c448811661c43186f1b65085b96a3746a95a16e384384ad0b72e46e8db17e3546993a1c21ae758a11ba16a698db26c3ac5c8d711e1645f8cb04d9aa3845f98212a22cb51b63449706189b16231cc113a3845e8971ba34c34c618951ba36c6394a35ca905696e2c45f86a9022f4448ab1a6374374c31b65d8d9)
closed_16_61))
(br 112
(br 87
(k 8 31 0xdf20c5b86b0862744c8871961cc6e8d30d31b46b837c698dd33c6589d1ae6d88b1261ba35cb10593343ac6686d314164348d31621a6528698cd21c1b61ccdf19a4c89318a68836ccd1963ac6b84e8d7314a308913228c6989319a3446297e156374678294cf1623983748b24c35c6e93228c6f9820ae3346f8d30fe36cb517218a37c678dd1262fc2e8a316a36c33c6e8b915a439660931761dc5987537c3746d95a2d436ca518a1a65b86e8a516e6085f99a5e8314bd1a233c598eb30c2fc6e8418d1196374770bf11224c68883166438658bf1822e46e85525c374a51ae15a2e46d8dd2f46986f96e548d9)
(br 104
(k 7 23 0x3a8bf1ae5d8cf10e0ce3f82ac6b88d0ea33cdf0df2b48b12a35411219c4f87f19633c5d8c91ae6f8d30f41166f8d319630c5e8d52145c832c6489b1322c45c9be34c9d0ad1aa33c6b8c3176488a50ad3742e4588bb0ee2fc6a94604f93a6f8d32a42b46f8d514a3745f8b91b65a8c50559be2fccd)
(br 97
(k 7 19 0x758608cf0c632c5084f2345b86c9aa18236cad10a0bb27c6d96a1b25584499a2e45f83c8669821624283c8c125c33c910d528c648ab15a2fc5a92a0b53ac538ad19e364b306c8f234c498c10b527c5383c8c11a62d44992e314304bb17236cbd)
(br 82
(k 7 20 0xdf0a72c41b6588d51ba3aca313e06c93a629961aa3744f8b112e35ca903c89d0fe6289b1322a45c8cd1ba37c6b9761d61dc548bb19e27cb70890fe2143b8a306c9924e8bb2ac5686b8248cd1ae6789705b13620c67867926628b90fa1ae33c5c95a2ac6a8eb16e37cc104993e2c42dca71b2698508a91562746c8b91b65a8568b70b734c6e8b91d615a334698d937c5a86f8b73042e46e8b72a4bd)
(br 107
(k 7 21 0xcb17233c3045c88d12e26c5089910e23cd91a618a34cad1be1720e44589510a34c37c5694e5a8db0d31be5b8628db2fc558478991b229c518b512e2745c8dd0d22ac6f9761b229c2f8a3172374558c512a588608b50e221c3d86d15a2dc364b117633c91)
closed_16_70)))))
(br 111
(br 87
closed_16_72
(br 105
(k 8 21 0x6e96635c688c92145e8930bd12626c668db2ac344628c925c2f45986f13e1dc6d8c92642f4668d1192658688c519233c6e9461a23146e8ab16e324a10b31ba6a8658931561ba488991421965e8b71aa528658ad126284518971a2538628d514e1a2354970c51aa29c5692230c5286896e5882ac428cf1a22cc5b9222340d6324bd1a24b85e8771664c8a505597a2cc6e8b72842f4ad0d119e539720b1314618db0e62dc3d8cd1723445297e18a3446589b1ba27c2e4629622fc498a70b933c6a86a8db2ac87)
closed_16_81))
(br 117
(br 81
(k 8 30 0x314688831361f44588511e2443c85e9a614e4c8a50c535c3446b95608b1b62944d97a19e1e44986b314294d711e364af05398a2646d9860cf22c408bd1b62ec6c96217a36c4c89b0ea1c45388f17624c588a51a23646197218a3446b99a0cf1361f43a8872bc4986b92a3345e85e94e30c5586297260833c6898a36c5e8970c13342f4b90ab35ca10b919a1ae608c327c26c5888d0b11b25285792a29c2f45893e6e8428bd1363646e86798636cb50589ba35c6784f92a2346c86b9420d2364b51721a64b85a8cd30c33caf32c3745888f12a35c3345e9b617a5085e8d71ba2c49f2cc0ac3c83785d196678c315e186508bb1ae17a344ab19a3041dca51665f82fcd91a21b2578d316224c4f8cb0c517a5c8cd182648d5)
(br 82
(k 8 21 0x3b88319a15e21c669a233c15e20cc319e26c5b8a736c1a6628cd19e2dc16e608cd36ca10cf19a1a24e8ad1a65f8568bf0d23545b92a19e12c6a88309330c2fc499b654829cdb12a2a42b44a97e3746a89d2c418a5688719e2c44a8a717e36cc704e9b634c5488318a3742b4b10d1254b90629aa36c588b919e2fc638a71ba5d82fc6d95a1b6608a917233431c69942314bd0d50b72b4438bd1423446e9b20cf2fc538831863346a8d90d52c45c8db2d42c46c8bb1a61c44988f11a11c2bcc50ad1aa2fc7d0d52545a8b91826486c8588db2846786c92a3245c8c70b92b4d7)
(br 83
(k 8 23 0xd135427c488d932c2cc4e8830f23646e9760bd1a4598a931c3549905e8b5152334cb18e23c1fc328a916a31c9f1325886a8cb1326182f45a8b132ccf1b613a22c3389310227c358dd0dd1e43348d1521d45d86a8a930c4c8cf1b65b836c6696e5c82d4b719a19a6786918a20c5c8c717636cd70690fa3342a44c8dd1aa3344b0cb13633c4f8d524c41866966344374688cf30c35cb930430c4088b1661e45b8c713e36c6b8cb1a26981963045933c5b87112a12c4c87b0bd344418db12e12a2646d8b52c4618c717634cbf)
closed_16_92)))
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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro p hlo hhi r hrp h3 h16 hx
  have hp : p = 17 := by omega
  subst hp
  let c : ℕ → Bool := fun x =>
    if x = 16 then true
    else decide (r (min (x + 1) (238 - x)))
  have hcP : c 16 = true := by simp [c]
  have hcM : c 221 = false := by
    have hne : (221 : ℕ) ≠ 16 := by decide
    have hmin : min (221 + 1) (238 - 221) = 17 := by decide
    simp [c, hne, hmin, hrp]
  have hsym : Sym 238 c := by
    refine ⟨rfl, fun x hxlt hne1 hne2 => ?_⟩
    have h1 : x ≠ 16 := hne1
    have h2 : 237 - x ≠ 16 := by
      intro heq; apply hne2; change x = 237 - 16; omega
    have hmin : min (x + 1) (238 - x) = min (237 - x + 1) (238 - (237 - x)) := by omega
    simp [c, h1, h2, hmin]
  have hn : ¬ Goal 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        by_cases hhit : ∃ i < 3, (a + 1) + i * d = 17
        · obtain ⟨i, hi, hne, hnr⟩ := hx (a + 1) d (by omega) hd (by omega) hhit
          have hci := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
          have hneP : a + i * d ≠ 16 := by omega
          have hmin : min (a + i * d + 1) (238 - (a + i * d)) = min (a + 1 + i * d) (239 - (a + 1 + i * d)) := by omega
          simp only [c, hneP, if_false, hmin, decide_eq_true_eq] at hci
          exact hnr hci
        · obtain ⟨i, hi, hnr⟩ := h3 (a + 1) d (by omega) hd (by omega)
          have hci := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
          have hneP : a + i * d ≠ 16 := by
            intro heq; exact hhit ⟨i, hi, by omega⟩
          have hmin : min (a + i * d + 1) (238 - (a + i * d)) = min (a + 1 + i * d) (239 - (a + 1 + i * d)) := by omega
          simp only [c, hneP, if_false, hmin, decide_eq_true_eq] at hci
          exact hnr hci
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        rcases h16 (a + 1) d (by omega) hd (by omega) with ⟨i, hi, hri⟩ | ⟨⟨i, hi, hip⟩, _⟩
        · have hci := hap ⟨i, by omega⟩ (by change i ≤ 15; omega)
          by_cases hP : a + i * d = 16
          · simp [c, hP] at hci
          · have hmin : min (a + i * d + 1) (238 - (a + i * d)) = min (a + 1 + i * d) (239 - (a + 1 + i * d)) := by omega
            simp only [c, hP, if_false, hmin, decide_eq_false_iff_not] at hci
            exact hci hri
        · have hci := hap ⟨i, by omega⟩ (by change i ≤ 15; omega)
          have hP : a + i * d = 16 := by omega
          simp [c, hP] at hci
    · exact hns hsym
  have hf1 : Fact 238 c true 0 0x10000 := by
    simpa [Nat.shiftLeft_eq] using single_fact hcP
  have hf2 : Fact 238 c false 0 0x20000000000000000000000000000000000000000000000000000000 := by
    simpa [Nat.shiftLeft_eq] using single_fact hcM
  exact closed_16 c hn hf1 hf2

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1.result
