import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Step Green14.W_3_17.R1.H2.R1.H1.R1.H3.R1.H1: hypothesis H1 of reduction Green14.W_3_17.R1.H2.R1.H1.R1.H3.R1
-- Credit: @chelindos-eng
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/342602 (commit d25504a6aec8, by @bigdegenenergy)

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R1.H1.R1.H3.R1.H1`.

The target statement is identical to `Green14.W_3_17.R3.H2.R1.H1.R1.H3.R1.H1`, so this file
reuses the complete kernel-checked certificate from merged PR #342602 by @bigdegenenergy.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H3_R1_H1

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b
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
        exfalso; apply hn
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
        exfalso; apply hn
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
      exfalso; apply hn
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
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17) :
    Need N c j d 17 (shR1 (tiles g (low N)) (16 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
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
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let b16 := Nat.land b8 (shR1 M d8 b8)
  let st17 := shR1 M d16 M
  let f1 := shL1 M d16 (Nat.land st17 b16)
  let st16 := Nat.land st17 (shR1 M d16 b)
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor f1 (Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b)))
lemma force15_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let b16 := Nat.land b8 (shR1 M (8 * d) b8)
  let st17 := shR1 M (16 * d) M
  let st16 := Nat.land st17 (shR1 M (16 * d) b)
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
  have hr16 : Run N c j d 16 b16 :=
    run_join hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 hr8 hr8
  have h17 : Need N c j d 17 st17 := st15_need hN hj hn hd hd'
  have hm17 : Masked N g st17 := masked_shR1 hN
  have h1 : Need N c j d 1 (shL1 M (16 * d) (Nat.land st17 b16)) :=
    need_right hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hm17 h17 hr16
  have h16 : Need N c j d 16 st16 :=
    need_left hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hmb h17 hr1
  have hm16 : Masked N g st16 := masked_and_left hm17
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
  exact fact_or (need_one h1) (force2_ok hN hj (by omega) hm2 hmb h2 fb)
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let u16 := Nat.lor (Nat.land u8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 u8))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let r := Nat.lor (Nat.land t16 (shR1 M d16 b)) (Nat.land u16 (shR1 M d16 u))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u (Nat.lor m8 (shL1 M d16 r))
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
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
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
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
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
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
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
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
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
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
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
    (hk : reject3 279 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 279 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 279 s :=
  branch p h1 h2

/-- Closed for colourings with the prescribed cells `l` whose first `m` reflected pairs disagree. -/
def ClosedP (m : Nat) (l : List (Nat × Bool)) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal 279 c → (∀ q ∈ l, c q.1 = q.2) →
    (∀ j : Nat, j < m → c (128 + j) ≠ c (150 - j)) →
    Fact 279 c true 0 s.1 → Fact 279 c false 0 s.2 → False
lemma up {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (h : ClosedState 279 s) : ClosedP m l s :=
  fun c hn _ _ fr fb => h c hn fr fb
lemma vacT {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (hq : (p, true) ∈ l := by decide) (hp : p < 279 := by decide)
    (hb : s.2.testBit p = true := by decide +kernel) : ClosedP m l s := by
  intro c _ hl _ _ fb
  have h1 : c p = true := hl _ hq
  have h2 : c p = false := fb p hp (by simpa [AtBit, Bit] using hb)
  simp [h1] at h2
lemma vacF {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (hq : (p, false) ∈ l := by decide) (hp : p < 279 := by decide)
    (hb : s.1.testBit p = true := by decide +kernel) : ClosedP m l s := by
  intro c _ hl _ fr _
  have h1 : c p = false := hl _ hq
  have h2 : c p = true := fr p hp (by simpa [AtBit, Bit] using hb)
  simp [h1] at h2
lemma one_bit {p x : Nat} (h : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := bit_up.mp h
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega
lemma fact_bit {c : Nat → Bool} {v : Bool} {a p : Nat} (ha : Fact 279 c v 0 a) (hp : c p = v) :
    Fact 279 c v 0 (Nat.lor a (Nat.shiftLeft 1 p)) := by
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact ha x hx h
  · have hxp : x = p := one_bit (by simpa using h)
    rw [hxp]; exact hp
lemma pb {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (j : Nat)
    (h1 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 (128 + j)), Nat.lor s.2 (Nat.shiftLeft 1 (150 - j))))
    (h2 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 (150 - j)), Nat.lor s.2 (Nat.shiftLeft 1 (128 + j))))
    (hj : j < m := by decide) : ClosedP m l s := by
  intro c hn hq hne fr fb
  have hd := hne j hj
  cases hl : c (128 + j) with
  | true =>
    have hr : c (150 - j) = false := by cases hr : c (150 - j) <;> simp_all
    exact h1 c hn hq hne (fact_bit fr hl) (fact_bit fb hr)
  | false =>
    have hr : c (150 - j) = true := by cases hr : c (150 - j) <;> simp_all
    exact h2 c hn hq hne (fact_bit fr hr) (fact_bit fb hl)
lemma brp {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedP m l (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) : ClosedP m l s := by
  intro c hn hq hne fr fb
  cases hl : c p with
  | true => exact h1 c hn hq hne (fact_bit fr hl) fb
  | false => exact h2 c hn hq hne fr (fact_bit fb hl)
lemma fact_zero {c : Nat → Bool} {v : Bool} : Fact 279 c v 0 0 := by
  intro x _ h
  simp [AtBit, Bit] at h
lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b <;> simp at ht <;> omega

/-- Root state for a red first agreement at pair `k` with `c 128` red. -/
def rootT (k : Nat) : Nat × Nat :=
  (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 (128 + k))) (Nat.shiftLeft 1 (150 - k)),
    Nat.lor 0 (Nat.shiftLeft 1 150))
/-- Root state for a blue first agreement at pair `k` with `c 128` red. -/
def rootF (k : Nat) : Nat × Nat :=
  (Nat.lor 0 (Nat.shiftLeft 1 128),
    Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 150)) (Nat.shiftLeft 1 (128 + k))) (Nat.shiftLeft 1 (150 - k)))
lemma right_blue {c : Nat → Bool} {k : Nat} (hk : 0 < k) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) : c 150 = false := by
  have h := hne 0 hk
  simp only [Nat.add_zero, Nat.sub_zero, h0] at h
  cases hr : c 150 <;> simp_all
lemma useT {k : Nat} {l : List (Nat × Bool)} (hk : 0 < k) (hcl : ClosedP k l (rootT k)) {c : Nat → Bool}
    (hq : ∀ q ∈ l, c q.1 = q.2)
    (hl : c (128 + k) = true) (hs : c (128 + k) = c (150 - k)) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) (hn : ¬ Goal 279 c) : False := by
  have f1 : Fact 279 c true 0 (rootT k).1 := by
    dsimp only [rootT]
    exact fact_bit (fact_bit (fact_bit fact_zero h0) hl) (hs ▸ hl)
  have f2 : Fact 279 c false 0 (rootT k).2 := by
    dsimp only [rootT]
    exact fact_bit fact_zero (right_blue hk h0 hne)
  exact hcl c hn hq hne f1 f2
lemma useF {k : Nat} {l : List (Nat × Bool)} (hk : 0 < k) (hcl : ClosedP k l (rootF k)) {c : Nat → Bool}
    (hq : ∀ q ∈ l, c q.1 = q.2)
    (hl : c (128 + k) = false) (hs : c (128 + k) = c (150 - k)) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) (hn : ¬ Goal 279 c) : False := by
  have f1 : Fact 279 c true 0 (rootF k).1 := by
    dsimp only [rootF]
    exact fact_bit fact_zero h0
  have f2 : Fact 279 c false 0 (rootF k).2 := by
    dsimp only [rootF]
    exact fact_bit (fact_bit (fact_bit fact_zero (right_blue hk h0 hne)) hl) (hs ▸ hl)
  exact hcl c hn hq hne f1 f2

set_option maxHeartbeats 0 in
theorem closedS : ClosedP 3 [(129, true)] (rootT 3) :=
(pb 1
(pb 2
(up (k 0 0 0x0))
(up (br 162
(br 160
(br 118
(br 179
(br 101
(k 9 17 0xaf812eba84b93a9782147933c214af66c2ea6155f0c36b4615b319918ebe874db1362c297d272d59931856ec4bc2acbf27465c4e5992bd770cf1994bc2ecb7b667984bc5e4c299eba8af05e4b70cf2ac63bb6ccb1e1d55e45dd7d1d96146b4ec83c8a11e2c28d15d4322ba9791ab6149d0569e62846187995e1ab57cc79561565f8508ab15e67b321852f2978bcb463cd3f66d730274579565f85d5773223665dd850b90bb90e6ac3d95a2757d4bc6ac28c9784395ebb9860970bb1ab2d47b4bc4bc559bb2bd8f08b08315e5a85d52f25c559e6998c299733263c25c30a5c4792dcbb8ef0c357c13a57cab0832dcbf0910bf22ccf0339562dd8f6ac47c3f8c70b509122ccf0c728c2acbf66d530af2ea22c2eacdae6051b325d59b2fc1b12fcff91f5dc3bc664cf15e5d58f2ac13f13a272ccbb655abe1752d45b4b497d1bd18f5d42859966c614de84eb325d41764291668c615cf6cc8704597e2ec5185bcbf2bc664ba94231a5e0ef5dcc78458c794667aa60af1761764b8b21766884b9165b81de438578bb4bc5b92e10e2e625c8b2d421cab3cd8b0ab1421062fc7899922c16e9795f0c316e2ace497e4e8c789d0830fd10ab9870d8f2ac4bcbf66431e67b265780f220ccd95ec78c78bb1e21165a99e2f22facc8b999b6152f067b1eaf85592f2be16a678cc90e1165b97ed585cd8515f0c2bb6c79560af2ac3725788928476477585275990d13c46f478ae2ba8438b70bf10e2dcbb19930a64cab4fd6b)
(br 103
(k 9 15 0x18f5758b18f5ccc9855c8b0a11a32fc558e195e9d855b2613b116438284af16a7a822db10af03c916d895655d8f62c17e55843c872bc2bd8f0a95e56b6f4142294548b995e2fa70857856856b925a8cd90f2a47b5ac3442bcb516e1065c84395a15e5081acb514254820cb52fd3b0b50470b72d4b98af6c430a5aad616a5cc5ccbf4e4bb0448b53bc5c8a115ac785c8a94e410a9c8ad5e41c4709795ac2ec578c73d4791392fcab0a51522725c80f69c9720de7196a16a438429423222d49c97e45b561a22bc4e43723e9521121c49c94a2141e4d52ac354488bb0579c24284295250862ca3051840a7231c449563c85d95e1462eca116b1762a62dca12a4ad0f517615a5484390a0f22eca52fd990a91c908f1427c96a0a93e4891c20618508b55cdaf66c8b05f8b508944d6b03d4c7854b3238c79226d5aa62d6b9815e89979204618bc81e451af2ed9ef05c96a146509ea10a2b45f8797457366cab16b18f0bf4e57305cae6156b585b9425a97617610f73c66ddb1ad74c664f52ac3e42e47a8ad2acb562d75)
(k 9 16 0x579261264ead638c5598e09d90e45819921cbf274bb17231c332ba9562e20a9b62d5b0a2e2ba8ba985122ccb220bb0f2c28f52fc3225f9864e830a4e97e5585f8c3142142c895e30a528ad0ab2ba30a5b4bb2e5bd09715516e2b4664bf27417e3d4b99562b42ac9d31c89030d6d3527c991193079644d897531eb88388528af1867486185cc873ccb90af38c122dc95a16930c5f942c28d096d04ed773165acd0b62c298f574b53541061d21ac5c96a2ad6b0614a12d4568508b516b22c1945c8b52ac2d65495a4385c8a10cdaeac285c9520de56af22aa6142a4ad274c33840de5ac2b53b2bc15e3c56b30c3c4c708d0ad15e6197618609164466cc5a725d8438e316e15e61a764b86193b04baea4fcbb28c07d2a436aea3d4578ba93a2ee63c3d4af0c727539079871114a90a91d45dca55d46a8ad17731e176cc85dd8b31e57a721e21c254ad61864e90e0de899561aa0ea3c42a4c599922575044952112cc93a1522245d90a2da13aba85d4a921591035a4eadac58d5af210a6657509d5dc5ccc593b2bd392fcd1)))
(br 170
(k 9 14 0x9c81e4b51b132c688ab86b58b336af8afae65dd3917130a644579993545c413a6ab32b597e1962726882756f1ab5cdad0b52e6295850c2ade2de3726c573322d59aa0c2ad631eb99aa2e6b795e32e5f4355850bf62cbc8528a113a1962ecd10a92fc17e3565b93a32e578bb355736652f09798f2bed88cf065b0a33209d664a163417e64c9d0dc996c298f065999244448a16357318d5b426d7135446c619528983723883eae6865996634bf28471112cc8d08c885f88732dc91ad4e42aceab32688658638b59732beccb0a12e2acd13849d0664d50e1614791991c24e8a989d332688c79852e27894a0cf1e4388d886a85199e32c619731e432c4d8c33c5850659ea408658dab1e3225f8e49423d5712d44bc2241862dcaf90e28c970b990e30c5b97e15f2fc9c84eb22559a20ab17e5286bd532d6bc8899731c65a88983e956c799e0d125c618c28a12d42944e95670952ba86185ac4e861a362a646ccd9365a98e30a2846c4c883cb0a30a54cc7aea2e254d1b1c9362ae96a17e5749d354e9)
(k 9 19 0xaf85499e5a433d530cc9752ba5f4c699133c214102575c12b4ba99616a274d52842be5589f15e2ec5b831ea993e4bc3325dabe658a995f25e5d4d108dabe2eaa999ec582d4d53a40d55dc2d42bcbf5ac619d216b2fce49ad0d119ecf832ccfad663d1362c6444fd2f04fcd5b4e13f2a4215ab35a9c93a688fd2fc71869c4597e644cf0b789cb565f996c5835423cad46c15a678cb1aac5a262d60b924d1b0c289fb4e5acd597e6a85a8c738c2e2614b518e619d207c98e10e678cb1c6c78f55d55f06795a344658275af354518b58cdaea5f834e5f8e79ab32d131c91c96ec724d6b1eba8d5854aeac8b1608789f15a4d98e07931cb90d589d31c26cb52dc0e25a986175354bf3a5535b418531c322d59992fc6146158f5d55f2de55c5d462cbf1ab236354e902fc619d2186ba9aa34467846c5a9d2638d88dd8cc93aba99631632c2ea559a23a4a36155315f19e11618b3365499e13a57cbb99b3547597e1a20ab33d7517e31ca30af16e2fc639d2b9a3e18632c679130d10cb18eba8cf07caea2ea68ada2da18b34433cb6b3630a664cb5d4bf09f2362fc5b8c30e11c65a9d209113a214d1042b4e6782ad8f31638c63ccb0d3b1617ecd8cf31e68aea89aa61990d39a2332658cf62c44d8f326baad205fb4e1521524299e32d131d2b5af208999622631a214c896a67831611667b4e13acd9965f846cb897331ce954c1d2a98bf5dc17e3a5535bc32c4e8c718f15e16a2ba2bc8533d1325e0b98bf31cb53a56b18d2f264432218633cb546d7106597e44d9955d31)))
(br 142
(k 9 15 0x1de2ea2d6588931551975ccb39864e830d75054ace6445ac55849952ba9e638c9516b04b952b38499de38cad1550f30659913ccad0b738d670a52fc9106cd750c8aea4a8ad3cc0b12dd7538cb534424c2556b2e62ea16b5d5553bc294a98f30b513a3bc275536845b86153f0c73bd6b0af63d6705545bae62aaa9aea16e156578559762ea5aace71863ccb05dcab2dd731850ef2e663c6642ad85574b89755ac30acc8614915a59d59c4ec63d5317559c54c5cd9b5bc6845a8a996e32ab9850b1ebb83365cc796146157731e17565cb55ac0de59cb785fad62d66c57361491554f735430a6649d2ae33256824c5b862c5596e11632d8f5d55347c2c45e4c799d1aa7b8cc8658cf63c27cb5abeba86ad750a36146889518b47d750ab12a7baa633eb59692ba5b8abafab982be9d9ee0791564a8d682dd53664c593a18b1532ac952a42a4b55d40c71a6cc92a0952d4598c33dd6b5544ec62c6753b18e378cb0cf0cf4ec31eb9aea0792845c8c593b2a59d5f433c558558559662be2accf62c6642b4bcb3a9d92616a0d519eb9827575376a995617357c54cbb86babec5b2612e1424e8831532accb0e4b1e5e53b2dc63c688de854b8212268af25740cb2ac9d09d091344af1792c4568688c32a463b3215667c77afa19d3bc0a93bc42956cc8cc85b8cb2ad3f1b557c6ad8f6156b59ce1)
(br 126
(k 8 16 0x529911714bc48ada1c65b57516514a0a5594c7b326441421c6284a56757507932a284285a916b3d5711712dc5c56d0508af63cbb85096e15eb5aba08967411267430cb9b225598b1765ad7518f2d6ae92ab39aa16d19f5c45c5913d5716a46f58f32a5a4ba83d5c106f6a59907aae25b87ab222d65c56d59c05bb22b3aea4a9aa1562ce5f4156b38de2dc409ea2e6718549ad33e0cdb3ec79931ad5f4c597322c6a42fa45adab299503e8de9ea458cb5c5ab18f1ea254af0a50b5952b6aeab382ac65ace0da2956b2eabc9e26796208b2944c96717e2a64b8b1142748678c32ba0a56455300d58de598a15acab2a60952ad9b31c2ba0c254956658d700ad66d8f2ac6f08b17d1660dec7956528254ab0ab12a574af152b599e2ee4ec15a284af067afa5482a57910f5f49d5acc30c715213a2a4b315a17d4ec31cab0a932ca10a120c2be54ccb3164b825d9d0b4b3a508ad574b759ce1)
(br 106
(br 182
(br 181
(k 8 15 0x175274d11d22c408b2bc499a23e479869427d712ba389b93a46f4ba8f735c15e5f9d20fa1bc61ace7c8634e9704588498498499a309365cbf3dc32c65cbf3d4799a24eb920b89565c86a4f70c690a6a46147cb727496a1f21f2ba8c687c85a95f61487b7274831a5a8bf3c274b524e87c8ce8ceaba1675d416ac69d26a4ce9f24eb923086958f1c92ce3a43bc1eed09c959c33ae49d2c78d08674e97258b5741de3527bb1e65d710579d25c593047b56342ba87b8e9575850638ba17e15e15e5f9d215e59867cbf18e6b86b9864e835c9d1663e88907b9ae13a5f8b315e46831ed29a93a430c5f8b3966dc9652d4f91e41e6b38c58bf13f35c62c7259d59cf90f96a41eed08778f30af057b3a5f9ee2ee2acf5724d10d7614911a50d5b76c29c919359ccf80fa59c855c424c44817e45b564fc6995a15f44c2b5672cc2fc1f4b12943a4588f72d46d7046a42b4468a516a2ce57b926882bcd15d4f1)
(k 9 15 0xaeaee2ba54d8b674c98bbaca11b5dd7118b0f75dcb797369c31aa999315362c18b13aaf8f22e4226a9922c282757530a62d670bb98b3225d45796a3c40b22147a855b3a4692218631646c6f0a5156a98b38ce975326af85faa6498b395e4e9a23760f359c2ddbb62cd3abad08b78b392f62cc88b38d58ce9a5156c5abe2ce9d869d8b18b67553034a30d5f1e5710e954c9d83a5532ce7cb26644b7069d3b356af85d55f66c57d930b88b8b22af8af8b39222be789a23e4aeb160e91a744d8b2ea31ac88c888d9d2c9aa6498b999335668c6959f57cc88af8f162d7118b5bcb38b899154c15f38c78b921e238c7b9220912fc9d3440c21ee488c58f2a99f252b8a0bab361de2ba5785797509334c15d1bc791625599e0bb2ac574d32dd8b326b382d2c597559cd19930cb3162ca5dae617559cb78e0ae6cda5e0f7574c98724ab19d392b49ab59d3b0d32d213a8985d9d217666cf70e49ee9d8698cb64cd5889827dc9356748d79733dc67d9346c3a4898c5ae646cd585d9ee0d19767ba76d38d091b0d78f96e43e5c95cc68593356baabe35609b31c2dcd30e33925a9913a421c7186bc791e25a4c89a16142d431c9d3e5750678c72b462c9702ad752d4e31753bc65ace18e2ac5b8cb19e13671a261720d72d49f16225c6984399607932cb70c2aea1962e59d2acf754d8f))
(br 170
(k 9 15 0x2ce69854caf8e9b1eccae60d71e62556b2a657c2dd730f71975acafb321422fc5b98f1971b94bc89ad61bf6647a5b13721968face48b0a09563c1a61c632c4d9ee5cdb133ec2aee1ee0e125467cd5b0a705772d65cc72575153070b163cd6b16b25e2d657c5acc76accba5e2ce3458f12a708c79ee3cd730a995f1d15ace15d5992741de44d6b2de065956332508b55acaf8508d15dcf70911a2255731e5199345750a10a995f0b7196b59733dc5f9221c60915dcb59733dc3844bcc783dccb5ac3dcbf245991644a82fcc89226891a30a5ace087b9a236816b32d2f32270863d5325e57c2dc97ae625e79b320a14bca98cd863d995cd5f1a131e376614b75dc5cd6f18f32e0de196558619a62fdbb15f19f2dd735acf705acc71762fc5bb0a724e92758d0ab33219b5bc54c62c898579ee67b1e1566845f8f75dc6f19f06c57763d6707bb1eb89262765cc5cd8f2e22a6b78c799d33e2a62fdbb08d0791c23dd9d59c74aee5b82e25a85789534c5089d3a467463ccb85584a9a6ceb621bf2bc77b4218e3ccc7863cc73bd9959c1b1634e919f1c93a5772fc16e3cd8518f16765c67cc7b765cd770ab1421972fc1265f8c316e5093a0a1724b5634f75ad5d)
(k 9 16 0x2b5990f71994bd8f15309d6cc3924e83dc9d54ccb96563d751535a41c6978674f91b17049f9a30b704eb1eba8a56646457157cab821cdd98f13a528d883847c93aba96ea9b1a1bb33e2fcb715f0cf0b754c6bc2359d2ad8f44d5d06758f332ae97118f2bab281ee4eb323e5750f10f728431e6bb5239a7487b85088d0e9574850f92324e8f16741f467c9d16a16a568569e2e0b1ab580a56ad9d067b1ec687b8748d9b326457502dd752759d18d04eb326c5752b46846ed8f5751f54cb488d98b1b15cc2442458f3323c464456b6219d1a7274f709d5d4274e947d8d0f7226aeabe08989d57d8d15a31aae9ab5ad8519b3165dc7056b05d1c21e2615c163cc897518f2eab482ad1f0f154c5287896e1eab5ae26643c4d103c573173326c798b1a2f486ccdbad66acc988f84896b2dc2ecd1376b987a9bb16663d8b6640f763c698af5dcd0863d732dc2545b85d9f21662ecd162d69153059b66ca8d5aee1a936ecc877b2e1bf6a4e1b56b58d5b3663c3dc65b42c282bccc8c763c2445acf11c2c28b58891853843858f3224a8708b49e26885ac356f4ae64a8b5977344055b824abc21bd704f162c5ac488d166467c2bc9518b664664d163d652b4ba81f2d08d086889790f3856b0d11733e47b8cb63dc95d4345910f51e62a65dcbbb2e6dcdc9ab37eb59c216b5dcf7052aa61ab5dcdf96e57c30c7b8f32e6b5b0a1567247b9bf63c6fd916649d6742e6c78c597715a5b8d58b7614615a10559e608510f27599362bb8feb5263c6c4cb8d8b866646fcc7b56c2ad60cf63cb585a58f18f57c68da11a13cc24c214cf15615e79ad62763841d2385a35acb762c57c6ad6b16b684cdb0a067b160dedd8724cf66c9db1e31e6ecc59ef06acab5ccbb2dc724cc9ab2e63763ae32eddb7a68cd5bc21976c47b9ab66d6b5dd9d57567)))
(k 9 13 0x25e2c42dab39730912ac5a84685a902176554932d611a5593a68859cb685bd671625d57d2d4d709d049ace2d64e84eafa5c8ad0870ab2045ac2ea4e8ad204204b988d0af0ad6c4995f423e2bd8b24d672d4d3069972c296d1a22da33a68b1e59cb690a12268ad6469ad2264693922c69b8a5acba96a0ba8e22e659c8d06f0458deb89325aafa08d2eabe9622ea0de2fc55ace2fa2fa1022e662c952ad6704a96a08167cbf2eab582d57d06f4b559c59d6d5ad1334cad33c2acb58cb0698ad17631c65ace5a86b96215a15a1162542ce4cafa4696a15a5899e04891a1673324690ace9a25b8b38b693a024d671e444aea0b6ace6891a0d8ace46afa0c2b3ab389cada5f416ad697d5d49d16905d2262fc912e4d304993a6b9f20678599a230a5c97d674588c296a4685bace54d792be2f2b996b1672ee5aca995f614272c2b5a2a615654cd30952ad672aa57dad1965ad7506457533a33a284b598e32d675f49d05796a15f17359cab0488c28916b56762cb59a62cebe8cb2b4e1)))))
(br 140
(br 106
(br 153
(k 8 13 0x2ec18e55aee15e9dace0ab18eb3aa644c2bc15363cab5d4cd0ef1fa0af2347915a1fa0fd2cc7931eba9136644ec7985dc5dcb731e2e6b5aea44c2347e8b31bc384b71de4e87795a3cd6716b2fd9908c1e6c78b3aee2f65dcb48c2acea9854d751950f363ca9ace5cc3356971463c12ac0b565d56b0638b711ac6854d5515517eb59c254c7993b2ee63d672743cc3847993a5acad061ace7eb32278b38f31672d67c8b79732ee31a5bd5930ae78ac856ad22cec2b7a06749d6046058f06392ac687e89d615670bb96b634cd6ac2d25599b1af17b3bd530aaaa6c7859d8f1552ce4e9e65ad750af1556345686f18e3bc79ace5541e6aab1e33a21e66d7554c2bc658589deb593a2a62c4186d797359cfd6647b059c166b39dec7a763262ce334588bf3bc3bd8f0b10b12d4669c6a982bd7519a2fc19a718af1862fd675dc04f9752ce4eb32778b3b0ab586842ad8f2d6ba85d8ab0b12bd673cd6d)
(br 181
(k 9 18 0x6193d10a08b32c342aa95b06f33a0951ad8d59c1a2c69855649e9864e8688dc98d16259d852d42544749e8f20932ac5b8ad19e4582844e8b34f4368ad2d4d31692ea32a564b497533c65827c4383cab6508aa93a15a30ccb0c32bc5b857cc32cc1862ea5992a67b320b70b333c8b0c692a619a66682748b059d6d30d850b9b0a30caf0cf09d30cd31552d218118d30c950ab6149d1c52bc2ac6186193a69b820b992a1e44588706f2cca130c2245084f92a5f86194a2b4cd16212a59c21ccd17e2ce5895e05f93e458ab17330a5fc1ac448e159c2ce7e96d56c6355530c9d66409331632cbd97e2da5593a689de35631a55cd11755b455c458ba8f64a86ad6d0a112a1167eaeac285683349522c619a6788b6810e5a8ab3445daea2ae5b49d05989359c23c13a559735d4bb09d0f258b3217311a1bd991565b4af0cf1555d42542549d30aac8d184ab1e9e82758d0957043bd8515eb384286193acc9a67982bd3d030d9917eb381eda715727d1327a0d09869eaea4e8b504c8c34f45a9a62ea13a2bd6717e34c30c578d34f45ab1a2d25cc5d4d733413e19a3c83581ada76accb8619262ec9d15e6b8b55b4f9)
(k 9 12 0x33d672ee2ce9d879ada368b6abed18af9953022ea55457d3d0b3abe5dd6d38c6346546553d31a5b96d3c4162ca8caa7a79a922b613d6bc4e96d57cca8f361421c6542245cadab38bf19a7c8ab8bd9e61e6b388d97316719b5d412a6997e5b55b5dc2f62ea6655b384524c29e2af8b68bb94a19a888af96e09d254c2ab29d87988d95b19abb8578b38bf2d4669994ec2b65b8931ab0cd46c47c335492b6bab7619acc8788b515a69aa6ca85b8930669c23c55f0cd684cc9773845dc699e22eecdab62d232ac0ace529771674442feaf9772dd3b05795656c1765b99957d731670d321cba8439fa2ee6686696907eb0a605670668b559c335775d456d736ed536c4c316902ec872b24b8fa1e6468558b6926498b71c25a4799622fc12e5ccf321c3ccad2d413b5b4a99de1774ecad8e10bf5ecc30931de0bf5dcaf986d18528933e45645646f3327993a2ea17521cad15f0a51ac2b42b452ada5645b57521c4a8bf22c2b29d8b68ad63caf3c4d1)))
(br 126
(k 8 16 0x5b45b45ec5e5752e6a98bdaee379591772ae5ec2fd5b2e6be8439ab0cbb32598af1995d4b3852af2b583c8bcaea6b98617331c5ad592d6488b905d2241a4950b9ad64681125992a28c32a3495a3786188b294cd0bc94e29417e2e91613b30c2cd6b11663c6f0599675acb92a430c5386688b3322a56b2c4102618408955ac295790b315e12ab58b5aea5e4cd1791755ac204c32a42ccbc856d792862f2c991616d59d6b16b14e57859cc2ad6152bcaea589e22d61522d64098a6b99e09d23e5c8ac8c331423c23cb30692840f2cc95d2341a44695216b5cc1165486449511e3c88d30c31e22c89574b70a707930ca517d32a4cc30d792d6574ab0cc88715322caf88f30cb1334eb063866422ca95e45ec46d592faae99a07d02a45d22ccd5e4b133ce3)
(br 102
(br 136
(k 9 17 0x5788793b2be4381a2c7ada5ecb982a67b88b5755f08f3322bd3b2ac29cbd99e2be2b65cd530c9aa6634afa922a6cc8344a512ac88bab2a173664b3ad60caaeabb96b30c33cbf8ad96718f5ecb78bbae699830c9d14a2ac469a26542542cc618d33456b5645dc5385a97714ed69990955ac2b4538b312a618a9977186214469a2b482dd770955ac2cc6285992a618b48254c3664a11572d6524a70538c325433230a9256afa2e6af95308d5acbbb3256462cc697f18f2eeb3b622a62eec68bfb1ed68bbb4a12aca8cc879456c61664c592a18b255b15f42842b46d11ace85ac5ad775cc5dd8b2b6142142da8bbb3abfad2ae9c20de33cc795f2a613e2c4f716e6b8bf96908b5b423d750598a738214e548955ac5dcb7063c9f5ad5316b16b54cab5cc5a4ad96d2be10e4cd531ac6c45cd3f09f17f2ace105fc9f2842cc5fcab385991532ee5baba1575b45ec5d56d54c43d730a114e23c5fad6142ad8664ba9421f57f30ceb)
(br 103
(k 8 15 0xf908d152618a706295916e468a98bbad6caaba1c20b31bc8d06f0fa4883e9522287c82444fad6224508b58e32a48b0b32844fb1e28c63c8b0a99c25587096e1661662ad995ad5d050af21c2b594e2e8378a70a95e4a56742cc56d5d13b5e4174378a763c362ae9690b312abe85745d664665795ac52828461ad22d25397d0a75e45cc62d670c5b2a5a45ccca98b6656b0b588f2545996e2a6bc81671a5b11b41671a46f2557d574e12b431ea98654b30f91696b58f2d457c52446ccd8de439860618b318b16667445384254ef6642546b9f2b587181e4a51c22f61c63848b63c294a90a99c22a56b664368f95e575)
(br 124
(k 7 10 0x558a99a633a314c6862aba2a65aca72dc30c34c2244e986b584e8b490a5b97d1242a6d38af81ec6f5ac9f35c15f27c1165f837966b58e10e116b1c2ae96ece8a99a62e8a988d956c5ae646d532b65b82acd157c57c57c62afa2b65b95330c54cd715f0b3199274bc98609507b274c32ac30c2aca734c2ae5e49993e2c4d75ad75)
(br 112
(k 9 15 0x9d15e29c274114911692b29d859abe378574bfab261862829c891d41d49d2dc11a998a1186be8654ac969332ae81bc913456b09996629c1ec654a7195244bc8ccad6558a496e091063922b4956177224b75745d0bc8a7664a494ace84ccab09f5ac57ca988b06f5ac0a21a4952acb709d966778538559a252427c558b7574cb167053ad6a9853aee0d15a4bc8b5aba13a24441aee5b9a616b12ab4814ebfad65ec5ad8d2eeae83456916b2a65baf21660c2a4afa6195a1963dc378b594a5642b432c9f19933a5295954c16b664a715e9d82555518f034c955556b6545a5330bbb326746c4e2ad238a674d88654b997f6ed692ceb5aba33252836833e53ad62d6378ce94accaf226633aae979564ab09516a2b4a48658554955ac9d8569732f2a994e15a67438acc9b133a332b4ad60d8b3a564b4ad6c78c699d57c654c58d8af21696559d54d5d07b9062c42ba6755334cd12dc850ac8538c32dc12ab3959133524ab0bd98656d990ad2b22b62acb70ab294619a2bb88e97704e986cd8588c35a42cecd842a3a23a5b8cd8ab08537e66ca727cbb8698ddb3643cb98684a15e4c36656b0ceb2665432acc8d093ab58ca86ed99316b590e33221c6646895652864cb497335eca90edd8ddb2210ecc868b16274b70ca96e14a6cc295a10855ad995e434c2b4cb08b1732364a86591b1166896e16e29c7b0cc89529c998b527c2546b42559514a689992ad8f54c2e6558b704eb321ad114b30871a32d65992a618b50870b311613a439862d629454d8f2acd157d75)
(k 8 17 0xa915f0ccaf2a98baad6b99d62b46895d011ab6b562be5ad991792bebb8a113a1a2af857ca98de548d20a91a56b112a483c92a3443449d0bf0de5486749d152b58ea295753ac224d30479a2294ad05295a7b8bb8bd8bcaa65dc6f0cc8a94ed7d15d1522356b0ad82a595326a98ea2f22a468ad6ba8ad8508750de2cc574b397d1a40d268af2b58dcaa60ea0a91d57d5dcad1a115a152b589b294ef30c5cc5482a4751592342a67596b5d4528ad30c7b8e32ac1733ac43c478565533bc2ce5e4ef5ac284628b357c5aca99ee153524f130d7510a052a92778d12b4b1)))))
(br 142
(k 9 18 0x59c3dc2e8992d66983cca996b04d9e6bc9a62fc6187199eba82145e4b5932ac84c8ad2c4152ceace0bc97e6b9673e409d2659119d564eb314314574e31de1751eeb59ae5c83322fcac9222ce2b22bc912947109107195e5289526406f30c558b159cc88c88d33ccad0342379861267992a2dc3bca55d43cc2dc7c8eb03112a798d4acaba8ad2d42a663c52863d5724cac8b99555acf30ef2b257cd18b39555ac1357930c332ba8d096b2b2778cc9f212a2c4ac9e6388758549e64c8bc8c89792d67995a4e9a20cf16b14e6989e8b995359cbc97f5acf7146254c32ba5682b4952c4049946b395a688ae8b91e41622ba4a81ee569160a19624a94eb59a614e6390a0a319e30cad1a246832242946179215673142ba3326057d3225e4ad17d061acebc8beabe3322c4569a219957c59d8f574554d0856af21a642856b02b5b8a1a616ebc85b99631e1a6b594e1991f2a98d09815ac2d6cc98157cc30c795f1f15ad9918f6446857934575274644b48ae9812f22ca2a6bc9816ccc78c0ad65686843dd8f1c42f67b95a0c8b46af833d8b63c5e53b59c5a4d09815adc50314852c457cb4a7a27ab58ae82acb754c34c6b9552f2b59eed88c785e5b130218f6c5e5050af22e6afb6a7c83c8ad9ad19554cd31ad32a684cf18135a6192a1532be63caab6264463cb59a15e45e565345752d4e1)
(k 8 15 0x264d70d72d67984c82655f3dc578594811491757533c302cd8c3292594ca867861a765d430d5f0ae8a51c56b6c4e105f9321464444cc68aea798f9181099b0257d75175564e10910a3384564eb02bc791467096618533cf10851463c4d111a5ac5acf935c758604ba9594cce10d30a53e459cac9c2bc8528f911a68834cf30bf3ac709864e85646b9e63c4758c799e3eb3a13a5ac33caf8c316b2be4e8b59a531e152bc84c9591464e9e66b85d5731867584a8cca665acbc87344e8f666446b3a2ead8a66049274c32f23c9c20ba356174cf1a619eba9e2be81742749935c5642e85cd59264d30d889934c950d728c05b96b2745d179264d73e41a64c8f933c30ceb0c7045b1e28c54c3c89108b1868dab20618f228c8d2759d3855d3141462742c4579a61a62fa5ac689867885899e628244a317d27413b18f2ce234655651bccf15f2b64ecc30e0aca6556b4f4b5384ad)))))
(br 135
(br 118
(br 186
(k 9 15 0x8f9672aa17656cb59553a4c70ad9672e62d65cd6d16b554d52fc2a6d59551c223e32ab396d66c759863ba332292665555b4734e133430c2d6cc95668813ecc8b393509d344c30a12d27cad6685af1d635eb78d9ae63c4c695622ccab1619e26c344eb69c3425cdab56c5556b026c9331c7184d91330c69cbf0c727c2145c8518cc949334a1045a92614b50a32b4cf66d530eb19b5bc6ad67167346b5829c22daf66c2ed992d6b985b8cf2aa2a6b996b62d2f5e417366c5cd594bc0c56e5675dc5dc5a8ad18a30a664a11912dd5b03a4b69996e5670c51a26155b0639d2332bc9850e11852d5675cc3344e8ccb0a65c664d12e2aaad63a56d6447358511f3c4a503cb223c44298a0d13c433c792b40f261830c8b33c314cd2842d6b98678c70cf30d9b2d4614c88b5b32aa85a8c319e1852d4e10b51b3214c50853446681e4cc9c216a30ccf19a50af218518e15631d553845f8c88ab34413e69c665915b45099a4eaa6e88ad81d2e693527c2aa7484f8f6c282ec7914220ccd27c2ecd50cd04f8ad1e4c71ed990c29991765f8cd1a24385f5671b95b4aa9562da664384be8b559c27c314e11a2aa8b3b0a61ad605a9aa2ee59ccd18a558b396f2ee34e292bb93e0ef2ac2acad354bf0d591f07959cb78a72ac156aaad60e1554c889f27413ebb93663862cadae60ab31db515a5b827cbf0b69af15559c6b19935e8f85b5911776bd6f0cd29cab16d2aa59d6b1552925e49b30d536ec12e718bb96b2bc5d8176cc93e2a6538b98bb95654ce316e3bccd16b1d61673bcab3144cc59c59da332e614b99555ac0b76ad5326c146335532be2aab589996b15ab3956638408d78d7b0ab9875d670c5554b9ad672c59ca9b56056acea996b2ac2ceb98b3ad65d82da664a319aa98ccace0a322d5762ccf0eb1912ec2ecb48519e26784596e1e22ce13ab68b3912c89561162ec66454ca310e334ab081315553458f)
(br 204
(br 78
(k 8 14 0xe115209f31cad1561c2578eb0c72dc5d84444449f2ec3a4c75dcab96b1734bc1d2b593e5f8b39562e62aaae96e0e9322b685daaa2e8222b592f2be32bb206a222644652aa175c533428457c3ad7323e5e44e5552d67080d6559c21c22fa56ad6b398605099159c4ec6356b554284ad30c5acb71761561767483c95a638bf8225553162cec295b5ac30ab398b2b6bb8978439160d661ae611a2d622c644ab224372b582ee749266453b1572ec2cebb9532ac7902258d5aca9aaab697e6a810e5fada2acc28558c2abed28615a523e59cc313917725ed28ca2ce156222978c318b2ce6a8ad5b456c355676142b497af2c885f8c70717144c939554d1)
(br 60
(k 9 14 0xad95360466ca9ae659c6056b1531975ac5ad67614334194a10d52b4d791f0bb0e128c5f8cd315770bb16d2fe5ccc31c616730ce127654cab9671735f4a909a952b599e30256cb585556b16b59d8512f5fc16c3d897976b98548c515abe98e1c22a46e4ad056ada2ce28452b0a6a87486a8ad285cd1131b93a46e5673145ad55744710b39861575dcaf8c5ad62d6b385f89f1762dd5b18b0ba2d674ae66682fccd1862ee1648f0a52fc56ada47caf04c84f94a5f8ad2ec2fcb73542aec596b2b60a52fc5480d4a92b56706f55417eada3e19a222548991aa15228cad284cf21c59c59d590b39733466686695530c13e5d9aa4d4554ad96731d6b05597e2dc334c318a3553b0c2967302638b497304fb16b699aa9b7608713e13e5587195e668b70a1041956668a91732d6538898afa7a176b3889ad65699e0d52ac19a558a31672d645851ae6678b71763acc5153153336b38e5ae61d22aab38ad16709f3a56d5ac1d2554b4aa65dc9b31d8f0e31533144bc4d59101a95a5485694e2fc44c54d670a35dcc50c895a5099e1531d2628a10c530ce10315cd2d27e8e90c52444bc6189f1d2714a133579)
(k 9 15 0x54c759563bccd18b2b611a2945aca11126682acc5946156538c524406b102558a131428c3d95a396ad850ad65499e276c88a32aab593e11a0d6509562945aca716b2244d99a25c19a9d96b1ab5e45e49b24410e554bca76276dd868d2f226b589b2a4c304ecab2a433d6b0439421532b65ac9f204204a90872344eca996b1aa4499a5f85cc33d3b13b56cb58678c7224ad0b5986508c505090e6a82e6aaa5e5acad8bf02857733c61867b1e1392ed2f0bf5ad672a45642ed731135acbb822ace25e3a5790bc99ead8568194c33445b8bb1c62d659cc593b0a156ccf16b3222b64f9aa439220b68c23a4a50a52a43e83d89f1864bca109f22218a7091a0cf18b2ee439fa44827ca1354cd2bc1fa1fa358a30509226a828c5ad67384ad30c5d8268a12fc284cf0a51aa5541869c8af15a15e4c8ca23e468bb3440a330c67851ace488bf1d26283445a47d08f91a5685694226cc317638c2849793d33c2848998a08d33cbf2a48b)))
(br 213
(br 78
(k 7 11 0x25e3ac871912ed6d30a5e44e5551396441bcad30c4e44e56732255824cb554c57d5b07916ab59d213e156a997e0bb4bd6731c0d6aa9731793441532ac21cc2ad661ace30a4bcc71853a4e10244b5322b3874ab60bf56caf9911b9322b38c89d2b681ec488e9614d68d1554d5062da715f27d6d32a152c68b396d2fe654444d3afaa484cd5316d56cb3b220f93a5790295493a4c89c5554cd)
(k 9 15 0xd613d2ce619aa18ac78559c63442e4bf18f33c5acb38aaace5acb9b022a65bcb5b0a18abea5e5b42dc59ca998638d1315f4f42fce91c42fc5d8af870ad6618e315b2e62aa3a55f0c32be5ad673542aa5f95b18b14233633697ae637a1425aad6b399e438ad96b18f0c35ad670a919ea98a98c31c689833d532d6050b6a1426457333c61ace978e95e41771d29d8b8ad6aa861ae612f63c38461ad622667ace0cd4ec67ab625e19e2e69797759cad83856719a3a4adad6bc817e4bc4ece92d6bbaaa18b33ccd8c30bb08b62d2f06196a30a708709a238a1ecb699eb5ace0bf4ec5dccf56c872bc06b5ac9305698e136669562e24596b15ab395533c06b2acc725c57caa8cf27c59c6789f2ec6444f55f2dc191156b385da5e25e18506d6449b54c6144fad67498e59cc512f2e4508a992f2b425eb3b222a65f8a98a913e8999e0a959c2ce709fa2b4c30e91675c42d54916d0ba5499abc8578af8ab1555acc71550d8b6a142b5ace678aa84bace5d8c893613eb58b5a5e6384f97629231cab0b5153334bf0b517e0ba4e4b9142678a987eace61af23225cc54d2f2762aa59cc318513e5556b1530bf55454cb5ace55b762285689b13e30c5598e5a8b70e92ec2ce5085a98e708bf05d8ab31cc516d26a26ad084f5cd5c4685550b716a2ac1eca51772e656c9f614d50c514214a2d422ca11522ed67054ace5684f8a944c2945497e678e22b65ac4bc355770499aab597e1de2d62fccd2ac09b554af95b334b70aa9672b6354bf16b1aab99762e25e4c88b995f2d62d62ed67354c30bb9562ece31670b395b5e42ad7d334e118b0bf15a5d87b15f4ec2e6214d1aceb589d82397624c4587b56ccf21c79))
(k 9 14 0x66d491bb2b25a4322bb99731a1bb5758b17f19ec7aaa3165fc2eebf98f6ed6d4ec1494bcbb31e66d7317f1a20b76ec3a5b15dc5dccf56c19a352554e90c319e89862da13866056d574574f915d34444d355ac1564bc156c5b1eb38b6b360c7b1697ae60d2aee67ab634a5b4bc8aa99715532edd97f15d62c575790cd19e2fd495dc574b697d2f233d5b4ec1de2dccd1730d50d556d3b15b09b16e6686a956bb8ae824d772ce5cd8d54c156bb92f344bf08fabe276ab8c9aa606a9914ed5532e5e5770eb5ccb39862a619f57c64d5356c61867d5b1ec326a99566393ae781e56b074ada525772f233619ec586357d372b585d96b16b2ad8f59c5dc3366957721d5b07925e59c1e56b0a10cd8c5b72b68b6b223c9aa0ca2b42b56715b18659c568e9614e105b4adb2259d3916730a468468c8a5e30ca93449d0c30c317d5ad672b62ce30a6e56b1695aca997f31e3c8619673c56d054cbf5b454d672aec58574bf27654d5b354718c782fcc35bc5fcaba7616ead96716d2d233662d674bc694789692f259d6b3442ae2aeb68abadec792f16d4ec3226159b19b63c59d8b18b5e5530c59b91b968c3c4dcb1a5f5675ac66c6958b30a5f467d7956ccf22dbd))))
(br 106
(br 181
(k 9 16 0x29430c9d0792dc5d824c1e44e8f68995e13a2dc638af2fc17369c9d5d42eccd0af0bf34a2c4664cd1772bc9f1a633262c664cd18f67c67da55b40f231432ca119762c9f5cc24c9d30c30ca1162cc9210c3614578e09972da614ab6e56705793eb4821cbf13e0a115e27dbd1335ccc307d13e558b68d118627c30ccd06b0fa2ee618cc89127c9d32d553bc0fd6645aaea34c3f42849d5645d4cc8cb3343023426644e837ad0aba50981674574b5784c28235991992845c8c68c693a2e67eb0a13a6283695adcace09531a578b51590d3614c6830c450951a2156658b763419d2257531d992742ac634af0c76646f4b55742dc5a8d31562ba2fe33ccbb32618ae99666aaa7085547b066aaa56cb395e1a22e22e2898c297159dbd5b433427c558ad068a262fcaf1713356d1810fd61459d6d2aa488484cd16d67c7b15319d56c30a5c5135b42b4488615b95b5672aa45b5615b1ecaa8689355b430d575d4f11a713e0f215a5b85b8b527423c4f95e638574b715e16e4e9ae0c716ab685aaea1552dc1ac4c97e18e574b52745741e5551551bc1f4f115d2d4af24c04396ab685a8665b95549d15e5f84982bc49ada274ae96e6b91609d09d5b42b46056d22cb508908b27c5aaaa2e279c5cd5702b599604baab61ab15ab6b0a0c76655d05a926b3831d99554792ec16d1acad8ad926a985b42755522c5b4ae8ad2d4b734ce9)
(k 9 15 0x1c632c6989357cb3838cb6abe59c59cb6ae6458b695f4ec5b44857517513a34d7756c59c59d8b2ae2e2335731554ecad83e8cd54c276748f92745dc9d9532b59501ad672aa47cb7ace555bb54caf8af85baee2ced19962ec226af86c4f159c644b9aa6cd8c693d30a27a57da31550b32dc57da32b2bfa763365dc2ad5304eaa6778ab8b8afe5dd3b1533859530c12f2bc244ab0ab16d294b538c2b45a9c203595632c59c276559110deaa9867096d2741772753b0332565552ac2acb695b6449d54cef0a515e19129456cb72b455429446ace16eb685b86f2b45b55b22cf13444ec5dc9d8b762cb98cd8bb9554ec276578b762c4ec3425785796ebbab6e7855d8b2b633656c5b58b54c56c57aee1d2346b497130a0e92bd774edbd02aa558b762cb69a357c6740b338c8b0e306f63c33d112ad8b59c31e458bb16e30d73088aee2dd5b0b71552ac3a59b05aaeeadaa66985cd570b3b16c780de55b16bb85b8c3113142cd8b28cb0cd3858b57c2ce66ccf56c1d23358b33656d53074ada5c4c098515f4f468d5b15b5dd3b6655d0376c98ddb36156c785f8b705a9c6c7b16a99735b438c74aee5fc06b31c7195615e274cb1765cc16d33e2b4ab6ac5d85d4cc89d2ac57b16bb8558e12ee6186e430c5a8bf18ed589d2ad5359c25c25d8b1862e25d431638cab59c275930669c631d8f54c5c49782acc716ec7afe18654d6f031e5b996e58bb186b9aaa0c732662d531535644ed9b19d15e1d25b8ccafe5d57756d33))
(br 102
(br 112
(k 9 14 0x9796763cbba6665859d7366c2acbbb160c319731aa4aee9d808a4cc5a8f6bbab62aa3a4538c695b1d2554acaba06563474aceb58bf897ae666c59d8b07b56c554ada760cb1566897917f18e25e2ee4f8b732d33065aaa54ca70b3aee15ab997915f276be8b3a226193ae78634ca8caad6aa8d296b16b63d650870f215e99856986be823cb395e0f2548619422442b4688cebc84cd550ad196be859d9531ab58638ab0b3a5e5accb2a62dd790ad2d615abe8b5953444c3275ab0b393b1555acab09d1425685696e16733c7195e15617d5553b15508f10e13a35aceb58508cb8cf5ac1acad18a06b2bc2749f16e65ae613b2d656af26181862bd672b68889d1650af156b495a688619864687b13e2dccb1d6b9813acfaba25e3a5552f2b586c5731bb5ac5ad8b54c31ab59794eca76642a6998c89a20b7344344ab0af2d42ad3321c2a668cb990e618554b39562dc59cc36ec2aa68821d551a21bb59caa986ccad625e0ab1d6d99a154c66429ca11693e56b2b2bc85584bc5ad572a6cc8f929c196b39532d699843838c872ac5b9a2c78658a9b2a0c359c2ee2ad49564ad8adaa699853855aa62b261af21532ac1d452aaa688dc84c4c3664aa8d15ac9d5d416f5ac08754c479a2ad96e0aaaa606f62d672d6689562d623c5b8214950488d6569565a8316aa97954cb98d1855aaa19e63ccbae6b594e2aa10e33c47ace68c2eaac9111675ad5313106b2b57330cd3)
(k 9 17 0x56c56c7b0b395656ce314eca82148114e15671af20cd8ba5595b5742ac538e28baada29caf5ac35613a2fe5dd9903cb32be91a758ad0ad276578294449a226c2da439795ac5ac5ad6d1790a55546296d54ceb5d43565996b3f46982ed670529552daba8295772de4daa60fd59c5b4ad16d2e22bc568f208d16c59c56a42cb97f19c21caf0815e59906f15a4e8be8ad2ca15ab99a616559caa96d5d56b1590bb96d664564af3f45dcbf95a2dab5a767798615b2bc0cc8b23c8d58ea15f5cca9aea758af1a6618e92dc2bc688a705698b19154d6718b1a2af9562a62bca515b33c574b58b69861865ac790a50ab2342c461991284574344b117f0d108d2a56d30c9d13116d30c30da31e5990a99865b44c56b2b6ba9d616e6b8ae95315356c5389f0792d4e94442dc4ccd71860beaba3c82dd5d2d66bb322d60f25b8be97e0f6153574b596e6b93a05a96e27ce92bc2b629c254b52dc558c334c2d48505acd396e31e21cb50b527ce95d4f9))
(k 9 18 0x33c33d3d0a996b35c57c9e95b1795b4b599e458af3c47c8e92d4644255750b106990a045aa61acc31a65a8cb2d6ba95a574e1057c0c3285531532f25a95f2d6ba85ab22564e14d49d033cb68678b5adaba9e23e4718e906b93a7096a528ae96d09713a6582bcc7a765acb72da388ddafa2fa4c8ce85babac78f231e186b6aea19e2dc2ecc34842da6195209b54c5f55f06f4935d430c995ac9d8b58aeabe136a996e4e9f26b84b8be84ed392eab69ae2b42b45d56d3442ce29c8b0a72bc2ce2ce5ac8b2b646b3a31eba8ba8b59791656748b15eb699e78854c9d9a216d5ac34d670d35cc9d84e8d354c659867785b8af95315f2a6ad8b684eafab58d33e4e904599e30c2d56b18b2ac2dc579d20458af59c519750c73a57d1b42ea2acb52ba17d2d48b17459c34436861922518518c32d4ad08b033ca322c5742ae5aafa38ace4bc8d0d0844474aaac88aab32d684682556b29c59ccca66156688b384aaaa61b3a1952ceceaf21d64cc59d6b0e922c5aca71672ae0955ad7530d7d061ace1d2bc85f44f9d211a9c846b3accaba4e9c2628a98bf0a914a28d670a715b22c1860ab5ad6722c2ceb595e2d6ba83eaf229c59c2b23eaf20fa4c8b387d2f22f262ad62ae539627899e052415ebbace559969986596e33c24ca9828d532dc162b59960d7152b597915d0655ac54972679162d64eca718e2924bccd835aee5fcaf8b9828d7354c8b15932c9d96b17319e2ee658dd8cb2ac5e44382bc8d06b28456b7215e34643afab5ace619c20f631c22cb73a4fd))))
(br 120
(br 118
(br 159
(k 7 16 0x2a657cb590a25e27ca5053a5e27c872fc2fcb51c60bf4ec3d89f1e6578b70bf0b994e57c5793e2e65baea2d657c5f8b52accd0a992f16e5b4bf12f29c3345f9566880ad22d6d1565f8b38bf2b65acaf35456c34e62ccb8bf6ed5304baa6c784f92f18b179655532e225ec7ae605bd2f21c55ace56459c5589f14eb595b0ab25e19a4faa6cd827cb8bce5a44d5812ea64c2dc4f88761456c3556d69427d8f57ccb)
(br 186
(k 9 16 0xc295b2f62f6cb8aa8a9aae59c72d7717150c6bd9305faeeadb222a6b98b38b8aaa2aac2ad614a142618a48b99120ea618a53346a8a15cc6189b0aa5a8284cb0c3354ad1670b207930d353142b4529a21c618667952cd8ad97b0a55cc31ab9aa633e31a615555acd785f85faee17e24d530b7ad62dea99561a21966aa5e16b3549f0a498634430ca90a9154cf66c711853222d6b98aa9672ee16d59d6b0cf50c5ccb5aaecd90e1a2524284294d156466cc68389a231412f17ecda92568cd8f219e32c6694229240833c5f8ad344344c30cf38ca90a50684ca8f64098a0459026595aeaaa60c30d7986cd8ad2e6a9b0a3365ccc2ad6bc85b85a81aca5344344ad31c1467587583c9561ec5189b31cc50d115e0ab13eb88d131c344b71b52dad699a19a2dc5a8a992f16e689c61af057ace54c2dab39533159b2be4585483c94a2ce5ccaf167334ab1710c561468ad60a91462847d19a0f6578359a2bd99e2e20b22045b5352d42bc07b1c4872d58517135a66822cb715e28c4f827d73284408408a70f65589795325cc51671772a640857d6d6b421d852b42b4579a265b1e17e1ec5ccd50ad8aaad65f97330c5bc5f8df96f5ac59cc32ac56cb593e0c2ad6558b38b585faaead986cd82a468857ad62dab395627d8f06696b16b5ec5ad7355429d5919b2e6b78578c31af31465ace79829c528a31366388f8558fe29ccb0a513623e668ad2dc31e6584099a4f82ac22daf1bcc316d0a13345cc6586691626cb7054916224508b699b26c539861aa32c29d7727c30c32d9b55cbf54dbb)
(br 87
(k 8 12 0x31eb999b59c898b397e29266859cbf5acac8aa95909db1eb38ac9675cc336bbab63365ccac9135ac56cb5849a765f85e186bb93b59c3555513b56c1a2dfab22b62b69d853ab2d285dd672b212f2a4fd0d14e41969795abc8b98d559ccf1a22e6668b39965a43555963c5c459cb89aa4d4548b395a10a68ad6228c78cdab231e62c5259b156b785387b156bb8688cd2da2fd3b0614d55556b17718619b38c568bf22c344558b999ec58122c5a5e5dc3ccc78d5a5e5dd7332c12e718ad19a3540d6688c3142678344652fd3b0b6b361121025a8cb6ad6b59c87)
(k 9 15 0xb38b7aa656c59d6b7ac2f2a98e2ace5f4b5bae0cf5f459d711535b4b7b5e2d6d289d98b16731656c62d536ec6156b15b2d6d282e8a9b22bc8a982dc67aa6d7b1eb4856c11e61ace0b52fd6d15a6a830cbf34421cb584f92f17e16a2b54954cad9960439024c5671672945b4b396f0a1346b5986152ad99ecd8678d509e94244c5698613e3545b8e318a34467b1e0e32d4658354a12ac618b733469430c678cd152b697e16e354354359862fa17d59d9b09b0651a35b4c357c68c2d5675ac5cc6ed8154cbf1552d62a666d81066daf54cb5b0a2d63145ccc317e15267afa1522e6c08525af5f55f4bc2e617ec68b7b5ea998f0c318abea2638866cb5865ae69785f96d2aa2daadb220912d46584896e322618bf59c32c68a261fa1fa5099abc825ebe8f32e2b998f2864ec35ea493d0b71562e66199a2da3b2b997eaf8afad61a216a67857cc32b47185ccad2d603fa5e56b3630c508b732c2d45696d186354bf59c870b695618e25e3d9c62ce25e5b9960c3314a10a92fc18a272225671422fccf294048af22f25b487204c282f2cdaa657d4932c2d69796715f4f4c72b433657c3146d0916b49ab02376a992f5ccad8ddace0ad59d8f048acebb8489675ad8505bb1e1ec2dc678c317e43ae230a2ce628a508b12e5f8b395ab69aa2da5f42dac7ae22da2daa485289f1732ac61842adab890e1533f4294d8a922da524855e4cd1e5ab))))
(br 121
(k 9 17 0x1531732faa485acd719633d6d16b13f32c6bc7b89d8b5af662caf1af5d422c65b3667859d8b0f715e9d841822c8319616c61b36b59ae9e8d12d414e698d1035ece9164fc57ace34c8d0c30cf4bc59cb1067a5e594ac8f62e6539570b391a698699d22ce5682d42ccc31f42cd6b5d57d0678ab2e6458b10d32d6748d18344a55e4b59355d56d3140915e448455ad62e8998a9a7e1664fd6b08132c5589b18a5b5792665ac8b0418529165b8c70a51020fe4fd732cc519a21665ccaf2142ac688c334c2a65acb716625e5acaf0448b315e5296a0af22c5e5731530a55ccb596a4f8b783dca516f1ee4db5e136cd85ac9f5cc5bcaf1a6619d22e666ca98b9ad659463cb58a99652d25b9ee2e23c85b85b9a29f8af03d95316e458bc9620de2bcc334c2a6c8830c55b227b8458c35cc5c47927e2bca508b2d616b30cd35f4ad1492a62e22ce619730cd9af30d496545ccb38b69492e25ab461563ba52834cab16e30c5998a18f2956d3442c432a628d0ada408c8866d532f6a48619a23ba34462ae652af233614aaa8aaae25b56b5d4cd19b2d22ceb99571530aa67c2345547d25c1491f4a55cd9518f09759d6d06f11624c184af2b454c136cd96d1752da08926ccd554a509914aac80fa59d8d15a334a52dab98c696d4d4c308b19630c63422c9d9862b4a509091615aba9592cc2449f95614a63c19e30ca515a7bada68862825c8b2d4554b3852ada27cc31622d256859cf711655a660c31a6aa85c56d2ac0d72d45b0bf9162bcc319618632cab66c62cbf98516d16d32cc5857a8615e24c47acecd95a2e277434c2acf73562b59d063dc93dc64dab5b415ec78ba96733c6ad7f635735acd5)
(br 106
(br 153
(k 7 10 0x56ace33663d6d16d2e263d550adae62e6c08c2ace2d6b68b9ae235a39a0a56856d5c4c2aaa17356c5ad670b999a5b43a45fd6d31eb8aaa45b560ceab2b98bbace2d6b68b72eeb38b3b1e2cec29432fe2d663d735a4196558bf16b2d45c4b718d17162cbd97f0c6b825c56b0cb63ccd554f7)
(br 181
(k 9 15 0x2acad32e122ad85b82dcad50c619a63821862b5852e29e84c8b316a2fc5b8558619a6638d089114212216a61b0a1de4a82d4910c71ab1ee4895655c7d6341a66c4d0a4215634c950c75c4cd0cf834cc7685715b5551c168d3d33a33aaa827cf762cad82d49307bae24f8ab5b46b9623dada6796a16a344b70b75b45b93e2d4cb13d2cc5d4ce98e196c28aa27cc716d2ac5b4ba966264688b696a09133c5f8598cb5b48b16d19a32c31abf8c6ace5a9ee358b38bf0d197e17ec2ada1a2614cb1b96743446ac6ad6d2fc344cb2eac68ba95b31cad065a7a6746689e93216e5696d34c60419d68cf7634ad8d18b8b4a4d43444d5ab6357f0bf9a24d45fc7b87bb02b8ada346c286155b2aa59c59cd18d15b5751812ce69986af816a3d8c591667822d8b0cd56c32d5527c2fc6b8c724c1fa489561a215b6a5352e2b682da679622acd30439961964f893062ada62c2ac4396d09124d6709f56c659162bc5b46887915e638244bf15e2acd32b419e658b38932de898b3b762ced18dd821dbf59d971bb2ce3dd7f19717f61432d670b38e95c5a33760ad23c6581c5672fc19eb394290a7a2e23769e859c669ee376458af1a6c696d55422c1bc5787b0b38de45b5611211eb29a616d6142b52126abaab661b360b299a5b4d30d15d419a9f819a9f96e33c8b13f2bc19d2dcad1853f46156d5d55b0b39a65d58d068aea34c34cba971634b6b2e3520d16c59d18d61418122cd4b1a5d459d711f42ee459676346d0c708b63495167614254b709134459d712b4484595c11cd38a382c68d35c4ba99a2ce704b89fa34a16ec089a99f6a45d4d130ab6b5612130c30cd31852ac578b388d08d6a459cb76340ab59d7709f1672dda30438ab7ac33e25b5216e63c57acec695a1565c42ac7357163422c634a516e4a99a162634c09850b76a56d3dd73)
(k 9 15 0x30a63cb68c78cf17b2b6af897ae6ba8c89694ec59c26d5f05babe2d29d8f632cf7097ace2d29d89dab613e13eb6837b6633c6ccb717f15a498bf89dada5ccad8f6af9162e2524c68524b38b39495c4525556347d02bc22d736ac5c4f75542d25cd8f1f45699a1674bc2dd3b3369eb2a2ee1a62eecdab61675ed2f1596857b16e9e96d26c5bc8b0f70f72dc9a9962f6342bfb562eaadabe2ce16d1c55fd5f2b6d59590b697157cbb9673dd3b05dd7b59c0fa2f66ed594bc5bae603e99eb3b3618510e66d6707d07d5cd2119b0fa2b549034ccd4841f5bb555530aaae22f69e8b8afe1776ad494ec30ad58668ad34c114af1495d55b6542aaa980fac6ae65dc3dae60faa98912ac2eea48aaae29d811266aaa4d94a1162bc55d750afb0ad0ab602fd674ecf70af9162bc2b5751a6ad856c6baa6b78bb9ab2be3dc57d6f5ccb7026d5366c09f57cb72a630ad0ab631a55c57cad89e9eec087148b15ebf9774ec930c69ee5d4ada6ad89861ee2fe5cc8b1672ca0712dc39191039674a50ab11632d8f0b498f19d57c9d89ee295a2be5cc56856a761560af295670c30baae659ccf2a645857c8b24c2b411aaf9165b82b45a8c33dc5f825cad2bd3b6bd8d0930c296eb98ce87bb0aaf815436b3ac887bad216e32c2945b9862ac8d17f2be16eb985a85694a15a5b9ee1591f4af6349118d55c116c78ab1131a13dc5f86193b08b63c55b225285696e1a115f66c57d8f22c2fcc78f74eda35b4d1)))
(br 97
(br 102
(k 9 17 0x2a656c748be95a15a224224a115611253ad608d1fab3859ccf4ec1d47ead61021ec3593b2b415a5ad6d56c66c2244856b56c2d635a76748ad8569715acd32bc3a4ad890ad62765acad19b2b606b2b56b34c8b0af0da1491e48d0d795e3a84388113b2fab6abe594b30b15e45c56b16e1365285cd652b62f2a98b8ad610e32259abe458b396b2da579fa2d62ac204a1136698b58890af8d632a5e4c51124082b6bc93e3a81bd7931a57cb88478895b42a6bc96d11657c9b29418a18a4f9022d4136ad86b2957d3a41d457cb396507538abc96d2042caad8cf96532a634b69715ccafad606f22c2bd732be2d62bd6d0b32da3c94a0358de4086108708714a5e4812e22665e4b6a923c8b38b9aca0d6af89d99b2bead916be857d9105b9222d647aca224d32b5ab0468b49123a85c56708719d5acb89025e41a61b4a4b82be8b72da2e226cb694a568b98b39790cdb4631a5b5735c56b0c8abe2fabb8bcace2e2b5a760ea13e0f6508b3204244a50caae244af62ee564b697f2de14aaf936749ee14a2b62ccfd2f22f222c5798a5b427ab5859aceb88b69d11552a6dd8b9966d6856421cbcb66cd8b28caaa614aacae637635e59c52b2abea920812d64781bc3a95a458b694a21c2948934575)
(k 8 12 0x15f4f46b8cf1355b457d3b16d54c3a56b0d0abe132b5a7a6b8ad96b2653d2da4e44f57533c8b0af85f55f5ac57d5335c27a4c89eaea679ee13d33c2da67ad65796a2ea678389ae3e836a723a41c43a57934c2b6362b38d31c48d0b32f22ea4d428ca91d23e8749a61660b659d730b2ace615210909162bc142909a6ad91ace81f535033c6d4e57d1d22a657d7513517d3a42be52aeab58ce91ab6825e1bc8b15214a519a22765acaf055aa656c1d459d650b69025c57d11a0de0e6242b297e5895f5acd32b4c51731660ad96b204ad5d4162508a932c0b359c8d0b99163e83e9795d424428d7505acb359c68d731671675acb10a50e2162bcab64598a678568bc8245672b66299e57820422c5f95228cc507916b30a5c575022d5f12ed584595b5d422d6b3a4a535cfd))
(k 9 19 0x2ea66866aae0b9aea66aa62ae5ccfd07d05b8a71671bc2bd592142b22a48b1f4fd031eb68ba458588811f40fa272588549711a62e916be98a1672a6458cdab60a98de2e6589161163e98a5285284f8ce9422ca33a508c55cd9b3160ab18d2fd9b0ab142d5aa619d54d3b2b62e825e29c855cc3f4ce8c525eb387e88554c54d5b2942da428b89fa56cb122c31432a5640fd22ca55959b2f6a4aea66af20af1167e93210a22c2da4587d5d42da2da578fa12aba83d8b32ce2e6614910915e450ca719f19b59cbaada459fa1661167a8578f55cc9908d066d212ceb682adbd17e2da588244b6ace2e697b567e8b397d1624691614e19b5e56d5d42ac22cceb56116be8be92f2bc2a4b8aea0a52c44d5755b47d3142042cc950f72ac715711210d368c2aa5e4c69ee0f6d58589a62545547159b4845c4595215b4850b88b8adad58953f48b0c7a8659caaaea08534c27cbdaea5399ab584098105d21c5889aafa2ca31c5ec1bd952c42c45d4f45d4b593916b20427a27a3d9022c47d2da0811ecb589d96b0b5ae61bc810952ac8533456cb584a8e24689e93257859c852b60c6b2a5b4852d6b989795f2ce040872224853341ece2afa0722a41f42e8e2b6b5616d2fad5a720da1af5f4b591a4c8be86bc99234102ca83891a1745bc994f410238adade8d199517d32a5885256d1522da589351736b4c6858afa2e8549711ad2e2b39492b654c9a8b5abe3e8a48952e266aea4585d47d085143264b591a17132a116bc8af9662ac5c56b2145c41caea6684c8af8b2ad6378b79672be59457d6b2153d0b11c526a3885ad752f242ada7b96a09c91ab6822c3dcb71675ac8d0469ee2bc996344e446975314d1)))))
(br 105
(br 175
(br 104
(k 6 11 0xb7234558c513a2ea5a4cd04296eb585d4ab2d4f9058a3a19a559c60b5a3a06759c4791f2aa669560b1474254478ad96b10e548568852445599a5b8468ba991474933840cd2ac21ca911a708b593a2b4c3)
(br 174
(k 8 14 0x2fa18a4e84e99a0b3b361961565d8c7b36b999e5092619a5585d96e594cc89a8990ab1bc5b92ac582adab362aa9812d22e650b3654c22c4d88917228421cd2932c5b3a19f55424c5f8cb302c58c5b461e368cdf98b31eb3ad66a9ee05988b17433c2a6558911bd113341162cccf08b0b9916cd845b1655859cb924c5b80f2122c5956224cd18b2cc62cb71bc1723dc2dd130aab1e6693d6c433d572d4d538c17619ab596e1812d422c46cb50f70de1ee69c8b16ac5926316b5862cbb167302b584583dad65a96e6a84c893604992d45c891112284d505aafa668668449aa4a85a98a2e65acc297d2b4c33a413ab580d562c95334ab0b385599a234d513a598b393d2b447462c68d6b30a1a35acc2ace30ab985baaa6a87198b16e0c6ad6b997d0cf2d62ad8b2cc2dcad3348b0334b3b42aa8b3ad63825557316b6142ce8da921692cac58355a3316c68cdb0a9e96a2ce2e6cd91b0cdb4659d6b30ce1)
(k 9 16 0x136cd9733dc16a2e456ab659c2dcbeae6334e119318a30a0b52dd5b2ce16eb997d2b49e8408488bb2dccd3a42b65b45b4f718b38cd51692ea59c15aadafa708718bb0ba8cb56c2548b08e91e12cbb72c32c23cbb6cc3a44888b18b2ec9301eac8aea1d2c2ab61ea659131ecb7012ac58b33845b4e322c5a4c297d07b1267a8ba8d09eacd8b39c6ad820c5b8598f617559d7d07b24cf52eccf0970c69c216f5b44d5732b274b361eed583157d0c517d27a5a8614952fa568224ad6642dccd3a4142ac850aea23ac285aafa2fa5c8ba826a3d91e5093a23a6b86648f2b4e156cc368c2dc2dce90bb12616e284122508b71265f8b99720b6b16498b72b4f71966a8568d0a7a5f416e6a93a27a13ad186157556c4f4b147456c1aa5999e669c21673d43e4c51d20a12ce7b8cb2aa6a93213d2da6143e58d2fa3d99e2dc2ce5b8be9691675c45b59b19b554cf234f508d1563e4588b73dc2aab98b3b4616d33c5b8ab0a121d8b3541426a8b6ae62b45b4b38b70912c43555b24ce917d185554372c28f911a5f5670d891a35458a7a7096a1a72744a8386b397d30a5b5a32aa2da4740de6a93a1aa5a85099ab99ee2ea5f42cebe9854f46b8c08cd91d61459c614b393515acd8b967413aba9aead8c9aaa0b735d7338468c2dc3dd212b43556d0604ad5b42b58d0c29712dad1a7a5a82b4b531434659d7d0a112a5cd8d334e930d6b)))
(br 180
(br 181
(k 9 14 0x1de30c2e4f51c2614f71de3cc6144a9866a8f91132a46881aa7a97e44c19d355433dcad0f92b244c554f70f72d456aba1e63bc234f55f41865f8254c29c21522d5550c7b0a6aaea0f3355590b50951426a9ee8e83825c4b51527a88e8c296a3166153f0b50b54758f3842ca5a95d2b4384798d88f363c21d8b6ec1e6aeb4231ec0865da15c48b03ccb56ed85056916574b716f16f61423c2d4b32aac78ae85b95ac58de15d604b883bdbb614c33553d022ca112a27a569aa2865884a9c12e218f5ccd53d40d51625948b16529ccf3bc5942e8850ab162ba82456533c6a9f22ee34656cef0f75cc3dd791f26185a8b10cb2b62c422cf719f2de5396e04794e63c8518b1794fc5558f1bc2bd770bc98f3169f8af2c4ab0ae95e33e4798628668c54d8b19f3325d5312e634aad85748518f29c59aaa2ea67d7933ce118f2ba68c6754326233e2ba9e8c7ade33e98b1617633d730dfb3219f2ed3f2de63d790b70cb33e558af09516a2bd8f1752a5553cccd)
(k 9 15 0x564362d18355bf1f2ae85f4cd18a1795f45ccbc8ad63cca96a15634645abacdace2f25755b0ab15a18b33ccd18a0cd5c4d18354af1792ba62c3167a97667ace5a81f266956538102669c22b4d15dc2ec458176b387c9ea5a8a707099a68aee56cb70b2967053855ade10e2bc53976c79a75cc1de6897314ebbb7664c31e5753f2b237e63c5ccd10dfafabc95d59c50c50ccf5dc2baacadecd832adf95d0c51aa0f93ce6fdb11b1654b563c37e2ba2b59b1f2c78c7b2a68ace18f2d468aee06fd5d1a2c782bad8b1ecd8c7b2ab3adec59e60bc8b956c79b365dc3ccbb8889bb2b666ae661821d5b1a10d519a888b76ec3e42b4c3062d8f2dc63c65847956798ad8ab30c66c5bcab2b64399a1e62dcf534463c16a558b70b7102384b51622dcd121c2dc5548729c26c26dbb30c33ac58cb63ccd066aaa62c20447cb76ec2e653b1e8e85b87b96763c1962cec5b1e6695aca8678c30cf18ab6829c5696e2de3dc5a8d11f255829c2acad16ece9c205d22cad87bb166783e4ab0e134462cf75d466cad986668ba8ba8ad3dc2ca555b115b2b422d9d2ea15a34ead9866683bd913151d5e45b408f9e6558538ab3841bc554b5354618ad96f2dccd6ec16a6a8b98c796d0ab5dc2b5796ec5e41e62adbb34e6c58f62ccd3dc6ed5957553))
(br 170
(br 181
(k 9 13 0x2de63c5588f1d2cf874b1e122b796e2bc132558b73d422cef3540dd9aadf82dcd55bcbb97e33415e5a8cc9710af6fcd5066aba2d4b89855bc2d4c53a456c2e66a8cd3dcef30c1866682ac2fc488b397330c66cb5284f735466c4583dc8d3344c84f45b5c566c204bbafa2642648d2d4224488a11326a9ea6784c8b50908d8ace54c59d772d4f509d0449aa5a9d21212ce7a88e96a68821464c9d2deac847847b1e33c2ecaf59c2bce93140559eec785a8ab112cf91e2a416a314ab0ab0812d49509522430ca908b32d6f08933c32caf334f307b975474468ab0f50f74759f0c315d33e5a9aa14e0a72ac79b1e30c67cb73341597a4950ab3445d4a911d0cab826688e8ce975334d154c3548eb0a0913343544f4b56c55d18511d1aa334aeb7661ade1776fccb8cb835b7eb385a8d130a09127a2d5b15746ecc2986b795e12a1aa2148d06a9854f44696a1992845dc810852542ba6a9666682f2ba8b3334a933ce1)
(k 9 15 0x5d86a8332b39733555d2f24758b0575672ae6685ccb50ae91630d6738462830c5a9aa7b8f566c18670ab66781bc5b874849aba5a9aa44429cae8669a22b62d4b738417615666ae604a95e628be84689d354ef0e92b22dccd0a10b7334e156cc302ac6f16eae90a2365397518666831e4a85f96aae8c314216a4c9aa1327a8c58f50f556cc533d7719f2ee08e96ac785758f66cbbb160cd6546557d0cf1a233661aee16e19abeaba336c782648d1aa37e2ee669a20d518a2d457862b32c79bf0cf5dd5d62d6719b18a264314a718b0bb99a8e8bbb361711cb63d6f1ad5cc15ec59bb5dc5f59b654b517316f4745cd9b0ab16e33577345433cc2365cc136ca88896a618bb89308704e97edda22156c7aba1862de196c7aba5b9aa2ea1866a8bc96f1d259cba96a7082545aaea2fcd10e10cf1c2bc9ea17930cae8d10c33a47a84a8e9179564f33142d422cab0a91360a91025a8ba9a2559e61791a215d174a72ac204b53840952057504d96a6a877b663262f2ba844936ac986175284548c7aba2ba102d88509aa5d4b51791aa6182e87195646c174e117562ca733c1751d4a918f19e196b79161a2ca8408449a2378548ab2d43dc70867b163a55d14e30cb733553))
(br 185
(br 121
(k 8 16 0xcf86557d55c335592ce69cc7a3e15a29c1bcd710eb785889515229c2d40a6669522c4564a7314cf15731e1950b75e51f0f38cf6658f54c6556719b34e63d5d62c8b1790438be2dc618c596ea998f3dcad0c322415a669a23146f5bc1bc6195e2de778568cd09115e2dcb50c78b533462aba0c559cbb98619a25cd147c1bc18b2dd5316563cac95d47c50cef29cab045ade27ec78459de16a578a732c15969d1f0a708b10e67aae2bc564ab9de1bb5958f0cab4e63ccdade0c318a1bb30d770c599e5aafa2deac82bcc31a22d4b715d32a6ed8f16f05c916678ac95ecdace06696e5e463cb55944443358f5753f2ec0ab2ec63c8b16529cef15902edc33cec7ace0b61ac29c831a71672d41525c85498a668669ea1626a916cf99e0cd2eab28c79ee10e3dd674fd6b)
(k 9 15 0x265675dc9f9f20a74fcc782d46896b2bd773840f73bd6b3543bc6ac2bcbb0bb66d6705f4af17d47ce903b97677ab61a722c354870cd0c559432eb28bb59c7b8748d50bb315a73bd6b30c59c2b6459f22ce56cd55ac538b5b665f8ad85a9aa8f82b67a8e91c23559f074b3e5d8cf9ee9f96f0f716b56c2bcb5976618658ab1760f52ec578f75ac2bc9faba5bd8f2dc0cd2ac7b96d0bb55cb515b5745383e55b30c6cc2ad7d0ab30c5758b59c2ba22ccd16a15b2d456cc31595742d56738419a2d57d3e42ac59c8b3dc56cf50ac8e32fa668ad18a19a5f4f55e59b0e596a19a33ecd9755e419abcab208f9392d4ab0568c504285d22cbe8ad335790f99d76c42859d5759b59d8f0458ae94e6682e48b3545d42f25aacec78635131e91c22d468d5b18f332b2b3e37237219a5a8458995f59f59cf504a95619a17e5b96d22c3ce45859adac79ee12a314538574d5284588a91650469166a97218629cad0b69aa7a85982a5d122c5b4c3106166b28b294e669deb599e1aa11f15656cc316e63cad0810d10b535cb74744442ac336b7a2256cc30e11865b8c8b1e668748558cf3146442dce118a63d1d03bc9d564d505f830c875bc67ab263c1c26896e6681c2ac8c799e2dccd18f4746294e10e31ac782fc679aa38c748709ae5b812a569c29a96aca81163e59d3d4628538c696a30c6748f8b727e7099a16f4d45b89a83351f2dc3353f384ad053b1e2acac8b78d71ee31e7196e8e8628644a72ea30c56410acdb1e2dc8b3345bc19a428835d4b38f72b4cf5e435416a5b9562fc1422d48b10e1aa5b862af27488fa4218611a0cb634c596a5b8b791f2ac2aca1334ac8668a10b7156335cd16ac7aba07b30c558d114e19e2cef3b1e10e2dd3f5ad53))
(k 9 16 0x2ba29c56cb38bf0bb5bc2de47c5fab6ae96a1c22b259d792ba558458cd0abb3653859c62b16ae82b55d132ad8ab95d06f1763462ed8b59c38c7a8bc8669c63467aace2b6b78b3aba2ce5755766c55cb3856ab62b62b61eda33d459c66d5b10671aee5a99e33616a384628254e93de6685bc4386697e748578bc99e70b361762ca629dead9860811f22b467c7cb46b38b3aee19ebc8272628ad59d5d15919b2ee5bc5dc2b5a319533ecdace5a833d6716767c3bccf98f18f5bdbb0cd9d759c59d8f6ac55d8b5e5433cc27a708ba8bc8d5966b38569e6668b398a32e22c4c8484ad2ea5a8cc99a7a81c2ad870ace618708e92ce5b8f30569c2234334950b38cb9a330a9e979384b50b91422ea5a89e9320953025a95a0952b42b4cd59cf50b389916722cf5314cf03345685691a15a4c99e7a85b8b518a7497edf8132b38d73e4748c69562ba0f92dd673842865e4c5aca2dacd84c83156518d3e4b559c8e9e608b3147083c8629160f24cb1659cb897734e68cc696a7a8d3859cf31625a8b294e6699e19a5e46287486bace1a359cf31673848f30c3dc0d6b39861863d49305ab1a6797ecf819a33c74b46336384314384cd0f919d385750e14f5a330d5b2e22b615b66ce95740c51f26189e9c23d55b6156f05945898a19e594cd22c3dc0b1334cf594a706f2ac2dadd9a30d399aad8ad9a72ca628274c559cc33bd6b)))))
(br 170
(br 95
(br 118
(br 186
(k 8 15 0xcb99f5ac54d7b0b5b9abb8528a116a2e6548668b50d51462842244d99a3c83a95261b360c308b33cb50a52ee16ab59aa3446286a8490d5184369420c6adaa98adaee19eb59523886141523349f6656b17b04499a2a45aad6618c311627cd518a13e638d1152152cc8c58448811af29599335536ec5cc6356b0c2ad6bb837e635995adbb21c1e4332628d52840f24f840a5e5ac13e3c89354cb515f2a64bc5b4ab16e549ea18a0810a5665532d6668d78a9b0a5a8668618cf0c5664b6aa654af209315332c6b4c29865a8d09910b38dfada2c827d6b3a46fc57cb3b72448448c68c31c4a16645dc6147258d54c22599524d51520afb32b686192f2ee2f6b595217b664c5991149635531913325f48114904f86a5eca9112d699a1af294378a4865a5e5dcad8a9af657cb5986065ae662d2f2d6438a996b24c3221aa3bd9954c54cc31995642ce65ad657cab3449d)
(k 9 16 0x17f0e91aa56d771950c6afe9daf62e61a2c593b4bc0e9575770b56356b05bd730b9b36658b3b16978c686a8df8d6bb8d2afe9d8bbab613b04099a979533a416e8885b93265865454da1322888991734bcd10575536ec6ed7315325ecd854d6d62c66cadafe186ab855d8d1672eec8a766a8264d12ae548658c68bb95b6b45cd5334417730cd157539275cf12f2760619d2112284d54ec2f2d8aa66685b4bf99a5ed5f0509aa2a56b03a49f0872843d4438ba509aa142224810d52345499a19e4c867a72458234d51525782a4c519a0979122d65285ec8918a294c317b2f2a999a748644c29731732b6bfabe2be336b9a5e30a2dac89711129d863aa6376bd85ecb999a2bc63ad66a8f227219a4f84fb7e4742353b13930c5ccbc96754c7142e668a7218b18eb99d29780f24f92f3346887498eb582eccbae657c62c32e65b1a31d6b0d0aa657c0cb912dcb1ab5ada39e2dc6fcadabe31631a9d9734bc19d6b5fc5ac5b93b0c357d7b0df93e4ec684b58bdb7eafaae6a93acc8978c31391b40439425b4d519c29426c670af5e4e93344e419c57c57a72cc9520e90d509b3a5c90b71aa13274835471225b1038b6267865a725a85a98a2a66886789cada548112cc9aa142142439d26691606508b08b2dc438459866596d2d4628cd17f17112f5cc4ed7f664bb8c28c75ac5c46ed772f61774ecafafe644b58af84fad6cc89e6a85a8a51792a539021d6d12f694cd1711b10a56e46c5711c4b69990bfae2615a51a5644d50c30e2629d23c857cc30c354c6152f10e25e2644bc664c8ace1994bd3b1869c8bb98d322654152b6b42889a231c668116b9b327144ed6d07159957c33230d5f16d5dd3b5fc2e66140b759ccb2f627d8d18ecc8112ccb1ab6ad66a84bc8708b2dc1766693e3326146657f17b5ac5fd91354e9275ab))
(br 106
(k 9 16 0x1864cc68854d3308b186b585b8cbad6ae94215f18d5ac9d03793a4285b837ad613a5acc3334891112d608b5acb708b13ea985accd33c27c26cb72d69d89993b0cdabe276bb9535745fd6b12e498126afb364ccbd97165cb996f0a166cbdaa62be5ed3b03c8cd26d770bfb32b59862782f6bb862d5d0c5ababb8de4e8a517f1715acb50c597f33eb59534cc2eece9a12fe16e9982946685ec9d30d9916a16ab8ad64485ac62c932742d424c9d234d15b42343625bd5319b2e6af8c297b4ec6c57730c1366189d88d345950498c5a36cc9851851b1635730b9b0a5a86ecb9b0a32e9097b0c6b0a485671672f665cb98ddafecc9860a52341ac9d8499864e9a2b58ac86189d54cb9861413ebfb1a6185bae6046b32c6b3eb5a664886685c4cd4ec0b72d53b0b516e22ccd1492759503786693e21d1b1715cc618669714841426689105b52f5cc9d1320f261b32b589d95317b185332a9995294274a996e2e65d55917f19ab882945fccf93acc8c32e2b5a662e2276274b8a2219a13b6649d2dc32a0916c45bb7ec689d8cd5dcb8ad6ae9d223618d4ec689262dc0913dc9319931a18d664b899a5b41224596eb986889f0b39165b8bf9bf1bc5ec9946d6b3d45c454c6f0cd0c5b72316378c5b1a5cc27c6799645ad63422f656cbb9422b65786549d4ec458ad8a52b266813cab93a0bf93a3cada196458d095313a3dc27d6d08732cbd99ab585b432d735dcbd86584e99915e06f126e19eeb38ccab61eeb9ad60b3ad64eaa6093634aca762765ecad9364898609d29437843ad624c5ec295530a55ac2749309d2fe54c6f30c14ab68bf8ccad62ea332b5b165cc332b59964ea5e1a1244a9822c66922b584885988b0913356b0914ec9d27d3316b14a10e0bd92255aee10e9d95e23456430c55959126bb85286590e24d530635590c690ecc87b926b3ad6093214c697f2ee9d8b597b0b3956316b595b5dc5ed531bc9d344ef)
(k 8 14 0x1732d45395d3351d3acb711134456c9d84d95b5d4356bb866af609d4753b3443356b07513a294cb05b46d3144ec6293a2ea13a4e8a95d42f6ba9123a8548d23566648d14a66831444aea274b53ac6b9860469a27a8ba8474518de244bb84890a628234d13d4ef19b2a63dcb50baad62f25ac294850852042764595d054916b58ba7799a6782dc13e2bc328458ea4083c96a0755ac1d47b96e0eaac9220ea5acca91219911b2456d13609f5245ad9909b5e479294cd30ce9)))
(br 90
(br 123
(k 8 13 0xb599e30cd706187993e6b86183a96e294cd3a40c36c53d0b59753626b84a99e8e84ecb59ae36261aba1b11b13a4951021d2a4829ce290a3a55d0d894e254748b35acba99a7085286685b90a574e119e444469a219e2bc1f4b711d27a5bc74aa62eeb98345774ec54ccd98b2e6af8d7b1ec6b620d61dc4847d0913a423ce159cd75c45c5733826144f52128426ca4877224392c69a2ca8c78b3aea5c4bd85b8b4b1eb98b9afe998c597118f59cbb8b384d855912bba7638a3a55309731e27c55ae617b31666d5f2e654c2dd7746c15e19655aee1569d8c796f54dbb1112e22bec78afaeebfaba2ba32c164614d731a2ba448f627a3367155d2420f6b894230a362c69220af32c225715b42e6d28b8b62614c68d88b8b36ae9d21225b4d15acd5)
(br 141
(k 7 12 0x2fa5dc5dca511a6699e57c4f456c5299a74866d5d32a1265dda11951c6344a505b2dc18ee49b15acd51ea19b27c2e8c315b09127d6b09357c26cad95f30cc706198e5d9d215f15e47c4f9712844d9aa16e71847c5795621c2ce5587a99a11643abe2ea5dc579860b747c2dcc354ccb19b09caee54ca30a13342be37a2635a5c57533ced)
(br 186
(k 9 13 0x17d56ce92e654c152294cd3ac5f4ad95338409d5b4d50f314a66855da118f6c51d34464c614d998d6bc2da6786899a17338468a3ac78a988ea42615a103447094a6691d0cd30c31eb68cd0d14742948e9c667b36bc82da558b738c31a638cd0d10d1055b42d699ac797d38454c7099b2fa61866d6f0d519b5bd8f0c583846ab5655b1eb386684f89763c63cb707b1ad6bc4ab42a984398f5c4f34cc2dc334c31ea34435d71334618cb0a93145bcd10d119a679e60c335c628cd3a45b46c4e92e66a89e8475b12f2614a90cd344e15ac0af6c4b48cf22426c7185399e1672adb10cf186b4830db119e628f21c629c79112668bb0c73141166288714e6786298654818ec78cf15e628d096918f6c4cb021ccb3cc59c6598e33406ad899e7a90237e714e69b11913365add10b5b2e64462c6d57b0d52ad8f2245eca985edb52cec79460dab5ec790e15e2a665862d6733cf55c433e30ca995f76c3365e4c33a454d532ce4bc54d9b1535dcaf98667daf0a9b1e57c9718f36229c1db35ac7ad26c5af1b13a573614634c9856dad061b362ac5edaf6e466dd15dc3a2bb99e3362e6dc9774bc5ed711b11b564c66d851b163553524ed)
(br 87
(k 9 16 0x1c24bc1d24f41ed2f3856b156638ae8e10e95ccd506b13a6a94218a9c85ad3d18a3889791e2724a86bd3b07b5ac5dd732cc19abb8ca8bf9bb66c66ccd2da1b15fd735ac19a37a76749860c51464bc4a91a3228e82845390a668bd8575672de5ecbe8e25ad3d33c25e4ec5cd6b30c2842e6978c331c11e21cc31366a9d216b25e6398a04798621c449d2668132b998b4bc558b392f30c63c3357716e21c132e0a5eb59960519024495d08717732c2043794288822ca135432c9933ced04691d33c1bd3b14615d3553d0379aa0cd98d5fcc7ad64f9d26b85f4cf2ee1c2b58ab0e12dc1024e4cf0bb92f264cb3b4f50b70d116e978930d12ac2ba8e88d272264cf09095616eae89712f16e1212ad775cc59c1431bc6b5dc1bc33c55916b9b1e1569d9aa718b58908c309325c59d5d1675acb69aa07959cc50cb2e6196b391109991f59c679321366a9da07b16f2ced796616722c9d96b35c1854e47925e6284f5af2542e66294e7082d65989b3544099a18f2fe106bb899aceda8b79672eeae8379aa30c35c97066c8b5bd730c33365cd6b3a4f3)
(br 78
(k 8 15 0x1c5091444244d50f30de1225b9d21aa196768d17243d474a421e644409132d113b43b58b30a2ce70977684b68b6b222d6799aa1e61364989f09b3226a86a9761c26286a9ae7485625e35c4bd111a238421c6185fd6725e79859cd7384c89aa1ae748921ae1da24c384c516e35ce9097ae6e283b4cb1d288825ce12e61ae748f33541c2e280f276a926a826d2f44490986c9821cae9da1ae7986289e9ae708e90f322268a7222210e2baaf91308728c5bcb395f19535a634bcae66152f3b42ae5ccb39e66b82be4d9da09b3b4b718a7489e855a5e2224e4c31852ba6284f5391d26b9c202858d524ed2ce5ccaf9776bc4bc916143cd9502be899dad0aba15d6849e92f384326c292164431c654b6b223225b9d26a8484d52722f24e46aa5e444d173c0909ea4c9ae3447082dcc53a46444487915d384749aa445bd)
(br 69
(k 9 15 0x355713343357907089f186668d09aaae88995d179654335711c6768678e31c23357d17f5acf3196d88cd3b41aeec9c21da384c30ed0ed30d390619da88814a659da2e266b8a328ad8bf95b0be98d3856b57c33c719561862b6678b5a862d654ccb0cf2fe71b3633619ab595316757c31a658e105090a3d4cf0ca8893b4f30cf38d2f0e3485731ec11eae98d33c5fc6793e19e558679662ba18ab996e11a574d73846b46855d0cb5e466c54d73614ed0979560de678aeabe719220aeb16242cdabe2e62fab39e62cec78bf85fc8d59c334bf9869d8b8837afe57cb783b55f5ccd5076abe2fa17d75ce59b9336c29715cc38c9e97d0cb11e38ced59d2f0b9b1a5c4bc86a8cb18633c3426c5850cf5e52f19a76835521226aeaa6d78354ed02ace310a3c891152669132421e619630ced4e56d0614c32ba7085b85ccaf96e27c3b45e4751212948f30c166378479125ccf333430caf83587f27c30cb735c31a166b9b623362dea996b1535cd853225b42e6618af9ae15335cf31362dcb6ae26a9d21e625e6a8b71862cea98798eb12f2ce4f4e11573544bce312f3a5d70c30908e268859ce133c5b4799aa558b5808d6c4cf59c978519861aa9e9c207f32c6b8cf18a11e314539c2087354889a27989e870a5e7587089796d354e30f31c23145b4ae971354e966c11ac7846a761a2978cd870a766783853b30c1327aaa6195336b396f2e25b462c9daba2de5c49095d54cd56bdbd)
(k 9 14 0x7985e4cd3ac7189e8cd384185294f3354149294cd1792fa30a9eb627485c4e917f31e6a86aada5f5331210889c2be9711aa5b45f42e261a7a186b69793a41861866aa7ac2ad6185354355a11673146bcdd98b0b3b624e57d062846b7e4f5b1614bc9c204c89f5f5b106b8c75ac445b116eb88d8af27486691d0b734211ec79aa19a1666a99e71aba12f23c31c9b10e1e65d84d91f30c31c3547499a2849f0d091e142d78891965b4cf3364f8bb0e924c758c79c616724c44850976678ae97109b21cc312f10e33c61996af831c19abb8fe1dccb05938c4e44c98a0d5334899360912da6a8cf0d52ce639125598e284558b717626c718cd04c9e62ac5b8cf08121ced9962224e48904998e27ce920c31c4e47498a2ba6a8c88c8ace1395e59b0a15fcc30c50bf9865089b2dc11e638c79aa71859cc511e284362a9a26678de18519e30a7a97159c32c872f244c3e23726b5b161452466dc135a362c2afa9781dcb713e31ce95cced)))))))
(br 106
(br 72
(k 9 18 0x3162e6c7862d67286bb8bbaf610e63d3b1335643bc3bccb15d3856b06898e3d431ced09990e47ccb0cb2dc3b49f13b3bc15338477b42ae8316bbace0de4cc61a5e2ce9d81a24e9c23b5592bdcf0b999e30c77916177574376c7ad615d5bcbb96b7a421c4a9a20d16559116b61433eb59911a12d677a42316614bb8614ed2dac88d09772d67a85b5913bcb9b9230a5ac5ad216e46846856d30a1a2c69331212ce5ed955241e4384c898e0f26687a8ce0caacec28b5afe30a5fd8f2de25eb982ceb5996385772bdb16ac2bc19ac68cd5fc27d8f09f54c3355f1641e4b58b5abe6391f32c478bd95326c688638358c703098e13e6199606b21cd112a4e84a859c6f5744599a70810e57a765fc2cec7ae62da9795315d2fe2ed5f38c5fc6155f0c99dabd83b4cb5b419676ae611e09f18e358b3a6633ccb5ac1f40d66593a689ea0ed54cc78b6ad6196196b58b39732a64ecc3274458df8c6b1e2d65cd590c69a29d95e77b321673bc564d1031d7b3bd6b0cf0ac98e4d8ef15d15957c1ad732a66582cecc98e4484e9a276a362a626c1de0b7675594846e4bb8c28cb634142c6a42618658c689d2840cb12a3888d6348e8dcb3a1deb68fa09d30c778deccad614226c444b58a98ccad6685211f59502e677ad6508cf91e4584f86f13625e2a63f996292254cd06596b5ccb74ccf7)
(k 9 15 0x378af17631a6885798d4cc38c2bcf31c20de33c5d857c952765b9eeae85083787b91e2bd8f16e1531bd330a130ccd0bb0a1334ed02dc639420cb3b4b59323c83c8b595e4683bd8d0a1574458799324295f2ba658ae97338c3b4c31661962cd6b1c21664581e4ed116654384769862fe1ee3856b574a13345fc618b38c32be378990b397b5d43bc79ab268877837b7e0de6185fcb3b5637e3f9e606f30c4bccb1de7b8bb0ef1eecbad61ab57c59d531975ac27664c6b3442ce57ccb17521c57cc32245fc1c57526c32eb58c316b3bca13b49d0c314a1954bc3458f0854ec2ba1a290b1a1ea1869091a3b56b2bc1863448d2ba3b4bb07695d1e41e45cc2a6b48f22bebfaba5ac9516b1162d619ec78b35741fca495d3b4a1334396643dc15e77821c5d94a31ced02e62c949234ed33413632cf716b1ee38caf17631d330629da1da26ca51de6183e83b8c7936332768b31de38c8d112ae8f234421c248ce9a11a2704890c20614bc76b2206fd2f3ccd105b99630cf71de113224ed66432232663c5759b2ce322bb95316718e5756b32ced05b9330452bab5996136619ee0f75745dc4d9da778f24eada0af32c1423e9ea5cc5cce108b3bc31a5cc8b08b66438419e70b1a31d6b0599168887196e16612a4d8c516b08516b2756703c92a669c219a3dc4e94237871912ae8378cb03595e508284af16b2f610e9d953274ef1121a12b2a99e612a07bad63784aa224e84a8508951bccd384c30679ea3cc990718cb164a482493a1de1ac0e25ac9d0af063274a132c718468a131447854d8f2f6336b78cdaee2f69d9363c859c792264c84e9127682baa9b1e1e6b78cfaf61e6bf8b78b39c219abf99f1ea1967bad633e2ce3358f1c666d734cc7b))
(br 102
(k 9 16 0xf22745b862b2ad696613a6289511aae84384889798e4e8f715e9983dca10af3143149d30c274d10ae8ba0de2dc122a4999175cf05d14a254f729ce11ea15325e9986658f574e309d0e15746656b3cd9d0d5a662dc5243783d850b3224430aba19e32c5ac7919512a5e49d199067b3eb5aba2e6294654953dca71332ba284bc84f82d99e2665b94e459c214e31eae84582558f15e9984ecaf8deae8a495d5e4e138c8507914a474548bd9a20d14bc4f99b0bd9a2a984eb7e191345b10a907514a68af213e344bd9862deb59e633c2a4e317d0df9862948e84a94e18654ad613a23a4a83094a688d68979ad63c3cd7d0d15ac295534cc474428cc8a90d133263d8d295793845b45c4a10793845b4509ea16d27481063c7b2be15ebbaf617b1c2a98439861423d86a0a13d49f03514226c9d09f174a905d1c6344342b68d114e4e8ea11e3324f8409425c4204e102eb5a5c4791a22a62fa2da2eb221e65dca98cf186bd82e93e5498a079524524e11a22a4a53b575)
(k 9 16 0x132548798a70f31de5492a2443bc7993a05491a4584087511a4e86649d5d4679ea0c70cb2f25ac5b865975474a70978a3474d10408ba9a11bc7130c9d13319e30c6891a04e8e26184e94e33c5d4d1254529c20eb0ef2225488893a2722da19d2759928c22d2f0a72545b5753ccd119923622c0fa5395d2d6638b68baaf23445b56b2a4cf02bd6b26629c790855644cc429460f22541024e46b4468f2ac86b4814bca709ca5e2548b04912a1e4c31393449d0b38f22d6428a34744e40ba2353933a0de4e8f209d1bc85574e13142ce9c8ba98e18e518a9059d391e4574369461990e223c44ba238c0fa389420f62eab6852852a725d4b5b3227257b1e1535d41bd135e4a90a1244cf02ee6588931c791522725786194215d2d6778a317721ccb0792dc32cc3111285670cb5649d0a30a5564c51771961991e4c70891330a10c29de3d8f228c57c8732c1e4438c729c9d08130a62aea7089c89d15e122cc86fcc9b32ba819c57cbb9591775d4889964e84e56d0c36644695206195e2756724487059d9915363c30d3b1390cabb93a0a511acc8a997746ca907791f2fe8d88b0c32bc4e49d244a3344ed)))))
(br 95
(br 175
(br 118
(br 78
(k 8 15 0x5d55b17630a4d8b68a48f57641945f55b2ce0bb62c62da75b5111491995f4525cd18b2fab69d21672b6cc840827ce96656d0352a5911cd15b2da156b39eaba99a30c5cc356c8ace47c30c6153b1365ecb589e16b604b51362e6e68bd9736e45acbfb4a2b6c8b0a3325d4c895a748a4aae1d22ae3a43324d4795d4664896442eacd89d98b55c30d6b1675fcb508b15d12630c2348b66c1ac9f2fe06693e21c498f25d83c85db02184bf96a3322763cb22d3ada6a86155b06a95b66454c6b2de6ad6d04b8c310ead9750c32da0b25b8ed96b2da55b5616b18cbb59c2e6b7845ab625c438c2843b32978b78a986356cb702c8ca5594231a604c2959185644316b6a7219a2b5992ae2f6baa3e6588f834a6a975615912ae34e4e462c978baace30c2b6cc9aa1bf4bd396456d0f5066511049b329cb16272b3ada10a059664d56148d0acb4a2da34ed5b2216d62cb391f66466585194d1)
(k 9 15 0x16a2845c43357d1716446bd812b6328548f95b42e6c099119116d6055b09319a3a424d6d0459d2d98ab62c790ad95b27c7909f3548910a0893342ce2c8f21392ece929421425e5d8d51e4ad0338aba3e668668d3a3e458b99d65086188b19a34eb48b985d99e19a8f8f219a508d12a599050b5615a332668c68cb2d4688ca19a31a62cad96a7484f8b9a5e16ab5ada9f8714b3b025f430ce917f09f60454ada0bb1366a85298e17654b3215a33c6285d8b5354688ab9524586a85d8b532d3f06a8bb5cc24c5db163442d4cb0668cb5f462d6d16d2e2c88b6b025ad915cccb322c599a196568b58c599a5485d89f18b334d56642d46685d9969f8f25cccd62cc8b5635662ccb1a223e5acb3ada55c2e65599a32c335a72844c8669a2196568428d119a54b3209f3222b4d50cd23e5085b96d19a5a9d24590ef38c580b562d396b56d16d6343a57109cadac882d674ab65b58106fd7b1d26686696b0cd62d6d23e16b21466ab60890891d225e429422accd15b3543f42fa4099a6291606194227c558b9a22382e282da5d94a2e68f85296d56ce93346143344686694a31c1732945918a5dada2daad9aa3cb320d1ad6b68668295c55b4c08b6b322da74b162da336c298156c09f5ad6d5cd3f694ba8428669422b45a8b69521520812144c8409421025486a92e2b46766455cb68b68b518ac28b69521422ea33c4c89331419a468991426a86395a13e54b323021326046534219a355991995d4316d38b3afe4e4baada33234eb686d645ab1e463459c669aa3142a4ba9a219a2d4cb4fcf5))
(br 116
(k 8 13 0xea5f56b2ba294cd3e433409b3e4be99a2755d18a16a19a458c55acb70ad93e15a21d3b056a7656c9316d26c26cb7027c245995b45cd8509f2424d4ad22c31a458c2a7a2e2669422dad285c4c2a7a06b043ae256b02b684596e5aad619a13a694694930d4ada9a869cc290e1ee49ad63c827c9b09d18e18e489261a74ec1ae7b84eb4e4989e93e459421165b84585b493093604bfb8a08b59d1116d4d424cb38356498c710ec0ada2dd6b2d55d35413522cb589eaea56cb510e408409662d42442b440afa4f85f46f0cc8d6409422fe3dcb795b5ac24447cb98baab64f96e1021d41d57d26c1ac4496d294cd056c9f1364088d92206b2cc7906922cc516b16b2d4bd89d95b26a09a96a3cad6b684d4b596a25d5d022c931754d45b96a5683dd6b2f656c2b4488891365b82249b294cd354c3)
(k 9 17 0x6f2742b41e49d17f2ac5b93a0de4d4c3173694a15742245885b866ace50ad61864c8619a212e1360f24bb4627617230c8b0d626cb51a219a5097f2ce62c8b05b9864b8618b726c2d4909a524d5d1732ceb581149a9422e659d6b0499864c8284b39865a85ac933441cc4d86f16e27c29224ca123e59cc35749d13c2dc2ce389a56c41495ecc30ac986b39730a123e59cc896a5a5a30c2ae630238633676db91736cc2b5bf615675ac9109d8bf96ad18d19860b579cdf85fcc096a332dcace372ce8c5b4ab586049d23e0bf96b7849d23469cb598b2fe5a96916b066b42c5b4aaeada3225a446c37848ad62dc8d0b592226c9a893264f50c30559362ba358c315d5ecad8b696746c575356842d4b694a1a22d42ba509865b8488b9855ace7b957061b7218b3dda55b4372b69672d56b3e40ae85a8b689d5742e6b5922459ee4f8b58b58b68b398b5ad9f3dc4b95d24cd509d85b4d5574244b69a27b85a8488489aa5b416ab693e2c4f75accf16e1321065b4cf067932ae89d9352fa13219a1ee1aaad93a45ad64f82746f3445ac2649d06aad6ae96e7c8be8ad97d0992eab58b78b696b56cd52741a316d5ccb3ad62d634e5ad6d4ec68c9b354f71fa619ae16a5ac628bd9730bd99a5cd6f23e0ca19acc89d1751fab6ab62e45b4ad96a2de47c2755b314c30d10ab57456cb5444eb)))
(k 9 14 0xbc99a2c4334234b51a22c4f533c22cb718616e9ea765acbf9730ab32a06f59d530915dc67d6b6ecd285dc9327633a2e666b326155b27ab58d13d44cc6fc59cddaee376575533dd6d35416a575672da56c5b49316e27a2b6334ae93d2456b0c515e17f4ec5e4b999e4689508d3d4628ba8d53356b15d16b5ccb722c244669a21524746a9866b9f215b3345a85ad312b65b51111d2c41535b419ca723e37e5fd5b1532b6ba99a619d60ceb595e3dc152cc9fa34ab6408adad65b4ad0812b65dcb5aea668b930c2a4668ab34430cb1099a5e0b3aee489863025ecc597f2ee2b2ad857ada9d85595b1ea09f222ddadaa9818b6655b18a48ad66a87b8d518a34659c3355b2e62ce9d91617b2b65acc51aa1a32ee9d9731315ac6655b334c313b2d65385b4f51aa6899e77829d6b1794ec2d456ccf0f508faf265aa62ce2ce5495b4ec6e4d19795ac15a6182d4874bcaf15b09315e2dc28c8d21411ab6952688b38bf9531675dd6d355bd16b14e11f54cb58a76ec33c47ca75e434e62c3aabc9bb66d535b5752bc9795323e1ea2ec57aee0812eccf18e0979772bca135402bcf5234d51e41aa34e9d9531e4850cf284c5056c8521ca90b71aa2a44481524590a469a22760a14bc4bcbbb1617f1753b05490e4482a5bb2f2bdace5ac59cc58f91aa1164eccf16e30c704bc862832b824fad6ad84284bcfd2841564291f06290a2e68f916dd839a508ca2f247db5085314791732ce0b3b6a508c55e57518b2f25d56d054aea7aaa666b3218530227ac5ab64c419a4faf216e27c2e462c0a1665755e4cd47c5d48f9eaa98b99532d697859c8505bab65fccd1aa5b53b4fced))
(br 118
(k 9 18 0xab33d9b055a3e59c6c5af5cc3b6b38cd9db5b5532f616d3156b09319a1761427c8b39565c4c299e32cf517b09f5ac4d8e33a422659c2ce6a95a30a5b57530c5d82b65ad6721c898a4a5e658ba8cb0a99361764f86155b24ce90e94bcc727463c43824d6d16d59c21cc312f1d26a859d6d1674bccb27429259c65afa3023825acc7196c09a12e2b38b399a5d5c506c5714f4e359ccf19a4f459cc316732d7d0c7a764bc4bc61ae6c085c56727ac889aaead787c89e981574911c1061aea8f8c798a1aa9e866b161aa0834e45d8e2ad65d4cf0b715665863afe31e71aceb68694b684d90e1762a656c9b27cc30c32dc26c26cc793e2d6498ae97116b605a5049ada4e98e748f217d037b025f4790d7b029789eada694710d510a6682dd7f1b31962a671ace4f58f065a924e84bd670568b959c4d9861aa1c46589f28459c5091f2da2e4cf21c15323e5b5e72fe0715b4adb4a6184d8872dce922dab0cb08f15b21c638bb1db07f21c21cb7186658c79c6b38b39a12fa5c40816b4b8991214b3ada2ce55c31ed6adaba99a16730c5cc27cc6ada6783f8cf32d1305c51f19b2a6c286c57d56c44c4d8c2ab6b698606159347cad9261863784d84197f47c20d732b64f82e49d59cc73a51b0b39c62dc16962cc699a354bb0b725e4f43d455ace0b59762ad6716b2848732d3f)
(br 174
(k 9 14 0x13b30c4f4d70708e359c1c26aa7a9f87c89f9813842d63162ecb74fcd5186748b9871ada19e17d2d6e08e0b427085696d354354f959c9081c2bf98635c2ced098b35471a7a0cd1ae5b8b89b13526a8e11673366184d98e31e5b9aa2da6b8e116d23e61b021264d58d1495f4bf986047932618e105d27cd71c64587c8d89aa9f81aa4f87096e6b84f8b731c9d3a5ab0e10629c233466cc31f234216e719aab386a8b699e8981675acd53164982ce639aa3858f0c35f4e946c09f444d7021456ace6784e98638a27c2b4c304199e5b94213e30c59d6b31627a59ccf2cc2d63d9ae708d109f13530c2dc2da5984496e7c85b97d30ccd3a4186378931852dc1165b98f2b4316d897f4f424c718cd99626a618604a48fa186bf84eace2ce634a491f2b5c517f16e47c9b13c68c47d7f11f614684c0856b1a2d6c78b5b0ab385ad8d31e9e8f63161862dd730b7352b38634b75245c53d17f3625ad853a40f090ad496963c35ca9b422d25fccf99b1a91a35a462cb39af6858f071635c517317f62d8107258b68459da918d19f62d815ad6d354f7)
(br 209
(k 9 19 0x47c6584bd6f186758931a930a684c88749935f55b1730619d2166d893930cd08d73846c4cf1c63e57d0b71861867598b2fe19e718f95c404a9c2748679c6beb222d61933a46a97f30c678e31f2b6838d1d0b76b438c30ce94f43347a8f90f919f2ce618d73a47182b4e333c4f430c6b53d3a47a9391396e4e15f41f26bd7d6841ea3a46c4e15f59107499a35c64cc785b9c65acd516b33c326618cf1aa7cada3c85f4e11d61aab686a9d217d64d91275ab0b70b330c68859c759662ceb58f2ab63362ceb5b1e18e2b62cda116e1a1614c3274e10cdace17d3855b2da6b866d8f15b30c5ac5ad8f35424c4f8e12cc2944f4d54841b96a5850b71c2d693a7487496d0669d2618cf3e417d56dad0cd98d714d697d33c7c9ea08b63c5ccb712671aea0a4b1a6b856cd75d43ad691852d25d4e305d9aa16e64cb59aeb687585b962354cb4fc30c1ec4199e3445f40cd2dc71859ccf2cc7b07b2ce2ccc35ec5f48b0cf5cc1166b8b71c624d8b0d0aceb59c20a533d6d07d2ea64459d712d20c30618b65b8cd90e6589a8cf1ae2dd3b0932ec2745fcb726daf07d18b04eae66b91f614b49222ce2ceba89eb1a17559d912921aec291f1ec0c335d731af4ecb3833e3d84f9866b8b39962b56b23e31e5fcd2b16b69aa0b74f416c4395a1663842da2cd6b30c27c16c8310e05b30c9b2dccd0b587d30c709ae35a35ab8863d714f42b49eb0a1862decd93b316356b5ada0f60b6ad6619162d64989b1c616b1ec4d96e16e47cbb634d53a4f7)
(k 9 15 0xeb1911855d49e8ba99a0bf9a956dab2e6be9d215b4746143a55b5f46153d3845c4c0874b1a16656d7f05b9d2b9856c599c21c26bafa2b67c8748b33ac384614628b91aead8a98c2ab64f4e915b3ad7522c56cc8866ace5f4c28b39662922b4be8beab619a529d28d84f459d3b3541aab398554c35432cb75cc2e4b38d71664f4e11492ce5fc2ed7327a3226697d3a4f70cf0d5684335110d50ca5288998b1c619a2ea8e87195a3296e2fe6a4354b398b06f156bfb1a1eec8866ad20b73545686a93ac292255c0e2244d5167067a3689835459ca51263e86a88d2441f44895a7bb1a16e18e2dce13342b65d5651715251d6c41621c6d082ecb73dcd55b4d10614d51855cc2e627cd508b35c659aa34456b162cd6d0ba9711715b4684cd98f614d50c29aa6343166a86ab361aacfada678352b69aa68ace7b84689f0c2aea3dcb13d40dab1a5f58159cc2859db131a5a42cec2aea9e9c227e2daba9d616e0b71ec2dc8b0b724c2dc9f354758668d52cc6042b6be86aa7a2ea354354b75b47916704f9f2ba93a0e124d1b31c1854f4e118517363433ed483dd71173615815b4d535c6145d41bcf70f72dd671852faad8c697f1b55cc59da90ba9aa3dd815b4c33a56b)))))))))))
(br 142
(br 160
(br 126
(k 9 17 0x5c431a5aac213f54d6d16115732c324b08e133c3855f1612da6a8bb97d2e25ac585531995e4af85c4d55b5912c418ea9816163c9f54cd718616609b15f2cc50992758578b698e6a8a986aabe719620c71560b59c25a9ae16a7184b9aab08638639c216a6b8c35249560c12a54ce30a98d69995e4ae95f3acc90c90c916a57c58b5a18f2d435c724b5156a987795f324bd0cb0ef33c6b9521aa3b56318b0e31465e8d50a33255d5b41aa16e62c649c2b18384758cb63c6acef0b538c2d446cc5b1e67aa6075b1e32ce10b33246b8d68b11aa31e5e9c6afac205ccb558c5e9ad1525c4b696a17628cc966c12a8d98b584336548bb5dc5599e0c93bc5dcb7849b1e638e31ae0a312a2a4ab11b2d432a5a8ab22ccf54c1de55ad6a1aea2a62c255ca99aa04897a5c460ca996b5846954935454c3256135cf505856b0b79ae2d55f2a65b82ec5256f3d454c7ab0617a2742dc55ae6ba8a5324324c33ac19d355830a50d784f8592e2c58f25a82c99216a54ada7697e16e0de1ecb505183792a5a85a932294cf17a14218e2d657d752ac4b81e44c87f2d25bcab17633c5b97e6a85f88715633ccb063d3b25c63817e5d992678ba8a50b315e5ac2bcc196b31cd52ac1562bcd530c5dcb5953186659de196162254b50674a54ec2d4cf0a506f2bcab0ae8f22e64ecaf07925cb7354e3015628d75122214ad32c16b21ccb1865a82557505f8f22b42ac95152244b533c1996757519d5a45c56d0af14236a48aba044b32ba844aba4a9aa76828c718b315e9d83543d9c65b86542ba5a4549575f53b05b916c596a6781bccd99e54cc195f30c146679532be65861cf505b8c91ab5cd5f5d454d9517557427662c3d59b33cc1afa558578b718e30d6b38567)
(br 174
(br 90
(k 9 19 0x2d632a5f4e119535c768a48c7ac2718648709ae30c798ed13f38ca30ed0a12bc5b8bb0cb30c648cf3b4698d155439276ada1b1554e10c59c2b086885e99616110a3e8b3324eb0d1ada62c19e3cc71b42b98c583ad8f554724d0adaa99461c20e363cc19531ad62d6115f1c21c2d8aaa2aa584f30284cf067ac654ce3554c59da4aaea0316846844a9225ac316ba8346be98335262d3b5845f462d8f0b48a37153b16ec48ba8ba9c5624d4ad6708cd857ad63165ada11c26a85582ad7566cc18678c795e4fcb18c7823caf0f2d7ac29d8c4abe718e2975175061942d09aa38c35eba8ab33c58c678e30ad35466cc7624392b58bbac62bec58a332ced59c1e4196624a1174388891d63162dab59730c5b12392b5ace3ac2da59ced60de70792c65d495065986578d72fc5ac254991732aad885b4d75d42a64eca49aeb08d310a0c92d66b863cd7554b382656b19232c67ac234cbd1490a48f2292448a49420f2b3b6a32a47c5acda9955846c5751692eab38fa3c25a4e48b90d3a3e6bc136c7b8a292da8f2b68325871776846858f09b31e325b132a16372444b12aa9aa2ea32a5a4d4ae60cf2a68d86bad62ce36a255af4ed610afa363125f53b5246542d6d8ac262555384f7)
(k 9 16 0x12a5d416135cf703aaea7697216d050996c29da31c698e32b42eab08255670aab12ba94212e569c210a2aa176b392a12a0956655506392a214cfac25b5753245a46384b95e12e1e6ab8b096717a63aea1611c262cb992a5b42ec63acec185d88518e5f84b85c8891612658d0b912ab48255d510a649ee6a856859c951995542fcccaea688c917530a0c33455531c55c55c638a1196b385097515531cb392a30a126c5abe156c193b0e4ada142aaad6cf84d98e27659c6a573292ab97e6a831cbb8cfb32aa8e4ac21896143a2c29955858315716e28c67caf8b7aae61857d6b15f2acc759ce10e116b354146708ab9aa146688cb16b31d670cf95730c55ccb1a62e42ae584c28f26a8cc9a22c65ac32d6731d753cc1fc634bd16106492aa49852da17e3245085f9730bf0cb2ad6b67c7f02556b31a31a6497e369aa12a3542ce9d96b67caa9c214230c5989d8b935c5e9467b8584554192aab161a23256d7241462f5550d1615995d416b2f45b85ad893b4584c95540ca648d15d4bf3ac9d1850d11722c27786a9c638430a798da9c2b58639da4a8384558384953ccd104a8c496e708bd1e6678684f30ab384d50950b715a708c297a15e6a9c634218e22470b12768768cc9853856b076aaa2f442863c972d6284d519b28ccb59c12a2aa59d6b2f460cb39aa1852f4eb2fc91))
(br 132
(br 118
(k 8 11 0xa3064b5a15633cb6a3eba82be6785a9aa35abaada5f98ea99aa33c658a32da0852a43549d2fd8505598e1b554cd699228d4302d5b11b119ed7baabaac62c6b7833d750d696a1722b58557d690cb5ac332baaae9e821419e42bb2625850c4afa5a82b4cf0b916a28ccb05199633cc29420cf58cbf04299628c4a992ba84b96d09713ac285d85a4bb25c63aea2ea648ba96a6aace0b598e59ce1029c712d4cf0a92fc2e2ab9963622aece99234a17e4e8b396a6a86387196a14e284558a533c5f831eea821cc7902d696a658255851126a84a9ad3322a4754644952d4c95d555)
(k 9 15 0x17514a2a62eab089534c2a65ac5ad6135c294ba99e7b832cb52aa0b0a36638bb155295750b38d6aeaaa96d2d55f27e71814659cb538ccf0b51ee698b696116709558418ea196754d751870a992aba957554ef3242d6254614795d45c4b696216a12e4989fad6b380b554c1b55f5b4b10cf0c6976af8b0ad22d57504bad22da2ea5896ab39c62fc196c29750d709132c5d4ab5b45d5670e28bd0cb1ae26d8f2e2b686596d11f5ac35d736145b42fd8519f5d46756959d5f1b51af08f2f4b3adab18196a985daced5865ac60950b75c58d0bf614b3ad633a15f6758d18559d3b58467c44834a5d571224b519116f61417e17eb990acc9222ea2d4cf992aa9ee6a85a43165b831d8563d7554c2eac2ad633a18d15631d6b0b132d85316af816ab58b5b0a33a9d9ee2364ec5582ad95324be8c2ad6c1854caf8a90b31ae5a85997a8d8cb0950b52a428cbd62d7558461c31e584b192610e648322a9b1e584b70a9992558639635ad7550c19e584b796b2be5a4b505098f2d431e4abaa057dc968d6b2f57506b8ad196b598b6153d065424c67aeacd8b722c3553b1892ea2b57d0971892c29d98b614324638da96a2eabe9855ac1522f5751aa21464996b382142ad750b718e3249d2542ea6386f561274324852a42ac5d49513a6a8d68624b99777549504a84ab3662dad5d4b5554e1))
(br 180
(k 9 14 0x167324584584e125424c7587790a087584568850af869ac22e8ad10a1614ec55ace4a9c210a27a54c2556733ced61459c17eb082dcbf18f2d624cf70f7324d70a12ce7797a1ee4a8c78cd98b196b3816ebcb6612ec7ac25ac648c798518b156b3834c5ba360d746cc9156b092a09555cb5868d6b57c6c45eac69e869869a7a324ad384284284af9630709424a99e1565f8b198e142254bc99276aea0c4ac6b38635c534a6541522f5532be17a15f66cb1b5ab3aeabc83dc68dad4ec46cbab3635ac98d6838d1b63d8318938ac58c48768cd8b719e71aea1750c79756bc625673dcbd355630f70d69da3425e86b967324c5aea1c65687b8bab42704d554d6d0b89aa38c2dd8f13b1af5f4c583b461b5e1da56b360718ed1ec49aead798746d8f33c5b4d898b31a362624c5b4a19b68d7557c17534aaf8afb82d19975ac1a560cc4863dd51af2f5750e1635a31a52eac5863d7559d574f40c97558d2da0b31ae1aec78af86795f63ce346c32454cbd3ac362feb16ba825470baa192d6b2a1c6224d517d0956b45d4de838b5a1751c4c92f4f5584b5)
(br 84
(k 9 16 0x2ac5b8ad05586990e4a92610eb5821c5d1624e824c254870952dc5d0872c4b50b5aaa12aa985eaae0c759c32d5707b0a12ac65aa631e10e648a52f4cf0b3879aaa18ea992a1861924aaae192569a27782d464abe19232d532d60935acf335c16a4384998609f5545b4196ccaaa5f85b85f13e2a69f96a1555f4a532413628c6599213e324bf18631c17e388b796e6b97a7581acc718916e4a8cf1852aa0da4a98632c2546b88d98e15347c2dd5f30c6592e30a5545ac6d6741753d2aa2aac2846c498dab092a6981123a86524c5b96b0f710e28ca12f418e1856343446d1742a65858d2dc5192a16e1746517a558638bd09530a554d32141fc5185189709534d572b42f21d6156cd98b2d6aa835c656d42aebc95a31e9eb7a0b092a59c63d3d15a4982ccc7ac258d7d1fd167286da9795ac6d2d40f6ab84aaa65ac67457cab59c6d5730b39532ac344598d70fa8d8eb196b08deaf20b510adeaaa649c20a12fc17e43852863aaa21cab0ab0aa518c90970a9ae62a657d550c759cab34e1532be5585592e4492a688578b707512a6184a98e192508648c72d405d31c0daa99924a8b52be2be42956708a195516a284254bf14a1762ae5083c83992a21cb50632fdaf0952ce1462fc0da708712542544514a2d55317957cab33ced)
(br 60
(k 6 12 0x1871876cc112aa8b1a7a362b1a7a142aa967156679da34c6b8e30214951b1554e105849538457cc90ab12a15f67d6133cf5059daf1552accf19f5e4b69da1ea384d715f2a62be2be63d616c4e36b438cb88a995f324eb)
(k 9 18 0xc7b2a1dad087a9a10f5585ad05b9ae38c588af9532d65582ac7d136648718759564483ac89584bd0f50e31025e8b09924a86858d17a7542bcab04ab42156b59e6384366798c917a7581565e8589e6d98d996e254254c93d4d1047c6b9d638c5e9021a24a8e10a30aa96717ed98af1c6688951641eac698b31e38d6d322a996318d0eb1c6b6abe55c0eb54c5845bb1e5acd11ea0f3635630f51a2aba861eab396218f55ca989eae217ab39422a616e63cd6a8612a55d670eb075902d6ada648c89632ae2aeb396d064adaaf95516d2c2554b3867aae7a854cd70d71af6843858d5845acb0a3e2dacb98b15f4f4aa8b58c4aaeb397a0f718d3b4759421c63acbd0eb3443ac205571627aae21b559ccb864aaa0f563d6d06bd6d2aaa998b16f1e6a19d62c2c6b5a0708da1d440b1e3123857d09d0da64838c154b11da4a8d10f50e32dc6b8585533ac618f31553b47d56d2043447509416d1da1a9892040b76248112a2e8688eaf2baa24b920a992ab98408b9b1e60ca98c7abeb086bc58d8f4f4a98b195350c1d62dc6bcc78cf38c49584bd1433121191632a6a192a14368d3d16446c40ac213d58c6d49eabe36aa984aac238847db50bd11f25447c6d5843d41a64092a2c654c54d611c5431632869e892ea865c355af58c2c54315362c2dc1563adc732e62db32fab0ae212a1ea18f32ced204322ea8408bd63cc90810c7992a98a998f1c4afb5aaab620ed1e6658799ae38c3b4ab0aa95f2d659cd72c218f2dc24d3d16128ce30d73d46bce103dd5f15e718539c25597a31231ae49610cf1c62ce54cab1da26dd5254554b082b4b70cb33cf50d73cc142438509ee6a863cb71aa2ac679c6362554554e4b6a644ed5c461)))))))
(br 158
(br 170
(k 9 15 0xab1871de67830e75a761223041e6559aabd96330c55c5ecaf95617eb79633b419e2f5430cd97b63c5ecd998f57cb50bd9872e2cd8758c29c2af98615618e6257b0c7b4210ad88c797b2f42d463da1070af6d898e54869869952284d51ae10a758758bd31c34cf32d41e6698d99d660ae20eb2f460834cc131d855ac304b395f2d60c4b16669632d65f86795235e3625c4811b125416b5c57b63c31ed08c7ae25496a76aea033ce31c2355fb4ec58d2f1572de276ad97b1a158c58d8730c4ed8f059975254ab1c12d4e11aa0e12d4b51e63bc5b99a0953ccd31aac7834c63b123bcb082ad9d0ab5d41de668eb6957b2f43046b85e87a96e3ccd31aa1663ccc799ab88214bd0bd31c2f4c10c3355855ac46cc39630a13545c5750ccb364ecb597131e58ccd0ba99e26c5acb198f31ca916b0f32ac5c4b5304ed5a466c5385bcb197b33c4f8679562c65ecb70c79e66a82159b61cb50ef1633ccc317b0b515b35c3dc5a9aac38eb57c1865f8ef0cb0cb16a3cd9f0558d65087b97e1e66184c8bf19a15e488d09c1274ef3541560cb2d4b71aa7a8619de33e3bc579e669ad6908b58b719e19e778ab02dd8f142799a60be9e65ac5b96a0b512a7995f0f363cd33044ec2be5584c8bea426b4b533ce30af96a0a92fc312d68a71523125096a6784ed9913e2be5ac439562ea5a99a18f15f624b532ced05999a18b0a75ecf309535a9d84089557c7056b0b0af63346b840aea35ac48cf63c362ba9892a4b51613124e864575185382c494231e3342ac33c5595f62cad96a12a12a5b9855acd338509)
(br 140
(k 8 13 0x13a0de06f13a3a855d75294d70d733c7584eca738c2ae619692d66a9822760e1354ca9a5027cd73e453aeab5859caf94a2ae564b583796b5a466479095169634e135409d3857b1a32f675850ab65acb185ed9b2be152b5aaeba9866686a8a4b1214a1c65b8b39633cc5b9a156c6b97a2c655c719aa18358cb883559559cb2b6616338c654f363c3556b0c4ace58c68c1b5c15ac6256516b0d71a633d5763ce16041aa3cd630d0b061e655d8f1b1102af8c3ae2ea8759522e2b5aea18757c60d7518f2beb196b1c117ad29651a12d613b2dce31a53ad5b5a4b5)
(br 105
(k 8 16 0xf52d4b185aab65ac14e15666b3a35c848b5b162ae31ec596a7985ad590f50e12d55b18f58cb718505aca168d570679852843845a9ae19d5acef56cb198615b0cca12b299a060932c392a3d45bc48484ac67980bb63c35ecd99e61d6350cb783d4cf31e31e62ce155c3d4caab65a8ab95b30c56c594ef1e6c183465bade1812e2b7a8608f30cef05bb46cf9575ad7d15b15b3843843065d8438cf63d753065f45b9421425f55b0f531a34a6256962c2ecb368cb50b505daea5087a9c156c2dc2b69089093a619ae674049a42b89652d2d997d1692dd8b61c2dc668594bd16a2c45b9ae1425944a82f55b5d4126ad85e89562d85385090e11c156c2b4e08b51ea30a1c15a4d51f216a7a942d1856c7a9262b65b85a9966b8709660d516e7b8c29c26946d4385a52d42d2634b53d58b5ad5f)
(k 9 17 0x7cad635419e5a8d53d42766696b16716b2ccd53bc0a73347a86b97ab589f8b72d415b5d4cd30ceb18318b1a31aa9d86ab06ab96b0c11523345a82856b32c21c5a8cd3555b3b4424618b18c5b0e6a8484911821aa6682426a94269468d692f56b1210c2ad62548b0ba952619f22d62b66b9ea17a30c2c208f60d7530ccd3ac1d46a832da55d43225a4b19aa5d466452b4a668182d2b0a196ba8d299a848b4867aea549da17a4ec694baad66cd713125a45a58f2da0d1942bdaea2dab5858cd18e0ad6b4b1a6a863cd507b0c78de6a97a0b25b99a30e16e5c5751820b35a4ba8ba9ae5e9d609f0c3ad22d6ba96e6b85d99e7a85b86780916258f5a4d50c48b72da5eb4ad1833c5b8d98759262dcbd68c2e204f3364d926d18cf63d7517d31e60c584b48c7aea5eb0e7186257d3aa2fa584312d1ad25ad8d0d996635c5a5611695f5b12120d742565031668dfd5a4bd2921c5a505a57b2f43a61d6d7bfad18bd96b63c63c6c4509a31a32cd7b7545f4d998f2d6b3aea7085a5b118318f1b11d5645636bcb3aea142142304c5ad25b4c4975694ed2d55f))))
(br 157
(br 170
(br 132
(k 8 13 0xd50b7182719ee1ee254e106a9ee3442fe30e6794671819e599c219e2e26a9c619e2c6719a2b396a08533c26c539da3dc12a76811e2daf61fc5194a1c2409c62dcd11af2cc618cf1ee1121a23124a9c2294e31da0b726cd52d4cd0cd0cd16a7186685a8cd2cec48c28b5644e128419e7086797938c33e718cc95d1da678d504194e30c4f9de12a15f38d9905990a1664a8a106d12a1d32159d0a75857b3bd91067942156718b319d15d584a7384cd0b08c30c3674e106895d33c2dd7f2be718166b08c35ecae8cead2778768ec99d2f6778af8a338d9959c17b5dca996720cc585eca104aaf6538538af5a45a8a338412a5589716e18f5a4674b08c15eca716a28ce31aa7b99218a0bf957664ae99230ccd0cd0e619a448679672d4335910aeb3e112b49571712d4d53b467c33d573445a416ebb8aead62d6b18448b75a4d50c39aa5a4c93dcbf)
(k 9 16 0x1663b44daf65ac1c66094e08955c27cef1973acbf07b97e26d8717907094e758d11b90249c23789b1aa618b89672d67780de5e9a271a3217b30c7b85fd7b0af344e306f0fe2f6488a33b42bebd8853acab05e8619926b82f27798a2f4cf04a8c310a649c20ba7686b8648cf97e768eb0a738cc10ef0ef2fcc38ab03797a1de5f85f99e0de558584ef3243acc496e538778b09c21d60f23dcb72fc61d6b16b1025585e5611aa6498619917e2e8449aa17e6084d84d8a1354609927699a1aa1bf3365fc4bb225199f0768e135475867cd50b8b0e609c697810a3c88b46438431e718a712461d892bc5ec6258f0e36b56302bce333e428d5312cd99a058c9b61cbd0e31862f4e10648b097a7199a33c224b59aa32666cdd8c796b62cd79ae7b8649871aa1e67082e2678d5192ca8bd37e7186a9dab396ab48bd82e9da1aa1aac496138427ceb0488e133eb0838daf0b1b126c41c657b76c78c4abe67c490dd8816c46ed891aacd96a2d6304684b49792fadd863c58d9b2d41c2e7b3ec494233e15f6c4b09c63ac779920cd33c584579c63b41a21266a93a7781e61c6678e15f5610ddb2a63d6918f0d7b1e57860afa2dc28cf318f1bf3cccb9ae1875a4e162415e0d66097a1c3584c399e18933c33d6138461cc30c13b4384689e60de2dc584e10cf15e799aed096a0c33b471850861961274ef3256706a986332354c91ae0d73244d82c277992192214e129c35435589284cd0ab0af17b57ce31ae6085382dc89354354bd1821aa618c799217a678b38c48de316af96b136584d70538de0de6b816ca715e28d8f1bcbd0af24c2f4ab15f31e6a8609af0c157cb715f324e32d4f717d2d62dc6483549b09d182bb9da332b38769610893559f06f35c16733e4e9a22ae244d50c48ba19233c851aa18b67c9f334ef04299216e17a1264496a5ac649aa0c32d4b089b35cf72fd5d))
(br 140
(k 8 13 0x5841c67cb220e3594b6ace1aa438c39952545f8b199a1675845f8b0ac6b0a9212a4282dd49624b89792d4524b59aa669656346542c230eb29d6648584c31de668c38b0995334e305aa92186b69aa0cd61cb586794630cd73f41862d4b5b025f4c281c635581654d28c0b0aa482fd81071b02b3ada0b51d6c08d10c0ace71aca6086b8798cf1d618a7091618233c6682c27599a6294e19a0ad2c2668fd31418a7099e0a9314d730c3341c266986304d5061c9f9d6668f316515b694e10579c261ccf0589e66a867c409621792c46b1675b4304a30b39ad30495189334e32d569)
(br 175
(k 9 15 0xbc99a2d2ad8584bc8d133459d5d0f7304d715d2121672daae96e2945b4b0ad66a80d5335a7524ad830567167335690355692ae60ada2d2c89da30e594c085995d0e330466a9233ebc860909165335610fd2d22c266b220609d638c30d694bc5fada2922926b8c6b165e45a56d3dc634b081bf355d56747a8548c1186e2ad25f41da7eada31a3f5b50cf97b4247eaca0d50369ee4e8b6982315c55756732467c6445fb465c462c6b8b8af2b297d1872f2d68d39813125fc324574e29895758b2d66a979064aba64cb58b58e2abac49ae7b86a8fd13f35a695690d56352f06895a6246a98d1713f5915b446c7e845b023024e8c12d21c6848bd8b698d62cf758468c3b4478b36bc6b9790d28cd2fa5085ed2f2cc6b9fa18d36abc8e2ada1c538425ec69dad78d76043b415abc9af3126686a86bcb72fa50868ce35e46b9eeaea922f65a4604604c13563569f8b4b0e0ed1c6c39fab686050933e5ed6507e8c9189354bfa923ca1da3dcd1a92e28bc96b1aa715611c51096bd6509f91b38c7b8d75b435cb49eac6831abc9ad1495f4b4b8a356c085ace117d38c6a8d76a459433c718b69693ddc56255d59cb5)
(k 9 12 0x2b65696117a084aaeb38548cd54c2a55b33c182335530c50b52b419ade8c1675570ca99a16e33cb50ad10a62862982ad8608b55b4ed02ceae96e2bab09ee3d4334a11e4bb15ead8ad95d3042256d15b0595b4b53b41bb3b4d2ab63d47bad66a85a8b719f3b461cc32c27587c8bd19e2f259ccd1aa3042f42c26098a3555d0248812d65e87a99e1163d4b72d43145a9866b817e33ced1955e45a824c6f30d6704b9aa30cb39da304152ca96ab68186df99559d9d061b3a5b5910f516d3142f47156d2d466af2a98715c105f8f71aad3adaae831a54dc52da5a83dc758549dea9b2a1866a86b9ee5a8f7654d792a31e6a8355af1bd655670b532acf8518bf33e62aba16a7aac21794fc9faf2644c599a13e0b54fd9119ec397f0ca9da212c88c32fc3ac848ef30e37e57837827cd761c69c970d39da5fa7e5fd8315d0ae9da3bc71a1219a2a438cb54fc3543e982cf87082a44ab3aca8f50c33545f57f17f2d56756cc9))))
(br 159
(br 140
(k 9 13 0xb53856915617e3347b87057331670870ace0cd3dcb38d70f734c2eab98ad97e7596eae83546995617112a6145fd5d2dceb5645a435c1c25a9ee1733dccd0b517e16632ce109516a649d6ae82fc574c93ac6aab24fad60d7614b71923857518a16e6b9751567096a0d75e435d5d0d72d4cd0669c2658709a22f215d2ac7156d0ae9793dc575672dcb50d10935758502daad96a304b7156ba9c61a217538cb5354634b69b50bcaba628aeb0a0ae8fa648b999a35e1925596a3457516906696a2e6baaba709d6af8609d6628cd3622b4b53846ab2a18a3559d0a761569179070a3eb4b022d22e6669b11fa0e15a4a707c8d51c215264b2a5a875b0e1f21a6334664ad3842d4c95e42a4d15d41c67e8eb3025a5591c516d65462cc78bc9ee0255732d4c931ecab621a73ac7098a31e2dcacb0a0b53dcc28cd5ac1fa16a718d715b0ab17ebc8d4ada7599213a3045a8cd0eb35c1465a89538cb70850850855e5b13857557553)
(br 175
(k 9 15 0x17a34422c5a4bd3340bd5ac8b2122d613aad8f51360c522c5b56b2ba7596e17a499ae05b8b3ab2849ee34aae969354354b6856cc596735466b722340ab5b4d519ad281766a86698aad86aaceb482dc5dada18b27c5bab61fa5a567156659da2b22ba384930e1156b58574912b62bab496e698b380ab354cd1a6c69815243b5750eb0d519a769091a61a62ea76af2b48768524b49ee6a8d3574a10fd0cd59434575084aca18275b021752a42ed0919ab48c3860aca2b27e979165182c083556b57433eaeaea0d56747a9755a5670c11ae18d3dc2fceb5742a4d105f8bb19635cf74241962fcd50d559c2f2659675d45a45498a76ada1b15743b4cd0d71833ac769fa6054932464417e4f89367c2ed831c75d42945e4c90baaf22f2c896e16e605c10c91c230e5b9aeb2818764d1b0b756ce315b35c6b462dc55a45e462da9302352b58b598b6255d59c26d8b1565b8c797618b2fd6b05b9d62ccc902f4eb21c2ec7a858c593dc6296e2accb15d0eb5d4d10b59ee1f223c59aea6987b8b10bcb3e0f2b3859cbd3dc2c468d675d4b708f1d618d2dce289362d2f01a2e298762d2f2ea30e425932ace3059c871566585b89f16724c6297e0ab59ce33b42c4324eb09b3dc5ac2c5751751e4b735d6d1791a56043f58732604899ad2b1217e59456c1c6ad962c0b621aa2c646cb71261526482accd306768978956c42fc6596719b5e5816346bcd19731731831c266c93714604604c1b62648715893b55d524b5)
(k 9 15 0x3347b9830cd6443343dd5d634654b283dd5d2dd670f72cec0817ecfabaad884af22b6ba8588ab2ea64c67cba96e3dd6d5ac38c694c6a925acb1a5e0e11c6518c11d61c65a8c89fa1792d5751792126689783558d1c6849950c596a2a4654ed1a2ba8c7ad6b6861cb70f747cb6abaa98b287baba3022dc10e15a255b15d42148faba5a8b585d4b55b4aeb1aa98648c68cd2dcb69491535743dd6b2ac68454d8f05ab62ae833565176176ae8cb2dc2ba5dad6799a619a35c3ac0a7334eb1f2b593e0c10cbaa638aad9833349f3b42ec3b5531266a81755e4cd08732ced2ac2da76a5e06319610e1522c4cb3ac6aad61a356c56cb51266b86b8b519a1025cceb0ed2b66aaa65b81eeae87bae60eb5943355d0ae93e4a8758b72f433aba95216e2fc9356d6b032cb769c758c79830b562c62ced5d435c32ce147c1c62dd6d19ab987596d17a4384258735dbf0d72ea5081aeba96a2eac58ed2dc2dccd0629d623e24ced2fc25c5d4b538d5b54c2a635462ce30b53ad6d4bcc90336c1aba7987b85f9223340f72a4ba862cb73357907a96e56449ab6458d38cba3637615acda3e2da21c47cb762c18b47c7196eb985b8bf0c92c41795d4f521d5b2d45b43dc5591b1965b94ea985a8930e10b53d4b70b72c56b34d69)))
(br 164
(br 170
(k 8 14 0x3ad872de5ec30e67b364bc3ccd10b18a52bec48759821222a65b97b2b2324529aa618af8448a717b26cc91730cb58cbf3b42157905a8d317ead8334698bf56cb71ab18931c38c334ed6c5631871ee3125baf62ac19ebb81dad899e624cd0cf312b3b363125cc16ed88cdb12b19e60ed0f75ed891ad1ad5cd990c90d8b5a76b362e6362cd98967d5f5740cf56cef0990659a26a9ea16e304eb0f30c133c16ebb99b354a98344f557cd300f4a5099694a51b44683697b254ae89d3442143ccc11a62ba7199a18509966469b0e1a55ec5ed8734459cbbb2a574d52ac1ee6b8116d89a2264c3866cd70d0ada558cb18733cc11a67981bc5b84d956609c61731a15dd95354b515d0cf0cf2ad772a64bc54caf9773dc6b8678cda5e77813a4c9af2dac38bd986574eb32521)
(br 140
(k 8 14 0xcf38c69b2a4a8718e29c21261c67c8c49c2d087b9671c25b86b91f195254655670e31ae7b9925a8718c3060b4a5a94a1672d42d58713a6ab020eb3246a8b38649d6618c18679c65a9fa2e25f42b6c1b4a2d42be58db563430e664c3061b4616ec3b1a6a8b38c485bac65858d2a6ca99a1e64a8b2ab21d65b84a8ea23438c853041ae17d60ce16149d1652b41d6244615592544e9a2055c952be75982274c906792a1c2be83ad952dccd0c1ace57c1c2b3857d673dc6545699a648b3879ac62c6714c48eb57cb72d55d)
(br 175
(k 9 16 0x3042b22dc2baac93231a2b26692130cd53dc354689ea19a19a254334a530c609d614a3542b6f384399627432d7918558cfd18d2c604eb1a509aa668b99852c65f55d3b40f2274c38c119a38ca5030ccd384304e30c10d130e908cd06097f60d5d3ad65013ac6a42242c38cd0b718613a30ccb1b11a55fcab18d5ed5d3dc689aa1ae7a808732cfd0a12ceae822450b1a669aa769920668b7192ae9c60a12e6ae8e309b30cd50cd3e4254594cc9a5334549c21a27a9a60d28ed35464965194354194a91891633b4490c39aa4886ab62166b0b6a0c921495070b8a31a2942f27b96ed8860dc51631822f6304f76c4b39921a660d870c1a3e59d7d18d1c525456c6a8cb2fc634c3ace1ab714b39895b4ed6042544bc61c9530c634d2b0e22c5b8b33accd19632458ccf1aa17e2fa4a8cd35c60c979672f27184a9c90e497eb686585f96722c5e5870bf2758d3b4fd07b9870b71322ac2dd7d34cf51aa908b38e28635732f66a8659a67b8d70f738c75835583163306050a36e29aa7b8eb24c5cc758b986bd8959ce117b68c55cbfb06be85b97d1c61aec187199a17f38d670bdb02708609d6648b984d8da92ac185e5b52c66687157f59ced574b5)
(k 8 16 0xb515e2a45f4b299a1b13355d0b51da6086545aace0ab38d5d1825a8ab335950ab1de5299e1611fa559ea2ba6a86c4b3aba156c6aca19e32c7595b27c38c59cab0b532c2eca1b9656c7596ebb8c30cc861ca156cc315d0ab30d6760c2fcb38c68a7334334509671dee782a45ab1a19aca99e0b2b3261c5397e332634cf6bc714634f51b15956f54c2d4d28b39aa59416a16a4eb02304cb032d8d54c384bcaca5f57b0d50d2b0659450d6d61c334384fd5e468956978ca987061d212ba67ab660c56d6f0e11e62ee0cd3859b33d5705e5952fa2f2b2854cb72fa2c26485a9aac699a17e67c60c608f71bc33e60cb55f43dcc90d5565810799de2ac5b8355532fd210a12ee19f56cb71561426185a9e660d5d5ccd3))))
(br 140
(k 8 14 0xb5b0e5b84f8b72de34ca985399e708679c617b2f267854d873ac3242dcb55ac2d4f36b4c498f332182c79792d4b590e5ec0b5294a30b5254e3087192758cd34413a688ccad65e46b45e428c43b625acd12d4e15d419a3f57917b0bb99a7594e18f6042ec75b2a61d7718b2acd98c3875b1e2e66bcbc98f655530d0aee6cc10eca8ca92a1d6c3b1e5e4f35d41753cd8f634b50e11fa6056b5842f25ad8107594e1262945b8ad3441c231e699f25c46a463d910ad16b6a43cd891246a4c13440c268af25aaea17938cb59fab28668c919f05eaf2679c61d6688baad612a095345753cd59)
(br 170
(br 144
(k 8 13 0x29ccd0b79d6688c38cd0b9ade25e23d9f30e2debd9a27985acd117713a6286a98e77811677b0e1223bcd133c2e25dc332acaf65d4d50cf3345d41122dd2f61cbc97a7182f65599b126bb85bb1e32a61c26c5d96e2f25c426c55b0e5ea5e1871791ed9b19b0d6378cd956678c78b099e7a8499a25acb316f2dc3444b822cd15ccbb05bc6f344c10b79566386a99a08e20c3799e18f62c33e67b0e26cb79ae7996a16338cbb9090b19c6ca84f8558da936718cf1aec381d6c3a5e2126542ac53b0ebb9de13e2e661c5d8cf956758d10af3543bcc75acc90649de3365e4bb822d9b31ec399e0ab5dcb70718cf63c33d8754c19b23c6a96a2a458c2ad87334608c79a2798c38ef0799913bd9b5acd3)
(k 9 15 0xeb2f20b73ac718b582e8cd90a559c25383ac17a8fad631c71956092304699e61a65b9a20ef6747184a982648508d684a9567685e4eb1a62e276815670b625e4c929c192538778ab2f4b88d35ac2ee718eb0953cc13a21c95384699a219a34c34c7094e17a14e19a778d71d6648d35ac64c2746489514a334ab0ab0973ccb70f31c22dcd334433c6684a86c4956b4c784aaf62f64d9925c4324a13b4a90ab1a61565ec5ecf33445ccc39d61d6b58bd8a70a9324ed30417666d8f0559c60d32adbf07d1c65baee0bb156718eb4bc6c45ed8f1ea19275aa62f62ec5ecb717b2ac684c7835b662944ab62798a999b1731931c6b099b1d63363357b63d791890cf63c63c3249519154db1063aa6182798df99ecd82fad7bb61561021c44ab36d88dab1231ebcb5a18f66c6c5af5c4ed0d89a16b4cdbaabb8bbae20bb33d8f0d71c60d62c25ddb52366784f9d6a98d98af18f2f60cf29c6b466d8f34dd525434d713cc2ac6acc79c61924d8719761a2116679e619a324688558b738ceb4bd87064b1e1aab889517134c12f6c4f512a334d10f50953acbd5acb55d418a3bc6a8d32ac2de146bd86999a559c20ba95e5ecab38c16e668648b75d46bcb784db1e768d70b538c31c34469aea334ef54c2ac63cba83d869aea639c235c2f6648325592acef5ac142708d11aa0b59c2638c11aa16a63cd10c8870b62c79a6156cc92a17b2bc1fd6f09f31c6659f1a606bd7b08161c8f2ec35cc793e2bc5d4b08cfb225e472d715bcb533467c3bd7b30e63d593cd09))
(k 8 14 0x10954c97875ad60ed1c63ad530cf66cc796b5d433d630a70d89535d4c696a1fab58578d71c6848bc85e4cf38c6b85d8665952125e4a73bc7599a2125acc15943bc33428c7196a3d97b176c796733c2123d8b297d2ad2f046c7b33c59c3345a9c61fa334548c133cab54c0ab424ef2426056b16b0ef54ceb584334334e31873ac2acd10bb1568485d8eb302b58848424952da345753b5591912fa03cd632d4ca96b5f416a6795b61cc8a4215332acd8cab1e5ad7508f95639619a6455333c67c90aee19a6349086798f5d4f30b70b530212a04aaee7a96a908e59a307a96ac7aea678c38d1833d8b30e9096a31ec6863c63dcb2d5753cd7d18d1211213bd7d5ad6118d0ccade1922dd8d3342dea98bc98d63d75062cf363d9f0ef5ac5ad7d5941a2798848bcaea7785d8ab61c63ccfad60c561d7d564d3))))))))
(br 154
(br 170
(br 174
(br 106
(k 9 15 0x2ac9eb3a14232d891776842de9e865ad6cc856cb7a7a27656d772e61563325f8cb5ac5cc63c43d776846956b484ef19d090aee718898578f32d690ae21c6d0861d71342778b599d3623625dda13dc4f4266b89ee2ee63cb5855b3662c305a1142908bb93a3485bd3d0cdafe7bb32de835a4598233e2d6cc891854c9d922d6b124e8d68cfb4262427667d3318e5ecc11ad2d4ed16b33eb598f2fe998e8b1a0f25a84ed99324312684b50b5a762ac4da66608ceaf67b83c82fcf76642dc879221566087b9a12d433e558b538d130bb13e2dc1a6d09892d4e95b469463c275a535a488899771131135dc790c398b1e4b51ab33667cbb95b17717734d8b24478434cd5987245736842f4578d08b32d5b118f15e17a698382b5b1a19f5ac5ac5acab63c6755f0dead618ea98c35bd130ab0ab3dcaf889b5a2d6cfafe4eb3270816e55857ccd96b18ecc86259f22c5b97e7684e9c20ab44ce31772d6484224276448c917e4eb1a5ecf705f9123cc718df8e34840da2f646982224f75c509)
(br 118
(k 8 13 0x4ecc104389f3046199e2621463ac638c95b43250918a19e5ab5a08b0c92da579870c311618657a625a85a82547912ad59872d450b42664e102d4895b430cca8ca91a2a8690c911a2d5313042765a860861863caf2dcb531c254a1244e90ce8912f41536c4b598932cb515f04faa6156af8579866598216a34228c6745396b274c30912f4274cb3842442442aca3189284bd982182b58b58c12d4cf44c33c2b66797f0cf5ac15e67af616b33cc30bf91a718bd848d8b5bc2ad7f0488ab5ad8f2be6598217a7085fcc13424c4362d5844b12142609876546c4e12d53d)
(k 9 16 0x16d0b69820fa9e827ccf1861a65b48d16b2f21951f5b12c2649ee6b857cf706587d33c559827183cd3d3ac26246863454d772d6989791715b4c917934219554cc48ca91a2a9e60578d092226826942ca86355306edb166cca9975ad3108d312b698674856dad0cf30c5ac28c911732d6272cd9869089099205a9221952d4c930c5b9d235c242649d616a7998a03d8afb32ce80c754cab1e539031c9d2ad090a996b664bc90a1423424e922898b597d0be89a635b1098b623c8a15f46c4488a1654c69d21eebc86bd5f1b15bcbb8bb9535842842848b15323c1ad62d5f24c1ae4593e2b61ae9d95e27624c24d7719b21c1eca996e2e9d2d08bc8bc9ee27654c538578793a5b11530c53a45bcc319ed09460d2b7ab097915b336316b0833d5b0678d761d534e5a1031d39684b08d09612726193a2d631ea985dc792d6d58b585ac7d35cf76c45acd344c584d0a7a5a85a85a85a922b089c8e9074b1a1ab5bca9b1e2a6c589cb0e2224e57d07ba22376749571ab585772d5a10af18d16b5f466cc5874aee15eb78a99772fa7bb4231618b5acbbb366996ad881347919d27484889922cc92a70848413ab59531c67b82663e982778349d6de87b8c915e2d44e460a461825a86596b324f735c15e2d4d733c48433eb59533dcd306497e484eb19f3bd6d06099932408b1c4449a130cb53a41124585ad133047186c460ad654ce919927531057cd717e30ccc9d627a6992216a1843a4578f727a3423dc9508534db119d10a33a89b322fe5dc17b43d5344c5a8284559eecf830c8b3a53909f17b30c6c4b0ad60c32742d48b54c16a30da1362bb830d614f491384bd)))
(br 132
(br 118
(k 9 17 0xc496f0b699962d5f0c35eccd85baee2be3326aa7607f0da314cf0cb2725a84f99231655ccc93a61cd2866c8b634bdb7e2d41864e86484b9322245ac9d6345ed570972d53b04bb1a5ec224b52dcd564410e608bb06d2a462cb50a916a6182aeaf96b22c644b597b16b2f6cc85aae29d86083f8b5a664e8b596a5b9aacf830d3b17918f33654d6d2e20ce95733c658ba6c577056c6d16a678cb6245ecbf832d57336bb932c89461991d534a6644bb224c81b46389133c156b9a720a32ac694a11922fd7b3042ee326b98c7a6660860ade0ab1922fc27c9d30450af613ac69963aa4e4c50c9027c5ad772ac618c96749d38434ac3817eb797327432d6b6646643325592233ab6b262fe2dac98bf5ec5bc2457b0af8bf5ed7f05f9962ad6b0895b58d355590a719d28431a63d6b2f654c6345aabe2ee54c2bcc30c32fd6f32c26c5589d16a16a2be5b89f057b265bcab32c2dc4582d4b75acbf35418d2d55f2a6718d884898d2f61b132cb557cc78c48755b12d55319f2f6634634b55accf44c0cf16ac3ad615b6c40b532db161432d910d288d30599050ad6c4af60cb3046c4b55bd3d)
(br 106
(k 9 21 0x31cf1038d73324bb0ac932324af04d8cf0f732cab1762bc910acafe5cc970f712e5a83627bb0e624b8826cf31872fe5bcf72b24282fc2fcc904f304f71872d669957090ad65bcb89e6de8bd8cf2be55ce307913635c7a8991123046982c87d1ea35c91090ade5ecf307ba7657ce36944845f8579c61c6624b58898164912fdb11265d8449732d42bc4b86656b2ee5ed3b17f2d64597e2d65782c96e2ec3e8d724469826c910e25a86c4b5224f70af1662ec5a9e6c691a2e61a533262dbf57c5ed3b18f33e0c35ed5f0910ab6656f2ee332b9b262760cb166c88f55acb9878864cb5b72c88ac9c216b1acf52442feafb5e0c5abe3dab59ee3842e6af8358ab17e5cd6b3d5990c89eaabb1a1af63430e67cf717ebd8af8c68488c730d7f31e15f30cc7af6122c9848b3eb58c3ab62d65ed570c982ddc75ac38eb5b7e6f4c333e63ccdade1bf57cab95b07babe2fd6f05b98757d7b0dfabe9d8618618cb1bb0d65f9ee17e898618bf48430c324d71bf2fd9f0ab2422fd735ad9902fc7baf66183dc70986c699f05fb1a5ed3b0cb64c37e5faaebb857d9905bc6357f30c3c59f6656b2ee332b9863d6f2fe5dc3c4709333364ed8d2e63d866d5f05b97eb5977030ccfb0e634c9ad65dcb79e2196b98c69c248ab2ce835c65ad62eebd8bd96b2765dc5ac67d7731a788c6816ece922b58c6af67b97e04897e32d776b5892745bc30464b2630e10a2757b09d04eaf613e9989990ede89164c2758d3c4304e30369223324e86991a38c648c896a8984298713364c16b2ec6184696e2d6579221125ab1a18b26d6f04499638c4daf61762d6c885a91609b644b706355f5fc67c65ad62d6bdb32266635890cb15e2ac4db264e9ee2e656caf856cc5abe5dc0c727d995ac1764f87b9362b61eac591691866cb593a56cc36fc13ab98665332f62d42758d5acb72fd6d)
(k 8 14 0x5bc38c6587d33c3dc6989d0ab8f735d6d19e2d61aeb7a7a7981b44f4508ba1f4cf03dc5fada67836267aca9e99619661827ab593e04e9325f8409ee04e932b5a7a6185acf717e1b15ad3d33c2fc9e96e6b9e25a81326b84c9c6634b505996a428950214f716a6987a8bf12a0f62d4f735c33c609c64687186349096a6b8951f41f47194a14644c4a8f7274c9033d656c40c907133c6b8fad8afa09d54c1ad5949727ad8b1a644e1055877946428d70cf16b0c315b33cd33bc324d71e6ac96e5089713e2ee558c91863c45acb99e60c9156ac9de4eb3a0c93c410a0a91759117e7889c91a678234cf13e2ac234c11927786986b94679ada1863cc6989d82e851a72c8823c458da1ae468a30facf99e2b67082745dcc7384384cf09f35d135f4c5)))
(br 144
(br 106
(k 9 14 0x1712b63266142ca52af65aa7a5dc5e8bd8bb8bbaf6deb1a04e8c99a6bb95609734c284bf57c56ccf0ab3cc2be9e8bd2d409716ab297354c3dd5f22c326af86c55f5ec5845295954cb9854c3c57767457d931773bd5b30d870ef04595ec383dc9d30c11a5085d91623c5f93a28427593264f50de83bdbd27599050b7aab8fa1e96944c8cb06d30c2fc565591427b9863924c8185990cb564f1191185664f52742747d2440cb0bf186509227b86185f8a1244749732bc156488c30f5264d30cb5647a85d9163587aae60f62b23d599065916489de14a1ee33a488d356434dbd0a502858574491664c32743c465cf71de08b6f5b1050b7a33a142de9e21e218e509eacc87b87ab32488fac68578bf0cb1822cd9314237e63c5f8cb89d30e17e2ad7f3bc2fd9f22c1e2d89711f432c3e8912d4196c28deae21576f45a8ab94ac88de8a5122c69869e830c6b17e13a6580b36347d6f4b8861d9d07d67cb98cb99d3320dad28c693a61ab2788509d209934ad8822cb98da2759d0cf89d6f5990c988b14267c6b2e6c69ea5ead615e2dea985589116e31c5d85595eb5867d6b5fc5ad730b70b7153674bf97e2461873bd6b19b1875acc32bc2bc970b598f3d4634f32ec6f43e9822d48d05bd5967465cbf97307856b2deac9226bd8d0614911bf3d4cfad65645bc63ccdae6d6863d6b6f448ca986fc7792230e1deb9ab215e2ac5f9eab5848d6b16e5cc244ab63d9d66416eceac24e8ac96f31e0c71ee359730f72de1163dcbf30c7485f99f2e67aad62de674b086198d5ad532f533)
(k 8 13 0xb68b69962a630e678a98c3304c5aae7986c4b0afa5b4c916f3dcd70f334c7246b57954cc9234d718e4f84696e3aa61b2268423435c35cc32957d16b0cdad65ec5bb2a9e9d219e15733d6d38cb50619d634c2d6698758f12746b8e903bd872742759507593a3e9920d33d4cf6743bc22c778b52d62d67899e324324eb0c88853245a9d2b698a0cda669187babe30c3323dd792de61d530679873d46344797919e4c8b51866985acc30c32be54d8719d564c6916cc838b62264264c696d30d6b061ad60618c6b59162da6c430d9d56d8733cf116b0bf29466c5b55335c2bcc70a517d2d42fd6d18e5acc33a45ec5cc5ccc10af9962345584e97e61ad62a62d661a6621ebc82b2af8a996e16eb5992c39d638cbd))
(br 156
(k 8 14 0x528be91a749863ac57cd31c616d3a4699e617e304cf2d430e30d532b23dc3dc54cb51864e97d3845dcab87d03bd8733c7997d0eb30c29ce916a46855c57cd730c1565659d3849d0cf0a319e1461b4c36440c88da789863ac5ecf3564898e95b4c5067ab63d42f656cafb4a5eccf634c3564f105f9e234cf715335c43c113634c32ac30cb538454c54caf9867486b91301c2bba761776355330cf7036986748698709d22bcb56c44ec4ed7d3120ab3845ccc366c5658f2a6998cf86987b9ae1ee718a98f73845d050b1a0af0389864596a16a57d8d38430d6d3a5792f43d4658c68bd996b68548bf05fada5ab221e22fc7189d06657b30e5b4cf0d28e36757730454caf85b4ab63c2757f2ee0bd956608d289d66457d8d2f4cb09d17f19b2a6b99772ace106d31559030d7916d38cb50ad856c91304b531c2bcbf3a4ed)
(br 120
(br 118
(k 7 12 0x5d13126409f304c498d06659f3224e8b53556d05bd5332c21ccf4c4bf16f0bf0d532d8d16f3242642d6c697b354af0bd2f660833da50bf09b694d561c1852f464b3a3aa30c21ccb13e2665ec6493a608196b5b1a43af64d8c9156508af10e2fccb1821965b85b8ce98d2844d8bf30c9d355995642b62f6af8adade34a30d6b33c1540b5b4a63c9f186bd9821865a9963553d)
(br 97
(k 9 15 0x1d21d2d88da2625b42765adbd2da748988b89d2304244989329e8608fa5a8ac8608c6b121312fc992d46993a2d6165564d316b1a69e8b59ee16605b4713dd3b2e632cad97e18757d3d0389662841163899f2fc4c53d5ac1995ad870bdb0e4c8c3982132c6ab2678508af3a4bd030e528c3ae26446d6f448a1ed29ad16b6f58719119d32d6f0de8dea1ec3ada3263321ad6d5ec438bd93310f14a0c248899af6ce8998999bf0cfa66b59572f6cc8b55b4bf0c4af61335ec664724c8922142ac8bd8fab5b3a17b326b58664bfad699ada7b93a0b6a761162d56b13a6b84e9960b75ec57d3b26c508c888b069099ba2488c8ada3225b4645995ac9d2fc22ce915332657cbb97f045b7a0732fc4f8f71963b2196489424e8c399910e3dc7d5ac3dc64c9d5ed5963412222c22d6d1d2cf809d2443eb3a27654d8d61c31c6946959718e4f9651bd3765944eb1a13a65ad631a0d64eaf6ac84e85a93603693e1bc9b0b58e21261a53b2fc910af9365dcb58fa17b2d6ac9427b97a31a09115ec6af6089744dd8448a16f43ead61225a8af8bd824434dbb5658d5ac9d4f4d5)
(k 9 15 0x5199e17b33d590af3a46997a10f1224e83d4bf2f443ccf98d2f6ac89d848abe156bda7a6a8af9530fa6243ccd70f7324324e90bd14a1ee3e9aa2e2634c8ada5a82d47d027d3d2d42d47d33c1925a93aca8698c389d32454ccf29c17f35c9f0b6afe63cac8b6b1233217e3dcbd5c4d504fada61c0c71de3dd930bf6256d3542b26aadea9863cbfada55cbd8748d55bcf34cc32c14a749d2529822bc3a48712a3dc182758af564bd0fa0c1132ac93a6484f43e93e2641d25a94a16a4e83e8c50be9d25a99216a324b735c2f4629a616a05b2cc5a84594232cbd09116a07b97a4fb3e5f9910d89ea1965aa7a04f916116428991825eab237a2be314c3ab23dc6347baee3320bd0bd675bd31aacaa63e99e1162bc0d6578b53dc5ec67cbd89105f9161f45bb1a7b8778cb0b72446989998d10f0bf4ccef07d16ecf8ccae6ceab20b53dd890f50c6996ac83bcbf21e67c8b16ac893a15634c2d4de9161221b43bc35b1a035b1a6958767418e358af6f5590558b72fc2fc8b0af1f4274c683eab2508459962d4f70ac95e7497a1e10dabc245b1a33ae48c397b5c41127b8c99d2c484eb2231a0bf6349d0305592140ef6f5590ef16e7b93a9984289d2f5990e4ab2392055b7a4289d565991f417e3a58d2d56d0f504c9ea0c38fa77b621a661c6cde15658d03e85f8b722d8d09d1fc638b56f53d3556b)))
(k 0 0 0x0))))))
(br 120
(br 164
(k 9 16 0x30e2be11a678c195b27a18361d5935c15b2fcd732456c39822d5f064abe9d95327c30452af6748b78d596f0e91eec9abe17ead8608cb13a27aadaae0c12ea9e8e917e2be7baf61bb6343023eb3a9d98931a6ec5b59308d0da1f59d19d56c910c1abe19d565653f41f41f59d5ed8706d07d07d2458d0af8a52fcfd0b292212246a7ad89aa618be860aae0678fabe879830474afa618cf55c55c162749869eaea1ee1924eaa60c13cc6781f5751823dc4eaa6b68ba874861304af8afb1a2bc57cf70594f70f757c57b1a3048d15f2ca2ea55c6355f1f53d6c430c5d4bf19e30a5f55f30206a922d4b1a061b0a634beabeb786793d32a10e33c66d3d5d4c6aae2ee1969195f3065ec9dadad185981f45d49560cb68f335c1221b1245853062b63e8afa7a5b4d730c54c2455b1af4ecb699e1922fa2fa64ab630a5b55f3a418d15b3f58524418d2c5a91f457d3d15f6041669dada6ab0e5a85cc55cb516f2ae5ccac93a1faad8b79732b6529ae0d70a99a5294c69d27e863435d713f48d1575f42ae5aada1fa5b49d32455cf316f33a2ee6755919d1a5564b891a0cdadea985faee1562e6ac97b60cfd066d595bcab9736346345f8cfa460bbb3e5fd2319b1f417f48c7d27599055b362fdaf2e661d6d3553302fc9e9965a8c707d0ba8fa508af10e6784f8ba90e57c21c9e99e09d2e657c4399623c54ca708719666433d752855915f19e54cbf03e99663866cb9b764dc438c0abe26eba9c6608cf8658a983e89b15ebda3e31a61cbda62ac83e8b796d31a98b0612a2e643aea6484d8638bf47c31c7d13b15b2be4d91e06b30a2764797e4e8558ad95e4a8ac8ac93a658275851592a6182abaea33261c4a8ac97e26ebab1a2a65d4ac97330e30e5655f604a1354ed)
(br 173
(br 118
(k 8 13 0x10955cc187186299618a6489d5b4a318367cc597b1ad1aac38bdb06b686744ecc95b45ec5b557355910c30b71866a8b699ec48c88ce9395b59516d614bf1370664c17056d4f4142254d50b738c27caf9962f60c91f59518a67848ccb18632a624c89871535cccf0cf69427c9d0cf324a30af96b32c4986a96e1aa6185b9922ee30ccf19b314bf5d41861f48f99613a47c678d29c66084e8c304f9966081c4c11226794215e32c5b4bf12a24412e65a3e34a4cc5d57b284d504a8fa6481b4bf18e32c66c5cdd15d42e6389750cc9d52eab984fb0edd99e18e9b8428429462f614675aea2bcc931559)
(br 106
(k 9 17 0x22c22cbd0bf2f66186f56b2f69e8295b12d41624c87a8909165e8c31852d4664665bd1862d53d61c314ce8674628952f5833228484841f53d362de85e8a117b18307766c3e9429e8c393ad48ce94a352352274c30509fa5281864f8b115ed48fab589e9571d22f452855c74b5209d30ed48c19a96853d1f4b5095425750e6985664de99f34a64c1fa67c8b5d4346ce8d68bd1fa1f5752f66184893d35a17a244142399226193a1f59d0e699d245c30de97a05091a618b717a17e17e5e932cea420af1862fc5bb3a16b24c618b735cfd06197a6b44f4ce92217e122332619ae2f4fd0fd16f675d505e8d489b0fa61b3a37a122ce98a1866ba4245861af6c38698658cf97e488c71bd2ea1d516f33e5f922ce8ba99d31cbd2f68485dd852f619917a3a4c30d289d93ace97ec3a66ac87e89d8cf13e1fa5bad60e92b2ce8bf0fd1f4c30b9ad64ec5cc6a52130c2fc9d8b74dc212ce96b57cbd0484a15d430aaf8afaea6456b1bf2bebd83e96a9eae20b1322ea8af13a1916a457c8b2fc6ec4e827d9b2e69989991661c64ccf827c9d2fc6755942419b564ab93a4f474986cc8d49c90bf644b50b519b4cc48d7b13306b96a3a58933e5ed876f422c312d18afb2261cb509f1928486397b1a955cc35d56d)
(k 9 17 0x26d872ea2ca4781ed6b09b34c4f98e18e4ccef0992bc6582bc244a11372426289b8cfa421212855f23cbd05898a11e508af23416d3152112255c9d03a4bd16a27c2f55f23c23c3f4e90c12d49b17d1751a623cbd1953f4a131c2ca5bcc12be0913f4352ba8fa27455c61c775d47d183182265090bf2fe55cb7b2a2453d15f139312cf8cfaae5bc1f44eaeab696a0e92de23c5d4acabe2fcfd13b5b42daabafa2da4e94a038b3e57cb7ada116ba8285750c3a76b693a1bb5d57d314d70bf2be13e6b996618091182528a935c17e6b97d06b8aa9e86bada5a84f57d274274c530c658e31a65b817e28cd71867e8b597a33a848748c506b9260cb2f49f1f48487e8e90d713a3e8c530d7513b0ab9ae1f45d4c530d7d0e90bf1bd3a4bd15f2762dc2fc1f426d9d3a4c33f41ae314c31d2186baafab885ada90c387d2f431509186ce86293a16b2666b8c30fa09715ec397b26665431c7d19d30ce93f559030ce910a15e27484aea6287485ace91f4bd13f07493f6a5751825aada648564fd1652c45945659d312614bd27a27abe83f49eb0e0a114a2bc1424593d2446c47d61cbd0b118234d570459622f57516f1591f455d753156b0c92b20b10479621621eca3116dd84e4a313e3045791a62846992b68baafa2fa5293d09f0a91532845eda5192ba8cf9621422e6ce97b19233ad2ab22ea5f4588af9875953d2f509035c8d30435ca51bd33a2da369751591f4be98a0244cb2f635b3a0d31163684088f08f22d9d2fc32c7d17119d244bd9752841c415e38aea2e25d4b6a425f4c52f4c30c39fa19155c6a4bd5d45945eb0a246246324b12be2eac38324b16444246097e30e272458af4856d0bd5c455c848c58fa312b6afa1654244257510961c55d951a51955d47d048cd75d56d1652453d2d4cf)))
(br 169
(k 9 16 0xacad66242ca6056b18f34e29d750ca85eb52ba96ab9831d731960cc97533c5d4c517eb98cb322ac9da1875cc61416a6198b1f43546993a21219b2f6c39865e82dce30a73ac6185ecd52fc3558b3b5750618d30bf1813558b18ac3aca9b82f43366356b16f2f6768c6867ad6c3ab2cb85eb160c10ed35acc8ccb0e1993f595564c6ae618d5947e8c39dac885eb1218716b6f433d7b56430c748ed066d6b0cf61d591d25eb1ac29814c463c1d2648c526c748bf354312b79ae38d9b0bf62c1decc92108b2fc64d836bc3166aa1e1ae3a464b2219e0cf11a53834d75274342ba8d08a50d24e9866287b98918231a74838da105287d33c718ba27464aea5ab2a09f11a6b85a9861aeba9463dc9197328c4598a234cf0c50c50d70fac788733cb108531616a2147d18216aba9921862dc5893a1927a8ac832ccf0cf62d752f432c57c58b1609d5cc2c4971866282be459ee13e25c499622e65b9ae6aa1217e4c4c48d518637e64c6fdbb3bc186186748cf17e5a87499d09d186ba98a077b16448619d23366b8c50c32fcd56443526b829d9d17531e628658b735c6358b33c1eec68b11d234ec08c5aea77a4611f55c6a5812ea2ee65cc7b1a31e4fcb75cc62c5e85cccf3142fcc58c53542fcd743d6b0cd996336988b98ba9923059d0baae6186cd98a1165d41865a85eaea6584d982136186dd9aa09f62c5d46a93610a9884e9866497e0cf62c38cce98b0cb3159b0c098219230cbf0b798a63c8f98b5d5730a90852125d4c50bab3a6489d644a33b56d)
(br 171
(br 182
(k 9 14 0x5d4918cb96f16f5ecc30c317b6fcc79e61751826599e0d348cc78f318f2ee48ccf29c3545e835d972745a8c09829d8214ba8f30cdaea618c10519e630c9d31419e6083cd9b0cb48c24663cbb99662ccf5d4b56540c5274f317a0be9ae4e98605fb36cc9aa1735642d4e917e60a662e6678c31911732157b17b5d418665b3662848c6257333c32cc90cb30c35d9b2d41752f6918bbae66797a1660bd27c5a89d32c5f86784e996589aa19b1a60d7196589aa918cd9e61e6bd95f26c32267867abec5a121622f47487a8c334c2f49d0c8b1a31c6986b8cb1664f458830d992fc9d35404897e6a93e13e4f4bd0cf8c6b226a96217a2fca90c99aa4ea1213a0d55642c45f93a13e74b3213ac09821916242fcd50beb026093d2423a4b50af96a07d13a4f8bf18662866c33c8f95f1f4b518a1aa4eb520cf48c5f8d1abe18e214538b513ad497a0c32d432e619aa18267830cbf2f50f5d56b16b0a30bf2a418a518a90a32d5090d519617e6193ac8813a5eb3a33a14e0cb4c49f21410e30ccb274c10bb99e30c4f98a13a304d5564182355af19962d3d06289b35421eb58b5b465cccf16b0a348c33d730c557c8f9af32c33c65b1617733ce35d4ed)
(k 8 12 0xf32d432ced0cf09f09f5c4be8c10cf5d56b0b50b5354769e6b985ecc33558319e186322b78cab46654c10bd4257b5644ecbd8f306fd095eccf5f45a8c3604cd8354284c3644d30bd18b2d469afa2fa33a66d813056b07e962674d78b34245fc2659d30cbd0c33546c4644cf1825aaca1e635409b74c68cb566cc303e99e3cc6a86a55f0d560c2843e99e61af6424bd30265c2facbb5268c63cceb22b582d4f31da5ad8b5d53d17b0768598c530cb29d66485aa765f84d89d97eac89ea765f8ac98660861827d59424b31591913026193a0c348c35265cc3212bd98b5d4d513b38c3ccd34dc19e5a98d0cda125e8304ed0c519d2742ee658caaf6608d330d590bd6245cc33ab9b3234cb28b2b226245658d5ac1dacd96518313d5acc360433648cbd0bd17b2ee5a84f59117a43cb9ad66785ad3d0d319e32cbd0d717a4e8c5067a465dcc199b3f4c35d531))
(k 9 19 0x4256d0d6b022daba87eb225a8848cf8b596a16b35c69cb597e16a65a125d56d35409f2fd6d19676826cb59a61093d42ca5d5090508f661d7b1853165b4baad65e85ac5519131a316c28bdaea848911755b4b533c1ea1f57102cc74b46d4aea0d767c3e8b582fcf71963c267d6b634b55b416b22da91750d7316b696a0971561fab29327ab0e6a82ca5ec9918267867ada08f31d750bf1425acd31932d6122bd99613b1b160cb59ae0fa608132c6a765d46c41ed755ecb599e0fa162b68913a4b51a92da3522d57527461c5ecc38c1594102d48678e92c5753f430a48832d7568c5c5870b50fa2444e8ba8916c45d5875ec6a413a68c3eb52baad60b364cba8488c75ac5d4b596ab69aa6187185ecc35d426c306d4aea6a8ba8a132c09f2f45ab52b89da9e86796b0ed0c319d3b55f0e90b335c32ced5ac5ac9d3044ec64c61cb32feaf96b16b0c395f33c9f0e366c6956513b05f9a632d6b30d9d1d25e8af830d3b17f57d870c35bc5fcc3af60ddb0e186488c315e749ee34669869966c68e4b3a2859b22c66c9919d2746759163413a132c899b6756f2f60fa1166bb0ede8ce8ceb3633ac39916056b18130e306b797b3b4d50718cb0fa0fa4e98211a27c6490a1d261caf899861a760cf1a6c3ad6ce97a0ed2669d99b0af06b19931a4897e1f56b1960c34ecbd8bda6659817f6353b2de6182fc2446b6341ac87b0e162cf9755ac999ae31a18e3e82456b30c665333a4d50c1abe1871d6c18c1abe9f85adbd1874cc37a578c15ec3a499861caf9daceb329d8cd97b5d4c55b45ac30e9f9772de68ccdada19b5acc3afe57c27d7b47c61ccd8698c399e32c1ae33cc13f4528c39923142f6658c2b3219ec398d32276ad6988698ba88b2761164ec2fccd9712ea5bcbb863b06cea1217730c5f93b61cd50af85fa7630d9b3b475a6e0c5346af832cc13b43acc38759da9b96b5cd59)))))
(br 175
(br 118
(br 95
(k 8 13 0x2d4b911f23e2e4eb09f564fd152424c911f0c71727498215b3f4849861d2628272cc93f0b693a84b1634a6086659156cbaa720791165c9fa10e0bd8ca4f9d631cc15e454c2daba9865a85e5750b522c302ab9390c36649d1752b213e458ab3051f0c10609722eac09fa3025a8aba12509962da0c95b45b5592745b59915d05fcb55756d60423e0f25c8d7ada5a8c95d40a15d4b8822c971e4b9173292c08c08b921c1e48fab27e8ac973159274ad8c6ada2daab8ab98e2b62dac596a84833eac8da09f565571590fd5c4ba86d2e43f5810bb0a10da4daf65b4638b881ad856048484989d5b4b5304d51492da2e45742b45ca725d8bc96a27a27a5a862d6d55d090b511f2e43025a9423240cb2d5535e5750870b9aba6049c850aea5c89ea12332ac8c594955c5e56d304cf)
(k 9 20 0x1fa5c92e2b4508bc84dca15d4a90790758f24b8ab15d2262aeba8baab25093a1821824389e88725c5d4acb4a23e56ca496d27424411e5da122b22aeba9829b9aa1fa304e930c1d626c5d97b2ba3c82ed092f23a5910e90bc9a51e427274b22ad96b03c9d25da4643c6441362b4794f4315592acc70849761592da5e4ab07d2b25b85d8ac956509822b62dcc738c3046957513d152c889e97517527a2f2ac9821824f49108713d2e44f58b2f25d8a943c2a48488997527a60942678304664fd2ea9e9960a995b19e4a831c6192a9b88fada196bcaea0adaea4982ea3a9264d99b2f22a69b8bd8c556d7531a6142e57117f57422d4915d15b5d56d30c17531ce113f2e44d85d49b186b68ad9a92da4593e097384244304ba98626cc72dc5b40aaba8b931cbb0e10b726ce33a45bcc6866cad98638c5e4cf067af22f4c7996ba94905e57518b635535b45e55d067832c61af2d8aa65d432c6aadac0a260ad5b4b88354e9137065b4a509861d63423559b19ed7aea3523066a5a12da62d5d4f4b513f2e656c2121c6608b9996ce84f9810cb304baaf20fd136c196d19d1fa1c632cc11f42f66589b47c790c128462ab20c71d67346c4ceab626ed483155b6457508f93aac9812924a8ba8508b68792d45d85089b304c305b4ba9824d84197556c16eba976639d204bb62634182182d8af267581025cb99d62ac3ad5b2dc56c2d48798d37e4b9860d6af6ad8ad96e2ac9f15b33c5cc2d57932d7554c0cb5e4c11426354944cc9))
(br 132
(k 8 14 0x5b42353d16d15a0f64384d8cf9263eaf20fa284ad2c42d48d0ba96a4a831cad294c902dd376742f69b96d2ac6985896a0b15b58b0b696a479aa13a0bcaf6ba96a062aea186ce8ac9965e8ad2faad825c2f4a10a12b4c30c32fa5a86195631656cd315d1832b6ac98e9b86382eace942594be9a606a57534ca10619a6be95a15a0c32b5af31611e2c46a4cd89f0bdb5e619420a130cad5d45d5652d53d3843242b62ea6497a2b64e85d55b2d40b52f42b65ab4a63d7513a9e9c20c938cd535c1c635cb502ac7d2d433c618659926b8ce8a99ae0c96342b59309f1569fb166aada5fc1bc15abc96a05f13e2ba558bf67413b2fd5d62cd517b30c09f30cad0a12f4e11a69b86b85a85699e0e22ea5f4ad30ce10569862d66b8cf2f53d3dc0bf674be8cb56c11a9098316232d6d0bb16d2b61722853d34c4f4c733c35cc90675a5362ad8c69730d356d710d318e17e9f862d9f55d6d354f5)
(br 174
(k 9 14 0x3165080fa7b866db10c568466da95d5792d454c2fc75ae62a65ec26cc91532ee186325595cc3258b3a51f05b8ad3a45c8c10d3314304e30ad1aa0d52fc7b8e935c2f4eb1c64686a4e91d60bd1f46b8eb0468b72f44f9d26087b9aa18218d354f7274c9032c875d45f8355a11a12f46b4c918718730c634c3992d49d218b54c9d89d9ae2a6ba8d19a95acf70c09aa7c84ecc916e3545d44997a09362cf71a160c63d1338cb55b43a466da90eb0e92ec71aae0b738da703497e3a4126749a6384126648ab16e75b161923ac5c96a3ac608c53a43ac5b9c234c332d597b075992cd8bd986ba8718244b53a438c7499209d9d25a8b33843246a4e904b99234ce12b42a67498ad8af21aa09d1a93a4d50c33843542acfd38c790d50ac9827191a0bd98631cd51a62f6156638f71a67085ecc138ca104a86097e7589dab22b27086098b2f64ec5d8c33a42b2609ee64b3a9b87b8ba9830d5564176ab9927483555916e718e15fc1a62fce91ee1c67e86a9820c112113a7b9aa3ac3165ecd538c34ce92341825e8eb1c617a5c8e96941a66a87eb4a7081827b97a2e47484e8639fa708d495a18367427434d6b2f61eec386fd7b5d5a907bb3a6a45ecd59a35d4c198b6843dd711590e924599354a10d38d3ada5d5a12fe6c42d65d5a32fe708b597f2ea66c1d2d59755ec35e6a8e163c5fd870d51d25fcb29a562da92d53d)
(br 97
(k 9 16 0x369523041945d57d2746742757d27a5084e9532764f426d7516b1614ec196bcaa65e89d9920ad07d635492c25ac4f450aea302b6835c5c4a12d69e9372c2565211811812842d56d0d709b28575304d53dc2541572cd612925e42e68f97e172ad9fa17e27a16aba85e48b13a5f97a3045645f89f16a649960c94849c8b5314eb1490bfa92585ad17a5f42845698d16b55c14256a7a062af24e8b995a10eab8b5afa2a65e85eab62fe5ac56cd708f17b2cdd317b17b1833ada36bc2ccad054b22684a14f4b55d45cc5f56116a5e409d2f2ce9422ea15ad696aada722c255cad8a995b0be93a5d5612924a8ab95b15b2d4b10bc93a30e5e50f15625c10e4e992ac85d4b314208b5d4c28598f25a85ec792ea11e2c25d4b31ae5a8ab1424e84e8a119d16a284b306b2ad874f4fd38418e2f4b68a50708ee3c8cd9877247457b6a461d611a368423c5681e470b4a3e82b55b7442dca56c45ac635a30bb5cc4f4b0b06176bdaae06a47d6346356d5e431abc8c295b2f2d896d2f5532d57505eaf2644b08b9aae32666c322cdaa6b68b5afa0a15e58d17d2da31c2844697a0528f25ed753545d4be8bab062d6b69852f63522f6d19612da56d872d53d4840bd6755b0bd58417e5eab25f45f4638bf08d34c34cc396ab6817ace96d56d794e427a6388b31a0791422c53d0930c25c8b095b54c56ca55d45ac14a45ab634a30a458c29662b6bc9c2c380ae458488d66b98212625c3ad8715b5d45a84f9593040fa4f9766485ed3d0b517b2ea638d5916304cc85fc9761d5b0c12b6648bb48c0c956c971162d4bf3f4e9)
(br 90
(k 9 15 0x1750e958467cc6ada0d71d6b69736053f16d2eaab85d4bd0615753a4d51753226945d58d175614b09c29e8a486a85eb529e835cd531633d6d11f1ae62cd305096e2a65245d53d33c62ca489c8fd09522d5b08b08b27d3d13d2ccd709cab652435d3d316699c21422fa634e13e416d2b6588a4a26648629c27582cd3d070a7a698bb0d356c1faa997629462ce14f45f55b15a4f9490d50d727c524c95b42da9ca761a613d5d4d515b1ee3ace124c63456cb68484d54f4a4b3e1924b8584bd1fa2ea9e8973843546495a5b9d2c381c6162708648e13a5611ad2e2a49fa0e95249f8355211c29eb0a0a49fad2afa1c26b4bea720e34e56d04589d52422d712dac686783ac4aaae2b433cb90d71c633c7d6a42fe5cd5729431a585573841d266c3a56b1d638d575b41921d2adb5a322306d6ada0e956cb98adada32cb59aa2b6cd8b695b3e53f047b3633c5ec1eed48e13723c2d09422cc352c38709a92dc25cf0b420976856d3a4d54f57568c5d4c098d2da17527cc903e9ee09717a2b5535d45d58d11317b2b6ba99e7187b9a60d72daa985ea221fa16e31a6a55315b5b46fca55d4c93a415aba8e90e96342c4cf3e40a504f9d23e9fa648b098d1fa5b58118d09727e2a6498658b321c5b49f0b93525b55b325753ac3a489834c276d69ae3158127433c8982c4d718a4eaea05b9d2ba866cd3149634679ee56835d131753a40d744d531d2c689c98d2c4bd2fa0ba98e27c2ea6396e38c27e4f9ae748ba8cf2c4fd38579)
(k 8 13 0x5097d2f47c87199e2945d4908eb1a64e86595a2a617a5f53915a7082b6918ab384384cf3f44844e42f49ea423f4d70fd09d35c4b9fa27456c5d9ae33cbf0bb32417a64d3d17d5845953934cf505f9fa74827c5d9d22fc7a92e2a456cc593a648c10b09925e8c53ac54c9c89c89c9ea6982fc7ba7217a5f52131a6b8fd02fca989f10e7e992314eb025c4f8bb324639fa74af24c8ab820cc713d32c4f45489e98e7086a99e1826ba461c23ac5e4ac9bf2ea66cfd2421626087e8c1354c90be9f21ee3a434ce10c53e46aaea068d754f4d548414243c558d51ae709fa458748eb0ad99233cfd3361a67c8c68fd354c085e87b9aa3f4c12656b))))))
(br 135
(br 169
(k 9 17 0x564ab574284bd244d31613f43240c95b4b098b5745b4ab3549d0bd1611865b4d53041792d4c101f4b526c16a3e956648675370609922d57905d533304908bc96a08b1365aabab697a1a61755b4c10575612da5596a6a9c60508d622cc116aba95d4dc2d5910ab62c5ac4589716b2dc638bf5cc3042fcb55b45d444cc886051318228c3eaea565790898f2304459910b91861795ad810faba86097b56573175055aea3e8fd1522d54915d18b302ba8a917519260ada6780ab2f260aea2eab68fa1161755e4b69565c81593045ab1e558c726ce33b4186b688d1aa18aae8e317a2da5a8fd35c3164584e4a12445482f5811736341566788b61cb519d0c31392d55d2c24e86651330e4dcc297309d09d30e7eac2c183f5990fd61c6987e8aeb3a664c693a4e5590b98254c31871ae5aac2186bc9fac88ce9e10ab4dcb084e8c69a628c5e833c254c71ec27c4b98631a55af615634d8b1850bd1a6bcad6043b5e618b731619e718c595735c2b4d304aa3e142bc97a4596a2ba30cc39cd0bd5e42f6bc96a16ac2867b16585390a116a5ac0bd942cea92095525af32223ec284aae6584c30b515a10e458a333c574678c738c0a362c8b2d66b9faba9c21733b4bc8b50ae8c15e45d44e85b9823e83e8bc9361c6c596a1751875845ad6d4845b4b5051aea2755d314c91390c90a32e60f24e98a2f5750c91133155d3845745a8b78c52dc2ea574c916a5ccbd35ceb)
(k 9 17 0x274d516a324bd97e1a533d3d2f29d8091354bf4ed372e616d26ebf89bb0603558760c60c609753b45e4c3b26559330c33ad7706aa76bdab20d50cf0cf30ced1d616e30ce15656f0cdab20d5564c313d2b29daca0659c299809d3bc7597eaea762769eac20ac93b3f4e11822ee3ac70870a765a8285773b54901ae4eac21aeacabab58b08cb0e135c6a83242e6709963556b27c5cc3852360c2ec9189916abb817609f2fcc95b56b3b430414ebd85a95d62ce31590b52f61a6b5aea7083d8b9850af65d8b697562c5cc5d5915aced33c3f42dacc9da3320bb35467a7aae89e96a16d3061f29eaba4e833ced1d635cc14ec13a5d8c1a765ac182598bb99613a629d62722c23064a9fa0b993a7eab2306584b9aba1962f632cbb9831912e6b593a10e2c25cceb1915ac33d7b2d5753840c534cbb15d06b304648e14ec60d771835cc5b42624fb2eb59de2da60466cbb88fad6ba8ce8b698219d182b5ae633a2f660942ac8565371755cd830bd8ce8c160cd54f4ed30d57))
(br 145
(br 169
(k 9 16 0x564ae9c22ea76813663ada2dce91912da0e926d9b34c384574a316e2f23f45b463876946ba8305751fa5b9d22f24848f1fa2dce91c219b3848730c33215228d752ba2f2ac9c234c76996adade35c16b1362e6b6aea2c2609d20a7126479c22ea16d3b4ba93e6584d8648e927cd703d96a7b824c5b4d51562d65e83165a9aa2d6116c597a7b8b09c2479a6c780f265832d4926e5e4a10354b90d55b5752d42f26655d152304c90cb644ed0b78d62845b58b3dc22cc582f5792d67a9a61fa1faba8b51822de6987e8b68f2304698618fd16abaab61863546b17516f1ad6b0ad2de2d45d4d522ce919716d62cad82bad38b51ad6b35cbf05aada584508316848b68bcab6909a628c7e9ea272424634a90a30c8946459fa0bc9faba87b8ba92aae8ba95a5a9c22b632cd70c106256d644a30b50a33245ec5a8c1524284dd979192adaea7699e2ca326b0861d915e4b98699590c9142638709463dd5d0c9159284c8b02056922179244a15742343dcc91426449d63433c0cb3846a93a325333626342eead856ca49420e1285793224e98eba8638648ad98625d7517532c0bf6755b15b5d4c58275752845d573193584d519318e679fa11a0ba9d24d9921ee2baac8518ad9794cc354659faba8ac8b9a92c09421a63245585d4ed32c750519592ac6587e96b13332d750cb0872ad8b175159354324e926d93304ef)
(br 164
(k 7 15 0x5f8e119e166bf89d9ae5a81da5ab3eab89eab2c08658c92b62b631c2ae5099e76834c32ced19eab830c30cc93a45e4324a13b55b06753327455d6d1573b4d5304354ad86ba7a5f45697956c5857b2ee70835acfab61954f44f56115abf9d21c23a4ed0e95b43cd65027cc331c6987498d3543a4b689f35c2febe98d3846785b4649d2186254e13b5572d575)
(br 171
(k 9 16 0x1712ea19d5d4b998e04f98f17e5d97b57413e3a42e4ed2ec3367697e5ec16a74986ba9aa2ba5d4e11bb34c3d42d4d505499e70863c3d4cf72cbb060cd72743cc748cf3045a8679fa5753b0c1aba30c574ba9c218674af6b081a67aa12196304ed1fa619826488f30ce116b32c30ccf1f234c212569e616a6baea1aec085aaca0619c232c679faac8385590b98664d293abf8b5384678324c516a6baea60d5d4c42fa594bf04257f2f44f9ae15d1822baba8baafa6b9f20d3424cf0c11ea16b3d5652ea6a818e28c30c9d0a134d9d0c731413a6757f35c186be99eba8bf8b7861afeba8be99eae9c203259d574bf10964427c5f8618a10c73545d8cb05c9aa5fb3a33c13e518bf17132a6798aba9da2c218e17ab08b8b3a6087eb322e269989090986be85bcc30d896b32acf98e34c5f47e97e1862f4648ed30417ed496a13e1aa5f8d75fd753a55b06a8cf0cf2d6909a618a354f30484c32ba7c89085f4bf1928486a8c9162c89ea3043227c8bd5d45a9ae1923362d46489881e4cf3159128c13a5d44e59167413e6798a19b32c60a625f9da1921a966c352cd96a19b1165ab5e09b1765acb5734dc864b221921925a8dc9aa3caea3465ac30c2fcc796a2b464a4269830cd34e4234be831d9524234cb508d2facc8c49cd17f6e575175324c13a56d)
(br 172
(k 8 14 0x5acbd0244bd61d5b0c30ba9865e823cc316e31ca10a10a1674c556d390c518626ebbaba7085756b0bb9864e4384bd56cd3084ab65cc244629090509ee60ad66b83bc5f8a705097a234c34e4e91872c24f40a15fcbda7a0f72856b4f4182b5afe5dd9d19f5cc35cceadaae831cc131aba8ae8ce98d0ad9a633a4e98d61c66d5d3bc0bb186ceb367ba4216f3dc2ac5bc5eab670879ae65b5093541865d4c399216b31c2d6638c89625385ac792cc29c2fe4e96f09d93a598b91e42745c8ca6182bd6f16b5fccb177186649c213b2b66086e56b11a11a4cc33246ad61a51e58718130ec8b3a2de60c8f3540b3234d52f44dc5997932431ce93bcfd)
(k 9 15 0x18f1c2d585fb161890bf62c509aacd85e8b50f717f35ef09aa18e76af61c2316d19a61ae0d566cf317f1bd62ced0c31aa7083161ee6bb7ecd83b5811810d55fd9b1817040d75fdc3624a17d43026a833ced2d47082d45d8c1284d761c3529886a4d50ef2de69b3a2fe6b835c708708d52cd7f0e168cb516f1890c4b3a6a4d518133a70afe50bc231233a2d4674c10c39ae488608b50f76a4489426a8fd0910b53542ccc79ae5e86c4b5385cd0bd0c13b4698ce9c230ee0870b162fe62c7087097a6bb4ab5805aaee1af6057b354f718d2f667ada0c79aa324f70f735c67ac217b2ee0f716abbada4dcd5064ada5e4ed1ae5f8608619da186bd863cbd35c30c30d6b3846241eed39b10f7625af1af67415e2758f18131ece98b1cd16acf8c49a9316c3ad617ec19aa9ea760cf1fac38306332bb97e6a8d71c2ae833c6aade06098eb796a0578d3354609de16d1aa2d45b9a6748bf8b535c264588a11de67b0e07931ce930c678484639d25e86e4c8a420f23a450986274d50c33840af6c4d715a0f2684dc9422de19b30c7b1875fc30c30c7b13eca9d25a82d4619821e467cbd9422a4ed5d45bcba833ac89862d4509aa0d5142ba8ba8a132ced0ba99e2ea658ba986708478384b516f30cc73a4fd06997a33c568c117246860b4ace83042849133c23c33ca12d46385bd893165fcd2996768508c113a6b81ec790d73065fcc596a0b51e4684912842c25a93a70aba9e833d870c197a17acf84e846aba7c8b535c19e60813a619a62dac88274c313eba98a18a588bd3bc33c332bc8d38b5196b697e0a317e1e4cb0cf2d5753b42f476827ced15a15a6183b59f2d4790ed0b55b4284d2af2608d70ba95a699d20b512e17961c8f30c6b8c71a61f230c50850843b3e07b69c518f2284ef31c578cb1a6cd8bf8a10c73bd775d45e4ae8b50b52dcbf85a95e34d830bd0bd6a435a5dd9f5e4c19612c4e14e55b)))))
(br 155
(br 169
(k 8 14 0x2ba1e6568bd1c20d33ccc5192045aba61cd313e6a85a9d638c2ea5ecb51362ba14e1565a8aea12708675752b2768609d22ba4d93e63b1e30e2eabc8ab9da1aa06a975192ac956769fa05598e28d750ab97a6982f262cc95d58d4243545d4d52ac698c31e43f41f49518a2623142f579564c9159055ab2639420bd384629460c130c699d217a186519eeae9de1da2dc2ea574eb3140c5136bc9811733162ac76aea758a70ba8bab62558848a96342d49b0b73ac3acad946719920ae9753f45758d2ac5a8b73545742eac58ba97a2b61eec5aba5a8bc8c5aeac69a69f82b67585e456d5d0bd3323f9d64c8a70eb30cc90ad96a2ee1912b52116a619a615d1826482b675992ba9da1611569087b9863f43dd7509d95b5dcb99870a11eecd97b1ad1eec58488b93a55d1652ea1d2ae96a1722b24e8564691726084f8932d4ed354bf)
(k 9 15 0x2f630eb2876adea4867d7506a89d18234d9f2d434d870748e32d476a7ead85d86a8dd9567681aa7e9daadab21fa156538ed06bcab584b50e90ed31a60aea7685b8579c6849aa1de69818e5ea1218e18e7e9da709560ed2aceb564176e5831ce10e30eb0c938c324628fd3859d5cc32e33e71ae66a956ae8768cfaeaadaee0bdac2ba8709730e92ec354768e11d2ce8c161c3b44eaeaad8ba9d664d5905a89f1de5d84d9da5ec70848557157424cc98737e2fc61c6a8e11873bc34c8f0b50a111e7084f91e4f96e5a8c13a4324509deba87497ecfab61813542ae7484f57b384c696a18276a920bd2ecad86749d15b304d5050b367b8ab9093b4748cf8cfab618a6a9c2acb06618b28698d55d417662d6f0ed0c32123b4c69aaac86a867cc13b42ec26c13e6a976cdaaeba8abaca15716abaa9216f2ed6160c0a11560b34f4b535462ade1d66486fd6f34c3857f57466cb082ed5d3363ad750cdaba3056516f52411613e2de6a976cd8ba9d6ab830ece909354142848eb3b45bc594bb1d60e9354354a118a09d38462992cd85db4eaeab2b99e6179574bb9612b256cab97f1490ed55c425590f757415e2ee6089f57427cb53a4c90b88ed09f2d55d30c1d25655d31430c5e4aca120bcab60f22843dcb55ec2d57730d5d1812b20e927c7baba1fab29927085842ae6095930c5658760461cfd04885f8b53a5770af30e4f45f9591eeb886497713d2d5810e331e05796ac79ee0e927d9f17ebdaba1922fcab97705f97f31ab8ab20ce97e5757156d093553b))
(br 105
(k 9 17 0x316084b162b6ddaee67c424ae93963cc999e13619539e6fc8fb0615a7485f8629debb8c19c2ad867b2661aae19b56d6f0b705f86395d3bccf986bb86953933c10ecd8cd9de06548b75d9b3168f85db060509de5daee1595dccf55c62c3a4bb0cf96aad83687492212a5a9613cd3f1390ab89d30d750c54845b4ab96f2420875b4a4b1a604b505aaea3025682b4b56345d4c697a17e635215e456c254ab17e6a4c59955d583316654c79d2604b50ab17eca956c19a72441d2ca96a2b2c78cb70c22c65aae17e31674b1a0ab47d2157433c385750c72ae634ef425535cc1c28486398d1751610ab1c22dd5d67d3f17527ec7ae62da2da1653bcb7ab6618e0870b3a15a2f45aa7a678384cf62c142618ac99e2b633c32cef2fd7355d6b1532422a61865d446a722d62b49c846a125d557090aa61e6ab8ab93930c4856b2759d0b5986056b2aa99575d454d8119517730d390b799219e30c79aae1ea38cd50c5565095b419e336d185f8ef5ad5727e5958d19b18f0caae679856cc599e5cc3cd6d5ac2e6b58ba862a12ad85cd9b2d61753855b2d4c355c32aabac2beb2216e2ec5583cd3f18b0e956d532d43069fb3e2a6908798d5aa6c682ecc18aeb1a56d3f5ac1dec1819e7096ab59495f587)
(k 9 16 0x32c5d9e621266cd519b60c47c5d8cf162b58565090c999660aee0b6b02574be8758bb15223e4e88f982484242b697d67d9907718a3bc2a4a12fabaad64f809d27ce115d32a8f8bf56c1fa5d9de19956c315750c766ced0599fa57447d7d3ac3ac77875a3e7985d8628749761426093e14e2da2ea2d8749d617d3a4bb0d72749f67c2ec5483c98e32660a3e13a5fad615209f5747782855d3b447ceb2741667585097632cc12122121aa3ac9d2fd7730c146146b09fa1d217e75a42242c08c695214630e5ac284fd19c3a45faba2a5991211a90b69d290999574564b099118b1d2c39793f47908735e1564a952c398b2ac65b5e35cb533c6bc152c195b3acbf1de0fd1526185b8a13b4ae814276952bc8655791ab34ec896ab784f8a73b5792d6ec8a513e548fd19535e644b563d755d45a95d5d49f32cb79965b9da1c26184a9aa17530cbf06aa3e79863c9f07b3ccd705f16f10e5f84398b2dc21c7f0bf6bc17d8f18731e6a45b93e7582fd791a92f23155d1427793a1d62ac2ac5bc7787689f2fceb7542fc1d27685f9d6ad85f9565b8186ad8559daba855aba604a105a99e7185f8cf1573bc33c33d5d38c3bc9f32cc10634c0a266442b4c78c79c63b57533c065aea8999ed786385099630c558558cb2dd6f0c73bd0954c2ae35a0e32d57d1ad3b4c119530ea9b021861823cca995a33660ca983adaf1af3047d1d23060faa9af27682ec9f16e0e930d5b076ade2dec399554c5bcf319e5aaea06baea2c2c194614a2cc54d791ae5f8b084f8b754c665773a4fd5242ba4f87596e2c258827d5b15b5957515b2c27482ec3f4d51d616a3acae8d69faad96e1fa0eb179384b75756560c1c22d58f175196cd9610b5354b29e633a654b29913320c596ecc9953227e88495d6344256d1ad1fab081d661d9d60c2d66b4b531ac8b020b56a4718b70c108718b5b4b514e14676baa1a92d58d15b3f57554d3f))))))))
(br 126
(br 112
(br 160
(br 174
(k 9 15 0xc36bcb518e35464861861a6231cb5b2e62c0c3654b51aa5957317d2d2654648b58ab355611370b5142a496117a0b5524c59312b416b65c2d4cf4c430d73055b065dd4916b26e524c731615e2ac5e8b5584950618cf18eb98b99775249b85a8bd12ab0946ba833ae494216b30c950c72ac6484a9772b41865585090a0c32544295aca8558b58a32b416628d3b0a332c55992b2830c33c6392a918bb8c75ac30c578c72ac2844385789d98b25c952dcd5006f2559b33c8b3926c4b0afa6a4c4a7631c12a58d3b2dc30e624579634ecc303c88b0792cccf18631c569561c96d42c267afa624d4ad65aace18e2f4284c30bb98b4c4b9849861afaa48b593b59c1e56116b2c61e44ec4a8a12d66b96e17559cb08a12f46483e858430a364a8a10f26396a13e3245790a7482bc2d6e4aea618cb0952d26384ab2a09db1e58cc599e0baac667a462be59c24463ac65b8ba9891832dc58d2330c6343a4c58c7142d2863aea166b2ad630631a61cb0ad662c5ac57d8b2dcb19ae5a86389113e0c318d5a4af28448c2be59b1e4b8284af18e558558b494233a284790a1224254509225b8c48c7b2a2845acb4b1a5a9aa16f2d4578578b533c6558d0c696a5b8cb2b53d)
(br 158
(k 7 14 0x618cf19535ca919d32a6b45bcc1baa2d662cc3b4a4a82b5ad59411b5bcb58a92558d16f0a515f2c65b9a560c2d4695875954907a8af8cf2a42c64ab4a355a30e292a2d46a96563c2543067aac6595ad5a460cb1833c450ba58cc32be59c57cb71ae24657ccb06394232d8f1d42cc6396b19e08a58d6719563cb516716757ca518318358d492a458c16acd95f2d6548b095618f58cab96b2ce2be5598e3545acd71a319b7545596b30c58d4925575)
(br 186
(k 9 15 0x66c54c156b3abe236355616c431c6183259b33c19212a63a86a986b85095632d670cf04a94363d1b196b184a8b3b3aaf8cf2d45b89196b31c618cb0c792333d570d718662c19e919962acb5ace1562d6b3abefe8658950c718632c970cf18e558c90951945aac254865a46d8a46bcac69889bb3a12f58cafae650c30c21c5bd2318665ace19d59c50c674c7ace5e5532ca5585a832952b0854d431b55cc50c50d5362c2744a85911210e54ac236a36a32ec7b926c53184427c55d8f12316eb08578c5a5e43d631a32e6af8b19614fc1d2b0863d6162c5859d1615e431d4354c4bc32d230cb2dc31c6595632e61acefe97a18610f0599624b8ea18e32cf52f42d25e99217a0da25c51ad2568638c30b0b925e93a1430c759c712c22c4b50b08598ea24644b6a15f25c918175791236e4b51f42be4bcc718632c64b3a19656836a31eb09961965598b59c652a416a2c25b8bd22c16e2a635c57ccf2d433d235851b067ace5cc48d6130c57cb383b54333c2ce9197d31e62c7186796e2f5611672be619564ab5a16b27c3ad2f19e15333c284c72ac62c22ccf0d71c933d6b04e8a15acc30c70d596b31c9517a19e2a45e9c630cab0a512e0f24e8ad0ad2c418e2bca516425cbd0b707911620c55897294a914665ace24625448c9d04ea1e5e85e8cb28412a509522462365088798f5acc705096b31c24643ca532c254c319eaba622be14a05092aa995663a6ecc82743a87d1aa25e44856854ca115a5b8ed0a115abeb920b710e5dc6792f724b51240b530c54ccf46c638a999214625ccb0e30b530c6589515331cab18432c1965786194612a639422a64b84b95a1d632c9d033d6766c50d773060c7295532ac274194c312e13a518b2a5e64b320a99864385b8ab2a64a8618cb5dc33654cab11b09522cb533c66d2f2a549)
(k 8 12 0x1911d2879d2c78cf31ada8f56b5630c8ac65e5832de5ac2f2b1ad227616a33dbd095664618af18e33c33c2d53b1965485785a99533c6392adaac616332c0b558c9533cf559c5acc884a9d21eac18c58e90956442d47ab06c78c18da84a9eab1b5a054b6a2f4b518717a12ab49eab3ac21a33329d9572ee60c2a5615242762dc61b06bb98ec18c9055aeea18b7b2262c31d6b0c92865ad791ab3165ad734bc3326b45ea8631e6b5612c417abe9931834fc30d572de1c14e5870b7b822fa61c9db5ad8832461a7618631cab18f32c2dd8b66461d6b59d65))))
(br 145
(k 9 15 0xf65642d4559850b395e2b6b1aba9c82b6afa6ea9818f5a58554cba9594c42c46a8b58c097556cb19612d41d2c495f3b45aca7057ad23120fe156379aa5082556715f15e598ad91e284b51631562deb594eaea7a04ab0a13359d5d1a51672b2c29612ba058b3e5858523d5b4ec2ba4a87496a65430aacac22d25f456c38aadaba5aace9c85acb1afe1262fe5edab57c1aa6158916765416e50afe13aafab62ccd28bdabe4a84ab2a2c25a8478c0b2a6955b02d4b3354b517228c48b4a16aca8a7574574b58b1abec2ade2fe2f637eb58d62d6b783586a9952855b0a129c09d0953547911a59ab257a7a057ab65bc33a59d5b2ba1ab744dfaf6af8538b3abe67c346aeadeb5a7a4cd7530c574614614af15f3b456caf98615a1662acd50d5244244c795eae8ae94e9e9570c2a62a98aea666585655d1612fa30aac8bd830e61963163614b50b312a6aace15aadaba9d85a85a8c35d43123289156c12a3c8af8ca2456b09158c18757cb52d6b086a82cc9530d590a529c0618f253891694167584c696631e57ccd848b12d78c39632d65396a14e2d57502ac2bc8d2cdaf1226aaba9e8bc95d1674ecbaaae0b4a6230c6bc9896ac295d54ccf)
(br 135
(k 8 16 0x584316b09ae5744cc54ca91da5742bc4bca733cb519e29c9996e3d8679560cd2ea5585398e71af61671ac5944aaa615e23c2ac47aea19a508ba97d0b5284694be92a3585d4b2a5e53af661866c5d4d72d45b859cbab36284c322c31c5dc22d5f2dc336578ba91667ab61862ca6686194665a922ca60c59d531732c259d590b756c2a660d5b0b5186b3853ab2c285956716a2bc254c386795eadaba9c83345a9790bd8baaa666aee60cab0b718537e5dcb295d17718516a574b754d5b1532acc74dc58c615610c5b0a678b08a10b099a67aba18729c30ea4986b2861857822d612d4e91a315d584a32b216a16a2dd5d2b25954935d3b)
(br 155
(k 8 12 0x5b8af56c2d43b5530a995d56c38c1ecaf8c2aa6ad96a5b8af835aba29c9f31c2bcae85643f94e30e57853aca0b52ca57aba66a760af61cae8bd9490c7595755e4c71aa594c2ab22b21c6284af57577066a7e27d5305a8bd8bd8a11e4c75741e49f8c75e55f031d5f2eeae9532dcab0ae8a317f61d3b13f11e2a63f83fa661662855d07f2765395607b25429cab2dc2d428424cb557c16a24d5f54c1e44e9532acc7016ebbaea9985996a1772cd5d32a1462d565324eb)
(k 9 17 0x3546bac2574b2838aae87ab1a6248daba186be8d760c950c1b0e594624d0aba668236be98e18e5b8d70d2ac62fa8d9862c646c58cc330235d853a5491a517d61c5f58106b9692dd3f0b75d44fd6556c60c574e955c59458cbc8c2b0ea49752baa9827ec28c2b0ea4a5e0b1b0a2ba6b846cc35f4978ae8beb4a66a925a463c524618cf5f406f2cc5b9ae30c1e4c399eaeace3465ad6118718759c59d5d5953b05949fb6ab396131a1b55757d4e408f1bce30758c3aca378a52cc2cc9f0c2966156ae9aa163354b70b915a3462764991e0a65084f874c58af6478d62f61ab1af346bdb06d089d926598342ae9d2b58ba874b0aad82758309d56d6730c362bd8d885758d5edaf2d607b0d658daf2b6ba82cd7b2b6b38aeb162c662c5acb322c22c2c2598b0b1648b0e678c2830d5b059567244614e94ecc5b0e31e18d615755ac4ecb186158d5acc5aba18b61cb5ac26b8758584ba8baababd8f21855d55b15b2ea6149d1751676156b0378d18f630daf58cc74f416556cb58baaa62ca2eaa9ac29f92f1ad0a75dc33d532d615319ebaab217a2eab589796b29d6550c6b4758ad9862acbb8bb8568a72ee66aca2fa5943357733c2eab78cf54c59429c6195697a920cf2d42d65aa7e54c56c5654302d45399ea199ab281792ee16aa999ea195b6b41520651566794ea1b320712d4bd5d419e56ccd14619ab086195d59d3b06385aca75945aa8697ad2167594ad8b09651656353f0c30548e91aec69812d5490cf0cb4fc594669815255d57cc9)))))
(br 106
(br 118
(br 158
(k 9 17 0x142f0aba6c432d4112a2daa48285412dacc878ab22ba14a2854105099678ae212a285850334bf1764a98516a19a50ad20afb9a2841325f8a13c4a0b323022be78b0a0ceab2624b68b696aaf856cbf18117ecd8cb3c4a0a92f287185797e15e6585794a2ba508285490a1574b716d0b6b6a6555d30a5a85744a9225d8718b7058d1b12356cc315b2dca106195f56cbf1bc2767182d422d232e42d4a50b92bc7899e21e4dcaf96e2462c65d4b894230a5c9860b5185234b92ec2d457848d5b22c0cf574574b898557c8b62c56c5758b2c65d97e2cb9e2b22842b25588907d2bc5b4ba9852945a8b91142d4564b90bb2fc30cc29422c8665832be2dab1975525b902ecb38b515f0592ceaea46678972e421e5c8b713725c2dcbb38c15f2ba879232e4c315f24665858c55cb585ac8711eb78862d658c9316f56c22d5f30c30caf8b727c4dc9d92f2be2ba4989d92e719420b60b211e4f9762b639856cb512e618cb0b595f09559c5915f17258c8f0498872e42bead986509165fb46163196504a10509862c62c6ae96f16d5c5412d40b2619415a4558bf8bd97f2c69da6e2ae5a4a092f16928218328250986b184ba6e5f81de618b697e2555b02fd5b23c5085fb160bf56d832fe26eb78504bf58cc7aba919362ba14909b282ae91eb19572be091ab663c5bd3712f2462fcae89558c8f2d6e084a8a51572d614a2b24ab1e12a295bb0acb0614aafa6e3c84dc793043c4996742bc25ccb0658f2264449561565face50cc7)
(k 9 16 0xaf15b2e53f1370b960c9796754c61c5a42ce659e29f93b0c99692fe62861d772e62a6b4b3a9bab22a64ed710c095b0bf58cf118723eac9730ce91f2fc30c56cbf0a5186c194233aacabea480b756d592be9f8ad84a8b954c2b65cb0a03cb06c29ad1850f1254c55653702ac952b2d6855ae2a183e8a11533069789f15e19a21ca10c32ac6799e56cbd8930a12f6618b99565fb3616a16766c9d142659e216e0bf2f6ce9af54d370675592b6c1b0ea482c6285490c19535259d3165cc2acb8a860188892546ed9d3aa525e559ca55057509d89d8950b4a765099a2d25fab62d6196af8648284c30cf2ac5da469d8da93f13b654c2ad2b382fd232ce5cd330b197e36a254cd0c3055abe50ae618157c284cd2d5490ab19a0ab284e316e2ec2d24a98e27616f6748f18aac8d486698b172af9950b90ab2d266aa614933577157564bf4dc33a186224956a54157417eb99690bf13e156614b38bf32d5f06bd670cd4fc3249f87893f294bf6642d46bcf10af97e9fb0aa985a8f11872fcb985cd3f54d7113f0bf57d2f0478c51672d58513616a2b2878f15c418a3245c95e2dc5d86196a1e24d8b29d833cf150c32c34a3c8b3ac65f8c950417eb484f8ab09f32d5f026d8b2d425d671c924541064969175504bf54c2fc87848a82325330c328215e2accd167324334b51695653b5741165f8b19962ac1965f826cbf09b23c4484e84e9562d4cb66cf10cb0bf16732cf13241362ac458b1abe5fb0e1c632c5fae617e3243065d4f1224372675750cb59c2d55d1e5415256d))
(br 122
(k 9 18 0x2beb894905f9222b645864a922925789d976b28a98665650a1aeab489932450c1712dd5b0b355d3d30a08b4fc9e85989950d650578b756d6d3c40cf17532c5f8a14853d2ae54d230639711329e96d2ae4fd5f5ac50cb0949055a9237ab0b0616f524c39734bc5c5910b72de12e2d6638af0cf2ec5585896ecc8ca855b32c3814accb0664cc3995322f685258778460cb785bae261dbd59c2f47559d3161232a633c8b0af18e33d6b09d32c2fcbb0c8abe5584497e2c94a3244e8d5942cc84497a5c59d59c0bd33c8b13a2d6638971530b399354cc72ac2acbb50c5c45eac21762ee60c97863aa6528458b31762ac950659564e84a96ea4aea2c60b2528c90c92241561675acbf07525cb10b1392489751125e8648c49872c65f9670a55d5490c19e2725715b42d2af848d7517eb182ed5f2c617e18e3782fd632be78862d5f2ce4b9622342fc4c94a18e50ae211630e5989d0cf2bc5b8c71762c626c57cbb0b15acbf1992845c5891645ac5d55f0bb0d63161ad6958c6d4ea9952eab08afb124a8176c3aca5b4b88c1b125d5494f541149123141584ad82825fac2a98648274bf54d495d4524524b397517aa084ecb309f2fc558cb3c415633422c3c97ea9957153505235b533)
(br 120
(br 182
(k 8 13 0xc197127e1a12fcc2b465c53d57cab9530cf50c2e26ba760c915f2dda352466cbb8a4b0658c68c68d4957c30e6b8578d096a2dd6756c2bea48bdaeeab95306b11e2b235da30793145642b2c18cf060a7a49b465984f84fb2a5fc9b0b30bface13e294d75640595647931427c9b61d3b30c1ae499850cf12619e3bcab09335d430cf1854f44f55b18557ca99162bc5a9ae2cc2cc4496e2ac22c4997e17e08727d5f11f2accb4fc122658489ae159274b32e261833c33c8b08b57c5a8c398d2ae57cc32cc2b212266b3231ab89ae2ce2c42beb88fa171564c33153b5ac32423ccf96216258d3d16359c27ab182fd831b454cb1acee08658b31365d4162b58499222ce5b97e5e89e9832ce16771575525410ad98635ca09430c31bd59c9d1360d6608b398d22cbf0cd0ab59ccb061ace334d70bf162ccaa619a71460cbb97ea489d8b98cdb26628a993b2d66b891ace37a66460995674c394356533)
(k 9 18 0x1770b71962ad6726e5ecb9a664bc5dc484c3abe54cc192f0bf1425285f926af890aee54c244284a560c57d2f15f2c667461cb3564c31872b25dc5655b4cd4905f8ef5ac3065fa929f85a92f149564b58aca662c6a9ae21594fca9ad20b756c2acbd86b916a185e8908fa654b51864dc60c21cc38cd5dc9795307106504d8ca478712941363c83896a1ae26c5ecb3156608fa30e56ca98c38c3b3aac8bbace4e8ad8a50c1ab6c394261a92022dd366454c45a9233a525672e252995505750c2a7e0b54fc33a59cbf1ae2d5530d74ec35c614a519aa4b0e2ce17aad8b98ab50c61462aa64bc6645ea76b5826cbd0ce98d294668ceab219224cc28f20d61a86908f1945ccc68e25285296a11e35cb3922d8a9232aab8674794ceb62a4aa609135c5f82458726c26c66a76ad9862ea352655671991222e259cba9992954303765fb065b96712f30616e5f967294245a952541594334604911656bc16e6bb062b619e13b2ccd715f25e5fab24c8ba87d19a0fa3357109198e33c3eb0217e32c910af97e16a67932d18b88ad861d8159c605631595c45656526458d5765417ec18164bf2dc2845949b48c2ea6596930a2d2508488c3a426146a5716844ecad8bab0e498484a113a244b757c57c2d461ca113a16330eaf9225ba9213a3066b8478cb0ad897132d197eb3868d6702c93212ed1a765bc264bdabe2f6c196607906b0f209e3e932598b192217e2cc6b85f8d7166c193a16335c59936c3ab23360de4ecaf8524b3565a355cc30e2ad22b6c086f4e4ab260414261891674654634912b66b8618d715959d5f15b62d851751812ca61cbaab62eaa195f48456cb28b4aaee085f83043eabe2be22cb1059ab24cb8ab8ad607d16330edeae216e16ea498f30e4885bd49634b4975009d58c89665750855c5955053d))
(br 113
(k 9 14 0x564ab09dab254c33d3d46415e55867a3225d6513d43c25c678bb156af82cea499e12e9d82d93b4fc9793708f19e19e19eb694a4bc56c6f13d2cd3b2b65b44f58b24c17a9f9490591492453d2dd5f13d2bd3b25e27650ca499e26e5a4ab13b27e26ea98c1a925b85bada2b6584b38b3a924f463d6d57d870591432764fca99575c416537153485952d41560de6bcc5b1e9e83e8912dc3354909f8de2dd67153050aa64ed8f0a99562cc9304ed3d2d415e57d3d1f42d45ec3e84d96a50aea2765996e1772ac2ad69166177336ce9532c646ab29b8ac8336578c796a3364999e2be55a7a87aba2b2292564b70bb97f524ab031255897336b6b1ea98584ab17756454cb74dc25e2dd775cc18f2b2316b395d05ab42b0956a9a1e99833caf04bb1e558236b8859d8f306ae8f2156588558af4bcb501f4ab2d44bc1f4ab13b25c438574b52442ac4392f2ed8f1742da9782ba3ca7a3e8b10b31624b85a9222c613758d3b2ee2eec18b19494bcaf24c0b99623e8ae9425781f4ab1424883b8245632be0ee3ca7a2e69785cc7d2c4b50b10912543e84a9664b96e09eb3225ea4aca13d28627aafb320f258d492ae292a9aea0ab16a25e57cbb5d4176cc9495946659559c12e3c8c59634f458ccaace30e25e4f4b39731e41e4b1595710b10979672d424497112a48644ce82d52f694795c56d29541)
(k 9 20 0x13754c1669189baa633c97ab250c2ca558cf5242b659d234f42bc9f88c88c9662fc2bc6ec8c9560ab464b309195e6496921e9dab255ca981665f859956156b3a323026746556730a56d234f41652ad7350d6b0cf30619a5649ea1e03cada5985a4b359c2ce609562b211a22ccd18f11ab395e30e5fcc1b3a59c5acb339a4684989f0c12ac674b913b2f619ab5966b4a7a16650a4618259cb08ab091ace0ea6695e648b4aa60b695664a7e524324ac98b16f16f564c5869caf56d2308b27a27a599594ec142ba8ac98e3341ac558a12fd534dd5d022ca55d454d8718556c59c574a1065aee5984697eb9815e1e44e956ac8a506148d17b30a3cab219a142b39612b6aea460acac2c296d0af5750f0b315d1e4b384d99a64a762929782cccd17530e15eb48bf8674955ac2755b56411e2755b5bc30e3c88d0af5a5670cc8599822e5690b58f224c59caf2355d48c56466c9d84e95960d670b915e30e47ab61a3304adad612a5ac5ad8355d1915d18313aab96f0564ab60d6743d3d30c04daea5f84d8c327c48ccb54c2321a748c6750f30eb0813a91b72b3b0a50cb982b6578b35d4a9a6eac8c195905f93e2a62b24e986ba8bda6e25eb9a920bdab218f5d5531e454c314b3ab26483c87d0870f2478b91492cc48ccb1492bd1930e25eb989d857ab28781ac6589b17b2ce13ec5a32a997eb6830d530970c92fc5b4b39660bf26c599829182f65ac6499a564b3a76579730ba8aca465f8af4dd5d4cc12648c192b390e2ca9796612a60c60cb995312a3e8654c92dab389b0bd24432ca52ac48c59ca525e5f850c9d855acebb84a8b08d489559c9eaba05f922ae8b15b52316f0872eeb39862c20b0aced4aba2e20b399648abab6ad65784bca993613d46c588fa236b68b694a2da59c3063e95630caf09b1422f42e23e88f2c41423e92a21e50c26ea994218623d672957531d41)))))
(br 118
(br 101
(k 9 15 0x9f167334c55642d4bf5b5530c54e454cc2a9223ea989f19ea495b153292acaea18627c67a7a13f18a614ba8c954c9c864831cc6aa6baa92b9818a614568b55b5534c416a13e62ada998b68c54e4f16440c915b5d5775257d051b0a116304bf19530abc833ca363c285630ac93e19a10a5f84faeaa98ac8428ba99aa99569f8c28558c32d53d0c516a5dca9a72b485f8c291a16a9e82d4c48c74f4ab1752c6618628c2a7a4f85faa61ab27e3169e96a17a574bf4e42d4b393d19a19a17d59cbf27a27a565850608a15e4ab2954957c0c564462cbf1c335eb3ada0294a36159104f98a66831e9996f5b467ace988ad98f0bf6bcb3aea2da2b6b3a7204bace32a5fada2ceba8678bf2ba9caae0a5664714baae22eaaf8af8adace2be50b0a58c6142857507b15e30a488c714226cb55753d48c5244fcb183c97e6456d27a2c65249e98d07927a0b1afab393d575310b719e30cc882947916b4fc4e84e9862ba5acaf0a558d6718b2ce9eada131574312ae87927ab69225a81365dd492e213a648bd16ade859dad0ad5745dd4902c81690e13a61ace153525792d416ac587248759cbc97ab683e9632f20bf524b195f3aab68a4a7a153156a4942102163525772e20f2cc84498e12e2ee5596d059724bd59ca55d541)
(br 103
(br 186
(k 8 13 0x14a0ad18e31ebb94a5585585fb5e0ab17ea996315335e5e94ab682e655aa658cad82257705faa67897d5ec59cc310e11266b3608f3355330223e17eb388f14e5296aa48c50ab0b18f237621c2a5633c42c652a822d54925416ab6864a9214aaf9591732f6a9a5e2923145b428cc55a411e5a8458cda365acbd94e2e61bc3d8a494e2b25e92a2b22f43343e8ac92ad68c3ae2629e216d2d4106528bb6bc64a8205b4c512a78aa61462554116d564ab50c31e8795f0510f25f8ad8c4a4617b43c5fabe5282a4d794aa08548bf3c4294ab15712f2822ed631893364bcaf96b07b63c2ad4159c55ca0b162e2505432d53d)
(br 194
(k 7 11 0x2be2a65ccad9632fc5ed590294c3973564c53c43c5910f12d42d56954d310ceab62f62f6d7abe1e24c4afac6068d69575315ac48c61d5f2c63121691659b56d8b0f119b5a4316b4b1e16aaf9b959d3d19b2ce11a66d5b15d58c27a5a861cb559d5f027ac595a358c543d3b)
(k 9 16 0x18a2d4b4a76ad8b48c386045c96a315230c557d3b59c5e42fd234c430e669730ab99a7155f312a48244c48bf2d5410254568c959d3b2862ae167524ab855d674e458c4e5671bd55d41295b51392821e22b24aa86d28bd89785dace5254317957c5253b14356c59c6d4b90b9292669315742c6b3860a92ab8ab9434e459ca4858d2f05f94ab3b5e2ce55a825a859c9d8c956459c9daae3225dc18678ab2ad85784bc8b0cd1ec5cca33c45a853956a198abe82aca91e227666821cad3245f89c93b276ab89dab654c4ed490bd32aac9e21e2af8a48a9a5e23eac8a4ace8785ed492be322a99561522bea496312f1e4645532fc30eb38c493958cd285e9a54bcc8a825284e4812a62f24c49d89d94e0b994e448b190623c5ca8666821c8b1531863c83d9412a671820487081244204a32b41e44589115e27250cb9141204b886195210ea48f215e5195ada856b2ab38204d6853b4aa09952a62ce54d5f17b0c361c57a9297858d5318707118645a822e658cbda922926097e5a8558a327217750d670cdace1165faae3362fc1925ea86ac85ea624bc1993c4b499a59c59d430c956422c8d840b3258d9125ea9830c30cf11e4574ab0a32d464859c796440de918204a53c4878af845aba5599a2be43d2f05e9e257c55ab29d98ab683355d0ad43c5485f9572b278857cc4a46564ad8aeade5acc48c4abe668346c597b3342e5635a4c0b4a2b45492a0b3a1eb68afae26445c523054ae2a0891b2a1995b4c08b6abe505a52942ceae83798f55c61d5f0cdb1e61cc08c7af631e2bebd9810b92ecc758c524ab95f17b5746c4ae95f2f6b89873221024c4b6ad24285acb398712358d5d0911675b55b10f55d950b6aae56c31e164aeadab18ab95d5ec63d6f042b16b58408b6aba316b4abe08f575890c7605a52d53d)))
(br 113
(k 8 12 0x2ee2ee5b8a48eb4bca9aea4392f26e9d92f13b4dc732a62ac87839abe1772be5584f5372dca9af65289b8a4a5e54c54ca49372dc146a989b2ee5585babe5a85e55b28246c1ec3c45aabe0a557cb3a8226e57c59d415dcb70b504da1e1d2af926a98b182ea4db365cd530bb43c12a2945b45296ab1967504694bc8bb2c6afa5e6381a45f4a491a5783f8a72ba26c11abe850aba57a6e11e2bcb50be90f0f15d55917558c565694bc316878b498ea9821cbb57c23c5d4a9a925a42545dd7556427654d37574214624a485e56d2eaa991e21d5f2accd)
(br 102
(br 186
(k 8 13 0x16e57ca19530b75242a6a495f2acf10ac9562a65b85babe9b81f4b713e6489195f17d2e6a4887aa61af54cab1592a697854cb496b2ac2f414929c7b13e64a5ea185dc55d231ec1065b887936a985647b2a6558538a99361ac14e3c95616a324bb27d3731c56ca992f13e77821d3d16e1574dc5ad3f1375ed3d2da5cc9fabe4f94914915626e99aee2f22da2acb39911929985e51f2664f83164589b2dc1ac9993e14a2844a9832ad3707907912a4f8c90f11425281e49f2d45ec4f956a4aa627e2a65ccb3a922c69ea5e5f83c4b4b0619548d5b2d616a0a558c8f15d2c65fabe0ab54c5084088f1772857b01a4a166cc385096a788ad9832cebe97352457cb1887850abeae96717b5242845aaa64a859d490c954d2f05b491b76325531495646ed571bb59cad9734ccc3)
(k 9 16 0x1863bd5b2ce9d84f8ab50c2ae61cb50c696aafa920cca6e199255a76742559514326e13e5f98aac8648bf2e21922ac8115929208f4ed5707954c30c6386194e2924f8a483c98654cbf149224f115919154cab0a49a52fc55abe15b1366195348ca50bf5cc4591b54cb485a55358c6355f2b61364cca4aae0e930c53a760c725eb98bb2d2a1827cbf0bf13eafa7e5a82766182c96e17e4fc9f3c427d5f0b18b1aae61a1e0ef56c11e6193317ea9a460c79029893b27e50caf95662ada0af1425a45dd374ec988b595f26e9f825417e9b942a9891969059cc348c950a715e9ba761921422fd694fd951312f22a617ec3a6e17e9f93b0538bf4fda513327617e9fada13754c30d3b27eca8116afa922923064c4c358c998af85faa69b95716d15f52457d674ec16954cbf09f57d3f6d4b515f18e5dc9f89f95608b1365f85e42fd375a41e4c72ad532760b54dc8783c97e5b85e56915b12316a0f2b4ada9d98662aba0b8abe2be29257d0f5b45c45c55f32215f5256d0b8abeb48b598330e342b6850ad22c6b8aba5ab6a0c30ceab287937246cc8b52d21832d21e250d7b564186acab617630d572d6186af92a0af18e2fd9b15618b57cb593e2be50857c316af93ed09692d4306878b5a46142af986ae833a62d232be4a85a9425a58969412aac9710ccae2918254c30b517e16a4a8428c32842d4c5b4a91aba3365b4ac9e213b574ad8aeade58d376553d))
(k 8 13 0x14614616d54cbf6544bc5b4a19462da5f85ba7e17eae98a0751645e55328625e28cc510612f50c890c51f450c9797218a18a505792925f85c8a48fa50aea03d89f2bcc509b2fc0ea5faea2dc2be9d826cb550409b5b4b5524c301e53916d54d232fa2ee9cab6564a994943c574ca8ae98a9b8c90b71ed5b13757458c56caf4e4a183d95b136a48c285b50f26c2e55d54c2be9e857d3d1e44a9392926196a04789892a618a995d131055262daac64d96aa0858c9e96b43c1f4186b19675b54104dac656d230b9282af8a49732b635e3922daa4979504c8936a9854c9f50c2a65b83d9535ec2e4bb4dd7531ce9)))))
(br 103
(br 120
(br 160
(k 9 16 0xcb14a578b29752ad670a515e978bf1530a5594ba88528c6d4488b29ea3525bd635c5a91224282dd9905bb16b28215635c4f50cb16e18b63d656553d0b899533e2d258ca9b5a428f55b45e5750ccafa634bc8b2ae25d4b694a09e916ba89eb162c6be8baae64a8b682c6b8a7a7a85c5632940b322c5f88f2957d052b562bccc8c5aae316c3aca35a1ea2ad7d32a4a87a8b889535a3e85c48b2957559cb102c56d02c5af46cb58ab5d4a5175254428b68851671714f56312aca9520a558c1967aace0f559c9892a08b196b382bc45ac614a54a62ba84581064596229c2ccaf14610652a8614a106a192214a245735942442fca508b17eb28408a55d454ca30918cb187595672ea58ada5e8b28b996517d5252f061d652bc2ca589161963d56307aafacaace2362fa4597e2be2d2162c38af0de9ab22c65ac6b38b58488b12d64597eb68316b19432f259cbd35a14a2042a640b5a28c5f8dc859057b5a4487d2c56d1632861b522c98ace11635caf8bf15321c32a45ac6b69521ea14ab3ae223614ad78c90a32ac3d452afaa4aea1952ceb185599517aba8bea924a8b18468c59eab88da96963c2d2695632be2c56d08d634156c598f30e29248aca2caba8c396f31a5d41642c47d5c4abb2a2e25956b4f4b5)
(br 158
(k 8 12 0x182e09710a18952b658858abe4582d6ab84a96550cb129c16629c3291a6184f98116b1ea0b3ab24ab2a12ac29620c3b2a3d44296b2c565264157654b10ca2d642952195564ab858cf50589eab88ac92a5d4485655ac2c456c811221662d65391a6199a17530eaf81ec61ab67aa46b689109157d636b455c66d6308b3d457cb896d61cba8ba2d230eaf8524af8409ead7ae26148d18719b35ab187257555d8f0b79226bc6ccaf95b16f244428afb722c5875942d2336b18c11675d5571650baad82eabe2be2a4909852e246ad61652445ad6d0c131e16b66cb2a36ab8b788799b55d63654b5)
(br 161
(k 8 13 0x4aaf6ba856c41aea27611ecdac619b5d51b16931a2a424c548ab5b56b2ca5a84bc8316718d2dab1b362fa1ae2cc628ab59433255aea2d216766cc88b15b4b9952b59162d64c88d863d9b0bdaeaac8ab044844982ccaca2a56b29c5cc0ba5a8419eacd84985ccb122cc50cdab23365cd6b045ae6a9aea1595d4ab1632b6d398f0c554cbb866d8f37eb58de2d60a766cb131e54c83052b3633620d532ad6d16b17a16723c3bc830ef3159b0910913157304294624c46cb994a2923365e9225a82c5992da16a4895618f1bc324ab17b2d6156cd94a0ab21448ae653820c6533a33ab98b99ea4cacabc89c8a51322b222c95163272538528cd2b6524b50254b15a4ad9493d422c314a716b5dc56cb50458b55f4e2853b1e2c6b5866dc5564b15b463c22c548b15acbb812a5e8dc98a2c48b156a98a484987a916a996a083564a75d587)
(k 9 17 0x5e8c3062ad617a61ab22ce2f4b506597a31452af215730a6282f5c55e4294314a96540e297e54b226145ad6711b182ca96ab68b982ca45b36b18ba8c115f2c6458baa360c959d7515f695db165634538a99656bc29c4892f12f6bd852fa5b5872d411b24cb50ab0a72da4584596d24459c2c656d2161415e389635941f438aea5a94a16a13e29c58cad95322c29cab294c105aaea2942956532429422d5b152beaf211614a4085292214a4689308d5f411635ca511a2d4c10b28a716611b2b623657d7b1bc8f2945a99a61a9217358c0b52457914a2f21ea2ad8708b18a52aca13259422cbd1653155959c2f6bc96755c1623158702d59558d575b41852956507a8c359456461b0a15e5dcc51651675b4b161c17e61b2a0c3aca295851875b4b5189048859ca51625ebae19616262a46b2866ca50a52f44c8c499b2a617ebb922c2af2ada720c355c61c64565564564618acad6c68c38ce8955645955765433a5ad650d7165314c305898a5f4ac8956555b1910a319a6296719305ea362c55715759cb50ab96218619146cccaae16ab185a88b56ccd1630c3182abaceca830d231675f5870c50ccaae2bec899a186166abaceb586b8588d761c2c46bad6059c2947d2cc38b0e5ecc33140fa19a4082c481294c310acaab2b68b6860aca0c399a30e6256759468c61d675f4b55253b))))
(k 9 17 0x9e8bb04f8b361c61d391e44ec2ecb5a7ab19752d413e5a80de6b47930a5a91a3145ead2057ad63d8bc98752428d3b32461c5b4cd6bcc58c169c8d304c4aba2f6ba8d496d61d3d1870d74f4b3ab60d1aea9eaae54c2c4ae93d4e42e2d18295a35b4b39794bc22c55c5e56d3343052f16d182b3a9214a2f22fa29c5299a11658c5d42bd675ec19abcab65aa922921392eabdaba654bcab20c1525570d29322c630ead9570b6b0e58d5f15763cb508d16aca80ba5ab3631658d8f17b11a2d463d653355d4f461c15aa4af25755343c2cac385842b24ab2a2aca70528bd5957950cae82dab3ab60d6b1eb096550cab95d2d4574294b510e2ba2ea5a99aa484eca708db1e166af8ad95f61c2c5652d4565950ad98e31e57cc119a18b63caf96aaea7a8c9c60b55d4488978b529414abe8b984599b62c2d53b5944a865aeab382762ce579927a8ba8a1845aae12ab18ba84aa7a31632c79146c78b197557c1bcb0aa612a28c58c2045284c8dec3a7a9d84884aac2b59ea5a9aea085848b1591670b35ad3d0c354c2d646cbd50417aa0afa5f8ac8ba8608cd5a45b5872fab583368d96b59431cab29c5942cabc94e19b5955d5244bc3d4bb10a176292be94a1652645d420cbb29567043aea167295952a54116b2ba162a08c14ecc90b394a14aad86196b564162b285894aa08a0860ab24a82ce60b0a5d5530ba96557464caba76336b382bacd98759d5b0a917b1875956716733459ad69e81bc59cc3294294c90c90599865299aa4a3217917e645bf16b0c36156716d33459c5a55b15b1652b6b38acac2b58595672c22c215ab395b3355d4ec17a315990c522c1533156717a17aad8a961d390b38ca9655accd165095654c103289d92a608235670ca9652356b3355d028dbb0910c16648d1755a567079030ca3334294c12359d56d3d0ba97a2a431c2a5673254148cef))
(br 113
(k 0 0 0x0)
(br 100
(br 116
(k 9 17 0x9d89d9534dc2e6d2a7e2ce5854108d342a48b995f2664ec57c9d8af4dd8103349f31c26ea9b2a0af1d6ca8ca9769d90a05189332a9baee0a32dd530af27c6198a2b225ea18538af986186aea7614a04c97b67467579295a51790b5334c382d5676f4c095d6d549052aae57430ccaac6a0afa27648c58d4119954c2bea48afa5e2be9f8498bb1de29d3b0538c34ec909536545dc918aca5e54c26ca994930d331712c665457d495040bb55d3b17350c58d4114157c4cc26cc30af0fe9d8a715f2ecbda92da94a0d71532fc53857d3b30c694e4a822664eca0b2a528eac3897186306a48a4ac656cab827d6b50c4bcaf8af4ec5ac13eafb3e25d3f0b72925049daba10a13607158c55143304504af2f4908a08bd0bd4ed5d026d872f63c88795f58c1c4af09b2be60a92da8ad8aea8221e4ec4e8d5a82a98a9a863061825cd530419d62ed5f15f0ad54cb993a27657a922a616eaf8b5ae62be54d5d4fdc510f282282ae8aea7650d952d44bc5ccb70eb17629c2b657986186af84faba9d85f85ba6627661aa6176a198ab682c55f15f2e64f816e21cbf09b35d3305e9714fc6396a27eaeaa60b52baad8a985baba16aaf9d6053a46ac95f16a574bb4dc2e6b5a8605faa62b61ec752dc21e1ecb717d5dcb515327d4909b0a513e0ee5a852af60a51531d49b61cbe84b89f5cd492be618b8858c2855330d492be17630d671f914a069ca554d497441d5610bd684c882a657c752f45295d35ae4ada2da1d4d68284b39865c4a51f420459cb0ae25759550575)
(br 117
(br 186
(k 8 14 0x9b9664483294226e6285954309f05590e9baa610e2ac5745896e2be4fa7e2eea48afa5e3e830ea489f54c1764fa8619a1362a65189f1265b8b104daba43a7e2d22a6b69494bcb505b8a48fe2fd772d616e2ac25cbf0ef17ec8877b0ea9814ac5aa62d4b985cd6b50c9f25e99856cb99532845984397e2e654c54c4397e9995f25e6185b8a994a0752957909b897a925285296a59824ca535c4bcb595350c63c294b32a42cdad1aeaf85b8b9abe5acbd05eaf2112a185f9aea98a9979524aeada14a5086b85185896a408a48f20be2dc8917d1491e4a51692846c43c8da7a82a4a995f2dc16ed88930b752462c5f21c27c2c49d64c10e24c5b96a16eb28a51e42a4a116d1af5252f1f541)
(k 9 16 0x18a2b24bcb5a8626ead95713305655b314c30c358456cb54ec332528588c3ac27aa821322ee1422fc599862be9794a50461cc192f2d54913b0a4b6a27662b0e1461c55a4cd2b29f8c105cd530c533ac1a7e2a63145cd3f4dc5849ba76505955744ec17ec396f27e54c2d6d298357c5db0e37ab79c92d27aa8213a322a98669211f59502c2559eabb855cac9669d92f0cc9eaa98bb941276242a984e94a2a6cc84f982caa66058a762dc6455317e4bd3327e6286289db0e2a60cd1412fc85146caa7eae85249d92f1f45982745184bd5f25d3b31432c59a82618b98a184ec9f1862eea199ac38a194927460826ccd02b99a306a995f27d3f13f0aea7e6690e27650ca093f196588599492a69796ab6854ccd2761794dc9793b26457c9d92f1f450d6b15f17e2ee5252f5044ec2954930c60c524a19735bc4bc2e6a1ad62ae60c50cb9adea0b322de166cc93b30c791732a609f17ea985998612656d7705999a2fd5f52497865c9f2fe0c530d6d15f56d3b0bb14615f2dea4a5e2c54161c0fa2cd371491495755f1865ac1f46baa630e9783bc4f92f2be598d74ec2645aa866085884f99a14656427c3e8a318326ccd5745cc2922c4b316d2f251b065ad411531460a35242fd5b60c61c9bab215f5252f26418326c5196e1792e66695f27c60c57cb59664386289b1669784d89f2c4b54fd65))
(k 8 12 0x24604f9661832bc9b176b2a760b2a761234ecb318e3e84f93b2ed6b14316d32a2d6a1aca18750cbc85ad435952f2ba0f64ed3f05e5654bd4929c5ac14a57a761755652f027c5098b26d7554d3309b1422ea1425d8b28b28fa2849b16502b9662849b2954904d9491492ccb095b2ceb28a14ecc314103357327c5043357328d5309f57c1362e65196a15f2d5492825b857cb316715b5a4a309f3353b13b1435d42d46195f18714a60c3e843d5313e5aaeaa4832c51ace2ce5fa8219a29227c54c4fa765a8b584baa6998a985bace2d65fa8214a5d452521087a765181e4a52fcc35b416a5b85b953294a526c5a88d30d490995ac2fcb3a8250c2e228c61b222920af28d5b60c2dc518c359c30d594ed653c4d7)))
(br 97
(br 116
(k 9 16 0x6b334a50b6ab666cad86b1765289d846c756845bdc55b42958d0d299a1a51e46b98d294c0afaa48b385b97d5255d022ca5614614aea76a996a05eada5a95d4e42ea23ccd0750bb2b65b8930d75acc28d28b1b1a5d41bd850b5b0a5256d0cd5c4a50608bab423a96b1326396a9e84a84b8bb29460c8d854d1b5bc5d93b05fadeb585dabe5a83e89532a13e58c46d5f16f2be27d750b68ea5d4be8f22d65796a05aabe8d85b55f5d49731d4109eae227aba85eada52416b4f4a49415d4c68ca2e256c5ed5f2d6afab6b88b3a9255c61d5319550461c9089f282b59590bd177525315d43345257517556d7d1d454c2d657cb54f42d5496145b42daafa762de9884f88150457c57d5b4e44ec0d60d64789b4ec53ada6683684d98309b0ae29d9b2eeba8ba81ad6d2be5a89d97527cd70afa365cc57d3b19d56c1d453af6be8af89b2b6c2a92528ad813eab86fc9f61cb184fabe9d8c39534cd6d2ea629e22da2f65fc2957d11aac83a8ac9752e2528b896a9e84f97d04fadacaaae06456d2c2baa66a981951895bcbeab654ca091e1714f4c2abe1364f96a17a4c49e8ad8adae22dea08b88b1a824d9311d5750a9a624e49531d23)
(k 9 18 0xc15740b6246439791e42c41bca91792951917e285751232ca59cb6887ac21a55b44a85fcb39e2628788b3ad6b2ab215b2ce91862942aea761991a5464b28b0860ada87a76336baaae4bc98859d5916b5d41a55ecb3ab21994ed5743c5acae84aab256d1907512223455cad94a254bf16b1952cabd9672de17b59461d950b4b4a4a8b89675d55b15b5843043048d17f2ea3caba91a7a2da2b65cda50c38f25e461db55f4166528c384789d8d652852891564f10ad9793c45fafab283c4812e62b622c2948115343c23d1908b285d70674792f252ab218361c1e55d5f5755244e44e4bf08707514a5f84e96e17e5cc9f54c0a12fd3d5ac524294a497e1722cd3d57c13eba96d1e20a15d4bf2622f2b497325e0b55f42fc5388f166b282fc538b329450aea052b4ac18998ab92a2d4548ea295830a156d752a68ca920a55946589509516512a23ca52fc2f2c38c39165a8694a52855f1490b318aac850ab618a29259aca2b65842cd6d464464ad9615a41ab27c6b11e56c56ca157d3b1652d6166ac95b1495d45ac2955708f56cbaa3208117eb296b1872d456d755a40672fca503594a5983064795b2fc950c3852aea5996a1962fd6557d3d3341755b4bd16b2d452a82758b29750b296729456c3aaeaa48b38ca8bfacaaca761711d41d4b5aca9e857d3917d13e2b6afa9211e13a4888b2d65f8b3887aa656c9d9460b19571bc1bc31d5f56da10c1ab62daaf96e1955c4c2ad69e96a0b726c59451a762da13e9dab22d216b2fd6d16d5bd311672be1532fc5b55f56d39314d7))
(k 5 8 0x1791612dec18bf5b54114154c9b0ba8b2a7614e4dd5d3bc142998b51333bd533345d4cb))))))))
(br 122
(br 170
(br 118
(br 156
(k 9 16 0x25c538af1560fe0d655ace2ee518bf0bbb5a2eec7859d7757c872041671c11e48f0ab224224a71b5c127a4bc4389d88b28c3db362acbd93b29c59c5d4a32242ce9d97b2fcb996d59c4bd791675ec29d7515328c4bcba8bf146bb9964099e2a45d459c4c8489162ea538892d42d416a2be4e90eb3857c224b521d7509993a1ab6345e5632ea5aa5e25e2acba9466585a8438ab1325dc5a9962a4bf2f40ab2fc9d1220c499e57d3d0cb15e26d2f17e5a8a931c04096a28ccf59c1e5750ba8cf2052f0b52fcc50c7066c47902102b399e5a8b717a0ab17525e5e93a27a167664790bd274a532c4bc5198a708558c3aa650432d7705595f32c5b84e9762bc5dc61ccc8112c4b3246c570f3234bb9560da15e4ea8251ace2ce30e9d8b39631b41676246d0bd93a9d85d8b393aaf8612342fed68b1ace2bd770a30a30cb89359c9d6342acc754c2741b4d691a5497e153153274ab15f21c57c18e5589316ea997e2a610e28c64c9d16d2a4ab5dd750a31d609d2fc8b09d17e65858cc397e5cc8303697e2a48d4bcd1)
(br 102
(k 9 15 0x10904697e14e2ac5089997ec69520bd58c13e508b761d6902ad231944f85d8188ca4682fc8d0aa54b320a93324682aca9274d1022db12365a4b53324489d92307b07b5a57710915f6648d0892d22dc664cb54c9784e81ecab20448c9105f9020ab204cb1524685f8f30ef1992fc664bb2d2919421025a86382bc8d32c2d4b72258912309d17b2843b25491a11a5a863922c48688916c431c8902dc5eb124489132d8d12411220450baa2e21712de98aa61129db321564dc9d844a122ee1a246b0e15366465d7117a5dca15a45a42fd870bb0c71f4cda6e212a1863d094cc9f16f4bc17a12f6644697e19e2fcb5204b4850c9995617a9b8b5244448b4822ccbad219eb1a6250c979330cc97e2ed09285891740f60f6bbaf627c13e6384fae23148f20423c791365a8678b722409f2a64bcbd1f427c810c7224c90bd0ab27cb88b89762e2679422462aca98bb923156332a9b9e27c66427d7105593e1de91b5a16e2ac6757154c7d03d8bb48c2fc77aa61767983d956cd817a5a9121a44e88119931a50b129b85ed2318d54c978798d9aa62a62059b03d9e65597b2e64f855aa6c782a5a14bc156108c7854a5e5e881625d50ab2a668832c2ac4f9e64bd8f05aa5e48d890d093e1025598954dad4cc1424f88105097a24644b322d657c3bc27cbf6fcc495218920417e4f83d98e5486789f1e5624895c42d52f4f42ac3ccbb8b724627ca91920da5a826cc91b12d48952575031c911b45089d85583597e1569d9422742ac91112cc8156b49425cc44ae203cb3246889524d5)
(k 9 16 0x26c508c50792fd753242a66256702b8a32a6558a9992ba8a996910e2dc9d97e4bcd12a46242c6c49960f26c4bd12489044a5e2c82f4a4912308bba92164ab18b0b29784b90e4bca7112799020ab16454d2f2dc438ab26c71141044b5a372be9535242ac43b0a3c99613d0f213d2ac978b7224cb31c5f86598a17b14e6384098a70835a89850946cd84489f0810d89025eb369e866c8b2d69783d8bb16b176898b88b88e2102d6b9214659cab5042045f83c88b1c4478635b131244a92055b0a3c93d08b14663444a926599eba96a0274ab09d504cb3540f2659761851331764c84c92e2e246855cc68da4e9aa5f82de35a57d7521c3d8ba95f2ac224b7504312d68c49e61896156b0af63ca9a663129e96a16a44c5184c97e6289e8bf05face6a98e13316a1752054132c06d234d52fcc90b383143159f1b4a34ec33ed882fcc8a764c9892ea5a859c6c4ab97e2e20af59dad30aba87051316b31632d671676b448b125a82e6705892ea5a85a97616a5194217e6aa8235a382059ca35f4716c4810be9026b4991415d53d33d09)))
(br 112
(k 9 15 0x1f58d27a35abe8bc941050b12614492f41f41fc2b8a709191e21c538920e22c86114118e35c7d12f204bd6c41331ae5e4816b47903e9566b42465ac5b87b88732432c6494a3eb1a30e27417b27c65a66b5afa03d84596e5a863956a19370c74bc998a3099a5e6597a14e0bd97a59d6b2d53d2a43441235d5ad0b51a6276648999964695216a16a4cc33e5a85aa66b583125b96a9d9ee31e5dc3dc99ad616b3dc32d330b721ca95d4bd03785b8a131d6b16b5840c76fcbd85a8d31965ed895aca94f5690658c561432c508a998acc8a91a20c70a52a4156518f734419e4596a3eb1a185282664790d32a4688598d312f1a2638a08812dc5d1991a25057506594a08d2ea529a21a244c97b2ac693a08d09111a688688a92d58d0ab16e2822465499628229cd316a1561332accb1a618e5a8b393335c81028cb50a32ad671ee0a30de55a5e6893ad68578c39463161ae9d8ab3dc898559333dccf8ba13359c5389d859c4921cd16b41965586f106284a30a72a6898156bc94e156688638cb50418ec7a66ba93a15332c54c8b14e5486385d55f21c5196a18e13316e1bc9d0cb294638a92ac31ca116a9797a2c632abd861dad1522f4b54f539)
(br 106
(br 132
(k 9 18 0x12e4ec4dcbd9330b316e9dac231e4ecb9855a86cc82765f9992ce68b121731695c4d690a141266578da17616e2ed9f12e16eb9a422242ec17e9d92e6889d97b31216b1eeb59562d69185fa761672d616eb997ec495f664591896b44dc9d848b122ce37ac3a822664ed9961427613b4cc9113b5ecab97e688156cc8df97eb59432ee2ee9ba424e82263dd992742ee5ac9d484ba8face832cab0ab3dc3dc9709f1991bf625231ad1916146259906315f2ee498c490e68a76189245372fc332558b397e0e2a1855a6e908598f70f734459c5ac5ad670d109f1a25d821cd12753b0d157d992fc0da48b5a11e1162e69997e33c2fcd309b2bc4ccb30972dd2123415699899a263dc0d65bcb999b2a6558b5a86908c78f712131d370688ab0d12dcf71669d8fac686482ad993129985b85f8da4883dd990bb3448d055848d992fd33274b88b8a82b6848c2cc9193e1365b9122ac5c4276cc971234136cf93e64846921274cd)
(k 9 16 0x448648ab05f9222242fca194245b321561565083588f1122ac0c22d2348918fac69424597a1e622415e648fab882ec1364897e3125984695e36822c4d8af48c26cbf08b2ac67422c3e87bad2c68b4b4a342ba85ac6f624a12f417e09f1562ec9115e9189d992c6a929999a13a1b41264897a19ebd831c5d4bdad25e85d4ef2e667c63b3217ac4863ae20ab63459cb30bd26406697e19a55b3217e5eb1a4581f4ab17ebba7613212218e31a48b625a431d752f53d5ac2bc5f84e98d5242fc5e89d0274a52fc5b84e88b2ad8d4ec32c50c8b2d61ee17e4ea761565ad7521c17e4ea5e688694c29992442d6cc8abb3a4e85e9575d417a1b59f18ede82cede96b67c58cc72eab68cc8cf93a1a1274bd4f5411891895ec2fc2fcab59c18d24c876259959cbd9692fc5b4bd93e5bd531890bf2f69d8624bf2ad9b07b956c78664b98b3afe5f8b9ade31c5bccb4bc2ac1165e97e31a2fc8518d166332634b997e6249d02cc8b06f2758d3345b4c75ad333c417e4e84685f93a2be9eb4218ac78978b29265e89e94a0a131c31a558b33bc11e22cab67c3bcd30b713e264116678c72842ac5789f16623c67cbf0bd15e2ce5d8b318d18710adf97e4c8b49912846b0274af32c244bf14a2cc2142cc57b1a19631ad08658b36449d264ef4f427c5d8d31eeb9ad60529e21229184b91a1221567889750c2ac578b74dd8d04895612631a91a9217631a558974dc9d0b712e12e9b97a688668559762bc066b1e5ccaf33e2e65f95615619927431cbd04597ec6b7e1562cd930bf3342fc639424fad61562ec01acbf244f7634c78cc98f15e5d91a0af3bc3799f1b95ccb08e5859cbf3bc2fd9f142c682ac5799612e5db1e4e827d9f31e25cbd0ab1422bc32c50b1e66a461562bc15e21c4fad6294cb16618e508664ef18d2d6b3865ade2d6b997e9785289f1ae0912f4ba8c596f2d6332ba93a5ec5acc399a5f863d7531d534cd21))
(br 121
(br 104
(k 9 15 0x3320b0b1e2f69c91a24c5857748434c67d41055946ccace141175750930cb4e44e4ab0ab5d52f0a3212156978979534845a4214548428a928c28c9d59c1929d8ab9662ec6494634d674242ac2ed3328616e69a4215627490a5e4682e8a55d59d0bb99b234a99650a30b54e45589c85da122726989c89d8919768494621211e6989caae5a91a09c90e468a5275670192a994a43aea0ab2946bc9916566454c9d167196116424cc84993a558a49392cc1565485594625cb70bb4dc8d1530b39762ee5b91a5ac2346d34d216344e4294b385d91a548848bb9535d4b50ab1752d49d04586fd99234c3a722662f666c99ace8482e82ad3354ca0aea15631e4248d274a305d0d096a5289d0b995629461cb18a52d5394bc1525585fcab2746984586857527225e4e4711744bc9d2d41654e5231690bb156ccb1e332b59a1235215b42462cc4ecb728c32c2dc8d08d48ca90b08a32344096a11f1090d6478c48fe468ca8cab121d41a6b091a5485ed5311a4083791f08d1fc9d17519963d2f2accd)
(k 9 20 0x4bcb50a305f4c7a129e85bd652a60f6bea426344f41fc5d5d428d8b27a5ac9d90227a2424e9324f828c8116f4f4b70369491025182de40b5a5c53d234b50408b688913a908908f22725ad3d2d4a50b8a7a27a908a3284079294b50a3234a935c19b2761535b5212043c84eca308127c27ca54f424233684a7a634992d41465a85a840a7a8492123427a849392425099e1671e4484be93213a13ab3821d75292624505670874e56d2044e4b482c6c8ada132be9734845258d234316b39952ca5bc2345959f32a2058f0b39654856b31217d58c2fa40aded68909695c53d16b314d317d0d30469a6848204b9aea5a90e16a0daba90928c16abea5e6482ac15654c5953b6645f5751f56b054879584408850a48815f44dcd69491757501ac8d0fe54b125a8204a196a4dc35c6789f2843bc578578bb0f654ca11462fa0f6b0952648ab424196468778c92ec1526b9370d705d5d4b527c16d5ac8d0f62d46495e0ba32498850b1255a6616e2a41025584095e2242ec4788115e508a19372a5090b70a991e558af0ab14226cbb14322d870b2a86bc83d81ec9b3242e8648812ac204448a9234b534ccd))
(br 103
(br 105
(k 8 13 0x1b4272909711392045a42ce40aea6246d16512235a36266d212e24c88485adc117eb38368ba98959c892053d0bb3165acb0a425a42da40a72b38b882aa42be8a489cb0ac698d23c5d8b58f611e558810a710645b364696a11a1026253d2842d4244849692422d48d08b1212d5432fa628cd848857a422ed870b3a42b58918b3ad61896349c9420a999b61d21121272c69324582ce2fd392454109308123c59c9e8b3a424c84584c9662045ac7b0e23364188908b0f65acb491e4884c8cd9535d49e85ad6916b6358918d15361d392825096a5e8284c68a996b16b2854322c08150cab05d4c48f6a19425a85a8bd1122d6234a10852053d09ead65382aca708d195214b5524cd)
(br 120
(k 9 16 0x519a22eabe82924e4a56342e8a4aea0ba9b11c57d6b4b51f44e45e466d3922c9d828c8105f8b3244448458b32145d07b8cd9162e82eaee6341ee2e88b21422d75294d108494627c528ce85190a369920528e22ce644857142c60f6459029c822c9db8a62457c9d8458a32cec7a721162eebaa922e96ab689c97519135a654c6932139654b59690815d4b88ba2723625c4995942ea408d8932bea7a2723dc20d7515b2bc66ca19164bc2ee1eec698928c4ca762765dc4ed8928cf715e31a458b18c69ee2b65788b18d0f71b5894e45dd2f2ead882e8a98a9af6ba845a760af2045a8c98faad8cb16a1f4379221222d53b1420de6348b4e42bcb18c691625ea18d6a764caf214606724c5793d17728d5b175059da154cbeb1a56c1bc1bca9a722a6988cfa8617e50d1f66c8b09916606f1ac408b39325185b8710a5142189634b39223781ad8d2648b0b314620c45835b1a06f59d892d53b61c34a05f88f3dd8728c3dc28d872d53b0b196a65865aea0b50b52646f1672c65cd390695d48b504484ba967090a86504b50c49ee4bcb39212eabb8bb95e1223921229e9321227258912f1b14f4b5050916ba8af6344bc23c49aea15e9e98eb597a16a0a15f4ca86a16a1a414e3e822d8717b5aca15d4bd06653b28408150ca4aea2125d4a11225a82855329262579031dc517a5088b19d2442f69893eb58ba0c527c508a701ec812d484b5a3360a3324284811092ac204b508122d3b05a9029784088b14ea4b2a10916a22c9f12f1694ecca94213b102849461222d42d4b591606b4ed092ac5d214cd)
(k 8 15 0x7928c8503e9562725f8c52442125d87b9a218a459872829c90928c8d121048c8d4e4d1264344315092942fa4694209114e5f85f8a303c97e5391a116246539426684887ba46282508cd0a119aba97a18d4ec2fc2c24694e10a17aba83da1229ca1334c90a311a0fa0a5244bf0bf161167424a3234d114215e2765f8bb0a1484bd022c9f2fc48845909284cd02bd6b334c90419874846b4908c59692d69eac20f65042f5535d44f48fa722ea1ec4ed3904785d5d4388991534e48b19b13d285691bc0710fa40a82167051acec795f4e56d2623161326259b2b60bab5a7a848d68489610a19ee389392f422c9c8c4a766885e932276c28295755258d2d4d7)))
(k 9 15 0x5dc9d851aa65f82349d1562ee57ace9c86fcc78c69321025a8af8488b559422d530871ee2fd7709d1ee0d690af268a7218f31a31eb49754f56b15700d6479020de4484495eba867c6b2fcb5504d316931a5846897516109d6345ecb589f142196a9aea9985856b34ccd0cd1220bb15e9c89d34431a909322c2634ba85fa725a864c26dbf1bd54cc69ad33e102ba8f74e57904e97e09b5d4b096aa08be8baa825ac23c378af66c26cad93b1615ac9f09b54d3335c26cc68b709f2f42f4eb021c9b2f4499a61792f4b581427597a9982dceb1f41f421d5325e689522d60fa9983c9490439525e8d72d57d0d107b97a99821d751f417e688b0ad64cc8d0a9ada1ee468518f72f4b3825cd74ecb513307d3445a828c8986897e5491a42ad21ad1c46b48507590a14668842a661ee5a8ba0a9aea15e29c5589f3dc978fac6844c4f88715f5d42a4f70b52ea32d2f1f57d0a909709d92e3ea824cc24cb50672645049d92f08712e24cb50ab2bc2e646c7108714aba85592f2a617e9d9022364c9466884c9131ee6997a7885d4872da1752d44f8c68fa0a35b46d35c35c54ca31ee17635cbf2345d42d54105bb3a33ab391a07b91aa19376342357d34d090b0a7634c0929d95227c6386b96e1de578779762ac0929d94e3ead60a94ec29cba8fa2157902358d14335d6117713e57c2926b8d32f2a982ba5e152286b8ad6ba82acd3214b50b32a60a754c234285772a69b9a611a27c0fe429662ed3b0baaa66ba1235a54c978468ba0ef2460c727c559535ac3bd2f2f41ec7582a4ef54dad03d952beaea27629263c9f2d64bc2ea5faa625e54dad21533334c9))))))
(br 158
(br 160
(k 9 15 0x16b16b2ae58c5f56f0c78da679a65c8d71da09958c0896945a46d34d6b163316ba8ed18e19e57cb59960bb284d72f5090698e11b40cf18e70b622fa306d6ac24a857dad624316ab82d6699876255f02c99e1ae7086958b2d669ac22c261cd795f31eb197a0d36c4c4ae22ce2ce2ace10af9232f4d305ad2363c58cb595f5c4d716118f3f2b18595b159cb595f0e49dab48b29c963cb8ac655c08b66daf59c58865ac25e99e161055902678654813ccd31611e62c6679ae19e196b19da17a2ace1066d6333c70abeea8b7835d9b33cc195706b9e618966ccf59d495d44c4b38b18be8b75bcd717d0b1baaba8afb123160bd62d8f0af9675856b35c58c5a46babed699e33e2fa18b6cdad5bc59c62d6309887b58d9b0584bd63cb3ad66795f34d092d463c0952923888485598f594ca902102b8b622e22e2b2932050cab5bd8f2da2be116d89692d463ac6b88b19575f45b45f49962c10ab8ad65885a842b32162a482a84096532a5aae21624aaea30e13b61d6918f3324c98b1635c4b681a6ab93204c5af58c992d57d091132ce831c810c72aee485a5630b4ac6c5b5eba97a67864d9f2865bcc58910b1ae21621564a96b5d4c7061cb69623aa674952eaaf857d751225e89d8588952e20955d4bd6d4c7ac6b4863d692d65d557354f1)
(br 175
(k 9 14 0x5e862cf91e2c685f4789a6678d70b29ae1362ca2b67c9a62ac5fa4212134ccf033a4897a679e2c38b8861c850559a65ad8d1872752135431a6b8f103c4cd242be831cf15c42e2668678c73c46d42c4638b33c4d55a43c46a9675d41ee6d5692ea55ad63e84789c9b12343d96b132b296b05db0eb09750f66b84d87b2c46585897533431ad18b682847b68cf70f735c20c3165e8832ec24cc5926358ab0b3154f1161272b6b0e1666bcb39650bb2d66baea2b62b61c12ce3dad662d890bb336366c5866d8b2ceb591a2c22d2c5aca6999e08f1ec498c497533c2766796634c122558b28b0b166989d9aec385899b0e097ac486e5675d56b384b50cf16931c54863aea18933c16958ccf4e462ccb0cf12f59d752d413e12a5c47cb6a695692da0cfb7eb493f0bf61c28454aface832c6381e49507926c3597e17e50ad26a82044a84f9525f85c85e9022a4ab16a06a93e1aa5592f2fc67942ba80812fc65b323382fc558b5142d79675d589334ed0c48ab10a19b27c979895d4bf0ab0b759ccb0bb0ca478bf1762f4931752942ec5b4c596a4f824420d7d58d652ec3d93227cb509f334d718905eb125d856c4196a6b94219a2da5a95614216d2ca4097d0be9025b5ad2d456c2ead191e1652d49309f32cbd0851321965e82047b156ba96278859cb92fa0bb2b62ea3d97a508ad99b2ce07b7056b049acac596a0cd336478a12acd333d09)
(k 9 19 0x848ed066450b1284ab62aeb185887c93e0ab93e669aa09f62cab9da1aa2ae7690e19e49ad62ac354ad96e1da355830429da2d63b45a99e08519a76ab609b3b4d50b535d3b0ab8ab85a8a1286cf8508b51ec6a88d19f3e47a4bd55da32e2b58498b50b917a2d56b56ccf30616a15e11a508ab2e2b58b59262d6539e6031284b1617a29c23cb5166b599eabb1e13f3e4c49631095943125aab660cc796e01951ed9b2caa183daae312ad96a0992e42b6df8ad95762460490aca5aad617a2d6234b287b0a156cb54242042049505a91a3c85a9426699e1210e12a4668c49652d5433062d65bd5b2dc19a0cf66cb09653125aa8621262c284cf0b55ad573cd7d34c0bd823c1bc5d68c3db3630e9dac65a84256509da12be8418d363c4242ca1ec5f4cb4259b31e5d4b555c66c5d466d8718718759d3b2d4bea920b51622ea30e4cb4633a1962d5674257d09916aca85f5091871876c4b54ed5b33c5a46d463d9b25e36a6a866cb496231d651566785c4469652d409f4844a97e6a8a906aae25885b84597e19b5d420d8733c6597aad821258cb30d32c65e8b1962084aca4c96a1672d41625a97aba99e23617a05d1325ea126793eabad67880853b53b33419ab085a8d355c63869ac679856cb71564ece10ba9da6aa6e0ed1aabd833ccd0af19ec382c45d56533c7096a2ea76ac619a0cb33c08f2accf34c624c09c22ea7696a2ca78ace0b133c6b8c08908d35f46946baca5e8c49653545fc4f8e11960af2f4d30950c5afa2cec496506f2ca2c4b09aec399e5a812a12ab38a133c2c25785799e6b96aca85e8cd2ea1812ea6a8bb16f2ea658c388b33c1de5d5671a3132cf98734d2103bc7d68c34d710d32856916f1c218962ccf2d41525a97135d6b0cb0bb0a31425a4af05097628ccf01ad6926c4f81aab4b325085094659cbf3342ce5f8bb2a42fc59ccf2d4ed56d23)))
(br 182
(br 160
(br 156
(k 7 9 0xbba466889d6149197a5b85a9a67c8ba93b33d8f1c524663c5e972b0833d8f59c59cbf48c32ced0c59da19e65a5e11333c97b1e33c7696a2e4f92462dc769a217e48c66ccf2f5690cf16e63ac61ad714b38ab33c32cbd0bb0ab32c5e97e31c0c72fc9d344ed0cb0689ee316b399e0d359cf963d5f)
(k 9 16 0xd0858c7b922c487bb3a5e832c9197a3542f4558b7234d119217a354b106d17a5682f417ab09ae7b8b0b0e4fc62c33d8917a69862d8f2be2265845f8d68bd2c4cf58c1b47c95a06d1c41926995a2c5c52d43446a8b1069b0a344b096a35ab190a11211a588b197a1d64ecc18c2b16b08c4b8a16333c6495a189524624648bd03c98e6a82f5890b13556954c19e638c4ad2b1822cbf06d34c2d66a98e32cad3c46b4688b115a0ba5a4b096a2e2614d52142666a93ade827459460d5f0cfabeb596335433e58cd52c418eb195f2f40a511a6a89d1922f55f674f10648e231e316b195f5a4b56940a531cb4863856ad25e8568bd19e0bd684c967c524204bd3acf1065b5e1c9754b49532920bb1e4458b495611e2b5c959c1e4ab27e2a65188917ab38c2b16658102b3b5a2f2a4992768524c903d99e2ac29cc92041563c8893e4324388892f41125e8e29f2b49a60f628635a599d517a2dcc93ac724102e49920710ba649e20ba2f5690bd2bcd102c63d9629189f09f17a6482c49d1027985f9492dcd72d5750afb3e10ab4891840aea5e8af95a2c212621cb39925a85e8b918e244224b515a5b8b39e61892ea234b104f96a28c4d88d3242fc2fcc91625e9ae17a2a62a6b4b1612e146a9ace1696247557558ced1930d2abec58afae659c5d42e2cfac2b58b396f16216f624bd1692b42e417ac585e98b156edad20ed2045e840962325d55d5530bd1893aa336b38b0ad2167755752d4624b49622d2568c758ccf05d06d05d2e41b591754de859caf8da569a507906d2ce5caea11f244c585cace428af8de9a55849d0638ba274b10b913a0c754c63c64ad23696370448c75426d6915a09b75426d231b41d5a12464d84d8b235c658bf694910ab0ba09b2ac57cb197e4886127434a4882ac6d174589721a117458912372112369a15d4bd1a51a567d7135509))
(br 164
(k 8 16 0x32cb50d105a967344cf1630cb33c689ae918156c38cd15a6785d9872dcd31231a20a748ccd1232ce768449aa3259909195f485a51a51a107c96af096716a16a6b8d11955848d48c2cc6b923324122468c93542ca5aabe16a312918c93b4cd6340c485d162919ae0b358406d6b4c1ac26b9921962ce649da2c22c2649a65a8d560450c768a99ae26619a35cc90d329c59c649da0cb59c5d8bf0f92ce698c90c935c1673b553153654cf2d5235d459c336528689aaa993b2be2dc3125a855d892ea355af0ba857b12234b50b5294588d559c1662c4d513b2d4d70c494a16a58af218d16a276b3b125d4668d52dd2317511a3462b4b502b4b55d59530e38a5d5791832a6998a73240b5234204cd33c334ad5f4f1)
(br 161
(k 8 13 0x7693307b96ab58c78768ca96aa98c7ad6ba81ae548af17646897146848bd8eb3362ac1de849790d6aea768d154c3dd3b5a45dc3356b0daaeeb4b0e1612d419f584cd30254afa1564245d8559a2669213cc2de438b796ea985d85b9eeb587b85a99a6785accd0499e62dcc096b0c495a55c0e2b5b02234cf2d57d0ab17d3cc6785dcb599b33c5b8be8cd3ccb561c242c599b37e1262b662cb708719a3dcc954c0be9263259b37e0ad655532d4cf0ab2361262d58b1a266d775a4d308b1a2212212a98d12ac3453b05a4c7aa68487bad661cb70ab05189b16e1de55a12344b9aa60eb2dc638af0499de55ad64ecc902ad8d23c1664884098a30e314a5047b3658af20933dda31bc3dc4ecbeaf24182ea47b36b58174628b291ecd9161165597317d1892d6b1b0e5a828c418b38518b55d4b1916cd8b18a361c5ad730a32acd133cf1)
(br 159
(k 8 12 0xf30cd21219ab599205ad8d34cba99a14684aa609f5ac19266aa64bcbf0669e605d9e6b085892f2eab58605092ea19635d8d54cc92d43b42a4c90b534c354344b09922d53b1e60769520b72a57332432427ced16e6682b4c90cd3b4b5056af22ea3ccb50c599a649a6a98b993b1731d615a46cd354d8f5a40913556b27616a1d6c88689aa0cb3dc324cd17e192588b75a5533c40932745b8b32d25ac932fc4d96e2dcbf0bf5acd767cb389f17e658e296b2ed093542d25486586596e0cd27c2c49735c5a4bb4242a4eb3243344e45486593a19627ccd09d09d5d4549393acbf3b45d44bc4384f99a7682ccc905998b3249f04d992314b73ac5843d97516e6b8f92d42dc6487b92619224cd134d5f)
(k 9 14 0x16b2fc6b85f96719a354569920930cd09f2a4ed2fc31d8f05f9790bf314b39de19a56992b4833439a669da324bf04599a2acd509f0cd1da778c909f2ea6a8274ed1aa5f9961366bcd748c2fc63c66cd32be678c59e61961965f85d9ae3362fcd305d8bd6646459b33c6457b16506599e2fc5db360cf32d8959d230d305fabe7685f8528a315e6b8578b297e13622dbf2fc5a4ef34c33e32edf9a72fcd717916717e688424bf1ad2d4d757cbd02d5751772beb38bb95e6585e846824d771acbc9a25f85f98a76a460b90af2d416a2b567424bc8c496a9085a9b92d50959cd68b3af2b282fcb5655232ee15a2fc6b4b50933c4167167484c89265a9a6af99eada720c9634156c68cf3b4334335a10d72d41e4548b53b42b42b4a90cd3bcc95a417e1ee2fc5a56733cd11630c9634b4af217e999e23320cf665230be8ad664b1ad219e31e66cbb9da5f8cd48c5a8769bf24663c33cb5332b48cc9921aa78b221a231e6b8c7a726b8d508d19a2c4cf6643358d0bf05fa46688d71aa1da67ad20bd35c6796a3326485f8cf3c56755c57c5f811acc97e1a26b95f0c3946678af96a9c8c4891859cbf664325876fc34461cbf16aaf83324597e77ad20b597e6a8af96e17d1895a48b33cf156d3b)))))
(br 178
(br 102
(k 9 15 0x1a204793134cf90c784f96a9b9e6123634788c89ad5a45699e3540ad635310b5a6214e61d9d1aab49992ea64878a5ea981e25a5bd56c27cc928c5acb76755b2f2cc83c5892be1d63bc28ccf56c4903cd9530ec4a6e2b65685f85b9875ac425673540d548d095853b0d31e6146648b48a99922495f09b8b59a630e64b1a2e632ac696b6956105a8a72be4dc5f8f12dc54c5a4b08539615c5870b097a29d7915b5acc95d40a734cc92b43c467c788bf424b49aa9f8b98b997a09f5cc56b322d25583546b92a1465b8bb0bb2ac5d4156cf97335427cef5a5090b9aea0bb5d44fd693acb505a96e16e7984599e12216e459562ea122c6ad619e54c5dc2b58b2dc0915dcb798b2dcab0678b7254578ad067b3e5bcab5ad6934c2c466cb99aa3363165b82544496eb985acd32ad0907059b2e6b596a0a3156408910b5325791a278833cf11692c6634665751e20b559cd30f15ed6b5f40ab2dc469e619235a634ba9e65aa6ea1824661c6999e19e5b82e8368a361cbc96107d2b4c929c34c788698f15d41e2c387c8b15d5230c3ac22b4c90890f3234588c963434a48478b0ebe96a055a6e48cf334549)
(br 86
(k 8 15 0x708790a19491753ccc913f2ea2260de7bb62d6ad229c953240da498810798a1956b492a7088f9435a495292204b70a192a12a50cb89922a650ce1604d304a9a62dc638cb4e45a4af8baa821715d41262557550c2ee5595b5242faa1b0269854cc595b34c91a7267854ca18a1b5a6494907b96712aa982d2b592aa193707092a9c94934d8d2d41a6a08678da19e28250ca48b49c21c2c084a9e66996a30e0cf1c2c29491f25ab1a48834ccf16a4dc17d33cd352417e52587355210a49661de578b715b26e50428612ac6ad637aa09aa0da18d12625c6d2642548f94e55cc934c2d615b5aca991626e4fc6f541264d516a5f8484d53140558de6a86996ea08b531c4fcbc835575504538b532cf1)
(br 94
(k 9 18 0x9711a34cc68a0ad22d25e467444d79286585416942ac294bf26e0a361cbc94148c6d0b5a861621ee488ba0b10d715670b061ae7b86b9436b460c7b9ad34454c5585ad433dc56cbf34c711a92f217d50c6113715f61cbca7e2fa6b54116716b63cd6a822ce6b57d50c91891aae56c5053f15b57db10c5a6e56c36ab5a862d6988da9ad50427ee69ad5e5695d417957d5b2c230e98957067cb4ad669a862a69bb020bf35c254cf0c73845e457cc3840a822b69188dad2d69a62e616754c67b0e27e61d5f16748d8d4e4b5025c931662bc518ab05d0951022f2a0aea0ce4c84aa7e7599209b30e4c854cab3442be5592350455c6398d0c75d56b34c4c49c85a9312cea09962a656c9d8a186354322c22d3f5ac2cc578a195632cd11b1143694675690c76f4baa826a8b58d6af20b532c08b2fcb3bae2ce91ab69c95718d2ae2ce22c5e4b156d3b1751a60b38de4788366c3157319b09108f6348b0bc9065a8b4ae6b5828c45ae608f22c51b3619b22c83345431570c98b3afaa18deb2e2ce8f93117d5ccc2b6219955cb4b3a31e5ccc296735459c9198f4e428632cc5b5ebaa82679e21530adace699574e42ae698b5ac20b534d675049d8c50ab0b731e59d6b1ae16906f2d4950ab2e44189b07b09526cd750427c5ba7e1a6584baaa64ecc90ef2be2825f8d727e6585592f24657c4fd5b2ae19634d531570a317eada720b317e78a76688625670baa62132c28ba8de932b38cf8b5ade55cbaac2a08a98918f12beb38918bf55c54d7303152317e78ab69c833a2f6de98d3c5672c29d99e2b617334d430a19e2a985b96b276286a9ad217e5a53f19d0b731e31eb5a8628655d8b19d34ab08b4b0a0da5d573504d54240eb54cd118734c15b3c4cf1ae04899e19e19ead932788d709934a699695e42345e49195f3c4b48234b4a4612333cf156cd106b57933c57c919ae1232cead97934cb54e521)
(k 9 15 0xb72545ccc735450cd73240bb2864a93b324d11370ca5a470a720d152416e54cd14dd21109192be832d750951092049093b187524d7064aea14926e2c4f31b1173424b4992688b999e0b9ac2648b0a864eca493935d8d0d689db1ab48a08af9a2525752727096a3e8648599aa17b54ca19416f43141a65c99e3840daa096136236a4634c789a29c89c8a181b4bd92a9c8354f14fcd11915c5a5067a820aa688154d11a537a6482bc55354f16646b4246368f33447082d67ba8233c6881567ba826a9e2b48286b39a62d20d35a54314355c28d3f276648b495b2ae67817eb3a76276ad864a7e16ea19a21415844fd5b1692821ae788cf9a615e3c57b50c34d573550905398a2e61e2ad879aae689371aa908cc8de8674d8992d284c9627884a98506154133cf12925a835e67a9290afa1aa1233cc166689aa34c58a921a25a834c61ccf2542ce3069b9e62ae919a212330a6894a19e2dcb906996a70a725ac5849c82d458aa66b82d5572726789c9a613b584a99aa05d9a235d7307b9aa16e2d6325675ccd350d09050c9935c2d49d8c4a9250ccf0b5a86524d316b32c1a9244ab93b59c3dcb5a862cea484c851a76649a2143049524cf2c42ac2cd490255092d6a1937091524b709796b50caf354f16348d))))
(br 190
(br 164
(k 8 13 0x2c455a6670a460558fa999921432ce649da34d2f324f31da286678584c915733ce107989f19eab9ae246ad8bb8f314133c3ccd70d70ad9ae70a46b382b63d9c22826483c8bb8613849d15b33cd30b395b35c33ced1610cf48ce11572ce5845857725e6484c85f8cf68c2dc918ad61cd30b3b0eafb025a83cc3bd2f0ed624a90a92b42fc2fc55a462a4538ad66426635c5a83c8a93b523097977584ab9673326482ce56c811925a95734d753342466686699633c15a56c6699e69a422ea57c2d40d7ace57cab91a5ab120b559c1ed5b5d4cf0d32b4f1)
(k 9 18 0x32a19a9d89d8c793b62c0cf4245ab36625670b3a76b08b3af2b489d8b39092eab4a6626e0eb0b535c2b4cf06497633cef0cf2cec4a76b4ab607896b2d466cbb9a6ba82765acc91567089d9ae1631ee1ad17a67aea2ae5c4ad324b516b17716712621c2b48d2ecad8ab08d22d9b33c68d6b2d4d301e6234ad2d45ac0e26796a5e9a635d211631a61e6bb87989f5ac1927799f4ec028cb51ec588a15d4c90b58c496a698ba1a65699e2accd13b0c4ac633656d7515b61c5dcadad6142bc99e78ad21c22d65d49786b879b5a1d63dc385755dc9796a1336b4bb8d688f8ef5dd6925e669920a913ab58cd046a423123167c8c58d59f279b1e24234659c604cf3e56b0255ad1562d24699e59cc784695ebb96a07c96b33cbb97a0b93cc3bd6b05ad7711a624b533d21264d3585430708ad18b189316276d7ace5e4cf0d8acec782f4698cf18f58d672f2ab83464ecc599e31ce11961c25e8d688d13b12359c4ed832f467d8b1855acd70c58c5b3e468cfad669ac21b12f47c97118f5a44bcb986ad4363c63c045bbe6798f2ed9b59c33c5c5a72d24bc2dd8f62c63c2c4798d799e5ad6755db51d50cf2e2abb221f2384384bd0d331c648c599e32c316d689d09199e5e9ae2e22f4eb585752d43242ea2b567040ace1e4cb05399e6486482b56733c2fc678a12f4d32d433c69ad20bf59c698cf31c2c4246b397a2d22e65a99e6b85e85a9671632ce47c990679670bd2fcb5234d304699e3244e85f9832e659cbd35d61008759ccf2d462c659460a333cbf18e76859cb88bd2d459c679626b8b08cf0bd2d4648f334d574241a6276ab9922ea0b504596a62db12d255d4308b18eb9ac61921965e85191a0e262417ab19322acb559ccf3c541))
(br 118
(k 9 16 0x2a6b18d10bf0cc8bd32c62ab62a615b54cb533d230bb16e1432dd7719b306ab9530adb0615229c2dcb519e32c6bcab17ea9ae608f2ce2fc1eca997932cb50b53242d42d454b721532ce648559522ce33cb56bccd48d490d5312316156658559de2dc2acbf2a42fceb19d1d61956757b19d5cc27cc78ef62ccd4dc6bc31cb3a665a82fcd10cb0cb2fd674e416e75847c9f16e5f8cb4fd530970cd1922d56b2721521e4649331332841265f8cf2d55305f8cf54d2304f866a465f85f96e30ac1a6ead82ac63aa616e15e798bb95303daa66699e0cd2f56b325435a413907ca72cc9831392f4bf1831391965e96aad957059cb497e13a55a723245e4b396aa98668629d62ae5d82a6b48cd1aace86698a63a6eaf815350c9b0de8d6b6a102c48438b764cc895f15f615670a482adad59c795e4cb04a8f25ac31cc938454c196b4af215366c1065d9532d655db550c5a4645571ad2f2b19852beb9865858c21d732ec65b5e35a89863c7b07b5acf9153615671af051ace65859c792c65da9208b2545cc30ab4aa612aaf8f25599e5a832c6d4d9956b384a84e9a218e3165a99e32c14613a658c759cbf54c336176b399e19e5f85a996b1a7218b2e65a8a31670b52d2b19762e6558c58528af0812d4204a359c28c5a97a0b557d8532c2d6b385e85b94a6598e1761722257116766416731d5f614d542541)
(br 102
(k 8 13 0x17ec599330e655233220bd4dcb50a93242ce354bf0c7b161a65e82fd3331e6aa6e02a4bf4cc539de2b4b9992b48b084dcf32be5a835a4bca996a07b57ca9952b09920b754c6a829d5332454c649e60d156d5f5a40ceb3613ea99922b67c8d55a427d5f5ad3f09ba461922fc316799530d348d375a43cd3155c0f719ea98d30ab0f654c6a854cb53258f584b5816ab095363c35a63d612a664a6e15733cf10d50b533c2d462cd30b52acb71772a62a64f8bb8ab2a66799208b2f4a99992844a99e2a62a6679a619e5586785e93e19e3dd533256b5a5430cf08b3c42a6b9853bba2e654d9532419ea9816a79b121a6a9869b0630632aa9992b996e0b532a4ccc94dc15667835cc91521127c8ad9532ce1f215e649a6d696a1e62a664a66918b98d28891dd1e52335549)
(br 94
(k 9 14 0x2e6a193758c6944dcb50a1b1e1095dd3709ba122f261cb554cc905a8c954d230a98648ad8499b368dad4fcb557d611231231921de10962c62cb534c424c71d69b832c3acc91ae9986989b9c2c396b2a5530b711f1dea98a99920d31a1192cd96a15b2d45dd7b0932a6459e2678788b507b97b08b2d4639e2678ab02d4cf66cd35ad4307c96a15b3c45aad60c195b6b4cd8699f25a8e6ad6af8788708d11613246596a19216a6985a9e2b5aa69fad216a4bcc185dccf0e11a61a6bba461e21cd6b4bd9610509a67c96a4255f56c34c2d47899ea189b899a461a670b1a678d761c615bf1614ccbc85e4d32be1a65e46ba46e696a2f22f26b8c388b34c634e6a124cca10d71c234c5e4d10b51521162d4d361c48c5fa66b4859c336c38bc90959c6357322c4244249096922d5b33cf154d390638cf099aa6156cf89999f59c9d2c633e1b55f4e42c6679531632a69189186588b54c59d5f6b4192c5ac20811922e85b95f44c0bf184a13e457cab0694811242c86112319238ac2698bc8bc8aa758246388a122c59cc29795ac35cc5b5a18e092164d32ace12d42ecb08449a52249186125c25c5d8c72ce589aa3165acc908b15f2ecb599e11235ccb0a33bc184438638d219e31c810919422046d08f156284b5055ad21025a9572542ac8934d0906aaa63162d2b199e2c6658eb17928654d6b1691962f25a4d6aa66756709f19e1a632d2355c4dc3257916b59d5f3c541)
(k 9 15 0x2922a4d71967082c2588e12d4d10525232d4cf13727e1732a5530a1957077b2a2e6d6aa654ad2053aa62c2afa7e1d69b8b08d69951735a5531695c54313755cb51772a60a954d730b52a691a926486489184a992b48a13542a62a6c9967262648648a99520e25aa921493242a6524cf344a5162153524d53c42c42a62d4b72d62a6525232be70834c2924fc9c9a65a8d1654f904e523384a50c514e4cc35c48ce12943847c9a218a26e708699423c5956742d418e3166996a708a98a99e6688708a98b09533ccd35cc153384384b54e40f92ce698ad9ae5aa929180ad98e35d392d4e157c78b5a1a22c24cce10c19633cc4f834c8b19670854ce12be3e43cc1c43c9c25a9560f91125a8cf9c25b81027992335c124d12c5ad50452455d411494ccd52742ec9c829d3903da720f654c812d420412a5596b2d5410cf2be4fcad9571791412eeb3a922867b8952d4a48b3a8226c53aa66481eca09020f62822865a92a12aa99921a4b71372822824fd630cf55c5a4a9864a825ad4304a992a49e6698558a09e62dc524cf32c32c0cb1f432d33324509520a72d6549a61a6a086293a0a19535a42ac798b999ea499231455ca49530a995231aa4b2a0a999e2044515329257cad8f6d69a629202559b5a4d36b5412d4e113728615f0895c4c2a8228234d530af15650469a868489d15b27e50454ca0a8678949354ad)))))))))
(br 158
(br 118
(br 106
(br 120
(k 8 15 0x9707b0c111b5a4489162d4cf28415e022b3267949334a12ac5b845861567244564c28abaeadeaf6aa8acad237ac29751645d54907d17b1635a4cd5c4a1167292171334a12d4c30c315b5245247b156638668ad16e31c95058d2f2be13e5689b89708f57ca196e31e5598e060af61122b4c70a12d54905549105b12222ca1664c28c296a2c823c4fa6e57c5bd635c4c3063ac62469b95e4d8ab826c2d5752ce448618af10e568855b410a5784b92a0b22eaa4895284690b389912a428165bd19f214a156411626c850a4847ae21acaa93644856c2d85a91661830d6310e3584395629221c4ecafae24d9421564a99a5f85a819a5b4b1abe448990bd969664a15c40a121c55ace2bec5859c89142b88488b515f2b250b0a554450578fa2d4614a128248c58d5f524cb)
(br 102
(k 9 16 0x3ca4611a2ad6908d046ad24d8b194a0f24497e26e1633045c8891421d560d595a4186ba8e69d22d2e296d57d712ea57cc393f17563c57db51232eab1ad2654675590a1ac661c63d7564423450b124a8ab8508b548d4915b2da14a19106b1e4a513e254bf0ab97e58c8d0bf1962ea619421220f263956af8c496309f57c1ac618c58e2ab6186b190e5f8639592ad690bf0ac91a57856cbf27c07b31d692ea4a83d91215930ca105098b10eaf9672ad0f66430e7a4c7ad22ea0a1624b4912b884f823d6748c5b8ab2be0a548c5f85f96e13e2fca109193b31eb38378c757cab16c59caf8afaea17eb789d956438578c70b743c5f830ca12356366555163057ac68795f1570c32ae6253719f332386c4a462c64dcc395f5ec34242861b468794231617e27c63b062fe5d58f31210e5d42856357c32ab198f61c2ea4f8af2c6186508c743c63cca8919756244ed714dcb509b0ab13731e3c92a0f22acb90bd848b1661d9d18f0bf305b17547144fc24418dc561d9d042b8a65dbd1c131e32d99312508bd8b395727ec196b09d96b2bec590e2be9bb6ab484f8e09993422347909b30426c5589f2445acaf8624c30af3cd232f613e658624e08ca58c9b284654654a12d419e508ab97e2d4658284c309f2465f8b726c890b5079254c75555d)
(k 9 17 0x2dd410b3ad226e4fc57cd389f5049706043cb462158743c1e6b384f8b226c8d2ec26c63aaa2820f22341e4358c591ed386f48c5a456cc71675050f06f554af06590a26c59caa91b31c9f956035b4e678919a730c658a09e650818eb1b0217257c57d6d0b6abe28563302524aab0a2c66057115f1b11c92842841c41dca111426c591e4a53022d207948c9b2c60b258d5f2e42be4d81e4b9154ca981074abe1af58d412b61d211250aaa604a55c42c63c8e48b196d1e54114114159c890bd9d29b8c48aba8250a92ba86841bc428c76d4684d4969614790719363884d8c72242d2b6b165ec4db6ac19870e928228585684285890a11a17542b45aca1615a919b18e1a76152360413748caf2361364dc48d9b58c39e31caf43c27658dcf61d9527e4884489905d5496d47909bb2a3aad09225a459ccd86585695e9198703595e5fc9b2d2c08aa1863a43a4f30235b175466d851645a448cf359c11626c30c7769c9f85a585164a12e430a112c48c4b2a50aaaae96a2ea1575d4af83798515f5c50f28426e2c6c0a9215b4dcafae25a8b19810f356436ab19590b52ce17260421559285850bf31c310abb7a13e15f25c8b14326c68d632e4f95a45d5550798ab871922af833c619229194215e0f311e5ca6e2fc63ad211e11e718af97e31250815c478e326cb39725a812326c44b2a4884d8bf31d55574c1)))
(br 102
(br 186
(k 9 16 0xc3292186ad8654254b52f6ad829430c3d96acd8b5b72b3a463421422257115d12a2842559962456c664b8b363364bd8b1715ac875545accc95764418966c5ec21d9548d5b19b16aae897aaa55d0f0d18508e930d5f2d61bf5ed5b16b5541971866256b16b66d550c30c32ac5549f0e2b5250abe19556cafa46ae831c3f8c757cbf18b43da306c4c8abece8855ec10a3caba13e43d570b912ab49f219b306ab93f19b18b48d5b1231b3352ce87592f35e186bd94214a30c4f9d2af86cd5f15766d55665a5067b362aec196b0b38f355417aaaad65a8c18c48f35545556b28455410eaaad660cab050ab62aec196743c2d4575551551552ec554cf0ab1962ed4959c5f433261816cc716a67d9b6546645a8bd942c483c8c33e55b48dbb027c55af64bd5504f87b22632c31d230bd2ad551e2b583165ad89555670cf17668cd596b0ab19e7c8b39961d23a6c493e16a1c65589f196cdabe13e35e1e243d7b1f26795f55d8f05e99e0af12a2d4cf1367883da1e2fc5755f087863b5e63c7b0b52ce31eaaaba918bd8f10e935e59cb51992f6aa8ab8ae96a136bdabe3465ecb39715a45eccda1e618878c3048ca52fa748952ce5f9f20bf16a18650abe0b563d550aa93687a5eb18106bda462f6c48ad98960c55c23d631d6312bd860c7d56cc30aeaf655d8f02d4bb30cc18c495615b30dbf1890638fa6193eaf8bd8bf1761422ae17eaf8254ccabe5091e11e2fc509d2304c305a8c7574aa863ab667c554aeaf69184f826d5f30cab05097626c2ec9f16f2acf366d37)
(k 9 16 0xbd8978b72be878ac94208d34aaca6e2e257d2310f09b2fc55c791232857d0619714dc3066189f34aaf96a17d067d095a55f19955c55ca519b0894bc5f4c393e295590a115f66c918bf8e8af6142c1891ad64fabad2878b2ace8091adadc8b39712859909fabeb4b6a2d20a15a4316919372d25aaba55c4242d4508e95755f1f2091ab64a9572beccb4a04389548cd2ab64dcab887859c448a12d4d2a46aeb2ac4850848d5b097ad255ca1045912af879af62be5a4bd952cc843a362b6c38b595f17b7047058f04aaf62a5990708cb2855d42427c27d2313b08d48c57c9f73c2342344f92a848cc8c74bc246ae88d8bf1bc638bd9e615b0c759d232d63327995e61c2541567995f2845aa12c489217e11ab89a10f32d6c48d09711e519b695892d431c56c9f0235954ec9789f2fc11ac795f0bf2dc79af62de11a28cbf0bf09b30d7b18e91b3274aaa32a0c2654a134a0f2be89ba1211a26c4f8b48da0795c4a50c314a5e826c52b32312665092a4044a6e58c9b2355d5542c67349195f1492e2508a4afacc81425eb32d28c797d31218715f26ebdb321894dc43ad2b882fc348c32246241bc5edc127c694c32845c4654b8b321e626db10a109b212ca8bd9e615f21c9bbcac491aae82fa5ed9930c9782257b6242462fa4395f30c48c9f044b32979365eaaa32857429d2315d0ab624b8af65a41b454a1215679aaa3a9820508bd96d234b899157d99028487062d2366d6330eae9b926e0cdab6b88b3a925b4f1109362c8b2a5a415f424ac93e2be97897ac6b492a3e456cac86755957d9909565466450c7cad2c888788d16b3061832841e4bb57c9b857a1e4f89898b48c7caba21e5a4788ae95f48d6d69434a109694b1858db56f59b5a4ca96d0e90e96843a5950af13e1a143cb18b1b4acd8b8a6e57db11b1336b4aba1635a52f2d485))
(br 103
(br 170
(k 8 15 0x552bcba8788da0cb12a788a10518de31d5d244bd1392ea5283e87194a2721421565fa12368284e10ab31cca92a21e5a4655992ea14e848aa54836830aea8da848d2817e5186f614b883797aba94a1521b429cb4a4618e878aa0de13e0ab9465f91a212508509223284895631d5d304af9632125a4ba8f362c284bb18f1b157d7b15f56cb5831d5d17d4e4b48528528deba8f318f27631eab850ad684b6a0916242623855d6c4122ae8aba62608b1a725a41853846f18eba8385756e4294f3175189175284a90c114ee085a5636b407b2857515f625851851895ecb48c2aea718c28c30c35ecbf4259b030cc10c162463d6330eae8244ab98762420c63d8917b0c3614bf6c46259542461c609635a417e61d894e438c5e8c2a122bc142849860a11bc519c2baace14a0c48e098966d6735a408504c4902c78c4abe848bd32cb5)
(br 90
(k 9 15 0xc497b33663cb591b182788d896932263cc4a8243d570b3b163160af5058f5acbd842b0eae861d5d1874e4b4abe0afaba6090930218750431d5f10ab4857c3857d5a45ed5d12f2fac080cad7972b8b6218b57d3958c1823121895a4bdbce36643a120ad4bc5a4d8986b1abe24631e31eb3a822d6b48d8abe2d6d38b596918759cb195f15f3059b18b0c159cafb12ae8b68c316b2be4887b04395e4258956d8518b21284b5ebe85ea726444e5890409894242f4c15a43169cadaaf8d197b35a505430625315a4b685e9896055717d31244c604b496b244212b496d57c5f57b56c3ccc48850b92be2c84c88515f4e4609870b7624624e323c24456cb5845abec494218f55d31575a503d8911395b55b030d7d3c55718152459c2d69885bcc32bd231cf61c2bc87ac6aeb2a063d1b08b1c6cda82b18b1a9234631eb1aae5ec30c22c71b36af831ed7aae574bd8c999b1095ed5f2d61915044bc236708b9505af0d1b5e2e41ed7b30d630bd56ca105e96b27c27d5725e2ba58d4162c1bb524bd95b1575acb198663c3d92f01c61ed9b58daf2d62ad4116b57d6712f0b88b69711c2cdac62ad4150d75)
(k 8 16 0x15e788e117228418e568b91e41f4578709594e40e278b021e2b481c4bd142ba8ad9632be62d5d6941c42ad391e248855c51969384918bf1563c4a925463d752e27895f2460c7adabaad22eaa085197e0bf424ad14217143c5b5691426080f622c4245b66cf10a10a158caf9235044bca097e2aca92141a5574788cd8a71421e2468ab17e5490a0f10f15d4a92542924e455d752ba428b8952302574ba92a87b2a0872c60ad21e16b2ce56a8233a282c4942ae92219b142918afa82ba92a011eb5a82ae95f24421e4897a1562fc508714baabeb48a0a1254817e3588f2622ac50ad26090a0af071244950a710e2b221e43835abe608ad8c12bc0e2658952448508496d57cad95278b0a149152182b1a4617e28431cab57c2f62ad5f09f55c66d5b43c56c5d44f8b195b48c43c1bca11562fda5305811630429a52fc6657557d090c5a1e2f6ad887ace2ac5f8316d2afa34ab68cc9675d55f4e4a5)))
(br 112
(k 8 14 0x50922142185504912555d09192a9c8b48c292a16359c48cb18ada6e57c4dc95285752a408d12e539520af424624a9285550930ea59c212c2955302524ae96324c2b8bd8d6306ad8ad97b16b5a4aeaaa2de2822b95f0d6b3aea509390b58aaac656d8515b5241bdaf26e5bc8f0b5b426255506b57c57cb95745f4aea72604e91630ba9855049baba126ab85fc6f56c21258c6f57cad2d446c5ecc18af89f56d3718315d504ad8ba95d5ac28659d755a44bc2f56b0c78eb3cc27d6b29d550e92ce09313e255751e484835ac6af96a2b62445d4a9079122aa8488790a0aea5492a07b4e4a507495515b59d7515d46cb183d95e57cb548c1432d6aa9672ba4a8ba94329caf956638848aa8c285e8ad5750950431d5f13948ccb)
(k 9 18 0x9c83c8c12aaba885030c27d5b48d811410af93e2825b85b96730c790c309b57cc15745751b16b21e56c2444caaa4dcaf16316e0ea2be4d88915e0b957c9730c48c5783c97215e4dcbf9862e22e55f24c4faea5a86955d081163524f119d0ab574568524f10a0922ae8a09bf1acad95916758c989e25e90a246424b90af90a10a262b59672b657cf13045742fc4f8bd3042d64bca49e257c91848a8242942c288486158b2be788349092f45c84f8bf24660855c5e9e21461864b8bf156609692be1092b54159c0faa084f941156c58af94159c48caf878a822acbd2140fa2f4349e2146848608af9411028490a50aea2ce0d6212c585face2855f04f98e2be9ca465282a84bc26d5f154f12ea2d208d14ad28614a55d43105a5231542ad752f4c116b16357c62458d8f13e2ac79820cc70c72fc244ab11a30d6b04898b27d5f3055d55416b504ab14148c798798ad96348c2dd5f1750bd5ac2f56915f30ab1a5e25e2bc06b2f440a12212baabe6194203fade2fc57a462eaaf8af8afa825b82fab1975504afa5e2de16ea092f15e798b786b15e3ccc359c17f58c614caade156185214caa46b58c3574aba620c79229195f16e2ea16eb1a5e2c663c2f4b7a5e30aaf93618e17a1ec5c4c75d4a50a08c2ad6558488af90261a122722945786147f16b2bd093cd552d4cb084abe18b05ead2b1a5e788cd85eabe5a8488aa98b2d4ab1af2ce3c49b85b90905b9523c5751410bab5656c932d42a45c8a50e92d43e4b758d5f0d2abe1554e428657caa96aba85aad2b18af84c4b51963365484d95ab19e29798e1e21e22d48d15b075942312aa96e0de4244248d08f2147c95612662c26c8d10926e5596aaf8788152ca9e217b4dd5d0bdaaa2d569234142c29f29d85d5552b22aab48c38c758c59caca1e1593c4aa97557c2daaf8614b6abeba85b55f5a4b385e85a58f26c58cc755459d492d52f304e3)))))
(br 106
(br 160
(br 120
(k 7 11 0x2c66f42256530a2ea2e231c5a8b8b1ab1955061aea5bd576545bcca9d5316b7987362b28aa8c3abe59c61d6b6145bc5ac32d5f6158d0b3b066146658b18b2c6c782c88f3161a166c1c58b2fc658ad2f56924458c2decc98d55431ecc9951630b561dbd0bd29257d8d5c42f4c6863d716f569163062d572ceccb2a525751f431e2d25d5a118319362cb5b0a2d6b8abe1b531ac7834ed1b1a3425a58f2ea5eac6067b5e5d5235256d)
(br 174
(br 78
(k 8 12 0x91675611895d460c58523654b513e2cc5acc30b52dda31832ea122c498e1c55ac48d6f63459c6a56b6142d6479862dc30caf28430ab598e0d36345acc72cc13e878bf24d3b16769cb3a7662d2306f57c58caf96e2ea614c6ad66b9f217e0b517eb596e342614e28698b318e2dce10c5b0ad4abe10f17e498b50bf2dcb5a76748af8715c95ac4ec346c48e2b1ab5b3e30a33668c6f136584614b696f634b53dc5ac508b18508af5bc2bda105595e2856b2d43365ad6f31c624c696f27662cc196767c5acc598355c24c34eb7a461425bd6b244f3)
(k 9 14 0x91b1624657ace316ab8d096f58c58c24caf60c59c5bcaf0af1762de5596362d6b1bb0bb15ec7862d2316eb18b19875ac2bc2bca13ccd718b19e4ec31a699873465b857cb7276b38c3ac618f2dc2ed5f60ce3065cc795e352554d330eb596f0ad0d32ac3769195e1962bc2bcab18eb5ace7785786798e18f61c508ab24c18f2bc63d8759c183634af58c60cb79872ad230b18c695e508d308f15e568dd9560e29a6c6b0eb5835657ace0d35ad8f16b61c08b24cb59ab34d5f16b0d331ec5ade30e5ad6318d3120d76c58560cb738457c60c57d3b1540f27256d32ac786189d95f2c662cb71f42f4428de8fa0776d4b0b52b58498612e460c9d8b1a3662ccf2be2be558b49854ed8f06253b1a32c2c599b59c66cc68c5b2a316c7ac6918d18d59a36146d5610c3b0a5558d2cab59c219e336b785948b1a65d4156dd9972bc2bd6d5ac33c3069198b1236356f58c62cc199f2d6498ba833caf59cc19570af5ada13cc16d57cc38af9b163d9b0c296d63c6156730e9d8d1891b362dd6f09b2c216f48d8d342392c78c6b6231e654385b15d5630c38fa63435c2fce915eb68a10d731a18d5a4a138418f59c8531a5cad67b8b185d4c3ac660c60c362e8b3662d5f68426c24c24d8b2ae57ccf18d3065583d89b12e08f2cc9315e0f267a760f74ec2f4b0ace3622f5632dd8f38cb5))
(k 7 12 0xa56c5712da5e8b8ad63661856d2f55f3a479829497ae257cb88b758cab852abec79c60555c5d51833365546c56b15f59d851b107e56b57c17a59d5f6c585185754e10a50a50af5b433cb39c2376c3a4635ec196f2aea4863d6309338c2cc3e863ce31c4634c4942708f28a1b463467088d81bd5f11ed19c659c910e118f61c276c79ee1ae62c5cad6c2831e4996b2e463c634b938d715a4b5)))
(br 174
(br 170
(br 112
(k 8 13 0xcb13e0d32541e42f47d2ac6c4c49a12d24696612a2f4af0ab1a65b8638b595e0af2ad230af25c1965593e0af25cb70af15f2acd324461c698c787858d30eb596368434c63ad20de1245acc39752c6d08c79895a4cd2845ec56c57da11ab2ea67ccb8f2d0ad6638618d355c0bd5ac9d8d316b2fe59d236258d09d96b0ab2c6d0b1a2d6142c498e488ce8abb422464893b5849d017a47b1e0de0fac6abe2dce305596319e5ed8f0d35ac62d5f1891a15acc797a2d22d25ea765984ecb317a2462f4910911f4d719b16b0dd9cd5ad8d0795d5a11697042f6d79a12d616589284b5)
(k 9 15 0x17b336b3b12918bd9c631619658d5f68432c59ccd93b38c6bcbf8cb58c66d6f06f1debdb1e1a62b6478c697e1562bc4e996b585c4c791a1822d6b88b5b424c86098f2e2508850c59612eab593a1714ec2743322acbd93a798ab8c73042145d4d09e65a81bd7b3bc4ece363c304508b55ac7d6f4092799633361ae9185fad69083e89531cc11120c79de63879aae38c196c78c7b1631ebd99b0579de34c74ad69093218e1f435d212840af48c8d0de34c558c4942242634bd8691a1312509ee0932cc5f863982778b593b3a49d08506590a448a12d427c9d8b5846ac65b8b5b3638c27616ebd9c6c7859c31d5b48c5ed3b0cb5acef2459500f24f98631c4397e1a6508659560e90ab3dd8d1691a6798721952141ee428d09e63c8891221d213e799425a8c58aface56cb18156c596333c0e32d4cf156bdb1e18b02147962c5096a2ad8f2c6798638ad97e16a6182bccf1867b8d30b313e778699e60bf3dc59956b58de3165ec2ac57d7b18f58cf70c7af65c4362c7b129d87484e8f72fd6b2dc26c3046c569332c7834d9d31ab58ce8bfb325086757b2d21696758f19b6646c4c78bfb325a450b1a7b8142c68f35acbab421121124d8d09422f679b2a0f35ec1e6458b517cd88c762416663d7b0bf15e2cd6b0c6ad6bf827c91624ef48ccd))
(br 180
(k 9 16 0x63c4da462fc30d370c7ac2559ee2cc2cc2e459a461612ccab3bc1233bc1f4f726c490afa6e71835c5c96d48c284d33cc59cc78779664dc7998e1c63360559c237b163cc62d6b34c3061c2d1acee393b3362ce385a3674384d731618b59cf348c59c8786087096d46c5b59963c5fbce0798e11965acd363c870608b395e778609e61562bce106f0c19c25b8c19862de79830677ace62cc7a460d615a7088f5acd30919e638c30c1acd1867916698659e61a6639c2508664c71c687b761236745955b0c79825ecc3a7618f5edaf0d362d372442be66c930c38b93bc798af9813dd231811ee5b834c684f7302c599b2f6c7879985342634c0ad61e618315763c790ce8f2b595a18e246618cd87995e31ca1079942b58d20c71e4508fa0f71763491a31e2ca919831615ac48c2856b3ccb90c7ace31eab877ab6172b58b28fa60b7a9085585f8598799421e655ad645862dc519735e62d6563c18f34cf70d3384b70bb1362ac26d8f18f584c68558b33e4244ef187384675651670e157c9d870ab60b362cd1ad60a16f59b16b2fe66cb385b4c389f714714f70cf13edeb46c7916918635bb17e0e160cbd96b5645ec26dbb044879674b38b395a778bd96f2cc31a61c8f15e11e5585796670a462dcc30ab3460385672adbb60c3dcc396d1676f57b0d181ad9d34cad17e31e5fc5f9422f637ad197f2cc6ec2cd8f35d6b07096548cc187096e1a6b5ab62de4dc558d3079a466b848c6995a1e64d86095612317e4589b156509ee156718918598c795a6987994270b163799a2766842cc685bb1230d357c6f0d18deb58c1ac21a646cc73842dc67866c934ec584c28ea91b6346f4c73843856563c276c7822d6716d3042bd7f0c15bd2317f1e162d6b18331e5bc6ecc7ad6698c1a7e79868c3aa6252366d672f618d62c384cdb46316b68c5af6af859cc48634d1acec7a462dc316d8abe9d81ae7097a34d6b18b1e65ad653dcb5)
(br 90
(k 9 16 0x5ec55d8f17b30c2dec79e609b24c6796d0c19261361166798362c2ced89565ec6acc197b156bab4216d1725ac5d07d0d0af662ccd2da316c78de1af63c624bfb16342b68c6ad6499ee04db523e96714217b2c648850b1e31e3e9c62ce6696e3525d46256d0b6b6ac785ad8f16d60cbd8c18e32f6bab422fe6a4ba96d2dc5b5853a40bdb3660da317b0b2c5b421856858d02cd7b684c71a163c5ecc2975175624c686d56731d6b3855f058da90b1b4e5d5a157c3eac6ad60625a374cd7b9ac7b0e15b2dc164c7a760d7ac6c7822ccf156af9c6878c098915b1951658315b5d43626258b5bc1ae37afe2be34cb311e33c2bca159c19e59b1616b164d72fec686986980f6509a62c85096e478498d32cc67b4615b1643c82c8792cc5cac20af2842cc9d0fa2d60b65091e2be56cd731c2be5683595f1bc60c7918ec28c4850ad657c57cb7ba607d6c417eb59632beb685c88b1366984589b17e5eb162be62c66c5d89b5ec62c50afe0f62bc4d97f13b585636bc16534cb69721bb3465cb5e346cd8d18a4981634ad07b07b116d78d31a12f4a159c185634b58b20f6378b196b316b08bf93616b1ec4d8bfb16af9ae7b847863d6362c62d6f0cb11eb5817257b3632d6705ac8f2b41963e85d91eb398e1966b8bf86598e0de579421260f669caf16731647857831e7b983176d7ac65fc624c5ade4d8578c719e5083d89d9366b8b235e18373469daf2dab786bafe35e3f858c9db5e5b43f9832bc4ecb699e59835d6b035d8b5ad7f18b4ec9f3cd23)
(br 230
(k 8 14 0x31e4ec4d8d32ec618699722cc316488972dc63abe0c757cab18116d17f1575b49b0498b762da32ea60c24cc757cbf19d26e4858702249163c30260c91684ac85599a2765b87789d9d24ea1e2de5fc62cd38c5b065fcab8b89571716c45c59d306ea8748911a6b5abe16630c166c78ba27656c930e31d2ac87496e87887827c5d87f2258d1822c631a60cc7ade3621e63858362c584d4adaeaa4618231e31e33abf860b1691a420f317f316d4a461aec4922066b1290b0e33a182c5abe15b3bcc5a1eb291a1a10de38a4eb1a1d238d570c5ad630c3a4bf24455cc106f1262d65ba420e91c2b598e04918d6049d033ac6b42b58c4ade5fcc0922062d6b634bf922664609213e4274334b796b302c68c496b484f717530619f33c67dbf1a135262d8f2feb5862c9d5bcf348c2be71871ab64ec4ece943ca1)
(k 9 16 0x2764dc60da118326e5b9592d63120e30f73346f6841bce10b91ee1221e4e124c60cbfab218d3a448419ae4b1a7b8564e931d6b57c634638c49360f25ac60b42079302638bf9816343066398931a668d18c718963468d5916768459cb1b02489c213a0125857249d6346086056b484f7059ccf35ecd823d6767c2458b3060de5ad7f1af58c19e69d8919d312cd9c15bcf348c634d48748d8ad65b8cc8ea90ad0866cb597b6d5591830e31d2af93b13b2dd0f0709220cab524899981411cd78892f45c84d96e2be4f8ab3345b1821de304eaa4221458cdd8488bfac6d782ce5bdb167413660b1290879b16b2860cb28f21c2c68c69b11fc2490f18232a5ac6bcf34843bc852cc66cac9a13060f319d3bc910c322470b2a4ea461262dcac8c5a6e21e9d96b1a90931221755eccd0c75ac2fcb58b595642b42199744c49a91c25b82d65fda334eda8b3b422f6755a9332ac8ce84e87b99a1c660b12564cc8c580913847bb3ac68c5aae31d6b0f71c65657b0e160da17155f06f346186bd82cedd8bfac648857c379226042493ac68bd84d9ae1c22786b1a62fc9133213a5792110ac69f20cb15f15e2549d0ab0fe669c26381eccd199092c68bd90a0c368c2fec08cab321258d2746a41a415595625213dc5bc2d63f8609ae2ac638de23c09c4583f8de5783057f27c4ecb1869ad65eccf3cd23285e1)))))
(br 181
(br 144
(k 9 11 0x798619de2ae5f8799422ac2fcb518d0c35d430da32ce5ed752d45d4d318d1d259c59d750e91a359c122c688762cd318533659d7568cbf98b2d4f757c604c885a9bd3a423d690ef0ee3727caea0b3b526443a5a35d55f17558c1eeaf8c09deb0a4603e956659911bcc68cb30c59c31adf9865f84884587d284244bf161091634c367c1ac166ab8cd2d41acab0a134cf306196619a244d302bd6730a6196a2840a5122df8d65f9d2156634a518d2ac9124446846b1a18d21cbf2bc5d4558b317e60831a489562ce2acb30c30c6991245bf2fc9d04584e9225f85f9826682ac4e922334599a677aaa2de372c38578c09861f5750cd85ab42baaae0c5b02302dcab66456507d15b604594cd5a430ebaa860d6156778579bd264654910c72d41ac28434c5f8d63bc8b3342bc3ccb3048b1a2f4ab1bd32a638fa13218e508b51a1274142ca8fa16a1f44e98d33448986aa86986698d5c463466aaa1671f57557cf1)
(br 120
(k 9 18 0x2be2c6da8f48e0b2a1de1663bd8d2d2c78c69955ec705915546442741ec6991630e4cb1aac8669b159413ae0b025d45d4aa8509815a4c685fc479423365549931c61cc6885181274910d71dede8d309546d8d2c661cc088d93202297e2542fc99196c69220e96343a5815ec284167635bd32658c9d09d11a488c689160408a488c15a4c30ef0990552845998d30cc75642fc0b2c09222c42ea6198e554b50c30c36a41161a658c639866d58d0264c3634bd8c77255905aac65d56d57d8515f2aa2cc71422cd306d4619a610ee29421e668cc108b2c5590619a6c0ad214208711a224cd30c31a18669942142142c697e2dc0f650956458618b3264568b615e10e5f8b716d2ac2c456abe2be1f4749552da598fe07b554166baabe2beb198302a932698af9815b4c716d16d2eaaf95b2aa5aae21a318e1636d4aaae234631da1334c2863863b0ac086583bcb31963e90a3864e8684c0ad2048986c0b0a5a831c5aabe30eb285959d316b485a86389512266aaa122c0b6219a1f43023e98e302334b51a1186ab86683e8af8e2d4af62ae5ed6d17b2e2b4aea046da336a236c2a46ac8ce82bce9564e0868c65ab25b567316cd82458561c30eacad22b2b18b89b50b8b6aac8b89b51a17056d0c392209159cf70b6b82b1b0a0fa5b57557c3dc5a5b50d358d4300bf19648bb2196c2ba2d8848859c46d85245d168467c58dd13420cb74432cc9986c28d0ace1977457b56555634bd)
(k 9 15 0xc2709192ae1de55d550308b6124d308d0b51d21164f9d2468a10d316a70abe1c28c8d086196632ccb2ce2d4624a13dc0c32fc30ca15ece903598924413e659c20af2d4e963c1f4274913bd552f41c255c124309a612a3bc36244b12684bd555c108d1a6464b09f21421b13a4c596a46446587322b883e48cab634cab88c9820a11913e428468cf91fc3dc74ae21d2bd99a2f60c33a5a355c2ce2fccd31c0f27c9911824eabe1b163c608d88c15ecc282f57b18eb8aaa16757c57ce907499aaa82ccd315566cc38ad859b4659d5f3843f23f2708d08e918d6e5c905e9c2d886cd673dd5f3220f6186624e11d22f5556142f4698e6852aaa748699e6b896aba85fcb78e12d468c30c7096a5e8bd85946d5a12f4c296a8cb020ef0c33cd7107d2f46f5850b90d35c45eaea1866f4f90ef3d231e79856b461de384508ab1f413ed18b19662ae555e930c2ac32c8b0359560ab63c8b3dc68c68ca11633dcc309f06f2ccef2f42fc7b8aa9e658d710d718f48c698bf0918fa2b457cc32ccf93341deb898517a0b33bccd0d33e485048cc783591630cbd0c358ccd30a48850cd32aa3461751576d4aa942186599c218617b2c6508c79227b8b3334384ad961604bd1550af9ae2b4598cd8c3554e137a6045cb0a1555c4f32d569)))
(br 97
(br 195
(k 9 15 0x2c6508ad868d6326e584f71f2b48b0a1e60859d8d0aa95b6646655f27426caf85eaaab18ac8918bf58d6903a559635370acad22b29b89d9661b83bc9d2c62be4657b5ecb79672c61d2af877aca918c88afa3255575137077ace58d230b32f62feb1abe15f66c3853b5558d09b26e3466ed59159246b18bd93b2cc384b75a45b21e66835cbd09db02a4848b1a276aa8bd84e9636341bd6957c56c2cd495842cab39810c2aea136b1abe2e22f5553dc524ba8baabe2b6c09d25a81545e8b316d2348b15a1362f4c10a111a224cd0a10b32f49706ed6719b58c0b291ab617b58d5f61458c58d8d5bd8159cb18c2ab62b2b6955274748d718d285592aa3766855b1810555645656d2744566460c56cbd8a12745faceac82855958c565650a12ce23cb696357c26c27d8d18d5ec66aaa5e85b4ca8d9abe5b8ad857ace57d230cd594274654c2b1aaca924881bcab16d2aa9d97b13b58c66c16555459050b32c69714ec1f57b5650f11b34229258c5253b2dc17ad0ab62ca2caad8ca96558d2302f5752e2d496d17b2dab1abe5a9e22ce2cebd96305b9e2c18c181e277b06d08c194a09f67cb71750f10f13347caca3a52356c2c2bd8d486859b24c2d4b70cd294919361671ee918a52ac16a748cd1753c55b57d21)
(br 209
(k 9 18 0x11e9183dd2333c698919e24bc4ec8c97b2fc3c4c6b36b38bda6e5bc48c5d48c9de242306baa6e04d982246669deb48909750c1a422d53717566ce9013eeb9692dc5ecb497ec185a4b74ec6859b3c55b0b70f126e5a487ae24bd630b51e62ea1262ea52a6e2fe13e499e264424d6921ec18b4a76ab8b18699632d266833d7b0b556c65aea16f48c5d97b18d17130a5b8d595b03ea425d98d684b696a1c56ac332bdb0656c2d44f976669d2026cb50b53a4b3891942c68c69915eccd1231230bd58c2f57b2e25aaea16a0a14ed375a413666c659420bb5ece917559d213dc2c6b49832fe2e2c69851261366a426c932f6ba855d9b126b685b5752f630accab613b2da498d48ba9265a42756d66c6584daf6e2837b662de31abf8b6b0a356242adaea0d0b52baaf69184ecbdb1a196c2866aea2b62d56d075d636ac9d95b5c4b73c55f09b877a323aab488c93a6098d0b7b1a2d2bf8b4af60e92353704e9c28c84d9a61692cc7b8e92fc244bd96f1232fc69859b2217e34d6966457c48d7b15f64457c48d7b2e217e34d9b15f6445c537232c683dd6316338569284cd0276bfad2de850845932c684ecbd89daae2d93a17b2ae4c8bd1810c76f4ab85c57f3aa2c6c2ad250821c45942244cd04c97a57cb78d0afe458d312e31c0353423897a0b24692250b1a12255c5fd5f0b712ebd8b796317b57cb32744ec668cc8a4999634de9421664e8fa3362d255d3b11634ead91ee98b798316f56c2fe9d96f57c665570498c7284154910fab4b3a26e2c65bd9b04fb3625d7b048b1aaf9d218e0cf48dc317b0df942c6b3604891632d8d57c2f45c4de98d1f131a3cade8bdb8acc8df95f754a15a5673c559)
(k 9 17 0x19ababa22cd5f26e5a4b08ba8cf55d7b0b3aae1753355f17b58457d6960c60ccd84d859af6afac60f1232334b496760c5fcb507449f5d55f56c2d49d91921e23257c4dcaf9163e43050f5d45258d1220b2aaa5a8ada6e1552ce7b84585a8f27498d57d2115f08d1375258d0748bf96f2ccbd8b2ac6cc9215542be1e4bf15f2d460d1921e4dd75334a51550f218166c9d95b3c41e4c18f15d43e460d751ee6089d8aa9ee1d21753a59b276af8afab61a1136489e21a1614e12d49304699a24416666aaa484524b56256713b5a4b096f16905ed75334b49211752d58956c5ed6308917b484c08adad219a30575066491554f70bd9673342b45eab67885a5550913c4ad96ab28c68748f22f61d22f670aea5a8385855a4332ba98217b3322f6ba9d21635ecb39ee668489850b519ab28664cd5a417a66aea78abe9185f89dafe1634dd7b2de2ea3029d937067d372feb29e219f4dd8313b30635d9156c6e48c8a496a24678ace24660c70ad213b2b69b9232d2b085a8c2a5e2f66353b2422f6b8aaa0a53a4708cc9490795c45ecf91630b62d4f7334335690f90b505296a3c9d29087b98208913e166468a495a6682aa66b320ad11aa4b1a196c292278abe5b8aa9630bf0ddaaa91af655c2450f2322c63cc564ada32c08b887992326ea49651bb27656d670b195b524b3ac255cb50b09572ce48d491711232cecc82d45991959c48d6317f4dd4916716f2ceccaaa2aa43d5733416a5652321e5549d63448c464c7074ab650858d1930487860aae1195243dc70a465aaea1812ea919832f617643cbdaae0b75ec3cd63555211832762aed089b9672aa26e5553b2dc09d4ed7b1832f61965ed9b59c66c4c8cca1e21ebd8c718d2444eac610f6655756467c64583199684332c1ab2122cdab61636142c6bf96766431ab39650598a133d6318d0af58cbdafea48b785ab025d46397b56d233c595)))
(br 90
(br 209
(k 9 16 0x2a9e26553b0e32f65c4b796d2ce585831212922422eac2abe1d260d710baab6584789690658c217630a309d23855f15f4bc5a43dd7118d0e15a4c097a9d88c9370b497aaf9c65bbae17e33c7992f0c3971524ba98959cb489daae276b085a58b0f719e5d85d8f62d261c27459b1a2953b196af8464b1a92276b086b470ad26440b2b48bda42c283b8b497a1658d0bb5d55f2ddb31672e25a40a150cc482eac49c6ad99ecd8a4871ab655d8325e0e92ec7b874a42163794da859142304bd0c11e2ea9715d462ceaad21ee17b2dce9484551850cb1ee3a4718c29c2ba83dcbd0a1385690e909b3dd2125c2f40e270aea6c4c28d6ad21d290b12afb420f123219ec3ac65a419e7985d47199e5eaae0b7063b56498c699b38c9b0b1a425d47b8e32ec3c433d2162c1ec6785b9e2658c68718b699e0f7624b75a53b57d8f0e10d32ea2fce90e162431e136c68c2a427b85d83e85524226c684b930a6cc529d2ba8ba84599e09b5d44e99678831669ad22b6ba9c2af8bf8c086797f6245fd8d59cad89083d9376355f0e1066b66385672da60d7552523)
(k 9 17 0x50cad9630bda86c78558a495b60cb71750b1b1a31eba8b76cc52abe16d57c5a4c6aaa978588b71496046058f15f2aac6a762b6b298f2c69193b06f12314363ca133c5582aac799e19eaf96607d2849313b2be22c6796e15b60457c22cb7334bf15b2ca166af86bb1eb69e224625e4ed632ca5844bc9d8b899aaa80a12f58f3349d8b393b6a417290b1631a52859d8f316b6abe7b8ad89b0335550a561449a4214a6cc49b1a2b65ed7557c3c4aa9814bc58c5ec5dabe312ada4615b604aa9854ece90b0ace09f524c7abe2ce56cb0b020deaa96513b614524166d0abe0c0b12a48b3abe918a18d8aaac78adb0aba84985997a30630aaf98f1bc11e5e8d72c435d615a4e1059d8103c4b74ed5b2c230e3a5555c40e94ec3c52356d850b72322b62761e65289d96e9b89bb422c2c3b0216e1e61e6d98b74657505ecf75d4e485fc891d217f132b1967635b1015ad7b765ed6716117f3a55b0579e63dcbf85f9d2b1b029185983358326e5b860d630b319ed9b0e2fe33c634c1ace5ecba96d17556c122d8aca919e2a4855cf10915545545bcc997b63c142aab222de9b9e62865b8ab99b3221d23c4b760c5d4b29552c219e25c362c7aaab18265c15bd2348595))
(k 7 11 0x46415b3bc276499ae15e67a1e2aa2ca13a5f8ac8bf0bf59d59614bd085555991d502b52356d85604913c43164595b191165312c094915b5852316124655852abe9086552317b25e4ec25c2bc45a1e25e17a9d85f99e17e55922ac850c97ab2b8812658d592fc5585ed592cd5f3c58d))))))
(br 102
(br 97
(br 116
(k 9 15 0x1ac7b826c6719923da52c61363c858d5717b34a1b568d7d57c187665a532aac8ca97d56d37046b3212250833250b1ada86557d11a908ad96d2b216d1e54931ad2a4631a2f616d57c346afac6c697a5845845855f0af95b2857d484142be82c6c68c21e48d17d32a3a82458d2954905e91263450844b2ab882345acbd57c234b7574b51a130e17ab58508b8ab618eb596348c56c78afa17a0bd56c56d7148cb506655b48cab86552358c3c56b2fc5acb1850ab62faab9a615b0caab6b897b2c29185d852ab6c1a6e17e2f4788b517f5c42d55d33217b224408684b52465e936157372328f116a5687597b03788f2f4b395d2d448d992843329186c5710f25a84f83391e26c26d992fca557d7502f6b5818ed8af6afaea0b55ac09b2945ecb52242d48d6c478b1a5e827c518af194624448a10912345ec552040f2918812ce8dade5ecb19221121ac7907926cbf1425284dc9191a0ca508ac91209b2fca52f59917b3325ac166ccb0e11ad88d88b596abaae217d17b655230b8adecd861cccaf656d5f17b2ce61c2958d17b30eb8ad6908234578bf5ac57c9d8bf2d65b86848d06f2f4b557555)
(br 117
(k 8 14 0x8799555caeb060bb6742cc28459b46c1abe5ac376b5aaa16b55474c5ed552fd5b0b5060d5f2da56c672942dcad9162be30e8cad617d2bead8c3af6356b5aaa32a15f66555065d555ad5d274306bd82d5a3346d799d5ed5f0bd0b357d6b059ad6b88b5aaa306a484656b0b32f62855f19960d5d15f0955ad5b5d43508b0bf15f6acb48b595f61c9517b30e17eb5aaa30e57d65087b064dc6acc1abe56d755841652dcac95d4ec5a49bade26e5a45f56555c4dd5b15717b5f4ad9375d42cc4784784696eb28a105948d23c9557c17a5757512ab583785394226e55cad95f23ca50b78de56c5bc7995f5ec2ad61554c1)
(br 119
(k 9 15 0x524246ae96b14a12aad94969412359cb694a1372955b2d6ca82955b0a52d6ab8bd847ab659d21166c38be8a566422c69aae18723c59ad2b28b5aba5684656b16948c10f5ecb7b4a5a40cad291aac8ac95b5f42b6be8438c3966788ab97d4dc5650f04a84aab64686988d2c44dc438ca2ce37ebd8adafe2feb58de91aca15b4644642cead92148c8d16f06b55cb3a1e529822d248c48d5d1832f6d7891ace2ae43c60d3717b2ce91acab08548a512a1672a4bd93a14a2ba59d231235ec59c34d5d5ac91032d6b57430eb58cb59c2ceb58aeafe5bd2310f08f12a2744d96b2ce9185197e17e65af6b085653b2fa04e8de9daf60a734d6b15d15d5acad96f15d1bf1bd7b15b15b2f49b48c1369b89d123484a5305551830c1aae2aeb79675f42ec25e7890f26ebd9022fa2fac195556c4dc60d1921e52834c5ecbd55c2f4b885faf6aa855d195756b0c3aba19732c5556b2f619e478c759c65caaa6e13632c5756b5bc2ce3c4b094611e59cc70c4ace68cb8ad22d231d551675ed5b48d75)
(k 9 16 0x1552fa2b457810256ac65ac8f0c191e4d848c56d710a120435eaf9672f42ceb5aae32aa4853aca08f594ad19418723d5f2ae5ac6085e9492ce5c5751d457cb885184591e5e9492d42046085ec5a9422041bcc12f5553c47c85ad6f06d16b0aa97a2daea1d42356515f2b4204b53c4f70a12aa0bd0a95ed550bd34a554b55a418eb5838eaa8de2aa91891b2a4a84689116911b244a12d4254b757423c57c9529215d464af8539a617a5aad62be5a4aa9425e857cbd59c68cbd91eaf8aface2f6aa95b2542deb58285a157d5d1575246f0cb2dc32c5ada3031cb357d7b2b615f19e23d7b0a131c5185096aae8bfa929182aa9195d1e45ac2555f13e8c8548625235744f96a2be5f4848790d4aba59d6b06f246548ea89197a59d69284574a485556b246bd94e10aea2762ac6989d8aaad691812246aaa0b5aba3c8b593b5a4950b59231ab2eaaf8f62be2de9198723cb518308d5ec5aa6e0b395516a2746f1ec1161b49516a2aa2d56723cab2cc554cb584156ae97d0c694915f2ce84afa312ae96a2d62be5745acd35a56515f2321a6b5857db32d65a8af8af9022ce548f9292be8d88f9152067952b3a923620c25aaba34659d6948d752b4e1))))
(br 103
(br 90
(k 9 16 0x5d4204378836245ac554b497566cb796316b57c7b1492be554b29691d514a6541525889f312be852abe292b2aea17d55cad95f29207b5f595169594ad17532a32a2458903d8491648d056abeb2aba1551023129191a0aa952c4afa2d6555951552be52565584e10509c20da1f4b10b11e45682f6b2aaac792f58431eaa9710b89a6b4897b0e428429091096242ca47b0e1652155d57c594979952b417b6843925eb1ecd8c797b1ecad95f2f58925e0feb28518ab65575069a125a4ba8848ad57d7d20432a2be574bab1e142244bd1632b6be88d66c2beba9612c463c5ed3b047b0ea18be93b56c12a4788d15aaf8b395b1552bebd99528416734c8f2362b49162423c6258f1b35a461c56afa18f366c3abeb28de31213b554af885634162478792be116978855d4a538c3125ad5d18911a5945f4b134c1612248d1421a640aaa7985884bd951dd5a42f57102c966b296d20403d966408b246866d5f2e22541ec978b15f41ec2c51b2b65ac1ec978b15ecbd0ab99b25e5c481097902a4b2a04f8a312abd8abb2a2aca4902225655d4f1)
(k 9 16 0x58c19522d6366c58c70b160378a561d9b18f2ad430acb3662d5711921e175336ab92f3c49182ad8f3364bd875ec55c719631191c2c3a761ee0ef25434d5558425452982054b2a77aea3e45a43e57538412a699e624634c850e28c697a30555085242b28429210852f49505097a2accaaea788b485faaa0ba906aa8aa966918428c5863a86b285e97166cb290a31d550b297aba9e212a5545d4b12ca698f90952d21526355504a9f2ba9c253842877ad21c2aa85e8c110a0bd2149789f554f102f6cd9e25e8b1a5e2acb2aea3ead619b48c48c558af91a21e2ac48d7566c9510a246304b084656b09548d751692148b09f08b13e5e830e56c8b27d950608b72d64596123438c798b09c2c4aaa2465a41e48789191a2ac7d59443c50828c6559b23434c2f6d28a148cb48d298f2d68cb124a83bc850798e3234c10af966246384a30952bc3dc718e1285895542b4508bd01a495384254811122f4384ab90f285891f2ba857cb59a61ae3bc56a4631687aca2ea214091254e1654b2956378cd823523232594aaad61af48d3b0122478c75ac9d963254b29c22c64ece329d5d06645eaea304f103857d0a711eb29a61c25955f063c812d656c204284bd57d753c4650ef1e657c5ecbf0ac9021991664085a4b317e29cbd5942f4af8b2850abe40aea7890a0c49522242dc8d0d42a5610559522fa5ac698f31c62ac8d304102ca85acef2348505f8ab2041022ac8d214234c1595550598a7090ad61665497e2855529509))
(br 124
(k 7 10 0x123584e12c6294b28da92a5b8b494e17557d230539a655829c6baea8c83a4194b75d4529652fd6b0baa322fc918878c68c7384234bf16b1566994eca85b8e11a616b0e148c6982f4d743da50699c22dd195d42d24dcf32155d)
(br 121
(k 8 14 0x16f17148c654ba8ba95922cf108d090956b29755a432a5296508b19f31e7893e1164685b9a61a655aaa2ce5ac34d571372d2b08b59615f41d4a497d2d626e52aea382b28b789d97b2c691869a4213f58c34cbaaae9b8b384faae25e2c5633c59516b16108d3a5213122d6b88c4902aa96a1bf5acc49652b22aec782c5575f434c2dc584c496a4689f0579a6508c7869ad65ecab5545942155905191a2d64faae13eaa9e22b25a462d7516f554625612c69ba122f65ac55c5593e156cd8204ca88d2d450b1233662c58cc4aaa0b50f716a32d5523465c6ed8b5956b34c2d415e5a95a0a15ac35e5a99504a98232a40aaa16a654a159d890ab594312584694c12546bd7b312b38c7afe0af34d6b2c62d6b7aaa183304698d75941c224869ac2214b52342fe2ea5a86ad7f3bc1ae6ac6b1ee2ed8f5ac9f48c63ccd8169594c496e146c7adec589198f336bf9634dd5d)
(k 9 15 0x2be31a2c25a8cd8b50b323466d2104faf6d2aaa0c72b6cd85c5555ed755acc38634b08b0ad67b861ce907b2ca3a5752d4d715f1751a6b596514e7885942246091a165214608de5d4538bd8cdae2aaaba18e106b297509f11aaa8698b31bc2c241841aaa2ba58411acbaaa5994eb59de16f4bc9d8ba99548c48c58cbe98915aaf8be84fda56256904f8b757c6252358458427d5f0c4abe5b8295a14bd7518915a749692c62cceb27ce957c34ac492f58456b1a16e2be4f85258948c97aea25e5a45bacac382b64dcb760c2eaa48a4b12554b0a46ca96a34a2946242d25eac2059b12afafa2faca8b08af9d2705a52d4704c7aca16125431c2d58d0c6b12b095231a1ee61c6982d4a7635890b509f5ece90910b54bcc48c4ad2b097aaa85385396a07b48ca10c70cb2b69182dcb50b52cc65abe5e831e31c63ccb554b395f2f4ab05597a69aeab58c496116e27c5585d47b2ca2ca478c713e32c5babe16163c4f8b39c16240fe6389f196b58bd8bd8f631c65abe12a2d4b75540b711aaab1e19623c508ad57cd34246245a827cb5015e5a8de2ace31de27d8f55462466c378378b518eaa85855561c2c231d555a49f1a61a617aaa8aab2a5d4b283d89f03d8de538ad2ca5a956b585d45a9d638c698cb18e0c72545685988f15a5a9560639565aacaaf89b91903a8b592a8c9690d316aaab125945d45a4d32ca2ac2b4b557cb70ca96a1961551ecc71952d57519d23434a554699662b42b48b1a518f5545ac4aafe538aa8ad19f25450aea15e0f72343a9952cc538b70af31cb562523574e1)))))
(br 94
(br 112
(br 132
(k 8 12 0x2d56115a9d9862b2558b71832d669862423c5092a2d4c30b716a2c22b4c334c2cc618a196eb2863cd35d5690498c289f15b23cc316e50815ab4847967195750751391752b63a8f650858848942234952ca69817c7b0c293923c23cb3aea6186184786b24cc716e15b30c5b8d298533609d6155b1ecd72d4284cb57c122b08b38c4ad631610664d892856b0d32b46244e996afb0a0c2abab582dd6f1a33162256b58412a2d65a4a1196c484aac2afb4a0cb156c798e30cb482e96a2be698ab5ac5ad7d062d635ac33ab5abe5baea0912dcaf8ba8c3ac263c5b92e161254ab17d30e0b2ba96ab28558ba8ab32cb28ad29541)
(br 90
(k 9 13 0x2be15563c4595f23c66c57c911bc2be2caea2c4b0ad63d812a16caeb16af856c830ad8f620d5f0835856b2dc16961caf8b496b2bec6b12282b082be48849555891d2378aa8af8bac68aaac2aea760b5aea18358456d3919b5d55d16b57c7b03d8d615ead906918ad8ae96116e15e336baaaa2eab4ad616b574b184193a2547b0ad9d64983dad62d616b1ad7b074b46ad93ebaabe2820b62ea5a4af9671ac29c7b5ad2f11b07f10631e1bca707b2c56b03d91b63c5795f24c1753a47b56d2315d2acc715d0b48f656d892ca50422c23c50458942498ad8f6af818f5748f16e11e59abe5583d85084e8aab1a3d883285892ca5b85bac22ad6b0b587112a5785d45bd615048f2b611a2c55f0c796f2be2c5752852334c1ac378be95d30a2d656c35aea246c08b2272604b109f14614627c748d606b1bc7b05718956c488adb0215b5ec2c437b12b48ba9813a41261bc91ab64bd390c097b5d45d5691891d2ae9391ac8f2840f6378b396f12356c44c5ac6b16956d5f23c2b64793e6b83885ac9f1642844e8af0af13e388de15e1bc389d209dabe4989d8ae4781bc2b84f88f06b2bc710e4694b289118325e9c981165612ccc3)
(k 9 15 0x284186508b5989465850aba82ba8d08bd8b7276c48aa8ea2aaba8921f9624c2855589352ba8c20cda46bab022be504aa8a08da0d3312b5961186c6855cd30698ca2ad690ab0c728423cd355453857c919371941bca130c0de44863a466242a9670dcad66258524ca12dc2dc8318f1bc31e379a62c29181bcad59c57cb5b0a3a84986596e19659d2315f2ac618ca16331c0d64b9962aca5505752a45541bc4dc285411a663863c698b7ad62ac585235042ce378c74645040dec2b125092a18709f336c6b422f613e1a65585098e2dd6b276c481c4d30712bc31d636c462491ac2aa80de69b9e2d657cc75955d0b2869ad6141232b58b59424a818e5088d08f2ca378ea159284685af1191425a567254712c2ae815634db11a1246b08b3869ad656c4ec936255d554594ad30c91012a468bd8d093aaa846b0691818e4e9632f6aa96957c34a4a8afaaa2be2463793a50aba16561cba8285751755ed5f0b38ad97b3bc17b1bd855fc57ab217f56cbdabe9185556730606b5ecc1abe558af82748f56cd330d39)))
(br 103
(br 120
(k 9 16 0xaf1572b63e8910912b655d810d1ad62c63462bc48b0ebdab2048ab2b595b6142c6be985504244b596916b098ad659c992be2c6196af96b4242b28496b56d85048b0aa090a07d16b16b08532d9b16b5ed09186ab84284588529c69c9195221e31c9508b32c32d5716359d410bda1233a2556b57c5ad5b5d408331c11e58916b5861c61d810acb0e429222bc990ce8aa23632c46c91276122c5848ad61665790a35ebaa8205529c658b3023cb10b5962598c7154989325d4c308316629c6397b0b496632c61483244362b196b18b0a7196c7aae2b2bd85a56b56c16e5fabe4282fca31322ce658c594e32a12b2824c9126231e1220da214664265a5245cf11b276c6ab2c381ee32c4289f634236c6932d882ea65b1a31abda6204cb1a1324890a31abdab22ca63ad616b4c44c58d16318b5bc3a26158d5ac9107d5d5415543045d4378b590a16316c45986988439392ea10eb69310b115b30d811545542daa08a094eb18aaad656caf1810d4afa5c4c0b621262c43798131ab18b5ab65a4af96d1c5a516d2142d6c6aaa2da9c863d572e256c63c97af62b6af86a57b5ad751f455c5ad5b30a2aec68c3abe30e30e46c214685b558db15a4b6859cc2b4218f2bec28c68e20b191b1c5d118eb587b98d215b116b5a55502cd231432ceb58b5b1e61db159461d3924435e4c9750c318b08b61422c61aea10e65b661423dabe31e0bf62d5f5942ca244bf1752855b1651654ec6d45ed755ac23c0f6ba96516d8f16557d57424b5)
(k 9 16 0x30ca9194244951193043045d424555284264618c691a12637a461524ec4597e05da8230c6587b58c2c6c785da46ae8b08b383db1eaea76336b794305958b22c4f8265631ed5f05a491554604b087d2daae8c78c4b16af8b095f4256b2d4f7165232035d815955b43c4e5552f657c538c59630a5336af97b236181162be95f56c9796a1812d4c6a762f609109163d5702c4b6ad2488cdaeaaf89789795b5d4a52d5a3087af61a6554b3b1618f1264597b1652f65aabe1650b2abec796ab195b15511959411ec58d89165a8cb57c57d7b0cb3325d5670b396a21ebaac6c78af832c58c8b57cb52d22622455568459cb1ab2cd80de60abe16d57d8715e9daba1652d232c912ea066caf4ecc7ace276af863d6112261c61c9958c2bc66c8d85b8b0b1ec59224ec57c63c58d3b5856d5a42bc54832d6331655cb395f1f5750499525296aa09c61412d2488a9030ab3aba5d4b48abafa5556b09950c30c1224caaa5f55b34c61c1bc369a55acaa8bd8c12b6182b5aba2a5190baaaa2f69c84c854986ad82ce2ccd32442b6b3946ae82ce4ecc31bc61cb5856aba468ae93b20cc148cef))
(k 9 15 0x14108c8244ab0559825babeae85755f34c2dc294a9504e315b16107b56d7517216a1e2c785bc7b56caf9365540b520d6313a304baad60d88b6aeaa0ac62caad84dabe0de2b24395f15eb5830eadaca554a0859d6b00d6c1922b38de13a61d5b0912aa2ca87932ae9de2d4d348c5a42beb293201ed635d54104d93eaf96a4db1ed398d2ce2c663431ab3b1ecd8c796761c31e5956362c59cc7869c9b0c7ac63d96a9d97f1ab09b2ca27c5ab16afaba04fabe554b396317f56cb5182264e918118f5d4604ae9691752a4608c69221522d45a49118b57c6f15d282595613dd6b1212725a434d750b59222643284645096961427c919823a832aeaae866457c5b8c78bb2d691952ba81d55d245413e4d71752c65bc2fd830ad1675d56b16b0b59ee5b491aeaaf85889915b1675ac9884c89123cad16f2be1160e23a86523c98936b28ad9592d6aa82fc674aaab6af8aa85f8aa9e24f856d5f17e438a75aceb02ed57183176b385d4c28d615d6156702455d1ad6517568d6b17518509559c31cb4aea918b096708c8f159c915955b34c2d62b2ad89b34c9daaa778aa94109f16b23c6149b2aa78825c6f09709e0f62aa1d55b1548f08f1ac48c30457c97ac6be9365a8c095d02b86f3047d0afab6574a08ad94148c3c45aad6ba857cba9631d5852aa509d20a508b1bc5fabe306a089085d8b0ab65a8af8af97f56cc148c2eccd81ed7d14ac184e8d356c0ca5a450ab606556cbb48cf90e90e93053b0c10c70990c7305850c15d55d1d2181584b55ac27659cb18de16f1bd6b0b1abe15f22c33ad61329d97e16b3044c86093b08b2655f27cf735cc3)))
(br 112
(br 105
(k 9 17 0x174b31261570711c4caafa23d631752ce58c5d0baafab78be8ba99559c5d58f2caa199ecd8b198b16f63cf31672de14159c12ab3abac5a4604a92623c438c49612d24e4be99e126b285696ec5abe458aa8aeb1615d60c60cd5b1e16650437e63c6f18f11eb08b298f3cd5d62c0f331aaeb16cdace2ba9f808f684c79c62eaaab362fa6249c96106b2b4424ae8c4b3630e9c91ec5860c6f1391895758b2cd5f18f2ce2ce63cf350cab05a423c438a198b24d7555c23cc78b75bccf15d2de91859415e9198f156312594b496eb3aba2fa5bd5760d1b0849b1181624baafa1872d2be8b496e2fabaabe36258452575061ccf92a678af19f15ecd818ecab8266d6f0af35d891a51855d55f48c1a35d4b496e2d25d448c584b767c8f189162594afa7e16e30caf60d5b1670f71261d58f2fa66c16e3baae8ab67d41066c7b116ad8ae8d6618c79690504aaace5a58f5748d1c132a5d41c11ae61ab6c28aa99530ac785848d32a4646559b5756f1750df91a1d4caaba07b1564687532ac783a456aba0d62ad550aa8f62accab1e03b8911edbf56d852bc0de8c96902eaba5559b32a07b65459cad30c1bc56a82185174ca96218915ab498518d58431ac48ad1675855d2342ce598c494218568d691675d45bcb3b02be99e1865a4ba859c6c58557462d6923436ad1884b0abeabe2d2312c28ad1c159c66c33e479e618b3cd6916931d5d594234235690ab66c5a4b095f2c456d654fd6b)
(br 107
(k 9 16 0x15d59430d831855ad751492ae1e62dc2dc66d855ad5d6242ea6785a4ba93e5d59b3a4b093eae85bc6f11e618b71892c25d4cf0b09223a5875ac1bc0de6bc4b916798cd8abad667b1611e15d1ec7493e2dc61c5d55721267ab62ba2ce5a4c39b11673a46f0a91895758d0c4abab0a76aa82e9690b3b12122678386c2b1218d234e92cab585ad892dd5d03db1e2dc2dc60d694ec5756b58419ec78c3ad607b0de2944599e27c5f4c366d755040a50ba0b092ab29412dc4f8ae9d2c58c5ac66ac8b0c2aea6c4d282a5756342dcbfad22d213ec68c716eaead61661eec79630c596b18d59c5b9656255d06f3a4b0a760bea1258474b4a1ad695391a513a59d7556d5f15d30628260cc78cf58c5758b0615895745a4aeac25fd3b18b1895755f0615755546c41d45fc5d1550f36148d32ac4aba0c491aaeabe31e605615ac04eb5a378c325c2c66186547b2745896e28c2ce4785896ecf85fd892ea5845895e2ea244cf17534a5a55f56d23)
(br 103
(k 9 16 0xab96516958c425670b2ad2568b1859d694ecc5ac216f31615e3dcc399b59d8f18758d5d01bc8d57459d7d03791a61d8508d36ab08568d8b0a585655ac5f42a4a48a546c5598b06547b30e8d8116b1baa294ae8aeacacd8ab63c156aead6ba8b595a58459862d6542569063d415a5870b0985312285096941ee6153b2d662c615096344ec2cec4859b62bd98718762c3dd6b5742765ad6916b574574614b30b32b5b115d16b2b58b58c212bd8be9872bac595b4e456cb58b2af602857b6bca5614aeaeaaf8c798516e5ac528c09ad30a52463cb382cecd9871bcc6ad6aeb122ca614a48abb1e2ce56c1bccaad6ae852abeba8ca85ad690455d4468b5b2a092316b49815946f2b5191750c495f6bc59cd7afa0caca9862762b48d19505d2cc1c4c3059d951bcad15d234911492c416b2355d29c62cc29671b10635892356b2c25bc2c2d2ac636259d9557452458d5d2c20a166c5596b59d75505231752ba4e4166848be96f30e1096b57b5845956915d62462c1526150915ebd8b2b0e9c83e8a5189175751751752bac4942378284b2ad233658cad857963212bda72e08ba95d0c7a7656c5ec50b363d866cb495d4ecb794e2ea33633654a12ab9461221640d62684684889a5984699b29c5d49c8fa189174652a41c41648d16315e48aba2723aac39632ea4a84257d272654a163555)
(k 9 16 0xb78aa98f306ab831e654b7aaabda8631eb185044bb0607b60d3715615d1ec418ab63cb70a11752ba24d9b0e96fc27cc295d6242ea53956382b2863c9f2ea61427d5d05b2dcb784e8b32ce55a82b584f8ae893274614d195b19b2ba5957b5d42baba956052b0aba89d2bab58254b72d630618356ca124c55a121831d23d89358d5f1092c62aca08b295f2d26156b1751755ad554bc574c78282b192660d1b2f659c2dd6f2be2f62f65bd5d0c2aea09363cb7abab58c196f0b5966c7ac62f62bad596357c7b059cb35bcaf9560b157c2de5d4e91ec57ab6918b3847afa12659cb58d7a46246aeac22be9c8ca90913a2d2389372aa3a9411632824dd952b62c65ecada4632ab581e55d06d6155f5d457c57caa967754282b3a922be614ad955181525895f4554ae9632ce55c655831692eaaf85ed5f5f5392845f42beb78c18ae15f15d2309dabe4991e17b5bc47847a462465792f05f5755ec9cabe06f2bc9795f4ec7b0b7a462fa4ecaf12323c57c9f08f3064bc2bec193e40830ebd8ab57c5ed6f05ed5f684b1857d7b5f49193b1ac6f1c404f8e2aaafe2ce97897ac21551c4ba9615bc2ce468c2afaafad6598ae9551261832769b96e2baa0857450aaab582b65bd812ea4797f48c11a24c24c37ad6ae97557c56cd68e4981524c2afa7489781ad6b3cc3cc548beb02575492ae2faaf830a5096757caba1212a2ea5bd492d62d648d5d09d116af8b589f2fe4986bd5d11357c1d259d5f0ecf7057d7d2ca5757b2c62ba5fd3b15f17559c57d5d2feb58d63781223a4b5ade3789f0392ce4247495e0c2a12be96557d5b2b4c3))))
(br 121
(k 8 14 0x4fc4ec2849d8d896616748ccb58c048b62a0ac6c5830c3eaaa2aa30c65ac65d57b0cdac6595431632aab58cd82aabd902848b2b1e5ac1543e8a112abaaae678181655571575945f46bd8531e655552645bc204cf16b27cb28b59862ae58cc796b24658aea2c62c6aba726b830ca116b16e14250c2c4468d66789b0a71362346f16b16e9f9a61a66581bc6794322c33c6f06f2dc528b795d2348b13ec588d16eb78c316f2bc66d3f15727c554a526c116b8834c8b57430c6f08b06f2cc6b070cb4aba55caa8831ac9f5ac11a578b199e2d64f8aeaae2c6b4a766b84184f85b8a513e379ae759821572c6788abad60b95f4b595734c18eab8caac69b82bd7516f34d410b584989931c5786396e11a61a82ae807531c556555513b0b8aaaca85c5555ac5c4654f12d617269afa1814ecb5a4611aae8b78c196f59cab8aeb1a2deb18be9955d54135ce9)
(br 103
(k 9 15 0x42413e2eac212a294638368558b71815f45d06d29422c242458ba1b41223792ac48ae24257442890a121164ecaf8de0a522c4f0b90de2ba3e92a468428b1ac2978879690d35f422c55abe589c62d20de578b58fa0da2a50909f12a2d61546d30422c438955f417b224ca8bd9952545518542458ca48faba82a9092462dcca8a1b1e9c8bd8c78a94c43e9092da07b2daad859c48d631f54918f0fa66d5765463c4c5751ad42415e30d310aaace6bd656c5095f42ceba8fa5b4710b6b0e1a9594554abafa848b2884aae56d954e42beb29ad32a35aaa96d2ea4c4654b296d24485204614555ad2e22d65049c809ad8aaa9895706bd5f614ad8b383d8e4a82268a1555095f41262d6a0b0a488b59570be86d35ad2ac6c0838863cc2b6230a48a8218eb59870d78da2f663cd68598bd8b1abe56c71615b132284861cb590956c42557605650be98155c0cb5bcb2b624e4ab8d8ad610ac6aaa21258c48ab6ca932059244594c2a6205acb3614c69224c4710488de654c6a7232a171154992c41961232d6204f72cc4e51b24485095162214c102155715b4e48108157c54a124684088716b157654438aa1624e4254c106559b5c497aea3e8ba955165163182b5aae9885d41a166d752a5571d557c1ec27d915542ce5d5b930264565424212c889cb2a5a44e56530252491174f1)
(k 9 15 0x5fcaf857d3b2d65bc6f1671832e2ad8ad8ada465883e8b6902af8b8ad615248456cb5941614b88ea29208f0faa49622da468b6b5a17d56cb5b0a2c62c6c196d5c4c10c0afa554b78c68c195b4255f05f96f18d57d852e2b58ad8aaa1e0d6af83597eb195726457c6b45fd230c3a46c2ab6123594c1ace9c9e26b8ad8b715707d56cb1afa3364ec2ce5c59f06f584ba97127d7f56c5fd6348c55cb195d5045c4302adb0a5756b19b2b658c574c2ad64ed5505f4bf8bb60dab09b336b18aea761662eac281bcb359c2355d5ac6c46a587242adabe1a35ac2dcaa99b05948d5b035ad626c2e448ab65f8ba9832ae5ac6f0aa847ab6918ad8de2dc1bcae961162b5ade3362dab582a9362c25b4c298d1a1574911392eaad80f64d9265ac1ed5b2e55f0aaad6262be95e6982463d93226e3e8388996b42640e6478fabe8788afa4619b2beb58c0a464c84cafa22834e918b39261bc56cb723cbf85b868d7556c56d9b2f6af8ab84dabe4f8bda5e1822de2e22e4b6abeba8ad9856042beba9552de90ad63a98e748ab95f15b5d4554baad60715f4b596232ceb))))))))
(br 118
(br 170
(br 156
(br 104
(br 151
(k 7 11 0x59d8b0cb176b996334a5d4a50da14a4e8b997730eac8a9973654bf18959cbf30e2c6af9530cb18e14a5fae62cebb9062e614a30eac9952fc798d289d5dc8d07584e8eb16415e718dec58bc97f4ec6382bd3b5dc1b95cd9931e3165cd6718e2e64ed772ed0f0579e50af274639221634ec22c619e63ac6389daee528b1863ccb5cc4ed870cb5dd591692f258cbb89d654f1)
(k 9 15 0x4ec2757b30c469412a6336bb8c498f0adadabb8559c21522ad5f0c31521f4951d131214115f664ab2a4504745533c419ea0865aee4394a2da13a708a086658f54c43d77294a35d40a0aea61ccf66c2a64883588f0c743c8f94ac48c694118d54c244634a56242a652aea388dd8c10cdafe8d8af5dc50414a79b122362bc505755dc3bd53274624528488c894a384d69936645798719318a3857563c15209d31cab17a30c116678c3089089274ab7945b9221bb3a2c682bd8d63c30ee89636447b422c57b1a18e8d891ac6c48bb941312ba94a0c3274664b48a0aea634a9384950cb18f2ec66cab19909d5b466d755043044e97557c5d4c30cf16e2bc61879879b365589198b3365b4bb0c6922304274a518d3c4cb061a46adb121d167443c32c9d10f2ec1e2c695ee78b6857b1ad58b490f1e2ba9635dc8759c54c18d2f4a333c538c754c4389d851afe59cb98bd97357c5ed7730c54cbb96e8788d8cf85b94614667828d3b6fc2955f2ee6188d8af25443c6644eb3a2ea19ec697a2e6c7aa62ee2eeb990e78828ccf0458a31768798613a2eca70a32dc8d0590cf47c46c37646cbdb7e1c2c3a8659c695735dc6ecc397b06b5fcbb8bbae610e1ad5f30c5a46749d03bd872742f51b6343bc3bcc7b1acc8ce9ad0cf31edd9b5332baaa655ab210e1732cecda822ce235770a913a618618b18c32ea12a2bd7b5dc2eab3a8219948c2ac2ac8d17730c2ad9b59d8929418d275670c366427460830d99294274c75b55f0a50b693a29454986ca86344e97518d2eacc94aa98af96313b2740c16fca513aa982746091abb856ca99672e657cbb93a2bc59cbf9730a35dcbd8da2a62a64eaea58cc3564bf))
(br 112
(k 8 15 0x5e81ab2ac6b0ab5ccad93a2ce156ba89d2a49504bd3b05eab2bd93a2b24885ed752a4a701acab25474af60f62ac5ecab2555925e538918a99773a55b27423c2ac5394105ec7b275672545192f2a44bc5d47594e12a5594a638758bbab613a618bd1565b859cc70aeab630ce91d517b3a46192f2ce4a868454c57af630ce92f4b50b484a956ba8b184788b4bc538408a70c58579565edd52ba4aaea5a823cab14e2d4a533c2be2be58d2f2945184897a1752bc5e82bc7910e4ea4612221c5d4791530332d699d115672ba3c81023f93359c87274519566585e49125e59c2f29782bd7d17d684ca92a5a8748a31a51e5990bdb4aac84a830c790e89cd1e5536645eaea17d18f61c6ad770c758c2bc618c73a41d66acb55d5a1574c5)
(br 113
(k 8 12 0x15e5a83a4b396aaf85aaa615e9785a85196724c979521564bca995f32c12a21c519750cd93632c32c914bcf10a52da5a8ab2f428c58c952445187d08312a579e22a41671bcbb88d88b6341a5753c45494a1090cdaee4257528c61c1e4a50a558c2950915eb38c686594a1e42a64898d22c2c6b395e6545dcb3ada9796a07915e424b52accf0f10d6ace17b5d421d671d25e8a9167074922654b55757708714a10e57d6762417aac8e954c1bc6389b17d199294295751731e2d285296a06b0de5a9225e8704a51b426ca94bcc1)
(k 9 14 0x3a825446c60aba4884893616e30cb684ab2a5796a27412e1e49116a6282d48918630425c5fab216d26c692f42ac4381e4ab10eac92f1530652be54c9f18e5dcaf17e30d6702457759cab2eaae826446ab24bc2ad5d146628af8ac899aea3c8871464bc5f94a2ee08921c2be5ddad424c498f754d6ada43902ba82be1568f90e28c8108f98d21c47c6255f2455d11f04eb7e9184e9632362ac8131643aee084b5a99b1e57ace0871226542fa5b5d52ea529029784082ee40a1215e529862dcbf2d413ec79771bf04eb7e55abe0ab54c9718f2ee1823c4ac8b557c30c9157c66d8d15f63c57d1f15927448956122274f10488fe5aaeeb390e2a62a65dd2318627ca30b393a5cc6ac59d8b1755cca996a1826643e8c68c6916489753c412e5385a97616ad5ac69784bc4f8448a521c54c9b0529026193a13a34854cc697b274275752c6ac814a61887274b52fcbd32c29c4ed0f1560551525397a0ac92228cf132c152538789964c83c432c832f4a505586d0bb2be84956c68792c6156ba9520790b3999634baa12549465f82a50f1e22ac2ac5188b1765f92a08b0bd5644ed2f29c234789962ac664bf30446c54cbd82a45f15721d9b28c146ba9c1294872da1c50915e519021462bd5d04388b2944897ab399608129454ca708114e48a5e11619b08d4ecbbb5a10eb3a12212618848816545ec17b2a479184a52fc4a96a109574cc85182ad9b16a2fca91772559115361d912123aacc8ccafa2125a828ccd977244578c357428c28d5d16ab6ace21e1e4654b517e978c787d19930e1e4664bf2f252854ca317e8495d5d4254368c10665a53aa5d4953c4304bf0155a512a1f4349e25d43c46d2f559314cf))))
(br 174
(br 157
(k 9 15 0x35435412e6a8368a3304bdb3e848688d51a41366a8b55b45b4cc86a8870bf15eca8e49a130ccc9a215648c1bcbf0cf28c5a4bb8a32f6b68688a12da619822da0d55b4af1865a82225a99d1e4b49993627082ec1aa67b1a31a61a4631a50850aee30e0953558d1b13441766a8c319e1c660aee5585a57731a31acc851b627082ee634cf1c6d09b12d4910619c226419d6649d17b31a579aa17e28cc1425671713761992fc1bb634c5b32509715ac34abb8c7a462ce2e2848b4b5abd8d59690c5424e11a12ce31663c44ada33eb8b9e1122f64ab1a2d24e8a71562847b2fc538ab1422757709b16e29c8d0b715628c408b4999284c5174112b696b0a15dcbd9690a15c4d567454c30eb48a1354d083545d664bcb8a0892bc4a85b8bd95e2f64d84d9126a82dcc69365ab6217e1b451969057863ccf28c8d1862f2e9822d8b2246f12315e79833662cc791a9185f8c32246282fc893549b0d8ba61127192308932428caf5dc5e42ce57b6233a6c59f5ecc133430c112274d509d3256d0469922f62fc15e718bf2d56d3042f25a92218616e15e15e57da130cb513a7082bcc317e0a3234a98af08d2dc29ce319b2f261cbd986378578bb16e2be6186a861af62f62245a91a5f9361762bc23c1fcaf2d4f308717b21e2d4af08738c3bca71462dc146578ef30c11a5783794229c4e8a32fd77334e9)
(br 153
(k 9 14 0x62cdf99a4fb2e5f85f9716ac2fc304df93ecd9af1ab04d9825faf619a3056f05b8609ab335ad04f98e32dbb63c5ec3858b09b0d798e70b1e1af62cc48d7b1e66aeaa982759f0af19927433e5ab12b6815ec4857b1e376376cc98e4882edbb18f32cc586895b31619963cc4996e78dd98931c9d59c17d2da4d8872fcc118f05fb326a8e108909b31e658509c20f26396a31e624c15d463c5c4c7afe0ddb1ece93a17631c558bf7e46ecbdbc24eb1231e0f62ce63d89050b1e6a8925784d84d91e0c6354356458de5f84d95e0aa17e3793e608bf98b19b63cbe8628bd912d88d79bb18f6ac63d9b68433e3d96d19b2ae5edaf316c4aea66a4616e2d4578508ab16a5ec32d8b0b5192b6aea10e192284e930416d32cc595e2ea708c59ab1bb62448c6b58b18f6ad992742ac2346a95e30cc159c54c63d671890ddacec795e09f30c2ac918af0af32c4f97b234c117d167156182bdb124e82ac9d03d9564a84a9920f25f4a98c5ae26244a96a15e15e6246f18931651942ba99a798156c78c317eb383125a8c92dc619d211e27c1e45f8b39564e84489f1752f4c93342fc648ab0e936248865865c2bd8f624274d53342bc5f9d2f0844ca106a85f996196618e159c3851327474b32c685a82bc9d59c15eb39821231922ac9d0b53857501e4ab15e2846249d6ac3425a8c95d42846849d304cd3cd6b)
(br 155
(k 9 18 0x988d52748483ac1e4c73124e9b10eb16a30c870c498e5ed090892fd7505dc6393a424e117b212316af86fc3488498626cd548cbf67c624618c11770c35eca998b4c415e58c6098627417631d7717730c9165416abd89d031cb70b530d7756ce13a409d384a98b7af66185ec5dabe54cbf05d96e2be608b517a71a263165ec2f6a9b3a3320bb5dd636c454cd5065cce99f17ec499d1365bab662c62cf3156bb85d8d5ac61895dd5b1ab5fc1565fb169183cd8b63c6ac2ac91b16af862c245ab62431cd8b3a156c69712f231e43cc5aea2d55373c18667c30d630ab13ec5abe07b56c1c227c5aab6618eb09f0f60af1975d5b1312674c35ec27d8b0d7b126c42f5750234bf29d8b17b17ad5956bb8508b513e7985d5af19d0cfb32ba85dcc7976c482acbf5fdab0ceaeead8625ab34a6b4ca98f0d5b76ce8c4b1abd84f88d1e6c5a4615b316d69ab0cc98ace865cd798f625bb0558f258c538c116a1564fb6233a63d7554c490ce855b620bd2ac778bb09f3cc304eb62d770bb1b118213eccb16af8618e5855ba217a2443055f0bb3565b8578f6ce8745750ab2ea578c16c461cd8853b3a65cc35dc17f4245dccfaea63cbb05db62d5a46bd831ad8aee2ead699558c30eb4835ac3ad2bd9990c5b32ba9bb1633320bd95646982316665756c5536d437e5f8ba95305aaea2e82fd533545dcc10cf8bf5d57b2ac18e3d8bf04397e27c5391617e0af6c4c49aa17e6084f94e15b27cc726c27c6a8c697e5da460bf18e3842fd7b16a5586393eaf811a4d89d08d284bb0ab9764f8b79567982add309191e2bc5ecbb8cfaae5fc9f2ec55cafb7e14ecb89185a92326cbd85f8af44d6f03a5b15dcba99f56cc366ccd)
(br 160
(k 8 17 0x1751133546ec6596b392c5891b12634bb97e196ba9a21aa74859da12ea648185893842eab6834444adace86174419d2fd0f09b31c674c91c23c8638649131d2cea621751e631c31c284f359ce16640e20e35d4c49022256d17531a384c48c20b595ec2b620bf196ba82ad7530a7081c6b68cb5d42fcba9aa1c27485a3c8638c919e384550c38658790bf58c8db623885bcc316b1ab54cc73a5312d42d42d6c79770a116a2ad5f32c70829ccb16b354c30951422f42d65089515e6a99e0afb1666cbbb3a0e2d885dc918cf62c62ccb336c48d88b1b125a85086598b35666d9d35416a6a8449a23846842adb111f664cb5ad672445acb39750b399626c5f83c91305cd9d67cc69572fc9d04e9922446392a12a0bf6749d224d5059ccb1864e8c938509)
(k 9 15 0xab8e9725770b3a4632431d63177154c1074aee27c2fe658e9724b52c6c49771d220418257cb51e435aba8bb8cd963624c12242d48d17b0791773046ac60abe312b196a6a8d11751a1304c90e0af65cc5ccb1abe2ea58caf8df8bb59d232756d0b70c4aea918ab17766c196c48c72eacc85b8ab57c5d4749892d4e119b05e55b66c33d6362413a5d4bd8c162408d3059b1751d367d8955c66cb3afe182b98ba97d0e899f6257f19d33ebd8d58bf9736659556cb1a4633a3126b4cebc236a784d6aea1ab2ae4e866d232f6bab92284c39ad744e099d2f2684790654bc84d992ad95e16a324225895d5b11ad18d5fc16a6a8578e92342fc624b525448ca76c466d7558c2dc6486491a1573249f09f0c928c578a7136918619422acc15dc2ee5fc3a57b6ac5ec60b36332304bf860b62b98356c4b5a1361365ab62b1abe66809b3045e996a982d418263c6349d2ac2fcb796a658e354c3620b76c44caa65a8c10b55accf44ccf8be87093a0bf362222578ca9b1304bfaee5aace2a61a158c31c4faa61362dea99632d66196a16a5f9d21b12aebb8c6ac636213a09513a64b5a35e14246d8d1ab5ecc58c596f665bb0d6b0e6658f03a99260b3a1862d42fc9f0ef13e2fcc93a55333531)))))
(br 132
(br 157
(k 9 14 0xe30a933cc918a05c4a714205529ca966ccf2646182d451aae30d9f19f61d7119166436266d9f5ec1575c591171171645c119f0b8b3e4bb0a2d217f57c30d6b6345fcb59712f6cfb326a8204b517b0ceaf6af97715f0bdabecc9771332dd7f3545a4cc8a7315ad2fc08d2fc5285f93233a5084c98a0a1264b50a30ef2fcc133c14631a5b9922ec264b50ab90e609c617b2bc2bc2bc4b8bb6340c3675992ae4e97e1ad1865f9712d4d559c19e2fe1c64497b664c1063446932c88c6aa611a7657b1866486956931a0bf63461caf66417e5fd992745fc618cf24431a558c913a13a5faf66a8c689d385590d6986564102618bd99725430c89664225710d691a14e1c95ec7b66c5d0a735a3842a5912ae2d2b8aee1526645a489179152bd8b48d699d5ec675575c4c10284c33045ed537141365ec2f6b891a0bf28c53912246549821861ec5b889255b10a535a136cc84d8448a5664d697e17b234528c897b2fc5a84d8b7225710b715e1672f6619992fc95354cd)
(br 153
(k 9 17 0x3bc4193e2da5584f8b72ce0ab05b5c49f1aa13e4385596e6697e17e2ce4382e26685b84e93ebd84496a5f9aa1423144a99204fb125d4a1384c309f09d2ac16e8985590e226156ac93e2e66186a84e8c127c5b8c32fd9909f15909f334ba9561412dc6186693e5fae216f2fe558b990e30c16a5b85a9865f89f31ec2996b58508304f15c45597b26c112ba96a2541ec5ed890bb59cab942668518b88d69715d46085d8ab16e18246b1e6698a2f62ec5598e12a09b5d4cd0cd284c902d4624cd15ecd84f8af63c9b0b5b1e332b7ab259cd50831560ab33e63d6b5d45c443ade2deac877825c872bd6732cf30c31752bc2d613a265892fc6fcb596767c2d6c284ab3263d7535422c07b2bc4f94214247986186558508c792a5d85c4c32f62de5d93613e1755ecc497126c4a98e0c4af621cd68abae2468c4847aea12a4398635438abd9712da55c9f2fccd07f07f21c31e438c78875d4af0b395e518614c7aea4f85d48918214a2c85a85d1715d48133419a6a89f1ad21c2244f88b10216a439865f9969180cd2845d4c930c659de19a136564b696709b5d4b5874c6b2acc71de0cd2ace30ac8cd27ccb63c3bc31e6699630c2acb75bd53)
(br 155
(k 8 14 0x2bd5b0b50b55ed13005f29cab2542555b31c31cb715e04ab32ad82d4955ecc35d45642440ab1e431ea995f26c952e2ba98e12211664c9b09b5c41225792a5ecc309517b30cb717118b18548cad8c3ae2df8af96e5f9aa17715332412abb96a5ecab0648c12a65ecab18eaf85d8af2be63c2be4aaf62bea996e718664b897616f0a11fc2357b38caf0a72fd772ac2bc29cc705d91e31cf363c12a5387b03daee2acf327c63cb18c799962cbd96e05db5a0ef2ec5395b0a75bd7b5dcc309f2c609f2ec5583dab60ba35456c7b26cc717b2de2f656c6f1772de578bd95b27cb89862fe5bc66cabae21866255b06f15b1764faf62f65c5772fd2305f93622c26c66cbf27c2f65f85fb325583f9c62b65ecc318b2dc5c411a648c16646649517509240976af856cc309b31e3326193e2dc1364f94e18e23c1ec3595f27cab54ccd)
(k 9 17 0x634a10c7baa408956242e26084a85a86194266b1218d32c254b56c56702298219a648c512ad683f89f1c630c33418f6c58531a5a99e08130e30ad796a0408a12d4cf63d8944c132678264b896a65851992335910bb1c60549de2b2609c631410e579aa09529cc703f8c531ccd2ac28c31e16ed7aea156ac8c78c793e6685bade6382d45d4cd2ac3bcc918e2dce354c5c4334ef5ac2d4624c71aa09b2ec3124d96a16f1ec4f89b2ac2bcc48409765099a04d95e648a10a72ad593cd4317e095152295750ab1420da5f85f8558e2528508895d48f58cc694e33650aa60e219b38d7557c6356b44c312c69752ae518754704ba85dbaac4942b38312b385d88e389752fcb533c3260a559d7d31a614710dcb5a35e508890c5b724085b43503db5a614710712846b4897542fc35e4490e28d715d422659c6b47558f2e2ba902142c28c2922c499630a2945d4a114616a5485084a95630a2545d4a95acc30ab1865b84e9960ba9564a8baace639c21b12ae63455cc6b3a8984d88705384099626dd52d42d5710b528c63c5bcaf8bb6b4951912842842be5aca915338c5d92accaea025d752d4cb12a0bb5d4a159c2ec274cb2fcc90388892d42dc5d8af0c69965aa260cb29414a6596a16a23caf13ab382d5752e24d862cb996b5c4225990b3844ad6cc93a0b52ea3c89d614bf04b8ceb32ba8af9671165ac1fcb72fc9535541))))
(br 180
(br 157
(k 8 14 0xb544417e3cc3cce12a4174c8aee33c71aee70b3a6689793631e0c9384c7b3a1c266b1a1b12ee7096ac380628469363c99a1c2c6829cc916e2ec5fa5e2eb3acc825e688e30b533d1158c15e7989b0911992858d16a12a03c98650b3233255833ca117e2dd631870b54bc0a1704592e216e4a8f2186b19362e22545dca131a1de4d8b52bccd354152ce85a9aa8d8332c2b7230a5fd7b17f1427984d9a56543cc665b90bd6956d16d5dc30c4d8dc8f367c22418644b7211226cf374c136e98e98ef175770a92e233e5e5b10d897f30d635ec3cc1b49b1aa1debb9631992ee5c4bd8cd97758cc348ccd0912d4c1)
(br 153
(k 8 12 0xaa548384a96345b4688a91c2c484882858d22cd50cd12f624798d6b1a1ad63c689aa664af066b1a654b585ba6e324334334b58b68d16758d63c6342dac69862d413e4a971334d50a10cd4dc15666b1e15e648284d51c25a9e6c3832463c81754d68508bd0c798ad69c21ad3240c5a5ea9992709370e10eb12f5cc21cef32468b1e548d7854ada34463c6cc66d6d754254d12f6c798754da131266dad71437e6cdc55c4564a986e5d50ef2e6d6b1e26eb898a2f617b63dad1a232e5fcc78abb66b8b4a66aea05b8ef13e648ba9594dd5316f48c196a9b1e33465a462d65d4c309f10ecd86f33585564b58cb32a2d52f06f25ec783352332a564cd92f26db92a61e58f14632a5b52f17e055ab2c7aea26225e4896a17e9b84bc9b17e6498e0870cb5b567146142136314a90875c46899a1525b4caa5e2da665593ccc1)
(k 9 14 0x159664628236c697a2d5bb1b112f0cb18733cb56242d4bf58c31ece82dd9d61c47cc68d68c58a16ec8b0cf61c29c29cbf16a26c33c30c4d97e50ac6c499a11b3c4b187159d334c9032ca1112228550b3ae26486d1711922ce5e96a0da0a12f56319d5c4cd30465444c1dea9aea17554d6d16b18297889b2a5485e971564c5b5e66cea8d797b2f45cc6bd532eed684f8ef0892f6b99821771d64f85d99e1365b84d9aac38bb9ad58ccd02f42f487564c10d10a9aea54ada02dc7b18eba92a70844cc1244192c3989187122284d50f317b5aca984384f992bb8d55d432427c87304cd2ac16e688ac98e15e5d4c916d30431cd505ed750953545ecc1564cf0ab0872242242ad6b2ee67af62f2a9864ae211297aea0c92dc324cf61c31c5eca716eb199a788df8d52a60c495e35aba8baaa658ccd12419abb82bccd6242a5950ba85e99a385776b43357111f0ba99267aa6da8304eb1871d6a98caad6978d69710459ad17aba8af0cf58ce10d699e25e71ada067aa62e6d69715d46a9890d535a625633359b2d5431ad0cd62cb18bab1e05bcaf50dad1933ac304645710cd5d58b2c617e61c2dc6b4d8b0e36ac48d518258ccd06c4cd0dab5aed95619a61aeabdaee0c75d418eba96a30462c2ecc4af631256d710af1bb30432ebd8bb5d45d58b5dccd48c30c4f8bf18e22609b56c75ab26086a8c12264880ef5d46392a7095217e5a831a558c3936c595b19337e61c6fd7705597ec5a1e0bb8fe558a70ab31c5bb5e2f62b64f98b3bc31c718a719965c6ed8d63ccd54d37)))
(br 120
(br 186
(k 9 17 0x344634649c617a6382f5b133cb6af26696a744ac82f4ab344c48f2b62224156cdb22c783558f0cf5dccd867833db12f2cd829466b62bb9892f479af615933c33667b123161e6cd9890ab3120cd6257b33d8f0ab35e3acc38d8b3637e644c48e8b62bdaee0c7334334e304494611231e4a99a67aa6ea80f64a8893422f6bc844b12668638a70cf9e663c67867b7ebdab205eab2bdada1d604798a4099a3124a96ad6862471b1e16e189334ab31c2de669593cc0d5335a505acbd8f666b1e089335d10b521c31d5933d710d50bc95652852ba21d12c6c499a0cb6256d19b35a5ec6ecbc8bdb5ec9866b6235ec285ecc90a57459d17b2cec486cca52b25b46bd896342f6744a761d5316d0c92c65e4cd1872f6e88e8ae2192be8cc9ad36a2f6d9ab22ce5b4bc84a8cd744b1b12798bc8c499a1672e6c4ba23a2658a997316f3ad594bc31a31ad89b579419a1b1335af6ec5ecd8ac6c4852865dcd625d10edb360c3156658b1b6a67ca7564674da8cb9870c366dd11bb3a2c4adabba920cf0871925a8224b538c624d50a33456d0e30bf09533c718d598e3982d4710f26a85f8618b535462c146c6956678d78ab31c890c727ca50648d50c917a59c292c69aa28c9d1ad3aa2a6a496ab6996a0826c54cbf1a23cc2fcc30a99827194a1863623a2a48ceae234a315ad5dc5ec2dc5faa627d890b78bf15e23cc313ecd85ecb763c2dc438ad93e22c66ca98bd9862dc9b57c30cc589b18e7999a1533ac27d9b56537)
(br 216
(k 9 15 0xc6912b39a22ce678cb1a51966289796a196614548979a218d32c1969796a5ebca19d0652dd8d16a6a9221670b54bcc105a9825b85a97a2ee2f617e5aace1e65ac9da5e0a92659133c19d225671d5644979a234a34a5f92f12f634635e51131492fcb535431a978355132cebd8c69121aa4bc9f1412925aba252833c4ecd11ad052a76689aa1892544486a94aa4b1a6745ab2a0c74bc304bd0c11c6644c918a0b559c156b3b1a55c304116b396a6456f0d298d66cc8ac61e616ac6855aeec596b1675eccf0911323041532fab7baa0e25e822c7152446d912d42d4c532d310790cb46c27c4a89b98a5784a8b51220a486d29d6313e25416ed78a761c892360d217e5edfd1496343694e31a51822cd11fd5c4a52245e858d8d2d42ac1a48b23658c950d58902f49b5ec20c23c9f11621c0722923c93e4d94a10e65847cbb9461465b8368a49964f88f8369495dca714926c893040358f24d88f2945a89104593e0bf16aa486d19d15752571045a66244b707931c9b22416e2fc9b15604d912a4b124a85248913e244cb354cd)
(br 210
(k 8 12 0x1c616a25e99996312688b596e57c2bcf362456c9993b30c58d2f13327ccd11313756429d59324664cb16b18950cd10cb2f52f0cf0ab17a718b198e25e658f61964f93214a15f2ee65a262c631ae88c494a4c52f0cf1a232d591c44dc3cc5ed771710c35ed3b3345ed592622b2a189da5e6089989993e0d6bd8bb8c544c30c8998528463cb582455f2ee899960a19322444eca115b4dd5964418e6655913b33c950b8a6e2da9d8cfa822662e26653b654ac97e2b22eebd98902fc9535ac8a7632a6b45ad9105f936bdb3230e1369d8c39a1285710b89e62dc67a863826b4142c3ae29999a3164ec5cc9db322de35abb9365ac504b5b0a16f2e6998a0b1a58ccb4bcd5)
(k 9 16 0xd16245ec44982182b682e97b132489590cb0cb44c44c9904da262e8953221532544886189f3055917319b13632d6f316978aa1824c4ac8910539822244884a93212a648ca9522266282b2688e21e631c9918a1e631cc1136528aa355ed0bf2b20bda92071564a130c1c4524bd8b5a66b684489f294bf3542da5f87593b25e378ac8893225ecc323e1864bcf33442f42a62cec4ada65457d590a34bd491315045cc3f85e89b4bc5cc7993e25e5fa666593a16e3149785b8c52d64f8c396305ec6586a508758c32ae2bebd887ac644a922b657cb197b4dd89030d5726c2beaba9243c4885f9492c62bc6543cd3b2757b0a98f26384d8c7196979aa17b0c317a4d8579e69d8a98c313e9b8bd8c31120792945b8873ac1427593e13e294bd9462beaba926099a1590e099a2492a2c633259c97a92b39162bd9b0a12ac8d97b33c2625244496a13e2d4910bd0b54c4a132c29432ca497b59cd105086d19419430cd10da4485792a46c18416a308ce46c27c8b194369420d25ec9513a0ab87b255d538226ecc8c385b8cb58c2949d524890d4332509a10da1a244813e4497e4e8ba66b120c9254244988c318e2622625a99629413a124bd33215e2d45289d52446c95335897642f42f531095095564c90af31c2446482d53b1ad4c44c5892f40d69d952678bb8c895954c59d893449908dab20b72245599a2bc5a85f94a5b40b59965585ad5930c564bf1590893b22ca76cc8244cf1732fc952842fc2f65299116d2bcd130a3a25b5c10af17e18e2fc95133615a11a40d25f83499a30eb386694226612a50b32c485b59909993b6649509d2ce2fc2661129d97e529a22b2255856742945dd6d16315f22659d6d15f2ee1875dcafb5e5b4cd7042da61dc12c6ca8b38cd17f654655732f6336b6b320a158c57822c71664b68cc93aac82accd8cb59c2bd1305b93613a658bd92a1865ec658ab284cd625493558d))))
(br 186
(br 102
(br 155
(k 9 15 0x1561bf2acd8b3a1632dcc999b52426c354ab0ab3363db5a1362ac778ed8f6bd85f80f6cfaf614e5f9564f83543db361761ec5c4a75ec314bdab66185597b0bf15617ecd93e17611e2f57b2c63325ed5b30d5f0286638a75dc6a85393327cab06ac7b176bb96ec78cd9890ab8d7adecd9935c41fc7798b13ebb8254b513e2adad3321762acc5b1e7982f61749b27c1e4bb08313656c2f65dd8f6ec32ebd95b18acf8f60952ec5098b11e27c4d9e613619b2b63d95e778348bdb125dc56c5dc6b17b3364d8bb27cbf0cfaf657c6ac29d7b5dcc59890bd93327cbf2ac66458d892b61336257b1ad57c292cd853af656d770cdb3e2f6bbae261a4633237e5f8ef62cd797b30eb886fcbf0c30f617e4f9decd8bd9913266755f0779715ec6c58b3266457719d3223a2bc8ceab236acc8ef63c15663db119b0a717ac9b6a6bc745ab18b2b6ccb1230e081186cdaf2044b62bd8bd98a2eec7b3a64c2fc77b166241e64a89d112ccb5a193564c88e59bf6c4e89991593a2cd8d8b1e16a2a5ad0e8b6a6c4d69ab3326bd8963553)
(br 153
(k 8 16 0xbf4bc5c5232f62462e2b592f1a216a2accd9236b41aab88354bf2245e83c8674795c4a5067d711e4b51533426bd5316e5a96b0b52841423d95648ca974416a5b92312327c35e5ed5313e5fb762d833655ade32e2e6d6a5e312b397117d0d6afab386acc5ba2b8a4617a37eb8ad64384bcbf0c31a12f65f830cbf6bd530c892a50854daf0c49522557b17a1af2ce5ed892a67454948c5f4b58bdb121a1744c4aa60f654d492ac095366a9b426e4305591a5625ad27435a978bd0509e630d710c9a5e186c68639de15661cc697e17ec599113ea985ec2a4a13cd7d17b0a15c56b32435e3246a9e635e136314b54bc6bd530c927c13eea86a9895c4a112f16e18eb5a1e2a615ec482b8cd9531ec8f171354342a993e558c49ad07b3bc754d699615e27c479761361923d8cb0bd2da5598e31227d7148d8f)
(k 9 16 0xd089f1773cc6a863cf36242a4224408a93cc12a3c8890b98f65499ed68bb8bb8d7b12c7ae21716d56b09515212a3c881054b1e28440baa1b16bcd697a9785b8d797336a624c8b1e30e6b4b9af25c5530c78f61b11ec419795ec63d530378cf22c4da5e0bd1ec519ad1164f82f24da5e1ad1eccf31c6b4bb0bd95e0c522ccf17679827c3d8f363c43ae2cd83ad6f15333c33c9f15316f2a63d83dae2798a9ad63c2744bc9a13222da4f87089f1ab322a985e5ad1795cd7b1ec0cf1ed7317354d9b0811a22a450953182c4b1e09f09d0f227c9529c63c4f97a13eb684389d1f3336c7867af63daee2e26a95635a35a7985d8558b504ab5abd99ec796b021cbb1af1ed8f18f26d2f17b16ab88c786bccd8c8af6ea8e6ae231ed68f6bb83d86790628c5b8538b726c12ab795619e5aaa612a5ec18e5389575431c3cb5a0792543b8831365a8c78ef5c4067254a72ac9f171354c91770cf92f336ccafa54c5cc664326e6b7ed795b16d6accbb1215648dad1e4a52a433c8917b2541e41e4a5152918cd97709548c870890f22945ccd7b129197b0a554cbf27421c2249d1532541e42fd532950f03a952294ab05d10e2ee4e8c49b533a4a86745b294a17443622a444b123366b5871b535a625972d42d456d890cf30e19e8782d90f1426186197e0b530d9b16d13a13e2f666c7b50cab5dc17d50c59d892d4f30ce999336ac8f0b5a332e88c6b6218d6bc5ddb10a12758954c6fc5f5570dfafacd8bdab635a7455317b15632ce89b10cf54cadb1291b762f656c6e5590ce9ad5ddd13323323aa5ed93211635530978556657d0bbba26358704f98248c14e2a9525ed710bd8ea14e3e84a952d88b896a648a98c68918b57359b0bf24643d891d1054993735b9197624d6aee18d5dc33cbd923625b158c4bc5ec1e4b51532aca55e549)))
(br 90
(k 9 14 0x648890e31894ccc12f433cd68e320419ed695210e644bc85119128205533ca9224266c4982ea82a4a9912e88c138a6b4c68dc9d15e59b1b9089634d6844987745770f099633c6a80d5225f16ecbc86a93a60881152c4a920c238c26629cc10d08a14cc538f21aa7485e4790c2a0b0a1420e20cb1c4550cf1b4c10a1b62408c691208132c6c489184bd0790ab63c1aa5fa6e0a13540de3ca663044ccbd74438c67a860625f5415c41e45c4185892242a8508bf09b32c638cf1c438c619d21f91636c459cb1b7244b1a1823cc182c4a46336978312d79936d4c6aa636a2f66accdb72336e8aeeb68c4833c71304da98d19b31ae4afaa48a4823c9799e7195252879855855abe0f6979c625e0c21e4950a4af65ac03517c790e65594e0950e20832f4a49851843caf67498e0f21411e4a929204ab622c82bc95184388a10f27498635a1c4152ea9b125454ca10ab0796b43723c8a90c21c5851852854101648b2a54933c6c4c281e58525408b4bc81266255ad314e1)
(k 9 15 0x9997e1aa4f8ab0bd14913e5f85e95650c2dcbb8ab1869baf62ae17e999963547989b0cb5dd490a317e638748da136665d526e146b88bd48ca5064aa624625e658a997e1964f8918c92f59903894a1965eb1219618e5f8c7af66888059b06ab5acc9773721aa58c35448ccb27448c65963295895245ec524c950d6d06758754cb99772f61775ec87ac60da8d15ed6d0e92da648718c70893244f97a17a5c4a150c18e658a19765ac50ceb4bc2f42ee5e9d6186cc8558cd9773ac56c5598e4489f4dc13a688a9b763242ad8f0b7a5e5aca98a98bd9a2c78a999633e63c628639964fb3209b2dc324c33a42ac718c70892f66489f1965ea66ac82ac2ac5ec5b97e55c10e16e5f8a31cc44a82689230bd8a331a0c7224c8923504ab157059c672ad411765f99e52814a2f6a497e29c6499e19e6285f859cbf18a295910a516b2fd7b192688638c917b2ace35b4282638a08a730c2262d6a081bd371464a9865082d6439a210e538b59422d64a84dd7718f0ef0f363c9509533c27c77aa6bd853861942b58f60834bc57c254a10974bcb71461424bcc313e7599207b1924a8a317b29c2d65384a97b146509861465e85094133d230c313a07d30c87005f1e47b3bcc70c72dc2ee378a1863a827799218e0f26499e19e28cc325431ca50a52f4ab384a9)))
(br 102
(br 198
(br 116
(k 8 14 0x11a5f85ec8d08d66cc4a6e3225d989274458c795e0b554c64a620b52f6ea8a150ccc89198f05db32af95309f16e15e61af69b92a0890d2188cc85abaa1a4490b5245ad089030b122a6c8864b624a830ca12446d05a8a50618b24ab6216a30863caf12322c184a10c717e4ea661a12a64bcc496a2d612a2d52f2a6d8a8617ecc85b89f1231ec2fc8b17b33261a6e5e827cbf0a130c5289516a0950af2d46114a0368c2618af2849b08316a15f2ee4f8cc99258cc494213e17e20cb18d25297618612a4f95f15f14a1924686492acc8324509e6578bb852abe1765bac6bd85d92316e043a462f64f8ca294bf27549)
(k 9 18 0x235991a12a41861423d93a186578cc9732ee4f864b0e27627d1b11218f050a62a988d88d6c5d1292bd92a17a344234a90a70fa2744d8893245d6740b19222c96a11a1165a95211a44809d26ecc862ec891023c910bf22461cb3973284b5b32988ca09f1942742551b2c609d156a488919b2be9bb321a43105297e14a5a89b887091ace4599633c5f8c308b1965eac646ca1032c892f4a493a0590725092a3083360f6bd8cb29c5eac617e6fd87046a922f59914346db104e9122fc558bd8ab2462fca512a0bf1561891a68830e9b8ce1562fc5093a0c31ac29c508f6b1816e2c85d2d49189b97e16a559165486a09d43c19e2924f9b1224bf09d13309f4dcbf2f4524cc84e8a73448d08d2541a24684692a5484a9561121124cc9b9525a85245e8ccb822d44a84a952189421085b8f0a462a65f9630b766430ccc827cbf04e8bf23c23ca1122254c31ac2c6538e312a186508f6bd82bebd89b8af27ca109f24427c5cc8d0d1274234951229197614928428421c4f97e44891010e5f91228549234cb0e317e2dc658bb07b1965785db0e152224552d41874dc9509f50c2544dca12bc14225432c911a23293a2d4ab0ef2868d892c4859cb597b2843765093a1b410f30d9901ad991169d97e6b4890778ce1768d89d1890bb95f645af0ab1ecab8274c315ecc9421862bc6909f16e0624d9124a807f295631165f816e31c26c8b0921b5b158cb513a30e58c5a8684af07b27432d63124ab9422be13ab396f09d5cc6256301ac61ac61964e88b2fc8966412a2846709b142224ab93a0da57992a484a82745092a5586c44a9562dd99244d5))
(k 9 14 0x4ab3a31e13a63cbdb0ec481949d304322b786fcc35ec13e67479156624c748c6c41e45eca109f2245ecb19022d8bd9891d64e83c98e5f8832dd7b1d64f8bd98609f30c9b09d13e5ccbb06193a13ac38bdac6326bcaa61533ad2f057c9b1d95ece909b15328c54c4f8a13acc1173061abebd9aa6484589f1895ec30c5cc9f17d33a33e58d895ed5f063ae6978ce8bd97327c59c5ed632b6c484d8c70fe22cd509d2c65e4cb54cbf05e58754c312a9af61961923557b1b15e55f2ac32aad8b3b36056d67275895ec59c6257b5cc6ec5ec6559b06393adfaae376376abab6be818edf8c35ec64abe10f62419ecaaf65fc5ccbd97f57d6348d4905f91217430c579d219143c30d573542fe55c2342dcc35ec519d23042245b45f85f85d93a2dd7b1562c9aadc838c5ecc31872fc2b661aae748c798b2e25f4bf97b67411a11acd9675ec33d2306b15717b58d2330c9788d8bd98644982378448c510f12228c2fc892f45586f2aebe97b48c23c879126183bd0f17ea9844a5e60851861aae1fc878a997b08929456c5391a1026297e0abafa5fcc30c35ec5da467485fd5707f1120fe5f9595ec55d713549b0bd91a12a2a4c90c928c25e5d92326c33c5b9061761aa678c3284f34ec54cbd95b2c62c65ed5f0186b7abe5f4b88b798e5ec496742be5c48d0ab16ec48c4aa630e5ec7993e2e8b797b0a50872fc30ca715e39e5b857d7b27c5917b15e2b64f8a716e38c5ec6197e378b79573cc5ec618b72a60f24f98e7486185ec9b57c26d230ddaf6a984d93e1862f6af9530912ae918de0c355cf330537))
(k 0 0 0x0))))))))
(br 174
(br 155
(br 102
(br 218
(k 9 16 0x2d2565a51095ec324116618af23430ca13a42b219723cceb2ab4854c8f2346484f9590c393e23448cbf2a62a66083d89f29c48caf17b2ee54cab654a1214564a9b761d6508c3a761f25dca9b16244ab24657cc5870a7632e61cc5aa6428376ccaa6d889195309b1562ed7730430ece953182bdad21d1109332b8b3a31e5dc5dc85564d88ab85cd77564c109f0af16e27c8d3a5a502664f982ac860aaebe98a09f5e45e5b12fe2e21536ad792e6186bf91613b1e627ce961c186186af9d25fd6313b0c33a4af15304a8a15fcf34fcb51732f655c55861afe0af2544481ac9f07b30c5ecab15e508b486194248b3a15e1565fc4ecaf1adaf0af05f861942b995327c2ec951714ec28430c9f13b2bd7b3a410e0d64f8ab2fc5b87489b2ed8b15334a57cb8862d9718b57c54d7b5a45c58723cd50cdae23165e55304ab16bb82d5772be0a16a438d79332a984289518aacbc2246246c7850abe0a15cd5919d5dda507912a12a6c5af316336564c55f41b11b49532575)
(k 9 16 0x2843242f26484f8ab284855d4244d886c5797141164f86189f1e4489d20c2245890a48f208b30ca115f1ab54d795d4b51731953542e22d5b10b9b3e332dd82d58b6c4acb2a32a35589704714cf8d29d2bc8a49b10e91a51e4c4827ce907913e4289122c2aca9a7e1865796af28ca0c11e42f264bc202c93665427c8932466c9997b0a9bc2708f0b2a508608af5a42664f97769485182c4bc2174a10a121417e5091206f2fc6184d9924e861c4513e48850838c619423d86192255862422559275a50f23123a43046b1a5182508578c317626cc923462c3053315e26c55830457a6650ad26ab3a0a116a5a5890f09425a48505798631616a5d9e62fa9d9d21696543525ab12e28cc8bb9c9266bb99b276acb3a5fc332ceaae13e3a5c51636c467474b12d285b8f315b30cbd8af8c31e63362a6ad9d2e9857d572a6d78ad91e0c954cabb160a156443c50b321a966cc9074992d8b3a1776645dc5f4516a4c4bca31233a6bc74aee2b23c8c91af5f5495d4694ca85d47911a0f2ac8a167411246b1218930e5ec8f189187674a11a533ac5ad20a238a654ba99217555da56a4285493549519916a3623056915719b2d2285c55e432a4ec665532f62a630457a662be54c998ab186e2ad2ce84ec7b0f316eec8ab0ccaae4f8468b7156609b10bf0c313e5a88d3a43cc9d89dab21e62ac5ed3b16ec787c99b18627d5f1992e2336ac84f982bbb3ad284a84f98255cd8afa0b52a6bc85e59b2ee2b2618bc93ed297d5d4c5))
(k 9 16 0x17232a4e8c13444241729f81822d5697153b109177675410c5abe4ed5767cd50c90a98bdabeab884a826a8c5863c5123c384c5847972a0823c9d5f41411e4e117b17ad483c9724e986508424a13242b60c35ec55b5e7098b2d46642d5a130a6292a2ee3242bc274c306193a759c22f262cd10618eb384b50b191e284ad8abb166a90eba8b79bb0c509f3557318d58c1692a6b98355731e11d35cdcf1736d5776ecab061ae619d4cd771a70c963c3257517ea9860891314eb0988ba99d5e5a52fa2ea648ce9aa18209d2fc55c4e84eb3a618bb95e6a8a995f38c0955d4c3175186559c2508ba83c8468a1156b9b4a2725f8c90e15f4c566c65cc28a98c55e457cc3860ae25e59d4ed590c11c616e5d8cd8bb2f66185d8c127c1426a8c318a5f82ac2444f976304758b566c66d6305d98638d7b1571a23858b57c1c6af8ac96ec7821ecd97b30c5a8688b498a7586a8c116a5faa68980ad1e4694a093a638c925430c911821762fc1e6ba98e428708c705d8af2144a992ca8638c11226284ecbf0952ec568bb95e0976a413e5791a186509226a85b93b13b2bc2dc54d5b31c2e4bb0b92fc09123cbb2b608f58d3b182122458af30c22c1161ec3c972244bb08f4ecf32d4e9))
(br 160
(br 90
(k 9 15 0x1131d5352142da972615732921c92b42b4799c11b12fa5a5b51aa5d419e2bd7703c99e79b0a16962433c7928463972b38da8745b5312ba9850284cf0cf5d433d855cd130a11c456857b12679692ea08f08b1566c5752d267b6a11e5d58509d8b1b62be96b16b6145ad890cf2d6ba84e956618c759ce106a432c32d8516b33d8b44d7306789f89530edab420b5bca2bc4a8796c4685871a916b1aa57db14fd850c7b0a58d8959c9106a8c4b5e1aa62467b165f8c496b0a996b08533dc562d130cf0cf08132dc91c632406d5496bc791726a8d799e47aea06ab4232c21dc95d41aa5d457ad654cc197e8f832dc50e29ad724146724cb1c6d08b95d419b68415ed09a95ac792d22445c9aa31e38c62cbb99635abaa720cf2e4718578b933658ccb11217238c4fcb199648b12b385c8458b91365f8448a48f26181e4c32dc3cc618852bc2d6619753244ec2bc4d96e718618af8a993e16357c3c96e0f261936186b598e74ada05f8bb96b30d973165b4e90619d2b38be86388f986748658cf2fc68474ace3884a84ab6209f31ce921469cb596916b11322c2d66ac8b59c33cb5a3616b3deb395e4fdb10b59861536c4b598e74b0a042b16615b105fac62dce969419730e67b3617d33691ace18708559c142b38e26781569face658c70853256b08b09190e30ccb2fc54c5acc33a40716356b1962d60f20e2458af33d670c73a58f71531)
(k 9 18 0x3851305ea4615e708624e130d6761447cb398e488b3a121920b3922c29a216731c614b71132ce619c24e8244284674b38f20ab44c51a120558972f567244cb0793122ce2b450a120c32849138409facec492268b0a3a832c2ce48821c9132cad056a2615e27463ace70828c89922306122b392a2fcd10e13a585192428156568bd0cb12a15752430c6599959d9d031d9959d85274e119d185274b90e49d12b45e81232e442ace3247258b23e658e90ab1862ce64843c63986578d090a6893ab688f99d30a5b4638518214a332c2545197612a63ace84aea09f2bc5ac754c2ae6c1857ada1872c633a57a461892bccb0b19232bd6d0af31d67048857ae62e65fa3e62c2d267c6397e44d6d0b90792b45a4950972442545f98e0ceb36b48c918e57ace848b388986151f2fc1922259d59d091d12263a2196d4ace0d49965087916725432d13674910c70af32c59c32c47a6615a8790e16713315e15eb399655a261c57253321e3c90e2be4db160cfb1618ec18f2478c1a3e10f33e7158b32433e43c8759c16b43c63b0618eb395e1772ce5785acaf43c0f25798e18464aea07f192cf98d424bf03928793e2669d8af2fc5b85798e7482ce2be59d9d2accb2456d274d5))
(br 100
(k 9 16 0x56c5a8b789f17e255832b23a42d466b8ab98ca8851825645f8cd5a5310b6b166a83a4b53145b4c5aea12a15e66448db13342fc6698210a748a113a3c2bd8bf66c274cb0cd199384a148cc3aee19ac1aea0c12ce3a4305b121413e30c12a61942c1aeab984e85dc9d5d460afa57c6046085599a07f334a10a109d13e2ac5099a14260ae60dac382fc9b09b3042fc2ad7b1c6284cd043ace5d8ac96732d5f3542ea3cc2dc4f84c4ad30d835cc59c748da8e91311d2caae6136c38b3afa1d2baaee26260d2306196d176748b68e159c36a3c9633355f2d5490bb1962eacd8668d504396a5d8eb0b50f616a6a96e1d64fb0609d10e3859f0668cb3558d04a93e75832cd513e5aad60ab2dc334e319632a5f8669b15d4334eb54c35a654254d518a5b58303ac9532a4f85b9aab58988952da35462aa607195a5b462b0626259c9519a5aad238a1963a45a875aea16a62ada17616a65aceafa7e1865dc5a8424214cd284254e965460c5090f0a15a4d51c502fccc9362accd3543324e8b52be74ada19a304354e902da49986af96aa485196d31436208e3358315f3a4b55e43bc5f8b518a0cd2bc3342acc32fcc79aa33c314b68849b11b52d46297966c36ad88c133abb8568c130c334e0866b6a17e2bcc32da6aad205f9aab485199ec385a8c15f41c61c6559aa0d52ac5b8cf2d435413cb530d5f59d3b)
(br 135
(k 8 13 0x1763a41852d4b49aa33cbf04ab4a1426a96918a195284664b8b4a5a59d2fa668564678bf21434a4e823cb9334d506a99a5a815e6659d334c50c516a05a88524cbf354e95b461469cce99a17e30c6796abc8ba8b39772546382eeba9861162262f6b3b022b612a284e15d45ec9dada67830d670af9632dce931cb51a209519910abb830c9193b2545d485654a10bbb3665430c9b6c49dac60795e587163624336438d7ac62da58d895d4b50e909192aba8748748955d4870795e44eafa66a922763544eca10ad93a1bb6bc6bd8f5d45b53b2d44cc5e4cd5a5530d12fe254bc8b516d314274579875ccba8654d105a98e7487498a17e12a13a5a98e15e62b0616d2d46885c8ad12a678d09a53157556c19ebe8ab15e30e5a97559d39)
(br 145
(k 9 14 0xb48b50b518f1163042849d3169985aae6668b78d7adaba8ce830c1a4af3546784a9c233a2ee2c6c1b6a664664fa8bf1762add160d750609aac48c184289516cb184aaeaca99a508ba895050b32332332b3aea624cd182be8b69312c62fa31235e312679c2509795d4af82bcd560c5d421caf2c62c66a858cd795e22d8917d2c62c6d78b6abe478aba626686a8bf10e0ad0ca578bbada57ccb0b18af32c6795f30c22421cb197e15e58cc494266856cc30c31162acad18e70ace5aa920bb2da17d306b394662895065ace5a9751951955a418a33d670af32c5f96a0b509518abb9752fc345836955b4e41463045a8c2849aee524c58d28b50b552455b066a827462cb535462ada18a5a4d12fc2d26a86957718730c5dc578c33bd9d0c3b3a678182d29993142fc4d8ab35433a36a31ee298a62c795a45aada1422da31a5096a17b69cd899d654bea92668c08e119a2c65f82f2cd9872d6618c3b2a1a95b4c6981354cf0b90b933c5f8cd0950770a61acb530ce119a08533433495654a10cf19931a668af8b199e5a858cb52fcd57d42bc314cf0c516a618654cf195344870bc99e3346a97e03595e618314ca99a1566a97e182334ef0c685798a6159b1aa6b42b59533dbb0798d519a578bb05b4c52345b4d530a67b1eb482ee28d393145a86c4d691a15a16a4a8c50ad2bc424a31826199e0bf2542bcb53357d59d3b)
(k 8 16 0x5ac6a8b59561aa2d66693e1aa3065bb4e13121d9b0cd31a18a2d40c16d4e298a66a62a98cca66212212694d50d52d46ecd285aaf2668354c1089212dd81566ab76668234bb8d5186dd96a0b933c628da8c53357959c2ee608714793341363c8af17730430421da72d4d55b53b0cf0d119e428951792da62a721962d259c59ccb16d5ccd516d13e668d3862ace16d5a4bd9aa9d95713b54c0c35b48498a2dabaa721822741b5334c08c135433495284bea920c09ad354bf033da15ac718618da8f246c2e4c16c56718f2d25e42e26aada6685b5732f64ecc189d865b02bc8da9d22a8cd17f1b1335790e93845fcc4adad5835581089b8a3a56d1c24e85b4c2af2c38cd8709ad69c354d899a5fc3358958d490d50d559c0ab23ce316e6686685d89359c60c21cbb126b697e10e16eb39969f84ec17e9d9d21d6baada5cd530cf16d3a4c18da8b91b52da438c30c336a70ace5d5392d55f))))))
(br 186
(br 160
(br 164
(k 8 14 0x618cf1aa06798635448d6718e529561d12c66a8c926c0bf54ca53ac2ce1920e25690a31ab1b7a6589783e8ab153116528619bd3ac5d9a21563acc902ee558fa428dd8ddaa666c458bb294cf0c30509862dc6791637633e31d9b06792a32463aa60ef3246390a558abac67095217e2ac2ec75852956688639c60ab3442accf0ad32c58c3f8c7354f10850bcb7a37a3c485167225d13256d0d512319e0cb6ed6703c99ea986bc9f996b1b6a05091f32dbd6145b8bf26c558eb1761360e21e4d530c59ccf0d50b3956679c61bb2ee3a2cd953392b391f32c3545d8e308b33c65ac635a3a4bc992b682b4a995631c116568a130c54ceb384b5)
(br 171
(k 7 13 0xb3b62724a1ae20b3b923897ada9790f90f20612d2eab6a5e4b911b0a11d5255b515a7096a2be18e6888f98603c9722ce4a96a12a9199e09f1160952e56733cbf0872266486489b91f0ef59cbc98611b254b398e28659c22cb996710ed799e709520bf1c6286678c30c359ca53c423e59c638e302d479146b399ecd8618618cf1712d5675ac0b559ccf2fc33267b1605f8daae25a8a359c59cbd32d09)
(br 169
(k 9 18 0x4e90a11317931e518fa548d56f433c46cc705599e2fc63855822cbf47c7993331a558c7254d12a419e31ca91e418632d392746a972167055ace518ce84e8c759c28d8b255390a30c344c08f38c3ccb72ac6185a4519422d21b42295631a6499e0b3b3a356a191f2acc282ad7330a8d98e4a8558778b385095628ccf3241924a8ab0ab59cc7214a9384156518518f22ce4b831a3ac679722f4ab18d07f1466789b1d65f8b38d117e619522361432aca911f286152b38f20f25f98e186146638cb274a505f85285f88511c649a20a52fc2acc933c25c649c654ada09bb3a59c1525eaf2de842b0a09d47cb38b38a3344758b3986146718a1851ace678b398e5285e8a519210a28cd117e14a312c28c72d2754d55b44dc6151f286152b387d254f11731731860c9156a198e4a854b1628651818e4aa3e3169bb0a16b2dc518518a532c294b598eb3828c5c9961466482f4cb2146aada8486dc59cf979474457d090f912a12a54bcaea8e12f2171644ad1091d147c9b8c78c9212a18408a15e444c3c93718d5cca194a1521e422cb90b91540f23aa8999e1968fa12b38bc8c89792a44a8bc97a05592a6387197a30c254cf5cc156ea8214ab6b567385b502949b17e284d5052ace678508b391f1e4cb0638cf03c99e2fc618cb6ec33d8f59c1e5790c74dcb90c6af20c325467a3e19e13a558bd18eb39c2c284d8b907c9860f2c2813630b925e9d22fc2ceea9ad07917262d8532c1e4538519962fc5c99e1560d08f2c29aa212294cf0e931c196c597a71828d431436b430c5cace3a4c95b4b5)
(k 9 17 0x2a4634618cf294658678c908114a6596a0d12a4152b599e30c6585b8c3274e10cd84db065ad8516b68c6ccb59968f866d091c20a944c5ada3332bcb221c219d16a709924242ec67855a3ec785a85a854b3e1522d4658c76cce15e57305ab060e15cdab0614d52ec30c7095618d2ace30e931d9b0ab2e664ceb4dc5cc638c996a1c631c67ccf1730c716a7095614a424b9976cd8bc867b3e1912f2cfb7eb58649b533a63c5cc73ce99e567d796ad670d50bb18532d8f18f3443e45e833d8f322c28c213a2a5cd1a335e67474b4a3461527359b306bc8d58d5b1e31e2a59d0b73a4b382a59b3561af2d5835e4e31791796b4b38c185e5d566d691d264ada0c92a41c22864a952c68b3884a862b4c721e0f918f424b38e12542a5710f92b4b506581c25a94267b5e2d21521c62848b33d690a543d9b09717e6386784a92f38c424bf1863aa5c45c4b917a0e25c4a532cb50b50c8b566385a8c70c70a52d4cf27ecd82e4b563c33684ad25dace31a3725ccd7ad22ce5a867a1ec584d8bb1d262d3701f25a85ab5a71a5e176354f304a94214a788255ad1730bb6bc1ec832e46bca52d4cf50db51af33665c1e2cd99e33663d730d898d0a133c74ae665d130b898f50d911b118d50cb4b162861e6c5a6ee683e4a90c1b7a1f2428214a9385690428e15a5d50f143c6dccc84e8bb59cc7030c9717e548f1294384152f285494a385d51b53e43e47095a5aaf210a1c6548528c79e2688f90a90e31aa28646cbc96717667863ccd92359ccb754b51790e96bc57c1f297b365ada30bb28616e16a919d2c789192f2fc6ac65ace6385e8e30bd33c2fc428f1344214214a93246a8d6868ccf5e4659433163aac786785c97662c63ccb59cb55a411668833cf92d42d5670b56b43446b4c72750f5b563))))
(br 156
(k 9 14 0xcf2f663cf105f85a99b156658b69d6afa7e21e0c357d73068a1e17eb482be6297a294689e2b68628d69772f446cd150c2745c99917e1c25e838d7730418ecd8559d66282ace118a618a19a29bab20c307932c5a4cf0b914a5f8c88ab19162d0f59c14a5e4cf05299ec785b8bf18631c3145589518d1565299e1465a4c6996b39e218e14e254d10664792545fb9a0c73843144a9a2b482dcd117e78a6e0ab1c617a1eccf0639d28d98b1af35a2f4cb59c18e748c317e9b96aa98d2843af21f26b4e90cb09f0b732c68abe169344c30b518a54c6945e4b557ccf2fc3145a4af8c52dc254749861d630cb4aa60e931c628c32d418a54cd12fd370718c524c5d80f22d4e931c5dcd12dc13a5e4c766c3e4bd8cdb2a12662823ed69675dcb5179332af99e16e694b487c96a16a3846293ec185b8bf1790f2638b499e0a533c68b221c238c67867b5a5aaa6878518950d10d130c2d4628cc94a344314bf1ad254cf5dc30c664790bd93e30cbf0bd19e4aabe18e2dc658c313e17a5f814acc98a2542d428cc514a255bb2f267aa615319d18a619a2c19e205cb3a5e8950952d42d4f93a42d474ace6385a9762fc2d44a812a638f26445a9d26183c8cc9c22ec618bf3141866285e9993765e5531996245b59533c6b46b59518a18231451b322f4cb48d5b)
(br 164
(br 120
(k 9 15 0x5e52332c2944d8c319a618af23e2fc32ccf63463867a1ecd866cf30d7aee618cd99e19a91af62466346bd7b60c3cc5ec14e66a46136bb8e997b60cc3066b125dcbe99e14e0ceb36c197330ceb0b190e2ee61827d7f48c28ccf32d5717b1d32869780ab50d7d186bd9875dcc1850d771775ecc19733ac1794bd7332c0a75e45e4cf1562f2618e215e07b6f57b0a727c47c29d7932c550798cf50d6d66d590c499e48c798479862fc6cc91823d2f30d7b0d50d50d56242d4c30e448ccdada55837ac48cf66c2b45ed890c490ecda5e35ebb85edbb07d12f274c95f416a67a4606aaee16a67b36b6996b38b98718bf0ab30d0f09b186334b51230bf5cc9b98e0b78b7b1ab9956067a1e5296d0fa449bd0cd48c334b52adaf6ec30c30cbf0cf38dbd6f4cd0a5224294b508914e618215bd2fc4f95605096a19a4a99e2de638679c63d8ab85e46251f2fccd1430cd47cbc98e25e71936cd86882550f31c1ac674d52fc1868784da5e0ab284bf0509863e99a19a17ecda3e38c156cd9871af5cccf5ec2f274c1424e85aaf2d78ce9791796bd8726e5cccd19b2e66386389798624c43cab17e6884d94317e25426c7d324eb0b69956bcb383eaf22f2c283f829cc92f29789f09f19a8f8cf66c33d2332d5308106a8fa255950bf0c309f55d9b0ab87b33d0f30ebb8285870d525c2857317904d93e66d9f1795fc5f986c18d38d387b19927d9b30e17ec1aa60cd0cd26cc30af14665852847aae254cf48d5b)
(br 145
(k 9 14 0x12a2ce7786195e31c55c28464aa6142b384aafa6782fc4f992064adab3859ca528c1425e49f55ccb0b39572f254cb194a324cf0b38f209b2b630d572f6509aa6085793627c304bb1563e86a97e18253813e33c7d6649504289f2ec5185f8c127430c9514e7497b664ef17e749890ab0d56e47458959c5ed832e209d2ec274bf0a512a618a90459aa60aae1aa2eeab867b1230cbd861a1eb185584d8c130c22c558429365f8779af32c156cc8459826a822ccf255532846bcd3865b2619ec38fa8f2ba26a430c5585d9d2156b3992bb87d5572da56d832e22ce1bb55ce894a2845d8ab59c5ec2ec5faaec1b3a0d515b27c5484f9862ad771f437e59c99aeeb6b723c84a89b84ab76d784aab626ece8294548a1061977284c492addacebe99a15b3846a855d5b33c5d8cb06a94a1867089b9633343541365faa655c6ec2ad532c66791ed78ad95315718d54ccf0cf385790be99a17b6bc6359b0bf0cd19e4aafaf282fa668e1285b50579c22fc384cf2b42fc6685799eb685285fada2da5785296d33c154b68af2b4cb59c27c33426c3c8cd5b4bf02c98d23c4d83889b27c22c4d97e6186688789f1ec27c2a9760aa1262b8c30b195b43c7b13e4d8ad895384c73a4b5)
(k 9 14 0xd88c19536043a669d8119ecd97956d831cd31aa99c212a60c2fd53654b69521672d4c19590eb54c790a90e10fa5b55321463454854ca960c32d2f2745644bce6afa39ac19530ccab260c6bd536d43cc5652f09f1c2c18ab2a612a548fa35e3a56d3345bc2ac5ab063bc16a5ecab1963ad5313e0fa6a83e8cda86b68ac96d4bcc1027d7733c33d792a62ee10a6794219e30c19e71942b18ad8509d619e1d6a984da5e429921772cedd8c95f42c6638e325e14255cb19860e91866bd7732416d14ab3b362ae5b57b0bcb125dd63070aae1c25e47b56ccf3025b42ace326c528498a7156192719c2192758bf0952ae3ac4d98623e59cbc85598608b6bce133d532d416a508a509f2fc5383d92a17e558ad85d851b36678ad8ad99e58c7b0bdace284142bdaae3365ed6330c2ce998b3af655aee0b559c1765f5675ed2f05b9d21de13661826ca709527cc926cc727c5f8cf1865a8204c92ad9b0c316e1debd8bc8c93ac634ab6bc26cc387594e2ac295990a70c32fc558cf6bca10649d656c5e4b55cd533350f0b50324508b527cd39865d8d7af60c7304ab05d8c130c758668c1b3a50cab0bb19b30c30c878bf5ed635dc26c558c18b7a665d8c10c131c5ccbb9d609f60c75821cbb16f1366185d9de0e95fc9f66d5719b06696a0fed388f1425dac67986a838c759825083bc7598227cc902249514a0b71864d8ab3243ac619428781424d9867799a17933413e5e4cd284284c908b3a4bf06485399a2f2718d798e3a50f0e92fcb554d37)))
(br 172
(k 9 14 0x142324314adad216d0b756ceb16d085065b0a5fd1f3c41e25b95356d690314759e2ad99234664cc18314bf0a118a64ab631abcabe9f8508a71462bc2243849789f2f64a82149f16d66cd692f2125e99a19a0c75ecd699a4a8da9975c47b2ae0429732ac66d7b334bd0cd5b5690b98b990a5e97130435a4a84e9e6182bb8bda5ebe8c399b11b336678ab06887597ac38c396b1aa54cab0cf15631d9b6f42fa558508ab19f31c33caf0cf38d9b0bd0f319eb68c512ac3af617a19e4a85e8cf097b6a4aaf611f54c5ed8f25e68ae678a860cf98ac1860cafba669d7307493ed1985063abe5dc3543325c4cd27c1e4c2b7ac1b3a2ee69c4f86489f3cc5cc35ab99e65dc31e5ea860dfad23059d30a5cd532ac5dc1924fb061535dcb995633ac2986dd8718c50c738418a5d9922842ec4b8c92ecf309b1126198e6146899917a5588785da66d38c28ab1162ec9f304324b8b6a254a12861865ccab17d1991e45098a1e63bd7127c26cea9862f41e5ad1ad2e25ccab6742f57933443c2fc5d06293631c9f3c59b1690cd89f24cc708783149f31d831713320c531cc2b3ebb96e182314614615835a43153303c86b19ace8e931cc30bf0c918e17e6293e126778e310f1bf31cb705099a31c5f986a9ab62a6095324b70ccaee57c5b8cd9771ec2fc4d8a11732ad53334095674bc99a095334c530c2864a878870b32ce9852741565e8ceaa611e618d10a166469d850ab314c13ad37)
(k 9 20 0x18b59cc78c5869dcd56cc906a98a5e456dbf05fb7e1bf665bb48c6ed8f0ce9af64c38d8f18560c06394ee98e36446bcc794e21e63d3333474cef0cd38d9d0ef61431e3bc6199a38d795ec3bc13edb98ead8bd95b099b3a37e5599a5f84a85589543c1563f8ad91e668df9a72fceb54c6243341d329d8f37e7580c5665bf334335a71bf2e4335952fc334559dea9b160e98d69b535ec1af619960cd3ab6a9abe9b8a98cf07d31c6886798a4242dc679aa03d99ecd853a5e5dc29d6b0b9af2a999a15e15314eea8638bb0bb59cbd1536b52f0638a754cef0ad0e11b517666aee5ac13e66ae20b3b666bcbd9771ed530754b8b363d86bc7b54d9533cc91af1de0549c20a92547d1722e6669925e4cf2ac19a27d534dd43016aca99154c6bccdaee63c0cd16ab4aa6d690235a04db5e66d531ad5dd692a43025a5532f44bc54d7334466c55c5eccf63c336adaee5ac6bc8f96f31e1af33d690a916f345910bd85194a14e6699ecdaa678816a334c30c798a31631466b5e376b39923366bc674d796763c31c1366499a7783249d09d09b324cd2fc7342fd8b0cd6443bc62cbf6bccb48c5a46ec6edaf2d42d2608e363c2f45a99235a684d49993223449d031c5bb1eb48b51bf13ac885e992344cd43d534cd6d08716e2ac2ac9f0cb67c2a58d05d9832b65f86497918a6582accd1d259ce32d41d25a84f8cb1d52d4c95cc54ccf862d5330e7585a8659d619a718cf8eb2fd5f3c418a5f8cb0c517e64838d830f91aa624bf2dc4bcb5a8616a3842b666d79156674cd2ce183192ad9635b55f0ab0d13ac2d4e31962da17932c5b8a73c427c55a6e668ad8718cd634758cb1e6648c688f8cb2e42acb695b0ab47ccd2fd535a53f)))))
(br 106
(k 9 18 0x57c4ed0f0d297e918918c58e915b48c4bc1d262c8b2fcb3abe9d8748b597e196b39874fca196a0bf2d416a5fa7e16a16a9da463249d0748609671633a55f063abe2be2b59b37e58d5f0af9d2cd9363c8b38d791f2ceaf9121d2648afb0e1d20e25fae65a80ad57c791922be388af91230ac39732d49d5258105d85f9862ad3b1710c897ecc8c6a7e060b3217f55c7916a5f8ab5255f044a92074aae4685f8c152426cad8af9775247907954c23c4d8ab17ec8b3291809d4ecbf1232924d82fd3b2249fb3264855cf90ac8478bf19e13a87aae9d837ec8aaeafb32d299a1530cb17e08d3258d049ace5aabe9f9434244fc164c90c90ad8852fd3f30417e27d3f33461459c2c6af9532fd3f2d454c16a918c959c1646158b057b76b384286b304bf1a517eac80c31649b03c91a224bf6642acf93353b286b48167245852ec614c713a23e62cb3854cb38f2b482fd532c62c6b39f20c6abe5fae2524b55042bc638a085aa9261899857c9d52458ca490e2be9f99619b2bea4855a7e2d64ec1f4ab18d14a0c72959d0cb2ce4e8af1acd106099e2dc33caf50c2745791e15e30c295431564cc276d2863956294793144cc9d94326d59060c1accb57cb1a8250c2ac47865abe33a4f8b715ea4a260af9562a6b9a7e26c5c53b28615622424657d6330e18214a2dc896649b524cd16b183064b1acf96727e5a44fcb896aaf8af96b56c274c693f54cac95709d167624a096b2b255d331670855c45c41148522c29423c3593a0d627421c8b214d10ab06691224c2748b15e618b516434e30c5a8b25fc5c55726d3b1570a5182bd8bd866d532beab8b3a664e8cf8970d661cb990a2761123ca4e8a567460d1f1c123eb189d8c4b36196afacec68478b518747c57d67605492fcf1)
(br 98
(k 9 16 0x262608919334244c46f46f45bcea88491b5a531215c513130432cc7b3a788b49090409c55a4714f14c4cd0c111b1693c484b8a2d2335331d217e2d298b025a8648b4a126052f097ad22d21d6a997e19a3255f0b4ab20b72be2accb33457ca99d634e5f9e21963347496a9f819d30d572a616e246618f233c53a4621e4d8af146468ab96319e2dc1e4409865f8ab0ab0bf48d5f3343a4b50c102b5910a348ca933c33cbf11130e2bcd291a2045497e33a214ab0af18f55d230ef30443d6333433c204ad2d42ce2a69784297e54992b48214a994619133c68ab216e33c578c3334568548669a260830c42b3a2b4bf0bd96917e6055315359c30557714f14ec2ce44c7552f212b480af215c55a4b50668af1923362e2bbb4ace8b898219e2260ab214cd05599e31d6754dc53c5431911d23aa19e3cace2a4608795e41e4abb4a5a4152abac634aac86790a5f82142ec75b4a13e6397eaf83a465a4617aac92e2b255860c5f8adace4bcd119b15b59c56cbf25e6795f43c28c2eeb3ab657cc185dc790578a330c215773446946888a1222ee1ada51a51226197aac8678689865f9e225e0f22be679f22ae56ca92d539)
(br 90
(k 9 20 0xc68196b4b0a4ed5f05489161428c898bf75553286196a4830a78aa657c57c69cddaa6b49570c916933d3b0f150c615493026085f8bd2263aaa98bf42458d671855a5410bf57cad8b3aae31a176c0a921ad58c7898150c3366448984c5692fc9f92f54c31a97abe30a30a84866d675a45e58d5040cdacede9e22cec0a9265857d2f29250cc70b70a354caf8a18848a350459d4933c5a4af9814bce3009259c895258d044b1aa18afa7e172848262daaa650d69335890a99821132ce18b4fcb3a5eaf9570bf0a30c32fd6716f2be8993f02f50927e305692be97aa60bf54caf8605232beb3859c9d192c6a926588985a5135043056725e212634b496757c59c5a4b398154d3b2b62ce1829daae15729c5a45798d2b5430528638f217e45b022bc2a58d524cf141033d0954c9db222764fd831410c094a2bcf10c9635670a084254133d1357c5a4a485e4d2982afa5e7185a42045ca12152c6aa6122a184bd3f2ae1e2a185a4658bf2046498d54c85335c50b71462be978c78d2a5e13f13f59c810c325e5eabe17e2ce5eaae15f30c91ab665858cc595b2f65f8ad8bf0cda822c6c48b1b1e2ae2fca91f2da862d872b636ad5abeb386bcc597958c1f2b199359d2f33d39026c336609ab48d5312358c48d6b09f57cad95728663854d0f0b718e4ed5f38c27caf8a980e2af87526d49324c30246a490a308a19122441715cca499213331c3254948d810388c96049fabec68bb8f9030291ab62b6af9f218246c578c32f4c74e4e9)
(k 9 15 0x29287815a624d16f41a29f85fa7660ad22468489d02fd3b0689532fcc112f2a69f831dc5505690a495f21c3c8a993f244688a49c615e6386f5412d24fca4b8a13156456489aa6609e22be54cb48a99828490a0c15a41829d856d3b33456c74a7252419acc84ecd10cf2a56921219e344aca725f8334a4a465581632b4cf5a455cb49a22d2668344aca7260a1e1535cc4ec848b9a9266874b4a332c68c393f2a6304644688cd7156932413363498aa64fc2ae54d3b2b21d69f9822ce4c4919872e6356e2a920a9a7e4ed69292ce868a727890aca8c4822254a1e2223a523234c88888bda1e2ce54c37688a9291846b120ab8f291846a1e748c490f17d3a5956641e40bf4ed9957c0bb0fe28d234ed992fc2fd0f3a4664ac943445a508f694ab8c8b325f9832c63a4b3834a3c86593a1d69f97eaf89f9232ac31c199675592ce688345592be6782ce67b322ce6189d55d0f4e41e4978e91a52fc4bc5fac6a08759570345594e42ce9c89f55ca9858c795250f068ace1d20b1a92468ab8f266833e59d4933474b2acca461851e41236ed495f58102fd5719e9182fd5b2ae565390c1a7233415b5ccbba72272bd92f5644e55743da5304336a493908111218636aa498218658cc493f19954c38a428c150ca7334568b388791a5dd7b143276de8bdaa64e4c10452b45dc9d95319e2ee54c5dca999ebd97a1562f64ecc10ab54c54dc5312668272adace2ee54d5919a639c609f3041e4609522a630454c32a60a924f820cc1624cd14931c9c97e22610e428ad272272ac8ac9531b538aa4861a72694a094631213b272b39462aec8834e61a72ac86099a2cea086197e4785698908d4e45ec9d8ad15b2b259d3930c4e4afa82332615531ac33a4e57750cd13c4a5)))))))
(br 106
(br 174
(br 155
(br 121
(k 8 15 0x47aa60c95dcb316f12315763cb312627c16a69855cb348448c0ae59992668f726d8b01ee5fc9b2de5084f8b796ad083799261b360baaa611e7bb1e2fe65d592461fcba89f19a5cc67d6f48c999530555752feed8aa8de4fd8f6ac6ec1b52ea50ba670465cb794131e3dd9d5cc54c9b66c5dc669530ef34ca0b16558648778abb1e59a7610e10eac8334376bbafe9183a49908726cbf9920c95fd591fc05a99a9db1e5642eac7aae61c63d8b0c516963d7315518f55cacafe4f8b995918d09f336b999a9f8b198b23cbb)
(br 123
(k 8 13 0x62c9f9265648b09318133469b1664877ae619a3bd872b25597b05a4c13bc23cd30ab62c4fb1ea9866cab0c32c64d82d44e986bd85549b1565f884b16b49810d354cb18ce98b66c5d5ab0c095562c1a6c5aa6e292613e126c583daf633a2aabd85fb165fc19ac597f33ab995664866cbd9c618b4fcaa976c7867d7333aacabe16f1415ccbf8635536ecab06f13e485532de5f8a095e26d9b068d5f674b99762be2be5085f8ce956a9af62fe176af9416bc1cf1566697e34d8b0b78bf2ac2dedf9362ec63c61af61ab5bc8b16f10a6346243e9365085ecc5abe66cca8bd8c69422c64db121a62ed8f3355548c18b67c62d6909d634614c696aaf9871810c0b1aaf817e49abec59871d707493e1ed9f0c3156afaf6648c2867d5515f07b2759d35ebd83025a49357c57cab62cc38d7ac6918af96915e0af1ec2bc76cef2ac2ec4d93ebdb1e18130ece9695653b)
(k 9 16 0x1412ac5782845598615b30c31cab1663c93a2b65a85cd8f16e54c5ecc344c17762d8f05593a15656cb55d4d306b1a618e598478336b791e618b30ab31d230c315b34cb7334266cd854dbb09115e5098e3029d8d35641552ec554d5abe2ea5dd7b2b65b8564cf8ddafe356afae62ea2eeac8af8af2845dd5566c3245b85789096ec7af65583249f9a119b19aaf843c8763c675592ac63c9f96ea9830a608cd57c57a76718bf013a6395638c69aee15631d530b3334908bf3e40c706b30d7b0b50af30c15e6193e24d5b0cd12613a5546493a448950b524c2d4c3155244b70c3564bb5dc18b24c619166ac69cc097f16366c2b24f8c35cc3526049362cbb1a11921c62ee5d870aaa5b8ba986bdabe17e1162fd9b13f13e30c5546497e1775d4c756c63c6189996e2fc71af6a98618af0af2dc5d89d0c389f30cc78498c32bcb50bb8194e2b025a9262bc274c92b25fa7674832427464ab612163c274c91751b14858b197242b9956316498cdab2bb869861aea10e3423c824ce1554748c92742ac4d86989d0a15d49309d324bf09f026ca130c17ead87f27cc93342ea5081d327460aee38ccdb3a5cccb956acaa609d24c30c67cc10cd2745c44e9d264865d575653b15b18226c2753333e2aabd89d8bb96f18ecdab21360d22f45bd591a64e8b904f8c3284674186bb98b67c6b18a2de35abbaaa2deac9225f815e35b5666c15e1adab5ecc78bdb0e2eec59732de56c5dcb9ab2908c582bc7b136bb9870598d613e166c7a6633627cc35ecb98aa8c35bc4583788b060aee5ec5557530e6183d98e2bc5dcd356ccd48cef)))
(br 159
(br 160
(k 8 14 0x559670b585f8afb162d663d73715c90344e28c93ddc90bf2d61a62fc6119274b1a2d63cada1ee67d950cb1612dc2dccc961634e11492c25b4c58c59830e34ecb58c398316b614c484c8a1276ca9e6b384ed6118f624611920c25b89d8a49a12dc5249f1e56d0b72d6708648698bb5acb93a4584615671ae2846159509d96b5846d424d8559cb91a52ea2c2c7870b1a2eaca8fa175312308f0ad615667c156b5b063c8c19bb5a56d3dc27c3dc7c8af5b43785c9262dcbf2d41e619d5a4c917eb385859f1695b41632e64bac23562ed6d1852e65b49d6342dcb4ace7ba1216e1560f31c2558bb0f31c2d8ad617217643843ad649870870b064ec57cc18952c671870ad65bace1673bc174b72fc91)
(k 9 14 0x5ac694508d299ac6814243aa60de5acf32440e360c74845b1e5ac912dc54c1c6b391f1833a41dc4387b31e509532dc21c509e65a8668f70cd16a284b395616b27419a7b8fe3021ee38d832d4b709d0b73dc7187f07f33432c604b719a19a7196aa98558578559665a82acf72ce6582d5672ec5085d8b5334f332419ab585bab616e3cc62cf75b438c60cf359c58419a4ecf35b41e6cd866b06b38ac96719a718ce8b713b0d35ad6116b5cc316a993b5b4f73243cc2fec586b98b584f705b8c960d672d413e7c830624c873bd3b0669dea9862d6b2a60ab2dc69d3b60c3165b89f5cc3765b99b59cf72fd6904f82cd6b13b1365b96a02f93e5a84d96e5d8604b532460c244bb34ce906acc593b2d4e919a718b58c596b24c13a425a519d1096945f98127456b8a648c59a6c68d28c90fa55826c2e58116b1f58b13b2ea302c48d1ad6748d72d415a2d5c53060b54eda35a4f704894230a36a62c62c49adad08c4b8210e1c2598c2ba2d883a58d604b505084996a7b85b9d25f85f871966b48608b519a0fa2da6056b2ea1c5634c08c6b3e31ac58c5ad2ce9ee31a2d4e932567027d592fc1365f9260cb1fc3a4912dc66cb99561821a76058d19a6483dc1d2c698934e5b8b39922c636ac1b42c0860da109d9d23127bb8ab68615891af34ec09c22223125b8c9334b55255f))
(br 153
(br 160
(k 8 15 0xaf0f318e1bb48c6595e10e43d77087057b7ecc99f5ac31c5d8ab16ec781a27095e2ddab59c2dc57a2615e5f82dcbf31e06498617eb583d8792dce9079192798e10ab38d750f30618f67485ac3c8f6ba98f0cf986898bf1c6458508c319630a6545dd753123426a4d5ad663d670479e62dc619d23068986197e5786bc2acb999b5dcaf09dace54cbb97e17e59d6b04fad616e5fb3e11e27d8f3dcb51bd177694ba8b08638d49a1584e933a5d56d0b09a97e47041d2b08b5b52624babf23cd6d1842ea2ea3cbf27089d85cd6f16143cb706fd6b5b4bf2ce4eccd84daee5acaf0cb63c112324224611831e56d2fcf71953527c859caa864ada578b697518359caaade7985d4b391210f674625551843c949385e103dd553523e84a8f31732eebab2a19535231e43d9d59c5cc63c87ad621e37ac7ace2eab7aaa2dea49c2cc835c674509e61c24aace2d6306618bb96e898bf2449d)
(br 170
(k 9 17 0x1924ec21d6b02d6b09892745aa764985a8b585796a3789319261862ccf97e21e13a5fad62d62d64896a54cb709b0b52dd8f0931674ec142a989d89f3345d49d8c366cc931e1676b42ce4e92213ab697ec482758967c9082756d5d427632d670bd89b2bc63a42c786c5950d895e3625984d98ec79612fe31e356d0aea1420de0de5093a13a60b1266a46079123334b30cd31a61810eb093a19a4f97e16630cc108731e31a4f95e03da46598af0deace4998eb59de37616706197e17e55b3e65d610559976fc1926685b97e2ad9f04fb3e5a8c485ab2a362669bf5fd8d5ac6ec2dd8b0bf0ab31acfad609f30c4d9af5ed3b17b2d65cc5b8cb63c2d613e6497ea99ee1890ab2eaa98c90de2dd8f38c31e558748b592a5783dd2307bb1a0b70b748c55b1a21e5fcc766443c55ac2b582cc284f748c43cb70871ee55b121de2ce658b3855ad6638b58ab2dc31a65855855ad6638559660de1968796ecc8598c695631d8963c9d0578579662a655a464ec31c598af09d0c493a2bca11bf156598de1664382accb1664fad616b32c558559665b827c579960de2ac4f96607d2744a89f0ab2cc5798e07932c5996ec799a2a618b2ded082ce578f76858d2ea1eeb4ad60b36845084e8af2442bd6962438c2ccc763cb53840fa13612a908cb2341363c8cb27406f63c4e8f26695e0af234bb0cb1a218a26cc113a3843047bada07932ccd2ac2f6578c79564b86284d89f334658c70c71a12bc6089d2aca109d10a1422145fc9d6541f460ada1362ec5599a09d0fa578d094215e66b1e6483dcd109d136748c100dec79363c8c90d718631c5794266867cb797f142b58668a15c40cd76cc6b422858f1f42d6618b59ae2bce12d4f3)
(k 8 17 0x564a996b0dface5dcf716d33213b3bcc11c62da5fc35ec5ac27b9921d260c1b15dcbf9ee5599b5cc07f334142255772bce1306065b5ebb86ad775fcf32a617f56cbd8b7aa60c954c524a15d4a998b2b64d89f15e23c598a49426685098359cef00d6508b997e55aee31e585531367b819b2859f2ee5ed4919d59d5917f1e663c4f8bf55c27c292ac9830b3142669c20bb95e5b4cd18b59cf333e2fc0bf5ddaf0d7b1660d610d7824d8b2fd775b4324dd8579836bd673dc17b334c302b966b389f1672fc56c6fd671af5ec59d832bcef057ace0c6ace579de1bb2ce579eec7a76918334ef17e1772bc5b9d23065ac3a57727434a748cd2eead8b0b0a1922d45acd790e35c5b8ac96b35e15ec79deb68748b51c658466c1ae749832ea585af3164e95b54d0f)))
(br 157
(br 170
(k 9 15 0x8f0912bc0912acbb055b1e578c938c0973856135c2bc7099e19e2cc19e918a12bc13ac6b1e324f30ab2f617a91833e91986095624b09562cc9d16b31e19e2cd23192609de0c29c65b4790a11ae7996a2ee11e91ad663cbb98918f2d6c68c6af65a4aba462d4b333c5ac284cf2cc35e3f95e2ec27c4d96a919e609f0c3284274af0c326c5ec63433d7b59cb348cef0792dc1867799218d19208f58c5596a2bd8f38ccd16b1ad5dcbd8b08d79ad2dac68b08d6b12bb8ca86ad8933248b3e4e84389b1226089184e986324cd2fc33e448584cc9924e8b58c29890995dc9d2f65f80cd584bf2740f24e97687826c1124593a5f85acbf2ec43caf142488648bbad62dcb086c59504eb2ab09222c2708a497131eb68dd8b697a16e6b8b3912c496a748675090dd85bb1666ad6212b38584c499abb8618ab1bb2ce5acbf2746bcd6b767445bad6708c4b2a6b59916d7242464482ad6b18916766523284186cc99266817ebbb3a09d59cc7b1213a34464ad684b1a1562f4c1048c5dcbf27c1fcaf12326c5acc695666b620bb27c3244f96e16e5085095e3163245b92e1865f84a84a8a13341f4c1161274ab0c115624684816c7d2dc13a5f9864daf619215e4a84a8d791a5f86ed2316e0f2c78b58c7a46508b597e1562eed89926685dc7d0cc9122550903e9565e86499a1bf5dcddada60ad231a31ab584d98d6243766bd895a42245ac8f0b89611e444b1e112112c79362e20c2175892842c64496e324cd1a53622d2b68dd82257b31ad89772d6ca8668bbb2ab08fa1856c42f56916962435eb49b1634e12d4f7)
(br 135
(k 7 12 0x6484e9ae748488d19165f8749760d2b0a7496a2ee2ec5a99a0689c23a4af0b185b95e748e12d450464848848b065f8c199530a122d29d239ecf93a12a0fa57877986274cd58448cb58b322cbf0792ec1e4b70bf3249d1a70c19265f95e1cf1ec598bf09f16e5d8b59265a9d21660b31765a9d26685fab231656c62d830ad83c9265f8694bf60c6493a13aac81ec3595e30665cc30c3664cd3bd6d)
(br 160
(k 8 14 0xe28d1192e49ee246488e906bda915f17e2f463dd5724e91691c57246348f31235e63c649ae15f724e93dcb5075cb563cce8b69772d4c19950b5635636bc09163cd7b063064e92a1af3dd9f04796a74858cc1b5e2d6cf8ef19f16b2d4e92fd6102fc64aee7b8325770bf3065bb3e18d31260d630a11d2325771832fcb50bf245490f307f19f57c9d09d2ac274bf07993a4b85946bcd4835b766c5230e12dc912bc2bc4e87b97e4286f448b0a5a4b683a5616546141d2c28b31232bc5b8ad384cab621c90f71d2e2ada1d256985624b50f709d2fc5d87b95e2cc33c324af3cc2bce342567)
(br 145
(k 9 14 0x1691e42b64d967234508334af60c2ee33c33d61334284bdab20cf3355b15f0bb8932b65784eabe6182cc2d4af1e42b42ccab0b4b6a116ce989284cd33d673842ec0b563c5d8f25785d84d95e1fc63c9f3341812d4c29691e423ca10791671672cc8d167284cd33c24c2d48f67c15e5a4a49852da67ab279869d832ce5a4bf15b16d56418255860cc12cc58419c9d30c784648b083c86b245692bd6716906b5ec28469c24d5b2bc9106b18630577038922b383258d1361ac3c8a134abb8cf9a556c912f61fc9d2fc2b61fc9b04faee584b38b3827d7767cb4ab661860c5ec3faeea498b07f59c5dc30d675a4b096605999eb38cf8c4acead916669de18f5acc5862d8f5ec68cc5b065dc6046b57b17b60c1fc778af5ddaf0e4999274d28585af33a62d7b1af1ae126c599235234e39e6bd61312c58584bdb5e35ec091e2c635e4d95f35cb5057cbdb46ce98b1bf2be63c6b96a33addad2b686747841f5a56bc61c275af2857b1af0896941f5bb07d324302614a134a3026493ac6839aceaee2be508608c95ed9f067d8374c604b298917b3026255f0bf60c2dc5f83595ebbb5e5aa922f616d274568b66c408f0c32758d16c3347f2840da5f8c595e2f662c5eda357c24c6ecab1fcc917b0d6c4b466ed8d1a3655af1b162c35ec09a93126159f0579ae33d8f055b7616d6ed89316312d1b0e32a6345b58930acd96a33616ada8cf99b1bf68ce9b1e0d716e2fda30af1ae2dc55b16648618c68b52ac1acaf6ed6959cf7)
(k 8 13 0x2bc60ac20c366cc39611566695b015a468a13dcaf0c315677ace1260c959c11666ada2b6609de182b08584234c94246942dc64ace668d28c9182b69ee5f8584c589f3dc30a694f72fc15e64ada5a838d8f0e498f16e5acb51c5324e91a30b563438a6245ad812d58b0b52ac1b45a99231619b69cd196ab49ee31a16968cc956418930a5a9d22d216e44468d6b2d430ae28c49812d49d35c4b89d24cbf18b2ec18cb71566485a4d899ec79ee3622d6da8d689d31e5b8b5b52708668c10cf16e19e2cc932d4508ab38d671590c917b6942fdc50d1ab2c293a3043dc6184faf61ee4445b8c92fc324a1334324ab0f72ce0f7385110b6b12604e906bca12ce7b8c09893a43dce32dc5b4c08e9324b55255f)))))
(br 160
(br 78
(k 9 16 0xb98a9ada09b16e5fb062da2fd7516d1871222dac29612fcbaad61861222d62ed6d32a9184896eb38559612d608516b31c87b322aea483cac2ba84386f1262be60c5ccb0aa65b8ba8c5b0a2be43d9d0cc8cf8fedfaaab5a263063362bec592633662c674cb48c5dcaf9830d4abe5596e16e16a37a6acdf98e5786ade757c60d0f0c72c25547158967c674c2aeab5ace7082d66b9c216a34e5f8d718eb683e849ada35c3361f4248f66b96a2cc648bb5ac1764395f2fc9f04996d35c6984783c93613623c5090e27c6b96a1a10875ac64ada5faa62c60b52ec6a55f6ac1732d42d4d321e2fc638f0b3ab68d29856a418eb39732c270ad616d1c22d87d0e10fa4585a936c596e748ea91f0ab8e1554c283cac25b5750c90ab1bc32430d6b1968f82ed9f23c2eee18c710e254af59c2d65d84996b34c5685d8b53245acc7037ade5985d96b2bce93cc0f2c28d28fa0d2b921ae60c5acb3b0a3cbce0f26485e9d51856d09532a376aa8d496366416eb1a121770c316eb9bae2da212c2b06af8708554e166437e6a45b97e849835ac6a4b98e2b3a2bea4884aaa246714c785fad632c48c47d6b31e2d6e2863d6b22c5acb70923885b8493256d7258d1833461bb48d6709f1860c957cab16eb98d49bb34665c1f484b1a32da531266c7a5a908f8e933ae48797156d0cb03c9f22ddc558431263dc51c5675670792da0fae4870b320ab675095556b67cf7)
(br 132
(k 7 10 0x12a15a2be31cab44c2bd831a6598af11a11e2dc5795a1964bace19e0b733d671566996e8997516959d5f0b72bce317e0b90af2ec25c31caf2cc15e33d9d2b56702ccc72545695716b2ae5caea798b587f5844685e8fa324174b9674b69610971b4aa9122aa192249610b7092b58558af1b4956345acb0ad219612a5d96b59cf7)
(br 72
(k 9 16 0xd33bcb6ad60c79636ad610c2ac2c585f98f5cc38c5f8b196ea485bada36a47c2bc5b4ef2fd6b60c1e6d083ccbb48c11691b1e31e0b99e6919761c65bb761761e6c1b561831836ac3a2c1b36d087095f3065b811e6ad8338ccd8bb99b35670b1e1c23cd232ac37666cc7a4658c2c67196e6585d857b0622c7082d457cb70b70ef15ebbb1e718bb95f384ab05b8de55bc223c7912ac782acb757c22d9b33c336678b70d30f217e579562ec931a13cc15e12a559c232c15e2fc8b0af2acef1bb2c679a46c586fce195e15ed58744745bf684d59a91770d66a5bb0ab15eb69a617734c5ddab30a0c72ee698c295ecc9c21c361431eb09dec3831c791a62bcf90870933bc8f85d8c396a34c2849533c24c678bb2bcf35ad670bb08d96e16e2b4b5023caf9a631d8f2ac2b463926708af8b50af95623d8f0ab33c2ce58d8f08d96a0bb62c46d832c669abe5b859d832bc2c6679530cf16e15e55b1e236af92671814269869ace2c235c615672d434c5aaaa708af5ad13)
(k 9 14 0x1d2e49951423163c8b28b38e9654ad30a074b0eb58b597560c6d4bb9632d6cb98f5d4c1ace2ea2c26856762c142c581e5a159c44c63cb199b2a6ba9c63420896c5753dd550baace31e214e90e910ab08e4aaa2c6a48459631ee5d4a165436ab98c7967654b08ca96707b8a15cca483a58b30eb3b8a2c2d2b921c52cab994905957330eda8b5b8ab38f2d48fa06d1d2b38c285d024d756c4d498559c611675a43528f8d4863d65142da82e848db12358559c7907d0e93aa309690f2b097218f0af07d2ac16eaf9361611e49344ce31892ea798429721f45d1925d4324babc20d75ac63c6156b306f38f23ce31e3cace0af0926882bcd1164308e281f56b69479192e4857cb3b36b49ee2ea0c32256b06498f2a63882e8bd5adc902356b2f449830ae084fb52b590a12618d1f56b0b392642b8a2d60fa5d992308b3869cba926af98f0438c324d6b0930bf215530851a72eaaf83e83e862b593e3c8b594907d37662cb58ba234568b58710c25e96e74ada167654d28d297532ab08b0b52092a4857d6b0ab63c5ccca82d62ac7d6c5752d2b385082e96ea4859c712d21e5616d410a306704c7ace5cc508f217a5cc0792cc5c95617ab5ace2e637662d67235b1161063d8b2accdaceb4b0a3621f4388a10c29755acc48ba9563086c57506ac42b6246b0a284795542ce508b3aca6142dd492b4e1))))
(br 145
(k 9 14 0x2845993a0c1b4a2886395f5545098e19e558ad0a12bc9109d1b4284852545a82bc5a85988f2ac8d15a1862f6578c70af9563f8c497b2ea679422f62becc97f0a15dc2d4558b7245553342b456c5d8af03eb4a3c830a46ab62ecbf09b284d73e469c555bb032d776ac34e579762ea67b5e0af2ed8317513e2f666ccf306ab80b36fcaf2ec66c458cb2f667ace7986685f9890c317e35290aee508186488c3a425085dca113a1e4cd0cd14219a5f9920cd624c1b4ace833ec499a32abd866afeaa82aac685999b07b2f65dcaf1fdbf1d324c6785797b0508d655855966c18578c197728431c34c5faeeaaab6b38b38484aaab6bb82ad6760d733bc0c6acad7af617659cbd8bdb5e1996257f58c5fc5fc2d4bf26c68c16a558bb6ed6760c58cd581865f83595e15e4db5ebdaee35e16e1762bd7759d731a71812ee136bfb5e0509363a65aa36c18634156c696a8dae60d7484d78c6ba63a65fd77050a362ec6348b5cdab1ab68c1ac68c618f62fe674674c30b56bcaa93633c2fe6bc9b2fc2d4635732ac59caa9a32ed7b57cf7)
(k 9 15 0x1572ce0a160cac9862de5b85b85999e16e55aee2b2116509e60c73bc7b91b1761953a477ab62b62ce7b8d89cf33e0fa7795638c2dce95dc2bc2ccb38a132c5bcab059ade2bcb3976799921671672b658da10c14459b030cbf56c1422fc27d5b2ae5ecbf274c34442b661870a223ccb5065470ab6b38e324c2c6384b995b0a13a426cb69c65a8ad84d9ee5ecbf2dc1ee1eebd96e55859c304f71f47049d16a7445d4ab8bd84d97b6c5630c35cc2f661ab60e35ecab334b6992bbaaa2ca0c105d38a2aa35cb72d51301bc9134c336498b72d42dd7b192b381bc5a956324cd1a719219266ab27185ddaf0b51922ddaf1af2858d69cbf85b91b177186d38cc9853025597f33eb9847c5cc7d05b8f604e89758cb730ccb72da3017f565bf63424c5b82d4b71265f8c96bd1b60c6345cc31a5593a3f85fda94844858118d1a72feb68aab1238a5fda91a7173715812d5ab0cd19d12a352604b5684302508e8aaa3521f4224cd2d4b717f56416e182618fa0ab6bc68c71b066683e860b8ac0992bd9ee173186d082cc66cc193e275a10cd83cb425a88d88b2fc935b416ab685a8624b55b4bb2dc68417327cbb33430d1b3246accd89d0cd96a19b2845a926e281732c6d09765a96e13a38a5a992c085a85b8c33257b04f9a746c2fc50b365ec604c9564e917b0d091166c09f3dcb18f62ad7b03a491714734da985122d0a365a815645b361565a8508498ad1665aa3632cd33855f)))))))
(br 102
(br 153
(br 198
(k 9 15 0x2462445a87b9ad1224f86487b8e3244ab14a1d2578da2e66ed6b2fe31ebd8c792359d892d231e18f2e691b12d78d58b39eed085ad0955c37eb58705a1192ca95919b2d62757b0f713a4dc64aa60ef5ac6c5732ce2ceac8f0ad2c7bd218959c325751235cc1bc6258f6bc16ed885d992748274ab2461ee21c4e97e48b5a4a8558e90cb3c4578f713ab5ace25e13a2bcc98f730eb58d6adeac83dc5798959c3a2b5ab29d80c24ea4615e0e91e23bc612742acf75ad7b08708709b16e32cf11c6458439ee2d25d53705bcf116f245cd1c11849d54c0b7214e11421de3123093a08f38c4f9160a98de558b70b732cf7022c5592a7095ec797a34256464859c176e5ae6ca96f3369786bc6ed67624ab97f2f6312baa4630e5ecb3864aea1ee1924e8c4aeab6aa62f61926c4c4ace5fd3b52435e1eca117b3a411ade8de94245863caf0b317e2bc27cf119228455ad6d58234af16e5ec5ec9b0af2ac4fb0e1e6848564b587b3bc3bdc10b317e5ace927521)
(br 144
(k 8 12 0x4698f5bd8b2e6b4850ae2508e33c24e9de2e27491a0a111a5a89f61ce0b2a2fe15eb49732e209f1de468f361da118717128430e5095e1e684b4a0af0bf15e2cc8d1a1274c908d0bf684b88599e22ac69055c8b2f6ca846ae26083bc798c35c430eca99731e116d2ad250b7a1361661de4d95e17b38c2acf33042464684688f2ac69161274584c3860ad248b5a0ef18661cef2847985084d9862cc5b9e230e244ab22c578778ac9424e84883093a2bc509d217e1221bd230c311a798ab3059d)
(k 9 16 0x1ad0a1095384254f363c2f44a8bdb5a1665ece30d692a79971304684bd877877af6cd86b57b65cca85eb160b59712cc458d695e77b1ede84bce3059a5e30cef09b12a0af324c7b5e31eb69e6c382d42fc578b515615ec78c96b46d18f31631eb58508ab15e26d230ab142648c796e4a8b98684c49426944d8b621c54d370ab16e32d8f2f41423d89b0a131e5eae27b81bd6905b8f2278b48f624654cc79610c11123a470ab2e68c792f0c796e325536c42b23c84385d8ab166c79822d448c4f8b316a4484f8d892a648da16a2fc1bc919ee54cbf16a38c891560cb27c5789d0cb16655855a462d4e10f71de48cc11a10c12d2c78b5b125097a1de46421c9baa63cc3dc748bd30c0ab1365ed873cc5bd2f18732e16ecead6d2831d8f0a13cd895c434a798ad8adb2e1e6b78b6b0e5ed590559af6b4d899d1af61d530449af142304cf860ada918cf96ec4a92ba826c7484f8ab14ab6ae21565cc1b43a4c996d5c4284bd6f48b05aca114a6185f96e1420c9214bf2ac27c50ad213b5ecc79367b827c4bc6f22c0de4596e0de27cc30aca6e1929d92f31e4d85f8b598f2ccab0c313679b0e05646d30c9b11610e22cbf0c308922cb7043169136458f30bf2149f0bf2ac26c6196b2ccc10953122e65b4c497a276a493a7882a663cacb5a5d40b31562fd596b56d1ad6246d19d0cdb3a63d692ea0f11c2d896965454cc785bda52eaac85ed6f0f63c2c78c7b5eb4b5a17e1ad5ec4f9e2c492a1362765f8c904d8bf8652ae5fa7613eb69e254c32c7bb1e1532ace30b519235c324af15632cf35c509)))
(br 132
(k 8 13 0x5b85296313a2f62b263d7126c0bf7047925430cc90c31b44589b0c32542d6d2ae25f8b896a44a760da16a16a59ae231e4a85598205a47911a919669d826ca5067966918d322415ea1821d432cc1bc95324f30890ab1363685b92a07f5ecc496708913a2cb320b35ec6d704d697e0a52b263c9d93631e26cb709db1e31e0d6ccad62e6bb85ec3f92ac4966a185982d4b34ec2cca194a31e1829d8a526c1669d89f18f26c895c4f107906d0fe634a50892d40bd8f2624ab276c789d95ea18c938c052af69d9561c60718b655a761666992a708bf96f06b63c16f56464b5a2deb886395763cc496635a34c638b717b2fc618c7b120bf294578b713e2762f661966b89e22f62542fe186bdb82079255ad26c61c618bf5c4f70c33122f64edad3840a54ec7f0a5136af8384950a54ecaf38d37)
(br 181
(k 8 14 0xd29690778f622c244c319155d8d02258d27c558bd82ac7d1bb0f6619576349504aaf6b4b820bf18632e6c4b30af38459d890c7b8e6ecc59ee0b330cef6342ec558ef2f6b48b48ab17eb097a15f17eab8428ef5a448cf30851e621e274ef1f430e2cc2f659b2e37e65d7f37656c5917a618c58af9872842ccab06b1de3dcbf04f97e3ddbb06ec6b2845f8b19bb2f42744488d2cc14c2746b0e12cc9530c0bd3dca11c21c2598f310f3bc7d635990ef0fa2d430c5a9e6585710890a1112d0867cf76258d34a342225752d25e82acf12eab89210384ab0ab2bca11731991715b4f30bd332709663e861cc78d637e1acb7ad24846357309099e27c5d8b7156cf9160c92cc34c8b3bd43)
(br 97
(k 9 15 0x19f0b6a46c48b39571e2c697f17f2ee2465dd69169332bd92a2ae664665695c46245a4c90e91de33264afe09b5a5710b30953257b0e10bdb326484d9222558d0598955ec0bf3dc955a41eeb4ae209b3dd8d2dc1a45c41657b6645c46d17b2541b4488c9634a56c4142648bbab61925985a97b0f75a4c69361e66346649b0f325469464ae2528d28cf89b21ecc8bfaf65a42f654cbd0f16b428470b3209b674f7634284649e6acb0e2c633e5fd990c9624c98c959c2457705f9676ed7b17b276bf8cc85da5eb9817f6ed99327088488e97245dcd79e2b1b1a2ee2c6c6aae2ae326c697b4846546b4abb325c45fcbb852ae2b783dc911e255d892f62a61976b57708914ac4aea1652be2a6372afb32bd8528895c4bf8bf8a9af61ee34d775bc5dcad8bbb3648c5dd535d59d01362d8b73c4698d084da467b91212a748b18788d32dc58d231632942ac870d09ee2c6918919a6d292210e1ee4a826cf11ee4488d3258d6c42ea6484d97767c324b69755ec26c911d734247c3cd7b6645ec3cc56cef5952106916513e488b50f122425eb986249d54cb1b421221a43dc891535bc5d96e23603597e26c914eca98ddaf61633dc79912ac83e84e9362543684a8ee1e244992c6b0ea48b78b19755244ecadae2336bd95309b12a7b8af93b2f62b6136ddaee5c42542acbf0ef26d533241755ec2fcbd89b3dc634e91b463458cbbb125fc31a7b9975ed4917b485230ba8f15ec5c4254b89d2ad8e12dc4ec3dcadaa65dc27c1dd5309f2b6bb8bb8de64855b661692eaad8b48bfb1a9d8ce8c6b362ac5daeeacb0e1692e231acb8f74ec5247bac62a62c6918f70ef2fec6af62eeb7823ce92ec6b461d490bb2de32e5bd6348455d7166c5a55b65537)
(k 8 14 0x37a3dc325691421e22c92f0e915309150cb9916143284af14314269a422c632425e4591b2943dcb70f348c891d92c62c69185b9121ae32c22ce32945cca9869aeed09222c648c48d533425083c4893258d1734854904d8a10f7224648e35241492ddb1322624324448a15c4f11ad5a53b0ab09f3cc5b8b4816e33d89342c797a09b1125e8b4992d687896917b5cc27d1b5c434c2dce91922d25c4a14854305b84db1e3257131a18963426cb72f53b058c9b2dc2da52aea35a6c457c79b4a64858d9535a908488890e10912844494a12210a244a10b7225b30893258d1c90cdb1a488c684d922d8858d8d695a152587)))))
(br 182
(br 120
(k 9 14 0x31a2b24e854c9d1536fc694ba98d564d10bdab22458719509b61cb51890b50bf24419648b1e10f63d756846f5670bf1a12f424c2f4f763c5ad67704cb17a116618af16e31a68415e4398963d7508b16e43cbf0af36a674c49bd59cd104eb825d4e2a9237a2d6d2ae2a0812edf82cdbf2d4274af3cc2bd6b0b52d637e89845ab25585a82bcf70f75ac31a5a448b0eac91667861ccf0cf5dcc784397719e55b262822f48482f4f73442f4175b512e5a89d2dd431872d21ee648748f763c294b48e19692fe5ec66cdf995635591492dc1b4c68b896a6498619e6fcaf97f0cf5ecc78b38b532215630c57b7e438c38c92d210a5ed5906fd9d2feacb1a5dcbf052b1a1925a8c695e16a2bd8f16e7b9a205fb76c6a8231a11b37aac9a20e89a2b3b1218d59dc1063567345910855c45ec0851124594a1561f49105f8ef59cac8779ee4e8e481f5bd564bd63479b32b5a7608b1eecd89f04f99d18d6eda109f32464cc6b12a986355356462cb796e09732c798799672ac5bb1e32630e2dc5ecf70c4afe749677145ec186dfb0eac85b8b3966c7a763123125f83e8c693a2e61eebf8658b767c7790acc852855855b1e2cd591992fc5b82fd9919756421ec6ace15632d8f21cd104f8ab21431c31c852941ee428c78c31de19221d9f6f4c10d2b3e724b55c469427c0f7664bf08b15665922c68634f718217e4896a08732c08a21d992fc6193a31cbd5ad33)
(k 8 15 0x6d6b4564c7b829984384bab210e3ccab17e3dcd10778d1214bd04da5e2667185b86f2e616321cf317e6885797a05eb1e9d99504db1e6246244d8f36b5330bda76126a99770af63cd13dcb55a4648af2865ecb4868b5a6b4a998f684c49694cc62410eb489994a2d65047d344f31895241235dc66d53312a49d2141684185331335a42fed096915e688185410717242a6e49a14cce92f450c61c63d334bc68463cd15043254938cb50bdaa616a2d25ec5acb5345430e6b12524b4b0e10e3bc3ccc4a920ab16a799a21e6cc855855ad626cf70b51565e8325530478a54bc5b8a9936c79c699982ba82ecf72b25dc1763cdbf5ac21d8f16b2dc1565795338c3dccf8322724b531a3689d705410cdab20bf93e2ad6b3dca984d8b39e6918b88b59a254cb71671ee1e627ccb09b2dd8f17b0ab19930c5b830dbf59d6b2fc2ace34cd09))
(br 94
(br 112
(k 6 9 0x6b8fa13e3884ecb7344f705b9c6978b089d1c4d707123c2dc439a2ba81d422c710c21163e84f8b2ba9660bb9ee5d497ad2684b497b5d4a19410f74ed8d284b5)
(br 172
(k 8 12 0x5a4c12ea718f7059a8656cbd9e217b17b6f4cc9e210ab4a7621e286b4856d374842ac244cf05dcc356d373c42ad2f0488489162ac5987b95e1224d84890f2f65a4674595bb2fec698678a76c386082bcf72f611634c57b7a31c6f53b0c70af1426785596e32e3bc57ccf1990b35ecbf1433dd3b1960d622c618cb4bd8d3c56b07b8778da2f64284b8a10bd9367785ecab38d753044bc5cc2ac6582459f2fd6b0af33ebd85ccab196c79ee909bb276c398f18756c3dc6589db1ab38b38c9ab661d71055996b780d65f87b88b30c30d0f22c4e87b89d2accb63463ad60bf12f32c8518631d730c11ad27418f7649d6357b3c533)
(k 9 16 0x4cc2ad2f09b3dc2dc558af17f26c182185332843a43792f264f10a1133136284e31e2ba848d331232642656b18d285210b59e226630d212744dca082dc894bc584d896131e35a9d89daee5ac89024d1b344590e21a1704a15a4f7077871a66ba863d332d23bd2f0d696a4cc4dc2ac4da66ba9ee608898ba92619644d8f0baa8231663cc6a76b3832c67b1e13663d771a10ef54c4ec578ab63c933dc116cd9712ee2ac4d8504c7196c78778c31bd2f0ef19e32c8f9770659162bc775c96345c41c5415d458cb384faea284c75acf10c317726e7b87ba6618e28632cf75ac0c2558b716a284e34847d6f435a1336b4e6b3212f6644cdad1891b45ac67541615a50d8b0a624b517731e4bc1855055f25e458a1067b1e9d86253359c44c30c659ee11317edfa8250c19e508c59bb2fc4aa7630a1423b29db329786c4c487ba665f8999a2133624a1196255675ac5ac5a8d10b990a1744aa82266c496ec69e20d118d5ad431a50b590acc817eb5b42c6a6690850d690b496763c5a44eaa69989982a6a18b5a667b9212d42d2242b59ee2ee2eec79e2d2b9a12109084846b2fc558b55aca9865b1e999ee186312998a99674bc345430c7ade5dc614b78bb81eeddaeea9a36624b7504f112138d8d79491)))
(br 78
(br 198
(k 9 18 0x8b2cc55864d952b23bc6553730c48c4dcc30bd977524a19de286799a2079b2a2945ed5966459cc7863d673cc285531ec2ce5f832c8d48c9112f17554c32ebdab27b8b798f24632a295533a5330a102dc619422fc704c94cd9905085b9bf2fc55a66488d30ab0598af23430c1f59915e508ca86188b10e27c912fd331a677830d333cc05b9225fa6617e529d2b5850c649374842ad5905f9a232411611a9d8973442765f98632c5b8cc9922787b0ab26e1bf5ac1a45dcab14a16b5dc9319927d3b13b2dc6fc9da6e5f9220cb2ac1b91c12256b2de58d992fc05912ab5b3264a827ba122fe4eca088d09514132c244d12ace11091493841a23729d87b6bca08d3122372c28a12927b8e92d417e156665330bf5045b94a16632c7d04cb4a0b74cc711a2ac812a5ba125ac61863d851673821664a865b0ad0a66348cc8664bf1eee088496b6442d6cc8915653b1c105fa122665acb713b654956246949d868b120d1644505c12824ccb7b7e6cc2258f276cc8344f762470567424505bd1091f41ee1894ec48844a825f9a2528d2ab2ce85653b16a2b2618025745992443e85ad852f648461599564c4a661c1684625992b2ca9421870618bf72541141704ee94a16f2f6998619991a6c3ab217775cf2b121937049d97f0abb82bb8d9b124bd95524f1)
(k 9 14 0x2944cc68ab217ecc891942246748f74cc3dc5594363c525771872d61869b82dd875244dc5dd495ec11af08b5ac299b2a3821921e4c5061b0e0bf3a5332f61f4416f43dc3dd8707b12230e5d4b98559e6cca6616b5d42d6cc8c9ae65bc0f663cc55d5331432d62d6adb0e77ab2908c9899ad60974cd6714116f4859116f5644ed7b16b2864dc33e489674ec31e9bade27635e5f8afa6ebd8a1a4237e654cd8b3b1263cb98664245bf2fc0cb9225f895664ab5ac2fc345895ed333dc2f6c289d9a22ce234266ac956cc9c2848b7196c795f18f2f69d9411415ac344a0aee1875acbd98f3425047d16f0c52e618f4cd6f66418acc8314d30f75ad212d6cc89b09b244314e94cd870d15d461c5bd331335acbbb4aac837a665331324bca0b0a2765ecab861a821e6999a20c357c5d5592eea494a242504485332f62cea4b2a07b2aec887ba662d69d87bb1ecc84ed996442821869db32b39591645bc2ce5faae32216eccaf616e63caca664a84ed9f02ac5fad663d994cc6455713b5ecd10664acad663d330b3a6666541615093c40f356474a66199564d117b0f27082444ed99344186bd90f16a2926949161c32ad28ac8244ab16eb797f12f0ab21479ace5cd99195625333c450c2eea48c358cbd8a48488ad97b265591590991a5bd159159332a19496558705dd872444dc32599292ca8df84f0cb2f63dc91564d116f1736541e25cd992eac78ad96f31e12219365d995ec24587077a462dc2ec2dccb4bd73565334845bc67cb9b1e18e3cd7b2ee079a461866655917e1563125f8b73dd7b0b38f65aa762b26641a55ec2fd994ecb989d98f624f713b384910bf8f62decf87baf61eec48578ab1c237e4ecbf0b73c4914dc66419d565992a633ec7ace2b233ec7ade27654d6101bd2359cbdb121893dcc799b5cd33425ad))
(br 198
(br 62
(k 9 15 0x112d6819e70aea0cf24ced89d89313b50c99b5e504f7344a487b8cc9490f74cccb0a49223242b214958d99244a10f72941a2285590a4942489166185584d94a6381424590e16722c952ea04cca16648b12eac9662d60871eecca761562b23dc48a766884892a3322452f0c34dc0a12f661ab232452a9212a44c2552f16b1227ba82578685ad1c90d15a4344344f725e59da10c413b5a5ad1b45082263dc9d992ca8ca975295492d4f113b1371995055f137276578254649762b2558af3cc0d14ed6706d38cb50ab1222544b9c222616659c950956b431c48ab215622cb393b08b27659b327881a24b88d2bc2dcc9095192558136918ab2dc6592227632425468a6e192a0976035a7635eb49613446e5c12825a9ee8484ccb595e58c2d6618ca96b2ec196999562d65b9ee16e4dd0917725e7181165d9e624663c4cd6b1bf3cc187244c3284af0578cb244918ab2d6489672ec1244299224650c6496e0bb96b30c5b86195eac9427b8a992f1530f74bc9138c30c0913dc32aa491661942266558b30aca92579e2ed8558bb0f750c2454930e2f62ec788f7122524c30d082bd672d2deb1e99822cbb133286578558b315e7885b9c62462945b85b9a210a648a13dd950bb98f3cc3cd2316e2ee71a12d785d8ab0f122c15e31d6b284718b596e14a264244ef0579de2145b9920ef2bca10ab142055ad64bcc32442145cc9112e5b9ee09791a559c6022ca15acc307bace22cab16678a662ce32a488d088d5642b2654f12954966521)
(k 8 13 0x266c28164f73443dc689c20b392a598b51a216a2bcb385d85db322bd5938c4ecf30619221225d8af0910d66ecb19229d8c92665f89d866461a762dc9109d8911ac0b23587122cb50972ecd10d1156122344bf15e36833a449763242ec3f96e2bc953dd0917312e2d657884839932698578bb1870c3654990bb3443dc71a129b85796b0d128630cf70c33a433c5b9c6488b5a5e0c9b2a618244f73454917f04f8935acbf0b72ac4d8cb05f8359deb592f136618558a996e4b85ed59077ae63326185f9d2b58b59e606132d8f2bc2bc59cb996b664bb4cd21))
(k 8 13 0xe31863dcb58d10578ef0c13dd994cc214214af0c334c1869b9331c6214c12b2ca82645b8cc95730450b7a3e8b797756c7b8e334234a5b8acb1ec3850ad60af3bc2bd591c62d62e65ad591367ba6613237299b2a4880b71e521142345bd1220c14cc182998d10b9a426143dc688da48b721a2bb86890aac8e15a421c6649515f6b41a64a9e616716e324e31995645fae20ab38cd10f326e08b3cd434842424a9ad0bf5c42429993714334cc11bd0ab1b4890e317e6484ecbf04da6631e9ba420bf484718d71b4910bb0c917e9d9a27b8698af38509)))))))
(br 121
(br 153
(k 9 19 0x8f284c313628c30c9f04688715727d7d14a16f23c55c9f63cbb18b2fe5b8378a304f9c2ec85b4b714a1873ac54cd727c2ae5ad9f27cd70792ed9b0e11ec2ec65a5e0ea384c35d4d78f730e65569169724bd86b5096943442246891a3858d0d11022855d0529674bc4f97b5d58909f05748522c4187b384af05791a2dc3d8c316b27ca98d097d4bd6107089091a378468469122a6234792dc23457ad605b88f22c57a422e23c94a7496a055cc127c27cb535c27ca317132c38661d7f31e27c102b7aa65b81d24789b182b785bafe16f1bc23d874bc4f986788378af0f615e15e15e658f607b2bca33842bc6590e06967c4257f2dc5fc2feae8bf9de2da35d970cb63d6b2ae4f854814c8b1063165bccb2bc47833eb69964f89b09b28c16c182ae93a6b8b585fd6b2ceb696f08b3a4b717646a460a31ec0d690674af61ae3364ece9234af0ef15e5d86b8b70e90c7ade3d95e4d820cc716f2dd530a51422544d81bc9b3bcc309b0b898d3a4af09b1125da5e6484a9ad0691865fc54d6f15363c9789d0b7304d116f0fe314479d61824d81a2cf84fb1eb592f0b59a2bf897aa6ed847823d7b6241bc5798618f2ce478af2341fcc786f54c6ac63cc998731a196b4aa65fcb3a5ed78418b38c7ade65865af62f6a18ba89d26c7b18f0a9aea0a55d52f1756244bc9d087304d115d1bd3049b5b4ab)
(br 157
(k 9 17 0x2f2458bf8478c4942848de1092cc5b906386b584183f96627420ca33441af5ec6f30c294294c11092bc27c294cf30d9b05198a2cc23c3045089d0f72949f30c27cb715e0cc881424a30a51b428cc333d8708d25e03d96d2ceb48b6b1a7b90908117b2ce3795ee18478bb4bc5b89b0fa35c5d8fe0a916ccf18d1795ecaf07f1ae0d6624b31532dc618c496733c6f15315e30c33cab8678af6c42bd892355d6bc1fc6bcc79ee33c214688e929442474afa1d22e8508d11ae4082ed8f19e1d2624af5759b05d82bc6b9ee2ec6784196ed7b120e1625c504d96e2bc6790a18f634b4ada1ae18f5749f16e2bc5d9d2c396a1660419de8484bcb32d47f1362dc0fe5a9790b561c28477a125783dc1fcb52bd5d0579ee618978af0848b67797602d48d14a419ae2122d4ae96616620ca1146679920fe05a9091a23f84f5fcb30c695d5dcef13631a55c4595d1611d25a93e09d5fc64c9f16e51855c7493e2ee778a991e6180febb9de21c5b98f0a116a4f8c391e5da6e0cf58c5785fdbf0b365ccf98f2ce33e6fcbb8fa31a5aad60b723c598bb3442841bf6247f31e5988f1a226c1fccb94627c5b8bb19e8483f8d78f72bc07f2bc8d35c376b597b2ee67c9f08d33e5b8bb0690c11462bc8d18911a5ecab94227ccf57523)
(br 155
(k 7 14 0x1652ee1bd6f1a205aafa67cab0d15958f04d96edfade11a11a5589f61c0fe5589f5dd430ab64c08f156d589f0ab65c7bb1ea9855b362de3442cab782dd6f6fc31247b0e376bb8bbb3630e4fa865d80febb976136cdac605babac785b8ab5fc36663c63c3fb7e66c8d0ab5dc33e68acab7815c5948b2ccef0ab27c2ee594778be2ca1a2468691fc28c5b88763c5f4bb95727c63c8f2ed8b)
(br 161
(k 9 14 0xa9b321bf06b63ccf96f664e12da0b754c2ec8d324788315730a934c34d870f115ecd89f0b99d634cab0cd8f654c3846995627ca11212e23365581426999e2dc63cb78e12ad530f119f2de63cab59438466cd32340e1664a127d6b22c13a5d8d707791abb98f0fe2ec7b2cc5bc9b06f095314ab0b796e7881ecaf13635c638bb06b2aca101ac8f2ac2acb595e2ee21c21c8d31e5d8b734c1ac9f42406b23c1f48703790e23c9512f2745ac4e8fe09523c2747f204ab04387f11e559661560693c4b32942ec2e6438b9a5e1fc1743f8a5634ab23422c254ab17611e6987d16f043a3e1fcab08f95631a69b1ea986984a9562956507f234b734418f33e849632f6040b76d68b5ae25eccdad208d2a4508a51a2c6b120d165416e688f1294654b2bb25b42cc448a112a3458d0810d31a20de3c889192d8b5a1a225e645711792d2d684f837a5ec38b48d15b42125a5ad25eb9b8a428b188d1bd2f6a9ac67858f6b497bd25f44bc2a444b5a54c46b1a1217c47d18d19231eb88d15945f4b298d30edaac204927c5990a2a4b894920464826d773b2d69611536458f2d62a60a963cc38d16b5a11b55c45d09b08127c5bb5a5ac6b58f1ad684c495210e2acd12923a86b81eca9754a486d5875c46894a0b310e37ac793e4bd7d5d40de1fc7b07927c30e31a4f976978a996e0bc8f65295e2421248d3a4b5)
(k 8 19 0xc7ad245869b1a31a558c397b18907799260ad211a29474b1a618678d30a1624304c9156848648a119d3625586b4ab63d5d0ac8b754c698b98b32ac31a595632ae2f661d21392ca9a12e2242be8b8b4a392684c3b1a05da5eb9af2748ca8469d2192192748a5635b1034c490e9294234a91c2c685ed7f58d890c394a5c425e52b1230ed697d5d4b50ca85da5ec6897b0e2f26c56f0f11561d264af605a9d2d88698ab64c34c558a56742ee376d0b1ac488f8b7179565750a11363bcc954c664ba85f5755ed57045b36142294bb05a91e4d8cb58cc30479862cc5b8a982dcc15bc1c25cc6594a2557516f5ecab12f366684685890a9aea624b72d42dc558b534c919a20c918d48c59d952fabd8be86492359d9b17f2ea0ef6c4bfaeeb9891834c6484a96a5d8509960d33249b5dd6357549)))))
(br 112
(br 157
(br 174
(k 9 15 0x17d08f48ca117a2465382ce67a465981ee5e9ad2123795609d1bc848849565b817a2c92a234488e7ac65a85a85a942674192bb96905dda12d42d523624750c516b0a748c2bcb56248d0af48cbd12237b1208d5dcc515618a5b84896ad683c8af0b3059aee5791a32458cb531ad88468b30b314e5aafa248bb85a5772cc29ca110f28c314cf17735a5b8508b316e2d25ab121091eccc9892ac5d03d8cf1772ac5189f0b18de53b6236233e30ed6ad2192b385a58f0bd32413a14e5e9560fa64b42bbb3a2ee5a45dc2ad8b6c4e296e16e2342ac2adc527d6b214186be84f90a18f336bc9870b5624625672d63626257d1bc2d40f26483d8c313e5ab4205390ad8af216ac4aee33e17ad298b2dce917d0a998963c30daf0559692f5773dc62cb199718917d3bc2462ad09356c7865d6343d7b12331235e74ce19ab63c34a40b2e15628d8b5ddad05e9922cc28ccf16e2466186b4cf1865a8c5956b387b8bea6e43c27c33c4faee6483d8c694e2f4ab67d61)
(k 9 15 0x1ad31e2f67b85d0b2b3a0f70f761c68b3a5e861c7bb3ad6818763cbd7343dc538b19a2d6b12bb834434589175b90bbb5a63cde9332d62c6bc82f5773165ac62d7917963cf758419e58c810951ad33d870b7344102718d109f3bcaf0578ab30e718539de5e90a2d25ec2dc3a45ec951635f4c36c40bd98629c529d2dc86ec5f5676e5895ac23427cb2845b16b590a17f57c1bc18637946b3861aca1a219e5390ac3837854cab19f594d6919192428c35e5990b50a916535a186b192ad88d89a22c6b48c38af0b508d0ca539ee07b106579de05a94230e5385b9a20910fa234a7112d88ca2ccc30a90bd3322a59d16a16a16a61b12344551245ec4bc4bd995ac34577169332142548aa03794e2dcbd14a1c65582a96633d870c797a54c5e45ab5ab08538509660b323433c910a716633ca12d41225a96e1162d45989d2ac2ee5e4bf8c7ad6dd82a58f332cf8538b54bc2d5672958917448c878458f72d42d49f14612329c688b52bc0a55e4b52d6678418878aa344b7033d9f0d63dca70950d67195642b1a0c929c294ab1772dc30c30c33cb348c294548678ba254ab09514a5f42e9420a7156142678ba5ab1201546191a27450b3214640b3a08d2bc598b71562d5891240b32d57d1b55f4bbb7a5e430dc5312674186beb1a54838ca92ac11a598ab16e30cd1046b3a624b498d17b714950c30c32bc6786ac7b13e28c61830ca748c8d03d92a55831e0f6409c627c29ccf186bd863c6f58c2056931a5ab5ab08508a990229cd68558c914229412ad696a16a2aca738c29c678812dc29cef21509))
(br 155
(k 8 15 0x2cd232be2461095bd7708f57cc30c48574ef4cc7b9892cc53b1e918778a716f2cc4faee18e18e4f8e357c2cc1f56f16f4249996e2de2de43c57aee66ca9847abe65cc31ed7b0ef05ab1211eb78bb87b31c1ec23c5d4a330cef0c334d2301ed6f0c52ba5ed7730caf13e0f61755bc34c6198967d232dc186438bb8d32dc3bc9f54c27c5b82d49f0a117b27cc331c2d4d357d5b01bd5b10f10f30c1ec6196a5baee16e31c5d45b94e19243cc354c2b661abe7580379c6bda1262c336c499d362ae86257b13e30cd5aeaaf86199b0ddad2a18508c3aeabd8bdb4a17d15f38d7b0d350c35ebdb5618e19138d7b186cd83d83d8e35ec538d36b509035ab0a12624d89751892857b5740fe598d10379d653b16bb81a57b15d2de18ebd8f62be6248d1bb2f615e29cd35dc5ec6ec6f11e61a460e315d3163f87b8c31ad4257b57c05929ceb16934c6191e17562cd987185e94e2dc63b1e2ea5295943c31c9f54cab)
(br 153
(br 145
(k 8 15 0x37e2f635a3d96b18b09d5ac1ed75624ef0468cd8bab7e3d856c7b21cef056c7b3bd892bc558a984eb122a615cab0418ab14e4e8af1731566ac5cd6b0b594eddb1e1755ecc482bd7b63c2bd6b2cc7b31c166b799f2fe2fe2cd892dc10a578b988484e8f231a5488d10921d7d16710e0f65396f15ec7b5a2926b45598f5ccbf9672d6152185752745d48b0651672ac528b391a5d4af1755a46ac1d429c8d2bcbaaba15e84b1209d5bc3bc870439dec7aa66582ac59c6ad731675ac574baab6778cdade4383584398d2c25bc2741f8875d47b08728c2ac8b2bc196878871165b8564dfaf656c5ccadb360a156c13a50895166b3b120e95fc5fce18bfb6eb385996e5bd6b1bcc3)
(k 9 19 0x5fc32d0f16931a5742159b07f2ba0f71bd9b17543c314af1ec3126591a55855830ebf8de0ab362bf95eb38df8124de8578ab6ad7f1672fe778baade3780f657b364385a96eae832caf17f29c4385396e879861bf32c2f432c852ac1565e9692122126359d05e8c71962ad8d212428b997b21e0b30c72d4658a10cb43cbd7f4254ab5d58f0558af6246accbac23dc192d0863b62ba84e9ab15e362ba8f72155d27d6b0424b70a1175424c70cb21c61ade10630cef0c908315632d8f30e4f85d4ab14e14227cc716e16e16eb598687aa62f219214e55b0e17964cc5b5e14a192328830fa2145995614a33a42857a1ed885996a16a5097a17a4a85588b0ab21c418b53458f1891b10b56258f33a548ac852b3614ac4a9208b62c2accb1bd5ad6707903c9025a8c7b620c72d4a90eb152166254ab325ad0548c707b2f56b03093a2c22bca90b397aba9960b762c2cc638c35ac5d4459d65a83d825457b62b5854d752d6584a93241963125088d1943dc174652445386245ab1e16ab59592f4244548a1189524a5064b624a8718529a11ad6c573214ab6341564085a97a071d9b1c562d8f5cc2d45e9c55ac3123bc658c4b16c7aa631eb3aea2de15632d8f18b59caf0c59532ac166c78ab5acf70558c7ad6c685b9d6585875a52f))
(br 161
(k 9 13 0x2de6986495e55875823e5390a1a62bd892ad8d07588f9a22bc5a956ba82d231e5a9a65585baf68487b82aca7634ba855a124f83328f8c799929ceb18906b046b1e539a64784298e18e578634d30e0ade3d8558539a6b296e0b370ccc85d45a9662ac255750ab6658f33e539d61d67781eca71690bd5d4b51566393eb58bb97b1630ab5dd8d0d89612ad8f055b36cc863c8b18f16a55b0e11613e558b998d1bd5ec7b18905ab5aba8205ad2159b0b4956bbaf214e11a2159918d18910acc92212a14e5598e2f607b2a4bdb1a5aad66782dc63b325d45bc8f29c9f3ac7184f98e31a5d4c399e5a816e5a98e16a6790613e31c2d4cf28427c47cb717516a6799204096a2d662cb723c2ea5a8b594e679a608118738c38c6b0a56258f0a111e2127184a86b0675bcc494e2f829cd112a2844788498e8f831ca727c2f24584894e10631a3d86b2d4cf2ad5302dc1bcc69c631a678cdad2458c39d65a86881c6b9916c686644e871b0ec68c729c2bc634b09160bd61ca71612ee31cd15a414a718294a31d631cd100e48f38cb50ccaf22cccf18d18e2d4a75d4ab031a3d98e538538634638facc96632e1226785098e55829cc71ee33cb55ad2f)
(k 9 13 0x2ba28c29cd31923320bd29d8d05391aae816c5294ec3956047b1a5e869aba5a8b5853b3219234cc316a36234c684b5574e9031ca748c2de4e95614e33cd30658c92f45bc6496e14e6982f4d690a55aba14e27433cd305594e64b0e09548c698c930d9d12304bcc795659d991a6b581a6b4ad65a8634b5156c3b12048d7b1a134aad86ad2358de117730d5b2f658c56c695632dc916242fe9182bd771232dd5b15f31248d7b67409154cbdb0e17929d572c6336bc96a61c2f6c3b3a4282faf0af62462d49105a97966c8b3a458c16e48df91840ca32a91bf2248ab2f2b986bd675ecb187484396ea98aea46f0b12c68b99230ad9636b461ca55dc25e5292366c30cbcab216a0ab31a52af214ac3aa62babeaea2f65d45d4ab1770a50a52dcbab1a5f58712314aca814aa981565297d6258d175791872eace9521631862c618e634c348d890c32b65ec29d533a456c48d950a55ecce861aea6889795333a186af8af864aa666d8d08b3a44bc8561c57c356918bf99f56d890e92fe5f45f57566d5d0e92a65d57966549)))))
(br 103
(br 120
(k 9 14 0x6d3044f8ba8519826245d06514a4085b8458c690a528599920cdb12bc987174312bcaea5a854cab085156cd8215535ec46c2959b08518261d7b1a42366099253830431c8f0890c723d75294305590b55f4c30ab11631a2ad2f19b0cd90a5a82ac8b08b285531730c517acd866ca10c52f6b98c79223365596a3d821466d8d22d2f5e4294bd92f0244a522d9b0a9a3616acd8a9af6c38be84294a25e215792ac2147b29c07d1ac63c63d8d242458d23322f52f0af0952d42f4bb9423365cca71ec182be88512f29429d6516a55ad6a18bb83044294e18d14a1425ead6459091872ca294624d897a5aaa63122f4408b598261a620a310ac3842b3e10ab48c48c78852858d38a5e54917ac69572c62c66556930e08122c57b62428378284bd14908b2445d635892d45dc3042cc5590a3e88b0951992142ce1425ab122143e97ac6ad6052852b32d881f4cdaf6e2828d651570da528598a12059d0696b48502fc9f214204a316a17e4486286d312528ce842b32624409422e82955708313e22c55ca31563698284852811ec6942244bd05e9426088130d3b)
(k 9 14 0xba96a3d85a9750ba96a2e9163781ec548916244ed6b0a157422c149245890b32a4b51895745d634848a984f827d8b32658c62d5d2d454a76b0846d890b9b1a4285ccabb36539771775ec156539751990b55d48516d15329d8d61c2ea46cb515315361cbb95f2ac3365aab62a666d7b5e46241822bd5b17b2ad7708d1925f55f5742d25597b2361923d8d8b1a24245840ad242989153156b096a33611e2145cc5d2ac22c116cd845aa62ac8d08b4bcb561c14a2e648847b3e5591b0a9aea58431e69b1a1732ac7b22c05390a35abab361565ed8f1ecb50528b29160fa11ecd96a55a5ebca862e65ec625630beaeeae854863cab6240c92ad8729c2ad5d04298930e55855ababd8235b106358f424b4b12574b554d310558de0c38aa2ad8d174634a519918258458579324524548b0989236bc8af1790af215690284488a96258d18d215872d428c1748511e4aaee1bcc39465a847b125e8c3966304a115e091174584c929c31ec485ed635841e4850a314e648b0afa4683257b1870f23045d11a2d4ab574204234214a33241b44085591a528ab846b3a322c494219215323c810ba0895c4d68bc94a234853125a8174b50c391a2c23d87f10e6486248f0c691e55889294a94253b38c2ce618adaba18629d770c11422ea304c308f17d574429162b6c39790c92ea53b3630e28d87186ce9b13122e6a48c78baa920f6649795ecadaa608316cb3829c8332420d8f05b62d6b0b318e2f60de8d94e2d631614e2a59b1655ac8b34d4306483da86b5a5e186142c68664835acbc8528ae9092844f84248303ea125844186516ca7324167574b305ad672cc8b15d022d8d65d6b29c58421cc11612ccc348c33222ca7186142106bd8a50a7215090214b342459d6b1992f6bc8c355c5acbd8328ba25429c54ac22158d0832f60f22449f02e916508b3574bf4ecef))
(br 97
(br 119
(br 157
(k 8 12 0x2cd6b2fa378bd84e93e3dca504794a17e5489514e2cc50a461ee3320deaeb9e2f66ac7baee2f2312ae8cc8f76c49b04e8de12a46891b1215e3dc6908d3258d17d046992102beb3a848921220f6c69522ba4887948c35ebd9772fe378488ae91a2f42f4a926c43c918bf20429c5989d17126c2cc4daba64ac209b5642f666c9f09b3dcb28de2f613a8794a16629c4d9922ae5dc3257b2b29b84d8cf9a526e2cc64ad22b659c6bcb3af62eecfaba91982048af655cae8b21af37ebd95b2d62bab397f1bc3256107591a166bd89512255d770ab8beaf67895d17b1826492326ce9)
(k 9 15 0x18d5dcb58635b10875acae9870e95ec624c1744332574c6b3a30ec493a1d61ec5a4182ce9b15ec9b3242ba6557b0608d60f659843996b3821c4d98219220452aea2ea3d8ba9bd2f6748beb12ad83259d052b326098919931a31a52b622f613a528c90c927c2fccb5d5530c133a0a56c58d0b394a2cec6b1217f33a2fe6ac3059f6255b2e62b6bdaba152192ad86494a35ea984e8c95757548d490cb17664cb5a5e13617ead84787b2f25642fcc95ec2742d8c908f3ac4d99727c56452996c3b22598f708f5ec30ead93e43c3dd7304ea1e21ccb0cb0cb22c2c25d4579964397eb5865859c475ac1acbc8c91965ad7b6cc3dc26c9f18d2ea65a5e0bf56c0b63ae37af64d82d99727c11e4fad61eeb9b3617d15e9084d8871211bcc1045ae2748bd9692deb08609611611713057f19b33ebeaba11a2741364e982284b48b4966091575a562458422c4e99d09d6248d07b91a7485843793a2bc7497a1363a4c90910f7116c494ac6852a92574b88ae92a3c814a4e8de6083a887075274a914213a142308439822a4bd09d17d5eca998915b18e2b654c9b2c2fe85e9ad694810d690e1ec12a3d8ea2944f992baa4699826c9f09f3dc5ecbe8cfb12ad8b497509f5ed9709b64c2b6bab360ca89b11643b365ed6f065d6106b3a461c4db3a6240f6cbaeabd8be9231235bc1f59d04fb2e64575175312c383eaf6ad81ad7b64d770322ba9365c4b2b3609f64c625970baab2c3ab618756d7708f09b27cc39af1975dd7b54d37))
(br 117
(k 8 16 0xd78d8ade3326358717b16f07494ad597d0b79d22ee60ae6af8c38574c10c1244c39752ae0c921ce95dd5b0ce864b6260856c9f16a7485b8bc94ac48c38c91872f2b7aeaa9a922fccfaf62a6c397f17617d5ed970c15bcc999b060adeaf833a624bf0bf5d5770bf57c336af91eada6e023c5bab65f91216e23cb519627d3313304cccb6cc305bb5bc30eb7b561335bd934bc18d27cb0856d9b5bc1bcb097e1c731ac39bb196978b485baba2ba4fafe99ad619722c30e378284f1152be8dd88b0bb966c3ad6585891991995acbe8be97b5845855d2746642d65ed9918961c6f0a70c919c3c89d5dcb089208f2b65dd871872fe112dc8c393e2fa55c6f6640796e5995ec61d5d02c8adb32c395d22ce916909f2d213eaeaee2d6266c385395b5dcbf8d797f5ec6f08716629d6515d0b3325613053b)
(k 9 18 0xbf04494e2fa50a9215e9b83a8bd1120691f42bc7506f274c110204ecadaca478de07bb1a0bf0f71bc47b1a44b121a94a33a102d081d4912dc204890915ac490811121125282bd5b4dd75344332b784a85a97ac682f56f16f3255d05aade5ecc395d23c62458cc397b6643255d05197a2d4224a52bac697e1535ec47811a64af65787b8235770ea16e1364087915e35aee52af65f8c697515309b56c5daee4f82356f16f2942dc5297e0a51ac2fd5b1762b627c5f936bb96a17e2cc136beaf62f650861d9d31a5285fc6b0ca1d456c5d9920d61d41aca51ee5f93e3422dcbe87503c9366496aaf8ba9712ee122c68d68756246641ac4db1a31a5391a2b62ae4f88d86b1532c64d95b2fc56cb398d5fd9548d491bb17e27d6b03799513e0d60528d6654af5bd773362ba2dd5f5ec1420c15dc6355f27c48c8f5ec142bb95f58cbb2a606f5bc4f8ce89f5dc3244f88b091b9e66d992fc2ba6556f2bc6c55f56d370b7aa61925d853ad697867c8d16e0c48c2468891225ac2342bc81314bf0234cdb4211abe8de0c256cb72d45ec3624497b65455cc38caaf6468469952d414e2d48d5f4c915717d01bc529225f8ad992c385fc6b17d56c5daaee781bd573125f5b906fc6b192dc84dca51922ddd31b92cd7b03caae0a3122328bd157294bf12314a5081bc4494e28c5d9920bd14a5f89f11e1532dadf8f71bd7b26d9909b058c6b04f13e1bcf726c3dd775ec23c65ca32b60b31ee409222be56cbf8b32c63249b1ab09b56d7709b17f1ad7b61c5accb85f89f56d573c53b0cdad62d6304cdafe14621d5b19b0b35fc509164ec2f610e48d9b5bc9b02d56b5bcd793704a982142ba8cf8f29191e06f3dc4d8246379462d44ecb719b1872eaa9936102234a12d6458b89531712d65985d47529c5088d09b294792fc2d6468b58b594e648b59422fc17f5ac6f0648dedf8b790ecd95e27616a5d8c382f5670894858d5ad2f4cce9)))
(br 100
(br 116
(k 8 14 0xbd8bdabe1462f65b96b4c42f63d98b15356d370b315e16e2fc5984195e468ad9bf17b3dc9f17b54c2fcc79469d863814ac697618eb584f93609f5ad874bc1ec2ed6b2dc4dd230a318e13e1ec1ed315ac26d8b07793ebd8438c713e2fd1b0ef13113e4aabaa98bf95d2ee0aa0de17e4db324685faa64bc1365293e9d94e18d2e65b89f0d8a62ae8698951a6ad8eb0ca9125d8a99365baee053a865b82cd4317620c9f5ac11aa4846d491492cc524bb27c4dabe32a2923f89f48c176c389083dcbd6356b18726d2f02ec4dabeae86b91b0f24f92f02c2419eeae95e9d96a0b616e040b0e4d82d8cb9364397ea987b0538bd966778778d714e2fc4d91a14e2fd5348c54c1b162cc791a3625e59b5753b1cb33e16e2fc5d8d695e0f67bb1a10626d9318d5cc0de598bb0eb16e4182dd5326d874bd33)
(br 119
(k 9 13 0x4c4a494e4cc3229995d2fc1d614e2ea999365f93e13e3d86994326605d8fa29c1f4254a72cc2cc2eca7635430849761766085ccbf16d2cc850b303790a5f9d60852fc2fceb20c2b6cd9731ed3327d6b0bb09f04f9662ec6347b29d6b17531e5fc5cd872eca993e17e0de598c38bb05990a2d8308b314e4193eb585d44f9763da6616916918f13eba829c9f61d3354c9b4bc1365789b9660c117b525530f65382bc29d5326c14e4d93e1ee2344d96617b16b27cb30c795e4d84a84db1e638b98baad6584a71ed3348c59427d0918d08d2fa848f617a0b314e4692a1d55d0af18f2a61522556929c2542556505791a31a4a8f61575dca9952848598a717725462ccf93eaeac203eb1ab59690bf1768485d8b31421d55d1090f721254884ad213aaeac22e82345982cd0927c4daf617e2cc4a8bb04aaca54c2ee41a5e53ad20b31361ee3791a09d67c3293eae98206f20c5782847b2ec21c3d85fa5e4d84247b08d59c979661661660c25f8f74cc378598bf4249f2153b)
(k 9 13 0xa99360f60952665baa62d654caf93e6b85b8ab29c13e9997e2ba2bc57c9f23618f1612bd3b1ec5ac9196634c5d8ab3dc17616a4cc8495d1ec7f0ae96663c29c0ba5391a2124cc5e4a71ec2d45e47b26c23653946bf8de15d10eaf89b8bb95f14e2847b0a75947f2ac1872ac2ea55aba2ba2d49b57d5316716730414e2adaf2ceba855afe1ee156608cf85aafa06f2ad8f5d57304d97a182528a129db50bb94ecf8cd98b07b98d2ea55a66b982ec558a9936ba9632d57906f0988ab098aa6c59362ec67455a7653b0e979c615635a5dcad93e66c0baaeebd95b2dd37199362304b097517e27d5304fb3e9d861c2ad6505badea985584f966978bf99f05d96697a763ead616e10a3c815326d6f2dc61d2f2d616eaf82b93eba96a0c12c25f9752d663c61c4e8b498213aae8c7aa6083136c7aea4f8574cf8ab27c3d9534ec1545a4c689d58421cb484186f27cc102cdcb1bd136b88aaba82ea1fcab16e4d89f67d2f4cceb)))
(k 7 12 0xb51ec5853313607f2cc244674142ba8de585370c11429daba059ad69d94e14e6885982158d152d69a163553584d293a13e5784689b13e1bcc10b315e21463c4383796660ad217e32c2849f0418cb0b626c9f2a40fa4086115305515ecd9523daea999de09f21431c5aa621ee31c31a6c4b8b3634b1e28c7b89b0dc98d1849d1824840615d4bf22c136bab62a98d088b1211611843ddb16348d4cce9))))))))))))))))
(vacT 129))

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H3_R1_H1

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro c hl hr h0 e129 hne hav
  exact useT (by decide) closedS (by simp [e129]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
