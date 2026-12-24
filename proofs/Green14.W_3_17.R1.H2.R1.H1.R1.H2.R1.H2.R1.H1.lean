import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Step Green14.W_3_17.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Green14.W_3_17.R1.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @chelindos-eng
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Green14.W_3_17.R2.H3.R1.H1.R1.H2.R1.H2.R1.H1.lean (identical-slice certificate by @bigdegenenergy; checker adapted from Green14.W_3_15 by Michael Siebert)

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1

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
theorem closedS : ClosedP 6 [(129, true)] (rootF 6) :=
(pb 1
(pb 2
(up (k 0 0 0x0))
(pb 3
(pb 4
(pb 5
(up (k 0 0 0x0))
(up (br 122
(br 118
(br 109
(br 154
(k 8 49 0x19b01041a831554fa9e934264cc38890ce16c428550660342fe389861f4a90c21442481d172355573826b417e12c65aaa2e4428470ea33d5f3026a45e9712f269cc28ab04713e28c3d8490da56d53017c4788910a20c3582d2a4a10ca1742784b05e014519f13826a4ce86130233c658770a21241481d1aaa6808606c2784505a1041d8390560940e81702202c02aaa61a766d41b43486709e1141a9d50a61041782d05618ca981756c4599917a654248cb3b2bc9d33926ccd79930a22fc5388f10e1fc2d83caae6040294d3826b4c68ab1321360f20f4c506a0c40284ec1b81510e10c189525fa011060bc3b84f0961245d865392704ce8cb0ba1441481d03233d5536a9c89505cca355d31)
(br 157
(k 6 37 0x630c3314549b710e20c2186f0b617602c038621d4318290be0bc2984d08a10c07805354e689110e1bc2d87734e68cd095b02e2f4309693522ac2e84b57cc38b928233c4a885)
(br 152
(k 6 29 0x19aa688332e614c18872d2504cc995326644bc87313e5c4798cb17e2942a89912e244458770e21a40451b42a83d0460640a80154cc5)
(br 98
(k 8 48 0xf29c95245c2186f02ae3c9ab076334a951cc781b31261cc19612b63cc2e84b05e05c028bf1565a4678bd13e1bc2782d052b69a133262c1575b4b38412c256c5e8a513e1c42784905e0b414a8e285531322445d42a8390620940a8415fcab8754e4d69972e23cc2d80b1222844786b06e064b799519a804ce96d0fa5a46785d0a213c2584905e0a5553921dc3284c81917a5d8ad8a713e55c4585b0960bc8f8cf176214208ab0922f43a85d0322e44c87709e1941a81500a5b4169461420be4b9d30a20b4b49e535233c3b86509e12414afa6146a8cb)
(k 9 50 0x186064048790e619c3181726d750921a42d83b06a0cc069635a4b391b0821c5029d1392704528970ee14c268312826dc4c8a91962fc5d86f12201fcb912e0ac06a8e5fcb98cf17e0445d80567c5580914e1cc258172c25ec388d530a47cad99309d19a0ec0c88519627c3b9670ea1c42f84f09611c1f82d04e07c0daa630c17a669672b646c658c30622fc4b8770e61942981101a0256930e1bc51842aaeb68618bf952354c34227dcf39e53c2754d299d31e60cbe97322e3cc4187d0ba16c278490620bc3fb3e6dcb086309605eca8cb36662cc296319e1bc5f8910ee2ec5189955411f02a17c3f87d0aa1ec318972a42782f00a12e0fc1c82f05206cbd3962146a89151c6786a8850fa18c2e851076af9b334262cc39852a632c5f8990ee1bc248a3534cc98d0754d291f0f20b4c99611061d43785508a28c2fd5f41246c4487b0b654d553ce3cc558851552ec5c952144e49bd34661c658910ca0bca0860c068ab106214fc89109a1140b8110020f23a952634b081d0a2504329a933ab68cf09e0d606c0680b2a62ac4385d09e12c178190560145f80ea8255c678bb0ea194ff9ed3a6744db9b1132254bd0518f214617c5589911e20c3f8630b60e418aaa60c7989110a0642fc5583114e25c1081901e5d9f100a724d499d32a33c658770ba1442784b05e0a4a0a9a12539)))))
(br 103
(k 9 58 0x17d11e1f43986d0d22842f434819022062a6a22cb08bd14a2840880c48d0f21942784b03204c08a766d4bab2245c18a1787f00e1b40c87914acf9cb23e1a55744287d0c9ff3826b4579a716a2ac2489caa626a98a2d3f2614a6871102504645690fa51a1b3465acb18d507e0341c45085d00a2443e8690ca1846a84307a07456826418821032054b513b272519b522e5bc6a83d28e69cd18bd172214c52ea824c698129a5040651e5410ad234bd8d50af51c38917022314ca98d2e23cd6d2d608c16cab83511e15c168a330a24c2e8250224e4870a11321f43880114a1b4348530ca18c3083d02e0da23c4287d0d219c1384708200c318610b212c6481321c5e80557d67059d3910647c2282714227c3185d0861a555015a9c9025184507a024b88c317f01a024229792d4b58d55b4f69d338a614c08ab02213b12604c2682b554398434e43c85106e1241496d062054b5366684c697d2e25acb08850ce11c2080b15a1942289caae824d199d322614c09790c25bc50969156534648bd0d218c6aabe6dc1421cc0c8092d49c9b736a69cd184f3122b45e9752de214b68d515627c3183d3148b817c198051420940488f1022643885309e05c2581308e06c0694601a61a1b3ca71ce09af35a69cd29a33126144196f2d62ac49887046074af8590a21141e8d517210c1f8114d4bf09f1aa21c2782d2c64ec798bf17628c2b8530762f6684c59870de20cad83f17222c4488710a1141e81f1aa1e4558b69ad10e1f43085507a0cc068aa8490565b5711aaa391a0890de03c2a8690a213c2683d06a0cc0d81702a29d6d54c088125472ae2cc0b853052664c596b2b627c2a84d0961f44286909e10c1682500a0860d4039426fcd09871466281758909276ce69bd3726a4d39a131a61cc08c914e2f45d8b311221c4284d05a0941181f03204531147534cd)
(br 101
(k 9 45 0x43ace5a84b83102603c4f97d0fa10e3545988508609cca8c92d258c068770c62e42e8648b90420644b8850ee1a42784304ea09812c21f5671fcb89171061761f49b3a26dcb580c585314f09cb38e4c4a993514e0141662744888906a1243486505a04c0696705e266629e136e64cc68990fa0cc08afe1321a4bd3ee76cea9d12e221c15c128710160145c44c95531a2245982f88760c9893e0ec3fa193fe69d353f67d4a085b0aa98a0dc1a81b02a1a44889911221c4089b67c4184d55b2e606d039eb38e6d4d996135a69cc98990525c49891b2ce2d4598a706e2940a8890c20444d859c7f504af28c5e96114e1ac1f82f05a63c0c8ab0d2684c298330220cb796922e2142e84901a324208d515a0aea68635b498a0f3a26dcd398d2e25ac4f8331321774ccd693117229c3184b0c917226c0a8690a20cc6a86f17a0f44085909a1140880555d350ab9751061842383f0760c4088bb04e05d392aa5c4a68d52de5acb49171922ac2684557c082034bb8aaaceb69a90d686cf68a72ae4c5079e53a2664b58a513e0cc14811504bf054c7f17e2ec438830162ccbe81115e11c189555b4c680d2be83ce89b7336664b896b2c646c5387d0c60cc168c51aa19ccd)
(br 156
(k 0 0 0x0)
(br 102
(br 121
(k 9 55 0x68448490760cc1782d0560a40f819022a69ad30e114f49ab0d6824ee9bd2ea1ec429d53461a4dd8a32ce16c5da666dcd39772e6154b88b916619c1e5692acb7a0f3ea724e29c337221c0980d16678cef9dd3460ecdb9a934e65cc094d1aa2543e84315223cb38890ce18c3085b0ae1542784d0660bc0781586c5551ad0061842483d072165693725f4bb84712a2ad129b73220ccb99cb3925bcaf3be6a41aaf61ac3485d05aa38a3ac604da665c462835026005d508d05a024418032a4e89612fe5dc3e96f2d658c5c8670b61540a81100aad9990c50ce0cc1684b0a613c124e284d624f59c337a2543482f0522ecee9a908a6dcda9a734661cb99471aa154648b91122143e8750c29b8c49610ba1442383b00a6ccd49a33425fcb484f1921e4089973020fc099772de58c6a8b912a7342487f05e0b4bd8b31121f43d84b0ea16c2a82728eab85843283d00a1743c8730de19c3184b0720c41581b0164681021e4ab8b5062aa8c901a2a4418450720a57b18a69cd18b92fcfa9e938a6e4db88909a0b41382503205c0981109b354439cd32661c4a8850b610d3b)
(br 62
(k 0 0 0x0)
(br 93
(k 6 43 0x1aca11360c4168830c60e46a8b22cc2080900228c4e89f0b60a4438550a20fc0f817022aa83b26646c538450420644294d36a61c3c96d0d22f45c9ad)
(br 163
(k 7 49 0xb496132a29c3084d23c3483301a10a2744a874fe9f13da7a4f39e53c6784e39a327622c3986505e0443a8353ea724dc93110e094a69b72ee5cc4e8950820b42bc1641a88701a1840f8ce548508921361ac1e9fb11267cb986509e12c0580139a56c8f8c513e22c3c82245389d0ea1a43283d0620a40a89247cb0ada07a5c41956111647c4dafa2548d1ad29a4ec348650c21542884d0021141e83b06a0b412817026044d5)
(br 155
(k 9 49 0x234aa9310c22f42a84d03e05c5a85313a22c408730d21041982f016004234d184d0223544a88b04a0c212c2383f05607c05a9a1a42991e74c168130ba83f06607c0c80d23cc53be1441d81b02a08d57c871525cc5a57b0d222c3f86f0be07c01957422794e79cd34a20cbe84d082aa8812ee5c5049eb37a6d4b988708a0a41920cc1681501a185555d419b1741a82502e045551aa3242684905a1142083905204c06ac62f430c0b9520ab30605c0180113627c438690be10c1980b5555f3ba6a4d18b912a2140ce0fd55106194228c517a2e46a89510a0a56134e3626a4d39732c24c43785f0a260c6a8850920bc168278d52ae21c4286705aafa9a2c2674bd98d02662cbb82f01a20c648bd02e2ac198a108a0e4139694066e4c18d53d6774de9a7346254428291729d8be94d1aa04c54ab65f854806c2497e214478951121a4a685b06620d7b3a60bc168130f617e2ac3a87b0b61542782902a6285fa7669c5fc2d81b00e00553172538208013067bcf59dd3a6714de9b534e2f45a82d0262a4538950c21341481f022024554b78d517a25422831056024c335261cb98b910e214af)
(k 9 42 0xaf84b07e0bc049770f605c3a8730c616c2482904e09400ac201941281902e014bf5ecc30221d42087b02e0fc098af15620c25829036998870b60b4afa0913e55cb08da09d2c20a49d9671065ac2a8890a2998790727d43a86109a0b4098112040685f8478870221e42d85903a5b41c88d00997e1a9eb32620d332be46c4495201a2ac2881d02e04c618d52da884b488309e0a460c6d05181b02e0140197e354508891061ec3a86f0aa0a53b23616c539660812fc4382d0262a48d82914e10c458830221ec2d85518acc85dd570a930d71055d9d1360e44f87b0ca16c1e82902600d7b09b03e0640a80106ac49ef01a5c4b191b11221c3a85509a0b531554d39a330e0492c22f4098830461ec2a85109605402a662bcee9bd34268cc385b2de1143395f2362e55b3526048f89510a19d2da60c248ab0a25ccd798d2d65a41681116907e0bc1681f01a0141caaa5f9db34e5843d84b262a684a9672b6324168a90b61442483d06e02c1d8350620ac148171460740d815007405801555894c553))))))
(k 8 58 0x17c9b0820b40688d13e1bc328570c1a9a1fc3886f0ce15c1396d3b6714d69a5332644c497718a2342e83106fc8d2bca689f01226c1e86d0bb294dc9792ea17422aaa2e403b0620ac1481d02e04c048034cd6d504bf23e1d408f2bcbf36a6a4d39a334266cca9873025e4b18ad10a1f43b8951221742d83b06a4ecaf94d28247c0bace65cab81ac59a7660cad8bb12625c2e8732666dc8b8af1565bcb989f0de7643065585d0a20ac028be5b42188b555069eb37a68cd08ad10a0a4bc8952fce69a732a584a089132661c3e87b0b615f0de16ca08295556730251c8f8770ea4e9532362242bc528690ca1842b82d00af5546d0e61849d0863c89f3022b4228332fce69b535269cd098d30e0c41781729a2eccc9952c20744a9d90b60148f859cc5136ba9531662245c94131261855))))))
(br 109
(br 156
(br 98
(k 9 42 0x37aba83d8cb17229c0c8850e6114d485309e0e40d8cf01a0da046c88cb17e2ec618730d613c1881b02a2747916e1dcc48ab2ca6956d42a7fcfc9d13926d4d893b14a27c4c8710b2344388450820bc16ada1d42a86d39a7e4f499502a244156b686d2750a9ff3ca764eb9d33a26dca98a50bf1761bc4b8850e615c2e84b05e0a4108190f21dc3884f01aba85903a694d893b092264b29b519459c538a502a2744c8910b61140294204582502e04407946274188850e21ac3281907a369952ea3cc688cb0aa594558cf08a0dc1681501a0022e8d316eaa83123697555434591352694cc8cf1a60faadac884b0920740d80d2ca4ec678cb16e2ec558a326a3443a97a744da9b1132f683185d0ae13c0c8490822940e8ab8152da3295915f15629c528910b61140e80528438813a0e47b08acd8f25544c9b532a27ddd02e93a05f81500a23c9d30c2f85506e0cc178f26bcba8d319e2ac1896502e27c228390022f4d482f55b2aa2143b8310022643c9426d59d)
(k 9 45 0x7a214ac8831ae21c0f815534d59a528e14410b723286d3b26c4c996541a7b4f09c92c26b4ce9852f255c9d8cf16e16451831092048819274ababe834db85f08a0dc198010a5535009d5072044de99d2ca1dc188171ee33c5d8a308312e30c2782d0560145f87717629c4385108e084b73920bf0720b41482103e06c0c815534d304085109e0ac3580b0960e41381930c2b8490860c41481702236aaa6a4268b6b2205380109a05407adab1935052074e584e8870aa14c0e83705a09c0d81101e02c5f9866c49d84f1910aa13c0780b108ada408258552fe0bc528232be35c4e82b0360145f8950d655c9aa2d3921d4278491a4d8851a9a32221c0985f09a0cc1682914e09c0588306d47c358491ae0147b276328d116e1916345182b1ae32cab89d122a99ad1321641593c2af9812c6b3a2d3e672ce288309e3c264cc887531e264c29732b63dc678b714a20c3781b1228f8a318d0b608c022a685506205c008690860a40e8992b655c6785d0b206c5bace29448af64ec4e8d493b10e18cab8bf152294448830ea0c43294d4d4539420a32fe46c6598b3064ec9a8d714a1bc279b10d61241c82300a004688ca6346782b0362fc5b899122d28ab1ab05608c028ab2a635c658551323445f8a508ab2817cb743a86d0a9ff3fa7c4f29d93a6744db9a10de6646b85b09233c538670c61140b80536270c5595312a0344c8489a6284ab93b14aa097a27c3c8bd85eb3a6c4b182eb5a14620c678cb15629c4c84504624436b0a71ce09b532a624798d117627c428790ee1d4398570a210457c1742f84b17627467ab659c53833c40b3e46ced8bb14eb19b52fe04d88b0ee1942c83f05e0dc1a82d1b44286107a0cc0980d30a16c22841046a08d3062004549911963c8c8aaeb684e86544387700a19c00ab6bc9c136a6b4658453266045b8ab14e2644a8174d4b9))
(br 154
(k 9 37 0x1162841d80d37e1f4d29973321a42297d0d529a2fc678c90722f4508870a2af9cf0c20daac9873025946546782f0523dc7980f16e2ac448870b612c168c92aa1a4bf9655b432c5e8b114218454b1a254988b914e1366cc2582306b03605409986624af8b912a56c26c438b912a19c0d95b2b230c4495f09211416b8614e0f41d83305a064068fe7bce086987f0465ec5b87713a254358670b614c0d94d03e6558d30ea99711d71723542781d19277c3a89f0ee15c2582303e2744a89110a1ec3c85108a5341895f46a84529a33c538a31122141c86d17d1e44399523c28c27c548450620b57d314f88674438770c214c2884507e0b4088055f4d70ad84f05a0a57d1aa225cd43e7e4c6862992b686744285505e0b40cab60fa549a314e564c681d13a144c095f1aa2557f17d284314354278064c525d029f13d26346b88b0ce0d4168251fc318730de0241e80f0ae1c41782b1221b40693b04101a6a97e33a508cb0ea4e97108a0e403e4ecaf98322e09c5089b0da0349d2a41740e8111f4438830aa0cc5b4c929a79444aaa16d324479d93061f4f289912a284f70bd05181f03a0540880d5cd4d3421912f5712aa314c489d4c557)
(br 157
(k 9 47 0x7655ceb9d139260cd498b1aa19c1c8bf1762944e87912a244448812821b418ccd57cfb9e93a273ce59b735265ce39830a2344528991221dc2680d1690da1341d82d0560840f80b1922943b8711321a41c98a2fc1f89d3de754ac9c931e1e44094156cd78a93262ac53836216c13825106ab87d2825957d584091585576345f5850be8030f22543886d0aa0e40f8a32fe7e4f89c73826fcd098331e5e45083355ca385f1762ac54891112bd864c538a50ee05c3e8a105e20c3185d0b6154258232b60246441b831022c49410c25957d061afaca85d8836341758540a7e4fb9f13ae65caf8d5192254488890da0e5630bb0c19471921443b8c312a13d572d20e45d8b9584e69ab1228d8284b399a254a08391920b4d88a5132244448770d217c5187131a724d599932a62cc291b17e2ec198a913a9888506293a5944488510217c2783331a3546483906e05c13ccd01babe4198308a07c0b73543b84705e0743788319a0c40b8a10223258d2ca0ccad8c50ba1541c8d78f71e60c4678c9132214418130760e41982f022cf85f08a0dc59c3585d06e60c2a8fa5046345080f1021d4148a713619c2683f0f217c2e84506e3157d0a706e0a41381b2be80cd588533e60cb391b19e1cc19af67dd6310e05185110a27c4d8690aa10c138490da134c50830da549311ee284438810ea4e8af8850c613c258cf0666683908502e648450c50a20f41a8331aa3e94155c2f606c048c50820d41782d00e2dccd5a555)
(br 152
(k 9 61 0x710f236245c658c31561842b99d13e1e4398650a21341882d504b29b95f4ab9f73e2744e48c91522544483902dea39f33a26bcd18bb0ce17cd312a674b288703080d2855742e714b98b115629c528830fa0c4bd45a62cc09a531e45c6b9892fe3cc4f8790e615c2884900a0bd5a4b88951020c40f9633ee74c169c535e684d59810365bce896710e16c6798900a08f30c3d81134ccd0e206a5bcd298116e2ac5289f136254a91961dd751460d6ad233ca08a513225c488770e21a42984551d5531a6148d82aa34c4385309a20c3596f14e0d4cd31a614c097f2ae51c1f8311522941c8951221dc3886908e11408b1201197a1842484107e09c0aaca4c9a73425e4a0aa66541bc7b83b1062acd8820dc15bc459cd32a614bc9411962fc5289912221c3b87109a28c2de58c8b8ab1061541a82317e6497d3063cc4f8b13122241f5554367d4f99ed3a647c6b88b10e1bc6581bc4183b06207c0dac62a61841d81f5bc192bd8b11962244386b0c21141d81f55ccd39a548cf05e01412e28c0ab126545f8870be1641f8ab13e1841c854ca12f4b73de7142a65f4298515bc0ca12c0d80f1021b4358531861141c8170560242f97a0a41081300e004508a92f2b39cb33a0aea385e98930618cb28f71e625c2b87312a144268490820e40f94105aab99514e1dc3883c85f12a1ccd39471521346187b0a211c1b82b8a147cbd8f312e649a6a68ba87b02e6ecc9ac663cc197906215cbf91f0a61442482703630c1f83915629c4f89b0ea1040a82f65e9421e43a85f07e0f41c831022b495351d079f53d2784e89c93726cccc98b30a46c658b714a28c3b87113a2643784315314aaa8c91225942a44c8971221dc38851086ab99517e2ecc5)
(br 198
(k 0 0 0x0)
(br 163
(br 166
(k 9 41 0x550da0156910a1e43280f02dc4380d11e22c338550820fc0c8f65e84d88710a11c158070e61ac3383b06a46c2a841066034048168250320044d80d0ce1cc1d83302e05403986649d739627ce88f31562fe588508590aa0fc1c815624a93525642d2b69552c27dce79c935e6a41b5633ba56cab99b0be9022f44a97b32a5542b81b05f07a559891fcdb91b1a20b4156b68c4aaa5ece88952ce584a90890f60b42a82b15216c40839062014aaa053ba73cd496722e33c438c309e0440196e6687755c4f973142554798631223442f9b10fa06c6a89505259cb082f16e2ac528993a231e8d9f1352794db84b09207f02a54b12674ac8850ee1742884f2d24b8aa86b07e0ec058050ee0e41982f04e030ca15a4bd3ba16c309d139a264428790ee1c43385107229c2f43b8730ba1141c82500219cd109a0fc8f1927fce195b0bd1fc798ab0d101a0245483f1222143984b0860a40f81d03605c0a8ae75ce58aa84107a1e46483305a0a4d536e0a71361c44086b09e074c339e2145483d3966bce495b1aa2ac4c8670c613425a3e33cd3)
(br 182
(k 9 43 0x17417c5480b0e20ac0c80560445b3e063162bd8aa96709b68d9f2c20c223c4284507e5640d9672a620c33bde0791b4c3096b78d70b904e08c0d80d01602408301e0359f33459c6988b0c20343895213c588770e68da153ee73ce49bf2e6584a99411e633c538670c612c0baea56c4b845c5489d07e22c20835026034428610b611c2183d0760e41982f0d60b40780b19718625c2782f0560143b8570860b43583d0760cc07aea59cad97d2366ed9f42a5cc539f730258439ac686c8f82ac1181b05a3240a91b19e194318430660bc0f81712204cd32e4108da884dd9a534203cbe9732ce56c6b8b71621841e8390121c108607c0b81501e2dcd30be59c8d9731ae2c4be8cf0a6324538830720b4bd32a1560f41582516214c2185f05a68917041a3e0bc098a7056014648c30722ac3d84104606c0b8370d61542281f03a03c058031731920d43182f04a02a1e4b98f319e1ec318610aa0f59d1b4be8c51ae1122c95532a6241980d01258c68967335690b097a0a22040293a04281710e4d9a62744f87b0720e65484785b25cbf9161a6d48458f232430c029a32e254c348450720ac428610e26a4649611aa13a5e8ea0da13c3303d8c30261ac0e80f016c88b8822b2e18c2b81b2ea4197b3ce674e5a2d2de204049550c79a65ed7d2fe45c1c85c87b01a214008b103e64835ca919e2242884b0720bc1480b1e434cd533557)
(k 9 46 0x8f8698ab13e2144d84f1aa194298250422f2698c91621840f97a2ac4f8851061e42d8550a20cc0480567cab98f2363cc479713120aab395316758c18ad225ce59af3525bca081fc628c30a2254308050ba024ab99a5048b8315840aa0c41782703604403805006cf8b4ac2504e69cb3767b8a508109a0cc0880113e2542987d01222c358250ca0641a88503654c1c8050d2548770e21c12b66f4209b509e6ac299a53260d4bc96f23629c418790ee0cd2e5610e2b49573765fc558ab9671ae2dc8d97f2f26442a96f1620ac558a500a2843c87722e34438b5219d5a43c8810ee1d43889d132135591570ba134b883f1ae20c0e8b70f614c3f9c135e64cb9967132504548a50ee1c44ea3e08fad2bfa2d44687507a0b41272ce39af3067543b85334a63c798a92be2be18426af227c41b3e19a1142083d05223c0d823d675a45384d5ed7d0b883514e27c208255a5029f53d2744d19c136a6bcd49791562a4268970a60143a8991670be5a4da993062624bc96f2b254c2989907268c02ac22943b94165448811e0b40d8a15bc2a84d12e22c1a9570ea4ea1b41a7ccf89e53a635cba95b1a6244438810ce17c1b833062044689712d2504678831920e40b86ec2a84707e02d7b08b1062042b83f06e02cca81b0ca6f4c797d13a1fc6784f136cf96123e3cc6b80d889012285692b6089654798d719e2142582f55c6a99a11555)))
(k 9 46 0x771721852b619c5c8890b213c2683f05a04cd283d3ee7cc7b8953aa71cc88692c25e9a620c3282d25f42683953434ace30caa8d32e6714e398f2e25956d13e1862d220c328630961144a83902eb798314a1cc4f8971021fc3e9362ac538a684a98f00a34c34863d4d12a20c348650c214c2482d2f5692e2554e88cb37e6bcc88a513a1f5530b12a6324558a713e254428650c20e59906b5692aa35c3b8cb0ca2744084d07ab69673b6764eb9d33a2644e59b936e6c4d29a333e674cc9730fa124b28a514225c4c97d22e255930970d61342587900e2e43384505a264b28d70d20fc0f95b0ca274558a713e20c3e95314ac381341720e41181702a015695b5673325f4b287d32e73ce59c934a674c188314aba9dd04196e554648c30f2194308450720b420514a1f4166d4d49652b6554678c918617c228392e2b684d84b81b0325b8670960b4f70911aa6643786900e2fa5b4d59651862543781300e56cb097a0e4d3167136244d299330632c3c8c914e194049551731aa004648cf196554048bd036b68c31752da20c259172aa6bcb981714a36baa54c59c62cb380d1ae0f4168a163ccc9712b65f50d9f32e620c8b8c90fa1942187f03605c0a85b8d333d0a9651961cd6958c67cb181b02e054038c312e2444497a2e411f26c298350620bc0d81301a5eac21bce39c50e2104ad82314e554f899531215c4285109b092554798c910a1e43b8730e218c3085b0ae144208350660bc16823026034d534ced9af2e645c6b8cb072294418a313e194278b113a1f557)))))))
(br 107
(br 156
(br 94
(k 8 26 0x55c16a132ad90e03c578a91426ec478afb1616e2bd1b2c64cd67197644e39354227346288300e06b57cb081b03203c2bc1281901ab39532fe5ccb18b3142794a687d04693a1b4098cf1961141c83104a0640880900a0045dab60d621c0c85d0860ec0294706a095332aeac84a811243b5aea973166356b696515e16a2a4479410d614c658c307e26c4ab3e1b4338631610122ec598af12e09c0c80d634038a38450ba1341d81901e03404ab24cc62aea1264cc264d11422543780509612418843032044c32820bc698b512603c2e81356c478a69570ba5dcb98c51a22d4a09350c62bc998830be0b40980d7046781a45480f56c4e88f0a60c41181f6acbf04895915e2a44384b08e0b41081f0360640b97662cf7)
(k 9 44 0xc30a317e0dc4d86f0ca0f41782903e0556d30c3e86309a1141681b05d91b0c60e4188010c30f616c2994660c48ada1146987d09a0f4d128e2bc4a91a714c2979086044062618290de57cab87f0c61542283d06e0b40d81902e044692ea54c4180aaad91a2ec388590860940b8130221a44886309a2bc4d88f1061fc3e8792a4658318a908614c1782503e46c4789b12e1fc3e87b0aa12c2281902e04c0884127cd083455b1061f44b87b0ee1a43385b06e1542987f0a2114138250460740b8ba13a4c8518af0a208c4386302e0443e8830fe174a996e08f2344c89703a2443b85b0f21542284304a05c0994209108d344c28693ca714d39612a619c2a88910e20c3b83d0f21bc11ab62ecc69ad342114ba9631ee57ca38b30962840c89911e14c2899e604a088d87f0f21dc268430321740fe3687b0ee1642783f0062b6ad98b09664cc39732ca1241083928e2ec4488735a1145496123e2ccc32344883d04a2dce298530216728c5d35e60c698cb1361c9234b09df386704da9b335e6b4548653266045b8b311e14c2180f15b62c659e6b69d32a62644a87d0451662a42a8013ca714dc9b536669cd1987106054c29812f25cc8f85912a5d4b68f11962843284307a0940c95702e04c08b1a684b5))
(br 153
(br 154
(k 7 44 0xba4eafa844f2aaa2cd029d338a6acd28910c20d46a86735a6a4d19a130e3c46588710205c088bd0fa1d42a8b11121640aead84b5347b9a712a17a10c4dab26d4d99812ee0ee0bc1682502e174ad8430ab9624d9e72fe2ecdc9a10b61460e44785d0a224cf719660cc88c29792ee15c5d893196ac9ad09104a075550ab9db37a6ccd197722e2fdbf0256a4d55b45fd53)
(k 9 57 0x5dbaad195330a664534c29772d63dc478532ce51c5d8b313217c5a80532e2849889d112132325552a40f35aca91426b4ce9912d25045d8b309a07c4c8930fe1c555162164d598736a6a4d39a33423c44ab122442bd4d0ba3550ea1141e824f79e93be5dc648bd1121f43c86128e4684d83344b87f0ce10d55136c48bd12a225c105d403936bf8d513221c418630522fd09a114066f41680345a7a4e59b734e64c788bd2fa224c18770d61041a833026034d598b15e5dc5d8d12ce1cdb304d84b09207d552b6674c096917605c6a8590525f4788b12827ecef9b330e5dc4a8bd122d2a0b2b20bc564578d51922fc5d8a312219d22e1940a9a5234988cb132134548750d21542182503204c1590360548d30cec9c332a54c5a81d1221f42d82513e1dc799311961fc378550d2134a38a91324e97502e04459c8b81533464aaa68c7898a0245bf282b389317664cb989f08e26c4488332e1dc3aaaa6d4d59a9346684c08532c2534bc95328e3c42d8550860ab84354cf39ad3561d4c58393120bc618911ee1cc2d97d1e62fc5989333a4f91741673ce39b334a614c19731a219c1a967176504554af34661cc0905835196a69476bc04fab6c396b1a2a68c50fe1841d95511e1750da14d552d66a4d19a11ee65c5e8750b261cc29812f23c4218cb162b385aca6891554659e93c677c668690a26cc4d85338e714da9a90f21d4d19a1326604788b10b261cb995917aab9771ad51d9f1751922243098330245c578472ee584788291622f43986d0c604080126c1397539a64cbb8c50d217c098030a60cc5195506a0940699a59c7baa66941642d42982704a5e8a93125840da8e6acc39730cb0e61e43a86907619c3185106a0ac0f98705205c7bad634426cbb5fd6d))
(br 154
(k 8 42 0x21c3987504e33c4d83cd7d192564a98d5122224289cb32e16620c388630a206c0c81702a03c068b619f11a1ec2d98d1aa28c2f46a9ee4d85366c67ada15f0c611c6b0b60ac0980b5cce785f45488100ab68d30fa104cb3ca74c4a8e18bd04e08cbf84e91a774029d338a5c4b283904a04c6483105a0bc1481901628c289a91a626c6b0ce10c0897f3fe7cced9cb34665c4a8a12fc2584e96d1a62244387d0b21242a8231cc0c21542c9466798f56c1d4b98910fe1a43085d0863145e9e13aa73cd084f13a32d31)
(br 152
(k 8 46 0x16e0e40d8cf06a05c8b8373366bc239ab31e60cc09731ee3c44185f02e33c4b8890f2164128c32ed4d4162042981307932c369472f23143996b58cf78af32a14d176614bf9772d2664488c513a1a430ac6aa8a30c499a644bc9772e251ca08690e21e43a8471ee312b48890c234d533a268cce8358290f61a65947b8911e62c45189f13a20c3a8712a614c2580b29a16a28c488830fe1d4368630ba1642a83f0720c40b8110163358938e6dcbb9732ce17c208350660bc1680d00acd84f18932c678c555c1c46987908e0944e8890c22dc54887106124162c49852a632c2d89f1061dcbc9551e21e42f8c911218c2ca9a2bd1b)
(br 198
(k 0 0 0x0)
(br 166
(k 8 51 0x18611e27c0d8153522bcec8473a625420b3e86d0aa033fe75c4c9bf1062ae09f26c2c4136b197d0be0d4bd5a56d082cd84196e6ace88f319e32a60cbe80d2c2564aa91705a3546885115e1bc3184b0e6ad9731541a8211420c4598870ce6dcd78772b6134229a932a144068953061044c9651e632c578710c60e40a8b3b7a62caa8f117e1cc169ad01eace3dc5f8012d65944d9551e220c398710960b4a9aea6c50a9d138a47c23c20839032ab89f504518618d30c61741382119e14c438011521b42f85b07206c0a81b48115233c1c83102a6b4cd2c23dc2542684b00e3dc4f86b0ce1942283505e5b4a98f304e034578d32c2554678cb0be0b4149ad0b60e410815002a08578710b23dc798b30ba24c4385308e0e4679a259451b126143e95f)
(br 163
(br 141
(k 8 38 0xa98810c21143346487f0ee16c1a82310e27c228c50e22743a8532b26244c8395845ea0b40a7cc3b8333e275cc884d2f20e418813022b49af3263c4c19530e63540f81b12a334648890fa16c0b97f2b2b386ab2a24417513a18c688c50ea5645786f12e6ac8f3820e4488b18d10d2014668610ea1942d847072044a981aac25fc0b8920ce892be95306207c0b96314c34c0ded69530b6164269363445d2f45a58932a17c2f4b088904a674c09772b600ca99170c23441c8a90e612c198d313e16c2381b02e618114b130234c488890c67a43085b08e0fc1c81b1c4564239690ae06cb70b10be16c2c84707e0e40d815eb385f0ba16c2b85509a1142183b0720d41682b03e05c088da3c8cd3556d0b51021a4128170ba10c0c8a92fa244318b719f0961bc3486307a0ec0a835334ab9cf13a26555)
(k 9 50 0xbf9aa5840197d33a65cca99111e284c49531061f463cbfa1d08a5850ba0332a2d4409e53b6764e99b133e64cc19411421f428aae14212c1f8310360057939226402d68d6d31e504209d31a62843e83f0362e83f2b23241e87b2fa855019f93ca764e99b91860d45a841362624bf97322e3cc3e8770961cc1981f1e2144388570220435b425861344508795a420434863082015951522655b3ae744092cd85d05e1c42985109a12c149ad45a885079f33de794f09d905a734bc97719e2443b8730be1041a81300615e689732c223c1520bc0999aab9dd35e57ca089908aaa89505781f01eb39530ea917106565ad2b654c9b1e623c2782a42583702a01c02aa620c3885b33e56c35a2d3de77cbc95f1e63c4678770820d417aae5dcb9aea07bb1e30c548a11321fc3e8630c216c0f80f23cad87715908203c4e807142244168830f20f4548610ba16c1f8950fe0bd5a4ca83d072254508550866244186515226430859002704c09772e6324379571e23444885f0820d41982f05a05c06b3672ca987737664c6787347cafac62e263c794208a12fa86d029d93a66a4b097508a3d99702712cf69e93ba744e597713a1e45489912ad58b7))
(k 8 33 0x11417a144b50ea1cc338631aa17c1c86105795b2fa5e847c7f1e633c398bf1862cc5784b326c28ba8791aa2bc2a9e90c2784d197d2ee0f41c89a85478ad25542f43085b08e0f40d80d0be4e96b0c48d558cd69771461a4069912e246ada2faab9d136e5944a8410991920bc5085f12e24c378890c21141487f0ce1d4348af0c6254238430820940c81702604465cb49f73e67c4299c13ae6b4d385b0222fa244178890c617c2d83105206c5081158c0eab4ada6e4a984497d1922bc2daea32cbd38a04a96a469e66987d176204b28d31922cc3986f0be0d41781b026b18cb0b621ca98a30166fcf79d13465dc3a87b23e674aa8af13e714b7))))))))
(br 106
(br 154
(br 153
(k 8 33 0x13b0fa32c098b90f61bc318232ee54cab82bc5689f0ae1141a829166a68930161bc2e831078aaeac8b95b435a5bc3980b2da32c5986f3ca18c0997b0796fcac97e1f4a999309212213c0d819132144398650a65f8f31962944784b22c078c90221f4c9a093d227c4995e13a234d89891e62cc0e8910a20ac9d81713e0ecb595b22e2944981107a04f0024593b2b27ece49bb19264c61a293d620c8b8890b61259f4121f4bb0f60a55502fe044bf6fc9d829554c08930f65dc5e8f11722b42a98760c5645f88f0fa69cd29626ac4a81925fad62b20840b81155cdb9b335a6acd39a3342154788952ee54c5889912e1f4f7)
(k 9 66 0x4a9591e62ec578850e215c2985108a0b797ecf849016564a991713e25c4a8890f61c43383b072a686f55b19f0b917a2243b85b0aa1442482d04e07c0e89d2ca1ec3284f64516a1b3260e4188111620c302a17ccc96f0c60a40e9892cac8a1f4027fcf69db36a5fcaf84902e7b8598cb0362c44f8830e613c1682502e04dcd4421c40c86999245c34c61a1d22e324398710720b4bf8b33c55735a14cbc8b71562ae184288391ee62c5caa660d6d2766940290de19c31813016c59c708a1ee2c45686304e06c8b0920a40e81762c35a2142a844f98953c2134c28850c25642f84503e1f4798c915683cf69e339271c4184104204c06a9a57d069df2ee1dc382478ad14a2740f81b0ba2143886b0ce194318510921141481d02e5da1307f6acab8a6ab63156f3ba6ecda89f0b75eca993b34e45c5ca6e01e2bc3985109211c009530264cf6fc3e8770a2004bf84908e10c07af60245b83d059022489af05216e03c058c907a5dc6787d03605c009533dcd58b595b6c42bcbb95b0a60c40b80f1921fc108f308233c1496b18a5ccb280116e0916fc2b6a6916114d998535e694c199932e5dcb28311e63142e97e6ad9f22e2cc0820570e60640980d6fc65a0b3ce18c269e13be60c798b309e0ac1097b0630f30c61041e8196340780930626d3b42e5b49d1925f81112e34cf79eb3ca64c4487d0ee16c2482904eab84d8458bb11e1942b8830ce18c1680d0ba14c2884d08606c5584708a1040482103e05c088052fc798b310a1cc3084f066005a6bc4784f10a1cc1e85d0a2ce97e4e95f1e6034b596519e32c64839062c888b1121f43b8710ca16c1b817022014698450860cc14827032ab97b3268b4d59732a634a5b42283d2a60e402ab245c790f6aa893))
(br 153
(br 182
(k 9 42 0x234328610b2224ad82503604c6d1722f411611a2b4910e60b41081917256cbc8c916226cbb8131770123597e51c0895e3446d1861341681919203c3d8750ca12c249a522e0a4bc94732a64c3f81731261cc29752c21140a80515a2f45c8b113e044c51470de0842581d03205c0886b1364b82b80b24894112e1844285109a0b40daaa31a144d13d6654bc8292fd069a13aa614bb8bd15a584565470aa334589812a668cc393a0ad0222f49f12e624b98572821241681b02a788568170220045e8cd0261a26cc1a80303e114ba87930a6045c8b115a504668292ee5f97607f2f4ee9b505a27cd59a92c23241d84f9ab352654b091719230c41aa6564ab9a517218504a2747f2c245c6186511220c2186b0b6025410ad162224418650820940a8bb022389832d61e2628332aa1e22ec2b8331925d4308b30862bc4b87b6646899609d15e1fc1989f09a11c218350560942289b02eaa8b11722444786f2c255c458890f61d43485b022154258e085706a154188115341bd5928e334f302d83501e1b43281f02a034bd8750aa12c248ad0ae20cbb83117223ca091a76cca98f3021145887b02e0dc08f0d6094118630a60bc0b9165f95e60c098468b92ee584ac94130a604bc9751922c44b81312623c448830f61bc2d95604430c9b34654cf7)
(k 9 47 0x1663c4588932b632c5285d0aa664c295304a87e2ac4c8690ce10c2f85509a1241a82b05206c0a83348f1662944484d07619a2cc1d8a50361342481d02a4ed550b61541489f30c2b9a333220c2e8ad03d80b5642b41481d15b03a06c0b81517a0f4c313a62426845334d28a50ba6649b1222c40b5a7645c268af32a4697926e14c2181119a05c22aaa19a4ec3883906e0ed610bb03a2440d81515eb38ad2b62aaac8b12fc0318990a61342382d234bf0ae12c1f831534ac9970f65e40193b28e69cd29531e21547f057a9a6342d84b2b24eca98bd15a15478b0a0292fc4d80312a754e29b534a61cc29810a6044c1979132154ac96134e68cc99672a6344588830fa1ec789ee6a57b1722fe1f41922957b07a0940eaaa1bc096bd95315e32c4b8b112622c3e86f56cd4961302ba9ef2ee0bc09812e1fc52b3a24c378690c61742984d06e0940281e91a0b4288490420642181500e1e45903985102602c1193a244d141a5e43484d0c488f0860b42884904ace8850fe0f41c8370660c46d03d5a4bf0fa32c3061ec2d8530263cc12805674bc9610fa32c4f86909a104caab2764baaaa794ea9b535269cd19872ee54c788c902e044228bd1621d43285506a2e4c5))
(br 155
(k 9 58 0x2d23245d8850f21dc388570a208c448150c517e2ec118890e218c2b8536b4c58075a335a88cf69d139266cc19812c255c648770e20f4108555641a65ea825557542a7d4f49e73c6784e39c13666c49d8a513a2644888d0ea0d45bc0d9c33a2734129b932e16c5286f05e57d9d1121dc3281902eaa959346504c49872c656c8b81117224c5686909a104ea9f53025cc289611222143a87108a0a4068488890ee1d42b85109a1242283905605c089692ea25c4987115a58cd1b5a6a40542c97a1c12344484d0820944e9a73025cc2281117a2b58d1e21f42a8da0bf0ee074d98292744b81534a644348650c209cc783300662c2e821096564b78430720dc188c915622c378c52d256ca988528e45c7984715e2dc3a84502e044d10ce8930f603c2986f1865048b9af15e2143a8472f62dc4f93a744d49893023242a83915ac2867cc317e83cf68850c61841982d03e2ec3e88330e504b984b06682109e18c2d84d08a05c079362bcff9951a21f43b86105a61c61cf78173365d94716e5fd6f0c31921f4328bd0f6565753d276cdb830dd50aa99d05a0440388515ab498708a62cb985505209c5e9d1396104d799b31a04c3487f39e724c49531620c4cd09a2dcba95b132bd9dd0c30de18c2782f2a6ab8f3004c7b8850c61442582d02e03c1495908f6b58b306b7a0b3ae24cea9a72a68850aa1341e834f99ed3d277ced9c936a584a387b0ee17c0f8a387b0ee1340f8170120af0660b41581f02e0246b5bcb09ed3966d4149a30a6d581b2b66ec0a2b499509a614a982d0f61dc318334c583103eb496135e6342d85730e134c28770e21041e8d6264c195b5ec17a1842884107a0bc1582162c3b88b0f617c0e81b5d4ee86757b55c15613c1782703e0046d09a0245b89311254d5534d4d)
(br 157
(k 9 57 0xa518a2c44487955ce59bb3726acd28ab12610c35e034448830d21842e81d0492fd9911626c3481d0421742d82503203c3c83d164fc9eb10a1f43b93a6dcbc9651921941b8330620a41381702207a07cc483505e0a40987d02266a2b3d264ca38430b384d0620a40f81902604402af6314c4ad26e4229610ea1441b5ad41206d04a17c0a99b31e25c429830365f97f2f25dcb294719e1246488b1121ec3b8690ca16c218370660c41482702e0bb2356942e844ee9b90ea62c29845072044d1026c1282102630c1e8ab30627c2182916e264448850b60ac3d87509a4e8035eced9cd3de6ecb489306625c164bb0221f43b86308a8d94155431455c68835022b4861172144f49b930e6a4bb96128e504388450f2ad82744c89511e2143b8750aa244288450720dc1983102e0457b6141362243b80b10618c268490861041682b04e0840d85989911219c0d84902a5d83b88b04a1d40e85108609c0d81908d09210c1582904e0840d8da1018632fc4b88904a1ec2d81f2b20a40d87757cbf83180b0124d846966884dd88b16e10d8d0af9a21a43385d1122dc5987f09a1122c89905206c3b8750c210cacb9a4e84502e0441ee0a40a80b006c686d06622c428750c2174598791f4db819e3cc1e83906a0a405809664590f20cc0e817026044cd554fb9b535261cad9472823c45c8b112a1545eac6754d38ad)
(br 198
(k 0 0 0x0)
(br 163
(br 104
(k 6 28 0x1c46b32663cc49832fe5dcb09171922e4088b70d205c4b8570a20042480512a1741c89104e8950223245c85504a2c57b12e24c3984b0de114138013dc7991b)
(br 166
(k 8 44 0x1acad132244428830e2194308590a61442087d07a0dc1882f05a04c0688f0af1222241081d02e0042bc2883d05a07c0e91646cf79610ca2644287d0e6b398304795aba9cb30247c5a4c09610563c44284d08a10414ab2b49b10fa10c1898135e6a4b99612362bc3d81101e02c3483515615c2880908a0dc1681d0263244698923e668da8b5109e53b2684ad8b716201408d0ca1341582103204c08ada3c50ea053fe7bcf29e33b25cc0d9ee75ce99b73626048d87d07a0344c87bace6a4d18832b647c8b80caf883104206409912668679625e99516901eaf663c458a502225c4982d08a104c48312ea1c40e8651222143e84d0531662944c87d0ca1341999275cb08b107e3cd6716712219c30843082bf8bdae6734e59572b615e23c428830fa1c43085709e11c2282d47c95)
(k 9 61 0x16169478b5a774628d694110a1640ab3a1540298906d7543b81bc3484503a2c44d8931061cc2183305a2547b8f11121f43083d04205402ad2154e69cb392714d79a9306604b795713e47c558412b4388096b39632c254cab94123e27c2c82113a20c288450860b40a89108b092114188270161d4b38210ca7b8159832e6564a99170be33c0e89f11a1a41899a65cbb8c908204c06808f335690d60b5ad0335ad5a41598f2f25dcb991f19e1c4308412aeda9750ca1642aaf633e2440680b2f6e58714c19172ae244328595ec3085d0aa1041ab7601b5ec3085f0b215c288530860dc1782902602c018698cf0ee1d42c8135a4e59af3063c4bb87323e11aab94115e624b08657543343980f3463cc4e89712613c3886509a1048f80d6acf795f1bb0493dcaf9171e62e448851116092234cd3ba104ba9af23e5585789d05a6042a8390323c4389a938e16c1f81f16908a0fc1c83105a07c0c80d6b40a8cd0ba5d4e699707605caf9ab31221439865086074359630de55c488830c28d95b1b406730c6996102e04c558453343088315e834e082d13a5e4a08c515a25c088f10a624c488358cd0761fc298450620b4088011a61945789d28233c3a81b1792e4b09590260d31942e81113a5047884b23caf9ee08333cb12f56d0d29890ba014a08610b214c1e83104a4ab2a2944c81364488d0c301caf0de0342b8510760d41682b02a0244e9ef3ae60d0fa1b4027ecf98273a60f4489732c2134a983f03e3340c8891e60444287d02e1cc2eace57c528990c207440a034eb9bb0ba0744b9832e61c430859012b495339e294fe9d1396584af8111321f41eab2624bc86684d0261fc1d84911220c3e8610820f41a83305e0b40e81701a7b9dd08a18aba95b28255c8f8651b555)))
(k 9 43 0x69b3e12422825032624498b114a1e43885b0b215c2a83905a312e0a1508647ce59c735e55c558832e67344f8652b65acaa8cb0b3b62c287d53459cad8cf0622bc658930326947887d2a614ce099532245c598ab13e20cba8b1312554798770e61c42b8c914a2141c8790cade8369751721742197305a154148b114a27c4189b01a0b3b62a685d0760d41080d6145588d0fa5685acd49953222bc5d8772ee264499833825541face734e398523e56cec9af2e645c5889f10614c0486142082d052a6b126acd28ab14a1f59d38a27424c3786301660cb083b22e2243b8670be07c2a95311a654ea9b535e1ec598bb0b623c2784b18502aab6095693222244e9c936a3cc5988d0ca12ce0817c1b82103e06403ad2a9a1535e5dd67055821032054098b1136a9b2661c112175675d4ee96b2ca55417e67d10a1b40e6bcc99872e65ac0d8832a6234328111e230c3d85b00a154108b308f3dcbd42a7f4ca9652c2554798c910a1cc2883958d6d)))))))
(br 105
(br 121
(k 9 50 0x12a12e2bccc9550d62842ec4884b00e5f4228291965686f0ad12a0dc0f8870b2144188192da584b52ee5ad6738e714d282044887f06a21c3984b0c61b4308a709a104148012340841a8cb04a2dc5384703605c048071652d56d40e254088358a712e10c1781b01e0344a86302e569d12ae75ca69312fd411521766698f2f2564348d118a2ac096bd86105600cc18af0d156cab8a701841c875036bd91a1342581908e09c558953de88d009f53da74ce89c135e55c5386f13225c3b8710a6564bc9611262444386b0d20ac0b94126c45a8e056c068d1234128b71521940cafa1a41497e006c8d192aaade7a4da82b16e22c2798926258cee9b735269cc39811722b4268a90a2114a399a25446b162ec218a70362143886505617c268111a202f8330620a4cd5bd5541a7b4d085b30a504c3a0b3d67a4ef9dd2c276cea9c53766d4c095926225c4987b0c656c1ba9a75c3b85f98f15221c3b8610b60bc0488b28e1cc3584f08e56cb785334aba85f80b55c48a6e2f669cd29930a2634c59873025ac988cb12e0ac438810c23245d8b715623c3a8670b6154278492b2614bc8af29a24c458890f61dd3501fca0ada86cfd9d93a6714da8a702e096ab9b70225f9b330209c5b8751160aa3c9470b616aba98704a2ac4a93715513624c2488b0fe1dc34815634f29d73425645085fa9a32d39)
(br 103
(br 156
(k 8 57 0x15a17c109a93426544999330e14c1681f032264b280f1e22bc3b8150b61542182301a014c52b279cf29c514e58cd69ab34a604ba96128e5045d8b7112114438810a20224388570aa14c2284307a08c1081f01e0248110e6b40691ab3a2543282d039fb3ca75ce69c53025845083f07200cba9d93a6744e39b73626844c96a54c558f70ce18411e2648d36e54c5b8a70862ac7b9b118a284b931a08f06e0c40985f21d039c534218c1c80d356284042508af5d45b8ad03201c2b60ac0d8d621c1181902e01c0184381902e00c508c322c1c8312fcf382e8a10267b85ca6a5e8b294707e5043784d16e0245784504204c018872da79ca99350320912855b15a3dcee9b532a624c095515629c428790ee1cc388570820b54d)
(br 154
(k 6 30 0x18d1661bd593c65c4be9af092694d198930e604268451722dc258ad14e23c2885faae22414e1442381f03203cbf15e2242a8b95b4989ab0bf059ada5540b86317e1942b8191322043f86f0a20ed573dced893)
(k 9 44 0x214d684b06e0bc0f87121d06a0315a24c3b8470860ec1080d0161ccb895f0267bcc08b702a00ce38298870e60cc2d8470066181d8d68b5098c915e19c2780f00f419d670960dc0b8d6618aa81f14ec49a733665c01af607924c6488507e0c40f8030c50de0fc1c833062458af56c2781f02a04c0699f40e7cce897138e714d19bd37e6ec4399d30a47c1db1e30c5b80714e1fc398670c606c0785385f07606c039555bcab9f70860b301207c03ad286d059d737e6143185095516e2243183d03ec580f15e6ec132534339867855b30e7745f4308850061540d8470420540985b32661c348312c2534aa87101e75c788890ee01c1e80d1922ed63022439b2e1bc8b3822143b8210261ac2181501e035570cd82f056214148150e21a4098c903e2b4448270360640680567c3c8070a2b5ace05097e5e87930e5541c8c938ec88ab01045e847076be9cf3263243f82904204c07ace8ad13a053ee75ce59c70e66fcdc9851122143195529a734e287107f0d212c388670c614c2784307a0940fada2acf718902a15e3dd6d38a664d2947156baa8228e3120ed7b44679ced9d934e2f42687f32e6145c89912621c1882b00e534b599b30e2dc2396711615c018b4ab66fcc59af332594afaa663433a2143883351c568730ce17c278470860840a81301e034018ab06e0d65c44499b38e65cc08c906a29c4c8850c2154038035ece89c537e6eccc98717e5ac5ec3283b03229c628710a2ab9b93162442b8290abb2eb298d30a17aa98b58ab10a06a634be9c1022594ab8c51762bc2984d02a30ccd17e614ba86909611d550334648af0e21342081f10a22430855052594813b666cca97914e2fd7b31a864f09d33a2714d399d30247c5d82b1221a41b82f01a00411a595672a6064088f11922245786502e1041785b0aa764c38132f251ca08c306221c8f89309a0dcbd0bd97a5048f82d046704e69c53021c55753531)))
(br 100
(br 154
(k 6 37 0x32c11400bee2f8b715a1cc2685b02e3a6e19f33ce794d99a734a0fcd199b3163144c8438fe56cd796531e0b70a65ac6285109e0e42283f02e01c5f60c65ade2bced9bb36a2e459893)
(k 9 45 0x6284510218c2e82d0760a40f81500e2be044068ab3b666830cb395f0565541a8b708204c008ab10e668971261dc3385308a10c1b83105a1ab32e034b895b07a59ccd02625c49b3a734789571a21c432ada26456cc09792c63c4408710ca7645589907a024ab97b5641fcf73ae25433406b5ecaf306b39df39a56cd19632ae3dc2d8950ba1541d83502e0442b8bd8630860bc038051ee1fc54abe7ac56cb382b16e2a43383305a55d1f5341fc5c8ab05a5dc598a914e11c1995b1a109e35ab482851b1561dc1c8a700621c2182503ebb8230b530ce78a92de2dcaf396ba815a29c5083f0720ac0f89510a1156934a51caa8991020f4d99972e22ac14a3e12a1960a40386d59c2ecf728e2ad6f0c4408112aa08c8f8b71721cc018c304a0640686d0f61142183d16956ca3a1f42a814fd9dd3b2734e59c738a6acd28ab05229c5089b07e0acaf5042b21342082f01a56c5489506e0ad1f16e0cc1698b2f65d4b591b19621c3988d9671965ac0695b18a5645b8a95bccc9652be3455331a19a0c305204d4d2821b4bd9711e22accea3e5ac438cb236744a99c53462a6534a08ad0820bc1682b02e0344baae07902e04404a8e5e4b591b15214404e2cc038670ba15c28835002b388739a72cd599d3025aca38a71360fc158290423dc669c530e5d4bc8ab5342f4a69772d651c1580d16ea9ade315311470ce14c2686b0963dc229a10972ae2dc16e1041d83903204c08aaa3f8ce8c51762d42b85109ab48d18312ae178bd95b10e144158950fcd48990eaaf8d104b07648d5543b8ad0ce0bc3685107aafa173ae714d39e913224ca99690ea11c4f16f2a60f40c94115a2643a84d09611c2283b06e0344980b00e25d8f3766d4c382035a43299a25c498b70ee1c43184708aaa95e7842de4685bc5b9311520c429c058030ae0d4088072debdb5a66a232a66d4d39a113224cac8d130a5042683f9ee5d4ee95753537))
(br 66
(k 0 0 0x0)
(br 94
(br 156
(k 9 29 0x1e230c1982f04eaf95b376614a0ace6f42eaaf89111a1d42d83f062d79b734a66c5984703616a6343a83f0c214c278172bcab9351160aa5040c8b515a24c3285905a0541672854d2ee2bc568ab26ec6a1139a2e43a9a51672c611c1881934a684ce9812ee2ac9b8f11722b43a85d6b4a38a081902a0e454c4485302e5042683f02a5a89734aba9352540c7b2e1ac3485d0b614c278315b56706757b5d49500ac89c718a01cb71565846889308630c3789b0160245d84c8a10468f99326e0ac5784f11618d674c296134a71cc895b26aeb9f13ca32c628130b6af632c5b89912613c15815116e095356411b2858d26e3145c85d0726040c8131360ba48823c2e8c62e4598a902e26c4886702602403af630c595410cc803504bd97916e2a43283926e5a82840a80d012015772b226cf59c531e344178b30c8adae396326e2d5572fc2fc4d87b10e1541682103e0640b854c2680d26e08c0eb162e4a38d110e18c2f83305a0645dabe2820b4458370360651f3c258c6182b0b311e10ca39531a2284198b910e18c1782d0260355718b16cf7)
(br 141
(k 8 27 0x169584bd8072ae264088f115a224408650fe18c0c81303dac27bce595718626cc1aea2ce1a42283b33e65cbd8ad032be99118a2f67ecc89d939671ce29b334a55c5589b07e04d5939a0a611c3f9770ba0ad5b0b094d1126683a84d01e3c4a68931021541e98121cf69cb2ae19467cb489132e24c3184b07605d9b1a32b60b42982902a3c45c80315225c2d84b0760740d81730c628ad5b435224c4884d052b3a620b71322444687506205c0580551c5694d1a23155304097b16e25c4982f1220a422ace5f999)
(br 171
(k 8 55 0x72c178ad14225c0980b0f61bc4c89501a4c4ad9d1376634b596719675c2f8332ca2ce7a4dd96b15a5a47b80b534cc98704104a054068090aa0b4568131222243684908a064a691f45a895059cd37e0dc319c730e75c3d9bb2ee58c358532b670405a822827041c9792c62b4bb96d2b6564688f728ecf84306e7bc1c9d33a2734e59c938a194e08112a66eccc89137e67cc998d2e2264b28950c61041a82d0be59ca68f11a22842983305e167504b6ade61d9b2ee04c0697b2f202cb595b12ec78c50299630b210c1081559c4ba2d44a87d099fb39e03c8fa1141e834fa9df39a72cdd9770ce05c0980d01629a02c01a6232ce395b38a70cd79811520f41c98d2f6194bc96d2b2344668c52fcaf81fc5f86305a06cf715225c128130222042355b1722844a9872be54c659590bf4c5350beb2e534158190c30c60bc1380b5ed37)
(br 183
(k 8 54 0x234b49a30a613c0886133e064988394dcc79b73067bc6881315e2dc40b16834f99ed10e614b09b134e5e4ba96b1661bc2384305f01eb396323e32c2e81704782b0520740c80f00a1b5671222042e9792ea5acb49612b23dc688af1361d42483f026cda9a594bb9973265b45c8b52a629a2ad0da1341e7dce5993306604039631722d42e8590a62bc2181701e26cf79c734a0b4c88132ee08e66cb38b55b5169710ce18c278ac8951221940493107f2fa10c1f98f09a04c08a9a69c5a85d02e66d7b2a605307603dab13654d7518aa3830c31831032a69672c65848f8d11720ac658c516a174168172ee1bca9ab616308a0c40e81902240a60cb19611860644486109a61d4d092b680d3ca2d42c9a53a2264c29992e25ac9885b81d0265b4c295b1962b4b58bf5f4234b182d2fa5dc338132d65a42f83d15e2ac4481759403570cb52c6534788b315a19c3184f01d6c5751530820c40294d25541)
(k 9 62 0x508070a654d9b12260cbc86309e0d40980b2b68b4dd99930a034bb85f0b657c628bf06662c5b96b2ca32c5d86707bb1e5ac7883532e04cc58690460045b86f36286d0a9b73065dcb295b19630c568670c61842582904e0740a8070c7ada5f4ba96516d0be03c658b712a11417891012594b51665f81b50429a5f8c345a84d08a0d39a664259ab32e0644489b07e64cb881301a32c5a85902e25458d753b271cd298509700ab09773f62ac5b50d9d716e12cdf9cd36e5c45085b05a19cb386309e05c06a8e12a344d89a708a674d186709e62cb88091e22b4488bf1762841c8332ce17c2fc50a9a664c297947c016b6abe5ac5d41ac5682d02624c4883f0760c40c80b5b41fc3a84516a1542781912a2242d80d142a09853325ad5b04b2ea2dc098ab0d613cb8ab231447c4d8b6a8e32c6285b07257d5315309606c5783305a58ca397517515a02c7881b15e2e43685509a2443a84f06215362d4d2c20b46286117e14c0fb567b45d82e8d12a6ad8504058095d478b0a9b9655a42a65647885909e1341681f5a4ba9a516a2bc548996341632a64dc2682f1662ac279ee1840e81723e854e782904ea0b0e14d5a430cc18630ba12c1f83d00a11ecd97742a72454a8e75ca99850b55d4e59992d659465b021635d44684d07e0d40680900a2b4208311221d42182d02e04c619db362b49c336e6a4d1983152204bb84b07a06c0891f2b62bccb89551ce595937662cc39850663144c96117e2ec2f82ea08c2182759d6915626c2383f07204c2453717e854ff9cf396724c28991020f40895b1525854d35e664c696b2cabd84a88906201414c004a69650ca2a4188132f65f8b30362fa0a41081347ce399302711e24c379c134e5c49b94113224411a8e604bcac62caa98c54c4e8935)))))
(br 90
(k 8 32 0x17d392358bb01a2dc5786f0960bc039391262242d855092114148210060872a4791376b42b44385105e2645c9d707a7b895156469b92f25d43285706b0ad8af2b45b8a904205c0991b2fcc9953012254d18291121b401a270622ac2d8870ca15c2a8530872722ac0e8a91121943881f04616c5b88b0a21642984b07a0c41281700616e04c3696f2ae08c0f81d0ae5ac548870ca14c2283102e00cbf5b415a1542983d0620941181902e04c088035f4f7204234dc85b0522dcd59a73466844599b0625b48f91b07e59c6286f09e0cc02cad8ab0122a446a0d3ae7241a8c51160a4088ad51c288bb38a604b596509a0bccd)
(br 54
(k 9 49 0x3283300a11e2484b0660c41582917ece8b90e61942d8570aa11c1782d03e04cc539a6e4bc9752e2184268250222da0c41682b04a02c02811204e28890d20544c8a105f2a4c093112a06414702a26d6d2e45486f0324c4278490422840d8af1562644a8930d60f49a95a1c405e629e201591aa38a915e1a4628bf12a2242f85b0221241f83904a064029a26350b84784f2b62bc2b8bf0f26acb186f23e46c2a8990d10760243c851062b39812a65d4b59652824d45089b262a685ecc6a9a1341f8793ae71ce2895062644c097733a5d4b48f118a1ec2c82ac1680f016284a98950561841c9750322b42b96309a0cc1281302200cb4a011161bc2399b16911666cc99812c654c4a86f08e0b40c8036aceb853ac24c48f36e5dc0d95b0b48d6578076cd91e074af81347d4705589b05e0640880b12a1cc2583330e07c568810b20b40995308e58c5484d02a5d58b15e51c2f87b0a606c07819c1b83305e0a40d8130022bd552de3441887b352bd9ed0b621c0b4548950760043485b0ae154a98430620540987b302ad9f34dccd)
(k 9 44 0x8a33a62668d113215c2aade4d404b0660bc1682903e0740d81702a03c0680357d470492b618112a2843c85b124ad9a92a62a416e24a625acb2959334b08b95bc5f9db37661c01f1253728eb1af647c29c438291021e43a84704e06412a11c188215ec6889222c2b8b94e43340d80f0b203c9021543a81b0ce0bc5b8692b44a89b8ab1ee2dc5495b18a2fc5d99a724deaf62e41303c41a8012b44784f18a344328590ae14c2883101454d36a11cd496d072694cd98d2ca3dc5d8690ca16c2983505e044068923441f895372684c895918a004cd3922a57b26a128af97b44a7b4e49c537a6e4c29752d64c45089b1320ac3786708e094088a910e15c0c8170261e4124cd3025e49a8b90dc12a08c2384307a0e416825002a391e2bd049fd3ee76ceb9cb392714de9bb3726bcd099932e62cc39850be0fc7b8bf03bade9b96b2ca2e454af6cf94112e0ab0566881bc448aca6e0e48d334eb9c53025acb28b90f211c0c81312a504dc98504a0445f4ad2f215c1e405a1e43784f0860a44799a2b44d8710025948d12e15d4d2ea05c29a4a8a708605c5684b13624c3b82703e01c7880509a2dc4b8670ae0d4118010620a410815037344eb84582102e01c0280116c2c82dc5099a2b44da8e4c4c296b2ca504695a42da9c96101656caa93526246c388690ca05c6298d0364dcaf8971312365f94712a664ac8870ae046a725eca914e51cac91b18a1240c8173442624784d0ea67cc39812fa5dcb880d2b21441f8192d60a40d9372b63142584107608f05a07c0c80d19cbf00206e47c788c510e1441381f02e02c01801136538a38a701a2541c82d03259c0d85f02656c5084b06a0a45f83f2625696533557))))))))
(br 77
(k 0 0 0x0)
(br 86
(k 0 0 0x0)
(br 101
(k 7 45 0xb10d21742584905e0a44e45b9a733664cc797f2d658c688c307a0c4048a72d21f43284107e0bc0697a678710ae1442be1941f83131a2accf2d263c0497d2d646c148971861d428a9a764db8c538a654c49810ba4c431a54c5386504207c0593118a2dc1e83101a5e9b1312604be8af1121443e84507e9a9830f64cc4e8a93c4668b9)
(br 120
(br 103
(br 152
(k 6 28 0xab14e264488730d214410eb78771762bccc96e1e41ee4685d99a5e45388b0d2b18c533a28c25a9a314b994723e10c508850fa1bc2583903205c098112ea5a4a08870f21442482904a08d570ce16528d35)
(br 143
(k 8 37 0x314389161845b8930ee1cc2383b04a0840a8130062acd99791a22944c8870ce13d5910e1542881501e0345a8913ce1dc239870ce094dd8210262ec259b135664cc49791562243ea720a31621dc2883f1a21e4c556cd79810b51621942b85309a34443abe1d9234ad9f33ce75cf79d338a6bcd199b32e64cc097f2f25c4b48870de19c3284304604d5706b156a996b1922ae10c3c86d02a2ec318670ca13c1681d02e29c2584707e0a41281902604541)
(k 9 55 0x8d59c4f85107a0dcb49a53262ec4596304a2dc438790e219c218b3856d7511a19c1485507e08c0e80d15b0da07433843072264bd8155647b97a1c4228b2b1a6543ca7245c4285b95f04a30cab88910e1e43b8710a20d4198050cea39c7382604b780f5570e219c2085108e10c129590f2704d59a5346684c798b13e22c0c2adad26f4438b735a0bd5a44c8790ce0cd472e66fcc99855f41b128c0a81101abd8f74e502a013e67b4e99bd32a63cbe8452f254d6734666c269852ea5bcb49170f204c6489f10a1945888b0de0a40b8cd15e21c5b9ef39a604b5a9a2d62243b9470e215c1481501e4ec1281310aa08831390b21542883f17b2d62143c8770ae084328410764ecb295322e24c3983f0e21bc3385103e0646484d072035594d4e28ab14e02280159cb30fe1c4328610be06c2c83f1ee0e4558a713e21c4187709611c1282102a04c068144b39c93522dc3591658d16873376774e586709ea380f06b1021ccb18d116e1943085509e6557b30e5c42e2478a313e1e4318510960a40e81b02e04cbb2d657cc295b1c50da644b885b02e04c498732be11c4f8670ba13c1a82501e56d590b383701e13cad87f51d5317b55ccc98d0a70378d656cbf97d2be2043895907eab8bb15e24d350b38c78830ce27d5b2fe654d98b710e2eca328e79c1199331a7fce39c534a58c558510860fc0e95f16304a04ca38ab0f21dc398530a2064069ee29cba85b85103a0340086899d0de19c0098d10e5cc11935086074068af0a22acaf8a72ae20c3c82107a644cc91aac856ca32be2dc4194715629c3b83f07a0740696a9c83689f2ae3245388710619c3081b01e56c2d84f03a05c66daf3356d)))
(k 8 57 0x8f13a16c2a84d05a0544b8870e60743384305206c0a3176cf81ea9a6844591e07437a1b3ba5dcb182d1ee25c3984d1660debf9b930a5ac2b82903604d6d2e675cbc8c90ea2bce29710920940b84e8ab2d25bcab9530ea1548d85309a0cc24abe04428eb69527640d55b26e618b51221740c31160f40a8da0d40d80d234479db3aa6bc4988703661a1d412744d89a30ca134c69832e63243e8352be034f29d73a66dcb2a9a764d287526e714dc9852f25c4b595b16a2bc528830c617414819026124128170225e89510a47c02d91a618b30c629c4285d0ae135390a712e174498870ee3154726e5ac8f8ab12a20cb7))
(br 98
(k 9 57 0x5955d553566b4d183330e14c0a80907a144258212359d2c61f40c8130f61dc2195922e2dc588ab1521d4348650aa1141c82704a044248519370aa14c588a908a0d4cd2f25cca382bb0a6a4d39a109a05c33c5f85b0262dcca87b11e83cb995904699ecb9b935612cc19ad34e45cc28330530b6bd9e937e694a39a33161dc3a8ab03d91a55c538770aa1241381902e04c08ad22ae2ccb19652b633c268a51521ac29adebe8ad831e518690a610c1e97e705089dd3266442d8510961140e8331ac1491a874f59e9372124138190222a5553ca764e29b534605c458130f65645898535269cc397928e3244887d0ee1d42a8254cc11a1cc228b53666bcd49a53465eccd9973265e42995904e2a40c977066324248250262c40b88b0ee1d42a84b0229998730a5c42b87b16658c269612ca2442dada03b017c590e22097e814db9a73460843284b08608c0e99311e2ecda96316e0f48d2b21545540980f0065a9e53b21f43b8ab28e4dc548110f605c3a82508a0d539)
(k 9 53 0x998372f65c4b49650862543b80d016024029631561a44b8932341e81900e28c9b8132762e4538910221f4238c78a942e854fd9f537661cb591704e094558910ee19c2d857026044b323cbf8832ee56c648730c60ac2f82ac4b823c5d96915629c4081f624288d64682702e044cda1d026004ada18c298431ac378870626c4d196316a144bd9612ca2e40d8a512a2040291a12d5b38a6e4cb98515609c12817026045393b26dcda9a12f22c40c8d789109a09c098b130629c2986f05a07c56c5d813012b6a092d6144258190398610a213c2383305a08c5d8b10124685309a0657b0258352c220c2884503a55c5891a2944a88f0321cc3783904e05c63046a72714138690a60940c8171c464a9a5c414d2ad894dcd380eca90158bb0de12c56d393666f43125482b0ba074538850c214441a664680ad7b1c4234873de06429c25b2e714128130223250ea013d217d55052734d196535269cbc8b12d22544989104e05d3b2fcac849041ade564318c917225c40861066064bb84582d01ea39dd3ae754db9851261dcb185309a5ac489672ca28c2544382b0ee17c2382717608c418910c61341481b02e05451a7608d4ecb796d22e2e40c8b112e18c26843066244bf0bf0ea18c2681d4e4b705a5550aa23c3e85b0d6468b114a244ad80b1161dc239590a224c438810de114138250460640b8130220bb27620c10a0140197eab91a794dc9af34e694c29792c65643b8250a21141382303205c0981101a9c9c53466842494717214c2183f07a0740bdaaac784e44284307aaa82303a0556737a5c4b58550622c46656944a7d4ed9d936e6d4d39a33423245c891106134ab80328e469850ca124b52de12ccf)))))))))))
(br 118
(br 154
(br 109
(br 171
(k 9 33 0x21591312574798c117a0c40b81501a08b2765c40d8150221ac7929a2f42483702e2760dc188170225098d19e624014c13be6d59d3b61d43045f83919e32c3b85909a0ec1b81101e0341983105a05c0a8ca05084a0ec068750a212c03aea5bc6a8632764e48b8f317a264488850fa1040f8b903a0543295d07104e07c0d80f00ab698a0ea17e13e1d42b85109610c1782d0521dc0e9421fc268e118aca82fd9576d118d50da6189f0f20dc2a84d08a5748b8990fa16cea8510ee1241882f052074028b98550a21041f83906e07c0d81902a2fcc105128c6a84f99e1ec26cc701a0861f4c567c37e5f82e82503a06c028015bcb893918a134644af8d50522fd7f14d1aa3143e847036eba233ea75431c3f8410720dc1581901a0147719110e518cf6cc2e2618990fe1f46aa76aa84ec0b8c328c19767ca32e40a8973ea7a4209b13466342281d17e1ac2c83d13a0a30923146187d0b61b41b815016024028e75546787704e0f433c4f9424ecb8a2518e6c4a99822ba2542c80d19e5e85fca153531)
(k 9 54 0x56c9b142cf9831e62ac0f87f0ce16c2480f01a0a10a21041d83905e07c0c817022cd8558bf57cf184d0aa2a4ca97f5542859330e604678b90c11861742684918a1441e8050bf15f2e67ec059e93be744e29bb36e21c708a30f615cd49a73421440d8051ce33c178bd17220ccab3e5ec2fd8939e18402acfada8255b0bfab632c478c708a0145d8ab1061fc1b8870ee16c2b8510920ed4d37a3cc5e4ca97319e624bd8a91121b41e83537a274d49a33ee76ce49b335e6b4c998d1562644a85b092c398122e9c81cc4f8770c2534ea9d134622ccc8cb10e13c3586319e9c84917a57ced9c93666c4c29af35a65cc998d312604b88d51822ac5087f0b6ba8cc8438250f21543a84107a0856d3fa7a4e997b0da1c70fe2ac158250c617c288410920f41d83706a0b4108055553939e6a4d39a334261cba9711c21345e8b910a1141e83103e0745d889096bf857072304368690a613c2e83f0760b40880d04bb86aaa23432844fe9fb3ee7d4798b911e754d19a118e2fc4588306e05a2e43485d06a06c0c81502203433c14815026044078279426a4d39871c22f42a80d172bf87b67cb688722ead812d5f0ae1542694d5bcc0861574da93114e01cdc7644354c30ae805554708850ced6ade28cdd9f13ae6d4d487d16f13e25c3e8710b21041c82501a0a17fc2f89714e2643584705a644f285509a2a4d994d1c21e4d887d0b2aaafe5d418231c6785909a124ad8c511e16c1b9c9554279a93425d45e8b910a1845cc638a711e104c998d3122643085b0a20dd9134e73cc0a7213a1c4328490820e406b0ea9818214c168050921040d80d016bc86d4e430cae9e33a26ec268a310e15cb8aaa6dcda9b332e614c189930229c988f319e1f53b))
(br 95
(br 115
(k 7 33 0x15d0ae0bc3884304205d370c611c1a9331726946789f126044c9146ae96f436854fa9db12a664b889310645c6088d1020c49b9e33425dc5cab665cc898915b4e4d99ad16a266aa856c30cc92842f8a6916724c0800261942cd9311551cd02e0ec1781d5c50d9e73722d53b55c3488d22c198351662b4bc8790ce0ec1782d0265d4428450325fc4f8930e602c4795b322604bd97719e2e4148198c10e6ab8468cf4ecd5)
(br 106
(k 8 51 0x22d6d18a1e4368690ce1942f8470221041a82b026ab84693a2aeaf9ed3ce192aea053de7644c83d3826d4d39a512a62c658bb15e20c298272f22f29b9ad30a31c5583195713e0ec2d6254ad88f0ca0640b81319e184648330220146383d1820fd572e66245989918a2bdbf12603fb7e0dc1e81b6644c97f15e13cb98430226b4ef8730ce18c059834528850da0f412774da9e10f22ac9b9771e6104bc9af166ae97b19d2359130603c4d83f2be0bcf69e93ba74cd982d0061af0ba12c1e93abfa1b41a7bcec9cd3826d41c9ad34a62cc28cf18a0dc1981700a2ec328310222bc558b512e20c298272f21353b07305a02c448c4b7e2d69da0f18a1e42082240287967db141277463a66aa81040895718e1bc3486307605caa8c22ccba84e95b1332ec4b8530220a57f2f633d4d)
(k 9 55 0x21c2884d00e114218390620840b8b918622d029ef3b2704d186f102624c28050662ec328a134a044e68af07e09c192ababa864ff9d134e5e4608b515620c1140880d0020d6ab98d2e22ac5e8b916a29c1faea78ccb8574ce9c73625cc4195f05621c3c871002ad9813fa45c258232ae79cda98d18229d391572be4e4578691124c45383f18620c3f86f09a5341980507a04c5aaaa1560344f8c96b41761942182300a13d9f08b0bc368312f608c0483702e3145e8131522640a8112f220cb791718223c3f83d2d6cfa153e679c989b5366604d18a70de4ecd79a71660d64ec988a71061942e8590a20f40e81302218c258e632dbf054aae67c3793b106dd8ab0363664c4538cb15a24c4182303a13ccf98131a53455b1261410ca68b312607c0e81715a0ec558a70e602cc086f0ca18414806a33b222e4fc9e73966ccce95d14e24c478650960c40eaae04080b67d5b07155d0a9f73e676cea9b330a6045581f28c988cb30c2d656cc691717229c65863366ab9a50c54e4d39851561fc28aea86c02f0c61040daaa1fc648bb1722b4438cb1422141480b57dad33c16a13c2682f0262f89f08a0c40295531c9b895)))
(br 186
(k 9 48 0x2fead9c9302534638830f61b425aa62b60bc1d80d065afea99831e631c5d88311e99864af245c4cc788bb0aa2e41d8b51064a9b735e57cb78b307a08c18623d332ba29c4a86d21cd299d32e6546084317a164ce89310a5dc5c84d05627c4487d0ce3c4d398310618c288110af31cd185d0b657cea82310e2ec799890c210196a518b90b20c4c48f10a21141f82303a0440699e39c1eab6724d699316629d3931a5c406d02a4380700a6187f08a0f41882f03a04406817c518f13523844b85921ccb30e54c639d72f65c4af811250ab61bc3681d94657c6385107e6783a85f08a0f41881d3a60fc399ce35429a1ac2a81d15a27c1981b02e054c30e131c8b8850ce18c4492a60c18a1cc2381b2b61440a8e7142254338630666743686105a0a4109d328cd79a330657c2c8d50860f41181d31a044b7afe0770b62cca310e60c998d518e25c2b643ade57ca9ae6ab8ab84504e0341a81d41181d036618b50c614427829384d299d30617455c1998e62cc48b91161766a9ad2a664cbb82100e30537)
(k 9 51 0x3141d80b0126aaaa64d0a9bb36e6844996b32a62cc386f0a62d45486514e2844085508e2143a863a726a4d39a317a2de2a43284314224c3aa9a6047893b15a4c45c8630574cb0e21b4308c8b3206c0a8090d21442082f06a014cb12622c4187b0e61b4798610b615d3911e2341d8e706333cc2ab60ea2ec558950c22a4498730da19c2485b0760d409a9a6ccc98a70fe3229d98115b2da3c4538951061ec70aa64c400732c555915fcc99870c631c4988d0da16c478e73f676c13232c0aae218c1699e7d4a996d55c4ec99863d6d54d0d8770e2e4832d5b44287d0da133f67e4fa9ed3d2794d39a5342604a688322e2042887d0f61d4388491c23045a8b312a11e1fc038e709f27245c7081718e29c508910c60b4cf3ea54c5dc39831036b69cb16aab84faba61499b7613600c0c760c618bd16a45c4788b04a578971060d42d8570aa0a43f9c2302678c10fa1c4a6b3e5182742383706a06c0a8095fc63d9132cbc99f1767ecbd8f316a2543d86d0b60eca338e6bcc396b1261cc3095f07e05c6a8a927223c468832761962ec5586114220c3f81b0e64eccf1ce68c2c8ba1730de11c4b8f30ea1b43183931228c3fa033fa78cee9d72f230c2b96d116aa9533a26f4d89a330220c678c111e4c5ad02b69c8e70a238464b2284ce49b53666b4c998d22e304598ab14e2844c8951021fc192304388bb1522cc4985b07623c468830da18d331ceaa9812625342a4042b9e678b3644c78c10c61f43b8750e2125713ea77cc09532da67d0f9ed3965345a87b13625440aae0ad1420dc1481b01229c4284f0ee16c2883b06a25c0a996ae9466bcaf93708635826c32c56c3099e25c3d8690b967c5087755cd68ab3061f4a343671c399af3461c4b796b2be4dc6086b0b21142183f03a044874327fc1e823))))
(br 166
(br 112
(k 9 49 0x2d219c288470560a40a8a301e20c028030020c4a116687cd098d0b658c4285d0aa0e40c8110652ce0145585d01a104b78a707258cb088910a1f41b82102a004cb126324af8bd0428192ba01469156679e92d605714e24426996a984a8a90560a40f80d00a4e43e8730e2144169b661421c1420dc0c80959c799467b4259e13b2734e29ab34a68cc691b0ba2ac5389b0e616c99819e54baa5748d8890fa1742883d0720257500a13a5e96912a03503a0440680500214e005852d21241e82704201abaa092f4ee9c5312554798cf0ee1cc2a83905a6d9375047540a87105a004c281b0ce0f4189812f646c798bd1461cc0b9b65bc678890222ac158052be0249b93315e24c3796708905605c098110126684d166529a12d2584ae8c90d21362bc4788309a36c2b83505e0b4099392826acd396b2360a2599631260e617c332ce4a84904e14e5045531c5cd149a52d64cc0a871146312aa95b2365745e88740a6c4be96d19e32c3384907a0a41382304201c0085bc4798b2be46c0e8c91121840b81525451a2740a7ccd898d2fa5acb196d19e19c2483d05209c1182100e00419e005bb0aa3240489b0b602c0395f2de15c2984f33e8a50796b2da58c4588709211c1482103eaa91f196669792c2244268a39af3465ac2c86d2a624c0e8710f662cbe96d09a584af95719e274338190920b42283f07a0a41382304201c008105692820fc0c801554c698719631c2aa4ba72051aba4ab0a684bcace0bd07e26c3580512222c2085b09a0443687b1522243084303a61c0d81701b02a8f8770a30c21ac2c85308205c088c71bcd09530154e4951965f4bc86709e1241e82904e154d896d236004274218350462041f83b06e07c0c85512e1dc398290b21b43386108217c2684907a0cc1882d04e04410817002329b66f4c3)
(br 77
(k 9 40 0x2ae2043784d0c205c2397e23c3985d0a32a63cc6389d0fa144108af0ae2ac228432ae0fc0e95517e2243d8d541e24c4882928e23d6d30e2cc508185a30792aa0f41c83100a0056d040a66a9a1d342284285c13a658c8d95d23e4c45399a30a7385d4cd27247c8d8f13622ec528a1132254498910ee1a4a90e095322e32c5588309afa87f0fa1cc3183904e064088a38bd02f5412a4853025843284f30a67402ada3cc528990ee1446a8528a10f618c2e83f0e6669313ae6d9d10a508a10c2082712a15620c1332045596923e19cb18db002284f69bd236c7a1d14e744cd32a264c18788652da4c48d899122045a37543c4cb3525fcb780505094a14a20c338551b52a4c197915e264a38b3555c11ce24c3b8690951e26a96116323628c8f9a9346674bc95f262284148f110ec28668311a911619c0d81913224c438690c21549514e28c2e84d0422855d02a89d08a6586b0460f4108e71322a4ad62414609c11a722f4798850ee14402819495354648418c71662142d84516f0aa1441d82904e06c0a8ba84507618d55589052014c717e71429cb783d04ab48bd4dc2146a8b314a18c0c8032de2bc3e87b2aebf9610a92aa1456d08f13a2fcaf8af14e19cbb1752da5a4788a32c20acf323633e5d45991717a2144187d0e60f4058af0c6175471b658c7a44283114e60c578a313e5b45e95d4c4cd183082014b68408a9082064ab8a3306604b695f14e66851342574c29612d22b43b8455f45d454c618831aa1f43185d09602c02aaaa39dd39670cd398717660c5f9811e22145e9312ba31e5bcc39831e25fcae9570ce46c42845006ad99a8a4bc95f2722b44c8711221ddbf00310ad8919452a0f3d27148d89d1121f4b199a4c4aea293425e4488850ea144268bd192604c28ad1321dc389421a451c6a8570720ec0888f1121bc3685508a10c1e82302e00c2f4db3162ec5f9d131a61cbe9612a64e47886939d7b)
(k 9 53 0x36c668bd2a601caea3f9965bcb59610569aa284488870fa55c3985d0aa0c5370015311b62ac5389f0e61442483101a2fc84424815062084668930ee1cc388690ae14c2883d06e0b4068050b78510866583f1b62242f4cd39257cab90a624bfaea79cf099d0179020c4029531561cca383f3125bc5388f1163350a9c536a5fcb583d072704638db00224444b2a5f40e24e88908a0e41a83105aaa9611752360d4788cf09a2b44f8693543e8feb69d136e61c2aec485f861082024188454ccf49bd34e61cc096b2c259cb19530fa09c1087528e47c8d8bd14e1742d85505f29539392614c097f2de47c5789302a2441188b0b609c2a8f1062044a38770ba10c1e87d1427a4ed9a130e5acb08ab11254c5e8ad14e214cf0f64a8753d279ce2987112044c09cd37a6c4c59852f25acb191f2ce5842083f0765049c8bd0e22943b8270aa1340f8190951e4498338710be02c2384303205ca089d26604c5e82315e1e45384d04e084bf1223c45d8ad30d049ef0abaaa62cc389930a5ac8b8f113a24c488830ea60c2a96103eaf8266598a70c615ca995b3343b84d31c4b80c5390bd8ab2a645c678970de044a104a8730c2174baa825bcb09171562641e8270420445097e615894127bc2440f81957cdb1410fa27c268bd17622c388572ea614b59611e22644b8931222c23345e8ab0fa004229b62143b95f69417e2bc1c89f07a0840f99a504798f11762644b8930ee21cc909caf62bc5f86919e83d049ef12e24ce717509a0440686787b0760c46d8af0ba15c5f8ab1262443e86b0321922bc4383f34660cb996b13e58cad8ab13a2243e86750485312604b09330c233431c2e87f0fa0e4138bd10a0646495b23627ca99410ee4cc7989315e2ac458690c213423845056094078011753345699f2be10c755b4a9)))
(br 170
(br 112
(br 160
(k 8 38 0xa10aa0642cd1f07a0840382896a0d4950721a42482d046614ab8890ce1842a8470820f41381500204e5495d33a08403aea0a409b5d4951566acbe96d04a574378552b62744884907a0a4138230420640380131cf39c70c612a2a4069471063243185b0762943d87f0fa1cc2e8550920e414831166518508ab946825009cd2b65743e8c70c20af0d213c2380f28c6387701a014b338e2ac1f99e78429d8302280d2bc639e603295e275671561745389b0b60bc028ae9467842199612e14a22c4383904e0449b0ca1ac2680d00a035432845079913fa674158870ee1ac2c84d02e04495284f38f300910e1ac3484704e054028a11860cc0b8971161bc2683902228ccb19e4ecdb)
(br 156
(k 8 27 0x1d42f84d26ccf8a342a7f4ee9d73620f41781319e08cb393b11a12412213c2384106e0640a99e2ac3b84908a0e4118872ccd596a16c119532be18424841042054038cf0ce59cf09c733a654ae93b05a044c31e619413a0941080d0f2b397509a10c0880532c2be47cb38770e609c3284b08a0e41982f00a004c30ba134188830ce17426841056144148270020849b15659c798c30de5742483305a28c5380531c679b639a5d4798cb15e23cdc83d0460740082d495244b08750d21043c95d3ba6c4b686505a0a4c5)
(br 101
(k 5 24 0x3121942984305a09c0287f20457a092c2794e89c53226342e8c506e0840a80106382d04204402ace22a29)
(br 155
(k 8 48 0x350ea0544d8611421c423c408010ae0642a83b15229c4d85b02e0442d22043482f5d42f65389263a090175840a80835eca731c4084b056094508ce18475c1985505a06cbe93b2cccd00fcc79ef3a66e4a987d0ce11c098f61a4cd3262784a81f0aa29c5d03382704602c048030420048f06714e07c648a91261dc3084d08e1140a8112bc6b322668a508e0bc6289302a1141c82704601c549d138e1d4e09b334a0ac5785709a12414801042164be93b16a2343e83d0620d21f42682d02ad89fd3ba094ae8651e41c4872f218c134438a50522042887d016014ae8490c20e4fa83105a06cbaa2b3fa774ed98503a29c228c912e154418c73ee754dd9331261dccf9932f21c43286307a7989100b3204cd1ecad8530760cc1782704205c048010aa57c0a98e1a4e587905221c1c98b11a65cbc947276284358650c602d83)
(k 9 47 0x2841884107a0b4078c905207c0e98ab39cd39618ce39ab34a5e4af8ab1361f43084304620712a074dc99d3225f4c78611920f41a82966cb09171061fc1187d0c617418827022ba9e1061aea0f43a8310522043f8650921841285d3345283f0a91021542184114e2443b8670c212c1d80110e1141681902e04c0885384507a1c43084b00e274e89af2f2244b095f1521640e838961764c36245840ca508c50022a4378a330cfe9e73966e45289b12a1841f95e0d43f8130ee1c42884f0aa14c1991e86cff9c336e2840789d38263cbf8c918a0b45789712216c068950d60fc188150ce72c519170fa59829c2183304e04c008232bcb791f5dcc185a8450862544586505a584548a51121f43c8530a20e41a81702208d12a2243e8730761843886b06a09c118170265585b03e0242baee7ecab85d0aa798209b10220aa574bb8910e61ac218450b509210c149861943183d05626c62a1b41a7ece68ab0961263144187d0b612c67b5a57d610c20b50ee1cc338650c20d42283d1520948d174dc82cd611c4bc8a53069d8c701026695e3d8a305e0543499714a25c048550760d434a0f4558610021640b8a906e0a41081f02228cf09db3aa72ce39bb35e5ec268cd0b611c2184105609c0580700a31c6f19224c3582d0490cd2cd0480b3d675c558930ca0fc088c53966e4c998b28e25c2383312a054284672bcc33fa0891ec2b8550a613c1d83505e0ac0f8091fc2ea1942784107e07c0c80f2c22a4308ab0062540a893072578c511a7eccb87d14a1ac2e85b0ae0ec1a8093cd3305cc038a30aa1341c81704303205c08805002669862a4c788307e79ce59171e618c3f85d0621422ba0640d8071361cc108170b65181d01e628cf3062943ea8e6d84a87f08a2843e8790c21c42a8510976cd07a093967a4eb96113a4ccbb9f116d0aa11c1f83305a5dc4e8910f218c2c84b08a0f55d35a634c59852d658caf87b18e24d53)))))
(br 98
(br 109
(k 9 46 0x30d692da5c4528510820b40f8191321341096f2ba58c2842c83f05a07c28c5f0e686cb79610765095332a7b4d89a50367bcf59e93ae60cd799d2de5849891f1e60ec488d50221640f89507e2942783d08a2649b19a04b9423999b2e25846a8150fe11c2583f07607c0b8b629c04a06c0c81528c54986036946704a114e5ccf49b12c26941c8452625b46a87d0aa0fc1d8ca10412ecf96f2be3cc3181f4c15b45388b02655a8e13658c0f8950a20ec158cd1861a42982d04a074028478770a20b40087108e09c0785f0a6074a11bc0a366d9f0711320553108a2a4af86686f09e0f42283f30cf49631aa10c638f22fc5d83c8478990b222c2687507e0342f95f23e1cc2183104a08c388c315f25cb68bb19f04605d7f05a0140066789914a014c18391862ec4d8312fcca8b685b1321e4398450620b44fbfa0f2f495232c24819014a00aea5484b9320b4028491860bc148913d26c5990c183102a3c97b3167f4fc9e93c2764c98f32e61c42482502e664e687532a27c2e82d00a624952c209b0f21a4298490861041e82b04e094058052444caba18203954c14abe47c8b8f317e2ec318372ad3908f2ae5a43985b0b21341e81d02e03c6a8cd2c24c43e8630860c42be9c92e6dc6785d1561fd3b)
(br 102
(k 9 38 0x6784f95d05a054078679732ce55c5282d12a1fc0b85d2de06c0785e54c53877d750ba1cc2880d0b20543196f14e1fc1f81316c4d85707605081501a024009462d986a3963051952598cb18e2fc5d8036618f30ca11c1e83102e13c13c0048f0620444a94224a253fa6e4c89311360642355d2c60f41682102e04c5598302a1440897e4c43d8750b61542384107e07c0c80b0522e9cd1752a4b087d1662940d615c1e83704e22c5f4ccb827d4bf961234c994702a1f43a8190aa6095304931d370b517d07a0c40a80505a2e628c0bad2382d896d2ae1f4658c70ea18c2a971124c88b303217e31ca943a7f4dc81b4a10ea1342083b05a0646380f0152a4a38650aa4c45d2c229408d4dc0d8150220343196d2fc599d92de51c3e87503205c098458d27acc99612a62ec2d8550960a46598299833ab89820923ca1d3d246cc88650aa0f41696302ee01571304af8bb14e1fc2c8472d21e4b18952343d82d02630c1b1521d43496116a2ad3b)
(k 9 53 0xa100654c4888d2d21942884f0960bc1481515e51cae814c25a8e6a9db23625c5d9832660f62642d87f0ea15c2a84303a6486a98e0c34cc6489902a5748f91b1aa33c3185732c9884cc3493914e244108150c42bab38510522cc5d5b315d0529d95319631c538990469820f25483705a0a40ca722ce14e06439a7217159cf49792a647c648c70ba1cc32b66704d598515636818a62679e138e54c1489f03613c3f8c908229c378510c60ec059312daa38733d67a4579ad32a054d28b3132724df98b30a5f449861a765dc638a513625c488770a94e4ed8bb01a4cd9103160c3d9464dc1185e40b81100a6a83881d0263c8a716314e1cd390326144b9b108627cba96f17611655c618b3156114138190260144ba6e0c48da0943284d0364698502630c2189f08a064ba9612ae1745584102e054088054cc1ccba96f2be23c0996d2d65848f9171660944f87f0ca114198232d4168104088790861c43785301a134109aa06499045b1230c1881513e548df98e32e08c558a50a612c2383d0620540994211698800e5785f0ba14c258410760540291a08408809146874fa9c52c66e4cb9792ea5c4b78172be25cb68ab08a0b40c8131525849891f14e14450857324bf00bc790d65dcb087d1e624c4787f0ee1cc0e81900a579fb0e21ecec85b12e78caf82d19215c218574478710826242b82d0ec488472ce5845787b2ec2d23ca8e2ac5d55333e46c9d91f0ba27c95)))
(br 175
(k 9 50 0xcf3825f44c85709226c4a8752844b87d2f218c2083f07602f3162ae06c0b8111cf2f2cf9aa86cf48c89b16b4bf2ce7fcf599328e46c3a85b0860a4508508bb15616c1e82900e20c3984306602cf49612363245a84b06e6795b0fa1dc0fa76244c191f2da45c2a81630d4ab8173553b19a7a4ea99330a244408750460bf0620940b80b284a90ee60cb896122e1f42a81f1c10970861040287d0621fc3a85f0ba09c55a767a4ed98b2ea0ac4f9365bcb697323e1bcad9b632c6382ea294b52ae20c4885b05e05c008cf13a2643c86704e27c348150c61841684d08e4385904b85d0a20fc1380913a30cd78c111627c4987302cb324696a824fa9832c21a4338370c6184188152ba2ac2397e16a639eb0160bf57515a0b3f67e4fb9f33be044e69b32f65849d91719e2ec398630ba06c1b82502e1b4db07f23cc880a8db186825029db39a5dcb091718e20c2382102254841035254ce87d0bf02536cfe9f93d278cd89912f65849d91b12a24c4087f0da16c3e8790ea1045483726c24a7219627c3986d08656cd59972f65dc8b89311a1242082f05aa983542f83703e3221e4ba9710865846a85709a05c088a90aa07c0d81918e1d42083f07202cc3335079ab2f22643182d02616a014018fe60c1ca1166464a2b45283d049fb3ba74cdc99130a5e4bb8c111610c6389f1321e43681112e0b4098710d21040586308a0ec3065e45089908ab1bb65844986ab8a7c454822ccd55cbf27224537)
(br 182
(k 9 44 0x6698d0e233c5d89d12e24c3e81508a2fc3381862bc288ab00222c2b87d0e21742684305217d99164d52c60b533d4132654c3b89107a29c17e408450820553903533c2f8770e6654c998d12260cbb9712a62ac4f8971061ec338430620546d96b2662bc4e87d0ba11c66912184089890c499a36c558930ee10cc13222ec20803521c0c82101a02c038050065999e36c452a422c408150ee1a42b83d00e3aa1ec3b8750de1741c81502201c648c11060f41680506231c5d8910fa54811e07c0d98631ccd0511926796625c25c3e86f072044029b617627c1e82518e30c4782d046044068052ea1a4ee97d26624c2389d1221e43084531610cb58071c4cf95b1544e4a08539474065ac579672b62ac268470560940f9332a4308d518c6582ce43a820cd15e5a83ba66244338630b53246a99600f28c8f1b65ec8b8e712606396a354648a94ccbb833d6758cbf15329cbc8678d544e7dc2d84f3b667ca993323e25c328630be10c1881f1ce2443b85d1b615c2583d0f2a3832ccca2941e77ce29bf31a62cbf9732f646c8b8a912216c4788d1061cc2e8370660a41096a16a678db4426244f8693ea674c895d156184248414e47f098b122243242884102a38851cc8912674c698b2c65745f8bb126ba86904b891186a396318e2fc5d8b51e62bc4998203599a2c8c112e1e43a86308205c08866c29811166a39dd574dc99331a5e48d8bb1261a4b19aa0ba2bca38970ee19c0f8110ca0aa2d44e89711e20c3b9830e60a4089822a4598329867a4d289885902a08c71055146638c88bf324348cc9aa24c48a6608a18e056608590fe2fcdb4e49b)
(br 189
(br 77
(k 9 45 0x1085509a0ac1da660f26a8c13ba72ce18032c6574cb9852f229c3481f1321c4ab81ac1888307276c3f82b2ea2580b2ea5843f95d3222bc0c9ad082254448790a213408823c4f0ce1342e82527c2badd8830fe15c25825016624d50a766d37335149dd30a5e44c8710d21140f81560644481b3549d2665c4b48a71462043084d06e755068831522853b2fca98910ee05a85309a0c44184a93e9b8a52a66697d3ba5e4608a30ee63815e0640e89d02e02c2d8110fa0ac650aa134019822d4598950f61e43a8514c48f806e024cd3542395b0e65e4988a713220c408770d218c2e85308a07d472360a391e55c33851334df8ab2a60fc4a83b31a584ad93118e2ec598a90e216c0e8170cd0a385726214c2399a9b87127cb7a293ba6144881f0d21140d8b89d515229c508a3102184bf2f21dcc30c10489822a43a96f0a229c3387b51cf499131656c8b8631322542083f03e3544187d03605418c5489912a1ac4487303e06c0a9563cc3f96106f4ecc283f8070025f8c736c0c71060e4a39310860a4e58010fe1340895e2d4b88a914e154fd95312a16c2549f2361ac4c41f98666a2930a1dc2281f07615e519dd2c647c4c87102589f0c21341c83703230c30dbb334599d530a18655c8b8c716627c30857096df91f1522643f87108a5f9791426481ac5f9522ac418292b61dc0c93b4e40212741b9d507a0c40b8692fc4784305236cc496f2b654c8b86f1421d4be86486f0b60ec0b9864e4e7)
(br 84
(k 8 39 0x598cf2f22443885709f02206a5389114a6189519276cc18830ee1740f8451ce19a09c4c8910aa084bc8bb09a1d439cd69a50c2714d582b316614bb8c317667c3a86315e2542187b122ea9830ee1866499515617e294508990ee1c43086d08a07c3c93a64c41a76236a991f0618830fe1f43c85d0aa9d8bb14a1ecdb18e023c6b07a5287303936ce29a532e5e4448212ae70c6d81333ccf8c113a264189bf05a20c318114ed029832c22ac4f8272fc3e87b0ba10419c188830fe1f40180129c33ce708e27605c3d92a1d4578770db1561f43b86131cbb8454e43cc2e839066044648770e227c4c8910f21141e83241682704205c098c33345d8990e219c2b97e9985f84f93322e324579c32ee5bc584ba9632b64ec8b8830160cc5281111e27c2b99f1ec20cc10ba669391221dd37)
(k 9 41 0x57ace02c1b91728c3999e60d039e135e5bcb596326e1a46a8ab0b21142183f07a08c0e8354b38a513e1e43785d0ae1cc29a661aa1043555d32e204188c133e5c45388ac2783d14e4e9862945a86f4ec218a12fa3aa1743499e4c48f81cc1382500a5aa725f87701a99267ccb99331255ca99390ee2843a8a326247c3791b14a2242192a18619b6453b0fe02c448c92e6144398250360754714a2043e8530ae2ac5fc7f3f609c5a8830b60c4b786b13e2ec8f84488133cb30c30d619c32857086624b792a35a5f45a8790ce1942884307a1742b93b4c4cf9832b645c3185cc3583110610cb491f23645c4f8291021742b83d04e075892842d4528a113a2542e83d06205420c13c528c307209c108a110211cb358c3c82b31616a0e41880f55cbf01b9971021743e829284d887b0ea1542883f2c256c6a87f0721a4ed87954c0ac1c83706209c0780084e85d0a21041e8b53aa0f2d6b5e78cad8570a60acbf0329422544181d0f21ac2e8570a61041f82707a0ec1c83101e3d97109f28e1ec2d84b052c187d0ea155330ae8a71420f45289f04e634ab041b6a9d800b9e56c0fca396f362664cb97708609c0d9860124572fc8bb8282d039af1820a40189f033634c99eb0f616c2a8472ec1062b86f05663c2a8c100a55cc19530ea11ca391713e1e42d8030f6cd8b08550a69987d4dccd)))
(br 23
(k 0 0 0x0)
(br 36
(k 0 0 0x0)
(br 40
(k 0 0 0x0)
(br 261
(k 0 0 0x0)
(br 274
(k 0 0 0x0)
(br 70
(k 8 37 0xbe9465985901a30c338a12de1dcad85d18218c578ab13e10c1f83d18b1562040285d13b26e30c4581d14a184028c11562041e8670be175972662bc4f8830c610c5091f2b61e4cd17609a0668d62543515628c4f86109ac49dd39a1bc2e8bb0f247c0f4558a713e1bc1088b08e10c208314e44c9d915e27404d0d4a530419cc32fc099754188052cc2685f142114114bf3244b829c3486308e0f4be8070b660cf99e939a64c489892e62742f8a11061d4b795322e25c4f89365c3ea1a8730de1842f84322c5d8af0f61dcec9ce17e05d21905614c2b81b02a3688b2fa1742a83f75409c31194194a1304c88b512a1643d8750be17615c21839204cd1ce5049c8a712e24c4887709a1149b09c8c11762bc5389f0f22644985b08e1042a83f33c4187d0f61d42182c87b0f217c1c99a0cd3044087508a4d9311221dda5)
(br 84
(k 9 47 0xc30ce18c1f827022a397712e24c4187501627616c2a88f06e05c018971b65fcf99cd326244638930362b63cc9d87333e5fccf2a645c3a8c289312231ccd8750c616ca985506e00d3758c8f89f1790fe5ccb08f313a2544883b0e619c3198f0d217358cbe94700a5c4ad8e707a29c3983b14627cef98313a1d54132a02fdbb1c4cf14e24c399911362445089708e56c3e83900e1742b89d32a254c197928e07c4c8631820da1f42f85d0622d40b2beace254c19ce38e22cb097928e46c4b82113a26c3981100a348754ec01cc709b17e23e1a42083f0762fc3c80b30ccd09f2b69baae02d41e82504605c3521c5f80512a244418750ba01d4106ac792fc008a736cf69a5136654bf97722e304558110150fe0fc0699a47ca9979132b7863851986774c28990e219c2280319254c4b8a1106664a089312299817e16c1682102262d3b2c65e4ba97322e24c3c85d08e1042283d02e16a4599318e3044f86333c3e8a723676cc197723e2aca99372662744d89712a20c3a8074e419c2e87f163504bc81135a45c2c85d13e0ecca98b2fe02c4896a4e4fa9e1322634b591f0d219c3084707e679832c22bc0a89d13218c20833c1181f0ba669563045d88301a44186a584678af14e11c2099a254ee82d1761c42285ac2082102e04c03ac622d4123e5e44c82eca515609c10a725dc0897e1af15e5ccb596723e0b4538690ce16c2b95706646c6799a6398512e0fe27c4c863086304458870e61ac1980d0cf9951161bc2e8074e42744a85709a1bc2e83b1860e40a80b27229c3983d58c8b8210225f85b04e19f4e4830bf1060f418821284ec83f83102e0ad4719a2ac3051b30a6d84a94119e5dc9b9852662bc3b86139d89)
(k 7 36 0x964586a8a510647c3186132cbf28254c8d87b0ea1543b8189462aca38931221042fc9508a1544183f0e61ac3384103605c0a86330430609d9f4e4da9610de0ecd998b2a658c6b40d81518e2fc0c89d0c60ec37a62644c28a712a1fc3d8750be164a09b62041165282e86317e46c2185b36a674659331762cc57883052508b5372644d69a52c231c3f8750aa10422c4e8550da1841f83b0322943784107207cb09023544a99a0db354e7)))))))))))))
(br 174
(br 98
(br 157
(k 8 40 0x33a5843f9f13926d4d499330a55c4985f1922f4389392362644b8b330629cb181af2bc1b82b04a08c0980b335a102a60cb58bd1921646a8990ca1541eaf65e4f68910ee0ea0ec0e80b19a2142d80515629c508630861fc3785d0960a4609b62b460c3a85906e0049c8951222142e85109a1142083d01a4e4b085303655c3b8350ca0f40e8ad1c230421819172678010f61d43185d0820dc668d514260c4c8db10a1bf2cc508790ba0f40486b0ca18c21ad246d7b0358bf2bc3f85b0aa10c148cf324f695b59c2f4788a10e21bc3683d0720c40298557c08d1867259d45285cfd9af32661cbe9631661d42585d0b6154218f32c2669ed3422f45c8991221dc31a6e19a3245d8971261ec3b86d0be36d31)
(k 9 62 0x679fd3ce78ce79872c62642c83f07a0ec0e80d04101a015673de7ac219573461ec398450462c630c609b61b4da85d11a6bcb095f22e29c3f8c1bc272457d7d12a0f21ec3685901a1141f8052ce58cb084307a2f45685d0d20d41181d02255ce115633e14223c1b81902e559671221dc3883d1aa0ec07808a3688b23cff9c137a5c4b79570ae3244b83b0b614c0a8771aa0f49c83102e1c456891412714bc8550322e45398626c1a43c89b0e225c149615d4f68bd13203491e7081b02a16d1ac5c42a83105205c0886938227c4899522e30409ab65e43f9613ce054cf0cf46c30dc70e626c1acab3ee5dc3185e4c32c247c3789b11a578c917229c4c87b28c15e3345389908a0ec0e85933c3d8770e215cb308b00fc8d26c0620256d02e5588b0aa668678d61746a8990e214c1e83b657ab63c8a73cc2ccb78192722e45582f35a05c4f89b0aa25cd78770a6354648f117a244428710c60a31161c40e85b30c0f81759c8f87f2be2642e92a15656c0887b1922b46aa0b3be68cbe9632ae2643886b0ba16c2a83d0760d40b80160c15c0b65184b8325c4179eb35668cb795f0d61141e82303ab482135e5d44c9632721c41f85184fab6865049fd3de7b4d79933065c4b78f32721040f8192c257c3d86b0aa0fc1d8790a10f21141f83d0464bafa29c30c128070022c60cca12360c41086a4a15f4fb86b3346a86084b8950a21041782b04e0940580528cb796317a1ec13c790a6d29b6a38192054089862ac4b88506658c3d8d514e2443f83f51c25cdb3926848b98b30e5ccaf8cb18e2644984307aa98c49712d280cf99e93ba72ce489b2fa58c3a8650b61541f81730cb0a253ee63cb98311822143f84f052668bf172174639ed2be6844b87719224c388630862ea6a9c117a6acc591715f0ca18c1482154cbc9391762b44c89107a9b9852d608d54d31))
(br 112
(k 8 42 0x5d59c6db0a0648790e230c4988b10616c2b84b07e074b785905208c00ab606215c1c8b30da164148790120141e4188192549d81d38233d089b559cc68ab14ec282bcd19872fa5bcb59630b21142183f07a0e40280118e5856714e26c3981d35608d754122354116755c5d5532fe45c478af34a2ac0b8a72c254c8b87f17a18c2e8550520ec0898f3ee72cd79832de2cc4185b07e0f47981899e58caf82303a2da0d45085d03a0244a99aba9e9382a39e101685b0a20ec1c8255d4a3504638730e2274e09b52fe08cbd8f31220a4038810ae684c695f0025f4bc9172ae54c6784d0420743688d0f29c84a86499a5a4f49e138e704bc8ad1222343883d00e9b8254b081912e14c4e83934a63cc182300e004b691713620c2483d04e3244287f0c60fc1482118938a7041480115a6a49b8971220f4f30ba15a0f44399ea398b2726346597d30a5ad95)
(br 175
(k 7 60 0x5d46dada88d0f9f93ee77cf99f13da78cec9d70d274c459ab2de1b41d8f10b20cc1780d11a1bc3084f09258c1e83505a04c569aa264318cf0c310e1943185709610c1f82759cf497126ea39a131a62cbb8bf17624c0d217c1b81f10a05c0885fa6e6a9a13265f4b89632ae46c6d8a110e2043986f09a12c1ea7661cb585a47f34a684c79872d62f43681902226cbe9631561cc3785309a12c0bb0a5cc63866aa62ea9c8cb)
(k 9 53 0x2545089110a18c2e84d16916608c618991221fc3b8570a61340f80700223eb3b2a72c558a751d009af13a684c698b30e5c4b596107a2fc5d80d56114e2643296915a284488790ee0f25a49891b13a0a44888f1121c4378690b215c288350560da1442684307a0ec1c82303e004f108ab39714ecb9806a06c5d98655cb89170d216c788830ae02ccd2de67c988991221dc318214dc9c80c13559b02a6684c9b646c1e8bf30232c5d8a71262b45c88d0de07c0d8550760a40c80700a1c4d515654c6585704e08c0088b17e1fc9b88f15a20cb791b14e28c438810e61a43084d07aa09712722841084dca98911061c43485d0a60f43f8d29a33365c4b78612c655c7986d02e6da8e584d091b17e0b9255392622ec584ca86f17a2b4508790da1849ba76bd936884be80b967d5b2a613c0f8ad042724d49952fa5ecbc9632362cc4c85b6249da0b31a61cc097f26245c78b0a1e62fc4288b14224c3483d1ce2bc558970ee1b4be88710621d15a63cc49572a6164148f317a1b43486107a2857b2fa7d4f69af2de46cb085d51c658bb0e72fa2cc458a71261b42782110a1ac2e8594e4c2941332605754127bc16813079192244349692a683cd098b3125ccb58cb18e2fc5d89306a18912e47c8d8c70460145f86306a1e428b0a2acf09a934a674b88f313e714a3889504e09810cb1222f45685d08517a2e45389f13a25c3b84f0ca1742983d01200cc944278cd0993312074c28bf17631c4986904790a58ca38890de1440e80900e00c008752e246c59a827049b02b4cf2046497f2e65aca991b17629c4b8151221dc8d31a3c40b19b616c2c81526c579771e21a42486757b2cca08ad12e0b54718e2ec0f23f85d0209965bca38c3052215413063ccad871332304088db59cc69731672fc33c468971221dc3885f0860b55704e8910b20bc67861066054568970e21a42482d026a38c7192a99aa4c56d))))
(br 76
(k 0 0 0x0)
(br 157
(k 0 0 0x0)
(br 182
(br 163
(br 106
(k 6 36 0x13627c0996709a0cc1881b03205c0a8132cc893346787704a1c42980116515a2941e835049eb38a704c19612822e4568750d210416811)
(br 115
(k 7 24 0x4688b0fa1a42c9330ae274298510960dc18829046044018ba9b63c44f80b1822cc3780ea4daea469610ae4c4608330222a44e8710ca16c1a99278ce08c33125f4488170de035ace01c198290225688b02e04c5399e4cca3)
(k 9 46 0x278a311a0449c8070160b4068011920dc2b81d0a205c4b8530960c40980559cb09412d45389d0b21342082130c8b8bd1221f43486318a224a987917b062ad20c40097122e19c378f12626bcd48570862a4ab2b61846244d8790ca17c2183d03e0445e8708790a204cc50a30f21a42f8410a21342183d03a16a08c2d84b05613c238ab0820740d81700a0549b08f00a628f15d42241781f0363393133a304c313a0fe23c0d8111310fa1a4218330625781f0be56c853342e86b4b308607c0a81116f2d257c0b95707a4c4788e119230c2c85503a044e296a3ccad8c10fa1e4318610960c313e044af833046035a90b210c1e81e8430c6184128510b21141180700a12c8b15619c1f82143f85f2d4608630c212c1e99a2e575056aea2342984105208c02b3e1941890a246b320d25488518601a334559613d279cf19e10c671cbd97d15a45c608a702a519311571520543c88508e0ed711920b45e877314e089105d4ce9892fa03c798011c22bc2898a054b088d07a6950a8c31122f464887335069c938219c309412724c4218ad12220c048648ab0360bc7f48542a21c6684b16669432971392674799411c229c4688910619c3085128c4e4ba91f12220c058510960a402b2a6043b81d6442e4388a903223c2e84f0960ec0b8510ea98aad9af2a610c11821ac6604b78c90ce0fc15208c0e80322c1f8bd5d4e4830c6b3025e4b79311e62e42187f07e0657b2e2b399e1821c42683305a0342f42f4cd15707a08cbd8e1056134428630d21842c855012548051e66243b87105a3047502399e5bc0a91f34a674cc98f2be624c197f2f626c278171221f42e81101a15335a7a4f28150d67041e9b532e2443e8f26946684f0960bc1480b2e26740bb7a5843b85113e146328051565a4988e108a6a425cbd04b0d214c078913047982d3144e86182d03a0ac04805002304628a9654db)))
(br 152
(k 7 43 0x244b51b618c238410720b40f9790e231505a093de7a4f09bf0ce324348bd1121f4308790a219a2d4279b510669c4988f0f61d4449952de5ac3e8770e61c43384307e1142c90a5047146287337e5dcaba2143a7e4f097f1120f4ca98d156274228870fa01cad2f618a214c13722eccf9832fa2ccd29a333a61c798af)
(k 9 54 0x8906a034b49973c6754d49170ee12c0b80b32ca335656c4986318e7ecfa8a93c272ce39613365ec609711061cc2196f04db1e5a4ad8491c206cb79c12d645c788c111a22c348630826442a4c532a16cb89e12c220c2580b1922746a99a39c0ea96ac7aea5a4e08f310664c619e93c6784ee80539a71c069a93225f4b889d0e679c318072665dcdf9bb23e1922244087309e1a43084b0920bc1481d01e00d5b30e46c6389111a1dc0c2b06b4ab6518db0ea96a89509a0f416644c39832b60446d8072de1a43386305200cc29fd3d26fcde91f15e244b49c33465dc3b9712d64cc5189d59c36c06247c25946ba85d4b79967f4f39e33826a4cb95b122194088053127a44eace784e596b54cce85bd5319e184788bb1662bc4f8570922b42ac5f8930f61d42d936044d5504bc9089025a8c513616c2a80d17227c0a8011221c4228890c60fc1881137a5dcc898d30e6043089d18229c3c8750e61a42085a8c513a1842383b02a04c0780d2f66f4a90ce0f287c3b97f196194028e70ce1d50a9f93d26a40c88933a634c09c913a204308510660bc0e88736c17e628a907a074bd0cb504d39ab176694c59832c246c3e8af08d0f21cc308510960bc3d82906784305204cc4933062cf94118a31c308c12fc3b8750ce065b1e518590aa1442183f07a0ec0e80d1cec184504631e1d41381b0deb1e6245c8051863cc4f82d1821dcc503a6d81b63c8432a56756c55833ca917a124178051c21b60b403a82422b08204b510a1f4338630c214417b32634bf9175d53905a97e1a4208111222344487d0b6154b38f10db55c5cc2a8ad0b60bc3c9611e226c4487d0d218c2083100aba9b335a634bf8ab0ce1855f)))
(br 160
(k 8 47 0x1762bc5186910202e4a50fa0f4429b62ec639f304a0856739609cd59a530a46c5589f1360a3214c285507a08c0f807002b0a0f34e5ac788b51662b4498770820a562567112daa1d41e824ff9c537e1a42c83704a014e69cb35668cc696f2362ac5389f0fa10cc28770821cc1d96133c9b93315e1d4a944a82cce9770a2124178b793902a2f41682b04e08c0580900a0345a4d29a30a60cc0698b31261cb596326e12c168250160142b4b091e46c6496a0840399d0ce4cc148af03390e11c568130ee2ac348190820fc1d82d2360340580714e014cf37e28cc18f303b8110125199617414e4a91f19e32c3184907a0a41382304201c0096731c17c1080502faa61841e82300e294379ab04e004a90c30aa13c148070025191b36ce1)
(br 181
(k 0 0 0x0)
(br 156
(k 8 44 0x36c31845046054078090b654b323043a84f0960a40c8f10fa18460ca987326d15a0937a2e417ab6254fc9b50921e42884104a95356c1451f754c68174c88b915a12444885306ad99d1e21f434879366104d7997326634c397712a184c796322e1fd5f15629c22c3a8670aa1242380910eb085a8796b49b82d44288310209c108070fa1542483305a08c09b320d41782901e00418ae682303a005532f6034dc83d37a36c6586308e1041887933a1a433861384be8b303110582f0460740697a29c0299e0618192d41e97722e19c5282110a20c3f87d0c61842e823022034e1664c18b90f60fc20c67c2884908608c0b81501a4b82d0561523c8a73f26d8348790ba144f32c22360c43d8a72c24dc998970fa1042884f0560a40589b1e22cc578496b42a40c80b0a213c208ad1661241780339d47)
(k 9 40 0x61aa65ccbf8c110a18c5f95b2f245c798874dccb97d2ce20c8f91b1b633c598af1462f233618c20ab62b40d4b882f0461462b4648b90e61141d89f32a0fc1e82303a19f13c60841076014cd1aa1dccf3065e41460bc1181d67cb88d510a1ac2c83d0aa0fc1c81f0321f4668791565cc8d86307658cdb26629cc50c523e5dc9991b1922cc4f8970822b4578fe19a9b8ad83d84f09a1241dace104c19172f255c1a81702a29c4186112e224438ab0fe10cf305e55b5ece702104a8890c216c0f81b02e055993d6094e69bd34a58c4d9530ce1040083d0520845398606a1845985502e004108ad15e1bc33823366104bb8c90c60fc0e97a83c3e80299e1360a4009e670a8e32d9734256c2f82933a254c79792d224c378630920bc128e112e3543b8710861a413ebd98f32a5e4b995b12e24c4596354c6a55f1966ccd29812ce47c8d8f31b633c5786d99112a0db26c1a82702656d5f32a54c798af0f61bc2482f0518b908e5a43e8770b21142083f046074048ab14e6786184f05a09c029b61a4c5029385471770de33c658a707a08d855845d8a5)))))))))))
(br 154
(br 123
(br 152
(k 5 25 0x5a937072644c59852fa5e4558610d211c1a94d16e2bc9d8b10ea36c4b88b0ce18caa873)
(br 155
(k 9 46 0x9b11a224318310f6c585b0ae07c2180531a13cc498730a6043585306a0bc4a855a9a85c5a87b06f08b2fcf19d932e3045584d0b603c479a33261ec8d01181122c6119203456a1308a04c3b832b56b783b99f32e63cc39853523042387f0fa13c7989f0f66ac5886315ebf867d794ecdd9b50eb95518e1eca686f574d58172fe6a4f29c33726dcd99b132e644c298316a2c45289109abd82b4c91125645a9a90baba84584f06a0cc0faa608f5bcba8932be03c6487b08e1dc338550260340ac5a85b08e09c378ad14a154269752de244a68b10f61440baf63cced87d0cd936638d33fe54d57354cc8b314617b0c610cae9367f4ee9d336e2a4d582f35269ccb9951e6154d883f0660b4008b312e24c3a8a11461cc648ad16a03b936b78851922043a82d026004598a907e0bc068a714625c4987f0e618c3085306a0cc2aaaa10e1cc2b851032a9809c1dc519864d8b31a67fce99531e61cc1982f55c07712eaf9869d9c25c40fe6a8630ae1aa5d9ad3362bc388510fa2a41766a91e74ccb88305a136638873562cc354d98a912220c3786d0ae4a849841274798a536e6546484516a0fc068a71461ccf1)
(br 76
(k 0 0 0x0)
(br 182
(br 106
(k 9 49 0x13664ca68cf16a2443184d0665bd553d271cde9bb36a6a4cd9892f63cc5788f0960ccafe535333f66acc398517a1e4c09c52f623cff9751c21545887b15a64cc89772ca3c4698cf0eeb59d517668c63ca68f30a21041882903600c5f9991e2384268c706e2c44482d0425944287d0c615c1282d55506fc4882d66c3b8610860cc3593e0d4499ae84cbb8d310a0bc24c068012b4493aa5bc01927c9b64c0d66640b81302202c678c708a0c43b8730ce1941180171c7329a114ae9872ea0c43b9551e200c638690b207c0489d10a0043e8630a20bc3d86706e65c4d9936ecd084b10613c2396f2fe754af8be0fc0de478730ae1241f82703a06c0b826d9b5543e86722d009df39e046c061141881902e044058032fecea174227acf39db2ea1dca68c137e68c1b9972b2384158b50e21a432851046034009551e62c43e8c75ec2c45e879026034009b6ab9a70ad0bf95a9996f11e594aa85117f2be12c239970b61055718221553)
(k 9 40 0x29c4d8872ee23c4185708a2fcaa9711161e423859801384f09df3aa734c997d2ee5c4b28a710628c4897b2d4e788b2aa1055715501a2cd6f34e2ca2244f85509e0ac1282117e2dc578a311e0cc458b30ea0b448a7257417e25c2c855082a68b51061f42880d2aa69ccc9770bf11e22c2c82d0ea9c8631928743b9ad2ba1149d32a6245d80b5572a623c5d8a912619c3186108e0d4649cf35a69cce98315e1a49c8bf14620c2898218209b05a2caceaae60cbd12e574d399127273cd68bb15e20c2e8570a246885002d5702d59b17e1ac2983f05e02d57704319791520b4d59852f65d4648ab2f42784116b54c429ad3122ec5b87914e698166469362c40c8a907e0bc1681303f85f08a0bc28819086ab89134223c0996a6544e9ad16e2bc418790c61742b8a73c411a6b8e10a66b4c98c918e2244984307e0cc1782d01a0040c42e8c71122143285f0860f41b8155acd59a737662cc29832f22fc5d8b715e2ac4b88f02622cf303d630c0d8031ac09aae4e4518570866ba0335a64c4197b1c231c5b8af1562143b84103397a624e29bd366684ca97f2aa4e45f8d3046384638b111e214418332cc3c99e136244168d736c39806123d570fa2dcc586b15620c2dea999e614c18032be1069c8af12e1530ea19c1d83503a044039921bc3485f0ba9995d112709f93125c4638c117e2ec4f88d0f2154ad))
(k 8 53 0x19e31c6481700a608750be1341681335c177624bf064cc180d0e6004ae91a33c648c708a03c3b84303e05c6d9792ee20c3d83f0c60cc11ade5ed5f2d67a4de8704c71262143986f0c611c0a8d3066c3489511e144178230261849d1222d50b8cf08a5753b1168440b8111bf534da8d318e10cbf3caab9ab0608922fc3195929a33c478330d219c1b83502a2bc5d9ae6dca98ce84d04e5f8c90e603434851046064a68af1561f42d81702212c008290921140d8132fe85d088533d6794d58792f264c378632b254c3d8435ac638b712e20d33354548a71020b70022d45283f05e6a81aa0e4198c905a0640981101a0055f2d56f0d555cea9951522043a97d1b61842a835384b8939)))))
(br 121
(br 106
(k 9 58 0xd30aa0a411ab6604ab8e118a2641ac5d89d1321943184b11e15c2983531615608c328ad99b26639c3386f2742280b19e08c008cb0e213c1981700a31c2383904207c0cada1941e837022ab97540a574188a52f26944c9650a65f8551b62f8f11723041762b44c86f0a60dc13ab6249b311669c5a8ae9330fa9d9ad3262cc56cd39853022ac4c89507a35c59ab207906a02427407a1e557266e39cf2ca31c0f84b3c286d089c52e65741857935a5f8be814d99af35623c148db09564c598930a609c4582d655c0b8112fd9f2ba794d986708e644c28b30526b4d59930b610cb28e10fa1ed3b1335655515d1591322342e84906e27caa88b0aa08434c2582702e04d571566ac8bb3e86c3c460837042c59c735e69c9d9b33626145a80824d97e88d0fa1542682d029f33ca74c3398101e6ac7087d0f61bc2d8ad98e79ce79b31ce6bcd18f11822e45988f11683cef99730e2ac2a85308e10c1382332608b805595bd37)
(br 51
(k 0 0 0x0)
(br 98
(k 9 55 0x36df9ae15cbc84712613c13843336624bd9711922143c8730a60ec159172fe5ac5d8350af34d8314a33d0d9e336e6ac3f86316d3422643f84502e045910a25bc658a90462de6c4d49a7346684658a91a62e44884706a1520542784302ec39972e2294db16b0b6be823aea794568698430460c7574db2d619564427d8319137e6e4db9a132e384698a507a2840bb3e84cb796b152ad8b503845b0ea1a43283d06a0c411ababa85188b5cc598ad8db2ca5fc7096f05e5acbd95d22e31c0b8a911614c2284307e0f4698cb1822d43e8230ea5d459871022b68ad0336468950325943f86f0860f41b82b022208a91220c4d70ae284ba8b50f21a4b6a053e675ce09a31662b4538851a65faae09d0ea1cc38aaa1442583906a06c0b8112ae2cd5935a2dc17e4e4578a11221f43b8750b214c1a82f04604c0882aa5f8272742d9752722e43a84b0860c417813022ab8952b26cc649ad34e384638b735cc98bb1962b5330ab9b63c44287b1663245d8330d209f0860f40d8a702a18c2f85b06611c1780336c5f8bb16622c3daba4cc5b8b515a2353b0312c8b36b69830ccaba22c3999130e2143c8635fcbd9a916d3065c43581d5d4b999316662c4783305b4bf16622c3e8770ea1345c84905a09c10aaeb59e93766dcbe9b135a6acd39852f22ec5b8af15a2953115605faaa26c488850221ec3b85b0a211cd306a0a4ba88b0fa1d43886f09209cac8ad1464ec5281a4b366c7899730a5c4988b916e27d37)
(k 9 64 0x9f01e0340483585f4678851060dc0c801554ab93115e25c3084106a06c598c9152244448052ba10e1cc1386f0a20dc1882503e9d9b534a1a4638bb0c611c5b9825f9ab1561f43d8591c264c3b8087774448790ee1cc378090d61a42f85d076004a355d9119623c45821c698cb18e15c029895b45f8a11121e405e54d0d63043c8350fa1141c8233243697d1121bc2e81d1c27b4cb85f16a0345cab61a4459ce32cc49712d634c6387313e5693135a2dc5581ecc899d32e5c4c39853063045c87308a0345a99231c5b8230fa15c298371662ac458890ee0744f8970a216c3783104a15a708594dc5d88f27269cd29932caba98b16684d06a053da78cee9db0b66ec4899131210cc39170ba2d4398630660b40695a2aead9e732e5ecb58b91161dc328aba6269cd29993264cc5d8af13223c9d9652722843e8570a6144188252aa27c348591ae4a84d88d35a2ccc28732de2bc558a70f21845497b0d20d41126b8af03a2443e9391666ccd787935a6acce98114e5ec5b8ab26e5bcae94d152214348610820d5833261dc318abb2232c988bb11e22c2c93a05196b2ca45c538571421142183f07a0e40893701201c02aaeba87112a074d69ab34e694c9885316614578132764cc658c71762dc5589912223c459e2294ac8db))))
(br 120
(br 152
(k 6 35 0x5d04999e5e8051ceba9c136a2343c86d08a126ba94634c6085116a294488850fa1b4228390460740a98aab9bd32662c4593b3d22ac4c9533f271cd698513a60cd297d)
(br 155
(k 8 39 0x11a29a23c0c80334cb798101a2c44388509a0755936a6a4c8869aae29cbd3626542884516a66ccb97f2e64ec5189f13a20c3e84687255906201455cbd8c116e1b43182f01a698a90722ba5197a30cd885108a2ae5a98518e648a51121c43781dca98910ca644b9aae5fc5b86105e62cbb89d1862ec5788d11614c1c81ac9b1810ba13c008d315e5dc478830c20b43b82303e04c068c703e80b002628c112620c4786508e0bcbb276ae9b72b6ac9ab30a45c5a8136588618775644c82f5fcc295f2b631c4186309e0041365888f15e294468830e21842f85d0b61641f83905e0b415b826acbb8b55bcd5)
(br 182
(br 172
(k 9 43 0x4386f0621b41d82301600c6b2fe5dcb591718e2dc4982d0321f41480914e2ac0082ac3e86d0660b41481b016358a709a064098b162c599e130a60cb893315e0d30420340088d0c61cc0886d0521755713657c5d8473ce6ccd39a330a60cb796b032304228b31622ac998ce96f176194168c12ea248b735a22c22c35c4b88b07e1a41c8090e2ba93311a30449aa62bcc5069ab64cc618c116e1a45888b10613c1c83505a04c4780119e55c599710ba7385dd9f2ae10cbd9730e65ac658770a2324a68b314e104579ed3b66cc109ad34664cc69830ce18c2a8852de57c558b110e20c4087d0c21140e93a03ab58670660bc658c304a0142685d0b20d41882d03a0240089117a2498d0ca184068d743e11ce29b92ea23c4e85f44a7f4278bf8330021cc1698b06e634738670620746b9d512620c3085554c5d81b42a84b0860e41a83305e0b41482504207c0c813022ce8b315620c3286109e1242280d2ae0054d30608d30c1982d19631c588730ce18c308571ae1142182903205c098110160053330a2bcd5)
(k 9 39 0xb98cf14625c4087311a5895d3725943889c89caea594548891ac5d8af1021f41180f2f622c4d8851061fc3d8790d2194c897515214c4e8291aa5bd0d962ad9b52fa5c4b59170c22cc37e2e856d9f05e0940d81902e054078010b2ab60bccf3be45c5997b18e29d913f26d4c98e7112060b3e248a90521f4378650a60c4c535cc491710a2cc53869057c1782b052094048c102a01dd5124d32fe27414ce7436855049c52a632cba9625743386102cc2181d0231682f33c2cc179a65e82cc0c9ae32cbb96f22e1942e8c518226c348010c7126004348210fe1dc3386308e0d40d88319286d0a9533f679cbd8b310a1cc378433222489d355573060d50675bc35d5738a28cb136a2bc4693945285439a1140a6e4429a12a6204678c314e16c2c83902a1aa2ec2b8d71121cc2283d5d4ca8710c217c16a9a0fc1365989b10606591312574a986508629c5487d0e21842f85b0ae1141f83905a1741ae5a8c11660d44786314625c1185d152224348650626542c85708e1141caea1dd573f26145d8b71562eaa689d36a1ccc19ad15e1e487))
(k 9 50 0x3da0c44e59f2d65e9e32e245c4987326635c2883b06a064032c78e71ae194508c3152234428830fe1dc3985317b3622a44283b0420354d0ae1440f842992589953121142f46484560c05d2c4bb97122e324548412ae5eaea0b61f4488750d21942f84b0820e41481100e3c95d0e219d01a699ab15e07c5d55d3f278ce09a532e654c497f2e64ec9989f0fa1dc258d70f21cc548830e21b42b85108a45c9513a22402488910a1f43c85306212c2282f04a08c0c81301e03400b3ea6962065a9ab7ab21c454c008890e61c42b85108a0e40f8775d430817aabaeaae93b3540ba8c518222c3182d2f4a131e624498412ca4ec3f8790e615c2883b03e064ba9b918e2843f8153fa6299530e45cbd8e71061943083305e5344c867122204319e32725955733cd282f53932c4e9e733660cbb89b12e2543d8770ea1c43480a1565390920c406b3a5c4648c71762bc548950ea1c41b8172ea1a4329ae0679832e25948b88b08207c608bb15e1a41c8293143c8670a20b5755749988928c18aab9394127c4a980d192264418650c21541f82f03e94218c5789907e0c40c8112f4f39a533660cbb93312e1ec4e895112214348671362043a94a3162845287507227402db9a51aea1144688b1061fc368135f44888907e254b5))))
(br 76
(k 0 0 0x0)
(br 112
(br 155
(k 9 63 0x39a1e4398690c61742c85708a1041a81d03231cd59ef3be74cdb8371062bce69cb15202ce487d0e210cb12b661c3989110a1041f9a14427a4e79b114a1e42c8570a20b413630c2ab4a2bc0086315a214368690ce1641c83505e074029aa6544095d5bcee9d50c20ab2f50da15412174fe9e93ba2dcdd8a512e20c3e8790e61bc538670ae14c28845046439bd07d28caaa9a6e4da99932e64cbb91718a1d4c88af9bd0aa0cc1685786f0be1742c84f0382c8b3ece9ef3ca6e43184f3c277ccb9cf39668c3e97706a21c428810e2194178250065e430ab634cc191716e1cc3385503142781700a2dc1c83303a034018af7048b87510a1f42680b002cf99530e5dcb98a50e615416b1629c28ade17f0eeb795f0a2ba9dd30aac8bd85709a075532762d415b5bd750a684d56c3255d2fa78cf09d516a65cc0b3e86d049e736664c319c704f564da95530654c30c528970c617427afe76caf8671832eabd8ae85d09e0bc588ad4ed57)
(br 170
(k 9 55 0x2f27d4e59ef3c6774eb9d136a6b4cb8a705e6c40386b12e1641c80516632c5299330a2dc2d83b11e22c6188515654c9d87d19e17905e05c0aafe519c736e5ecda9af35a6143283d04607408b3629509a0d402784ed99732662c9d8730d61142182716e1dc35a0bc0095f275069db39a6d4c88c90ee1d42f8590720dc1981902e0440298633c55831036272a99b635a15d0fa4eb3a834a98c907205f06e06c0b815664854524cc5981115e24c348ceb22814ee9b514a1d42c831254b58639aa34ca68e71060a105a6143193b11e1ccbd8b314e074009332d654c6a8cf1921d402851022628ce96d42a835029ef39a62cbc8a50ca1642283902201416e0bc0a81302203455b3e62cb99772d633c428670c61641c81d06a0cc1680119613a15c1a83304e044148d639c028611666a8d30eab7ab22a4438810aa1ad2ee9c8d51561541897d2f229cb796b27624c3c8d3192294428750ca1642482904e08c1081100e004b5)
(br 173
(k 9 53 0x15d0ae1443d96d08607432a294be88f1121145095e15c3c8568aeaf2774348231622a4f49cf2d66f4d2819022684f195914a1e4398451aa1942b8515fcd18cf36ea688731e5dcdc99730a57c704bd96b2ba2441f8790ae1445b434849082054ca83b03e064648c70b20fc1c8951222242b8510f26843082d01a01c1363c8bd01a14422ab2a682096d2d601c528cf0c631c168950f215c2884506605d912fa14d2ea50a1501a694be86905a6d9970d50660c40b8113156f16f12a5a85e53319e2d4548a511e9d9170ad0c20cc178250062f43985fc4797a1a42b85108a08c3288b96f266224308d51a631c5e81d12e08c4586500eb6aea0664496fc458b55b4b12ba33a0836ed750ea0fd7d38e3ce2f4e49b73465ec448650b20dc698610aa324418870860f41181d17f0c21642a83703e06c0bade33c5483336c0de21cdb2f62a4488890f21c4398650ae144168231aaa693b02792e0940880b16a0ac1381900a1858355c3144a8910fa1dc398330e215c2280510e2a61fc9987b07a2a46d43a7f4ec9b934662cbb8cb12a1f43285904a0846981d02a2fe1940e8071a60bcbd9b95d4bd1756f4fc95719e2bc3b8730e215c2282d9830461b610c6783504601cba98a63d5d32a2140bfab2084bd674ae94d10a2043e93a509d13620242a4408870fa124238072b25eda506f4652f4a508207c0682c45287d284f09d134657c9d84d03a274c189139271ce09b134e65c4185d19e34cab96d07e0ec0c8950c21041c81f01a024ad0c78cb0fa33caf8a512a22c3281d6e4268430022c4248092ba3c85100d76fcd48870a6b69a52765fd9f2f654c698794123144a82310a58857dcd36e654628793d654cbf97b5d5129f93c6704d08a52d539)
(k 9 48 0xde5bc3985f116998cf126244448790ae6d42884501a33c618870462cc998830e60441996f2be19c3084308ac88519b685d08a053ca78cd19950d20fc1281d1a62243281481a42484307a0b412823036cd8c33150b8890fa1dc3a865274388a90db534ff98d1020b3006518bd10e20c2282332a075750b108b28cad55c08336cd198b16e0e406afa1ac579cd34e5e4698ab1260792c55f3e26b4cb98d30a5dc598812ea14422a722be0dc138cf05236c3a8730ca0949c9e939a24c558710d65ecba96f3160cc088af26669cc197916e0b4704518af16e10c2e99316222c4483932260c558230d64e4d089111e5e9ad30aac808b1e4328610be1642083f0721cc1681d02203405b22ab9aa0a32feba9c73265dcaf8830ee1cc678c71221341f96a03f8f632c568d31120ac598a91222143e84d2b21142081d02a00c319624cc678393725ecd59a7316654c288110e5e45b97f2eeb5833c0e8ad3255d09715a324548690c217c2d8590ae14c1f83905a0440783d02d44199e1eca343664cfa9ab30a2dcbb8d507e57c5883397705a09c068055bc35d335d42ae1f43c8570a20a40c81101a01c028653254d36a03c9aa15c2883b5bcc5a093fa774ea9b52d62ea34ccf3b6654c289310eac86b85308e0146295d41e13420a093d279cf19e13826d4cb9953162442289d36d53))))
(br 106
(br 155
(k 8 54 0xc486506613c1b83104a0a40b81301a1a400ade176baa1b4127a4f19df3ba76cbd9a93aa71ce29bd3766dccb8b513e2342e8b90be1641a81761341982103e06c0c82902e458590ae104178150260345b89f0ca17c1d81101ea697e854bc9931826cc04502245adeaa9b52ee2bc2280f2fe8a5079f33da77ce79bd0aa6cc5d87b09e10c0f99b026cfa0d43685509a0940e5dc378670c602cf09f73b60ecba9d73aa734dd9e536a6144f87705e0342fab269c4995327617e18b1661b42e837052034bf18222c3e87b0ee16c2484704224c8d326784c08550ac93b2ee05c2d85708e0dc0980116620c2481f0f61143bb3a604178932b6214ab9171722b4368690ca1842e8550660c41482100a3c824d592ae64c8b9926bcd595305f9928850d9f1392684c482303a004608b30de154108b92ae2f43485d05eba8ab8035555d)
(k 9 58 0x8b14d08b2ea03c6480d5bd0485b0165ec4981842580711a05c0885b0b20a54d2f61ec378670c60bc1180b4cd5b38a664bb8c1172174b28b7056d6f5345b8930e617459ab26d4d9997326644c698116a0bf0de0f42d849274198950fa1c41b8c101a0045c86516a1a418833a6459f29a25c4987b0ce1040980b12c2f9df2f65742793322e1bc468730c60bc068116e089633c4682f6cc8f0ad89217cd717b1160341982f2cc5953b55c5bd049c53326243d97f2ee36c608b90ba574b28bd34a784da9b335e6b4cb993322634c08b716a2cc3984f5e42c4308570aa11c1d8350560a41181117e12ac78b70ee1cc724c09170c20f4058052ea0a4ae87b1b60bc0a80d16e2543b83101eb798d2fe04e2ccbdaae5dcb2ae61bb26c1780d13307203d5b39e2e43082d022d6f13e25c1cada5746484907a6a4c68613160ecc38530be6c42d84f06e6d89554cd8b5ab9a2b44e8750aa0f3e677cec9b930a5e42683302e3245a95b38a1044d81902612c178db0225fa093d6774ed8453565fcbb80f2a635c4f93b19e25c4987d0ee1241481793b574b287b023d9f3825bc6b8b30c61bc178172fc4987d0f60dc1482755c1a501e5f8b71664e8af0760a44b8930ee14c08b2264c6985b04cd973ca34c3b81301eb78cf2a664cc296501a4ec6b89f12e24c2f83b56555))
(br 94
(br 153
(k 6 27 0x15e62c0c8b31522340299131a5c4068b916e6bc5a8810760dc1a81d0bb01e6b9570de2fc2721742983756cbd9824ec6188b)
(br 155
(k 7 31 0x5d40680b00ed58c93c271cda89f3526940299d2e62744888d1067042d8591972e62c40e80d2fe28c4487d13eac856cb78b310e084548a712aa683d00e2041883505a08c0e80d16e5f8c117217e9d827cc954c2bcc316a1660bc3581b0920fcbd83d0226bc1b8b503a34c608c313aab86f)
(k 9 46 0x36c178135bcd58a31728b5109e336a2844b8950ce0ccc585f0166ecc780d3ee76ce989f1ae33cea97708d1822d4408ad1622a57b3ba75cc39390e5b460ac0b813022c7f0fadf8c10822cc0f81705e76cda80f31e5c45189f11217c2984f08e0b50360640e8fe22c4084103e05d97026cda273d664cc38c30ad0be13c1b82505e04c698c11162186d88106e17c248330265386b016c1c82903e074038031fcd71a630c598a30820d40b8050025bc539b71821f42782f05a04c068648bf0d6034c989b1221642085f8ba534ed8b136d310609b635d059d73a6034c99872e22d4598ad11a2042f8435ccbb8cf1911822041f8b51520c43e87504a04ca982f0f61a41e85f83302e16c2782f1a604cdb2b217d7b55cd28bb15e0a35744888d0b210c34a1842d801352ae9db67ce98b100097567db119f22e0b40586085b1460e41680b30c34c4888507a5d4418810f61d42f85b09e0343042080d29a2342180512217c27b3e479db08d1f43182f2ee2a40de1d4298b90da1a4338650c60d42c85f05eae8e98cf1160cc0e8c31621b40594d2ba25c3f86900eba94218723c5f9750b60bc318cf35234c0798f2fe5ccd755c2f6ba96f1aea98ba9910a111a13c0c80d37266cb2a0d3e2764c888b67c1bdc70baa9a0bcd888532230454b7a68c535571650ea1ac338475b4ea85b10e33e2bc139572ca574339531822e42f80d1530720b40e80735c2db1e1861ec5785b5dc15e588db34d3913933e89d12a0b40a76ce99a71a62ec5789510a1ec378370d610c0694d06d0b610c4281911e1f42984d15e21c4186317cea841316324bd9792e245d5956cde8750de1ac318370065753144a7c4249df3b2694d38a10d2024bea1b3f6784ed9c73622cc1189d12a244df855d310c617c1181d59432eabb027e4bc9ab30a1ecbf8bb15e33e644bb8af1521ec2d87d0ca9c97b2b22dd3b)))
(k 9 50 0xe25f8a90ee1842d84907e16a0bc2a855c871621842883f00e2fc4f8390c60ad5b3165c4b29170624c57534a5dcaa93316e2cc578971572aa45c1e8a107e0dc4b8392a6054579ae17e1842d847234da89d9336b49b80da2043082901a1d55705883905a0459f5345b85f19f18206c08aba855049531660fc548a70f619c3185b05e16d07eab85f6445a87d2b50d8730620942b815e0456d2ba30c5484507a0d4118bf14265cb88d307e0c42f83704abd8b916e25c4985302e0872b42a45986307a05c0a85f0162fc4b88100e1cc3386108e0dc1280355c3b8570a60c49b16f2fe33c0c87d0462c41389b1a62e44080d2ee5c4608b512617c2295d2ae0facea0937a65c6b85133215c2983104aad9655d46445f8a10be5750d8730da15c1f83104a469a5176554c902287d0be34c3a83d15220c398510ae0dc1281d2de79cf19c73826d49d8c30a60d4468bf157644cc8bb062649a53424cc4888f1ae554578a10c24a830cad1acbc9ff08a7f4f69d136665cc99771822e40687d07a1dc1f8b71021ec2d953276254aea1b37a694cc9551ae2ec5488d0ae1441299222c448730e21bc9d2b236c34859))))))))
(br 156
(k 0 0 0x0)
(br 166
(br 102
(br 121
(br 153
(k 8 44 0x70aaa6dcab9370fe1542aeaa8a51db5ec059af342634c19812c21d4b78adb2a0ae0c41582103eba9b716ec49ef38a0442de20c0780b18e28c4287f0a20ccaf17e60c3a8030b6154138bb66cfa9590045a523c368c768c67cad96b0ba12c248470065640c81145c5893113e2ea254da98d3065a41f9312d65847b8c70960bc578790be10c128b728e6b81a22143cb4a2bc198ad0ea1b43485d0820dc1482714208c1080700207517601c0091a1ec65aaab79a12ea844f59dd3b675cea9bb36a6ac7b8a305651c588d726227dad0a53c40a38f2578095557b2b62ed10a033ea2949b3e616cf79ed3866acd489f2d655c568f118e2c44586b0aa10c6b83305e07c098030648391b56d3a66dc9b82d1c232cd5)
(k 9 44 0x1661742b85117e0ad09604c43851072004d35a4ab0a613cf78c18370062dc9b03f9a6c69ed0622aa5d41b83305e0b4c48da0be20cc704e8b715a1e42e81301a71405b167ccc7987106e585b19d08606cb98b314a1f42383b06e31cbb336b780dc179c2bf9dd3b619e0ac23c6d81702a2de5b9e31922c4579dd2ea6ecdb98105633d7b3b675cb09371ae0b30660b56f19e2bc3182b3b65ec7f1461a30fe15cab026caf16e60c238390660b40c8110023555537a6e4db9a11e258cac85d04e34c2841382503205c0981159cc0af67bc6b8cf0c48ae21c138850f61e42e85b0720b40d811002354db38a16702e034359aa58cb08a31422043185d0861041a81310e35c6784d9b66dc9b822c06807002468ad162604b19592dceb8678ad0c600c378452ce4dcd36b4bead212a59cc097d1e22b419937575470162cfade6994719e1f43197f2f65b4b38db15258d5b28e20c358310be16c9b2ea7bcae9db3a66dcd099f2e645c6886906a0bc0980d0e618c678c706658c298d705a1a367cc785d34212c3a8730de11c1897f10a5ecb696322e1f46b8cf16219c3197556cc688b2d236cc396755cb596519627c2340a81301a12c5fc2884f07e0ec1c9b60bc02835d5516223c4688b08a104b298b3065f43085f5b4235a50f238210c1f8393060bc0980d00abd86496e2ec4284086d0ca0e41a9e22b461c5b8d70e61bc2882f056054b286d17e55ce29a308632cd326e2bc2c6d2aba2ad31))
(br 123
(br 153
(k 8 46 0x26d9f0d20b4458850ea12c0e831006604ba8c90c21542083305e09c56afe7b4f19cb35269cc598930e2c4528630a615e316bda073ea78cef9dd3b670cd98550f613c1d9c231c2d21ec2784706202c638a50fa1541982d02600c56af602faf6578c70760d41582703e044e13962c4e09c33525644585d4dc5542b83114a06d6b1373ea7cced9c337218cd99a934e5f4a38810ea17456b6e7bcab88704d96d08a76cec9d33966340683514a0bcb98613520443a98930e1f4168e11922c4188550266a8b336e69ca385d0b60cd8f2a634426c428650a6104028bd02600c5297328e3243480d16629c438810c61741681b3c46b931)
(k 9 61 0x9b23cb30d283903605c0a81166c3f9a68b509a0d3d275cc195f10618c2f8cf1922dc3586706a0cc1380d06b1521e43682900e0045282f31216c288390660b4048ab8395557b0e604c5641f83903e034398ad2ac34c2a9a68a512a2141a6acaf8434027f4fc9f305a17c2a9db39e72ce483338e6bcd49833021040f89d13e1cc4d95a5cd029ed3ae74ce89b12b2584ab8a50a20c40980d2aa6a9b902d245b6a1b40c81500e2343c85d0b211c1283d0ae1442183706204c068d114a125670e619c318333a60b40f9573c4f78528650be1ec3a86f0da18c2e8510860f40c89b06a9895317e29ce08254aa9310161e43185d0ae06d4719231c548690ce14cd723e0bd82b01a0147963c3f8730be09c0d853ade59cce8ab0b7936a396113e07f1161cc328610ba0640880516235c9b5a43620bc1682500a124698870761bca99a133e59ca38cf4c4398d755c26c539531c233c42aba1626898736c15c0086502254c648530462c42883d03a04e638870aa0cc1680d14e5cc378af036825046084038010223595530c2ec62c3e260d692ba55d7b0b67ccf693611c2a81f15a1840981e420af615c2783f05e07c0998b1fcff9530bd15a75cab83103a6c4ac81f30654c2884501a2acd30ad0aa14c2283d0622bc690bd2c41543e8530a20c41180d0122ec0f9926240b78de6187d07213c0f88f10a15c9b0610222c44282d0d21442583d06207c0e80734c2a83301a5cce1354224278390660b40f80d0a512a1cc2d83317a3da0d2e630c5681519219c588550a2124138210221fcb31591623245e8850d21842283f06a0cc1782d026034698a73da51cb995314a21c398513c42aa708852c22fc588870e60a41281f02a2ecd12629b96b))
(br 95
(k 0 0 0x0)
(br 109
(k 6 30 0xb684f09209c04803042284589590a92f4aa9e91920da4a86109208c4d84f0760a4138210320048f17b554f697f2e63245485b03a0ca3381f2c228c0398633c3e839)
(br 107
(k 5 16 0x1332fa14cb588705a34c688cb18e2ec3385d1424c4af965)
(br 152
(k 5 16 0x3289f0a20a43083d05a004ae8310d331e184c68c73125746582d594529372662743e875)
(br 178
(k 0 0 0x0)
(br 155
(k 9 53 0x2b40de0dc0895710e4a8332b668cbe96103a3244095f0ce54c5886d0961241582904e0941182100e0046a8b49751dd07e0c4088da28cbe8b1092478170bd04201c008d52bce101b45eb3a6aa030ba024195c13da54ca388708a06911e0f4f79ed3ce6acd39a925513a2142a2c45486d05a0a41080700202926c26c8f0a607cad8690ae154288330620b40e80d354ab84a81d00e004248ad1525085d0a9b16ba9c25f4d314a20c3e826c7086f04a1a43083506604c069aa844d597d1622045282f05a11e26c028891061f43c84f0920cc1682904e08403801284ba85d31c5ec698a314221c418810b21f4398130234358350560840980b5ecd38576b4e98a31926fc419a92fa55ca38272ea5642a84733607cc588708730c2f657afe708850ea5984a83c44d89d0ea0ec1698e51c588a511615c0f80d354398850ba05e2bc5485d07a01c3a81f03a06c6181534cb7029c3b2ac43857092024549590620ac009572a615410806a09c1081d0360b4088072841eca702ebd80142a7cca98d50920a4c304ab5a6c4109831461244e8292cc1aa0fc158170220057b2c21242382904207c058b215e5b9d714a20c3e804d8311e0bc418170fe14c2495f08e0a405801029883254a995f0ba1241882904e08c10807002d6a0503e5d42ac1782d03e04c06b3e136ad95931d5502f4d526ce59d338a6e4db9af3366c4d597f2e62dc4e8830f61141a83305a04c569890d20bc068a714629450887102174bb02b8af0920a41097f0ba13c1e82d03e05c51809002b496100e57c1395313a1641c8332b20c4299332ae854ebaaa2dcd48ad10a2f4599c21d4ec9b931a5cc8b88b0da08d23ca51061f41127097307245c5687504e084c71762c4d1)
(k 9 48 0x19660cad8650662b4318295b42f49b40a2942883d01a6a8b741a7a4ec9d338a6dcca98d2fa29c518a110e2042e82d1732b62942989b11a22c3686b0ca18c2584707655c2282704a01c312bd8b115a234458850da1040b99f08e07c439532ea0be021c5f30c408111061f436863086104198210263db362b44286b0ba62c1c8170a90f665b5ab79fd3b675cea8c90cb16620c6889511a124198688ad192619d731a2dc3196118f1aa12c2484107202c1985b986aaa153ea2aa29c4386d10a14c1c8cb35269cc08a901212a215029fd3c676cea9d71466a44386d0c614d613ba2b464b5a579a3065ade1aa254368490560a413b5a2c2a98d1aae5f4648a510e1cc579fd2d618ced9d52f6234198fe7081b41c83705a0a41380f01601c00ad231e67c3188306228cae89d2b21f42d8590f59a62fa004e10b23442b85107e2946b3de7b4c185d16e0d31422942c8475ecb18b1152274458871062043e8630ba0fc0f85f14605d1b2beb39cb38e55c4d8330cf10e59c2497d2be2c4419590fa1e43683d0ba0e41682904e084038050023555b06189b07a2b4428630c210c1f83303a1b49516220c3e83905201c008d50ce2ac538a56a49989f0f60830b20e43e8cf3ba654c195f0f2194308431126aa0538a6e4ad95910e18c2f85d0ae0f41980d14e13a22c2f4548ca20c3e85d0a20e4649c217a2a9a91a228c794b334289d0f9f53de79cee9db392224148210f21b43085f09610c1a81f03a034f135e6a4cf9730ca564ce95f2b647c3185d066064384ca80d1a26993313a4297d0eab6822d673061f43c8670026ac2e83105a014999a558410209c1e8a92ae05c998c90960aced82503a06c008af2da57cb3af68a4038d53de7b4e996110e56c8f81f35e2f67b4e595f07e6bcbe95b1520cc1895734c136bd96e75c528831692ae1745b8471aa3244284f0720cc1681f2b66787d55547)))))))))
(br 153
(k 9 51 0x25c2784d0462f93ab68af0ce1942783904a01c098750aa11c1b81713e24c478790c20fc198fe66ca388b0f60c43e9593ce75c2d83d14a254ec9b70222ece99872f24dc22c3c81a59f1642da013f679cf09d736a634b494713e2b4468890fa09415b5ec3f12e35c528931161eca386b254de9570791b49b057ade638688ad0ca1444a84311e1f4078750b6154188bb02f8d72fc648970fa16c2582f0262f43d98103f97e2cc2782f0f63444b80f2bcc19410c95d4ed8750aa0442f4428730ca15c2a831022588469550b61540889f1261ec0980f0be5dada7ccec9d302e738c303284d0820cc1482501e0342343c87109a0642283505206c0b81100232a0d41982301a00430adeac8ad02ab68c71121ccc19d93a269c4c87507a75c9ba053d274cd898d14a624db8133c43c432c4d8550860bc008ad162cf8932d65fc8b8a51862fc5596e54c2fc12e2ac4f8790de5d41a96e004798b597e31cab82fcaf63ca0ada78cd88a50118152bc6c4c185313e05c429610c6654bc9593361bc7989712623c4182b04604c0897e7ecfa9df2ea504ab8c70321fcf59d92a616c258455546b9a70bd96e6e4d398d31661c5288b0ca614a098f1e61fc398c71e218c5f9362641d50e215c1e97f10616c2783904e08c0c89d5ec9b3fe7ccf79d33966acd39532823244b8850fa0bc1681301a34401a6e7b84e813631c3db7e2dc58af67d4798cb0ad08e2cc3286305e9b95e6dce18111ae54cab9a328224c17522c7b85f2bd8f0560af1960b40b8cf8170ca184218390420540780d00e014489ce55c528630aa0cc088c71e6ac94115a1a40660bc148230421240c80131cac9b134e55cd1b0654c3682bdad1961640a85b0ae155755bce1)
(br 155
(br 123
(k 9 45 0x34d9562c2c92288cac9810f2084bf8c91621840d8c28da87d0aa0d3e67b4e49b72821f4638770c607cb9a1341e77cb09471061ecd599b0a39362c43e81f2be324428630921842783f06a0cc1681301a2b57b0578770c64d8f31621842a83f06a0cc1782d026034569c23161341c81f0022aa3a8f319214c5886311e1944b8478c916218c2882703a06cd33da504168358590ae1341f83505a07c098092fc1780d1a22ec19a252c213c6ac2fc1882d04e08c0b80d00619d7b28e54c5f15e058847062c7b166d4b996128e504618af1061f43185722cacad208f2b4af86f1c26042989f106504578630622f6604a08a512e18cca936215753b60e20cc698830ae0a4578bb41a69ccd96118e18c2883d97b38e194de9c136a69ca399b30e5ccb09591e62bc4286331215c2985106e2f5790fa7b411a19c2d84f08217c9b1061f43782f02615ca391e2f210c1881902e044d101a0590a21041981f6fcba84305e0b4d48f30ae034e12820950c6004d33fe7b4638512f25d4798d119220c0b97eae84d817dd55ed57)
(k 9 52 0x30cc797f11a55c4287d0ce1941a83700da69b16ba8be78c2b84d97f10a1f4378652c42dec185bc2f8410b20ec9b2ba2cc2284306a0b41081300e5d88f11a14c1984a88f08609c5b89911a15c2a83706a0c4c18290460840b8070026980d1a20bc33656c6489f1762744c84126c2783305a04c0684d86b1620bc68b06774e791715516232575126194ae87b2bca99ce6f41a255811e1642683703e18ce16fc5b84f18e1ecdd9b936a634c19850ee4da0d1921a41982d176584ad89904b22c5295713e1d559069b164d95b40e77ce484338e1ecdd9b535e5fcab89f13a00cbda153ba684a986f1862944183b1ac3e99b15f16444856c008b122e2943e8c715a22428936479ff3a66dcd597328e184228350660b40983f87b13a16cae8c918e04c6189f12e55c4994711220c3e8610b20fc0a8af2cc1780d1a27882f64889307607c0c9412ae3244f9368ad08a0f416824ff9ef3d274c3c9b73562145e8890425ccac8d115a1842784506a0cc1782d0260345b97e1b32b44b8571260ecab94703e3c4648850ee19c2d8550a6144188230b1060c592445981d0222941c89311e0643185309a07c0b89f2fc2de4a8bf0b6154d326c26d592e63443e817cc7384f3))
(br 160
(k 9 50 0x2ce6941a9ce7241087509a324638510622cc4b8931120ec0b80b2c66ccca9612aa54c6589f0bd2ba0544c89712a24c1d9613ae6ecda9b335e66cc69750e65a4b28110b62cc1088909e0bd07a0e40d81767cc69550ea1ccd89af2ae32c4c8850f2135632a632463936234b591f186294308468db18e05c0891f0e616c2984105208c0996b13e1dc3a85105a035c7563d6326cf73a26dc2bcad9610b618e2bd8304203cc8f0ea1c4158170223695a13433aae92a884f69d517a214338530a20c4068b12ca5841b9550ae06423c0f81d00e5f8b359c06e1bce72aa5d42996719231c3c87106615c108bb0c61842d83906a0bc16877026034db18616326c588730c20fc178353dc8f9a6047004b12c5a0f2ea3244287d09a17ab69f33ce594d98c30ea2cc5288d59ca991f34a5ac8b8cf19631c4f96e46c558b78af14a2143b83b16303685107a0740c80167c20ab658a053fa2dca98c30ca0fc1b4ad06e0c40b81122c244b142683c3881d41a7dcdd9af30e5842991f0ca35c418cf14a1f41685918e1dc208350320540980f01a32a55c0095314a2343e8650ae154298cf0a21241c82d0321640b807052ad9832d62146595559c5585e81d07a05c038050c702a46c738a50ae0645589b1122143e839254aaaea0842d2598e719e1942a83f042054ad8a5196214104ab8850d632c528650aa1241d8290460840380160cd58430955d4f691b1562c4790af3dce10d8b0a2b6674b495319e24c1280d1660bd2442683103e06c0c87d15eb38a516e588d711a1841083baba6547b8ad87507a0857331a2acf1)
(br 123
(k 8 36 0xd30de1a40085909e1d4389630a20c46d05e23c3e83f07233cd49a53426045b8850820142c43f84d0ea1b40d8190d20843284500234c0bebd81126c136ce91258c4e85b86b0ce16c2c85308a084088011b62742584707e478cf2f4ca82d0260341222757b31e624b195f1e60e44b8930e6114178271b668816ebd8a52c61fc3b86508a0fc178f63cc4c8f112e19c69820ccf18609c0b8131acf79ed3521cc2dcdb126b39d717917b19227c1482704222c368670720d402ad27fcfa9f33de24c1796737a6bc3984d16905e66c6786706ad69751a61fc309db2aeaa81a2488bd0ca16c2684107e0cc1682b04e0840d8190fe6d85eb367f4e48f319e1dc338ab01ab0824cbd19220c2884506a06c0980d2be7a4f19dd3ae744e79bf32a574c48e12aa3cc788570663446785f07e0b4d7)
(k 9 45 0x8346c3c9632ae5542a89b009d7b1ae27c49883026599810aa574b08ad07a064488c911610c3f85f05e07c5e8bfaf67dce79cd396724d09c336e6c4d799d3025746b8ad13225c1eb7e1622542380f016b38530866a4499610931664583db567bcad82f2bce701ccb683b026034b18bd5ec3083706235c6887f12e24c2984306601c589ce22c2a82f2dc558a50488a50c25548f8250820840d9c2234598ad33c0d624c2b805564e69af3566a4569753fa7b4d197909a1042d8271ae2dc1680109233c2747936247cab85530c0b81102b8ab10a24c398690b61440784d0861041f81b02a2549b0aa0d42f25884dab65843985709e0d41882f02e58ce73ba554678b723e1840b100e00c009c2b4ace04c06866d630b10820d40a81301a5ece1356324f784a8110b68d9666991706d2ba684ca9812ae20c1f8af14a27c4686105a1f42c4f29d93a6734d59a532a6045e86107e2642ac2b8c31161ec4f8931acd795714a59845813022688d7012d672b4ca8993126048b8851061f46797f2e655c4f8690b615c288310260346bab6774f10d7046084b38550a610c1e88d0792bc588d119e22c488ac88b11a2241c8370f219c3285b0ae13c1992e05c0884587509e0f41481301a02cf10612ce5843781301a554459a6798011b3e6b83b2dc3681539c5e8ab1a669c8f91b1a230c528610be0ccdb))))))
(br 88
(k 0 0 0x0)
(br 170
(br 141
(k 0 0 0x0)
(br 102
(br 121
(br 153
(k 8 54 0xc10820840b8d20b79565ac7b8330462ce41b7e7a45d8b50a613c2da13c2397e2242f853086479610a921ca38750aa0ba4dc448850660b4008bb2dc4591a1f40c81102a91a31c3a84908609c0b81302222d9b2b23dc058570a2104dd9b333a5a4688730de1542183706ab883f0c95fd0a9ef3d2784ed9d93726acc998d2c22dc258af13a2541e8291713b664cb084b5ad059df18e6fc479af3161d4ac8a10c491a31c21819022b394735c0d4548a310a1cc368490860ac1381b03205c088f607f0ea1a41eb8216c008291ae2d40289d05e22cc482d3165d4b09370f632c638a510a144269470820940980d35416f2ec559591ee14c1982b032044659a226c5bd7b3ae4dcec9ab13e16e1bc0986b09a10c19a762760cc5788715228c1589f0de1e49b8f676c3142b83b06a0ac1381751c988a10cb35dad0c900692a04105a4289518e0a45a8750724080114a354e898d0422a4af0352dce1)
(br 101
(k 0 0 0x0)
(br 155
(k 8 39 0x34c6b435ae78d6c062a4da9a6468c709a18b0a656ca38c91820045485b14a20c2884d06e2756f0b72fc5997f2764c43eaee1362343f8b516628c4e86f0a20748d10204c558f728e31c4587b0ea16c2a84714a0a40d30d55d23cba9af73cc196110610c2c655cbf16628ca38c702e04c5288b1061ec3a85b0aa09c55847052da8a3afe1340cb1215227656c3e86507a2ec4081b11617c288292359b05bcab5dc1f4109bb3722843085510a644ba8a50ce0cc178f675cea9cb36a1942598927628c2981fc4386b0ca1542583906e0cc1681f016b7805ac49a63143a83300e2945184b13a224428830fa0e48f16e4ed9f03f8b323c4181d2345bc558550660b4ad9472763dc2e84307a1cc1785f16e28c428650a63782b016a14c1c82900259a762141e8731361942f85d05e3f84b022bf9c21692ae2d452831056074059593842f85d0222ec02a2ac0388b0a6134148470564d9a63246384305e6a89f)
(br 99
(k 0 0 0x0)
(br 152
(k 6 32 0xc10de0660653b39a634438612fe0e41680b36c6489d0a25b48b83511a214408610be16406aae574be96339e66cc19772e65ac5f8bb1662bc36cd7)
(br 157
(k 9 42 0x16e254398871021d589234348110fa5c44588508609c1181d2b60640b8131b6824f79e90f631e2fc598751161441581d02e1cc5ec4f3ea764d99652fe05415c6f34a64cac8a11361fc2687907e06d6315e19c648b196626cc997f15d1fd149c703e46a2143a80ca398b3ea7ccb28b53de7b4e99cd37a6ecad9591b622c3584d08e10c1b82f026044d50b771428c5b8b510e20433841076064548af33c3dc548a11160e44287b0ce18c258430560740d8110160392bc508850fa02c2d8570aa0ec1a81d01200459823574fd9d30d61942e8db38462c0a8af19208c308790ce63cd287f4067d4f99ef3d274cc695b2b233c4382702236c5086b03204f3545b8a30de2844086108220c9b18a134166314088396642b82938a0050a86b0b658cfd9c71a2174664b71b670ad20f70e621cad819022146629612ba13c248170265f87f3d264cb482719212c4d87b0f219c2fc5a84d05e0a4138171161ac099aa1b618c9f0169423545a88710205ccf0b338557)
(k 9 38 0x10197f16e1fc3980b36264c4183497118205c678ab1161341980b67c0bebd8699591923043389b09e09c1088910a1e42e82d022014db6b4784609973260e58910a084de9b119222c448690aa1746942a8016548d422715009ef2ea1340c8468d36b4fa8790220d72341741a80134cf69d338a22c348170262ac6d8f6df83f99f0d619c0d9f515c17c3386109e0b40e8011663844186d06618cb6971068863056154248475ec1982d092c497f3be21cb89fb3c67d4f79d7396154679830ce0d4f397d0a20ec6887d0f211c21ab622c8d0e181767c379c52fa1f4b086d082144238c91820b4458870ce18c0d8b315c0882b6469ae1742d8590a21341680903e34c6d88b1ed5d1522940d31edad5bc1ec6d8c90fa1e42e88333e64cb08851a622ced9d3306344b781155c166324548a504e5ccab1a235c608570aa1342bd5b5dc0248151643682b2bc598a51121742b84f09a12c2381700216656c8b8c114a1f4eb8830e617c2883d05606c0b2b489d11e0043e8510820c41595e5742eaf66bcb08db1164d9f319e10c1785980135cd5)))))))
(br 153
(k 8 37 0x5fc5b8730c61742983b03631cab8a50fe10432cba866c5f2a623429c1c84904213c254be824902d69bd2b670468986b79fd3b675cea8c90248750224085a8650a60e4189a21066b4cb152234dc89506392a6a8a50a11061bc3286108e0e413815214af0408650a6144208290025784f0760d40497f06e0ac0895935a1f41c88518d05a0342595900e4dc8b8c91061cc218410aa2945a8a30c60dd531aa3141989528e4ec468fe0fe6442183905e0b4558f64ec378a713620c1993733e674c998b2e651c5289510e11c1481510a2dcaf3f654cf73842545b46d13702e0641b46b13726d7b14a104bf1ae4c45d971)
(br 101
(k 0 0 0x0)
(br 107
(k 4 14 0x36c3d8352d6594ac8d31a22fc598af0ce58c638bb)
(br 112
(br 155
(k 9 27 0x15b06e044009a62de17c1b8d52d45289d10618408112a4da2d44681ce18b714e1545088905a1856f36a54c33833056638bf875062024cc9990123143c82901e02dad42e7ace29af28e3246ab621846657d0ca28e10c1c8370062146ab7a14e585633b6bd8b18598f66ecda95902a354618a713619c2d85702e5fca99e528eba8a31db0f21cc3081d0d98f629c3e85309e0a40a87f2c6bd84e84f2c22044aa29112294419361869d8851aaab8ce8390520046286901918a0946a9fb3d27141c831422f8a0f4126f43c811051bd251c6887d0ba1ad7a4c70d20c41482503a0656110a2f6094bb98903a6982b97b0ea34c4387d0222143c8392faf08bb95b3164ec8b8c52a628c378490221ee10c1181f01e54cab82530caf9e73c220c63828c510bac4ba27055d1610352fe1941382100e005b52ae0a41181864aafe59a153b26f4a99b1312204ad85d03a81b05a0740680316a10c1e82f01e02c04855142409533d28a4f69910ca2481258915d5844295b2b26886387f2b207cc59632fe55ca994727656c5188710a1ac328570720cc1288d1f569)
(k 9 52 0x2cc8f059cb36244287f07a1742384302203c5842e847086044528612a41580b22a91a30c3484b022014009427dcac82908503e06403902314d699e5dc116618850fa124238353ee5b8248b707e29c2598f3dcc58af1560f72fa3245b8811421341c99e3444e89b0ea1242dc4a8750661242081d01a05440b1231261aba60c3144586195e6c459a0f3ce754d98c904663c428830421fc3e85d096074142408d50820cccf0a3344c1ad218c1e42a8432b60940d81701201c18c29c3285904e559d13621d42783b106c4a0937a60c088c910a1f41c9b616654c119b32e6584ad8112b2294338612da1f42e8510620640b8110160259d2fe70cdc9b718a1e4318552ee5743a8290023446d97d2a61a2d88694227f4ed9d73aa6ecda9892b64ec5482b5ec2ee2dc1d8ab11216c0c8a707205c129865186987d09210c138032d4cb91f0ce9b13121d42182101200d7b047b36174109367cc459ef39a6acad8408753622245a83d0520440096107211e6a9b90426189d99f0fe21c348a315e0a4118012ba5cc108850c61741f8332dc4187d034989574fc9b12b2194409b61aa884149893ea5b4dc9592a67b86282f83d0024688308912420ca316a12a7b9a2b483f83d05a044038030ba1542383b06208c0f8e283905a044008c31662bc3c8231aa012b497d1925855d3d66e4d999723e2d4284813da2a4cf1c5362674bb97d07a169664bb9732c257cad95923e1d43283d0620a408801354c88a914a332b7aea19f0ba0f41782d02a04407833192698698810720643c8b536e64c2a8332e65846483d05205cbf8a912a3dc0e98665cbb8350260349d87d05b48926c2f95d23e004688a910a1f43485d0aa0d45183305e0b40980d5ec1865d44287d0e61841882b23c3fab6294418630ba98603f14e1a43080f22e30d9b426834f78891661cc3383d04e00c8d45a57c56c0d49db32575891aa67823caf9866daaea38c7))
(k 9 50 0xaf84d08b0ab85316a1ac2d84d04ebd8c314a2140d96f2c61bcac88b0fe9b837abe1165a44183301666cac98306b09a654428c117b01e0143f4427bcf69832c22bc018ab02e574e688b3769d81788e01b91abd96b15674cb08af1161cc2682f02e00c630262be15618c1e9af33665c5a88b09a03d3b0be0ccdd80114a3f9ff03e19d0620640a82303e0055d3866e4db9972ea05c0996508ec497e02b574c18310420440396313670cdb8bb32636c5787b0ea10cb7354548a12e629c8f80acdb54cb685a98311e2144087306211c5087d0d218c0980d0fe0d412a0345485b36c0d86f2ac254448850f60ec0d8db2be2945a96e0cc168c941e6dcbb9672a62bc3083f05ea381525082f2d60645b99b0de9d96f2a618c2f9312e25b4638af0b612c2082903e6781ec238270460740d81702a03c0580135408adaa3a0f3aa6dcd597d2e259ca993123e33c648871022a4348630aa0d41982f05a04c068bd83301a02c2f96302230caf835316508b707e29cbb96b2ca184299a614e688b3))))))
(br 123
(br 104
(k 9 53 0xb52d2b38b510a1cc3085908209c1180514a07b635633d271cc997908601ca3a113ae72ce29bf34a5fc648750925bc318330225b86f15e614b9845032274368671e612a2143e86505203c0291a16c67a1d3d2714e19b936e64cc29832f2564a38c908a0840c81302230c3da7600cc597f2e65a4b08db0ea1242182302e2bc25452823122634f28331865fcdf9b932e614b996b2b218c1081116a5baf654c6b823cfe9f33d677ce69cb38e6bccd99307663cc19572a60a4a38d70ea18c258271e6468af1c2998214b582faae2c6bd9c531659ca384707e04419d624bf0b6064bc829042ae87515d3866e4cb9910b2614b095928e094118a51b622c3a8630225ba76694c197f2de5cca98d70de19d5f18e18f2fcca843326644c196f2ba54c6d8370520446787518e1dc3786315e1a42d857897052054b78630ba57cae8c100616c4183b1b633c638c30de094b72ee594b18bb5b43843a84908a0bc1181902631c3788b04e05c4b83e8350422d4188170060621f4a51c251c3a86157cf68f30229b91f)
(br 153
(k 8 49 0x2bc3c8490424e9c12b25044f8970b60e41b83102e0440398b5fc3c97e4a9ab45285d0aa1141a81cff9f73d676ce69b53265e4ba94115e27c3d86f0b651cac8c716a20c3a83906e0a41881702201cb72d20d630c1b82b05201ce13967243284306612a565039b13ca1c42881b41a824fc9f53ba724e19b532a23c128c10f218c0686935a2d4108850850621a43f86f0c61842184107a23c6d3fe7ccf69cd33655ca093712e1cc3281c4328e15a49b42e8443a91a0c104620c3f87d0760ac0b81551cfa9e732e1ccc5885306174298b72b25044b863002c8d22c3684544e7e40b9bb372654ba8f30363246086308208c0981fc2b8530a207c068030620dc2680708e5ecc7815234608490462bc418190262ac34863086359db2f25046389716e26cbf5b41ac4f8cd9366b953)
(k 9 45 0x18b19d00681cfa9e73b273cb09630ca564428268c313ed69751e634c22c6183703657d5d0c303605441b76c9a230fe1ec2744486f0ca1742d85909a0e41b81106205c428ea15f62cbf43e83cdb9ab1920cc0980d09b0ac84d07e0cc4f8130fe05c4197e1dc3a82903e5fd5f15d55cdbb7e31e2ec448390461a4d6a2941260cb5a113d266cac8792c23cc428450322ca1f46d8850f21d4398310f62dc9b3ee05c0886102747f3b271cde9b53360dcc18f319e2ec5784b0665f8af88d0ea1240cc118010c216c0b8070b211c1a82d04a04d895ed5d38631e66c3386337e614bc96116a25c4586508a08c0c8170220146749b3e67bc178130e63850aa0f3725943aad204189b08a08c0c81301ebd8df80f00670cb59652c20dc5a873136af9e902e044bf3de7acdd9b51c21f43d87555cdba765cc8f85b83d05231c618bb0ca0cc108010b1936136ab9752e6c69c336e192ce82d5046b867567312144e69cb38a6d43a83906e0cc1889738e70cdc9ab34a65cc89732ca47c6786508605c088d316a2ac4f891116134238452de5d56d2a60c1ada156b7831e2d49d26e1d432859062b783b02e0446980a8b70ceb695f0febd8931ad0b2ba9db28218216ab69410ea1a423aae36c1d95f12623c1b88b1060840b96e1b4358670ca12c428270320444f84f8f30de004478b712e19c2784704634cb4982504399570feae93683cdb8333565dcb99672a633c3083f06a0bc1681301a32547)))
(br 112
(k 9 47 0x2660743484d23e10c1f8fa083344628c304a01bc5159c6189b0ea14c158094cd079852d64dc628050b647ca096657ca98430771ae45c628c310a14c218c72dc31c358632be02cab2741c8d30ca0fe58cb095f2a64dc5585f03a0ec8f88f0ee18c2182d1a21ac328091ae26c448830fa55c3d8670b615c1a91a2c234c3d84910a3cc6587d18e67c3181915d505673f2774e285b2fe10d9d3da6e4af91f36258c998750d230a47c8b96319e32c6386f6b4f282502e4dc135a52a62d41c8b4ada294328f20c493a55c9d9170b20dc198d314a0c30f21a49d59c9505201c009bd2da33c6586507205c08b225e416613c4b84328e4ec9b8d718626c4986f0ae14c268ec96f18a25c298752553311e1e4009850763722943784d0920d40e815012005630429a20af634950924681c4f69c52f224c299471e61d4a983500e99a1541a824f39db39a6d4cd9973225dcb59692be33c1d8c716e23c328370660c4008d35b40b831c218410024e93727635c5bd4742a6d46788d0ca0cc148fa47c1c8115640e7196294458850ea1cc2982109209c128070020a49d2dc558cf1061f43383315b0954ccc711a1941c8b517408f0f24a8c515e1a40e98e4dc8f98930a5fcbc95f19e51c738c31162143284907209c108191a62d575)
(br 97
(k 0 0 0x0)
(br 143
(k 0 0 0x0)
(br 175
(k 0 0 0x0)
(br 115
(k 9 47 0x2ae254bf08235c079930fe0442d86f31e5e4ba8431633065e40489f03603cc998f03a55c798410762d42d84702e5d459a6e134b29471261dc3d87505206431a20c3f85b02e1dc950d102e04403b2343715d6fc079e530a044649792ca2d44887109a13cc69db3725fa7610cac9732b60a412a598d10ee33c3f8b50ca1742182904e08c1081702201c00a8e45c16612c2483115e194478850fa1ec1080159cac96913e0ca8950ca0c4bf59c649594ecf384332656c9b875052999535ed079ef12e0cc1781301b2762d40b89f12617c2184e93635c1981105793607a1ed3b09f09e0ac1d8350660bc1681301a5d84360c255752a63061ecd79b53265d4109732821d4ae96f0ee17c0b81115e35c5a8930de0cc2241d96f066574b18af02e0446b8c90be05409b162ed079652a6b385f9e93765dcba9652c254c1d8210162ec6b8b30de0bc3f83302625c3997312651d0a979086ac8292dc01f5044183906e51cb71920cc088bb1321b43285f08a6d808a0ec952ccbc9652a633c5a8630022dcd317622c2188f0d21341a80d0ce6b4b789f04255c3980f2f635c1981b026114bc81934a324ba94116e12cbf1b6644bb9630ee05c0889b057b3e54c798b30fa14c229750420455d1a65fc678750bfaf610c1d83505e0b40686b9b63cc5a893002a380856742582f0860a4068054cc9d2ba874ca9571921ec1b81716a86d089b93365e4a99933225fcbb96319e2bc3a8650b612422819026044379a25956d)
(k 9 48 0x5744e8b302224c5584710616c3785304e0bf2340b81100ab487b16a6e4da9b1322504c29791165d4b287f0ea0a45288f09d0760dc1982700e00c11a55c6784b0720dc19831192064528690ca1242396308a09cae97e10d3b40e0a4e395b2b236c0b81113307a0ec5a95d06e05c59c8d51cbaaf60bf12e23cac93722e35c388d113e2644593a504218cf0ea1940b81165cf797319631c178131572ba764dc98b0ca27c5d8330225fc9b9b132e594b184702e076d6a1b22e33c558a518e33ac19eb08664c3e84f1161d4149750b315e7a4ec9b5316174238bb0ea1940b8112f65943e9610a211452ace09f0a61449d0ae1d42f84d08e0dc199b62c6ac8d71960f61bc6085b1562143f8232de32c4f88b0520b22143e84709e0b41184b0e61bc2f85309a22c3f8210862bc17e3593b3264dc3d85b0962ec658c715e1f45588b0524eb3a5e41bc4fab25d43a86502e045332e60b38ab02226c1388f04224c792b2764e68d73565d4118a50fe664ca9892f20b40e95e36c459370ca11a6081751cc51691370de01c6382904e214318610865ec168bf574f29b936665cbc9652b255c1a8cb16a124d30ae9651122d43d84d0869d80bf6fc9b34a65cc98612c65849b8930f611ced8274ec2686f0970961141a83304e0640b81101a00d330860b44ecd13725e5893de614b796b2b222c698d719631c178130c92ca14c9d8c70ee2bc998d719e2cc4f8830fa1942884d0860640980f012a09752e60a58d0358132b659c138170022ec2684719626d049c516a6882119608c0b86f06e04c048c70c20cc5789f0a61342383504e1fc5f2b25f9790ea16c2182911664d0d9eb0221f43d84b28e34c3b82f82502a02cdb02100eae9772c633c598aea825956d)))))))))
(br 155
(br 123
(k 9 40 0x63c69c31ad21d412a1ac3282f02a2c86f0b61541983104207c238372ae0dc3f8690ca0a4118070f61d43786d08209c0b85139e3584a8470820a41386f62ced9c910a4d84a8770ea1bcb98650660c4178130f6319d32a63441f8d48850ea1041b8310d638abe66cb0817a274148070f60fc19a76af8710ee5bc3a9932fe5d4b08d118e2bc2584336a1bc5a547336654c39736941ec8f2823cc62c15e1a4119e24d85943e1843f8b9336695109c934e5845580d16914423d412c6c480fe9d8d63343884939e2bc4e8012fe5bc798850de074a39e92e63242b9573b658c2895317266c6883d8f30a21942f82f01a47941234136a395310a324169a518612cb78f317e25c4994111618c1782b3562ecac816416825046074618c110a0cc2582b04e00d530a6c59a6024abe5d88f15e7e4f79ed34204cba9732de0343f8750da0fc0c9573fe6ecc597f28e2e4378531e6504a98fa14726c619752fe5e4b99530ee1c49d8830c21541f8350660bc1681d0260340e2b495a2bce1)
(k 9 39 0x34a359812ee05c4c8270260343d8690ae0f40f9bd30c6387d37655c0093b05a2cca399b30e654a98830c22f66950ba11406774419892c61d4328b18830de17c29b826acb995322e114068c488f0c21442084506a0cc1781301a4ec1189d0fa56d8b2ee51c348ac87d0c21642a84506a5999a34418e15c2984f0224d8ab87f0c605c3e85d0ae1141c82d0420640884f0af16e31c4187f0fa18c2e82109e0d41682903ab4ab26ac348ad10a17b51c0364db7e0cce983d2f20d4d596f2c231c5b8930d21842a82f01a2b43b86334ce10790861041d83505e09c1080b00a3164eca38430520840296e84d019d92ae54c648990d21942e81101a34ce72822e430aa098b0c2604bf9732c256c648c5186304378690ce18c2a82704601c009530b20a41095715318a1b4338590c60a4008c717656cabaf6884f79ed15328e0e41b82f0460055f2f217f1061a43084705a0a4068013c5591562821841697b2f22b4ab869385750275632dcc097f2ae83ced9b52ee5cc648ad08a034bd83305e04cbf18905581526c5689d09220c3e86f0660b4348533342e81bc1195662cad8e710a1dc2183d05e4ece12f2324488710c628e24c2982b13e0d4ab83305a4ec458690c610c2082f01aac8990bb08f2b24d8c918e2ac4193b2fc6884e8d2b8289d10a133da774df9b535e63ca38b300a5a4b095b0d26ac2888d06255c368b915a104c49750b33848b8c9314f3))
(br 157
(k 9 54 0x17b3dcd59852d6344598350660b40697719e2143082f0262dce58c505d56ccc87b9c261cb28418150223842d24d87d0c2174218351af5ecf48cf08232442849026798bb96e594cd0472f686d079ef3ce784ed9ab3063446485f17616c1a83305e06c0980d18a594618bd0c20b4db03cb4622c318073166141796906e074228e10ae56d0f9872c63cc4b87b0a610c1082ec3c9362643085b08a10c1a82d0460840980d67ced96531a33c2a83339caf95923619500e7b89731660c6084b16655c19815f16cf713ac686d1721d4318292ae51c668b315e2443c8710960c4168230ca0ea0044a83582901e014018531a90d216403bc2144c59ee75c669613fe194acaf6468db09d16e0fc0197e5841a8092ca51c2c87d0f61dc3a85b0aa1440987978516a2141e7ccf79ed3d26eccc9792ae3046d897062064c289511614c2283305e05c089ce46c2b43c8690ce174e10634b091a564418752ae46ca38f31b62e44c84b08a05c09bc2fa95b0c50a2114b08cd0321942345b85b19e5846d85507608c008cd05605c4886508a1cc7c4f35ed109ef31a044ab8670711668041f9db03e56c428830ee5e501a2343e835059f334655c4487d0ba15c2a83b06a08c0085999a584c79c208d0b20dc1881b0323242882d03a044f757c8dad20951ee07c798730a20dc2c82319e1c44287d0be18c2e8570a62441882503a70865176a0ace19a0d13dcad8f309655c8d8990da1ac328450660440385e44195e3dc668890760a40c82ecaf2dcc08c100258c4e86d0ba08c6d42e831022004608cf2c66543191e2b2175650f71fcab91b5ed109ef0ce0ce82503e04c0880f3dc0a217c1f81b02ece86502261965192ea91b0d20ca1141982903e03da742218cb587d07a0b55f59c12a4db4a714d599315610cf1)
(br 120
(k 8 40 0x8143e837132e08674ad0ba024953322d606c4b8712ae3cc3a8570a61440683110681d890cab39753ba714d596331a5cca98bd0022ac7b84fb4a34c2083302201cdf8232de45c648c11ce04c4e8830fa1742d83f03e05ccf84f0ae02c1b400a36bd96344224cd794118922cf795f1e60cd70c14c8b352604a091711e0047b99f2be58c739751e63243982f89111210c47851312334ab00499aab815abc9ee1cc59cbc9750fa39c3083100234c598f3086ac82483711a0ec0295723639c6087305a0740b8ab704d598f22e3357b5b406b3342484706a024008ad0a617c2b84307a07c488d113220c3a9673122744aaf68f85785792a15c2a8432ae00415e6b99a5042541c82900215e0540399a7e4a994119e3042b85102669ab6a3965)
(br 160
(k 9 43 0x6d19d2b5670479726d9a6584d799931a5d4248d713e2cc4e8ab10a20c27c3a85face16c24ada122d29730fa17e2ac4987b0ea1642a8232ea3f9e7067d8528e04f2541681b02e0241482704601c00b1268cc398301a38212a252ea21422ace584c684305d8fe20c0f80cc1780303e0348f2fca38730ce10c0e8db16671cc3ada6644f86983f8450764a8b31065d407c4f815192264bf15a1f49b39cb281841b8070620740086f08f2fcd33ce1246b98d35e5cc238b3156274428830fe1f4b691a17626c1ae4e89711620c2984908e0ec188390660dc0e81702a02c2f8bb36c5b5750862c65f9732ca5b91f1861752c20c40d8c90ee0b4138bb15e2ac2884b08a1040b9af1160e44287f08e35219c2884b08e105475b4d19e319f6750285cb0a6644c825c7f1a60db2e4b72c2b3973020c1182100ecface6351f2ae2c258c459672da804d29992de27438849062c49653dc274a38d31162143e83d0760e4128b08e2114598671e6054208c711a20c3b85106e07cab8578630a20559b2d614d6741281d0098d2c62241280311e48f70438b6a7551481d10a1f4d292a714d59753da2aca98550044a8e0c40880b00acdada5e93631c1782d01a55c308532ce7d4419ab332614b99531e633c4281d16e15c2a83f06a0cc099ee7091b)
(br 143
(k 0 0 0x0)
(br 123
(k 8 32 0x5784b05605c07af6b39cd38e714d59a53325dcac9531ae2ac4f89b12e1cc2183682d01e03434c5c8672ee20c3985105eb38db3326eca9ad272c1f44788d12e20c5b86708613e2bd7b5ecba85130257c0f81d112304228c902e27c3b85732a30c4b84b2e4b19612ae66c1ac2f91614c6d9992b203fad224c358413aabc9cf2be72ce49a932a624b18cd2c25d424c7085f09603c4b87f0360a624c4289f0e609479332624c19812ea2bc7989d6741943889d03a054af89f0ce12c138c312e22c418730a206c2491a112e68b1b5e4d8608db3440e21141d8250360440780526c708790b20dc5780d35d6d)
(k 9 57 0x469690ae0442881d02618a08c008892de0841a9a91260eccf8671a204c38981346164b19612be56c56857022b39753da5e42d8170ce95701ab69932be19c2283501246c568930a62443b85507a2be30cb18850a61041e82d02e02438ace7b42b4b095710a15c2a8530a21041f83502e04d5b2f254cd30cd12a584b71061f4314224098093342181133c15e2cc1481701600c2b87b2ea22c5d41d80113a2644485501658c3e85706a0a40bab66bcb0ace7e4a984339c1ec1a81f0220b4ace6b42287d086578c91121942e8352542a8cd18605c608b91326bb7672cc486f08e60cc083322e1ac2b8172fe7346088b0ba0acd7a173ba845029ed3ce764eb86901a74ce89630ca704249571ce344678c513225c6b8931221dc3885307a0b43242b83502e0544782348f067caf5b4d70a205c0a99a78c6884156c19c3e8910d21942e81508205cb086b0ae2acd696f16622c3884f1e4c997902d9790ba06c4b83108e1c43385106a0ad6935e664c987d2ea5bc2b83b02e2ccb19611c23044980331e35c6888b0d6b39e62f613a734cc81719e1942983906602c488d11820d44980d5b4b195313235c1782bc66ad22443e8590820341a51e49b2a61842e84505e05c1681d02655c0ba07c0c8130023c87d5a4e680d1a224c478110e185746c6b0da22cafada7e4ba9633845dc4487d0ba1142081902e34cab035c0680b0022f56d39c388690aa0f57906b12a79ab2072c8f26cd30d61842d84106a0bc0980d13a5640a96719207462983056344608710d213c248330971223044c8951161e4248470860ac0b80b0265582d0d308611c1b8172dc4f95f23630cdb))))))))))))))))
(pb 5
(up (k 0 0 0x0))
(up (br 157
(br 174
(br 115
(br 187
(k 9 49 0xf32bcc293926235c3d85307f1762643981f31228cbd9391fa3c45cb867cced9ad3020a6ad9656fcb084310e13c078d784708699a1f16683d059a33361741d83906a08c0084d80d182634c48632722e44181708e3bc518871a230c5e8a707e0cc0589ba0f0a611c1381f1a756d1188910e578c29af2fa2dc2784701e35e999b52c221c2f9a3336b3826cd519cbf31228c448d10662f4278b714221c4187d0f60dc038ef0760e41a8010f2114be85d2ca634d79a310a62cda8fd046d699b30a5a49a8a70860fdbb13e55c2d8de81d49d3b26d4b89651f24c46885306e0cc6ecad95e5f8fd0779224c4408450724d4c69571921f4038fd6642bc550bf1de01c7e81f1f23145a98210c1de6490e2f61b4a30b6cf99330e1dc1362ecb3965192184098b714e2244383308e3bced9c730a6d4b09af2f668ccd8d10ba0e43d8437dcc69712ae1dc2d83500233e4f93301adbf06e19c608b916e13c2382703e03c5395e6bc5d8770b604ccf857ab609b6fc7799f43682cec98906618c0b99338e07c2e83902666cbc8770b60d40087a76cbd9712ae4e499b862cc1d823069c1f8330c21742984d06a09c4f8d6598130120ec2f8b705626cd19992b667c28c2b4af09e045790b371c39e4d86f09e0d419817026044068bb2b6339572fd83)
(br 119
(k 8 47 0x1ec2d2df9c310e85d07a033e6564be85d04e05c6b1e622c2d84303e03c22c258bd97916618c0f85308622cc195e05b315310970a60fc418450860f41b83501e4382b4cccd83d8390460d40f8011fc1d8c359c1424599e79cd59a501ed8327a6ecd18f311610c0f80f0e084303e00cac81701e0147984b2bc378350560565ba660ec6199b59c08b4ccaf1fcd59e734ad39a93be2bcac864ad287d07a0b112114f99db27a3c44581f0a668c2e85b0ae0e41a8230021160ac5e85316e174258470465540f97e0ec6199b2ca03e67ace79cd49ab3be75cd298367ce69c73265c49a8a713e26c3b867)
(k 9 48 0x27c4f55b00627a16a578d482288356d0b9ef2e214c2746284302213c5e8a306a2442584106602cbb3024fb3e18a5b49c8f91b6344378630820ec1c82f02e06c21b9e634be8a704f9b62cc4ab5e33c988f309d3126bc0f87b33263421959112054b493110e4f43543282101617cac83304e00c1b86f0a203c2f6df95512a6247c84701e62cc53625f4b08d11863042188709e0478b91762243486507e075bf10e1bc2985f08e10c05ada03c8d1322ccf986116e22c5ed9f2bc7842bcc53021942b9552fa594b08991422543085b5832dcac9852f217c6d88306dada325109df30a5f4b29612aa28c3085f1fccd84b33e75cda81118116e13c9998507207f234b09811f21741c8951121845b8a324461af65f873d6d30e75cda9b107e67cc297d2ca584508991061841881712a6786785787918220c3b9c50c20ec1c83731a08c058013250fa053122842b8350b60ea1041b83521c2e88f1160af73c6183f0665ecb0933106324608b714225c3d8790ee1d41b8352cc6d9fab3837a2159f2fcf79b51fa3c42d8a70f618c2c86709b0ca17c2d8392b60ecdfa0f402774e89853ea7bc339a53325c47e8f905e30c3786314e28c438810e61341aa7a13d5b4368650a9f741e81d019e33c2614d188933a634be9610de18c179cf1661f43d8770b61642a82135e7bced9b51fa3c45188719229c2384366c09e6db1656498a6e64c36c678bb05e29c3784703a09b122214468531fa1cc2784d02ecf86f0be33c9f3be13a0bc0d946584998f116a2cc3d82ece18a373c3f83f3d677cda9b12aa3545097b2c24cc7c8db13a25c3d8790ea11c2083759c315830c615959ceb9b5362594538a112a1ac08847b0619c3083302b0d61bc1d8371463246d8630c207c0d89b18629c1981726ebda0f3e633614217c2383d0760e41b83304a07c0a8055ed352fd57)))
(br 119
(br 106
(br 72
(k 9 40 0x17b27a3c45ec3185f07e0ecddb0662c6685b0aa15a679d32f20ce8b6cc91b1a21cc1e87130a5ecbc9650624444c855182186569e2834f498b33a23c3686b0c614c579853ba5e4189c92222f44c87506e304264008f25640dc3c9110aa1aca10b426401aaa1421ec368550a60f457bc2864628444790be08c2e81117a0043f84b06e01c6288d0d20fc1d81d3b200c2353d0726344c9593363326787b08d0ba12c2483905a0942283f05208c6781d02201ccd1a22c8608618790aa17dcf5841265787b11a1cc358570aa1041d8350460042fc9d1a22644b85b3cd673f21dc0572dccd2da5ac9a8f31a23144c8930760a44185b0fe1d41e82309a87f00a1a428849056358a118282cb09c734666cb58730760e41a82316e254568890ba0042b8cd13e03b3022544d91119a30444b3e07e0bc2381d26a3346080315a224068950ae08c009a318ac1a033c227c9d2fc2a8304b6ad278c1d80139e66cb283f2f65acb08990ea60c73d0bbae6145a4c083d2f65acb085b0aa01c3f85d07e0e441a22b3aee03c8ab26a0e4618c11362542baee6fd019ff392584039eb13e5f9932b279c4b88f1161dc338630aa0fe9ea6e0c133c1f855b560d63c8ad036b5626c2181115662c4f85b2b25dcb496519e18c059266155f)
(br 102
(k 8 34 0x12cf15a4058452ca2fce09bd1e626c2c85706e0d41882302203c27c3982904203c058c4981114a134a07c648c117a564b0a0d392674cc95511a14c302b48c7816d814dd099fb19223420829032bd82cc3f88b1121ac3183b00eb39cf38e6acaa89b33664c648430820cc0ca6607f6056d17b2665541f81931e6edad3fe2f66f4599bb36a64c4583b04607c4682f0322beac91b1e2105a53ba12a0640b8132aa16e0bda527a3242eac216ecc8f203db7609b6759f35a2dcb4aee864ff96527a4cc6fc2bc5b9fb3dc798798fe10c1ec598730d21242382515c99af66644f58307902787f0c60049d30622cc09652be054258110f6094228b22f4608650da2b4b08391e605c234608bf0322f4418890d616c2b83b0720d411817002b48cf59db1)
(k 9 34 0x13d2bc5b9330da16c1d83906a08c0095f186694688cf35ac693331e60cbd969236174149770760c4688530c6254478830d61842584104e0940f81502603c104af0fe7b8568c906a1e50ca133ee7d4f89ef3be5845e8750a263c798c50fe1842198313d13e00c568132223cc348f118a2f45b89b12e1dc2182b2bc0e97b13d2d610c5b8632662f45088b06a314b39990c2de85512a0ee07c0e81900e00c4f4f160446c418ab13e1fc319350c210c579375649d06fc6b1ee6186306d1543988b035036999550d25e4178191420f22644b8750ee18c2984b07203c558c9114b28cf10607401834b62344628610418b30ee4dc790567f4ec9d139a634bc9651a2064018bd0860c40e845192284af3041e40380303a11e1d40e80333e1a47b9825dc6284116e16413e23d112749996503c817006bb89d0fe6d4b28f313222c3d93d0f71822740189511e1c43384f01e22cb49e21dcac8bda6e5785d0960bb8573dcc113a7fcda8ad3365946187726e1cc7989f0fe1740193d072324ac88b0ad1261d4398530a25941483704e20c5b8b30ba0fc1e83900646c319c313e23d5f26c7d)))
(br 155
(k 7 35 0x18b07201c4d85b0820cc0c809334bd1867fc788b713e10c6fc7e8f115a16c4f8750e217c2183f07a08dd32e279c7145689b166664258750e219c2f83d324f697d13225c0f60cc039862bc4187f0ea1842f85d0960fc0f9ee2ac3b959352614458630358573342fcf19c703e15ce19a12ee324628b71662641e87112223c3a85f076619f13da5f4d487730a2ac3189757cbc935)
(br 103
(k 9 45 0x70c3f8730a613c2584306606c0781fdc301e2ac198930c33dc2ccdebb6d19ff39a6a4d29592364d46285f07e0dc335ab43a66cb889f38e5e44185644986d0c206c2e8590960cc0b80713c3f847312b382dc0bace7b8d168d11a0b0d63240f89f07601f59dbb3fe4d4e69713ae694e39ab3523cc1bb3e29c01d933be028487304c316619a3143f85f00e458e7ab22ac4f83738e694b88930470be7b9df35e6acd483f3265e49a91b14ec587717913207cd481d02e01c458131e23442b8c517e17c2c8230322ac4987707609462cac88515627c358930c21642b82504617c910ba11c1380e9916c5b56cf85306604c079e142a84cfe9f93ee77cc496d0ba11c1385f8ad3be164d08b703e0644a86f0a2044068b2ad203c5e9ee564cd4062cc5c40389f0920b41380f0ae0b602c2b9ee7c4d497926a2642f83b17e24c3b805a7a59cac8c908e338c68c111e1842c85504e04c0880f01a244ac8d11923144c8930ee17c2883d07601d1b222af985)
(k 9 46 0x5640d96959c4e99b32629c1d83304204c5a4cd99330a5f4af83303e29c7b86f0760057736a5c46fc5798d2d65840288b07657c4c81110e10c0980309d6acd483f3265ec5b83315a1541c81f2665c42b87714e0b22643485507e0e45684312a1dc2b82302e7b9b50890322643d88f0ae1dc1b81f3c4c30ba10a1ec2d84b03601c60862c230690960940f81b022024018632fc7b81759caf9930860de959715690219ee1ee2fc3487908e23d33234e381f0fd12214c0f8170262cdab14e17ebb9e9031611bbab39c30bf57cbd30c09a7b8af15a2444783b03603c0282cc09b625e8234c34ccf486310629cb70b711e0a40f8071a20845d3344116e0cc5786109a0ac1382503205c09811c3491ab396d15a764c09c52ca28468a2d3260fe4f9ed3d26a4c297d2b24e45389912e24c3b8750e219c2f83d3cc15a1644c986624c28830e2054c19710ea5843b95f1e62dc4b8850c61843485d0960a511004e3384f08e07c0780d334c187f59d0289f0798830960cccd67cf699330a24c2f91118a2ac5383d0ea0830a659c25843334799ed30a314558750be0f4ac9112bc3b81825f99aaf8993521c44b9920af2f46483906a22c59c238193365dc2d8c98632ee57c7b8d103205c008bf30214211c1981115e0d40183ee358ce5988a81469c2d84700623c2b2f4362578249923c4289c734666caf8f70da3444a8910de1742d8470760e41a8230023d98918a22c192579f33d6664b89933022443785d0760e41a8671365dc9e85b046064008b34167a4d199b2c2344f333415e3041581f00e5e9565f48885763cbc935))))
(br 120
(br 103
(k 9 34 0x1cf00627c1ae2447157c55c40931146224418514d4de95b02608d03204d6d2d65943b85080157cda9811569e83f0b3ada122af8ab1fc5b41c83100628c458890e6144028254d7234b70b69ee4d4598910b5b0e20c910ee1fc2b84b08a0ec1a8231668a4fd9c11ee14c1081f036304d18ab116224398435b53d3d26945b4189a931e5e4ab9350c21441d82904e07c038b305d9ee6babe6a85c4b587301e10c8d1714f5af446804ff9bf30e15c299690d8aceed9c53d212c198070509163fabe7bce69632b666cab9310451870b614c138251ee19c048af15621c4086f07e1fc399670a213c2183b06e3aa2291a3045b96311212d6d3342ce57c3f85b07666ccc9572fa1849891b15614c1682900e28c4fb9e05d2c655cc083104a1688f0fa0840d8af1cf2be46c1b83301e77414c0d8130220053d16e0c45943a7a4da8ab0de28ccd0c799a649353f4312488391aa30c5a85905209c038c90b6004608ab0fa1741081511a5b4af80433f44557c3040780356d0ea0d3e24c46183f095016ab85189111e1fc1f82f01e14cabb3e2dc11d67021b0e01c008af58ccd3524d4c5)
(br 126
(k 0 0 0x0)
(br 121
(k 8 30 0xb1845006578b30322644b8870ea1941d82d0460840582043582d0461548d0870e205c9f3866d4bc971166064b53d2c7a173ea1e45b8498b69eed79330ee19c2b85d8c50ea1cc338630a6144248470860bc1682b03a06c0c81701612656c488790ea19c2f84107a2742444987526cf48450261fc0bc06a6a314af2660b51c4458830f207c3b8730da1ac2e84306a0344e85b0462cc2282f02613a22c3f8730521b4318430820d41780d0029a93318a4f83b02f80d0062bc2983b086b687708a1041e93518a1e42b9ae6a83342f8c502e2dc2389912e24c3d87505621caf324146b385199a86cd497d12618c2884908e10cd1)
(k 9 59 0x4d01eb38170226195a5a409a032ae4dc3d8971121642b85307a0d41881f0bb274fd9c53866d4c983b2c61a41b8c504e1d42dcaf2b628c0f48f3ee5f44c9a933610cc79873064cc5a89510618c3085d0960a41640c83d87b93e46c9c96a79cde99d2b61e4628a30ce06e1fc1d82336230cafa053ba72cd59653525c49982b324114b1a0d4067a4ec9d73a672cda9b12ca4cc8d8a312a1041d82d04a6686189b17628c478870ae0ecb735c55815b7c4c34dc5696b0e661cbc8112c681ced9933064cc6884f08a55c6289510618405926cb563c186cfb5e19c598ab0c609998f1922643184762cc1a1542683cf69e90ce244c08773e67c4ed9d31061ec0f95719d26a2ac3385908e0845983f3ba324488415b4bcb5e22c2f84502cc1f89735c2384508207d8f43a7d4f19d30e69e8bb0a62661241f8350660bc0981101a30cab95b12e20c4884f08a0929e98f67c6293e1ae3fa1b03604316ac38ad15625c4587f0e617c288bd8b335eb39cb35267cbc8d105596a24c3196911611c19834b3e0f213c358630961041981d02201c6b81f032b3a050e61141785b8430062543e8110ee1ac3185109211c228410661a47f1a2334f71770fa314598670c60a427a6e0d72d4f49b533e5e43c97b26e104688ad15622c2881f63caf01ee4f95a0d40c85689d12e144188353865ba111920dc6699d082074608048c91562643e8690820c42c8c113a25c3a9630da0f41a91a344c326a7dcd286305207c08cb486d13e124ab89926a2ac1e8510f61d41d91b15718b0820dc1582902e02cb68e2a7a27a030061422f87b0e60ecb18ab3dc176ce92a3249b0d4a7a1f43d86d092004668c90465987f31e3141844a83706a06c0c8170061a95b450a1b13a1d42e81b3a69e9770b3334648c505d1762643a83d0ee08cd1a173d66bcd38cd1660fc0face35615c1b8330ee00c7b8fe55cd757cd5))))
(br 121
(br 107
(k 9 44 0x7b8030023241b4cd05b2741982159c5a88707e4ccfb9db39a72cd49a53365c4b088335611c4f87b02db1e1dc2283956cc98c696b2c24e43b8750ce18c2380758c6345189709624c3b8750d208cb487109a0f4168211ee2d5870fe15e6ec108870d61742d85709a0f41d83504600459c9d07261cc29391a21f27b8775dc8d38a604ac8db04e04f97e669a932607c4c85b1630fe444388f712e0f43684b04206c4c8a312a6a44387d09a07cb53da0827ca173f61dc6495927236c9b3ae6d4be9650f216507e0bc0388d082c389d0f21dc0b85ab5e86d06a073d67a4f29d33525dcb09592aa084998d51921145f87b0be09c018bc961272354018cf12a5a43b84307b19a33c229332621dc2182102e2543cace87ceb95936a5f4d795e82c03e065ad3265849c8f90ee1c42e85b0aa10c648930463f98a0b314624c3b85d33ceb9b530a604998c913621c3f8790be05626c9983b00ebb9ed27a5a4b704a82f0460840089d63c23c318c506a00c5f8b30ae2dc43ad61fd35)
(k 9 72 0x913545b8a713e2344287516a2cc3798a28c4b88710619c3284d09e0b43d8122bb83933216c7b84116638a2442784107606d873549c9552c65c4458810de13410812a1fc3983f07a0ec1c83702e0540297e488db09a28cc519e4445b9a12fa29c6f415a07c0d8170060ac5196e669a932636c538b90f65f47c9a2c4a0f3da4c42e81692445c97e86cfd8430421727b9f93820bc1225f9a25543b8c92e24444086f14631a15c2483906e27c648a3334c98358670ca0bc118cd3965c4aa8c917629c4086f0ae1345199e1148d02e1aa4e47c8970fa1dc3a87109a0b4118389ee04cac91114e1158706249133c188210325b98102fd5b63c9b26218a044649b61fc05618c178132bd079a133627c1c9c10b48b90d21043084305e06c0888d0121642b85306e0d41881f0066a99a7950ca0530a5c43e96127228c4091116e2142683d0d13dc988a710e1dc19aeeb680352e44887308e0ec1c83706605408963166b3a253d272cda9a53025e4b89590e21a4b493d2622b4538a10f217c228272fc4d84d84706604c0893e2bc3387f0f62f219c2c847082084058030b33ce72ce29c3326284c09652f2014648771b6d786b57711e0ec198230aec5a233d64f42f82842f85b06607cb683900246ace6a85a4b083706605c0a81101a3246284712219c0f8bf0be1741d83906a08c018013546d9630b604c59b1ebd83dc5fa234427c4c68332aa0f40e85d07608cdd9a340273ce68b31165a9ad0b61ac008c508e0d44f43185b0b2154248410024893763cfa9e932674cb28c91b62ec0d9aa33d15a1d42e7ecfc9e3382684ac93916e28c428770ea1cc2b84d0bd9ee4dc208c90762cc3384704902a044029b6c393110e86cf29b52e22043f86f2fa29d35))
(br 123
(br 107
(k 9 39 0x9318627224c468810961242283d00e1ab7247c84704a08c2f8cd0816c42297a614b18d11321540be6a8cf0920fc1e83305204c088070e22f4f69a91a22341c96a11a4e44983d06609c0f8051a21dcc2b1a62416a674c48772ce5f4bc93906e054508950ba00c0f8fe2643183d0aa0bc0ec5f84901263cb1b1a5adaf1691a2334ac84117621c4189f0ce18c2d85700e17cd18f6095794acaaeaf9311461820c20c793657caa9ad34a4ccbb9ab30659c5d89d1e4fe8970365a91119e18c334178190261fc3d85f0b21dc3a9a90ba0ec1c83302a0440680e24f8f25a8fa6a93914613a7c86782d17e1ec3185f0ba1642382502a5e98909d344354b193d0ee0f41c82f1f208c27cb51465c86181b89b12e21c2c9a52c606c5f87d0f617c238450720940a83d1f25e9310fe174174ac839066044b943a6b43c81360542d2f43f85d0ae0fcb522231a1f4198af0d60e41b81501a02c09d1c47926cbb8650c61a40dc4d96318612c7458d3aa5dcc10790ca18c1c8f92b22c9aa31e2fc3f8690c2094bb8bd4367ec9899a1a30de608031a25acb393108a0346685708e0ec0a8a307e1fc3385d0b26791ab685e8b51362543e8750220143ce5a8c5a662ec4c88d0da114ac957284e69b12e25b4988a30c60ec069a316a1942183f07608c0b81f03200c00883136264b09d70a60bcd50de30ce99ad2ca4f4d597912e1d45b43a9a52fa12c3195957c2be27c1896d2d65941d8b50466aa012e24c43a833146bb85b48d16a0bc068d7a665e80c8a30ae0ac319b6608ac87d0f61741297d2f21642a84d09211c2284302e2844b9b135a2bc4a9a93121dc41a720fa274ac90215713a0e4c107b11a50931102174269f26d535)
(br 104
(k 6 36 0xb421821234b48db19e20c1b82b0460640a80915a2dc1288b0ba6a9b50c65842585916a21cde87b0c22bcbe8cd14e28c4284d)
(br 106
(br 102
(k 8 30 0x1861ec63c2d4128891161a41f8350660bc0697e044679af2c21840985f8451b62343d8590a610c7f5b40b25c8bf59ceb9b52ca4dc12a5f8a10bb95633cb18db1fc30c5d8410460740a81315a1ec1b81f03201c228aa2d61cc2d84708608c0f8070063185b49f1862743d86308e0dc0d81902a00c5f936af807e468ae0792ac1ac9f06606cb18198af0725b4ac933236444348a106e2ac2389d2345697e7ecc587b09b81b26c3d86906604c0880330c1144a87f0d21842d83f06a0cc0d813022034db5ec16cb18830c6094d2b4626c448470622f4b940e7c4f49c737603ccc9832ee6acb583b0264ccb39610d22ac6784e95a08307206c0781505e0341b807554b397e2bcb7)
(k 9 48 0x7242088d0164ccce89911659ccd96b0c20fc1a82f03a0349a9cf1126650a9dd3766c4d79ab31e634bb9612aa1dc7c8ad13e144c486d8590ae0fc1a82f05a0740980d0160f22f44f8010f619c0e8690be16c2b83f06a0bc0688a22c0f206cc297e5842d8750b215c9e8bb15e1ec109861843b8550770c2124f915ab689500681a98650b021864cc3083b0420340088f00e1b42a95726e1ac5d9c713220c2087703a064d284b07e27c3f8fa0710f2734e489703666cb18150da444c48bb1f22ac0e8990ee0dc2c84c86b06e0d4058cf01d4d45506b234c3106224479a52c212c0f81fc2b84907a0a40885a5f85d0235ad0b200c8918131e67cb19612360a45a5550b684f086bc98f39266cc29611164d47c8756f4302bcba66a50e87f1e49e89907a05789d13220c028015e49e8890fec094216d2222655f31e4dcc196115625c4483d06e0540c80b0062bc4787f07606c25b164d85b47f0b210c1e82900e30c5d80505b23512a213b2594f19d73a66d4d89372222645083e96d0f21d45f8291762b44483f00e59c26c1d88307a0948d57c0665d96b26646c8887515e2b44483b03204c018ab186bd9725a85e82303e0740d80b00625c5b9c92ee46c4c8830ce18c138172ed019bb2da08a36cb693e584558bd86903a2558f15e4da1f3b6184d79ab2d64ccb387506a0cc1780d02604413c3b80513a19c1c8270020d44f88d2b26ec5588901a08cff9c733a66c4c84f8ab07658c1b8190064d9860fc264298650c61141982703a05c0880b0da884f79d33565843381b31e4cc6195f16a5c8254c304a817026d19726f42583f03201ccf1cd0820541b4248370820cc178112c606c06805594cc9ab12a4443081702602f1b45089712a09c0e81b02e04c5a8050ea579810389370c60740d8115a45a87306a08d3d03208f1b4b395f22233c2482706a2dc5081b03205c0680509b4f4aa87a12a20c3386900a1149d2fcc1))
(k 8 43 0x30cad06a0c41481f00e05696e2d8c10e618c2984d08a0dc148251421b435867096124198310226683481900657ca126255caa8a71161cc2584103e074338630aa13c1d82d036064038030a72b4b68890a60c427cc13766689713a2dc5187f0ea4d85a416817012284568072f6104c78332c64dc8d98314e6943184b08a0c4cd03693715a1043c851076004cd0fe69cbe9792c65844e8c316e29c4a8770d228c3a83d0364d9a9176214b90c5abe59d069dd3a6744e39bb35e5844281f34a674f195533258c6789506a18c1ba726144c85f09b08b30cde9bb34a6144e99f33260cb69612ae5548886304e2e4538a310a17c0d88f19e5e85c81d89d12e1d43380311e1b41f83305e0640681317229c4c88b10a11c1295a764da9a92aa2244085f0ba0dcf9))))
(br 90
(k 0 0 0x0)
(br 136
(k 0 0 0x0)
(br 104
(k 5 24 0x9730d5f2da5a4c39650ee0940c8af1b67ece59c537a30c1085b4c115eaa84335c559b526629c44885)
(br 103
(k 6 36 0x55967236b4a0d3de7b4e49ad35258cd299d332614b09592724d45d97d17a2644585d0ae14c1a83103e0dc5387f0ee1c42f83d)
(k 9 50 0x608bd93ecf91b4368549e86f0ce06c5595f2c229c3f863020c338530921041f83103e0640880f00e3487957c67d650a113604c298c316e20c5684d1461cc3786702e4f8214378670c60142d91e27c0db7e6ec53806a34881284d2b5e584cd01748f3344f963036c79851d134a5b4538630c206cbd0dd98f31646c0983b2da2642183d00a07c0e8072ce315009bd39a754b089f09a1243c8711564ea1d362634448670662b4278d53b26d4d69653521760451b43a8650ba0d4118012fc4f87d0760c1a6a5093d2ce2642181f01a58c27cab89b0fa1ac2487104207c6dabe5849896d1350aa0f41a82904207c098ca0640ca154168591461f43a843052014b90e2d293a2043784d1350321a4c509d03e57c25841072084508c506e0ccb18f26d41a44e9633522853935c126e191a0043e8030c60dc168172444b96308a08c3d8331720f44188f05e5844385b0960a41081f03604cab8c30ca174088bb08613d274c381902e05408abe764da96518a4cc208392f4b881841a829036064009aa1d4ab8412aa4e45596917221c1080d1323ca30c3782100a2aa6d8578fa2ad3509a18d4f4c18710de194b49672c6584aa9391461342291a5c4428bc8450826a40c95a14600c4b8452ae59c9a8c31560840980c691a5fbda4f41d9611b62e4598430526b821032843036044009ae1c43483103a714de8b91161cc28845026035692f2104ab8ab354f18b495a5c56d02453d2c65549c86d0820f41481f2344c86508a064ab87104206c0a8132c20345097a46c31e518db046074b286d87309a0740aad208f36cd52360ae5d9e32d606935cbf33e2cc569633144d44d8c5092bd93314e609f233e5640f8c51561344b85f02e01c5a43c88510619c2680d0c21741b81900613c2582903eaf98f34e59cb195b17a28c3a83b0fe18cc9))))))))))
(br 171
(br 120
(br 103
(br 123
(k 8 66 0x57d792621cc7a8d510616c2b8610a24e42784b05e0b4344c88890e609c10800b35cc30ec2d4531060552d4548c343a85ce384304227c299932d221c3b8370fa3585aa624682902e1aeaf84b027c3b8610de1942f85b0aa13c1f83d06e0b41081d03602c028032d4d71fd6d41605904206c0780b01200d8102a2ec3f8172d60dc3b95f1ea0744986f0ce1842283505e0b4d7182845069f509671cd48130da4e41ac368650b214c2884f0961142183d0760b41081902e3ea0332215c588c3082b687312a654448e5ae25f5059e93b275ce99b534a67cc989910a204188a14d411ab6931442835059f33d278cec9d73a6714dd9b936a6c4cf9953021444a8810e61342583105a0a41181902e04ccd)
(k 9 47 0xaa57c8c8c50d21442684b03e06c398171061945488514621c3f83b03383b664c399d2d621ccb98f10664cad8a30ca1041e82b01e06f234d736228420cda87f0021b4168414646283141a7ac0ba0a4138230420740d81705a04c038050027a8a1146244279190760dc1ab3e57ccd1ce0d75b4d49791da2ec4495f272064be9351fa39c648b51321dc5498200dab698f2e221c3082d73cb32d6324af82b17614c5089511e12c1399a8d8d112617c218648cd41602c9896b3524e47381d12a0a91620fc0e80b19c19ccd062c384341a7accd97d1a21dc037867234328610961041482103a06c0199a16c1e97d05a1661b4338130ca13c30849066334a35b4ec9b1142186b4a362da4c43985300630ccb99307a0c4139651421a4ca97d2f24e4688991261dc2180f02143484f0960a40c817006b6962b885f58d912821c450430c0e8190160b40cc2c83f05a0740196610a1642884f0920fc1e82704a0840e81919a03c058ce7dc68c0e80b3d4208d108605f21c713423540b8325e11fce2ada82cec9d733e39c4a84b05217c4383b23cfb83f3d679cdd9b7342654c797f2d64c4448850fe1cc178130de0143685b0a213c1682904e0840f81d03605c17613c2482f05a014148270420740b8ce2d42d8cd85309a0fc1782758c4896670cad8e719203cfd14216216c2184107a0e40781f98680c649c337e684b58e71aa3442f8a30fe00ce98273143341c82d04e10233a32146654bc8072d61f4258430520640b8130a5464df9b134239c0e8bb132124128ed2e20c46a8cd07e02c4a88910a054cf8a10a165c28c2182103a628fd30567))
(k 9 51 0x5a8911421a42683b0360640981109f3dc5b5353d66cc4b96731e61cc18c51622544187f0ea18c3085d0960bc1b461819006091032164228c310e14c2383d07600c1b81b02a0feaf85d0beb69912620bcf736e06f30d7f0ea2fec195b12a12ab3859c1d83702eb69e936e60c1e95b1422742081b334d7026c4686108a1c43184104e09b57cd79952d60245a89d0f61842282f0220349f0d20fcf706a0cc0c80306d26a74cca8b508a1041f97912610c5889543680cd985f23cc195b266464b38c516625c3f8618f718218c0b84f35cd53b24c4548832ec5182c86f10e18c1681d03613a18cbd8512721745a87303e2cccf8a913225c4a87505eaf9a25047e8850178bb18259c1e827032bf8d106f28c59c3f42e834ff9fd3ee76cec9d53967ece193310618acf84f3ae17c28c308530720dc198110ce17c2d84907e0d4058fe5044386311e738218830a256c3083f0720ac13817016334ec87d2d23050d9ff3fa79cf19cb0b88130160fb7666cd72f646ccf8bb1864fa0f2c61341b81b0320542f9d73661c4b39411fa1d41e80306680335caf9411124dc7e8bb15a214398271fc6899213723cad9793ce784dd9b73666a4c38750e260cbd8b30765fc569772824c4548990f610c4a8850c21742583105a0740d817073afe379cb38663c6482f0fe18ced))
(br 118
(br 109
(k 8 37 0x4b84e47914a1d43985114618c1289b11214c268051421f23444285309203c889823f45e8cd15b22229c1d9861521843383b17228c288215048f18f1bcf39bb36e05c21837e618de2e43982b02660cadafe09d3e47f04e97a2b43f48f18a634aa9371aa304fd9c31a22ec278870b60dc179ce618b912a11ccf8ad14a1840a8492be264268390660bc0098306e0492a45684b0820dc009f2844da8c50222b64596315f5a4d481705a4108173e5392eccb9310f93043045c82901e6a8852825f8cf)
(br 193
(k 7 45 0xde3149c82d0d24d8750e217c0b8d117a12c278730920d41982f05606c0981101a0c56fcbb9d33a2714d484d2724cc288710223d44c8750be05c098de76cad99f2f25ac7c8bb1265f4568e710e4d4a097e6dcc99872361dc2d843)
(br 179
(k 9 36 0x23c8d1ce2f4528750b2104be8ad1321ec3881b6cc6185f0a610c2ec5687b092084618810ba1653919203b172264388c915a2740c8970f61d43184706e01d9705cb2e5f97f1761e4358431f254a2b4126048d8d50ee1942782e8810b20fc1a82103602c8d131186668cda7235510a0d3d2714de9b93025f4bc91117a1dc2582d03205c0999e02e81b02a0340599e17c8d39c1f7234cd043982b497d2f23243a85f0033329c8ad9331765c47c80119225c3a85f0960cc0a867126238cd9792c6324448670ae08c1081502602c5d89318c4c42584503a0543c8e27a4c08bd03210239e6187512e1741a81f2a4b582d1aa2e4bf0cf02e1161542383f1ce1645c82115a25c498770ea1c43485f09a10c1983105a05c04a623f91b5b409884903a01d6d2fdbf0de5e4648910fa1ec2c85502e00c1fc0d81701e02ce704e83cdb9872361dc2d8435ec04c80b00eb891a664349d52d6166a08650b31bd109e938a6f4dc9812da3145e8910960b40e81902e04c21ce733cfd)
(k 9 44 0x5a5849d3b272c5c8112b61340a9413443e43698f4127e4e89cb3526043a869172b185b4d105a0a40c8a31324d43a8690ca1341b817022dd8548ce6845697e6ccc99870ee1143022844984f05a05c3f87503a1741782915a5f8650c6144ad8b95a42589a84b3044d879052b3e6aa1b3ce4c47e87d0f616423607407805176112598bb0fe22c0282b5b50f9ed1921b4cba1b0ca3d4fbb362e40a4fd3625848d4427a4e29bd372604af91109a12c1681902e04c5e86ed6d2b63d45080115228cd899726668c369693ee4dc0886653136265cca8c915268cad8d100272cfbb36584af8b910e1465fc649bb40e7d4d199b2d613c2381e4572be6bcd196b342654b080d302324108132ed0d9ff3f2764ad9331822e5770e5b7e5c4b095f17222c43b9287c26818a608790424687f13a1341982d03205c4588709e04ccbb3e8842cc4585d88509606c3c86508229c4482d05207c078a302e1fc398630a211c1980b5a46938a5f872d6d2f60f4138110026a87b06095b65c7a8d508e2ec5989d0d21942884f02e1ec3326ec6a9c51665f96b0d21040091b1822444587d0b61642a82702214e28c0b99e824b086799319205cbb96b2c256c6288b03e044478535c45d87b08eb68b08c917a2ec3d86900e23cfd43e4cc5a4df9bd362604bb8892664447a8d5192274d18690ca0c59f1912aaaf83f45396b2222f4038890d219426817026584cf33e5dc9b9331ea354688c91762743d8190f211db71bf32e68cd099d32a64c8d8fd08e13c5d8910b21540195f36e1ec2d8275ecc33341330460840e81701626c4c8690c615c258c512e1ec3c84501a9c8fd6442c84917273843))))
(br 115
(br 126
(k 8 58 0x2b8a70e61bc2884d04e08c0989b1221341b82902603c5e82726e1445c86909611c1e82f056064088bb05a67c1c8173062843a83106f59ccb97715927cd28ad162bfa174027f4fd9f73b6764ea9330f602c479cb3866bc254cf314c688305688616c2782f0362ece188b0ce14c1f83506207c0580314e11601d5906e09c6297714260c3a98209f5fcad9712ca5844c81b0e630ced9d931a0cc0b8bb0a613c3388715b03601c0f98270c1b82f36c1363f8d787b09e1341c8b527cc9)
(br 160
(k 0 0 0x0)
(br 156
(k 9 50 0x5640a8110022d4569673b6764ea9b7396714e19b936618cd29a130210c0187f0ce64c509791f22ec4f87d0f61e43484b06609c0c81702617c05733220c3f8790ea1a46084b02a5f89f0c382980b00a6082159cac96109219c4f87f0e617c2099e56c8d38a36ce59b92f20cc0b9bd0ad13e1ec2f85b04e4dada7cce99b533e0575fc0e660cb083905e2e4568852b6bf8f22f50b9fb3ee754e293302e27cfe9db3b2734e59c32aa1d4059a509d14e7cced9d93ae754e89c5352594b088b02e004ad84702260cda96907202ccf81507f2ec3a85306e6d97719e2661343e5990720bc1fcd73ae2b42749142283cda9a92ca05c0098683d049fd3f66bcfb9eb3ce76ceb9cd38a70cd48d116660c998ad10a0bc0589111e65513a1141a754e896514e6d400b7a764b48cf0a60dc0a8111827cc3a97e2c43444887d0ea3e4b53140222442984d06e0bc1681702a30450ab22e45a8751628546b9af066694c6851146224438830aa13c17aac8451765546b8b30fe19c509b533cd8808217a618830d21943081d34a4e97e054089873de754db8ad08a67c274b14220cc678469463e4ec98d112154298516442da4e8891f2584508550a61441c81702a0446088b10e13c2383709f06e0ac0997619f5fd5b36d35)
(k 9 62 0xbd1fc5988509203d6d0f2054c3ace3e4648c314e2844f89502e00d6d15a29c3a86d0a20d41181501e61d049fd36e79ceb81b34a5dcb09372663e4648b913e25c2d83d01625401955314b53e66c43093539a72cd499305c8d117a13c138a30c22746488d11221c4285106a5ab3e7e4e099d32a5648c8db13220c348670c61142082f0260c68d610c9f0b90ae14c5a89d10a1441b81f67c488bf0c666c998b32b22ce2fcec86939a6dcd98150da6c4d299306e5f45d9370163544a9772c22844f8670c246899075186bd9df2b61222e43c8671aa324448c312e21c2d85309e06d6935260cbc8a71350ce18c308570960bc35c2583d07205c0a8110064898140277cec95b2b2214298371b35a406a7540e81333cd29550ce60c7c8750c65fcbb93526625c0f8d114e5ec9b8c91662744297a1e41ac4b97f2f656caa9371922244a87105a054059cb03e22cd54641e42280f14e07c5c8950d20b40a81101667cb095519e2142d89715a06cc5304c8847))))
(br 109
(br 126
(k 9 43 0x2983b03e04c079820ee25c2183906a0bc15825026044078194cd0f25a4ad594c787f0ba14433c248450760e41b81f03a04403805083334f69e93c26a4ce8952c256c2082b34ae885093113618c2985106a0a40f8051027a93904789b14e1d4318390365fcb8963186214b4849056b2810942744049c334a63c988052f65e85384313e1c4298350620b41580e25093e06c0c80530cc78513a233cc5142cb87f0ee1140e80714e1acd79df3aa70cd48892c20fc27c7944604d078cf10675cd99672c656c9b8bd0820f41d8370360640a8030890ae11c2283906e1e44d8032fe4e41a8bb12e5ed6578c19c4f81b1520990620a40f91e29c4d9a90ee18c4f90615a6949c89d1321fcad8770ba16c2c8570a60dc1881118a378e59860ac048050ad28406b26cc136668c2598f272224428750e218c1781b0a526246c268a113218c0d89711221432839152254388252b46289d0ba1fc796fc29c1380b0120145d84706e0d41882b052094098c51862a45089d13621c2882d04dc0f81701a334a76742584e8390221fcc51af1068d8c11424f9920989592723243685309e12c0b83b06a07c8314e2a44c84306e0ac018c533c1141584199e25cf99df3865f4dd9371321b42189b91b19e1fc159bd35e5f49c89510a1d42693ecf89d0c611e27c0d88b1121bc028010ea15c268510a51744c97d2c22742383b63c33c3a84757cbd82b4bb3e6604b383b2b633c4d93914e3b94e3044c86309a12c0b9930520546282508e04c2182b07502a4d88b2c62843b8bb41e604b395b0320ec6189d12a4e42081b17a13611c648c325c61c3182b03e06404abe00ceb84e96314e5c47f02d33d7f2c410eb189d11663ce89c53866ecdb9af09a654c691b0b629cb087d0860740b89f0f21cc3085107e0e41081b09f3241065d99e6e541)
(k 9 46 0x4f2b60e45f8730361bc2083f1a233c2684304627c1bcbe98d1628a4e59b735e67ccc98332e2944c8571a25c49b9310c6134a90fa1442c21b49b0b107a06c34952322af8b92d27dc6899a12e344be93726246c428631622b43e8770026349d03087910a18c1d82730420cc09690a122c428d193a82caa86b16d2f62743884707a00c664d517a58c4c96110206d8f08767c3a93659c07e664ca8a713a254428690ae11c1d839334cf95523628c4c8770ea1c43586309a10c188fe78ce3860c1a98d0626445899a2944a84318633c5189910a1c41762749f1325f4b189510a18c1d8370320540185281d0e601c2183103203c0196275cb381b19e608d117a0f4a91a306305e2c43f85d08e0dc1682b02a30d6d32229c408491a27fc5e4bd3c671cc1a727b8704aa9392c22a4448850960dc168030d62b45099d1322a44486708a10c2093e5544287d0c60f41d83703e06c0c81501200daf33e6085299e2f4f69a932229c4587f0ba164268470560bd30c4f8850ee144268450820fc319ea6d464a6a31414a274b88851a22ed8d15a1841c8290f25a47a84705607c628a71122043f85d0b21ae9c9c92b62e4328aa83c8810d206c278830e62a4c89d139a3dc3298d2c20744387f0c21442186b8c52742681507f13e1145d04e02a688ad4e4d091b1722247a85684f03a3547aad25c431e5c43f84102a03c2e84d2a42383705e0ac008d514e2242782d05205c305356056d2627c941))
(br 66
(k 0 0 0x0)
(br 83
(k 0 0 0x0)
(br 126
(k 0 0 0x0)
(br 104
(k 8 54 0x8359c2d00246b1a23cb095917a1a4108990ea1842481d02a608b908a0ac1181902e04c3262542784106a0ac0580900ac8805a01c8d2ee4cc3b82702600cc788f2c621c0294a0c4bb85309a11c178250423e4998bb0c60bf274bd38a09c08a7285d6d3a6254b084916a824ec9b136a2644087b03205c17602d3903eaf9ee1d416a354af9d337a6c4ce99506a644b896b2ca564a08f908e0bc9c81736a2544084f3dc998415a4c195b08612e28cb09331aa2042c8550862c43a8690a209c0a98a1722944087b0ea1a42f85d0b211c1c82b0420551935cdb8c902fe28c438772ee1742d8cf0cf155109e938a054de8b509210c09a721392345286909210c2283d07204d8d1aa0943a9ae80cd084103205d6d00f6135a34e46486316205c0a8b50ea1a42f9aeaf9d736e67cc197b2e25aca093717222c448730ae7a80024697a668ad)
(br 107
(br 96
(k 8 42 0x2707e21c3b81d13e1841180b13a1c4328550a20941081702230c528154650696316677cec9871720b4e59c735264cbb8792da57c9a81b033c0c81702a0143eb76aaa2342e7dcef82d30e564108bd01b9aa65cc997d2f25c4b18870ea0bc518c317a1f43b8530860f40fa1141782d3547cb1e2e20f4178c31760fc138190ee1d421813444b095916a0da332814fb9f53e276ce19a92fa2f4ac8a30c20840891a67ada60c5c82c40189b18664cd198302a5c4078bb142c6a19412694138250f22f426ccd3be4cc5c8770ea27c219521cb302b6959142254368c0ac25545c82f57c57c618b101a31e8d931082334f19832e25944a96b2660bc518a102ab49ee04eada7c82660bc068031761dc1b82503e044f908608cf70a504a08c1081d0320341f81701e678b11acb495b172254618b38b108a0543c8a10c610c168215644b97f18a6dc5998316a9c8c9)
(k 9 50 0xc7abe6f44b8712b24cc8d8a514624c2784505e2745f4ce8130da28c418870c61840b85b07a09c4d99532627cac80b1aa11c1c82f2ee3342f96105a46c4e8a50a24d8c304e1f4ca9930b606c3f84f12258cac8b902620c318550224449985108e0bc23664cb59692ce5641f81301a1fc17823036045993345d8152625c4b08a30ee17c30c5184305e5c4cf3b657cf7126b69b706684305ab695f0a9066ada6a83d014c0f81b03205c0980f00a00ccd5b45485109e034cf18628cf736e5f459893634d498328226437a5e8b285d0920b40d8152ee07c0c8170220247b87b98612c5dc1c88f0ba1641b81902e044810462d50e83f31a1545187d01ab69a112a1dc288bb8c34467bcd988319e18c58a2143a82d0098d2fa594b19550ee17c2a85107e08c0d80b57c02cb93e26e4da9950f21053904e84a2ec239d338a6a49989f0b27244a9a534665c0f961132064259ee5fc598432b22c4bd0e489512223c0b97a619b730610612c973e26e4da99531a56c5c8b51461dc2a85108a1041f8234d48c8c503769ca1b34266c0595b1721fc2898ab6a153d2764e59b12c25048c8f7166244438830ea19c3286109e104198f501285d87f0fa1842e82703a0940c80b5b42d952684ad98316612c12eb693a61ce58b92f4b598d2e24c46a9f209b0f6067a6a2843c87506a5a8953540cf70c479332d4fc977382674c898313a2e4508750d219c3184b08e114208132f4ca9591f20bc5b4b896b2ca564998a112a13c179315a4518933dc3351b41656c2be13c2282f00a7c98d16a28c3c8770aa1442083f0469c9b72fe2cd81))
(k 9 52 0x18c419361141f83b0660bc0880d00a12a28411ad28649981304183b03600c9b4d430819304ed9830ea09b0026640980516a0d69a8b10c260a194267b4b39612b230c4587f0be05c2e82b08d8175b4bd2fcda8ad060936164508730d21541f8351720cc0989502203430c3b81f1061ec3c8730d217c2e8550820fc1982300a03400abe0bc16ab695917a2c44c82f0262842c8450820d4eb9a52ee2543d85f2c29a85b4bd5a5811ea7b9b73225fcad8c916611c2c2074b48cf23412a15c2d84d07a0b40e81930c3286326c5c9d314204caf8b10f667c3183305e014008bd01201c479591722c45689d09a05c0787b0960fcc082327ccf96131e60cb396326620c3986908e0f41d8370360640a80308b022ada23c4183d05a4dcbd9365845697e2da678131610f61642884705e03c4d83f1fcf736e668388370620840d81902e00c0b3845036064018010c6b6a194267a4e28992ca2840a823304109ee5844497e4cc3e85901ed5f3dcc336e644bf95b16611cf928246462897))))))))))
(br 141
(br 160
(k 6 32 0x4d9aec78b514e1dc398b304f4a93b41669e9e2498bb0ee19c0b9ee82c2599e0d6579a71f22fd6338a70cd598b346684c29191862ac4f87f1de1e23b4568ab14226c4389f1aabb82cc3386358d6537e67451955)
(br 86
(k 0 0 0x0)
(br 120
(k 0 0 0x0)
(br 199
(k 0 0 0x0)
(br 172
(k 9 56 0x17b2c62ec318af0e619c1982903e23d813ba764e388b33a1547a97f2fa554b68952622cc4988710a204378b6851082b49a930a584648a71464646287f0be29c3b8730fa14c2786305a0ac8c85109a1041981b0261fc0789d1321d42f84707a09c0183780f2f46499f1820a4274b18bd10a1e43184107a0ec168230360640a8033157f40278cd288f3f67dc1b8b702359d119fd3b6764e188710611e30c608b710e13c3b8830c20ec0183d57cfd03f9ea664c89812aa1bc3184f0922c44c89515f18a3040e8a716e184168270360245f8951065ea7219a304448770be2ec3f84d08e0e41a83304a17e12c0c87f3dccf05b8cd36cd10b735c0538430720cc0bb323c84f1ee3143689113a23c3786904a114cd06f0da14c2183f03a04c3c8bd8970f61dc3a86508e10c1d81f01a1e57f41e76cca98310659d8130a5f44987f0c617c6881c45986932a554dc8fd304d297d342644c29712ca4c41981b1ea29c4788b0a2104378cf12621c4087f0f619c2f85d0b211c148195a4d4857c2283902e00c5586f12e07cbd8a70d218c198072f47a9611422cc4f89b11621c3f8790ee1cc3385f0ae154288490820fc10a7277979)
(k 9 63 0x1820b42d89f0f610cbc8790ba0742c8411ad0fe1742082d00e5e43d85f5ecda9994327d4e29aa88cf49d536e644b893110219c2388f17e84cff9df33664c3187d0f216c2384306606c06ac67d4f89d538a6dcb89310263445e88f0de2a4428810c2154cd38e5845188b10e7b9f734233cbe8d7192314598a71321860811767ecec8d51921341d9ab03e16cc33350b9f73ea684bc9711261d42f85d0c35a4f38990fe18419ab186907617c2d89308a0b40f99e768dc8970aa0d44288b1060cc3185b05206cb39d536a6cc4984703266cb09913125c4988b314227c478810de19c2e85909a0b43b45784b1422944f89b11e0f4cd0b31926cc4b8850aa074038052f211468a0936e264b093105e10c5b8a70ee60cb488f0de19a769db39a24c45b1a744d097d10e1fc3a85f19e7782be33c5e81d15e07c029a22ec068171661642182b016618ab13204c4187f05a0843c86b0d219c3185d09a12c1882307698605c4f85d0ce2f4438830ca18c2884f0960b40195f19e1343f9b62dc508850c23dc644cc9650ba5843a83537a6e4da9b32d2694d0995132634c497d2f227c4587f0e61a43285f0ae1542884107e0941081b1da2cc508870f21dc3383303e01cef0fa2ce27c439611062043d8770aa11c1b82503205cd716a26d39554d49a734661cc29811fa3d45c8b1))))))
(br 153
(br 172
(k 9 61 0x11e12c0b86f0ce18c3085b19215c2881f026b483dc3283f026b48c50a22940c89d132df9d12d6654b8848b3215eef87707961cc139a5e48889310e67d069f115673cda9a934a66cc89853965844d8f51e62043f87b0be4d42e85909e11c14815e5e89d1161cc3085d0ae0e42a85102e04c14cc38a10e25544487f0de1442784907606c0b80b08a30ce19b53062ec28c3085116620c2995e7383085f0aa14c2884b08e1041f8390560840f817026044039ee1dc39c4b88910e20c348650c215c2884f0760e4188233cc7aace29433818778461817022dfada6b9cd396694d099b32a4d44f8b69a5142264458870f61d43985b08609411ab66045589b4e4e38254028f71160ac7a8bd14a2741882503e00cef13e21c1989b33e444e89a52e235d009cf38e66cb08d1146214cd0a30ca1842d84f0860ec0188303d192134e98b745687d05a0940e80ce19a30fe644c584f062224468a330a084458650ba16c1a82b00a244f69b72c20ec4386107208c669e70eeb38a50e70ee619813a271c7a8ab13624c3a9cb0ce15cfd0d502c45c84702eb386281b1866dcda84d39ced96114a12c1d9a235ce59a9342654c086713e9c9cd38e6949a9712d64c4888c9156334116739812da5acad9351ea12c558930ea19c2b9fa66cbc89b65cc98a7)
(br 176
(k 7 51 0xb389d1521f43b86f192609193d20f4ea9b31065ec3d9b5326644bc8a71e617c2784705ac6a194026e4d29891b102d03165c799bd1762d428889052344c187d1ae8ace98a310a07a20ced3f65a455b1a3dd13a1918a204cd0f2aa99b041841032aa8c52f62ac5389f1369c9cd26a5dc888b105b604e59a934e68cc29712da3f47a8b9)
(br 170
(k 9 46 0x5ad992fc4a84302a30c5b8031660443683f39e6a9b336222c149ad33662c988a914e28c4386f10a2d675c5999ac69912b63145e8810f21dc3a85f0de99a057b7e13ccd40a7bcee9c30b62ac4984703222c4385f08662438b1e1d47b9791f22d433809b2fcf75ec6297f0b60351663446281d12664c2f84504ec79de7d4f18833a6724ad8c31762dc4587f0366aad25f41dac68f31321ec3b85b0b2154258450860447b9834e42341682b0460840c81702602c798bd35cfd8e7061867cc113a1fc318610ba14c1882903e1b476a0d36a624258af01710608c3085d0a212cd110a1767985797b2622ac4287f0ba14c2884d076054f744e668f90ce19230c5d82d0b62cc4c8870fe0cc5b81735c2544586f39c0facc84a99a6a85f6342142188731e3dc558670ae354da87b0be1640d99108e624b88f31021fc3c86f0ba13c0c86a8570aa13cd705a1de35c4498d1462046f4f32e22ac76885334182c68cd0ee1546288105a1e43a84f09600c915a417e2144181912e6085f0ba06c2d85905a1e43a84f19a63cbf95b2323245d8a9197002798b31323e4db8ab2d40ac0c87f0fa1742b84d0961142183b0720d41182740c81760c619ae62c458770b667c1accf87d0d219c2e85b0ae11c129e66dcd097f31e18f1e6264bf89506a689de2ac344c18bf0fe0843e86f0f21a4338f309a0eced4e567)
(k 8 47 0x31e77ceb9d318210ce79c714270cdb9b135269c4599930a5f4bc97112e1c48c8c91761ccbb8fd1e230c5b8930fe1d43385f0b608cbf83f2723e47387707a8e71da324178c117a1f427ad239e7e4429f712e76cf598b30a5e4c38c11862ec3f87d0f61dc398590aa0442581701f95e1da5f81a205405b325f9eadf8fd03195e5dc6187b0ee1742b83b0720d41581700673ada6dc788b70b610c11818c7a82b222604bc9711f23b4648c10f211c228cd17a2244287d5a57f59c4c82e81f002cf8458d50e619c318610b60bd35))))
(br 156
(br 160
(k 9 44 0x1a32d2614598a112a1875b41780b39e6c4cd9612aa3c44c84312a1f43d8750b60445882d26b8f114e1142089d5b43a8ed132b19d93ae70cdb9b534266450b1e59456c099652dc36c8f56cf99e73c66ecdb82103a05c4f8510362bc048911ce714e19b534e66cca98911a2cc788b51261ec3c8750e61f4fd0c78c399e6acc98a10f618cdd8fd58d973ca634778c31561fc3e41c9991a22d4c28c315a0f7244ef31a67c7eaee2aa3cc2a8b50d261cbc8451722c45687b0f21d43ba69c3f9a32ee5546187517e21ccb87b56d6d4162cc0c8170b48670c611418ada2541797758c5582d5630f6114189c337a6e4d998b2fa5e4bb8f70c205c098ad0ea1740c8db0db03e174a935e6442a55536260c558a1624ec9a12ca39c58cbe9912f21f4378172da2c6744e28a136a36c098ad10a594cf4167fc5987b0c66bc558792aa5b8468478cf36c11c148033c4d39a12ee2ac3d8790ea7e8b68750e618c2e8570a21242083f0720940f9de2c62744c95558567)
(br 170
(br 109
(k 7 25 0x14a768ce02c2884708606c0b8030cc93a4d8f936a6bc5d95f0e735c5589509e33e04cad8511822ec558990c61141182102e034369da0d10b20cc168bb2b629c5088b112194f910a52afe33c3043f8790ee1741f82d0463443784904a7b8f30428590a61341681b0320246d0a909a1241693a0443ccc53b26b45e83680f3b5670ca96d3426244c84d07208ac69611e6284448850a2124168111ee164f93ae2f58f)
(br 107
(k 8 39 0x59cad95915e14423c1f99e60c4e94a814fb9d104a734d69a53425a4b1961166264218270420440785dd932c6804f29a12fe56c5786509610c1096503e06c478c7ad26dcd997d12a4d4598991065e9b53122cec69bd11e1ece89c738a654ac8bb1021dc3082503e05c078312c6adacc9ee7dcd99b72b62cc4c8152c66b457843042044b49a233213e254608a109623c2b84107207cc9ad272cd79612be26422823042628b707f35620cc996513e72c2282948d3dcac9ad26a19c3e9e61930820849d39c04d83d0660ac0e80900236ada294288b715227c1c83502e0446097e7acec9cb3866ccdb98b26a1ec3b8a332657c5d88312a1e4b5)
(k 9 70 0x30caf8610ba134188091227fcad80fc2c95252a0139213c2582f05a05c368293426740c9da734de993312594508511822dc3b9590c316d0ba1441f83303605cef4327b4d99e136a624be86316e1cc0f89501a294108070950ae1cc3185109606c2083f0720cc1281702a044058011da294bf3260f60541b4a90c61742482d03205ca33062be2fc378a71161dc1b8333ca18cca85d0aa5a41f825564d113e1de57c5b82d142274429a51025e43a86326a08c1080d0c30660940880719e2843787f0c60fc058731da5f99313e0cf046044029a24d45985514227c3f87d0f65843a8690c613424839564c185d3140de0840f81b2d21c4259792ee5e8ab0d227c4187f0ee15c2a85109a104129ee14a2bc1488904a2043d8750be1742c85509211c2182d1227c8b50214bf10214cd111608c0a9630b61642a8292345aa1d3d2794e29b936264c4c87709a04c348451762bc3394a75cde87501bace5b9692b21f40c81705194a6281140a764e89cd35a694d097b2f25849a8ef14227c3f87b0ae1242384304e0941080f3cc4d85a85d0a600c1c8b30578913144581d41fc4583304e044078012bcc52fc2fc4f0bab388739a71cd89ab14e28c448650c20610ba0e4088032fc60c5b8b50ea124119770b70660444599f2fc5b4578891021dc2483506607c0b90eb39cd36a3ccd13ce72cc997913e19c67cbd8610ba0444d81d4608a70c60540981115b0662443786b0260440195e629f335e3e4178b33626344485109b14e02cc30ce09c2b9e50ca1840c6579a25f8688b51422640c87f0f625c3e8670c65645b89a8632f43499313e26c3b87509251afe73879)))
(br 198
(k 0 0 0x0)
(br 215
(k 0 0 0x0)
(br 172
(k 9 53 0x10613c538770e61bc338610aa1041f8193044985f1021442482103e1fc7e81b04e986bf98a22c2f9e33b6764ea9cd38a70cd684f34a614c096126a12c1b8870c219c3183105a57cb188319e27ce88891ee7bc5083dcbd0f2104108672c42885886307e0ec1081d032044279822e45f818c6d03c986154418210fe1dc3786b08218c3084b05a0649d3b26e44284d1fa7a9b536c5787b0ba0af2da05c168832c229c3783f1b4bd9fd32a1dc678630c21741c82542083b05620c1c83702e0440ab3e5a45392236cda98730658cad8bb14a2145182f45f8a71061dc258450de18c2e85507e0e41982d02e05408809002778b73d45c9a22cc2ce6cccc9e13ba764e39c13726dc169b53526543f9bd30a204c197d2ca1e47a81f1b613c3d81b15e23c4388309610c159ee0439ee5ead258c1f8c50422dcd70c516e2244284702a044b69d93ae6b4d49a53426549a87d13e1a47a99330226c7b8a70fe19cf30704af6fc38e17c1e83b0160143e9a534215c138093366040d8031e613c188a10d20d41981356c6785113a5f439b3e29c1df2bc1a82f046014608650c6094bd37e56cb28910ba65cc186132617c2d87d32a584c089f1361e43b8730ce09c2b8550a21041f82115b0ce17c2e8ef274da8b295b2c233c5d8b916227c3e86305a2cacf836af65a4e898a3466bafe754438458cf0e610422c2e44884b07e2cc428770c64e9a21e4154fd36a3cc70cbd9d936a33c5d8b102e1c4b28690a60e4ea83c966854e996107f1b60e44b88b0ba12c5d8b916e1a409afa0fe15e1a40c80d275fd3141060b41091a2cdd159ce7)
(k 9 53 0x5a461cb186506a06c0c80b00e3b4349ad34211c0b8af1325e4bb8f91621f43d8750ce0ecf30b494630e11c05ada58d15a133a673cd39a32be25c3a85508a0fc1081d01a1ad594950ce10c119e260431ace1c32fe689791325945b87f2fc5089f1361e437ec39ab0c22dcf39cd32a25c3d86508e10c59d7f39671cd49a53464d44f89b1991361842f81f09e0fc1c8bf0f618a2f44186b0221441d82103e06c5a9990f61842d84f5e4e49b930221c13d690ca146274d167c339ce5840791ec5d80711e02c4d8770c216c2b84f08e10c1d83906a00c5f82310e03ccf9ce87ce798b3024d47a8a512a19c54b0609d30a3049a9ad3566a4cb9810860640b9a567416ab38b92be604b08a91f220c798690c611c188b39611063c4619e50fe16caf8b710e09c3384705eb485b84711e519cd3564d460c7a8393867dce289b3826f4d199d32a614b095f3023e4498690ce18c238450620bc07b5a72d6d1a130e1740996519e2ec4f8830fa1ec2c8450860ac118170220450cadf8b713e17c1c8870f61842784305620ce731e62c2d8953962945095f07f18a7c9352f4d7010ce71ea044ca98f14a0fc7996542e7c4f79eb67ce79c936e3e44a88939a344b08ce8a116227c428830ae1241a82117ab481f23cc2884b05e0b41481b03205c7684f086c787a88910e1442789b57cb09e316e33c63ca35a4e796526a39c4eada2843c8670be0fc1e82d0520240393639c4a8650c2594519351da2ec3b82733e7ecdd9b7356084d496710e1cc288430720d41982f026044068c340675ce18830d58a109e02cc357cf18cf14a264fd0fd3526547c8f30a213c5889f0825b44d55f1fcdb))))))
(br 154
(k 0 0 0x0)
(br 180
(br 160
(k 8 45 0xa32bc458730061b42b84f08e66dc32c6844ec9d736a6746d84b05e0db33cfd1ee2ac1d96142668c7c8f304602147e8af13e1b40384b00a67bbe36cf396b086ada0333a4c4cd87304e26c0b9831f22ac11b0e2fce69b334a64cc68a72ee5c49b85d06a1520d4178130224c42b6768d713e224388f50da1442784b05a0446a8b10c60bc0b8f139a6ccd099331a4c47b8b314e1ec16633c6d9ae4c43682f04e06c0b86a8c90a62f45c87d0f219c2d8f905a05c08b82894c999539ab19c333a5dc55ada75cb582905588b0c208c0e99b33c5a9313065dc2e83514e16c3193714203c4b89b13e1ec3c8753f58f02a59930a5c4b59633822f4d28578ed1a22f45c87b0f21d42d84363d5b3c66d4d99792fa5dc988f70fd12222c2d9c90f214c0ea7e86d17a2e45a8910e219433d3d30aad8ddb660fd56c5cb825e56715b594c998d1f2cf85488f0ee18c2882d052044ef)
(br 170
(br 102
(k 9 30 0x11a11a0bcb882d0263145085d0720d2044795ed149cd2b62f445826c138130120157b036354608a319222c2796114259cc334263443805cbf10e1f42a8110860a4b1ada17e23c518132b60bc5987b06e2ac438830636fc4898d17a5d85b06a84d05ab199e3aa16c2982b09e5dc9b88f344cd9fb26e2140b83916e13c238432ca0a4d5af6734184678a70ce12420a32694c48b085088316629c4a86f0ba14426849012bd80ad8f0fe1cc0f8c916e02c598950a2b3a1b2e2235e508f0aa12c2386f1a210c1a82f60d1395918a1da1520a4048ed2344f885016af66ccf295910e194319926f41a40c857174174b72c22f62440f85d09a064068051b100e2341e82f03e10d9936a5841d9aa3c9de35c5a9de5ecc897110a5943f9772c22d43686909a004bf95918a2dc58c553c6344cd814d9967cfc99d04482f6c40d81711e7845998f31a5ac6785105219e2796d44e564628950b758caf0bfac67ecea9c9386674b08830ce0823145a885032344398830f618c2383559c8b0010b716621c4287309a5dc9b823b5656ccd83b674b19e52c22d43486ab7a16a35c651e4f30688b72cacc8651922acb69832322f4539b637e4c4548870a207ce69b731a5acb08d715625433877ace1776942e8550920747958915636cb68790ef17e2844a84f0362344187b08e0bccd9890860ed7b1892f6b1b1e5640b22a4488890ce0e44aaf60bc4684909e624e69bf376144c69712b22d4798a711621c3981f4dcf7)
(k 9 45 0x1de3b46b87709211446811ac799935c02535d8f13e5ec398091e6444558910b20e4c506a074429fb19e854648b311220c778ed5b43d8b68f33446540a8071463cc5089b0c61141a87d0ce36d8d16e026cf75ecbd19e0cc8c8a91e63143c82ee58de5306694d095b026464648c50b22cc5388b0f24c44288310217d8f0f71e622d15a1541e7ed099db262324428731ce2ec478871061dc2d84b086b3a170bd10a1b44184b04210cc99c938e6acd29792322ec598a713e1cc1b80333c558b72feb69712d4ce95905e13626cf72ce56c8888b1ce36c5f8bb1123446780113e1d41c83304a0142d48d0d20ef03a3e86906a0cc128056f5029d936e5acb29371922dc5089502a11a3ca3eb1a6a8a914e1041762a47c89b0ae0e404ada2844a98a864d897106d86903ede9b131e5c44688909211456442bca64c4a9310db09204c05803674092215e5136194308212eeb697a16d634bd836b725dccc85b4db1e4b59613b4c1))
(br 187
(k 0 0 0x0)
(br 172
(br 126
(k 9 45 0x1a526e314308b7116224b884704a00c0c907a0ec1c81302209cb2bc213e1fc2784707a0ec1c83103204c01a62192064b383b03600cc35fd11a013fa7eced9d934a6544383709b93630c228bb0fe27c4383123ce18832be6d811a6181b02a044038053bc668b10fa084b195b1922ec5b8b315e2142e99e14e00d9b17215e33c1a8c30fe3884b08e0b44f83906a0145c81b0d62342f85d04e07c0e89b302674c898516e28c448630c20c4108130810722e4e99a73766141d98330208c9e8b711a19c028b118228c44861062084b31b6199674b89850c233c5983503a2c4608510fa5b4189830e264afe21c3d84f11e18a20c2e84b06a22c5d83f972834448630c210c108230bd05a0240282714602cc91b610a2cc4486308a0bc2f90eb39a505fcaf6650188d0427ecd29f73da764e49c70de174339c3366644c093d06228cc28ef0da2cc1d83510e20c3085707236c27a6e7382f489162694429952e221c619630f608505e0ac1381301a6d95b0f6174269927dccd96b1727a893)
(k 8 28 0x2c4208d101a0246d3aa739a52d657c5189b1261d44dc0580700a2ac5183311a0b4b38218353bc5380deb388f7943099f26e1162dc05b46738911265e82106756d1b4ec9812d64dc508690b31a2284418690ca02b0f4ef0c2884bd27a6a9630369aa58cca96726229cb28ce96d3fa764d093139a5c44385132a594f505b9aa678d116316e06c578951426b8c517b18a2cc4087b0d61742884d0661bc6b96d10e19c689e64643dc3485703d12a2243986109a0340284581b02acc9aa1aa0f40081d34a64c7a88b1ee21c4086f0d21442d1991ee204378690a210c1c8ba4dc799de7b8bf1021ecf09c32b64442e8bb1722ac4a99930e5943249885118207c098b114e2041d83336c5ec8c88d11621c2e851066b198118a12211c008ef1a22cc339e66741e66a8012ca314588a711a1b4754ef2e2464791145199a1e61221b4338610aa084c1214c285f))
(br 83
(k 0 0 0x0)
(br 152
(k 0 0 0x0)
(br 173
(br 179
(k 9 40 0x7cb0e0cf02ee18c39832bd15a1f11e12c2182302a48f18d8f5b5069d70cf10613c7697f2221526da1d41a82cf58bf34e30c3f87b57cb888719527a3b46a87d0a213c258c905e0b414817182214ce8e711acf86247391617c579ed41e82d019e93ae60cbc8d71923045e8850fa1e431813d8757cb70c331233d6d45687d0ea1140a764e09113761cc798cd17a1dc258a112a23c2d83f03adf99506363c5b97f3f674cb886d83167ceb86688f0062543f87b0be0755f31461c376ccafe324ed9d93066047c8bd10e1d4338d399b22214c798ed1923045e8850fa13c17b1e67d07a0b3ae5c43cac66dc2be6d9853063243181d30e0cd12e324188b70fa19c3b9b660c5a8951121340f81d0ba588613367dc5788d0f613c1ec2582b18a08c13ca14121842e81f39c1ecb90619b61830566d87d0ae07c4a9627dcf99db3362e45a86111a1ec2d84d09e7a8d19630be15c2581d00e66ced3f460c12a0b4088071868850ea0f4168047399f30a184fd0be07cbc8b936c5a893068d9933cb688b0e657c5d8770a66c4c598106e5fc108650be58c4487507e0d40f98315a25c388670c610cf110a1726885c8c33548887b0ad0c503e788670721aa5a8413cc16a2844886909e105ed10a1642286d3e519)
(br 158
(k 8 28 0xf915f1223e43182b1ce2bc518610be1141a81307b03e7e8fa624c28f30ba1863544287f0ba614248c78871ea6798309e1aa21c3786309e07c099ce3e42c21449713e3e40580900a3cc2e9890fe354678b90a60b4138cd1ce6d83562d0a9631f22f45d87f354518850e61bc3684f09236c679e32fa1dc316624ef8bb2fa24c5a8830f61dc3884d6ad5f03466ab3e9bbe61e6624738db0de1759d0e09da1fc248f90e213c268311e2114208e776d0c86307e8b115e2544987d122234448790e214c268450860dc1a82f04ec7b0e86c30cb898117a2543f8670a2b191e19e1e43a8730c61841a8c288d3546d8a916e39c7043a985152c49862bc108b716a254448830fe1c43184b0620ac5889310a1ec3386112e17c248e70ba16cfd2841aa05c0780b13e0258f1862ec508950fe1041581399b3065acb08b930224c308870b607c4086302a3e5892be7d4e196506a96ac2857ae26dcd7)
(k 9 59 0x34abf9c33fa7ecf791132a224ce83d57f3123e46a8c910a594d09b741e07506a090d262cc08ad0965c4d18ccbca75cea99536c4988f0db9995fd832c21e15fcce9c9412304fd9c331668cb089311e22c4196d32ad39f710e13618ce98850920c4c196134e6544396317a3043e82d15a2444488109a3b45a8af04e2343d84507a0e4788788b50c20bc468830b210c79827354bc9712d624c60c4187b0b209cf940666ccc85b03d49f1e60dc178f110a0f40d8ed1a219c2d82719e3045e8ad0760d401b0e6dcb88936ed8f0fd2222ec5a8910cd3cd0e9fb3f27dcfa9e32e2594f39631e239c648c316e24c3d8770b62bd3702f82b04e07c0e9faaf9039eb17a664c085b192254468890b214c2483706a0c47c9a544a114af9b92e22e43c8570a207c2e42c85507e09c0c817026ce8344d086b0c226d8941e7bc648c117a2143c9192be60c548870f336ccd0f906a07c0d8171aa04c072d298a58c688ad0d20bc329853b45884f06a0641882f026034048790e61c43686107a09c0f8070d21942f85d07e0e41681123c1991e4418750e61c43585f0720d4188132e20bc8f595139ef3866146481d0363d4dd9b72fe1fc768cf3ee76cd096b11a2e45784d02e30ccd8b50f60f50c212c1a81d334f101d41081301a57b061842f83f07209c038479b6738933f59f)))
(k 9 38 0x122094009ea06d2f43dc478b716658cc796a6144083f0f21420fc1e80304a0442a9f20bc6099d2320b45c44b82f12a24c2587f0c61841687b3c4d72f64dc5682a4f536c36c508bf31e7dcf19cd096684cf99d16e624b58850525942882f05a05c0a8fd12e2445a8b311a2c44987b0f215cb90f516625445885102164259de12e3e4788b310a1fc3c85d0961241382e91a768b686909a0b4c69c53826d4c88f51623bc5688908e254634f1312114d507b1361e42b83f00e0146a8bd0ca1040f81d032234408910ae0fc0082f026354f73c287cd397f2323f4768b110a12d8b42a76cec8ef11e71c62c5697f1221a42581d304599b30693126444d8293c22c4468850920f4408412fe08d3dcbd3b62d57b1ae18c0d562dc32f612cc49e93ba76cec9d73925fc8c8fd1da2c45688f11621441887102b38ed96d02e6acd3851326644b584b0aa4647e89b2f636c5a97f0f230456863052c39630b089116a2243d84d052c48bd342204bf9e936669442b1e0fa0ef5ec678b50662c4438730f207c0d81115ab28850aa1440a85e8ad11a21430849082f198f31a6243d83d5c4cd))))))))
(br 160
(k 8 41 0x1843c9b63cc4b89311a1ec3a85b0a606c0b8479a269cbc96b27a10d9f2621bc338d72c2324c78a703a21cb59a512a154288493322641895b04230c3b5672c22f46482bb22744d59950e60832ecdb3f4689d53923dc798d503c4f51da0fc1c8c910e12c098af1262a4449b93f59f2f235c1fa05cf11dac68a133c18616c2984b046074f1023c4ab5e4c4648990ee12c1982700656c194b684b05a0740d8170af35d674166ac1fa7ab1e5e4368d13c4598ad33c9b98313617416e689aa754b091917a29c508792d433c7f2aa3e45f8b9)
(br 170
(k 8 49 0xc30492fc2182900e06b2fcd72621dc0d84d8379f26d96516e2545a8851930365dc1782302e04c5b9312ca2ec4387726e2143785507e5ac3559f03a2ca05c0a9ae1656c55f14e7b868b5a3140c8072da7d4f49d93820a44e87d0726f4d99932b226c318410362bc3f93114219cf33a66dc3c9a5306324608830c496d3cc098b709a0bcda9aa5949b8c308314a344338c909a3040d98f17a0446188710a6d8a70bdb2a5ac618c102216d148633f676c2a9d538e6cc0d98f3de74cc99832b621ced09b244116244ed0fe1ec3286308632a05c098950d67ec2a9610b61642181b04305a6181bc019da3fa092ca2457b09a1bb664c89832ca1356d3b22ca1349b847624af8850b52dc16a5f8d13d21342d8230261fcea96110e2143785507f2dc2fccf1524c45384703a7b8584bf8af35e79a271922ecaf9ae15230c5388b0a13b4db6348c99a7dc3a85f)
(k 9 43 0x1ad61cbb8b112e1ec6187f17e3d4338632fe73431571112284c79852fa5e4d39a52222e44e831ecc99a0f11b609c0e88333c7a8b913a26c498890fe1ec188790ea1cc318430767eada18310a04c3985f09e11c148175fc3099939266cb591117e2cc578a11221ec2e85311a3362ccb59652b606c6788b0c61342283305e07cd52f235c5c897126ac8f907ea7a6acc19110f20cc169191fa2f44588730a5a9b742e3e4b295956d0e9b536630c3f93734e644bd9792ee29c3b82f43185109607c7eab636c769b534a5b49b8f9312bf9932d64c4598f760405e628ed1aa2fc578930a62444b8f91121ec2a8f31322d41ad2d4f335d009fb36a64cb58b31ea344468f7584d798d0d898d4467acf199f30a5ac5c80516a0745989d0ee26c4a89312215c2988d0be174be87939ec88910b35b47b9fb3ee7bcd59a730e65c3c83f00e26cbd9372321045689d12e1d431861076788bf0f6354274238450820bc1680b00e1aa1640f82bae2c69851721fc3c9ae5653d2222f436d813125e4bb8d11923155f))))))))))
(br 152
(br 169
(br 120
(br 179
(k 8 37 0x3361d43682f2e66fc8f97718e2dc3984730cc28ad0da81501a013c66fcbb9730aa5b48b82b1de12c648930ea13c24b1637662cb991716a2b4458770ea1cc2582703e47cab5a4e796529a2944c83f9db10a1d419ad646cbf9ad0d896d126144cf3e67c4f69e53666bcc99791325043b85708e46c2586d12e20c1b8d719231c3a82502a04c078cb58c23615c2a84b04a08d6929a1e4ab8c715ac38668e71ae2a44c8770ea9985b44c8890c214c2883705e458b70ce0546987f0ea11c1862d40a8630c2154198172044c8690ce0fc0e8a930a47c568471a62dc3a99678c998c71561ad6f)
(k 9 47 0x5acb71a66acc797326e3f46388708a20c5586387f0d61742c84907a06c029de2843e828d1b0a11a631cab33c34c428491021f42c84107a0d4068ab64c3680f4b48d308a06c438133bcbb8c715608c088a50a11de678b515a618cb02ad6d664bd9a14127b4f49d73a647cdb8413621945086d05a00466c2a83305a044008c16744cc8d9170da0058941a4dca69a93b42945bc408650b20ac3799e12a769a90da184568e72f64dc778c39630d32de55c8b8d70a607c58c035ef3b4e8a073da72cdc9a731635c698630ae07c0b8132c62dc2099676c328dd88d10a20c3081d0a610c1081966d6d30ecc84685514a1141882d09ac486199b3161ec779872de35c3584d0962ac1682904a084088a138a4dc52831635069a92fe3d45ccbf9af0aa47c7a87f092114188211962ad650459861642a84d06a0cc6d15a1a62943989f1221bc3084507e094458cf3525ec998850da2847697f18a2b44e8790624a9a10813622b54d0026681bca90c216416af20c918614d089ed3ba75cdd9b936662c519330e60ac9b89f31e5cc8f8a51061843f43386109a1241983103e0042e89533cd08d7096669d912e24c3b8e715a5344c9350d243b2206b8810621ae31c3f80f31a2245083133d5d2e661cd98851a6624f69b71ea0f41b418d5fcef575653fa72431c55a9a2b40c126c358d309a0948f865096ae8a13322b41899732263cc49731fa3d4428171020f48d8a30c62ad7b04d86b0c617c2e85b0ae0fc1280500677a6632c1fc339da669d926a24c73b5a5043a871))
(br 126
(br 118
(k 9 45 0x778551722b4558930f61dc308115c4ca98f2f65bcb38c713a264488890820b40c80d03a1120641081118624ce0ada6dcda99d30e5ac4f8051220740a80d0359bb0fa8f2ab98b19e3bc2a8255b4cd3b27141af334008b650877133146244509dd3b224c7382d3a2724c39b538a27cc513acca013be65455c678e712e274e89cd396724ce86b2f647c4984b17e1dc399a10ae1540a8050b2de97f132c880ee508990721142082903a0640880d5c58d07345b284d09731321dc6d97b23e24c738c713a07444b121b45b58505581d644c698b31261cc29731de24c678a31721f43a8710da12460af26c49b8950d20f226c2b85507e0bc0e81fc3584f05609c0d9366d87330e10c7396b1262340a87d0b233c2483305088504e044408010da1842c81d032094c3b1e85d089ed32e64c2e9891860f50a8550821822da054028a10aa044609b70ca18c2e85b07a55d9941279dbb2c65c4664b896f2da18c2083f07a07c0c81118ec686786b09609c0d8110166d99a077b32dd86111220c1f88fac661c2a81f03a63cb791b0da0cd670b6ace194c28cf42a61c498e72e56901fe2d2f43c8770ea18c2d85904e074008510321ac5bc359867a4e28493b624c468cf0e61f4c3855066014488448810fa1e43a86d072529b10aea0935)
(br 119
(k 8 47 0x5bc4a86f096074c337266c2e99731e6240798711e2142482b01215c448830c259c9b8a50c60cc26d1b16210e0fc1d8330620b40f80b2f5692f65c42796b26a3d44c8930de11c1585081b02200d873ce504ca98d3121e43b8730ae144248270b38630be1342383b0161dc1a83303e04d695bc4e91b34c2de1dc2e82103e06c668490666998a15630c528971261dc3984731c5a46282d2360b226c2783f06e0bc059a6654c493514a2744b87708e659cb0c34cc26605c0980514a5e87904e02c6285d11e27c398511625b8550236e3b22b79351261c4349ad1ea34c3f8ae8931021c43484d0820cc12afe386b388d813182c38a533c73875)
(br 187
(k 0 0 0x0)
(br 109
(k 9 44 0xc2b48430fa0f4089ad34e684b38ad07673cc49852e6294b19412360347a8bd13206c3be13d5742e7d4eb8992e270ce09b536269cc293516e0cc2f84704e2ac0fd7b35a624f78d695904e4dc2f82902a34c5b88906604c028c758c3d62185e5f82ac1380f00619cbf6bcdb99317b0418110161157b2fc4ba273de70cd887d35a69c4a9410ee16c0b99331632c4087b15617cb38d676c15711214c278171cecb97e3f81683d42484507aac86183f31e46c5884f2f2b6a1f4366d4ca8331525c4509d755d1398516e58cd895d31228cc5afe2c646c508950925045e8ad13206c3043c81926d9b35a77cf19c50be06ce19b72ce4d4698b715a0e41a833026044068050e639e6f40a9b736a6b4d09892ce4d45b8ad1562644488b066f586b19610e10c4586f02e17c4fa3676c55cb18fe39cbf0ee0b10b2104a083d1ea4d463b7e06c559371ce34c5b8471162244384f07610daf2e3118bf830cbf55c1bf12d5710e2f45b8ab13213c4585f07a0cc1385b8e75fc4496935e2b42d89f65ced8a30f659c06d8f83c37e0831accd8cb236124ca8332824dc638a112a05ccb97eab96935a62cc49632ba28dfb07f2c60a220c0696363cfd9712824dc638c315a04a87300ebf9c711e2244382f31eaba2d41e6dcd89ad31231c5b8ab066574a091b14620c3b86f27d13a0b4127f4698cb3b6f385f86b74d158304588311422242f86f12e1fc2397e294b889d2da4d48d85118a31c668cb18628c4087d0f61dc2c85509a0adab0cd18a23c3b8110b211c1980718e3d50d9f3426614b88b10d615c3984f04e0d30e61542782b052044078675a4189711325643582739e7fce39b132e0dd6316d46cfb9a126a5fc4d4218070a626a2c42884f05e0841497e264158c718a34d570a91322c42a8510920e413a82574cf)
(k 7 53 0x25c4d99331a614b794126a2e4448670c21642382f0263283d02a03cb895713a24c4c9bd35e5ac6581115a1341080b3560892f44385d15a1ec26845082044cd3d2764da81d2820fc4893526e14413217cbd0ca0f4c684103a274ac89326e32c228351224d42897e2142b85509210e678790ee2ce2243d8790ca0fcb51ce2c4ca95d18a6c4608b912e698c715229451883)))))
(br 124
(k 0 0 0x0)
(br 174
(k 9 49 0x60916cd8a303e065592e66c4d798f2e25543980f0ce6acc69852ee5342493322225c418770f21d4648b71321943085f0b21441982f0420540980be0d416829564398610ba15c1292221c4287f0a21141881f09b86f03a3055934cfa8650aa0844e9af35663cc697729a4cc418330c103f3ce61ca685f0f60840f8c70325e8490fe4cc628794320742fcbf83104a07c0881291a5ed591ad0e61f42081d022288bb9330fe1842989d0b25fc4287d0820c41081f02223c5d03d85909e1041a81f1461241982903a0640880f01601c670cb0860cc0f8111fc2743c81902e1741982703a045336ec053afe618cb146254478870262143d86f0c60cc670fe1cc9f04e83706605d332dc2b8550d694e2fc1581d18b4cc35a1f42682ce39af35663c4196f18e0cc1781302203402829c3d9862dc3044e8730ba2142a82918e2fc2f87f1a620c1899b0f61640d80726e6ec9b5ec0677fc63b76b58aaa366484291b33ccd1ce1d4ef1ae2b44dcdb2c647c408b5)
(br 180
(br 115
(k 5 29 0x6986b0c264c2a8371b6844f39d7312794ce9712ca4cc538672b271cda9373225dca08731de1642882f)
(br 90
(k 4 13 0x17e6343d84934cb99331121e432ace29c4f87d)
(br 102
(k 9 35 0x6ecb180e42056d665159330822aad580140255c5188513e304de9b534e2e42a8353146ed9d41a61c66429c648950f2194128510760740d8190d62fd8f3da45c2587d0b184104a0740c80112ac486b0c61445dd7b41e7ccf795718f192b6a3e5bcc393631e58cd598d3121548314665c4283b172044008ab3ce64cc58910fa1242d8590aa0cc158cc9960546787b6ec2086082f052285c916d0da1642a84103a0056730e4697118f0aa1040f8d345683d049fb3da7acef80109e69cb68cb0c65dc998c50c78510920fc1e83b066064078076747933633c5b8122124676640e6e381902eb79b5312594998b713e1fc4cc098050d69b97717b61d91024bfe33c658ed3f67d4f69eb3be774e99a73365c4bb9331a63145b86301e034038013040ce6ec29996b39de0c95bc079e718e4dcc3ab235c5683bc3d86b31e32cbb9331622a4b9b7645c5e8850a61622a4f48a10820d4b89c937a5bcbb93310a3b59138e5ecac8790031b61546734e32cbb9732e218c1796f02233c2d9171ae29c4784b08207d992b22dc299c900222cab8dd97b3ae5ac6b86f066074ab84f30e7040f8c945a7f4ed9a71961ecd30119a655c0b2338db14e1bc3185705e0b40984287b0c616c278350660bc1580d00a08c4581334ca10025dc8b8d703a0447a4bd82f2e65944785107a00491266154e08c917c2ac8f88f10e214418190261741386d0c6184008e29da5944583d06636cb99171ae154588911e59d0ed59cf5)
(k 8 52 0x1cd2de46c658b714e27c3085b0a61041c8350660c40e818602c3d8870b60fc0388f2f4d326e5c45b8830e2778b691a81cec87d0c913625c468830fa1ec198070e2184268350361b55542a6dcca9732ae45c4a8770e615c248270220d32358d3d21e42a8318951262243788d10a1fc3b8610aa1e4ad2ee6242443c8770e61c42485d0a60cc0e81b3146099d2662e416812cbca3e6543198d2ee4cc32cef35661cb796b22e324538853b4b28094bd5642882f))))
(k 9 66 0x64ae211416819026044779a933a61cb596526e45c6b8b112a21c268d316e2d4548608630aa0dc2282b05208358cb896f37a3049b35262cb38cb116734199c303e04c0b24687f15a18c199ab04a04c8f8cb15622c4e8910f618415829042699d30c130e0447a87f1160cc0f8134cc2681f90b2469a62ac268430760dc148210327a99e2c432cd70f08922440981716214c16829042025650c91a621c29835066044028a919631c558b70ba6d84d8590a2104158250260440aada6e446c1f8ed38a6a4b2832b0e34c6456f19e4dcef0b69bb12a27c3584b19607f31ab68950ba0b4644619555ece99b72eeb19c331448837056234bb9170e6754089e94226ecb996f10a0a4189cd072744129f544287c608494367fcfe9f939e72cd097f0fa134049f155c5545fd7b3867e4fa9dd37a6dce79af34e684ce98b2ee5cc558a306e5bc2291113ec48f53b46b9c535261c698b715221c208f49fd2e614c9b9171560d4bb8850f610cbf89f2f60cf03236c128c11361344185709210c1580d012b697b4167f4fc9f13da74cd08531ea6245185f39e714db8ab2de768cebea1f4aa98b5c4dc82f57b3bc1b68d91f2ae5cc8b91118a294428515645ab3202042683906a07d9904a04d632ce5bce29c334262c1b94d266aaa2b402835049df3ba744e49bd35269cc389f2ee33c648c117a00442845082152134cc9f53e67c4f79e93164dc678c510a2043f9c70f2034ef2ae4446b8b515ad899a24c9a81cc358670c61541981b55ce730a5045c875))))))
(br 160
(br 170
(k 3 4 0x7396a3cc778f7)
(br 85
(k 0 0 0x0)
(br 119
(k 0 0 0x0)
(br 171
(k 8 40 0x2b4548951262243c8570a20dc0296a0bd6f4548970d219c318570a211c2284107204c00ad20a4d30649a623c0b94d2e643c6586500e28c4f8911062041d8b50fa1bc7b8690c2144738293c4bb8ed0ea13c08a588b78e718e2a4538a51527840c8c270c9b8d30222c45088f0f61bd008168bb18e2c45680d12e254358650660256933a8b5078c3382684c980501780d5d46799f33264c4a89d08204402b92264db2d627cbd3c67142d5a532a63449833c871a631c4e821022264488790da1a4318590321742282900e789770ea0e461cbc8f11662744687d0f21dc398691221742b8550a21241c8233b4fd)
(k 9 54 0x25409ace43c6c4cf426774e69cb38e6acd48752d65949b91b2ee31c5389b1121ec7b8690a25bc028810720245688914e2544988b10a1ec3a85515e1e42d8770de1ac188b50e2164248413e47988f0a213c2582f05a0840885887912a2244285702e1f4368530a20c4f51e243d750521e21d43b86d08e114208b11122143f8b935a644bb97129a2441c8296941a65a9a508e1142083905205c03b3216f0720dc048cf2da789711861b42a8f9132244468071ee36cc894d1621a414b1a0b2823196468ad39a6e4bb9370ea11c0c85d0da1a43386308a1041c82d00e004f10f11ee30cdc9ab2f24dc6589102e014b89a52e62244287d0f21d4368690ce1141e83900e004f521e36c5c8f3052b48ed04ab5e244f09cd32e26c3985500a00426cdb30e2cc2697926e24c1744481100a00416e1ec2781b0061ac8704e0ec1980d0163162181114a6a46989b18643c6ac46c0a8111021ac22833042309691745c45089912a2242686b2d2186bebc63329b9b65dcb58af126234488850ea2d233cb593718614c088c715e24c4283b0320245f84d3b4bd34a1dc2b815215c2784506a0a40b813022035693726a4c698b23634c5b8a536c6388d10e2143e8550f21d4398530a25883d8912d4034598911da6ccd49a52d6634bb93700e60c3a89d1361ec368690ba0ec148d33c4fd58ce19a333a47c4f8e7)))))
(br 166
(br 120
(k 9 64 0x2ce3b5571de29c738b715e2ac459350aa0c70820842182d052699872f245c8785d072244448830ea1842483f0020d60857b3a2734e59c70fa694ce89f1365fcc09731021646793514eae98903485d0720ac488890ca17c2082904255c429a65b4508a303e3ca2131e82cf49d93a26ccb299531a624b9861196294418810ea164008ed19eb38738d6734e59c734a674c093518e29c4dade1c15756b0214d36c47682d16e31c528a1132244448830fa1842e8550a20c414ac67743d8d88890621a43085d08a0a46288d88f38e2842e9bd31a62cc297d1ea3cc738c7132184bd8b715e22c2c94672cc496b1de2ac3d85564408934cb68ed15a39c5389f1361d4d29350f60acc90c2439ab0d74cc9b82e6c88af14a2243f86107a30cbd9172de0249b8ab1dad88671ad13e19d8913a1f4288275c15b48544e8890c25cdf916513e1fc998cb1562744388910a22c3e8670c21441e8ed1def69fd03b414ac6c89577a42a83d93719231c5282110a1e446d653d276479813356eaa212d62842e858dad0aa5944f86133a0a10f60cd6f7549b9e96f43821f41a821032054088013b46d0b796322e35c4786107a0244880d11a1141c9022cad89d1392714b58f531a604538a10620045915a19f13a0143784337669cd08bb0da29c0fb6260c7987305227c1596b19619c1881715a22c328632c655c8d90f18e3145588308a2842e8550a211a6c4b18c70222b4368651221842a841052b38812e66046b97f574cd04598686d06a0b3e67b4ee9db3aa714e196d37a6ecdc9b736a604068b31561fc3184706e0a41181b03205c0984899e63c998c715e2944f87d1de35cca97926a28c498750d2264f7)
(k 9 56 0x55c328592c62ce07b11620c408770ea1b42684505206c6b9e6314c596b16627c388610b212d9b41a71c5591f2ae46c658c70ce11c6193a7444496f26643c348bd1322223c67843782d056064cd43e865089db0ca0f4309853ca1c4368692fa874b28f706603c80f3356f4dc37ed0ad632cbf8a713e38660c418550a60cc078f302e27c378630820ac4596b3ba5fcd690f0720447b8c718a1953319e7349a8770ea778b38a71464dc4f8971061f4328610b20f491026da12f2628a311221c418670ca1842c85505a7386d8ad15627c428890fa19c2c85109617e1b41b825026699831961ec5787f3566a4d099d31e62cbf97326e20c108050b2064f514a27c4287d04f9ea68cd08af30e5ac5983b10abd9171565bce18a302ce4a9a67aa36244148d7266574308244b38695d90f60d416829032014c4b5a5743e85faf6b19d338a6dcce8a31064dc4f9333cc87867c22aba3dc7a8611522943683d0564cc5ec538a513e214368670ca1841e82d5ac5898934a6e4c88588850ca05d1b15d30634c4f82b2ca31c378a50aa114549551626a4458614dcef04798713e1f4c18390225ac953b4cd2fa39c4c8710d2c696d0368bd1462841a8ed06d9e689cf780517a754618873fa5b43d4d310635a5ecfa9f13a66a48f8c30a60d45d8b315e634438730ba0bc028b71a60a4c49ee16d3062843993676ac66840f755c508bd1460847682919612cdb12210c1a82d5cc34c7684331eb596f26e574878ef15605083905a0840a8113bd8f03e61d049f53e22dcf59d53a66ccd899d1761ccd69a934a68cc49371363dc558a305e306b79732ba2b533334e69852fa5e49a89912e1d4348e71261dc3884d032c0995))
(br 141
(k 0 0 0x0)
(br 171
(br 153
(k 7 44 0xcd31a1cc3683f3b5551fa5d4ae9592223c45a8b115a29c498830e22e4c5346684c696d11e134598750de1140f8970c60bc438830ce1942c8331ae6c4d79a933a28cc799130e604b38f11121cc308570a6144e72ee2a47b8f5)
(br 179
(k 0 0 0x0)
(br 154
(br 120
(k 8 34 0xbf92a5d97312e23c3a86f04e0951ce27c318510960cc0e81702a0440285d0026b88935e47c308d366c6387308a09f33d13a0739670cb791718a1e43a869066074b28071a6b597b02ccb533c698c714e23c4287f0fa1a42086f09a1ec3c8750e618c2985108e114359ee6d4c9828d752742283906e0740a811012014c93d271ce29a92ca6d4d098118e2844c86f02e1b4348610ba0cc00b223d40ea0cc1681d0320540981100a6b95d14e224428170fa1e42b82b046c18ed)
(k 9 54 0xb1042054d889f26c5c8611a60457536e64caa84f11a5a8c13ce6e4da99d0c606998a17c2e8590aa1442784d092ae82102aac82f0260c215c1b82517a82cfe9d734a6648b8d31461bcdb19e2b21e46489b1461742c81d16a3e42a8ad0ce1841680a4c30c90fa1ac27861022014678c52d4ef9db10618c17c4f9370ce13c678690c220c5b4026c4b899d5d4dc95510f18a6d8bf2ece72f65ac10e5b42f8592d634c479370ca13c2684905a0645a8b315a224428810fa1e4388695749d322294644d89a506e63cc38753025bc598930ee2c44a88910e20c328610aa1241981516a2144087d0ce104a91912ea0ac1089d0ee2ec4aa012843f86708a0fc1d81f03a0640880d37216cd79a534206c698a7082644382cb99103e794ae87d0b643c698990ce1ac3181b1761bc5387f0ba1642682b0ee43823c4b84b02621ca13221e4d28d330cd487b36c6389110a0db3045089110a1ec0e8770ba1040c96232cc38b51262042f8468c3126214408770c617c158b333c33cb931e5dcb591f0a27e8b909210c0f88908a0a40a8110f23f4ef89d40a7d4f093719e2f41a8a13b245c638dcaaa6d98f2ee24cb58a70bf819022608690c20fc06b067b4599b13526843f9910ba144159871f2314488810f617c2c84d12a7681c366c11a3e27c1984b03e0640b8150260340081109901e1065686706e0cc0880d00a024264a50ad1e4da9a536c6d4498910e61bc2d84302a2d41f98e0f258836c9d0f21cc3384306606c0b815022024028b50720dc179a62fcc130e18c36ccf3da6a4d099131e5bc5388b10a2043f87b0be1742c85109a0acf70cf10e1740a8051a62a448885102114f5))
(k 9 53 0x768c10d22843184f05e2e26688f694ca9971722d4588ad1261d43886d0d218c2a83f0fd5d4b28a51325759b17a6285d4953c4f49a933a634c39811ee3d46489d11221c3b8670ca1842c8530662a41922544688905a08431ade12c0e81b02e2fc3f87b0860ec1b80734c7c8c70e60d19872e63f47a8c91e22e44287f0e61ac3385505e7699abd8a312e20c1cc5f8bd13225c3b87504e06c3781b49f1c70da19c138953061741d80b0061e43a86307a5ed1386b3dc068bb2c635e379c317e16c5e8992a4769c505e15503605c0880b00a004cd314d09591ce19b39e31c2696258cb98991761dc0997b33216c1c8313fa574439950f63b435810c2788f0561cc388510ae09ccf9365ccae8991da2743b86f0ce0d40f8130d60e6336cf859026c197b1761361a44e8970ee1bc0985304205c5889619a295c70b61d167c5385b0b21442683502e4393e10e574df9a9342644bf9730ae314588a71021ec1786f0ba16c2c85109a12c1982702203405807056739af3f4334589a63e4db))))
(br 86
(k 0 0 0x0)
(br 103
(k 0 0 0x0)
(br 120
(k 0 0 0x0)
(br 143
(k 0 0 0x0)
(br 192
(k 0 0 0x0)
(br 155
(br 153
(k 7 37 0x5fb9e628fd2ecc58510860c5594266d4d59a933a634c48a31120ec438830ca1842c8570a62b210c098baaf676cd58750d216f3356900f0f65ecd598d3321a4bc9690e2ae9ef3ba6ecdc9a72fa1dcef2fe2ac2d266971332654be8a513e2643b8750e21a4318453b47b9a130e6147c8f51e625c49867)
(k 9 52 0x1fa834f69b10ea63c8885131a5e48b8f3146244448870a608411ac599b13e09c5f83900a2441d8990b61441a8013f43784509301a6085dcbf5546498a30d099f53da72cb28f91e628c5088910e1942982d070c91314aa9733966acd28fd1f23cc2e85506a9a98d574d79a933a624c28830ce1842c8618670c20c43b85b0b215c2a84f09611c0b80b0b28c71862e45b9d72fc608f70b606c1fa6143085d08ebf8deb19a313e6849a87989d12e224398710ce1341f81d2c6594618f70baae99531e2ac274048030ba16c558590a20dc1f83305e07c0d8110962957b3863e4db30e18b17e20c5986701e36e044068055a4cd4267b4389c737a60cdc8c70ea04c0c92d231c549362ea1e4189e935a664c69831523dc4eaf674c4599a774d09952fa24c3b871554e59852222ac528973bc312244098c31822f44588306a06185509a094248130220157b5dcdf8dab1221c32865c1c81902201401af63cc459deb499a73cd78690c61ad73cda9c137e0fc2480538e6dc3e83305e6bc2a99d1e616cc798b1922ac4f8111de5bc888970d218c2281301ac69c53426543a8e72fa4d47c8991261dc389da08a3bc499f710a6dcd28ab14e25c1b8f716e2cc649352e27cced9c3342244ca8af08639c35a30cf51822e44b8931221dc1b8f317e2cc218ef37e04c55a153ca684bc93513201505e04d8b1563bd0aa1341e82cf89ed3ca774eb9b535a69cc28bf12e24c3b84306eae9db37a31c0d85d81d0366d87b036cb167dbb3e6ac8f916a0cd1fa324598970ee2a40d8af58cce89931a6ecc493530a2747c8b560c25c79b0e5ecd3))
(k 9 51 0x2bcb51121a43286308a0e41b83502a18a609ab33a644418610b215c0f62f41e8a13366e4c98510860ac0c8170266b416c9f32e31cc48c51162d65c4e79b135a31c5187305e06cd9ace65cae97101231c3685102e06c039b314617c278335ecd59cd39671cd299b17e26c5c45fade6186e4379671466dc4788716cd698318e3145787305e00c3144883310e18cc48f679cd88469165b8d282704603c2d84b07604cbd89b03231c3d9e66697d12e24c3b8713bcca8ab03f85109e0d41682b04206c0c85087f07e0440780b1820b58d3566689d3ea24ccc9952fa2643a8710d2114ed1ee3e4338b48768a53da1244f82b0ae1442382531a1e47c4d79b93626b4d2891052624e695935627cc302d91a27c278191da5645d89b0fe1ec1782b00e7999a31ab997d1f22d4538990ea65a6605485799a21d6b4167fcfb9df35a76cea9cf39a72cdb9b3362694cd9952b231c6186717a11c598a313210c1790f4cc5d8911ee3045a8e713625c3d9ae5dcb296322e4446d8d3))))))))))))
(br 122
(br 156
(br 104
(br 172
(k 8 49 0x2ce5f83304a05c088af2cab395330a5942a8a712a23c158190226943784b2d27f4f39e53b272cca8250e215c2283906e05c099865843b81509d16620c2987b0460440388f0b611c0680900655c2c8770c615c2684502a0dcd726e17417ab393705605c228710ae144238410720dc0a9566d4678f323e36c52840255c1285704604d9f08a47cb98670aa0e40f8150221745986f09a11c1e8031b4b496126e33c6584b0562ac318170125ed5f2c62e41861842e83503eab9a62dc5dc8507786b8430460748d1b45ca053ca774ec9b50de664ca9372ca2dc698cb0123cdad)
(k 9 37 0xc689117a2d44186f0ba33cb49bd1160642356519d1e21542081734c9980b27688f234b19610f62d42782d04a05c618451ee20c3684905204c6b8db17a2ec0c85a823036034029a61dc3985b2ca19e1ac598730de18c2fabeb685e835d9f5b4ab8ed15e2a44c8850320b5594ab899062c18451d32fc4a8770a21041a82b03e05c0a81135c2ec258710b615c2883f03e05408a3e84c678cb116675029e326619c2c8450aab48f104605f84507208c0a8876748d3325dcab9632662bc5481902e194248250262745a870c8d0bf5a45c8a91162243d8772ae61cbd9332ee2145181acbf0aa124c385b0961141882302e7999b1e2b68675693b5670ed17b2be62cbf8c304a2dc4387b0b21544895708a09c0f81d2d28fa033fe5cc9988319e26445823196b09370a907a044b484d096624b68cf2ca264db56c778ab19d0e2194268450720b40e8050b4b16c68770827c4f69dd3a26bcab8bf2c66b4bd93714e2644087699d01a58caf89908a0fc128210122a4788510922742a9c108b0be12420817634c49f10bd6159100f4a93b44e85536ccc8a50b3b1a5ecb48830be1241d8252c655c9b8f914e2643d87708a0640b81502636d6554c34c2d461c458f107a08c0c8db10618c2d8255b432859c5f91a2f4418cb2dc7684b56cf29c136a6bcc89931ee2cc5381e61dc3a8590aa06c2584507a0940b81300636c69adab39952e629c338630920d42d232c0d89d0b21142083d0720145985534c7b8a51062043684302ec79993ca6d4bb8991dab193705a80759c6d8a31322043d8770da1942984b08a06d531ad11208c028870ee1d4338570a613c0d81519667ccc9651ee104ef0bd55d41))
(br 109
(br 118
(k 8 37 0x26cb183d35e6a4cf96703621cb99371962ec4a8770b613c248191860cc1382644288333e7c830d5726c168cb0ee1742784b0520655f3a21441787135a3cc4586589f132214358610be1141f83906e06c0b8050b68a51121c4bf9ad1460cc118bb1e4eb9d33a27349e9371321342495230c1784c8770de0bc1581b09e2b42088510618c3085d02e0540296d0a23067c84d57d5b02ce5f8bb13e1642a83112a22439805172ad88f1021c4269522758919e0cb57c428fe1572fc4b99d39a64c2498b1e61dc2884f15a27c2d81542484507a0d408ab63c9c1366634679891569a91b0ba93d0c887aca8992a4fe9d135a6a4179350ee17a0bca319e73c38aa606e2ec2884908a0e4119570663e40b81101a21541)
(br 124
(k 0 0 0x0)
(br 198
(k 0 0 0x0)
(br 82
(k 7 31 0x362074008d705e4fd1744a82b00a2ac06a82b683906e0d41982f03a04c8f9b11fa33c5d8950ba16c2280126a03444b227243a98506d1162244385319e114a1067d6d504b902f95b1321d41d80d2f4a909b05a284428fd1ae33c4f8770e615c2884107a9e9b50a31022aca991b1962dc4f877032224428750121e439851082568f3)
(br 94
(k 9 39 0x86f1ab6cd9870e24f4ba8231ae23c3586709a57c30dbf38a6bc8d8b71562640d85f83f97b0960845b451aae4dd9b36208cdf9d316e2ac0d866c7f142014ab82350441834c1482103a0240298f66c5b8990d619c29883362504118f64e82b2c62fc348712e646c6b8cb0d619c0c95f0122a44c87509e1341181d0365049d2d25845585f0720445653d1240f6ad8c31061bc1d8a30ce16c2681b6b40490460651f27a4dc658950ba0ccb18d30692fd9b3fa7145b85b2be46c6b87f0d619c0d8c20a9056bd9672824d46b88b10e7346589903228c298292ae565533525946781d41ac07809086bdabe6dc458aca6a6f403102eadada174bc9a9092674c998114e1344785b03e2c622c3884b55ce49ad01a0bebd937236cd85081101a0141684782f05a09c0c80b0126188a05e2b42383717629c458750d61741144085906612c1882d0062ae56d63284d485301236e13c2684b146418f633c5581b16d1321342480d59435a28c4c887036614ad9524d44585309e0bc1689d54c724228051ee2ac5385b07e5cc1b813022a08da19e0c41085913614c1b81502203c518c303a02ca989d2c225433c3588964420c713025e45f817e23c418810ce17c2982102e04c678a35944e8950e216c37815504991521d4644b28c314e21cc08cf04e2ec5689d0ea0343496d19f5045fb722fe55c1882d05609c0d80d016024698b6a822dcc19af26e1fc6ac518f62ada53926141360b41580d7f466ca993716e6fc538872a4698448e27a4e4ad20e217c279ad0360dea0953284fd)
(k 8 51 0x297c40880d0fe57c3b8650c61842284105e06c0c8ea5d48d8d310a654288215a4c488926a3cc5bada2b2154109f5284da9b135a2acb28cf1962644081702a9dd3a672ce29ab10627c5dbc27340a9bd30630c7b8f319e22c4382131e0bab49d92da594658194f4d4809047d6d27a29c4c8890ee3a86503605c3c96326e57c8d8f712a06c9d0ce6bcd581932a624b086507a4f4fe9a11126b4d49691561dc3182d0be0dc1981700a004513ba2140a9b13aa5d41880f16d0a20d4109026d4678bb6940615b44582923633c178b71562544485105ab495a7442b6cf88114e20c2884302a14c0b80b0a30fe0fc1b82102e4d9b535e6acd297319e2844c8450460145b8b49a655d41))))))
(br 120
(k 7 51 0x10e7e8ab14a08c3682d2be03cba8291ae24d672da6a4d28a71426782eccf15e25c419530a60e41a82105209c1280700220ccf1421b43d8650860144d87d2d23f44bab629c4e8614f45696a0538a30c2124b51fa0cc811327c4e49c534620cc69852ee5a4ab91b17627c3d89d0ca26c4b81101a659bd33a654c89832f64dc9a9331ee3bc698790ea1a43386308e11420831)
(br 119
(k 7 41 0x2041464884307e0e41a83305a08c1081f03a06c0a81101a0a954c578270361a86f3365b4b093517e11c1d83301224caf8cb0222cc1581d01e275593625e459d4134c9987d2f434c7e9b135266cc49792ee5ccb294126a28c4f8810fa12c3c8412663dc598770a26199f32a6345385519e5fc798b70da22c39857)
(br 107
(k 9 39 0x3c8052be734e49c73566a4b08b313623c4184901e186d69b7067a7aa99c535e68cc79852f25dcab94126647c578710c20b423c3d825006274ab93307e2cc4184915225c4898f0f21840521dc0d8970b61541e82f05607cc30d6abe9e9c935e63cc38571222dc4187f0c22bc8d38a6040a430c7742e7443f81935e63cc389110e20c3094a17426ada0c32644887f0fa1341782502e2948d8af634c18c19592c24f40f821d5732cba9ad10214c1e98f16d5045b8ab93d1021bc2984d07a05d5f0a954c058d8f5b55f00906a0b413813584068b1ad2874b3a013926ecdb833332284c08af0369e97519f2c612c0496123e0ac698b71662543386307203cb483305e04ca981101aac9bd2f20b603403805504d78cf62c60c7b047a7a0be6ecbb36e18c9989f07a1612ae1f43184b08a0448732cc295376c2ec3f85900254cbfa013f67dcf39c937a6ecdb9a333261cc29812f25dc9a83d26647c2781b19e2bc38b562fc0d6218e184b80709600cbf31e74cab97f05fada8f8bb0a111a4f55f2740b81fc9d0961140b8110026840ec408330220345087b0be12c11819012218218cb2d4a9aea33c32c6789912a1f42d80d2fe564244b4abe594670d3959022b693301a17caf03b2be1a42282504230c26403a3e1fc2bc0b8110cb0ce174009bd1324896509e4b95916e698b69612a633c068b71962ec3e87b07219c2d85909208c5843e8630960e40082b02203402ab29aab62da2540c8bb0fe1f42d83d01a5dc6183584506203c00aca80cf284b2b25fc5085b82365cd99af1ee2cc0f95346cbd058c219022a512a033ce794ec9d73a66dcd89a12ca32ce48a112a1f43c8390a51021fc3e8610862dc2da7aad9c336a264c688f3ccca841)
(br 121
(k 6 23 0xd359cbb97326e2844f8991061a4c287f0720c413a5c85d17e174288350aa4896904aa7a5a8a13723e43496d046ada549a6ad8ab17b564d799131a28c3e86d)
(br 101
(k 8 45 0x9a86108a0640a80d0021ec0de5f87e8910325945695726a20c058bf3d6704cf97557c5387d14606c3224e8890fa1d4028650b6134248430720cc0b811204bd0aa0792fcaf9c536a654b093526626c3e8650a2084f90ad91a57828cad2ea5043d8091361145d853062244328590860d41080d27a4f82ac1682b01602403abe5b82393d2362cc538890de0bc2a84302a3e4008af0a625c248330220340285111a1ec3285908a59c1b82106a618328ab9a6594998c316e204288af1561043c8850ee1d42a84506e4c8571351222ec558990b20cc0aaf223a2b44e82d02a033fe7f4f89ef3d673cd19cd39271cdf9bb3261149e81d266044468890f61845e4d3046c8734d67166214b904695a2f4a503589b0f65e9522b654cb194111615c288490860ec1b82b0320340580900e2fcbc83300655c7e9cb36a2e4548b70aa1e43b8af15a29c4d8850b25a81464095a2f4cf)
(br 153
(k 0 0 0x0)
(br 187
(k 0 0 0x0)
(br 95
(k 8 23 0x2c61bc1d8350360a4118070e600419c6789903a004ab85716a5d45382930c30d3537260c3584c9f26445ecaf97519e13c138230166acd39852362bc4982746b0673e50381906b2b4f39db0030ea2a44e84703204cc30069f230cbd9612ca2d44c8170168daf230cba86709e4f49b8950d218c2381902e3e5a926aad859c7b9bb58c60d5740e79c099d137e684ce93703605d4109b54c5ec4585d07e0ac0c8090de0c230a4c86f0be0e4158193f5592f41cc5484103e23e4596e698ab)
(k 9 60 0x27a694d692a7ecdc96a6c4bc9dd2da0a41180508a6ac5397536a67cc89730ce18c238411026f4ce9952fe27c9a8691061f4519591ee1b4188234bb2820b40d8a71261cc348610a60f41a8ad04207c0c80b00e0ab32a6042996116621c128690960fc1880b2541553d2ae5641b9b52f229c1a9b10024d4d30912ae0ac0d9ee5c85a935156224349422da5299e68cc197b26e46c5489d1361ec3c8651572a62844588507205cf912e1d40af1161ec0e8170fe2ea8f82481902203d592ca4a9dd3625e44983504601c0088715209d4f4ad8671265949a95923e0cc0c81702a0440380106e244156c59faaf9bd05841d81f01e5a92a0d4008b304a19c2282100e13a11c2283f03a06c2be5b48f342674c08b30c212c2384505a0a40e81b02ee58af4f4ab8fd37a09617cad97b0460a4e48a10af10cc89792c247ce1ace4d43484784b052075830b2a7a2bcaba013d678ccc9c936e614a084703611e11c0d9bf15e78cb293509ec789311647cde92e1e1595069e539269c43811092094c89ad2ea5849e81501e54d591aced816e13c079b112609c09807356af8e586f14210c1c80306a01c2783b08ac7a153f66f4d1ab654caca3627a66c9a8630662ec4385b08e0e40b96519e47c4c88b09e1141e83705606cab82d2b27b8de8951420b41195a6997f14e5e81324a9ad16a6acd49850d65d4c68a70de4d42784a95736a26e05c1f82503e06cb50522da9a8b49ee5d43dc2082903604cad57cdc9911f22ae0740b80101e142604ac86f23e2e4498750d61a40b86708a5a4bc93509655c058ab96d2ca58c1e81716a12c3a82d15654c3781301201cfd57cde9bb15a06c55cf72f40ae2c22e4218ab11e1bc2b85305e04c0780759cb533c0865842f82b03e0740793715623c258032f65a9350ce21c548a70820fcaf34c4097f2e62cc528a30fa67cc3)))))))))))
(br 154
(k 9 82 0xa68f73d2794ed8613620e4518970ee56cda9a9102694cc99732a64c3a97d2ee3f45388710a17c2e89d3c406d06e0d419813022004a50860bc0c82501a60c4a9e73ca774e99a32d64cc598972ecad8c90fe1cc2684103e0a458855432714d28a10fa6a9d92fa5cc8b85d1fa1fa23c3f86307e0f40599e789b72a61d4298510de1621e4a337a32cca95917e2f45388b0be9710e616c2283905a0ac1380b0120159d0bf06209c0f80d016014c942e855029e33421c43786d0d21942e8a1422834bd8cb0a257ca985309a064db15a6bcb08b905f9fa2c26ec61ab26bc2f4db0de2b4c69b11aa3dcb694d1ae69804a2c4209ee7886d0ca2f4538b91322544587509226ed29d73a66f4d89952fa56c568a31421f4b088107a4e85d8710ba694659992ee2541e96514e1d43686d97f2ee5bcb593323e2cc2285106a3c46587d0e617cfd15a0d51a610465843052788bf132254458870da124328bd14e2b45197d1421f43083d274de9952c22e58107e9a619626c2681f03223c3886f0da1a43285d0b2104089b66f4d897701a5b4a69331ee28c4090a06780d5346582913a25c3f87d05604b33c6589712a1ec3c8690c61744e96221c409171fa7883482b05209c0880d01200c009a654c5f9bd32a584538b915a22c3a8530622f4509a52442c43c84504e83f0726b9e254aae5e49e8f91e63b45b8af)
(br 153
(br 126
(k 5 29 0x2c21ec1682b01eba9892b25fc3196b26e3c4468890fa1a417aa661c5182515e2b4538a11222142388b)
(br 172
(k 6 31 0x4587b0c62bd753bc30d690b7b5ad28bb1725bd4d2ea5ac318bf1ee2ec078b913a2043d84d5eccd3ca59ccc9852fa5e45289912e24c428770ea1c433841)
(br 166
(k 9 48 0x3d88b1ee0fe1371622241480b1e62cc538a30c609c07af65cc568c92bc5ecf19613be74ce195715621c3985d0b61046b9ee668712fa5bc18816b5ec148d10de578d69163dccd33e1c44b9571261dc268d76343dc68b7a0da0b4b16bd9ad35268c798cb03258d2bd6f176669573ea7c4f79dd33e5f46b8930ee1d438b6202195316218c1c85d3bc1b56d2ae32c5d8d742a7c4cd0620a47903cc3e8790ba669de29c4b8930ee1c4850768f32d62143e99a5ec3c9dd3a26a4cf8a70aa4895b0d98570be03dd375ec459aa67cc88a90f61740f9872b632c4386126cf79a92ae0bc0881ac790be354ad9ed5b4148b69ae29c0950be15c2884500e0b41482163c2dad64dcb78b584f14e459a330e7799a24c38b02614bc8a51322041de458de9873065ecb489909a25c498d71a22ac528750820f41282102a04c07818b5a66a2d07e84506a094027fcfd9f93d2794ef9dd3a672cda9792a62943485b0526c44c8971262343a84d07a094790ce6a9db2ae29c388630c22a4152bf98f30e60cbe97914635c478830fe18c1c8ab12221c408770c214cab9ee2142e827d87324f1)
(k 8 67 0x1922d4418690be0a40a81301e0242ce668cb0fa1a5751a22e4498710720690860940e81702a0440580730cd10f21cc1b85d13e24c3d9792ee56cab8ad136244458830321fc3886f0c61842985106a0cc6b81b41c8370660c41482303e05c0a81100e22d67354249e20193441a9da5845e8b90cd0ad0ce24c258890e25ac2d84d04a55c1897a2ac458850721ec3b85508e044334ed43e7f45c83bccd0b630c3d8770ce11c2081115a32c5c8a70e22944988932416aea0555d4788911162244287b0b65aada3e4508750bf11e2e4588910ca0940c81717a2b45388314227c4d89310e1fc3e8790de1b4318391b73ce29c518910b60944599a3543886a8b10c22b43b8850e61b431851092084098953c43a9872f23e45a8359aeb4aa66c4d29a333e60cc097d2e63dc798bb1662bc4c897))))
(br 155
(br 180
(br 176
(k 0 0 0x0)
(br 197
(k 9 43 0x3545e9b7342674c297715a1d43984103e504ba97116254c5488730c6a86b0961242381101a0140199a534c787940e814c49752ee24c42871062186a99ab342614078910262ac4b8630a6916114148270420740a81301e689413bcbe8b914e14d2a657cd598f2ee61c0e98322e2e4488850fe1842e99a768f916a02c99a2d40b81301e1fcb73cc24c1ad9f30e2dc0ab3345e8af0e614416885534538750c61842383316e61c19a33af6724cc9973265c4ac8fd11658cc297528254c8f08b37654cd19a10526647e89130e5f4798d110a2bc098ab12e24cc1997326614b88630b25d45d4198131e6ac9413bc26c359bb362694c49873025f42b8a71a20cc7b88b16e354334f31f2278dd8ad10a1d4288433421043bd533866c4d28a715e12e15c2a8510861041c831052044038015042f4b731219a56c3184706e0c47780f3cc7883685b92a0145e9aa3e47f34c564148478a90ea1441d82963c648fd0c606c34c568ab0fa09c4f87108e0f40d8793665f48b8851f23b4c29632a62a55f0c915a0f45e96322e3e4798ed1a228c2b98711618c2483b03601d7f18f15307e09c08abe5041a82f1bcdb)
(br 38
(k 0 0 0x0)
(br 206
(k 9 45 0x55c3f85d2de34c6d82b04a02c03af65fcc49871e628c459731725c4428b132e5d436d593e256c34d5767c30cc48a32fe61cb995915e2443f84f0860a47981109b2c430b0254c11a1f40e819112214378610b20b41281507a4a98105209c11807002ca9771e20f70fe16ea6af67799a814d09852fa5044b8930ee1d43183104698730a16c0d97f16e1842c83115e28c0f97b01629cb989f03a5bca997a06436c5b9732f6104588a30a20f4b799219a5ecb793d15e2ac4f80916228c4986f0325f9771410de18c288af3bc2f4b90d33c4fd06d04601c0280103dc1682167cd586f00e634bf88b03e54c788ed0aa07405805534ab8b71722c4cd1e6564d08c09ab1da65cc68db0ea18c058c91161bc178052e62dcf69d938a694c997f0ee16ca089308a154bb8f31722c4149593626844b9577a4ad84a8558c93125cc768b704e08c038051721141481d1620042e84a8610660446d87905202403805002234ad8f11625085505b1e6184198af08e45c7886f05e0a40f80911636cc798d2e656c7b8ed03a3699a6c5d50366c4a9a2c43080511a1e42e83305208ccd05ed4d2ae5dc378571de3b458851335e940a6c4d094112e1dc3181927a2bc498750aa0c49130a6a8f9)
(k 9 37 0x22c788c34f4d399315e24c06f64431a9a55c7c85116a1d5814426e4d099930e5045c8fd32e54c798ab91758cf59852b27048b94d1762b43786b2a41a57b4161447b8a985109e12c1694d57cac8770ba0bc1481b1a30498bb0b60e4038052f49b0c663429c218170222f622cc32a68b4cd15a346ad9a614d3343a8710620a4318f217227c278b115e28c3789705242891342614a08e98af15a29c488892a66344296a15a144148111572a66d9852f62bcfd01561e5912b255c7c8b52820ac5788b10e1d49b7040461d402b821545b86115a1440d8950f61641487f1262440688b11221419b4656df70438b514e24c3d83d11e01c25ba658c588a30ee1d4378632b2798669e25dc5d47b8b713e25c4888b1061bca086315a114149de33e15215e5fc7985d704778ab14e5dcca8b93342f6034419730e61842783305a0055313e2244384705e55cc90ef15e0a485122684c29411261dced0d31de2dc1a8b10c613c0280114d06b4f4d09571722dc31805704bb85d37a814ec8971261dc3883130a1e4448912822b43a8550523e4d52842081d)))))
(k 9 46 0x118ed29a3c46a89105202c2588d0ea1340f81900e02327cc315f07e07c0d97b2a6214179410ee10c334db14a12e588d086d06e3dc5e88b0ea16c1a8fa0de6a857c3e84105e21c6b10a604418810e61bc2984f06a034f11dace8d11722d4518438370660445389110a1fc178730d214c2099109a0fc1d81f334d33422945189f1062043a85109610c6443689d10a0bd7b2fa1c4378632822d42f4538910be234bd99531a3c45a8850fe10c5c8513f4768a918f13213c3f8750e212c5e88111ab091e3e429a56c538710c6164d31165cc4e8752fa7e4f0997102664c995310a324b88ed1462d4ba8b91f23dc35446ab25085787b8ac8510d2c8883356624798af1521faa0ab22a4178951021dc398710de18c2e84b06604c6d8fd16a294219814f436c7bc361a611c2181301629a2b14e106e98ed35e8b50f8113d6614b08911124781bc4e8cd2ae10d9115a54c3f87306686cfc8b514e1d4388410b22bcac99312e45c7985307716222c3f87b0de1441b9367fc3e9fd37624c1d82f30a2246b2e656c148648690ce04c6d84b35e66cc68972f62c4528810fa57c488f12fe5cc8b8f71da10c3781b0fd3346a9853023443245e84b0820dc098070c636c498810fa134af91716206c218d51a230c528970deac848aa6c5836d7514e2944b88d0ea0b427a06c089fa3cc5c8af0de2545289711a20c408c30fa1d4348b10ce14422843504c08cd2e61a6ac83344b84f05e0a4128055d4ed2ee3c46a89130a508f958c778ab))
(br 160
(br 118
(k 0 0 0x0)
(br 180
(br 126
(k 9 46 0xb08448295bcb586f19e29c4988b0a26ac0c20c40c81501211c3797a7641c9a52de7344d85b306854e29890ee144e096114e214368552fa4a83f03a04403859cc91e4e3965067cbd284bf27a0592ec028618bb16e29c2c81500a58c678cb0de14c3385b08a1041f83b03e0740c8011125e98927a1442c24b86ac2282303605c02ac66f4dc9b12c24f4648a313e19c319762ac3c8852c412e14c2783b08a1041581f0324799515618c4286f0b615c1f83903a05c67855022714c496127a1dc538790e6144d336c5895714e18c0e97505227c439531261cc2f85b07e0f412ae21c4328610720b41084395322e1cc1d82d03229c498710be134129cd07e0840e9922ac699f13726841531121f40980b0d21342584504a0740d8192c43795b09e34c5189310a1943085f0820fc1e82133c952f26f42e89b12e1ec3a8ad3da60cb686d06a788a99952e6624c197d0ae5c4b293d16e2cc2983f15e29c4f87d0a20f45885505a26c4b86511620c3c96b0ee77977)
(k 9 52 0x3442e83906a0a40e8190262c66a9d73a620cba8751627a4f29d93722b44a9b736a6c4cc9792e25acb293d0b688907e0844a87b8bb14e27c4796d02ace91a7d4e288737a6e4098b336a5e4128ab0c60a40c8170851960654d2ea59425d3d15a5b95716d29a2ac2784d052084679712a621c3484106a30c8f8d7196214538a98450760d41281d03203405807324569a61f46486b0be6ec5783d04a05c0997a86d08a093de70cdf9a33425e4bb91f14627c438210f21dc2a85109a12c1c80d00e54c398570227142f55b42a18b56cab96319e854eb98f166024449f33da7545398703a2143085b1222fab69533ea6e4c19792ea32c5082503205c098ad8530323422cc5584b02e64c0380312a47ca992261cc29712ae16c0d8a104d8d633c5981712622c3f82100e0141aafa584bd38a0ab03e01c8d19f5b4f9087324d3011a4a9624d854c3d8cb0ba13c258ad234d33ae7d4b88a712e094bab1205734d6359d0da1942a84d0889741a7f4fd9db1922ccea9d338e714e19b92ea6acd19a130a1bc258432de5acb28ab23e28c4f88910e20c0386985b2c625c448851061942583d2daad8a73cc5b4f10fa18517433cfa8cb38e704c183107e21c308ad36a6acb28f91163dc499b300e2fc699bf2de784558a713ebe9ed3ae214dc88916d2f462ccf9bf2da32c0764897a7b4558a74f44b96e5cc2da08d5b2ee29c47883033c8d5f5630ca2bc128b588702e01c0282cab632c558a719228c3297a55ceb9732a6224d117d2de7b4f49e53b275ce99b736a6c4cc8a713e5d4b59652ae3dc678c315e2843e80515a4f4d282aecf9225d4618a110e074d886d04207c0d8f90cf922689b713e2ce558651921f45b8a714625cbd10ade96a0a33446485512e0a4488190fa3540e8b12ea5c4b293d15e29c4f89b12a20c3d8b30ee778db))
(br 81
(k 0 0 0x0)
(br 85
(k 0 0 0x0)
(br 119
(k 0 0 0x0)
(br 194
(k 0 0 0x0)
(br 126
(k 9 50 0x6487f0f21c42a821026214c38770da4b9e93ca6cc4a97d2a629c4e85b0a61441e82711e0ec2842f4488750c614406af212c3465e9fd3ae61c2897d30624431ace86d0a9e714e16c039a602cb3e69a1b43279ce69af2e654c8b85b1960d44f8831021f45399e2cc26c4b84708a0740c8130220345680b0f21a40386d3c463c5f8bd12221c3a84502e5acb12c21bc5f42d83502e5b40982d03e06c07806f2fc6b31e2ec5b8930f61d40784db3e16c1e81b12a5d4b09a65ccbd0fa1e42f44a98b0262dc429712da29c398550222242896216234c3a86d0ca0f41c98604680d2f4d30a20e4a10792941b42283905a0941481f03605c6d95a6540b897e5d87d0f60243c87306a6d8b332417a698b132c408d882502632c648b7092588890560a40680900a2442c48d2ca2e252a1533224c388650be16c1f83d072084362b88052ea5ccad8c90be244448710ca0e41681101a2143e89e8890960cc0b8850120b41281100a195ad33276c4983f0421021642684b0660740880d00a2c4ad91713217c1289e294b52a637215c24815022704d487332e1041e87710204cad8a71264f4448a5122214328212546986133cfb9b332a26c3d8790ea0ec5698313a174369e2b1977)
(k 8 51 0x23ace56c3182f1ae5d8cb2de54c398710a20a40b97515a214268350122d43a8a70d2114a68b883f0420740d88f234fb95338e6e4d59832f21cc2d8a50262740b94d19224c3a8630d21741d83905201c6a99514e25c6885d9ee30c5987b2dcbb84b0c91122143a8690c61742f84b08e10c1481d00e2049b15a1e43686708a1aa3443d8cb19229c3482d27a07cd30fa0791922f22cc2d81b0062844283d3e46783942e7ccd79892ee45c588a512e20c3e8650860c44089e98912e1e43584905a02c17a1241282101a005d55b4144d335cb5422734ca9730d219c3184708a104148075d412a1e4248770e615c6485305a144118052d4a68310263444b8910ea1a4238291aaabac66446d89f))))))))
(br 141
(k 9 53 0x1ad7b334da96b2c2534429171ae2e45885108207d59302835009bd35e1a4c698936263c4b8910fe1d438833152154be9710ee3b42dc5988500e2c4098a914e1cc3497f01266af62742d96f11619cb28d71962ec3a86f0b4952b69f93ea774e99930fe5f4b887112e2043b83758cd68991261742fe6d96f1021f43c85d1de7e8368810fe1ec3886b0c61842e849072789ab32e294ba8b513e0f7ad2284b515258c518931020542584d87b02224c3c87702a2ec2f8570aa1442083f07a07c0b87302f35c5c89f30c17212cbd32ce799d32a564a684f05a2ca27c0a8c32fe28c348570a212c0f99a0ea30c0f9626b44c8f11160cc922788510727a4ef9d92fe2ec1f86f3126e4b584d0760b41081b18624c3481f00e0c604c0880700ab49d338a5645287f0ea6b44e9aa19a2043b85f0b612c1f83d05a30c334d50e4b7eba8a50ba1961dc2f85b0465a9ad2f62644b8930e28b8850332c4986244008bd05e5c4b59632c22e44284d1061a4308490760ac0c86b334ed09303e0640b8753f55b1951261542884505a3f4fa9e53b222ce99bf36a6dcc38ef12a3544888d0fa13c7683d8d309e06c5f8c317a2c44e87d0da1542583700a1e42d8418090061f57b4027d4f284786b0d2134128170265b4b3ade6694d1321d432a6a8d71021d438861092254f106691e6746b8b930e534528991261d438b5275c5086598f2de24d630d08011decc8d514a27c4e8991261fc3b8750e2144208b90da1a42e84756553)
(br 232
(k 0 0 0x0)
(br 177
(br 126
(k 7 30 0x9913615c0f9812ea5b4ac84708a1041281d03205c098a7116a98bb2da5a41a86d08201c578670c614c2384505a0a40984a9ef37a17c1a88f32a604148af1067885f87f0ee1cc3685b0b259403ab65645399e60c548a513a1d4308508cd03a33c5383b07234c3a8cb0da0145f9b62ca1ec129b10f20dc009b93062fcb689b2a65d46589d112184b9)
(br 120
(k 8 46 0x5b12a4687263c3e8550820146d096679f71962743d84d076669dd1022444c87935a5ec319ed37a6e4d59812ea25c1482503205c4d8930261c42e80baaf83133d129bd3726dcc097b2ea1945082902e26c538132d43a8a91650720b45385a8912c4a998118615e17c2984305a0940a81301e4a97b15225c3a8d32dcc1861037b328ad10a0f41a825029f93ea264f69e13b26ac209cf392704da9b335e6a4c999131a5ac7b8cb1662c43089711e1d43485109e124088952a6534d5)
(k 9 55 0x5c8951265d42d87109e1341f8890c22441ead26bcd49a52fe5bc5d8a513a2043c8772f60950a21241181f59cc798713a5ecb7883096ad8f310a5a81b5d554d0899532229ca68f91da36c3a8690ce18c2384508201c0be7c8d73e274ce69bd3265b4b08f714e23c4587d0de1641625d40288d0a65ac5d8a7116619831662bc3c8770c61ae0f4768050ee1ec3a95b1662bc538910f21c4f90448af0ea23cbd11a0c4088850f21540b9a6b49532de15e30c538971021842d8bd13a54c5296f32c5a4a980f6004bd1ac7b8b91662543c8730ae1541e8170ee698a7122214b505f86f0be16d5f32a64cc396f1ee29c4888f1161dda50c197d14e20cb78930ee17a698f716625c20aea645992a42be3e4598a112e1c4278290422744488509600cb13926f4dd9a934a6647988b0da66c539952de59cd89611ee2bc3082529a2458d35a2640c30f635cb52d2ad9c136a6bcca99331a5ac7b88f604ac8d505a1ae01f372044e780d3825e869082b29a531a5fc5385110a04294d17e1040f80b34c548690a25b4b087307a0d56935e635069cf2fe274218812345642b847082034028011225ecb594d0a229c0b8692dc234cf9bb2fe7a4f09db36e64cac8a109e33cb10f23021046341f8910e612c1481f016699e60b78cf2d61340e80d2d4cb89106a004588a70fa19c228630a6104bd13a1e40b86954c604ed0570f62bc4586f05e04c634634b534cca8a713a05c29c3d8b632cbf9d91626186d57b34a64cc19591960d46189d0c20ece585957557cbf98d36c33c05793624ab2764c98db11e07c0e86f664322b48456c4e79af2de2e4209f50bd10635c5d83302230c0f8051720043e83511223c678cb0820bc5b81d16222c48b0254c57cb78331e635c588830ae1542081900211acca0d402774de95b2a63f85bc2296703e0654d13a134af9611962c41185506a0058d354cd)))
(br 83
(k 0 0 0x0)
(br 172
(k 8 43 0x33c6d84d07a0d41280919d31635d0a9830d218c2984a88d0fa1bc2984f09a0d4058ab00611a69cc197f22e2ec6d8d71461f4378690a60f40980328432ec3962b3869ad66442f61f46d94d1de21c2983d3dc3bc6d8650a612c2382b03a06401b0e45c6b84d162af99a81459893011e0f41481f0220340091a619870ca15c22999452824ef9b503e5b46b84d1121a42a83500a0056700957cd52ca668b940a45c6581d16228c4b8930ee1742083104a3c8853ca5f43a871)
(br 173
(k 9 41 0x348d53aa6e4db9a70ba45c678f110a784ba8f916a2f4468670c612c2497d312e2b32cfa1d41e7ccd897f11a0f47158740278c8b8b10de12c2c4af1e260c319db09216abe8853aa6dc34c768db04a354308512e2c086917d2e2ba9d70c18930fe1dc398650c20741f952354208cb0e22d4588290ba13c2582f02adeace764d296b2ca5846fc152c4b3e754fb9d7356694b59652e220c8b9d92c22da794ec9d73aa6dc0a81317a864d89610a22542f997082604bf9712d65946d8670c634d8f16557cd706585d09e1241782901ecb95f3461d43582d15e5ecb78db1121c4378530963f47688b10a114118cd86f0ce18425ace16236c3085d09e12c1782903a055bd40218c7d18917e36c5e8913aa1e45c475ce485b37e694c38b90a26043695f2ea2c59f41e804de9b92d62140f99a5f47cb3a1862f46983d02e91a12c0d8a113e7e48b8570aa1441e81f08914612c3e81f0360144999e08716c4596e6f4d38b107932cbd96a2145c8f30a136c7699d1aa0b478c798950321bc1d81f2da5844586109a0742c46a89103a124c78552c245c429831b6cb8630a91da3545c86d0aa13c2682d01212c24971624234329c52da0ecb28691e61342081d0320142b8d61a63ccb08030fe1cc0597f2d61b45c8b70fa1842981117a3543ca2bc058a309e0ec4a87d0da1943085b0ae0840f81d03604c028d65ec14b3e2145c4553aa1587559d332714c19bd34e5d43485e96ad883f8d719967cb589117218c588f266803ccf0c6184488d53c415e22c0c88906a0843f8750a65e8d33f26f43c85707a2e476a2941a684ce9650e21742884b05e0a40a8d510a13c2f4b51e64b86940e8190261d40786708211c2282d00a004669bd36e60cba86d09261cb68cb12e18c4286106a05cd33fe78c1e8f13f58b)
(k 9 50 0x19a31634c5d87d0e2185bd19e306d9a2944a6847985105a054224588db2fe6ccd08a306225c3b84d1da754678bd0ea1c42592a30636d02a013da25c3b8750e21442684b0660c41480d17a0146d01a6c592a0d413807002284438650522a4cd1e4428684bd12a17c798a31262143e8770ea1c42a85102a0143c8ed2450a9f118934233c428610a20b56d06d3c42e86a9c138e684dc98f3065948b8b10da23c4388509e31ed5a053e25f47c8b512e24c3b8750ba1341d8310f116a25c2683b11e63c3b8172ce26c2183f0061fcd71fa1c46780e25085707e014548ef1721fc148790c21041381f02e03cb3b4663c2487330e2147c8bf09a0746b86b0be00d019e732e26cd30b91366585c4619ee354ed9170ea3f47c8ed1962c43182b08d0ab30c278191c16246a8851f22c42338e60c2c44f8750023543540089325c2d42481b6258f43a2dc3f43e8790262543a8690c6184248470363e46a8ed1622b8368f90d51f22c42999f06a1aa358ae77c4b8b28f70ba2d4788b70261197f17a7fcb7b0e7ec61c549892f65fcb88751fa1e4658c310e214148f935618c3d0145cd0520640b96a448a107e2a47c98d03a89d0e97b38a60ca68db12e2143a8670aa1142080b0026983d3d669c8b89f1261e43182d0363c4128d51c58b09332e06c6b98310a1ac2f80918f61cf597f1de1dc19a0f40eb46156c585d16a35c5c88508e0a45f45a8291ae2e44287508ec79a70be5fc6d9976ac168fd17d12214c3d87109233c5a87909e32c2f8291aa2f4319a12fe2143bace0ab0ea1041e8350660c40986162c5d8830ee18c2f82d19e1526d9eeb6832e6b86b0623bc2283d17227c4487f0ee1cc3884f0720bc0bb3e59cce8b313619c258ed10a0b46697b0c62ac378db432804bf9611fabaa1557ccc981))))))))))))
(br 107
(br 124
(br 153
(k 6 34 0x54c4d8438570aa07c2884d08e1041d81702201caeaea5e4b58b95dca99b7352234be9712d25846a83911e0dd5b3923dcaa8d1)
(br 156
(br 98
(k 8 41 0xddac680cf09d939a694ca91f1a627c4a86f08e09711e0e4138230d613c9aada37e5d9832c280cae8d314224d5716e26ceb9b73a665c5e87d11f15e27ccb3421633321f42282300e2c4b085308e0f4c78270de07d5731239c2b84d09631e30c078bd09a1144a84b0b60e43782159cc38f316e1cc4faee1b6255ab06d96522e264698bd12a1cc2082d042b38d113e24d8b03187f0be14c1c82d04e0840d8155b42eda336c659612aa02c319832ca30c5e87f1a61f43d8730be09d57406764d09171321040e838b567a4eb9d3362254c58c795d2d22743e85712a1cc1aac66d45b8a157cd3862408aee574f19cb392714b487b1b634c5488f00a97e34c5b87b13a1641a8231962c43e85b08a0630fadc89d0b20e40a9a52d26747906b0fe1741582700e0044e9cf35662cb08e71961ec3b9570b2114118b1332468ae9750d2114108bbb722740aaceb6ab615d5dd53)
(k 9 47 0xaf99512623c2884f0860dc108170118c315e1842e84309607cbb017e178b12350d93a8141e8290ba0ccaa815002754b296107205c57ab6157274db5b4db8b736a0c688d555772a65d4ad8d11b62bc4b89111e0dc058aa82c4790ca1841780d1f46880312e2442a84d0720d47248d06d7d41b41e8af0de32c5b8970c20e41a82d03200c46afa8156d36a2c69e8b68932ee244b389f0fa14c2680918e14630c698b71525fc528910c216cb38550121a426ab66f50ca033c2764e99b73422844c89a88f5f45b58d0520d2ba9d71a112e0843681918e5f4298290faae95322e2ce58ce0a7a4e9822b60545082a4a35f4eb9d536a69c8b8af072c085f58106e0aa976bb83d0a254c698af0be1741bb1a7b4e499130a5047987b0920d355c3e8790de18c2eac62cc9e8690b24a9ad2d21fc089523044c85f08a0e40981100e4f4e59c938a6dcd788d35261cbe9170fa0ccb38e71a22544783d05e0343d8630b227a2fcc08c33961b4248970ce32cba8c715e23c22b4a2c4a9a272ca55c7b8b30d612c1a85741281f2ea04c0197632c0b9672b6584109a90990322d2b19af3465848f8d104205d8b11e09d56cba8a52fa58c8b8f716625c2981f6055f05901e1242fc970b609c0d80b3062b6c09af0c630223c2782102e4f5cb3fe61c5b95d412784ce84b34c4f4598593c60942ec26cb08b714a09c4185913e18c6387d4f42f83d0f6012b4a9e9967ecf686a4248450720840885d4f55d1a2af8658192c4bb9c530a39c23d67045504d19811cb02342507a04c8732d5717e1cf0fa1ec229772c608c108cb574af9570b707a12c1a81d04a00c0089d3ee2ecaf8450461ec658c11ce62d9f02597e7d4f19d1302594a08231962ec3d81108a57c8719f27a16c22823022618591815d42ba5dd8f28260cb286359c5a465887086584194c32c55b5b4bd))
(br 104
(k 0 0 0x0)
(br 180
(k 8 53 0x11963c2c8011725843b8c30be13c1d81316e1745d87303e06c598632c68656d37a6e4db9b5362674c896b2822543f8212ca9e85c86083302e04d5b0ca0a410b1e5848c897176074b19b936639c31997326644be8531962c4ba8f71862cc3f81f2fe2c22e45b85902a5fcae9c11aa31c0987b0c600c2a56357d6d36a5c40682bc7b81501a5ac5081f00e30c5d8b911a2dc3185b0ceb1a82874ce9650cbac6bb91f2ae2eaa98952f46299530255451881)
(br 160
(k 5 19 0x950d60142f557346634c598730a3cc5b8a30ee16c2a91f13e23c40879)
(k 9 57 0x2fc3da488155b50c9f93ba764ea97d2c2464738453ca34c5989910e084de8810fe1ec2e85509a2aa56c7388f1a632c0a8a10ea1941682100a2346940e81b1aa23cc798d0de034f69192d6044028412aa0c20543e8770de14c1e81b234ff9cd2ca34c65837066ae9c904687d0da10c16821232194228b102e584ae8e718e1d45c8cd9b656cc11961640aada204268e287b04a054be86f0b20e41081d026104c5010c1eb02b6a2b44e86504a034027fcfd9e13be774ec9d339a6dcd89a51460dcc786312e32c4a83918a1acc195b23e2cc508990e210410815002234aa952ab9b535254cd39851e60b6b520c40a80557cb884f0461b113c4385f01220c198250fa1b4318110d60e4b182f16eb68690820341bc1a83305e04c5f81101a165190ba23c914527a4e29b52d63dc2582904207c0d82e89f0360340498e5847386500943a86501a468b70ee61c1e81d31a5ac518c313223c3986d0d210c2a9221f40c81338a084de96722e31c2e86c4b689911e19c910c207c0487d0e61b4b58690b21541e81d4649d2e236c664a13124d47985b49d40a30c3098944287410a033da784ee9b535a57ca986302231c6d8993525c4b29351961041c83706605c509721e42743584909e58c32a2d432815019ed3b275ce99c537a6d4c29672ca5846d8b305231cd88c30fa1142183d0720d4108170262844c8250326aaba6e4db99d32a2053d32204985b1761ec318590920540699117a639653161ccbe8952b65fc5b82bc5095232c248b112a1e43985509e1040b8151fc2898d1e6b19a133a624408275190c61342484106e05c08834220c8f9a532e60c3497d18e28c5096116b1a62c4388a311e02d5b274c1422594e681109700a2e8590f634a25c4787f0561ec1280d302ae84132232c4084d0a901a4643a8a145285cfa9ed3d672ce49b932e36c6989705a23c3d85906e04cc555c9e9a930a3cc578154d4d69792aa45d75))))))
(br 120
(br 182
(br 158
(k 9 43 0x5886f31a714d09992825d42199530e43c7b85b07e4d4ae83d15220c3f8610be10e1341586b0963044d81d02e0540086513902e01c0189d0025885134a0a432c438430222a41991b02631c4b8f726a56c4f82911e05c589226e45180c48d2fa3dc5180713e12c8d975182274329351f4c083681348d1021cca915e684ae8b309627c5183e83d0fe16c1c8071ee14c2180f002574a994121e1441f8b30ca1b41281b15e13c0b8a316446c3e8af13e1941581d1eedc82db1a5d45753533c58cbe93926a28c2784b11e106ad95d174c186105b0b10860c4148170260048c86d0cab394110e14c1c80f16631a31d6332e5fcd98f70fe7996a18c2ba4691b15e0844d8730ce0cc149650a2694c097121e304268472b6724dc9751a610c0983cd8f27c2441481b0fe5886795d1a60844e8610a632c4f97f1361ec6096e57c28d5318e1e4cd0b10ba16456cc793502e26cc296540277ce49af31a5fcb894110e1cc2980f2a65a9cf366654c88b329a4643c86308a73863c608b511e1942b81f00a1843520ecd583304204c068c763d5b2fe13c3dc0d8070c234246aceae9b909a0c35751b32246463d532ca534a08b118d167574b4941052b1813e3e831012754e681318e0345b825575ad3ca6546858156c188c10c217c1684d02e034b2a1b42e7e4f09df3866545b8733726ccfd87708e6b4c997f1666bcc898d0264646187f0a606c58d536640b35747f1860e41494d114684cc9814d4d5)
(br 102
(k 4 12 0x3464e8c116a17c488630da5341b8152ae1a553)
(br 160
(k 7 39 0x46c148235d46791712e3cc7384318e61cd48313ea5aca990f1862942f96a0e43c86708a0fc1482101e1a55b39a5c47b8b30b60721e61842a82f03a0444884086f2d2469532d4e68290b517421d0f58ce294d1a611c0f6b183c94646cea8f72ea534e29a1274344d5)
(k 9 54 0x26a3045489701a2040a867192ad87934a63cbc853022ba9f938e5f4688910da0e4c298316e46d099df38a2ae999692ca5c4c986259f0f61bc3184908e06c0b81306d18600dd518e8650aa073ca10cab8d30fa044d693340a78cef9d138a6ccd799131a5fcbe8c116614c0384e8c304a34c0e8b71961bc3380f18e3043f8590f647c31843097092114108a302a30228cbbb3e32270c318830f6144f3b7686c6288117f092054d4aea56c9caae01393ecf88f09a054378630ae10c0d80f01619d3335a60d350d699e8d8adad264cb107e08f8310b20cc0c81502210d751ce1dd3511f0c20840ab3628cf39a53265e43c839e5893a5d4ca9932f25c4b28170ba1241f82102ac8873cb14ccf19692363441c90e1a32661246981d1621cc378610a21340f8c76ec09618adca0518e518738f260ce1a0b3ce084b4ab66448d85359c13a174408630fa588c708e314388610be16c1f83d0720a4038792fa34429ac605ad574d4be9a53125a4169ad2c51490f0e217c1f8612ce684c9985306604bf9631a20e55f17f0420440680815d4c296926660c6394646ce795756d0b9df0860fcd79a73266342297f2c657c598550460844385301a9c9c51aa0755d19b2be1ac258470c60933041fc078092d42f8cb84530e0b41182102e0240085f0bb33d0d9770a231c0f9aa0e614c4e87b0d211c2f84b06205ce09866556b14617703ecd8c315223c1b86f0c663c99a1141a804ef9c92e22cc518870e61ac338610a611c1e95f26c6993934a5a48d8d10f27b91702e9870e21943185f0720bce5805294e49fd12e73ce284f0426acc598304e3cc738b710e1cc21b029a9a132a0545190f07a3441f8c0b0a32cc79ad34e624b39652c657c8d91922e34c57a9a0773862a44f84506e10e1a42384502a10c0687355c174b15d5099e338e7141f8e732e1b41c9333f25c4a69692b63546881d035a1eb396323645d53))))
(br 177
(k 9 48 0x688c681e6478c715e8c8951061242ce1259706205c2ea82814dc9874f4bb97d3022cc169892d4594138210226a4c19711422542e9691a631c548930f21842480b08a0c55f32218c0d26a55d594f29e33c2724dc9b334e65cc883730e5ac588a10ba1442696957c6398936e45c579a5336604389792ee3cc229191921b4689aa1220a40f8130161aaae9bb3726dcd299b2ea664ca9812ce31c5784f08a46c8c8d30763cc4199a0f334c5a8830ee1bc30817065d3d67d16a053a62bc3886f02e5f515a0b4126043b8bb3966acae8d31861ec2197f2f245c688312dd139892ee3255b0d51921f4109692ca33c638630920e41b83302e0540886d2be0914646980b19631c598630be16c2484707e0f41c8370660840b81502257d149ff3d220c679dd36a5f4b291b1520947bb0a6b46695d5341369e96732e4646497722e34c68aa618f07e054a98c70c20e42e845076c48d531a83d059f73ea7b4b28c90f20b4a519755c8f80869e83505a03c059530661f4b510645ca0a2d452844fa9c932259c7b8d114224c2c85d08e1041c80737a02dd3d2355d1021741485106a0340599713a8a4e49bd32247c7b87d244339950f2114188a50c655c699694e456cab8531960c4168230022c4c5)
(k 9 59 0xab91918a2843695d1ee3cc608b315e05288d06a0cc0b813002ad815674c69650b382b0221741882304204c34ab6ae97d16655c7b83040f957022618f709a09c07abe9c8cd36a66cc0aee85cf69eb3ce72ce28cf12e0dc18370d570beb865d93919e0dd0b9d737a6b4399ab34e6245b8af0ae23e1140a97d1aa31c548650ae05c0885d4a30ba19c318610ae0fc078d50aa10c108c91061b4118115749983956cd78870be9190723dc648c715e2a43a85b0a605c59aeec29b922e3cd353fa7244786b09aad655c3e85f2be33c3d83f2ba46c8b8cd15ea68d30d319a24c878772ba05cd298d1ee2cc4384b2320b756cfb9ab3365f4878b113e14c22aca534da9b33224d53d15d06448c84b08e0fc0f8c54d57f41a6bc218c731e18cc198d0a677cbca1d3723446095f55cfb9bd32e64c8d91710e6b408aae97118208c4397926647c6a8d11322443685154cc082942484708a10c1a83305e0b41482704a0840c817026044068094e5413fa7b4ed9c919e3344786b42e4f4e28d36a42ea4e97d1325c4b58d518e2cc5486502e044c687504659ca083eafe63cc396b01e54c02899072074469391061bc1982f0260343185309205421a6a47ca08911aa344658c70ca1741188755cda8f730285cfe9eb3ce724b29191a633c6689711e1ac1b848a7a7b4e294d65409d02a04c08ab65acc68f715e27c4384b4f4d28d3456845009ff3f677cee9d918a234168c91026ccd19950c2644c49792be47c688a50e208d2ce16c3786708a04d5b2be3dc598870fe1742990f4e4da8c485314a1f438a9a7148b821eba97d1225948f9171ee354598a90b6bb9c938a70cdc9b52e24f4698cf15e25c79a6a5058b)))
(br 123
(br 153
(k 7 46 0x1262bc1187f03eb68b359c2fa033fe7ecfb9e33be76cec9d539e72ce39b53625e4b08c71422544388310211c218410b89365d4298c71060cc0c1704caada584098a11321dc2c9d31c35fc19a0339e64463a6a77cb486705eab9d736e6ac4d54d35a69c5191130a4e45c897)
(br 156
(k 9 47 0x4f1462fc598730de14c2883d0720dc1981702a00417c1682b02e13c138050066d91b18e1845942b85308e09c0b81902a0144f85710e1e40a81357cdd8d3032344518730ce6ac2883304e13c1181718e36cfe82d27a618afaee6dc5991b2ce18659cb08b30a604c8d8970c61841588f09a20c11ac613e20c4b86301615c2784d05a0acb117e6080db30ca5304248972827dcd39a130a18c9e95d1a62fc598690b24a825c4886707a0a40d81702a6188f10618c0c846c518931020640b986689722bc2e86d8a10c20640993527a2cc578810de678f335a5a43f84302216d0c20b41180967cb4967096344b093d43a80cf69e33b275cdb9b134e6144a85904a0345c85d81334ce99b335268cd098126a2c44f8990631b6844fb9d739a584638930be72ce39a934a6848f84732e5d44f89b10e20409ab22d20242344f89900e17c1a83305e04c0685a51f13e584fd85f564eb8113625e45c83f2aac58233566bc6880da4b9b63d8cf16d30259c3285b0be5d8bf57c2362ec588a50fa12c1581f0ba10c118a11322544082502e03567136316af9b73025845c8195dc46c5f89d1261bc2f84f03e04cb38db346684ce9991a26148f8c71422640b80d1a627c4a881096a08dd85983f05e06400abe59cb0941061abe6d81f55cbd)
(br 160
(k 7 63 0x2bc136c78af2c20b43486708e0cd6d2f25dc4096b2ae17c0f8132e224c5084f1762da26cd2a272fa2ed753c63445982f11a16c32ec79221524e8b58336650e9d93965944a8110bb0fe59c0f81b02203cd32f50499531a154288f31061cc0b863d6d3556339e714d499d0726148f91913e2643c829)
(br 104
(k 0 0 0x0)
(br 166
(k 6 37 0x9b102b4b1e5a42997f1b62bc0d88105a04cb2a173f27d4be95912e1cc2683758cfd9d139e734d689f13224c3b8751861742f53530a554588a3)
(br 170
(k 6 25 0x17f2d626c319b1082094118152ee5acc141a714b087b0be134168812fe85cfb9ed3beab9e93866dccb9912b23cc57989)
(br 188
(k 0 0 0x0)
(br 158
(k 9 62 0x791760543d8630be0fc5f8c383d0260345280b6e4abac587902e30c39851142254319361f41c87737620c129af3560fc1a83305e044068bb42e78cec9b3026294cb8bf17208c3a8cf304dc8450c7aba5f42a85107a4e8634c12a4c88f30b2aba7c4f19d33722a4cd58ce189106d86146a9361f43985f03e575019e336a6442096519e0fc4a8812e22e58b57d6906a87b0ba1641281913206c6789508a2043c86708204c5cb1e5943489d0fe1dc3985f03e8d82658f60418f58d099f11322fc5b4c48a530a2044c87b08208c9b57c8d98139e6ecd099f336664b89355fc2e209c0e8131a61144884707a07c37ac6274c0a174265f45484b3ea7c4df9bd3422e4578810c2084d78c73723ccb291b3866249aad6069186ae8a9584db99d32a0b6b3e5acb280f1b62cc3386309e0cc5c88f0de31d5d2366e4ca9912fa2bc48851302294cc9611e6ac8a30c58a50ce28cdf899096ac91b35e63cc69890aa614ba96b2ca2542e8b50348590aa07409a321dc2484509d5643c8730c617cba9dd19b3346a8e791a254c481fcb9046c6f3047982501a468c69990c236c5187f03204c3485d0b28ca190f60540f60dc1982d05209c0f81701a6a8f2b688258f0fe1b4d88730ce17c2a85358cb0aba2a567)
(k 8 36 0x33c5897f2d5029f93c674ce79b534a674af9832ee5644986708e0d581142254368730d218c228410262ea2d4f18231221d43986b0a61441f80131a0d319e26c234bb30c4184300916211c1f83906a0bc0183482939e0941f8a50da1542884f05e0848d35451ada6085f4678a33c673ce49c736a6c4d286330631c588050922644a86b0ce1041c82f02a04c019826d88102cc35ada0321ec328215acbea254066c46996a284cba1d3c674c319b534a5dc4c95901a36c4a841038b922543d85904a1742080d17e1fc2f84d1422644382b574c18014b8607c0981101e0340580185c5d5fc358415d4bd32276409b2d44984706a20c3f8630be1141b82b046cd8d540278cef9d535e34c3799532257c678910e619c298510261ad61)))))))))
(br 141
(k 0 0 0x0)
(br 175
(k 0 0 0x0)
(br 115
(br 156
(k 9 44 0x67cc516e1045c853146284248157ac0deb68a31862844383326aab86131275cda9ad2ea4f42f82b3a66c4a081fc3d82b33263c5a89f0661541b98131a5545980b5fc5188710619c2782f2f20870765dada34cf99b728233c0e2306b6a1f3b25da094067cc079d33625d49e98d302504508611833465d4aa98d2ca45c388191861fc159a633c2685db126dcc78a359c288d16ecb08c18990c217c208d372c05790f06a1842d85704a05d592ae10404acedda6671ca99971e66ac2ee608d30ce36c4b9752ca55c0a89b1021fc3c8690c61241b81105941081b0225f9b930e1ec11807199564b0aee34cc53ce63cd6a1727a5a4a08cf0e206b274aa817022004578632ba55ca98cf1721f41880f0ba16c1c837042054018b121910e05e5f95711e3623043483703258a073927146da6a6b4c796727a43c19727448801564b71a6504bd19d27a18cab94119e1941b83302e0459539621e1146196716a8a4698630b126a3cc1b81b02e0544cc7997e11c2d85907e09c0d45541c8154d4d29832ba5a40de0133a06e2d5c167d0d8bb1a611e03c3196926627c1adfb2c25785785533c11eb386316e02c4d85b05a06d0f314c29410b50c61ec1c8db1822e4438670ca1442282f03a0ba698a310602d3324e8d30c6469a20f60fe878c382180765d0595d1b611cf297917e1fc61b3e4d42e54135655c06a21c4f91e43c0e81b02e03d6509f01601c2589b5dc114f298310211c1c80f32ed396101ac8d1360cc6991e5dc8783763cbd5b408704e0440791e5eab265cbc97517216cab8b114209c018c334d139e33766dcbf8bb13e11c1b81d03605ce19772661dc2b8550a207c1820e40b883022024028910fa0042d97a5b9f9126654c48f319e28c3c8416055b)
(k 9 61 0xbb5d55b06342985109e1341b8015d42fc2984f04e05405867d9b604e497d2e21ed6d146804a9a6a80cf39b535e60cbc9672221e43983906aab955326504e39171e63444c88d0478c55d4699af0e66acc698116e5546a88d0b219909e12c0982f01601cac95504eab8a33927142a9af31a5e44b8db1a623c2c8468350025e45c8a32c223c2a8db0d2b69813ae71c5b9ab34e62cc48770e615c564abaa64e8af22e3cc1c8619b10f2017c029aa1fc278b72ce3cccd8d310e07ce886d07a06d6d56cb5402134209590a60d30a61341f83d0720cc0f81d02e04406adaa99d91469e86300759b2fc5a9812ca43c5c8b710e1f43a83906e05c0a8050ce18c2f85b0b213c248350660bc0981101a004274bb35e6acb09171e633c4f8970e614c5998b1461dc3285515e489b522234426aab98b30a2dc3b8573062e4c09111e63444c8390f21cc2c8532a699856535534c9aba16e27a05e80b7bd3d3544888109e07c1696a5d4098870ee03d5b44a0f56d1863450e9d936e6d4d99a33265e4b88950e614cbb95721e3143486308254c698930e228c64856c5d8c301e33c3083501a5e8d10f670cdb9990b6254c68390f2614b89651666941e9571463244b8730a6a099d1065648c9111b611c0086729ab499506317f0c212c0883d0820840986d0c78bb03eb68b72fe594619171422543084d02a59cfa8210da73cd791116609cc68990e614c209191b6ae84b89d0960e41680743cef9d936a6cc0bd7956956415d56d6d54ccaa7a244aa9b93461c41768788d00267cae8c913e1d4398530a2104082d1b2e5548c8cf1a62d40588f0de1ac0f8130b52ba2844b89111a34c0796156cc795355cc98d115b08f16a5a48c8a102a564618b312e1f43784d04eab9812223444c8790e654c29a6660991))
(br 153
(k 8 41 0x62ada85505a0740675cfb9e93ce764e99b735a25cd39a12f2584ae8c71962844c89510e1fc1c87908e10433ab600ac0786f56c21ace32c11eb3b2e77cd997d072b6a033ee764eb9cb38e6acbc96126a2844c89508e1044daaa76cda9b10ada151520bcc508e0e6d59c732262d149df3866ccd79ad34264cc69853065f4b496110e20c328610a219c2b853026bb99b30244415b3358114224c3a8710ba5a4268d11963243b82f18a2043284105a564aa8c714a25c468870ce4d54d)
(br 154
(k 5 30 0x2b29c8b90460446d8cf0720d40e8d510e1d43382f192764eb9d336e6c4d29852fe5f4a68a113225428841)
(br 166
(k 6 49 0x34c4087308e17c1f83906606403b82368950b216c2184103e04c348b758c6d99a32c3f91714625c498830ee1d42e84d0969e9a330e614be9792aa47c648c51522944f871)
(br 181
(k 6 27 0x1ac0299a2358f2fe59c1fab66d4cc84132e644c39792ee2cc8c8c91522642329e8b70ee0bcc39792ea2bc5497722e34563346654be95523e31452871)
(br 170
(k 7 46 0x1670fa16c1a8cb5b4ac9a10c55dc419ad13e1858f12e47c3985704607cc497916e27c578691961f44c85b08a2543c8770c6104ac9412ea1b61a43e86308a0e41181d01edfada5640b89712a1244988709e10c1386f0f26c4d088359cf39d91421fc1a8e68db05633c319752d232c5784714225c4189508a1e43384106a0555d35a7955b4e4cd919166324bf9712223343a8d5)
(k 9 56 0x39e6a97135e634d69a734a33c12995326614be97527231c5987d0ee4645285d4f42345b83d0720b421861c1b61ec4d84507a2943f87706a1ac2d83b0720942e98a1940e80301f8bf3449d0bf1521a4328032e59f436854e88670c50fa114288470720bc0e85b31cd683f8db13e20c348472d2eaa72684cd87519245c6a9753025f4b891119acd9ef3a26f4dc83b30611c3a83f13e1bc2d85701e00ce798145681cf49ad12e36c498630fa0b4638130fe1dc2e83486d09a0f41693a78cba9952fa594a09390722953d56cbf9af232b69d936a6ccc88990d104b8811961f43384908a0943480563596a10c1c83104a0840c80f00e274638770362dc1e9971e101e6541297907e584ae8cf14a274318c716e044658b90ee6942f84708a36cc50fa16d6d4365d431413a3e764a084135a9c8791aa6dcbe8753365c43f91756c354ad8d308a31c4c87b0f218c2d8472ca0a4c93025fc888cd0ae8468b10e615c5b81f0165fcc9975196134529651b6669e105ab68770ea19c318470cd5a4eb9b10866542087934a7e4f39d936a31c508950260b1122468b70e611c2081f02e02c659a64643f9b33225f4a09391329eac601042e82332e594c515221c418690ce1942882f0c50d21942884705e71d6d0269c9632fa45d5b3361d4b49c336a6b4c097f2e2464888d519a6357703ca7245c888971aa1f43a83144b8690ce09d3958c0db1621bc31a0501e6d4c50d2114ea95d27a21c3286109e0c4118d34e428969336654c097f2e2584888b31063344b8750ceb397919246559))))))))))))
(br 172
(br 119
(br 102
(k 9 53 0x32c438690c66047e8a30d60ec798cf15e27c1997118e2c44a86d0a20bc1486b08e0b56738e3f4518330be094cb9b90c613cc981f086694ce9f32fe5c4438f333680437ebd8a31061fc5f8bd15e0a40386b0c616c2183303eb7a0730e33c4589b5a4e681a5a311620c3586500617c268151875a4b38631fa85cde9b73022bd6b39e654b285084643486709a11c218350660bc0f81d0220356f13e0acaf9e11920fcbb8649fa2cc37827cbb87d08e0cc1197317c086b795f2e62bc628870660bc0f8f2b48cc97765d8b37631c3da133da04d3714a196734cc9952fe5945f8af0fe6e4cd8a313e21c199cf43ce58a716943e7ccf69df1aa2041e83121e03cb7a1742682cf19cb3425fcbb9732da59c4186317e554398b714e294348350660bc0981101a5ec688cf2d632c62aa658426c8780d19227c3782b00606485f0de1541c80b00e4db16c3a154166d46a8d10fe2fc628a11960a17440f26096113a2442782511ab7822d6f6f429812d6f71c28d9f36e344349b9056694f79e30deaa9bb346604ae8f700d022c58d517a2042484707eb797b44e85509a0f3e67c4f69c902632cde8830a62fc6387b01e2deb6a113de75cdd8a53726447b89f0de0acb590f3c6774da9a92c25554d3b60468c10d60c40785b1e661cb083926c4184f16e2bc398690a611c218350660bc0f81101a00d6f09b0430dee28af18a1ecfb9ed37a584aa8812ea3f40186b1e623c8b39684cef9dd3b66ec638130b087b0e61ac9b54d370b308a1ecdb9a734667cb98c50ba5bc4e95d1161cc178f72f63cd674cc31c7b8591662c45786904a15c1e8dcb021bcd99a52c25347e88b0a233d1b)
(br 46
(k 0 0 0x0)
(br 82
(k 2 1 0x1e4c1)
(br 77
(k 8 42 0x3049b8bf1261d437859052037a724f4a99f30166ec8c91104e534c30618ce9b8c92f4c39830f232c5987f0ee1cc1689b9864cd089fd3c6744e79ad3526944e8192fe609790e65349a8cb13224c3f87b0ea17c2c8410522fe614c08172ee5a4b29111322ac3a88b0ee1942b93d07b1562dc3b86504207d3736a27c2cc2cc5088f0de1a42981f4dc8898226e579830e6ae9cb322584d51fa7bc40861043d8b2f62f4b69612aa16c5389912a184219927a4d29811aa60c3986313e7bcda9872fa5c4a691111620c3d8770de14ce72363cc51897)
(br 126
(k 7 61 0x628bf04217c0f86734d059f53e66543986f2ee2043e8650aa0cc579792ea1dc288c140e7bcef99f36e66c318471121fcbf9731265ac5b84d19222c598a319633cb891912e1690365fcc34f4d49a513e19617c2a81b1921f4628b716627c269711021bd5f26660c39d3723629c41861)
(br 156
(k 8 41 0x12c118830ca184138370620444c80f00f17e19c2f84f06607c1c45ec7b2662c4d13c22cc2cce70fa5e9f518e22c79ace0d12ad3726a32c5389f0ee1a61a42483305605c1a65fc911465dc3289337a66c0f8a70be11c1981b2f47b9e12ea15c2a8510a712606f22c0671ac1585759caf85b14e54c23af62a629cab344c093a1263dc4798e1672a64e81f2be1dc3784b0720dc1981702a044009964d45989f0fa0a3314cf16e04b59cbf99732a19cb988b3ce4d4678b710e1dc2981327a7385ecd316e2cc0f80b14e0e45187502e4ccaf8f2618dc82b03a03c588a12da1a43dcaf95321e2c44c83133e19c2983314e4cc6384f03a11cbd26a358b103a06c0b8670661a49a81101e0e4508870a612c2382f04e0540980b00e738cb16e2cc5784cc5389915e28c5088d0e61b42b85509611c0783906e0cc0b815026044c3254f78770c60b46289f0fa33cda91b17e1e4c1)
(k 9 52 0x1ce27c478730ae22c3b85504231d335a4c3422744e59a92f25d4d29772221441bc458693da78cef9d139e72cde9a903e66cbc9612a6324638bf13220c3385727a1542985109e0c40ca6e2745d49b8f710632c518cf17e2343c8730a201462a6a7c4c294d1e624c3f87b0be16414819ea9833c358650b2a99aa78c628af30cfb9ef39269cd29a330e604b88f709a39c5988b33e20c3f8630c21441982d052336b78f722cb4a2742a84d079f73da7c4279db30e0a4f79e338e6fcde9bb36a614bb9752e254c648c717a20c3f86f04e0540980f0d30ea06f62cc32ac29a6e5ec7989709b86f0ae5a48c90f14e21c1687f0ee1cc358670c21441982922cbd9ef3b66ecda89f346604b68f712e24c798830a632cb5a6660cb391b2220c759c2587b2d632c538a313e1dc268e704e18e7ac3a81d3c6764da99d2ca134738b719606c5f83308628c4385f0638175ac599ed3d21dc039e73a66b48781b17e1a42683b23232c438730be5bd5f0de1ace79352e27345395326e619831e61453d574c8881)))))))
(br 121
(k 9 52 0x58c0bb6945087706600c4f89903a1d43085307a9b8832e406f4dc6784f17e2bc3f86306e2445996e3243686b1c316306a82b03a06c05ac62c4218374dd9f1371651aa32c3d99b15e18cb397b5bc679a72ea1bd690b1a6e2adcf342584d30cf9a61b42880700228c6d8a106231c4089f1061bc3384d1aa0dd55026ad2b68d097f18e174d69732da5844f95b2aa32c64a9a09b1621844484d0860f41a83305e04c089aa5dcba9672c260533334f291914e1041a631c4f8590a210c1581d026cf86f44686d0c9df3b6734e19611a22ac1b82703605cdb2f618c2999a794d48772f2464538e7126104579a11961c49a96719e3244c98a5f48f809b07a0840e8da578478530961041f83d05a0ac0f81d0366db3e47c5986f19e814f29dd3b26dcd096116e0543e99732a32c558990ba34ce89991a21ac1ca720b910e1342181b16e00c348670a20056301dd19396664209812f24f47b87f0d61a42783b03234c6a8ab12e1bd372fe134408492f60e74dd35222ae96d29a5545880cd0a60fc2f972ae8d30da1ac26a6eba91f04798a31c598a712e224438830fa1d4328610622c4288bf0ce06c4fa721c405fa72628251460c4538970aa21cc59853025848c9111722c44a8890e2194309ce4f47b8cb18e2cc5589f13220c3b8750ce163574c89772e65848f8b113e5b48c89909a104aa9aa004af2743026a91922225c4987d0e22bca5)
(br 115
(br 97
(br 126
(k 8 40 0x172a99a62bc5187d0261ec2682f2b61dc398db02aebe93a06c0a8110160240b83584302224c5388b03602caf3a2628bb21e2341765e99e2c40f4468870f21dc338650be15c189a6144136699729c86981319d55c3b9924645882f03a04c0798a5bcae8b70e62cc0387b26a29c438770ce1941e83906e0cc1881702a0445d8af11a684c598530228c2d85721e9985982f0566082ec0d87b0be05c048b70ae0e40f9951828950a9df37a6e4b681d16f274d49a72fe2fc598a312e1f4398692e45388b1021353d)
(k 9 52 0x57808b0be4682904e0840c813204ba89a8b30a60fc138da0ccaf0e6714479c304a9ca0334666cab95319e2e44d8990ee16c2b83b0720d40284641481701e489a665cb88db09b1460fc4c8890b20244682846d8b114ef289bafa34c9a9820219426083f03a5dc5389b1021ec2c82965ca68b90c510234428c33c138132bc2d85306a11e698b118265c2b17289c2ec4d833a722292200607c5f2f4888c917ecd98506259cfe9ed3ba75ce89bb36e64cd999d1665dcb98971121cc2883f04a04c358234c556c5b86705e18adf9f30b228c28c4b82b0e622cdb0671163787d06b0932fc3eaba62c698bb03d82b0065ec28a722dc588a30fa19c648a712a134128012bc2d801ee1a6e56cf18b32da59c3361acbd8254e4bbaae64c5d826e9c9190e61542898a324588a712a134128012bd7f0478670b611c178250260045da6ea689b97f2da5dcb384f2a645c2d8b705e04c5d8a3036324578730ce5ed6f08c80d5fc698ad967132584a991716e2cc4b89514e1f43384d05e24c8f1620740d98244427217c5785105619c1e9355ec518810fa1e4268934f416e28c1f8133240fcc115e244388291672ea2dc408a30ce1244d8db15e24c3e87902654d3933e07b0960fc0f80b11619c2682903a04cbd0029e94d2222cd0f0314128950ca144189190b643c5d8972f22c44988910e1f450916cd86b0ce15c098c900d4c50624d41582500a23c878b714625c4485b0a204c07a725348c8b10ae3257b3161772ea6545c85b3155b2221a260a6611e27a1b42d8590a20840e8d332e0a40d9b62bc498796049d))
(br 78
(k 9 51 0xbe9b70c2704179772c225c4988d11219c2f85d17f1e45f99732a4cc598b10fa145391a23f4699d537262cbc8c92de4644a80113910619c328610aa324cb99530a2c46086485b3f53522212606c2f839aae1fc99a1d37260c8898140254ce99b7366654b09972b62c428c3985b07e06c699fa2fe224338b31061f43281b4e42243f8730be074bf4dc5745f8b311a2c45189f1061f43c86712e9e82eeb6868ace20c28a7215b32a574398551a29ca053aa70cc8981132224328d3162cf8b721e5e4a689504a464518c914e27c3385da6e09718a29c5189f1061f4338650629c9fa004b791119517a1cc2ca72628b308e73cd999300627c9b8b71767b4ea9c3342614c09792c229c8785513220c33861062354518890ca3244a82529a464588012de0bf2de1c4c53f488a6630e43c688b713e264498271fac595e19234439869045079392649f13d259c9e98327265c588d132a604dc9612220cf91e699820ab992cf95305e0ecfd2e48705c8f64e43898b00215e7e9972a615c5b86f0fa1dc3989900a1670ca579a6444608a310619c1122043385d09e13412a7254ca68a712a1cc0086f34459c0c9aa4888b)
(k 9 38 0x12a36c6a9827b4bc9ad30a43c4c9810ca1841893d01141b9a66a8812fe1f49c9d93061444c81f1b64f4c29712664446886117e06c678b7106045354ff9f73da794ee9812ea54c888d31a21cc2981d16e29c4b8850fa23c28982ae8b114621c05eae8a310262cbb9712c24cc5f8a713e1f40e8cf2f4648ab979082234c28890ee1cc2881f2b64dc4a86d03a0bd03a02c048053245189510a1cc3685f4ccf49812fa59c8b89927a0e44893911e1a42ceae95736665cca96516e18c2983331656c5881503164d89956c5d87f0e60253d402704d39933065f4ba8c917a2dc4886906acf91718a33e9b96134c608bf0b313e1ccbe97933cfd01620bc0980d314348670c214c188d519214410a6eb49fb35a6a4c386530245c678991124f40b914e1f4279222dc4f88705e06c098931732ed3727a61cba96d22233c64aba6442ba25cd305db0e5f84110a1bc268cf0fe1541981902e04caa97f13e794b48a103a654ceab681cda9b32ba45c6987300611e14c0e95d0e612c2381359c09cb314e6283326297700645c6088909a0fc1e83103add8d116628c4f89911e21c418730de19c3085309604c23a6e14539033e9bb3ab48cf00625c5ccbb8d31822dc0089f11e22c3785105e04c01b329b91704e6290f3660c4598176678d36ed670ca19d67d750cf574b79610e63226644f8d30cebd97908b1722c4c29811821b4ae9672c229c8789f10e2644b8830e619c188031660dabd8a311a22432a661b305a2dc338b10c60056f146654c08932fa27c2f9732663044384f06604c0880d19f56cdb9bb05ec585fa6a5c42b65b4058932c24d43986734c9b9f9382664c897f17e2dc538a313e1a4458710de1ac2784d0920653d3f4af)))
(br 89
(k 0 0 0x0)
(br 123
(k 9 48 0x2be5e9992f21cc2299530e5cc3b8553062ec44961236444588ab1061842b82d03a27c428790c6124138cf0421a61bc408458168830fe1542784707a0bc0c8115a45286357cbd96116359c8d99a05eb92af877086ab869aaa6148f860809b1b4c343e644c398330233c5b8ab0c20255f09a5ea720834e44f86712e1c43786b036064008b38bd87314a27d5f38e19c53851813012ab9d532e444c32f22ac3c825d5f4dc9d0d48730222ac588a510a18ccd53447cbc80b11606c438450221f43b8730b21343042583b03204d5714e4645183f01a4dcc294d0f29a8cd302594b59110fe064418b92c236c638ab0e21542082302e04c0885e87330a36c5d8971061542096e05aae9f533a654c989911611473cdf8930ee1d43983d0226b4e29a9346674ca9852c236c4c88b0aa10c208c284107e2e55d34c11a4e94d0f61dc1985b0b21542082502e0456d13e2d25ecb79973222d2b19e53725845284157d3d3065e4b98d10da174aa9a516255c0970322b89305e0dc0391e0c31a62c4418373661742787f19a84c9b02615d0620b40d811012b496313e50a1f42a7ccf8abe6dc258bf18e1ec3181f18105e0440689733e134c28990261364f9e938e6f4a69833522acc38830c223c1f8570750ae1040d8132e4db96517618c259b666cca9611a2554998af14a9b97723e2ae08d2fc398690b20e41981305e044068010608e2508af30e60d5d14a244db9a9322614aa8b1116174268294d4d5)
(k 8 38 0x9a2fc4788b10e1cc3786d0860ec1c837026ce8358d31960ac5d8a510e19c0d81713e2643a80f0163c82302a2f4fc9db3b26b40696119627c338870660bc158173465f8c72be43ce88314e45a4e890f05e32c5188b09a65c3e9c135a5c4638bb16e5d4b119d304bc8b390f1021dc2d82b03282502e045391aced9712da58c6387b54c8c8511712a645c078a506604c0689705e1dc638bb0e60e4089354f48d82150f08634c5589f11628c3982710613e34cb093d22e31c1e80916e28c5584312a0ec0b8070de184528830369b8bf9d93aa724e39a52c20f4529571760dc168151a631c0d98a57c8d8cf0b195723630c5d8a30fe18d7f1061ec1b81b02e044a71651161ec378630760dc1799659ccd))))))
(br 177
(br 102
(br 143
(k 0 0 0x0)
(br 158
(br 118
(k 7 31 0xc7b022042c82f11a22c4284d0326645c8952a4618cb1762e44284b0920a44684d05e1fd693ea75cdb97505a3f459cc78055c49b861b2e08d0a20a5fd584f4b3664caf86705b48f6bc4d8950a20c41682b03a06c0b86d95f26e2f43e86d62c508b781d0321ec5d5915c4b38539e211a2e44887d0121a43284905e0a40b811584a6aa621e1720342e4a115e29cfd2ce6e45e94d1e62cdd10b4983664a693719e3045c86908204c0880116657cd5)
(br 120
(k 9 41 0x2be5744e80b0ae2442081f11e56c7b84d02612c2381d07e6a41482503235e244234b69812ea2bc6388309a12c0c8170260532cc158111827eaba724de9b936e654b384107a07d0d214c2082d05657c8d2ca124419b70aa04c7e82502231c4087309a065532b60a4cf0760de29c0585709a12c2382903605c9b15a14e6dcd99a533e65cc09692ce56c7b9c718e3045d8af0be1041e82902230cb730632c3085782703e0640b81301633cdc9c9366644c68c715a1f4219e6464878cc81ad8b5941c8015ec4dd81452884129f53e67bce89cd32654c658c711620c3482f19e5bc3384503e0cb06a0c40f81b2f60358121e54c6788d0c211414819022b6a2d3b2665029d3574e496919f16e22c3085106a05c4a86308a02c5d81f2ce4dc3384907646c608430222b4348011862f65b55d19ead81dd62d5d59450969452794e489d00232cb691909a1141cabe2c4d50072468191b4cf3b26ecca91b0264643e80d21e31c288ad0c2354658af16e2754d)
(k 9 35 0x2940788309b14a17c2684b05a07c078070812360145488904a6e42d8672a64795d2b4b08cb1a60d4538618a50361fc30565182244b48730a24d98d2d61a4308350660bc0981101a6bc678c714a1ec2683f07a05c078ad004d8b57d149f53e61cc189cd36e66c5299532631c0f9b30c603c5f89d0f60d4cb92a664664319d10d2794dc9b736a6cccb9953222943d83529a36c67825704d53dc2feca8f72362e46a983162604f599f2d64445f8b514e274468790ce14c1b55d19e5bc37629c0688508e08cf734ca68af12250866d5b36a784d998d0fe1b41f865aa67ccf59d139267cbd96f2c25a4888bf17a2d45789d1222343c85309e0ad6354d59c598534588ad14a2240886909a6a83554d2b61cc17af66cccb9f136e694ba97126e31c4388508e2dc5945943986b0ce104068b71690ce044578951121fc3983d0d60d4199bb2f62ec05ab6469c737a6e42598d01fb065946d83b17b2d2594458b909e1040fb1e4dc269aa2ba1acc68730da07cb484908e06d61366644254dd9b134a5b4ad8cb1222143f84704e07c0c8b700e0154d01d8da104b134cf3)))
(k 9 46 0x17130c6a8b489d0f27041caa6764b79651a62dc5a8af14a0bb01e0a44e9a208f30c6a9af0c21741181107f15e1842e85b01a0d41188f2ecf6847b0676c5e8830622ee6395718254c2442486b04a1a41782b11a20c3085d04e04c43abe76805a409cf2ae3546395317a2a43986f14e10c0a8011863042884d06a04c0685d81310e02620dab04a358d59167bc18e0940990229c60b36768b7122214bf3b21362dc5d9db0b60ac0d81301a02c8b9a6157032af96514e2142883b16e5fcdb9611a2324699b6aa9811622b45fcb28bb10a12c1681d1a22d45788f0fa0bc14b1a2442342d4d56b4fb83f17aaaa233662b48886108a1ad60d611722cac09e30f25a4db85d8c303605c578911061fc2283f664b89a730e5cc598a73dc11e1f43c8af0c2154088c48d507e3244287d0f21bc2e81b022798915555d23215336c578913f42ec0d8170222a65cc4eabe5bc798af3c473c1062f5550b71822f44286b05655c8f44e114dd81b15e1fc6a95d2decf9dd1725c4568f135281cd39873025cc8c9111625855b)))
(br 92
(br 156
(k 9 51 0x1870e645c2c85500e36c5889912222c3b8750be1441381923c5b9a27f4db9932e629c0e81b1960b396a6899e47cfa9b5366604bc97502e4f4598af1361f43c86908e0fcf302e8a987f06604c0696127a4dc0d8175a42fd412a4e89a922e12c1481e6a083d02e044a933c7e8990bd2c22640d8590aa114178192740a4510b62b48f91b16624c4887d13d14e5cc0f4bf15a1448d15e1362ae6787505e0b40c8a71226083f8c10aa1141982302602c0285f19430431eb084717633c568a51121ec2a82f0226d906c795711215c2183103a05cb393d0225a4e49bb3524dc8b8c11320643985105a0a40d80509633caf83f80526cf587d05e3f4cb91f16624c578531226380f8790f61942b8170261b65f9860cdad23c8c317660c5297d17a2cc578991262443e85305a05c0298a5dc4b816705e04c8738e6cc5285b0360340393a31c4c81118a2cc3e91b2f41e42b8552a6314218c30a60c4be82d17a2cc4c88904e0147e87d0ea408408b305a054058014f43143d85506e09c0b815022014009b6304cb1d50ea1cc08805060d69755029d139262cc391b132584a98ad14e2044889d0ea16402855234d13b450836cf89d335a65cc293717e2dc448870ca1842882f04e0be0dc0a8870ee1142083303601c009a26dca093d12e22d5b3666bcc095f22e55ca98c318219c5e8b315a1fcd3026cd306657c798b114e1642b8510826d8d13560dc0b8a50da5cc9b99f32e5fc8d98930a5dc4084309b20c8f8c317e2cc578971262444687d0f214cf7)
(k 9 50 0xed11a2142984b55c7e87bad22bcae857416aaea0502a794ec8ad0221dcdd9b33560fcb38bd14a114098db354f736e17ead99516605a8790ca10cc28f91962b45f88b19e1f4b29371b62643b8950820f4029aaae9952fa5d4b891114a204348473cca990f1623f40c705607c0680700a6d8532a418e23c0589b1262242985b0f61cce9855082014a956ce89a92c22548d8b315e2640c8971221944687905e32c18b57c598a103a1444d8270261ec2a8070f20ec1598666c4c87f0c27e8a72a63cc6a9da9e91716714216c1e81b01233c3d88f0fa1e42c85502fd613265b40fb2e60c5d8ad0866e4b59531e625436cc740a7b4be9893b42a4cb43a764b28c91662bc4b8930ee1d4208530960b42dc5e8b30ce2b44b87f08223cd32ee43c2882f0225844d8930fa1ec2c81702a04c418732e22840bac486710cb985f9f232c5a9521e4489ed3ca34c5b8f74527649b8970ee1442582f05a0446a9952ca45c6488500eca91aa2dc3a8690a2094e086d59c9e8773cd0ead26a458899052a091f))
(br 120
(k 9 57 0x58829ccf12e23c3b8750da10c1d82915a1e91662644485304a0640980f2a4d10222dcb29170f626c0c4d30204ed32c699732e2594ab91b0ea1a40f8b31e4e59c73524dc5282da5a8a704a21c0388f0d212c238410526782d43388d1a62944c88f0e61b42a84b0660a4cf0472ccfd3ee6ccbb93719231c5d8b70f21d41d8ad13a1ec4d8971265881bcd116205c5a87d19e7ba825746281b4871a27ace59c734a6544c9850d2574ad8c50960740680b2fe5ecb293718e29c5280706999e1a4628ad14a2744d8971261ec3c8750ca0ecb111b09210c178113dd3902cb9e0fc1982102603c4980331a71cc98f737284cd999f32e604ba95b2a623c328292d4508470820870263dc3687100617c508890ca0840c96a54a113225345d84505a01c5381b41280f23654c098072a4b58bb09623c2882d3b4cf3561e43a83b0379fa5697b26e4645b89d12e1ec614a981f0320440586596f13225c3a86707e02d5d0a10c5029d31da18b6bc3b851132154bd9531ee3b4488750061942f83d086104148071425a456abe2ec2844515b2a63045d8510760a40f8191962b43e8410028c9413542ca7dcfa9e53b2734e491b3726d4d989d04e54ccb995196284c896929a4647684d0522fe32c4c8a10ea1041eb0a2decc9aa7c4dd9a52fa5d4a090f10e11c408a92e24e4368a71fa4d84d8a10e61341982103a06c0b8b335e6ec878cf08259c579192821b4769f134a5f4ba971272204548471fa29cc705384b066044fd166284448234fd2a4a68c7176194b10534ad91926e54c7b8c1112094108012ba5099907e0ec5d9aa1b4b697100a594238191fa5d4a09391521bc2884103e07458a253b218111a4e48c8bb15e07c4c8930520848f08f1b5069eb3b26eccd9531521c42d84b05a06c0b8f70b78de3dcae807096b385b9425681dd6f11e164a734d3d)
(br 109
(k 9 43 0x181062224398470820ac13819016014124439410351b4bf2da53459c9e88906e534a09712a64442a83500eb48388a50ea1cc2c8570aa1341983706205c3d8be548513b4d48d5182764c99652ba0bc8c8d319631c5d8b71622643b85b0362ca1cc3283f0660bc158130766346a99f31246c3c8351a24e45d9730d53b4c08cb18a2c4249692ae0d6a994d57c0c516c368670be1640b89b0f61dc3583b066054a703e02c1823b58b2d246c3d8d10f219c0f8c52aa54cc097909209d3dd3757c5559f3f678ccd96728209cad854801c16801314be8272be9c867056092aa84735e5c4269670cb952a09852362c4328d11a66046a93d3525948c8cb16e5f9f208621d0f22e32431c0c8d30ea134d59a934a634c491b2321cc059a72f61950a21342486b03e05406a8223cd5a2d4526a4d39893025ecb28111a63143a83d0c52f6324cc97302e65c249812ea2642683f32aad97e5745b87708a3121dc2a85108a0ad7f30a16caf81b2a63043e82786737666c9c89518e29c3d85908a07ca0a7a16e07c4782f2ae2f4228c12a63143788743cfd)
(k 9 64 0xd612e1b40985957cb3a7a2bc5d96b2c2604b987b23e44431215c0f8950a20cd392de5f48886d0912a4db83b56c2b4a989311e0fc5d8910e6ab85f8790926555531a2ce2750ba013b65cce89cb3926a4cb96b2f214cd299b0b607cc69612ae554a983f2e22242c85709a0e41b81902a15243c5f96705e01c14a154a922c278569766a42884b05a1421442583705a0940e81300e488cb33c4785f87134a46c2d8bb2ea23c3d8730ae0653919926c4ba8206a2ec4d88f0760b43d897314bd8c70650125392a5049c13665845e86505a57c878a702632c348452fc8d8c709a272054d286917a1941695f14e1341092a304d79a931a614b896f2d6444d10cb0aa0cc088a13245054d05f83b5741825a44c8cf0aa31c198110ee1cc178130f6284dc83503a2fc5d83f06e7b8a508a07c4e88f116af9952ce54cad94d39e6dcd29912f2124bb9892e655caa91f1a232c648c50da6a8b481d0260241427b89d0da0d53d166344d999730255cf99f139e6dccd9912c25f4bb9732b654ca093918a2a44788b10e20439809d0020c49b5ecf71a2204398c515221c459d30265f9992e23245b8a708e5d5370c5a7a2fc3c84907a0d439af6614b78652da584688ad05e2bc4584502601c4e8931121ec2f85909607c0e95d332654bb97313255cd52a62ecb39413e273cc895b3025f4b891f23621c238cb14e3144097513d4e4549f24648b8b1)))))
(br 76
(k 0 0 0x0)
(br 192
(k 9 74 0x6d9852ea224b289f13a0744885955717f0820543697d122b39613565d4b48af0ed16a65cb98b713e1c58927a46d3935e69c888d52ba5c4bc80a2ad9da89d0a9f33da6ccd49a714a65cc999131a5fcbe97313a5848d9171ee15c1a8cf16a2cc4982b21e2455f0cb1aa31c4786d1661645389f13a26c488870f60ac0f9e22ac77815a788bd11e21c3d8770da10c20ace1aa1d4369de814f491107e734c48fd1720f476a0b3ee72ce39b93566a4d299b3225f4b29611962c4548a714a27c1481f5ac9980e233c6581f18e24daf14a2a4268370b13c41b6608f13b45185f0cb1b631c4f877062354354248153e476b3a18e59812cad0d53225d4b588b0a61d49c8f90022c4438a319e0343983506604c5f933674599ee0db1943b43686b06a06c0b8f289cf69a918e34c4b8930be1642a8d5436814f899d32628cb896f2ba2cc5889109a1241dcb52fa45d1f55cf59ad35662cc49852f23bc5b8af1560bd3502ae9a85916e2ac3b80d354af9171da34c088a712e0f41b83515221c678cb16623c36853052788b121e844f49a934e594b08af2b647c8d91117e2f49e8751b6a686242a85102203405ad26ecd49a12f61fcb58c322e2d47989d013a2244183d14a1542985f05202e2311613c4384304e11c01bc25782b17a1bc0e8690b60ec1c82502261cc182114677a253da2d62ac4889b0fe1cc058c364420c248213dc5d8ad0513cc35621c2e85b07a0a41281300a369e29996939e45c6d8d319e19d4d2322d25d445ace5c41da1645889d0d21b45c8bd152ada360cf10e20c3083d03e8d8ef1b62e43e8b51662ac5387f07eb29a73266341673c4658bb0ae30c4180d16e7a4e486117e2f45c96906286d0486b39e304e59c735661c4f84306666ccc90f1360fc0758331236cfc91707f3cc5ec8d8cf1822f4399830a20bcef18b734889aa814d49752e25847e8a71461b55d2ae57c8f99ab69d73a66dcda9b132a2844a819)
(br 87
(br 219
(k 0 0 0x0)
(br 97
(k 9 55 0x15d14a27c2ca7a5d4df99d2f25cc8f849162314368210468b50fa1541f8210f20042c8430661156716717e23c3981f3b4c511a1f42882f03a33c3d93d14622c438651a63044b85f04e23c339ce7b44f865a3e72d3956d039f335e64cc697f22243c158031de2ac7b8c91660bd0b395aa0887196ad8c13323545f8ed40e7ccc998d2fe5dc8f91121e334018f71662ac4f82b1deb486386b0e61b4478711169985747b8cb0da9e8bb0ca6e4d59a934a674548a5052004cc9952fa5e44f81f2ee5cc8f90f1a2324628b10920856b09c9171aa3245289756d350cfa72734e59c52fa5c4b593523e4648b91119a3245e89f09a0946aaca2724f47b8c70da3bc698cd1922cc5582b006b09b332229c0a93b46287b1a61ccbd8c716e3bccaace72ce19af3425c4b796b2323dc6a8cd19229c2682501dc1682303676ae60cd62cbd8c13da77cde95d18e64c648b50fa1e43880b87705a5d43a8bd18e56c878b50e61c437ad639cb8ace02ca72304448b71762a45284518973cbf97159d068b51162fcca811a12c1f84706603403aceb58bb6350f9cd38e6acd281f2e627d9f1673dce597914e5bd3316f0aa324538a51822ec5487d05604535222aa8b7807ac5ace7bcbfa1f4167cce69c734a644b095522e43c738c514e27cb981f356b491f2221d54d5b46bc5289f0560a40e8171769ba2b)
(k 9 52 0x5b8bd22243c638bb15a22c3584f03205c0983c4690622d43584f092054028bd0090b20fc1b8171e4608b7354ea97510213435626c4386504a1cc46a6e2f4539bf31a28c3197304607c5d9f53d6724e29a110e32c1396740223c4598b1e6b48c6ad617a5d416ade13621d0f3b42a4d13da6f4ae91916e2d40fe999ee21432c0795bc4f87f0e604c3597f10e99a2b36a6c4878d11420ad8b0f359d079d700d610c1782b02e02c018f6d589b13e9b9bf232294878232fe3cc478271b109e0a4058071e6884ff9932fe5ccb89191ee3044a8475bce59c317e29cb3af6182344628a702e2143e8bd0f25c44f88110e5d56b3d674c339de664b291b1a633d55005900a00c7b13e11c039de344628ab2e2224378675ec5d8b514e2743e83105e07d55584d48fd16208d4f4789ed3925acae91916e2d45889d0fe0f10b20445c8b716a2c45288b0261fc00a7a6a8d31fa6a4569652221b42dccc8c4bc20050aa05352654b896522232c5289f0fa799cb35a5cc688c918a0840bcae813232314688b716a2944287f0da21d33456834ec9d73a66c4bf8a112a0b55b0354438513b4b08cf17a2dc428b115a19c4686d1ee464698999de3c5692b6444538a513aa691f)))
(br 82
(br 80
(k 0 0 0x0)
(br 219
(k 0 0 0x0)
(br 155
(k 0 0 0x0)
(br 74
(k 0 0 0x0)
(br 216
(k 0 0 0x0)
(br 218
(k 0 0 0x0)
(br 233
(k 0 0 0x0)
(br 235
(k 0 0 0x0)
(br 236
(k 0 0 0x0)
(br 182
(br 166
(k 3 5 0x214cd0fe1c42e967)
(br 97
(k 9 48 0x5e87914e24c4888f11a224408750de17c2c8110c10c68a30f20bc0d81159ccd16a26cb79772e236c0b8f92ca47c3a85305aaa8cf16257cd497d22e2661ec188790d214cf10cd56ce29852223f45c8ad019a3b5068970fa1b4339ef01a4e84f05a0558d6ac1d97f33628c2886d052304568a711612c4b88f0fa1dc3382d5d4179e738e6145c8750ba99a2dc588ab11e22c3e8770ea12c1c8113f5049c90d793e2d8c91261c41341c83705e06c0880d00222c6887102a19cf12f218a07cd526a9991f22e3e45a8549b6a99a708d0ca33c638bd13e25c3a84d3220445a8b389f12e1544888d07a2040babe24d3d0db16a2cc5897d13e24c3691746c3544787b1b63443a8c712e24c0b8a9a1e2cc5389f11aa084b8a711e034589ab34e634c59890be0bc9e8ad18e28c4f85128207528c2c84507e074068a700a1a25f8b3a7a69c628c71760e0aaa28c4b83159c47caf85103a3443982b02a1acca8ad0662fe1442083d06e074029fa834fc9f73e6754e880931a2241caae56ca09b67698526a2dc2744583f06e0cd573a21dcd98153562c4d398d316624ba8b70be0e4178171d1554a093d23631c4486703a26c328aaabe0d6609b665c5e89116614e6898522e24cf915b0e60fc1b82d03e55c068b317e678358a73dc146ad97b2ee5fcbe97526645c5b8ab14e0ac4d90f0f22eca09e22d539)
(k 8 67 0x10e36c5689f0d997700aea96b3d2724e299f31632c5b8650b6134088092e23cd009bd352674bf97317629c3685109e0bc148150c89da2f4b788b54d0ba0f3f67e4fa9bf0b6674ca87f0e6014059774327c4f69eb33e14ccb86d16e3cc598c497b2de2148887300a3242d8b359c53baa885008093520e4fe9ef3062ecbf973182ba8911ee2d46ecb397f2f620c348510720dc19807182214de99f0225c45b9832e63dc5a8a70da1742d84d1e6689e72321da1b4fd1622b46aa6645c0d64789b0068d96534661c0c73b5992aa134179191a23245b8b51623f45687f0da1746dab617a2244888d1021555f0a98bd10a134ed55c7891f)))
(k 0 0 0x0)))))))))))
(br 102
(br 143
(k 0 0 0x0)
(br 182
(br 153
(br 169
(k 9 36 0x2ca9a0c4078731e23f46882b18a2e4468490660a42344785b0a612c2783305609c0b80f0163c97f11210c0898b204b88c90bb9e10fa6a4c696b2c2044278395d44780517a28c12a233d2724e28d131c11e274810ca144b384f07e0f41d8370520840f80b11a0045544a3040a82480d00e5d4278850c603c2881501600c5ac4285706608c0a81317cb89611fa3240d47929a32c3d84b056044aba1b1ac56dcb09f3ce76ce39c32c26bcd69712d62442d83f0420dc0e81302262c3c82a9fa136608150861ec2c8c711e619da4645a8b105b835036054639e22b4b09552324443183b17e2f45c8b511e6a8788810f23143e85108a10aae83f80f18e2ce0446389f10614d0f0661962758f2de72d750ed0fa1e41584f1920f45e8a910214c2a57541e72c3696129a13ac889f3de6a4310a90659191fa1fc258ad18a1cc2197b16227c29829755750f23546886d0722a97106fcc310e1f43184b0660445ba1e5bc019fb13e76cb896718a72c659826acef)
(k 9 51 0x1bd5bcc38c51621bc368650820f4c49dd3b66ecdc86106a5a47b8bdad60bf1121b42483303205c0a81300e2dcd131e5340b97b32260c5a88f0920dc4183d04604c058a92fc6386310e214268190fe1ec2d84b052044f732a5d4b891921e3043e89b1922cc538574ba87b0e61842197b1062040aade3dc638c51861fcb58d6b125c4d999529a2de3dc628f304eb48ba87904a3543055d1830a61041381f0fe1ed690e62d6bd97159cef554888306b399513e1cc0696f29a1f4408c51361e419aaa2eab49e73ba734e59a53565cc8888508a61c17a22cc894d1021340aaaa5d46383281502201c60ace7248888508a61cbd89b4227758f37a30e114689e22e626da309b1021fc3c8516b4b88d53b45cd610c91061a4f79ed3d6794ed9952e65ac588890261fc39851092114128610ed0fe1b55556c31e12cc98d5166aa86f2e62ec4287308a02cd1a1d3da774e59c73822d44186d2ba2b4b8961232444588a70a73c5573525dc7e8b9))
(k 9 55 0x1e42f85b0ae03c0581e21b41e8371de2e4448850a6075a3196d58db0be15c2088c98f3ee64cc68850ae61c698b716a17c588f11aa18d8b43a0853b51742ab49cf3966bcd497122219e11516a193d6734e498930643c638b510632c3c81917a1870c6c59d50f66a4c18c70920d41f4b335e43c658db1066a9e917e21432cef1023f48baba1b601c778a913a26c368631fa17c1e82903a195751690db2f62c4069d563d0da1940a744d497119e0cc088ad0ed16a354678631723ee36c2781d02e32c2984d22e15c7e9e138230c1a8b703628c3f8790e616c05aba70c5e98762cba911079b161a4588a91462043c83d1da7bcf697b352464ba91117a2156f32a17a31c0585b05e06c088cf1a62343f8bb16e2d44187b0f20d45f8ad13a244368491e203d0f42a5355b2ca2ea30cc486d2ca584a68c717e2f44e88346c0f23545f86503a779712220fc1b81b02a61c638ad16a2ac3f8630e617cc59751a62ec40abe32c1af0861041f83301aaf8d2788fd236ae9bd1720ec799f13da6e4cb995322584bd96529a45c588a907a3b56b37629c3c4b89612b62d463c2982f0be3c4638b515a1846a9f12c23f440aba36c888b90c5aea23c329da65ca691716235e26c438b514656d1b17ea9864c5886d0c215426854b1a1da3543083f2ea244d984d16a2245cb12b4a053a26bcb59111e62741880c26a89d0627b9832b645c8885189d3ccba8c4a322d26d90f102015684f11faae8618891021540884d04a2f45d8851b637a56cfcad25d4ea9b36645ad7b32a1c1624cb90f16e0dc5188107a3c46087f0fa044c6a1b42a84d079ed1fa18c7697517a214f49870ce6ccca9a31565ecc18b11521e56f0cb15a28c4283d1021b46d97f17e3bc588a946cb286d8ed196a983cc76a1942a5fd089d530e3c442879022b4a9a5c567))
(k 8 52 0x17eb49da5bc13308e1145e8652ac793326245186f0aa044ed98316200c4f8890d2114c38ba9713d230c5e869166094d8953306114ed18f774d39111722b57b03e0fec583d8c30be0d41281f0262f4029763447045e89f11207c2e81d31a064a997f2e64cc888b900a2ccc88ad35406903e06c0780d00eba8d10a20bcd8aaa3383bd753062c40fac20763bc0f98b3f426cf12cab4a053a273cd68b54dc1daba8d511a214ce99531a5bcb296116a3445b8a30b615c129e66a44e85c4c497f2de3c46882530e768d517a2dc5a8b113a21c18a1e2eaaf99b0ba81d2e2bd9db3ae094dd97f37e7ec449533e627ce98ab1763f4c38ad2e645c408671e229c999a13065acb396522243c658b957431c6196f22e2e4548131fa1ac1e83b0662fc5e8870ce13caa9d936e66ccc9832d659cb295f2324445d8b108ead95734646c7b863)))
(br 153
(k 9 69 0x1462fc2a8132a64645484507202c6081714e6b4d29712d21dc3484b06e0cd5503e0540880715a011567274aba0f41a82cfc9e138e6b4ea9ab4e4d49a532a5ec4f89b2ee5843c8b915a0bba725fab672cd787d2de134b59751394d4c29110d12fe4d43885909e10c1781554cb89da2dc628c70659da2e45b8a70e213c149925340ef0a20dc0aaa65bcbd8c717613c1995b3fa72cae9c33566a4d297d2e66889f29a4d45989b0fa074f11622de2ce5f9e33726ac599fa5e45a8288450262f45c8071662b44989111a03c359621a44e83d0b20b40a98a8650a9fb3b671cd098d30a5c4ae9552223b4088c116e29c4487b0ca0fc1c88705e28ce18588de5cc3385b0ae0dc0e81b2322ce7bced9ad07e5d4b88571da1d4199392c24d47e8b70263044986f08677a1b3766acbb81704587b0ea0c40e85f08a10c1f83d06e0840a8073443383502603d0f32a2ec2c43b9920274c5232444498072f22244386503acd9163bc3c83719208c598730ae05428c5983706608c0e8070f2bd9e73b66ecb394d1722dc5381301e5f9ce033278aa60c45f8b30ae3c96f3125ec8883305e0756726a5ccb094d1a22f45d8b903e27c2189b16a6a8304d5993022aa9a532e134ea8151e25a4b094d2fa464548a71461ec1e82189f0fa1e43a83126a12c1c891182044569611361bc038a73bc9c8c732a614ba9712222e4598b110e1dcf7)
(br 158
(k 9 48 0x7636d5d3e278ced9c134a68c658c717e21ccf9912ca5f4a69412d22ec1981aa1b4588a91461a42d82d03633c4084506a074659e21e25d4408392a63b40d81314645c3d8f917a2dc5d84503a5344e83706a2fce756d0aa133e66ccc998d2ca444878ef15629c15901b5e644bfade0ceb59391ee2cc1aa5a4ad93917a3e4548810ea16c2581b02a32dc14325c4588db30a18225c4988b03e698598c116a2ac488891021f4268450720740dbee88ccb9653262e47b84116907b90f11e0dc1a8b3354698750aeae9e92c22e41640a81336cb295b2722047e82899103a624be9712d6594b08b11120a49c88f2b654c9a8cb17a0d4598150f2244409f21825aca994d26a24c2c8151aa76b16196ba872cf118e1d45e8bf1fa3e45c83d06620469c0589f0da0dcb79de36daf22eaf879cba87b0de1ac2f80718b2cd693e6744d79ad22e1dc0e85a9b90ee6cc879970525d48b8431ce2c4368a914621c1e8810423f476b1209acd86ab325bd0782dc1a80d01601d890e23544989109e12c0a88d2ba73c0e9111822d43e8791e2ad85a8870f61642a90f1ee2cc488ef1562343782b3047b82f17a054638bf1762dc5a88113a1d44b89311e1ec3c8770e6194188291a61b42c83717256c1f868c6536cf991757cd9821d6911a64cd999922e7944887d0ca3dc598f10f23bda70ed16a2342ab369c8658d51b61641081718e0543384b17aa097b0e73761a47b8b31de3b57d0f72321a41f83d1e2204368651f2b59950f722e31c598b102e7551b0db2be134878f705664cbf96b122354a09192223bc598ab5943c46d8bf03a2743d87517aa68b791922e3e4778b71621dc5eaa65c567)
(br 136
(k 0 0 0x0)
(br 166
(k 6 57 0x369160a4098ab0ee03c3d9bb06a324638570fa0543c85919636c5b8530a2b480d1aa3dd16a0f3a26bd6735a0754113a46ce595b39e6fcd497334a644c297f23227cbd96b2ca584af9572aa3143a845)
(br 179
(k 9 48 0x2045f8b90d219c458349b619622c5cafa7cce899355cbaa727acd69a7316624c297716e0bc3142286647e8451825d42db3e854f19d11976fd0da193162dc179ce1b919e234248450425e5393b419cab95f2ea2a4219e25ecbe91756cd09952d63bc5584d0cf54cd78c92de35432c3585303662c3384b13904e0346885b8f102232c778ab21c2a4788fd1aa2d4d306d8650a60f410aa63386590f02e47c468f918e2ac3383d1de0144486d0a6144248931aa2d4793e65d5412ee1a621d5f1823dc59957332644c697f2f6b4843a363123c508a0f3e62dcf79ed3d264cc697f2f63045e87d0f257c8f91b22e43c7b8ef1662ac15aba0bf1661dc0e8730da15c298bb04a0440685133c5f88f0920840682d1de57cae9411160548d8970e61b4238171b30ee1cc1f80d2ae0548d8bb12e505d12ca2ccd118e0ea0940e8130222fa0740b8593b45987b0ee034cb0f236cf683bca30f236c5d8970e2628c59a62dc2f4598ab1262443e8513e48b88784e98a33c3e8351de2ec599ce1465a8599ee9c9af342654b796b2a63546484d554b8919)
(br 154
(k 9 34 0xc98c916a244398b31022ec628bf1ab13e24c4087b0be164248b5042a98f12ea7ecf19a332a6148b8b106d88d1021f42d84902e5dd390ce57cbe97123245c6a8c92a6ad836c8b88d0b21247b8d31762cc5589111eaeaf60bf5556b0ba9992be29cb998d04247c468591a631c5e87b0e25ed531760456f0cdade24caf9772f65acb28d5152244468bf0224e4f19a333e65cbe9711962ec5983343c7b1722240b87d0ee1642684106e054088aa81e87d03a1e45989311e0a5753d279ced3da714e09a93265dcb896523245c4085f07e67500aea1ec058a30a366513a033d279cf19c538264cb89650d20443242984106e0d41882503604c089b6644aa85f0b27397d1222342fc0545489f03a26c3988902e194aa89707a04c5fc1b83303605c088010ce01c0294e56c27c1f83d03605409a3e6d8c7166124122054088053b45699633c6987d4e42aa739712b6464cf91f22e2cc4888d0be19228c4f8970e25f8cf2d61655d1aa18239208a60a1941a824f29c332e5841f873026044069aa5ac678bf3ee644269752320d4598a914e21c519953dc2045189f0ee1c4338490722a41b83302e054088cf0cb88f0d2124229a107e0dc1081d01aba9da0fa6a8c53c557)
(k 9 75 0x6642a99d3c2704638511820cc0b8011525e4399a3012cc9f73b6754e89c5072634b48b91622243a81d2be6d8d30be33c5a8931221990d66d8cf11e1d4398690be04ce741a65c598ccb2232e2245987116228c138b90f61dc2a845022594bfaf617d2d222c2d84704e47c518890e61441c8091626d8cf1722d44885f2ca67c638b313e24d170a33c43e82a45e83f06e04da311a3e43585f0921f4f755c23e22c4387d0ce1942f82903a02d57584ba91b4e4f59af35a6acd39a1316624c296f1de354648b71561341788d8f916236c6a8d113e25c4988d23e1775d56954c18228c4482ec4e87711a1ac2f83718eaf9da884f19d13326ec3e85faee6145a8d312218a738f14e4bd91b3425f46a8c909a45c33c688bd1722a44e83f0720840e8071da3546387b0e61bc3385f0b60f56f05f8b116a33c5489711e1f43685b01ecfaae54d5b06d8fd0be15c2483757c738cf16a2442c8270fa06297ebbab67acb091b21e3bc598ab14eae80bf1360fc119730ea09c2a81155c55cdb08a6ac0995d3125a429835066054698c10ee0bce72ea5045b89f0f22a48f8cb18e2cc5045f55705e7687d31646c5595f1de0bd57c3c8730a20bc5f8b716628c4f87d0ee2ac678553dd3935e5bc2695334235464aaa5acb8919)))))))))))))))))))))
(pb 4
(pb 5
(up (br 122
(br 170
(br 158
(br 152
(k 6 26 0x6594a34c3a8710be1442183905e0640a8cf13a1842a84105a408a50c20b41089f1362444181513a1f43b80d0021d43985108601c0e25f89f1361f43a8570aa14421a365b97f1e66b49a869)
(k 9 49 0x1560cb14624c2d84502231cd137a6e4cb98717e1ac3184700a16e8d89f4367d4e199b1421e43286d09a0c40c81741e9a24dc0788541a804fb9f53b2704e29bd31a5ac3991b14216c4f8792c220c578870ca1842682d0221ec1c81900234cf32eab48b49390e61c4338af25ce395f0478ab0220243586319624c438830ea1842182d3445089f09a2443e8790ce1941c89a87b0f21c4298152be664348671392360c791e6595f2d4ef9af33a4dc9a8931161b42c8033949d82d11ac9987176529d102d593362674428830e61a42f8570860dc0680b006728d11722cc4f82d38a3120e414819204b295f11218c2283301a0140096a2cc468d304a264509f714a7e49a87909a10c2082d02a16e2941e83103205cb93ea27c348b380ba13c1981d01a538699c65ab5e65c2b86988709e0a411b7a4d44f8413955715e0b9b2657cd19c53766743385f0aa054048b332a58c1b93522e10c348bf1760844f8b91061cc2b82d01600cde996b59df35a61c6681562bc298512dcb91ae12c0e8cd584368ab9b933a0442896101232c5d8b30c61b41d83111608f04a32c5d8a10822e43786d0960ac05ac66b4598670c61641db1e7dcf29c93226345789f31221c3481ca52b5e5845c88d1a631c4f8870e61a420829076af8c7ad615cdea253ea9c8408cd18e294488690ce17c2082d02a1b417cd11762bc5588d28c1b41b83305e03c0680b00e00420cb987f0962e678cd284532a224c893b00a0bc138251061fc2d8036bc0880f41c88d05202c2b90203c11cd13ee654419ae2ec26820c1e9021541980305e03cd32d4668af38a6649a8690ce10c204cc9953225ec9d8cb18e2ec328af146214388690b2a09e6678b185306e0bc15823394aba050fe2fcea88732a08468a013ea744239c533a5a4cc9351361a4338610be10c1681501e3c4cb35e24c4f9eb11a1bc2d51b27634c668750921055b))
(br 102
(k 7 47 0xe94e3240880d55c638cb17e2ec2684b13624c3f85d0ae0949d8af13e5b9872d25e4bf8c51574dcf98790d611c0c9331c618c2043c8630aa12c238a905e0b4008754c42dca333665c5086d0ca05085d5046996918a2744986d18928231c338430820d40a80d13a24c3e8750d20cc54a6e6b93b146077224d12f65e435d333ccaf95b08d17233c2d8bf036172c49733c232cd51311ca38c518d51a231c5c8bf15e57d1b)
(k 9 46 0xd51a22b6224398994e4999313a2694cc847c6d16a2ac998bb1722dc3b8af14e2340c8f326e154354558a50d62a48d88d85d0960e53b3ca704a98190d24dc658930ee0dce31330e2505752625f41aa102044d119ec68a744a865089cd38a56cf89410b24c44f8710ba3141e267afa85c508851f4a3036ada1f45593b26e4cc309311e62ec5289f1322624dc9986918a264448550323cc6aaea214b48f26141aa578b714222c4f8871061948f85514e4e9631ae1d42242584307a05c048051e61a4288450760940680b1a222c428770ea1cc2b84b0860f41c82d03e014b71a608c44845076094068074dc788c503203d234599aa19e4dc5087504a3595f0a346cc4985137274b996b22e32c1e20fc1682b02a03401afa2e449889132214af8770920940c89d0ea1741b9850da1a402a825b43cc4e88910a1d4348610a210c1d8154c411e1fca30aa2349889903a3945088b0860ec0996f2825f5332c635c32c8f8a31e2284498910ea09c0c91b1ad274b68f2b384689b9e923e58ca08c51562844d88f17622c428652be1e42496b0d22c605eadada884b98592ea79499a7261406b644fb9cd3666ac5795f07a23c2188b10a0649996f22e1c4119670b278c4b96b354ea9411722a4538a113e2049d0d10ee1642884b02a0240389d0d312208cb986f0c633c6482500a6a9e514e1e4069390b658c3486509a14e28c8f95f0964dc8b8af15226c4c84907a2758d2f25d422ac25f416e27c418650b21242393a5041582300a33ccb26213b27420c1f823026469cf36e5e4ba9732de47c4f8d719631c578432d656c4093122e5b464a36044bf)))
(br 160
(br 114
(k 9 46 0x342be93d2f60843f88537a7dcca9c113a5c4ee9db3966bc9d8292661f45a93915a4bc4d8791c61bc3682d02eab8b115e24c23c5786903a17c2984325e2b44f8851061d4398670c21642b83705a0a4068032944ec7183b23e2bc5389b12a234428790ee1bc2982fa3c40b8d713629c69847082054cb4f4d69712762bc978b1042c986d0c64ba1b26e2ec1f85a8931161bc2a85109208c088d30da095852a61940c2be80a29780b221c0a80d00abab5e0a2064f155cb58671a62ecd0afa744dc9932a62642b59509a614af8cd40a0a2264c29732e22ec398610b2154238295956739661c3193934a2bc5589f0cb16610e4ca1940a714ca99130e57c9c86d31e614bd80d2d654c718d7176144428790e21bc2983905a06424412d2f40a5bcaf95310a1b41696b2b5610342ba8d70c61342482f32cb543a86c2f88500e2ec2d4b7116104148b140a7a4db9ad3524ec48855042594168d319a1bc2c829c2b8550a60bc0b96a16e419c53361b5029f93ee5ac358450622ccf09cb19a2142f8348850fa05c3c8cd0de1b43586708a0c4129e270c4f8650c60b404a27c0382901629cbd10a194318530a20242483d07208c0c80d00a0845a99634d5730e2bc2ea6584113e0346b82d1a6334588850de1b42c85506e0a55f0913d2784e293b0526f4d38af0e618cd69912f61b40696b1c62ec428790e21bc298510720b40cac29e99e15f13624c318592f53f)
(br 113
(k 8 48 0xd7aea84d039ff3d67a4f39e13be764e69c3276234c582d3826ccd485526e3c41d88714226c3c89512220c3a85d06e1922e41f82902628c4d8890d219c2e81b15a03100a00c7f58416714602c038055c42d42b4288570720c44380b3161345186705608c02ace0ec0bed7ae67e459889204a98d355cef9cd3866143781733cb73062fc3b93f3966e4af93115e1942380788e267afa144248470660840c805204cc84111221c3c8770d21842f8b90ba0dc168ad19a1572d226c1487f0d2264418490ee1842f8370323e87900a224178250a32a62ac178831a63344d8292b4b68989990f21a42082d01a0053d5d4e6811418acec293f15e19234c638310ba2dc4882f11e1a41e9855842c99622c3c4348670ca1642883104206539)
(br 107
(k 8 45 0x15734c8b8bf16226c4989d1421cc0b8668890b61644f88f0e614c1f9650522c614c288af07e0e40b81119a9e87116275c68c5d83f07605d6b30e45c5fad286ce786684107661cb691711e1c43481717e2cc2b8af33cdc985081016703d3d204b533c298b738a27c3a86713a6bcd1995322614b896f22e54c998af0ee1c416817a1f43885105607ccf59cb119a27a204229852e654c238990e614c1682502a01cb78790ee1c41e8af34c2c8c932c59c2de33c658c70d61a43285b0a61441e82906209c12ac22844584d0720dc1a89d126174cd04696a3341b8c7132254498750522ccb139a1dc4f8bea6e09527c6b4538690be10c20839052004cf15e2753d3cc00ab09572a632c5085305258c3b8650ba15c2083d072095392ea624c89992ca54c4887708608403ac63344d8750d2164198f30c20e4698a10e22344586f0ca154cf99d32a61cc298326e4cc8f8bf1662545789f12612d31)
(k 9 52 0x168a300206f12e05cb714a1ac3184500e0f44587d08e0b46bd2f59d089955f5049f73e2774e89cd3726acd289f0f21944c86686509a014288710810e21640a8b30de14c2884107a0e4028b483d11221c3f87b0b22cc378650761c41cb329e9ab30e5bc3caea784368b480d11a5cc4485302a5c463805156144149ad0e21b46496f27645c528570aa2cc4f88b0f61e437aca2bc2ea5943c9890e21845785f0b20046483332d5f30a54c9f80b559d6b2f442833002224418af0f61e4388510720dc1080d5b4de82d42183d0720b41280700aba8c497511a19d2f2ca7dc289d53a2714e19bd37667cce99732a6149f8c71662bc5189f10e1fc3783b4c43345189710a1c43782b04a8f9391570a71321e44a9650ea2bc4f9852ea1741d93b15621caf87b0e61c4169710da0f4abac21dc2286142881b2d60e4088090f6b48cd14e5c4b79390e23243b8b51321a44083d05a01c21c0a8af2cccb2a624c2dc798690f254c438730e21ac338630b60f4138070b519231c4c8730b61a43386b0c211c0880f19a1b46143981700a5980d17d04e07c5089707a2444687108e0a4ad176679ff08a10216c1c84507a0b40399660c3b859ade57c4982517eb381325b96f0e61e43886b0c611c1e82d01ab096e29c0695338a644f49e73c277ce79cb386704df9b335266ccb8852de09c488b50ea1c41a97d2be31c5086b0c61141682903e05c569bd13e5c423aae1b427a3e0a758c678b315e2844f89311a22c4386f0da154218954c4d3063c31c2d80307e0c41191eab9871e676ce59b730a2ac358455a4a99ff3ba744e79c938e70cdc9ab352694c887315e5bc3184707a2b4af93913220498a6e4cc4e89b))))
(br 169
(k 8 53 0x5389f1ca2a45089912621c3ea7e38cab9671ae31c568ab13a0cf1121fc3a8650c2164138093c43887d0f29888f10257c32d0ca1742283cf99e93c26acd39872de26c3a8650ba154e69cb35e5ecbc95b22e294718c511220c3e87904eb99c12664e42b69caea13655c9d9331ca2ec1d8b715629c4e88f1e69a82be23cc7294008893ee6e4c99770ae38c428710860fcb75a4c38790ca3cce79ab1522649c9d11ca7741dc1d81f03a04c0895a204d483dae20621e56139271c19a324299671ca38c3881f0f20ec5488716a0cc588851021442484506abaab6044aea6a8ad3926a4d09990a62d42b86b83103e0453932a38c28b0a7d4f49e73c277ce19c136665c9f93b2622844e89111a1d537)
(br 171
(br 155
(k 7 45 0x1aa3945a8a11122dc5388f0ae5bc1181060cc3c8175f43881f0025d4479ae7dc998970ee10c0da6b97511e1f43b84b02e639fb3ae21c7899717215c2282d83f0461a48f1065cc018a71a21dc3986709606c0a80709547c1896e86cfb9c336e0dc628790da1ac3286308e1140b80534c3cca30c591e6a8e32de57cadad266c9c935)
(k 9 73 0x21c3184708a0640680304081933c4f86307e669cd39669cc983d0b3afab2a2740a7e4fb9f13de74c6a8d11322243686b05205883f05603c0296eb393915a11c539e2744bf89b18e1f4af8cca3e6fcc096b13a214b69752e645c6b8cb04f8810f21b4338650ba0f41d80f0f647832e5e8d10de2d4168b911631c4286d0b60fc3d8710be06c4386b04605c29c4584d0462cc368670ca18c238450620b40b80700a00d673ee38c3c8f35a4e88a91320f4d309f0f218c3786d0ce1947f42a71cbd9390e60540f61a41182f05604c2884b07202ce331e33424afa31c2f82117a0b4128a11120143785707617d42ab3a273f220c1b80334d0b9f11e65b9913ee744e59c5386214cd99732a5ac688a313e2643e8790d61943183102e1b42293902881d59c1ac2985103202c2585e819016b381325cfc9bb36e5ec65c833ee2cc3d879086659bd1ae6789d0ee5fc07329c1c8b300e2344285132a31c4b86f19a2243e8690860ccb58cf9967dce18d10ce1943199e1e4799a73224e43697b42e77cc191b1ae2a44e89b12a1d430847056b981ec1d82b02e04405b1e08f1320a4438852d4ba9612762e42785f01634c688c733c668a913a254468770de0fd5f22e08532ca506597b08e10cd79832da58c5088d0ea1c4378610b20fc1d8195f469a053f27c4f39d137a5844a88910a4ecb59171ae2e45289d116ada7a00d16cc1e83705e084f12d4cb3be74cc498327631c798cd1522743689b12a1dc3a8610b210d3d3f278cde98f2f25c4b796d18a2b4b091b22e3545c86f08e2cc4f88b4bc99818f07e0846997a2e4f19c532e5b46b8650626789507a9e9f93e266cca9771161e4228f310a5c4b786d27245c3886f1aa3145284298d3022845b8a914e23c438810ee1d43885328c33c4284707e0c4148092b6254b137a4cc56a6a08b0f22a431851142194168295f4ad819a69afab097522e35cb995f25e47cc9))
(br 153
(k 0 0 0x0)
(br 173
(br 157
(k 5 27 0x5fc2fd651ca38c188d113a2244287d0f21c4348670aa1442484508207cf14e45a8b11522843a843)
(br 155
(k 5 26 0x2646a9df32a184c88e313e2b4508850f21dc3a8710a61442183d03e0ce3542b94a79cd893f12210539)
(br 156
(k 8 59 0x1ae10c1489313e254449d117221c3483d2f4bf9bd3165842985100abaa1b37658cfc8493ea7a4599e13866c49f89d122234c096541279cef9953226145096d15a3443c8750e218420867cbd0de1b40e80d1322343e87b0aa1442283b03e4f4d19832362b4498790ea10c729c512a35cf29811525845c8875ac264658ad2ea584728850e21942981f0cb2d4fc9952c638c6888b0f2144d30ee0792fc658990ea15c2a85107a08c0f83060656d2ea2242881f03a2cce788b362684bf87b0ae1d42aad6789e92c638c3e8452f66a82ea408790a21041e80d0029e85f93d5acf09cf2f258ce6ae618733a84d029e14027e4f39df38619cc896314226c5a88d10a1e43b8513c4728870ea1942c84527a354a501eb0624c3a84b04638c658551722b43d86705785509e1242183d0760c41782303a0640880d3c5913b2684b18711ca5e46b8a90fa11535)
(k 9 66 0x5fabebaa0938a5e46689b0b20b40596a7ccef9c937a6ecb999d32e654b18d118a2cc5189f0ea19c3085f0820dc2f462c598510221ecb98d11122140286507a0dc0087119f2e61ed6b2f2314308590f26789eafe74cc489b0ee789e135e614b882d62344483d10a1ec3886f0ca1641d9e217c2b85508e35d3d46cb091f01e4931c66c46786706e0455f40a7e4f49e53b2744e79c937666ccb9952fe58c4a91f1962cc4c86307a07c52824d1b11664c1280b136604448231965fc398550f27a4f29d93aa73ce699b32e1ec329832c62c41e8a5132234f137e1f43a85707e6a96f00a59f2fc658791522842b89f1690b60fc0c81117a2d43985513e2644187b0f215c248510468d99211b4f42ce0b41482501a0e41981b00a5e93f2362cc578710c214c0f9969e9eb3ce784e999732a64cc883d10a1442498930e60cbf9792c645c638a913624c4688b1121dc3a86f0da1942183b14a2843c9e25bc8f8c513a2553105a8490560544891b2c27acc398312a2343685915f02e004419326ec599af19e0ec5797a7e4de99532238c688931162143c8770e21bc2985107a07cd30cf0fe5843b8730ce0fc3c8a313e22c438750d61a4ad05789f0c20ec11895126234418310fa1dc3a84b0861ac3185709e9f8971029a977))))
(k 9 65 0x1561733c41690ca1e43a8350e6184198150260b56b0a20acf13125ec8b8bb15226c4c85707e5958b18e658b91c684c685af2c29e8d30d48530fe07c4b8770465a9ae1029d985306604bb9712de314568951262343786d1923548d9791420f59aab5a1939e6bcd689912a124098c90ce1fcd18852d2044ea99b27a2a4508434fc4fd2f37e5dcbf41e7fcc998f3125fcbe97b2ea5cc1f9171ca1ec398570aa07c0b8d30fa1d46388900cf11cb53c4b293f0721e43382d0062a4428770c22945c87b0be1752d4e53561053d3d2784d6991042614c09792e23342c91b2ee3145689d2c23542ca9fa5e5fc1f852a2e2ca649ff1a61d4639af32c0e99265f86b0c61a43385b0ae1542183f0660ac0f81902e02d3f4ec2d4d759c03c8510820f41280b01201c02ae6ba99e7a4f089f1125950d9ef37e68cc197f18e2a44d8951261dc3a8650e3294e098107e3545089d04bb165cc2f999306604bf97517234c4187312621c718c71561dc3a8575b4bc97727646c628ad4e55f36647c7989ea6e7249a931)))))))
(br 114
(br 158
(br 141
(br 159
(k 2 2 0x8aac96b)
(br 120
(k 8 41 0x554048bd2822d44a8931161c4d799d2725cc3e8ab15a21c418731411122144187b0c62542782513ec299733e3444085d2b60f413238c4b85f03a1bc3c86509e0acac8ab19a5385727634c5887f0d21142183304a0444ec0cd7319a2f455857056674b311212c2cc2283111212c248013446189f19717aadac61b4e89c534a11c3e865366614c08852ca1fc338630ae14c1999f009daf2b605c049c6ab9bd37617c6895933a34c618b332e224b592f17a2ac4f887076478ab9413164e4449554362ccde8c313e03325d5b32ccf)
(k 9 63 0x63c668631862f44f8672c215c2599eab9935f4ef9db37a60c5d8b912a24c3b8d084505a384668bb1622b44a8750e218452a1b35a67ccd89327645c3286307e0940410d215c2783f05609403afa05ab5e718a70a22cc3d8670c614c0d9730ae65c42aea21d5713e6a4d29a332661c618bb0e611c099069a50c66842a9993221440c81500c4e303e82338cb56bd10a1d40e18c2b853036ba8852c27ecf19df1c230c5d8130c31762ea5a9ae21c03ac612e094bd8c313e1ec3986d09208c5981300e015651610760cc158171660941181300e0153b2d60816855d19a17c168c98850e615c2784b04a4ec1f83334ccf306174c2a824e405691e67afa2cc588990ea184218332b267cc196727232c5c8951262244287709e13414ab65fc6881e43584b02213213b0ca18c2682105e05c08baa04c3e87b0f21542896b07a2ea1bc318550a65ce0d1325642ed6517422c3f80f0b611c2281301a6bc5d8910f61940284a764448d18170a50620bc0b81d01a00c3d89109a2cc238131322243c87d096d78d617d35a694618890fa0bc108bb0cad793b19615c298470cc65cab86f04e11c3683321cb519a679db35659c278b913a26c4a8770c307e0bc109975fc0ea8bab193b1760845b85108ed78910aa0a4cf0ae264b291719612cf09bd0c614ccb9573e2694ac8892d4cc84310e7d4ed9ab33a59cb086708230c3c8b91662744d89510a1dc2f84f25cae8690c205468c3d8730de1942183b06e02c038624068092d45b84f0520840ab5e784428bb0ce11c9d84130a5ac2f8d33b66ccd595d05a3345c89d1362543b8610baa0893092aa8cf8cd162294b189b11219c3195520c0a76bd73029d7333c2b81111e21c3d86109211421833554d499f33a624c19810ce4ec419171762c44f89512634cab)))
(br 151
(k 8 43 0x2b2025cb559d1757d12a0940e804ff9e33c276ce69bd3766dcd79a713e65cc197f12a19cb08d119a2444087d092114168230224fcab93b11616a0045f4b285755cde9ad3ba734c88af0ca18c12eab8650be05a594428650620ed730ce704e59c533e644594018010be15c2483b1e20142383717a0b410b1670c205610c661457a826949f89f1121742941081b10a04c2e8b398b1860bce889f264fa9bf3a6744e69b736a67ccb8630920ac1189f38262461aae294fc88538a10410b4272d0c9bd3522b49f8a707e0caac9e32c245c0dc59cdc8873322143182b0422bda13ce7642f82d0522ea5946187b052084088093c4594e29c30626fcdc98d34e6941482315a0ac0299b2be774488870c61242382d74d099cb13e6a45e8653822cec2a8238462cb095922e30c3d9bd07e04c058afb3a13c0a9566599e3425947084919a2b44585a99e6145d8b115e0b4b3)
(br 156
(k 9 51 0x18633c5e841102124be9652c203c5393f22e38c708931061d42683105e0a4058d115b27e38c248cf12621c3886f05a4788501260e418b3e2f43986539cd7166294aa9171c632c53873830c2283b02aaaac6558fe5ac001d8b27c7f1c624c388150b21341e83b06639c2885d1a21bc9b86530a2744a95967c5b8b314e554f10658a7016678b32ad12a093fe66ccb9e33a271cdd9b535668cce9891260645781113e0fcb585509a12c2482f05a07400823554ae91717a2ec568750ce1569b95b0ca16e73af634c5645f4558a94dc9f9653fa6a4c59890e2044b591719629c568930b315a1344987134c789cd1932ea39c7089d1a227c5c8ad0ee1bcbf887013c7b33c378116bc6989b12a24c3283f0d791e35c5689d0c614c0d815316ad93f57c30c4b8871061941f8111ce0b2ae63c4698710b22945584b016b185f48f132734e088306e694ba8570fe13c0c81738d089f73c26ecc48c317621c598af07601ccf38645c4f8930920e2af93744a2b261cba97326e0e4f88b915225c388113162944eab630a1242283300e1344487d0cf09a084538491660ac1396b1a6c99ff22e5d4ea9cd022194619d117665aaa5a8bf98f10624c718554b519627c5988503610c168131621bc208690ce17c188bd078b5eb99a144a38435d5f15a7d4c083262fafa0876bd7313e2242b83117a6996117339ccf0d10ee1a4618bd1e25547189510e20d372ba6f4328b5ab609318626c4c89738e22c4486f0a20bc12917554c88753ea69cd09832b23845e8b102a4dcc08873322b44a8850d219c3085f0860c41681329557)
(br 101
(br 120
(k 9 50 0x62d8f030c3a86308200c7f0920b40387b09a1c42884f07a0dc1981516aba8d31a22742f8830f21cc2a83504255c15ab63261742a8313b6714dd9b93662140a8b30ca144c093516e2243986b1060dcad81e5a135269cd29910a2194349652c62ac4f8630820bc1681500a18b10a5acbd39a1e42886526a0155b0d0ac659431837066a09b317d0ba1cc3485101600cf884f06e0555538abaa1b2b21932043583b05a0ac0a81300230c329b534e0bccf95b26a06c5b8b3092034538830f600c4b86709e0dcb981a45d0438ba2143d82d05608c108136850e9a716620c17a053d6714da94109e124afbfa0a4316af89710cfa9b935264c478232be5040580304a0dc3d82f086044a931e20c318ceb427d4e89bb3720b44f88735230c598490560545385f0ca265129b50f20a4289220c58430620ac098090be2eafa21c3d8490320ec1781500a5cd1595f3d61950894131a74414821302594fc848bea29cbd2b2ab85383d062024028010348ab0be004448630a61342083d0720c41782d2a45d344505bd33c504aa8e31a229c1181913a2cc568890aa14c2883d00a594e28872fa6d4c09593aa72ccf99905634c4d8ab0eec281ac891732cd7f0b70ca10c1e8313029f9ad)
(k 9 67 0x1412aa19c2fe2240187b0ea18c2282f15e09c0482523c2a89906e62c0d813392c7a1b17a2e4b53ee7d4f09c53861dcdf9bb36e21c1c81d10667cac8ad0f214c0a89f02d61151723c3e82f10e67c54853066054b54127a4bd9632b226c3c89f57c5d94a894ff9a92c2104ae8210ab96e2b43885108e114188e130a5ecb59351a230c5d8890f601452887056094418770ce1cc2a83b00e5fcb335a124118538910aa12c1482704a084088c99351062cc3d973006aba2535a2ec5784703592e1445288304e0940780537e65c5d83d2f6594ae8870e60ac1180b00e0fe45c708c314e2942883d06664c148191cf076614b559cd48bab1286cf09c5386704dd89f0ce18c2481596505e0840c81701600c478c78288a513e21c0cb427f41e92e342e5a1b1c212ede8b30ad05223c11906ab8af0af10600cef97330a0f56b504ac8c68448991a130a72cd39a533e644c796315e2a4448630a2134178031ae0f41c8010baba96a714b28e10423443395710a584d695d2b227d5f0be6799d3023341680dc5e8bb06a07c5a85315a20c3b87301a13c3583b02e05403966698059aae6789d1361dd03aaa5a97f2e6804239df38a6a4d39a3342674ae8491c22b44f8750c217c1680f33e664c09592c21045e84303b85d00635caaaea87d04a054027a4f39e13be344e29c334e704ce999316584ac8e113e274488610be1542184105a0840780b57c668850d219d5b0645850ee1cc24845076aa81fc3b8730ae02c2484507e0ec118115555f06e684b09e12b271469a1b3d26f4dd98126a3345989d3825593f))
(k 9 51 0x3346995d1ae2e43e8e712603c574bd9590e2344b38150021bc61ac258c8b89743621c4185d07e00a96a3c41f54129cfb8873be214e99c935a69cd29a31a263cc39652ba5640b8ab12e1fc3486709a12c218270e6094088214a902a02c2c25ecdf9b936e6a42495d1662944287b02601427b426f42583f0760ac2fa1440184f0760ac1481500e2c4f1037056014019893a66fcde9b335267c2a85103205458899302084b509258459829c4185109210c088ba0fc1582902a04c0188516269b5e565570c5aae1a4788b10561cc2583b01a0961240280101f85f14e0940382b0460340480509e12c2484102aabac6724d185aaf66ecd499d1622cc1d810c688b316221434aae0143fae61cdaf02e64cfb9cb30e2ad753be694379c62aa0cd31614c08aaa4ec3c8690ce06cb19a133e604589590322f43e8570926f41e2bdafaab9f72ba17d2d41cd89346a08058054b510a1cc168d336e68daf3ee78cd499f31657414aa08f11621ec3484f0960fc1db7a64c378171660a5634a75d5670158993e674cd399f6bcd09812b2344298490362f4589ae678af06b8772cc3e87307e0f40bad60bd0ee1741e825504478990e20e40a8c31120a4ad8b10de12c0d8132ce70c689a677cc197f19a2f45c88513e2744d89512622c3b86108e4dc1325a87708e5fc6880b12a2142f8bd13a26c3f8930fa22cb30d20b30a60f40d81501e6798d30658caf9411722dc4e89b12a19c3197f22e738f10d316a2142684b04e10c0c817326874fb9db34e664c18f11ce2e44e89b1261fcaf88b0ee18c3485f08e56c4a88725c33cadb7a575570a098f19a2e43b86f0d218d575ac29ca515e6acad1764fcc2831)))))
(br 154
(k 8 51 0x2bafe84908a0a40c81501e02402aa617c2c83b05a1f43b8610a20d403ab6814f09df3a26942a9b536668ccd9652c62745793b22e30c4989111a15c1c83c8910ca044008b12ba694cc97b2ca58ca98d319e25c498870e612c15ab208f09e0fc1c833062094079ce09f0de1941c90e9b9e736678cc597b22e3144987501a35c136244c19632fe5ecbb93b22e30c4e8990fe1dc389371e235c5a8a510a144279bd56c53807366564548750de589652a6ab96b00fa57afe358793ca78ce09712a61940889712639d552f24cc56ce69c536a6c4d79a934e62cc49810ea5f4059ad27e4cc5c8ad1562a45387107a2f4cb08f13a1d4278391322343e8670c217c2c85705a564ab8cb0e630c1484eaaa4ccc598314a2b65ac8b8e316e1d4389330de1a4228113c4da9b13025f539)
(br 170
(k 9 71 0x194204cb08e0ac871f516a1b4327ec339873aa2bce89c71c22acd999931e62cc49170e60fcc297b09235c498d31860540680b00a07d0da2340cafab3a233e272cd28e710a5743265b8b08d11762bc558770921a408855cd8b1e6a8b5254cc97d0e61153705b2be24c4888910a11c468c992a1943183f06e63d332b6087172274498771e230cb726638422a760a401832c348191f43c44584307601c3986f0be1642b8510820a47d0ba584698c31021ec1599e854ff9f33b65fc628b90ee1241b82326e7c4f78453ca74c4984732657c2693330a1b4e89870322c26a8992b646d6712a7e4fb9cb2a62142a88914115627c4d8912b620431aba694bc8f219e00c26a727a4e1836807b3545b86d2e63c4478253aa2ec4b893274ba8872cc8d8830b657c7185d07e0c408b5a7dca98691021941b8e1aee894ff9170aa5946786b49d12e24c4385f2e622c428730ba1641c85506e0bc0980118a0c40c4678af2e68444588526e26c4c89712a24ca717d664fa86903842083f07a0c41181702ac98695f5333a26f4a98d30ca0453942a5acad85acb083d06e03533272894ff9651a6044ad8e312e46c6783f2fece97911b0bfa6e614ba96b1ae1cc379aa4ccff9990e333d12917196c6ab20e31121ec17819294628950ca18c1082c835066064088691a25747195913e65cc395f2a6204238c322e18c5c8af126194449a62745ecd51c22ec504718af13e274498812ac6b8092599aa214178111c666caf9531721942e8892b620c4083707e9b85787b0ca18c2e84d0760fc198170229981752944f88102e9987d0ca0dc1182100e00cab446744db99b2c65748f9171c635c5d8b90c61541f8d332ccd)
(k 9 44 0x16a1e4388350d6ada7e5bcb58bb1966645388f2f655c30aac95b06a32c5e88905bafaab8e11721f42295f22eb3853aa61e29798f2ea35c56c34a722fa7fc489ad35667cca9872de5ac5d8730ba1641b833d2f025e4b97a6785507a0dc1681501a01d6734a5bcb589b12a1dc2883905608c0dcc287f0e2599952f61241280519a0ba55ac22fa5293f2c639d4112f14e1e43886f0d212f2be094fa8e31861c40a86f07e59cdc9b70c635c2899e66ccc9872c60f4c29831e239c5a85d14a26c34a82624bc8d52a6b98b091b0fe4fc5855700fe0f41c8370560940b8055856727e2ed412f65cc5796b1ae2d45286905a034b733a624c097f2f2354688c511256cbb9630a0aea34c688bb0f20a4058034e4a9a3e1671220857d55c708bb0e21445885909e11433c5892e694c396513a26c068951261dc3a85d05847f67d853d65bcb18af0e6245411615dcbd8491566746a8d11122ee57c3182300a2acbd8032f25ac249631965649d91b1a22bc3982d0529c89dab65fc56ce70e727624c718c511e0b4b3a7e04f82767c7f141436864f488939a70ce099d1a2694cb97115e1d45589b2b25997f2be334408631612ea5bcb38c517a2bc1a8252fa1dc168192f601c9daee2faad8ac89f11e1dc358630329fa6eae933))))
(br 121
(br 142
(k 9 63 0xe118e04c309832d65648d87919a2e4148a514627cc98c312e1cc338650c61742d84907e182b49733c2774e89c937a6a4cd87d0d25545c8a102e26c4186739c6786508a334b591b18e30c5387908607c0999335c438cb1622644888502043d8790e618c2d8030b20ac1181f01e01cd75a46783d0760d41982102e054009a67d43baae614304c298323628c3389d12a1b44687b0f20cf55d731ce24c458af3c419eaba829e96f01a21e4708630b62e4368a71221ec2283f06e05c5680163cb99590ae0b4678c313621c418770e61953d146265572e2b09ad30e2ac13a1fc2b8074f47097f0f61dc2c82d44587f0d21842684300e294cf42e7dcfa9ab2c21e47085b15619c4e8951021dc3a83b0565fd73136624c39832e25bcae9171ce2a46689358c2d45689d1362644884b11e2043e8650f61dc3684554cbc8d518a0b49126b9df3a66d4d597b0223445388d15554c3e8c1126504d498118a2ec588ad1462443da661e234452a193ba6a4ce98d11a0b4019990ce2c42f87930a2ec5687b0d21342184105a99e19a6b8bb08225c2e8995041e267aa65ac8d8d52fe1dc1ae37a6624c3122644289d0fa1e43285b11a3c43b8690c200c224208034ccfa96b2a65b4f59712de5743384d5545682d1530b6a098123cbc96118ab397700d67899e0e10822f6ab87b0f2b3a073ee65cc0899162d78974365844a8c51721dc578532cce59a51266146a8c10b7132244428511021e422843052738aa93670cd399f3265746989f0b69d818c5089d0ea1bc3685f08a45c578811562a45289f12a2343c89b1261fc3d9e239d3f)
(br 154
(k 8 51 0xc1b4231aa9aea4ecf09a534661c9f8a1122574aa9df4dc3881457535cbd96b2c64e49991719e32c57808a4da6e27c4182d1021cc2383f14e28418e5ac4886706a0acab9aa26eb99ff3ba6dcca9632a60fc608c927e1449c93310e1cc3180d19645c5b8a714227c498831021942982d53711e2043b8610b616420835052084008c501a6b93a5e46855d0ea34c67ab219e28d6d17d0c60f4048c116e1940785d0b60a4138910acb261061141d80f00aab8b7046044ba99639cf13c66ecde86f056679ab27e2e44f89d1362543a937336624c193b22e2ac4dcd29650966b4f082b14e614b59171962bc4888335c698a31262b4e28bb14a1e43b8690ce5753d0b30b6074628cb14a274448871021fc2c82903e5d531)
(br 158
(br 86
(k 6 28 0x6bca09170be3845b8411a62bc348ab14627c4d8930f21dc308370a09370f22dc5889b0c217c2e84d08204c4a8770d210c16aaec985b2624fc5296135a6144c88f)
(br 82
(k 7 37 0x4dc508790ca18c268190260293444181fd7f13e2744b88d10e1442d8830e618c3584b08a05d570b1ae6538c700e0bcb588f031146b38933225645589d0b60445fc2ea6e6881585b1462740889b0ea004499172e433ccb3b25f45d87b0f22bc5089f19a25c26aaa30c3296a4c497899)
(k 9 50 0x1570f6194d79a32ea4ec5188b0de04c0885d1852da4ec5081159c05d29c3784d0960dc1382503606405ab26099e6acc49832fe27c9b91715626c3a89b9e13b646c489ad35269cba96322e32c578970fa12c1982935c4981d5572ca25c0988f2766e4469f334a2acb19a72ea45c578a31261fc2d9ce4fc5c8bb02e82907a78816c0f81101e6797f1ce77c9789355c8b93f1762e436ab49591827f4fd9f53be71cd39a533665c5c8ab10e20c9fa6e34cd10158b49ae74409b1e874e79c92b2764e39953225f4b58c30fa2bc5088710627c268990ca17408802c399021441f82715e06c0284f06e28c2d83302203c00821c398132b231c7894e5d48d96b0764ec7387f0b612c2282704a0443e9a21341541c811006164993122ec4f99e07f33c971a6aa8ba96b30a2dccf8a333660cb682515e4ec9b8ab13e26c4a8930ea175410f209b1462d57f2c246c8b8370125ec13823036044b716221c218830d619c2d89327e66ccb845062689a92fa58cae8b925e18c658af13e1ec3c86508d2c21a41685733265cb69632ca304ae95923632c4186319e2bc3b86708a10c089ae4c467419cd72624bc8b8cb1762e4518790ee5082d41b829036064029ae4ec4987526e4bc5c9171862ec0086d146a082cc608830b60fc1b83303a254b72ac5a4be8f110e2142c88134a19c278432aa50457a233fe6acd198d2360cc2584502a4c50a9b316a1dcd78bb2e62e41e83b02e0046796715658c9d8d11861ac1a9a66682cc9f2820cc0b8011062ac5796b2ce58c8d8631623444583f0720a40c82fe59a1d3f67d4e396b23634c43aae20c3581304508315e0a2248d70aa5d5048ab272598c789f25ce3aaa0b315e0a44982563c2eab25a8509124fc979c20f10025980aeaa8e72ae32c4d8ab0b25b4979663c4ff9bd276264ea8b916e0f42545b89b15628c4b893112234438b11061f41480325e6096a5742653f10a4c49d)))
(br 83
(k 0 0 0x0)
(br 151
(k 0 0 0x0)
(br 219
(k 0 0 0x0)
(br 178
(k 6 40 0x1246a8d11ce34c4386307e1942e85b07a044008cb1562944c89711e1cc1a8c6a727741bca330aaa87127e4c44980692cccf334bf9792ee5b4ac89912e24c478770e61c41a83327eb39a934e67cc19812ea30448845)
(k 9 53 0x5a8690c61742d84107e0d409b0be14c2083b05ab48832dcd11ae814ae8d30fa19c276598344491562944586509e34c2584302603c0186b0c3aa6f49a32b22ec1a2c885b8592c23245d8b90f2194268a10f61b42384306e0cc0ca760e4cbafe04e3842caceb49f539e724e388710631e1ae1595a44e87d0ca06cab8f13164f97d0358be529b364c61a2343a86cf78830831ae9995d5bc2cc2e4d76d4b380d1861e42d8390221dcc99a333a0ccb880f2c231c5595309a3245d8b9126014b740a7d4ef9cf39271cd599713a21cbe8d31061f418b5e66c54a6e5ccb191b09b2ae24c428290da0d417967504e882dd372de74cd99872f65ccb696b2ce58cab91b22e18c32aee13763c5acaf2fe3c4e997b2ee59c618a51461f5310448a10da1ac1c86935c2e85933c02ace1564aa8631860bc4b96110e61cc69891a628c1b893136264cb88f116ae81f44b8693122ac428770ea34c0891e1241581b026c99a934e0669ae3141682b63c5d8a311619c1d88d1ce34c428411822e443877036a98ad27e9b9993065ecb596323632c3991719e2bc2e6294cc99f2ae2c43985927e46c488c51a6304448770aaac9af3526045ca720bf9572721fc11867554b307f1121d4388670b60ed371261cc15a7611a3143886708a3c41883e89b294398414cc5fc438730b205cb58570420040e15cd59574d39a131660cb896f2764fcd793302cd554dc658c51821dc398551624fc8d8a30ce194189171a23c4428cf276b39b13522e58504b8b312621c2b82b04a06cb781d2aa19c2c9573c662466aba794c89c73726ccbd91719e5ac699632363c45c87715e294398cb3260fa21c6791706e34c6187715e2643982500ec69990b499a9984b95a60d7506687b0de0b41582900e9989311a1dc519671ce754d49a734267cc298330234c608910aa584588ad5b4d5))))))))
(br 120
(br 142
(br 153
(k 7 40 0x6896f0e64ec4986d07e61cc19812fa3242d8492ee5a4af9410c62fc5e8b10ca2b45589b13225c458850f61e43796f0e219c0d96b0e661c428872be24c328630660ac32c108f181512a0f44884904ab597e0b60cc07aae54c4baaa754dc98d3065dc608bd16267c5fd3b3ba72cd49a734239c569aa2844f88d)
(br 158
(k 9 47 0x19a27434ab62243e8168b32b21c42e83d1a21662744d8970fa1c4348910baad93f0b705a0ac088d138c2a43e8bd15e27c348670ca17c2884d0861041e82d33ccb39a6bc9d8790b25b8992aa8950da193ee774e19a92da21cb594127618c2c85309e00cb48750cf2f4569df0f611c10d7313657c328512b21621b45684514224c3a8650966698313e2744a8810f21dc0d629c548990322b4328070f61dc398710b61442283d02a004cb19e1642e83f34c33c4f89d1362644b8790ee19c3285908e10c0a87b56d5705b8170da07530c5b9821644698d0fa2ac719a261cc093b14227c3c8655fcd685f869ab669cc697b28255c318b289710e18cc3175092b398f0d114621c2883d0622d4348cd32c3e85f4b52ca144cc88732e17c468d10f6284c78af0ca1341d8b32b26746984118f12eab84327e714d48690bf11601c3f83b07228c0b97a614c093b0f26781b4cf1a205c4d89310617c2784d0860b46088d0ea18c308410522841fc2284105209c0185f564e29c333e1dc5793f35260cbf8870ce2b43c8d30d10ca1842f85509e11c2284104a03c21ab61a46698138d1b059afe5ccaa94112621c3f8790ea1943182919e1742d84507e0f4e7)
(k 9 58 0x6b42387d0e20a4438690c61642b8530666f4da9b332a26c498411022ccb88771a61cc338a313e20c3a85d09224419e5f8a513e22c4387d0ea1cc388630aa10d3b1aa63cb689d1862c6658e70b497e5f4548a113e1d42aafe45c638282dd99aab836aa65acc2959009367cbf06751b30a23c168770ce5f9aa58cc1979142234408750ae0fc128175647186302929ccba7e704d79a932a62cc497d0fa10cba97319e31c5e8ad15228cc78892f611b2d66fcbc973152284408670865946797e83cff99331e5fcbe97b2ee1f4398610ae1541f81f02e31c4687557caa8c303326aad25f97130e3444c8412f6594438932be1cc3085705205c678a10f21549f98f3065f4bc96f162274a08ad1522344187d0ea18c21a766348b86ecb99c9366124318171861f43585108a10c5e86532e3540399e7fcef98d306604bf9792da5acb29590da46c638c115a2844e8951262043b8750ba11c1b8d155c32a658e32aa614569933f27a4f09df322634c3983302244bc9770ee5bc3696b2ca5644688b23645c408d11822844e84354d6734e03a80da1342182b04a07c0d80b5b46684102e054bf32660cb78a52b22644a87d0f61d4388610ae15411ad68a4ea9bf0e633c4b9aa0c91021dc3085d17a15c218410461b5692d619aac8ad2d6614528970ee19c0e84b04a07c04ace2ccee8993a272c569a719a60c0589b3f27dcdf8af3261f43d8750e618c308570aa0fc119aa1026242f8371321c43486109e0f4ca9852fe2b4218b30ea27c449963063343b8752e2b28a946c9da7e54cbe97b2ee5d4aa8d318628c194648631422744a8911021dc2caae5cc63ab603241296e1942884533c669dd2de57cc189f0ea17423aae594b195b2b2344608bf15e2744987f0da5acc097f13661c166ac8af15a0f44d87b1561d44b89511254c3b8570a210cd514222d1f)))
(br 154
(br 106
(k 9 57 0x64c6b2cc4c85f0ba16c208330620b40682b00232cf19b936e69cd19873065acb193322e244398630c21642383d0460fc6797304b9631260243c87108a0d40c80762c5784727639c648910b230c5287d0ae0f41493744a4fc4587b0e62c46344787f066164458690ba10c1f83d3024fc4a8c109a11c5887d0f60f2739c735e144cc8732d632cb195722e4cc2aafe69c6b5733524e9651a616b564a996301f996c8ada0f234c1b9a90c20fcd39a50d26bcd198b2f654c4c85b12e1fc3185127e2248d08b0be5ec738c703a06cbf43685d049e33b6154228b30ce1242181100a4fcd08730c602c5799d2e25bc8b8d31921ec388572aeb688d42a75ce89b114a0f44a9551964dc274ab88b27e1cc029171a60c4678c712e15c2a8490860e41b81f0220ba0c41281b02603c018cf2d6074c58773065dc6986305a32c3084307611617cbf2f6674648c484907e0ec1081130615c2182d04601d3f2e25bcb291700d2de0ec1882d01618557342b693707a6c44ab2276405b2d603c0098a33c2280504a31c0e9a31ce1fc2485516a1ec318610620bd391bf554b88432de09d5559d39e6849d89f8550925dc218370620457f2c64dd592a60492c41d81d02a024038b55d42742a9a90a21241881302201472c2c85708608c0e8011625cc4599f5b4d89832c63ea0556c0dc12ecd97330e34e12c3f83d0220ec0c89d32e5dc328472e6704db9a316a2642681501a5f8da25d029f73b2684b897541a06cc997b2de55c2b849046014638cf1a63043d9370aacf88d0bf3b24fd8356c26c6584f08607c00aa6854f09ab2662acbd)
(k 9 52 0x2fa6544f96511221432a7a5dcb59171921bc5989910e0b40285fc348610329e8650ba0fc1e82702a014bd0630a210c1a82703a06c0a81366cfcaae7b4d29a330a5bc45845056564de9532622e62a45387107e08c718890a211421a6e6acc38af15626c9f8bf0599731915550b9f93be6acc293f17e3261ccc48590ae1441f83702a034028ab80700a00c3d8735ccb78c10feb582cd3d14e804f587f3be6f4bb82335e6acc296f31e2842c84705a62427aabaaa2ad7d1920608490560855b05f85d0820fc5980900a12d5b6fce9a7a8acfc9f12da7acef9c537a064d79ab31e5dcb896f1921642383d04654c9f97a6786908616669996069a7a5e86513619c3098322e4fc578ab1161a48d03a97355cac8a913622c448710a21141592a02e90226425837022004548a71361d41882d0560540185932c5e8b31161a433841146254498771122343786106a17c2181744787b0c206403afa5fc4989910a1d43483f26e0f418814e0bc158194f42999e21cbf9712de5ac648a31361d41882d26e24c7389513e5a9832a645c3b86f2eeab93f1865b855cb50ca1142194a1e417316629c218b72620f4158231860ec1999e614cb36261cc19812fe22c5786f27e4ec5f93715626c4a8930ee629ad26616a565039fd3ea7c4f69d138a27cde9b5356694d199d08a1e4b5867332654c798508617cb99530ca0c46988703a32c6189912a224208150ea1a43085506a1621744886582d99e5e85882903e01c359910e21b42e9b12a615c9f9870ce184c197f2aa4ec4c8750d217c228430760d4078fa6843c84103e8730ae104dc9b13420c4b29572a64ec5784903a678750e26283b85123452895019cbd0de18c4687d33cf29a32fe154cd98930655c4a89308600414cd31c62243b8516755b2669c89d))
(br 178
(k 9 60 0xd228c4f88b0022243c86b0ca1842882d46c214718d30c61545384307a0ec0c80900e004cf31e564bf96918e30c4d87f0cb136ab8d106085b0ae054b7061c4380f0169c96630413c6b4b494116627c9f8890ca0a4911551664e44f88f0de5a48734a5f8ab1632ae5d4c797b2da4fc189591822bc4f87b0d6194a70619525b42380106e0cc149690912da1cc5d0a9134fc9a9166614d29966785bb5660c30c4c98e1a229c4f8232ea02d9307e65a254267fcfd9f50fe7c4e89cd3766acd298730604cbf9732761b42c83117e2344589b126184598750722dc4185b9ab30e60c63875046d78ab0f615732c5f89311a22c2d87b046699852622bc15f0760c4608af11a17c1999e0849d81913624d7d56c3026143085f56d3f0064cb0da0c40981133c62d6344a784d99a930e5cc11a0240380133c3285509a0ec18a627dce193b1161fc33d5f35660c558b30ea614b68af13624d412f40bf2dc5e9a24a856cd11570da0dc4f87b0ca1641e8315ac228b3a5e4c45543d95f08a064048b333c6642581114669ccd85732e644c184d2765fcb58c311621c0f98f2ce0f44a86312620c3386107255c9f87519626c3ba366689d87f0ee1149f8830ca18c2d8412b66f4c89412621d4e704887315e4fc157094a91462bc1481314e1bc2883d02e4e4d498717e6b4fc88b30a4fc5986d0af2762fc3685306e05c9fa366f4d28970689220fc2dc2783f07a0ec158271060555730228c328af27e05c7f062334cf30630a305ab0c111a1b4189561391ccad8ad95e604b494127e4ec988a90627396a0b4e30f29e8ad85fccd2fd029fd0ca6f4c69672a621c8f8e718e23c378913120f434824d970f21ac2c83d0560840980900eb88732d617e689dd31e614b996f22e32c4c8970ea1c41a9aa067b32668d10f61d4638c327229c988791522644b89111e1cc3884506a254a50cd1965c4b78c916a2bc548a713e25c478910e2114c5)
(br 158
(br 113
(k 9 41 0x19e1fc008c71561b40e64fc088d1146114159962bc9d93714224c4686f18222c6686d0c61642395f1554e4ad9810b49021b454aae2cc5f4acafa5a40684d02a214b68552b2504248111a2235099812b61444e45082b1061542893b0a61241b829032055953ea194d48b302eab83684531e05cc28a12641882e9826f4d193105d1821941098f02629c248710c60c4c28af1465b4688b310a1fc0b9591634ec56c2684b0461544caae2c69c93f46cb39022a5049ef3d605ced9d139a6f4da9b9352694d199f326604b688531e61c608bf16629c188030fa65468aea334cf0ba9590ae0ec598a714620c3680b2aa9c9562b633cf59c337e6acc39832e60ec0e81327e4dc5986b06e06c0a81ed392645198f3166049d8bf11a194189690d11620745087b0de094099590ca154c28af13225cc137a504988a939cb50f206396e08f55c9f93b17e1b4c119a2ccb53525045488b08a0b71422443f86d0ca1ac2c8452d51b38a674cc8d315621c3c8750d219c2f8430820b4950e71061cc339572b66f4ce85f05a56861)
(br 90
(k 9 62 0x409562fc568a912a234378550a61745b83d8150260dc2fa4087d0ca11c0c8479410baab6989eb10eb59d331e7dc688ab076102264ba85d0660ad5f16e6cc2842eaaa564cb0a0ac6539af35a61c468591d500e7c4538bd11a4fc588214ba95910e65abe6a4d389f0de2d6102acab69c85cc3daaa284ee9db39a6fcdc99111e0acc59d539670c039bd3766a4cf96d1a230c608b115e28c4f87f0de0cc13232da345681cfb851056754f09d13966f4dd9b72722343983f0722bc4286532e0cc2ea1f43a824f59d31a21bc3197b56cc795927e8d93b33c16e174cf31c32c4589707e67cc99870da21ce893b3a62a4468650ba1ec08d8a95f4810ba2c4f39dd3a2644c3829142154608510da6149d8d118e264448850ca084cf2d6824e599511a0f65b9f758c9f9bd3766ccd599730628c4a8931361dc3a86f06530a5fcbe8af04e0240193915626c4988d03e1ec3b87508a0a55939a63cc08ad13e2752f12e0e41581900e554509391521642881500a33651a1940e774e99cd39670cd399131a5ac4c87f09a1141382502246c1b8031861742581ac02d7359d15a1f3fe70c109810ca644c69392360dcc5a1b432815019f13d67a4449dd3a62cce79cd39669c389550062c4c788d82103e04401ad26587b27618cb695b33c638532be26c2797f0ee60c9b8ad13e2744a89308eab8518ad04db1e31d0da053fa7d4f680f3d673ce083f2be5045889d12e114438332e61fc2d853276555570aca725f4b49551462744688b27e4ec588a912a0c55b2c618e13c289550fe1dc2d93f146224428b715a0d4bf13933cde931156194e70bf1121ec3e84d0ea1ac328570960ec5985f8b32aa2ac4d8930ae024008c31120143a8295d43b8c71966449b8a107a2b4cd)
(k 8 60 0x2ce3a84480d00257c5788b34cce8a31361f5753c26f49f93b1421e42fc6193f15a004ad9411421ec2d86531a2c43c80d65455c2b8a700e1f43c84d0920f41d82904a0440480133c3682d2b59a625c348cf36a6ccd598d3024e4988ab26e2dc538190b3042b320dc0981101a549312da30c4388309e1241d81902a01c2399629cdd9b335261cc09391a20ac668c114627c2d625c4387b01e1641583f042428130fa6a4d39811a257c6689f09aab8b315e0855ac5789709a1041f83b06606404807002ad83f8670620ac608653020045533ce698326e24c3a8ab3565f46382906783302e03d570bf0262cccb26216cd59872722bc4598d18e69aea23455cb48d118e6ccd68ab282334d59a72fe5ec9f92f14e28c4d87f0fa1a42b92a7849d97a1424c4be95f0fe56c4587d0f21b43282103a0640085099e30d551390da1742993a0c116e6acc2aea4fc9d9311562744686d39c48871)))
(k 9 48 0x31ca50426896e86d089f73e6744e79972c6504268752fa5d4bb91719212c6796d0d618c2381902eab99b30e57cad8af1161f43686513a35e1dc1e8451396b4289632b655c8b8c90564850d26bcc69732660da1941080113418a722dcb89630a2b681125989708a6b4d18792da3244883d0c60fcc793ab39751a60910ae1442283505208539021418823032004bf1164cc6987b0e615c2282903a0444d8770ca024038694e4ada1533a5fcb7967196324389692e2b68ba6c412621c3986f0ba0f41691f22e1344c88f0f61e41481d12e9c9ad33a5c43896f2d232428859ace7a47d0c6a72a985643e87b0ee1a42183305601c9d0d656cc49b336263c999692a634c439b50ca1241c8370620bc0981119e9d875008cbf1661f43d83105257d7f02543580900ebf97e1e41e81114a814e89cf06272cd598b2be27420a6634cad9fd2ea54c3a91f19e32ccd09b02783906e4d91f11619c2b8d310a1a43286107a1741a83305a0ac1080f01a62434cbf334fe95b2a61a602403ae257cc28d118a244228c284f0be2fc4393a1122dce285906e084189af2ae34c628750ca1441c8110029ca6e6a8a11c614ad796b2fa5b48b87904a004448190121746983b14e21c1e8332fcca991142254498770b212428ce32b2314bf8d10ea0cf06a71aee2744d8c319627626c658c912a24c388bf2de55cd507b6144195b2ce15654c4e89b0ea9896911e8d8a9)))))
(br 115
(br 152
(k 0 0 0x0)
(br 106
(br 170
(k 8 46 0x1ae5bcaf8ae9692720a4138b90e2134d88b54dc31e4ec1b8c901e26a26a08c0091d22e2ec448530125986501e56c64afe68ca989719e51a0735e6acb795f1ae34c2f845076075912c610c0f8245771764cc6b83b032714b298d31226c2982b01e24c0388b01216ed7a073c657c638af13232447863066044b68b186b5a41223688905e5a49d91711a1c4089b123aad83d19e5f858d392665a4af87b09e6c4ab953042474708d30fa15c4b8950ea1cc3884507a07457c5f83d012ba90e1920f4188250460840e81902e04406ad29d98f2e221cb78d709a2644986f0564cc079c52ea2eca98d316e1a4b69733fa744b195f0ca33c9a9852b60b30b613c1784b266b68e116e2644583d022634c29752764dc5d88f06e0d40b3635936d4b1a7230a5a42583713956c6b9db25c5ccaf8590920dc4981147559)
(k 9 56 0x5aaea5e98d2eeab93f302784ef9d938e1e4d69ab3462ac4885c5932b66143797b19e25c4986905635cba8650620355930e2ec11c1c81701a02c0380156cbd42a80cc09e93ce784ef9c33826d4d984908a6b4d599932e4ec558c11761e44e89111a1dc2c85106aa99634d4ca9832be3844ed690bfb0eb285ea7204e5752f53515e254488790ee1c4298bba6e62cc39652a6634f09b132a60cb495f1c2b99331a22643a8adac21cc3062ec4587f0ea18c3e8650aa0fc138211624d44b8874fc6b8d318e1ec3986b0ae55c08d08a0ec1c80505e0a41282304203c0580900e0055b35d3911e57cac91d1612729d85ccc598d3125ec4c87501e6fc7195f2722f4568650a256d5717b5fc0d635c688c711e11c458750a2bf8d319221c15b5a58455c2ed8b0ee35c5eaea9baba03780708f16619c3183705e0740d8130b92726796f3460ec5f99d2e61ec2f89c99f31645ccc9850ae5ecb986b0c65bc6381d0f619c2984906e0cc09aea1dcbbb229a8c907756464c2980b61c1460bc0f81364429aa6694ca983302584af8d10eaad91d31e5fcb485c9652be1cc3891d4fd6d))
(br 142
(k 8 51 0xbd0d703204411ecc92a33c0f81901a00c009ae28c438852b6724d49633eaab9ed3ca71cde9ab3025f44e8ab0d210c5e9823843f8650b611455c1755f44384310a13420aae2355b4026f4d58bd1762ac4c95a6b43c823c2b83f07a03d5717e1943185108ea08912aa644bc8772ee61406886100a4a8750e615c1e82b05200c4281f03a5b84a89d15a2ac548990d20a40f81d0320043a98211d613b6704df9b936e66caf86d16a2842199927a61c708bb0ca9d818e55cbd8bb15e16c3d8732dc60ac2194288a34ccd293f)
(br 153
(k 0 0 0x0)
(br 170
(k 5 29 0x16333c9b8b90ee27c4d88d06e06c098a310e195392b645cb98492d25049d93517e2ec0e89912a0c53d)
(br 94
(k 9 48 0x5753730e5ecbb91703e01c4d8162568c912a0c40e8d70ad1922542b84f0660944482b0462d42e83115735cc156ca981f5d4f383297e6ccd598d27e2ec5585917f11e09c4487308e0fcb181f3165cd5714215cd716684cfb9f53e27b4e393b35a6ac4e82b046694c39a327e2ecbd8d115e31c5588500a006c954dd6902b1720145d42784b05a054018a113a2343485b0b25cc098054dd57356634c384e8670c210c0c83302e054028012cc5f8a927e71c4b96e2b62143f8bf16216c4b88f10e1d432863142519851c211418255c5089f35cf89c133661cc08e118e1a45f8ab1462744d85b04619cae95b0654fcc2a721164ec518870c21642b84b06e0d41982ccc114631cbf89d0ea15c1881707d1522c44e88d05e21c2e83f01a479a90c2164268055f4c682b172214dc9733da26c4085b02a1fd350651c13624ec4599f31e6044280f01a4dd35112574469ed176254a09b53566345593f17e2dc4c81f1c2614d68d12b53d)
(k 9 54 0x6786c4d110e0744f8b11422644b87b0ca12c0c895304f695f0f21644d84dc0eab258c564c13966c4d79a934e5f48b8b915a2a43a8113121a228c4f89d13621c0e8750a61440c8652b6ab8bb15b3226344298930e60cb991727e2ec5089b0f20dc0a8530ee1940e81b026af8994e4a08b687d0562042b8330620740697302a00c3a88709503eaf89b0525a4d29a330e614c08790ee1023445f8b11362240e8990fa0c44aab66aca08bb5d43049f93b1762b4558a90262844f89d13225c1587b0f21dc2d96e2e62ccce9d137e4ecde9a12c654c9f8d712623c3386106228c1a62555b0be634c09632b235c398570a213c1b833062094018b510a2e45b87105a04c4380515217c218830021a43386109e0d41887d04a0740182fe03c572d4234128da274ce82d5f4e2a7a6f49b9b92de114c99712ee25433aada1338a22405d56c168890e618c0a96f1625dc4284908a0741c8ea5a856ada254d08035d4489593049c9ed2a6ab9ad3566945d8ab0ee165350ab96909c98228cb493b3444d58b17f13e1944a89915626c4b87f0ee0f406aea07406bb5e60aae5b87908a1460f40e9c29e99131a5dcbc9712de54ca08c9176b285d4a99792c62749e83556c9f8bb16e2bc558770b6ae961)))))))
(br 112
(br 151
(k 7 63 0x2ce2d2ba8cd16218c1584714620c128910820fc118ab0120145697a694cb9652c22cc268af13e2743c87707a0840683905a044cb3726a43686f32a61c338cf3ba6f4db9ad3566449d88d11630c388530a212c15a144c298316228c1b85d17a2ec0995f2762bc5588d18627c4e8650b60fc1e825504b527e4e468881)
(br 142
(k 8 60 0x15b02fa8f9832c62f44487737217414a8211d571265dcb589f2a6754c097f1a2064af95d13a204ad85aa76804e69ad35668cc898730a5e4628bb0d600c998e315e2acad1ae684b293f02eb0a1460740c81302231c2083b036b5a093fe784e69cb37666cc09631c629c428630b60f4245693a65fc558284d313a2243f87d0e61a42e83d05e409532f216417454a6612e0dc1582304207d5b34233c628569925dc6a93f32c0cf2d45089f126184208cb0be1341697a1442689508a5ccdc8cd36a674d989130e0ecc188307e35c658970c600c578930e60f40f9ad33663cc69171762c43384b34d3d2ca6acae8772de28c15a21c3b8131061d4288492ba3345184709e2f45089d05224c3085909aa0aae2acbc88527e34431c30abe5fc6286595f05207c0093f0a26485188712620430aa65dc2c271a766646a86b88710a1ac3482b59d1b)
(br 100
(k 0 0 0x0)
(br 98
(k 7 45 0x3548f8850ba16c1f8112b655c6b8910ea1542684b07a0bc168015541a4088450064e41780515e0ccdd9a730e0dcbd96f0ce164bf85711a6a99b3160c4344d72761355d3322d4428734dcb28cb3ca6a4c18652fa5e4b593f23645c568a714227c41853)
(br 90
(k 9 67 0x21c4099e1dcbf95f2762744a82fe20c4687509211c1dac67443b9c335668cc698913a30cba91718e2bc0d89f0e25ad5530e6fcd49a734224ccf98317a2c44386d02a04c9b823875d7b554e69b911668c3d9871a60555b2e60f412a035572b49f8bd9171a62c45e8ab12a21c1f86d0174a517a1e4118490660840880f01a63b4619e34d8b3562b6bf86518627c5689d11a18b33cd731e4dcf59e33866fc5d93f30e60cb983d03605409abe9c96906207463d573ee7bc8f3be76c289d932206cea9cd37e6f41d9b3352284269a532661c019c730a03cb993b15a45c618b110e1cc3586309608c0a81302e84d11a1b41f83b05208401ab6679f13a260c1e8af272594cd85489515a5acd484917a20c2399f3064ec618930ba1d42889f504d68bb13a31611c128150ba254108790ea0ec158231ae6ccd49a532e60cb588b13a4ec618bd14204c49887106145632b26ac3b97f27e2ac51a360e31ae24c0580115e1642482107e0b4028a308a064089a21a21341e8116b4d538a08b13e5fc579592aa2f4618bb1562943ca7a4dce29ad2ee5bcb495327e4cc8f8a711a1742782d334bc885)
(k 9 58 0xa511b08932ce39c533a61cc083915a2a4408735d4d69a92ba15f505852b66849d88d25cf19bb2fe5ec9f8d109a0b41582504601c0282ccd72ae4fc438e31a22b45183702981135cc72766a9b705789f07a064bd11620cab32226e344458891021d42e9530aa14c2682f334b58cf0b59960955751b43a784e69bd32260c3b81d13e2a4ca86f34261cc097f17658cad9591564ec1e8a71020049c93f19e2bc3c8710a2124a133221427a2ad3d13e87cf89ad042ba9bd3562bcbd412784d799d3063446189112a24c4686d024cd781f3365cd3d2ce754ab9bd02a5e9ad2be2ac4885f46cca9911c60f4678790ee1bc2985102485b07e0ec1b81719e30c5d8ab0f21bc1a82912a0940aa7a669a133261cbb9592a6214388be95b2a6504688c30b62ec558a91061244086f0ca27d3b34e5bc3493711609103e0740a8014f4ba9b535669ccc98717614cac9532824ec678850de38c688714e4538614ae93b0062c4378e31a22ec5588d0ba14c1e8350b633d3d39a69ccc96f2a629c508850e21a40e95a6983b2be92e24c3c87704a1c43785309a0f41682303205416660cb18c306a2ac458a912656cde97a584ff9ed1760f423d6718e50506995322564718cf0f21dc378530a205415216c1f85907a0c4148150da9e99a69ccc9872ee21438869276634b795314e6993f594bc93323e09d1461242383f64c2942883906e0d4188230260441860842784d09611c1f81b01e31c1181759c1795b2a64e44285b0860e4089c52b25d5372e633c4586531a0fe5fcab8732be5d4458790ea1a43285b0720bc428170229980ce9b96632c458890c614c2682f0026696507b19e54c9988b1121cc2d85309a9d9aa20c58d3d1425ac8b85508d0b49122844a84112622c3785d06a669b92fa2a4c29792de30c6b8c71a229c229a650555))))))
(br 142
(k 9 51 0x15e2d4a531e6b4cb99530e5c43a8730ce1342483f05a08d8936a7442080f2b67ace39a934e634c08c90862c45687b0e2154cf8ae98516e2bc4787d0ea1a415e1242384107e034518373443882d17e9e83883754cada1f40e7a4f39df39a704c09772e22442882132c32c648890a2609e138660cbc9591ae24c4688b0de02fd552b657c668990c61842383331e1540e87b08a634bf8d115a1d43986b0ae144219aa9d9832f632c4d88b1021f4312075551021f42393d2acac9532f205d0e60b41580519e184138ad15620c38851066518cd0fa1b4068470c611457c1482700260992192a0ac21cb34e68cce9972e213c9d8011722bc108ab0be10c648cd2fd3f14209711a6ec4c8951222242286697e19c318610be12457c5a8730f2254498831021f43185f092114c910e5fc1ecbc8570820a56913661447843554e39a934e684cf9831622b45e43d8310ee15c2083f05605c6755f1021d4318430af9a11021dc3381f2fcbc8cd0fe76cd487d0f61545c44a8810fa154b532618c2b82311e6fccb8971361d43983f1a217e1f43a86307e64c4187f0ce17c2b8232bc308c58750ce18c118cf45c568264b88572ce2342787b11e624c298115a18420abec882fd5f3626a4d29a132e64cbf8d135e2b44d8750c608d87086ad9b53669f8d32ea5cc6384a9852e25b4408770ce1345789111e20c3f87d0ea1cc248a3504c78255552fa5c4448870fa09c3a8710d22bc3185708607c2d264a821ac6796d2ca56cac8775846b8ad89d84702e3343d88512a2043a8650be13c1681515e24c419611ae21c268490861055535669ccc98312e19cc798d30222cb393f0d21842945b88b162194508210b20640686996a6e4d49912da2b4c09a731a5d42e93b1961dc228810fe19cbf1635044c8794f51b)
(br 154
(k 8 62 0x15b5b4c68c6a7654cae9aa754ca9792ae31c418810ea1555530a2a45097d0d315e28c4d89310e5698114e09702601c0280311eaba2742e7b4ef9db396714de9ad356694d199b30a60cae95922e2cc558951261d44386f0c213c1682b4f49faee4fd14a23436845019fd3f67d4f99ed3d6774eb9d539e724e39c135269c4d87f2762c44b851086194d788b10e0acb995308e0dc6b98502e624ad8d31821e4ae957332654be97927a31c548a714220c408750e69b931)
(br 158
(k 9 50 0xab92a614f28ab34a12aba93b16601f4028016bccf2be024c68abb66824e399f2946b87108e0fc118212b27d4b689b27e34c598490220cf55ce09bd3766d45786f3666b40598335668cca9870960ac0995902e614b393b14e2342482316635c69982254589a20b14e4a30cf2b405d44f006aa9732b228c4daae71cd69ab346684cf9832da2c44a87109a064d117e2bc5089312e1ec0a802abfa722fc1aa6e6a4d39812fa4fc568992dc0fa0f40a80f01603d29d753b26f4d39a132a2b451814a2e8515540196900a69ccf9c70ee6849c87f092084068b72da56cac8b115a1342381555cd11a66a4c097d27e2844c89717e1ec3299615b554aca0f3ea234ec9c7356684b389310667cc796d15a2543884d02a304328b13064fc4c89718527232c1181b0062cc568a70422844c8970d61742383b02a0044882703203c5b97e6a4d3a36504988790204cf0d219c3084307e0a4008bf1061dc3a85f016a5194a1a820c5b03e3443a8670c21541784307e55c85092aa99114121c4da3667c698410328412148d016cbf46c9339a4dc08d11620c348510220342784133d5708e58969182438830d667c219693aa744e69cb3866ecd499532663cbf96d2ca574ac9571a63446083b00a00c5389b0fa1ec3a85709211c1f82301a18200caf0aa1fc338410426593f0a308ab081f43d95d5d4ef9c119e2c44a8592625599a1610ea1542684106e064cb12622c3c93f12a2643685900212e005390c72622cc558a90b626c3d87514e2043b8a31422644b88d0fe1e42c8452942185f81b99a20c9f8a31362644b8950be21c3c8770ea18420a360b42344988b0f21d43280119a568699622dcb9)
(k 9 54 0x1ec1d83703205c0880f01602428c3d80b2045788910e15c1380114a67a1f3b659c6889b0ee1242183d2fe56455c2bd3700a35c648358bf0d21942595b043ace4dc4d8770ca18c2381f0162bc224369710be11c0f8c92fce68990860ae2bc208991261a42eab256d3b235089c53125d43c87502e17f4ec1f9f513622c6b9ab31a55c0787b0120d66795b3123240bf294cf46ccd0d13320744d95b1161d43284732623c3b845072a99aa5cc8b8cb18e019992678cb26e2fc4a8931061fc24a820b1aea65a6212206400975052164259732361a4198052ca6bd39021c6382d1061d47b46c578ab12622c1487f11b1161fca35f4c2837667a7624caf8c7082254ad8592a64dc6b8d11121fce187508a19424a76324f69eb0ee1ccdf9872e25943586315e10cad9fd3de744e79c938e6acd49a132e5fcba9632b22b44c88b0de1742097322e35c688cb15626c3e84ecbf2ea1f46688b0de18c2384502256caf98f1925cc8b8d7196aa8c19591ae1dc29aa62ce5fcfe9ef19e2b45589b0f61120a4c289b1161cc2b83f0427ad613a273ce49c72726acc79632a63444c85d0829f813c910f61d42b97f10e1540b9590488b32fcc13f626c9f86304254c2ccd715a11c4fc2a85108e0042082111a6685f95908e5d4c28d110e1fc288192be4fcaf1551622b44d87b0421d4388570aa11c0580dc670f614c1d839032014d719411cba9a60a31fc3b8650c61441481b0aeaba6e6aaba2d256d0d9fd3f67bce49c73866accd97b2ea58c658870ba104b99571ae3443e87b0ea1cc358570420441b42884d042065551361545a8c93522b4b2a0531e5f4b89530d24c4638a714220c4083d2825e56d)))))))))))
(up (br 154
(br 152
(k 9 55 0x17213414811012b5aaa2c4cb2e621c6395b36e6ac469973125f4b88c50c2014bd8951261bc3686500d25faaa394568ab0fe1f43d8790be16c2c85109a05d6b67cea9d339a6ccd78810e66b4d49a334258c3a98326e29c4d8972ea39c5e856cd32e635c5c8a513a20c66ce71ca6842c85101b4ad2da3820cc7a8770b215c0489928dc51ae2944e88d1121342083d03243686b02617c2c82502a1e5712fce39bf35e6ecdc9b532663cbf9992d61ec508911e2ce87284112264cbf83d18e2943d8491e2c49d93621963140b85714e64cc797b166214b68c709239c698a511a1cc378610820fc029371261ec368650221361ec3c87701a1bc0986b0c6164079e6aa9812cac89a30ea1913262cc398670a2738771ca5887685b8790e61ac338630c215c2a84908a10c1e835554bd8a50ea4a9630ad3761c4da9953025cccc8590a20dc19831052094bd89d3b26e4d889134258c508570065946099732663c798f114e28c3a8314f335cd98a50fac183145e80b39502a013926f4cc9772da594638a312e24c2b85506e0cc1882904a00c1421e44a84106a044ad01a6450096507228c2fe0d40980d1665b45a95a804fc857062094c933260cbd83756cc78730bf8b339e13c5a9b134e58c608930ee1cc3185f0760bc0882781101a0041e8e51121dc3997e56a050fa184128030ad31cc797b402664c498314a25c2e85706608d37039c5a95a1cc2b80356cd314e26417a508750a61141181d02a03c029e26842c8510932dc1ce6099118e29c4c8810be144d704f9ca15a1e4128032fc648c518229c508990ae144b68a33f231c588552ba658518ad14a224338610b20ccf35d55734a61c7d8f7)
(br 155
(br 121
(k 8 46 0x31a5a96f3c2714529b536619cc78850b26749d97108e5745d8a90ee26441873086aa9a934e60420c2b8530a21341b83306209411a7e76cea9b7342664628b916e5d4768933065cc788c712209b3546b8558850ea1a4338330ca1842c8550a61041a8b99aa35c4093a7446981b49b1a6174508830ea1cc3084d0860e41a833026034008d712621c4085105a03c538c716eaeab23d40371123043183d03a274378f52aa284418810c214c148270066b8870be4d843a7669cb18ed1a631d57)
(br 188
(k 0 0 0x0)
(br 171
(k 9 44 0x5f805e2549b0d603c4895a186459ff39c51a0f1ea25c70a01342554788a71320cc6b8590ae2ea08f1262344286f0ca1641b88b3464d96339e15c23823c8b09206c0a87b30c5d4b78910b2574768e511a2143286106a08c1bcbf2c6324608b90ae0dc0e81539cdb8b98630a210c1396335c7081301acd8f52aa6a8d303aac897e569833ee704b18f10fa35c3a85714608c0812fce51826644a85506632504a0139208cc480935e6844187d0de15c2884f19702a024028b78589db0ba054df8c1362624388650c209c0db3e6dcd397301618c1b4bf2c604f645d32b41b9ce0ed34c990630361ac248370660bc0c81301200ca30622fa6b8f11c25ed751222e61a42e83906e0d46a57d4067a4f38633a6704398711c235c4e88904a5ed5d3c25542c864428837066cd81a417815012cd84907e0f41380f3b42a8b10ae08cae97b3be855079e93ce76ce39c33823d45289d1222341a9832aa6aab62e26a4d399330219c2b8231ea1bcb99632ba54c5483301e004638c117a2d4168a31021d43885f00629cc18992dc60c448730c61741b83304e26cf1422774ed9d938e294ea9cb36e69cd18812e221c398b5342654c18992be25c3b86f0a614433ab79630c657c1988910e20c4087b0ca1445a85339451875564768a1126384c48f514e09b564d39b52c62a47a8a71c22e45087506a09cdd8ed34c60c3e8770c61442783706609c04afa63c0da738e51261944186f1c20643c85735269c4298f18a1f45197d2f62cc538755742fc5b8b31263844087d0ea1cc2a84b2f611c218a75553b)
(k 9 45 0x6b46c43ec7399f36a5dc6484d04207d590ee6bcee9b71465ec7a832b0a704c7b1a1ae9f8ed3525cc608b915a35e87d0ca0940e7fcfd9c92b2394388670c60948f0a67ac0589f010d9f3dc6b8a562d53436744d19831f63040d9970bd5fcd28b315e2fc565730c59cf3960ec5a9b102261cb98e517610c0f9a71c235c608710d21542983d04e0740d81500e2c59f2b22cc5285134aad96f0ae0bf8991262141c97aacac617a63c2c8372b62bcc197f0ce5ec3b87108a0e40d805192294298510863aa34c5780115a5ec4bb1a3045c8850f23b4b78bf0aeafaea31a5bc628e118225c0c8110af985634c39551ce2cc5184b09d11a19c2aaee5bcd697334aac8b91da4fcad9c93aa6a4698ad6741ee06c08afe614c898715e1a4328b7b864fc3398d4527f4fd9f53ba75ce49a531e62c698c717224c159d515a6a4af93b2c66c4d79832f63d428b020362fc5b8a51360c4178910a22342b83506658cea9c334661c5795b37a6d4d08c7166304ce9833025ccb793f1e22c58904eab254c558ad03a30c728b91a62f44888f1121bc358d70d21742d8e691a85ce483534a31cc78ed1c2144d79892f6554ee95b0c96a4629a1276ae9c7))))
(br 159
(k 0 0 0x0)
(br 192
(k 0 0 0x0)
(br 170
(br 123
(k 9 43 0xc11922bc4283301e614bb95f2a64ec3b8ab1f6244618bb16e2944988b1061e42c8bf2d4104cb8292c60142e83b06a0243784f3162d58d2a6844fb9f138a184109332ba624ff9ae5943c9e53a65dcb79171ce2b21e43485906e13c20835036044048731ea0035fc4b87f0561cc3280906e13c2683d04206c0b81f0a30624cc108c90ee0f40f81b02e1bc259f67fced8112fc739af2a633ccb96f22e17e4d8be34c06306e0c41181f02e04c0880d0120140097e2f82fd6b0520fcfb346384f79af19e65cc795322e30c739631a608460a7216b2243c9772ca384268a3266324138b50225644b89310a0fc1d8350660840780118b06312eaf8cf36a0790ba0c62d5ac0f9330225f82906193316a28c478330027d8296147a9531a62bcb708e09987900e5943b8630c217c10abebf81adbf2ba18c2984b08e10c08ad66acc78e72a63843d85b052458bbb1a18c7a96519212cbb8850f21a43081d02e1bb67d5d3d234ccb8111822bc21ad6784ac87d0ae26ce999b2c6794ed98f16a4ccbd8e71760a53b09f11e21425847062324328450860dc098050fa04457c7389311612c2393b26d931e66a887)
(br 172
(k 9 49 0x9d8bd8bdb3267ccd9932de32c3a9bd5fcbc95312606b05203c6180119631c4c88b072094708130226a80d5393da58c4b95f15e734e49b3022cc9dd22e21c418810aa1440e8b532a614ed9793b229d8d3aa02458d07a0840e9aa2142882b18265422afe264418244bf5acf29d932676ca98870f25cc678c514e254408750aa469712b634c50857c999aa1442684504a0340084ec998bb16625c4283d0325f9dd3b2714c99852e21f43882d01a0be25cb88bb0b60ec1a80916e57c3197305a6599510245c6489518e304518930a24e4418d714e21c508538a306a23c0c88b10e214408730021ac3386308a4ccc69c337e4ec499853b66ecc88c93847393a7546985507d3b26f4da9b333639c678471162141f9ad0f6074ad8af0de12c1e8333e223cc99730620142d9331a66a84908a034629950ae144e539a5c4538a314221c4091a0459d1333aa74ce69c337e6f4d697915e25cbb8c313624cb785786909e15c2a8470860d4188110ce03d5b1f657ca98a71021e56d)
(br 58
(k 0 0 0x0)
(br 213
(k 0 0 0x0)
(br 121
(k 6 32 0x3248d1121dc278270d205c5b83316618c1a89912619c0998b3666b4738af14e25c3d9ae1e42c97b1da31c55887)
(br 95
(br 214
(k 8 48 0x6186449119112e22c2581f3365bc5a8bb16624c9d4327f4fd83d3ea724da8b90226aa2910633cb98c51a62be009abe15f1ac5da7614c112bda6607cd543e7fce89c336a67ccb8a3336654bc8a914e20415afe8a4ea8d318e21c18c6489f08a174558a703e66c43877266659b32e65bced163266254698c317624c5b8b312221c3b85115d1822145b8a712a12c2098b5fc7d9c5322614638a36245cc448d335c1bf32e574579aa5cc598172de2ed7f10673831a7213ac4a134127f4fd9f53a6074ed9d739270c388453626744986b0560934ec998cb15e1c40e86f08ac59aa2cc6284322e764cc8c919e5bcb98b71ae734ea979106044408a71a6654be8e515221cf5)
(k 9 43 0xb93b4b293b1f628c2781d192314598a50e61842080511a35c3797b1ce2544986d04597b12635c528431922dc2faae2febb8c738e3ce56c7d8cf2da34c63893056af8ab8b315e2ac4b85304ec4830cad96f3b40a8c69571a613c26a768a5069e93ce6f4cd96522e2cc488b71f635c628a510a1bc7a8c7086b59aa0c50da39c0e8d538a6d46785109e014ed22e2cce88a714a26c4a88316e1ca3b44a8910d2bd81cb4a7046b8bfb326f457c5c89710618c2f85d0a20c40e81702a044048051ce2dc578a712622c518d309e2844c89109a0e57d0511721a43697d1f62ec0e8191121e40f57b5b4c281124e8e59ea6a8d31ae10c5b85d1ce8b4f39d533a5f4639b52f24cc7d8a110e20c0e8196353908257c13823016024c58a91060345c9da5fcb789d18e5f4b28bb0764cc6b8c314a244428810fe1e42f85909a0b47a8e530a5e4bd8fb15611e2dc528790d217c2884f09a0842081500a004c596f1ae3244982b336614bd9772be34c6781301a2ac22872ad60446bc6795b16b4cc2d43488b31a2dc9995f19e0445c823366ab8b5aba9d8c7055dfb624dd96514a57c638c11ce324448790423145757741e7745a9974467dcf184b3c26d4c684f0462dc12d8b3666147d97b22edf9aa2f677c3685135e13c2384303a5cc6fc66c0f98905a0840c8170eec69b130a5ec219e12e6044274d282311e6341c81d0222243b89935e30c4d8ab2f645c2797f0862da5ec3c84f8040297318a769aa146ea8bf9bb3626742581d01a30cca9852f25dcae8bb13620c028810ee194f180b39c354b72fa2846386a8e712a2040897d35c2dc6188308e0d40d8150c50f21a43085106a0c42345288c0b8b910e0443697715b55c30c651761b9804ed10a0741912249d06e05c0981100a0045a8a53541c9ca08f2749d96b07e044b285910a0e41b83102e04c0082f2be2ac028710d22a44380b186614b68c714a25c4a87918a7da72cf963))
(k 8 38 0xd656cbd93b0f61cc378690c2104028e13aa6542c97d2f25c4648a914e284498830da1540c93316e23432c9c9a531231c61895112184288351ad316614638c31322542989306223c28847354d717221c2ae658a2355059b53366243484d05626c1d83502e0257f3be6b4cf9952f24ec628951262343986f0da1842080519318d17613c558610ba134d54266544a89310e20c028c54e455ca72f62a43d9da0b7354fb0368af0de33c6383716e24c2984f0266a86b88f1161bc1c83716e9c9d532a62cbe9792e22ec998c310e20c548a10aa064e7)))))))
(br 156
(br 172
(k 8 43 0x9b15e0e40a8990ce1840780514218c2a84f06233c5289d1062041a82f05a03430c5e8a50ae0a40c89d1320bc0b89510218c3085506204433b3a0d709e10c3542f8556fc704b98f103a3044280f17ecf9632f44e9f93ea654c88930f21dc388570a61041081f39cbd96b0a21143765183140e8cb1021f4398470e219c308550860c4f10a30e723cb58cb0f61ccbd284c181f01a1ce6aa1139257c17b6ecb58450222ec388570c2154288470820f40f81d0360559f0f133d028bf30610caf88717c458755b4196328710c2084598770ea1442283d03e104e116d3ec8914a024408630a21041580f17e1541882f19685d09a11412815009e53c277cec99502e39c2b8b32f65d4b59632a6354698b51621d4348110ca0b4e5)
(br 186
(k 9 42 0x34c2e8570a21241b8251c232c408710720d55d0b268462a091ae6dcc895f14a2642686187d0160143886108a0e40880d1a557469825394cc99730a2d45496a2ccb19531862bc318430560c40e8c117219c568851062043a8690c211c1c83501e1862ec1689912e2145487d0c616424811179132164b51021841c835394b595d2f66745ecbf9331822ec1a8610fa2cc4585f03a1ec338650aa11c21833284c18d305b142124d18611662040a98333a5acae8c10fa1540795330a58c698cb18e164049ae31452895008f2c59f734438830321d4568a914a22c428810760e41481b19601c651a62cc5186101a7097a1ae31504a05406754db96318e644c596b2be21c658a509a3720941087d394cc99730a2d4548990ae144fb06995a2c41ec238d708a044679aa674cc8810be0d458c1997a6456d0cf2d61146982d196024408c11860545789712622c308470860d413831c6083d0224d8a10be1642a8011a632c318cf0c20d41680d2f4e895f14a254ce9b73123ec2b9630ce788518d507a08c0f81d02209e05a2f45d88313e1bc2e8530a22e45486310a204368571464784d98a73cb181d2d5008690c21642183505100ac884d8cb3c42be04400b3e73d0b9e32ee3c4578730de19ce598b0c65ecb19532fe60c699b71e40682f86a47716a4788b1061c4338630aa214950d518e13c618c500a58c608bd13e204388dd89b10a0346597f112144c19af1aa58cbd8c712a5a89986d0c21742884b0420540980d1ce33c638632f65746a9631a619c792fced)
(k 9 46 0x35c32edd86393a814f19572f619c3181b02a32cc59730e619e7a8b305f02633c5489d0f6efa092ee13361cbb95eb6876afe264528458d511e7bcec9733ae744e596b1ae704489b736269cc28fb1ca57c9d8d30d51da714e09b7362674bf93b1f6394278a10320459934a2944c8bc99b30a5fc0b97b2ee0746093b2663144e89b1222244287f0ee1a43284307635e3044488f16a12cd51422642e45484311620c408790ee1c42984f07a04405aca31cae804b284c717606c06b3635ced99d32e5fcbd93b1862146787739c7d8a51991ae2a42c8213aa594ab8bb14a2241880511a0e42f8d50a234aae9cacf97e17e09911e678a11361f42d85709e31c2ab3e61c3d84921c18e314608b51662a4528a111221c418810e219c3197e4a9ab2a63843a84504606baca2e40e95718e054bb8812d603c068ad36e2844e89310a1ec3a82f2f4354608973922cc3c8670c60bc0f9ce4797b1362a469a27386824df9a302a62c998bb0f61946584d84327d990f60f40b8c71022f45c8930fa2242384304a06c0a8052ca2cd049e939234cbc8c11762a43386335cbb8af0e21d56d050b9a06400aba2da574408750e218c2b9f657c4c81fcab88910a2042e84504a06408aba08ab2a093c65dc3a9331e234c598af0e619c31851056728951c217a18caba2b4527fcf59df3b275ce89cf36e6c4d298b0d24ec0897f2f63144b86182f0d21040f81d02ab296b06947f3955d436824af8d319631c5789912a1ccbf14a589630ab8272c61461b4ed2fc1366298e5ec248b330e1f42a82309617e2540f9ae15c788af89511a2144087509e09cb11f6294728710d538583)))
(br 171
(br 186
(k 9 43 0x34c0e80d0160147687b2e65dc0d815020ce521cb682d0460246395d0aa124218716743a8c918917e30c2499932e644b595d0ce11c098c912e1f4348090a610c1a80f28459a271462fe629c915219e1d4219c235c2fed496204f90e34c5c8a910618c3083b03605c029ca2540a80b07681516625c428830c611c088a50ca03a5e9ca2c4648730de254bf14617e6383fabe85f0b60bc0a809394b58d318e2e43e8631922c45999e724708cf18e81cf19cb2f619c6989f0a607c0680510a1fc3085f0163524a8631465fc458272c625c8f08f1c234c218271621940e81517ae99db2ee5cc388c903484107e0e40f8e50322589510a17c0e80d2fcdb81b06186109611c1782d04e0540981101e728a310a34c6b06390e2c4298a112e2143080b0e219c3284719268c5c81f11606c0a97f0d617c7d05f00a4cc5f8b13121ac16c5a9ca25cb339cad1892fe0743d84318e1e43a8690523b4ef9772ca394699e219611c0ad23c4485d0720740d81531c658cf6bcbd96b12e1cc2b476b3a056ade638571122143584706e074b318a60c1da5083503e0644586101e014df8572de7f4e59c907e2b4d89712ba2e40d865012254208c91662c41c97d2ca69826c618930f618c3981b02a1bca32ee684c188508a0fc4a9e205d2d43384708a10c2083504607c0980f00a314324b14067e4c18bf132184d714a6086b85507a08c11c599651c25ac3183d2ba4781a67396b1961ac1b83123cb295d1923145c89f13224c3b8630b210c0d8c4843022024698950d218c2a83f07a08ced1ca4582d41e80f2fc1d44e32e58c5e8930f61ac31bf68acef97718e04aadefd8e11a618c1d8071da33c5986f124c18a50cf01e1f46584307a0ec1482303e15a164188892f65bcb28630ba15cb195d1ca34c5287b0e210c1e81123c0d8bf17cd5)
(k 8 34 0x6484903e02cd50e220c1598919e5ec438cb18e2cc548810ea1cc348630322d42b85308a08c1ce3b4bf42283cf49dd102324628890f21642b8110d55dcf79eb0fa05c8d30ca324638c50d20c40e8052c4d508f19231c588630c21740e8150b5839062768c70d20f45880d0be12c548911061fc2781b32cbf3d6654bd8e093306d26618c2e88f11a21c168830ca13c08b9256b220d50ad67d10a0d40a78cb59a33825f8cf3fe7b4f29cb38e2d4cb87b11e2043a8716ec5eada2dabe819d2b4e50e61bc2c85707239c768f10cb0b2144a36450c9cb38e5945e8810ea0945a8c13dab89d918932a5941f93b09a0dc5e8930fa274bb9711a62043d85f0b215c1c8351da3955d2c63842fc8b8f510e1ec3a85b0aa1241982718e094b28f10a2284648a51462743e8590ae08c6b82fc378570aa0f40b80b00eb28ed16a2b45289d11612c229aa38583))
(k 8 46 0x2f4608431c22944c8951021d4388610b2114ae83f0761bb3541e2224418670c62d8870da1841d97a284fc9c532a5e4998a50ae1145695d30e2e44986f1821421241a81b02a32c548810b20f40f81d2be384ed00b90e35c288c515224c3a8730da1842c85707e0ec1c83504202c029ca024b52dd9ceba9c70d51c22a4528810ea1bc26a762ea0c101aa997a714e1881382694d188d32260cbc971176224af8872ee39c728af17e2cc4a891564304b28e51ea20437b3a0d70d51362043d8750e61a42c88702a518f513a244468b695d13a1c4348a112e2544688102a58aa66fcd28a533a3ec5f8b315e60cd197b2e2c496333ab2b0e86d0ba154066fc708231662bc3c8730c602cd8a0b412814f29e33ba6ec2a9a536e0ecd79a9316624bb95f0f619c998f51722b4288452c660cd55fcbe917))))))))
(br 122
(br 170
(br 123
(k 9 76 0x2d646946688810864ec1e8af1161bc3485909e1340e8114e45581914a27c3f8790ca1442599e01e4bb09a10c10a726b9752de5a41b93b04a34c648751721a45b8ab14a22c4285906a0915ac0c86309a1241b81f02e04c30a2ec0c8a50c607c0bb8612e0ac1180700a0912359935a874c281938213a694ca8ab13e1fc0c81506ab68d302ec68b938a1343c869316cca2544686508a0f41a82d049f93ee7ccf89e53c2764e29a52fe0643f8ab00665c1189f10a1842e81d0d214423985009aced69c109a07c5c9cd13610c0b85b86b0ca11c2181705e0b40e81957cd8995176cf9614e4b184eaf65d4648b085102ea096f2d2044668452fca985ac0f8130332b59223797b2d25d4269611920245c84512e11c1581f02657d6735610c0883699a2be9d97e63ca98890f616d3328e0bb344a093314a1fc2784d07e08413c4888d4125a46484d0ca114218170225f9751a62e43a8369610ca1041e81d01a014cd4dcd52e22d4548a708f2825acf598f2ee5bcb295328e2243e87b0ea19c2d8570528b97d26228443883)
(br 102
(k 9 44 0x5f9332a651c3d87505238a324d31b46b9e53c2764d29952b6034029991762742a64cc4cd5738a2ec628792fe824349ad2c629c15e0740490245c1b8110fa3145d83514e1e43485502a034008595d4f48d53b4f09bd2ca5846b8b310a658e515208934c2aeb589b072034019ae6e4b68bb15632c4e83d2f645c6a8c52dc5081123687d0de18c2f81d01a014d504f9ae6497d1565cca996f1ca32c6288f0d33b498a363440a2b79772ae4cc5089d0fe1ec3c86b0ca11c1b8191da32cb584b0ed45c648a31aa1b43183364daae2dc4988f0ce18c2f857096104078c6ad610c0d9ae2d65786584105e0ac9bace5ccb28cf2045580f00222c3a85d02a55ccb8bb0b60cc5082d13a19c048430fe1ac348650aa1041b82b01a1da2d44e86703e1fc3e87b0d62ecf89ed3d2654329cd38a594b08af14224c378630a203c0093e58c8b8a306a07b136074812ae7a4f09cd38a694c88432e6594b19610ce0340086308e0d41580f35ce886d19e3554109f06a0ec3f8ed0ca11c0c8d51421e4368330d606c0a8cf19220c3184b4ecbd91b024902784e99b31166acb79771762ac4788710a11b0d619c2584904e07c3f81d02e0540280304a6aa765982dd7b3265f4ab8a11161943185d07e0f41982d03e0440785b83d0368d8cf2764cc988ed1a624c4384351cf3)
(br 95
(br 141
(k 7 49 0xa309207c1f91a26cd289713e2dc0c85108e24c2701200c5b97b2e62ac0f89f136134239655b50b9c51961a4c29752c610c0b88b0961e41672c6688670462ac218b71661343f86912e1e49d37a68c6589f2ead681d80133617c018bb14a1dc0c811c9159cd29a312e134ab8b705b9462ec13aaf9690be04c5b8ab344ff9a503a468b903e05d3b354276469a67542297d2f25c4b79612623945a8a914e2844788710620408917)
(br 156
(k 8 46 0x6991e1b4ed9bd1662442f84903a06c0a8234cf2645597f2ee584998af10a2da0f41682103202c0af2643c8730d2174258490760940e9da31a3b44d87f0c65d4b18b305a0644285109a1241081f03a045ad0860dc6d354204cb0c684b04607c0e81501a02406d185bd06b2d62ec4b9af116694b982301ac6a25432784d59a32be07c5c87703a1448d0862bd029e538258c6583d0226a9a218a0740d8030025b4ce9632c255c2988f0de0543285104607c068051766accb9952be1dc8d26e074578470860f40c89b345079e53b2714d19411a6264548830226b9850368b58bb2b60de07c0685dca324d6738a32c2181e891076459a509114a0f4358976fcd10d25047684d18d11a2140c8512641b4c295b1962ec5289911a214ab8730c210c1e81b00a3c9aa764ce97916a20c4088717229c508710ca2a49d0590620941181d05a91a1fc3184304a678a90d23145089f1361c44c88710605c288d70225b8e5)
(k 9 59 0x2d45288b0ce17c2782112e33c1b9cd33a6444f89b086184239da04e4e99522e2654131a70cdb9992d23245b99677cde97b2ee594b08b31222143488d0e61bc208d31a2314548930da0f49b8d70bb2821cc078972fe282df95b19e32c3284502e04406f6141f98904a074028315048b83d1a6234399992ae768b08650a60ac0b81108a24c23d4122c21859d370d26b4b495b804b296d15f2d66acca88d2f604c0597f2d22cc398af1a22ea55c6581f32e6542893715e5fcb48d116608c6489711a1cc0880b01224826c0b81157dad3d268c2e6c48f38c915e02d6b3161cc6243f2f625c5acc59690f20455b19668ccb96f59c2182c20740d81762c5d89b03e66c2c8432ae32c4f8116243296b2b645a662d632c268b916618c1b82d04a05cb68112dcd50cb26e2bc51847192314398d716624c3786d0ca1041ea625e45080e6cc9cd35e6ac9b8b71161a4d19632be2e44c86707a08c0f87f3b227c268490e202c3b8d318d10ad6a17422694a08790a20741446356126e1841081b12e56c3f9410631221dc348510f201c0daae84ce19a516e4e96b0b089f35a26ca32be1fc3889934a58ca08790ee1442683d06608c0f81d0164dc6641f8052ce25c3f81d26e56cab9cd34a1a49d42e7645c8d61140b81116b3666bccd9371a61fc0980b2ae769aa754be9792e22d4438810de394548a714220d3b)))
(br 179
(br 60
(k 8 35 0x55c6293303a46c5d8691222142883d0722a56d14a2844c87d13a0dcbe8798b48990ce184238150fa1b43485505e085751262444686f08246c9d97f2f657c2944e89911a2243e84d08a1d4388690c20342c84102a9c815ec2aea6aa032b609c26209c129a69b9570a72a4ed0998a513a5843b97b2ca58caf9572361fc468650c66a8a714224c43a2e1aa36a726c4d799b32a5d4b487526e45c2a95b2fa5040e8cb14e1cc328031027e4698a10860dc988b586906a504988371a6284448630aa0c45a9370ca10c0b8113cc5d8be952184266b69926b8e5)
(k 9 52 0x22e0dc1682b04a05c088366ba87b0ca17c0484587f4ccfd9b70aa6595b11a1b49d8930de0dc17867a1b41e1dc1e8253fa7ecf89d138668caf9573be264178012b65ac9d93317624c3d86f0be1742984d06e235392d4cc87d0ea2760dc1299246d019371522842181ac368650c22242782f04206c0a94e56c3984b19225c9891b0b654c129371664ec458cf33e14e5bced8af0de094b734c348228af19e57cd106bc7d32cbb86926624c3991b1521ec5c8770ca10c9b83739402399e46a76784a98a10b6264428610ce324ff9cf30a5c4b097f02646c5487313a1245d8b90fa2443b8370629e6794b08730a66dd0ba1141674cb880b17603ccf43a704248190d225c5c84b15e689852ea1dc33825192284488872ccbe81161ac348670b614c238410360540980329ccf504ed99f2ee1fcad87522e4cc98850415ca089d0ee124198124b529c57a193ea674cc8030ea19c3084d08e2e4810fa0dc6289102a769850d22a4f09d137a594b08b310a164689961ec9b82d64787b0ee1d4158153cc3f8bb0ce1840c89712214c2d65b40c85d322584a98cb04a2844787f0221a42683b1269c8c541673c539c13665d4d699b32a2dc5d9852fa5c4b49170ca034a099e76c9b816d33cd10ba0d45b8970fa18c5d9e13ca66c9b9fd366654a091b1321fc3a87b09a1241d837234d503a8fe2bc9891b0b6649ae51963))
(k 8 40 0x2cc6d0bf9e6688b9032044b68532b654c8b9332621cc678a110615406d2356b2ca6750ba113b2654bc8cb0f2044b8864ada504c28c7b5a6b97d0810d71b43e86f1325f452aea1962da224bb87d2e211c5c9570ce1840a8c905796a3254143e744bd873082133614d51852ec37aea784ca93b1522844e89311a1ec799da11ea099e5aa1f3be1cc208150da29ccc94708e1f45086f0860da6995316e2a4498212620b53b5371661a42fa679caba9e93c2654b2961276274468d121cb1875)))))
(br 182
(br 159
(k 8 40 0xcb4e467c4b8af0e21bc2c80b06d0b215c2a84f07e0dc1881f02e8d98d3d212cd53926f4dd9b532e654b48c92fe5c4b78f316629c5188b10e02a86b234418124cb17646ccd12e1e4c287735cb78ad11621437841146c898537a0dcda9af1762b43d86f2fe1d40c9ab3465bcb195f2821dc2c85108a10c1282303e074038bd354438710bb3525dcb784d1721046588b3da1941e8a90b215a66813a6ab22688a710e5f8354d731687d02a033da76cd49a72ee5c43796f2ca2cc5a8ad15229c438830820f4f75841ae8da8e0cb57c8d8b511a1cc3685705e0a4598ad15229c5086f1ee22c219e216912e46c2f99330e60cb886f0b61541b82903e3255f2f25bc5088b1e62a45187b0ae769cd)
(br 156
(k 9 56 0x32c4e9a30a2204389f53022cc568751a65e47687716e184188a11121144386f0ce18c118598a911213c4e87b0ce1941b83103a15c218cb0de5e45b84510e2043b8750c61642884706608c0fad615a2743886d08a10c178230221e45b8a110a1cc3783f0522ccbd8770ba14c2884703a034f117f08e0f4768b745a34c328b91521ec3b87502a1bc2c84303a2fc06b124cd6739a72ce29a732a5dcb989f13620c5d8a10fe0645a8473362f505a033ce60499865062274a310a84ce79af35668c4d9832f61bc8d9772c65845c8ad1521ec3b84307a07c0e80d0138152f4d30a205f1ac2d62bc4d8730d218c0597ee38cb0ce2b45e88b17516cb08d32ae15d0a9910f612c1ae67841076154598370622fd673566a82117545e9022a4bf3b43a8450460578da0c4c88bb15216425b0a584bb8230ea34c0e8b90e22d43d8431da6bcd299d2f2204ab8a111a1947909b05234d079c5322614b09650e21d4c187915210c688a10fe1b41d90ead83b4cb06a0cb15e2a4438830e218c2884f096ad8b514233c3543f8373b4fb9610465f8f130e1e4e099331e634bf96316e23c3aabe6b45586a8f30d234c068b71061c42a85119e29c4d89711e1ec3b8750b615c2281d0b50c216c208890de1540686d2ca3cc5b8ab13625c458830ee1d43486708e0c40d87b58c7883d38621d4128e0bf14621c41871584f7)
(k 8 53 0x1ae1bc4686d0c60a44f89b10e20c3984305fa665ecb79ad2d229c438324229963b45681d13329c178b72de87d07a032ee1cc3784305208567436714d58ab13627ce59a71ee20c3b9735d4d489d2f65acb886d54cb289707b0c20f41681501a03a3dc5d8ad1722ac358470820ecc789d0f61dc3284b08a10c1e82d5843a86d066354b79650f2b19c11420cf58cf3504e68cf9e13b671c8b8670966bccd97b2f25a4b38a91a22d45089311a21c3986f0da18c2484307a0ec1a82903605c0a80b56c02d84f09211c1a81b02eba996adabe5fc2acad8f11da2c4538a11125ed470438790be14c2884107e0b44183906603c0680727cb09e738269ccd97b2c65bc5b8ab11657d1b06a9772c63443183f07aad8cb1e65fcbd96b2ca28c32d6717e2dd57)))
(br 178
(br 152
(k 7 41 0x8b8830ee1cc3084704e0540580335d1b1127a4129d92f658c528b5a826bcd689f316614bb8ab12e1f43c83d0326ab98b0465a4bd0d21442483902a0354141a7a4ca8a50ae14cc68c513e1e43b87132cd28931e65f4ad99d2fe5e47b8af)
(br 173
(k 6 26 0x6a95f2f65ccb496110e20c2280d2361ec578e54e4369b90ea174659c53025843e8d70ca22422969192104ab97a2d4e68ba88d05a224408750921142183d03a2540680554cb18cc99a5f4b8917)
(br 177
(k 0 0 0x0)
(br 180
(k 0 0 0x0)
(br 230
(k 0 0 0x0)
(br 185
(k 7 46 0x46c19d1fc5d84703a61c0084132a63c5382b13625c2d85909632d8d19a1e53f2be5e49ca1942e8447b9a53065fc3a86f35c5c84d2ea35a6d4d49832ea4e4518c50f21d4358650aa6a849584c58ab2f608d85330e1040999522e1ec378470426ba2543285d089f73e67acda98b2f25d443849584c297b0765bc728c51722c4558a50f21d42eaa666cc497d)
(k 9 54 0x9f97105a7d4f79b330a21c248d31321c4c19811ee2ac368350cd46cc597d12e55cba8b711b2a61dc7987918a2bc438752ea9c93b31257c5d87b2f618115201cd887728c5f85108a07c3dcb50866348b9750fe17abd96f10e1245acd109912e9d85bc9c831042064b50da3544a87b0ee1d434861086094ba80900a6991b31233e4ec62867b2e22c0887d0a21bc079913065ac388470160048d8e512e1dc3c84b08a0fc1e8370560944a8bf33618c219bb4ecff9932ea1eccf98f1ae32d9d0d216e09c0b809051b7a5849d97b01629cf08a512a2242e84517b14ece8f11220942aa821832fd1b2f40f23144487d0de0940c817022ce9831521dc3a8690ca135393022c25c4728a533a6544b82f00e64c3d98f30609c658b10698f30222a42b8b114a204288170fa1ac3184f08629c1f8194ec728cb0f64c8312d78770760a40b81117a1642984b08a0dc1982b032598cb1521c42383f3c4c097522e35d8d04ecf10c2824ba87518a25cfd8631461eccf9610ee45c3e96e35c3c84702e46cc79810cd0f22943387732d7d55cdc82d47887d0f61d40297a344cc9870d21742c80d1521541898541a7ecf48c50e215c2984104e0540984585d0b615c2a84706209c8d422294da9891ca2e43c87754c32c1acbf30e5f4bd91757d6713b0f316b1ee11c048970b61b42b8530bd31a6a87108a22e14d1b2de1e4378490490121320b41482504202c038050021558d3cd3f3065ec6942a8530a21242284107a0640aa72b08784bd394af9b9316614be975156bf833a9c9ad30e614c09772e257c7b8c912604d671ae2ec588af0d26944184d8652a62e4588a514622c418690329fa0d37266cca991316624ba91b22e3cc558790ee15c2985102a00579)))))))
(br 104
(k 0 0 0x0)
(br 159
(k 0 0 0x0)
(br 194
(k 8 59 0x698790e618c29849052055530fe1a40d9aa32cb885516a2a4538a11ca25c438851060d41282100e2ce679f9346674cb8b317e60cbf86986b85b05206c6586d0426d4678c508228c314d52365ecbc8832b686d531535acb886b8cf17e2bc538a112e2d44191b04eb48b32f42b85103781702a33c8b8a91422642582154ced2deba9b12622a6b19f53d271ce19951e62744887502f61a42c8450860f40088b2a60dc1a83304a25d6719635cc1883062ba99531215c2881913aa08c503dcad0ae144188195d4b88834dce481e41b8310421b40ca829c9812fe5e4b191b31a2a4ad88558419f4dd6957c9d9c1)
(br 152
(k 7 53 0x6b839032334798f117d2d410aea7a4e39c13521dccb987142154bd8a513a2443788d0ea194768c5ad660c9b91712a1cc368ad2fc2d85906e0a4b785707a0cc1880d00632c3d85514e22478877146734e585138a69c5287133a60c7989f13620c1541c81d5cc3286582912a2f4398710d26b9b519b4dc998a92eeab95b3c270cbc8af0ad8655d4d59a32de2bc5589d1262443a8ed51c66d8d37254c7b91b)
(br 173
(k 7 47 0x19e39437a1ae21c398633921546a8af2ce674698cf1662b4529611e22d42a6679465ec2297a58c3b8710ae1444a8150920f41d82d042034b517e5ec9b86d0ce184238430823541a83101e665009bd0fa1a4029a533a5fc3c8713b53919a6c4b89171391e23145289751cbe8b10a12f65cc4183d0625e4b596733658c5d93317222c298bf14a28c3c8cf196b48bb88309e1241a86a8cf5a4b59670f23946588155cb7aea2d29d89d)
(br 163
(k 5 26 0xb99753122744c8970ee1d43986b0e21942983d0728d9ae7d4db9a710657ca98cf27624c48887)
(br 190
(k 9 46 0x2c42c84b22e1ec3b8750c204ede733c8b8f113a1d42a8b314e094cf1722843a8630ba10c1e8370660841d42e8570a20dc1981334c4b96e1ed6732620c3b8d738a1944dc2d4cf0ee2ccf32eeab8ab356694d18f715e05f9ae5bac20a52de1ec2d84133e2442484507e0a41197a624b59950ae1e4664518b30f20a41c80516a624348ad3c677cde9b532a2ec5c85107e1e22ec478570121445c84d07e0a46108e6787702700e21c3d8770ae13c1482302e11d1735a68cc597715e09d0e21242283f66cc59770965ac8b8b30ee2bcf30a3584e68ab32d41236634c097f18a5e42ea16336e10c19a762c46b8510ee8543899931a60c3a84d06515a31452847312e0869a6e45d5730e5ec5789306997ab091b59c0bd66cbd9770e65bc4f88326e45c558a11260b54165c33da30bd62c3b57f2f2604b58f70f2b48584c798d2eeb398b0b65fcb787318a29c419ad13668cc989f26e694c39812f65e47b8bb1562a449a662c2af9b9)
(br 160
(k 9 41 0x5842483d032035616eccda0330e24c3b8730da0bcbd8570aa1441aace00eb6263c369832ee3cc308510725a561272224418590aac596f13e1aa25c438851061bc288191021ec188790ee1c4348570aa1241e83906a999c533e664c496b1622947280922243d85909a0a4068550d25e8990da1742883559c2baa62841b41481497e3cc3d8af1420f4438773b42842244b8790ee1a42a8253b4438732c2764dd9ab34e694558d3106c88f10510f20f41498f2722141281535a0e41a80d0e234cd39a53062ac4d8871061dc2bb3a05699621c188790ee1cc368590ae1542183f01a0e41a82165c6d44b8650a2134218050158822844a84507a22c239cf0de10c1b865ccf1e20dc5b8890de0842386b6d43295309afd865ac21e42983c8096443344a8390fa1b41b8690ca1741a85507a2c4268470421e40484367c17a0340285732c598b90f21b42985107e0e4272661dcb798f0f605912e1e432843162658bd0e65bc508770de154108664cf3e277c3e87116a2cc3987b0f21dc3785108e4cd6b2c25ec8f59cc197755c06d0aa0f5b53222cc3d8af1422643985959c1543899932663c9c879674ca8b10725b53b42a85109a0f41a815624ec9c53f2394558655cce683540099a224438830f21dc398710c60f4128e50de1a41a85906e0740af05203c0480135d3915621c209691e22e4588ad1461b4734ce99730e60c4b81b2de4e4998af1461341e82a8cd584d51ca294bd3121aa76971142162214418590967981ed9b55d37)
(k 7 42 0xb4b166986a9ae84c3b87335e8850a8a11020d4d488710615c3dc9c85709ab09333665e4678cb3365c4b595723645c728a50728a90ca0dc188292542e8810c21141e8310123c4bb9372662e454859096124148692c25e8770ae0f61242284107a0c4148273b4b1a7286caf9712ae45c588da87319e5e56959cbd8584548411561c4288570760840a80700ac68ed1362144187900fe5dabe6ba6e55c8b8871ca2c57354cd296f1e62cc57897))))))))))))
(br 118
(br 170
(br 95
(br 156
(k 9 33 0xb2cc8410212820970a209c1b91e348e70622ecbf8cfae62e4e5069574744c68e698d1ce21c4081f0d56241bcb52821022d44c8492820857d67c3540c8992fac88b980400818ae7821afa479c92e65e43f8772f678cdb97710605430c9996d0fe45c558a50c6144679736ed0d9c114e2fa5cc638ab13e2544487726422ca33860cf2641782501e02c048be579173160343484f08609c1080b34a5b4c69632ba34c678c714e28c4c84b03a044248b518265baa7a40b1b9e9b91e5fc5fcd514e16a354558a70626599512628dad03549d26e2a5993ce794da9b132a6245397719e03c049790f22e41e5172f61a633cc68a91ce2d40d4e51632beea853a6eba8ab98b14a57ca08ab0fe08c068bb04e9aab597d157394d5917072b323048b95d32c9bb3e7a4112bf86d57cd89a30c6004e28bb07a094048b90565b4cf99732a39c259371a633c0f98918e6a8c1146d6b7e6a8213aa74ce69a30f2674be8c112e66cbb93317226c3281315e18cbf9e93ba09d05e0740d817186134008cf0222d4159aa2ec5c8a912620c408710ded68e7452025274528cf1761341080116a1dc0f8af1261b4328530960b45c82b022024e53b629c698870e700a18c729772fe58c69ab69d8634bf9573326448b8690626581501c83891e294c331645c12e528470860c41181533c9d85d082728a914e2fe2e45783f08e2544988d0621a41c85d0921041b82f28c4c85a811304031234cf0d284d009772662ec5387715e1942c849314504c70b513219c2e843096624ce98b2ee06c4b8a7062074658c12ba17c0a8c734c6e4ab9411ca30c24b121e420ac67a444a254126349999f3de764b98cb35e0849d8c504d1a632d772be68cb58a308e0951a42c83518d1460f405b726249d35567)
(br 106
(k 9 35 0x47abe65c638c50a205c5798b14a614b48b9156194099b51766ec6484b2ee784e09e90219365dc678578310360248b37e71d0a9e138239c5d96d0c91762e4b181118621b184479ab0ce2bc219632ae30c188b51acb9ad611ac4a822be55c5c9ef2c613444afe45c3564dc638bb17227c498730820ec11865026615b10d784305605c069324dc738e518e30c558930e61740580908a5b460b127f41143c8730de1b41f8c10a210410aae1ca0459b32a30a1ac0f80f01639c3283501232c0e8c91561442289707ea082becc9570f21b4089db19631cc5ace83cf09c52de5a439817282b58608ba97b38eafa113fa7d4f09b72de39c629572828245a4ab84c9e114625418817316cc8c75ac59d099e733604d049f539a68ced96d32a504738c715626c4b9370e6e082741782b57ce199531627cb781116a68cb49371ce144638c514617c3c81f6b5bf3d29984781f02e01c6701e618cf0c665d07a0b3562d4259e1396714b48ab0e632a2944a8b90f2074b49771561349987362cb184a95f28234c5c8b503a22c3986302613c1181755c1fa013a6734d99ad1ce26c4b937044b32af98656cb485d1722d4299c5412314d999726e04cab8a30960c40f8b1813156ca9e93ce66c608bb1320cc84e07e19c5dabe87dbf416104f49691725accd8c67fccf862cb395b03e314608b50d2134248170220bc1681b0322bc4c80f002d7aee2f6394b18c108a04ce75fd3b)
(k 9 41 0x2e22a4b18b50a606c4988f0220de76cb49631722644b85103a0344481b0ee1c4318450a911e02ceb97b1720453b3c25e4648b51463366789d2beab8314cd5d4f687308639cb996d22e31c238438af93b0920145089d11203557146324f69dd3321c4228c71322d44b8770e619d330294278193344486702a18c1d81b5c4ae81708a31c0889916a1dc388691a625c678af14e1cc25a626b403290e6185293e9999b2ee5a4b195d22e34c678630960be3341c54116a2bc6c46484705e044508691242d4348a530ae296322eb58c11320f458cdf96d3826ccd79ab322694b898513625c1d82b0268b9710260ecdf9ab13668cc585d02a614b98bb10614c0d8272da73460a2d0be02c1f8ab3325a4d28af0629995f624332cf83502a02c668b515e2642f8532ce57c8b97306206c349574166ccd79a312ebf9ad14e14a3044c88b0fe11c138230be12c248a3062102124d28a118229c188a33340d46b457a234227c4359fb37e28cd296b14e14c2783104e5b54131626cbf85f22e33c608992d25a8c4abe6dc64aea0cc83ba82cf99116a614698af0ce18c1d80b2ce5bcb496322e0f4348c95ac4d823c9f5fce99cd3865dc624389713aa7344b81b02e04cd79b333628c349772c6574678c913614c2582f03e619ad34a29d312f265895)))
(br 179
(k 9 54 0x15e5fcb89171c22ec4a8830de1e630cc998d1c231c0c8b512e1f43784704604c0699e2243a8493ce2ec3f9f93ca78cee9db3866fcd69a33225fcb689927623c3386506e34c49a7209c81101267a76704ba9893265dcb48cd12a1d46389d026cb91b29c29cb59631ca2a4438830fe1842684b0560948db0a11e5cc1382503a0543faa65bc2de8da621861ac328649972e25b4988a312e24c3e86b0122e4328550a60b514623c4486b0ce459cf38e674c893118e1a41181300a679e66dc66a8257c99a2716f14e6bc618c108a25c3d96d0cf06312255c6985706edf9f93123945d84704a03c048653466d51097d2de724648110f32ae54c9886105631c028a11862e4438690ba16c2798906e00a038b36d78b9225753b6704b88bb5cc3ba826dcbf95f2b61413326fcd996908e06c0780514607c4e8111221742693105662c4c9892fa3244b8c511615460b1e22ebf9fb3ba724c89712b654c2d857096024b78bb2be2ea2741c4238670960dc8718616c7286a98904e284a98610ba2e41096f13a11c21837056035172fa2ec048288ca664028a361461421c0287f06e0ac088096ec7736e67d3309d13254c0886507218cc595b14245c728671923142a8c310612c138071175bc62cba99e6dc8d8c1312cb833c5183118231c4e8990f61d4318530920dc218dd80d2bac791b00a1dcbf8204b51ca1a4608990fa10caf224e497d1c211c1281101e02402723d97195108c53d2624af8bb1d51ca6350f98b18a0941080d1c9574b19972ae2ba679531826646a83718f31246c25837186518055cd3932c0c50766a8a7614e38912ae54c728831824e4b88c904e09537)
(br 102
(k 9 43 0xc309e5fc4e9170763167a40d8152be144358630769996327631c5d4a728e28c50827d57386704b788d0ca18cf39471923142899512a46c3e83b2fe5f4b193b13aad96b2ba3842883d0f613c169c134664ccd99923655c0d8691863040a80b32c699df1522343797b12a104638870da05d03aba9572623145c87516a2744087d0c214c1e83b15632c0a9e138220c8d8a91e628c438630a206c5793658ca393b19e0bd91e2944e89511a20c1a83103a4dc3785108205c0a9c767c04f9aa1f4438830d61541e8315d59f1962343293138e55c8b85102a4d9e33ae5f43381b0af6bc9d8631c11761a42f8b90a604c0393b2ee2d45497b12a1f4368630ba0d41882b02ebf96307633c70ab618e2e40b86f29dbb01e0c79ad076624d53824c4628b914606ca98871021f41e91b0c64d8830d33cc1a91736e6ccbb8a71c2392674d99992fa384268c314222c3483b0222941a81501e2a62d2224528a12fa3049f0fe1440d8150491aa638e14ccb191b1a629ccb2760c2224cf65c1751754ccab91b05667c628a331cbf91736e1541ac5588b1421f43285b0aa1441582957ca982ea62304cb43633c5488d0de2825383480d51d73)
(k 9 47 0x3289b1420c4bc9772e24c4278c926632cda87f35a634c58e11e60cf14a2643f87102a27c558a712a20c3d94662d0fa0735e68cbd8e11e61cc36845086104119371ca1e4b185903a34c3782bcd535a45c9998b2f21bc628b51062042a8450125a46491b1e628c1462643b8a52541d88f1061f4318311e61742a82904e0840d8070060047914e854be9711423046eccb26cd580f01985d09a0dc0382f02a004cb0420741f40b85a8e712618c2583500e2848d8ab1321fc208790d2479ad14e68cbc8f31ca34c3981d03605467d3735e5bc2c8ee31263cbd99318a25cbf8772fa5e4b896d22e51c8d8cb1822841482704201c0180111e74cd1936cb80d50ba12c23835032c8912124ae9991421c41281131a5e4c48af0de185373665ac8b8830cb14230c5c8691320ec1a88f2ba2a4538930e61bc3d86d082044a323633c10b0a0c750462847022014cb0ee5197f2fa5a4798a90f62ec1089b0e65ec3786d0820acab93343681cd785908608c0f81d2c65bc739471ca1140debf8cf0e616c248430760d40980d2dead9ab34657d7307a027da505e16aa0b2e1a4678af0d61ec4ccee9912ee5c4ae85d1ca34c4c8670aa1a48bb5e13e07c08ab65f45d8728c90ce56c5188b0aa11c5089f1861a49b1d5099036b997d3665dcb48f31a618c325972ba1a47732c06cdd98246d0f9df36e5e4738a912a24c3986f0da10c2082496307f11e19c3185506603c3b8cf2be27c348bc8431a658c5d89516a12472ab6ea8658cf13e2544986d0ce18c2e84b086458b186709612411afa1cc37a720d3504519e33b62e4218bb0d26b4d29912ee5743684130a5e4b49171822bc3b89f1322544988329c1ca0ec1881b02aad8ab12e1fcafa8e27258c5285a8a112e22c4187d0d61441d83103603cc12be55d3721d75))))
(br 174
(br 155
(k 8 43 0xbab3e28263a153d279cf09c1366634c48690ca0d4629693fa71ce195b2762744689115b31c9d9311721fc358491ca0a44689317a13c4d82710e1cc7395a3845089d342664af86519a1b42b85106e0cc188230062a613c638970e2244c10b22e2254318c917229c4984f13a21c3982918e2ea2fa62871304c68591322826a95f0ad1923345c89b0a21b41181f006214398630b20cc6a97b4ecbf3c2ab88318911a1cc3386335a5e4698c12fa29c2b8552a63845686d0c21741a8b184d08a34c639570ae0f418a826cc4882104489d0e2085411061a62f42884d07a0941081f5d5099c331a5fc4885518a5e4af95b27e0c46089959cf0a721410ee1bc2783f042194a72ae4e42d8251aa2ac4e97f0fe1cc3085309a12c1381718e694b893f26269c608b9106334f3)
(br 152
(k 6 35 0x5acbf32c3a8730de1942d839042a08a733a61c7989312215c2a84d07a59cd28c932a604bf97d2f256c8b86d1ce264628c1)
(k 9 40 0x18a3945786d0b209c4a97e18b1161cc2583f0760d40997e6a9fb3ee61cb18911021ec3a85b0ae154218230420950be4f89712205c398630b21441881b17f10a2443886d0ca16c0b8011ce6a83d076a384598311221c3d83f0e61ac319170be16c298310860f41d81746c2fc834366ac70805edd8254318590920f40284d694beaea4ed473fe7b4569e9382684c096b17624c418cf97e5bc4898b23c19a47aa65cc005c1c83167c458770e619c3183b0165f8e7354698e540a78cd58cf0b615c11818d7b09231409a1d40e8150163c87119e13c1e81b032cf9771a62045e88b5d5a544e8850895315a1847086d4e404f2fc5e89b07a0744885b0ae07c3d87508a08c1081b01a10d9f32cc29925a4af9e50ae7ecd48bd2f221cc296f2c63844885504205c79a0f10246c3d8750b61851922243585903e0740d811236cd97f11e22cb785517a2242d83f03e57c678cd5a49ca7e81cc698102bcc90b60b4b585506e0d41588f4fcd536658c2b99663cbd97522e394698c718636a5e4408710ce18c3085109a0cc168231320357d30e18e29c2697b16f14e1441c82f03e045853d271cc39690da10c138cd0de0140c48790aecd86342e19d7532c9ca0938e58c850cd1541e6c48ca18e16c25825176334488830ca1242280d254f398311a15e23cb7a1f42674cb19571862243883519e0dc0e81dc2e84507e07c0d91632cb48379765f987306154d5055c6a86707e0ec158112f6569831a61641b8332fcb18510322741e8e1386664c38cd0f615c1882115e1d42a9caa0835a19c3184f3cd9d32a7fcee9db3a671cc19812fa4fc5c8cd13a30c4487f0ea16c3486507a2f42f431859062ab8628e51762e45785904e254368cd95f354bc8831021aa3044c8890c69c9852fcb1821cd346d3b1571792fc418750864e4c48e10e215cc297f2f6204ba96d2c646c3d9171ca32c63ab6b38ab)))
(br 157
(k 0 0 0x0)
(br 182
(k 9 65 0x4cc0cf11e1dc328510960dc18ace658cf99156c3d81528cf09ab34e2acb996308634c18c2b85304e24c6784b1922ec4f88d0de10c198290bab76ad97b1565cc4e8d50ce664cd15239c3981e9e90fa19c3085d0a21144882d0820743c8d50288bd16a704f48c12fcbd8910bf60c2a4790f61822a44887d0f61841e81d11a1e5670463542282c85a8350fa1cc3886f0c61a43385f06e1842c85708e10c1680f0a21041e831332ba90ead855c628bd1222243e87b0ea16c2b8550a2114218230360455b1e65cd630ad97e07907a0bd79112015752fe5f4b191712219c308d50feaf9ad1569c81920ac1281101201c02ac66582c705996568570a20b45198543664410aea79ce39c13525f4bb8552e24cc988770ca5ad6741e7f4f49832f62a44e8931222343782907b2f63cc4e89111a22c3383105201c02a72354c69c538661c4d8732365ccf09cd34a68cce8e715e27d41002933ca316a1d43384f1a62e457897122234458890f61140195a10c1e83304607c3289b3d679ce39c32fa6fcd59a3036054af9732c64c44e81d1923540f21a40986109e11c2083d03a03dcf0fa18c062ab8490860cc1581d01a024c137e16a449731922741d81b0453549899a1dc3346781320d5b3926d4d698f2fe5dcb79412663cc5587f51c09d3555f3520445388d0fa154da9a332e204ca9871823146497f2f25bc798a30f615d3f)
(br 155
(k 8 36 0x7285f0ae14c1e83506201401a82ab9713ea6acd6a825bc3e87b0b61542380933e1d4c798d2ee5c4998a10ae05d67352664ca9872f21dcaf8c515e20c312ea8c188f0e61c43185f0ae154278ea9a677cb98831c23143942483b06a0c41081b00a3d87d17a9c9b1049664be96f19a5c55b3266141aa63863c478230366a8ab152224398550a61aa18c3084727c708a711620c1d8e70ae4a8cdaae09c669d93325c450aa61ca4c8c49531762bc6a8b91561c42097115220cc1053ac67997f)
(br 85
(k 0 0 0x0)
(br 185
(k 8 39 0xc8bda1ec3085104a07c0c8368951aa1bcc70660a41382503202d574360ad0f9f73ea1ecb7ac67641e59d0ea6a4ca9812f246c628c115e26446c3085b0b215cc485504a08c3aab6734c397f0c30f218c2f81d09a0ac138230260440680b1aa1f43085d0b215428abe634c29170282678c71121d41495f1822e43d8770ba0dc029961642582b59c4da1b3966c4d59a730e654bd8e70e6334b7aa60eeb48af98931661cc29830de28c3d97f0fe55c6696f2d21548b8e71923045085b4cc4e547)
(k 9 46 0xcf32cbd99d3065dc548750e61c43381316c2284335e1640f81d01a014708e51a6054579b71ce3041e8bf1a70fa19c2083121c3cab63321a42f8256946458f02f41081f02acfab6b5819d672d645c7087b0eab1821c5c89f0562f4788e11a6084388c114a22c378150d66043485f0aa09431ab6af97d1e614a354b58a91261b43484b08e09c1082b16a1accb3125f4139bf36e68ccf97b2ee5bc2081b1922ec548951261bc3682f042026ac647841354bf0ea2d63ba2b3261ec2a80917102097e729ad326284ad0724cb33a1ec3786d0aa74d570eadd81466588b0ce09c028596d55330e2bd4117b35a144ce99730e5dc548570aa1d417a08c0f81d12a15c2980d33a61c5c87d0f260c188752d6384698810820d404ab658ca09b32fa3cd392e25bc738af62c12a4788309a1842a84705209c1d83505e0ac0180119e3044b88910219c0a99d37a6dc549893065dc428d32c618c1887910e39c1ea8e051b3259cc598711660c4c9630ce0ecaf8631c2adafe08f0960d40d96351c67d7f14e1e4db9b53666b4d19a132662c418f31761fc15e015b532cbb89302f2fcc798d2d657d690d78770965bc728d304e014268bd32d8501e4138052b408f1ec4a98b14a214bf96328e3842a8cf1822bcbd96a152c886383905a09c108013c426c3a85702234c188cb12e1144385f0663cab69c9b9192332ab9971e6614b7af20e215313e0c4079a30f210ed28553020f6548573163844b9d103d10e0c41280f012384388810c2174088a96645e8c14e4d898522e334648a156cbe97128260c0cb504548990de16c13aceab96f28e3cd33))))))))
(br 114
(br 170
(br 141
(k 9 45 0xb5b1a6a97d10a55cbf3861541494704fa8e224528a90a20e40e8030f61bc2d85307e06c0a811035dbb27ca08693126a9772be2ec2c9c931a668d102444e8870165e43985509e05c03b76618d30b206c0a89712603c458850fa1ec2f82d564318b189d2f63445a8452b22ec488850de18c0d81512ea98830aca8e0b4148cd19622c39863071cd52fd8b10655c5bd7312e57ca996e59c1b41863144987d0f619c3085b0ae154278450520043c91a2941a81902e04458c338610b611c2083705e0ac1381b1b45997f0960c57d3ca74ce09792ee54c658b90c32826bc4193a574358631892ee044a095305235c659b133265cc996b2ca18c229912b22ec4b8b514a074008991126a8d34e401b5cd2ad7f12616a12c8d6344e94110a0649c81119a0f40b8b909a1e42880311285cf19b332e08c0eb165f8bb3d66dcbb9471321ec2d85705206f15f04602c37ace0fc0f97e754ca8b90aa264db97728234c0b8b71761ecc332620c3e8630869d8b98fb17e18cc597f1121ac22a620548093343f8b70e602c5598d16a0bc4f86f0ae0acb31ae5e4af93910218c6889912e2442183f15f19aac93b18b02a0e41381d13e13c618ab10e1bc2384107e04c6b85d82102616a21c6986709e134158210029c81d86708a06c00b5a6ccb89591a22245accb83b336654118970fe19c328c51529d91a0916b55d06980d504448d707a02ccd0a90fe1e40b9750960241a8190260453119d56cbf32632ccf)
(br 156
(br 95
(k 9 52 0x55c1a8970ee164188da124499f13ca784ec9d73a6744e686f0f2694cc995322614ad9591661cc258470863546885f0720740a8cb16e1a4208950363145d8a91122142dc628b315e2243086d0d61945c84b08e0d40c8408650a60fc0e80712e0a91a42883b05e5b9f133656c9b8b90c21b42cc0c94a2bc1945c91e618bb1ad2ae24c048790da1643484d0b51ae2cc5789f13625c319630a60acae89e504529aa20c9d00209d39c188850960dcba81300627cb59672be56c9d8bb1562944b8890f211c1c81d02231211c0381f1c110a4e9aa314438cf3aa6c4b285f44a88910a0dc8f1b4008ba34c594ac8a539a2ac0085cc4f8831020e43c8771a6be8d7104fc8c512a3440da294418630960cc17afa1440844b89b0c612c24847204de9f73e2734269d73a259cfc9d334a56c688bb12a0044495d23c332d69892e612cb595b26e22c3285303a3444f9651a633c368b515e29409831002504d50498d12dc1121e4258410360ddad0625047d8d316a1b432839026004d514a0fe2d5159f93ee7bcf19d73a6744e181537a39ccb95b08e0946280113e2243684d042678ba06d5f4bb95b17627c4486303a1246a8950720c4008652ba34c4b8ce0f22e60e40eaca68cbb8af0d22242395b17618c7110a035ace1e4de9863ec4a88310a1341865283b316104bb95d13e22cac93712621c4182701a004564d11ae0cc7d8d32dc2ae5b9ce2ec318496748d)
(k 8 37 0xe1174d5015c228370566586d5f42e8411a6254428690924384d18a2a444829030c8d2548b8cf03493a6898544a834fd9d73aa6d4d79770da2241b813254b29b119e2e418839002d682904eb5a58c70883102154048f211e63c188e12b64ec1c8b315220c4084715e664c58cf0e6de9752d634c3281702203b8190123cae632cf29e33ba70cdf9bd32224c4785708d195159ad2fe4ec9b858c9d2d6594098fb0e619c2a8472765ec1c81700220c678af06e0c5851a60357d0e08478470860e40892a6b4b195f2762bc498850e62cc7f1410820b4148210026157b44a34cbe84510eaeace7a4ca8c289989f12e24c098890e618c28839056ce81fc528af0e619c318090c2164158192664e8b332a844ea9652a6cca012ea33c0b85b82930a674afafa0c42ce0349bb3e56cbb9752e658c598670c60d40d81517357ddb00d1950a96b1a604559))
(br 106
(br 102
(k 9 42 0xfe5b80104a00c1b81b2fcbd9ad26e51c4f8d70ae01c6bcab95d17215c2984b07606c0c95909f03f0062944e851036034ae8ab81357cbf0ae63c5c87d0861ed3b2e645c659bb0b212c2381d00a13c2183b0660a40db622d65fa17422834fb9e539a214069ad31e32c5c89d12a1ec308570a61440ca660c218c0296b0baba9932a6176054068b31261bc358570d20d4b386334c0f6598d30be1741f83502ea391217b55cba98b2ca2ac5b85289d6f4f28690ca1841681b1672fe56c3191719605c5d8a50be07c0c8d72ea2e43484307a0440b36c5953362e43683d06a04402a662542e95f2b21942ce0ec1a80955d372fc57c1982b01e5ac049952ca4ecacbda54c2b8ac8650a20fc6b81117218cd98352ce0bcc897f0a50ba1641d8ab12605c0388f09a11c2083d05a0440780917218c309675d4a989565c5945f9570c20d429851032b99630348d71721841585d02a34c7b2c622c2584732e62cb295f0c64ec0d8cf1260b45f87d0ae0a4108110a26bdad2ba3c82cc3e86b0760c40c81a99eb993b22e34c2e85704e24c1b88f26e18c2783d0ca044e1)
(k 9 63 0x2343283d06a06429a666b507a090f22244287705209c038030026c5089bd37266cb79631a632c108cf16a1145fc114458470720dc1781300eb386d08607c4d95b07a074ab8315fccb8ab10a76cb9a173822ec3284d03218d890c285313e2342181d275954520850c89333672cde98b2de0ac6742681340e803082b393a694d599b30a56c3386308679418ad6844738359f73ae74c3b9cd37e6d4d998519e2d44b86509a0c4bb95f2ae6f50599b1a62ec3484b18d12e55c038b52ca56c698cf1760c45986d35e07c0e81905f09cfe9e532e58c4284d0960fc1e811d89114fb9b337a61432ace85d088630c4b1a0d65dcd188509a67ccd98b17659c5b8b50c625c3483d30a4eb5a9da0f4127a43c83c98906627c3f82d09a1241180d1631a633c2f84713e1245a9c31762ac268790960acab86737683c739cd2b69d9fb0862bc1e9a507167d0ba113d2794328636c4bf05797e9b81715732e64cad8e71a62643e84b08e0a40bb220012741899122e39c4d8730ca19c1581301634c5789712a0e40ba8254ca38110af8950ca0d40a8113c203c4cb1a19c228c682089101a0049d05a85d9943a70cc29c136a5dc4787903a0369229bbe201491a57cc28a504a2bc2284106a0640887d1c210c188176356b2e62dea3a1919e56ca98cb059d8d2442ac099733265ecb795b08254d9910a1e432817022998d35642557517205d89f0e61942082d05605c0681f10a5f98f07a56c258190b61e514a1736a84507a0b412774de9ab34a55c5c8315ac4c87b0ae044c29631ce0fc4d87d0c610c1482116b0ae1142189f052084038010f25d4ca98d1862e54135a5fca994726e7a55d))
(k 9 54 0x42bb20bc1480900e1a22fc5c9951861dc7d8b51322442282f6c4156709f73e274ce58af34a2244284d0320344f83c8479c2669772e256c5f8294350ca204c307933c6982dccd11215c1e84918a2d45989704a1c4348454c4ae9b730a2e5750ba8d702e3145c8990ee1540d8111366199531e62c7db3a0669c22d43898513e1141da6626c4c8390563ec5c82ac3f8191525cca983902e16c2b85305a0a4008b538e6d4d29a308a6443d9853260dc708b3026b58fb1322e4b19171361dc1598634cae8550a50ee1c4318310be1547d8bb4c4bc9651ae33c4b811624334228310320440387d0a627c4d85f0aa0840d8294c3664f39c70ae7c4c78fb132bf872cb78112ca58c6989f0c615c14ad626c4b8032be0a90d613423843072064068055d45f8624238692fc2498679c2b8d10fa4ea17422835049ef3d66d44183906e0a4138130225d4d899331e35c598650960c40b8071c2999651a65746285532c739372ee0c317213c59ace4dc7087d0f618c2b84305209c08a767a4a38418288b30260044981d2ba1ac318470d215c6884b062314448830ca0d40c8e102e24a114126f43e8110e108214c148c512620c0c8895d5028b90658d32ee4c4b29632be574138d10de1041f82d2760741d94726e27c4988d0ae5b97b1121ac3284b08e0640b8830062e85f99e63c6b99a03b2fc1894cc4f89712218c1387f0ae3442a82d2dc679965e4258b328e4dc2fce72c656c548890d611c85007d5cd67504c496304e2d44581531e5fc248c50aa0e4cb2f65dcb285713e0fc4d95f2b634c4295d28e4ec9b8930f62243184701a39c9955c3986d))))
(br 153
(k 0 0 0x0)
(br 190
(k 9 52 0x1fc7db3e57c699af1661f4338630560645e5570fb5fcc396315e1cc08b4e4bf3061d42f85504e0643d97f2de3c46689712217e9da0b3366442b80119663cc68170d49320de3140c89d12e24c458770d617c2384ede32fc3e84304207cc780856b32c1795a884d6987062614bb8fb15e1cc19e9d83f8970ca1842a83506205c088011f663c288330fa21c2b8990961141087b1ad32c3a9fb11e61c0cb3e7cce78d30314bf15a5cc3d8750ca105a931e15c28847042aba725fd5d0710a612c238450460840d81902e04401ac609caba3345a8a91321ec3a86b0be15c2384311a0cc0ba7665cc898b0b663cc39772e63c43e8d719623c36a361392fd5f02dc6586b17a2642e85104205539594d19993025bcaf89133a274e096332a644c697919aac807f17ecf9769c98b08e9b97159c02b4bf59c2384304200d573065c4b29631c21ec8b8fb0fa39c6b8bb0ea1642b85106e0cc18aba32c5a8af1522943986d56c2aec1a8e1862dc4f81116619ccc9732be5643e8091ae1d4358590ae1441b83306208c01aae63c3198b31261cc196b2ca58c7d8bb0e646c8b8d319e32c578ab126ae8e698739260cb88732363c45a8af13e1b54128e6e4ce99531aba993)
(br 174
(br 160
(k 8 50 0x4e8870de1756735a1a41f8f295a7bcf49b334e63c8b87b0422ceb985730a654559712de15a4c5753ae72cd589f2a626c58c30a08446a725d4ca87b07a5bc98ace5c45584e5675ccd589b31e27ca9af6734e29a51ce18c67c6bc17e0540597618612c2383b02223d8f2a614c2389f116264438831021f4388690aa11414821016d59a507e3f9b309a1360840880f6fd9f4368553919f70d039f338e61cb88630325bcb193b26233439a6e74ce78d311b63430a6a88134a61cb79631562343189f31a46c4b95326e39c9106a4ad45286ce09b340e7ece799f12e66c4e8953be2042b84307a094078091720dc8b86507eb3a013d6734c19712ca46c3185d08e06f33c59d7501893b0ba34c4181301a4a86900e00c008bd39a6342281723618da12e25f9772a617359cc69712ca54c188bd136144e687d0ae63cbb9961c30fa1d42182102eb384731e6b8e713eab947)
(k 9 48 0x19d13b13b56cc78bba726b4c598728e5c45593f22e3ec578731372e2bf866a36e691a8b4e29c130a5e4ba9632b232c5c83503205c0884fc9d8bfbe20555b34212c089733826541489327678ce89ad0de4fc5595936a6ccaf98f4e4489871392fe0d4b738e344c182016a5391fd6b0cf0f61dc3a85b04627c2a8450860fc1482132ce9b3e7bcf09712c646c8b8b30323d61442584708a0fc1682904e06c0b80b00e0ec02851c9b81100aad87b04d5d4f09c332a70417edfb061f410a72814f79d137a6d4d99ad33663cb991719a5c4b796b2be244ac8b71561bc9daf634cc6b4a1730a21342382d05220d571c234c1f8810d26845d8ad0e6174c49f544261c3a8af17a5dc8d9171f6274685593926b4c595f04e8b10d20e4038892be04c5984b08a0b455cad19a624bb97e2ec3a8af0ae2ae1ec3a83f5ac1af5ec618770ea1442584515e25c458870a613c0d9660244e8810d215c2ea721572fd5b1f610d3b0acb1a3143a83d4fd6711b32a24cc598730a5fcbb9751962ec5596b16659cb18fb17e2bc408770e60d531))
(k 8 57 0xc30760e41884326c14a7255c238850c2335029b72ee5ac7d8d705a0345f84138a2ec4087d01e5e89c91a834fc9a532a624bd8d1172254488790ee1c42b8530a21141a81f02a33209917a1e43685508a0c48d4e41ab3a644b89171af0ba12c2483d0022644388307e0ac589710de0445a89535a66ccb87b0ea2bcc388123685cbb84308a0d47d84887b4fcc28b915210a17eab86906a174108f11722bc548750aa044bd31e5e4b991700f635c8d6755703205c08a7217a235089ff3f661cb88d117264466abe62cba81322f43d83d15e0c4068952b2094109b930a5d4698cb17215c1a81902e0459d4e509a11152644349792e245cc0ab654d6701497ea08ab0588678a09ae5ac6285758cf09c337a654698772ae604619932ee27c4987b1f66acc28892ce8d82489b0e211c1780d12e58cab9a52ee27c7d8bf32a1dccb2b6674bf9791ce2bd31)))))
(br 120
(k 0 0 0x0)
(br 188
(k 0 0 0x0)
(br 170
(br 106
(br 123
(br 155
(k 9 52 0x5fc3d87115e134518850a6084278b517f2c225c4985309662c1e88f2765f875614e0a1341a82503a013ce78cf09d33a26d4ba9692a63846b8d3192304348650860e41b83104a05c0981113331254c498e10920f45fd391e63243a85917f0920241e45f861092074048d3192d6a2340a104fa80531259c7099a1222de21424b3a3cd850690323242493931224c224cd6346086503f8af14a03c3b8a311e1c4328130226357f17e7eced9c71ad4e4da8c932e54c9d8d37049501ec952a63245a875274dc9752d234c608b90ca10c1c8370620940e8170260445d36203c84d0760749b254609971722d4528890ca1041982904e084038011f41854e42e8410725fc089221d42c8690a20ac1081f03204c325af4323cc5a88538a88ce88c11720dcb49a200c2deac85649d584dd9530c639c3a98b3122e41894131e2245fdb10922146986b82b05207c0dad21942de0cc1581b334998d11161a4528a30fe25c3b8650c6114068e73cc13d390d10820f4328630960b45a84501a3e8074850620043d8070ea1a42b84d07a07c0c86f0220257504b81f2fe4e8b514a0c40b8650a210c1b83903604c0184a85308e1041a833052054cd17506e09cd78311a6114208030e22d414821324a983d02216a68b1a3680d8bf18623c078770ea0690a6134238430660840d81301e01c278013cc4f89107209c04a2e44b8610ba15c24813112368212d2bf8b50fad6809ed7b1a054d13b6764a98c123435ec786f1562141d87f0c67142581b3565ed0d9cb1862fc248c4afe7d4b18578f31c21ec6b9631f62ec4485b1a6ca85fb3654caf8c48b387903ab0a821892c2bd8971161f43182f2beba8449851e61d4738ab13e13c4786708662ca99630fa584698af4e55d)
(br 125
(k 9 44 0xb08c78853120844d9631c235c3384b08e6642796f0e6a085732a57d5d04aa825bc239671ae58c4595f0ea194aea013ea76c4b8690c646813e5b9bf08e0f40d9675acb188d09e5743a9ad0e65bc738e1052344478c113625c458692fe16ce695f274c595916a1cf2fc3b87509610c1b83304e07c0e8b49772ca2e4a09632b22944885709a36e58cac8e112605c0887d0f618c2385709610c1481b0161ac0f8cc84d0860e41b8310261f40f81902e0455f6350b8b55accd9471ce63d3b1750d2b9a5d514a074067f4ee9db37a19c1597b0de6ec4e99d0ee624fd9f532a644bb9411261e41aa8eb68aface57ce19b51922940b85d042724708b91121a4d88b50f25842582f0223b2c686d3267bcff9eb3d26f4cf96933623c328b482c96d2dcf99611c22942383b51ccbafe72ca095909b0be2241281d0d20f45caea63c73a660b393a5f88f0ea2dc3b8730ce18c2b80b00617c27839026122688ab01227c4bb721fc3b84f0b212442a0d2ca2dc3284307e0e4da83706a0c40b80134a23c09b321ec2686d412564ba9411069766145584513623c2193b1ce4cc3f8730a613c138210bf274d89930f60f45b8558a505606c3f81902a5043d8770ca10c1f83906e05c0981100a004c343a68cb084489a5958d0f21a417c2da99afe6d4d899b32e614518970ee1bc25817ec493a114188292be64cac98f59ceb9951ce23dad0c598f0c610cbaada764e98bb39a714d88e7136de83045fb327243c81d382114219d331a86cf99cf0da85d0aa053d2784ca9611ce1cc338630ae13c05aba58d39)
(br 163
(k 4 9 0x5cc3c8115fcae9411261bc1782b)
(br 157
(k 8 52 0x2be12c088d628c648b916e2540b8010cd1922e42383d0760840a81167c3c84d3eec596916a30c5781f0b75dcd58770c65ec76ca08c30ee18c1981f584ac8bb15f10a1dc3184b08e07dd32c639c4d8bdb5e7b40fe5ed8b2824cd069e539a2d4dc9b51ce6c4584cd3da704cf88d03e2ecddb461330960c40f81d00eb389765cbf3361670bf2dc688473ae12c0f8bb12e0cc47a0f39671cd59952b22ac4f96b274e29b502e04c0896341a7ccd896528239c698b908a9c9eb36e64cc78f31c21f43d8750b615c21829)
(k 9 49 0x2ce17c2784703e06c4e84d07a0753915e1d4348490f64689b2c61c41f82317f2ce6dc0e9a512611c218232c2334bb1632ba3c8c916a6b9d32f65dcb79171ce34c5b8ab14a22c4285900b72458b57c62d8d4325650b9ff06e7a4e39b51ae1dc318131762bcd899732a614a08e718223c0f8114e5039bd33a66c5a8a30961142da5741b83103e0057f4227fcfe9db38e33c5b8af14a1bc258113168345a871009adf93a78ce396138a6d41c9b12825d4b28cf03e2ec4983506205c1b8b92c62bc348650229c8b58b4218d318223c22ad65ecb78470575415843485309a074ba84f07a0cc1081f01e5fc1c416d07a0746b4e4ae89500223c9d3c66c4b28b9192b58b989625ccd98b32e5bc698b701ea7285d069e735a34c4b98b19e4599516ab3807c953726c4ca85d1a633c5283504201c018010121b44f99a5f96905b42f85309a0bc1180700262c608171a230c4bae670cb49412d67fcf49751ce27c1982d0cf8561e45a83904a5a4279a3042564139852ea584a08e712e05c4d8b911e3366bc3c9692c227c4785306e02e0122cde9bb1261ac328450b9ad61ac2be2143c8670c20fcbd9a332a1a46b42e7ccf38632e63240e93a78ced9973a65a44b81f026b39670e627c2694110a1946b062694d59172be79cf18af0c677ccb9952ea5645c8c91822540b8013a670c0f81316e01155f12a1e43986106e024491162143183f03ebf95676ceb9cd34625c4d99b1cedf8110c480d25409e4ab5a2d4cd2fc3320deb38d611ceb9732be7ecf39e33b665c668c900205182b04607c0e81359d6b3322d8ccb5654d009ff3be734d79ad34625c2185cb360fcd731e1ed33)))))
(br 102
(k 9 44 0x5e9b8af03606081f03a0244e96646ace83cd899700ab099f3ee66cc996d1a61942e83f07a0440d62793715658c648a313a24c2583d0760ac0d93645c3184304993646c6386701e2bcb59590d218c2181b2da33cd70b2966624bb8b51561ac328630ba5ac2183f07a0d4128111ae0ec15ae65a45588b0121440e82b0fe19c8d0ae0d40c8171921344285d09209c0f9c50c9165109f73c276ca089d07e0f4088790c132e5dc089610b20f40f8b906a6bcab80f2762ac5288b10a16c1d80911e31c3392a194ae8d312610d471960b51820543f8630c23246383f13a2bc3484306606c0680335c658a54cc2d25acad9592ae19c1982528e2ac20816e4cc3e84b0760f66392a0c47928e12a559bd19e28c5cca38ab0f612c9989d06e0248d584cc9bf362017abab09992b645c5287b0c2124028390b70f6449631962ec2540e8ab14a00451837012a080e809002d69c10954cdbb14712a005972ccdc99316a1941e811384af8bf)
(br 121
(k 9 42 0x5782502603463aba19216c228ea894f297732e644b48a5112134c985987507e06c579472ba18d33a5d42c86f016c89ff3f27dcf39cd38667ccd9931725748b8c116a1cc3285d07e044998635fce98ab09f17266c6089b07606c038b50d212c1a81702a35c4786f4dc51d7328c698cb0e217618c2b85107e0f4198250460440185a8af0222642983d04682702e9c8792cc1189733c8b81d2de1dc1bad60e4cf99b10a084b286731a6648b9973261cc1e8113165b4688751161942e83704e2d45286309c9665186b07e5bc8f2d20ae8f26b4138b508a6782303a9d9f708932cbf80ae0ec8f0c614c2481b02a01c579ae1642382b03a998d30cd98e9bace1561e42183d02a19f5bd3713e294338cf196194bd8170260442cc6281515e2941a8990e619c188110161e44da721962ac5289912e10c3c87b0e61bc9b86308e04d3309b835056084068036b53b0d71565fcec9952ee5d4b49652c65843393719e11c1c8116341ec3483f03a2ac4f8630a63044286f0ea2bc528990ce1641093316a2fe32c068d715e014b081126e2d4378290da1a43384d634678558b31ce26c389475b43c8fa34d59)
(br 141
(k 0 0 0x0)
(br 115
(k 9 44 0xceafe33cc6863c2583105e59aae85c8b8cfa722e42bd6d09d91a634648c70ca5942b6ce8b72ca0c45a84f08e10c458690ca12c068b78332b6bf93967d0ba112c605c67c5786306a11ca08b90ee1cc329631921c42297f5b40885042083304604c0780d23cdf8c712617c2581d19e2dd5d04586d09e114159220491ac088bb4eced9c132e45c6b8cf0b18da2bc9da725b4b996f1920b9ac2c4a6631dad2fc698578990c61049984f0920ac108b19473ea35c4b8e7a665dcad93a594498cf0ca0c40b81117f0021763ed994527ec159f5336654c29771ae33c6389309ec69db2a634c0fb2ca2142182102202d3b5fcbb95326635cf09732c656c698cf4e428c579771221fc3283503e044068d712e11c2182302603ccf93916e54c698bb12613c99adaac87506249c9171a60fc0a8c90e217c2284306e07c0e8da58c1180900ad68504952dcfb1ae5cc4998f3165b4ad8672ae0ec4784b1a61cc2383d05209c1282103200c6081fc1182102e03cb70ea14c2384504a00cb922e4e40380118b2f6384b68b9052044bb9371f437ec48c92fe5bc258890fa00c248450423046d19e10c504178c708a0cc0d8112fd5d3ca0da044d2ab26dcc883eb1a6c575)
(k 9 40 0x35d8d0ea0342480102688d634128b510a1d4008d28b082133223424a72215ad1164e8651f60e40b81101bca3823042044039a23587b09d254428750523e82ac2c8fb644da9b13165a45288519625c1c83706245c0b81302233c5a87d82b02e04406897016196c88b50d20658d2661d4a335e7d91719e23c3486531611c1482704201c528690c63089111e1dc3285d0920f47d91a6bcc88184b34ed0ca174227dcf99f1366614b18c526e56ca087506a0740c811e4694625c3f86909a0ec0f837e7dafe6443e84b2c255c1594131e65cbb8632de5644795b2a6344228af1261d42391707e4a9af26e31c9d0f234c146584698c71862dc3284504207c08b1a5a82663145781510a064659463ec1e8bb16e1d434865046044d16f5670a319e32c4787b0de15c1e82300e00c358710861045d9611121a43284705209c10811002125750c70620b47d84793b10a1cc2382119e32ca082d43684cfa9c1376624bd9171161641582500e1f62544586706a4698d18618c5784aaea16c45c0c93a5184e4c50975d50b9c12760d459a154125a5039af35668cc69772de58caf9531561c42283d06608c0f81d15e10c6b1a60412c623c1095710a34c308491120d41993b19e32c1f42e83b06e0d412821012a097559c9c9f93da72ce299f33656c175c135657ca994715616c218f26955d))))))
(k 9 54 0x34c3a8670ae0fc0ba6e16c0a9cb2767f4dd9b72a614c159892fa0ae579b52d251c5188b0c60ba0b42c84304e0ac12815022678248312ba51c3e8330522ec458111920546888115e28c428630ba094038ab5fc13b574409690be0f41a82502a04c08acec5ac26fc8b8266bf94100e2ad615ac5acac87d0ba54c318b510a3dc528531762d6a09772be2bd733c267c083274811ad31256cb58c308e0cc1389d09a044ab98d2a4518251422ac29c428511061f42a84906e0ac1482103e06c6535a4489d116084b59570122841c81f2fa6f4cb98d14609452a013d2694ce8d317621c2884f0920bc1588503a76455829022a08ab83700a688c532ce13925c45f89f11a1b46096d2ca46c5c89b2620420fc0f22344187d06e0540485b08e0ec0b8b512a0d4119669d9fb38664cb58f710e0f40286b167504a3933018aa391abf814a47b121f40da6e45cf986731e274258599ee8246399b3b65640c8112ee5ac3582b34418a2945180511a2141c82b01659917022cb8a113726622e2ecd115e4486505bc3f86b08e0ac05956a38bb17214c42ae618c0a6c48890fa5641795718a3045d8b90aa0e45a8a10d617415811085012a09965949889f0c782302e02c2b8b73b614c2691e32c2582b13e06c5793127677ca391b192304379a605bafe1992dc1c9570369b91a76cea88319666ccb95923617f2cd171521ac0c81116f34c9884d05624c4f8c915e1fc3193633c3041783f82e259c1582702a02c5b67ca09692ca3dc698c716619c0dad656460b2e7a4d695d0f61965046387b0dab080a2cf93e1b4338630960f41d83903605c0a80326c5acd12c663c1cd55c2b84b0361ac9b4dc2bccf83909210c658c71361ec3a85d056b994735cf3))
(br 123
(k 9 40 0x2ec1680507fd3b08ec682d6c5b1a5046b8bb172214bba7e88c309bd2ea5f9f328e1d4708c115a3162b43185713604c478890fe1dc3786d06a01c041274c963435831044b1a04470a823aa9ca1f3ee51cc39750d27da171a61e40e83c6f482513f1c212c0f87f0861b4068c312613c4b8150be045a10ca15408f2dda32e65ac088bb2823843786b0ca17c2c85515cfb32a2bceb9c722e33c6689505fa7ec59531e627e1cc3883d15e346a383135c69ad216f0627d98b30e5fca99171e6384608ad0f61a57b0fe864ad64e42aa7e85c479bf1e61ec3a84e84504a08c1081901a1c41ecc916b62ced9630de6b9a931e61cc297b2ea45c698c315e1ac1aeb59772de584058e116e1cc3383d01e16e186064039467da172c62bc2783f8a31f65bc798e10fa1ec3a85b0ae1541e82102e00d7b05f84727e45c258f31c234c5e87d0ca23c458713461cc2281d12e0c5615a54104989909601c6786303e2bc198452d658c0eac26bc479ed3821dcdf8b109267ccd88d2ca664c79872b23cc3e87b2be0bf505394ed673962f63364ec618ab0b627c3b86f584c29671c20046486d3661ec3b84f1862fc2983f03617d7b2dea09ad39a3445895327e704c595911a18f5d5390ea94608c0e81901ef389f9e658caf97f1a611a0bea09671cf2ce10c1d8f34ec19863d7b69cc595f2b254c58849046b9a5044787b06e9c85f82101a014ac98b5fd8d0c49871a230caf9531827343a8e715a2ac4f9af4e41a4c59731c2344428650c21741982100eb797b0d0a821ec3096732a62c6996f2be304568692a6ba9811af28271ce09b32de4ec698d113a144c91590a259c5c8ad1121ac10afecf872cbb1671861fc1a8b915a1dc35851076054fb0be1bb5ccb78d305a2bc3d8c306e6245884b09211c4fa8288cee8930a65ecc58319614ecaf9535a537)
(br 121
(k 9 52 0x185076c19ae33d673f278ced9cd38a6944f87f0118770f617c25ace1044f9761661dc398650c625c2e83f07a09c0491e72ccf8ab0862ce0d4ac8d132c1b41b9369f9a73566a4c597b2ea45c738d318e1acab80b6668ab06e2642c83903add96f0e61c42b84705609cba97b0ba27cab8d312210c1f83d1962d60a34fc6386b06e08c0396f31622c0e9d51925dc8b9af2ae2f655c518d706e2c4159771260740093f076208972ccdf96d067b3a22cab96f2c63845889d0ea1ac2480d12e568650b303a22c771a60fc13a1f4258250223345c8ad3163c996b384b98b0e60f41d93646d4109b0cfadea09dd3b6754d69a71823443493912663cc083b2e619a2ac498750da1a43182b09e0cc468a30760dc1a81b03205c0a8b30a60fc039734fc4b9672c62821dc2985107e3441a98e1366b86baae9b8951724e48d8e10ce0d45883300a2644e87d0a20c42c21241d80511c8d30a7f4e796510a344cc9591820746487712e0dc1193743659a073b66ac4884333e1946983f00aea087b04e094118012cccc9652b21c43b83759cd59a533e2443285d086024698d10fe1ac1f91e66c3183d058b3e73819d61d6f27c5189712618c1d81b02a4d9a70e69d947)
(br 115
(k 9 37 0x45afe7f41a9e33be774ec87f38e6acd49a131661cc297b2de58c638bb12618c2584304e0d702202c2487d0be0242b8510961141181d6953922e34c67835822cbd97e45c9cb0631c6b45d9f6154108c188f2ae56c6794680cfe8d3584a981e4d08130ba0a4028010a3076648bd07db4a9ca172c610c5fab66cc6995735a2eca9a2109e68cc596f22e31610c5783d03aa09ed312ba85d435c1982f01e02c008d2b06bf9892c6a39533ba69cc281b17e2ec3186a5a533231c6884915a15c368690ba09400a7262cb79172c417f6945f8631ae1145d8ad0c2ad85f0ba13c1480528263c17526daf54cce98b2d24fc679e131a6b4f69810dab995907d84f0d615c0e86bd7b0aa5cca998b1a622c33857042a09571ae2b65197f5d46885906255b2e65049c8e101e2dc068930be0ec0aaae3ec6987b1412ee2645f85708f6bc6b99d32a55d751895fd9f06d0b737e58d7f3aa34c1545e8af0ce1847083903aba957276aca6e18f51c1476940ec0180132575176854f69eb2e65a46985906a60c2fab654cc596f22e1220bc0f80d4fc6a54131a5656d)
(k 9 46 0xf2a099a55c8b8c70ee1cc388391735d4c095318a0dc9c94727634c688931220f46b8ab8af1760746686b01a5649da1b3365bcaf8d3122174049bd07a19e1241d83706a1ae2f45688b0a211c2283704e0453f2ae87ccd95f12263c3785d5a4cf97522e31c4e82756b06e07c088011760c72bc8b8890fa004c58cf1622b40e9951a60444b8bb16e22cb495717b5d4b350442833ec58a34127ccf080b3aa6bcb48c30f60940f8ad04e07457a826b4d097f236314348552b20455049731a604b195f1a265ace7b4ceb4a654c59631121c4b091b22e14c678630760e4088850588690c60442284307a0ac0a80b01212403b4abaa27446884f79ed3025dc1f8bd1a630c5688b0da1842e81d00a1eb60d69069966668cb17f19e07d571cd54cb78cd95713a1dc398630be10c2083f1220f41180b4ecb3ab62b66ccd699931a58cbd97703a5bc4695f0e65643393f2762cc5688b10a14427e11c0fa82b38ab3ec6a46183b06e094b093b19a1622fe6b84327655d690ab12a11c3a8590da1842e84109e1141f8d306e074088050021e862cbd95f2b621421ad2579d117510a18c0e85f0ba13c1b8051f62896316931c2fe34c558cd08a31c4986b08614d69272f0866bea0acafeb4a1d3fa7d4e89bf0a66acd49a133662cb195f2b654c498630b210c9c97573434c599ed3c2704df9a52c6164ab8a306e0d40ea0e41682103a0157502a6399b0df84316e1642383b0720dc1281d01e004bb35c4286b93f0d61141b9632762cc1a86d09611c1f9f6a0830c488630ae13c1481f03a35cadace214218cd23537)))))))))))))
(up (k 0 0 0x0)))))
(vacT 129))

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro c hl hr h0 e129 hne hav
  exact useF (by decide) closedS (by simp [e129]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
