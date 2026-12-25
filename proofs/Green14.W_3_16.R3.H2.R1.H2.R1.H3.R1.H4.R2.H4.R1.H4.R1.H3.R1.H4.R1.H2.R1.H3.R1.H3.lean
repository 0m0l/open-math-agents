import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1
import Mathlib

-- Port of the identical innermost-pair case in PR #352868 to the parallel R2 reduction.
-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-
Green 14: W(3,16) upper bound, innermost unequal pair (112, 127).
The search uses zero-based cells and only reflects the interval [112,125].
A zero bit marks a leaf; a one and eight pivot bits precede the red and blue
subtrees, least significant bit first. The kernel checks both branches and
three automatic splits at the leaves. The red rule combines the differences
before masking; the lanes are 480 bits apart.

New trees; checker and soundness adapted from @bigdegenenergy, Apache-2.0:
proofs/Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H4.R1.H1.lean
at f52030a916d7656d2509e415742eed565a74b1ee, based on Michael Siebert's
lane-parallel propagation for Green14.W_3_15.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells in `[e, 237 - e]` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ ∀ x, e ≤ x → x < 238 - e → c x = c (237 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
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
lemma pow_dbl (n : Nat) : 2 ^ (480 * 2 ^ (n + 1)) = 2 ^ (480 * 2 ^ n) * 2 ^ (480 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def laneWidth : Nat := 480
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
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 480 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 480 n = 480 * 2 ^ n := by
  change 480 <<< n = 480 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ laneWidth) : tiles n m < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero => rw [show 480 * 2 ^ 0 = laneWidth from rfl, tiles]; exact hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (480 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 480 * (2 ^ n * 2) = 480 * 2 ^ n + 480 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ laneWidth) (hj : j < 2 ^ n) (hx : x < 480) :
    Bit (tiles n m) (480 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 480 * j + x < 480 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 480 * 2 ^ n ≤ 480 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (480 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 480 * j + x - 480 * 2 ^ n = 480 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (480 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 480 → ¬ AtBit j m x
lemma low_lt_lane {N : Nat} (hN : N ≤ 239) : low N < 2 ^ laneWidth := by
  change (1 <<< N) - 1 < 2 ^ laneWidth
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 239 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 239 < 2 ^ laneWidth := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 239) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_lane hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 239) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 239) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 239) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 239) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 241)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (480 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 239) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 241)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 480 * j + x - k = 480 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (480 + x - k) (by omega) (by omega) (by omega) hb)
lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 239) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 241)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (480 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 239) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 241)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 480 * j + x - k = 480 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (480 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (_M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (Nat.shiftRight r d) (Nat.shiftRight r d2))
                   (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d2)) d))
          (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) d2)
lemma force3_sound {N : Nat} (hN : N ≤ 239) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 241)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := rawR_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj hx hd' hmr hb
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
    · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := rawR_at hN hj (by omega) hd' hmr hb2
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
  · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := rawR_at hN hj (by omega) (by omega) hmr hb1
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
lemma run_join {N c j g d p q a b} (hN : N ≤ 239) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 241) (hmb : Masked N g b)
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
lemma st15_need {N : Nat} (hN : N ≤ 239) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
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
lemma need_left {N : Nat} (hN : N ≤ 239) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 241) (hmr : Masked N g r)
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
lemma need_right {N : Nat} (hN : N ≤ 239) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 241) (hmst : Masked N g st)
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
lemma force2_ok {N : Nat} (hN : N ≤ 239) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 241) (hmst : Masked N g st) (hmb : Masked N g b)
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
lemma force15_sound {N : Nat} (hN : N ≤ 239) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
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
  have hp560 : p < 2 ^ laneWidth := lt_trans hlt (Nat.pow_lt_pow_right (by decide) (by decide))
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
    · rw [show 480 * j + x - k = 480 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp560 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) by omega] at ht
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
/-- The cells in `[e, 237 - e]`. -/
def maskE (e : Nat) : Nat :=
  Nat.land (Nat.shiftLeft (low (238 - 2 * e)) e) (low 238)
lemma maskE_lt : maskE e < 2 ^ laneWidth :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_lane (by decide))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : e ≤ x ∧ x < 238 - e := by
  obtain ⟨h1, _⟩ := bit_and.mp h
  obtain ⟨h2, h3⟩ := bit_up.mp h1
  have h4 := bit_low.mp h3
  omega
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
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
    obtain ⟨h2, h3⟩ := maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF)
    rw [hs x h2 h3]
    exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (480 * 2 ^ g) ∧ s.2 < 2 ^ (480 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 239) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_lane hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 239) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance e g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step e g (tiles g (low N)) s) (step_sound hN hj hn hs)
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 239) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (480 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 239) < 2 ^ (480 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (480 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (480 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 239)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 239)) (480 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 239) + tiles n (Nat.shiftLeft 1 239) * 2 ^ (480 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 239)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (480 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (480 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (480 * 2 ^ n)) * 2 ^ (480 * 2 ^ n) := by
  set S := 480 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 239) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 239) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 239)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 239)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 239)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 239)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 239))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 239)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 239))) (tiles n 1)) < 2 ^ S :=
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
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 480) (hx : x < 2 ^ (480 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 239) := by
      have : 1 ≤ Nat.shiftLeft 1 239 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 239)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 480 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hle : S ≤ 480 * j + y := by omega
      have hle2 : S ≤ 480 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + y - S = 480 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + z - S = 480 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 239 < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [show 480 * 2 ^ 0 = laneWidth from rfl, tiles, shl_eq, one_mul]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 480 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 239), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 239, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 239 + (tiles n 1).shiftLeft 239 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 239 + (tiles n 1).shiftLeft 239 * 2 ^ S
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
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢
        omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 239 →
    (Bit (Nat.sub (Nat.shiftLeft h 239) h) (480 * j + x) ↔ Bit h (480 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 239) 1 = low 239 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 480 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (480 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (480 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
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
        simpa [S, show i + 480 * 2 ^ n - 480 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 239 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 239 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 239 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 239 ≤ tiles n 1 * 2 ^ 239 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 239) h =
        Nat.sub (Nat.shiftLeft h1 239) h1 + Nat.sub (Nat.shiftLeft h2 239) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 239 = Nat.shiftLeft h1 239 + Nat.shiftLeft h2 239 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 239), ← Nat.mul_assoc,
            ← shl_eq h1 239, ← shl_eq h2 239]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 239) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 480 * j + x < S := by omega
      have h0ltS : 480 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 239) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 239) h2) S)) (480 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 239) h1) (480 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (480 * j) ↔ Bit h1 (480 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hleS : S ≤ 480 * j + x := by omega
      have h0leS : S ≤ 480 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 239) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 239) h2) S)) (480 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 239) h2) (480 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 239) h1) (480 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 480 * j + x - S = 480 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (480 * j) ↔ Bit h2 (480 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (480 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 480 * j - S = 480 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 239) has2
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
lemma pickMask_props {N g : Nat} (hN : N ≤ 239) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (480 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 239) has2
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_lane hN)
  have hu_lt : u < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (480 * j)
  · have hf_y : Bit full2 (480 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (480 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_lane hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_lane hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (480 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (480 * j + y) = true from hmy, show full2.testBit (480 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (480 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (480 * j + z) = true from hmz, show full2.testBit (480 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (480 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (480 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 480)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 480 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 239) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (480 * 2 ^ g)) (h2lt : s.2 < 2 ^ (480 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 480 * 2 ^ g
  have hoff : Nat.shiftLeft 480 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 480 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 480 * k := Nat.mul_le_mul_left 480 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 480 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 480 * k + x - off = 480 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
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
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 480 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 239) {c : Nat → Bool} :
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
      let p := Nat.land (Nat.shiftRight code 1) 255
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
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def reject3 (e N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance e g M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance e (Nat.add g 1) M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance e (Nat.add g 2) M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance e (Nat.add g 3) M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 480 z.size))
    let off0 := Nat.shiftLeft 480 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 480 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 480 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 8 clashes) active3) active3
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (480 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (480 * off))) (480 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 480 * (k + off) - 480 * off = 480 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 239) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 e N g r0 r1 r2 r3 height code s = true) :
    ClosedState e N s := by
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
  have hM0lt : M0 < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_lane hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance e g M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance e (g + 1) (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance e (g + 2) (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance e (g + 3) (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (480 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 480 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 480 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 480 (g + 2)))
  have ha0 : Bit active0 (480 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 480)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (480 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (480 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (480 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 8 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 8 clashes) (480 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 8 clashes (480 * j3)).mp hdiff with ⟨x, hx256, hcx⟩
  have hxpow : x < 480 := lt_of_lt_of_le (by simpa using hx256 : x < 256) (by decide)
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_lane hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e N s := by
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
    (hk : reject3 e 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState e 238 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2

set_option maxHeartbeats 0 in
theorem closed0 : ClosedState 112 238 (0x800408002000000000000000000000000, 0x204c0282000000000000000000000000000) :=
  (br 158
(br 84
(br 85
(k 8 14 0x21c42cb604395c0cd620c51d0fb390305ba3d9cd686a24be1f50b03f81844c0c6e40c43edb3b2d9acde05acb443e2294dee8f0320621cac3e88c9647d59eda1c42ca24649f46b3b43a6c1c484d05114482d9d485648892026d28a9286b42c3d62bf045a5b3b02f90f038ea5259b3896a8ccea025b1773a92db3d1445a94fa1bc871412dcb4244de25a7543af6860ea91444d19370386ae4405924752d5c888a5b0b087c74d70304655f699391140480eee5b3bb388ea564b5aa2a31d5ac44a8a7e819114065a4d0aa8e9226a8abcb5925b0da5752d6aabeaa0a9a16133b23aaf2ae4ed0995981a0cb6861098ec0c4fd398ec461a95048cecd65fc831039d9acae1b435c3d7e48c4e68f0312da192327ea3c0e3bab21e43eda5b443c190fa3cecdeb3)
(br 113
(k 5 7 0x4b57a4b54f91a0c49e76119358c73ea6c3586b1f47ea1a565ac9)
(br 92
(k 7 10 0x45a54879dd1c2ce773318e998fa22c9515d2cb545047145b161e7914a22daa154d52e88b4a84ed5a950b626b541f74e818c1969d50e8d077225464f90d4d94312388b14a0a0688c350eb505b4494310199a8a752d4309432da550e16c80d1414767ad92da1a55162524ee3b6720688c3536bf)
(k 8 12 0x53623232124b4a3abf0917b11ce8c980cac358aa98b7749851d1649c3cf20b38ca4d6a5fcec24c8b6284ed170f13ba0b14f2292ad41896b159212528a75222c54390f16d06895fca44fe3a998bf2ce4647523888b5818bf5e8c510e833242f6324752388ad42676ba088b224c2474b388afc7640c3a92a8328288afca4b245b0d24a86887c744ef032d21a4355b496484da7e96b24234314f3819dc3e5243c5a9234ee1f810b596a1f678884767f0b1570714dad65a2ce1f3b1234eea227751a0cce32d50859bd46176531ac80a222b6931fd341dc6b49cec8093b20c93649d52a48c5adac4cd1a4644a8de8d232b549ced661799bcec3e92b9292b0baa7ceeab0f20c26f1110f9d93b34c647e3aad40ef5f95a660d63ecb41ac7dbcaab3706b2d6f30f9db2536c7))))
(br 96
(br 85
(br 67
(k 8 12 0x15a850570ac43879e4388189d5121555a9113b9293b93832a456211f0f3e964878ea15cc21d4479e48625691d6c85d3c96a469596d4e607470a3eac5b5e95f43c090bb3835a445b65a7c194755c816d0f1da150356a2c60652164f2604af479010c996d1c10d1f2b1362151f0f09f658164868528eaf0b2bd4789f16537d51a8a3a1691dec516475b05a8ac67e477b5ed0c91a172b9c865923286919ad5f7b2162b10b659cd066d)
(br 53
(k 8 11 0x6d6597c5a8b206365c0c6e06347164b651c3f13f51e079707e7957840e4a892cd8e910721b45b6599724681b2d22374af1cd062065781acb559219b4488f250c6ec8e525b44a7c0fe062d86346903103448dc5b37821cad034fa6c5d86d2193b10a9daec4e2146e9127510a59106224ea40c96bd1b83c9224d12215e891ba448dcea2ecae6d12b2ed0a1e5220dc2d65a4344af702244578915e9656210a449b4af13b878273690cc68f)
(k 8 12 0x8487d4c55588cacc1a82a1832c6b099dc9c65e623547d88c8c216126488d5c9490da4ef86634fd132d09b2f9431653e0a5356232b21f292161f4c1a3e5725ac89ba474722216d3eda6530f03e9b46b2d9d8478c721d6c2532325343ad95c4ed1ebb1233789147b8e4e24f292ba9fa731116a5e8b7ad4db2d989e44482ccdb25215161f22c9030393b60c1d8dd030554da653e8af56910ad42a2cde10a6f1e43c8bd3786f4285932a443ea061e57a1bc15d7a8948d0b0f1122cad51eb1)))
(br 135
(k 7 11 0x29288c8c81a669b09f96a66bb2c64cea617a8f25a4388547a6c2f0c7589acbbaf88894a2f55a8f08f42458d1f2da0a529fc1cac4051e1768b26a8485d535c09e6528f5694a31cb4aae113775ee534711ebb14196ccd373b)
(k 8 14 0x2ec9f2946a93e579652956318d74948a2cae17490b94d88f1941e4eab94f94a6d021d3b4dcb6565049bcee4e13b9bcac26d1221d732d88ad44790d10b4193b9ba3d5e20c86a1c99a160967725284a16568f568cb266ad4f8afa6f254253316b2d13b998c1ccd06267831c65dcee6f274db2495835cde7649e5a2769b27d2b8885688f1ad373b06d49d3f439494927771035cee836306b2be2c66e8f9dde44f95a41896ceebf6792b741f2512f51e21619cd68f438651c72704432539329ab631c6791475dc99d8c44dac2d51212d436ed6cd620d16286b1ce4b196396d1e168f5784e4b663ca49c9f21e6529112b4ee4a949294ad0b438a2a772558a3d5a04b478ad45a343ca0d4a49cb1ce46e92993a67b12b69cd0c49e52d51412f6b6585458594595cb53f23)))
(br 72
(br 132
(k 8 13 0x40ccb2764a60665ab4bd24e4ee3ab112b9d88197a262958898ccb5c881a766332d5a20688a545c92b4ad44a9ced63410bb2ae8613d539d9354ee5226f3b9385899751085589573b95b249b84aa96aa26f3b9393b30755155da8bc50d03b59034465654e76632862b4b0d7e77678eb742ca49c7686255352c2318b95893c2c52753155127a763831962699bc9c1678331ca67659454cae5daf4b1857a9c4450c8f5dcee570f2ea638c29699acdcd319)
(br 156
(k 7 11 0x2534317b2ee4a51dbdeee6e2677b4ae1f530bdc3e06a1d1c49556aa8c728f0d8cc2c42ca1a5677ab895a16b93e57a3244667f0b2172b65851e3ab9406075f0cecde32156cb24aaf6497b51d290f21e6a245b2cbd5c93132d657c9534c45ee8e38ccba9ab74510e45d8e2323)
(k 8 13 0x1275cc0448e769f93b4ae1f11246434bd1d66719065ae60205ede51248c62cad730f8892709f0f10e3acce33752322031d2473323280c9e77690719ab691aa356d36323294dd64e26d2b2eb3b878a511958c945ab54f245858c6435962c99fb3413185c65962ac6f23b5fab886c652b8893b20ca9cdc31f71119c7cee9f239985dad78f1569bd5c43646cb1199196d55864c8cb6aaf324666f3b939193e49314f2c77b918b90b9c1d6657110d52e46acae025644ad76b98885a8955ce6461706614d3378ccee1e05ccae1f0106ac3c2cb76b225615646575cc4607510bac3e524dc4ad299dc3e02062a3652234b55cc8c48d299dc3e2208aab17992b75f345)))
(br 88
(k 8 13 0x1113e49885ee042f657592a8369f57959e4a62ce487a92524959c8b4cfc66647399890f2d31d26a5d6829dc9e022248ed241126d255562ab315ece6220d6157329317a8f27635e87ced1f378cad4459462333738d362666391b1911a3cc3c21e024de32b516a4cd5ec947b34504bf29211f6f5e95f2ca85322bd9a953888afa8abb9dc3e56277692875716955e77370652558e254dac910a272ab04f9dda442d14dabf16524e8658c0da9563a4c55d639ba8a27813c7693a9a16770f8e863b072b50c4dcbf2acda2ad8e2e4a1b1cbbac611f775db073787cee4e4dc5c8bdac68f2ce6f0f0ca55e6a126554ab1e3309)
(br 92
(br 90
(k 8 11 0x9c9d4eea309b2acba1d49b2acf28d0e23c88ec05313a84c4e2a48db2d27655c449a26ca51464694a51036cb546753ba3c9692d80a223481dcd237a6c3ba9a9f1f88f1dc2f8bb26cee690ad26cf226cee479bca20be4451e7912da18794f9cc1648f3c81fa732d449bd56950951b5923a92d19256cfc622669b27cce28c4ee66648ea1347747a6c478eead1335192d85a7cf248c9b25a5ae06ab09f8889f96c2c4a89b9898a10f279347747cec9a84fd7911629352bf0198cac8687)
(k 8 11 0xbf254444c930e4de72ab4aaec4ec754ab1c4e5ba07598a54879c44ace57e12a388bb2563188e1c4452b3955a8c8092359e22404ea6284fd5c446ae6d43c21f114a98a21f1152aec4454ac70bb4e52a4454a62a8e5a7902ace6955d888c3cbf4585598b2b50d46254bb12a2b4955fa2c2ae8e4c4c5959472ee86a330887992950c8a5a959ca2c50ca1b74bfad92d157034ae8ea33686e93155d1c1ec4fa38b3d6d8e6150115423e1e4f5dcec4d5af47888a95359898b2b2de4ed2d262bd94d0cf309))
(br 100
(k 8 12 0x1f24ad453101c58e95558895784d89f2ad2abb11aaf3c8af038a56a27d13e5782565763aae9555cc50b2d2764f93b5782ac5661f2d5d9e52a04ad0676579e55a4646d143308ab36da4255561434ed2aab37d5c50d3e50d5615639ced5b0f42c241331b5128f57b3443c575ab278090d1838c9c46aa1a1c4d596d048ca5a276938793b93c070249c6292b2d151a0c64d22542769b38c644ed5e24e5923d362772d4ac059a5d49dd44505519da4c9daea4ee025f6a3272933f286a8ce63a1aaa8c6523141b5a47270e22ad5e498cb55d2b3f2af392169daae0ea9dc8e822fa6ac2c4f96f5852b2395cb662b5)
(k 8 12 0x1590c72672d6ea94558ab27c63a965abd20250612ad1255684ed670f07335566bf0b39692b4ee1ea5252a1852acce66a8af47a359a26659cdc277698ea66293752776993d04446570f28a6392b4ee1e9393988cb435677195a92d1ba2b496af557470bf94cdc5048eb76d64b6b62b4a3a1ebd55d0c3c92a18e9517eaf18e87a959a25487a948eabd8a14a670b34992d88c3d7a55c62822e1e93bad055b3b08797ea317e87a959a23c9f06d43d0aab5e82f687415685eab422e1ea515f6e86b8797ea362cae1289)))))))
(br 102
(br 140
(br 157
(k 8 13 0xc9478f90ce21e67b1843a886b55442a3e5ac94dad48489d2560248acc1712564a5ac05120b52676130a028f64abc48e665a8b31921ad6a49c773ca3d221dc4266e8f38d3610a8f08510b2747b241a4bd2151e7910a0dc9165a353ab1048a2c0e2c96a9c6874a9290809ad0e45a757e55c4f0e3438de5b12d6a98e774d85a9295f91a5b11aaf59aa448a1e968279acce1e42365a8f12da38d49a84b4d68fc192da39a66e554b08350379ceea7d42cd4488af99c96523250f1932d0b8c3cc9968d44cd0f3590f60d330c999a1f473d89b0b224e30ccd93734393c2a42a666af6492d87a02696a89acfd2d12596c04929520d7272c85557f234d63764d5c356aa92821c4930854a1d1a6b0d637a6c918de7b64ccc49d7a910b188b83438b0dcc6b17a8f2ccf626b472c3334dc3d3aa1)
(k 8 13 0x658bd19280d244de9e24e6faba6ca7942cb948accd4406922b283112c99faa2354abc9c80db6eb29b58870d543a52a114620cbf9faf44197e9babcaa94927ebd17eafb6983b195510a4a551c885fcfd136d3ddac1834ea1cabb56a8ca5422fca1085112a1b88d450a7460ec79b96a6c20d42b09c65f8b117a94a866ecba3ccc2aa51a86b698835d24e356e6e57c658d7972f7472daaad6e7249c6b6db47292554f76b050d3f160bda4c9eab5b2aa2f4e32e337c297ecb99c8c6598e1ab31125c5a63390a12d4b8943576a9c72da389ae0c41af491b06143475edf4c70af548af2aa3034f28f1541a1d42d5998a11425187c439466f14228ec2285aabf0a1998914cec226aa116a306a199cb5aa71a0e7f0b))
(br 100
(br 80
(k 8 12 0x4242035b9d87b91aae0f7239993b4042b32b9ad261f2d0879982d29d4dccd2ba6a165c485a67690a94dd8c5a65a99a3e7616199a1c51ccdd36669b21e96ac693cac555752c2a9da6673ba4887534536669b2670b13f2e2d2cced296cee632515d268a8c9e920bfaec2484d34a489f36b06aa305610571cd313ea1410e989f413cfa36d5582359a8634f733149ad9554ec91d26672706b4ad3bb0c3daa2a33340c56408ac1cdd5d4999a6c87a6640ea32b27e48c1f8df6999cee4b29)
(k 8 11 0x9b5acb46aca4136b5b089b58c7423ab54d8af2c4fa2bc8e994d511e4dad513310a890b4995939214919d8ab97399ced5e1ac40e527d1224de6643c4ee6f3181ac5360d73142c38aa57f250999ad0b08720d3aa95f899a76af478b51525a8494faa911eb526cb49986392999d547554838cb56a7704ec956223b550aacccfa35c95524756b034dc0447438cb41c65a9dc9481a7640d3b928555374f96c055216cf908708fb0cee5b0123ab3cc56a95))
(br 135
(k 8 14 0x494448816286a9ac6a9e40793dd55aa2669b5864a9d2772d50945454267034dc9499a0623e765fd5310e4311ea292cc1a669da8a6b958890ce9f2aa1c9126509e2a50e37a7536a160ca4f912d4289dc9d2bb292d4a8058ce6439af07619695594cec4a460cd6aa5bd3ba4cad4214294cac4391f3b62c242866609d59ca606149998b3a8e6b81ca6d6060d26521ee5b330306f7472f624b75306a73394c0d3640c96a84a286064b59133b5d1542293592eb4581ca65660c4ce73270a14e9558482ff334dd55832908fb0a521ed990c250ed391a39614a66609d4391e6b137a6ac27bc1cb67701)
(br 145
(k 7 12 0x32966478275975515e55596b341c942cd120bd99a8b2dd69712e32d16996eb54258cc42052544881629752c22743082f944d68daab54b0b1499c954209f44c944c4fa196526eab344a0c488a399d31aea5a27c65a7691998912934506faac9eea28abd4ad25266246ee17a872928d9ad573ea160ca4f9)
(br 150
(k 8 13 0x89b0c2427e5292b04958b4cdd451834cec2a2c967615f3b27454d16162c231a7709145b0a24a98e8add0d332aa55e7260cee530118a08aa069298a26125742cd4b4926e951579d957216955787125244aae998dd4a14742cc69491c4ce524e9ad468108ed8428d4b45408371253a18a9ccee52a980afc31c548e29cc9c3e4794089509223ec2652c235448b0a04c754c7602b512b5e85ea26169d899a0c56e861978399a7e5251c51d3e27e869d92415594d6cafcad3f5728e1226c2d3839ba8b27133a38b4cee6e22440aa68b252762d34750d3b84ca602a1)
(k 8 14 0x37ced278ec0462833cec50cae4a4ac32c7450a3a9d18a262b0cad432984840e3a28b6392cec929964a6124ee072b808c50cea1008151d86532b50c249d8c196984cee3a0d628b0b9ccec4a93913a57ca5020af9dca5533392865d4c94854ce6b60768799cee4f01aaafc2264a628a4ac24566289848276530327681a94af09dabe622069dc95668915e0d7279d84ec7f2581aa6023e41d53b8ec056a09dda6e24eeb2c14543062b35199d341aed25664f3b92c04525019d94d8ac24277832ef6f81957171c18c5da575a9d6531999318a9332629113360d54b5a764eeab0193855657034ec28e9f81a760a9d5547aec0d3b36dec56433ab74729a62c060664d7b406776916195837d56035784ca54337))))))
(br 172
(br 95
(br 84
(k 7 13 0x8b116584aaa8a590d8637b24a62ce42968a9295d5a55f4b58a890316226742298b6950a1e525708ba1a170d092a2d420a2966220ea6b50a1c22656835e8494a35110e4da859207d64c9499c65629d0591d51216450a32754390607b1ac5f0f232595888caaa750a13e93b250871ed4260c43dbe069564aac4dd2d4670612d9c984a1ce90d0b31110f9dc652a136711471152929216175a68ab9)
(br 78
(br 88
(k 7 9 0x65a4c3247e9b061aaa328709d93b99a6d1a115aaa3333438dc2c91a12b692922cd151606280d142c88a4ada50e490aac566222b31424ce6489dc9c4d9164e6bf2b809b460c7e10cfa2768d0ce7d4d93b49933111b5cac26d3b998dc18eca4ee72674389dd54b7dad170f)
(k 8 12 0x6b22a596ec44598889e5456ac041ad12498754ac95c3d0e4ac9dc3c3a93b87c641e64a9a8959a52a4cc9aa530fae93308d94e649dd5d2ba2c05aa4d41a66b5d045c3e53450cb99c644ae2a4ad3522c255aa125aaf87612a7525663658950d26598e164d4752de999311dcaca293b4acae28666cb034996373192b4fd3321c2d0e1642f9d4869428d0ce86a2425b3136a1e28666874d8afcac4568a454da1bd475b11943e760c50195d1c519475bcc60b2692867f0b45ae4255564d8256f76d2764f12757248546a6256d3253065cc6431eaf418579976d4ad0e370d5ae8b220d2a4999840c9328d449d9361ab2924b51819270109b1aed63544d93e52a1878b92ae95cc46ab0a4aa130104ace695558cb49a84dac9))
(k 8 12 0xa10e655a5a7915a475631516b439779b8731426b0d6aba18a514156942649cca38d6ab9dc24989365083aae44d455588a1cd573393c88c87d3cb5488a1e51d0b36ac42726d9592bad86d25343a38124ada396c509b616b98a88eabc49a5651c939dab44d46a256492289d9432beaacae524962a845692a87880a064336ac6128b095ab6124a44061273156bd26649d2905e92652185572b84ab5424a452cc49a85292c509d65a79021a9f90cc2285313c9d52a1e48795a610de754587d434888b64744c5572a3)))
(br 60
(br 135
(br 157
(k 7 11 0x93c2495c4442543292023072b8894d8ca543765a1515cdb6528c909212895296d05ccb717194add44ae22374569bb6d94a3246450b765ad508f2ac93162559af06404cdb2737136c1ca576087ced3e673523219999a9f296084cef7299c894a841d542ad11e56942b184860e5658f2223335a7a865b55)
(br 149
(k 8 12 0x94c0c50af613f11b19358195ca4a8219fc8cd541818aac44a085453b919ac0caf6f286446e6bb0a6cd60222abad253794ccc81ac6bf881ca450c05722530335941047e7ee73526a505355c95ede55cbd4b411f6f9adcd435dd7c15ce663d465bc5be52a1252bd99d4c183358089aaae12948276a260cd509b99754a46ec257a0cea6eb7d466aa0c045756fafa6e99ca6065065a0d611fa75daa61aec741058a3f4e1564337cde2383)
(k 8 13 0x25a4b535c185570660cc1c464a0d78394e2e6e25a26eb3ca6a69b0ab1acb3aaa9b94dee8f030b95886ea85062f4a12e681a751e17ba496781ca4534b7ca73a4a422b2950d245565303bd85ca1c5cca45cae21831594cb717474d8a0d9d7313a638fc464bf8f12d35a7c17c8f182dd969191ba4dca5421ec8327c8a9468f5ed1d764d4a8c642a54260935c0a06a4ca4a4b1646529aac56d73326a9c8bb455532836b93a3b43)))
(br 140
(k 7 11 0x3072718f2d24e31e5b5b0b955e5a0a16a91d5ccb67f0b0c74957635e95356a23544a8ad6ad467e255554d6121d45e8b9ab8b963aee5b3b2f665a164b676173152621aa9b50cb49a8a1575524a4d5142b98a947969bc549298aa5a83cd8bd2aa50b541773b63e9ca8952968a12c62b7d13b22ab1239154b58528f5137e2ee65745452d94e0c92d1e6f33)
(br 110
(k 8 14 0x12d92b044ecb7cd64a475155c823e8e9dc958339096d45724554226f3b26aaaccc2d26d99c943175f50eae4b5553025ec46a7eaa96e6e671560ca49da72969394b63a11e128aa912eaaa975ceac52d92be447494dc4e215e81c7522277271554555aa6ca543091493073f958919d824f55a4cac286573f418556f72b27662ca195847425150a35ece6aa1623b98c28676bdb489592c6399c2f68e9f969bc5ea068586aabc5da86765bcd885cff0e2aaabcb52733aaa9432b2725f45b5d837c9d233bb98bd24b031221b492a44c19af1655d422129ca44c7aacac958c193848d561296cee6f11)
(br 100
(k 8 13 0x26626cab63cb4274ad808ad62ca45b6129684b652afd285b6d32912b47cb5aa25b494045ca027525496a52b6a02c5ba9831772b2d21be6f3b4ce6a21294aed2b4cc80869ee69ba4cb992b5590eb669d8f5d99b406673baac9c2175fab84a5774342d262ad0b5792b1414c6be4c5570b9681ad2aab0914d8aaca6f747151af898a54b955cae071d2ae31e4e4a4c1a5648d56662763073b9383edd666c1b48ab89db98a9d5e6f331691294d997539bc0ea230424d04478914a98a254c520e440ab489546752375b8a244a477ab8aa9dc556ea5b9d9974ce067103dd28f94ecc6724c45b2561bc9b9dd5c4dd373313a255522de9555b1e5b25)
(br 150
(k 7 10 0x18aa086d88ae42264a5e572c104ad56227c8f95e925083929f42575731e4a896083ede48acc572ab075222bb9d8ab68c88aecaf9119bd8e5613b88c944190b4f90b4ecb6306c1276bd36d56d2125a3c2c9289b1365b5dcec88a132bab8849732b519311494c5831549666a1)
(k 8 12 0xd5556232b2024cc4ce5783439015567638d7b2725654e4f2502cb044c5735f3a8592e4d5438b95ec54206307559fc46562571116f95a8f038e8b7aaf3992821e0cb5847dce76a1aec9db8e4e51caba7f0b24e98d0e2aab26aaa84d6035715b6962884d5622665513169dda49485c65353a8929080e2d3753b4cce4a0ae60cdf3b157b5ccc9992ba68425238d1833389124b01dbda437d5e763f01be779b32d2299826e766f0d64cd532ba7eae752ba15c4fa3c83609752838552612bd939512d22d3014aea3254fc8ea02aa835c0e4b39253092b655caf2f6862ed5309f5de0e56176571a7adb066f9dc9d5737))))))
(br 88
(br 85
(k 8 13 0x10924f3924e1bb1d2ad148788b8492b15584cee4e8c88ece4c10b7d95428e836a864e8cc246a475192acd42a822ce55e2b545a8855544af548165427ca034537a17b8b556eb390b34d4aa40c8b514e9575ec54e5660e772743c43c8f2a26bc19351c46db7c0d832522240e4a4fcaf8c91923a8ca22878bb9386ec4606912228c8bb93a064661e9da885d65711494aa8cba8a7e5788f1ed7627e5751e0640caf45a448890343ca2445ba64a767224e8ec04284adcee4e06b0f32c87a86575510f1a94d4ec661295272989319f82ee6a98af417695369baafa1860e7e286e61bc3daac450f9598b1318ea8f41125c5c3e0715)
(br 100
(k 7 12 0x15b0909d8484788f9d90f276095f16b9b919af8fc275360df334798c8a037a753613b39425263f15e0de9d4d98cb79c6872acd44264e152918eb141192ad44aaa3309488534ad5ca4f1924e8e9278cc249395f8ece53a4244990f1d093ab9099dc6552950aa57961ba855a88a89547198f755487d154638912bd1f756090324e2a6676915f98d441be761bd0f43ce53b25)
(k 8 15 0x2a73362ca184eaf49b99dec5ea662f511c1cac9aa86aa88f95860d8e9bc26333b0a29d892ce492c060618395a1c636aa95cee2212ac713a63c2418c4ea1e67158ca342550e2826d5c8124629a6768b0a24384ed1643d472b24a3ce3848a30ad544df3312a4ce4a1973584888c9c80c968b3709bcee324644ec1173b388bb2bc893bb2cd61240484cac80a229591525a2a2b0f4ea848888b28c6d5c87c924b90a99664b4517315037a564e9288f38e221171d455733948892be42ab399da4a16460d0f154e657111114a9338ac653a2669a9359ca3c40d1e274596768f9cc940b28726d3a2772547c4582dd)))
(br 67
(br 135
(k 8 12 0x1ad2d4d70606b2d29b94dee8f0323a5ae4f430a92c9151439d09d50dec2a7024955596e2d3626aa14551904dd26de28aa8a74aab06cf29b5ccc146285179fb9826aa1e0984b92b941101309355ca230328208b50b043239f9aa760643b58274c150c04aa8bda74c1a4ca6662de5bd822ad6fafcd42ad6360d04306029498f5bcf7331aa354b222294a849113ac920621b05564444e9564a5aaa1549af072b24e06d558b5aad3a430c9142c1558d506e95549af06050aa6ab2d2f62ab99c98355426bc1ca68e0509acaadee8e155c5a3435716a1a7ca44e92d54c66673b)
(br 85
(k 8 13 0x5ca44939272dd546a8212914ad1e3a30671cee4e4ee4b69142256a1848c912a2ca8a51a853a4a415f29c19292ddec9493b92da4aaa529a89daf6d3456090302dc9dc627727444af731f24ad278491124e95e7d039cd544fe3a38e4e2733b92da522dd1839591d2132bcf888cac244a395e0e7e27621e0ce3938afcac9593fb489f9232b35e0c2a45cada9115260a8a4395dbc9897360cc1c46574781d041729acfe1609d246a33f426771927e3267632c8b958752574706a4453b83818155b9e6e8f0308aa7f2620e7f0b24b3bb48aaa4a2a5355c9d4a3a569f25683a28549732b095a7e755cc2d472d)
(br 175
(k 7 8 0x4ac4554560c945c982256a350cb42852d25b3f8592d0bdb4922a19dc6428c9d5c851a7542464f9257094884d523152d2a2a73252772960b745492527596496762772511d496d2a92d92b2a4da2e435a569daa522c9)
(br 185
(k 8 12 0x2774522b3314649d2ba29159991c99a0c4064e92da4929559396c6087527d723e4a2c24554c222c8e2da7c99a1695a0d432d12d8592d0adb4922a19d84eae454a0c6a92225ad5548cb28e7b2c29aa0c6f4ea8667191c6499274e48ea5693c27624eef64942b6d538e7727b489a95565a8e1825499f4ed56772513526acb2a33b4e8d538d531999b24848b93685095d824ac24e7638e8e8b28e96c2cde18296c2c4893b2b41881a174724f431222455a354e357cecb6dd)
(br 205
(k 8 12 0x354b91732d22a4ed334fc99c55098c9091c6a39d49f96a84285256085edaa71cec56ce3509ec99a774154860a846aabc4a90950aa522c90b9368a250856e8729608a1c24d511d456828cae4e348b749d8519d45499e5a27e93a665b24a8ada4859099d84d8d69d99c64998a3ccceb2d50826d425ca741ad42c127616cd606b50a74d599aa59228449ab4a315b4ad3b4888ca473a244a3c1e34c1dec6090b4ed23696e9bcc984e52da3a7f0bb1884e0d690c1252a1b4b7485c66f64544a552216a160cb44b64ac90bd0f685abd3a4b59d25b5554c666683)
(k 7 10 0x59c39972cb99823e66219ae578326622a96a84dd15244523199fc2c2a65a274608e348ab5ba04dccd3aad13aa964871dec5c9c7630cb037479aec73f13a0d69d2451e245c7670e311635a752238e8b7f50cec50ce62163565691b1915999332670b26660ec72b968948b7a7596b5cccaa893ccf072b6493f217432f639cadba83))))))
(br 81
(k 8 14 0x1334de2c287335ccac4ce3262a34466125489156903103458aa54886ce5318ad049fc64a38ada734785a572d5caac96893a18c59590b2732b24e3145e9ae57094887d222890b1a7e289f6224447d969b40c6229d1158182a9d57a4ce3245622915cb74245ba5689fcac99d4c2ae561724eaf45daac4f8f5dc236520eb2d5c85d9ed712f475b984cd379b62e1e1972ed2a0da4d45eed53095c25ba9d55d1cbe4cd5317b8f5dca1a575f3b8458475ddcc50d2b8493f8cd7c51d435d95357e570f0424ea6d2f86d212bd35aad1e15add26654d5f95c3c369092e61e8088ca74c5375224655a5110f4049a212916e92b42d5aab099cae1e5680ba6b0fa124243dc653b8512b84c0d22bd1015c899a570f4b6524fc2a4915c93b338c92d51c93a534312251cc25852b2b849d4dea1)
(br 84
(k 8 13 0x3dae576a105f3d8eec906f177571ec5ccad420bb2454226663a4d937314264cdcc1a5a2aa4cf178f8c8933258e2e4df0f9d84254224d927713964a124ee326faf8fc26c8b5c919418b94690d03baecf62226f45ae54209cd5d267710950a5a83119212a1a689d035a46aac79d9ed92511f23161242c469433b24a2e6ba21e2851ad596cce3213b639dc1b542830b648a6c424be1dcd293649d421e8325a85a571d103a0a462221f3b8c824a2c24859458b67b087cee321642ba46226f5c92d40c5714227725b4903a997c92a5a233932337b5084323b47819bd92ab)
(br 72
(k 8 14 0x43d1d44531267191415c888cdd424adba6486e898aad931d277199f813a5cdcf16283839bc6666464374c9c198c509927523237519b9935445199bcec4ed11ad911354d615e4788fb9ced435d9c6ab9391912580c0c12b9aae6028ca8413637aad724edbb1187d445e8ad266b937855622bd08bb48550b68ba0ae55617ab2c9c9da3a4ee57116e89f11e4dcec40e3ab924a15d47818632a20d71d9f9bd96ab64ce443c3075595b7622099c66c288a8422e828caad731523240d438e8af50454d37ad8dd2acd3cdd773b057aad3b6eb8e4e2b423d3762a84c90739b8bb559116389baab11d28ab0249af16a18c42ee828e8a14ecc788e749d84950e0c3edd0bda08bd9a8dd88c3e5709)
(k 8 12 0xdd051469562ee2213b4ad76ab98ae4988ab5044ae17315db240da8d088aaca136aec5089c8a28d262a1af823f7661131dd9b5568b5cc545595a36888924c50dd2ad3ba0ab5161565b119aea5a491ba6d5789da5a5b21a55af49382bc9e769582c95cbb31516579246e896b755e6d50840cdaab14224f3b2d89d96caabb64c243185ec65062f556445ba23d720eaaf2ae17e1eab13b9a93b4588b3784dd767b0bb3d94456e327547ae42ecf64188cccd0f3790f0bb8790c2327b5d9251ebd14d349f221b4d22b2b1913acb612dd5089397319276938834983f136479457232d573105d91d1e0a2bb4985fe56ab81c04424b95a5765a5561094b4daab37969023d34f655d7715ceb270ea1d4e61d48ccecf6b947a85929d))))))))
(br 95
(br 193
(br 132
(k 8 11 0x19610b6955d93290ab90c6e9ad571d06f0de31485b4924558ab26e026d94cdc5ed92b5873252879462f23a605579490f2746ea265b470c9948c9399466b55d0caa844ca58a4a856d54954e8b0b250a1269d2bc18b011191ab24d637ab90104f2759258603290b92793b1d368549ec93156508ab5490146415632b13753a6b87cec0d703558712ab895853a524aa93baeca6f60e63f0d6830d6878782249610a6f5690c2f4966b06d5e91a4494750602878bd472b)
(br 157
(k 8 13 0xc903d9a4c9809b46284aaaca164a1423b552530f808142d535c3e225ed271261bd5c192850d67313f616daaae2e3333126438bd8e66b55c3ea2136b91721f432667812e5431921f110d644956509730196a740850afd3d85022ab8b4e9ad0e2668927eaeaa37b2f699a04b93d85ee66c9232232bdccd929d2e5360bc1b65b0b10aaa8b6da64a4a51919325bd9ad56a90498d7419399d5865a26e930d7030549aec32d8e84d9272d21e2a47326e562a63a3d12b43a7e1ae4e1ce5a67888a10e6274d535a1c0b22b1ccd6932669b834a85aa5ca6e32b5)
(k 8 12 0x99a76a3250b9a0cb45a89d29ab943e5a3244cd3aa92561a5932d92c04518287169b02e4ea6f21d6acb0969a4850ea43a85361461cd0ea11425cc359747075141c7a6c1ad9687c5c2e67191192ab1196855cb41cca355ca68628cb54544456a2ad0151cb65610eb528c156a9a08c92a6521566f1525aa1e233f81c742d67b15114286aa592526029b99899d24968b916b5c94b4150c049b89b9ad6a2b6506a66f51c465727)))
(br 186
(br 132
(k 8 12 0x1290adab62a5ee535f24e0bd50a1c9328e524a486a4e94dacd6142731272af2956a0422aa1a3ae5164a55f0852bdbc9a85eab6535b0af8e96f21f8b9697b94d1d574306d2c621a142e50e8bb796f157b7ab66d135ada8ebe094a851609f571637b429b44a73612c1bc0eadaba8e8f2b30294885558569922b542730b636859a161e814989a8859492956da44a519326ef5715594d16b65e427d543155515b5794a3a5b2f62c63a6d09e25296e655745c3e8f3b)
(br 162
(k 7 11 0x15b518c2a853a48d4718a504526b723db8c422d5ab31234ce06056eeeff339dda553290b5449292770f50881246476169d5c9553149189d96e8e6713f85a0c5cc7553110a15c856a8450955589644a437a055a891162c84ac6a8b50ae53a2e415b71a0a56895a90b24a94ccc50cad5301)
(br 142
(k 7 11 0x12d23228f2d44ad444a728084ec3c9da6eb58cac4202ab96881a87159c941143a0a032d5191120688ce4444fa4dcb481895d1ca1c2e5aa33c93b2df0313f51d46cb4e89b28686a1d6ab91393c88caad0a1ac12ba3cb6026d081a06a258c3d3ac92029c880a54851479d93b4fe165bb490306b1b83aae4b689ab9030ab4a8eab951816e02814344350e4dae56aa9)
(k 8 13 0x3ea472d087589162f547150b8ce64a535395065ac9050a5b4142e564b4afce64b010b54b44fee333858b54ce471914d13b2950da71f85073ab9941b3ccd0e15594d6eee34f2b24c59cdf33a99636ac5a8b565a4c3d88765ccc568949b5925c451a2cb6d46735b91c9cb081ad8502a0827667392c2374b9a0cb5923152d214b69513ea741427528e99cd53ab918ac08fa07d62da6b6a385fd39b3d0452d54b4c9410e6b2d27bbfc8e66a994939192850b12e672878c7d450fb6863d7f99d46ae9d1692d8c915b292da9d0eab999aa4c0ada28572b58c85496c51d5226d47173395a99c4e8d55089d13aa1499390bd5b53b232ab2da3c3e233b))))
(br 200
(br 84
(k 8 14 0x4b40d3514e64ac910b9585550e8112ba6a764b0124616b6b26c5ec2e67192b6253552325465347878276032524b1915792947556a3299992910192a5381155b0888a03554e919495565518a928c0c953a949a45aae6724a4274abc095427702316526925280a944d94a143014aae65b3b1299d963cb91115794d0d2316a4b73a2d6022536d0c5b693a692e6d33bad841a743d95729a94d26a69d9bc9d894cec768799c9c49c9dcb4419474ee1f23888439121a4438129a88a4aa5222111adcee4e92d560224a890ab92a8421e76406560328145ab40626f0628540b14b48274b367222a180ae6534515f94927057358a1558c545ca6865055f14594d1e5655424f9d2ab01ab856c068b5b145948aeaab0f96d1e7709)
(br 100
(k 7 12 0x204da9307b4688e8579e4e73b15a1bd43291294c5424c49595d2aab42c24cbade4c498ce4a6953939299d86f25265137574ae6351125a6895d352998981555299d84c988c793b43abe7210a9b20c919279da1ea237998a69ab3124f012c30926216295196aa204b19ace4da1426b276930439ad62425429b23a8494281aae1e9d)
(br 92
(k 8 14 0xeaa125443887164ea255129b0b23a819cdaa108ea5799af9651a0da674493106a318a121a66246afcc4772b2065a8afcac58c73a3ced232ba66cb0989432b218a6a765d10d349965099e669b15a2569998c5a9e4864c5671975117a751bc2d0e9d01966350d5a7925a36939035989426f3c8cb4e9d52a284630aa284f26f12d3793661408950d218cb64744a8c21e5654545918afcac253454ec8c5e0a2ca45f3b212948f249ece5950c1b4cebc81b45f3b80a86b62529d272790cb98894d15432b3164e5564b4d20e30950d0c2cf451e6720ea790c694a765a0c24ea844a8ad3096e133ba39111e43a8a31b4c628cf32d142444a1a38a195c56168b)
(br 88
(k 7 12 0x3392606798a24935a95e4240dca544ad484a168a65085abe2a465454285ea4c498ce875aa04455093690912b0f2aa4c64a0d481ce62a2847120739849b5162130f056c6e6f84ab50aab20211d40663693c8329e45922aa2c469217a3899c28f154a9646ec449a81968a9a98d552c8223552ccc4f3019c8b543c9dcce3206f45142809b41173595947116939dc3e129d)
(k 8 11 0x15d88964a18d64ee229d08cc3d5651d5e4c5114eaf451682ad06b22e8625a51e3b37357299db144b4f243d45166ad4e81be3b69024e7659aa82c8df313cce41e677195a90f5144ea122ae9d59ab49d8f21ac3552659b38b4c44c08f3399893314b3b59ad5130113b96929a28a31150f32d98ad65614b3b24651e7745879291e49a8894a68a4c44ed2b94d15aa9d2625a512b580887d0c43ce606945c3ccb3b12b43d3abd2869395b21aaad0c56e8a276ab3b9488b28a51d6c4a5474795ab612a1)))))
(br 179
(br 153
(k 7 10 0x1352628cd1c466164945a96db1c668e8728a51682a988ccb56b24acba3854c9496941b1c66177126251c51ec70b8caf4545553176937854d54a8c6449ea2a2a1ed65168f2904e9bc2aa9d1da1c4e5520a91da1d5e5553b29938af080cb6fe938c90f2548874ec06d23b0bfce6aa32501b4d4e4a08735aa4b0925548d5a537f968554c0c96fa9d9c8ec2d6aa17daaa76721d4c92c30196e2e333b)
(br 157
(br 133
(k 5 7 0x5fda7b1c748885b2028bcf84df3dab19222e03af0ea64827a822d80e9ec72d)
(k 8 14 0x8e89caa64b7959424b6924880c94da4656a09fc96d24910193901929b480a22b5bea7493a72819274e5031b8b6ab04eb265ad5093d74aac2455e4aaace49fa5a2a67267e18afaaaa92be21cce6d81ca45dc6f8089ca5b0108b568d3e7e8aabc26522736927e4e46703de9e7e2fe196d638c8203c3cd9ac2f0871dd8c55a2e4f5b02771b394fc9e37869d3a3f1bec63244e97bbf179013244e8af36901325090f3392dda48488927603450969aa891a727a0602b5138c92c458af42b4562c458c048eb24da66cb76902b4e9aab505b32afe476c74543a4c273694b63a2d6322baa2ca492919494f25152594ce6f60b6274b696d5496cdeab08c964c9578bdf0cce7b0be13cb61525bb6844529a2e8c4446bcd98dd189cdec94d1717c333a2c1694eeac8ce9c8e9692d632145c599e23c335a1e7f47))
(k 6 9 0x8715b94a3b5f3462d28b516e6172ccc744062345c99412f6c61194e850c65115acc4193310caa0c77163245ec66c72d9fc2cc0896c2ede32496cc43c9922954554ca55743)))
(br 175
(k 8 11 0x2ac9327296849ce45596f24d17098e92d5145095745c265343080cb45cce616282b7c0c80cb63a2ab290aaa1c19d162f15cdb6f06b51d6e132b25a5c5510cb8eac67323119129b4b244dac30196846955b0a74ab12554ca67223aab4a61230b452532325a4b4bdb4c66b60b71d4945ac6426d9223b698c8c08f28722c19d429b80cb6163242f36964a03a7192172120e61a83ed230a1c057691b4b58095d273b)
(br 187
(k 8 12 0x8b24c371154a6b65f1564995d2728a28c8715a9cd16b60ea32d0ec92ab19b1c8c5e92d64856e6b1549e1210955dbc54857dee7264d6e5343125bca9204395eab0fd795558caac0efe4043690a4eda44b49d80d142032d2bc3c355454a6aa3545565339058a7603459284a4b61397c4a61e8095e6fd324a405aa5565243c9cc94d1ca6c3ab4981ac6e24caf57222556324652780ad4948ea568426aa96ca4274e72780d16b604f648a2a84c580cb6173b)
(br 67
(k 8 13 0x1632476b286424b9da49698676932c64667733080d8e160a14a68b6b998446b7450d0ce5621525aae68363919552d6aad8c4e6aa0a680d8f56930a2c452991929848324e72364d6396d6c95a321b4354ceb596c2c546528c8a2c05422325493a35aa86059355192408b2a13995b5ef17339ddfc998370aca29458489aa53458790ca2cce564b4203635165b2b101a0cce1627343012ad2a994a23452736391dbc5145eca6b62ba426ab7b2e6932e73312d6a8aac068a94d6e760aac06669d2b7a72562a4cb8869d35aaed727)
(k 8 12 0x1634d880d8d470b14621f11065d36c6c949893d6cf7232b602ddcd5b4993e4e0d63d82d5030121ec94993eff3b0d61454e6172b2d64998b99c3c26c939dd5c21b334d8734985cbe1cc999ec9d88d3a9926b238202318b92fa8cab85cac9d8a3999270f04dcac5ecce161ee476f13e3c4e8f62245b28a4ed2a48c5b429ec4e84ed6e76735592b40432d3ac910b9693342d7aa941864ab488a12b1096cee02b51232462bb58a10e65a963019d894c8c80ced96404c985a752657))))))))
(br 88
(br 186
(br 85
(br 147
(k 7 11 0x15d5b15a47aed532a6212a3508a318f47aeef383043dabbc90f0611e8b23243ad87b0a64dc4e73f692ba3c0fef3835dcec3583ece4bcaab19adc8c54a02e322a84915508176a12b6134942848a3c406fa9b9ad5f43)
(k 8 13 0xa1ce443c6460e0685c9417c88a1e1f2303ece4a3c3c2d69a27f39aacae22324bb16b0f15e2bd522bcfb398c84894160cfc4897a24552244c73ece64b3b05261f119196905917aa9bd8bdb7ce44495311207013e64b4528650e6e0adab8d457953398c9550a1aac54808354ed53a48a1aac3e57092129282a3692367e84cee324fd4512aa90dd8a96a4ecb396741233394a8c49fa4a85216555152a33f9585cc249c9f492885b0659cfe32a99d8fe220869d14731a8c2b50a2129fd549d8dc4fef62b48884a15466f13bbd85642d46876589d93f3593bd38fc9ca026e88f2126b4ad1c254c211cda2fb7b35a1d5e4d447d0457895abe8f12bb5a4623a1c876f15f95a460fa872128fb795c549926ea026b11e5985ccad61bc83e95339b3d1e071d))
(br 135
(k 8 14 0x4cc4ce9a3f13a6394491a4e24615e669340ca2214c68f0352768a870de144bd4793343899d346eaf41116eaf522534bd4ea3c91a6687b59ec10949c9e861449c94758f16b5a1e468b08cdaca690ea19984391e4ec94a3c76069b0938ea4e5152799aec29aa0c46d628cc7ccea611311047d064a17b4988b045bd53a4c56c609d50c068a306afa84bd087508792857b35087aac46132b1432a6a1a4aaa2aac28afa3e86bb958bba9e9328b47183bca922a65157769aac9c1f57616b4dc1cae224245c8b54e5bb118e9610932852a4750a9d09d245273926e0614ab1d2642c24c19222f2256aa938ead6333b)
(br 145
(k 8 11 0x474a2963958a3cee3b110f9928871715571e2d6ff3b8cccc277558886493748d4421d22b58c8d3a1ca1951aacee3b270659526b3150e3741f57950dba21c08c92765a9bb110959dbe41273bb6c66aa05e99e4aad26a21d3b469929d1635789aced7a2bd929125631519858498ec62a32292e3093d3d873a5de6a6b9dad51e22c8cb2c556227cd6c8c8bd92d8c07d49a3d8e5b491719733b088c2d0e2d5259dc74f339)
(br 155
(k 7 11 0x5dd76a6c9c17d7645c743264b031398a93992a33330be374a12bb06a383785da44ee63142b90633795f33a753621285222b52665aa851e40d110daa145cac4464a1928ed04554c55a8bb50c44bcc664e095aac741b64ea114d4a9579ac66133b)
(br 55
(k 8 11 0x93a570924e4ae228e93b223272031daaad44044ee83099384ccc72adb45a6a6639f432c3ea4e7291928429264dd7c31903af8854783f49cec658b9489015aa1e3ac907d4e823e4ac1a082f64ac124a9d22ab99c824673251271d7c93f4ecb99399dcac51d0e4e6771d2a666e7671c9e22dd11d85a4e42e664cc31c59aadfc45c9c244b52c9bf6dc7f3f2a221d6a84848dec31d27639cd7c31e7226739319094e49fad40af4f3343e6e7719)
(k 8 13 0x5191132484aa74147cac18f2bd38fc8e85dd0e4e2d4dd22c9d19216b6f2d6bba0a3e578f12b8491d23b555a843c2c0fc5d95a796391d2ed6b3b8c89da4c174b54293b3ca3c958b938d968764871cec478a35cc540dd1ec108f2c88f5dad5ba24e95c2488a3a4451da0ad4284f628f3b4789dccc81c7471c9d0ec9085a1e662162a47d5dce41dd8f2711e2b44e96ac92450f339dc648f730336246f6779ccee324fc37484a7319278a7c64d73b8e864c2d3f1199f83eb74c99ccee4a3744251ec9958b5050e2ab99c9f2dd038e3ab542424d8f399dc646605d891bd9de731927211ec9050d1ebb2f37b3bce5039dc74038cee916e993399dc94455254ee7284cac8f5f))))))
(br 193
(br 132
(k 7 11 0x50cdc4a849b1cabcde6b190aba18bd977439b856d5463a3424cde5a66ec908c9bd66a1911aaaac2ce3212b11aac3e771d08cd9c2ed0fc2864a1f4db2836cdd0f9aa84c59d80deabbd97737a1c9c51a6e31c143559fa4f415594112263c7592095286ab41051d4ea2b7cd61f2b)
(k 8 12 0x444939496ea1f2509555632554c52163a324e31332559287a745785d2267eab929414d49bb1ea09372aca0cfc1bd93339d9331419b992225573b93c9582277330ab9d9191559dc467f1d13b8e91da0919a6a6b275ada40d21948548da4a924e99825752bca4682c9929252d44a98aa9055ab58e5ad2493be63a2e655cfcb0aab0f13726f0f81c946e86eaacaacee7e21caacee1f2b05d2d67616a6721e7d2a6572788823d762d29db28bdd5463d8e932ca858ecec2aaab9dcfc244b52caa15e677270b2d8e8253e8e5cc35830a4eab0f9dcce3351056ea69221f2542c4dd4d5c8b1d5455ac62864f37a4cae221472c335a784de934717341b1cce3315))
(br 179
(br 140
(k 7 11 0x42cbe9c65a8b309155a5421c8f378bb55ad67e17337b1e1222c49a4aaad8c5a98e31c5e91f875f18e584b5a384791d777305acfc9d5e8b51777357aae733b0b59d8a3aed0b16a23c1e51e5791c17b475553ab19be733bb982f53ab1d1e1f33)
(k 8 16 0x4ed3904ee7e6f5a880d15574114199943bb84dc3c375334d9bc375c6aba988710e47080d556a24c9b649116e9bc4e6d25060240622ab9dc9c1bd0eaf8daa8b799d89dc4527aa86f11e4e48e16a2b61211e49d8ee61364285149d8d03cdda4df3b103438a0ced5110e49cfc24e073937d7d925144ee22b5103af8935cc9fd7e77396e84456b3f49c93d4413b57c0683452bea090332eaf15eb56ece55608b2ed274317ba3c0e1f1d08197685ced565142ac559f6773909160c45ba2829527e9389ddce66c1267510a92a691152122c112e34559545498d24d474cf1e6464e9d9dce5925bc58d45a3cce1f25))
(br 85
(br 132
(k 7 10 0x49c989159bc0c177379a9419394912aaf8ed0c52480cd4326b65dd564e2d2abcd63257ce32bebb2aa1450132923478ececaa80bea1459b49131e6e4445dc9e822f62851145dbc5acbe2bf3b47aee1f2b)
(k 8 12 0x60c9448e6212398dbe3b5120226f0188d1424ac1b49254ec23cf94650b1da88bd40491c468b0f24a88a6227435abca9135b692298b06d21ac5ed739daec88d6e8a4648c91912e14a950ea3271779b931a388ccd4466f731858a4c75319585ee8e2ee8331a1c548a863d4f80cec7e5e53104955280cef566b26a5991511d1e061364328c122c1cd879809bc216a3aa898d1ccdcec6e876589da639916608121cb3314aa7415a44a44de2b50e0b5989e424a454495a9147b057a19419523010b5145012c9ba202811e4ca8f0ca1acda4c43754148cd7811b8519ad15494f215545287150f24054335ad51e891224382cad4439129135823a2c5547e8736a555f39))
(br 67
(br 135
(k 7 10 0x22a9524699d84a394f999234ced67b0799189324ea1a1a2c818819434799a6caf9155149aabf09135afa8a506c643b7a672b0ad84939233511435552a50a746aebe27430a468e8fb088ccd49accd7248c26d3a8f23b474ce8b3b)
(k 8 13 0x14513980ad51911e2726d2c95add02b958a165b244ee3a9284ed22b511e5cb268213b2176327642d5f33a3a3e3247115a2a322331524ac16e88f22a675a89cc2d0323b432f665a0692a333b08aad51e22ab54ecac8f5f1332665c9c763079b4971aa9811020ed3a71d56c77f9d838e4f3bbb893142b5375190b59ca662853a4cc2f68f3947d8499ae449527b492549dba8cb8f36494cb11ea29734111685b7442d1f19b9850a730b40c8ed0c9c87671881d1ce3d3939929398ccec4e6f6b1caebe6f1272324958333b489115a48c9c9294238ca7d859333a881729d8ec468a3249aa4a9898b9724aa29454e849cd73b325228f222444f96e84ed232564d54628e35be6a274e3929e67323))
(br 94
(k 7 10 0x2764b3911e4c667151264ed0947846533479273b37c3c8882ee6f318a888cc42751f2b84a8423c92a32919c80cb4592a3d820a3ccd1f635162add0556733188847b75110af4a943318a89bcc44c667151619dce632b5)
(br 157
(br 31
(k 7 12 0x375194e97357266719160b5aaa329d38d2727125bb88b1bcdd845d44678f0459bd4262e9e4f730c9498c99286e898ad43ca4d931d09364c9458d8f199c91984d7c9291938c556c6a2aa29393848e4cbbad727192e313593a335b84cdc8ead6476fa2cd8e16719998509728b116c75d833909a29948c8de5ac35e4d8f33a744ab1d270f)
(k 8 14 0x23c2755e142aa8c73c99d2647c8c338a13d86749c3c142bb3d879087cae12a1458b51823c9a45aa12a14795c176dd93a3221249e8b012ee6e234792b6462ee1f770929e4a2e4ca2a739f3b8c72c7390d249c3d1e1374688d212a14584d99433205266713a5a89ace4f22769250a3c8081b4b53ce645ad446ea46c19ca1277108284bb4588b204bb09d4d9e5266721222e72aa976770791a43ca4e724749ac66128f2ed7c4d53a84863c95353c8c1206304ee6f57dba11e9bd1c244ee47d7c999222151e6f6486ea2c9b4cc8190a26a69212858cd1e1e630c12d6d20c2a76cb190ad93842c661f1da882d5125cc068a32448c744c63ab555443e03451494e8b9ccc4ede5ba154af88f37a75924cd4791c967228abb0c121f39aac9d1912a2726f0de858787cd453964c761251))
(k 8 14 0xb5182283274c51d42c245a85592ce4a0a8e5054732899d044c6664c607472e70b4790b63c544aea64ae8e3761691d14456164942c6913064b3924f09648af22b036e8c52d6858798c17b81d1c52527438ea6e2d5190a1a1c566242e4a13992d053122b0922b1d95892c3c196911972b92925a2ce64642c4ae06dd081a4536c92564ad0a4ae070f31881cdc21e8b9a8a290b2ee72938ed0c87884c3d172b1fd7c4ac26cd2529e61e15e88a75ba267310cf396490f13649aeeaf88b859bc7188cad6da21e9d12ac73486489ba4d6b39988dd43e8a6b1263c8499acbb428b90f2c7458cc7e4648c84ab24b598d454523339454a34d))))))))
(br 81
(br 193
(br 132
(k 7 11 0x15729129ad9572d2522aa7596cfc4b54249c4fca5ba58529142285ba4704fd865b0f5d91529aa9c9c615420ad8aaaaa16eca4176a16e9732d55d0ca18ab2a72719faeca5420a0d857a51d4144572a19692952448943412aa2e58a28249292a0ec41bcd6123c3a3e6d42510b0d054750cb44297a4a543436e880d4c508b912c6bb19854b4bb1aebf410beb08d69ad0e1f2b)
(k 8 12 0x43c87a74559ba4ae1f1526657c474bb368bb30aae872d15696896ccd2b87aa43782e6e31d96832e83631472af0bb1e6c0bf475ddcc0a12fd1e9f0f99c649689f8b9a3cb63a10e37c76162a28aa5b470b9378b955cfc1bee6ad941a9c9c1ac65cfc96e1cde05aae48635d061f6395c442e5564ce322ed2b8793343c28666142bb87ae53a24eb92ac1be6719095d74f228288cacaba8c3d524ac584878cccc50c4dcae82a9c9d6a4a414db1cae1e141534df2b2e687d3c506572750849d4fba92753faa3514393a9f8755ae4b088110b4a961309bd722c223d726f43cea1726f43c9f4394349c95a871d55ad65b01))
(br 186
(br 92
(k 8 15 0x12d50d33143a3936505339585b4457642c859f442cee8f8c9e42f686869234b51d3e8889f50d4482e7039cadb4745923246432461d44d2f6874709596a8b0b378238ea4a823e1c9a5ed0c91a330d1691e6468c8b8a2280e1c5ece65a7d4f92317b432475b0548f27d9190c8a83acb63a4b68b0b43828240776351763ce1e5a4d0eabd47aac4ac1d58a2eec34196865c9d0f10fa3963256a1c76172d8090b0ee8f1970d8c862cb52321e4aca34d04d47aac4ac8610d3e8788ad49192d3b88ea5b474ce060ea6123c915e90b14f859de320b8d1c47aee5b434ae124b50b04b8a86f43d8b2b16a2458b2388b743b92b219012461bd5f17caeb610f949bc94a1f239982227943d3c56d2b94d140eb5b9692d25b29a1857c9f2d3765709a382065aaf9dc96a4e94a3d33156afcad76a1)
(k 8 11 0x12356d1502a12ac2b64642c4cee62b6ada4c8d53190bba289cc8c9ccac448a2c8e52c521e48e5245431dbb393caf52249486ad4c554c4456e5a0bb56aac5098b2d0a15dc3c31487a865a93b76860c5cd8a12c294e6f56ad850d05355dd7c50a5a234a9d0c50d1250aadbb4795c248190950a3224a204eaa1878488f209336ca6121e494c251ea16291d102892322a519b89d443e8e85a1c2548f40857d0c6b0da8f44aad6b01))
(k 7 12 0xadcfc172abb99111f6f6506620dd5ca031d10188b2d5b96865aad5b0a184cb50f94d1c809095d94154e4e04b6c309afaec80aae3a30b092ac50830ae5572d0bb50896d1cbb5cb765343081ca61e05f08f635dc644a54229f199685f5142e4bea2e2d770fa3ccc0bd2d54288c6662998b523a2acb1ae68e99c642ae8f1105df339355a66282aba1c065b0b)))
(br 74
(br 186
(br 132
(k 8 11 0x4b6b7272f69aa5a13e88cb66f03142a0855b25392af378e8dd2e45d863d043ad5d571d1012e4bd559470be1ad3f835dc3e5a0bb60e82a6cdcc1887e069b0d0e355d4e4f4306ecdd55176b2b07618790f1b571985a9a6edd0ced071a5c49bc46b755939414b4558da3519d5dce48795115a549578364d54358c29ad5622291528a8b074356b763a2b443d0a4893731c629a8a92aca104f63d5706c90b9a857623ca1adae6333b15a2ad520ab50855c05728b156a9369111372e64f410f250aaa2ee82ab0aacee3ac933a399434089daf48aa8556dd4888f0a0b757a57e5b431524ec9dc759355638c1cb4b6a033510a20d8d3066f5082ee876d5ed0427785a8ade25b3b17341c1c461f2b)
(br 124
(k 7 10 0x2a31d4940de354a9b9cee324d46a9533b91ccc4cca921a91a893b2334d20286cd480d056b27091648b6d045eb764e122276915ab763a16a5485edee873b091a1c7647390814044ee32411028091948c8333c086d5284ed43195c86d2d63b2d)
(br 128
(k 7 10 0x2e56b414e45066719273250a3e056a16a31c9d54e55922570f2571116a16a4f26c2d732d0ab4cc60d774387a321562761f0312da3cce4b4f16a16b4195836aaca18792a46621cb4aacbec92162cf5f0b9b8c2caba183bdf656b596c749699d16ac58885ccd4cdd054260d3599896b12b52a2c90b5172a9b885ddcd9dc1d068727)
(br 136
(k 7 11 0x1694487d2d632112b5155d4af49588791dbc91a76629553747121e595e9f6729121a15d55c749590b31e5a830a193a45aa2acaaa1a8321a256ab41c742a90d9c831cd6ab9fa456aa91275a8a99692386855a44ab88f488a8a2bb94e61e790792a6728db6887c8d4122a4ee1f1d13a4ef0254cb6c24e42a24fc4ecb7078b5dcec9fc2e32b9)
(k 8 14 0x2a24ec9da879da0c741530332e3a16b7109f2ec53d768d3685da34ab3a8bb2885daacb530d042ed6a8196d8440e1f0d16f2a5222e42ca7e81aa42acb22243120972b099daaad63a0715590b1d0b4ad6c2b996809320d06da2053a1547d548ab1dc3eb2d2325141af90b6594757ca3a82ab8185cdb4a0c944ed86771d11db084ad6b614085a8b7b1a389b63b61a0cb672c905da845d99763c190d9a92d3065ce9f338595129b6529f4115249d4f439631534fb8ccc18ea949ce6462ac62d3955a44127391a95193a74409224b51e1032d24ece24c40cb6aab50ee3e82d48e5bb3966b90fa5c92213ac913ab99685c926bb2456aa1192488c90c94ea84a09aa56d5103555d3c9fa6783649af1625a9cd6c17739c6a674f142b8da6ce15631ee7394b4b9ccc18f33b9957832e369aa89faa2930de96e0c2b4df3359aa67719)))))
(br 150
(k 8 14 0x58c1418ed7e7e2d4b48ab5ac74cdc3e8f03127147a0b071dd58c1df4bed341773aa38c7af835a7cafb1f5618f5fcdc7480835a7c506c35f51f5629f61cdc3d76add0c4650fa3ccc51e322d547889634fd434ce624c51116a21d95b4969a0d1c50592173891736180d0e3b0b08f4cd7223c298deab5a81b53337ae45e4c44e5562ac9cdf44ed84df5713a2c319b9cccc73a83dae4af31c2851e1ecb6172639ec285728f23dcd5f2023e53a3e4a92e672ab5d809eb55da3c2851e233334391c47d7c4995f4d893282aba6d732f85cad50e5b18e605952341ac93b0c75275a88f26d726f1195c892dc54193850a03274e9815a450a0399080c9ed246531639ec63ad3410be478e19413077fd590cdf571aaad933b)
(br 140
(k 7 12 0x15d88c2c2a55b5aa4e1772dd34aa95a50573a6b1c5c9928ed861222c556b6a3d8c2ed7256d8e5b13f4398e13a5aa3cc7e1d7cc68afe34cfaf7655d96116ab9a3dcc4fc8605b3790f3fa388b5d96512254a038d116596f747b985caf4458ada8e5f9f96f86ab9ccec9d906127a0841d8e8ebb0b2e9ea254541b1c2c2d6aa17347556733bb98b1d045097ab1d1e1f33)
(k 8 12 0x4e49fa13411f29f82161f438485c96564c2d03988b501ad57015ad744c4aac46bb3f09d2e4a9b0836d55bb099d9530d48fb65a3c0c57d0c6e8b0b768e212ddb2cee731d10f2773fa090110f88aa4a0aa6c9a890f20618d55aa42ab1a791569d9db26732510f84854ea29cc3e3a2acbba08b5d06662845aa03412b6a1857aaea60afa8aaf06dd718f9495012224e424ea70964d544e5f254e1256e22dd0e31c6b2b079b3785de0d33b995d273652bb8355d067727))))
(br 153
(k 7 10 0x42c49692aa880c9e82203259685ad54587072d8ccec4b61624e576336be1a0c9d93b648b58aad8e7701a09472d33b9285a6770196816da7509725d492a5b47b1c2caa89d9c9559688f2aa3bb18b54d45cce4554ea64cb68f3b8cdcca88a8a868e2932958c51434e05425154f96e2d361130304a306eb49119a08bd94c9ed70f)
(br 157
(br 85
(k 8 13 0x4b49c85a97e7f1924e4652d0ad2d6333f28a5173f27dbf0cae901968c5974891924e9b6d24fd6b8309b2d25aeae3a4456951447ad67f472aa50e7260e7e25a18369d5c944b63b4781854d1d834e527011341c1da64a23c2ca9311a3c0d5e3252716a28b9f9391d49f063268fc3101326d23263a1931da3c0c8625a9f880e6e4fc324e49f87ab2522867e4b51d81d1cb66b23a6ac406725b968dd464dbb564312257a5a225393c96e4ee309d809114644b6228ce8e7f0b)
(br 175
(k 7 13 0x24c49c744ea4a5a6520ad8ed1c8fab28a3086496b39426d209aca51db4c242b4b66ea4a24e3a8cce42a6020a92db26d20b6c95acb7361724682726be1cb7165b33e7c19329466124a423d2935d1ce39cdec2b5522d5422166702b4a9b4ca52685e6c2da3b2188ef0cd747378c9232b92b43265234a84b73f)
(k 8 13 0xdd2848c9842a41a543c335893a446e8a9648a950da5272915d0a61dda67e32450c64b5938a92865ad50a12a6b685ae49c84d94369968c9122dd15a808ad94a864ee3088ad41d8a1478916453b6115250aff2916a2c2b521e0cd616a2d6fa9d2022d62345113294985ac75191633acb6165556328b2d0b72771850d05190a9968c9465238d1422d9c638d7d6ea337b13a38d5a46462b25521926b129409727196c4a67e4a61238e4e9150da48e88f27f19b0972b5cd9bc42ef624d0bb191649c49a4e8b5ec2f68e1d6160edc7633781259cc652db1d1cbdac6e30464ea9db1c2c8e3550b2f6e3111a284467e93e35aa285c685edca28799c8439fd1cb773)))
(k 8 12 0x253095ec5165b631192f783adc9c60e4a9681ae3aab0ab94dac1ae3b5f9f819b55dcc3c8d77b9cc74338b916b831925cb2c5ae6e3a66e1f2d04b612a12aa5ee3ac9af86ada4a0dac8eded561aab95161f29a3c0c55880c76e62d432b69ccc742285f5584fc4501b9d17266ac4f9425a86ee9e8227c835edcec61418885aa85118ccc43a82a75f6341888aa63b2d9fc2c84a6218526578adda4516be606d2dd2734194894b7541094ded57831162ba55d0440509b2c3cd76b938e310f5ca2c7185cc768fab19b93d6c5a8b580c2e5b43))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 112 238 (0x800408000000000000000000000000000, 0xc0282002000000000000000000000000) :=
  (br 133
(br 102
(br 101
(br 140
(k 7 12 0x2c44692e5fd844f92357c6c51b1ce3146163638d9c64fc58c6ce32cde42f5222e28d6c82fec261057d84c24896431d6a714c80f29f358e34d9644e98e71123d69231226fc98666c691ce6be6558d54246795c89aa2ab95e816b419653abd0978d9c6af2669193348c838d9c6b50755f8915aae532272455226ad3e791c6b558cc45f96220ca35e84faf44193eaf8d9012469f39572a1)
(k 8 16 0x262d93e48e84089b58ce63701052c063a1731d49672366aabf2c251862cac3e88162dc6c6097d1cac10f2b519153193e0bf95a8d7b6316f2fe564fcce621fc5e9734515995ccc4aec73960858d0361071b089f2fcb950d645c84ad5532494a152d449fa5613f2bb195d2545aa949f99cc5b27c899abe87106a118e165127ca942d6bea38870bfa3dc55fa28b1caca2c6e762e63a8d80cb45e4c59294717aa2ccc9c85ece62e1ce2b531534ce2e8aac66226256539a2ccc15e58a067231caa8b1b4d4e672580c145565a2c64a36460c146c8b98ec6c274c76c8a2a8f71025f0fb9b1cad732d989f2145b8b0415ec1929f45865a2bd82c515f929f3551722bd4719f43d7c60973634f85aa0b8155532146b558cc67323))
(br 81
(k 8 14 0xd95fa0b3102f57331a3c6492857a24b90bd92b666217e2fe4aaf15992d5e0215e898bd16a9fc0ae46c86fab935083c2d1d7a9d8cccc4c4f9406aa2f48eb65015fa0a1222468f3115e2aa10e23b18b9a3cc45ccd57b810aaa8ebd98b642e4df578ccfc2c60a1556a202812e407598ad5729911a21d6ab15795548cbf18e5cc65b223254962a70274e3316cafc7c89d205b2952321d57eb95ece42c3352f4e21f5022d4810971d1d48a8eabd22640b1e5aa7e62284c72624c4ea4c53eb98c850a9b6306598d14419425e8991313a98d7e9d11d0de12a99989d57ec70ea4b8b54fae5b27c9452aa9fc74448c754a945c85ccae8a51d438ea7e032d)
(br 77
(br 95
(k 8 15 0x4cd4e62af26295b64a58d9464b3a63474ac639b263b182e4d5c9850b5697190d957c6c98ec634f935de7629c6cd54c9a5cc6272d13a2bc40972d9318648b9324c6af24a98b66a7390d99894a20355041591b69539da5ac99897464d944095546933395786c9012a6c9408c95c8c95943265a896a89c8cb1ec73d8b92022dcb4a106e326cea3b64de2026cd546ccc42c84b68ed521e2c465b2404366b38308620cb74796dbd0f33)
(k 8 13 0xb516a2e513172733bd5c928b92d482a3666d4b99e0662266b98ca845c8a964825662509ccb95ab648d9c62671b60899c6ce35a8a2a97314e4319c7875ccb40fa899deae2274b214466267196e7613d38a021fd4598ae413e7f269132db041ae022bec9294871729f98ad65aa7266718973d92d1f21532dd7d933b0c998ae4c6c72de1928cb54b93194f27e26718a9c4f0e46d4f1923d9312aa96ebc7e1dc1f99b3bd3d3f331194c66658d33cdd1d06324b12667b075b788610125cccf6232326aa591ac0f4b1e3e673131c5d2e5bc358be8b8cc6a9022841fd551a8338cc1854efeb79612c37f5be334709c8ce031799a267b119b784eb2471c668e234c91639cde48c93380d562e6327258cbfa0e3644c3b87e834092d28431cc57271a7e96af))
(k 8 15 0x2856214258cc4a1c058a08dcd632a11b2284630fe6c9e50e3e4469427f14229b66c62751989cb57214a5a5015092d91898d160ac113109f89a86322342853e2766344d1a5b11a7f96ae482a7650ac54e062ce49112396a5d32b90f946a9c82a46b1638a10b996c04f92862841826380a368a44ce3ab8818288eae4a3973313e646142d52d227e26b938e325b2627c880d160a20d230309cd438d354226979889950ae4e38c9b41066113e46ae4a6839d853ea196898942d511398ae632d95792d17263c644b6c70118e18e766c8b93655f3913a63863cb48ec644c431e5a4b6df4331ce5729923a44e328a94528a3fae489c642055e4ad42d996b557e8b))))
(br 137
(br 93
(br 162
(k 7 10 0x1352a496da40ae8d27e5ab915fa485fd25822d452afd733107d6092d508b95a812ebf3f5fc442fc9db763a9984fd7e6edc46eaf450e635f8a80c240d85ba20542a509e5bd67b0961296afa2f495ca34102a12e96a5cc5b39a4e5ad9)
(br 92
(k 8 12 0x1770fe234469d43fa64b7870feb78324ee3fcb6ee052b64ff2d8bd2c4583265a59398a514b2d23a26e5ac93b91d4543651a0b6b564cb51f5f04eeef2d3f8539332d45516bf22a969ba2557e262c113396afd3246533132afc545f850d05820a6a51821a96127a85b32d46839cb4728284da471494c96e5a8f6495c366324669615d7e366661199fafe2a374bf06d5fa645f957164b7d2ca5b0f616ca344e8a5ceca4a64dac9969ec2d65a52e223740eb414689a9a5432d6085a8399a4b68b89d4ccb5929f)
(k 8 13 0x2563022f6635fa1cb44b457a489315d0612d49593490d9a4c66e7332222aaa495f3613258cc4549225725a93afcfc12a508fca5ddd921759fa66c92fd26284285833125b114644451950832506a12fe63972b91905f5fac4a493ec1133928a8cce32183330c1293259996b2d98b26fa9d12d648365ba2fe328e896b654b5518264cc46a1372517f190bf6c8d939592952c8d9133b2c649aa32549a464a2b31115083b28e72d6ca95420b149afc4fb044946d509332672d989333942851dab93199cb632c94e93f266a1b368327615cb3a7e67730d927cab9ce5a11c4b18b24d92739fd7d1f61)))
(br 81
(k 7 12 0x2bf1525a8b8ea568968329bd6a4b5bb5f8ea942e65a0fa48a3c5062ab98c857e3331020eca8745e33330dd4651e5cc5447825d7d4550447d54ea12c58c6547a1d072d6caf4a2857c968e8b54fcb5720b59fa5a8f0b52a65ab92462e65b4588b142b48d0fabd6c82a54596c4420d1d5785ed14fad940850c44578de2b526d94e8a10c637cc45085ec541d4992f6c72d9892c14313b5198cb5331d2b572bf)
(br 77
(k 8 12 0x4c48cabc9895e25a636cae40b341bc857e572d9895e24a2ce8399c542857959ec252e8b2d14596c445a8af8296357c409734b96cc53ec129682852ec35114b1f883c7b66322e53e0d2b905bab8b9262d55aa9c9d8b7a0c979989fa5abe5ac902dc743663a36507639885cd7c206de5bc1fd8ebed99595f05547667af8356aa3bbfe4c3e8d9988b52debba0eaa64d2c2df551f422d930988721a86b65059f5bebe3244e9aa6487f2d4a15ccc44c47d378c6d9b1cae5a4c43382cc640c91adf53a3257252dab311ddfc6c8c22ab4946850a634909d594b51fd571e4ac8c9b35543dbe66bf)
(br 73
(k 8 12 0x222c516199b244b498a26224fc738c88e94596c458a2622a75f8ecfc2d4e72d64a9c1d51e568b09314ea0c8f2b57a4458a1aa41931d3cfc6285b20d1f331aa6284c49189edf8f45d1f2d64abc2d44496a834745564aad6c8d90b18a9b2af0d98ad4c20c58c75b3454082867e9693f8ac65113245689699456c550e2c60b675d389c4cede3f133b785b10e7e8757b65aa05acfec69996250c651105ac76622c6834765a4c43ad54ad99b640fb6599b253abf)
(k 8 14 0x46472a848cabc6a87e244ad43b641b65a172970d596a8aa104b6976f4fd0eaf02e6fab1c8e8a9f88b14829058a8afa9498cae5a107632b51721d5e2625456931a349e5722948f2e4b4cc6c20cbcc4cb9350c5cacf4b55d2b048f1e65afa2220a6d2f23faa45cdc68363a2cb53ec111d9895f15fa4b6656364812741f5422237950e3ab915e4e9695ca6420d1d5793128498a871d5cb565a2e4238475ce9c589a72c4995c92c6f12bbd86c8d9b2af62e495b54b75fb7895dbc475b211d8c514b1959555bc5c9316cd8e3a47d3a1e7ebf)))))
(br 142
(br 100
(br 123
(k 6 7 0x48a9c2927d9dabc5c95ecb0b49cd72173513eaec5463224462e33513e83ea472d0fe12273a9b2d722a74716939ae42a323a3a3d5eab)
(br 156
(k 8 11 0xb0cb41232586b2c47953c5961a1cec6282255f732835792865a5aab26296c5c92d7d2b5922e15325af95109548c94a895392c5c4c5962d55eab18a45ea6a182d51eaf245273bc893b2d465849e2d439da544aa4626caf4788cd44fb25baac461eeeb18b123351ba8a4d7d3b21a2591b43cf850e773509d65a55720ca62da44ee4ad9578bacec929418684ada663534dafc157a8ddd3f58d43af95157c54eee6595357aae473d)
(k 8 12 0x98abcd9173498a88b4d4ece9150596153b4cc45a923759da5450412691b3cc42a73ba0aa6d257ca9aad3b0b5c8b5a4ed2a54d239acc6a224b414c5b2b1276504a7da56a2478f0b54ab2c4b95355ceea33d063578af418af57c41d8cafd0d762bc32ce62bd075350d5650c53d56571b2276ab489bc6c9634ed235f49cfc316625042e6c73116980a622ecb52353603cd0557435cd9ca08bb57c50d72ab80dd52a0d940d445fd6955cc412769558a3a776940abc36418e76c7b1a6c6a89d4aae57f2d)))
(br 108
(k 8 13 0xa49493e8e6b909f26d724b576dd0b3a7c9b5c8222935ad9d968710d4695a2749fc34c19dc4fe1a815a8dd09c98c3a8c74146ab58e15b192d42965add5d8b5079143afa3d6b2d12d5a9bb151752ce54c465aa55ca8c5c9259c865975499473f8c9195a846ebebb6eac4a385cd7e862b4a1abeb92dea3abe9b958a988aadb5f506c7471414c6c73b0b1be91a22d726050ea0d0c92aea4c541b196f29298a83630a1d244e9733132d7f3f239c84db54a915103151cc4fa6aa644ee32264d598a74a0a2226daab996837a8c18e40a65464b10224d6298d8ca996d59d273b02cf3b31d8d1651ae45d68eaf04c832ac53a63b18274adb3e9d4345959162acd8d1149a1e7ebf)
(br 128
(k 7 11 0x32c32ece9e8cb356760b965cf682b5145b19635c832a4c6592763438a91329daea244b1a1ece2a5699ead6aa32c54afcb388328f06b5a08c72e49d2a4c1a7616349b567ab58ccfc1129308155a8aa3658449534531d7e12ea3147306b3cfd46cb13b51ece9893151afd722ab3f50c3c8a34b8a30b951a1d6b6710263afd8b2d)
(br 136
(k 8 12 0xbf2737b1aa4b6b27b9cccd8bb32ee6176c52325ab2ebf6305fe9d575312d4c84b50eb5af896e4d5625a99326376c75f628b3cb55305ccc62b935fa8c98a922d6aa554aad25ba0b9c18baae6c7410b7e4d474796cac2fd5658d9616796d8cc64f4f7398bf1532d3dd273b15f0f2ba9ef479685acf4b1946b927a5c8b558b2c16a87cfafc54e7ac59cc8c59d550afad50eaccc7162ab759d97b15db3967a38abac8b12e4c3d9c59d9687afe2c32ef6d995e131659bc1bd7e51d565f26262a1f1793518cb27a09d4c9595ce2e5aa3c1863996a3126658b931ccb51e6c65a0c18ea3172cb37851b145a972cb43a5c5a8931babb1baa362839a2c19a4c8c9baa363898ae51925abaa7ab565d7ec6263411519eb742c4f22d53254d56a73f)
(br 140
(k 7 11 0x91851e1ab91252d6f298ac5961515aa7a24e776318baf89d31cb9b1c8d7f390bf2a3732cf63a39671515c86a94f6349afe772d1316593132f1615ecb0b92fe5b8b2762fc5fa1c91c59521964ed6b5158a4f264b4cb08762d96a3c1860c9314649e6cde10aa324ebec727296858a4d0e51c49a1d5e22ca35cafc589315cb2ec73f)
(k 8 13 0x9319723b4ad4b1ace16abfa8cfc6596a163a9a4c5aabc58ea6cb5fc54a99532d6926594313753498c517f4916acb91ce454c65c8ea2197418a9430aba3a86a306d55865cfec75928e51e5622c9b0994eb2c8b9474fd32a3b19691962654763151afe7e4622c0c5514ca8c36aae86bf969231435651b2d25ac510d5596158ca3969750953ecf646cb16a50c3c98e7608728cc69d65828d5f43a09312c6a301b5776122a99459461fca355d0e5a22c4c543cf94626cb450f5aaf09d2d6c6cb91afe72b9))))))
(br 152
(br 77
(br 153
(br 95
(k 8 12 0x54482d8c9d905a9c9431cd53199cc7a76c5a961b325456a66f13a6a8755cb16870cb2d5b2105a9b04d941824f16c78fd760d9266325a64b8f1256093a6f64d9ca695e2c4af53499cc9716084b4eb951266ec3c90a5f2d267318992c59525b691fdc71e1716558235059434ca4094d4e9844acb23aae50f6f3764ef1e1fca3c59051aa75d58d5338672c22e6777f0d9cbd8c4c963b8a0b5362cde2e4b11691fb2460846672af588b48fd92270b14e99cc6162350ea1fcb2b90c9d9f676f0ce21e2d0f47322151c797dcbabed60eb9720b7fb19ab12da3ad2a2eccd9b5763b38871395156219592930c10be3ad8d5e59c2bd7347969679d98f1609d80d54b38af15f49cb8a49829dbfc16a717)
(k 7 11 0xd50a350992b9414ac88294d4f505b1dfc488c14f8a9c5caac6c5aa7d9367d79bc4f4496a65a56386c15920ee4983f45c4e98c6ac95d8c9054e2faf64cf443593055a813eb59e9e4870cb1658bebea645e8a31eb3c5e1b0560a0c3a8b19d8c7324c61923328cde1825cb2d0e30431b245c992cb8ba5c16760c14829679db264a2e4d508ac931e334b))
(br 141
(k 7 9 0x544acd7c648c9565679d8c7a5b8cb38979e96725cacd7e7615e324afb065a27c1fa54876ca0c162d93563227c6cd7d9263a5d8c589152e4c12774b559674f49dd2d6a2cac127aa5ad4a589caad2a244275236936563250cb364f21565ab2cd94ac359353)
(br 150
(k 8 11 0x4f6bf2b18f4b19929d7e36482a7ab5af8bb0c6bf05c98d7f4b0995fcad479327632696e3064ae4b5b38609776770d0628cd914ecbcf505af8d565c52a8c45572635f9052fcb3d044b86324b855fa9c3a97613d921bc9788ebe7630431ecf410c9a4a9c648d53294f19172608d5ae8d5b8c46963644ca8c608a3515726c98c5290e5fca314621d966cae4c79f2de2ded931ebe3545c9b2630a55ca8d7f5910669d3b5fb0e354c7afcf65763)
(k 8 11 0x2d4b1192e31925fab241460d944f45ac14e62c546cb4af0e2c48296f4ed56c10c1276929db24163555f89f2ac754ed6b11a5d4c0af8bb060a1826ca64494a4d14d93194513b3b49ac57e2fa9dd2c162935fc5d2b21a51d4ba8a77195a9054ac3669631e955c677191966c8911822bd227d1e891364aa2776914f534ec95936309cac6c18281d57f9317e2fcc1828a09555fd9edf5323220b9b41905af85292c659b263322a0a0b970cbc0a93675fd8e8e1b3631595fd565715))))
(br 87
(br 165
(k 8 13 0x1c77b05f9774338d160a164aeca9aad076f246a1e1c2fc9945899106bd5192310763968838d85f286182648be46719ac3586b1f8be3246e83558a29562f4c941c8cf7772a217aa36c93d5562220c6ca8e6658d3320a64957251b20bf41dfda3c0c8c2ae8a5ac4672083bf83dd67476f185cb85ea0f4617b4531d8e5b4720a3591ba18b950c60c6e46172c55188dd0c1d4835fc8d5671a1cbd96bd1871e8c919c77b041af7472de38e330363233334b72e5ed6ba79813641e58262c445f563c28e3ae871c446b4c63cc8ee32dc3896ae43b1466b01b556c150a0efe9f)
(br 130
(k 7 11 0xcb2f462c0463c8b23e7213b2313eab6586327499c044e68699aed7eb101f4cba9d46661cc18c9348d845a4da998bd5a90c368ab206e25f44ec9692b19c83b9577d26650d7b6f5865ac917e41a6627c8698e8618c8328a4b68f2304b6d281b0a1a2cb392268b4345831d4c44a04204b4a16670d65844c5c44c548ba2b4311296c8d56c1)
(br 158
(k 7 9 0x1635ac64b5aaa3054f9186aad633332462c723609690cbb4b0592214b50cb5ad5541808122c9ae8cba8ad6331b11b446aa4cc2fd6b638c9633e4a98cbb1c46473900b9b4c8f2747bf8404bd55cec9c98264961157658dd0eee0c9b88c95ea0c972fc2c2516490665c8ec72d)
(k 8 13 0xc5499c6972aa8ca2a54c938daac3669e6485c69f2548865c96662acc99cc8ca3925556a6a18a9a876f09d2c64b639182c6836350e2a51d430aedbe86514b8dbd7f176b9b194317363c6964c9a7651c6590723b1915a1dde5a51c3061a3253a5c87b14a2e50ecb28a5fd6f1aa4f725917620443a7526b199939093b1cec8a82ad49bbce4bbb265b4322e0c69345f1650c16c8365a1edf33cfafc09da74f31b4ce4a04aac53b3915715326aa4546ccee82099b56a29d1aa1ab33c7c56322c6871c60b2bfb1d1c126bfb1cecb89afbe88366c6a972bfb7cce5b59))))
(br 92
(br 165
(k 7 10 0x48c21e464cd7648d5616b1146547a317e25c9cafe464cd762735f54d565c51905ed8e731105eb1ec72d5189748c46666bb25a446a6ab0b59685ace45bd0e2d6c72d88a8f46530ab2f4d98d8afaeebb10eab177b8c8e5b4328a28e5ae3)
(br 158
(k 7 11 0x236cb246b4b042444aad5975111b91d14559231515ac65960fa5fc8e233902acfa31b885da544ad3baf8c94e495e1ec6972ee9c8a19cf0eab266bbac60d2c38cf720cb95a973e28787177529a70abf369110da4473218f5f58f0aa5192c53c84c933c499219347d7d633ae14c3899278b3711763259655a556b2d)
(k 8 15 0x1118ad0488c8c9c8a34ce2b192a25a91748e8a19651a576317711763afd0e2a2ef23177b7d0c258296fe2ca1cc65d91631c6312b4c9bd47639696f0f2b5d1c970532ca1c2b93b3daecb1a8e66021d972d2be4b4c6a395d8c95857d8f2bb184b90e45d7e73230a32ee2a1fc95a8c57e568b96d0c3d8404a76f4387b5d94733cfafc22abfaf84ce8e196bdb1c56822ec585b217a8892e7ea338c6c977338c865ccd431964583daee662ee86bf156809434cd3e870c88abbbe4c6586f5fd8e8e404bf1635fe466627cbba1a8e5b6706cc56c61b315a196964915a084cd8f65c56320ab547274713f5bf272b12e2fe562fd762fd962ec43b2ce657caf97f4717f2b51d8ce32fab8897176bfb38a325cbfb7cce5b59)))
(br 72
(k 8 14 0xc5246c7047b657aa31820ae8f20aa14182754319a5aecb3886f0d06555410c75ac652e21b3d91b2c304a5aac2836349a7aa5ad62231d3317a10d49cf56b5d1964ed93510c752eaad98ccfc2d6d2a89455e85a9bd23246a9aad966c8f92a62d26cc9562c91b319b38ab2a2496d2c9466b219723324a0c04196935ac667a0ab60a0ce3041aace3c0af45db64a99c73ba5c6c2a3195a98aa28659b35f1965ec8e4a314952d42f64b23aa8b1c942564b691f355ac8a9c44c917a087d18c7bdd7cbbd4c2d68a24d8f6388c8c4cd6a596362f7234ccb296b6363c667a24ac90b54498b812aa2ae4b3b09f64b64556325592320d6b11a58c50c98c8c935ab192cec23d56246b1d48ab46676274c93064abd82ce417a58979609b36715759a09391615d93363d9d598c84aac450b060b15)
(k 8 12 0x82d4ec749092c16935122e29295ad6a30120a18c5250a835f8acc5d4148d96c13641675ad545aab3411b258ebb4b88cfc13b80aae9638d592ac6ca7ab5a08bd3653d91c6c60a2259c52562bfaa8ac8bb5fb0421d42d90bbafac68210b4904d2f542c182c541e6f2ac8710e2bd31532256cb10651a22bf063de4f2c580863af5f227b1b1639ea02c7196399066553da1a4657c26961594db852f712990beccebb59091aacacb2d0e061b1b2d7f496089528c5dd644ad2db32d)))))
(br 92
(br 157
(k 8 13 0xc905dcce969589ed2c5098a4f593418dc042db419cc442fac6999639e8ab2c27bd7e86047992955d86668a8765c06ce2ecf94e62e5649eace564616bf3d39d8cab82950ec180b8e220c732cabcfd64f71714f4364b2bfbc8cb628b892b59179afcf4e76315f6397e2fc5f98d7655d0e572d1761772db391e35e8f09596a841772dacdcce60fa50c6c5aa0264cb5c612e8f0e6cb0648399ec632396719a54b1b98a16669618c9b1427b5faee6719)
(br 167
(k 6 10 0x60d05330c1a8e2a28d8b2c651c36722ec365767d04caeeca32e6aa11465dc366719065d66324648cea42edb265d46731b13d8c81978151c666723)
(br 172
(k 8 14 0x2a6cb18a2827565b2421b43a5a321922835365ce4f94663610d9c8ad2ef07414662b350526c621d83418a88f02857ebb8aa34509964b88ab2ee6738cccc5d85cd4315889114e4a19460d950d25bb15af911a0caca492a33e9f32cab8d98b2f35114e27d2e25d9655e7e565de8e27cb888c2bcea236874fdccafcac133475f89909a8d4593ebb0594392b4fb2c1e6f247a6c524f228436b142cb2d0e2e6a14f450d852a73b1895c440e565a86321b62299139bb86d39596ab296a8895b14e69f5189b27cc9718a113627d7618d934104aa3c27a86c227cbba4b645d8fa58551478b0ae67350c66672d)
(k 7 11 0x4544e69659caf8082f6cf418accc2c4f7a09bb1b2832b0d98688f27ac588c8c1432b5f89f2565e8b528695b753ea308d2f656bf6c865a7df228c5197761061e469fb1871ac767a3cf6220ccb2ece871874b9569e851a857f2b163b38b3a7b639f818b915dd4767a5c46032d))))
(br 157
(br 77
(br 153
(k 7 10 0x25c5567252ca2a7b051921394edfd7f5580c5c32a65608828a5dfeaac99c8c9316aa8a3aaabfb3d64a596952ece17f7f1ab5fd9eab496c905159c59525865ac917f50afe032511b37855e2ec90c92c942cb31d2e0bb4eb24bfb54c7a58c95b4808b4d9c7e1ad6d181b38fec29d2ca4496ad517617767c7b1d7f19)
(k 8 13 0x52d142b4f7d7c6c18211f795896131d9325048b245fb66c22b4c963c6672495670da295b3611823657ed51b228280de583450bfc793d0c153de555afb1e5a2c56725d4b18f5fe4a2ecb18cd7e36631592ff05105af87d5fd8c1f555bfd2e4a2ff410bfd5593390ab609964953d64c0637530c913d64c063620232cbf073afaaebb8893d2af590bb4e9aa53afe332d13d175aac66ee49501151acc66bf1bc982ee32c70e6233af8d9bc1b263d5592175aaa7464b1e32365010c753c665abfb1a4c2aac992864d7c14f3dafd8c4f5256099263d2e5a565672ce9719210f636598f5f1825546b63d2e36e3))
(k 8 16 0x28a63b16572d095d8e5b250bb6e8cb0c70615091b614aaee5ad925af9296928a0c6ea2197054ad2516a559631ba293d414bf152c50a9bc9f2c196c04958c72eccb2be0c74ad64f7b99cccf89d3945fc0455aef2631d012eec6930c2af6aa80b8e5b111015fd571555fddd63499554f5c655d7304e71ebfaaa964e4a2c060b331b32d8b82ad5552e7a2c424d6ac532683010acdcd4bbfaef2d8d817e8146c66cb1960a2afcb2a72c1366e68b32ec69998c658d925a4cd3982b044ce0ac9b98c907d282a16099373559cc1f4c562c762c6c52ac1619cdfec6bf358c508162afc5fb6499941283599687d236c523e72c9b9a4c4b956e3928bb09d5fb2c05ab260b3946ee6731778d855d573d564556ee5feb6bf9682c3554e92d6aafec60d9b0ce447aeaacc6ee693196e317a6497e193735d8bf0e69d12f1b65cce32af))
(br 162
(k 8 15 0x32ca120a6921aa92b21835912651aa65a3945f8c5c2aa54991c441b4608b9ccf3259ac9054ad2da484db044b4b2bf17ec554c045697a24a96d9d96283151bb255884adbb2d12d4b8bb2f5bb2551b649285e892d1d0160a1e5af929628ca99689cafc58b2ca6848a1c3951f694495217a54edf559cb16461055a8ab58b2c929175aa5ac50a4854d571f338b8a6955a3cce4abf80858b2df222d0146c54ce355c948d8872fc51ee6a9aae4b41055d33a1ce62f050a5c96824f62255d1b27b1180cb49c831dc42de2736fcf9957e09f779ea1d05658a3cb4c091f394589f51ce51054488f2a64d92ce557236084e62e2e2aad062b3321b230a5a0c65a86462ab470fa58d4baaa1b390bdaa865a3ccd7f250d50bb5fd854950897296a12aabf92cb5b2af)
(k 8 12 0x56543414cc416e6297731474ea1b639c955284554a16490525d969d17d20aa164c3452db25ab566719065993598c82c682a5ad4c929652ec619624d6373a6c66731b0ab8a905119bdaae722ad592333d18fa989ea0ec6126b1b9d0636415190436590e9706358a0a62ca11925d997558cdce6650438eb228f673921b3318262a1c519c777a5c940cbba891364549b37592ac4869574ba083556b199e828428f06236cb43d464ad917a6485d6ab6f65c666723))))))))
(br 139
(br 141
(br 85
(k 8 12 0x4a4276919c939a59439ec242d33b2be024045095e162a13fcc572d526e919294c55b5c8994e4a2d2e0264c58dcca993b59d2e12cb28a9d8cbc8d2d988a5d4e124d5154ec4faa6accc4f22ceadd0c98a972343847aed3b09b50e6e91cc45984ee8b0128659cf6970958b049a831a93a9c942a6659ec067614354e73672733d4ac18db3ced430fe37527739ca463a7152b27292a442ba86a7769a1891256a7670af5e923590bda1aa62f49191cf6624f49ba96257598e9637309121d7a4ee3a124a11932857b814f86d7152b1729158d0c5d49ea97553c84f54b32d556217b815cd3b4ad4e12c9)
(br 101
(k 8 12 0x1593e42e6e2aacc416369aac245c8cd9891d27e121e5f2971334f899a7d822e5f20d938ae56128a314234552bacb051a2e4a2ca498972f9099cc53ed950cb48e8cd304b99c92d2ab1d23ab17c93d167336773952e024f56719b372664f449d9ea67cd5662b5133949f23e413dbfa7d5566ca44959b39a28f99d85a89c9225e93f914bb345dea73d98c8c4cd8a4ce6a092be52225e669b0c6af9d89b4acaaa444d95e5e8a9d55236715e5ea564ed2359266a989191cf6622aa5667b372ab3b0244deb149d4e3a0556b29ecdc9ed2f068313b9b93b2d28e9693667b37c186cab455676b1b9a4c556762c66ee32b62b84ecdeb149d4e12c9)
(br 93
(k 8 13 0x58ca18f673169648dd14384b252a263330af649096ed0e7a830d96488f18c1615c993596c9cc9b4a83358d7c4ecd9848998959225727db2a109b49a76c90c11094fb654236498cb53b649e6b22d4161545b2af2ef3b49e4c2bcc609564c25278328b339e816a9364cecb1a764f8dd3194507f3eda48d2133b1baaf49b656337192969394068a066d1b799cd9c5aace761b3592f4b1a86dd0574183fe04d9a1b26134b)
(k 8 12 0xe62f50ec926a336623346099ab5b282d53366ae42c6b54ce56c907fb1a66c1968630c1a466e931311e58225b3d648cd25a06f8324592634b866cc4566c72d9bccd5e9b2ca5e93657a76a58a2cec1be76cd212bd358952c44f84fa4602cd5086b25427e66cd2527c84fb35828d12a66a865a15e35cf47cac47ccec4893b182839ecc47c8bd9c9224f9291334fcc54215e96ce51acd9189c92d9893b808d935cf462a54284f94b91e2631d0f95ece44693bb6c04de38c5ae6f334fb356ab3))))
(br 153
(br 137
(k 8 12 0x4e8c1a2cc42c28d354aba7d361268d2969f5d9651719e8a162565b0d64a295b4ac44d2ee3496c8173635f8258f64fae5472b0b795c7b419575faec6aacf3b98cb4a289f3544d8a1e6d76ddb4841aecc10575ecf660afc608bad27362bdaa5ad574fb26aa323550555493de6edeb3aec1ecaab557e28c1eedebbcdd6e5b2908d2c49f6487b2fe4eced7e54466d9a5fd6c5cd2d46334d50cd2feaa7b0d5aacec2e6e219ad5aad2d660a5d9c2e66aa14fad40f6af4c92252d3ecd0b166926161a5d9d574fb24419316488311a6ab24e6bf4d96f149cda0cb2ae23253a1ecc95cd2c418e62cb572ca596ae9d2af294992925ab93dafd7719)
(br 152
(br 101
(k 8 13 0x5fc5456582d4c9d90d19a82dfd8b4dd5c6cd3625a9b9dd9cb5aa654e0a54ece2aac91556496596d9c6496b54d8305d7a0c1eed609f60dac608c182d4efe55457c64bfcb49caa705ab8a99f264d54306a62a6c1868c93053b0513f2db3864d549ec64306a705e18aac64b7cb48c96f96d644a9533e47cb26aa5565b672de3261aa28c914a2b93ec1a9c175e970b58c96b828b93d96b0f649aeeca0b282d14b958826caf108afb58306fb0152c14b3837b06ff55a9afc4f8e3eac4fe2d0e21e7634f8b5fea6162c931a58d5427441b050e9ddfed610fa3165bf95f6b12e58a0a5554dcfe2edf231052596938f91163053d8af13657decd38aab06ca17f910c9b6c17578ba98596b2525593b973bb1652c5261738b3de7ede0934e8a160a6c2856219a466b3a74fabed737)
(k 8 11 0x872bc26d92e304fb36c62ca93171585b29f5782fcb242abcf619a96cdc3a87b2bd5780afc19a6b9b80fcc63dc057f6b050c158227c5b25c6f668378f70115e755fe6d362038155496a0a6324c4b5196695382e6cb1afe4168f232aa54cea16dbfd4c6ad5602bf9dacc578abb061a46414a5782b0426df2c9418a10b2a8716b18d9b5d645bcee5bd6bcac166e294136636492618c31a9493b29a404e9023757a6cc61023c93a9b09eaf49ac42e67607d8b579ed7ebb))
(br 157
(k 8 14 0xcac1808c11825ac053a2744ec648cae4057966aabf28f4b80d15620d6d553a5cc66ca554bf2ab3d0a52fe9b80c16a605ad552db39671ec874ba6df2cb15a9692d7c89cb342bd2c4f5aa55d3a15f3503da355f39aaafc5fc60ac68a19b67a9c16020b14e88098daabf095102bfb08d91edaaaf1c61535127aaac05aacd0f6318d56687b18ed65653d1aacd1b38306f1eee76747ae632b309ce2cb12336515c28a811969d5786cc65727ba59015944655e24ca50c14b4c69b2a849abc2781fce47331a6d3b611b20e6af13657ac603450969fd67318a8c652d3dae57ebb)
(br 162
(k 8 11 0x51cb419705a4c04868a396be45197f291c6404b18a14ddac809374b599011014d90520b6bcfd452d129286aa9e84fe7e9280b0596cd0a326dc626c9692d4dd2d662c44dd2c25a69364c63dafd764e5011f3371293e50f232fe13a8db7aca7ccb596b92b64dc80afc9489bb56036b10d6092d6c8d513e6ad26034b599051620c6c182cdc828dd4b5b2526034b1621824d8dd1a294c5a34f62c4d949afd7609cb34bf6ca028d0bf80ac430422693011826ce2565469052fd2358a1c6c90182a4621ad99ba7d96af)
(k 8 12 0x119a5acc96a323132d5966e1cc349b25798c579ed7ebb29616da9ca66e2ba59a76323e49b92cc490e2753f8317612b19a3a567b96b2c13a57a5b5509f578a14ddac26d3a465734b598aaa569709794a8480c14405422bd6638c4ba76ab1918954cea1722ca3602bf0b339860d55360a13da7d5f37658adca41b29f0bf809ed5e0d580abe965242349f80abd36b302a2c591ae6522a24ea44b7a6eb18c8aaafd0517294c6602cbb68e30af8c89727c6f4dacec6cd)))))
(br 132
(br 113
(k 6 8 0x15a58cdc58a5ac127a216ea2d33b30b3730a9ecb52a21cb117b55e7a75131588cb15b3b9e9945d6769b8a196a56aac9)
(br 137
(k 8 12 0x252ad0c5cc52949aec5dcaca295b2ee574b1614e856d432ba281168d56d5e535507327d3d4d6b69d82bd3bb49314a6ae5b245361ccb497a6c95c16f029f5db240f6bba284dd5cb4d0c95b1eabd1652dd0c9b78b0d45579d94b5be6b191664f84fa8d65ad8c92ee7627c5dd9418ec6aa8dd17b6355503450bd18ec6aaa740f6d95d85f91a6c946bbb8ac6b9a58b92b63fafc2de7b6c89f13e3d9f68abb3363180a15dd970f5b3da8e572d)
(br 101
(k 7 11 0x23a15ea6731555ecae872a69b09bd6ea62ed6612d4dee68b1691de6ebb05857f8339d5c989692c255d5e32968b88bf5d95c9ed4c246d2a2ac4a4abaa9c766f9349cec5950ebbade4b49696f95a745bed30d035a7d5f37c1857a9815e9f868aba2cd52b13f2d518a305565a5566ea10d6974fabc4b87b5dced674b)
(k 8 13 0xb15f8d64d8468a635cdc16732298d6bf3f98c9aaaa2fc10d622fcbd1a8734eaac48b06639bd0c0b19b818cdd65a595d422758306e39860a34fe650304d28d328e6571454de964df067b5facc6c93a55496e4c4b4cb63a29770d1a3c2bafeef935582c67f5f962652c66c99934922571510bfb4d0eee34f6b56ca898baeddf261942fd622feefa7b197409e2bafeee04693c57bbafec6739ba4c4ee865147306cafd076b17f3b14639a7c2e58a234a5a7dba13b9b9fd9219f9bcec4ed5a304b94d98d1731d17260d954a215634528c28a8d5693251b657e63b1953177432a628f4343962c116210b1d23b29176a3e2e8603fdd68f57a9b24151bd88ee2eaf47399462be9daec9d97b1028ed5f1747a1afd572b))))
(br 156
(br 113
(k 5 7 0x1552cf2d17a167a9a6d6a274b524aaaa459331048dd42aea65a677252d5931d)
(k 8 15 0x59c498938cd5d7e17f571362e4f767a5e8c5f85853157c151d55d0c3f9673185798c64a4c498934dd848ed145954531ae57f63086d4e6e063a39b359aa6afa299b2daa298c27d5eb314592d4d9a2974714ba3977a30c949dcd539db2cb78aa87f4dcc4a9973039a96c1a9c44bd3f953b7ae55609d98ec69b15f4ee864ec5666e4b6962cb2d5f98ec6b95dcac17aab928a2aa7119e8b327617a9dacd82ab8284df160234f6b1658c1558be976f2c662e962f2abbdd1c17eb3458a3b04bdafd5620aa9dbcc0d1d97311774994b32cb2af6aba3ced5e17ea5aaca5d1ca4865b14b39e82accb60cf6534519f5f895a8c95a225e95eab28ecb9ecc5721ec5cd2c358ff2b0524d992d14040a7c9797a4aab63a58b90b1b1d1e76b3087af84fd16962bea5eacd662e8e49408b17a457258db45552e22cf331b7b2d9b23))
(br 150
(br 137
(k 8 13 0xbf192325574fd6cab8c923a64d5d7f3b0afd8d5795865cfe3ba593b09fadadf4b578ab81cf07579d8aa8ee967f0c9aba4c8ca52959935b5fa6c476ae464931b212e3557f578cc7676096bd0a93fa33550cd2e5aa1fc5ee5e229fa5acc4652918a9fad91920c9fa587f0fe09fd5ae58b111722e646318b93db6656a31873d83fafe7662c7b18b3f88d2f51e470ee0fab2a3cae17249a8b8b4fd7c366ca3663a0a139a346cc742e316b914a733d87d1729929aa5172529ecb294a930a59d8a53d86ca8526732bafeae2e413255d1a7f11946a2d73910b98c8b96cd942e6220cab9cd855cd2b925a7c5c89d0a962ae62214ab9050a3573656c9ee96bb)
(br 145
(k 7 12 0x5245beb64f43d956a988859a8db27c95b2c6556b6495554f68f1113da3b655e2574914765ab7293e59a0d33d2929e89ec46969f4ad73451665e46a88d2cccf470d555cae227ccecb195f58f3e10b472960a32443b2c43cacb7d1cbbcee7a276b328c62cb7a1ebe5955f20b6fa3b2d9b31)
(k 8 13 0xa3a7451ae427d661726507b57ace234511d1968e2bf3e47419b1dc9867a5d1d66324649b31d4982a25fddcd95286c94c5f8a75756d5f933062b9372fc4a97e93bb84e8a93668abfab8a1294b902bd5d1abbc4519a5acc318b9161d0b648cac38308d1b29339814d727f24caf575f898b654b414bd0fed3b6e2ca8eedd7749e0e6f635dcec4d85cd5d7613d5cd16b656464a3b6758c5d973579db8c5e5729da3a475115586cc75062e45fcec4deb29f04fae42e5b337aca96173313657e63b199f64d6318a28eb998c44b1b65472b)))
(k 6 8 0x2b2518b9222a55f9362fc9ba7c6c85cb657e63b19492a6bf2a65146cc74e737658acae5112a6aacc5572b))))))
(br 145
(br 85
(br 142
(br 100
(k 8 12 0x2d47143d845c8fa4e4a238d44aa98bb495d93973410c71439c96e7665a4443847994b910a9548891287359c82f3418194993d47062d454d1b40e835109347953544faa1ce6eab10a4c9d0fa8821c9d03548c09515d4af31a74929e6720a8e0e92812f22e45c9ce87412573196afca4857c9d1b5a8a7e9c2f68f9dc3c98c6ea232c5aa4aaf9ccf454e625075228349181afcc6760a9ddcfa8f087246629507d1d8a49f48fb9ae6a2f7)
(k 8 11 0x1113dcb107bc6cb4cb6622442450fa8a8b3d2c622b92769c893a72519454e67a91889391518d85aa4e73310b214d2a22d67112728c9f562c709e923113e56a2d4c1a8c1f6a25acf572127272322627d81a37511f34524a9e851a36914989ea44fb3958b2c9ca2254843d3b51153450654e89dc94f33907f43ea2a289d131929e672872724c46db4a8aaf588a0ce49a931969e43e8af98b941fc953967228b0d88aa572bf))
(br 147
(br 92
(k 8 12 0x912d48cb94465ca54d22244b564dc4b2a7632f37b9aa619fc0a527d17a8fadce45a919728c3cb49e9eec10fecbb887d54c17b2d478cb3ed6c5e97596d0e729f07f9696a192327aa35146c1e1ee27284b4f294d6cb2a76146bd27aa73deb67d0b596d0e73b729a2b4c9a48a2b2c4c6f20df879ed741a919d0da4464fa9893160e1b6da58ad16ac907f14f06297112f4a153a7e9e44488cb43952d2929ece73a3e45fca511bc9f4a284b4daa2a7ce51a888a5247c3a8488a530daddfc50a5a888912d52d648a1ab72d0fea95f81f69711285830f)
(br 72
(k 7 12 0x1111397c91138d5e8daf4589712f4938c82b905c7a9e22c72225a962232b13f817e32b149b2c7ca522bc4790d44c44a16a92943c98a53711055ece6862ab97262790d5949f33d222b13dcfac119115f556ea7a2a7654e4b2d4453d0c93988b2cc5f24c43e95d44cf65226a9eca4b494baecc61a13b47942a92721f37163ea27d057829ee58a4e32c9)
(br 82
(k 6 10 0x10f02ba0ce59890520c3f98e31eaa17f45bfab45e8df0f94b04a9a8232cbf0a295e96c141850d261e2a53172c44f9)
(br 67
(k 8 14 0x2bd2d2b5551633915a4e562cb0a0af5522f73b28b5b2930f2b562bf15b9c8af106bdaa93915a4f531b8931aa926d208298a7c208faad139ae8a1a9623aa90250ed77b142659832876d111119f6e615a8532caa0e5358962309f2389f3590d7b9f3f89ca1b4308998cb56a2b729252ad1435392956dc4e52860da57a3c9eca6b739111549119c84320add1be5355a288681be924356a14258a738cfe21b431627d21af406f94d5549a28faa187b0460941153198d89cd549cc67162ef05948b51f2c1868b52047cb04a18b5aad442338baa8c5d548e1f2c186e04aa13b8ce2d0d04a97f194a6aa4a6863061a5509ca8319c594318377506521f2c186906da29c5261f5b52c36d94149bbaa542a89ec2a54208521c3c7fa8a7c1fe32b10c15467a4d696f93e98f33f7b5dc2d67a24ca782d3c2e223c5a1a71d2e62c9)
(k 7 9 0xad8c931a3c39dfc56d1e4b1063247bd4d4323829a3d7f13e3c7297a1ee8312d8260c930ad83cb6f7648831c62c5962a4b15fce449b24bf770cb1833d0c136afcbba86a9a0e72142c17281f57f690f75b3dc5058d36a4d923f0589ee96518c132706304cb0c161e963f0896091cd6285ee9f)))))
(br 152
(br 92
(k 7 10 0x9ca444ad399692b4e73ebf16a57582183718d9772bebf99295e1e5a1164ad954519265ad6733d09fbf97fa394588853adf718d895d7ca38c92beb7cafaa350feb89921e45f95e1e5a2a63053eb5183459cd2c27d5e5042bafc504a0eec6ac3b565af7)
(k 8 13 0xe5264f90ae1e496906bfa48833553294b0413eb1658a116faa9cab15f8bf46c3ece44a50624ab19cdbc284b29c8bf44bdcbd8e50e5328fa490bd9c9b6d25a83ece413f2dbe8cb14c8a89a2d1d82139b69f4a0a843954205ea38d6c1396d25b1caae9479c8892c444b049685f9ef4160a871a1422871a7b25b410899daf6d26d282224bd25b053dd1eb564abc514b13067a1e4cb2f4b124a54cb13eb0421ede65d55a896986b269612ac92251907db898d648aab0440e6aa8b264a546334b0c1b8953466aa5a42696b5d545933d8d881926b109511293145494a28f6967d58b2c12a498793eac596bd24a554103bbd4cfb25a591b3e67a24c4eaf4af82b24438a5c941e2bcbda1955163254f4fac19c81f5422234552d12c1142a5842d454b8cb25ee91))
(br 157
(k 8 14 0xb1162cb1431f562c10daa2afc25b813696a2868a4a503a38bd28aaa9bac19c9d45157e0d6a160b9417f7ca23395e88dac5960fb250a5ce4fa79111b6a0bb160a44374890936e8b54486d509070223d692d6da2c49c8b77b0509acd594a93693e9190929ecd65960a126a3c951958ce522c924a20ac72fca38233f93d21f052b843c6abfa08bf6ab065221f4910fdd8a9b6d04397762fd3a306dad5889f2a5060c3e228c8c11e4bf9483061f1128b2946414ba0cb5290b587c46f2446928cf54c88609f32d25b1125b29bc929a4a33bb1a9190d55490f6090f5fca435545488c150454982d587c46da504b10b2d2d753ec6410f9aafcf7bc8a1afec32d21e5dcfe286c1a29779aca672b9)
(k 8 15 0x15543492b245e9822d2c12d5971121a05aeaea3410935acf63294c6c38f023e82d696f9aa85aa0ac1a384496950e04b49f5932d02467b7151e2216b194a6361e488eb49ea9651e1d472a25a68216a951e70ec9968a8a5b1125ac903b438b54a43f9e41da1e7ac187ae41babd13a56e5abf17e82b06521aa9102350ec187d246aca40ae3fa1d7ea9889f22fc394b12b6a3aa57e272b165c442ef4b21ca5ac57a65be42a682949f22c4f7e581d51a3297a4a5133d0ca23d122fc9a9bc9449672ddbe92d25aa93e52915252cfa6ece48a1ee651ee71af692c157806b795fcb5393e4196910755ad0ec19e82c9471fceaa90afbca8650b057f2916a28eaf4e5222c5aa21d821170f0439d4fea95fc457345)))))
(br 101
(br 147
(br 73
(k 7 10 0x1776cafc5f88dddd92b116a8885ad54569755ac65422d45dc564a682bf6c82853a5ac345a8b59ec6d921651d2b45f96a56a3b4518f8cc6d6287086942b58883ea633d6ca944451923391588b515186b64c92c67a91)
(br 79
(k 8 13 0xb94b432572589f4588b12e4c1a282c69a4660a6dcc994828b92d88d20e8b6d0a16c88b5c90f4108db356211a5088d2214241abcb16c8a6891336ab6b17a58a1b6328a3061b4bcb9aca594bbb94bbf8a62e4b16c84899abd10521cce3eac71a2aa7d0f37302b2985acb72911896ae45ea527d21d3c988671f61a8d8b58f3715cd2f3e2a262eaa7d0cdaab776b07dbbd4cc6aaa434cd26a2f67ab9bfd2f7e2e47d0b11199c58b161ae6e4153d86d8c8294753086af522223451830d438b5ad37f29a5ed8d734bcb9fc94a2214c36a8a4145bcc9942368b6d0915e87919aa1588c3a855e6b26e5c9552859a43338889b450d14949295c99a431626b3e864abc64ae429345608a5a8572cc9942855e28461d42435c9ec0d643b0542bd96d6c4669658885252c1828d94a43b162275726c99f0a296d91930519a82ca4fb33)
(k 8 12 0x9928ea6bf122235723f15c2e4fe0c752b04b111ab92be5c173773f8b90995c88e92377589fc2c6735b45809f4e19aa58bc6490c649deef5b03e89f4e19f1f33579ec46d6253c86d8c464187b10d35d8c8b13a5894cfe3158b46c42c346b05898ed2570ad31864a74a6465162b546554d62bd2f2e2b45fb24434ce2365b1b11651e2c46e72489aca29391995eb663c3583ad2c4f29dfcbfe2c55451c2829907893ee9c5c88cdcc58d6c488912b44b8b13a3c8ef0a4a4faa302c53a5929b165045293b7f1dafe6687)))
(br 150
(br 92
(k 7 12 0xb1cc55d27a98e145799c4c50e57d2f2b0bf52c744ccb5a5b24888b1d3d2bbc8a3142cda49772df913345299295d2e623252b29e5051195de464946256a166d24a3b3e66947a5cc776350a25154f9487d888b3286c214b894a4c9a489595c4ab34324f64fd2e629d23a6483f5dcf6183b1c74de3343c87f519636692c29b8bad9c6af4fe1c4ad1a4f95f16b498e8b1d6cadd867658c3dd2c314f76f51e6339)
(k 8 13 0xbf2ea5fa1c94820eeeb51ed1d4c9f23e445d1d2b2aa7c8bfa4d14a4cc5824f450a7a87037a8d06b326250ad5b2a52de09f4e132c113246b64c9a384c94ad929e4152940898c153ac93d939324508a5d05021ed3b4703da75926b28218253f12b2d54a5d1db253d3164ccce3438274e3a5a8f310a3274a16c8a49958345169253336494128a6560852e92813069d6cd3d3eaf13e13b699c8c1a34aaa9260c50af69e9f94831a34a111a2350e142949949d08350a04f660c285027b4fabc8d88143ad41ecb19bd06129509ed3eb36c9f2cd))
(br 156
(br 102
(k 8 12 0x2cca30f2b116322c8ea8d7e990afd8f2e5b42babf63b796d52c146b131761cbd8e8e8d166518a99729728d7a20c9712e45ae4bb91612ec6a34c848a2ca3589bc475295c97a12e31516b92325cabd3241428f4b4ce7682a35627b182274a35e9635dd4709120e96a3891266a5cc6de5b4ac4c451b78a33e97f5f4c82e53a8d0594eabc48a8d62872c62febbd2d634385c994359668913112eb344972194b911d8caa88925e62872c6ad9c662d63a3abcce3e4b92c4fa9f)
(k 8 12 0x62a8a17b5392977aad2caa96a249635dd8e71cf44a68e094e2e8f333d8e3438d910ec10c65550eb10b14495a364b13ea7e8a1052fd922d4bf58a0452db22967d648829f49558a74e398abc59997628a32f2bf949471162c6c75b46499ca6765bc5befa3cafcb509ed952a2456b1998ae464843d7e7a17992dd5b20959ea44b88bf4c815c4e9ad7f63438df2e1233d1926c934648a9dc458eef3b588df022344c6c60574384f11158a1d275fcfafc5c87f64dd45887b9e8afe7c5253d3e979a0d8d7ed928e18a93af997468155628d162c9ba89b98e2e2932e31bcba8f639ea44c71d))
(br 153
(br 102
(k 7 11 0x252c1364f90c52e6523e633470579291f50f4fce8579ee62046b655e7b1821828dc4aca7ca1eaa11b19b1a0c1fd3a4b96307cb0676b1dfca337846eff851558d8f960dbc2853aa343a4432882cc4f91288720b313e4a290e5b531579ad5b4a895f71a7ca4fa9f)
(k 8 13 0x1291929d23294b64554a13170a0b1aac6529b787ca52c129294b64fa87091a89b2364ce4a494b64fa9f16f13eb38c89f94ae4949296c9f2252d92524a50d6c93d2c5f28725236460ec4ce252d93ea7d5e4345fca57345091aa9924989307ca538524d237115ec92521293e99d5f5543894ae482929c7833129466aa5343abefe21c4a494ae4f6b30a61b3194a4f6afa3cec2d5924f45c69f4b4f8d93e452ca0dbd0e52e9e366c68304eaccf6151ce99ca343d1c8293d416c61423670a3edfd0e13a7b182bda7a7d4a172d928e828c958a747c94b58d06142b1414b8afe1f3a3b7d2e8e17259204992843da75928718d494f6a089d3645fe963060bb1339450f6d93ea7d5e12543b2455441dc71eb183f0d241a1ede46c438eb0dbfcf40a8efedab8e2e8e15f4728eb8a1ede2744f90f0dbfd2d2331))
(br 141
(k 8 13 0x1191b28cd047cc747ca333b19206b64a1c9f579195c824d224c5b2c98e9192821559db26a31dc18a0b646cc74a2be49d97319baac45ca4a2e2aaacaf9a29254667627c2bc794fa445dc43ead227f2a2e315eaf87f15d0f6f98d2c514d9948434924fd6c53d0e56d454f9ad5e29ea2ca43fac686c6572126b52aa436a2d98e848d2cbb8bfddd5313f4fd59fc529bb54cbfd8c577274f48a4c2bd062452668d4b2336343dbe633d09d8be914687194aaf4182c4be9da2c7c83e56a6b48a3a973786c9f22bd07550d6912631d43931119359c691514adb0648b653ecd)
(k 8 14 0x16940b04a89374093a5454111abc96662cf573110b52c622252d91b2366de1b355ad859b668f11528087b19fd5b4f8872d4a1a3c449e97f295cd14a2858d8ea22d2c12ee5f9755cd1652cd29e27537436c62fa9d2fe27c4fa46ef0da597f5dc6c96a0d915d4ee3551bbd2d224a59bab3f85f8fc5c9064595ccf8aa99377a59ec2c72b5f8b1a56bf2ba1ede28acd2c73d28a365454e9722eebfeb4a586d2e8f312a2a396257448d45920b9a2cf45f88d58a7443ad6224c415ebea3d142c67a5c44aef259ac69221c6b51e622e45cdc487a0d8c64858d8c9ef1cce5d44bcf4fa09921e7b5f5fd45b31d))))))
(br 81
(br 149
(k 8 12 0xa287bcc572c52524a5724c4a8ca54ecd28a5bc7bc787b1729f3981fcf798b1494898a536f3fb350f9f12d1b25c88566ca68a0dd96d4496c463a16acd19a5eafcb115f10e504d59ec9612d3f4b96ae44b57e03492c9f5ccb6971198e2c4f810e2f53eb79fc43a9e5ab99889f0cd5f97229452ae4de0733eae53f2d6c8b90d2d2d732d183a0c7623630bd17aa4ae61e57ca08f64fd2c16f31d7d7e2961bf0eb962c44c78b7afcb93184aa8abd17ab937b665b13)
(br 165
(k 8 13 0x20a3153e27cb1ae29c8999415ab153f2d5ccc42e55e51c3368f819889fa794917b319c8b297b8b43437b1e4f190a55c947172419bc579ed7e4e448a4f0d09f5489f5a92714345055cbce522b96281ed72a763c44122a7b1a2616cc5abc5fcc438e4b57d8e8e2e46b1324b57a4889d31ceb550bd9282757a8398ce4bb8c5dc54d106bd578b31429100dccabd57a0e63473d84b50466a345282057ab317b5331d9a83226ad18e2b57a24f332c57291378a11278684e9ec668ed4e56af44895ab9438af12a9d0834eb34295456e898a952e0eb415aae53ed9)
(br 173
(br 61
(k 7 13 0xdd3144cd221f52d1b2314d9bfccd3e31e1eb918a2fd5e51d392526397f0f5cd145086cabeee4385cddc879c8bd15107d159dcde49b1c4e622c54892925b110b994b1cbf8782c49cc45babd2524a5116eb153f27043e532d122d95e92d394c7c3d7e2e545222222cfa7e5b2962c4c6c85098aa918a50ae65214f4e7038b0a4ca4c793d5632cd)
(k 8 13 0x23622c50a18897eaf1624f9293650eb91458885c9bd8e5fc9c24d7e1cb4510f2829f96ca58b1311a4885c85e913793ecd0d23351a1145d6a6899e45c8eb2d5e824e57a3622c512946b346c9192320eb2d2be5377348a2ae513a0af50e1b345314091bac458a63c9c2a4d92291162c4d26122514755c90d2e5b2bd22604754923295c92728b130a921ae622c52323148f5cb353e5b17a316264a59a314246eeaf12962c4d2649c4887757b74514af0a91a68b1388b14316528cb353e6b))
(k 8 12 0x145233271312fb4557dbc14231e0ab19892744c4fa72b99488e93e7f3de22356819fc15f39bb8998ea9c3995e1ccaf9899193ccdb35311999a7218b398e8f7073378d9429051739158ccc274b937963399886eaf498b343655ebf26220751274af94df45c831a893b97a2d1ca286cd0c5993f63062d1d3eaf18a66a1e7250e4e122d5b347f18a05ec548a4c4458a9f0b96686acfe53ae58a870bf49966172c514ecd43827e5b4d222949b34589d7c4765a2e6622e6523031d1413a93f2d6cd0c4e6ea2e51d20b31628af15e995f9294c427d5f3966d1f168b))))
(br 89
(br 61
(k 8 16 0x8d11387aa4296764ee260eb4f2333b21f132c542d900fa7aaf44d06bd15227296c451ac51724cc445722e5528d23a834a93b10318c998e9399da35622960ac7232272b10a4a4ad93e4b91b371408415029f1b2a5b08f958c3cde22519052955132bef62bc4293154c9890b3dbe98f4f8d9494c416d455ec9429e364f9ab19a5b65062772d04190361449732910a57c64f94692513b2f472c169253448cedb227d7331149aa867a294743daa4942d4f94906b3528ed55c9052d2b0883a4c9443e4a236aad554ca415f4b53d3b8d95d28f554ec4fd3e671950b349d8429531152851d0f9d9425eb659a21f7b4ec37adebbd2e260cda39caa1099ca49240aa4509324989933b655ebf)
(br 79
(k 8 14 0xcd09ecc52258d9a4b44ca2a0619b615fe66af2e20760fb659a3544c4316d311a2a44a48ae8cb36261b34517f99d3c435825a86ab64c14b8c1355438b1821123ee1c6c9837f4b8bd12d44b05061f38d5e28acd2e4608b8d7d196690f5cc4c5c6667b84468a2248198e2e8eaf2d8e341418305409acb5962b91b20d6d917a82b055e2f4635cd143556a10219d0386b05220bfcce1a41502c13555e3dd73310b9889aa204b960c4c98a321b38710633d7c7e1b2d538c46ae4c638c25d12b95e94930460a060acd25d2c2e46b9e85ca5d624a4d938c2d85bcf84b4b258e3cd733041b64d6a76691d06f5c8b94a8d73d3dc6c8d91b263b88f70acc68c6eac7e6baf853b669a1b3bb1adc5a86a79ae52cd398e309529ecd9996c3669e0c3312637f53e96364c19e860db44a582651b24a582bd669ad5f1b)
(br 73
(k 7 12 0x1130971558a910ce2fc7e40eeeaf018b0548cc45fc749617e3f57857afe262c703027c4caf5fd16d68b1ee475622624c562912969e3651d02f506b56ccf55f1b0b13141626d258d945afe3a046a2e220aa8da5d62c508d11b4bcc562c748863ac413d6a13ab15f8ec244ae4b4449549e2d4ce4b152414b163a2d4a12f41226d531458d336cafd5f3b)
(br 55
(k 8 12 0x6cc4c3659b391032357e1b30f89e2c5c82f672976686ca0c5c99a4bbb8a3c4425cc4b918ba38a5087b54d69725b36c601ab49cbd8db28343e274b10f0bd35a0d9a57c998e8b90a13659a17ab13f88c5c99b33b1858cd95ccf4b68b1cccca234a527b34e71b1626286b5f86cc3e2610f2da3447a651308d2f4b6265169508ed14956cac57211b8c89ca05727cd84a12522fb293ab04333053667225e3a87ac40ca4486a5c8ed3a2751e21eb14baf59a3343e59a828589fd7e3b0cd4296a2fc6cb34e64b0cdbf8adbb866dfc8795b77df854b14cda3a2d4b3b)
(k 8 13 0x57ccc2bc2454f5f17f11a6cdbd5f47418cd2e4f74b85ea2611a7f29d9a3f2bcd608d899fc61c5714f5f8994757a0c53c4097313afa5cb74b0b13f8529fd7e16266d8c122a76fefe2e6bf4b1aa334b958866b64af334b8516ff5f057a351f470b14bd2c879cc2bcc1a3d1a4bccc9616248d1c3351aa7091bf891afa5ca383ae3c48d7c8d53d8c879220eacd2444895d2f33358c10ae29ebe9715e19ab99694b43c66ccd828d2dcec294cd0cd0fd7aaf6c8bd3340fd7aaf608cd08966972bd14f5ea76b11f2162cd9d95c58a765e8f75c87b8d6bd66d7d2e46419b1d5ccb44a8c166abc334d263d5e2549994ecd2d8cd35ced1b1b)))))
(br 113
(k 8 12 0x54a3a48b2409149c6d9260ac48e93b9684ed923b07bada76bd93cf42e68a2e5aa17a52d733115f21cb18dc75929f0a29394898e9628a48d2c2450e63162938d8914f4bb89131d2cb627a10e9127e974508dddd264e49143cecd62d5aa69c41d1c11b3b9e8a12ee25a4bbfa4e15b55a7a0e968760abc5293b15b1d12eb90ad488a712760ab54a799e85143e95344ce6621318da4c8b93a444988d31a944eae562c7)
(br 129
(br 73
(k 7 11 0xc518b3d3dc8892918e43ce50ed7f119d89eb1cbf98a94122b16285898d920b544676b108dced62c9538276a76ccf48d818b770fb4fdd8ee76b163857d2e871b2366be8b13a2c3772a2a2d7c546ef315888764835d1429cd67d6cced7f1d0bf58858b74bd0919e97727d62c50e5a286b5aafe22262914ec29e6b9dc74f712d36862cec4b496a73699d9b53335afd92af)
(br 69
(k 8 11 0x14728e7308d172b1bf94b1ac4699ba5dfe8f3b0b1162cd28a5df861d696c59d9ec528b1668a12c5828704ae7a7bc463a608b1296589ee4b0437b9cc875c91d0872654331182154a15cca59a9f08e9ec9f629820a988a52c517294b341533d3dd8a49a28276b13db1494b344f93b3371ac13692913e44488a34c6c5262c148abc19ad910db7ae51a4c8cd06d256d9179eeb9af8a93792b0ff1d0a9a299a222a0b663a0c7455ca345163a4e91d5cac50ebf)
(k 7 12 0x2f4bf0dd326362e288b04c9a5a8aaf03050f4b538087b7c9696a7043d2d4ec1182bf52827cd608753d2e36c10bf16b0da5b255f3112b5f8c715f43a56bf6c8f708795afd931d125508508bfa8c95b215c9f053af4a22fe3ad918ea5a3614f1b29b4b928a714e998eb26622fc2a325aaaa42aa7b57a840b2a93053d3e9136d0bd5397e143350af8dc959254c9f60cc652cd)))
(k 7 12 0x12712958cd645dac8c97a25b1162894d450f4b5935b2765e98a16c731f53b64845dac5e8a2c458a0919496d935b93845b144a57ad906a981b0cb529ad8d54a676c987a9c374d61631ed5b93b657a14548c452d6283a8d93998758cd6141d3b1f875bcb6252bfb1f9f9dcb494894d6cf72764abc2bc1b32d648d9879ceb61aa94c3c1774a65a57e8a4bcf894b661e739d88ca847293ab109493a8787b6516bf)))))))
(br 85
(br 157
(br 113
(k 8 13 0x8526c9117a6089b968c9848d460db417e5a8c8226eeaf1559c9929b92826d83012ee4f4b19232576466f60c932c6b2d49e7a0feabcb496c6455e5a0c94de36732516a3251327a59e425b67db8272c1dbd9e4e04b9683fcb64f67d5819367968d46099339048ce57a2ce4d1aa429228f2727964c9cb624a10964da5ba8cc9c49d2564ce6f64e49c8554fe79bfcb42f71b192bebf965192304ad65e36732501fc62a560827542371e59327a5a1c1233993a5a4b5aa25b250e2139a1a46eb1d13d849120912db75259c94323d6b276484bedc2d63a84a737b12d8c93992d2d969523214bb28a5a6f1b399282b5224395f7b1555eed29c9759fb263a1233f2bc404ada5b0423c21a1d0a50b264eb1)
(br 129
(br 95
(br 142
(k 8 13 0x2d25458e65bfa1e132c9424226daa921e9dc19ac43f260f36925a6510f9fb395543caaa5a8799451543cfd06ee4e44e65a4b2ea328aab17751259cd9e83772a2544cb7fd5850555ab9bc870a99495584ddf067f079214589354e4a8a735364a7452543556ee33e9dafc24ca09564a72791922c68a85155d5939afa7f09a08c92145895364a74aa82c45f939ec24554aaa7a6f84e0eae9309b58967283315c87d2e592f72ae1625c95efe07f649725b0c92e4b63f8aaaaf8b15364d0ce62f18b26ce613ac935dfeeea7)
(k 7 11 0x1012024dd3d5555a8d0ad52856a02a5515551a9559cd045caf614ab0aab77968c1112a50c14acfa1fd42b994c3c809ca27367a0887a75aa2e42e7164dd4c2e61e274c180b56521ca5c95c72d0426dcab1989832aea795c4428458a4c80a726d514d6202894b4c1528750a9888371bd82e509d588a760c0460b56498262453eb054e4e52d3fb253725))
(br 100
(k 8 13 0xb54a8f2b996953356530f098ac6120d498ce57221cb10b117a4cbba9e8609d50abc139aadfe9616922a56ca256824c563093587f12a2747f3dd94d52f2b0a634117faa9310f695a9983a09630913a554a5cc6a7012aa6a90f294dc6c2567213935a455e31c5894f5706b1fcba091c19ac22962a760da4b487b5058f2d14e2566216293296a73e965122acd043cac4d7394dc945486d2a41217339316359252153769408a99c44b70741155a8955b086b0faa1a9e722ab512ab83a0dd52a5a4276d7510f22924aad4a1cd703391414a96a31b25596736702d4b25b4d77909526d5367b4e0c0c7afdb46ea9e7204bd586bb4a1c35a6cb9a0dd5620fb31282951412c8fa4b54198ae5ef1d)
(k 8 14 0x27309141969412c6571113d8d82c6d3418e92d0872a4b344c76222831b47427a7f8dad45493d3c96721f6d43ca45a8b3a1f1d4b4fe079bccb56da3c4572d509b9e891588b12a33d14b4ecc42a52aa50b55446aa75220f2256d535a240fcd69554a6e220a9baa548e92b4746a0faad50ea73d098d0522b184b1c2c4752d67215e6d1318dad6024a4b388092e969ec6c9496db487d9cc95224a61e17c6f12e47880a565f4d9e437ac484b16959368716d48843a3e0213d9492b88a441ab4b2c53a24b4bb6c053614335256808d458a76126bc188d13d94c3c66e524c5624dcb8b4e4ecb44d90e9eca5ab11a385298e295374121e48887d3e82871363195322cae1724507657438b4d954135d2c80a1e43ea62aa95a1f8fa0cf44969650612236928dc1b8911f98d36b15395315e0d588a734b2929c943414dc95eec1)))
(br 101
(br 89
(k 6 10 0x1531acb1489731b2fe24563090a52b90921891163d38da4c379014765a0ad8c8ad8ea540ff7b8eac6138314a218953994b4b4ff47)
(br 73
(k 8 12 0x3263bb726c4251d6491d12264d040be83792c8c91ee913e941508c923a5043f8df1d64c24f7094c268217e6f2aa35a1e3b3fc188ec245a8bf94a4a3de3b3f0bf3dcfe25c9ea67317f5dd5f12a589ef6964850a63bb3de8250458c04a5162acc24406ce21c3ea4563d33dee60b13f83fa1efedbddd6729421caad05925553d2c6031d27e2f2aacf4aaac6ef09c1c6c8e93d3dd2e057bf88cfe0992ba5c09b1f592650a2911f858a1cae7f09864963b703fb25631d0a14e91d2c4fe9b21880ad454c48c7612ad109aa833a980bd0a4eafcf78eb24e793)
(k 7 11 0x7b0f752d045fc744255a212455040fe9d5fc759212a48d0407f4eb257f1d2c83696ac9046afe0256b046b5520a888f746d27bb8f749c60c96ca0febf222f78e9f40d493a7ebbb24f63942960a6d2551a3dc6d514c09fc3fe8505a0a841927b1225c9bdee0849bd678d94b14152efe52ecf1bdf9fc8ea22f73184f45fcfe5293d6c46eaa82825c9d7e7f0988b4cc4fac98e8a588bdce753)))
(br 93
(br 161
(k 8 13 0x2821acf4a089ce36ee236f6bf2be2c44e73f5f8485fa7a469f4a5282b996c3c2838f10a2a97a154bd1a8e1d06db779e8c708ac94a8a2a725dc48d7e6a43c47d7f1f0958c6c0595230560e7cab84f61365212b1cff5cae304c296ab6884a02959c860ca60b4127280a12b1c78b998e5f06d16d928f15e6b105b983f5f8bf3590506d57ce410a955048a2028558b251e53095212b1649290b1c2a93095fa4c849411567a3260a5c4a091460a357e73bbc9c0ab3d849621722e68147ac427a5b538730fa932f859cb6b9051584b64294c9347a55921f458836abd728b0af58884a727d649726303ec25622727d64a4c4252a1e5095c9cd7f1d)
(k 8 12 0x2fc7b0c1272b9459234114a123412c95a09cc24b6c94a84251a2cb044e52ac95fd542d95e64d1b17f27bb8bab25053dc84a4abfb28a8bdc88992bf8e9f4468952d8fe212bf0087b2353a4b51924aa50c9bba832782a84142c92f91e23a849f57e17e572ee5f33e7b815cfb1d5f88f162c453d2a47b24648c9abafc4c52a174326eeaf478649f57fa3299290bd2fe1319ad85fa3417cfa17d430908fbbc742fcfe12ac92fcbe23c2ef095f9fc425621773fc257e5f11e2c2bd2a2bd1e2bc579642f9f57e5315e12a3eabc8f298950b14e90f84afcbf5bc18b10fe28484a54be2ef391699cabd1ec9092a952ac70c92964a0ca7d8e8a097c234b1aa9423f162139569fe121092f9f4b4abd937793afee693))
(br 141
(br 73
(k 8 14 0x4c9631927a58c048ca12bd09b9e89ea46321559eb76122a73d09acf6131d03ec64c615e863583f8fc8c95d669158b1c7ba3a5885e94e6b14e9b1a8f72f44da453a1ac8f2cf1d16ab10af073bbc24d62d536350a1254d6123b72a2aadfd369dc18f7232b1065244fa24e5f50a7429d6208ee6ed28747ce4606aaac96909516c6db49675aa1e3a2d341564368c73eac61216243a3d5e35b984767a58a14b512d16b1d4385aa3d5e21e872827353c58b0a9ad9612350875095a4aa741231d439094752a58ce68612ca763c4d9bc4d96aa0847a6e1f3d0a19ce121bd36950fe0855511e072f8b394ebe1949b244deb13dea6c9)
(k 8 14 0x5a9552854ec90a71e5820ff8310ea764d6447592f7306539ee203670ff8312a5ea9cf7b9936262b909b9e9eec109b9e8a74a9eec93984db24bd262c19552ff31a5a9c504afcc592f729d4c15ec1162c94784890ec94a85a575aface87218bdcf4e61cc9b817cf6ee4b6cfbf3f84786e1926e835306028f2555e1bc87e3cc613dbbb24e66b0c9948b4b260210ac98e880a84bd5c84ab242aab164a8487af61243c197312914d0f7b073bd9b70b639ded0f4f0586725b8e8c984821ee34114d62135cfb6e87096b9182225925e94c4058222592739eddc636125c5535d5626352967eb35f53d0c26c9e84d9234b2fb3dc9a5d8226c9163863dfc35491c98406ef9343e7a6b0914297ab10913058e31cd61095eb0448b1d63bf3f80af0935962c114a48b1d4eb3))
(k 8 12 0xc7043a9e4ec91924258e192910fac73c8164a153b04504d593b250f5918247592f7172ce95a42459326aa425113e8409fc84a7542bf127c18f72d819a9c9395d87e0cf7c984de3cc18f7c7c9d5704f4bfafd5d4e7b96c21e43c190f539ef9331884c3c638c787893b0488b1eb2791834258e43d5b2be50a9d929509d878a793afcf739d4c506d6212430e63f8861cc1ce1e43c7c9f06254324b662cd5474e62b3735ac8687016d0eb98095384860993012aaa9c264f8f12d5c839afcc784854e1f09c7d5c4c57e10c94a2e120c92da5309ab92d33ee1c261f5f538bf2c2317575fa524ec268f43))))))
(br 169
(br 141
(br 123
(k 5 9 0xb9434c90b3da57339050d05961420f2a1488604fe47a857341608910cbbb95fa7c759331)
(br 88
(k 7 11 0xaaa97311394c59309049b264a54515988284fecb43c9e96952e62326cb2bc49a86aac984cd4126ad9aa9e24d4b0be2ce4b4f988cb14c9393884a2a7f07f6597a915c84c593030aaa4cfecb4d95b08f225929357d045aa6224d0363850e4e1bd362727f246e6932ee49abc4e4fa244a7a19354e5314dc0d920633f8aa9fd26c909149d05971d)
(k 8 13 0x5950352c5ec3c5c98e0b95ab2f3a2bf1e2e4c781d046598e4c56a424326628ead465a9e213554c536c7a0a1e12993a633920240606c0c249493992892b0551207319ada50f10dc0a06304af2e57a21b8140c50a1e67581c6e9c1b89cc0e9e9382da3d5ebddd8848b9c0e3b7709348ad2af1435e94327c1d06b220327106106b7b2f3a32501c08910b93fb2caf0c93054e09d2d6eec93fa6e07311315e898da6061fc9ada59709a59e4ada620a0c7606c7808912d20af69a5b2c2cd965e881d55bac7848b795ca714e29d269b0a748c9c4896ab927a4c5552aa9595593dd6824f443f669b0cb3e85748841c0cbe206791235539ddcaac9e6b090862b8a70fb734989365843776a72ef83283752736781c759295)))
(br 149
(k 8 12 0x1094e4172bf5094165d1421295ac864c251132e7a18230573155fd5c88947ab88a94784d5c589315fd172629c2ae79ac91132e7a332fce64269652cbf0c984d5ca110f5393116309a591d4c57f11eda6c4268e17b5725429d36bf0bf16251d7f114de4c5e931426234b3190931c1fd72bf054ae622639475e97d464255728a98a12a1182262c74a946305314757f1139e2c84864c26ae1f45383f5fa6c4057ea5a4880afc2fce63dc431ce82c10734aa1e1ceaec950858b05151921478d60e83095e9592134b56c07d31d2ca34f8bf5654bdf9fc3fbdd960e7591095ed2c14b3eafd468798f830ddaa9a714787a485f9ce6f5b0b9aff0e11c5888cac97e28ee6270ff4e1074b296b1196a3cb865d2cbf18e7317e27d96a3df9fc41b0e2b818e9658b053e086b1c7a9e2327)
(br 129
(k 8 14 0x2f25f90f56672b929228eb13de6f0926e32c5c94760d642e45ab068f67a08396b3410de57d2c1e4b14d859d45b7a7f4115f4b65d1c9c97e4e6b228f55a5820d5ec112257b2def3788cc49f911a2854458b0522193513f95949cde63251825c9374d95e18f091aa92909aaa1e55cbbeecab95f9b0b4aaf97ddb078b9bd64f228ecb5190f514305919bcc57f2918e2d3414e5920b7d074eaf0b7b0741d3d3c29c256d35960cf7649550df315fe2e7e153110b3b369ba0ae426daa2cf390b3a44be39a0c98a6d2a29e1ed5f732629b589eec915e4fd2a4c5ee326aa5dc5cb3617315c2a03ab14658cfe82cba38a794120eeec7135539512129cdd5674a97707f9cd3caf58b2424ca7c58648978bbb97757afe871d)
(k 7 11 0x147105a3a6c7b9ad3049c8bf71a3abc2ee183ad4d95f479ca8b250b94f83ca95062e443572424fa9f122cd8b92453fbf172a31460fd361157748a0cfe0608fd5e837bc9c8e9314766e32432e3b378481063f57c943254f2bd971d9f828d233912ad52961374b58b0466cb65e8bda594b31e4e450c24df9b13628522834a859662912849358b264ee3))))
(br 181
(br 129
(k 8 12 0x6499f5a45cd42c9a5c2450d7284c542a2c18084550f7915d5b6838b8890fa282fe831118fa096f2de57cf97c2ab418d8c1374504febf88a1e132b060d261e21cbfa293f28495947578cb43cf4a08a0ab4a0b26860be2aa50d55cfdbd0f4195afe13292a243caad468250d3f808a1afc2f955c9aa2c9849454fca0c042874f6393f5fc267a57d551625fd04556de17e57c597c11f415c9961fc506df455f8bad0d551415ae2c248aad76df9f64a1e560bbd1e8265992872133d0be57d0e31caad1686145a0a1c62d0f5f9fafe531d0c1ac864c7467cbe4750f2b51eaa0c5dbd9f95afc8a86650eb524e7e60545a3d9c9591d8ad64b4895d758251caecae133da085c8358a141b26133519280d04ca9c7182afa3c469731)
(k 8 14 0x13784c64aaa6a244ff2713529f312e632b30c9508c9578af5e89babe3a0d73d25464a842ce3f5dabcb28c14fa82bd9380a1c7aeeb22869741183ac85de134d5052b371928c887048a85929584cd6e613d4fd93651928c88695bb2b261335053d0e9eb27025eca4434b12b7656498e8e859536418832335b43b264f831922aa50d3e82282aca5493a7eb19b919165087acc3593099adcd2617b37182498c1509095ed3c52cfe52d37b2a6d671b24e24ebb5e844894a371693c24594644af9f2f884d064e49d7ab910f3041fe12bf50884e7c426ea5fa8493867edf4184af78687218bd0868717b2711b10d0e554bb33e18ebb4a8a743d64bf93dcc65a2202ecf4bf3fa6c284bd35860c3c868784901424bd2851193e0d072b11da19194767ee3))
(br 163
(br 129
(br 101
(k 7 11 0x1792232d14a8aca42e62b4f0405734b4a623452aa9b86cede07f3cecef65fc3f8bf6705fb783d97ecfb34d8a0dbd7f0f658d9d5f11a592d456573120213f88a037322280e0e820a380ad44387b5794628caf1a9499cae65a5d52d17d3ea1b392a22037d96a53832a25753f5aaaf2b2aa98a722748594ded931d)
(k 8 14 0x8aa9f1114213f7988a570909ed063a0f25493d4ad131d88896c4425a79acca42ce87a9ea2cb496c76224f54525b599486c88879145a0a1e536d5cb545e62243d399684d9e487a1e521e443cb69e4ac4fa83291695ee520be9b9592ba59ac5ee565a57b9e92ba5a1c95ac61225b672cfab0f79bdeca0cac6cc4fa6c58abe234b98b0417b3367b3a9ab59949753dca087d9cd9ca89412c6ea53cafb3d0c86aaa2826ad9e5a26e53830c62f9391674a97c4b539bba1cafb992d17caf0c25ca1e879b03c962b5131bea1a959c854536d50556a29bb3a1e537b0aaa62b507f2aa5ba8ded0e17c2f35f556f7514dcae3ac9))
(k 8 14 0x2332d1722be4b45346bb99359cc49692d8482535f84a5b57a1880d144b6231d0a15fc26e60bf84d54222918490912d4463a84d56e6832125544b54bc9cc596a31928a9735ec5ed936f84d0c4068a2861240531425064b687b34385fc2536203450bf88c74648429429d5b57f092024c57e25b318a82dd5c476de2dab9ab90c4a8852857e7384d0c2061214b092e488db4568b69bd72731115291d5b57214351476125f5fa8f172b))
(br 142
(k 8 13 0x1392238310e2a2aaa4a4e989496db83c5cfc9fa5a17e871395f828cb994afedf8b10f43843d92872b83997e571bc20d925fa1d260e6c72fc30896c935eae074313140d7225aa7a124da548087d49a06b16389ba7f732134327e59ca724686c1887272b5246e6932832d27221e7e59d412ce91a1c0d9213625c64bdce7371672c5267bd3d971b146162c905ca2edebf8185d49daec0c52623151922fcc94c45fd0d732d13f9e888a073f2e653d5e121599fc462a50c4c52b59064b1f06bf96ecc4b42559303ac9150c39b5732d16fc8828e073fc1c257f8b3997b5cc4328c51af6326ab0304964d0c9f93f968b9324bf81e2c96a06206b15a90364810edf035f97365e7d0e0fc6390cc58c715539e1f0617e6489ea5d8f8335c0d372b)
(br 132
(br 149
(k 7 11 0x12925243306a301af06dd17eb988846afe53032225044693fa0e0d7e27cc4c4541ac85fc0c5c8bf60cd49f13d88d9432d394fd224fd8e87d076673286878bf28c41c3f0640cc6903bddbcae1035eeaa4f57b94e0cd65cc31f4187d0d4e504c19ac506071b4fc88dec3990632e6b81a44a1c3f665ccb7864dbd1ba08bd94d0c0ae60cd78d368649ad230328f3e871550fd4e62d831926389112ec7c19ae069b)
(k 8 11 0x94b8c4dd43cd93750caa89f9bc465a4f4236aa9e8bfb78aacf426cde46aff07370bf438096adb7aff160c124cf412682bfd5d0e530313e9c85ed0c5a4c781ae737a08b914286b266a2e6cb29ebd17faaa6ac9169a08610e64dd0672244649cc9b9aa5414341609355049a92a9f64a1eb228698d04192a113f43af68681cd69620303207394c42f58fa190181d04819432db03258bd169b29969340d0e4dcd5631b))
(k 7 13 0x23640d4b88cb488a968dc94a18c1355678dca438ca5c465a9482f48743272a72c4f78d8e314b96810e6f8394c0c21b416584fcdd423dd662f6861b56f3de071b0fa5089f5cd8351843de488e2d8334221ef22db11457176f81915a1caeb20f796c0c9c881ce43df1e304a1e1f0b2da0a531ba7ae443a86253439594d29f9b1374b0e64d89b49a53931651922868256652bd488a5cb4bd5cd0e3731)))))))
(br 157
(br 73
(br 101
(br 95
(k 8 12 0x26a4c6ee4f0146ab516cab41022b93f639548b6c85727377139b18fd3ab10d258856b645689d58c068a94864a029d0b2d9065a28b19953ab1155a2ad63a8717a0fad90aacde4e94b254249d2924e94d04554b23ec755a18e43c64aa81f9f66e63c9c21cd626f3d1022793b552c63f3ec75630907d8e825d8c7309ebb5090906927a7409e730be816c89ca5b773faed920a67f0fd09514848fe3ca043647e40499b241faec2e14c2b43a75620b3011b280c744c72711088d853a5dd8f195aa6c63a022d51142532394bb07388ad54209d80d1431e4e0da7d8ec2562a5)
(br 155
(k 7 12 0x1fd924756a9b1115da3aa51b22b4a50d9529e6b22eeb188cddee2d99e9515142aa5dad5362d54a2db1948dc44d91948cd5631b0fe2b6a9e4c325551acefa71f8889b2a52b8284ca4e8593b94a46522232246a393baac415148f4f273dbbc9c5e9415d850576a1176c90ad648a51cd43754a85555a973267a07f93a321fd76a10ee4751b3787f0fe3b946ee2c67f1b23f9f4911fb256309)
(br 75
(k 6 8 0x1b2b31eeb509faaa875ac743254259864a328756c2417a0d50e7ba86823dc62a1e5a28a4cc460aa5)
(k 8 13 0x14264c243de5a82a94162c942856a85160a193a3b450a639c6d6a87052cb51a2960a06d2ee8a6ca942b4a545a1d422ab93050e37269b11b80a956b5f2523deee23783b3848d5464d640b5aaa5b838dd9cce24a2d63a39d141922556b1db3b8c5e553c19ee0a55ad552db3c6ec62c44888cc6d6246d6a9b08b9692d8da948d871d8caa95564c6d631dbf82b4aaac5931b464809054b64a2032d8da942541fc918dac59218a872956b1db988b16a2463212d8ed9dc7630f75a836562c904aa1eaab58e9770b1bbc641fd5a179aaddd62c9848729226c96b410b5b3cb54b1bcd8ad2d42864a1eeb58e8ad2d4e7452328288ca456ac71d3c9ca4547260a5b9d042b98eb1baace28248dcd93ac85ad545568258dd4a9d9fa67bc6ebe6f))))
(br 93
(br 95
(br 43
(k 7 10 0x56b646c93a27672b113a2e9ee0796ca84e7131b2175624a75e175393dcca3642ea84b13d87d12baf0ccdde5250cb38e9944c56217543413483649ea139c245a90925a84cdc39ca5421cb5916b490f78ec2562a5)
(br 31
(k 7 10 0x2044ea4e55f1e4a494a8b27bbe2c4e4a2c96c613a3668b254a6ee51456aaa5928ac593e9c948428f2b14e884ac58ea50509d4856c89cb24d9948550c62d8ab8b08d6c8b103e9d02324408f2b14e88ee4c475390811ad95926363a6c2334113964c771e58c989422118d6c92924a34275931dbb8c97b82051a98b258e73)
(br 39
(k 7 13 0x2842484da04a6204f79b0d9929378cd9459e5a44e5259852925434123a26c205365928a949f74e5951d07d2ec266e129cd87d0fa81b29454a683a74dc4e325ee26c4ccb4192589f73258e830963d7c477261fc5d8499f21296a3464c74e62d53902c943614093a1924dce64a4e653a7212b296b37138b1325ee2c4a526c4752a475293ec258f77)
(k 8 13 0x49ca0ce418c5b40d94194a61e4812d8d9324e61b2530ca24fa74096c4f771674d869294c658c9626c4d94ab694c8e8649b32d42466730ad1f49b328962709b2d8c51376325b1eee7f10210265042a04ca6907f2bd027bb28069849ed426516a6289b50a06821cd0f08122729d389f1e2524ee3493dcc474ca176122049d1430db83c6a4a2ca7db99964f372869894267c6636428b263a7306d32864c74649a53a0aab9c9c4dcdc32842994d2286823de9d022716264bdeee5f))))
(br 155
(k 8 12 0x26f074108f39d643f9b211a2fb654a2827384a549690132464e0e4f05141849090f33d1591baa952854943a11a6129505cf3f2748c158a11a84846a96ea9511dc9ac73d12215b1d4954a1754f84ac5b25708e905b2e8d9bb191dc984173658eca9b4749e464468f35932664c9e4773e9aac6362824f11ba09413cd648e91dc9cf431c5dc88b4e4e9eb184d7c366221bab0e84326aa475ba4f848a904faa966d9136c91b25a8d96e9744d8c92f746cf84a91f092788f11e530c93ea6f265a44794c93d6c6ca020b547b264e96a6f06799e8b9a8b0f23a98a02849099ac6c24aa12d5b2101b296a5164c9d6377)
(br 135
(k 8 13 0x2cd83a7e9c18a5540a524a583d38b1136c1cf5138dddc24f73d3862c4eee5989c2958a572d65a6e65cc62b5621369b9c4eee5cd413063f11b4a9623252d4a62777d3973139a1a5460e865a53dad8ad2563a73050ca51b89ddcb988d8aab467394c4eefa713884ca4113bbb1f1b6e88da531350b644aa0a1430989b14ae5f1393e9134d8b2c4c8984f588b12ea727d0c989a6eee02539faf929bbb64e7131391a4c99cebe4f48d8e713bbc244e3146c86ca8ab12ea727d2ba3c5de525cc84c4e3607954cf50527a4a60b8362847ac4314aa2853a41495274e626cb9ddd1f610baddd05278f329649dc50d05628a512784e7d2a03dc24fa95314314b9a56ef833b8430877709d1e23ab116319047a6e7a82b7414347d7cb996777848772cd4a11dc9d54b34da549ec7)
(k 8 13 0x15ec1c6c8d95f3f1093654a4b4a7c248d9e6b22956253c47cfe2611152a0a1cc235b36589cff7e570a62b94518ab386128369898c958c6cbe0a094d1b3909c89d5e84c9d1f8f212639098d86ce7c3768b1d49c1393e91f1d6e8aac2447abd931b589ee67c545b22d34184c6e27771b244cd9398c512a50966d952889a12c509523713398dd3e91b164898b533f131393d36d94797320a5aacc4c85a9e47327a6d8f5f165b392d829ee4cc2bcfe262bd0544d1e23c570ba63e73052671394859a547d3269b638915dc5097c6290559abc8f0d9050d94af3f89a0b450b34ab1ee644c9b13f898a132612226c94da3c193934db1ebe5b))))
(br 89
(k 8 13 0xf6a522615d2257a5c52ad42bcd65dd5f43e26d516a26cba25aa52342ab1954ad52a8290f04f58337c3e3a7d084c6e1ea510f46821632652252e9158b1c1ac8dac52d4b8888bb9ae133d08d848914263ab10ccca51b84c4e1e12254ca42a653138282271d88a456ac515a8ea1e07fbbc3f560964747ed39f4af45887887ac53a09d8ea656b111aa5a8b51fd4a05a8fcd68157c04948a8a7222ed24e48932d7d558e831e3a5524a1fc4f88a7536d90ad15a62ce6522cb5515b418ec260616c0ee02a531e274de9b2322323fc7abe66bf)
(br 137
(br 95
(br 135
(k 6 10 0x1ab11909639b64ae253ab0c51dccd0f7f16a214b60a0ab476871b25739894876354ba39a1d178f054eaad98e8366aa4d4b55549d50d840d2a18cb565a13d55612ad1b24ea865377)
(k 8 12 0xd90b14e943125b28e7556c8a0aef2984ab45ddb2366ae0aaddd5f3eb66061b22f2891cf175f9fc740faa72bcb616caf2eea739b242aaad94894929afc0eba99843d7c2dd4c32a7456f4e13c5a96ebed59fe6c284b53988ecb464c26520d2971cc29c5e2b49e8ba28948aab66a247529b48b596c0c1ce5a2232d6a90994e7eee12d8e9cb8b0474c9969cf3e0fa8b2aa539cf175f0e6a986cc74f71b2666e32d6a8ad2e32d15b0994ddeae064cb6b7a72c214545a04a2aa673c5d7e7e4b119508b50923d9cdb216ad911639cfc588b16cc0e3a017139c76a3034ceaa50b655a4cc999aa4e91210eaf39cb49fa062623b9992d10f3339b65937f))
(br 87
(k 7 11 0x4fc17e36dbaff8f09f9cc53c9e232adbfccc761cc398ec3148f6494e368711b648c99f846e9ec503244f1ba7d574e17ad90d52d2879f88d8db276e56c8d894b26b74f0e51aac996a361aa8db267f670c9338324bf1b133948c58dd3c4f8f2d23248cb56b631f1ba7823d92d52d2324c31bb3a1f365b15a2b59227ab684fe82c91ac6d8a97)
(k 8 13 0x23a8c9992f3318896c96a330f0aaca4afc6e1ebd2125153faf82a491aaa3b11424b64b49f9098dd7d2e6644f55328399948cd985cfd7e370987b14398556122d39fbbc6d3f043cfdaa8dedc8d8b9ab6879f86acb4c6aea5c535b4c6eef9b2a24a4d596aae2a68f091cdb567e0aab5737750a1cdda42d462a470a246e39f12531b1dc58b50915ae3565cdcfe375f2d9294b48ddcc6aa5269d738da1c5d529138448e729b487396e3c1aa912d8a8a5ab5399a73879b67e375f8783e9231b23681236a088da7f8b8e812e7f8ba99cd2ec9)))
(br 113
(k 5 8 0x8d91bcd96d3757af4123592b3732d92ec9125648c95497a15554cde7a29444a4562c7)
(br 129
(br 95
(k 8 12 0x5156a52c048095f20367a09aa0ae99109aaa842955f5ac06ee4e4e516b0198c446494a2bc80a96222b46493580aab9b202404ad3486b1425692d1b770856493d0e69cd555b4184ca4369124e4e5589336494a394275630118e4e853d565a1e5b2c94dc94136c75a8c52b429d8a56a6612314ad06ada4f2b50ccaf3554b56a9916a988d689809551366ead41c6a216682ad6c8dd8ec07f8f0893c8e77763a9c7b8f207635da4daaf648a2b646c8d50793eb1d93690abd0db22ff4988c3c1ac7dbc8c73dece0d63bd781d93c9e9391ef45b3e64ca5253f18f39b69434f4f7abd7c258e531e6221c9b294b224b4510e57b54c735d05631d)
(k 7 10 0xdd2124ab148db2484a3a1ba96b14ae970c594858e7ab1162c98ec3c162c5358bf9ac761f4ad438b496358b242370126a92b2563779babc25d0f5386ea6d5243d4a424a90dd4b963253559ba4435884aa6be57d6b1d0489531d6c81befe2a6bf1d88c3e7a0c95a96719288d55529b1b2a511b475ba29d1d64c252a21ea50c98dc244899208f6ccf4c587c7562c7))
(k 6 7 0x137058d0f79878b196358ddd5ec92c61922d6a65b4a8aaa9ec91929ead66e2335902791ea9bbcf61ec7)))))))
(br 61
(br 89
(br 95
(k 7 9 0x5ee1e7f088b1d520fa5b2221f46984b1d3211d3eb1caaca5b219463a549b82bc758e7d042c7612a558aec33947968b10a1578674db6457a5b019286aafa5da1ed98983668eaf11b2931c255b221ed9202a166b563333)
(k 8 14 0x19cfe99a94998b14e84aa94febd1091611524596c054a474aac6413b338cd2562cd0a55fe66c7011f398cb34a397687a7562080a9552c5112405524949cc6562cd37c1408b39928cd948b904aaed72c73548092226701578a3cfc58ccd960af449332ab1b54c04912db36323542e602cd09496128b692c9f3011614953980aa59a451aa2ec6b2558a1395ca049c957b0c059b7d0b99c89bb363a06d2a52ab95db1e5a424222952c576b90a95cb5429459808849fc80b1ea929cb603fdde5b0181b361e8d1378091319b1bb0854c064a172cb1aa406d689b36322f44aa0a4949bc64cf47084ac5961ab1966c0442562294b114a4f6caeefa1198791916994c9602cd025b6187aec5ca55b243c87c2494c059aa513a4890f2459abd10f5485363301252809138cc3d9ad52280d599c659b0113a849b2bb094a750966c3e92a1))
(br 113
(k 6 11 0x2daf4212a92d92d4bb24212c94a8069539425b4a962c9b9aec58884a1d2e11d76cb05dc454a29d922957a4de7a10ac9085a8c6562c7)
(br 93
(br 137
(br 187
(k 7 10 0x375694b42a2d907fa0c26377307d6483271b2d5c9411933113d6e8b4a7a911b2a764c26374b252274952364d652a10ba284e6284a913a3c2a6522527d2e65a776485cc74266a25c99bb0cb45c943296cc3c4450952864a84e62970939e596961cc55abcb5722a2a92c2c6aaf2d2a211b55c6c2652bf)
(k 8 13 0x62d1b64dcc649655c4597172da5d9c23773a7ace172bdafc8784087d285724f0b95091d7f7f0a62f85328a5f0912851e47b9d9c4fa717e2846c91c14369a2afee65f56117211e3773a78a2afd0f68cbe911a2ebc274b9c6896b661e514d0ae57f8bab8c5336414a1374b225ad946d2d0f2123984b612a5a28d913f84e8572bfbf8285b2142d923dcc6cd2c99a360ee47a5850b661e155730b9c8d2ca88b2a8ba184ded7f7fdf94117f9b1195fdec21eb946ee74f0b9c244a6137b0e6284d9a292d465733f5fdff4e5729e4b53311b2f91e538cc2865a8c91b4252d6491ee61422e4aa9432953b644a89ada5425ed8b3b8731422753b261e4a54528a94ccc4a61296896c26e6175cdca6f70f0b91cc8e154731f91d2c494b1a2e4aba11636d2bd5d7f8f))
(k 8 13 0x8f1224694b411b2282a584850972c90a16ca965a23ac9234fa424212a16486ca854b4106ca12a5508d94689bb3f2729e3f51d9365aca5449c2732748c458a2eeaf64c1442542212a1468a122207ea184ae54abf09d4669616264a7494dd4465635193808e3b94d2ab2a742993a25abf50a34b297e9913511e958cac57241411eb120a2719dcc4c4d94668f4b10204f39a851a18d32bf5784952b2d12d4158b012023664b4b25292afc4aa0294c3d4b33))
(k 8 14 0x11d6ea1e66ae42e51a425bac506d668a3d2cadcdd8aaf0bbd2d4e033bf98e9743e6635487a62b91b226a43de61ec92bc5d52d99843d4b439fc21e1e0b2988ec7364ccefeab8f7bbafe26262b924a8d92e5e61ec912e15b51d433766825c92cdcd69164abc6e90f24b4b6492e25d6723d315c97725caac3d4ec781a6c14580a12c552850a32a3a2cadb06970fa50afd7210d5e17e7f3dc93a4a31d2c5c95e24ea11eec919a7ba957e73a98c94146490182d2c1630119ab9167a0ca50ebf14a578af629b227463d5f53649393246ca8abf58c943355e4e457972d9a08af2f4b9b28c7131b0b164158c6666cb))))
(br 101
(k 8 13 0x11d6486e9d17eaf256969a711d4ecb6ce7f1222c67224a8ca345fa3369273614e86497f1d193195c91d4b68b47192f7165476be4b47bcfcac8b2514df5f4b9855dc8ec246b0d75b2c2a2a324c63b475f94116b2b464a2c9c2232b96d1c23646f0755bf82cc740deaa8d5f9fc60a222bd92f7b99cc46d5e0ae516caa0a5c961634b25ca0c6d363041929d929558c8913248cdce37650b91734b2fe4e17faadce374108c919d391ee6494b0c669628b254657eb1298a111c2d6024aa5cbf142232ad3248e29f25155c9993a7c652e11ac95fd9412db9c6efe5ce4f4139ccc19250b042b5927f18233a58ad12564b04de08e8d1cc18d1a50d2d5e304d6a5252ae4648c939ab52ee3)
(br 113
(k 5 8 0x609cc60d1439dcc64a7a30457e3693b26b25b0246e65b27248d2c488a9246966b5e84bcb582af)
(br 77
(k 8 13 0x15f0d96adfc556ff0f057e62b56a898ad50f608354b72d43c3565a13a5cde61fa721f1b64c4c262b9cd955272236537b14196a535b252476f2aad1c2e71619b8b8ed3e1f030538785b53835727550b22f659d582cc3eee7f064cc6ff331d843ca6a7d38a75ecaa929c5d6c5a8b25089d2aad51b3292535b35d7c8790f9490f1026a887a8653a711daa8989f6538b35898d4492aaa9d14bb6a824b149556530f2f21d90f16d6a92c462271d13ab124a2d63ad501eac4b5415563b833f8b91614a6aa9894c1ac530a63b8ed8d4f770c9a09292d44a4d63fce6223241aa663b9295d4b5631b25aeacaa9694b706506c64b42e4c0b5529b4d045ad57567f8ed9e06bf)
(k 7 11 0x14b43ccd304509ba4babc355458898f8785c95b6d199468a16a994a29ab419490f958d519c6d11d33b650f087a86535b359292aa5073f1d25292955035568b954d063bab056c4e962ab1d878d515b652525cce757773f8b48f4496d288d141b66ab92354ebf))))))
(br 79
(br 169
(br 101
(k 8 13 0x2f6630321280a0c4250d2e57b590b99385b1028357a54404931263fa68b95eac4668cd2123c99a4bb19254ce9e4a43365333579274cc26caf94c0c49606425074b0b99388357a54a68b960e2a40e12b11333042069ad992884af45c8fa998a90313181a667d2675994b35433726646e121558dc243644959e52264bd2d29bca66a49caf92d649286341dd9c4257b97319fd3393d2cf226c4c89131ae44264ebd4a82aa6d8dc25252628e83fd2e4e8d98d62c90afa39470c1a3b364a2b2c13346099a7f9382155ec11822d2c14e66209aca6b2c112e4da9f0166c9464e6e1435535e6166f3160c544077632e339b8326cf312cf01a5c9e6705)
(br 129
(k 8 13 0x2678b44c65d3392a0c94a2619b29519130cd89a0e965b1415a8256135b2bf1329c7b92a16e26536485de267bb046c8cd80ad42542bca9b496b13499ee1cc334bd9ceef1353b25071b11b898c929e57a26bdad8998475e90962b754622618d5ec904eded1ba781b592a78995ebd419ec50888cf5133a894b4e33971050dd61f29ac9e4226b5374b69bb557210f94959a794b2d66279262b1063e1f29ad894c3d4f136084b6ed834944cd8210d3357ca498a02b523a92a020f20d5437511e23d1350b06530f6692544c44e4a4c4cd47716a589329e366326a3363a89a641ccfa6a93743c4c6678b46c09c439beec379594266f83668499555396c3e9430f89ca5929b)
(br 89
(k 7 11 0x10166c14a7c3d6b20a528c1669053655f4b025381509372255f05609292930520a60e6f152c6285830f66a6c29253ca61e0f75aa0b31a5825284a84fecd1053fb0537131b25e9823654b1726cd056a252475b214313c0ae77712989eac89b0e1cc94c4e9ea709eb3436653674d929a7ccc89a4e1f1b)
(k 8 12 0xc12665292a266255b2b966841a84d960c3c0fc99b290d19a58c75b2b524ac7b0213d6c9e4578a96cb365243c3f94e8314e734c8af0b149a6653b64c6c92524ad7224f0910926ca6b610f94d6d9a1ec14b84b750fabcacf722243e535b629ab1096292964c9c3264e19327ad9ec0912852987c258a4c426b653190f5ec2443d69c0ca5931b49894aa5153745ca22b517282850ae652284b184b3450a0a5aabe06ac8729a4c3eb64c45920a20cacb570f94a84fe44487a235511182cc54ec10949430f1298790eb61723ede5311554c4b6172771f61f4953846e52a920ab521e55e530949b253713))))
(br 163
(br 129
(k 8 12 0x516c65a563212a2dde9737202b51636585ecdd9b1721a5427bad8d54dcd19165554345a5821c9b28d724059b5b87cb450a6221c4dd829b84cac0a362d6e122673704b2bc9b9bb35421aa8714255536cd64852a6d450b35ad5bbb8b6decddadb5b4db361f290dd5e896a6ea16586e963094c5822ee8712d376b29b26a564a36ea5b7325a10e8b26dbb5f0bd375627bcdc26e9e1377b2535bacc3d7213116920e62992632950cdc4269298cb4a79362e6530f66c5464864a5b016696b17225a2ba1d92cb064d550f2bb985cb2c2ced626e56b508b1629b5c88b62b7495858a1d960e60fe0d36c9af89ea529b5ae1f1d)
(k 8 13 0x43c7310619d434f02c96c838cabc336c64655f6b1310d922b364a2aa31b3632105809b325202ac99798c655f4b1aa4dcb909be6e0b31608829298c96c828d58cd2c2360a8a88f4a633370c60bc3d9a9b0a2a3b7339929364b9983162639b860c168aaf0a32c69e1e4a4cb46e83ab76e6136d987c5519acae45ca0a464af56457b2b059b91925a0f2d94b43e10d2e59263c5a6c284c99299736632afa5cc666bb1362f43360b25166b1833c16631926e3668a0d9b8d16222e6332da584659a0cd728709d4356b418a2c141726519906873dabc1db164650d4d8a2864e54f6c1c941e6631957d2c8299a2184659b8365c4c9198292ec606558b34828b140cc49889586ae53632a21ac2589aca2e5d5e2b28299c3d894ae7062be9e9f3799b2c24b455797225ab96a92d65898c6525087b1c7592e3))
(br 137
(br 149
(k 7 11 0x305aa949ac35572628c528294b04d6ada2c5c9416096a336c10916096ad51225ae0cd63345ab246e942c10d24456a67e1e43296bd9115a9414a61e1bad82e55560c3c2e5aab529243c4a90eb596b254e9b2522e529ada8c285115c8c18d8b543c5a87712d478953b94c489ac8e4a45ea5a2f73f418780c8490f948cf06bb)
(br 165
(k 7 11 0x145182206c16aa8a8dd0488985c689ed16e246cb91726aa36b51762ed6a2e5461bcd866ad5572223061345159326831b22217b41444d2b9258c117a9d3545995cf70c159a9cc72d28a0d5aedfe5a5fcae12d711928da6d4e1ab117b83cdc42042d8cef39b1424158212da6ae51b6492d77311098c9975265a182c94b51912d8ce65aa52531a28b9183253033119b5dc24bc97a968adb2c663735)
(br 161
(k 7 11 0x1615dcb424c46e1e157c18fd72bb968316365285d9a5732d60d042b79fb085a6b65dd86820938796964c6e6b090c958ed62d45a592938d829c6cab96146f364b192935dcc43259bad95b05b96891c1aef2641484a07691816ed1453ab72dcf8c5aeeae15550cb45c9224b503b4b263729)
(k 8 13 0x161544b88ce8d28ade5726289b18a9364d04c097254496da68216dc7c3e8b2905ac0c8c8b5c1cb5362128c8cc5e98d2d65b835d8baad225d9fa8b252735081e0d66498c9163cdaf64892d5ae0c5ad7bbc85acb56b5eeaaa74d92d169cdac7410a0e06522838596a9e3612c0e72d66e1e0a09cd932d4a406984b16525bcf91912d63d8b298da4c514a2cd4a0a32a48fb2d1519a8d558487d265b9d509352362d5921739f87cb6f29bad850ca4b1a124b454b748d8dd8490f96a8652c52525041ae1f29c18dd43d2d25b044a44a6f75187a3646d692d4c1b264a736506370f96b25774f))))
(br 141
(br 77
(k 7 12 0x16b3131b374a464cd46ca6a948bb24cf7d9acc3666e8e866b648ead507832625d69e4c6562d4ba99b4f16a64cde3a4246c8d98ea12430831fa9c564e6234c931aecf71620cebb9ba4e83630916486d1629165b8c10d421ac916496a1424dc33b25b25ae0c5a8a1335826b3dc96324f7318549628eb252703)
(k 8 17 0x4c683090935d94340e967905dacc0fd4a933389323a7d0614752691358971722ecf948b24c6b11964a4b58c6a7599c6cd03f24ec60c55150f508fb0910f3bae45e94c1723f6498c87a4e8613784a4ca08935899b6365894a858b3dc8310950484b25624b59acb19293818b1119122c958b2dc64b0c923a22b65762ec630a0b6577090931766364c745c884a8450542d9172848c649b2577594a91d176b97b89ba848338cb3669cc2e46b5090660c570c1af50610d84af4b1819ad960c62e52ecb212474da48b25c687))
(k 8 12 0x3595b4da970321226c5567a58b2ec60adae49e93dadc26232d19b250f24f61256c5b5378366ca607372522c7ab8e894e2d16a59092132d0478488b5099329ad91d71d0c5193721383b1864b2cdd1ba3763b370b11e4c6b91729b03cae6b2b19430b96cd8c4dec73d23aa1937b1a54a3318dd43c58e5b1d11db194709c19cd760e6c5050b34e643ae44756a8326e43b2c5ae52111b1cdcb5ca612192b11aab58e888a52d9c251dd59ac4ddb2374a11ba35529649639bb64b54d8731823263a152d92d4b6cdd9a9b35e0cac909bc84b62a4b43265aa5de4c55cd64446c29489ccdd3709cfd6e072b)))))
(br 73
(br 101
(k 6 9 0x37d8c58e722c6133725218b9ba0b251631598852c156b2fc09c77d38af3793ccc4a9ee589010286beb1809b3415a891212ad2d417c9b23a489366337ac5931b)
(br 141
(k 8 15 0x226d91ba21ed952af4244b5017a0b773d395ede0a8e9cb773afcd6130f89b147b8e61635f4d925555732523aa4b870fa62c3c629522f56120d0f6c89adcc48a0c9743e1257081f0c31683731784885b3c8bc2a4b6571224f41ddc15187dcd6555612544b2c26622a4a0b664a0f2d92638194d7e26c91b231489af5ba4d44c6cf9b084cd6e679083106678982539b8996c4f8f1077764abc9e8b1258a743c5a887b64f33d21e0b355549315aa5536c70898af5eb656a212b12134f26c252bd6cc4e1eb3)
(k 8 11 0x2bce3085538bf599a71938f57c4c878c7418c92be27031298188785ce133564c9caa92740d922fe1f298985ea6f2717794c0c424516ab11938dd109aa851e661ec50ad43db2bf0e610362a454e2932757b2653132dd6c0ea80cc57e19327718336bf98ccc64a12222446b213a6fcdafe6337818d944444927aa8fa9899b49c8357b24949a70c92dac73193887ca6b606f6cc9c2d6831524e98d8c50a529a8d920437a766303cdafe269b)))
(k 8 13 0x3748ec3ccd21ec110d11d649ec6387a6c8494b3745acc5825ec8d2f67552d922d42356994b2494c3d9a8323a9692d23860cb696252c911d648dd324d76b13188d2d06af1ba25a95b757a107152344ae3ab543d9aa305bad9462f42865ac157b8c0a3cdcb6c61b339dcc2d52de3a8e564c45a63ac90b394315988c98ed045c9292e63b2d155272c98ea56202b7a0d4501b4e4664748eb996dcc4b496ae622324b58ed7e064654f232cd12d929418aad63247d20c455724b68a593dabc067678a84064a28633895959a0da8d252a510d2f542529ed6ba28a5083528e6c10af20e336b21a434c20eb195c9ee62bf99896c45190bf2036f4e9394cc41933566aa50dbcb938e32cd051ae45ca7aaa98c819ee221333da84998c6bf92d1426671984e528e4a28c81dac969ec638896b16263036a310d2e4f6b5ccce38ccc696cb))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 112 238 (0x800008002000000000000000000000000, 0xc0682000000000000000000000000000) :=
  (br 124
(br 130
(br 108
(br 133
(k 8 12 0xaca54246c74d1594eeab410ddb890d0a54b8a137a7c3e8a56e85a9bcada4e1a83b1ca424e1a58c2f6fe08f4ed76d33b928aaa9345566473924a29425a76722724e70f5b2bf43b188348c20d3e2ea8fc7c946eca412d3a2768224ca55ece69e13f550a56eca4ad89d43522a0848ebf495ece68a29eb3a4c2d3254a8b4d9e8a6f18f928929bd591bac94a86eefd6914b95a2d7c202a56e83cc053e58c4068b670a1aa9678096d27879dc6c20d23a784adb4b69f492af4dd0fa5e8b16e92f2a101a2ada7d2f4dd1551bb81155a0db69fab1015b4fa5e9bb9530849553590bdaaa026ed14ef2117aa8a82184711aeb14a8951412ea9452d654550838d443233faca8aa1868326d33b4845286b9052a58d1341929870379cf0e31a73afd14afd0cb38abafe9f2fe23ed38f92cee032d)
(br 84
(k 8 13 0x16d139209f44a81c992853ea849f93b9694509ba16e3599989f8b5cb53f64a5c9f95199a0e3e0e3712ab511221c6e213948e4471a8a549c939216e2a191cf40852f4d271272892722e8da95c88b356c64848967919ca55622360835523ea59fdb6822ab532662b76d3baa75990c944e7820ca931394ab249c93f4e52b59c8826d2664ce49fa7257e5b595088909ca4d064f9c43890620d0a48d2a91a8c345146494b779993b12622f634ed4b39163a989b9dcce4a54c2867754cbb45908775ac9314f1515a5373b96b24184494fa774d86563a963701)
(br 77
(k 8 13 0x932421f6e225e8a42a8437a544b96b2592646c474e280d449da375f37a74434374eaa1ac8909d480922d524a908d28520248a5592bb23a5095f35e4a1172146c9ca421b4329393689e3b7123690d6c37927456e818c594bb241ae4b9ec919c9bd2ab108d9debe5b49f880db6375f23b5313b808404fb3b2782c3458dd7e8246ca9cfc80ceedb8f0c25090d8e8124671b80dacde237014341853e8ea036d09f9bd0d2603ea5563254345b64a90a3b0164ad48087d12f434cd2d8f92d5b42753d99c043d8fab689dcb53fafac64a2c46e96261c1a65b5f80863d7d1dd592c1eebe4f9372f86d09279274df7f07ec79414fad6376ee0da2c8f24cc04ad87da2a849cac6be770b0ceeda5dc4f91c4eeda6fc394316b378964ff057f9b89525aa11329cc043d88e13d1e378cb4e4eeddaf98636a5)
(k 7 10 0x13d27d010a2974956ea6491a768da744f83ca55322676b54c406669ccf53ab323a6489d07d64cf52a475bab10475d8b32be4bb58242dd4faf425d669dac89511c2373b4aac5921cc5b27e23aec4b63e2027d2263a8b12a11d1e1ba2de1c4fd7f2a13e793bc6d4a27a0f223a2dba9f13945a7617a778dacc3e8a2a744b9ae64a56923267a51447c74c96eac4e343))))
(br 100
(br 144
(k 8 14 0x135123431225895b6d0ad0955896a559a943085245428fddc1faef6b23e43813cff1f534d93f030ad7562d72b35858a695a50d55250fa4b52a56c05534f143122834d87912a25542910c2a98439ec914d8a98c289244c68555813d36855688c955509d55154d642549ba7f5350d371d286ba8859f67e50e5a23a42e5a852164752d4dad45b49111e3985848ccd37ab25818d6254a14549434dad4ee0853e95aa911f9f88fd453fc7a6ea731)
(br 150
(k 8 15 0x1692d6033b09ea86b2545252b7019d8b3ab2a78fc50a035d085236c74193b4dd7d350c7acc2cbfa622d51b80d475e4f151388a89c48da858e2b5018e85b50e9e4941df1e4fc06764fc80ced1d11e9f9518bad453d429e8a1868a4c6e02c71c9012b28f8b19f9252a3019dda40fb2558a02b52b28fa9e9db1c9f830a9ad901a786d2a280aa6d21e43ea5c3e9011c4f29b23c09f1f9f41f9e5361e51ead638a1a921dc633104dcfd4f92ac5015adb4528277631f93f4ecdeb511f1bed69dd440e36346d8e18e9fd8c4058f1b5ad7d362850d4066a2be4db1c1f602294e250d7431d4db191b436d6496769189fda44b92ab52c6c7af8fd527b11f5298e0ee9ecc50a47e86525239a96b27a98c5c36e7798c8c80a624c6bf25548a19e49e9694064b3b125143498bd8c5093da8d661757)
(br 156
(k 7 12 0xab8246929bb19552a5519dccc15165aa6ae2d441a6e9d48cc45487d16349a95621527b55e622a6afd2434abf3b276a909d9dc2d2325077858a91527b125584f24ed5c6ea46b22bf0b27aa9988dd14a374f2712baa99dc8c1f942595262a59632ca4d7e9e5fd6518354b2eb20dd1adfc162dd48da4508c094a9d2a2916e986771b1221dc2ad2271a18b512a91098e1e767713b16ea29332d371d)
(br 141
(k 7 9 0x14a4b1624cc56632c725933232c7308525559da5427d0a58c652351030c66a213f8f83ec067725b4aa42563a576761174bcec4755d9d8e70653d1d11958a033b3d827641b4c949dc64449694ad2522b5)
(k 8 11 0x858ca8480880c96a6233639e89da3eaccf44896280c96d2a924a58d524951924b01ae93148ca99529ac9486c66eab50aaaae76202ab988559c44ee7a98aa6462b4dd2fe2553612a294e359549491c5233d1afc795238b1a55cc63e574274961573b32cf45655d42ec44edd44049dab2614eb56335111e49855c7c0bb7fc0c654211f9ea4420e3e56632a10a7cf50d8f8912c64b69548912c4488ee54cc4594fa54a922251d8cd7454812b9192a4492ac537695a8aab1b312aa0bb5953e7a0e38d98c7c2d7332d71fac86acf662097c7c7c1963e611ba779dc644d88f949bda44b5a18b6af78b12abb156710ab22ebb48848a556b199dc76a33f)))))
(br 94
(br 84
(k 8 13 0x3c8ca9f091ddc91ac6620a5308ee5f2fe2d4ef255d89bcc436931909e443aad3e0ce9315eab48a244f82ea2c0bb7745a448d88b9c92622cba9f0b97708b24e722aa892ea7d96093949399ea449e89394a7ce2a111f215123548ba373931d1f5096931d1f1314c88ba147731cf65543f4f854272a13481747d0e399188fae27111291085a291f2165a2ee2d9ccc54a1594a67e354f42533f1a9319ec2c16eb628636c723616b85cfec71f49a0c44a5a4888750833e6232d428925b3d2e8a9921246d3290a196cf4bfaa68991846ee28327a32a1526ad)
(br 133
(k 8 13 0x57c849093948662791579c83ca2c45e1c9cdcc4e5213c93a4c56a83b28526373931a1c58f2dafa8463d1611c9fa368faf8afcfca79635568b1b4188f0ad9692d23a2c8d8ad25b639fa0cbb6b0928b18bce6c634e570ad2d6771709fe9cae8bdf44855a285af8f2cec78aba1c2b50f6763e8663e779b0795568661e77732d8514949f42d6baa2c6494a5baf9fd8c5fec609fb1ad7c32ce4fe6e9f1b41a4c58d6a027cee41d8e82b58d9290ee4f87794c6e8a23e79063d8cf33113e6b8e21e55aa196925022c9fc3907a1a096105aa7cc3a1afc6c20ec6bb84720cb5af89d6342d957a19dc5c1e4e21e4b55089350d23299ca94bb949968871dcc79c890d0e6213e3756d555165be6321a7842a24910a4d0d22083bb883b5b2a612ae7790d5427458a165ad704ed26ae2939f2d6be16b5f2aaa4a7b77adce68b23)
(br 140
(k 7 12 0x286a0d648e91f5a53daccfc48820d2250d8eb33302772599a7e39488509334fd236b476bab50995882fe4d2aa7c4caed422fecc86f0933292a391c6d2b142898cf44f9771b2d24c53e48d77334e82fe89b5ca498cf46768259529c0c6c9d81ac8337d8ed6ac8bb2ff5591ccd234510a36b594888913f3ca0c266daada4a91aa827eab28473590a2d6e87235d9af21)
(k 8 14 0x1175390921988f222d1b589bc1631da29331e48eac65a26e3795a8b2aa1171d37aae436b0156316ec850a4e9390dd2e7b544c84f24e51f1652b49d37c6c374ceed5132148d649887925aa2a24c223698d141bcdd8e9498dce522a529235cb648cda5245b0ad589b65a04b58ab4a12722c63add23a06f44ad2a9ab6da989e4475ba2f36d98986420f218479988b4ab5632d11d6ec850a11286924988ca2867a6d4e93d129b1845d8e624fd1bb8d14376da2668998c848d8ab52a4648d1b71491ee4de46c5b27b592929ec8eee30a615953d6ece52271))))
(br 106
(br 144
(k 7 10 0x2fa91d0c569ba2ad4342c965444bd0c5567f0b49885d56474f042cfaa1aaa32143aecde0228685a85bb4510150850c04405426f24e9a1aea196854d5ca884da4e029156cc46ea5a216af56857b744c449c06a2ad4893f27f652024dd0cb2a02a6c6448e861bb559fc2d422ba5d0933aab55359)
(br 150
(k 7 9 0x5a905374109f4a93d56ada7115a2d56d50e8219e30a74b59890d274b51314e96aada8a245a89ba19452d616a118f31f6b10d9fc2d261377d48c20d36934f8928611de628921a17682955d8872478d05b499592673d41c7c4f4ba10e5b06a8349a6d5aa9)
(k 8 13 0x14924e1b290c65652b1f24a1231fa8a742629d8c8a124653452c6ab9252328fd4427e33452e9192769b0834885ba8c7d26a90a998a4a4948fe3cde165526166f0b1a6cdf1f0c25097719b5892a6c2ddfc16d37710509ed5223e28437a46528385894a3e47f5e834dd376349ad492a2e28b1747e861999ea849191227b0150a742868a5171a86ad6322460ab38ab4bb8f85593b57a7c91aec57c06329d13e8cad42bc48d5e9f388dd1318fdacc691a8898aa6b5919496b25d1452ab8150a62254ad23e42d56a32354ccc9283d959a0ccc12a715786356a46a22830d1232510d48a6751246428952b67769548592d649a6ca916b2e90b18fa4a3e9b378a4ca4b2cdd276304be3d2691ced6a202a0a74b524640526992a4a483ead485abe026ea448083e9bbc13b819cdd9e274b5464a9bfa868b1b)))
(br 144
(k 7 10 0x42c85a86aba1434869b6a3a1367514327aaecf13753ac9e480aa2928a99744d8e293112a8d66829109ba184899ead858859b455e72809566a202404c33511667c2e8a4fd4342c5e49ba1a168510bc690b2673550e0279aca849ba46135809b4fa4d4267819ace41b52622caf9ac04aa13693488bb2441175728686859019a9b68a4fc9b50e3ab1)
(k 8 14 0x6391948d8c33ec71b163a19019a82d69127d5f598cccc2d70b085cf55b592333b8f81166f8fdad7b54cb69368c98bb5cee3a2e2569c4b8c8d199996b24d1d232b113ba0a3aa58d8ac976bfc7c159d89c4992b2858c97f233638fccc186764644675f334dec71b4ed444d9763884ce2e8da6d0b5093348d1b2d648e925791d29a4cc6d26b1276405712462873b8dd44e2101479847748e16a548919286918bb055a77b138932af132858cccc2bd374ed222bd370c33b8095f20c8cc8d771b4ed148eace4ec71a1812f838d87191ced599a8c0c6c508a1142c7c1ab4ad8fa8eac4a18de9984f14349187c1ced8ea54d967236a50b60b2ad4991b48d421a4c74313b286b29b4892323655d454ee4646cc743060cc33b8d8a19c64735142498aca6b3b24e4a4d49acec5166aa126e938da6d3b39))))))
(br 144
(br 110
(br 147
(k 8 13 0xae9b34308b378bce1cb6a7a6e6ca2353141bba86156464d53f2028f1922d6721f5438e9549ba988b4cc22f76578af08e8b43a5214c3710c45ac48747d4f36ab09faac5594dcddde862baa1dcc4398e50d9bc7d3c4a672cdd5e46bb0acd9eee0bd55e0c3269b77a183ca840dead4893f4299d11f1d57aac9a902889b29b05797b1dbc93580a2ea64dcaed0c4e6535714215e94edd564a5175391decaca9a5d4b9445739a8ac9739a9c44a88718e8350967559165514d6ca229bbb86c93550b249aa6eb9ce4517026cc06a628abc88e1435d57b45cdaecc904ba2a6a51535ce833a8ba2af6873991d6ca0a7e28226cc78310aab6494517350cd6030b)
(br 133
(k 8 12 0x13faaa84c924448ae44b8551f4679d4f20cbaacfd22b124a4b50a50d9ead2462e55722c4296b93a184b9f8b9d0c25d5d2216a89236ab97b9fa849482ea151217d1ca15429f13f5e93fc08a12c6ae32b434ff3a142bd6063691aa9172538755c24562174d55ad0e0222eb52f45ecf450aee284b2b9a3d149f8c92f7479e82e84fad49eab5277112548b2547a081171f92d04a3cd6e624c3a97a8f0b94f55a4f68e8b145b885e93f0e13515eacb89cc9ea8a9aa2f3e9f918d50aa931068b17b22cf29f11648c813250a22cbeab22221c9193d1618d574b821caa9348ac4b6a8a0e64ff566746d2626c8f2e24b2536933cf2b530eb881050248d0535678559eab6ab4f)
(br 77
(k 8 13 0x137534add541eefb450d5ac909a693f1542a8eb090754890a19f5b2acab59aa9592b694df4aca6e91a2d0c2ae7eac941a2cd44756a122b10f248ab4b516294a6a122b1bc8d6aa214912c436854d631d3bad4fa56cab214b52ba94d142aab2a2cd542cb1062541e4de1d52f55097c1cdd6226e9351c28652a6d14a68932a66fb8a8b1d5ab642ab7b66e8e22c855de6e51c55af737a99695445466f4f99c44b5894d168e5b69e5649bd4451e8a60eb3351711564fe0e7e307559b8b530e2b39d9b974758bdb6b64d43dc649ad3e662ac2ee3a22eda5c6836b23a1bc9ea0d1caaa8227e9a2ee8e2ecc99553fa782d5137116a27a54ab8ee0e872d)
(br 140
(k 5 7 0x28e4faf492ac4648895e9728510aa6a4a910bd2475bcd8b5808bd246bcacf5b17267c6e8f45)
(br 154
(k 8 11 0x2ee8a2563ab12ea9f973a2a842c4fa51d72246286aeb9a5ab1a28b18e9b456542ad92a79057a3c970ee1655e95588ad12eb92a632caf4a92eb1368ad15a2bc57ab706953c98c56cab2529ca03455093912b1d1569728e51672222ab8ea2d62236b1162ab2b655855ac50e156b18e8a190150ac68a8b0594a8aa914ad2034550abcda087adabc5895b292b64ab3cf20cf4a9ec9499ecb1559caac2529325562106cf2732950d141e59e55c756a55)
(k 8 13 0x474aab108a56a144f84f5231f56b542455e5589689f1d5886b47d5a951451d57a47c8b4b8d94a91f2546a85e9bd2a8b23617a359bd168f568bd13700e6f5ea2cbb4f8bb2f28b06b4fe042b523590ad488b796bc3eed166f19233e8bb5cb414faaac49545c7d56142d9109509842133d508a15ca4451d4212984cb53d4755a24684ab3710ad84ab3472c25597256c76ea8532a8496d655099e8b09734b6eabd8ea542b61211779406b255cbb2ae7a2522b6f30996b5433d3d5e9722e44597648af556080d5d16930958e976bd23a5db65624a445895215763553d48dc44a53d27a94e1eaeb9ce4a9ab30150d14e343))))))
(br 106
(br 140
(k 8 12 0xab095aba2c13eca516aec128aaaa144c66a216aa1ec8bd5e8a5b14225d72429515a87d26480a8455cc6951423249b4a8b2c7c4f5ca142393ea928a98ad49b4d0830faabab8add3523938b9157baaa4419728598891e646668f6522ea3d5e8b3d28e4dd422af4d0a92f885bed1d7235d55041d6e2e1435b67d1e8a2aaa10a16093e2cce695142237834f860d0a3f2aec1b06ca2bc438eaa1399342e6e227e7728eb9c18add1d9e5daccb44b6b2304a2c9460854e35420eacf4f68b5baa81d55260a84bb9828310a5acc42bc5cc6eee26e48d073d60d168e0728301cd64f2955d883267250ab54ae5aebd)
(br 145
(k 7 12 0x15b2d1525e9745e8335cd842f5729b8ab9a8a3a9ec89c4b996cc4a7a4e2c2952a6b907d5ed6dae21654d6c364aba8a6a63e174f217452b727c69312a423cbda0d7b0ba3cf4a7ab22b495c8877095419573beeeb627b310ac905075b06746d7b37109adab455e5a9ea555355)
(k 8 14 0x912b442cfb2513585c0480d1485953568ad92885d76033109fa869a809331273f928b929e93d5e7a2b44272280d0c4d69a2e856d0aab10198ad4fa56a6cad94f4f52a23e50e0d5756aa44c6ba1227d2a67a56c2eaac915b02d6a6a9adab450c82c893654a56aa15743095156b9a1d3d279e853d572792d04a192526b01938f649eae55c57c9412249a6ecaabd555a2c32508b20d43552ab4324a56c9d7a0b9a3d6c92aaa495553c9250c931cc4a9d54bbbb2fa648b2a468e5ec9b1529ac6ed6332d293a866bae96b054e75435b14345094a86b7279ecdc98a36262b912a2b53d4c572a91459ea6271a88ad2b284827f83add654214233c83594252b559a835c3b9d2b4849421b3094ad545ca8b3d04dae68f31a192524b550ad286ab6527a9293d495ae286ab45142172a1279475ecc6172d)))
(br 94
(k 8 14 0x5ac6f48cb517991c9c30f0ba790b9394549e6e49c3a92b41558a2ad37b0d7adc9c2ab45bd8b5a2e9e2aa8b0853edeeb70b0a1d3d522f6b3143bdab68b938676f6c388b93d6c61d9f45d3e16ab0baa8a71a1898a9f65554adb0e1d49560d16162b64add4bbb1f452b69cd964ea191826285b8d95552466b8adc8eaa1832319dbd9c3ad97b64e4683a3d16333d1111be4e85854cde489599cc9e6e11224d47aac2c1069ba4d12a95a86f2b693237592b22b68da0e8b478cc945a94792a3628ac722253e46ab2d6da12a2b723a29c411d42a8a710c3eed166fb585ca14589314f50a7191aacb5a185550a2aea3c956a48d5602aa2c973d55543452862e49192e8f318584f54d5550a5356b3129a27ac1a3d1417367a38ae98347998a3aaac126e3068e47add66332d)
(br 90
(k 8 14 0x4c66e262a2d4eaacb364a7a6e53517ad9414dea76d2aaa081d50618faadef07539f91f36636a90c9aa94fa0c2caea9b190bdcfccb87d9fcdea615753a0c9c2a6ca9f6ba12b55252ad406da5b501939390fa9bc068a46c9ba834726f015c8ae95a2b64f831512637d0c165db4fa5450156aac4a8faa8d35933515a2b5722e5432aa80dac0db3555a9a29b43c1e3cada9a2e653474d88098480b244f856cd602282ada3ae5520ba92b827765451c3ba6c67c2e02c113e4d8bb1423e8e52a51d011364044d98e9f85dc4bab9a294d16b4fedb0b1621dd9212e5d5caa48b94d45f5e50d17b68a3cccf69b98cb41d55a80a4e11751d966cd552d11760c466ccdc5566e08de1f1f8396d0c658c12f7839b93f0ab3397b9f84aac582cb202d9aad4d371d)
(k 7 11 0x5c4b4a7b2d0fa50d3584ab2a1196135a7a1665d064a4d43ad04acd5c11e45cd48a22ceb6d96aac48c54e3f41009a759a9b5166090b2d55ae42e49e26d262549b04f4da1596534ab42c1d4f242a6c1d66a4d542b6a03692e442d82548a94a90b42cf65a47c9384ad06160598f9e536c109f18d5618d271069b2792725b0baba14938cba98ea2a731809379eaa64ac9)))))
(br 158
(br 110
(br 132
(k 8 11 0x2bf3b17da99699dc7c9493b8e9515063e2d69ca8f292831f474e343116071bba0d5f5da86535432a367ad88f02ea455b5911e3c8bb0152aa5161b38872397b59cc6c99dc9c5ec65d7c94dae6e2b37ba3850dee4e127e0a8494d5494a4f67ad847c75291abaf911bdc5ea64a4c3d4447942b3c9cb48ca2554d2c288d9f5e143872af0624e92d742ae4a254ab8ee45237b9d8a095551c5293d4150ca49cc9cb0aa2afc76869b)
(br 150
(k 8 12 0x2cb3b1633f157670a14a84b4528612a47cecbcd66333331c444d2136615291f5c848ce3430aab3c9c185692d98f0b50a140d6b1b696348e86167ab985691751738d30ad36305ea86e280d161642d3b14258c8c25682c9939b44a90b49d42097afd8d2716d3315550d3616385a5d42c7528529dc950a5ab96c446ca6d0755689b52b1eda3544b276286d25b233330a58890b50b1eb27912323d1f4a871a18a514b6d495362bf6348c27367afa475b12a101c4a54e292cee4ed9)
(k 8 13 0x24a915848c8b5d0e3b510a1428a1943b8aa31d48d1447943388528ba94b71515631d4db64aca32295193c91f0d5acc649185d32a958ca46a2494404b14e8acc052319a2891d45436cccc5d856a45565a448d5e50a450e1239158450c04f24ccc71634a95928647a960250c91eac6d71f3b8ea46a22a31d0bdd653b80a74bf8d8aa33b8e8a4a955980a468a48c488956490152a6cb3d6c2555e61c3245f5f478c907964a95373b0529416ef5e77b18b3d6f060eea54ec41ddf0e56c50d8ebe91aedb32712347d4a11ed905292b91c5c7ca28d98e8da8d958d964648c48d22ab246bb8f9c68648c50f06af9439194348cafa869195756bb2b2a6a66918c3d8ece2cb23a1decbb959af8bb92e462b35fb38b2c8e875b9381d64ea152511093a86ca23b67a4a227909ba4ca1b2967a4a229114252893e1d3723b5f58b653739)))
(br 94
(br 85
(k 8 12 0xaec64918a10f2d708b91aa6ba28223b7b919b4b8aea277591ab23b4a4583272fe14a8317b919ac875a55250d27159c6959aac65833306b92a4e12a438b145835ded672791842c8c6353b330bdc8e3a2478d55666c10cb589591bcd73f8cd1452a2256e4e47c599652b7332c6f7270fa27c3ea2eb622e870b23e4cc6b2c4caa991ce42ee768585d8878d10e852761164ae3485919234ecdf692d885c4445a94378b924b6d91da49187142aaa22d4b8d36820d438d2149da2209f2190a7d918de872546b97635cbb36ac68a2951150c556b25662e2c4639dc66672d)
(br 80
(k 8 12 0x4c6bb190aeb06322d25a6f72354ccc093b4b55522449d1b491a335d0bb4a6477560c9c2ea609ae19cc7182775dc9e4618e1c71b990d8e84e3691aa2639d2ea22a90659173a38a229124e23c91a1c8399b0633450296ca11f3b5b93867e8b5b14532aa461e625dc68d175f28eafded87a2c2caf945858594fb5fbd86388bbdd940fa8323e76b72791ce48f89cb1e462bf63287230a50c760d66be3468b31e475b1ae255773b938d88c46ada46a888d54d5aca62790b2b545da56b20eba1434cba2b06321838d0c1c696c418834e82aac5166d09f38b1e1621ca28836a893975235a4878d155355071f1374986b41b1d532d)
(k 8 13 0x15f2f67d1963056b32ebf2d2ee8886b4c71f3307dbdabe0fb7bad931182c3d165b0b35657e1602a3048b3ed7ef62b4239f4bdb5c4b6e30dadc9c4884ea5448ef6adc9c2a49dacccd82494bda46adc9c447862b2c191cceba274a90ba42a445aec7110fa2c6259541647135a152248c165b11ce3d654a97b49c48d77334e849a226b54b068a2629d26231c6588aa43e92a12b4502d359c53a24d52c1968852c4244859395999b0458e4a163bdd6523938b2997312ca92d66675d04ed8d0612b3b2bcb4aa4b620c47d069bd66662b6831314f9f427ee2b2a626563cb4f319)))
(br 106
(br 150
(k 8 14 0x285833b091a5676b90548b68212a2d60db491886a574642d5b3787115a79305361423d1724d42d648c8c94b8b1a5c274a1296be7305d4dcab8c839b252e43c690b216978f842d2e5d1067321659d998cd950a24e23f83acc2c93d6c4b84b974398b71a304731263c9750b3b2dd5c061b6aae836085d906c138813566950952a4854b97572152a39d4466b6832b64ab5c93a32214f611960e341ac838c89f38a16ae2513b56d0ba38a90a94a9492ea15ae5b50d14b596b9d888cec5a2d7598f9171573b4d85ca145052ac11e44b89ddfc9ddc5562ae85649c42ad0e277171b90d48cb6a9a896ba18a28399ed57acdac98c5c4e8852fe9bd78690f6aba75573b8cccc20c45a7d2e0294f341208e295648c69375f50c9dc9d42d9)
(k 8 12 0x546171f14f58ed32507d92cdca89820bb575a4acb04b64dc0a1abe76be5da2c642d86c96cacd7c5c84ee8ac180c641170108b80e76b69dcdc488b36bc8d425ec5663291880c644b45043a54d75496c14b3ba0a46915593b59d7b05dceed25b2d218ca9aeaa2910634ed4a10e9b548a92be9b5db6593272fe8b8bdcec5253b55c9d17b496b20c4da769724ea123e9a91fa8a4eaba0888ae43db32a10cf16697d783ddec9f5581ee02a1a2a740f76b1922eced2e159a8c4556a9031dad0613a8fced2e149acdad3b1453262e54a1c7955b0632285552a64462f7b5ae6e0c1558c19dcd413ef635d67270af5097f4e8952cd831911f4c9318b99f106cfa54216228f9ad5625435a7c3a83b3ca5c649767b9daa64733))
(br 86
(k 8 12 0x2a28fa632d2120b1459b422d628596aac31d4f96863d3e665ec6456948c352d9389ac2414b7193c8c656ca0e50a49d0b10e49aa4ea1066d22c32d167952cb54210a52a44bcc95410919393549e67231361165bab8a198e6626c13687a0ada6f11723294db2d55b04106a14e92347d5216999a7284c7c91c9d8213b4a9094296c426764249dc9cdb6927610a52b0536c78e893ced0b1415486ba3f394fd825b026d832742b1c918a924e9ab06d333928306daa0c2c1d485ba931aaaa430471276634297d36a75548549d555594db6910a158e2548873190b45c9da172736831a1cb75723e4d8ac97f9dc5ea2a1ccc2a49d1e4388d6854d8750eb5b4189b15f48ce70b47b1e5ac9)
(br 82
(k 8 12 0xaaa6cab17b2ae4f23276a888bb1cd90c1af9c4596f6a198e7e2be9b122369c6722c75f2acafcee4ec91b20bb6baa50b25a999e58209d2e9632d16235d1f4a9792772d4db644e6464ec9b0d79dd7c638c7abc2e5ac14b84b602a9282968fac15589117d54cb488a029d2be4de23092721272ca771a4e46b8853651f5fba90b4ccd91721830b47b1e5ab1085b067284909152c1c68c103a8f44d60b5eea07d5f47ea90e255cfac196a54af8af98e2da6e5a3673a0c14a83f2162d38cb63e267231755764e9cd7c136c1168fa80cb5ae7964c944ca2e13341cb52e20c9928b17508282834bcb445e66a291796c8d2a49d3f23eafce4aaabf0926652447d6d8f2d15f608a0aaa6d849715053396a55930d)
(k 8 14 0x4448bae2a105da84e22228354c8c33d5e5483928aa99181ca1c4dacc0e506a94b8548baa0939333451ca0cbb23267d0e9150b044887267d6b3889f15b61cb69b5d90901c7224584a4556093ab391508d90fb69b0cfcc10a0df72a3eab32d093e0d355ecda48c2552c916128834a84ab17687091508bb06fb19225da84a295b29954266a1669721222e9148d2da2a84ba10e65254a12d7236c9634c5092ca752668493343cd4304fa848b49f6666c8ab2852295648ab17b2ae4f23111a293f60c6450cc631cd94d82545c92b3bb4a6e120ca4aa6e722ed4348c479773b93b263a9d))))))
(br 88
(br 110
(br 150
(br 90
(k 8 13 0x5cc47d7c4753908f93e04aa0ce6d4dcfc85a331726e4b82be4b39a3c3da5c8e273290bbaf8fd367704a9dd361749ace6da1515dd344d6722d6b19d493aee9b810f21d501249359cdb4aa24e14d5b2a936775289b0b1956324dd35398ee442ed2a4645dced0b4793612e23c96604c223e4e5526e7e1473ac2d198b88f2169723e8588f9389347c8ea3e325514245f221acada847e9b3bdd449e0223c80c2c2ecee9b127c094a232752ed01b6e2452a3a47549c08474ee9bb88cf80dd4ba26a1dc8f40aec23c775dd142a8499dc4f4dc769a25423c959ac9ca392a295353ba6e7367)
(k 8 12 0x3ac74b192e26a55564a524d5c4d54a466b33301d4e391ac972055b6871156b2950710eb59458af4a926ae18112aec38a9f01a284d9349aa848f9195782acd542952322333bb3a2e6399a741f64a42eaa223952cab9ab90b2233509785d8c4feca4e66b2726b1db48a2a9242eaa6b27651488d3e6a5264ea114785a4f1f1762171f9f8bd15a38d5d1743ba88703f4a888a6a9593abc4389bc38b2d6c95514de2727d07e57db54555a744ed1b9a81933b39945b191e1614261192b9a1a5ece5a493c94556d24e56922db4aa935637021294dd54aa9299ad5eda552d215b4313675b28ad9aae449c5567735b4c77226d11ea292a05de09856912647895309c68623c8eabc48d2a11d5f47aee4e50d9128e7511e5644adb52ec985852a2c8e93728a97a399c4592a750954e92ec90871c48fafaed36d9))
(br 156
(k 8 13 0xaba84d9a282a71d48af4a288ea2ea6d931d0c2b357674a62ae99956b6143232776714a3ec7c88a3e632ce48d338f9553a1f4a2a8424cfa24ca147964ada8a7723e165498ea556b352c6c193f135acdce76364366b345a184aaec46d5b47d7c28b3b03ba3cf61e5775baf91c2e66b9d8489dcbd08dd7cc487bc3cef4a390f6a14790e6f12a2be6a2f4a2a22af4893f15e634eaaecf270656c8d9458653b8d92442c2d9af8679be0cfa5153550832ef74f494324f632d1148adb6923a60e4b5fc58b2b06a10a9dc5458eb6686253630df8725c5096aab094d8c9de1cde514954b819d9691275576902ecef5b4ee4e17648cee3a21c7725c1224f3ea866f8dd7ece12e9b89de1d4fafc6c46d812af0648c945a888b2c9348c5eaa9b)
(br 108
(k 6 9 0x26f2728a3a89b5dca4a281bd2345858acd6d4593c94388a1a769bdc44eecf454d8196a2710b526e27b88488ef675d68a9b9f846c29ced1e60d37875164f1d)
(k 8 12 0x46410f27ab87d99a8f3524e24e958c85d4baa6e773f2ea4a94b278ea448c88f0f6a15d855abea12f719808a1a6c65eeb272be28eaa9648f85a4e49eb32513249e9a53525ac89d8bb1d29a5e63bb111799c06eb1948d1448935b38970e40df67369494753b3ba6e3609ae0e4b192b60ce6d12677c1892a4447c77229b9f91d59c814d64e03bdb5764fd2748c645dcd41543238f3ba6e7e2bc338fa7793c76a2474499231908e99057c064e4043baee328ed84938bb9a8bb9489b49e3b4da296b09b5ae773f49c80d140c43907e9b9f89da3d0117b4393c741d51e246bb508551458dd1e9a136bb0a193c045e5199d99f1d2ecd427e6b8c90b4986b42d274491d23b190ef0b49d1e122774dc96eab5))))
(br 142
(br 90
(k 7 11 0x15f0fe7655a5413d2ac10ab448c0c044b6cf494a9011928923c9c5d877254c39799292a80a3e7604ad2583510637528aa1825583693075111e4a95164dd676399f8552145d1261569abd0951cb065b190919f8598092a4644dcef833e89ba4c3e87d8db2c938556582a9bd2695143c988ccfc60a332715f9fe2ec611d7677648929f5b29b)
(k 8 13 0x96af436536918d906b98d3526cdab996863e0c4a98f6d27288a4ad928a91a32059ec73b888fc3291635cf64d0e22363d31a165ab94ea5c84a5a24a9b036db6d248ab5824b4378a4cb4e34528b192a654e2251406fa1deeb36591c9d7aab25a1c50a1965250a8724cda2158e085a8a5ac709dcd4a9a77259391c9295a2452a5509721d7209a6c9946ca4a85478938bacd527369224d2152a630b99a832e0e4a2052a255226ca6d3a25c3ea6c9fa5a26e6e1977b50c49d1e2152f1baf98c4d826c7680e44f6236bda5c4b9366f286b69222ef221bcbda3697b3d7cc612f5f49d7b3646bb1c7f3b0bb46e864dc5d4ac9))
(br 146
(br 90
(k 8 12 0xb6a62aae042f46db689d2f523690d9aa8954e8a95ece4276a3906da45c47ced4a08985af6632d1374eed21633be045ed524d8a90af9f5929bb1da67e254af9f44dcdc609635b4fa5ed567222e2171f4b89b25ebf631922c66b1f43ba6eda12f17858b1db6333b9692d2020fa7709f9f5928fb4855e76a69dc9dcfe5b7947e4f8306ca6eaa1348c9649b09bb48392325547a3e954e89b2542168f3a94780b0449d1e63c6b04d1dc5a8fb688998b265a05d479270b0ab0ce9344aa57b75)
(k 8 11 0x9d48c5c8773a8772669da6c9dc2daf2d08dd871a4dc11e7d6cd7d3a2be7b15b9d9b36d13b526175707d6c96d163939ed8e49c23ce70babd648588f248a4a55b38396b2410b8fa165a32d232da8593b2b35793cb5822b32713b6d0ab93849a7537832762a6ab93a161267325a8521293a169d24d5c2aec19a8c193ccc42e5a18d0ac764ab454959969694e498cb58315588845c2e47751128c8a2c652d93d6556bd))
(br 150
(k 8 14 0x16d075b69272124d537830cb9adb6d26d2473311e1b517570b893123e98dd49a6d458aba2d0ab90e21d4822553a4282ad2a9d11e55a1424ce62553a4c50a49ab89a93c18d0e47d5e661bc2593b93a4c5c88dd9e6a93a1cda13a4298cd58631ce4f0b63b246592a2ec9cd549ccc5420eb1923224e8f0fa958583e851369dd37016083a8ba4d2da5b4da26a242a91e9504d4785b6b719183013e826c9c8588e77448a903e9ed6d37c9c4d8aa774ad9c448a6c9c208aa95a484ed63ca9f41367d60db63211f2724e3b9748c83ba3e4ec180e0d92b50d74ccc7b288931eaa08b21482ad2e4aa842a54b96b88522d5a2b46b857ab15b9322ebb1bd5c12756dd5166d0be274548954ee4dae2557745044aec38b5e33335588b2caaa9e408f989c4b9329194aa75422844991f4711e751190bea9449194aaed6abd)
(k 5 8 0x28f1924f010554a82aa54da09b25676934e89d9bc9b1d4ab2028ce0cfac9)))))
(br 74
(br 179
(br 150
(br 75
(k 8 12 0x3046e8a11c5aa2177515355a38c15466a39141609bc318ab3890d54b248683654a750e6836e94720cd707118e3655a7daa1528cb54b50c642daf0d6098418d5e22f632aa58e1ad5548d513654b046a886b5d0160984b19d4d9528812a280b2464aa464a6d6a770cb28ab1c2e8e0d964a0383145b1d1e762d70d26a8cb7667110c64d84dd154a47cd706d44d246493f196a90122e0433b8ce046493f6b1758ccfd6ab9)
(br 85
(k 8 14 0x2ecd61ac868f1331ba1c19250a74da475275a9bc06b13a74649b50e2669d2765067eb5378949384ed64438df278586f11149eb64d44386f571b41bd3eb5d590c2a50e2d4de5b17221e4ebb9d86ed642f6324653b3b99e44418999ac9d93b9998d3e2ec9f05dcee4e8589d0e49d3f119af99385885e6e4f5b23a0b5cd96dab93cec23359b5a7733378fc0b537eac5617a3256a6f2d93518c29a3c1566a2da1d7743)
(br 65
(k 8 12 0x51c4e93ca690e9f8a98b83721e8ebb152cb22e6593517ab9c6433e6a889358cd66d73313521576284b64345e96a2d8855dc643b99e4383baec3b96ebf272a8d50eac10fc24e5b86a1c2bf27869dd523051109e7d35c99a4e505111f8a92072224e51edb1960c35375b28e93860d16be57c0bd50d16bf1910e326c1d4501afc9caa305272663068b193183f060c366a8723e9a9dd5211786abf510ee60d5f43b05371b24e6ac872d99f27e49d172ae1ca2dac9f84f0aa7793e0caba8a1dc6ba02404aa4f93dcce635486b6420387add1431b495370620349cdc9e3607edd27e6f1414fcde6445a8fcee372ae283274ff5e24e6f03b2a9df0e7305c9b6d2ab8a927ec1a28cf0dc775a93ec70b)
(k 8 12 0x1cc3489facccc1f4e64d5194042be4e8cb74d73b26acb1194f838da527478c943aec278e614a5696a734790f0b0251b4d95088510ebb6e840a3c4da7d6b5f0dd9d8465279ddcce64ed912bcc786bcec9de6e2e0d9a1b26be9b3b8bb1114661aa910a40552ad2822155a49cd957b7426854d7d0baaa850e5b2661ae1ad3ed50ea1acd74eaf54218c13b5698cdb69276d7ccc52b6592222a515156a1499a74b4935466666c863277271f83b39abdba084c917a9f11e568514f864cec1933b13a3c28a7c730b0509ad3e62d4156927216cf15a9ccee025518221a1e582c91f8a0ab4c928a6d6a6f))))
(br 110
(br 147
(k 8 13 0x16a579ad0b1771cd1e43aec2d4bb4790f5f1774d85d9352ec5de6eee775786315ebb1092bd779b4396c318634e9353c8318fc4f0a52a85d5e13a5798c8d93c5cebe37478bb14a3c9778f176508bb66ca895e84d661b771435f3b8ad2ec888c62ec72af15e9d43a0c5441ac431b9769d4388323c1ca1d5eab06b5693b17339886404570b0b59d9ac2f44e7b47813cab5b063afc6c4056a8d94d2b53b0b4195346c11d31e6c765a45ecc79b28a9adccd73b5784e55e910aab506e218370ad062bd9b1da755624456a7448ad5366f)
(k 7 9 0x5ac645a5415461b0b23a0d6a1c76122869b07d4dc7416b01a2c66373b28a42d19474476a31b5acd447ea222f0da18b59a8a3a76b50cf4e932214b5dd523458cccc2369d508cf4ecf2202889e42f63a5a637433191b1265ec742463b5123a46d3b35388444f2afad31d12ec386f1236916a5298477afc6d3739))
(k 8 12 0x51c4995339153332768dcd44dc745461a2670d267358f8ab09d5597754d0b5acd64f4123612624e3e3e9bc8f9391f4cc84d344cea20e7690b75f939558dcd5aa2d3630d99ca6a4d55f0919ca6b691ac6c9c8aace425e736d54a169ac7c9c855a7421cab4ee0e6a1b24ee0e9a4d46cce4acd26bf27868a8a73492a69ab2cb0a92596733b276425519ad544e81be769d938e226b5112e126b537a7537698eb248d8a1202c1a28a28b549cec2d4183a15aacb459dc9e3a28e22e9d88a4f45324604b1c7e7e51c2c77f525074599a4ec186893a66436d2a926a4cd2786b04548b2af58228e8dcd5270978b9561427bc68ab20d7b334ed15ab19)))
(br 186
(br 110
(br 56
(k 7 12 0x13b454b48ca468ed84b683723a5514a9193ec218c1562b1c95c4b6464fa795125aa2c67168f25a13a276c3c19aa842d951214bd4891d9a9010d24297a91364b092780a868a17647942611432718b6d6023596d0c0ab52a46a214a30a46722766a17791163a1dc417d7649d5b4196c7c2d8a1918753549aa855e28b3316c4b5926d1235799688945d881cd1488ce72e9155818672913657b0d)
(br 77
(k 6 8 0x24424636d90de2e94a610bb309021bd23431435d84ed22b53791d0d92a86f27d0ebe122552aa43559ac4e848b25871023b86143a0d762456b0d)
(k 8 13 0x48b242ed0248a74404f25b410b519dc75022766f2776b48d22b50a52d6364348f9382d4d9408c341444a293f019689ac7c86c9c52848cfd175ac6c20461a0a22516032d1cc2ca8a361851128b019692d12da6a744746a2a281a6901202912ead63240457eb6a2a5a2372d5875ea1176b6b0aac93b8e8a15065b1f0489bd16604bb4391d54437a750147d0c4b742a89122455f4ec364e272b516b510adc9d42a1c0416a69408abac21ae04610b51ca833950a766a55089369b22744d53b33364224da2131f3c9b2418881a5129d0d62872dd89e414b1ba2b66020deab2942bca5999e452b64c215b6914396ccc52b650204e51f3b8d8a9cee3a475092d3398fd0c5593b1910e2acd6524a7ebc4297b43479112771d8f80e51eab2b2af86c9d2263)))
(br 150
(br 96
(k 7 11 0x11624c871d5521ab1f2db0d8ca0c1ad0d4d90d548411571adfd2723a20da55a1264db5c8f52b2464a1a2f50d388aca8b5510f0d54a84217255289dd5485a0c50b2426eaaa4b5daa2bf6d86a5c9fa2e20d1714541a2e1076d9f8e616086ae35f1f9bd36b5)
(k 8 13 0x2b319082b48449e43c93a71a4d040b69868a89aa83caee331105bab80d261c0c66668113e464e2434309065651f3ad5552a1088a15565a89290485c446b9c4f2071276932750af48089f5a9111aa97202ab6b96d524a4984818f8a9054b5daa972d566203272a45ad355ac6542b9086aa4da42c55ad53e1429d8b85da1c4366a85a7c8cc5c4a1496ba1a35e82710d66ba1b111af0113a54899aa61aa11f84e8852dd5c3889d21abb938ad859b453d3b9accc1550280ad4e60d0e66023909f5ad0484d5e86c92224ec808febe29452d7d6d101a7911406aab684345b8d2029baf8fcb6e455226ca09431fa191f514549011851152a5c4450152b24a094580ad616d9))
(br 140
(k 6 10 0x325454ecd45493549d3319ec6844c044a2ec45e6693c046f454eb54a1a8a0b0cef1f435a85ce762a2499933b8b8b5c7e86b59fc7499853692916493522e1766522e91a2ccc48e92a2c9d830d)
(k 8 12 0x46c9ca9f1f0ba54a17252a31d056ae64e28b2728a54a85aa0c685af46c98211e4bc2c66cde4ba6d3a5697ab592d0406d2846093ad793cd5aa2c7690bfce6be534ac923394d6d31b2ca8889da4939afc9e1a26c8f1693591e1d5410b6c16bab4b6a16365521b33922f3f24e54cced2244d9afc364a2873b32c4ecb54dd544ee4e2b4e213b56b0491276b54dda63ac908ed0c5ad161a21a812844ed6ab913a14287af8ad47676c19a92528b0d26a5161b270478e54757e4b398585b676275573547466c979ca6b251333555649c93d1535508c126b0964c34e209da2a6ad513a3055b2524a3247557cab9a93310ec1a2c355323))))
(br 110
(k 8 14 0x1832d24b83aa5d9255d45449245a63a0e24915449d1f9ae94a9aab8d9c8285773b15e491422230b49d4a9a90b2da2b72271b2d5c5a5aa9a8cf5c6a333969e41432d514720e2c912d568e6a2213112868fa1a7144a1488a6a649091a5021553523e0e31f1fcb424e8fce66a968deae6745d9c493c045d9351c46ea1a282852347e733511749d434526a446332d99a748ea664364e47c7114dc2acb271965d93a56a6e725a48e9c4594ad8ea6c5469a273915461b2784951123a9d0c86c9ca093b1909d379651cda426e3a4e64f9d23a8c8cbce4d593c068a910e249d3649d4213715543275798527d7a47c48a03451421f48f88cb54ad9)
(br 100
(k 8 11 0x9d183571823066a0c6c1abdb460d544e58211f6cd043a9b2c19693321249e5b5711e9a893214e223e9d4d9536956c944288509d568633d926d218c9d48c7410949eae99a766a0c184a764a464d91230913a809229b232a7aa69a2a44dc7c495ae49c778f9c455552a1081318ad389cc26db23185dd5c4db64ee4667ec196b54096924a13aaa49db489b07b50aa5b224e47e7ed9236504d92a93b390e22a52750ccb367221c4a950c25230d)
(br 106
(k 8 12 0x1452a4436129289d4944ed164eab20240542286362747d09d84aae4b3721aaa88da171f1526cc35060e31b4f84da678b5ac92cecb6aaf0b6b8612a2b89c435e4a86aab110e242eaf915590b1b30d145364721d5535550cb4a28d72b4969d6be1551ca2d564ec7528a4b69286a844b55a4252dbf886c244fcb5aeab388bb35c4b9424b4ae4b6be7512f3b127868b396aad532313a5557a14d50a750d08096c41924fac1b4849eae9d1070da889f20c4368e4193b5d96c3a89f2ee761e483176418dec75713faa9064fd761cd3f33968226ae611c44fa84a925a5eb04808a1aed015590613f3ad1c5ece30150a768b19)
(k 7 9 0x47c2765b252325a519a288cd165b1d15248c4cecb2d15247a3ead9288ca0c48a5e3ac10304ee42e22979690b0bb9391f23e4f85a841ee5a075a2aa50624f453132d50c8e1ad91224e5564345064a5a541a2a5aab28a4b61aa19389dda49fc742461a24556245434514213b11c885171f6560cb632bd))))))
(br 67
(br 179
(br 110
(k 8 15 0x18148c6414347128a16cca42868b3514557d1da18a38e3430855c82da155a9b94c2459450d1463a18ad15b1d04e992bbafc6d36284ad0a18da766b390b988a161e43186913d36850f24450a355354e9243883554140ab43568eb94d8b985a6a6db493522e9dc648cd0caca770bab851cc29d0c238ae44fa868a2f5b32d15e204c615a4750d362b5224b49ad6d29508318d28ca8b3b12d56c2c56a32122ad8089d42c9ba084d8b75b515439b3789a8d2a2c2c2726455796e0eb656e8bc3282504a09d6ca4b4ada766a50501a2e6d061420c69d063579acde264a12dcec56c2ee613a8eae442834a74da56522ad0b92b53608f5b13b2398d3abbaf8911761552260419c37c0dec20512bb4e89c544672bd2219c9c8dc4073643023d7eb6bb4e8ed5727)
(br 106
(k 8 12 0x277270b65d81d927a99bc276031199aac09b32c5e628f91f2ab17999091844ee6b6926b5f8d90d13b35306a6d041525b13a6d9ad7e4ec91824eed219254d364e15b86aa42f6aa20d5b5261ac1998bd0a15eb04236a15eaa425e769384f2bc55d6d4909f238c70199a768b1902daa5123885ea7451d0b8888949aa5061129b04d41a744d9062db3114141c34e2a92e460502988268d52754ab5920834496d4c50d38aa41525d024e04c6949b51235c9f26ae52e24f0b09d9b592bb0da224b95496c889199dccd564ec3a91b4184b4513b9a8ad91cd7a6e32a1ccc8c945608aa4d8272e427a62a2a0d525b15554b65432d)
(k 8 13 0xb91731905c9b66ac905594349232464aa32a0d824cd2710675096926833699599cd5930d08096c4d89b09e6a10b2740aae5a08142cb57224f6523e3aaa40db35a48b4a4ca141a741833524e85b4c748090154823cdb7940436a7582555272a8c124e6d09a3c835aaaa4ea04f88ed3830e21bc2696ed29993c2d9575742cb592ad1335a42ef1151e6693d144ee8b1d8c9491c4a6aaa1be8a83127428de21622ab0ca3a88c8dd3a5145b54a865abd)))
(br 110
(k 7 13 0x15a9d9416a8af2868a912f62035366480da4922bd2221557246a224501a2a744942ad155ed90ad2489aa84b62f4a16c854cab432022b64a2bca13ac9d2222c45a6a5526c6c95e634ece41c55a284b62b4a1ab9111279da165b24e8c8ad85d5c27d43454283228124d5c50d153a2f5b32d0b49c686031a24469d10aa1045aac38da4922d92548ab64e1769d2840e249b4ab53709)
(br 106
(k 8 11 0x5e9166f4442ab358d93593a8492925999350c64fa5c4ee6a2f68354e6c6c93bbd8d94fd7e364d42ad1f2524b41152508c62931b4ec77c7af75f93b242f5824d42dceed2305352be4bcee8a55d6920345938c10a93068abd0bd5a64a0f65edec2253e27e3e8a9d99c642ecafc6d062b40fd5aa96491b0d954a6d4205dd5d933b3188310d54b244ed926b91b41a84ee2bf1b12e16c8599cad50d1d1662c8cd6cab95fb1ceca28afa6db31b1579d89ba3ccd3f2d)
(k 8 11 0x1454bae4d924a489b2c9064aa5b30d038a2c915592710b1528392c8c5488b559432d609251527509e8510a14275548c12a6f65b24e12792cee5b5726a6bc9ad5e4b3364ab44e85ca768a46c999768dc956147d524e449e8b2314593cb5422662ab9f96aa4b488ec8ea648d17275591d494ae89d5a4a3d75833316920e4b1b11154892a752213a59609332748b8e23eb055649d434528e2ae4aa28abc694524aa2e8cde8f81ca22ab42cb632bd))))
(br 110
(k 8 12 0x38a249391d495229b22e4b66a4b50a24f2d0c796cd4eaa10920699a914968d28509b509d58e13e47c95229d08f13e31863359f67648c0aa8b678eb2750abc888919393e4b542bd24aa891d496124949a95427542759c893936811ab5126a31e1631c63d9c56d8f8193a865aad12d9a9364b6164244ed579ace444aa2639b32de090913b9a8c74dce4b890222f0b50cb6fe11d45d0c9c9094e63a92a6c9dcd6a64ec9c9519b96d96a6c9dc2e2231cbda868598c6cace56c7550d7c1dc6f5789691d5b1dc6f4dcec8887507aada267296af64ea5)
(k 8 12 0x914daacd90976c844cb41373144a7496901305b27d6484bb644891b92a021af2723663af91b18e9b8b89155b263aa5048aae46082752ae998b2d064eab9288f2d22d98e8b24a1d6da9988fabaacaaa865a31c3049e852922ba9f2920fa6d8e2364796d4db1e4e556d32d0afa6d8e136c755c3e4cea620c2be4f63a6c63a3e4e13a251414d9d6d32564ab415b2791a3228f3313311f9dd064eab13bb4835e92a3ccebb1992863d552524b5f18f6d14a15aa5a4a6292c9caa88909d429c64b1996af417b9fa66c18c87d10199a7499909248b6ad9a95d3644eda4a089da6f5d64a332705e8f49d97a9db493726b23aeccc4dc911c53a2455b099284e9524d5b4167114ec945c4e21c455c464a1115e905338ca24da89bd5d332689d0d755933679369226a8ccccd9aaa845089223f5121749496ae494cf99ab65ad5))))))))
(k 0 0 0x0))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 112 238 (0x80800008000000000000000000000000000, 0xc0682002000000000000000000000000) :=
  (br 124
(br 107
(br 130
(br 144
(k 6 8 0x4caeca1b544890a42c2d92d3ca6d5a4fc80d0c48a84a1c7d2d55b242ccbcaaea68c851527530834fd1e164c4aaa5454d5a98db40ff9daad6e86bd)
(k 8 14 0x4fb248ca3a92af4146ab64855b24689933148d44126855e8d116dbd91913a48b4ed6bd98d14a18bb4ec22d8e0f7875dc7d1ad914a1433fa95762769b0a4c953b0b15116e7611f3b4eab46993a52485ced22ab648cf931d59e413126a7c3caee477b13ba4d0c0b78bb48b12aef6584711fcbdd153a2a6ab09591aed22d31650a14ee04b1a484fd1c55cee4b0b5ece442c8d58846a95761e5aa09a42a7c3da4654676b3156bb10a14542d4455a76526ea56a4b6d4681b4d6932ed236983653f4785ac5a22b7992161c4a8b44f36d0b4b4cd624c9dada9f858a34dac469aad9218437b44639255dac460692988b5d1d5b0bb68c8d1b5f2d65da8e91b4c2ac31cb69358e7621c5a6c620f3e9fa3c2d7b2d))
(br 106
(k 8 12 0x14926355648bf9830d157458cccc305360db635da76157513162e6771999cb415fada17692db4509bb6ceca8cce5a424a0ccc51613232be2ae1618511176d1b6cb6ea9523228b199f89b09b64a32832d2a09458caac466fe544ab292546d66bbbc8e664ccb4db4c383ce1ed215155dfe673b05ea55821828d2ad721728526d434596cf42b6a95d85da0e322b68b116b928a9b141a1936b35088563c8caf5112a6ad8bda1c8d561250ba5b09f26a0d520b6a956a6c27b7d3289e995525353d48aad9321)
(br 134
(k 8 11 0x48c4382235b55aed46d1099cf632087a3d1421c9b99b4c145a8aee46106bb2669b69cf54ac10d39c91948d5b9692d0bb968d58b6ab99d9d0e0d996a349f8ab1576799b4d2a1458c8bb2ada73326739032aa429506438d34ab068a98cb67abd25a4e52d5286ccb64a4b49ca5a14a9b356bbaae6767439112f48492dba9d499a7296a967a2a44d89b54d6c4e8a952aad460bd4f9ac27e5b0b1479e837c7d2d568555071f28238cb5529b00cebd69cce7296aad2ac9)
(br 94
(br 158
(k 8 12 0x121050f0f6d90aac54a161633b162addb55f2b652c2d564ec858b92c6db912821039ddb6229f46cb44e5262be6b4f842c845083cd746b3eaa556c91769c85dcb6be222588bb30511afcb51a2ecbaa8624b5db48b11accaab54c8c4967e3053f17655cceba5b6422d36b055daeb333156c3cee5a08360a84ab2869d820e7f6b818ab9994345a7c50933419577b48e8b19172a988b1eed62ab531659f85f51d2396dac59539a9c2d264e49ca1c98a8a48d2912b5590d4c2ab7bc7a73432a62fcfc2557b2d891ddf573355821ef73951c242874ad0ca48ab4accd76d3)
(k 8 12 0x2ac9f8a2a4c485668b242aba993948686d328a9fc649f8a3b4d819c93b1523029d595a739ac8a2c649f8919c891da559a2b4d6256c648b327eab69d4e43251b248ca29febe8594555444d25a610b41a7c34ec6bb157331573b1a64f8b381a56ce2769f276a283eaaaa999aac4ed5b33aec4947faf931555255495549632791b2af842e2c99dada695ac8b4c950b0714e9332b2c73c93355c641e4a944959111565776d9191942c55488d6e76a3db7228d0932ac55947499b6d215949dac49d1d23a28bb28aacaae66d358885d1c55ccc85d6e432d))
(br 142
(k 7 11 0x4ec4ee8a5165a1665dac44fa0d7260c6424d034b56206d51536b160972d325a27f01ba84e556d30abafa6d2a5253b2773f40e4ac91519d956286ab13f8fa8657ca896c556f66f81a6c60adaa8aaa59e5b3b64ab45ee7e2069baf8930936095d390c14dc0da61176b11aa8cee5aa5)
(k 8 13 0x10b5247113b31da25c8d793caa85ca7b519da12651463c9b36d5882dac73b0b5cf6761733d0c19ee56b3512b35f5b54a8d17610b32a1572ab12a27b3ba884fcc81067a95146609493ca9682344b14843888d588b1aa9d49f84959d75389a258a545190b368b1146713ca96dac90b6ac65a55855d7c35aa44ec98c0c4e67769bd9214b4ab12d98866da4b4b6c0ebe9b282366be9089ddb4aca7a90d065b0b648d306cd7d92057429276340da73f0a991842d26c1699032ac6ca3f0b0aaa46a9b694185ced933914728da61a6c13644ef36a33226089ddb5922174769ac6ea51c146d3a3d8c58e8f5b2173bac9470ddaed8bafc8c162b9b6d6c61edb3b9ecb54b25))))))
(br 132
(br 110
(br 144
(k 7 11 0x15541b24a1a7ca10c8a4456e6e095a9c467b7b0ea8f91f9ed0d92ab27a206c7326aa32c54eeaaadb53613640eaac718e6c9559eb2686ad28627c50b3e8a34c10a75aea8b436aae431cd65d8c9558c92daa39559b8c9a1e7c5c98e126cf5693d64e2cbe15650d3ed52ec51d41c6a7ac94388515564c0cadcb427e8a4fc4f8cfb6d6c2fb0753aab2d36a9)
(k 8 14 0x4b4baaaa153a1b1ccb52ab44e95f0e7234f848efe88ce4aacb54abb09dcb4cb5689b25a9da7d7212d69d8c96d6c14ad994d0d3b5d848da6ab276659520b2409d556c90afd6e5a9d83fa8a3a94342a7cab04e73e892b52232ce228b9f5ef8ea591aeeb287091a1ca926c4d953595589f2a44893abaaad92504a0d14a3ac6a1ce4ad86cd1ec72d155bd83651a89a1cec6495b9683de1e776713a2467f25a4da1d4a4b4a1c8d3e4ec348b68755d6576952ea32b8b26e7e26d43aa856ceed217654d563e206a1af69b09319e5da2aa45db4caaa862d2abd6c3657663d0e5234e5b91508529455cc744eeab372ca2ecb98ea6e71139b28bdcee6ea1b08addb44a6a6add7d43a08c91659690eb92ee233d))
(br 106
(k 7 11 0x9daec9893b969312772d5db2425ab94d91b293435db4c0bbb1ab76d57c29363a3b4e5a02cce68d282adaa97786c8c556be32443abeada46bbb6860d550d69cb6ea952063269a968bfc7c545930356846a5b795c896cdc96ae66321)
(br 134
(k 7 11 0x176acc8c968bb438d351b44252d35292d14ad30a569a86ada1e7a50d231a6968d39ea952ac112d0abd7f2265cc55a4b5794f428cea3067aadaa89ce1420ccb988832a6cb9c92d23654d9739aca1c25b853893a4e4c2a323eabab6a1cf54a25ab3891d048fce456e832dac92d9ee54549824b58d3a81b6871f4b67b5516d968969d6729edd52ac9)
(k 8 12 0xc92549889533d83551b564864a6c648d1caa352a48531346ab6d27a3256ba39839b8508c94fa6c32d3626c2953e8d39ecc4f5839fe2eb618bac9ccba949aca1e462af750d14f89f4d97783b1d7c50d625596d968b92c29e87f26f0a956495508dac5a25cd0c60aacc1a8e556c72d139544aaa567a545615c8aad0caad45a2c927a2864b53daaa55820cb60a5455a8c9ba3665ac5a232cb1182a8cf572d35284dd7c235826cd0c524cb4ed2232cd132aac2ab634680bb68a370763afcb42d3759e9851699dcf44e8b4ac551ca943badb52a2bf3d2b2a8b454a23490cf49091a48536b11369e8a335e6517f2de0e7751aab255b1d))))
(br 142
(br 161
(br 144
(k 6 10 0x27e18636559f48095ac10d38d956c92aa6ec0c5aa0a6e90ed907d6e87d829370714495add0ab6e91b9b9f4b9bb869a2caa85c922ddbca7aab2f86edd44a9bb554150ebd)
(k 8 13 0x1ba4aa6d6b751bad92775d17b69a33510bdb39199d831ad65ec642f6beba89169b767b451a6165526aab1948a88c13744b936b558d54316b5689ab2baa8e559228a5cea2d1599795dc16762026ce05451b2aea8b5916616ac9ae8bcb44bda2c166f1b236324c72eed60d6ab157870b51ad57b709327e068f9cc0bb6eb65459e91f176d98292f1625c9babe9f0d349af634ed68b09fb59a6bbb18b52e46eb1c51882a46a247d6ac914a4a9031dc5a97546e8a93589199eb05373f183a485ddb6ea5a9955d52a0595a24aec6dabd5242c4bbaada21271b2eeab4adcda6157530b125522cf13d8182ecf24b0bb2caab48a1d7a052ab67abb6cd7c2ece221da37d6e8d917a950bb6c85888de1ec38319fbed4593490bdbd9b227b910c949ac522dd828b28bdd96eeab19eb28b0ab2930d139a7f071b10530f83a4a6e6f39))
(br 157
(k 8 13 0x16291163392d48da7e49672c918228c65ac56b553073711b19ba3ce59305082a92d90b116383aa8b4d1e0ab58d8aae0cb4dd46cc167e554365a22b6d347968a3cb446d620b3dd563479c8b15565add2d2ae88290117520ac6d2b59f9759c858a634796b25376d136136b18d89509b9fad414b835d67e8dd559255468856a356383969494f42931f5551a5ce3696b4456891558ab61cfe12a971769ca5b872ad36c982d4458982a88b1d9d75a2847e92b51375102c56b55b4855562b5a8e0c5552a16ac9305622acc928c3256a6eac5237505da45925568a2a2c92a23eb456b059f8aad1d752a22d69a5444298355c18aaa6eeab1165aaa9a12f9f28b63a3d9e5b19)
(br 169
(k 8 14 0x2ac9622ec73f17312e7f2127a22c2f54643aae724f4b1cfd1b5f13d20739bb89cddd960cb9cddd6382d445ec9c8ab27b55bddfc498b9558242cb3ea4c9f870b1528cb4b85ea2c1f562cb499730fb5555cfc2d4414faa5499660c09973f37eed564b1316582c68ecbbd8488529f582cb9c82c3b755ce55f81a1f16242bd17ca321c5ed7a16fd587dbdaf6724c606ab2624f50d2d498a4672cbbb849cfd7b18228d7a0b3c5af672317592c6068bb1b4c2d58227a4c581d9b4c379b751c9baab7fceb022ab3d4c7177b65898b4c326a2699264155fcdd24306fa64905a88869ba5ae04a56993d5dc9ee2cb0a7b0d4c6f6cb9c8a52ac930bdaad931f16aaf95f0de4fbd8952c52124258e05a6cb9f8aa972d318bb4a3e9ca62c913da2a422c2b39f48f9cb76069b)
(br 177
(k 8 12 0x58919989298d823e81e6c81d7d929b1034d85ecc6f619ebdc5b4e7212e82dad1b1792d749a8991544bc8ada4b46da8d2d61468757d77190875d905172b1b5b4c293511465adb59216b496094916b3169a6e5b472f6414b4a92aa8a4aaa7b2d25aa6f0614558e96b252459d7e0b6b968555794f87759c141a3054f8235982ce92aac16da8d306aca0a9b8dcdcb5ae69b89f1467b13e0976b63a2caaaeebe2c45a946639ec5ed8e8b04492d4948aee3224c18f294be7b5edec5c87b1ad6214abd1311ae0ab50d13d85a9f4d6b149dacbb69824d62b5262b9172c705acb6d62d5033072d4f8b5694255035ae2d26c90934a89358b05373f)
(br 141
(k 8 13 0x14996d7c242dd9482c7376d1b362ce63055143d7e5a8d018dbb7b3042d263c198396b26be9b2aa5564216a16a7dc5b75499c9052cc12a9bb5858a1c9bc189bbf85aa4c8dc5d565a0bd32f1739155acd164ad30b52aab169849b4e0620b6d03e80bcbe3b9f4e6b10aaac4bea549b4f164c41275569b0424c3eb2d62dd26212a5ee438baa9550b5aaabf8b81a92c94dcfc16673828b4aab7725a6c859b4449b2f3ebb9cc5660a182b339d7d1a555730c6598b59963234db9ac5265cc5bd7358a4f3e731210be33ac52777698516b282d24485a72d2b2bc890b2c23296ab8305568e6f28e27eab830dd90a0a6365ded3737)
(k 7 12 0x968a38c86984fb24d76b2d60568ccde97bdb2c09d8c9a67bbd95f464d3b5e7ce64c46991fba95f34d9bcfe0c262d35c97a304d3232295a7c765ded0e34c9c95559e5ae3e6c4e5ba60992306871eda77b4dd1c6993657d750c913ecb09135aae324c457e8b3d69dac6999616a3bb4c3253f5f4de0f173f))))))
(br 92
(br 162
(br 158
(k 7 11 0x9ba468d1828895fb8cb45098b16b8ca5b3b2a887ae85b48396b2c54ca343b4e8ebd03fc489bc052e222b8cb68e5a42ee67192ca4fcb50e2857d0b346899a6d433748c2a4c1a388580c644da8e234d35dcb4ba56d2316ba8a172d16b25e020d3d096756f337da3c6642d5096b8a8e28e5db4c2eda7672ca861529f1237112122d1d42dd)
(k 8 12 0xa14c4a3da434e674117d2f66719034e8f1999a542c652dd10e2f5464ec972d71b1aa5adc4888d13554b634f858dac1a66ea1e36a55d84f9aa5ec641851159db46eac44f97aa31a62a469a8d7a0ea2a5129b15234d36bb09b54a7daa87a3cb4a089d406fa58d0b13e5e537a39f4b39696351c27ec60853ec6459c968f2d5e96310b2d0d14f97648ac5bb592faa385ad8e9f9681071934e5b475e95d5042d69b9b8aee5c8cdf6fe9f2d68883b91aecb2afa5ac978cc04919a62f8b0a33231664bb4ce62ec5db4d0e504284ba46cdcb5ab72d4dd1daa40cad95740d2db8a7c576ae96aec4f8be0a996a7d0e4b42c5a6a14dd1dbb21))
(br 172
(k 8 15 0x4fd3b5d19228563324b195251cc969e954a34c69a16ca27ab6c7c58931858d132cd3a8cb1a88b112465c2c27aae344fe27a98e4c306712be9d4658d474a10a4cd96870a8d5d0e1978d9ee9582a50a8982a54b843b05576556cb41a6b14e92125b6542815357439632d52b74b489da76ba5a55d8d95f27643d8c60493690fe678cb0fa8fc2c25e173bcfd5c88856a349710bb1a7562c7176688d15e90b16269a74a952a8e5a4dc18e172d28ebd0b1699373e90b8fb764325)
(k 8 12 0xab439438cc842ad6a5e9539bc94428a8ab4998a5192b5b1a8cb2885d1d4a2a2cb594a8885924daa5569572e2a3ccdaa87b394717da8885b2a4aad2e22ecc7a6d2342e8ed5165b88cf1924f95e8eb590cb4a8aca2c4312a2855282436596d1d7a54499cb451e3296c85ab3d0979f815b794ba9450b265a23218e51d6edaa8965217232d588dd12a30f5b12f470da5aa344aaa6da193b11922953f630ab1bd465e54152ab6160b508ec4a6847e1d8e332db3860d75511822ad23a8ccc166d5a895130f8b15d2b70f67ad8648bbc5e342955a64a5cbf992abab8b58da51e7d57a3cb67b3b)))
(br 152
(br 82
(br 130
(k 8 12 0x1632a458e5a4ed5357e730b0891c55f9ca5a2a6794b616cb0a4cce8a968911849d0c2b50a4a253a20c894893672d31a61a6bd9f8914fea254451b4d3fa28b50a88feb585a7c28e1642ab65ad10406ea9d4f4ada88bd17b6d2164d96d9dd467e1f4a8a7a712d4c6a7a614accfcd386a44c696a434c6ab64a1c4b13e9e42eb25328c6a45123ea767255cabcf4ab84f646cb246ab27ea3c2fa231079b68b154851f176d8593d28da79d0af8fd764ed4655d6d9e9fcb1963564b5d5da6858b1c2ebe55d6b08556d8d39a892e5ac9)
(k 8 14 0x21a0892767325a9b244e64a57e5abd23634caba8e8fb26724e61a19dab95757c963bb243fa06bd968c90ab57da6a0c3408969b5576156b1d2469b2d6d6490b28e55976d35ecb6ce87036489ae93ac99c8b1d1d3b2773f276bdc0eea58d4116357da7390c99cd661a4ed5f192b1b4c2d40be37f1e8f9b0ad64a5ec70b1968580e787b6b2677590cb2b2a3d466607b41aec41c2ec632cd3db6776796a8c42d922073964442d96b6dd56a15f25e16d909dba83cab49d9c844e751b1475996b264ab10abb2c3687f4ecaec2cf36d6488899739079136a965cb61a32464aec876a8afa67394b4da97b9995f42cd3d1a0c968c910ed3a3865593434b42a4793ec8e736d0799c87996977049b24e25f050a4672876981e6aa969927d1327154b2d7b3d))
(br 77
(k 8 12 0x5b4acc949e8a9998a88cbbad364234e5a267752925261b391a72d4ec145b4bace454d37b6c864a277390cb3cc8490b5e6508f9e6436d8295f4dc92d049dac64944f98e1ac1463892409d4f228e830a3bac953b6d96ab43796254d3790a1a1bcb159c05a892c6e251f17219689115365b4c96db4afaec526721a75347e42224b196dc60ab51564cd5213396b4c99b2576203332672d9e8a2aecb68b1a0277baaa2b513728549a293b47c276fa86d26a33328a04edaea349998b5963d592c775acb60a2ecb50aaabab5808c7ad6caa12a654e4b1f2362d73799cb642d5)
(k 8 13 0x1a74d90ad459d59688acc94b564c349f90d1373fab49dcfea22eca6a1ab5a293f24b21175998bb2ae729d092c86da272999fe9a57c774cca4ce61ab564c1450519a2939ac8a0a33455189c8515a7552d56375236162d39cd645de6e192a3c2c58b4eab2192864dd485232428bba84486ee85c8a0c1a747a2db469a46485458c843b4d3213fa2c642868a42b4c96cb9e9490c692f2b3f0ba96543b1858ed669d266745286928e22ac15689c8e2cbe0b12ad12d3439552ab6d0ada9e36ef211765243789eb26ee71a18c75482aeee2858ec9858559c42c64a24777a4a24166165da0da73982af434e82aaa36283014fe7a4345d93d5ed142ecd24f50d42d44b68bda2aa33f828a6a7aab14234cfa56925a6ad44195abb0d3aa834e4543a3af642d5)))
(br 157
(br 77
(br 106
(k 6 10 0x4b4c12ec8c897192ab96899c642cedb2dbaa540aaad37b27d92ab998bb33e5b6d299b245db065b3d156a385b5d896cdc2453e61cb6bb24a4666696aad9305)
(br 110
(k 8 11 0x1392b41dd3ea9046cdf454e4ee910a99c92d24a4b48e9caa4969394e892e550554926d2273af4666627e8dc94559535d0b10b6bbc1a673948b242d6f62a52dbc96da491b27e8dc2c96a7e8ddb49c891162809168b7b1564163630e8dc2c2c70f6d96d9c8e4144aa0aab2d419d6a11baace522b13e8399058dc2c1ee8a9cded42cb12d238a54ba6e4ccb68a14deb72d9e827c8f872b41923d93e47c38c94b9799baa60ac7)
(k 8 12 0xc38e70b12a55995556d7519eab44e4c191ebcab65a4def6122b18cc94c1ada0fab6ac632171c1c2cbcd442b78785861f076ba8cf4bc85ad04821f4e36d56860d4196c2c306aa66583b4dec1c65a2c5014e89fa7296d050154db4506725065a4e45193d63cb6da1823067355bda941bd46155badb44b53f8358ad64a5b4202a9b484056b6daec9425c32922aba893d8cccc61ed203ec070f69aec6c4b949c3a663077b072587170b92ce415dbca85519e808f69adac551b6cb60ac9)))
(br 133
(k 8 11 0x17f03cb24648aae1eeaacd042c5925ec164b3902c6eaacd564a344a49955fe4ac90de2d5264bb2cc38de478b99bd2658d2ec782c6c6df0e59e3615a734b939325730753270e6f23c568ad3267a97638ad32456f4e25b365b0ad6894130f99649bc64a5d4620b5759c9c843b055a1a305255925b1a214d7f64a8d5615959e0a656c6344cb2f32551e1c6c94631c63946d1332b6b25623456a6f0ad282591f4a164a5d3f2d)
(k 8 14 0x1e458a027daab7455458eceaac15bb4512399cf45e8bd2392a246aace63e2d50540455b2431cf61e5969f3e8b111b64d5430a372347c945064a2d6ba4f5b24fc51d7982c6e8a1a2b51b2bb00fa31bcac5b2ad1763793d63962c9968d540496cf43256232428e8282cfe3e2cc3251e4f0976c992a363c9423705a0a7a9c8ab1633da7c23aee5add54db4344c12cc5b6b226ec19e9fcca8d932ab6831b1ca3aaac7064dd6dac8d934ec19ea355a123998712165b3d6a93d404aaa5a2b52d9eb242cd5a07109aaaa171a8da28ad96b460b5105a8bb6c8bd246bba2c16362aa6154c375475e95d306dd64c167343)))
(br 130
(k 7 10 0x14254b1c9988097c99a6d52cb1428089f589012cc26ea9809f4a163841ccd2d09559895112dda189eddc8d2374350c8d76d9057d638dd266e21b51196d3998b52be23685a8a7e5ad12166989113948e7cbe4dc34d773321669855a44be122d342c9739bb869ccc68cb42369fa195337b1899d049c848b4e664d0a3c6e72968d399e7d0ebd)
(br 158
(k 7 9 0x12d155918bb9688d2b65e6172d92b0426cab6092d5db543055607daaa5b1107d4385f21d0621d2ac1698c70c12eddc0e25969855e7d828750af427f01639615e84b1b37115299c0469896b64e64da54875d832b64246aa50b2d62dd)
(k 8 12 0x5554911a555a6919475c65b25155bfaa61262459755928cb1a6bb96b741a6a19436c8cb54ce5ba234305a6bd9295f50411ad3aadc485d265a9508d68832d6b53a09630872caf5a63646595fadb465aa3010ebfe2ebf476e8202bb8d846ebf3958b76522a46eaa2097a9ad70d69d5443895c58a31828765865c36a341998d1176304e6176c14da54688bb6eac42165dd8eae20cbb0c186d466611128da6bd08dd7d7f6eaee8e8796d9c4a8d3aa9231a72d2b643b461a67c1828d969564b460a36475f42c59a8e28e875e875274952c582d39284882aa85b2bb0d348834d23394b57a4b57687050b65762a45564a9165ac5bb59)))))))))
(k 0 0 0x0))

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState 112 238 (0x20800008000000000000000000000000000, 0x800c0682002000000000000000000000000) :=
  (br 123
(br 133
(br 100
(br 101
(k 7 9 0x2549125c4b94ec1242b88c3a5ed2af09aa735590817a7d50c8499a7f19b0a0419eaf0d6a32389cc44b54ba7413255204de1f4c523a8c92b969bd5e69c4fe435f2a69595c958969235f232999f91d9d9bd2eb9)
(k 8 12 0x161162478c12f6a72113ad10fa4184e9aa4f27cd6af1420fabd0fb2d8ca3a0c77727d1e243732be4e6e627f214b9cc90a06a62449dc743a94b07ebb96e764b6bf11153267732d9774186096ebf216aa9ca5ae62bd02143216e91d26a9ca7f191064e6e62731940df53a11c8edcc4f94b6eae68f1578c8539f64281b08a4a249e83ea56927b2868887d90b45aa1028f1215084ca051e570a11f4ee2651e9f5caec6e8bd376323763a16d20e42dd12d919233592e1712f67f216edbd1e17b191264fedf110af24632814e84ba6b151ba0e69762c744b8dd1bac4954973985eb750321a989d862af33b9ca932d095a49031d143968a8cb44b6a2dd409435449e94996a649697da1af52f2112227e2ca13f9fb0d7e872d2a82f6669cd951d0d1d96872d40896d7ca898cb3942990aebd4bc6572a3))
(br 106
(k 6 10 0x1351432d15e6bc8d15024da226d72b515e4986f33d36a196868850ae516af28a9e858a574916345ab95f22e86bb91c8468868ac4bd508a997745918548779283bc9449ea74ba4a9c5db456b11)
(br 88
(k 8 13 0xdd2932518a5c850b442f542b992925055e477117136d664a2de8b1fca34bae65b3929a0d71594d6dac5b7a3c678aca244d5429962d14ac92eb99695512b51b14284a1abd8a35d2634455d1ec551d4c285762b349568af28417b7950a2d8b4525a4bae6462f45085365b8906996d668a73143c385ea8c93a99251768e9574b6e37918a4b59f59a2a04678cf19ea9da4d233c9aaa6b0af4b992f6918267d64f248c515439192f9919e4744a3c6b94228cd729ad19682faa6c8e86a35eae5bb21136498d7316aa2b2d113f62ac28f1ae2d4970aa4ed2ea31595554230e7352d2e8b62d165a2de31462d3555a9ce446892d8d7a142775d88f05350a7c2a92ea362d164711)
(br 94
(br 140
(k 8 13 0x6ba8454b746ea441f54288939b284bd3c4bd0e6b814742852627ca125dae2a5ba16516b35a5a46bb28ede8f1224fcc58882d7033550981336fa35c9712266a86c29d1962052325b112236b08b24d1e3750365242375021ba81b2921244dd11697628a5c44b52ca974ecd53229c6ea3c21c9f6eaec88a6a5e4d740b2d824b499dac9195f408889940fa93b5a462dc696b0ef232cdf4275264844b539c0d2c3ed85036512366ede50dae14b5db5cfa1d4ad13445b151e3376f1f4aeac2b3b5cca2464bec435cca62d753b3550d144865a2bca740847a7e4616540df42fab2d15bb235181437d9fa5d96b9)
(k 7 12 0x102a1147230a2aee4ac10c4a25ba1799acb4c698db8a6b23028e6b39aa85da5b35312dda28ddb0a04225ba2965a127531465ddbe468f508a314665a5c4f94723047c8d3e5c41c97d8a8ea8151b75732112508127596a1aa8a118a8f00f52ec54cd165a5245554950d14bb28a28c9728aa19cb164711))
(k 7 12 0x6e84ecd64ad11a225ab2a94478aaac32d0ad3cb75033550c8411e2aac5a2cb542292b7a7455597455ac446e83bdbd1e29ea5cd5390fa888813351150df45dd853a2b49f1764f18a6586095a8d09cabd8a1955a815096727c569dd333529660c7462c468b19)))))
(br 145
(br 106
(k 7 9 0xd79dc945f8b4cd42d696a992cc43e99e49d5e4edae4ed5f14545953a5c9d7f1117e14335b441624b45afed72103f92854c9662126d709d27ebe52545938d754b46221559a89ee2535a19c4a495a50c7d68a3642bb)
(br 100
(k 7 11 0x5f93137498c469753121a9898c45192235115f219b87713d8cae450c62cd5871027b90d4eb6262c54dc4faa3119d82a353628c55ccc49b937a882bce7532cb3762c8656a30c58ea32142710c5aba3d3e296871194851e465a24657277056d0ec590caede08d6e9dc316432b1063b9216eb3c628e62857219f6d5348ca42dd28628ae4ee2422d4d45c642dd35a7e6ebb)
(br 103
(k 8 11 0xc5abebfd153ea9d2c4468b3b2a65949f3589ba7e76344a99591515087753b7862d95539bc8656a30a14dc5266e8d9085e933651454d4ee8d8c92d285196e9192569cdbc1ce4227e2229711099b6cd6334524227e233768aec0e7199a9354444c85750c866e4448e8a19ac64c3848c66de8f111419115aa76962de0b1b2ab2ad9bc86564451914b8c91f6f1421f48cd0e6a589111a2509875bd5f19a5d1415a710acd954956a36420a12bef7358c93188cdd76b3)
(k 7 10 0x2624f9aed113b4584ece68b31afc9694254dae35eda5497b22c2f37b9bced8aa315f4b9165144757e5ee9b313dacc17f459393754839afc1cdae772cd1abb05da3d8211edd146c51bac118ab990937116b927226702810bde468a2ce96911ae13e8f35d7659b063211ebb116318f6297530fa8b49afc2668a4786b4e8a15db14336925271a0f67d9b91e54c4fcdca4b1b454eace22bd))))
(br 136
(br 103
(k 8 13 0x9baec5966e4eb2c5769652d314e9654c66eb32960bb3ea653713707b3ed2d66595769d68a0c27d6566c7b127cd85ed75035f165a594b1677b93857d74c199dae8a17662d9420e66266afe6d77a59ed3a49c3da06cb23c2ec65afa762ec3f95e651f95bc8d14d5968589824057677276149b5b34c14da7c4f8a92b92d98ace6ea128a5d88ca04d5ae84ca33454de5a09acecca5dd3b4dcf6a327625aafd14a9a5a4c2967b988aec649d24ed53eaeda22766526e4e9ed8a4cd6b2bf4b048a7cd73714b2973148a3c989760713ed741c4fa5dd4b48cc4f69d5991d0b38ecdc4c9224dcd22a49304f50932af3da0462a3252d77348b0a6b372ba98d2cf652c998ea7596b5011d97732965354b6597b5dedf314e8a8cec98aec13aafbdb2e6ec9)
(br 157
(k 8 14 0x5244b6c21524f5164a62a045fa74629350fac596cdc344bb4093a113454c6aa4742be7345d1457e8a9b26254eaa5b4276c2a2c944c6f31dafa4d7e14218a734b93fc48a75b4b990318762a8d2e651a234a06d231462a06b345968beb14aa98a1dc8b9a95f81cb430f6d2af7bc6957bccc49898a4b89acb5429f9bac4688588935ecb54235c549a22a54e871a29f087131af93154a7d4e9b0a71438da5853d2e6a2845396c6894e29cb779afa4d6a17bbb850e34a5af779afa6cbb9254b51a14bd3e1c40d53a595514bbc9a6d252e93779a835ed235e93251368185a92325a5826c9f3f5d87f2c445a85af79afa4d7ed504bda58a4fe621cc629769f9b835cd44e4a697d9cde58b1d0b4d5d3354865d4d8b314e8afa7ea73449889acb5a287131af92d68a7c5b65a1a233548bf25a5fa8452e66d19aa4daac9)
(k 7 11 0x1454dc07334d1468cde5aa1132a4a6e2ed024ead42863219a659b93abd0979aa620963daee6ec90bd4dd4224c68aec9b1ae79136a95a83eaec2fa7b5da9d92d51462f4f6a585eacc599ec8b9b8a3648cb06aaa6620a7afb5450af64f4b15f4589124f4da584c6bf4b6a8af89094bc6d564ea15eafc2e62a96b2724e6366b31a5849d6913125d7d7e7365b252753)))
(br 142
(k 8 14 0x57e6abf0afb7642bd27a2a3396e95f0be2d281a8d2cbf29a0e751afb2e62c90b31f66e0b35cd2c59cde321525ccc5aa24c5454ebb0715d95124d4f310535db15921ba1173790af419553d2e625193137526c9a9a7c3165a09b5cde40389135fbcac526bf6a88d972dd2ae172b151b1460922544892e6f212a932e6cf492f629cb494652d97951a7b49cea625a5da7d7215352ca9d7ce2931261829131843a8c8daa69338a9c5a891318a88e7534dc49c6ce2cb9a81f4954394625526a7126cb5494b1cd3721c46d0e4faec5a6a65366ea362cc5933b06b8c89bc656a2ce24c4eabcfb4946452d534e93b9b854a4e3731648b39355a89acdd531959890ad465a9625b5f9bc644e89d15f98d4c35ae698cdd46c9628b126e47a8c4ac4dc6e5a1968d3159321176a2a9628b5f9bc65bacf)
(k 7 12 0x2fc68b244ed7e2d29364cc431b3ba58526be9dd2cbf98c9429a5eafe361a24c8d1285935f4f84da842ee5ad167c8413e95d649888d56d259e04da7cfaa115f939279b81276d98d7c508bb2355acf16749a633ba5d2409b378932ad255a9ba656a52c52858964a14d8526ef4b2635f49ced7f01)))))
(k 0 0 0x0))

set_option maxHeartbeats 0 in
theorem closed5 : ClosedState 112 238 (0x800048000000000000000000000000000, 0xa00c0682002000000000000000000000000) :=
  (br 133
(br 112
(br 144
(k 8 12 0x162d12bca1b5c116c5aa829d26c112624d7ad7082a9a6d2b55ed147853a1452582930b6dce9a27a93608d16496f0971eede8b62abce7531238c9120de4fabc9b0a9925e1a3cb65245395356dcce69360820632bd08b91855517234088c934acae75539abd8b4524a2333d1261759edf647493e95a54c5893512083496fb3317a073c9cfc1ccfb3349a9c9f89ed4c53cfd2629f195eab5820e6592f592ab23a9f94da1855dcc973e81e6b34d29a25e3b490a535cc9558adac9333ed950a06f48d177325c1b5a25cc8162d3420c9f609a2ad037dbe571d5792332491a2c64a8d7ab9)
(br 146
(k 8 14 0xa12c2811268f1459191952666ab0af27d065445149caa247d5e4627e6661266b155ae45082864614281acabe8a15995dcc14359959475668a286c33312b50c8d56cd04cc4d37a049f578428565032b2567357d8c4ee8a2b573334d89b13ea72ce27ce74513e8f4988124c0c640d5cbecec3cd1e669b1478ca724ec93acab455d334291d57ae556c13026055e13f599d88d28499a471914215545c8caa9cd5f590e699d850226c4e495e0cf228ebd31a8d72c5093a5a8e9d851e92b54d8bd17aa8a044ed33c7a4c589825cd654e51c9354450d644d8935a8c0df4a15c81a5af235ed2556d5)
(br 142
(k 8 13 0x9313b4985f91b5c63c4dd1c7d4eed246b049db2414ed55ac49a3d8264a542f460852ea6b55ed25ae304c9538b1b04a49695eb5c326c61654ba9a9d122a6c915335526c14acf43067291c646169208bb9d064e32455e8e8f32e47abe7217b4515f51073b997b4107ea399f10b5147ad7499586f2d2c78d5216fa102a3993610de64a8f49e198c9c94114739b09e676b914e2bce69189da7c39a9cafa99451394089fa3d4d23458734d8aea8e9d079a3ae546c5)
(k 7 13 0x5554915360cf460ce458672a2827cab57899a9d26c10835594ec99ec9c5795da08ab1dc578aaabd8a8b2937ba28a102853b61648a3d958aa30af628af6097d5cda45c923c782e547639fd5ca38af314c1ae8c1a4d1672574314bdb2810ad1b2b244a94ec50a353af6fa9d147aeaca2b2cd3244d831ddd4ec1be866ab495c5aac5e842a8da2b90b3d0460a4ee65dd67b28bba7ec1a4d166719))))
(br 140
(br 85
(br 107
(k 7 9 0x17b4b297830ab8bd49d2c5c8cb49d1e5a145c7d1c9f0bda490651d728b9cdcc5c9a31219edec5e8bd5cd7c4d6f75731850abc50952bd0de6e8bdaf8ddab95f04da2e5c54e4696b94fc8c5c9061a32baf4b931847ae427b385cdcc5ed9c4c9736d15e5cd653f33)
(k 8 13 0x5099610edd5e881047d1e66bd27e9ca66c9a783e9ba48e7a4fd96990a39f8af27e51d3fd89ce5a918c59f4a113da795e8f99b26b2b917b096d65369fa5855e5b59088dbe6b4f9f8a5a8f2d14739ce6e6434cb53c4897a4468a1accb09b3ee3c88c36db472fab0911111bad869e1679fa868b3515759d8288829cb33f27d425ec9f18baba233fba97b27cabcfcae0a7df54f3f172632ceb995e55c3caab674da7f1f599985eae4a2916a191b3432d8b1ba65e4d464b4cb19673b997b1369f27296843cb5ba25ac95cdcc59dba93a58871978b12dc58876588751e4c659576cd4f41e0e7e1353e88314911a451f7b1cc27d828717b608bdb174733b5747ae6471d))
(k 8 14 0xa58d141a7499c34136c10cb9988191946a16284f8a14089f4ccd44f88327d430556d1412d9ad0c4458a2b29956ccd36cd051b16471d18a29cc5a28bb28c579235d89123d46c5093a5d844959627e32f16b1a8c28dbb234c853a4ccb60d163a668a3a5c2866a9f32c22e862c71b13250d1646bb1521f54216d4b5bd1e474914e827d1ec10e26e89d4ba644e8d1a965392996a1a2a4dae35ca294596dac18cafa7d1c1347e57c8ccb1232be8e9420c6854bd1d8a2040c54391ebe16dab4bd1ca2c8dbaa35caf449af633cee2670d54420e677d318506869caec9f8ae5bc9ca434331a8c9992e0ea31821c352d4cc857657c08a409be7e1bcee7505f2b8de2866f3b8629dd3e991965f50da198d47595c99a2736324c58d3e2736331a8c2e50621aa749d2ca792629e54716b951860cf6c73f18a11ea35cc8e3ac9))
(br 136
(br 100
(k 8 13 0x48c9c2da919385cce6499f63a5b4156399279d3ec752b4903565b3b1535292327aa855cb44fc9f5592727b0a846693f8e841899d769629491afa4c2bf3fc1a6657ea6ab93c349d94e51896cecbda420fc99d75272757b44579351615bcd741187a789d9dabd46c5052cb6762ac9fa730d0c615fa4c352628216d853555a4455a5a61cab2a683c4933aeabe4e2a61573bb49f42ac9d3ea54579535853ac527e2cf3f93c363acb)
(br 145
(k 7 11 0x1ab270bb93a3a28423423e8a97adabcada3aa358857d14a367b1411e6ad2582525255e850a3c5251a50ac4a2945a4b5576284024aa4b14a98d7616226924a2a857b490b1a298f0a4dee8b5f51cc651442962bd4fc9556d7)
(k 8 12 0x44d16772515633d0627ea9d241539355b2c52b45272724e495334d81f57b49434589225090d285522932749512d524ed14989f1256089ca7e92a1d1e86c7460e7e21d5fa9933132cd4fc9d574b0a93443bacecb6784eb4451b15625149d8c5a2df49d1332bc41c9d3a86b3c4894a28a936baf5420a55ea8454e3b0d2aa07691b3854d25554a9254cca9a7f1d8689b2949d90d5555e0935e84e4f530bcd4e4f3f50b2c14373458548de1dd9c4a9435365822d5349a66a15eb5d574121a2f49fa76cb558b535c5ab45aa3151d23b3f09298b452af473b519270ab9da8f062c4ab1965d8cb55cec3f8a1196aba2c9c28a5aaae4e831a265a3a16755b2cd15294559caa8cbb3d1c6a865a55573b6ba4ee62eeaf1a25855e28ac54dcec2858a6589fb2d56cd17f558ee24cbf925436ae5eaad3e1977321aabb3b5e672d)))
(br 144
(br 147
(br 145
(k 7 11 0x18d478c9aaaaca28b90a12aa5dec6e6d1d16921578b3762af176515668d77499ed7cb98c92bd26374c91baa1558af33c1af7357a4c1f506304d3b5c64d56e6aba4d4c52823d7b452e53e19ea15794552430b3d5cdf42f4c13e8b9e9c3250777d885ea6addc3d4cb9afaa88a2e7d4262cbedfc4f7161ce8b9fd887d35c39e044f54279c3a7c11ea15e8d55ca2d575b)
(br 153
(k 7 10 0x53c50d949305ca93674d9bc32d9e29c33d5ecb64a0c64a824360a4345ea1d977329214b67a9ae654c5e96ab12ce59489a986ea45021bb59b9b26aa304a9a9edd29b0d0dd5e9965885eb743395ecb64d560a0bd5c8a1aadf4bed9c2071e63d49b3d4e82ab)
(k 8 12 0x3761acf19e57d0d2e592bb28257d412be5f68269a495e5055b57d2b0b2c35933f50aac57e7e1bed69315f0cb86c16720bb50ac42ad9705a28acb740a155b7575b3df45886ea8495acecb55d1682183450acd05726585668b050ddb3d0582ab0be9435f9c8acae682c9418295935f086b0465ac232e1aa182d1419725a2d0527730a133cbd6e8cf2f60a0cf648c9b99cc32e2871e5070f5967a0c21ee61cc399f6bea76589ca92bd1a2aaad457d4e20d96c905396f0e62cb2a9c41b2ebe2dad12aa86d145f50db0aab39b9c152643486ce45cc912724e6e624502cb64d546485cc753526ac93e949197550cba2dceb2dd0c9b297a24c9918359a28dd2b22b6aa2f4ddb0a866a10d50d8432cbd50d5673051ba284ce2dab92923041cf26a165b76b22aaa149d055753)))
(br 142
(br 92
(k 8 12 0x12b09bb3a9e4bcfc63e8219656557412f20ab6ae66932da38cb37432d32c92ae5610eb3cad07730c99586f12dc5829b6796e2f073f4b95f17add4b4968bdd08d393a3a8c2aea4b5c55d496b8869659759559590af3eb2c9fabea0aad920feab08f55993491565193f3eaf5bb531563e8bcd1d1e0a3a3cbb24aa2ab6b8d50d7a497a5252f5f055e8e921af49af82ac8b5e9f6cb479e8536ae23e8ebb0c90a6c5a3a8c0b99beae0d37b2f6c9dce8ed731aae5723)
(k 8 13 0x272cb26aac9ca7f0513d524894993d04fd2757049cfcfacb2cd649e8cb127579fa244aee6a995349d2556dd0a9a4e7a62810e8fa4aadbb230bd12695c8c156bb91cb412b91aad76956b85905590e93608a32f248e92875ea3c23d23498935e8930afa5693235db5dba48c9b28e4ba8d8ab111e9e95f12e5f12657df61a54ca7d9c54cfb3d27e2f98b0aba3ecce651d5f0d6593d1568f3270d1624fc8f55d9c0e647558a7aad1e86a945389f5d94f2569a9539f9cd567d6e8af15f53246bb0bdb7ab257a8d8ac9))
(br 107
(k 8 11 0x41a36bb3445693986b042ed722ae296bebb91856cb4c18289907550a6d6ad51763752613edd32d723229750c40b2c91aec25e9e54ca49bb4308fa4c8e8a9350af441449a9413a9852d665622c55e472b5d81a66691926910dd15d268b5e823e66bd28e4adaa41967256abd656d99cb427d4f159409cee653431a8586d66a656667412a64f8631653eaf496b569215342db418ef6a9dde7a0c998eb34728e438bd949c9d64df5795c8d72ab20a23dba12323edb056884fc8c2a889a2b26975e896a66c50936eb053650c319277306e98ee65645cd7c498c773a488728b4795893a1c8d762564986310ea3cae46bb0696e8bc893a499d5a508691344b922dd44af4aca824ad4796aa62db2d99959143452da2db5b4f95751e572d91ae556b1)
(br 162
(k 8 11 0x4152312e09c9132345a5cb562ac496886d4e82196b7dcca3a389acb420d9f05a18cf162c591a8408996b759e02b512dd91b3c4ace62bca7a4c2bd5673a9b2d421794e61b052732360a9446d96196ab398bd2ad59a993f2b2a3cac4adaa2ac6a8cb55cac2af6f4739dcc25e9a5357d12e1bd365ddadab4396825b4d45946b1063a193e21c7d5599925aa191d46bd6e9411425792d51ac45784b50ebbb754611e8755af4419424b4b55d92b5245decb3d55b5646b9)
(k 8 12 0x34d245d82c935472d123969431429f6e9361bb4725d46c514e419424b4a1aee46d5046d1f653768209fdb4e6a51791376796885264a586d05962b54d05e693230479b69223e4b3334826ece309b5072d6aaac0b23f9cd32578259d44784739a642673a436e2635d843502b8abc8699557e8e25add43502750c5968a3e148186a65462cf2d1324b8fe4b48e25add508b6cb4fa25a3a87f509561a7307db6949969412a74786abd56c9286285492e668a4e662c54d02fb1551286e255b26aa0bd436e7532e667d0e8254ca0dcc31a8e67d0c14d34b461a142aba9cce0a139bbc349c82d9edc4bd27b5f17a2c4c9ac8b115651af69add156b785671f1b20ee651d59a9855d46c9146bda1d05734f)))))
(br 104
(k 8 12 0x35d276acb412b4b6b2b949d9339096a9eb964d049d8b15264e49cb1a081dd72b16e84e49ad4cd557827e86bb0c2ce4a1d065aa35ccec246922a78da0c9d931510286922050ce450d6682815786d48c5a4e6236d791aec578a16ba4c23d72a35882aebb6bc8c6bcb4498d749e5a0635db5e47496ac94167a9cd64e61c48c9e2a24f6102d96abb6bb54579ae93c365a05aaee5a05adb6468daed62d7a48659af1b1222c71a09347e36a616aa58dc9e8305)
(br 100
(br 156
(k 8 12 0x3342c53d99c9c2ab3393b2c169508a09be56224448e77328e5b595c8a114f50a9d9a5cd5f4ce4f0d025b555098b3b5799a2b22849d9dda4379592db3b58cac146b14f4a0c36b228c51d0e772d5cc541274b093ced84953e8a5a3c7d9e957157bea4ca5abe1a0abd84b4b073a54e7a7d0831bc276d361a99791833dbec359658d4954c2eeaf5103495eabbe85dd5c55a8ea28f4357225caf08124aec57977570b1163475ca8d8b1d)
(br 160
(k 8 12 0x9389316d2419469996a9eb927e51ee6518c5a784295f14767ccae432e7a63d535cc6e76294a4ae42a6ab5c9fc374a48c52f4ddaae36a69193c5486854e3695c359624c2ad2641d5cb3a1a47a8c558ab1aece24eab47a1a916e842a8c429a45793b5383892b3f2f2b0d5d469162862a1b8713e47a54133875784c9cc834bb2c4fd96a4a761cd3b968990febda382a32b2cde50d2776740a8c1fe56566a65cc5ce4e57de51e23c1cee649ea647b389986aad731d)
(k 8 13 0x1435f18d5592624c2e68555ec6a7550c1182a1b289f2bea5a4d4e171bad5427e67559435f65c34177a5c9e1a0a1a9c550d65abc968912ca6a8614ca864e57d692d32b2b22eebf270b1accb62ab92c25890d6090d48831b041774acc79d2f6a6ab0265235355857ea79d43582933e860471b3a1a13f93c36be912761571b43535b48a9127c0aac237699ec342acc39db08244c69ea7eaba8844aac1573b44a7b614342a6ab2cf0d9e91b27eab9dd7d827d65859d56152ab30d4418c935392724e3318d36cec2a65b12d4556c10c153886a9d96255460b9a0e4f6711e93d443e8b9d4e4f3b55a45ba17d6714659c42a3d56b12d23097d1699ea5b9d478b4cf53b24f2db3d8415647b38974fca3aecfa2ac2bd574747d45731d)))
(br 96
(k 8 13 0xacccd3f250b4e74fa868af2d22be1b535cc74d1aa61265eb5e922b32b27c6ba4c5caae4b2319a13f459389313f458d95324e91d1465945266cb52852a857b1b091d152750aae7a28424e8acb28aa9c9c2bd4e544a9cf5971d86c1451542998508a1173999155745958a12a648ceca7cd464ece236b1cf44197315753d8b7523278a85e44d9736728b0d408a114593b751aab0c54689b24dbab124607950a4526bd92849b5cc508365926b5047b5d2635d7add1235c88326c2e6593988532d06b9b3830aa38319620d737314e15f852a5735386aae3a54c6bc6c49d7a49c35ea64fc6e7aa12726b95114e46d973d8ec348d84d84cc73b3d6522ab93826eceab1aebd8eb760b41)
(k 7 10 0xa347448d3b458fe13b379dd472d12da0816cb445b364aa1057d151d9199623b2d518a35042468751c9542bd23a474b4907739680a6b150c96464fd730bcced3f4af46a30a53091d409422669b86d059615e2f483a9c74476e6a9a67414b4546922931d10ebd0e6958c6b192c8daeab))))))))
(br 145
(br 124
(br 107
(k 8 13 0x9d9bc9d98c4a850a6696b305996e960a2ded2a639da5c468236963192c276246976d4693324b4b8c9ac134715089edee327b4f80f34999c641433dbd9ec338ababe772326b4fd2d664655b2da224a193a334915aaf8918c87d54c9556bd09614a972d831a144ecc64c6a66f0635786342c649e9574ce5aa955ae45291950846b5446ac446a943891a5e8adc9d4aa13b8509623bd7c50d5d66135aba9446ac452dec24a8d58854a0c8d529dd0e19c54a1d5605ea1c77a2ad621e8e2db476648cd156b119a2e6eae07b4aa4a8d2ae77a30c10ee4916d1ab30a94a89922446a54f62350e16c870bbabe8b5741decc6bb)
(br 100
(k 8 11 0x318ab9a3afcecee7b2e455c4663a939b53a54816c777b2635752a1c474afcc50e0952e6ee679d87d293319381fcfa98cec4c4fe1fe762967d2623e9fc8f93decc60d59fc4bbb85c9fca943cc429377316873fc744d5376e8c4ae779a4850d956d0fb5d98c9ea6ab0fe17a7d286322544ad0c7d07f3d976a1286b99d87146d3711241a6e1fce2a50e61fd194385d9c4bb9fe76b9988bd2545da1c9ea327d1494f6ee23287a3a3c21e969d87f2d45adb491afcc63a9f)
(k 8 13 0x3b9ec52a1c2a5195c88d4663a10a1ddec2ec9c91d4247a2c9099d9cd4e4eab00474545d0d722971957c8cabf8b8e85cd1446696afc750e0fa5caa5439da7c4ee4a4851d2a6da13292a8290d16324b46b2427d0a598eee56d5343a3e4eaf15e27693a444c64f5314a9f2764c64e2b51aaf5a863050a86738d8962845085d169f131548a11173193aad724f4ad15641cc42ef574193e55abc2a50655ae576d5047d4a8323a52a350e09939c744c91b272961c449e967d8ea4d664ecbb90e232a1a2a76b91222767f16725167193e8b35cc742e44f522119b2a7a91bc8eef61736d2f349a982b44da4a6e912e567275582d816d1abd59d2d3b153a5a766f2765daa64ec5d91c5dc9cee872fe9d8d62cc7d1769546852d2d06631425c8419f4b931aad5ec1)))
(br 130
(br 89
(br 155
(k 7 11 0x334bd11966c44909f62b2a18d866aacfb14538542162cda4c6f3e3344659a70a844659b11c59cc1c27ba9a3a1195eb34a50a58897a59c688db350a294344f6cd0cda4b85636319e54d73056c648548d95424842d75948c657a4c5191a2a518b5ee628cb3623271521162b576cf8c82f4f7471215da7c48576cf4299b54ca9b3c5da7e6aaf)
(br 164
(k 7 13 0x384a38e113370b36ee6baac559a22c63a0e6bf7084cd627b2ac23cab5892c5a6a23ee667366807654ac59a7b19a4ce3e2febf3dbeec62f4cf578ab6bd4c162cdb591d384235c2d10b13d824a72a155846ac49639b36ee17ee12967db36c62f4688655fe96cf578a10509ece6b12adaf450d1709336682c666cdb185b6869ab4459563a3c65af1b)
(k 8 12 0x3855a5151b688e13cda4709213855a46da35924e6084b662b1908a9c9e2251496d0da2891311cea65553d12331a2850ce53d8d88b3ec9d131679f65553d19b313dd4c6782c4ca7bbd91f7dd142f6331bc88fb52c68860d2e625acfb39d4c989325ad4b44870d76322336b3ece65443048998da4668d16797b1932d146baaa594bd8cc6eda711a21c2cd0754785de8a6bc8636d1528a10bb0cb4ba2b459e1ccbdc9c5dc11781b6af72798d4c608cd05fcae6748b064e6bd2d568309895d622be57a4c708599c952a5054cc452b12ee938939c3394f454cc6a6384d7a3aad7e236d7385821cc223894e54a2851148c9c4eabd9e95)))
(br 125
(k 8 13 0x2c4c91824ed9a5248b11e3984ec950aac4981eea731145458ab1eea7492b59a1312673da99ed922ee3dd153712619a2b6ccf75368abc499461ec2b556d55a857a4d82d71499da3606bd250aabbd8a90d558a4c4cca39ce92ab035e928555dec399aa52424c98a16a29da55578f318b6949ab90c7f15e18e927315e5feae266286f37f0735595f77a496f58d338f9ecc9a661cca4aaf936b94357a4ea622456c642b6b28c8b12a4be15b1938db4549354653d5081ed1950935575b131121aaa7a98da5124f5315493d9c8a12b6329515f398d551676578b11bc2c5aa7b15e51676abbbd2516bf)
(br 85
(k 8 14 0x2229dd544a9971b89e8da85aacc42a52aa517748b3498945b5844d24959d88f27a8cde7462ef31232cd09d266a93e92aafbd98c222499389550a7a0a1bcaaaafa49272922ae8541812a6341aa55e4dc0d311cba0e4f7b26e2bc9554e2e635329219a93c440d24d66c6542122af09157c6552254509554c52aaf58a2c19a3b3f858cc417b5550c9e4217a9b8b2d66ab2719a54e4f392a616d93883bdd4cff3160841923272ee2853ecd8cab42659a5463a54cb124e335274fa84938509529f28b5357827d435b5559ac19c89aabc9bc74326a62b3739b83ed4cbe9175b1625ccb144993555e8acd4ca9cdc4f82473b59a9d6d432790813ec12457a26fb11837d57c9c408c9489831d2923055ecd8cb749395b2f250a6227eb7279089dd245096d98c9e2218c5ea7e32d7)
(k 8 13 0x2c5193249b8b1a2b444095e2054abf17ed70a52f90e0d167d14a9906233454c66e815780cb4557b3c163216eaf4bfc5a2c189a89c48d688a9afcb16bd6c135a88b6a6b5152562d1a28c90a1ac55e1354fb5b5152b466f3b1198d83bb042253e58b744f89958b468a152c907727d1e324fadd8e84693c9e8831063ddee626305b68b2146ab4ab8c924ea190b754a045a3e636f0634a95a02b49331abaa490c9da2d50d11212fafcc620c8e9dc68a2c17d163bded9e484b9b7450982909ad3f37232050a359e7760823e86b113958b05ba2943d824a869531ac57e0adc49a435a7c93ae612499a1ac441a4ed568d155e063409110f6a10a16eb057a1399a95406ea1a4cee8d1111bbbb399312646ece4ca6358d148c858a1cee31c6c1494ab4468a64127431952ab131b55aebb))))
(br 136
(br 89
(k 8 12 0x2bccd13e4c9434515e66a4e2444895e898c98a8f0389fd9a5cc45892d1697470b2232566c77b5268a6b48a7447632495196b856633371121654b50d264eab01c51f6d526a612e49a368a4589335d76044a368b5f039afccd9b8a1125afa368b4711d5f848cde9b313d892a6257e4ebf08d165a4c9d42cd29254e621cc5724a9746952d755ac42ed5e668a9099c9e92cd2622629593e2d562ab270b2c9d06057b2c9d428b23a2964e57aec1cf164c4429622f7498edce4eab9b819aab8ca44a48af8ca84a4848c74af8ca644588949d56b1051ccaaf8c8bd8d698e4420da2125435d93d2e8acf)
(br 85
(k 8 12 0x8e99b19131c58b9b175f8191d468cd474638c9ccbd9494951a62d3754cec3492558925b68aad2452563315491d23a912628e8c6c98cabc52eca244f617b49255aa1626f19b5f318a12925554950b5448ac5162445152a9ba84bd955cb997c4ae7490de12c83d394524579afcc6a7270a1268a9afd2a0bb4aa4a63468a4a2418d7e955485fa842568a98ab23348e92ab119aa1a4c9c3a9622ae635d8895aaa5aa46417d4f973a99253b173d49459d935121525149a9f50d248c8b154c957ad7)
(k 8 12 0xc915e6759a57daf5b0d54655e3557f4b0d73588cabc5796d14b77119bbabc96bfa5824aa4e36bea8d14346da5b55f928af1825fb5e92d59da4c4655e2bc2048f57ac457b3d8a19a57af4379312a231493452455eb15fa2c67823e3ac55e82fd7a17c67abe6f4519f310c5c588eb157a0af9bcc5927bbd8c52f4cf2949c8509694e4cac5a2b5eb618aaf18a284c55e8d108db698539b156345103649a22ae1ad458ea44a38c935abd8b379da8c18d924dcadac4254c6d5579455ed31528b52c44e9aa16db4cc4920d28326ec98c841b3cd50cf5094b41d164eaf688872842763a55caf9bb258a28450a3ca4a5a9383998c398ef5b46ac42a454a352649c55d52831528d31b55aebb)))
(br 142
(br 112
(br 95
(k 8 14 0x17b452e410a734a8b95493b519456055e8b0692152a0d27f5489723c28acd2c63e73598544814297ab95198c57857b14b5146bda281a66225e92b16a95f2f63615f3d23f3112a4b8c7a3e628dd26a67b0c69596955c48848ac52a0bac93043d8bab144e04af863bbdac5dd27b9aae8fa486326258b5c95cec398b145957958abb5ea74942823d5c116c9d5cdf2b0bb9cd13535785cac41166301f8df8123d166954e92895eaac58a360e6d50e6ab28cc6156bd12a9891b92ac51646d664e489149449494acf4a48b6ac4e2242abddc58b5caf4acc6a693)
(k 8 11 0x12b1db162764c6df7728e40ede8531a8c1fe760fb6d11f3108f3eaa749a888f11f51152214fa89608ab984abac44eeda92d442a2639dcc4abad649d1f496aaac274f61ded632487232575726f05ea5c5ed75724ed630b6ae68f57e198c55e6e2c4574bebd0475e9bc875c9e546c500bf4943dfea6a3854cc5289eca9a4d5e2561e48f818aeaa3032ef3b10a2dd5cc6b95182269255c7d92af410b31ab8aba1410a6fabdecc62a357092a8d26a615d4710e64cd2949bedecdf5795ae556d70469a69212e8f5e95740d1b4984989181d4423eef25558772d6af07358e3e5e98d8a13946c7c616924baf423d5e589195e9ec549195e89581aad9ab3))
(br 100
(k 8 13 0x1312be56a31213e85f354b1abf3741946bb0e28d937318549a49595953519ec17c3ea62d5319464653181a4c47927179a9d4512485532a32b9e8a48e68524caf1529acac4193b4ac0e62262c5c0e32ab0bf8d8a89dd1b0c1484fa27caf47cdd7654c3591f375188920c545222a319c59ac90860d267662ea27d0abdb64217ac18c91965f522af195259a54ea28f55b744c53e131c59fc528fe0af8723ea99fcc72b5189f0a331863d99a447c9c8f843a3c43c7ea22a35f98c657654c9393181c64479379884fa3e4e63151a0848d44fa19a9dd7c54f2e2154b51988a9ddca9c9d1e7f55ae421c4b0af90924318438ee635c854e9a6790f6d47d4656504a0941439e5379d895d044ac84546564ac3b97c58cee1a439a565612b2b5cd450e10e4ad46b931dbc4ee631b057a7f26535419dcdd76c5)
(k 8 13 0xbb206ab47b741fd4154858a7d8a59862ac41627962ced462c4a914958a8b2755826a8f1773eaae4ab308f3427d55b75833916649dae2bc93d24d76e895a8d8a2cc5793e1f42935924a3d56dd60895b14b31661baa4dce4eab5cc841bb3d48892aac92b145d93955b76de5e4bf3145dce66e282c537437702316834518a59cdd3225c4f98b519668b27227b71488599d682ab5c82bc9f47aec2078b3e88704693decc5c0d1eab35c5268a5d8929f43ab3556b360c643882d512a955a422be57cc6bb608d726a55cc40d74c526635d8914c48955b057e02af3154a0cc6bb17390823e9321292399499d98b4eea3313f8a4a5a21495cb5ae214699d81d6d2492455f3154aad72d50af559494794528cab1165da6e0faaf55aa63215319057cae4224632a3628a4839cc556b105be97512bd6a24caf54c6566cf)))
(br 140
(br 112
(br 160
(k 6 10 0x2bc2ae872bd8a2ae6f51d7e0c543d6f6e8b17e2de9d2e55e2af7d4948b55e3c5e98210e9d5cc0c63577ae9730ab39dde8e2beae1dcbd09dc7949bb91b2c9eec6b3)
(br 187
(k 8 12 0x81d5d722f51ea317a22d5e2f4af40d466f0b90a34551a1c23d666482851659d157e9304493b7da4859a742b4c2116bd44afe8a2bd4915a92af67aab0ab5768ea185598c5787319bc35fa2cadc0c11e4f4987324e8f31ace8a8d05cd2418cbe5150f5740d4624a4790b492ae6322c9a973035585f9812fd4233606ab24e11e376097e935995ca48ab041a755e55e3c5face7a0a10bd44aad7e8b1564cd5f030991c5a211aaf668735face8a7b)
(k 8 11 0xaf2aeab15a6295f5b4afa467a24c8146c448919eaaf4659040d5aab6698a19a8b5f9bc55e8b1f09d2df579c8af16f57c0c2bace8a2751b09daace42aebe3464315659adcf45795f18d7e334c5818cd19a5947d6745c49ec4e95d8d881d1d95346c695b5ed398fdf415e81d1d668a4e4d0835eae81e86be6859111399be84497f62e8d8dacd175a28e46f4650f1b5d18a55d54818ababc5faac598bf4095659157579bf462f69155d030c14489b49c68b312abf8fd17128d)))
(k 8 12 0x470dd1ca7c599768d1ba59982bd0adeb4b597649508bb4c840a8440b4468855a3542390dd35966994fcd4689426296d0e24ccdc9ba6b6b52d67410af27a26e9f579d66b310932bd66012671c6a3566910bbb98559ac6366eb3b5abe82028637491322ccdd22b35ec9c62556264559668d9a97acd13d518770a0dcd8a46e866327d762064fe2c4fa3c4fa855617e9d28c1653edb606ab0bb296abb7867aecab9babc518a0957b29dc4e98c9f5d8489f42ed743194257cf556b9989371419e8bd98c6ea7ecab915f5c8bd17a7515e4c5723a98ef615e47d440faafa894b50ae53eab938bf0a13485f9315c98c988a5afe6b03bb83fa7ab94faad9ac9))
(br 144
(br 112
(k 8 12 0xb6b441634db6cc454efe2cd53b6d542ee21daea31aeab42818d5659d54a2945b6a9b3149d5ca98a9afcd14682d4bbacda28da28d149c1725f0db7d58b5e9a0abbeb067b4912735d565985de93532ee899e93d0abaaa255a2cca36297d5044294958d3572bd143a297730e55c419af87039afc9fb7bbd0ea62a654f4e3f05f9cc8fa9e3c315572ce8a23c2b6cea7773d8abb141cc8f6898b532b2b943846aef432aa139b7a2ccb5718b370a2dbd4345ae4de0a9d249abf045d35629517a17eb1a6ae556af)
(k 8 11 0x893465a7321c286cb8b13e459492065628535598509c4599428d5d846a8556af0f20fead2bd623441fc5d9c542ad52cc49b9532a620e6f7b1436b45843d7c345163753f5b142b295b13ed3dad5f375d8a1059ac6920a556acd42910892395950abd57270d10d1a6afd5e126711264198dae177a18b14585285f4cd0d06635c93d2c49895393a84014d25429193ab417aa193b5c9889f39850d1531a8823efb6553531149596be22c9fadcf64eb955b5421e5604fdcedac55d84b6db515585c8a12bea72b14d5c9372558abb10a0fa835289ea84534c5cb762a4d45721067d9aaae6227c63172d50af318a8942774fcdc5dd550fb31a98478fb6d2634d2633d5c8632a22aa5550a7c9ab16173aca86ab536eaae4ec9))
(br 112
(k 8 12 0x1dcb1a8e6327222446a06b29b8408cd39d14b9c0862964894deaa35c9321d1eaf2561a4bea14c62772b13b2bcdc0bdcca1cf22f4c6b962a8c28458912bd5c8589511635995a859a4ac2bd1e35512b96084aeb2a4af4a88852f45e98d2b3084298cabcad62b96baaca48975e88f2f55646d2647cb12f45897a7b0bdc594723c73bbaad9a46c25d7a6362acc5151a17bab8e777172af28b3b45957292348a10df2b292b344d14a497b1b0bd58839a768b11f2b50b54f655d7746c3f8a2ceebe8b2cd2610a5eb5c244a4d14e663d770de1beef575789cd5c11eaf8f9da2c14273bbacc5468e2bd3babcad561774ee664ecbdddeae5dedeab16251858a8285141abaf556b912e11757499331266b88b9dd5d56d512a24cbd558bd51d14c6bf)
(k 7 9 0xc526ea2b44cd0819a82cd9aa10fe1227359aad633109da4c95aedae15e6baa452c54a4daf510d2419724ac1f8c74912646d45aebb688b50cf29aa9688a96b972830ad3356218d515c80ed5ab19a82e99ab954aae62d5))))))))
(br 103
(br 142
(k 8 14 0x46c8691e558ab54c6427d5614607fb3aa72741aae564844ac5314993a3ea6ab8d895c351b112244fa0fa57d1c54cecd641aae06c91192564444eb2676a381b1452cab889731577b15f4b8c855c86564d452557218dacc60537093a5a069d5a844a338129556296b50c515eb3a5c65324342d449a469612d51d9e76ab016691c5aac48cde97195481530d8dc1414b1b49ad420c9b085c6aa259868819ac1375ac0cc51254cb6a8a1beae20725888b598d2cfaab6082fa8c152959896740cd6ab04e8dd6a20c935d893222444495446f97149a98aa5492b2a654d273b3fe04be95752d2ba898d567d1195d981126bb5a8a9ced2b51a1c2a6ce5ccab319732af025f41f4c6ab0c641a76962629d1120c7514c4faab08d90a830d9589d1cc9a98aa32ee76af1671f5ba10338cd43eaa66250451aa52786a9592cb)
(br 136
(br 129
(k 7 12 0x51451459b36333515b3f855ab631455c6697455794528ac528ab366cb42334f14548b2ee60f6a2d542d4aba2c66f616acb23cab5845dc50abe3345a5cc418b2d0abb595b15b3dddc1069d3dd2da31904199777a59574f5782ae5a07955a44b5a8632b366857aaca5b1455857b2eee143454368f1998ccc4d65a6a86b5584b5aaa968857a8d8b3b)
(k 8 14 0x2cc49967312f6b2cdc16aa2d9d262ac910ce458674887b57dac1968b7759c9c6882d68a3074155a4cbb8b1d9e82a365cec5782ad363328ebba8ef6434a58d3650ab4d89b0e6afb59a212b614354b4115e1530d82992123892d67b505563b14a4d834507af52d5e4fb38a526ca58f660d6bb28b593767a0abcee127bba0d190cd2be8f370cd24f059bdac34438a95062d761127b5d066ecb10d50866cc4a103c9ec8ce6c528f37ba3927b5c166e9b0cd8c8a3c6493df53a49cd39361955f471194896a62c1c49b3da846be4e8ca0d3a2636952424d5e5a56d48c64cb77a28a928e98e6c4f92db2dc4b5d266f4b02a51e9b03daa43cac53747989195045cd054894b8326e86a336b939190d3490b59fe4e4da843f8f6a928e1fd42b166aad6733))
(k 8 14 0x40c55898c6e4280ab4d104eacd5e14301202407324914a7926254d0659deca992629566b5054ee70144a334593823da32715e163374d93113693a85572115e5149b8f6af6883d96b66d2426e8f3750c6426b530b2b053731908c10ab1ee622868aaf8c8b3283670689364fb3886b4567771661cc19a4ee61927319cb355e3c418b6a8267558a0aad264387b0c9d3956731826497b2cda28357d4e4ecb998d140450e5a80a242cd4254d43808508e583390a1a985aaa4916884995365d167224c2cd429b059db526918c806da9a4566232adb2a4c54c9f2d4bb49855a4c4f4aea559a842d52626e862c24debea559cb45093616777173a2d7c59d04a0939a2d4d4acb80c9c56933509191494b687014d80e66ea128a284b1d266e14aa19ca5b0159b363705)))
(br 157
(br 85
(br 136
(k 8 13 0x127036ae68b06915ca73f6b86326b3f5fa4c0c6a55f85710144a1c636ba8c5898258450ac42db314db042866ac9538950fe379649ae6c1bd52116a118937aa447a3101af91a4743ccc5538b2828e854c957a54450cd5aa6b08117b55e6f3137859286be1fc92e3c2027fcd95d33d7daa9b5fc0c3d94611a932822928d5044f33b389328cc6404a585b6cf3354cc45554210e3fe9d8f31f6780c9ea629649c7413f18d1a912a4fa47513250f65551a1268d9f849c9ea6a15e85ce3a556a7270aad864e9528249e7e091aac9ea6a1052ca5e36a67d9a8999f5533164b2c96896e04bb92852b26624b43e9af25096a959629593311594b0c998a4f5324e32d2dd38b6cd480c9cdf671824c59303498295435525b010fa306aa6bc9413631a959622593313c850b042ee4f4119660cdc48b2692e3)
(br 142
(br 112
(k 7 11 0x2fc5fa4c4dca7aba922d74929ea209364a9cbf988ab9853d929f41933153a4a054afefa64e042c2beda6a21cd03a2dae92891922c4a4a2439d4ca31162726d58992935fa5410a81df455d46204c9a98c981f0cc61a340eae9cd1c269120ff574e786c93c83fd454501fe8e476a86733e7f64c0ed6b9)
(k 8 13 0x26a2ed26d514a939a1549aab90499f5ba828b9a08b941662c110349d513e855ec27d0aa54d9dba12b3fae416d35aa5ba0b27f5cd9e821fcb50bdd4d7b6115f8dac22a27f5f88dd4e4e9108dd4d035393f0c75365903152255f5bac1093ae6822e562122dd3585f95f93aa2913ede42fca9b2ca991e4e206891813eb2cb5ae4fe3755367a4840cc6a706f3184898ea6cb26e2565b2e695d4d03538a9831d4ca9a4f027d65865d7d727f09d4a84e9f596a998b24938952f4b96b93527ea32620ce9b4d6cf4b1362e5029a9510fa4552ded961729b9f5820989b4c67d172b38472f6bc98cfb270494e54e5467a449495c9fd92f9))
(br 124
(k 8 11 0x1835f17b4d8c132d520c12f6cb4dd7f4281060c0c0cf8f4dcfeda93131c389b376f62e493234556d2bda6eda0bb438c618cfeb917b6587d60a6ebf590fa2622b502cb2f20fb6daab05366bcd4584aca6a52de4d70c919349bc9ae63bd864cb43f8c933ddc407375f18211d926f1262837725b8f3392d26a608a12e5935f3f8bd30452b24de27b3859e962f67d183799bcd6a63172d07ea70ae25b73c799c4882311d922f74b609be7f27)
(k 8 13 0xcd12ba9a4b310bf8194b4ceb24de2a93c04c698d24f79a2863d3f5f9cc8b2cf831799fe4d262c44fefa2823dd5d39b08378ffa3a2afd462b27918b58d54234d5aa89cb997728c60dccf215ac12f6aa9f26ab985857f7355c5f6c377d18abb54306737dc798cab85ce856db0967342c4dce933f99b845b451cd576052d4d43350a9cc4fec10a354e6b01659012024e49facf01a2819dae5fc0527730a74995b2b73d99bec4cd53508b3aa745153aacce722ab33649730c796b296ee27b3cccc58439ceb65ec676b25de73454ceaa2eec799c7fb3d4e02cb9384fa84659276ece43766a93850cd692c9052b2e6649818d3733bd95935c65a94a909f99a6eda59c5cece930a2d9d960ccde68b672eeacd56e75393c063705))))
(br 73
(br 106
(br 125
(k 7 10 0xa4afc5853d53c9cb494e4a8a88a75f98e622fc8296a4492b81053afd122fd2b6ba4c7405348a84a2a66d74f8a2a2ca953858952d703d2da9d82284509314daa450d24196c21f692a75a93f55c09eb1329436106093d1f626c28904f509873064f44d64a3a7a588b13484b44d257f25)
(k 8 13 0x4fc0453b046095f80acebf0a4c560235cc98e803bb6a5cbd96b5c52852963774d92da886b55cc3e9c8087992dde6a0286ce4f92a3b9b07f5885350936d7afafe23030d639a3609b4956a9f2bc4f95e0ba586089b5aa9c4948095b275aabcb615eb54bb8c8087768826cf246c15ae35c2bf018296a9b1984dc14d10ad1829b82b5cb62346091f80a6c8a8a4b04c98e84155ed12921367d35e4b11127495ae8fc07466308d1f89b2f852a34a190560a6c9f670d10b2b157a2c089a4a4a23a92da431d252ac1163c7abf014d844537472f82c4236be8d8b2bcfd7ebb))
(br 112
(k 6 8 0x32453b044cd3fa9953a2afc5154f2713a19260a9c649ae5fd4e622fc4ad149da4c74284bd5f9821474fee61a432a2746bf2f25dd7339b068b25)
(br 124
(k 7 12 0x41454a86dd08ea4aaf5ab04a586f8d8b58e97a234a904393c2b19d2c2623bc6d6a4688fad6a230450ad66a6f03bc6c569752b2c5a4b55392743888a373124f1d4891b28c2d4b64ba9c5491fa894b9ab2d4ac9)
(k 8 12 0x236dd09aa9c137025db2e6262c539ba8107d25662294489461466352afce6cba984aaec1fe624ab2d3a5249aa9c2933553976dd152244a9319794c6a6165afcc6cecb8db2457da212c2594cb3a6223a816b8ec4c53a35ca1a2a6d7e13aa2c957a2db8b08d4d57e9d6488ea7ebf2f435d421cd7e5ed1422c4dcfcc95fa757613b251ae5e4d74093aa108d5085292d7e24f9d2549714abf4eb2597110c95fa026e95726d6104dc05615896164afd3a0bf5894b1f4742ce1cd4b01b9c9e8a2a66bc4454c66131c0d4c4e9f63ac924e2fd46999393442fe4f011535fc468a0fac94053aa565808d80d9d4abf23a0adbca66c10a968d042a633938b9adb452beb69b4b546c054acb17e505012ceb160a6e3705))))
(br 61
(br 124
(k 7 11 0x2022866e9b0f248c9449d4aa706f25cb1c754acb00ee8d96a0aa56b8448772b91c16caed7c3825a895a91d65a944054a2832750a0ad7afaec6e9ae224a10dd8ea36be3755212d6be1c285af5f29e4ebd0970fa2c6635f177274389f28d222d4a323a8da7c5896aa724e0ef8f27f0e2628e8a19396c49cee47afaed4ac9)
(br 112
(k 7 11 0xbf0bf9eccc29d924fc632ce6accc9fd4d7f1f0c9c08bf1cd03b58bf1bcc94a8bd324bf0c953864e0481dae928915364a567a054903535f992630bf649e66209d9e840d03571922af0340e8ec2a704c993614edb454ef228ec33762c7417ad5ac862a9d02057d16b2c5159a2afce610345157accdd4613f44afc9cb145dd39be967acd145097a102bd2d54e2254931f595fb566725)
(k 8 13 0x40c54c0c557da4920fb273686d398bf21d46bb1614e8bdcc66e2d3614dce6204ae94e9d01454f314e898abd0263169579cea6cb64c742032724e0d12fd5e6be8ca63448eb24d66323e8ea8d761cd1524e5ed53319451535fccce7012f49b8e69991f49c4e8e62bf3131c76a6c965c146b93726e68b559257d37398d70c95fa954609258e8a732022fd67a9ccc47463a9a66bd15e0a55f93357d4ce6585371ccbd8a9a58af318e7534cd3ac96589ba9c6297a9709887f96b356227ca75ea8457eb64dd8a5e95b12d39cdc314a29d64a8c4dd4217724b7d96d142d70337628a11aeb56aa6e0711)))
(br 79
(k 8 13 0xf215f50ac59a05b53ce45657ba1c058305202354298d6c98e82bd92c50c54b8c525a495aa9baf5428b09bb35422d49b8b62968727a85aa9b88c0c1036bae4818c6c50c131860ae45cb56069b1ae6143e98d8aa38e8314c139851d5960d1460ae460d772db56669b05ba39022e58aa392bec262368544c5b9da4e607762ae546c98e8c90a76a836b24e76318aa38884928a9bb749b82668a55236e67309b6a8a517960a6e6e29c9ba6e3632480cde4f4328e0abb0b6a9592324649e65a137a3aa426d6ad535e4a20a5cb5c4487f5c895358a89fc1d98c6b3eb263a2ec1ac404f24d284afa6e774dad45a942b923a29d4a4c46315db2a5b435cb2636e3)
(br 130
(k 7 11 0xb14cc93936137a3a583468a1fb983448e3594593dcce608e9d23e8ed1546bb136274bb30553319112029d5189a899226a70115ed104bd4e8a99b04e62673905328d43115e91b26218ec651c7449d5e15e53cd4b9c9c66545278ed4d92cb19632d362f452b2c4d54ac98f895294516a25db2cbd3263ae3)
(k 8 12 0x40cbb1ba172dd9c9aa2a2b9173310b924823c9cda0c5b4dcce61726951aec408c51fd3a274b90da53c6c4e86652d5f53318afe14afd4c3170a1fe5b73399311445ce74317027f51b2d931d0bd9681a55f5ab553657d2d2f4c95185ead4518d16ab25762d451a8454d428116a9d062c770a19c18e3a7d4eb2597110cb101888369dd62495aa4957a14a7765a346a996979688fa948e82be8f25548528d6af14abb93af5ba11d65abe0fa5e5558da62632da9c2e63b12e3e2be96a963aa32ae47c8f94b8ea4f7b3191d163c7c7d273baed92f9))))))
(br 163
(br 85
(br 130
(k 8 12 0x4dd9c2a63b5323207b24caf196bacc111bd88fc5a6c8c850cdd114db066216d98c44bb84797e8d27e6e524b6a8b1180c659a282869661ec54db663110ca98c8421b7759c65973309549939262850c99ca4e9224c2fd475b09ca85929509a6684fa8593498cbecc190105b55a9b4f8c6cd386660cb80db49099a6bcd4b2a92e1a984051ecd19a659193846f4f26a8c8a1709cc24ca1709656088507b33a859a9b0bda6e0232d018cb5d671b)
(br 136
(k 7 11 0x2324da4c356bd92dc5a6d7e6b89b17b92cdc34adb2d6688c896a327fa7b348cb5d7a3342bb5c98b25973300b29d4dac59a04b5370158b356653c66c6450a320e69123254abe624c5612cf0d8eb259703)
(k 8 14 0x25681c55252372116d9c93f5cc9fa844ed9e661653e84ed847749161648bd22ca15f903669366a292b13542f6f22f5578c933a4ddc234bdc18469cc87b9d064ae109390a56818658a9c6d036e8a95cce49aa57211262c260b74cb0b3a0ae607195e9530a89f4a651cac5451208711e8d2b3e8892727d04d6c26d3eabc124bcd44fa8735c0cb5ae62d7033fae426a7395afc578989f66a8c903262a90fb352071924860d252162c3086ba0de48c8a9cf43b0dbe8dd0faaf9fca795ea9b3843a4c1313fa8d0e39cac22546dfaae4642c9fd0f03a8b2d924ac2af6b2eacc5f97b59e0c6baa29cdccbb8b92d5af532922e4a98bf51d26a218c6497ea3aba14449375c8bf5194f1164b59af48c89e9f4a99539ea2692146bf4a818d7f7392a4c2244da499a08913692c1335362f647a1c9b4c5395cc0dc31d)))
(br 79
(k 8 12 0x5791e3366ebd19a3440f29b88a32cd9bc142f4c98e86694b25daeb31ae464565831ed430166a6e0b1b0b906ed2e7251411f6b45ae632bd3263a1365e992c51375eacc1167123238a3d7a17a86cb5aad788c0c18d1616b22cfa5cc668a047e4523198e848525579734504dc956b316a857d0ea58b95dcc42e6322ece657c8da5d4b43c759208c9b5214ba2c0790fc669624a8d2663d9162448b24e971937af5aee316d506ca3269232449b045c8b0a8c81d167218a68acc59af440d3a5eae667411495999240d8a21c318718181749b5d7b358c8c5049b5eeebd13fa48b3514a35ed064a0c134d241c44da55829303c91eb90bfd84c6c59c8c13167a2e460a3e630306328d8a14b58e4a4b5986340cb4a8a936baf63afb)
(br 73
(k 8 12 0x1af0346c0ea914645a9229d98818d36bf296bd11964b2e6612d6bdac98d2e0711131a584454a9b5f854d4abf19214b3188859b5e334b658b1d7c9ccd6370506ecd636296bd0bd8cb055e324cb989190a2db492c6696bd6bbe49c9112722ce8b195e967263532ce9d152af8874fe330d648b9d453508ce6cde32d2f631922ce49567195e84dad5974b7181bf06c10bd6b9676b059d1ebd325ba1ba28a35abe32bd6b8f9232bd59d2e0609cd9d96c91f36d24a10ec92f5bb351669c9672cc59ac64232d935f8dc745942f88f4dd257e266b6933abd945f8bd2ccbf2b88dafc516668d95ecb350bfa92a15f8c126d4f59d0632236bf17ed53062fee7419285497ad7012ceb3d4c44dc951eb31364e423ea7312e7255888f5180dac12d51e9b59afe3ae1)
(k 8 12 0x88af41731d81836c76a6fb08ca2d72e30fb999c644458b347c9aac181a6c346224b5aa0a909631c65babd232c171abc2b68b5e992172c90764d8d7adc445e992f98184d57b6118a5ed144fe66b90b962c944ad7dcd895df4c62143c91f036b8b912b5caf58b1d7da8c3248e9af05318324a3b9c7656222bd92dada375f0665eeb773262262a2f2d162631d496f74b71aec8eaa68da664645160640ca5609195cc74233033354229657475024753b115e9310818c6a9a742967b54cea50c366311206a991957c28ea63197ca9a3254d114658a33c9855d4131d2c9a98b2b2f24e61b03be9034ac39a975313157e0618e96b9a8c75922e51d172c923abd28a98857d369ad163627a7d207318ea95f2cb))))
(br 85
(br 169
(br 136
(k 7 11 0xbd96ad38ae65d0e06749a857a2bc3390e53a4441dec19d2654ad593270a7cd6620af9acc66f0306f578a1202c1055246922db7b0fb8d98b264ee30b4c344354d48dec32d5e6bdb66252480b04a495d98b2469e96ae8337573718266d2e622da86b042a61a4dca294bb6cc602cd82acc141aed85425042b9a72ad2d9253ccbb1f670a90a9a89671a5e6970d2ce284b39671a59e973182b2e4f33)
(br 142
(k 8 11 0x6b91ae3192c58a0cd69f0319257c1827d9aabdc662d4f2bdf737086ae74964818e963266eb910a047954df735eb75c72717254852a6b31ab93549e920dd0c6b993c857a2aeaf5446ecd4a08b9d256a4348126f7390c9d921315264235eae8511222d72bd16b3990eaf70cac2a6962a4952e6821ba5cce43751a3766b215e9218293929e32c93310cba7aa49893132eee2cf776ecd43768210d0e8c13edf447a1acd59e9327648a4cf42d6d7a4a24a4a542f5164aed61256764ae5c31b)
(k 8 16 0x61e9698d2450464cc63695c54989af211922db4d5c81a57ead9ab8428b791515a99dc6b266216b410a9c6cc418397acd16021316099a4857a294af15543979528dd9c8dda08935648695aa598b046e863d12b2d550d908c7aeea72cec7db662c90f63f8ac99ca75297765d0e0cea521f5608e87c7c0597279984cd26ad324428a49ccaf99afdf64d453e724e66acd26ad714f499391933d50a92e1052a855921a939c8508a55ab2d391656097e1fc668e44988124ca5b9a35422ee5dcdd1cce4add65974580c9e37050d79a8a1504504de52931296932bd6ad50295428b4cdba37642bd0a12be6a526962e682c11339c852a866a2928524ca198b264ef9)))
(br 175
(k 8 15 0x12760acc4fd26c9136122670b533cfcb393c444667e4457935c3757a624476482c93d3eb2452922bd1dd9c6a9ae1aebb222bdbda2c0fd4f3f9384dc745652ed705e96d164fc2d4bd2471a3043ba2d9c59511cc86496d221957b7b37898850af5177b43c9e96e314d2f5720bd93dce4a2ba5edccc98d7b9cfe324c45fab40a16697ab3bdc94c9c666a2f4334bd59deca4966b58b396693b9c9e3afb11d6aa965cc668b6e8e6a5ccb38edac41a1c19e3a23ad5a5a6f6628b112227c9523e5360fa5f8c1444ae0fa4743af4c98cc7716494e1232f903fe7c8129f7b0b358a9f7366c466f0309b93b068184297ab916660993192b2c7c942ce4b357097310360afcb9a06b901fd967d40ece304b959af465927a482959693b388329d3e525354e606c916617b255264ea7b863b1b)
(br 136
(k 7 11 0x675ce7f2724eb313611931b2d5ee316a28acd8c96111d8ca034f9ac0c54a0213e43a9ccb2ce326b85ec643175d41632cdac866c347cc045f9962f5ae2842849159c14f966c668a4650d282c7d9c5160218da2c657a2b2a6cdc4788d8688d08f46d15418ce3cb683fe9e6e5782ace4f33)
(k 8 12 0x2070119249966043a9e073f9a8a6ae4304b23252a93182b30b35fcd642e126e4b42167ba11a6661373317b590c1378cb30666afa280df595cccdae15146666b990be413f5064ec90bf57a92e19589fb24fb2cf1b4991946c90cac5dcba24ec1499673357ae1598cb53cd74ddc65043867b4f135649f215960a9e3164743af45e66ac98ccfc4342bea2bcd259207f2bc87a4a82b970cae071d08c86715e0327598429664654949c853727e5994129d27277d8630bf93a328b04652a80c9ece930bbd160212d80b34c1a5853b069e17a7f29e3f24e579bace361af1d23b37718be9773e4bb9f24b0bd59e6eb3190b6c06360ba97a9111ac12ee136b3cda86b2cd8cd14438874d863e421ed418089ece057aac84bba820cea565c041265eacac14899b1959c9e6705))))
(br 169
(br 73
(k 8 14 0x5ed2c5f8af1a327a5c144ce222625463f4b8ec0c8f86f4586bc7c182af5ac9e96e30afd8ca8c7ca4c9d9202b345aad2e4ea10afc363a21a9101d73b3186ad64e15d86d2c5294b93cc666c9889310870c92a61aa55aa8b2709d1792764f4b24ebf52cce0a1926ec74528a526ab58ec7df2cb27a327665984c4978b5f868d0487578c90b1b9d541831f19273c4cf4544b68999ce92b1a6b445542bcb68f2da735687d6486498b56d554909529d5b315f8578a8f6cb6c9a3c0daaf5898b0dab10daaf5f9cda30526207134afd5a1f4ad68cd6420bf4b8c92ccc595ebf82cf45996f2efb752cbbd5d7f318ebec0b1a6b445faef357094f26acb15f5f90e266d1a7b84202d1528c916a14b6351f3696b01a2a9597278285e8b382b044c66a2cf394c44c6ef3549d96c90bbcf69e5fb863b1b)
(k 7 10 0x14b088c9e6e0d119b0126f5988c9e97050a48d75ecd46897aa582c6c1934b1352e5931b8e810ec9419ec8b88c0c35e92344c95085caf4a1a66af0c1428689633750d5f0518a6b86d2b55e2b4c55ecd64220c819cc62a1c408c59ab5ca497a57cde3afb))
(k 8 12 0xb1cc4d71af2507d35e971d1314756b26ec7370c95c84b516b96bd0c35e4a35d257c83d936cd0f635536d707b0e68b1029b66cde2260c59919327476b182624c5a5d2217b19326d2193195253d5ad2e3b031722e727a286aa4c9bd664a514cfcde424dc1c60613a5ed846297b45a1c642f5ab259a94528b3f2869bc8428a507224a8d553dcd260b3ae95ad13254327829452f4a2e045eb02791276b0b35e96ba4cde3afb26249d3192a4228a516bb272da18a8ba697b212e62f703250d18ca4b3570862b84c91c2525410c99cda706292c926ae1c6d2c4dae620cbb26ec61c2bd59cde3a0aca865ab91721ed6b3125a8e8a10739bd9662c97c859a1b1d19224d820ad589cda2e109698d660b13bd248ca6a9ca8480cb536cd1421278358d362e6d17d83187da4526c10c629526d159c9e0b1b))))))))

set_option maxHeartbeats 0 in
theorem closed6 : ClosedState 112 238 (0x800028000000000000000000000000000, 0xa00c06c2002000000000000000000000000) :=
  (br 103
(br 92
(br 74
(k 8 12 0x47c9692d4db24136861fc9159b4c64a5a0854db24aba182c53ac9122ab8fab43787d16737c7ce64648d42d0653c8da16730fa509ed3e0df4304064f2d476ce7d26a96a3b1f5592d1a63fc74a389f05593c066a4d04b6eb3b3d92d55e0446d3e808699ec8da329f4065b6b59ad44884287f19d22d359888a45422cc59ad73d0d359c96424948513e285669d96af42a4c115260cb51a101909228b27c42952b3508a29430b2869b0a93388580acda607f012b556d5)
(br 88
(k 7 10 0x13b22e074510b2d08d98d3e4db245782d2b3d6d149a46c0ef1ba2accc6d309f10e9d2159249418cde8555ab42451d495a61431913a1dd221311f5226357b4e8a4744fa843783aa2e8e8d96af409289579114951623a8b04dd1d5e514a2d1c1d6871d459b64211f92c84a194747420797606b3253ed152228f350c92b5361b48b1f53f2d1221973ed1d254fd153add)
(br 67
(k 8 12 0xc134450d47319a209b31d2d0719125296654f936c914b268af31b4c609524286d081a36634f9369d0aca5a592792d31a1592ad28a69885648750ca4298c69ca67a262d31a290b264a1b4a913e47eb29d23e250da4e994285528886e7511a8596af4515226089109a94a7d52337470a95693e5d1bc2a49ba3826c9ea94fa865a1d460a0c2349ea85830103da85529f8c824353a396c5660240e8f1b2030b216117479082e8fb8118eb2a710a4590624e8580a6da6d51292a6d3a38a3922630c65ba59739d82074731d2e362451609131a865924ea124a4ee5a1929d2a450a464f591472854369c854e2a464921569342b696630a91028556ca4a0a4215a64cb4d24850b2435942d0c64a85360f645a1256c85d0c54cee5b5f20c4e826aa53642d161459a8d44e916652cf0b2e22463b4331d2d3edd)
(br 144
(br 39
(k 8 12 0x5b18242a6c3989b3f85acfe6942b2429c4bc585165a8d34d5e325254764ebd26249ca3d14a2979accb51a50d85136371164d9341ba024b68f3105d09a94a355e4a44f4725d135374549d422bc50a6c50c05a6d50a5e064a51e6a42c3990b57dae5a5c49bc042d8f747a2a3a52c7b42e4eb51365651f23b430f645935474a2987421376747d1249c64a8ea147f1b972689113e7525aa2a868fa24285363724e96a6a5174251d4347d1229ad509f50d171a4dc088894b96a6c45b0296a074311b244a3a2d5f1f318ad02bd069b0d4df6b6a1a2d1ca1c7652dd)
(br 46
(k 7 10 0x1fcc1425250fec92ca4668a224855942853f45968d33264abd26a9e95351d011114dd2da615ea11669b2b4469069f9684d91b4728aaca7e32d50a3d166a09f98eec4766b839b88327cb5857e04b625ace9653c8e929a7a3420d5e46c7ba7a7e5ab51420c683a591f2863650c3d906a15384898d0b14f9b9ed3e605110a5e5e8f2d147a78a3a163b4328e648834fa8536dd)
(k 8 11 0x46cd54d20220e8e26aa3e04b6dae9f2d4749aa4a5ad9750451e8a93c669a155479e8514a5d672f4796b54648aa27d1d326362bc1a64bbb859d155f9717e8ebd1474f9271548115e06357e5d37472397109b8dc744d5164dd1e86048a2e8eaf2ae3e25a9a9349684da2e3451ed73d28f2950b741d56a40c9acb556122ab27c2365b792d694cf426e5a52ed6594d54d4c637499cb65247b387314ba7a6c4760616b23d3e5aaba18632d4dd0c6244deab19211ac796a6e3ead)))
(k 7 10 0x5e9ab451bb0922211f42d1dab2d196a1864a872d85851d1aaf0c9374969f0e223e8393a6e963751926ccb12265911145a3cb5374b093d7e5b0be198c6a8a9142dd10ad5968b29ab2d8f92d28f45122dd09f54b56336b24e2f5193768a376124046ab065b29)))))
(br 132
(br 110
(k 8 12 0x4fced526b152a3051d7d1b3f8408912921d6f28123d54bda853625a8110a48d54485032554ab448826e9691358346a727518939fc9da5a4867a57d51c2a1446cfe142854dd544864f255685f5518fcf52d27b7527a1471f46d212ad549e830a8ee255ca3b08c4cf6432554b242ea7524f25469550fa91275364853d27a6d25a9ca7a7913623446d429b2ad540a347d6e4f255684f8adada6c90a448dd1412289aca7a90c9552c707da38a141a3a13a5f55956c9c5169669822e252624427efb212eaa64a2421e49db6a6c08336d1e220969b6ab47909478db4cac8acab63a4ecb3a7628ea7599cc9cea175110baa92aa47d1d9d856c866e1532194d442534750b4d2742893cec0b7739d9274b4f35924a938aad252d3c84dab48fa4e992a4d74b136ab922136912969f12d2e926ad54c85aaaf)
(br 106
(k 6 8 0x276a59e5211212055aaf304909522655e29d82d324a56927b889dc94bdc7eaa2b4af23f4b3c81c553252b642ab)
(k 8 14 0xa31373eac556d12ca4466a44461d1eb11f64a146ab26a92ac5a2c913d60849e7a6549456e4e8dcd59206714255a0e7ac12366086b0fa7b46d52c946c349aa4a28d554966e49c146872a8ff350a32c66aab079639628d9685e6434b4ec49903a58c79d9ac278c663a6c20d6b214afd5426e420cb27d9d0343cd65aa126e96a6a26b033586740d2d1366d26e6358aad822e7350ada866b2747c8696d56cb6ed50d9390a23e7528f6d57eaa15ba3d543075bb6c9d0d9acb457f0a277512369da3460a6eaa1627d014665bc8a3c1b46767f1629eb05039ac7452e6226e422a69b098d4e96a92a73709b51d1eda09b27d973751c47a7a1465b5389b863a3cb65dabceebe093a5d5c27e36cb0bba1e970314b31c9f478bcd2ca310ab1aacee6a016d0e4de0e96632b68fa76c7146126ababa3e14632379a5a3e775393c9592ad)))
(br 87
(br 110
(br 147
(k 8 12 0x4ed532776712134df40d1b3cee5b591421ac9bb3afa2cf2dac84d93c8b4181e6bb1148d8c27a2d545b3cef1e0470df652268a91486b22772d888b3e0c18ecec1d2cbd84acb6cf3b9ac044a86894baca468a2378f18d5345ed16cf3b9694b908790ba85511ecf3bc79bc34d2b355ac74ad963159b9d6f9656c55a2c632b631e0c5270eb9ceef656c6313526b2dade0c4a8d1a28da956958892d12d3eaacc1dce6b3bb38419bca28b9a44792e850ace912ca4a9e4df5903e9647520d5622c459464a906abb9cd6a739)
(br 157
(k 8 12 0x8ede499a731f11d4a6a28d14526e958d91d18f5894b88cb458a971bb684893e7d18f3b93f55a8a6c256722974724e361225d0712069135a4e4aa912a26d625a40de952adcc8dd2c5694224c6f4a9372d3c89687d49937472365ce3f394e89325a8d9738fa556a554ad47d2554cd44f967a39515d54b8d859d6a5915148844d15563458b59e966b14737a962a22468b4b359567d819471122a4893594b3ede43aa3aa38b54d6020fad1a28d594d9e5b19)
(br 162
(k 8 15 0x5089fa5c8413e9ad2e436b24a1f63333151a7a664166e53c0e2914660b3780849d3f1e4cc99b4c4cda6b12aa286b62f7819bc84a78a10cc6b9bc145ac3e8d6934d6074bbbc6c16d1212112dcbc64974b32d061bc834d8549a66d090c0d7b8da545e5221969137a6c5aa0c2350602e9bc8d589b53647aa97b2ce0a0a4506d390dac92d8c16bb3cb6325ad5d66c4fa6b975549cb2e5ae5a126beea597c0d9d8b90d2cb092215305091ae8d3b0c84cbd2ef225b03aac6cd64dc85267190b1cec948c82789cdecc6d330240491cecde370524a4d4319354b72e4b5271923725bc925aad2c96a6625b4b8ed9cfa20b7b1a6a5c0c8b1974889f26f7b54837dad3716b2ad2e6a0ce41a340d66754a1da7215083465b9b11616ad165dce1b47)
(k 8 15 0x90907532ac25b4781c6ca9a8e51ca3c0e36136d312148921ac8e447d25c6aae96882a8445c7e425d0ad2463e9354e242d4ab9093910f478d88dce44883a97d622389f16d43214d973236d327a414fa48522486b23923e20b478d8acc1448ab35590975537b0adc365a90851ef64e4b5c86075520b0d8d8a0c84a393d12b394889356aa63f6d2229485c54799d9c51d2355908c7a4c94dac31881d547d69d1e361573346c9e95a41dad478fd44116a1556422f634e0721a38659213073955c0e3e2ae9f121bd841c86a7552e62a91fac97b5cd4b3e883a9ce54799cd49ca5a4b4a9c866e4e496d8caaa7281dec90ac625b7381b2c4d43d96a3e92d2e8e24c9ad2c5564224c90cd7073726e82a1a5ed25aa85aac440d6321bcd1e371d))))
(br 106
(br 147
(k 6 8 0x1112d54126250cdc24ea631b4c9b96a1375369d8c2d85b3c92d0b637cdd421ad215aab4908606972112635a42b59a967087256967d2428da2863093489832909160891909e67b01)
(br 162
(k 8 11 0x80943794a42d6322326b55cec34e4a284a4afb550bebed1e333329e1ad8212b196883067a2a6ab11149aa93d14e872568f1950cb437835a85a634c527022ff2daaa846086f13e15cdd42245a695ac8132b35a937405426b165698a6a5a6b50a56962aa69d1d2d2321a6c0d1eaaa4ccc24501b58aaadb713037ba3cde0b1b2aa55d6580814303596ef4b09369d3e361ad5b2234b13d16650dfd3eaa88d80dae6e134a0a0a23632710c12a51a34ca959848b4cd69516b4194b2332d1a68ccf49a2aa5e441dae332d2fb3d2e91b136554aaca4379b54c1bd176b46a868f21)
(k 8 14 0x26b1f048c14d34d89ad549f55ccc24ad3ac925a584ced2a92675121669ad60b1b23647f062aa52d5b1f0d33696b1bb5882db46d4ccb6dad5b0a169c6e8f2d2e2d698d6053d26a304a926e5ea5a79ac8ab0822cb4d23554a8a3a341e5233d12d3cd55422d53d26a1e6b216b5148d555a4d446d0369d1c45aaa234adbccde032104993eb5a58bdd74aa919a3d466634caa8b3a3d2c544d38291b43ccc4654282ad65a27aa10d227b4b8cd1c2869b0109ed1c9bd55425d119a3af4217752a60a42d6aad90cc49283686b5ad2e3223e4aaacb50f2a38b54fc66660c14a8f24653750d643c89150851e325b66a6b5ad2e3611a55a548ca842352a5085a92a50c64eb4703cc65a226cab0f28d4a9429f0a92367946ab65b3b)))
(br 94
(br 105
(k 7 12 0x244e20e23ba44d74b0ba264df1b01749354c14b5105548a29ad2747338589f42f892c0cd6933a919243310b652d0b3594b54d272548a2466c7621ca39bca62d699945a39bcc649a161279ca4493a5b930494e522750ce428a38ba49cdf7748d14d69514b499214a90b4e8909ac13d032066ba5a4c516ce98a169d448929275b04724f6731a0622440e6224ece7125d2c88c2d2283)
(k 8 13 0x224ad12a255265994548456304b629e9545db4379272742c9091629f218d83924c1ad5a15b21989e5524e5312968305c6632141dae17050670de2b4987d224b631e6f11d2d8aa939384b5061a283be97616b50adddd3b92a0a2d42d47996cec4991a418969e4b59ddfd3e12da5db48da674516a9e8792d43ca7e5b3baa9052972d0714886324c3196c4893e8b46882c6c25ad61ac48912b349d2d6a5ac45d6c1226b096e5ed64852db391c974b41d1416b4592858ad422289254ea7996cee8e1492ce4e28b3d08925cb68f4b06fa2824d6b6916b45938a3d9d4b96cee3b19))
(br 96
(k 8 13 0xcb096975073d042cde670635551a839694747632951524a85b59c9e23acb8196d2da690b67d49d1d31827a072d50ab49388323493968838e91d0938c89315a3b93d9c8e8244eb1d8cc0cd624c0e50223ecb46a0c2771923596154d625b27859bc154d623a8d65d9c0e455378808e481235064749a9548d49d2d2a0ef011f4a711d37846d54858ce6f4dce642c8e954d6955892d095b6cd44066b2712d5088d1554190b80cb52b4508daac7642b5)
(k 8 11 0x55851aae5a8c898a0d3b0a3b6922ab8ea7442c156b73596ab49984d63685a284a91ba2a150b96c1455939588ab409334183ec748ec7d2a50459aba8693996a044093950841a8d3a59d2b3509dcb71e296a39a91e4e2448123a5d102474bb7513b52eaa59c9425b3b27741408a5d0506415224711d4168a2779d2e89dc749d8a8cee3a5dba92d49c4168f4529651ca5a4e771da68e6324d44f8aba7d3513f8f9dcb482896a6b3b3b8a59ad3f1b080cb71e4e5019ac9e16b5)))))
(br 142
(br 72
(br 100
(k 7 11 0x47c90a1449d2120a4ace5622726710a09f9d957162567b5155b7426d4e1367d2723ba55622ba3d12b3912aaec9d569d12aac8713e835a5686183a5d0e4225469ce546092ce60a8908f9ca553abd24e27e364874a4644658e8913e82b44526721af7e951c93b1576d32ca707d58c943988f3d83ba3cab35a5716b5)
(k 8 13 0x5641e56719046ace930504ecd68d0c7d251b0549a8eb50952c5a655854c4298e97595688ccec47d1c688f290a4d6ac128e28693d2d262731b15951d6d8da342f66f9c959a59494e4b1cde37438282d52688cec60a234b143ae89da768b038c94b08f5194729711599c45191e51d11599f44f6722d4de11e3721e8e9569af4559592724e6a2cb5688f24d2114390849a8f439ca7c5664e50d27908d11e5272a61e48f45b4e72a35e927484aa8bd47d142ac8b319a61d451762953595a48444b23392ad644857a07d5568a9b465962734581d1c90a73115891b4ec90a4c52d8b69d1d6add))
(br 77
(k 7 11 0x8098f909e40cb519172d369214b4f2b10ad25488c8413b2de948756cb4f2484989832879980901165a993caa85552c98c6eca6590ab50a1a418e691fe62ad056a564e3faac4a946b14eb24558ab05936a8ab14e9212b2c714e24c08b6db38b1a9cd4da55543121b6d2cc6ab0874a8b609e8518c059279bcfe95b484049e85059aab2c50d0f2d9084f49e6963b255ac1)
(br 67
(k 8 12 0x37420655968afc04a5c84fe02acb6073b1fcf24c4c187fccc04cd87f13cb2a0665a5c850a4c49db453ac920a1214aa142429542ab4369469d6488b28c52e0665869a2c46596a3969b496a423b9e5bab1007a6346da69d538a5808cc74b90831a6a93a143f8379fc7295b48258b68d98d1e2366353b255ac1155c194360caa9a33b182a18c1146d1af89e8e28e1b18d3b3792d28f5f2962c5218dd0e0a20b3911193cb4a1c85ba514a594b93b0418383a381464ba3a239fa584ed34c1446772d8c847a7445a8da627ac114b3f820a7ac193a4ca709dcb435d2cfe9f1052165a90a8c6891228e762bf3b3d8c18da7592bd)
(br 96
(k 6 8 0x55ab424d5a1a6b52b4f34b13a1e49cb255b3d06584f49e96935a869cf54e9506322d1e34d4e2d556b1)
(br 90
(k 8 13 0x1567909a955379c86ea8e9acee5ad112d25a8d34e8e2c22c2559cb466a08d3da9c9f206ab64ac41016ececf223214356cee5b0115611cb195676dd11a3fb2da21acab1272772d80b241e8e64b67693b452a27c08edd9d996a326a64aad636725a13ec90a695b2d68a34d38dc1424cf251c2ad1f3558828d63475e856a3493ac2569fc50d26126232e91b7d51c624a8e049ccb4cb1ccd5a2202932a28d34c588938089cb4456c04fe09549c05a66d13e2723d49d2649c3c9fcd355e2c04bc195f9d9ad3e1ac3d12b27498e5934b)
(k 7 11 0x69af41a6bdc683f8aabdb28c90a358b766a27a649a61ba4ba1af60b3909515b01648dd414ab20a51ab5a228c951116ea0a8b588b10955590556962c94285198ead169276c756b2458b74a7a4e116a358d4f49e960b1c1d543fd9676bd3ccb41d962146a2ac5560f268ab418d8e47ac41e4952c4da13d9aa0a793faad929d))))))
(br 147
(br 72
(k 8 12 0x13b2b6a5a76932775910a98b246088124ca5b4449858aacd123ea663b256a166588b3b1a72d312149ad45484aa3d3a51b257b2527ab193d80901252b188b1173780cf5421e49e9ac3c96718cd701558a9cdc0ce9350ac6d35e892a03215ab54b1812b4547ad602408852a41550aad2c414337a2c676e75b1473b9caf6b22f49ca4ab18882ac853d143284aa8da7a2f485aedd4446a246cced748da5673650ab8f91b47c9592dd)
(br 67
(k 8 13 0x15b516722b6790a39ca7542dd04ab4e7250c7d14569a85aa16750cb55ac110b1ec9e0a3379432d1759089dd665a4b6c6dd568256b645cb416d0ba9916d3242378a125622acb7672bd14228426d1b9a93192a74af89b69a555226c28d3aa125a214a125a26d0a50e552a54e4a16e6aa96e8a324c24c4ee5b67a592c20367968a911e4eecf2da5828dba214c1cd65b67175b48a9b9abf53ad96cbd94b5ecc71b13a608a1af93b24285152a16e89dac78f13b13bc09343a9e4fe1e547679689698cb191fa58c147d4e4a9b5691b1ec2daa61465b1ec9e152ad29c2b4f2a31d8ad0c68f4287b4add4297ad0c68f9ea1a276286b76796d942b2afb374b3186996c7ba9c957ac9)
(k 8 12 0x830a9c955604a8db63c795b4eecf6908510a7946b1e5aad276b18c60753c9494a9fc478f2a3b3880a62791313cd9427aca51a1451cd58e127532422435331e3e4d13a174a363a3ca4a5a8f98e4a25ab2a6a7905493b692b685cb55aa313a445521341f6d29360a561ac910a0c6ab13d45a85820379e4fea113aab56b54549350a73ad64286b24c959409fcac9a55a167adc448887950c04ad58858847cb55a790d290956850812855a558a158a7426b8126a8f9d892cf4a196aa592dd)))
(br 152
(k 8 12 0x96aa49c8a5ac725968832ac8892596aa61a9d1512a6364967246c32cc7aebb13cc16422375f59c8dc053704154aea4871f6d05b0493adc45ae0a69548639a53aa70c73caea28ca5aa64b4196ab45142ac85424e84dd42ad54b542bac90fabaac434e9b215a8a6838c7ea21f6722d642c982903242c916d8895590b4c0d381d1e8b19093548a921654c6c9d6482d6967d296909628969c94a28afd2d0b9c8615942690bb2a84cc8f2ad21652f0e3c8b3698a592c5897d168990c157a4dd050a5a864247b4c828aad4c41af447ea2ad90ad5aa91)
(k 7 10 0x2d2b38358f28d63cb4a58a5b1eaa4cc9f182c715331d835592b248c956296a18d81fd535510a9f2b65a28455a4582d5057eab6311e9d928a8c666624a4666651b24223671dd3a32499877368ca9f54ac44e83d94b35a7d524955ac796837ab409e931191a4d6c9639391937156d2c2bf8f278b5b1e913bac636dd)))))))
(br 133
(br 147
(br 100
(br 77
(br 175
(k 7 12 0xc14c5ab3d0d9138a39f8c60ea79080d94f25b0f263638a331c4ae544491f75179b39419ed95ba1ae79255aa4fc47d24a5cc4b69b5a48b6dc663675acb42958e3542db5d073a396d2c4c65b3d3c89cd241bd8288cb52a12c6f2ca5a945470d0911ed463188f29c25ab1a48ac8f6a3a0a7a77c78a5d7575634d930657696baa946ba3ea62832d14aad87d15ad79e83fab4b518e967928d8f25)
(k 8 11 0x4ec3be1c1e4be1e4588f2a927e9533aac18cb65c4750f263a582d97c7f55e9c66cabb483faaece19c868793fd9c2e88696a4b3cb1e9620cab05a8c67963d2f4e59c4fcea832ceabc78fc4eca9a0c29393b3993a9aaed210da4aac135434f27f16a524958699d576706c96a7524b3b258c15c4c6c7a5ddc588a5ab6e21b2ad9d8b512a3b82d6832db89d4296a523e4a255696e93f1655696b6796ced462d49509525a79b396c4085b4a85aa54762cad5434c630ecbc950da982d72e4370e671355aa777f9fd2d566f))
(br 107
(k 7 11 0xdead1ecc5a4210aad5898c09d2967a7913a955e8057a5af54a792c58e930244a93393a950ce6a9398694b929e4338afc94cfcf4f263bd90d63c2a48614c4a98ebe8f096a54796a879869bece2544a96223e43251394ac36a6ab)
(br 82
(k 8 13 0xbd2ba5684b6be4b0ea7b1754b64a63588bd2c526c7096b0460dd52a0307072d3a97a570bd91ddc508c79697a67c96274f609d3f9824d0bd60a54aea1a989e4c75f9e83a8c777047cb4e62d4f631d7d62a725a21a63cf886d74b3e6cad0912b97b092633fa0e964348fa1a830bdbdcc4ad9e8a92452aab0b64950111f2d2583172dafa3caf9ec23e5a6f0d8c18b2a772ddc8ccaf92d63e7c5c89d92a1a0ef254365ab53a89ea0c7b12543696931062935f16b412c95b1febb2d5e829a3c154a89bc275310620d1e2fcfd56a3)
(k 7 11 0x4846e9aa98cf43c8bd9ca7a17aa3276a58a5e1cc6506a6ab8f853956b524234546bd988b115c6317aa31ba34cc131aac5a8a35eb1d1f250a727a304b5a5aacf20acaa7739caad2a2acd9103692b254d7d470d25a588d318c92dc4bd908912c424459e5ab537a55561015acd468c9431c37d9c374ad4284f1dd6a21c08bd1bcab688ad2ca59eeab59fcb546b9))))
(br 94
(br 107
(k 7 11 0x1dc013a5d4c909df4e3f14a515621632db3a421673be2c594ef639ee3c908d3a2d53a595c498b124e4657c4f65a572462947196a4d42c70157bd98c7e8391824ea63f1278f69abc69c7e52ca5d4cae4f49ed04b3cb71e17c5ee7a5725a48a554a4b62219caf98c86d4e46ab)
(k 8 13 0x274da8729c03ed4c7792a1e224b45765a21db2dd2d54aa316a28cb569abc0edaa5aa825cc86a7ab990da5e84a0ae78f698d528ad388814287a2d2c69a62286bb3d9186eaa428da66ec445a96721a4464b4b2d250cf5a693b1a446e82464b4110d59d5657cb526087a5aacdd10e3443471aab2870a08b55a1c525a298e373f2d528a4857a2cc7a5cb44a582a094f56e42297655d59f31ee22bf2dc6cf646ad29292852e25250c752cb5462d428a872452652b4c51c345a8b11f8c0a8d4a08b51b4d0f2dba8d30b169a4e4218ea52ac4fd5b5752d4995f52b4c5598e065ce9f41f5221f54aa1adc8e7b39))
(br 90
(k 7 10 0x25ad151a94a58939282a6ab91d2e1a3434b2c6c69113f1e521345564d46b0f2ab2e3216aab424b2124ab160820d4aa313f96856eeb2d52ac5a33914b908810de52d15ba2bf45147410a5bca634b9286f10226d273f09fb055eb1053b0494b1d6215b59e762728194b4546a5968af37451d0425259d56d15181f8df5b58cb49d863a6c9fabd325b45def298d4c98cfc1bd736755d2e6b01)
(k 8 13 0x50a8c43aac14669a965b250ab9694a29602dd0d79690d50856cb486a85b228a910a7808366b6a31256c86f47ca1969e55aa56eb1c6b90135e5a0a94684a946a535d572d56896a94910ab9698ead6e818d22a726c34c969bd5e244a907e56cb556951a6116ab2a55a374a8a8ad348a1c9a88644535368d79185088d57c05a66ec85aab916d6383655e11658ca46363a34638f243a854a2b68714b43843d96db670874580da3bb2a1ecf57558c70a9a1eae10ea9c7e42968bdde4bddfe96ab0c7d5d5e2b58e47c1f51f45a1d562442b293ab9233935da6a592831d5a21d429193910e9369a943594b296489e426b4b4594bb3a1ca583e922859edc55a29672ab8689ea9cac90d888286ba35aac86a7aa769dc4484b6cd53db389114228436d4ca2a2d0e116875caacce91e4f542a769c042bd1a24c4a98ca191b5daac1))))
(br 107
(br 150
(br 94
(br 79
(br 207
(k 7 10 0x4322c31aac0f27b18c86458516b68b2d36341d1c526aea1a621fc319e4c92ac5095f55d574514950eafab218b12143c992359575590f27230b99893da2868a2c23517451164f51e5b4f32109335b1cca0fc8b095649ac174d20bb3d3c8c96884a8bb45b58afcc54a833f87f0f246a2c6b0d968a428330e0fe83b388b10520a3f20bab3fa0ebf3111a50885284b923c98a956b41d14974b)
(k 8 12 0xb1a0c22ebe55d0c516ae55f562acafcc72723079234965289548d2648d5610538db5310e34541d2c9e8828c752d7cab94945145afe4ca298f22235d7c6ca0ed363a384f623576accd882e1c872e66b23d8e76162a2d5c10c58a76afab10a2ad6209ec910eab131afaae6b21e4e462946cb24b8abf2309db6849a286b24d8e6509da289d0d67963838db4c9234a295f98a0db24b14a2ff23324d60ec9501c4f24bc3aff2349893294496bec9079c3aff23419fe978508e2bf9358e8e64e4609630f753bc8c2624b10a713ca2c64871469ac30f3126238c64da14a4b6c818798ebeeb230f3193fa0e976b))
(k 7 10 0x1570c62b85b59c8b43d1c21c43dfc2bd1c15e8fcb4594721ecf4b048f3f4724ed205b4f34b45d1c9d88ba3e3c96af08f21c21ca532d2c5950e594cf3bb388f94b430bea1cca1954b4b45aac1ef1e48d4b031e7e46a5c9448e0aa59c6be0af432d6528a1294af4b458712765b1572dc8c4154a508284ae650a15287e7fd3d2d26c7))
(br 100
(k 8 13 0x638d1b272331d7cab12aac8b1b1cae92f579e9a7666973b14b09fa3a975f5484e9e4506b29555c3418d7255d524d84d6976755b54364c109724cda18db2b104db1cea27cc6559e42747f4f93b18d8e230ea319b214a92cf435d2d8e39b69671256ca429f09289b3a9e5639ea421d425c8f3a9ae96c7a084f4c657d2ec72b224759318918fc4947e6b0a4c8eb263af8a59ad563374b9da7eaead06cdb52e1b44d9267952898c953a18f314284b88f6384f53e7f27ac73cdb4092d7c968f6387316dcf98c3c9ad3f57568b398c3d93baba7d5705)
(k 8 11 0xad085ab9232ac3babcda12aaf6cc14458469e42684d42c153e0e68508582a7c11a6d2468582a4d6208d3aa4aad29682a9411ad113b52c960a25d5ab16cb1c31c63c8c9f2c9472228093a1256297468a90c618d6213a7304d11cda634fa5c44898935161955742aad5a2848d152908631ed2a1344eece630a552cb6b474726a2d0e970632968b4a811ca5a5a2d0eab6aae42da736384f6ae414b88b1233184598d8e8d063b697231e7a9712e0c79198ebe51c58e8e25e968b43a772527a9484bd2c24e976743c354a284a38de31916af14a5486f2ae87458b6d0d3b31a5daac1)))
(br 144
(k 8 14 0x52ca9a8e2a71fa0847cf2aba5b2410a7d0fab1131428f2ad64c140634aabe7a0faa2cf63228450c649e831cf443d363297286606960c73d25646ab5c8ad06556a6c989519a89894ba799c48891a79e67aab64b548c82be8b23558790634a84fd6c4fe3cfaaf2da28e27e96af41c645c841a968b4fa84a58a1498652553ec90c609b9367c25587a9c8c286cb4b49b4ca5891c88a9d2e7252e9e8897534c5b52a7964854b4c4f9e46aabca58c61e4a7abd3f9f15bbd98f2b6c7ddea66791aae7a0a7aa67955b2433eaf69d1c34ca9aaca98a92a73969df5262bc7934e8e2a6ab30e9f64d2e4a2634b50ca59659ca86c914fa0818443d4d16aba189c8c390f7d98d4c92d0696931559c87929642aae8654c5d54ba7a0ca1db6632309193122507754f8989e449a0c92a624d2639f57d1e0abd)
(k 8 14 0xc62bd0615343a4da6c109ec8ebe5749d9d8319e556c91825586384e8f34b4f92c6c8b149d4c57d833d64ab42be524d92ae97250c629ea5ded571f64c3407baf91e9d9293b1312546c9f53ab113aad091275560ab509269d56c8d93052961161653caad931f0ca5ed2a322a5d4d7b31d4a988584faa51222ef5b51ef695b685eda75b32ac3a5433f772bb87ada868b239e8add542ac93add0c17babaa663578488c62dded535584eacb3d2be2acafbbd268a5ed8164454eee50ebf4998c8e0a4f54b01b4f381a5a7c2d353a584397b3cd2d4a54d570919e93158decb4aa64c424e153f4b91aac318b084fb46da9d1f6962467ac92ba98a8e116ab14745945a9a4e96d303e9c5412c5b20e21b5627d129a0a941dc47d4d8f313c863a4c91893a5e7c499754f69615649a747218ea5a4c7d3893464a466748c164abd)))
(br 92
(br 150
(br 152
(k 7 12 0x27c5ee3427d7b451aa2bd7a0b3d368ed51922be8ebd27c84294853455a24634e8e196145693f9f5e96351daa870856489f0a0d9c4ef1621c093b52d67689219fb256a2acb5276aca972552841d8cc088568818b254b9f286326960d34292e8f855ea8c19285248c227d7a21453b2442aad5ab1)
(k 8 14 0x9ecfc6aabeb3d2c4d8a139921285ba0ca6d21caf5e8b1282a914658b1c9fb2ec69f0bc9719ea85aa125286437959d7a2945794ed52f2166ce50af4ea1536332d3f4707529457aad6b011473e8c963e3e14b4714626c9d63a7c17440956a342b25ba25487095a690e27eb8abca73ad1c42b25aa2ac91a1426e7e51e376727e3054eb3852b06da9e94716290983792064a7d10a30460e0d4a6a99210ec155c7d5b591425a9674fec62f8b514628d6a344cbd8dfc07751b743e823a054751ad5a22f5976304bd8d4a5885eb7546c74f82944fb4546b58089f2944b85f558b50d15ad8d3e951bab10dd4296a0b36713f4368a7e1652552a8d9212e2d53e63d9c5886f51859d0ec15294359e6b2914a63f02604528c7793ec955b3b))
(k 8 13 0x5acbed1d7b3d07d9d8a2a55aa0afcba8d6b351aa9e85ab266b1f06ac64dda28bd28add518489bb4558ca46a834daaafd193e4d6ce083539314d5a6d5ac813f3b5acd48fc952a1bb4558c6c2ae824657b49456a9b356a8d5495356e82d682dd169b2aea0bda190b756e94717188ad74b28f236acf4228cb3255a15b4b48daa1a7470ab4bb25bb3506498e3f25a78264a5c04c99aad410ac992af4539195793d2f4ba52c41c650ed59884f696d512e5091b5eb745e8bd6ea7c5cd4b1424655f4d6a88c89169cc48c8af699ba7d13e2450ea15ed1c9a9470af6998155d2c55c13f16af3e845934c0cfd43196ac068b21))
(br 87
(br 162
(k 8 14 0xbb901379de0a0b34724b5514209e8daec0642d51594b8b11632d5a891d661a46d01142b10b69f636a52462367d4b54a51c19d434155d1a9f82b2c20d52105243254f5067d15695489210969f662869315ace24e547337551fd2c226924b52386c1411196d552a17188cb61a8d07506744a0d2605918486834fad5b22ee27a71a3aa4134710cea4ddc92d1cc69113f090c968f534995343a24338ea091ce6ee630d68748a542d4854990e0e21ad1293111a5953a3a1d5251c931314f4bdc968e632f63baa68748a0da6bd2824065a2554b202968ab92c856a4642468f4a979a584696b4790c9448d1e13917bced1cfb230919f4c78b2484e379a3c65064e5573d5e827f1913f50cb5076304a917259693f11a4f44fe7b7941af63347090a353d8cc05aa48c4b68e496734b020d7b4796cf61ac1)
(br 157
(k 8 13 0x13517a2629168c1431f01187202ab5ab4455af60b2916d60955255aa098db56ad182c648f852af4518d1aa8d123ec1a5ad64a2f60b39060b56322f53517baaa6ab109adfe7e13535b453f4b5a88086f4ab2c29a956c8529bc93037e2cd69f5ab44a594731926bd82c6c8288d4fc56a0a9f658950dead2ac50956a51254060ab101be4ab114a774fe025687d14260cfa272fe5d6321dc409ae4a415e53eb5688569f43edfd472e680e3c0a5c06dab58ccfd824c44f94ba3c64a39268d14b2965b49ad44faad7b2d)
(br 167
(k 8 13 0x828bdaf5a65642d58335a5c94304a5af5565d56b1f296183391265554a915581a624cab15627c793ed15a856e3c9f5ec16533f14b989395645c6629c8acdfe7f4b868d914ba0b045ed7ad30a5b453eb592827e82cb1b22533f12252e829f5ab44a095d3665227e28e87bdb4e72bd82c6c27e0a4d480aab31534ad6a88094192ad488a0291b558212b552222b467d16a5b56461f43c92351d229569cf48896a2ab4769c94644aa504b997b69d1e4a494830e2d59893156c157b21)
(k 8 12 0x4b60a15b91153a3c9420526a715da5c0642d516a868a596b2caca0a4156228c27e8e25b6d5267f050ab2328da5a83b6882dc4aba49872ae4b4b5ab444f505486a627b234149eae28ccb434ed6b78d31a434e7b19bdc868e1135524a82ce4b6a72990b5416e2c38d9908872d6146b5a0d17470d941ad61b283c3a7e5a4b2d62936f5dee220e331ba597d5ac58c69dad2615a4f56b41a4c7fa716b105b1a4d06121ced55578f1052d696558d941a7c2324ba591969d1e7ebd))))
(br 82
(br 162
(k 8 13 0xa1376bf3d0dd6384c53e835ec14a0a0b0117a60860ca67e146142b16cb1c92a1a98a2250af53e262bd1635ea0c2a5ba3658e16b312857a9faa882ad43aa76c122248e7a060e150e59328b3c445e5833d1252ca8c96bda38dd1bac7306032d13b58d8e31e02142bd4f8dd20c9f06eb2cc7488bd4fd54122b16590563c0420ab5658dd2c58e4ec87094a7e0b635ef5cee4942ce7765a0c9f12a2f60a375635513a3065a09158b2c54b1dbb01ca8dd20ab531c41922c146c6c4158e095a096b2560895060b4cb592d2c2da92d2da6182652ee43a86473d069cc64624414355587826113e31ebe586ee778dc157b39)
(br 152
(br 150
(k 8 12 0x5a94caf8b19de1c5895a50b1cd518e27cab2c628c92d8d3f055a84149dad53e5304fad6760daad82e1d62d12b250d4b5184d94e790a7c3ac4b699652e4aa31624f463ac71631d3663af862d4662eb257697250971b9d8c6cf49fa8d5652c6ae9613eb3cf73e7f33a808afa7691eac964ec3da7c50d3fafa9ceeb524a524f624673b693f53b1c101348d3ced8e8e166b25b4a3a9725afa8e0ac90419424b4ed3e24c9f6383fe3414b4fe7cfe196a1639e67a0c7afe2d3b0a5b1d2616a2bf4b3fc353f63828a3947af8bf8b187af815d0669328a3a0c419a4a5e1c9609fafd2cff6315657d4b92ced462ac4f9fd0ebd)
(k 7 12 0x13535416dc3956c9a8c1482ca432427e4abda58bd438c902b6eac96cc95631b16da5a3e3161fc7d12c5597eee7921e46297118697757caf84edd4a6b10532a67913bafa8d93590b5688d32ac224f2b55e8277533c89d94d47910933c95617a5351ddd934b928bbd25472eaacb1b3b03cad51258585674a3df53abd27a2eea3d844398d2a48fbbd4c67d814ea7b5f5ec8e0b39))
(br 150
(br 141
(k 6 9 0x1dc2d4ee2d4ac93643b66cecb059c47cfb24fe20b010e64982b58b456a32c80a4ac92f5b29f2aa55525ac8c398cc1588d10c3d7f16bcc960ac7)
(k 8 14 0x4aaac9c84fcf463d5542554a58a1aea8f3d64af42c53e5e67a13ed90814fa8cc3b1eaa57c4fd6c5ed9c4f58e0de4fd9d478708e11cab648c2a8d7a13f8763d5f1610e4fac4bd1836497ad931f4edd2f255579ae95f575872ab63c79791799ed7c2c6a0a7ef357139ab8c13e888a8eaa0bd51c46f35d0c9ac91e051e6f0f5f55ef2376a32c431f0f59aae3f8615dbcd7c1f6b61f555aee1c3753e25cbcd7d8e4e43524b64833e47af92ea34fde70a504b6aff591825589f4bde71f57c595718f4b202350c7aba3f3325142346721bac70dd0f6a1afaf458946414a316a82e86be28cc7ac4ded14f8a3302346a285162d9071156d15186898f5b589546c95527add6397a791620c65092ec79eb055a156a305b563395ab4459d3d56b060329))
(k 8 13 0xad15164aab350b16e8b6ad4bf95fb1b1c56af60b29050d557a9a8a5b04a09622aa8fdb696b529654cb12751e31ab6d2e3e2b4a096279aab242c5925ec164b390a5ad66a26caaac411b5da592a0a78d58b264a13558b2cc76e85ab445ecafcfe72c902e814d1a2b4986f39ad5a25746cabb2517a52561d592511f49ca8ce9f4a1bfce5929f2726c9671dd6acb0d1aea720a931785aad046886cd568227c3856d4539348d12b41f53e569a26d126a13fb1e0b1b))))
(br 77
(br 157
(k 8 12 0x2af1ea3c1496851cdf2d5a8a292ab1829291564fd672844f963b6b0e7d58cb48285a9226f58c6dbacb046cb55a0ad82c6c9496314e2a67b5f0795a9534b96a7dbac70c6aae5a13555d2c929394065ab15a8ab6ab040fab51313191e9d18e518a3636a6ad929054d4b39aa5b4b6cc51982c7e7e15636562dd1aa2ce404eaa3182b10c4dc602bad2d6b190c3a96c7af95f61cb6b17313c8a5d7d1e2ea5c6b38752eab2596846ab45a8a96e896ad53e096ad24ab51250732d5aa7cf34b13f15b551a8caad51a9504fad65a245bab115231ace2b53e374b50d261c96ad639770c72dd7c9753c1636c9)
(k 8 13 0x13f2d12d58ad456b1c24e0a13faa880a4e0b5355b5428ebe548489e5562934b1b29c97190c9452e4a096c73a8cb5653d5d525a089f9d54f2d5684b5635f092c86a6ab24a2ad5f96e2c9091b8693f52ca59211ae54baa42a59dc5393f1dceaa396dc56a25b212ba9e890d9cd6ab6a85b4718fd4454ec6a5ce41fc56aa453a74b885c4f36d20ad61a147b19ec1f96b6d8fcb49f93f70c464fca7c798fb694b51e5a52d8b28c61cb6cff1f5356c860ac9))
(k 8 12 0x16b504a8a8b052966a82ad9263d460b1f0a8b260a13db1d157b19064d2d7a17b752474b5a959192192b5125a790ebd4f8b50c9bb877b19ad8f4b8685e90e9329dab1b0a494992c15925681d64b4b14986c156a19288d2c2d5915894710ebbc8c5d61a5d56d4eb26972515588850d147591cf45de922bf2351c91b1c2253ac992c157b3920a59465a968cd1462c574fb4f65d544195516ac7112c9b6c14a5844d4d9234e8f255e8ab4f42acfa29e9a54d5ab50835094b5552355af5ab21)))))))
(br 145
(br 144
(br 110
(br 132
(k 6 9 0x152cb0ca50ceac725a50843d157213ea965aac0ab54d555e15ea9968415cb5450ea24a86cd0c27d85a1a1450cead5ae8c2adb43968a9283510c6a88ad6cd0eaac9)
(br 142
(k 8 13 0x5850f4b0196b169ce6c216baccdca888524e9af0cc63c9374d6d74fce9f4546222f4649275ea1c49d7aafb09734442f72b2d24f8b0a8dae6b9da7a3c58a7aa381a6b13ed14b5d644d4fb539b8a8a6b6b26a2e4bde18b6cdd35b59f45ea3e9f7916f2df4f4b6a215e2f31148af424e7a5ee6eb1698b119657d8457ab66b550c909f64a1c1574f5393eb99682b576876c8711637913e891564fa54bcab428a71bc979cea72225791165aac6c27d0ace7d1633e8b5890a2c68ab90acaaaad5d97b3163f85dded1a8b2f71b5386b0f2bb177bc88da3a2d3e2f37713e5e5174f1176f55a1d7b43)
(k 8 12 0x50b2c5557a554bd54db45d95513e7d65d445657602c4ab79bfaaa9f65cd45e92631aa6d30a9a4cab698872ac2a53ed9047aad52d55d88b2526f0bb4e6fa2ec8a8714ba9aac41552234c3f2c561b4a126aa9bea7d961c4bcaaa56e3620c4f9ac31c6ef6a9063a3847aa57617c9348b4c3e88510e8f5d844de47d2353da3c657b450d5a188543a5a9a827d7b4321c50d7a88cf4b6aa227d47a1cb4a19422859228579bfcd69e0aa50af42f53f7109169a8650aec29c9f2857b47a2ae45e89eaf71a122ba847abccea7a91a2af6722c4ab17a286bd318a2a2d56910c6af0d95897511ea1d157a875d951087684eaa8dd46ccf450cd59327)))
(br 106
(k 8 12 0x594ae93d64976645375ecc46c8bb28675968ab2ed5a15abb326630923224ebd56859e9c20e637712aab27d7634c6068b19119a285ec645654da6931058ca7e8e156952b4568ad28a9546d442aeb23e8ad84a633528a989422f45dcc6bb4ab4c63e7aada6319aaabc56856d6c54a0c54a55560b3498b355d334b6085984aacd260f3192326b4fd2c4fd6c1e54227a9556e862b73d9393d0e2af8caad7a08c92aa94198c13d4adecc6ab5db5c1514a73b5db085da8e2f4a3cb43b9d14f9699496ab6f2135bfa8f4f49c2acc624eab948ab5db5e7a232968d79e98c29f35ae8add0c9ad3e5a4b4bfd967b2913ebd2e828f45bec64b4ac253ed6156d75dcf52ab9)
(br 94
(br 142
(k 7 10 0x554aacdc54eeb3d0bd956aa5568a52d3732c6b92d28f65829c6624dc499453ecf52a254559b498a4572d326e08dbcd157253c586cb4b9ec9cbdaeac794fa385f21ede1ae754142aea62448746d555a0fab52de35ef3059896d175568faa716108b91ba88b2ef1e959e9610c634d165ac6355dd45e53d46d157343)
(k 8 13 0xb360a55af5514fbacc42ee621af450d7a2cc57343171a288d569a656cbf90f4b1a65694b98e7dae5d4a1acaa29b4a2aa5736d0a5c658e6985b662d35784a55618d776d0ff5b16256e722da7198b4ca5a8ea1c65af05095b696d16bbad0d72046a45a67d33a16baad6d656758319050d76e234e8eb9a28852ab9908cb2d43451a6af145b58b298e8eb9988aaddc2aeb62af1f450a7cb68b6d0ad96cbb509874b496aa5574314bb2c643e8a29f6da15745286b62ad722b7770f6558addd73e551aca7a8b474ab4dae29761050a4eb656e865854fc7dd42b777ce94fc7d14bd849e2e9e33f6d586965fd9d23ca10bde1cded7add964f3d))
(k 8 15 0x1430ea65a7c50c049469d69e1d6fe58cd453c8755d5612c115b0ea58cd6aa2c4639d6da56cab6bb24596a218e850c91aeab3add68656455d3c66e862adaf6d9aae49e88d17743aa84b556d72a2065a7de5319ab2d721c4aa8e28d042d3d35b29650aa0b3a7cb4eb35b686a6db4f19642a4432ea687aaaad824b4cb1973d04f9fcfa6bd546589f46caaa8e03fa7e9663a7b2f0687025a7d5349caa087b2d4c42a7cfe32d2d0a8d94ca8531aad931d0abaa84fdfcc95c814f2eb1d3e55ae65a132c11920c955965489fc6ca36aaad0649f4fe2cb5369cc44b4cb2342acded3b59315dae63ab52aa065aa7654b66215a63a19515949569c7412d9aa328555816eb67f56b5d9305))))
(br 130
(br 150
(br 107
(k 8 12 0xfe794c452cf21b56228449576b114b4f89e9e6622cc3c95b3da7d427faf94916d51692b128451e9331a184e69238cc4248954e87736ac5a6bd03c8d74b4f87f4ee866980e64b1ad3e712766356824d5c4b9354f9b49ab1d621254c6ae4d4da9f55b242b2b6da55a0e369a18ab16d58b1d1a16c17663d1b1e4fd5c34d435e8b4b1b9d5894959d1412c5b14a58a36a22a24d2b6a4ac66ac7428bb31c5d838ac58f6d50c15e559c7620eeb192b4cdad11420d14faf4bb468a1524d1a1834562714e6a2d9)
(k 8 13 0x3243646caf4e22a2b556b44648c9638d35acc42d2b12d2c9366920fec9988364795e9c4ad68a1c508b8d25b2026d245e51abfc350a9f688324952b73e5469f4916a3895ad18e844b4c69b444295213a494e55118e4feac9613fa30ff8d2a33314bb6b1e7a5454310f5f3bb266228731364c093da89510ff6d1538f98b24576f2b6aa221686324ad9ab4676a513e5d9aab689ea1a9f2ec43576a3b54a3a3a1e55ad1a884298c7110abb17fa7ab66a2621dc9558af4215768eb45a6af))
(br 156
(br 94
(k 8 11 0x8d9f49e84b48cc42ecc64c4971d1422eccb989318ea1c2639946cfb3b038a7d3a5855b4f49dac95b61cfad713b4c54a554646ab3b18f31bdaa45844e8a113a71b0ced315287d4f531292645ba9110ea2a62589492a6dd4898c4889f6e86e98db2718e89d262559c45d8e35b0f2ad8d9089bd98c48ac6ea13b59956714ed25af4312229291578950e3591629d04e95ba2a56922e25df22959e87152e4a916b86352a790bda93613c9c4275aea296ab12ca9e8c5964719285955fe3a5692918e9332f76532c35d3a2bcfa0bddd522872bd13252aec89962f765a49c662d3)
(k 8 11 0x9a952c72aacb196af1524d4a9578a91527763cec639231d11da885453eaf5489d966a51bb512a58e374237592365851d45d0c3752351529fc295ba37676a95db644eb1a6ac509deba50c2c53b350b138aa5ba2b2af8891eaea9d15a9ea96621a69d1a64f5224eaac9d86b24d3aad6b9811af610f24ecc4b09ae526622929138d4427d221dd532929d8792eeca9f3f89ddec54692910bb6eb64c74316a658a19ae95a4b4e3ac9))
(br 141
(k 8 13 0x2a40d2d1a88dd6cca4a8cd4869420d399a24a4ca6e2b085ed545e91b496c89110e18f555488763e86bb6e97f20c17a631c412d4e8d42a7c2356a0e28d5997a9168d14a88d3928a8d1c27ea33394834d44b6aaaa9048e04aaac553254d41ab47a8c6676344b6af46888cb448caf6fe9f09f1a3299d89f998546f73bbba9e9bd544cd4b4393e21a63bbaec1bb6d54a322f4345a627cd52f633772ab7bb496108ce66eebdcecb0a9f8f468375220c6dd54db4aab4c2f71e5ecc617a5a922d14fc66ff47a2abc514c0ae2d9145afa366e1b2c0ac2586f26147d1b37946d7c649a21bad91222d4fad1468aab24ff519d82c2d15ad74292b3276a4ad5a216a525229f64d441dd7a5849168d14a89492e2a8a9e1a2f453aedba29c59a4c52d1a9f68b66871d)
(k 8 11 0x2f64a43692d3232171bbd25a74521aaab1b5115d92a7ac484ed766a153554d46496baacf6a234c2d73d64d4662274659b21f5a3512b25d9536582257659a457ad3a2a942ccc64f8aba7d9654ca8a7d561a3519884f5b25a4692ad7b7b4d51908cb54d15d86cb2cd1aa88da3d467604ba586355b4ca88cb5f549bfa7c374cb54868dfe3234463cbea4a45a7550d669a3205e98cbf199d89f65d1c63c3376fc79dd0e106b7c344349a3450651c6b1230d4adecb33197d123494faee8aaf))))
(br 158
(br 147
(br 94
(br 67
(k 7 11 0x52c1deb61831d0c6ad9d8ad45a9c086a0efe63a5831863bdd2d5b2d8bd98cd645abcba91d19d82032d95827915b292723ea9516ab1229890d50d822ef3110d21b83a5abd3b143b2a76286ddba90d50d837b31943060e7cd986d6c3755d47a63a3183a19ab4eebf8f3b86eab486a5516bb)
(br 55
(k 6 9 0x13117fa2d74d915d52e8214157cb71a3649bb06e2ad14357ef62ac63956a52beb73908cd15823055a2cdb31d01e49dbdaaebe15659d7c35dee762bd7b31eb61acab31c608c3a66953c8a152ace96d7)
(k 8 12 0xb0a9e1769112245976afa58579774b1fe9cbd8915d88e943b8d96962ba8d4645c4c1b2ac31d9dddc25a4b6385293cc7bd83ea5a8b0eeb3a581837b16d1ab32f6a79d9310b3107313f8b33ba444ec20d82254f37b3fb5d775f29e2ba1e4afbb96e7667c60d8fa70c745ddeb61ae1fe9c56a3a0ee9163dde969314f0d75dd6c56d763fd3961574c5d3f1e25bab1af7b22c9d82c2796b9fef6b313152a9c50a62285ae6844adc53148aeebe7b060a4419c7f489e4952964ef4e575490c10cfbfa1d941ae8aaeceeee23c488913c9febe63bd89118d5ee961ff3e790b92bcda4c4ad48ac5160ce5694353daf8f1aa0961acfe0f3c533a45837711e1226b3fd7d66ab)))
(k 8 13 0xbb18eb90216cb69558d9116c752b0452d8ec903f648bb1af491573b609b2544a192615e51677893eb04a89822775130712b91624ed82d95284eea2c92ca5454ad9022f4a4eeeaa546863ced922145a6f73b52556c156c74594f22357628a8d1ae53a546391d4589698d76a526a568bdb3e8b528af0b318e9291358850fa8b43aad820ab49b040c7a5a4d834912ad91714a8b8e34b8b1d4b2d64c3450ca1116a50a2a14a145aac18d4ad95d87911d2b739a88a13ca958e15b3d8479eca195d4798e76a71a3af98e17b53d0cc64b48f50d0ebb09dbdaad92dd02e4af31a34ac94a645230d08d598bb98d5e48e35760959da9c1e49531aec4aaad920ef8f15e060d26be9d98d777b09546850d2495608aea34955cacdaed5))
(br 150
(br 107
(k 8 12 0x3554555e1c0f33bc3864cee9e2d74f0b33793f87a185e9e45eacc2b49d5c8b903de7d93112857a9faf9fc5a6b656e8a141646d2b9a781714aab6778716b2d6b4b56774fa893b1ec445516ae642ed9352f0a28abb64cb8d2ed628a2b1565bcfaf6be1e46128a368ad5c58eb12ba52e9216d8e56d3b2ef1ec1b6a344994b4b98756c59d2cb62676b0bd4fd2cd663c52831ebf874698d7606d5ea7cb355aa41fd66868cfe3c0ff5fb5a662fe6fa5acd7ad3)
(br 92
(k 7 10 0x8891f2a6da446be14259aeda77f0cfced45af989575ba214a1888cc6be54a7d7a254296bf2515f5b458e1cfa162c7a1cec429533156dc46aa9e50e76182b3171bed7c21e622faa4588bbbe8bd4eb4e8b47)
(k 8 13 0x1fc2acf21c4559fc922a4a19e61ac91b2d50d31a65fc5943a78a7d7c53d0cf215fd187f2ae1455e7d0ebd106045e3da6c120e8e31ca790ebd4f8bf898db6de5bf66870c6949315e9514a86332d0e58d3d77451514f82f6be9f3d9562ccafb1cb62b4b31555aea2afb1ce65d56b51d7f18dc1a8e2ceff6d54423d5a5984f5d9790ff715e861716a2dc6da2babdccd7e965fd519994b054b758e52d7b71060b644695f32b8657e52c7b88c118230468d827fb8d7d51c6ab43652a3651a08d279ec2cd1a63af8d9284dd4faec63956634d919947976c73185459f259cc2a26325d2c5ee64a08a1d755fb8f0d3ec9c3cec21c636c85593edd658a7e3559608d512ab48c7d1e8ac1060e3e9e53ed22234fa2aa6da1538d13e2950ed915a528a96eb2c5161a18d5ac1a89453541768f54af5a6af)))
(br 156
(k 8 12 0x5ddf5822a4d36495ad71b26399634d5edd1421a6a1b8a2217d2a287750a1cfb0462edebd8a1a3b4d0e1222fb7ba3b4d5e2becb0cb50d14751a6af03edb5a617665ddc54a879f14bb696d32da6a1e14f22a543050a4596d343a9662223591827d2b62acc7431613e88350aa42aea61bcbb52d665fd771bf4ad1cbf95b4c6ee671496468e28450c468abba624dbdb4daebd17a3746493152b643c9774890ebdb7911ac8594f2bd0bdb49a5444f229592c13e87f68c64e54c1aeea9abe54d6fbaa96a22ac63aef4b048a572209d64db448b76cabd0326f6a50e2adb6813a6364ded2a15643aecc76ec7c5385da9dbad9a18912229d22219695222659f54ac1122dd087af81c4f2a5988b2d2c5995f7ba3af5a71d)
(k 8 14 0x69a32bd14ed50d9928aec96f62bac19a84ab25552e29ab76a21077b34d519885da745db044e983891ba376e2aad4429e68eef71488875db4e8aa50bd60814b5d15643d15a6bd14f2f7773183cacd3ed518f4397731b057634d350ad609b33b1195e90d5ec438bd4fc642cd7ad35dd16fe43446596dd0a9245a68caf6e21aa9adfca88c19ad3c17f1e182d52f633454c6aaaf0d32bb350bbb4cec4957745bf854da6a537454af6e2b92e22f457b58b916519ef65ecb3b4b04d9111bd8a9887bdaf5a621abd8cd16fe22269a6b7f21a4464a6990da8e2e9e26ac1244c2b3e367129aa942ed1a176996088faad930d0bb1ad321ac9f9d846d44a91e4545222a5926b55b54adb6e2b667b883790e4c5577b69886d14a5a835d8caf6eed7))))
(br 165
(br 67
(br 79
(k 8 12 0x18d395292add11a4750da89350589b66b2d2a3096eb2c4255a6bae4a1824a766a1ba374c74310d24cd427691365768d84856ae4b6a1b3519557f2e24d142ee86d9969251770d99b441727f12cc6659315d86304b31ae498a86bb0feab07f5c88925576a58e86cc244b53aab26a35d1a52aa61a316a1c742227f8ecb452a4a11ebb3c86c85c997773faec548feabcbc25ba214989fc3f8989fe763b0968312e2147f31b2c4a9513f8d9157af88d3fcb5ae0a1234fe550fe652d246a56126b266368853884b2e4feab56b24b4835ebb251ae57d16322a4235234526247686d98d8494f27d023749c1b2a656ef658ed0c306b4dee4aa99c87f24a6d2ae51557368a53faa4364491f8d9ae8d74751a56ca12f3114c4ff5f141b2b061498eb6545af8b9086d7abd0e5abd)
(br 169
(k 7 11 0x9a855b4d35528ab156d35ec9435c9aabe8a0bda2b4d5198c34515311837d2b4549a6bd928aaabdba594a887f69d8469d24544d352cc63b390b1258b1294588488ff5156a4d966bc9ade4476935155847465d270d64972ab6b8b9125548aaa4b6f9ab0418e6a0dd5298da6cb57c242f4961455edc51d5784d61a1530dc6b2451531c5dc4a4c755727)
(br 189
(br 93
(k 8 13 0x15246abc4ab24375524a95aa511f4e846a6b591baa95292513a5a553335ea0c6e91d4a8b4c755a294173655be868fc746c9a30d0ad118ca1fd56dd8490d0559c61ad11455eb764e8b262157256b86513ac923f694463a0a95ec942d3776ba630d998ad0e22b4ff1d2feb4c343fb7612119a1b74cd94929223cb8c1cfc74559a230622265b228b995d4a1a8ac15ec364e3b034cfe9aa949d8d398af64a182a5223318688f99598c949db748f995a1c76720c1be85c9fcc1aea94a3b2e11b77a18d93263f1d14a64c34a18852bda6277831fd92dd8485e9492ca86dd08491ccbb5e3773e23b2c74609b2529312c2bc9ba55d07455e895274a564c364e63)
(k 7 11 0x8e9828b14a304609936935b5c2a48ec9d7a0a530b0401f41a449a20cc2bd3182d32746506265babd35858b442552552b04bd45abc474ad9a8c19c8bd0c12f4b653339111226bae48695d938dd0e23fc76722ff3b0ff1f1bb1184b24475a220d4a1a4aa9274d6fe8556b0486813ad7b4c95522fe7f2a67228b0d2871d93af476ab))
(br 209
(br 69
(k 7 12 0x1dc966088e92c8e97d7a931a24d5820c152d5c53eaf7f63498a3f1d9684c6bebd292c10bd988609fc5fcfad38ee2e72ab23a49ca60dd58b4456b048ca4ebd23abc9a91d8485891f52c749a94f4751aad968b12b469a9469af672cb12556855d15276e81fedaa8cb63e14a3457ad398855b4428a8d609b217a5f24e3b6ea5449c8e55ab61abb)
(k 8 13 0x2c42a9a249c6ebd32c4c57a2f5062f4b629596af11f648a911e8fac5ba26a6ed5c6edbc1b87620d3165d7d275291901ea7496d325b5f1454b6f298c9d7abb0a28fea55e93109d1b9dd6208352b0446945938c18caf46e84cb457226b252b50d60945172d30a5b8a8b2718251e8b195e92d5e13123f911646eb10fead1ba308688d9a29342c92261528a29b248b7562af658576feafa32dd1224e94552c940ff255295a15f1fd4552cb428b6f69abf255ecc48e96d92898aaf6d5465b1f26293957054b24762125912b912ff1ca8a6b4f0a538abede29f0917aaf28a9a86ca8b714d66727bf85a6133521255e4f2dc1c357663))
(k 7 11 0x1734528a43450a95824c51d49d7a930a58e88ed14b96885bd3147e3b2d4e57a0e247d731d09a85b1954a7fcfb1aad60aac938d788c1f11d4e547cf939d796d46535cd91ede0bd5c88d27bfabc5694f515096e90935829572d31562e5a76f9889ca5b6f8f8bd51c25ba793e6c5292d5edbc57935848ad274d193dfe1abb)))))
(br 88
(br 142
(k 8 15 0x35a5c6589535abc468bd2f846b1eee9395e8b13b4e9825e86e1ae9d304b9639b2b306f528b52c3270d3b58b5378ad086ef71288365a271171a9b4d32293271a7472320b5b6cb52746953699bd7a93165af8d7c195f60c53ecb43544e28ca7c9c84fcb44d6129cda49ca137b368d32f4375a64646b5ed968a098b4d27a993e7d5a857ce4458c159c9d22ab09d46c69d1c4a1a69315aa1aee2b4de17a6f33aac50d7a64a7cda27db21352532d8e28a9d0a2a758f2d0da4ec257223ed10da6cb7469a3293af55e2a33b262d30dd5e965b8a934317256c24c5a9298a8739292a295109d5b6ef65a1c9d2250ca18f49509756b046ca220d94f8c7364ee8892eee21231e5aa288c3253ecba78599de4f5f1459aa4e1274958428f8349a5b5146cec6e88fd0c37cec5b4deafcb51a25d3169dc54a63)
(k 8 13 0xb69d44ee724fabc6c8750d9276c74698d4a4ccd931c1c4969f6b855a2c65a7c2753f3304ba16e2c75c8752bd6a0bb51f464fdb52715631c6094942a666caccde4fb5c5594531cde4fae57b2d135234d35788498c3797753cc75f14546a5a3248d27335b6ced4a25b5f2725b4609b61335568b5272a2b4c96ae4236da28f458c84c6726f1274769abc24d1a6989f5ecad4c556d75ec94276930bb24c9a952639da7d4a2ac2765a9f5c8554c61256ca4539a9ddc5e85ed15161535ed1527471458ca6a554bfd16722a44ecab3596a7d5edd))
(br 53
(br 79
(k 8 13 0x2d6bec905ad7e363765abd0bdcc96da88a1af637772ca3453196d3cccaa22b4bd1a292ad6362ff554c65b3b2da65831896496767f0653faa465942ab648cb09756b440feadbb825ab69e15b1d37676c934c245996a15f8dc757a292b50e2d549450d7a5445ad0e731d166274524aa32b746cb557709bb95110da8ccca8c74344a1b261a6ac269e153251255d8ab2edbb091518495f16b518dc7676911a26a85ab544ea8a4249d2493b5ab466a0550d5bacb0a2a0cddb6af55216a2d5aa5eddc4ed79a2dfc6a97a4e8dd2f5220bda2dfe9217a6ececf3338cabc3889d8c89d2451a4b4d51b255e5a2a4a207f8ece457f1628cb676ad152274ad34aad9215f250a95795d2ff454ec6492953390fe1c5475493113ad1afcb57ad7)
(br 89
(k 8 12 0x974342ecd225d5ed51254880aa4d469a6913f826b4d5ebd046b061a1945ab4e3a1953aabc4692daf82a91ac14cb5daa23222499255a6af09509a92868d155e3fa75a6095609fd1ad75e9bc3891d12b0d6094708c9d68e2d55aaf093d74ea4cb5daa50d190afbb8d737c9d7a9312518d826893912e60ab45b5a20e36d09acee732560c74fa23a670bd33b442937193a4a2749dce42da466937733c9e3ac14885153a292713395f4bb4403e3446e9d37af5aeab)
(k 8 13 0x17d22bb2de2668e2ff47498deaf16a14593af410648dfc464d3bfda57a4f578132ad3f9272645e9328321223b27569fd22bb0c19d5764c813523190a9418dc6e9a7390915de8a69c8f275eabcc623f3b49c4e9923242faecd30919207fa4e55691764c57a5fbb8bb99d7f9d8bb2eabd23ac193a4415daa273494ed1f64834ed2910ca0e26f47539b4a757ad717a60a4e13ac908f1fd921fd766984864a14bd088c25924757a5f11d9c8c92ee133b2ea5fd823046897d7727488b48a2aa52741af455d064a848a0cd78deeebb5798d577b)))
(br 74
(br 79
(k 7 9 0x5442ed4a1977d525732d1761734955c243565a4343665a8da8831aecd11bacb9a91d05e8ae37458cabc1c4ded70b551e5a2132507d92a5b65af9113743e868ad5271d067ed74faacb6a2292af0b592c6e321ae7f25b331553b973651baa11692d70699b44196aa5ad99a7d466b3b)
(br 85
(k 7 12 0xaf1bc2159164a3c4e63a67caf53e5b1f1924269e2f55f0d0ce0fd3b2d25cb5d2e2f4de4ec5dd142ed33a2c9c9d95e13b48b24bd8ece42b51d5c88f64c24c77b0af689aa2b4d335572154ad5ea2cbf884e245a99269a041930da497a5fbb945173091964d5a25ece55e4cc54da449aaf35212b92f5ae5844341bc76d7cbd264f530550ded75e837b5daab3)
(k 8 14 0xcb0cb16ceea986a9d49923293af516af24e17a7f9d8c129435d82d50d73f9192cb2757af4b61272dabd16b31726582fc34213774351f2fdec12d93a961a2e44eeaa0c15ec9e1a8fa96f67f01fa961a364991112454abd2fa2d7616c5c8912e57a05b9384d0fe76bb34d4a7f25d66109bd9675534ebbaec2ed063b88f4352ea50b6234a0b7516197773b94134cde9903acb582514bb6985da37458c91d4b4292bb86ccc526ef6593af55e630cb0bd578a56598c234bd57a2f46046c25825e916af32ea615ec103ab0527237195785b6baf56693)))
(br 79
(k 8 13 0x4c54b2d07f648ad6586ca94915dc2457cbd528b52f48897a49717391ba4c4b6d469f2d1925d8c9319435ea945268617b8b9ca463a21a911b21b3833186924556c90d95290d488112636ca94286d986a46eebb8492c3255a6e9350b5b6cb459c6c2b4ab64997093e9251519c95f16b518dc7522494a91422a70e690636edc42f4e2262ad2ce4a7f52cec276dd6593b232bb6a85aab62d55735465a225a54db457667195eabc5980ff4396af44b5195ea0c4cc775eacc963243691937af556d7)
(br 85
(k 8 13 0x2fc744e63b252da4265a3263b1f068cd6130d17a324bd88cc42ef0d495ae2765a5af252766bc767232612149a1c74388bd224fe0a53047e7f07e6741c364e0354921fa957689084da48d9d8436927f93ab45e9772f9775782f59260c364e8331dec4953998a122a49caf5ae2da19356e5e930d9385e9bc5e97c9c9498ea1377106af16d32f4986c9cc624f111276aa4cc112224e8f57ad44f5308691f27425aa23b3915f2d5e84971657a5b1d10d476a225b0d2871db2c9d828b122355ae17a3fc74a523a9117a4b5aad73886aa946086768893b061a9106f5e92d6ab5e920979db049129468c241bda25eb5e4ab3)
(k 8 15 0x56aecb334c248c8b29941fe4abd0d984b555a09ca63253faf5669110d17ab8cc493decbe24e46ab45466249c4c622230dd11b1eee4c44764f7b16d93b1c7e893f87f598418d924ebd2faec5687d11aad49dbac7458ad4ba942457a4c916107571176f14f11d3e95b6f4582f4c152c9d07a71f82632752aed5313212d7a494469c566771b21f44e8bbb860a9441af68eaf0ad2d63a3445ab061a494cb12e2847557b054a49cd70d759d7daa196a523c5281b92c5b6bacc96a4e5763209d3b8b55992da6af5e9bc2854a09725598af31cb3318869ba12760c34dd31a96e232c5295e631252846098d2752b1c6aace761a25296b1d1a26096b0d0d759b545a95edd4c8286b38ea44a19a6a5166af06bb4e4a2a645b4e3b3915e35d1aa1cb42469298816cded796859ddd658ec9d7a93)))))))
(br 88
(br 193
(br 150
(k 8 12 0xd357972bd0d62129f43972ad069e74fa525424ec56c26aa13e68cc6ad16593a3abdb49b42bcb95e93b17fa7a76b91baa4a4b590359cd5b092484fae45c94b3b2925c6f32709f56c24db5724e1276eabeb211b4349e122aa651d63a1dc318ee8d0dd9daa42edba17785a4c9d4ad90af358bb3d857c9c4ed271d3b89db44a94fad4539966882ece6ad84868cec2366368c742be8d31ab54a09727d5b7112e57c7b46c7572c7)
(k 8 13 0x1514e449c6d9c827cab39272af0a124d4b275acd4324d33d996244c698db48db355684d55b0909f5a9b2556d21475798cb49729fbdcee3637456dbabdadaa5054ad4aad5d4b3513a548a3af5a6d713a56c2673251499a81b6ab35568aa87dd3cec366df43a897b57caab4c556d2234aaddea33b2aa21d59a482b613559b9512f6bf90918ec1bbd5677350ee13ed9bd8b92d46eb66ea1266cd1c5b6e2bdddea3438d86b8ef490af5dd3c2ce93372ca2f6d7b4817663d1a1c3b9678f2365d853977a33b893638bb59ddea33b024d8f09176d9ac8b6ad49ddd459977638d8c6f1f65a8d0e4e2fe5eeee938bbd86a33b135ac99d24ad7a4d7c2cd7b69d1c46da21656c9c4d3d584997b55ddc366f68793d0e731d))
(br 186
(br 110
(k 7 11 0xa1b6417abba28bd29cbcaecdb272724ec18d7669d0ca2c9ca1ce63a91031a444ce769f64857cee7b091366769f15a3b9b2875d92d4e4af89ca450f4507718c3b9ec54a7d773b65a9421cab3657612d4394531dc42453eab11f3186f21cee2ec28b1948ccd3f3b658a928a5552ad311d47c9d7aaf143a293a17a50ca1699b65ab9)
(k 8 15 0x1124aabc34d2a214a111a5153369a56921434914332ada7198b5c13ad3a38469a67b2adaeb95e8b6e3cd90b89d6136919208531a5d8eb9212b696d648d72ac63e0573350d74ec6b9728498d8e322b8a930957db28d1165e4c911b479166f63c9d5b2d1394e8c1325521572cc6e36cb5a64246b922c10afced8ec9468549a644a94af5a92d5b41af3342583355686baac147a29732daf8d0b0b2db6a343c96a0d7454c4aaa555e5c8a3d5cadd1539157336bb4d7b252320cb399292a2224c65b5f28a6488d98c25cc63de7d8f3b5c8c14c48d848b4e73250a8a34750b284299779afd3e5a636388da2ae54a5a49d8c1276c931b1c49d82912864252d46b655a089254aa2551b3b15eab5a88d28ad32aab6855b5c63ae6862e5a72d0a3c95a7391795cc9d7b1d))
(br 172
(k 8 14 0xa3d7d5524e16ba498d1aaadc427d72196c113b4fb24922d78d2db3b63cd44e44268e9cd7c55e6ab6ced3a57c5b51a5153369dc65a2db0918eb6cb48489db6cd55b252da4b4cb5c58e29db249c9290a8d488af28ebb10e2474eab0c5d1622495b35f4e94334c2871b378a8d0d45bba3425a8d11b96b258e35c42996d317268a368a2b429d1a7d6cd7caf9a6751b2057edef68b32d4f2f65da3743b88d323464a443eb66be8752c74a29a6514b49b24668b65938d39c96908da3d1411b458c96928f4569ccc1ae3ca7428d15a73992955276133a39a79f9286b822e8f9f69c968b710d7afa4e1834569d265abd1354768a28e9a8a3b4e4b45998d3087bfd7c2a70ea8cec5497f9a83baa6d3a2abc1c5b234d231d09adeec230b45a1c9e721924593e4915345276579733315293b665add)
(k 8 14 0x129052d46522a6733b056d512aa66a549e7335046d56122a28d49d4a35c55a924d49aada8daac2421caaced1aa56096d0aa4d6dad724e234979da945a48da1a4e27655da423652c79ac25a2156d732c638ab988ab6ba1572444b9157b68cb1b2bb529733b04a5175736577276e82367698db4071abb4e622b4aacc6dad710a10a710856bb4ecab95ecb4b49359996d96935244b69334e522bd1522ccc124c554eea99c96d96a96764b4d9988d95a44e95a34d7b3915255da72d6b89ca752d12db696d2df5731c6d9aab6132509aa54adb48aad0db20d938cec469bb554d6a25a4d90d8d0eca31e6b51938a8b445c92b4926b2513ba8a949381b55735b4969a38d9b78a1d5535a8ab61228654f0aa5123250da13ad12b58f359c85e89adb4bd569351b5736927631e5ed3d1ac728e9da4e08d56d54a5a1b665b1d))))
(br 172
(br 67
(br 94
(k 8 13 0x131069dfc6991934f3b47a298323246d1e7698c94989775946cd1e871d1474285dc46ee2baab4ee3e1972de67a995351ef685156318efa36996928f5d0b9a2271a3d1633331458c8465430dd3b9175b5dd161a2f666d7bbc8cdaed1b0c937576305577bb2d0e3b27048a2cd3a28d3579652b7459397b1bb9f08d9926ededb2a915e2f7472625edaf57c2b4e4a5bd271655293b4724b5f01a37bb69bb6551763438ece4496d269a4e2b7274593e236af32c32cafd19dc51d553a8adaacaf56a2c888fe1b2a91ae1ba8b529febe9fcf845b4d4f3164f9bb28b8bd1d7e3b2d)
(br 82
(k 8 12 0x1355b53146c2d9b2cb11abb0ab3f9b28b131649729f08d6888d51427f3f2d5c84b4faa92823ccd44b9a63c95f116d3968771849d46e7d8242447cd9bdce5330c2bf91a4266a275524d1964c576266bb3b82e6babbbd97134496cc53f9f64c942af358491b33eabcb4506ae122bb26935cfc25930d096d148892da2a757246d391491174f969fc9ca445451b456091f13ea989fcf89cc7ef67f0a1e0d5f5d956916484957689182d10fe20d82ad6cc74475a621abd98c42a2c4e68668d7b8fb65760e63da7ca9aac1fce20e30948aed922443c9b32d10d5157622d5369c2596dd)
(k 8 12 0x4893ad12e456b04848375a691048b75a7096897221223f7b8eab583530bb5c848aeda217b8e8b910949cff5b96ab5828b08b6e8dd085a8b655a21ad125a286afd14d90d907146a45a39f09160da37b84b75762666ba75729f0b98d9761538fded56266d72763466b0914e658b9594849728d1553f8491fd3b354fcb42554e09f96e4cafc6d965a42d8853fded571d568155b31d12a9ac9c177a393cb43a89f5d9254e91b2a6bdaaca197b2faed2a0abbdd4c284fe9d3655b09868bb364914b416eb64d67609dbdd4d5636e772eb7b5dc9c4f99627d5254d7b558a71b277139cfa7c6ca7650cff7b5dc25bac9)))
(br 74
(br 94
(k 7 10 0x4cc4646f99c9493c7493b6469a76063a3b4d5e5bd47060df4bbd255f19999192866b8d7adc3450d53dfc764f4503f8d31b327cea468a35c578bdd1daed392827522d113b255a4494936092548b243f8b2b4522dd8ece447dae0b6af608d71ae7faf8d71a3a30af68a142edaec16990d08badd264f2d)
(br 85
(k 7 12 0x5ec8b13e53cafa9b2c0f6d726a35d27276a1c24c77b12249f3e8b27d76d504faa6dd4889d25a6313aaf0c60d631decb7091aa6ea3a915db444ee129989dd5efe0d196b5c9ac26d25fd2727769139bf89ce0e4e47c9cceed263bd8b4cec2149138b5d3e17784a4fbba9b24a8a8a35d252165ab9)
(br 79
(k 7 11 0x5c9ccd726aaf1434d6129ca5a32ca1aa2bb1773907fa7cb45c94757c6cc78311215edda885c97743464ea46484a364368f4325a8ea1b5131dc467c365979396884b24375b28e83f84aecb9398b31edaf5f0d19a846ab64a0d91553471b0946aec0e6ad84a5ac96a899abc4b4f25794328a8d84aedbb3b)
(k 8 14 0x2a42fa9c4ee123741fedceebb0d75490d21275a9a4c5d85049184c355225a2ee1b094754e4ec1ccb68da9c5cb2d5a6312e5985ddecb33d8b29b3250bb3bb76764b45f192790cb699bc4951d60966933a86b8c1b6aab351b349059cb73e306d3b28a96cc94609455ec39dbd51af85db058d19291143848c99cdef071d2ca48a5b0d06cabd960d54312db89479dc7c5161296c3576dd31a9425b575da36d38a79aebb0bba1dec25a8d5daccae50ca1c9d1bbb8bb2b46ca5a2f9ec54e829323646caba86bb318b935cf64dc3dccf4e3f1665ecc657172554d7599bc4270abde0cea2cc5ee8a2ecb31f9ec3992705cacd772d46f06a898ebe2e48488d1271fedceebb02da34f2b31669323e9b896e0eae267735ec9989f4e053a34ddbdaec2b52e0c1c6aa2bb46accae25b4faf98e76d5))))
(br 94
(k 7 10 0x10d2de528915a4d957c945755f166d39b88da1c746e8af35c29eab6bb4c575af1992ccc868bb8d9306cb438ec9c0916ea963a4ecd72a45963a2f7315789d6bb4e4b3915e27cc76b82dabc31d76d74684ecfea5055e7eb6d7af8a51496ba1b5b2b637d964f2d)
(br 85
(k 7 9 0x59a7448ab4494fe4961a4b4344d30909731b5d5a2ef53091bf97f49ef66ed77a998d4ac92a248896a4f1d4954ac1155579256b8b32bc5d93e59b5e5a15f354b64e0b606344a94fe2766348aec5dea6434d12b4c64fb2612d5)
(br 157
(k 7 11 0x304c9131649554d5a29f0a727d923049b8772374e0faa9a3947af8a3d7ca94fb254b250915d8a106b99b2d5e2aa968a992c259214e6327c538914fb244fa66cb11f448a18fa63539262353ec752b749686cab53e18caf608d70d72db456611f0914ab323e55cbde9c7e15159a34aeaf98c0fe8952925344dd84a7d76d5)
(k 8 13 0x1390dd52b1cb30a15dd4a59a4c96a361a2615a48d84a7c2128ea74ad68850d77096e8539522a4bb4ec34287095db7432e126bab5924752524a0e3094b61a56b24556369691b92b0450d76dd52813eb313e6b84dac244a4d0e122ef4953d4393aeca1c6daa6311d1d4aaa4ad15683ac25ba152dd0ea6bab5924950d24ac10c78490918f1da8b74182ad8e9116eb6492a1a24aad609b21395db4dba7552dc42a4a7638bb09ac347d1ce1248a9cc60aa98d770925ad76a8b31ba7b01babb4494ec73d8fc9b9314467246ccb25a9295a6eaef06324c112d46b668e4c6a26352811a736cc7432d926ece49a8c94c54a6bcb4258658d131ab5921cca906ca2d1aad638dd14a6e99367c474f0d56894250dba735dc253f5f))))))
(br 94
(k 7 10 0x29e8883aabd832d0d728a9ddc65a09fadcb45a57196d145565b393fd7c8e86ec76721b2a52e4aaa92d796d0c2e65a07b59adb2d6b82f74792ce63a284528bb6bb0451e4a51e725dc8714731abe3691a2b4c6b8a0a46722440de91b2b04a4a3655d5b16543d0d766bd161a50c6ed163a57d5759435ca1a4945868a4a84d7d18876159f45d6e5b27)
(br 85
(k 7 12 0xa9a443188745aec1459cc26a64fb2c8f91d69896ab5aeb9048ab41866a96b5d7228b3312d20dae2a33b515270dda2c26f663127cfa2c5c95e9f5db54a48aad46764ce224ed0d27296a66d70528dd48cee724456523b5184decc64e5514cc6b836b5e124364fbb11d9c9655461287a98a19af391419acb4a8c253ec9)
(br 106
(k 7 11 0x24ea528eb9176d716b84843692bb9386366a6365b6ba781b28d5ce126baee8625b35172554d75dd16be632821ae5acbb84e3e5a2ecb96568a7500834146ab4538915db761208d5d973191bb09a289d0c93071b519a8bb1726edb4424a9c7d565b3b)
(k 8 13 0x2bcad15e42576d91aeb924a2cb2d5c86324e8b135568999351a0d7c6b4e5b2525a516c20f33992aab1d6089129234cb218e3e50abc57a86508a88d44fa851f6593b143a8c249dcb450d15b2bb6ea94bd8a1c24a191196d3cd74f85dabe2ec9f8f2121ddec539555d8fc3ba4c0ece62b4d62aa795d8ad35c50d76a525ab91fa7e760eedd10954c342b6123754a933a9490e29f11216509969092824fb5d5b2528ea19434b6be0fe48a7da31610b751a1dee771d04f9774323d4a4b4529235584b746b93584c34c60b2556132d24a4252552c74109bd93f430d91525f84d5576dd084b2d4e26aa7424d754853ca49de5b272862fc25770d1430c71b1825b538d907fa18c73b1ad3e5550d65ab50ec9))))))))))
(br 157
(br 67
(br 130
(br 141
(k 7 10 0x11c14b6db388092a8d4fd2c5284aac44492aa5b384aa028d4fd7c17481151a3d2d36d50af91aa5052db51aaf1ba46936b16cb2c06358ac28da3818d77432a54a0d9a398c51dbaa9048b768b1957af458dab4f8c22aa7fa88b98d9afa7e86152951522472a350a62be9f3f92c674a629cfe615294b08cd9c3f9b232a7e960d94fc043f9b2cbafe644a85bbda9d36c9)
(k 8 12 0x325310c954a637b4d412ad9345760fa6254b3d1233164d449a8bd20252a62c954c9416364a7458cd564cf6a217aafa2c646c8b1365961314ddec56ac626d3b5f2c335648ba9e498a74adabe51ef6a95e86eb64cb147a1af4c089d2627faf9635ed670bb59f3f5fa1943a38a1d244ecc6a2c98ece4ac8fa3269e63c317475fd3f4b1a2162a554d5eda069f3635f1679a5ac7850d88c980de531c2e8c14e9b6497b8faf86d14b59d4364c041fcc7a8d93311792967faf8d9a896763c2ad639fa1b463b2d))
(br 110
(br 101
(k 7 10 0x2028c8aac7519a8a4425259e3a63468b159cb3d2d36d917b8f8a311bb48531a6f6ababe6a19d1b24a8d9e537390a5bc83eac4a516228b4b8e9b66a2c657de632145366969f2c6888b18dd9d372d02b291bdd2e3e0abaa8b3c76977b12e2855a505555dd7d3709)
(br 94
(k 8 14 0xd5193252375d1638e88eaecaf8d85dd8c4aabe4ed915e2be3a14b1d119ac97b2963aaf93846573b388cd1e96af0b3d2e8ebb8dd148d858d467128f5f8e96728ccd959b9abc149b3aa6ab2aac68d8675655e910de2b26956ee628ebe79939452f72524b271122ece222522a554ce419f58d46718e8b157c28f6d57c6d52146852a42ae225d94b1a39ba3abc42c76320bb2225d4e70a2bcbb31e8c2e91227e3c0a5c2ce488c755e04b64d9539518c2d04d15dd9e4f2d)
(br 100
(br 85
(k 7 11 0x24e912ace41422b6ce15b675ec775d9391f2ce5ec77279ca7424e3a8185496c8593d442a6a614648d449b8e8b0aa64a0ad518a150e735393c248c84e4aa9d569262ab6d5a4a31d93e1536915ab3a8e072d)
(br 93
(k 7 11 0x11d273272865a6f65064f090771013cd9e4f2d366426f6272566137b3192d4f9192e44a9ac93a3ece424496137b08f47cee29cc7272ddcc93a3646e922124f11f2746cf255543b1892a4f5925b6709d8dd24ada8646c84decb89dc96a7d1e0d21deb72746ece7925abd8969df46aaa876323d7c5482d9b28f4d91d4953e2131f23eb3c6ee20be6323e1092fc7cc77b0489ac8f8ea7ca4ac7674a8abcb6334b)
(k 8 13 0x1b2296725ed5f84c942c5b21b248ac6721b2ad84c744755a26ca9b1835f0eae474da2b5b32d0d9938286798e9c41deb72726e720da551d42c8ee6c89b4ea965a137251513c96796a131d0f2529390b72d57c84ae6afd4eb7275689ac9c84a5a9b25a2388538b4426d3a26c309c612a55c884c7c08e9baa91f251632389a90cb72754a8c4961212554a8eea42454cb6b21cca308d519ec1de4e0a993a8eea4645455327ac96ee62349b09b3daa6bea7)))
(k 8 13 0xa3c0d3551c7527146232a32bd2736cb451896c655e28cab93a7428caf3891a0c64b93b644249a94e4daa55a09f0924aa94f85462263488912744f86d56cb4559431578338855c7e9628ca1a7ecf0968ae456c9d9c86306b239de5a048a36135f0918ea334b4f80fcaf93a7436cb49f559592048de3d7b08f8cd2a630a92392d46c84dec2b48e4dd9c9e1434b4ba8916248ab4047b39ed134523e9531a944948e12212d4b5f8484d9536396a7db257c246bf670ee4d6cf4b022d153a4d5520474e945badecae8a54d68b67318a2d9c4d6cf4b052a76cea591c488ab9e5525b3bc9c68a22103672ce5bb4840c6414b27b3e2cb3ca6ae54541096d1a2cb4496b22cf27111319494a52527decb65652907152c6e8a2b2a5d4457ecea5c6c5e6b254c9459cc659cef2748c25aabb))))
(br 150
(br 94
(k 8 14 0x44468838a3daaaf2ab1d13a1ed3ed704fc44a9afa8635e3293a845654e33f275185197643127b3e3493a148ca8628e4e5b08ce7c59f3f275191ee62545197725169ad925bc99f9e9644a893a945a49caac64b38d11d5d86d07f92996474f87116c2e6c65691d4685af859e3a12e06a337829996a333e8ea7ca90a14e8b260c6451c9e96c90a36482264f8d216b216c93e7c8cac74714612b8d1a285198d1a9ca32db2467c4f88f638c88993c46e62e4b3c743f91d5184ae3485b385ce7e7ac915b5e562196a3b3a7b1124e81d66be40c465254fa064b0d14fa064744e40c4f98c4fd7c28c8e4493f1925d1c6591d4fb242ecc632ece818bb1e53f11a58a332cde8d24ea591949cce6354b8e8a92871d159326ca44c64a098244a73271d84655f889e53e50c193438e91d8cd9c928958e8ad5cd7e06ab)
(br 106
(k 8 14 0x2a425f67195780d69554abeaa7514240c5298d2ed7052a5dae2f84f9ec9b2bea5a3440dae1ed3e97b18a90daab0269b54a9756ae422289548632966d4e8aba4f5924f6709f198aab645bac85d1a24db3dcc444639e8576ae5b18c2d89f8f2c69fac8c127a44c9ecf5f0b6319634f8bccd48cd1ecf4b469574d43449b2727d56bb111aa8a1c9cb98c9554c4b695b2af79afc9499aaf192b650c9eb231e16d4bd8d3f5f2ae7a55c9298b57d57031419285b6bf71576c6555313332556a7e9614f549729727c225263caac4a9731b172595569ec9c2aeab4989f07fb6d2c97b1c66cec9)
(br 86
(k 8 14 0xa5afd9c0e36d4692e9f28e3194abb10a2acda11b256bae465827d96a309d4f892a146d52ae52e32c65a7c40d4618db2b14684d5772726a9f11a07f529b5730355b441bcc64752e1a2818bb278af2ecc68d0d731a5d4a2ae2154b1dc9c8e95f92c0d56c110350d462be9f0c60b9bc94f5f4fe7c57d4703ba851c0c5183fa95b29fa589ade467da2808d14049ea1e658314ab48a56cdb6ce4c4528cb609522ff4b4ddb428f1e67cb48fedad8cb68dee2e821b36d55ebb4b4f851d2e075f929670d9a595116723d7c9e25c4fc18494d9afd2e829f2b2a78d814b3d51e3c4d89b16c9e0f25291c764e4abd94a08239b6da3b55d9e4ec9)
(k 8 13 0x1fe22468a35d9561119a9b2a29949558b44c1111809015a4a31a826c8fc2c04b9429691727f4ab245d8b6c05825b47f5157227444546b1305a207158b44b6b0409d68a7ec6b94b849b4460c0d5607d68d31b6d2d4f0d74c69624c3127d4c6db4bb38b3aaf3e7f3645b4b3aada2079b3e66020ba36db572a3648c18ae9f53a40732c90ab3269614b6cb25360a3a3a9f8d14ba3d145889fa5d5d1b6d01fd3f635c982559031033fa3630b4bc59e48dd8d9207740cdab1b5c58b446bb0440c9f3f946c946d7c55831e8c28c9f8f64c9e4aa5))))
(br 100
(br 106
(k 8 11 0x14d2368ccd4212ad8d919a68546bf1b15bafc9d199a85687a49d3b692d258d69a6c246cb0611f27b2979afd764b5923e8c9198d860855a76d3271831b4266a157272aa2e5771b05cdcd7709a6d9c24f513028db066a3664a24b27b6888d244064e8dcd4818a94f88d305762b440c7e49a755725ae868aac548a9269094eaec1136727d776315340d569324a5585ccd41adb3254fab69b4b14115dbd8b8deea34b8f8bdd742ad1f6992a322cebb2cf4b165b3aae4f3d)
(br 142
(br 78
(k 8 11 0x49c55aa24f66a24ab083da4cd6721bc978d86f04ad9c4eab93da44f860a6d09bd8526ba1ae98a96db778189ace4a78b6d1e62b3c0c8fc9e222028d2325e95a631469b47d2c49ecaa89514e73249eda255225e48de149cd0eea404b29014e732b6ab4272a51d8b2d768680d26ce1e55158c3ec9e7a1af6508f35eca2c3652c399247625113e1a2365af65819674f6138509e2e7325a4d9b69f427b32b6c06975f)
(k 8 12 0x46ca311b32a9cc11a252d2792855a452b39143175afa963b518d12c5519a8a5a63652c64a14b2c67216ea37b0591b52a16d0b696095152c9ed7c5893d6093d52c9ed54ff7b23e27b8550ebe344b1546aaa308f26b5560955a882ad0a491559a9b563698495509ba5851c0eaa551ae14731404fe650c18da4e2be7955606856cab4aeaa2304d98d84ae14ae9f4aecd5431263ed4612545274e45e4426f228e8f9b1d8a32079f63ccfd94146b984de68775182849016c939306921039c931b29c5013cd9cbd9791f543b1a4f3daf813e362b48d24a4c50156a6e06d9135b3a4e26cab81b0447c2de14764d526131494fe79304fb3904f8f91f1d9554d527498ab09b2acff7b0b2d93ec2696a5))
(k 8 13 0x11949c40c4ed2cab6b9724f4afd845cca5d76a6ab28c8f8a93baee4e262323396bd7c3063e2da9b988a92ac9ca6daf4b26a9389d9c91f84b441468d2a61228cab9388118218d3a65296c1a15368f1315494b0f2a3818a99c858b0460a668db641f531c69914c6db394d86cded351b2624bccd6975d09b4d5638d84d555a1b29cc9cae87d564a9bd8abdd55d2f654ce6da18d56ce55d9ad54c68b09c6ba1835d29e9ee64584f2ace0c26cab3e93d4aaa6f62f21a29d9ce345ee9e2f3114c6ee666af5d9a88faeca9aae4e36447a3f5d30607d4db66ee62eaf032f6cc87d548609f4bda753739b6d2c1369d49d1ba592709b6ba36d9ba8609f43e888a74c1bcc0d1bae9754c4a92ca7d16d4dab7599c93115b9b2a4388ad47aab592962f3535867a7d84d7d4b25)))
(br 140
(k 8 12 0x35eccac527a2b4459d5681b041574b24f1d093564d6a382ee4f732b31b92947222b2c9e3b6960858d3ebdd1c60d64a5c7432d833d182a115e59d82aba2af435d425d947205724f44451a2ad3d4eaeea209aa69119eae455af4508ab6b9634f844c44ab236a15e858e228d5daa4689565091128e88d7c51d1144d2cab5da768a444579cc4d95e5d176284976b84b95759cea74c0aaa444a12ae8abd2020e68d5d836abc2a52ed781855d164f6d05bb48d7ab8b2aac1ae6388a5e6693cf582d5)
(k 8 14 0x12711baf9012be4ed524e2bf0349e4a49c81a4c5164ea9a06a526693c45aa1098f8888bb9ad9c568aeb06035393b5498a721829b1a760cd6aa2f5396b909272c12aa4d527688c11827950555528ec49d39608c12f6aa1824ecd5276889cb045fd83555054a13a9888b543389688af53e2bed113635f3515b773175f9c8afe2cbdd569ec181c944254a2133508d55612a513e235629d6884994a25ddd7f26aa7c0c614569f6f6b485694a6d11db42354a916085ed83275ec7696ab))))))
(br 85
(br 130
(k 8 13 0xd54d922932945289d4cd3f4b536c9033b699fb256a131baaca35d4fc1b2672294b4aeac90c9b4cfc4c5933954dec325362d2c95483cb5c262c952aa45a4b564a6e5b6d1525a8b4aa426d92b59f8c99ccd42759213ac93029ea62a9bd829592a90f6b59a81e54ac95045d992910a564dfc18f64decb348d56a20d55d96964aa45d816d5892325b4a6d92b50916893164d467f1f04f6a2c94d82d44f671766306fa88aaaf692544f29f57824e022675164a6c564936a951202b568abc4ea8ad79fc642ced2e0d9214abd292b0acac9a1850e9216e62525bac9a88b386ae867d2969b4fb2453ea213f87a1b465a12651632bd047d6b514681f6d6b58cb44247162d29cdec1bc9f0fe945a4b6d2ea22db512d301bde2d362eb518cb267f1d)
(br 88
(br 110
(k 7 9 0x1542f4aab526654836c943ead5969b08f8e6da1aeae16b271271cdb42f93f27cd75768893a248cad449aa57aaf0bdb689768ae447536232b9abe66137254767e111bdc9c93831c9cab7509cd664e4656b8ecfc379392a9192a4d6af5e826e3a93ce41031d329494ad459291)
(k 8 12 0xde4ba6c8c8939695e26aa3233453eb441ed224d4913e84aa044aa4536c909d648d12ae51b26121b44e64e9126e0db6d06faca46969b608bdb05272da24ea218369246d61b468a8e6b4b040a6d3a42939212424e22149393da4da35d46c98e8429471d0a39fc9c9a91d518929e5aed123a18dab40c6ad03b49b5334db0425cda1bc3698d0ab996ab419d014d89391a8c9f5021543ea6cb253539072ab811edb3f939578cabda217c9ca32939541033f939198ea442774a16da59f49d928b6c9527968973169527e3a9b64ad42bd8218319a284894b6ba4c2a459c9e968cd6423333a2c464a2333f2326f2324dd19d9903b58d7247ae0c7275aeee2972728b1937a4c8c91993c463a15c6f29628d4b37a4d112e41bc4fc65a2af0ea429116ac5d9b6d257c9fab844aed4ba2827ce31999b5e5abd))
(br 81
(br 94
(k 7 10 0x1e48ecfc5c94b2d1225a8914e83ead5b316aa50a54ec463a2e48cabca1847cfe4ea596b449c857e731d09d9c89daec944fd1e37881ab4ff2d52972c92724e64e2463a1271d9f854a94b9968246732713e48c655edd)
(k 8 11 0x2a612912bc08f9c6a6574b89f9c4dea525a8e825a6f9fcd4949fd5a0e2571bd4a2b5aeb904b67ead6b816dbb594884b4e246c74848aac263a96ab4476122351948b75960fea51ba910156532d569276ec25720de2891a932733511d63d021f456a066ab923a2af3547440c064e0e48ea0632af0479564e1ba96ce447c96021543da4a8d0552747a2076d259fe3aa55ab445c8b3a32b90fe37a7ead9692725a4ea945c94a4e5099a86891f530df3f93ab64a21438a5ad7065a8c249f8feb505f6b89548a743786f4d4aa424ad1266d3889d0f60eccb091724055a479b4fea58e8a949412b5138c743453f3790947c9c2165a49e12b911e1d47b048d450938ddcbe12a1ecb27137a95bac9))
(br 74
(br 158
(k 6 8 0x465092ce8ccb492aa2544a8c75258495f404a898fabc465b4f0b96a888cb57a0ad8ec2456cb5929f11d64854c7dba27c4453f4b9688cd142463f514b666cb)
(br 165
(k 7 10 0xa9aab7488a8a192b59ac9c688276cb456a88f26c506a2a2a6aaf6ec6499a4e2ed010b564a6c2fae6332d09aab446a6ab568899cb45c98b4dad484a025053693ab592424afcb464a243251196a7daa0d6556e71916a8d5ec943684eb26d21a365a296a444a52e4b5b444f88f556ee23c4e9be3e30377646ca155bb9f6a2c9488b525b191125ac9d7b1d)
(br 179
(k 7 10 0x5a41ee6b3326b3926a0bb80d144797a1bc8f64ce5bb271355a85eb744493ed5a2c645a64e091c6b448cd968a5856914948b76731d09f57f3e40957c1a6628b6516ab4e0e3a2ec634b5596be8f31e670b5d5844a1464ad4b66f938931e457a24136d53ca7c0734d68ad6332d)
(k 8 13 0x899384ed1632d5151054d5523392d22d343aac263e51484a8a891925ece64edd2daada66a88dd5b64e09f57af44493ed58ccb455d3396896b255a515092664cd3a0f2d1b2cb5aa283394b57b2505697b252d2b289fd56a31d64927026d6a9ce0eda04898d455ece4b593c9682272911359cabd09048b2511c1939b48a5a29392d66b270c98496a0eb852aa6713954555bdd0d231d6e847d9624592dd09f57972d527e0dd40a45a213f4dc7592b58c9552aa2dda45d8c7a24b75724e409a2b52be2ee4e556320f633b5616b19cf90c2bcf2bb4fd6c939279289b2e6336526a2b35726cb98ccce5b75))))
(br 60
(br 158
(k 7 12 0x1613ec245ee1215da9aa49692e1c6ba6392a94476124965aad0164633ed764a04e9b0a54d9b414b99a5a9b92a3b4f32d5ac109698d5a2d3250632712556cb59216952e6696d3d82d502bcd62455ac1b48bdccc2e2c1b2c9eba0be92b5c35d2642a965abd)
(br 165
(br 106
(k 7 11 0x1112db1915e203af0febbd9e4f35059d5b6d9389b0e2d78ccb4556ba8488916ba715544a0257166326077717a25a6a5a5929fc192d24eb994fbd935bbd76661355ada45b5929aa66192b593d74b6cb71a2ef3554c64a6b6908f0fc47d7ea60da31e367e404d759c9ecb25)
(k 8 13 0x68c9c0abab6da80d9e4e3046baf6332d262ae89b2ba894e9034fe5a2029b6086b923594d417bb2d65354d91f52b044266a5b45b6d24b13331903534d86f23c8993b255a0fa2c8ad40e842b566296ab3515ed10297165927d36c95a8a916b271ae35d528c88993e0c35ca5c4a322d64f330acda6322a79b93d957b250d65987f244b5a6abb56846823b5a6a7d2d6915a93508092cfab515aa5136b482046d56ded4a4043ae6c4b5a8568fab50fa1f4daa511db40ea49e03a12a36b5aa45822249a9127f202164fe48a6c20325b495554d27bd83e956da42418c693fa74caad0449fcc636a9413e404da7d1a2913f8653169f4dad5924643256b2716a49a2224d118c896a242ceee52992b593e0c6891e494fa4b5698c8c129457692c993d957b1d))
(k 7 12 0x346da555272ab195ecb43e8aea7481cb59226e91127b2b040a75b6f69bb49094cea623e6393b255a4b4b2c0c9c919bdc9c93a33335ec9484a3203164c9d199a8596d29bd745759309928afb443886be45a3271336bc64b2aae99c965ad5)))
(br 165
(br 94
(k 6 9 0x68ad427d6ab2cb488926c113f54a324fd5f13d609699fc663a24b59149bdc464e9124a9684e90b2d8c82ce4a96d664e3249fa4d52d7088a7b4528213f453892c1bc9f38da63223a6b9be4eaf)
(k 8 13 0x2bc91122b31691814fe4a9bb6919223251d522c1122224c6124893f8914db2435c2ceb29192811a65b5a463a09b4ea13252a2276da2757532c759217949c9ecd6122ccb6903bbabf4f18b25ce5372509b9faf65a49bb688110b6b48c7582ad13655566475020ad27e7db69231db582aabc40d3f36a6e6a194b5a6b6d2d6910479f8815ae320e5579aabda24647f07f8ea443e8aac0c1f8caa0cfcb21f53e9b64ad40759f93f594896b04f9f55f355a8914249aa22af658911530911e4955223c973193e9b64b74425922931112257aec48a12c9318446f71f08aa4c645b592578716b8c988cb41af6d15f779ac9ece136c91821fd9257c6413701608aaa6d932581855606c9293190c9a4c453e26a5b5829b35d66d5))
(k 7 9 0x1034dc64c91278e88d2ca9b96892c252d64ab40c64fccd3623e92dee122bc2a6f70965b744f95a123512329d1372d64850abc24eacc046240d33a7a6d82d503eaa5ae1528f5793316560c9c60d1522bd)))))))
(br 79
(br 140
(br 150
(k 8 12 0xbd0f6408a3b994d9bac413ab12d5a240431f32b164851d1151b7458a557b670b12d5a22d5921ac5aac4a39648d5ed2c3e92a163169f56215120552c718ec96e82ecf44a80ccfe953caec54942b56aa6c3c95213add095206ea1aca3238408fb4d0b29ad2b751cad5a209536aecbaad5aa1c49510a167913cb4425416ab1b39f46bb488925b757aaf16264879325aa126354d74b0f2b10798194ba38b152cd7255eb5c1fdaa5885aa22649f4a14a8c95186d16aa305a9bd11324fa50a57620f6d54a4374dab10c94e83eb456a951436e8c95aa8ec613ab11112a5ba4ea8d8eb9)
(br 162
(k 8 11 0x5a9bac716ad506b9ad1a27a7b1226b9aec628f4b1ba6b57af48297a0d61acfaaf6e8b3a748e035b755ebd37868996af1bab94b93d3757726b7f037af5ae9d0dd2f53a56547488469c4b5acebba4692afa5ccc2e5aa16a93518b537562172b51a2346031d13528f1d6889d6aa541a2b58e857ad494af5bab1b38d509799b76b216ad50af5a849ad4af48b44949ae2bf478eaf60b3f16d143055a80b5b69f45aaf60ad10d15a92a17b4724e0ad5578b52c5731b)
(k 8 14 0x1029b63b744d972d520a888af49af49f95e475220fb3f26cb96381bd465352535abda2284af1014d9e44dc15aa2965cb24d5026d1ebcec592173353255201ad1b4b4db24d1499056acfc4d9725b64a8284dc15ab1b1aa3545ce353a4d5bb33baad4648535756894b5d592b59f842b1c5357514d5d5a2b58ecfc5fe97336e8b6d2c3f96a4ad3452e673d6a82d75f6d4c42eab56885d522405765ae2d931d3562d5aa2d4a6b455f1b0bfd2d362d4d1079c58fadd57cce0b51)))
(br 142
(br 130
(k 8 13 0x6883eb445dc05b23445dc06be049d5716c72eea28d202638bb176d907d808d25452ab564a6c4054308d59977510598fa93294a629c7d24a2a2932ea451ab56887f0faa18b140536b50fe5a94948d459207f4dc941fd922d4c911aa55dc040fa535a8a546b45b31b0c91bf0e51c2d4aa2d37748b26961b3472ca3268e7daf8afcc4c5b76a237460d4aa3af461d5fa49bac9a1ce43175164806da79febe62ea2574b6d4686c98083883bd9cfe101c5ad536c9988d929f790aede51b5f5445a84051ab53787158d0da32d)
(br 110
(k 8 12 0x109b0a7b8b15f9ede42c5925c851ce4295472d5e823ebe475d8b12e4a2cf4c743172588c719263cb4f20d22555ed15acd42f5463594b514aa8d659c3ed5546d99f87918ea318e6b0ce2c75fa1aee128d0fa64848b2c15fc8c0d22c95882bf6948a2257c3788f87a8c267a3240f2c73251e2064a8bb48b24d78b06b4aa8a0b927ebcc0db49ca46ca9ed9c658d96485c5036ca137b35e16a95d3d470661c6493d51488b52e2d940c6c96b2db6d56969b)
(br 100
(br 165
(k 8 12 0x58b65090407064249e796cab41e4d204f379e6069fad4518b53595d203699fa5a25a6c9e463a5a15a796ca942026b2aac59f5312091eb54ddb41ae952955a5a9558887d294a4a029b1c51f510b59889ccb44065a84ab4808809f4a5aaa62b5208cc92db6a96220fa52a5456b5d1f350b9318b94685d9355898d4a4b53d5e85a9ac6587d35db4914b93d15b671b36d0d6bd17a36509c286c96b6d80e444270a2c41e9acfa2d602650a52d6da61456d9d61b298b09f61a8a7baf378b92ec1f8b131a94358c60da9513635931319fc9e4f73207952b66daad25a9e8d71ad3d3faf4175f)
(k 8 14 0x16b3525ab49bc5696a88a5c9686d244b5a383bce6cb5f12e244b5b988927565546bf752be1a2ad388af892c252dbce6496db51a2445a2875f5e901165afce4aaabf090a580abe262b95b501a185e5a280cfe6b2db38aad4440452ae65b430e630f2d2a29acfc8f730ad4b5019aa8605535ab4b5bca5c50e5b37c1a8c528a32945c8852553a2e54a63a18a312a6d25a4b47e40d46a51032554a4b5ae1f4d72889d2557b31cb51f9541c55a25aa512a9d3690327440ebea56398e6a0f2a50deaf93706b3bd7d2ab54dac49ba860faa5646be2f78717baaa6b5fa89352b6d33d))
(k 7 10 0x2f4d1052b2d5a5e8472c737095a1dd461eda9a89532ebf6768a8c1b268c06225b6e24d555a8d2c515a232cb9162a5b461215aa50732bd6213584a8d5a28c0d8c638ac54ad107b4e83d98c0da8d4a0f6d72226bb452ab996a5c262bd6c8531f46904f2986b1cabcba852a6b2d5181f52da8dac14cfb35a59fc080d9cfb2d518bb1ad2d05c6d701244d71ba5a35a2b5))))
(br 146
(br 154
(k 7 10 0x40d053745cb24a59ba828dd52d059fa36554af35cb9b4aa40a53cab42c5ae9d648b11623c93aa51a2af6ece45a5a26a8aed2c2771a28eba2f3119ea94688afde662ad64c2459aea4684ea7ed1518d15788087d58b253626268a8d72b5)
(br 175
(br 77
(k 7 11 0x35423696a946f6cc146aad4588fa0c79fc145d96a6ba08aad8c7920aa3cfc5cc2522dd2ba27b5d8482f33db893dc2e7e5a2d47b1cc4f0f9590bccb70a62e7f4b0795698f6ccf6825d56315dbaac73918e414ad6c87d2c56b3f2b258e7a4053182882d8cd618e68db20ba5cb6da2bb4b4f4b50819ae969e962dd0f23767e8dc1522c9)
(k 8 12 0x9ed645689ed8d595ccb4565ae166bb3449c95d96af54b0510520a51e854ab5111aeac6566ea2eaaea94b98d9870a23ed967214b40d7a28c9892e6b56b5c2cb31c29594f6e207151de53daea965a52c988633ea9428ef29eab612c914a14ac72e52e2e4a55a8c72e4448b13e91ea56e82b4ba6ac24354bca7abd35b5c244d73b83f98c58aba7b3e81589ed749e7b47a9592a904fd52c90ad6489ed8d7b2d3584167e8dd746ed1431caca9679254a3649a32d52854cb4955c868cb428c9ea9c2c8d6915db7448ab628ef25841f54b119eb26128d))
(br 182
(k 8 13 0x65172b5006abd35d2dae1274b32c8f52b24529966a83ea94318d6d7648a5cb4a35ca5c0faa51bdb203c92d5ad90b1415b25743e95ad9a5cfc52cfa12d5b3901639b8ff1a793f83893d3ca958e2c6ae86f39e1c58f4eaed2db32d64864ac4c3a3662d319fc14d08b9a389faaa27e7dbcda4b964d2d6a9b2828d92e324a58a5a6e7e52d058dad6d2296b51921ae9d306c3ad6961013ead60b3f035ad69620268ad60b1bae8b5a2859b54446960f2659f451a3d92185a2a50d1a586f14768d2cd6d70da5a8c7141a5ad5929b0a9528492a4c64aae65a8d)
(br 189
(k 8 11 0xb1aab24aab740fb3952c14648a582852b24ac962dd30f0519dcc555928286b6ea5c5296a584557075951dba09113c2447a942f4ad35b5d934b0af358c92bb058d94714a4f4fac984cdc5d6aa0b1b4b249e962dd0c9b486cc06365a673050d9648dd3322d522c9279bf0e0ded928eb506318e6b2d37929f5548b06dd2221b34d4f7324fd5535f062066cb54aead42a4d281b7522c9a5858ad461e96c946c52c296f33d64c266e9b)
(k 8 12 0x109416bb55082d66f3a313db4d3c1baa32c6aa4fe0b5b0969baa52e54614ab537562828c94148f73056d55922447d1adba51c58a74588b92954787968cb1fe0a972ba949630a55196387414b1a0a6baa95d0c9acd8c51983b1cb45e60b1b3e8b1cb663372ba376c22fec3de44b9bb83ac8bd1aa978891b194d7a38771224d99cbbaba5306b4dc0c16a569ad36105554bba947e9b3e9fc0fe77498a54d8bd0e2d535b5d934b)))))
(br 141
(k 8 13 0x588a5a5b4452972c90af2951a11aa5638a56883506a510e6234c61cc4698f32a5648955c8a52e57a294405929b080b25366b2a24683eb45724da545d4a5689522024ab2536b15acb4a08c99a9551a36d968aa8d1b6cb42949b3fcd42a33148935579490bb2a5924f020ab5015adb5366ba598d52c64c2442593350b325eda2da8d15146a9464a6eab2d4ab54405aa11c7d6c8244fa24566d10bb6aa36a232cbd5484f9a82f4fe548c71124a942bb46b64256aa544aed0e922b589969619ab241f450ab6f207dbccb4bd14e8da29454888d6c96d0ee598fa509fc20273c581226f15a4cb329a356ad15284aabcc714a202406da8d4b6be5352d12a296036da5aec4a959809475ab542854d2b67257c04fb494f5fc5d3d4396b253705)
(k 7 14 0x15532c4bae451b44d52865495530eaad0c286a596aaaa9c18aa963a1d042970e365961d4398f2a563a867add14b425aa1573c9a23667abb0a1b192ab90a9294b9a58216629b294b99eb24172c74dc5cd2e7a0faa513d579728db685c85cde41b5724a8fb3d529fc3c952a1236bebd1720f38b52868ac45d98e790cb3cabcb99a89accc6d15e6494b5db642075f9ea96c74db765b11)))))
(br 73
(br 55
(br 94
(k 7 10 0x3aad465a44d7112598891586ca244492ab52dabc41459ca5b1cb414b6796c0e3a294c78dd0c28d6a5a5454896951458a4a495672d6b8b296b6905aa8cd616a6b81a374503892ac13a8b4d9d4b8e9af2d57c64464b5598b5518284f2c728d4a16ab1284286ca9ca8d220b6a128b19162b99495fc92a7ba7a5b1dae12d3cc64b3847f431da5ad55f27)
(br 100
(k 7 13 0x80852d3db69f64a4aa944e44ecb6da07db2de451a3c939b20f68d638d9196a30d12251ac70d848b2c1db1cc6a58e850e3b2d0a5639368f0d9529060a0c691038b2d4aa36eac496a7212b394d91b1fc609362968dcd6136911da8b65961cc2a87123596a551ab4a5a0a4888d52896ac5052e231725466967711f20a553607f1da4424a8d58a0aa563946b5)
(k 8 14 0x306321834b5ac74dd057c6da3051516c88d20a9b5a9053758e16aa311a2a31d968711fc0b2b559a3637056891d0979287d2856a791429560a9452a0a23a8d18e5aa0b510b552833ad5362375127f1948b7596414529051e9ae8d063c6d1b351af19051c74fa28d4a25dae474658cb528516026b5798c51a349e35c5293f829ae8d11b35151519af193debc49d5a15a6ba351982882a341472d80a6f4349c5ac663b9925aa5a0a0d639578d92ea88a354a2d41472d4e96aa52be025682952e46cb5056bdb5a20a52b456a36db2d4645b55e11a8cc75965b49112a80b32b6922af4dad582b1)))
(br 75
(br 163
(k 8 13 0x54b2c5186b17c5b55a58b24c16b82d633692341d88cda54e730d13055f1b06b9c48d5888ea325f1ec6e8d78ca3a6b64a8f6611f9aa32710d56baa4294e265839ab592a30e66582c6db2d608792c4a364a34573f0b16b88ca3ac951823ac9539ec688b128d923b1a2325ae2d48c81b8eb25466bd98b135ca3a1c0c5a891588414e2469ada20b616a393585b6366bd9abc40cd62db5daab306b85935cc2888ec579ad6225aad6090301da956282a9d9263)
(k 8 12 0x2c54e50ce23b15e0ac2cd22578ece2469ac2ccaf828c94696c3593f828648ad62670a928e0608d68952a39f97c6e96712d5296d8265857b541c5926383fcd582a53c8af0b6d714b4feda46e6aa1a960a14b3535c35c774313f0c99ab1d4a1655e59dae2b588a51f4a914a2d83c9f4e6c1464b3b5c0ecf21ae3b5898c56996294f235e0a7fd392d14a6a9e4a2a326bc1412d6ba36a53b835e5aa53d8e6b10c7b19ae414b68dd0f1e3f15a3542d58e609631d488d584853d1a3196a60a9c4d4a99cb2ca187d8e8a148b1d4a57))
(br 155
(br 163
(k 7 10 0x594fa98d2c0d64dabc57936672879f9685a93c3718267a5857a34b491b9f135a5a0b6b19ba5ddc546b22360a0ce2d46eafa5dfe36b31aa1aa5ecb6221835fd361828d2d55f2d192a5cd63626c6a85f12c52d6b795eabe3303)
(br 187
(k 7 11 0x64c242f450cbec9a998f2724e1559ac6ca6c9e4a1b235a8659c9e3a5448ec244d69a63c6c54cb3928c9169bcad63b27c1ac48e8bd0a55ea843987d2858ec993cf492a3a494a19382d4d6c92945e64a9126ac1a631d0c9bcc9d8e24e79284244a50a53c8ecfe355360bd8ee8480cd64eb5598182ad3266b1b192579231904db26da182b50a551b266a26cb38cc96074b)
(k 8 12 0xc914605ac95222d602791ab05599fc46f6e20ab52447f598b52f54677092d653d3c858f4681a6e5a167058d8ad26ac984a9cb9852d632dc188932c738483facc1a27f9a9271fd92297838eb1c5cca1a4f832d99f3024b6af8315a9d4a49c8ddaca992718f1bb493549c33ebe97834d8d55b460cd45b53592a4ead0af6883f94e9b16aaf60c0496831a946c96a9b53b274e3f1622457a17a2b18c93d4c48c0d4e6582d4d116ac18e9f468a94415a223ab560a456657)))
(br 45
(br 165
(k 8 12 0x192a51465f0b54d89117b3911b82ab5667f1825b5274657a1229c95b7f5aabc306ce14b673f89f8ddb3a6cb3a958e4d4d116ac1578a50a924ab56483ace43fb254ac7182306723055aaf081e0e4ab3a4ed7d38fc1ae8c8912d64ebd0fa8487f6bb05660fb1d0a15eb5d8e570c111d35f42bd8c8af31dba31caf28c2f64a24eb2af63ba10a5609016acd56a15a3fc0c47a8c2d5364944daa4a53c946c764ddc0a535e7e8f0918caf54604f1b4fc2363209c4ccfd6ac11256e8dd11bb39259fa36da1bfa2a5b6716915cfe32bd57846e029b01fa6daac125a5a8912d4638caf56747)
(br 195
(k 8 12 0xa1414b527f6d27f19236414a39fa4428dba82ce45a946344bd82ab49384dc144d93d8e2957f27a4252a630bfdb64a8ca6d4ec911a3258e1925ea8cbe12c5e9059f8bd63b5d1e17aa13742d55e950d763a360969b9fc14ce66cb32ce9b0c94db1c8285aaf493b25465f2322349625b1d23b09a18cda5496c1536a70915e8bd53e7a1b25a864ad4f29b8285eabd2a6713e3c608a55e848af54646d095982346353c74828509e5055eb5d8e57064a6ca55395e355660bec90570323ac710924a5f648af5edd546374a191da8b2464c9e7b77)
(k 8 13 0x1f65ac923251e5abd1825991957b545792d2870963b740af8c96596b558235c96a3293abd7a18254a9d920c1528a1b2536a72a6af1aa5eaceea25a8c96ab30a797b2d469196e96aafb3a548189697711f6781c76862822535711f6796e3d7793a8c8e8852db2596828646b456607e7f63a942f4c6af8dc1424b096e9519684655ed52f63625abd93860a9452dd42965a938a58daccb48c126a5ecb51a6e893af56aaf4a850e3b2d0bd318476da8caf55e35d8f3f0d1598a71519c86964b1d4a344c7af55f1b828c7082e3d925e82791e2a4a7a3b24bd15cfc23b2d5e92d0be4786b97c4f8f2cf7764c9d4773)))
(br 165
(br 5
(k 8 15 0x1e48f0fe1fcf26312a5f11e6b11d3f8639fd4a0c760ccf3f24e32464cf63a12a5895463cfd410b53f8f36d33d9d3616ad10406cf275ab055e0c6359b4b513f5797c6b996354818b54158ec94d9ff4e3f1190ba5ac9d7a1c46b0915a9fd82127489aea10e2414a52ce4a6e9f58e4b50911d63a95965709c8d7a9b249cb4218f0364db46e8c764cd64a4d44da6b0319663b740ff676587f1370363b263a09d8ed45451224d8d557ad6322d4354bd8c96ab324a2d63a1fd92c793ddc47865a44ce2d48d5784653f35abc5632c6892d3063228abd6e91aaf318630c68f17c23291609923473f6599d3747)
(k 8 14 0x2d45ea35511af1929e5a88ead6a22cabd2d6327f17a17ab3286ca4048ee856b270b259cea59d7f3e8ee1275197c771fc7617f3b8ad9616a3717c3260a4f4d8d718e9b35831d4a6b9dc6bc9c598be182c70c98c982b53ba6c35c7631c5ab0463b25367f1f90514ab516a35cd7270d7639962b2be9c494928798eb05458c87d0fc63c7465a728183f8eab40f2b6a4ea5928a38eaf5921371b0c180c9c5ea6a18e9b648aecd459c9c1e5924e54580db54b25125609513f931495361829b544b3cd63660d3515f19818b32036793c756a0bea31195eabc578b39dd962958e2b0776588d9dd8e9b6eddc849ae18207a398c91ab5578950d68f19c4f15e65cfc3048cad55f031589f86ed9c9e8f17d3747))
(k 8 12 0x24471076af21252b1c8e91d4691d9aa32cb1ba29c5a8e6af4a8a91ba96c656215ea9465438291949c5465a9392a19c3f58e3c59d1cf60f22f5226720a35d62c70b50f24fd6a398c952af35d8c244ce63c24562234a9528acee1dc4f19d660f23a992a516282a458e2cd771ba24e555a82b46e3d5f1b017d6271689430af2d16b275e8a718f9f94e5f2ee776482d44f8f02d52a53b267f473d91d0ae63c57d9e1ca3cfd96a3))))))
(br 88
(br 55
(k 7 11 0x11d17b1907d4663a6bc148e91948ad44e94ac91036492d528d182838a3c1c54a25aa5415aed106bcb54ab963a5c05cc758e8d968bd8c8c7294476f6d782acc2457a648dd25b05424274e21f51aa5688a52f4488913bb7572a309112533a3a143912c7676ead59624423b3f4b6beb509d6c922d720a2d4b216a4053b913ba8d929b)
(br 175
(br 75
(k 7 9 0x24c954b2d0710b52ca354a4754612552cb44965b056bb440ed63528e62f6632c677cf9250a4d9e071d0b596c65464e52d19959e5a1b4d94ec749c92596c15aec9055688d75c92d11ab91592a59217264a365b25528a519268b5e0a08d68a956ac7)
(k 8 13 0x2cc82a8c2246b6486b5d9664f0b516a4fb18d1598d10d6988b2c95182d4a364a9432d1a5a86b23592915d9dc6888c952915d8294259f43254a2927c947163a3c1f8a582892b251d6c8c70b564d1c829365ceac8608eb256a9b02d63a31d923f46a96c62d4b33984457a7d2e49b51a9c598e214282acc5096a6ea8cee1222f5aebb0a58296ac747884a8e37672751a30108d21479829ba0fa8d26d6b1d538cc1728d5988e8a5275a2b30ea48884e4592a33b95116b1b068d8cee5991d63cb464c254f371055d905518192b5b1b2c13ad1b1acc688a16b9592a5051ba5116592a30c937572044ad51ac9528dd2b25491ac948aecee14a8d41446892a9592344429b2d782a8c2e6b95297a2f632112a5649193460a5aaed8e0dd48aec474fa135221b27352b1d1e47))
(k 8 13 0x5a64ac91271af11468156228d8caf448936b5176dd1055987314a792329692dda95496b650520a8ce7d761731d14abb1ba9120ad75195c4158e0996397d765386eaec07964a354aa714f46896c46322456a6e83f1e4fc4a86edecc69faec67048dec46cfd768f2f664a120568d52972a7a3831d1a2f6323460ab316a414c916a648c9bd93c465a26c97b3fa39192d411ad152c14aea31a23463264846a4b2d5297a08996a956a324d72960abb23dcc3682c69a9b47ea59689a85946a9452a8c2965a4b60ad76884dad481b7418ca11654a13b1d27f056b8fcbd9199fa0626c9fa062623f31a954e2062767f1d1c39fc15af4764813596b454a096a75a2776b92d324a55c8fc5c95d8e972020a549e5aa764852a9ccb16a2d54ec9d384754e47546d132cae2137b0dd344bd53c0c51ace8f37)))
(br 130
(k 8 13 0xb332468a32bd2a25467e2f6722ec5db2451c7fafa32bd8ea44475b26a966142bb25ab35eb5c152dd6390120257e7e59d1daa1f49f8a1ae8aad8f229b96727fa74dc7e24a8fa55194de8e4b53f4651bafaa49883ed84c24888ccfc92cb51b80ad5929b262bda6a5cea20b6b2662a99f88fe9c18f7319263a5d537b4d431c5b682a96ccfc31f4e3246498e6eaa6f62b2bd14e9b1baa9afa6b3918e26eda0bbc3d055d2e6d3880db7173fafcb64a51c6f0fb5f54426d6a2ee033f1929886657946d7d5168cb63a2f41fc4f08d8087f47d234915f3f8b52451b6368acc06ed06db8723811c42accfed9afaec0e2afd070e504713f8516c2a89f45daa5ba23c48acc9691d324baa768b1e36a5)
(br 81
(k 8 13 0xb50715c8b92a58edd06891d7208e9f9a2b92884dc3b94f5f2323caaa1b4daa4af959047639273b94522bb21228927424b39432d5d919145a2b96e8891126140430a027523ab39448ea3e24a8e83196cc6ea24e9fc7449d19b1cb6ceb95ab24475a225ab94b84c6ba9d0eebb2a42d99b25e8e25a9e9745ca76be7515f4da1259e5a1dd771d6484b4be8909b5c912131bac94eac90fe2247d46b456a2e4bb152164ae8b35f3b8de3ab2426c7564811ebe895d8912ed52c76ea948c8b5468345118cc74648796ec9d222c696b7493868d965ac95c8c92a44b495648556ec9d4abd)
(br 74
(k 8 13 0x29c2a52784aec28268b265a05b1de3ebb6ea9459829cc6c9374478913583665a8d374675f03ccb51a2954d4b592295ba5b5db5424ea55d8a15987953af4122bb6e96a324688c992cb447ca757c6c96d76dd528b306ccb51a649ba1ac1b32d469ba33af84263edd2aa93cb5192daedaa11b5f31e2dabe5994f275edd42d44756a52a5d9615596a32d55983aa02271734721299839c9f1e4648da3a3c6a97a46452cb4fe1ba6917a9114a64522770fd7c9a86e99c5a91e4252d3be3c4065b5f938b98c8bd3263a5b5dd9c374b9528b325c6c83651a6ecb6bebb6a82965a9708fb752e53aa46c896b5496a4e1fafaed922334514a6bcb57b3d)
(k 8 14 0x13abb2a411a71176896484494e0b657c8e8963aedbaa50d75982448e9d07f44a9576d512d285ae29c449432d24e53b754abd0c92edba6a85d966912bed75e9090b9968a72a612dd063a026b8d74bcb5725450924e07dafc46122667718c88b1e5b25648972e42a91e3654e153094b52ec711a2b89115c8e4243ba1491afaedbaa5054a9c54942b35c86e91b2d0dd2365b5f5db5448927063a951f2d648912a542bd2e85d92552b244d825b11aaa9d8e244afa9576dd0b35db54285ae3652d52af4f33d)))))))))
(br 85
(br 169
(br 147
(br 88
(k 7 11 0x324af1a224c9110a499f5921a260d2c2752608e811ae6342b255a24469ce41264a8fed29886fa5b5d7b250b59285153a5ad2da23241267d25593690fa57ad5023244e6f634e8ad1037a4cfa1a6d157ad4b483e92ad311eacd2d264e54b4de22bdb98c12b2304939ad2c274a3498909950ac956c741bd6a03ec46728707d1bd5eb5688aca233913988c757a2744ec444ea8592dd)
(br 81
(k 8 11 0x2bc52d262025763a935286e89c8314b69c755ed10dd848af5a820573cdc75a66bae4b28d38695a0cd966e75b059585a72515214a6114a3ae356548b76720c25753b4b16a4e59bb984eb44b9aeb4c48830a9511b995add8eaf44192666ca5b36932f852e3ea53f85eab4cba4ccb8894c7274b0d25ea0c21a79ba8931275d4e89384e6d0e374a50a95296c21cd123dbaa1023cdf9b2ce9bd2e3a4e55b0b79b27234f364d567adda484a634b86a4c4e2cabc8dcd12725aa9462e3a6ed4424d1e2f50e2e49523cded323a25449a961a2caa16ec24262cb1d1265a63f3517a3dc94b291fc589318b2bc7e974d21a15c2baf443512932f8c5e3d5f1066b95d1e2e48f1722f9215650655202baab24737e067ec9)
(br 74
(k 8 13 0x2028e98123f361029123aaf68ad4344d792846b44d38e86bdccad6aae42d63a125a5b5c92a6e245bb39c494535c908a5a2c745661a1ba5b0915292549b4f062c325376cb39b98baab29124a49c855abd0a121a75545522853a4d5252bf0d26a47cdd5263a1abafce61bb52a89d24a31b3986aa45cad41bc5499c634182de6c2693a671d9111218f96c86a4c43a1abd2f954cd94e5451e42484a7f21135cd8525236531dd6f642444a1a912d486aa69604e2da3c87091479bc92a3a4e61a676984ee610add13a24448a76130d126475a6b54088f9a415a4c4dad4475ba11f2192a155ac9)
(br 67
(k 8 12 0x911bad30849231f5688580b54172d5a58a114213698dd5682cab9698a56ed163a29292b4c2e691ac94549642dd9caf4566ba43423c478fb7392af6725ce024863a49539a08a2c345964b010dab387f86965a2c7696c12a24e9510f26894b092d89ca426d11ea90a96a94a5b1aa31888a91534d152848593453add2b66ea930d50844b5569086aa46d6ab4c1b9092d89b16c1c61a7f2586aa1b6733d2d2634ecbda42da679b2e624a9ac7ed37b2d266cb699d9c37703210a5928fa4848911259b39418f93521325989092db350bd47d833386d2c7626669ce4c5d444ce1ac12e62e735b48a9282c9c24a0a66c117ad3cd84e456cd4eb69bdd64698dd3544221492af4548dad5212dd47c843761224486aa43750a2a5aa21c08a1212916889117ac11aaa9479512ae2f331bdc2449492c7e66c152d2c26c9)
(k 8 14 0x9aa96c112560b241f44d6968f6080fb018ea4d92b517224c48b24698896495d6ba3e4abd1724de62296b9a4e022448d2e2932821bd77a5a3e4ad507fbb9b7378be2f55a23ab923abd122c99fa52dd11d5e899e6d82a08d524abd1aa31a6f5ee6da61af252d30d12634d8d1a7694ccdf9b1258f9255eded92324d505ccc949ad6031d0856485cd27013256a23499a6f5d2b5aa1bb37aee9135d7b259090119280ad46891f4ccb29f4596daaf91f37e6c569212d4fb8d649ae14a5a90b650a560c460325131b88bd6b93109db297a4ce3ecd9692235dc6c94ba9834964c34151b2c3492c7eda19e6e2d4b3a1ac90b5167809b6da1b5a6c19ac769679)))))
(br 143
(k 8 16 0x14f4c4aaaa22a33da5c744953528c82d466214648851c16866f182304bfa443e9052ff4b48e9ea219305a197c1ba914d4deaf16a17c5a9bd92554b6d2c48ac5829b8e9750b6bdc142bbabc690540d6abde0e9e1938f31f510bd99c8695d92a96bcfc569925ed35a7935282a5821e4abdb4aa486d45ae04b64d4663332f6376da0dda0db460cd6aa24a5693f64b74b9a82102a18d53066b41569934f5c84d6aad514f54882e3d362b6a2c9988a0b544fc75829512f73f6ab2438955354326f72554af5af210d59086baa42b64215a86e3c6fbda6e7e23a86cfed2242d5a084c5aa86886a3b3f11d6091d435933d4ddec32d362b4608bdab5373f8e89fb261a254876adb4868c927a34522b6cfe3b51a58a1a8c5acad90b548e9414f55a3f8aaa4552cb27e10ea52567a29f3f0952f90f3d549212ab3da1b25bb09)
(br 153
(k 8 13 0x5ec14d74c4296d554828b39b3c34a2b55a711098a9e5568b8f29265ddc6640ca2994564de2b349bba469627451696c14391132c52a2264af414a64e3d7a514d5cc596515318194b88ded5256482d3e6a35c1aea509d8f198acda5051395789d0f4f0cbd5e9615247af673312d2296aa9e8bd26eb20d75e9bc6be8d115fe974569c942b4dd9aa4a10264decbdcdc1a6bd26add9c8bd8d39ae3eaaafa7853d5764b54495a6bd6b8d51059f85ecfef6a920b510c92bdaa5dc379937b20a62e4a5708f9c9ae715eb4e6321)
(br 159
(br 144
(k 8 14 0xb514217d974f23a0b2d311d69d94ea24d22af0699f54326c970b95e8dd2b51d5ed965fc58b69a71d57834d26bd6b8aa85ecb26a32e122b6a0cd5734f23a52d6b1551cded06afd38fc5fd262f4960b59ab04424b99a952c905eded9233a784295ac915269842a4c69b24bd8b169e0f7ebd6b95cbf8b9424962f6a91822a59309282b9a786706acc6aa3260b651925a86496dbacb4d8811836d19660cd43ab4d5e0ad2848582833126276ab2432552135a6bd6be3c1a71ddb824e3a6eb4d960951f63a24572d35e8474b928d7b431720bd48a8d96d3258c152ca104ad563aa5b2d362da4756d2d8d5bd8c1356969b0d5a5cd451531489318eb4d5e6f)
(br 142
(k 8 15 0x911925eda4bda066497b3d0de40d822d22d3251a7015ac0c25af7162f5ae2aa5b61ac11a6bd57d2c578a8aca26cde9364835cae37d0c3e86f47b4d7b0517a6b89a9a74f2bf4eaf8324df032f4649969b06f4d97a21aaa9bda6af0bda28dad7dd8529559a840ad77e3f139a79ae5757f065fc2ab03649969b07e434deaf35e96951ae2069a9a74f04eafd3abe604122d337b2c19d5cda66f5e9965f0d337a06175aa97c244566f65a6c649261a6935eb5c2f4498c6d31f848a6c988b5aab4cdeafdd8245362fb2c47abcac9375566a15e4dad559df8fcbd8856b89317ad340f1657103649af5fc19031311f8b54c4deaf196bf8819bd360b547c0c978b0dad7a5ac45e864a87031811198165b4cde20650cd35e95c658bda18b9af428abd29522cb699bcbe192936b8688d19a825d2d7b699bd5ea3)
(k 7 12 0xd71629ec242f5522962f60b39988649ae5798b35d63831bb3d2ca153032bcd751865d3765bd8d70d19ad56d34b8484994bbb126b10d7c4a8c6ecf68a16db4ead7b2f635d63754f5052da9aaf60d5db5238d048a722757ad74ec7e0e9f25)))
(br 155
(k 8 12 0xa793128ebb251772f75592a623049e9375f27a52d6698b4cbbd0e3b3913d948d132495012d5a7f6595ea329e4dac64a57459856ac706acda4bb8526ef7baa9559ed2e3b0923ab697f2124257fbdeecbda228186ab0471a5f6cde1092e66b7b109c09ab21269e1c67a7a7869c742a57a830c1122d54d91d9a9bd5e5746991da1e1c475937b1925c95509aa3a675ab4d5e15f55414c39a71d5ee04a8ab6c0ad61bc9897c98abe97731556e8bdd564a0d5327034f16b4b2137b9ac0eef21)
(k 8 12 0x6a9bb090c96e926a49591bb511a24f5a7458185aa065ee44c1d2481a6a6c5935f177a488f5257b051a2103bda459205d722a4ac53d2aa457add9cc7428f166ae9e6b82a5934f35ede1aba79af6f1726ee054219309192b90c96ab5eae17210160d563ab51722136f54592dd19232572d5819050963769e1465f379912aab9db447b76ee19225ddc5ceef4f3e955564c943c74096dd56a3a5d592b91525ecbde1cce5ecf212a4a4e305459052ab3d69b5d7b21))))))
(br 181
(br 153
(k 8 14 0x25a9517a4044d2b4b293e956a8aeb55352c5bb2123e27ad50f30d8c9350796ac642f53f8f838af6332dacb5c26a952c622374215aa5ea542f4c618ece406061ba6a9115057b974f85fd7b119e83560359444202d3b3cd52a035c05a6dd06b5daaabd5898f197010895ef1ebb82abc5257a5fc7158b5e33450616a8d5a691f0d5acc642bd7a26dab11061405ab211aa2448c9a6cb5ecf4d644519484ac94b466232d2223267b0d3c8222d75ecb5624642d4af21a5a97a916a826d7731d9c63d373f6495109c325373f0b54dacf564b0bd202af6a85aa45a26110d96cf60b31)
(br 161
(br 144
(k 8 13 0x27b4d12d64a6c81813e5725cb46e8c3036488092db6d3cb688d80ad5823243797c414b5b68a799f45ca458de5ba4b5e860a346099303064ddc6f2f8aaa976d4dc9eb7496bd488d32ea9f4dc748193d18fb6d3e5a5a53d648a891d9eb25ba4c454592dd6ac242071d325ba4757a2d4d52de4da9f714048197b1d1ba215aa5e9142d425e7e47348dd31e478197a2ec6ab263e5f0c1326ea25b010fec99a84b4ff4f425aaad2083ab244f85fa7b552ab9)
(k 8 14 0x12ab947c3026d4f5821e6ba4f4a7deea20b19a94f9eb4e8b1d1452e3311312f74582b5e322d22a30548b5e3e0529e4baac582323ab6bc437166f27ea253ef6912ba34cde40c9627d51a789f304a4b4d36b513517b3d4a8a7c0c53cb569a4ca79aebd588d11ae2b8debd82d163b3f064c346482fb252add8f84293d81a3f4b081ddc5266b9fa5847e7ac93c9fc4de7e5dd4fa588553d77bd8304c9bdcf73e9118258aaa6ed163b090aac2484c769621246c753d3ca0a27a0d132ca56309b493129629b3f12f1615cb920aa5a78c134d371d5a8405726bc650d1361a26997b4b1a2344b980dd52a1546b0d75e86baf7826116a8d1a24bae5621aed182c768b2d))
(br 159
(br 165
(k 8 13 0x2ff2109f47eff0913d90832f5f3580cc42548f90486b759619c244b52091e6f0ce9f648bf8b5ca9bd831d2424b63e2d2355231f1ab218489ec346493d0df7f488c9306db1f8ef1c909711ab218484b6b371406621216edb45acc42f6ce234b6a05311826313e9c6897a98a7c2d5824897a24460a6c608609d5225ec663e0dad1989be3aaf1090a19aae64225443583350bd60a363a31b1f1225256b1d20b21091c6a4216aa50912bb263b5123a1ab092e45d84eaf90cd74e2b209b56b24d59ac844d8c9a8859e436d242659ac753f4f23a1931d15234c6497a9f2db5f96e344263b693685e89315c7d22d7)
(k 7 10 0x10935c82a13291672ce4a53558abe8b19176374662337f2fe2ee6b73a29412f33551456d65725b4dd26ad584c84a2865cf4f216b1d4a8bd23a790b58e8a6c754548972b12583252b8d5c46e8c99a85acb4a8da74e5442d593354fc769e1bb1f262162374d701a2c644657a2d4f22f4d34a93526add17b191a73582d6e29e9acded358c755f03))
(k 8 12 0x262c990ddc64a628497c556826365a324a0d555227a96d049ec76a212ab9090cb572c915f554766b4f29e0a8a3457c65831d48429ebdb25ba69c489bcbd91b6d0fe48d463b099e82bd6aa8c75090d5a6c866211da79fc6bc644855e2f94f3fdb498ae28e95512d162a519818a7a2c476a24d9ff4e3f07f649162331d8188edb45ca3b51a79ae571ae324c6c7460acd366f96d2c4f46e9aa15c861212d4dc87262aaaf458446f615ac1345671d1661fd454f9354769e29f3114537a2c4d6aea2a3a1c6329f57cb45c91d5eae61f459942b9b29350bdbbb4c34e3a910c99a9ba4b5796ac242ceda2cc8b27e6ab9a7856884b753ecb1ab11111bd8d55993e714d8710e21c6f6630676a8d52f4e29f1315e9828b57c869737))))
(br 161
(k 8 14 0x4c40d29f64c240d7ba9bab902965aad60cf4aaa6ab184ca4a292d988870b996af5af1926a4f8a2b5e7e42451867d929dc18bed2ecb391ae84a1692604d72b260d3d028da399cf999b3a7f6564ce57a1f47926a3253e3244b068d96969fb3a1c2554a5966b45064a7d3fa58649729fa789a94ac132536b50a56e972097651936727d0e2e4c96ba8e5a162b527b4f1921469a92d4e5939f25a1c9aade17725d172e4d49adbc9a9351928751d949acf73ee18b7ad48753c0c0ce4345477db2a6a4b43e7f574b27227a954069e3253e13964d2cbecf55925e2c12d46ac85ade45a823a1f3f65087cfce592594c11942e6cad39ae6e071d)
(br 165
(br 147
(br 159
(k 7 12 0x29546b92f45ea0c6b21a2955d3057a192809aa59eba6ad8285182bdb290121359a48c90bd2bac92da8c4d94ab596a3c26d6a325abc685aead62635bb518b8a3bb125b8dc98495015acb716304474aa2442aad5929528d066f)
(br 89
(k 6 8 0xde6b2541353cad63a2f424582794792c245a255d824449b2b25651160a44d6474355125ac04df7f0a51e516514ded7)
(br 179
(k 8 13 0x1226b17616a690fd824b4529ab11648910fa86a957a790bdc082753669e04a54a828248d2511c8b244db044754a4f5226baf4f26f12d5d9612444e8fe295763f60860d249a8a8d254a434f31114612d8d28edaa0cb59223aa5444608b2e7e5ac95ea1c649a6324fe4d68a324a55a868ad4c92d84b593412ca3068269cd54208e9e4fe254de4750ec95e88eaf435602c114a096793f84aa6c3ca9491378c992c2a951aedfd0ec98889c588912d86d03cb56229112d304da18301a28fc488f25b378a481fb25123b10d274c152a0c489acfe63)
(k 7 13 0xbd56498c4414ad75c97aa327a0962da1c5297a575188eaf46a97a609e496a02222d59891d86a1cff9f2a235d0d96e344469e35d0dada7a176a10c18ec34d7b2d140c91f9839924460d24438c13fd5d0a1930d4c6224f5315e86498365182324c1cc923110914e982bd08386a622ec7d2b288a44d67f21260a3cc61116888f254876aaec1bdae489522851184ae44f6aec127a56511a2af5177b))))
(k 6 9 0x1c438a3d471d069b263ab523a06b64c760696c948490d8e8246071d25ac911d81a5a6f12d1bd9616a6b64a7f169b149272bd92869d24bd8e89adb48ea8e5ad7))
(k 8 15 0xd6192146c98e9ac2d5828f25e2c9282ce4b4f5c8a7e0c6aca4bd93913779557072584cdc33e9f5c8cfa7c96ca44faf25eeab2584855547454244952984a6c949754f64ad79f8a31ae272bd86d6435e921930d35d7b3d25a9a92d2f67a5193515b3d15a1aeadd58d71fa54de2ec96b04a4a220723f5b65ac925a48939888ad60af50e1548114a5325a9aa7a519fc324bd9ca8a27264a045eab65a4b4910aa4b55abdbf8912c4969e5ae6f139648c4b262219bba95b395e8c92d2813624e94d36ab65a8713d9c9e89add49ca1b592c68a27a50a1b8d13950a1b4543896a1a7f1825ecf42f49cb3aa12730daca1c2d935294ae9528ac5ac73e096a95aeb9272bd51880d1537091688223ab48ce57addbda2c28f42be85ab258d4044095a2c6e6a13072d9a8a2e046268b4918760ca3569032daccfe4f5b)))))
(br 79
(br 163
(br 92
(br 144
(k 8 12 0x49632bd26ea88bd534878cb543754314d1968a49553195e8a593c9909b09b26aa7022bd768711654af5aa3556b7d029745a6a4b195e89121c9283ec668abd6e93752c1cd1a3d92a1b2e257443b76065742c8fadd578dd5ee84578f6458a0abca14da0c22ee69b8bb25b3199837a6e8ba185d909c1a1c9888b509a92328b57d34bda593dab970d51aa55818a8b555e50c6e993353682ea5c26e86dd54898b556aad)
(k 8 15 0xa906e9ed53630a5d7e5a17196a3311a29245284dcb50612f03153633d9b423345426c6910929251a1a2758c83565a490a2a5b196accd52495224a51b2329accc46e6a27425ec649a2a6632cc9a375f2b640636831969736cb6ce56c459969709d8ca12052d8f16ad92422292d8f1664d9fad9b65b5f9e81b65a8d01af45cba74ca6ac6437454b563208d45af496b2e4b9b11d9aa4a1b65b8328a496f214596c76ce212c99898e968724a13aa1b24c62ec5dc245dad51a2d4a1b253603469ab596c7416a733d94259d16329506ed453a1bb6d1163d9ae116711f5ba1ed929d96868cb4a11038eb2612b1109928207095297ac92a247686dd388d7548d11033db2464af4578af12254af4faa1b74344d257ad632a3))
(br 100
(br 107
(k 6 9 0xbd4f4b113a146712355a40c569ab2d5484ec642752d92aa57b4b14a8297a7b14a24b5f071495b2494c1a1e96855680c67d6cc949286ba5ab4968d61aebe41b55529b)
(br 132
(k 8 11 0x26e731b24a93781a6c4d851b7552242dd4352531dc48e9620d548d3c9b548348e6215376906b1527ba78e66d0f62ece64687b176589cd36d91f83da366d0dd81a448d9cc4450348881ab49515ab16ca6cc75f24a468bb2a4868a93da367d15291090aa4f62457623a78ada8c632365da34e60a941896e0e9721176d91ba2d2d528a45374d23626f360d5adc851b25a81e6d5240d2e3644752566ec6bb24a556077b0d92ec7b96d6c9aa4b1baf842a6c4aaecaba06a926a4aa061b29b40f4e331214b5033584b503aac843c90d5db65378315ab8aae555318198e9687)
(k 8 14 0x38af410ebbaa64aa523290cf49990d9c87d20c6a9b29b96c44369b22354a40d394887b32c46c6c3d8c65ea0aa513da191a9115f5d92db193503ecd5622c4d76b32e0623a78b12d45a8b546d34818b5b59ec82963afaec318e21c6d226f4d57d1b1b398ad122bd0bd35c6ca59063392e4355514c4751b2c4b51baf8969ae96bb2e6818d8c45032b425b194eaf49083e48b2c8c896b2d2abba5811d775f11b038d98c8c89895f9adee068d9ed0e2149091b82ad4b18398dcdc1f4ad031a452abb12d1f83edb45149ad69a24248a551912a8ca4e0a082cfedad94b503c1d2c092e0e02791babb40db21babb4886b2021b12d1fdac7b5ad7d371d)))
(br 94
(k 8 13 0xd711d45a370527251b74485ae6e98c4de3644529494a592a82c6e8a0ea82b64b50d92d48768cb46891b9bd0c28c8b445b23456a53c4153f6892d2214b68cb50f5f8e892a3b0503c9c4d1b68d60de1c4d1a5db456d4b25ad75f45cb5ae8d1115090d2d44f4a392b753152841c149097611a7d20e8add57824e42a16baa427acba292d040d62b53172da592c07db1a973f25a44a2857ec78b04ba29672ab8351d2e5a878e8b540c2ce972d1372968325a433106d54842a0c12e96b5688831693ea2c12e96bb1764f6d61124ba59adbb45578a2a9241cf4819030aed67b20a13f4b6d75f9ea428b2620f37f234e2484389b506243839292d2ff2114596dac37a4d163445793b45071248711428336cb46a8a29c6fe1e64b2125d2daf19)
(br 104
(k 8 13 0x8686128e3b2d25228aa5a8e3add04b68aaf8da3b0521228e3a414376136931d0c848b30a356ac65a6e8a2cb60a4b51d46ca29af3312d589ba2372d82924c611b57ad44a50521225a294535e6629ea5106514d6af5adfcafc445da6625345426b6425454452512d8ee0e96a32acd4828a316b2d11b5641859996d2e9a244b582d155e2bc51d8c28d3a5356b2d8e94b4b44eac5af19051cb425ad7a59aca29231b5986a9ba10f2da5c257608596c6c49829e0b1b6c91b2367d96c756a8d)
(k 8 13 0x1052d44751a2bd523311d8296a24b09475bb5f11d4695208cb58a50e28d2b63691c968b20a306236ea1c434a291dba634dd2c5694216d4c55e8eab44751aa596858c74ab941a890d12552b074b11aa0c6edaaf8282a5632500c77bc1922792b6424944d54218c354f450aae48a3553211224355319a2abc5880d6e6b1bcaaa25a8515f28b1958a44a291a4db66c618c122be98d0e55536b110e4dab4366da5352215aaad36d620692d5706afa5c75bacb15e2bc663753112d6ec26be09557921366128d12d84b76961378da6c1e4a10cf374dc84464154a09229bbf88346c48a6d1b2111b26e028cc155f454c56ad5)))))
(br 141
(br 92
(k 6 8 0x3ecb44e96a4b4c6c925ad525a0c6c9a19669b18e50865c7436cb592b125a159b1c6458cfe4d4db2d6a892a7492c24254a53f81fe9f8d36cb59287)
(br 132
(k 5 9 0x103ac898b650356858c942c64aa52a21fd0336706ad8e856c0c4c64ad96a8cb3661ac9)
(br 142
(k 8 12 0x8d25b1c2b6a22ee020fabd5a8bd0d23fc950d18e14b2d5dc060ad916a5882d4d952dc60a0d658ad46c96a1fcb5528d918baca52bd48c14961dcd916a16ab152cb4e6d126e5265a2b49b8d12870196c1426e5a2069b6cac6f22d4a7dfc82da4bf991404b1b498c19181a6d435882b5015aa6cd989cecf574382848ad263a592eca2c2a4ce425cc496a6218e9b14f80ac399244c6b5d2c5558b3985552abb62d373fa88b10473fc144e6869b892cfc35d2f16b19f450e729ba442d6aa497161b21fa183fc149aac66e7331625b9f3668687080b1e5a42922202a507980962ad6c8288698292c472a258a023f5aa6f06c9)
(k 7 9 0x6344b54bd17a952c4259499489525a94a845d98f016c831afe46ca43d9625a9cc469625e8209fc8d5a92da30516a564a8d2e1a21daa2a2ac92c92a5ab10bd5086cb564b64a1d4a2d4588b525a86eac96c90b53bb553731))))
(br 161
(br 142
(k 8 13 0xd92e45289ca8b3dacaf4829394b4a7be81456eaf6073dac98c0636ecf58e03ed918e07db2630e78364a6c1b3b32583267387149365373f3189ca5b870c3b667b3f27e5149fb660a2721929b9fb66b26330280e0f162d4828dd9eb641b32d809222d480b649783d58d992c516724d98c969394b70e0c7b75b33d9f86c92d364973fc181baa56cdf427add6cd649689b9fb24c78b23aec068ad65b6d19fb6989a48cfdb4cfe665ac9b284e5096cb267a17d26d8bcccb46542e4c768a032d64a6b6516d2cac96ccf4c64d53f025a7592324ee0873596d3754925b257a4fdb339035a1c62d460f92c9b6489fce44dd26fb2dc1d2c5143589ed14976335d7a0dd458a2a44d76335c5a89edd5929b6c864b661222c2457a649ae0616b8314594af212e5aca4459b25ade6ea1ccbbc1ac42029bc1d2e5b6b)
(k 6 10 0x27b3115b5693d63c244dc29458b4446ae55a6acb4518a5142c79eb761329152253634068a1052f4962f6d7632f32d988bd1294b57a8b26daf19))
(br 159
(br 177
(k 8 10 0x18f092d6d713d84ca425b07252d64f6b25e44f6b25acfa91b89790faac94996e0da31d065cc54a6b8a535e524c4c91053da9481916d792aa49885aa0b6d4c6820dd9ec2652183c5e3c416da2c7077d1659893d414f6162162d91fb5f06c992825420522b165b74638770a2ac5ba6b5db64247024f66252c1f64ab1818b50a2914ab263a9b09ed157a355365642d5929b0b59688b1927b2d64b5e9f63a1164f4f78b17a6aa843567b315c8b905d4592d25ac93daf5af19)
(k 8 11 0x105474929594f496903c1d2e3a8d06497b030c9a59f63a494b55cc6450a3a466b617284cb503c59cc0c992c246585a64ab164c77161015cd140fd9292a5309ad892c2486c74496120ee5646ca5ac935db63a4243264a8ccc4497064c6b2202c724456a06d964c74c78ba5a6c2d3254d91d1aa5ec66d64a403f3ddb59282c96b615a4292d63b248ea4a8d25b192060969b0c95e9ad0992836592072c95897a6b04b214c764a6e3b830bd8c835b252d8edae96d7))
(k 7 14 0x12514231b4f284acde73eb90aacf65207b64e7d795564b092621f43edec4c5969b8e8c1d6414aaae0e3a416ba0967f10598a6cb9092d173e09e852591dc1a9796222a52e736cb23a55583ac8b99edae5a11d5888eb267b7b063cf6522c63b6b23a19325568aa9433d6eb2e136313d928a52b692d3c928b1a5a9bcd92dadd65721624f6f2aac961303)))))
(br 73
(br 163
(br 107
(k 8 12 0xdcde253432d881a95a6c116337881d0cb6c906e2d88eb05a617ad304f456c14b8bd69d8c355821bc90b4d7b4345e2c2cf2d2c5733782f4d6af418414e2d120a8b166435059f8b1819ad2e14d4eac425ad158c1494a3a2cb1d9f88b0b1256066b96af5a76b0c14d89697a3272d40d925bcd84fe6b21b9845b0468c144393d9099f16c8b92af5a75b035a5c514d66f11a8c9a634cad25b0535ac5a20d59686a9770675045e5d2e295a6870d58c9a69960828e5a3b0b4ab52e105cbab5473f23a6ac0c21d5212e25eff3f1596c9f9052d81d9698196d0e254de9b64859cb4a910321b3fb4828a90e5e062ff979fa0c9623446c9567190ae243672d21f969479252a4af3f242273978ec0cd6112372421b5a20e2791ba0c589425724a819168725b4d7b4b)
(br 132
(k 7 11 0xa54b92969c741b28d96ab562d10de14bc1cd56d5782a42ecd55f4b11b1b16615e5ba58a745cb52e508d12544a92d2a75543c943e9254ab55a6c104ac869e24a4da36875284385f15523d52875696c4342b5482ef35569d4d74b5182d91d496b258e6c2aad537642326ab96caed4cb9cfe4b5b0dd81c6d4ec9)
(br 142
(br 94
(k 8 12 0xc136468982b529665a3681a444b45ac0e962c45ab0636af0de24337b5937236374310616251a442d582afa58a32ca5ad8c65a968705a92e96af9684897751888e5c4c50627b653892c37a2d5f4b81c644181bcfc28acb519c483b18ce2970314b27ecb1bd8c8f3e811d8ca7a3d4a0dd90a7b031033590398d2c4dcfa1ba4ac0eab1b578259f46b10647aca22d319cd2cb48b4b76071b2621632d52d1631651a9721a9b2d0ed3)
(k 8 12 0x811f47e94ac4a5a645a84ab4c459b43e936b51a65a83398f0622cd31a71b52e9a915881f5628d2c6a5d45b2cb105598d92cc4b459c6c46d4b9fb4e0ab55282950569cb434e7221ca50a70596a8c82a3234d3b450e213794a0aa546b64414659f51a0fa514a41f67f0569ad562d1080c84c5d2da634cad21c255a6122d34386ccb448b4cc6a5048a6d6a8c89ea95a699c184b96ab10b196a9652c114b1626765841a6e9b15581c6d4e03998d96a513618d96b11964dab50e244255a69d11a4dab4b48d346846a5536296b48c27d18b4aa6ca2b5a68530da90a5519136ad15353cb49cda662d19316954dad60ac9))
(br 152
(k 7 12 0x6f34c06f5ec85a76b1925e9662d40dd0614241a1c96bd69d2c46410719a288792b4d7acb0bd698d31a68bb58a90deb31394b57a5164ad3a58a913f92b4c2a269a1cc60d3b19bc69a1ece9fd2c9cd4d96a509f84f5a6bd819aed62f4434638cb444857a09c8dce2bd10620c4f1da24222bd41b4496d3a5abc0ad90ad5aa23e4065b4b1b311121828d3b8d4d929b)
(br 87
(k 8 13 0xd596d8cb1e2c4465a1a70390dac40c4dcb6da0d54dad66a17a5b69d6c9689bb757a20cc10c19ba6c6085aeaa59cdd7a8db6896da40d182ca52dd3dad8b105c9cdea25a466c6e23c4e4b606b5242c58dd556064b496b376db3af5a71b20a466421ac7d535291678da644792948b55a60c73520a595624156b190105809f6d31b11b3e9ad62d368821a8d9696b711196a96b2960812e970d4a4a5c94588832460b1b11a0632d99c8691b35a0c0b66706143a0a838ddb5baa908bb584fc565bad8b3a0d372ce94a6f6912a484a618cb6485069ba36361063e8d659cdc5191a9ec84235662347503737927d9d828325cb697191114a43773f2181889121489f433a3eb6484b4c0c4192155437643673592e960914181bcfd5527296d9d126b2720d68325da4b396a23d128d8db4d7b45)
(k 6 9 0x2964b69af4609963ac352917a2d6da0faa9e2c9eca4438c13e91ebd69c94546024893725c5aacc4d952cb2a2948cb828d42ce876992efe4a46888365c151b1b))))))
(br 147
(k 8 12 0x6463a0da58dd5216092525492c857ad306fa0864b5424b6521b116095d64da5a616c2435d6092110d43a0592d30484ea43b264a16c64b4dab4107e484df37cda6c518a710d4890ea32d83e9af0d21a4e535d38fc10ec986a045e8bd2d92590d742728760886ce57a2f486a6ba73d843c3490ad42eaacc3672bd2ddcda607dbc943352b235444af642484aca96f3259bd6c6aa6e4748e9aa10ea586b046b91d35eca435791452b90f6525af5a62250d14a44a1b77086ab4fe69a1c12b0d10ead21abd5196c5364a868568ead737aee43a6d922f491146a511aaf14a57851a944754a325d748af4ae1795e992910c73c88917a8f51a94338d313abeee4b1814a83ab25633c94d1013c9d4435826aa64de1e435567ab2ce9be044351d4cd26ee11d4cb041de02d51fa6d6b4b)
(br 159
(br 55
(k 7 11 0x192326a21b3b6a871d4251aa305e8bd65b6e91988a332c28d967d11665a963ad32528488b0becb8e9250a5a964b311162d45154658a44aaa96a565c75a763162207310b1baa96b2c756a0b5a59a71d6dc4c57523b4b5a84749eb569d8d969b1514d6965453545898b548eb0536af)
(k 8 15 0x136d30cb9b89ba5925485a7310c9a5921197259bc24475a602c4ee5392da71d1a634c96a50265831d69a6f1634c9b52ca592e69c8469860cd4d3a5c755e17a4db4dae137adc9521135a78d3b195e4dcc44966e31dbb09d38fc698d315e5bad95b0bed34d828cbe9765849573ad96c6b89ed14adb5e4a9084d8589dc4f17d978b0b13b882ac4be27dae3ad313865a5c45dcc27b452b6d792a420589f596305378b2e6b4dae3ad31fe3c11d52b042c522474be6baf5a61a76335c4f098a44538b12fc745eb5da68bb5831e9f090928b190af48b69b5eb611d6992c475a76311a242bd6984957ad345b5e9657))
(k 8 11 0x1212437714b92a7234d770bda5abc2b44cae35d6aa6e433117758f069ea621829b155bbd2c4da973505aa6c446ab4bbbb4e431d069d56424f5216e8b307564db4aa8bbb2d4f64cd4adac6107a71f8aed3929352aad38ec243549cb761240c4e57a63a0a2f54569e2c9c95581a6e3a2246a94f1ba69e2e3a356123550534dae8b1ba30e5b6c86f4dc5ab4e069b90d0c4d92e25ed623b69cd931a5864cc464b164c696d7908262a0e6d36505960a992cc53da5b24282a965b76131f))))
(br 100
(br 169
(k 7 11 0x4e484c844488d2a6f74b038ac440c8ed317254997cd882cd6e61124f17a8369a8c15321b9a9ef67b151242d39892126a69ce63acb011c848ec0ef62f72165884a73692832547c8491d9c925354dd90e0c4767290c17362e282c84aaa0b2520b1d6982b5035c5470920a818d3b8cc432d5a4a865e0d8260e071d03b3788ec0c3661265e431f27b5e969b)
(br 49
(k 8 13 0xcda9c98aec10d60c75316591d21a8fc2452935c8cc5774b04864b2daca1233669a9c69b2e3b1b1934cd364b5830c18ed2d965cc4b5212439f2de6d332125b47925b978ed2c8484d9a54b15f96a6acb8ec6d77670b64852e4850905ec854e23dcd76475310ca2ecad0d36589dc8a549e93d26b0dd1a4ac18ece436498c451f5dc269615a86b5d319990906c96d4e0a760cd5971d8ddec6b92115a135b4ab6f71d03064d56a163acb4d83063acb060c75964740f31d52d67365b121bda36832aa65b4d4f03)
(br 129
(k 8 13 0x1bacb02b696a32d85ed9fd3c7596242a312d4d51923220d1b1d51d2d1b096a8e3acb0d76a9ba14ab9102b694ead8ea6c379b1ba2d234c9b52c767235c84826c85ae9b3741a6a78d8c1659752425186d371d9a9753554f0d652d5b146556421b4dc2428c36556961a6a78d83052a137975550b690adaac844d4a53695542a8d971d96e0c4d9724b49cd7c32ca396ae54a26daa25a9ac744b546b96e8a928d7a7b)
(br 179
(k 8 13 0x25abb2b6d309d2a5360d247242cb1ae5b5185e8b94644d9a48e4316d7625b4b53d6312d4d8ad518dd6cc96d8d774d0d7bfad30519e6c46d1d9c88eb64b7ac6a39691d25aa5c2aaa2937b25abb56d1b9ae0c2ec32cb95d91d33b9abe176d50862caf5a67b0d796a12a59332422dd6cf64b4d324228ec6a5e6c69ab634f062132d147632ca4d65a8fd2f3633172549ed365cc8d91b4782563f4b4d896c2496c744b5bb4d414679b2c623b2d8de0c5c8a32e5124251d4788ec648d8bdb1a555b419ed764f12e25abbb98242adb49729b04dc76d226c9d5caec4b5214d963b9996a3090a5b6932d361524dda452936b95d826cb74b58c56d354633cd85c9529b086ccef625b5fada8cf63b)
(k 8 14 0x1472daf8bd6992d34d375b46c424cfcb5468d851cb41dc6d335d8d364c0d2a396d8c69ccd379b29e1472d4cec64b5335d8d729e2c69b6bcb466cd39689b92c26b608f832ee36330d79696367e1234c51ae4a94d820c52a8e5b634cc699071b5d9ec14235622d34d8d3212b1dcd762669b29699aec54a3611e9996d761b24e63f4b4cd361bcd814256aa6134b0aac4612bb27269ac623ad9213112731fa589cd8c47e3a4951f2228ff1e134b19a6c5a4a4cd54f1bc1890a662a47ed30aac961217b39b184dcc666a302a63f39b1a66bb3d963262972b7731692a4a74d96924284ae5762e6472429b5183ca134b46c98847d2b09a5a379f2e7632c68d8d984d344e63b0519e6c539462664cc54ce6c6a3b996302f54725476c7391631baf8a94cd1b4b9ec777b)))))
(br 94
(br 105
(k 8 13 0x28aa11554ac7450ae43a8a148a942464a2ce45cb58507d9092dc287b22f3f455c852c9e83025b2ea645a4662139348cb2c77ba2d4c3889c92cfa8b8ea8c45888cccc625496a4a9d112a96b8710c61ac4e950a5a0da20ca274aa763a1114193c8b24a8e8495071199a366352aec2784969ea2c86a623a630b914a839892108e41d16a6464a0a5a8c89190d16ce464a2c851d242a2cc6064ba591d23a2075527214c6b0a63599c8390d9f361b089818a2a245165296ae6ce4b24a4b4556f7252422435525b6730962dda78419344b1296eda4a7a34b3ae68a5563a638d820f06224964f12a5ec516cf1b262bdacf4b4198d76af)
(k 8 12 0x23aa32ec22dba0ca471ae5b27add5d98c2950650841aec41946b9031c6c90dcc1c54a83a785d91c2296c4894f4e6421c54a83a2abdbaa91ae09d7b2376d04eb6d144295257ae4a2a431d6e82706ca8b9b94db4d72431d8284444ab061a0838de6e9f6d15e65ae4a29630974bb682d8ad6cdb70ad7060e6ec630636566962e549196c12f2d8b44aac46be027b9abebba1c765a8d196908458b641a9c3a92d27506a35c89e982cb09d5d8cb5383cac4b2b4421606cb51cb63a222a911d3688399a75ae47d1d08e2d8c10712389d1a1750620cdf454c490a5a45898e7e062e503106515aa5965a1dd9f2e514830713c91a22cde13c356970341e5ca58831d91622c26367a5a0e0647cd92c20e660cbb7737458d9254141b4c14192d6ee5c2750679a598d5f19))
(br 88
(k 8 13 0x26dae971036b9631825de6d5b2871f486128d1825b51a182688c6345168d25a215090c645cb5721f4850facb60b4d4b2506360d82688d12e435eda57e8a445466ca949a98230642519b2ad46852da260cb6321f49520240caf4ab44a284ad35110c68596ae44a852ccb969b5a251509292126da22d46a2cb572a569c7435c8d4a945475962621ae1468598b4e4a1168d50cb3d2e3b2d68c14819764b840c96207210fb1b31b2c31aeda61971b0e2698b2c65a224446467731798cd2c49522d365abe8a444953648184a9b65a515036cb44a5aa255597698c1cd4818f646d4b3186340f0628c8bafcb4da2341f6069b6c93948b2e3a05d994db2d026994750f653cea9d968a2deca2a254f90b4d72dd)
(br 106
(br 93
(k 8 13 0x12c20a6d96d8cb99a64b52941737330f62e4afcd943af94369c6c495a623ea926d83066c1d2e4252d0507b8883357b4e6624283414dd2425a60a484b96ee6c777b14a20c47172528cf360654dc14a2b74964854b0ec9b1a658d1b96e0c11d527b04b6968de6c662125ccb70681136a89456e91b69a942bc5ca3e9ba5836a6caf6992c9e12db9af634eb63314b47d3652cb609523d5f4b46d6319852d365b47c5691eaf25e6cb9abe1532d699ec4f671b246c8e2f28d2bc55e437ba589693c4291da60eadd4145950d4d8d73476f23f2c98a8625a88a6e96d32585388f5f34cf68b)
(k 8 12 0x5085b28506d312114a4b54f2569c244b55345919294176824ea8536d728a54451542a91068d969678cabc3d94b0e25498496a324d4588310620e367b24233a2da62372906d1b94594c0cc0a53531528910a28444cc4ce4d12942894c0d4318d268baa1549d5364b54516769c242450607523aa4b74b0a932ed3c0903083cdd9e52036d312d65da637041e6ecf293a853167699cc9b1b16d24294d048e52c96a9a2d5e34d5b13622e5a2be8b8dd64136e6137532a68b69c854eb9))
(br 82
(k 8 14 0x1350918eb4cad9a64293948b742032db6b64968911231d6e91d23a8d6cab4224495ae958291d1234523a4a54324a9184892a4471a2b4c8dace2ca3e4a51da1b65babb14542413da2c0d3a1f54384c75a628c8d92584b4dba0f6a31115d87b50c45d2d2ed70ad185362ed1a15a47d36970d1afaa28d42b2c8da220b6a326c4c576630429967bc5b362aecf9eeb6a5a2e4a16352d16a38eb4e5ab91459aa8652c46aab092b6426964ceb28507da2b2c5252a5c8da1f4f227b034684f6077b19745aac75a629f592670328a92b4e23492d7eb2364ada4b5fa5a2c24a07831365da361768d34c18536364d35d93ece818cc4d859c9e819b4a594bcda2d1a5148d917256992c12d5e11b259859611da306cdb63a86d9d76136d74b8a5e8d1d6998e5ac1)
(k 6 8 0xc11354f572d3035e66c18cc344744b468650ca44a34955d9a3050da20b1b2731d1b34557806742d16529ab4d72dd)))))))))))))

/-- Zero-based cells; `true` is red. -/
def cells (c : ℕ → Fin 2) (i : ℕ) : Bool := decide (c (i + 1) = 0)

private lemma single_fact {f : ℕ → Bool} {v : Bool} {p : ℕ} (hp : f p = v) :
    Fact 238 f v 0 (Nat.shiftLeft 1 p) := by
  intro x _ h
  have h' : Bit (Nat.shiftLeft 1 p) x := by simpa [AtBit] using h
  obtain ⟨hle, hb1⟩ := bit_up.mp h'
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  rw [show x = p by omega]
  exact hp

private lemma redAt {c : ℕ → Fin 2} {p : ℕ} (h : c (p + 1) = 0) :
    Fact 238 (cells c) true 0 (Nat.shiftLeft 1 p) := single_fact (decide_eq_true h)
private lemma blueAt {c : ℕ → Fin 2} {p : ℕ} (h : c (p + 1) = 1) :
    Fact 238 (cells c) false 0 (Nat.shiftLeft 1 p) :=
  single_fact (decide_eq_false (by rw [h]; decide))

private theorem one_case {q : ℕ} (hq : q < 119) {A B : ℕ}
    (hcl : ClosedState (q + 1) 238 (A, B))
    {c : ℕ → Fin 2} (hA : Fact 238 (cells c) true 0 A) (hB : Fact 238 (cells c) false 0 B)
    (hs : ∀ z : ℕ, q + 1 < z → z ≤ 119 → c (239 - z) = c z)
    (h3 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (h16 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) :
    False := by
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have hn : ¬ Goal (q + 1) 238 (cells c) := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        obtain ⟨i, hi, h1⟩ := h3 (a + 1) d (by omega) hd (by omega)
        have h := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
        have h0 : c (a + i * d + 1) = 0 := of_decide_eq_true h
        rw [show a + i * d + 1 = a + 1 + i * d by omega, h1] at h0
        exact h01 h0
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        obtain ⟨i, hi, h1⟩ := h16 (a + 1) d (by omega) hd (by omega)
        have h := hap ⟨i, by omega⟩ (by change i ≤ 15; omega)
        have h0 : ¬ c (a + i * d + 1) = 0 := of_decide_eq_false h
        rw [show a + i * d + 1 = a + 1 + i * d by omega] at h0
        exact h0 h1
    · apply hns
      refine ⟨rfl, fun x hx1 hx2 => ?_⟩
      change decide (c (x + 1) = 0) = decide (c (237 - x + 1) = 0)
      rw [show 237 - x + 1 = 239 - (x + 1) by omega]
      by_cases hx : x + 1 ≤ 119
      · rw [hs (x + 1) (by omega) hx]
      · have h := hs (239 - (x + 1)) (by omega) (by omega)
        rw [show 239 - (239 - (x + 1)) = x + 1 by omega] at h
        rw [h]
  exact hcl _ hn hA hB

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro c p hlo hhi hF hr hb hs h3 h16
  have hp : p = 112 := Nat.le_antisymm hhi hlo
  subst p
  obtain ⟨F, hF, hq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_case (q := 111) (c := c) (by decide) closed0
      (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 131) (hq (132, 0) (by decide)))) (redAt (p := 118) (hq (119, 0) (by decide)))) (redAt (p := 97) (hq (98, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 130) (hq (131, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed1
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 131) (hq (132, 0) (by decide)))) (redAt (p := 118) (hq (119, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 97) (hq (98, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed2
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 131) (hq (132, 0) (by decide)))) (redAt (p := 97) (hq (98, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 118) (hq (119, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed3
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 131) (hq (132, 0) (by decide)))) (redAt (p := 139) (hq (140, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 97) (hq (98, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed4
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 131) (hq (132, 0) (by decide)))) (redAt (p := 137) (hq (138, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 97) (hq (98, 1) (by decide)))) (blueAt (p := 139) (hq (140, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed5
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 131) (hq (132, 0) (by decide)))) (redAt (p := 114) (hq (115, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 97) (hq (98, 1) (by decide)))) (blueAt (p := 139) (hq (140, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed6
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 131) (hq (132, 0) (by decide)))) (redAt (p := 113) (hq (114, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 97) (hq (98, 1) (by decide)))) (blueAt (p := 139) (hq (140, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 114) (hq (115, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3.result
