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

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2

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
theorem closed0 : ClosedState 112 238 (0x40a000000000000000000000000000, 0x13c0380008000000000000000000000000) :=
  (br 135
(br 108
(br 102
(br 89
(br 80
(k 6 10 0x1551aaa6a2f2529a898d50de7b94a744ec6e8b9194a60f1b12e1fc4ba4c24a5db4894a5ea6812287f24c816a90745cf62aa495635647f4d0c21cc97a7ca53f2d)
(k 8 13 0x2529f05869f23a391c2053e17a71244ff07113a981452989d4ece093b1d4e6e54ca48bda9d8e8e6713e1419288dc867a8952adc254379ba2e20f3b4d4ba9542052b2d3f8184811fa5441d02b94f890cf42833d96a5412da0a550220e814fae45e9374991b4fc64ceb509f4ec8626c4a96a54cb44fc6c2c5369d1b87b2928108f46d53211264eac62e27c91a766b05ca6c952a93b968812c53a7f8389f26c58a756e2a69527c25367a99179d9fc29313b3847d8c243a7bdcee6e9326e09dd859fbdcdea6b3c7cb3a2e23e735653b25a8cd8e6f5b339bc5566e2c5aa049d4e83254092318324e6e4a62753058b56333b1498e893929378cd8cce0e23eaa440a565a06558c953a97))
(k 8 13 0x11929a30d048aa0446c9741e3241caaa5c2c8c2a596a84133a690c1378c8b69a9350ac42d889137b1a4f1522a5b28e9390e7b99893964a11427b14d939ae461021ac54489421a87d2848707094d35078d9b42850e7b39ae49d8952848c84ca7d433739892a0418cce27cf28f14d92a75620ce590fe8f29a3b81ee8e671dc94c1ea613e67b19cc8aa4e3b967115d390d0f330838d6c22771938c4d729b2769487947c9dd8d330fa99ca444a4b53399254e8aaa52585419684d9e69a7b0d58ca241cd3e2666b2271f4dc5572b7))
(br 92
(br 137
(k 8 15 0x1d496cec52ca43fc9c4eeee4551f0714a4552d4d6be4d4ea0f6a1949dc1be5223c4eeee16aa1379fe0e1bd2926a4694a4d4ea0fc6f94abf67141b386f47c1cce14a3adc48ca5a9ad7ca9b1eaf8df293b8a094483a2a710a8c366a94929a0b050e9b08fd05351415493b33378bbcb44ecfeb5157253532ae1c549bbcecfe6f83acc2467fa785e9fea65dc454fe57ab83a97b779393d09d277773f93b459f411b3b96a860e56d3b12dad92d4d69e096299fc3995e777729e3f92d4a6b628207bb58ee537f99c9c3055ba7e1d0ebf0a8a1e661bc8e88fa6ea74914f3da3a6acce52182650a24b50e24652d50a4a865a1375528652a526715a091d16755116d5050983555865a8ea96762b486a6cb30f24351a21a8d4e8d51372d1ab0d50b066ab7)
(br 89
(k 8 14 0x1ef220fe9b41d3f2d20e1ed37290a527cfeb522e2456eab13a0e67f0ce4f5071be5c8ba0f8126f554a8952e65326a6a92b3d41d1e4544de2273449071379999c44add366f0409ccea4d8d554858cd53a26c9f2244fa056a45cb755c7426eee156734f83f89f12d919fd4347238bb2d45365a5265214a0fd3f4d272755a9fe0e4a494a747d23202f3d9d65291122ab5bd3c2549b3382a6334aa048ea94fe1aa73055632816a9627f508446a69d083d05424d8a09fd2a8113a554feb1065aa912b73786f23c8c9fc4788f8e89c48add573b)
(br 145
(k 8 11 0x2763bddc9dc5c509ec2f53a731555489d358a1142556229d39a1ca381421bada8f079da2c30ebbd8d4743816a53b986b1ec3587673c3a1c2d4a61ec8f4700ec86793d95b14c3b39c1e9e2ab7116a44a1c1696aa2b5b37ca40de53d1844d3cd61bc4a7068a9ac379eeb74d93a7c9c894c7e765d553a788ec7c2188f9263b870a0c7492c0ddd0e0d5bcc462e44435943490d73d09ca357e56888e2c6ba7a7b5509fa6c364eab)
(br 153
(k 8 12 0x2fa5446adc8f24e1e65253c94a9b273aa7c66cde06f3dca54d938791bc3c8df273b8a68a27b5ba6c274d60874e9ad6e24f1529ec102576b938ecf27b087b19674de9e60c1d4f36b939ad3e2944ed1a672526d10e183552951a1ed429d0752cf474dd1a3b8d3d9d0eb51155690d6088734f27067d3adefe45443d9d474deea4b51f12753e5355127a9c369a794d90c4e8952948f5d81e53a7b18214fa3dbc9d879a7e9eaa2761a875b82d6cf590875ad3c60955434b5a6c9d3e17c9f49c1d4a3ced1a16749eb66f2353e670e26092253cf64761ab714f2c83a9e49d1aeaa3054d0f2758683cd1d1e874d94c4348ba4e7bad8286b36115550a9e7b14f3dca45464f0da693b137592aa26d432930b1d52941147aaa3f59282b1c9e2a73)
(br 57
(k 8 12 0xa3cb496a8f1f07727296ade3f5b0a6aee6f1b20e26eb0a869a41d4d8892d8acac96a16222598dd3ca394f8dc748891b4648394b2dbb92d14ab76a8a8a963b3b28e448d515761143295292b050a9537298398723e95dd447ec32d8a888c6cae8774ea37291410ef6152cb69e2368941c9ba0f290b752cb67614a3daec4a97eab20e21b512ab2d299354a4ee9f03f13e6729a949deb621b39a39994b63e9b938a8a82a509baae23151374a53e4dc1e3b531424e8ad8d73b45821cb4aaced0e284a515552a2d6e41c8a9ac465118a94a839d44768ea7a4e874f812b4d456aa535432b0218dcbe1172f8dc5f5b11256e2a6b558c0c345364e14a5128e75838dc2762286d1a1e49a9d53e6714d0d6aa50846c548935add3763)
(k 7 13 0x4b441e3623e5a37067b3894c1c37a8e6747883ca61a9b0a53a95626e752ac6e253474dc7402232d3c90f562dadcf6182bb11c4dc1cfe11d4b4fa86ddcef4f15609b3ccac83c76f226c4793737aacec2947b5d896ad4aa976256bb3a907949bd3e1674f99d4729a339552c83aca54d869fd361bd5727))))))
(br 137
(br 95
(k 8 13 0x2dc82a10498ff3b8393b4ba04256aa4956650a742de6a2dc7594c34b6a7a8c92a12a9d0ada0902564e23508ca06da282ad8e966aa12e91cf494ccc48ea3358684ed2a4ec1c10d7a9715a1c53ab75996307b949513a9e48b1125992916db4354ea166754ec321aa750ae931353a9ec5b59509cc4e895129b68a0ab63a59aa81e682d50c19aa4b291124a5821ec8ca52d516db4485414d5aa15a3a89ad594d654249c3044863b759e839adf233066b4f1512d72993cce1a8716e94923115a99154953614353142609ed0b29a4921355531aa2b61b23183299e82752f7723a11da8dfe5296c1c94aaa355299ed5e767d)
(br 93
(k 7 11 0x47429f078dc6423cb35683a90b5150ca42dd279ac343a96753c11ebdc68471ed0b49153428df3d948969658ca53079d9f4508a0a54485413c916ad8a9412525051ead08d9d89156682a183966730938ee25aa15b9cea62dd210a1968bd92d051d8d84596121506ad12d4968224b413da8652a5)
(k 8 11 0x9d16a2347bc0ada1eea30d08947d04478b0a865b3b2668fa9e0f7493e94f072a0a1d5a5041f856e9299c34cdd3d0e7b50ca483847894adf535dcff070a0a04b1af89da0499bba5d822de4952dbb9fc6f08a25b410ad28d44d24b48c8a35105b1fea6c13e886b0522975eacc94897a888dc7e822742463e832663e92297598868fa9713a23f5323e57e673586a6c9292d4963621c51869410add26a67b94a858214a831418a92120c48676a09e54a59ab4035a674f43b066a14a35a1e761048724494a424864aa5a0a85aab7)))
(br 142
(k 7 10 0x2cc435224cd774ba2a1e51547caed554a12e9d106a559adc5889dc1c2c6aa484faa55693b54ca9d452d21a9d9518b8b583c6d66bb232868894e8895482749188f06510c5944b34121b21568ab1942256655aa44ed5339a1ab50711ac99ace4a86a7536094c96a288acc9493a1372540aa409d1ca1c83a4ca21673b48e42ad081126659b93b53daa0b39dd25254eac4fabf)
(br 147
(k 8 11 0x2465f0834e4bead015cdead55b0441f3228507a8854d06ad60aec106a1608122ad5e9825f5592d156546a725106253553bab44ae4a4a6661834f2932d25725a9a8576a510d10a9190d41a858209147e822baf410f062fe8bab646c1559253161551aab01da46a13d8a1a0ca4218a3a0ec64f58351e461545469eb19cc214f613ac1348ee670d13b27b83ad93b18cada4ec61427315a1836d508ee66d55fa1c41ed661ea619f4e07fa98deee4ccadd4e8e21b6321b334381ba8e6306e27cce2ac86e047d0ab4feac33d1c378a5d34ee1eccf1f41d4c1514ed364a1f4a1948d3a8e4c89f1ee9a286524107ba6a539386ccd829b)
(k 7 9 0xaa976951aaac855b0439a9a99aeec2a11120574983fb556761508b330459aed5b210bb0f2bd12f530b290b555a15c5d8af4116ed550ca427b214481856622359aacb52a085a0ca426959aacb5422cca114225562812c659aae3227a56d4c94ccc9684baacbda3e422b54194acd829b))))))
(br 136
(br 92
(br 145
(k 8 13 0x2cac29f07d4a48f62a8c9e93d8589f28a595869ec313a155a4b073b358a4ced162653e57d4f17aadc7c1d4bda292da797d4629ec118aa32b615260d541ceb7499d85093a4313a73a7afc3033db18aaabb1f9d8792e2aed569ec343ddcad8b33474b0b316aa3bbd6e7a0e7770a1274e67f2aa9ea2c269625bd3d6aaacad88d9fd7f1733fdde7ab39dc5c29ea3c182faac62eee3ba8c4397e1165f21d5618a875190c23c1da9e876194553d5657b7846a1c3150ea31414b4869f01b459412c4d555cec0cb6dc58cc9cc548949b486a362d16b627b632a616797b1d14181b19bd6630247aceef3b0c55198359d3cff0714511a51b16da2d494946c5bc9412daaad169e17f5558d4f2eea585fe2d6da9ac62d5392ab51d59fcb6a9eb1e5c588b21dc2f519153153e2ee8b2ee875fd6e9327)
(br 89
(k 8 13 0xc1cbd3ccb80f68b778f8a685adc6ef735dcdc1ce6e3f94f29e475d8a28c19eadd378fd4c46d293f8379594fcdd760c7d9cce06760a6d6f458fd2c5ba2e4e460dd428576953540df2e26eaa27d76b59b81ecd594c5c26d8233c7c5351fbb826ec75909b3791f770fe2f37a292d05d9cc6e9f01be5d8196a52b7a7d6c23c2ece66f2aa47cde679b8990de63cfe4b70a4b6b623c9e87a7f039aed1e3f89eee8d2c4398ce478fed58b8c0a526f2ecbf87e4b5295fcde1771d2c72dbb9fe0e1526b0aa995829b2aa489cd6f3b)
(br 97
(k 8 12 0x9ed152d0674dc9caab0b2b296086b1e16568709b96f859593728aaaade3e1128b16395a1c9b93cec3793b4e4ca25a616ab530a7eb4caa1a28a9285ab291531ab590bd0ca87b784390f07639589d039a851ebb9dc1c28c9bca6a64e4b589d5ea534995c549ea9e09ba7ca52724f1fa985163f7324e8c8939bc37adc878fa6e964e44df072726e14d731af0615c6f5dcb44d85aa26ea514b560c7e760f66f25a609e460e5a609942eb554b4f225b555497902c9e6f3753069cd553a9514220e6f54b142f383a9ad655eb2556c7151364f91f43836912c547c622048750ad6574d)
(br 81
(k 7 12 0x139254d523f4530611ea7272aa10f278f9e4514ba514e6575454b69ea116a4e4f262a241429d2aa4a9e43e89d50aecf60753caea54d0b96d554522e2857912ba9d564ebb09f53e5ac536d34939538f90b525392932795c5422b8321837d4cfe23c3b89cc9cde2f0fa5090eb64ac910fea925aa1043a572d26ad58a27c3b93f270e693cac93d2d7707)
(k 8 14 0x13b5596ddcf6b70c123c49eaa7b548939ed3abb13753c30576a6c9cea6150794a7c1793eaab3b49cde0af3b47aac1fcb21648f60a6c6166ea7a56bb94f8582c399bba3abb1762ee772b83862c99abcae2a25a8b8b08616a3799be7e561559cade3f5953c0bb83cb6ee6aceeb6514314db4d177ad937072565ec56c6274bb896dd55553e6e2ee4e7b16a06f5da74f6156beaec9ca74aa8c528576b536d342d55656d8a2757f070abd2656157839b9411564ad767d12b5dd551f93c56a673)))))
(br 97
(br 96
(k 8 13 0x26c4e891d149f478a2d25294d841a7434a3c18d29188b721e9e9b3ec944e89f4789d9ac49e9a49e769499ca293ab716a874d8d514521e3e94a6c5893e8f9e894a749f1595e93e8f0fe54e3e16e43d16169b92a2408f5ecdcd53c8a79f4145c4e148a6d1078288732af65206f1b47d83d1552094cded24dd29a88a7cdf2a7d2823072b177539bdb4a0852f072b044da63e5dd4e6f59013a7daa976a9226d2226b254e53459295317595a742742db696a47ccb3703eaea16db50b2912925966087b4a75362f60e123a5ca69e11f24e1494dbc9485e7d32d1692a1)
(br 88
(k 7 11 0x59d2c83cac24b454dc9da58acd84a7ab33795893939a299449d2b5094592a747e4dc47e049b9f4b0a4b4516d344a942629855d55d0d38fd144dda62048fbad351291833cdcb759848ea36160cbb1519b91926ca49ae4e16b6fc5a571be3a9383cec3e9220ce494f3534785667295525254e86741d27a2850aec1e5768f1072b8672b257a9a4e6ebd)
(k 8 12 0x4788ad643c8418dcb2514e86759af422421ca26b4a90719d66b524627c9ca8e0e1266759b149184ed0e9d83894a75662244494f1a65a6d11220f292268a852458a5545dab2792a29102c9968a10794a455920e1b48a2536932d16aa5645fa0e1b48a62449a6f69064cb4592a757a5952d2324de93952329110712724c8e934511259d656aa10591f51227483d545560f0513a3e8378f69d0968b25508892aa50c1c44869d1542815a883cec5352dc2aab270899386f83d141a689938874b41ae768b8385352969a2449917079b95c29a560436b4a494da512197a7c9e465984ed2643ad422e8aa108b359be0e816296723292a8451652c548c9d90e4a48762896cec34d649116945d15430723a1c6529dacdaaa9)))
(br 142
(k 7 11 0x4aad49d859d868a4dc9eb0b455e49ba8b69448a7de454ee33d9cb144492a21daa30b2d1d429e2d7333d4e4ea0aebf93dcca4e769112e8395523e468762aa49ea6e27a2727b8f18a6f4889524a9ea6e7d26d562541fc9359b14599a69b20e2eebf9197719ca28bfa8c1cb7599f676b1)
(k 8 12 0x302276aa6511f4491719d66b50e654d3a34c5493ab358afc2a6abaa90a52529328855d4a98a99948db691769d14a2a52234b1559051a48547cf5124a446d54a296a236aad350b046a828a7b51956a15e9292aa4ac856991f41aad822243f894c8eb69f1aaa36285de0e0d26aa86b6930a928aa1adb4c318a65554f35b06252c52522ff8b2779fa2d26b7235f82ad7a54d775516a41d7a10755a0c3ba56d3608bd8ca84253859b9075d891953498a936c1c1ab6d54a24298bb69b053e48c0ab5394c1d46c5488a126f190d624d4213ad358afc19c8fa0ea656ca2c7da6042a7d568fd4c3291f10f5ba4b4d4258c06eab418795563f5392b053727))))
(br 140
(br 92
(br 138
(k 6 10 0x44ca3b4eaf8ad94b0c266c6cd093dd6664ce267728e535132dca4ccd37b09390b39452a44d034da8cb45b9664ad33518995f9562b4ab12b4ceb24364ea33caf45064e4aca0cceb31f)
(br 89
(k 7 9 0xaa84caed438113b45c89a77075dd848f97a4e4a1a8a44284ea0f72d0be46aed2a2ac468b72d47c0ea95a894f96a85aaa913b4a8e211337112b7a08a35888dcec69469135544ec9b3fcb51b50b343392d0ca715449dd048ba76813480de2fd44e6811024f9fd42b5)
(k 8 13 0x2b24ed598fdd466b54336ea1471f6a93b1471f5a896d645452daca4e5452d5092d21b4f25a4b707273ca8cac9754b6525462f3329266d619695d54683133dd6c6a8d5548796681e54661c7d6a30c26e952b72744d426144ab56a32d11f3c94f50850cad862f4ae85ba54d596a8626a909f50825b271aa7cb789946cd3d89dcb4a125b631735e8a0c9e3e256a7d865aa317a16f779d85bd865b1336d34277355d92d1aa8f26c276a15aafec612d5093986d3c94c9c9a9425ed2d4601cee72da39164da84969228f618bd13f2d19a5c551969f41775f9da3c4b43063b9378196cd69e04f96d34aed064e1aa61b6230cf32d9da862707)))
(br 88
(k 8 11 0xb790c6c4ee42d5055a16d31d13b44d6616644d0b6512659ced7611556aad135ea4440956277372ad7e9b02163b079d848a3b4741cc62844299d1e2b293d3459959a6d2c59847a83638accc2a6d25982ba4d690b5594d35183cee6ec30f216a9369869d352514d456d645d3b3ca6cb33289f12e4d4c25dd3b9e89dd54cab38d91f4ec24cf213e7b2cda68f83face76a16a91d1394bcec25e764dc8d308d554d8c1673bba89bd245992f3bb199cb1823899264ed867911f2ef3b59c6d1ecd)
(br 84
(k 8 10 0xab5e97e2ac83aec50af5222fd372717e41d764dcab5a9ab1d16a2f51e2eca6af63649454682bd948a6a66adaddab131662cc9dc1d6a126bd166b517a1ee9a24e0e579b85464aa116992ab652144a88591d6b2a1085b4a2496a4e2854714233a4c4b542879dc1c24cce13b33a4ca1a883da543da865ab36ab0c5e89327d6a276b1a5ac34a82d2d350c965213eb514d5ba544f682535252833d0979da3492b38d9250d21413799d26b347896a3e08769a250761a54698d21c41664269968672de3e4dc9749acc49a0e4b94d25b07618a796b2d59a85aacd)
(k 8 12 0x912d44cc24d7ed51a69b2456a1ed7b2713590894d262a1771b5a9511ed7a2d5ab130731c49b5a96ecd141116ea868c325c89ace4241c5b9671310ac314d2dcb3898791f4b361c85aa2542ee839a47b899372769bc1d8624b8136cb57a34c146d5159a6b4d121273b83c9c4f93b3490e2ccd309183aee360d30709f83a1dab13137a0a4208769866b24dd66034e566e1a5ab3b83b0d6a2250715b3d83da5b295194d4d5250953ca833761af456d0726844b4ed641ca6d04f2534c08a6a8e5a9712da6a6a61c1daa1dc1dd2e83a7e36b50c2e05aa1844d66f291173084f29a655a9299bb565a1ec9ba7da641c8d8dacd9aa1))))
(br 144
(br 80
(br 137
(k 8 13 0x60d5b93d14ad84f986adb695f0ee93b05231453d95749d3f5ba4ca41f4a524ec5948b6a9e436b72724b59312b08afe264aa90abc9d8729a2865d836ad3d49169bb94f5bd865b4d0d6060d86b2586f2d5127698c984d91d865b29a7cd4bc925548bbd6c5feb666e9f8343865e374f5dc2cb0dbfd6ebe306adc348690da791bb6da4a288fea443c6edaa9197b692552d269a2be29b81a291f62db40af7f34b696294f6ac3449d8b4994d048d8b130cd5b089723e304d687d38224b4ab6376d3534917e12699526e6379122fc6ab0d0e46d6e236cd3052f61bb8b728a948575152956db45b48a1dc9756897ce8b536a3512e4dbcd86af3b)
(br 102
(k 7 12 0x52d845252552a46c309492f61ada76b32c24b92930d4ac51734991f0a547cdec20e626cfea52ce92127cbd36561465994d4ed6b61093528a0a524893e9344b16b6087b0d3c51ec34991b4c1de9a4dd2526eb5256a78a0d3eee9bb153e22f2559c6cb0a92246b9e5c91d249b418a396c9494d47a6da613e4d4a566252851ab2509591e6e4384b113692bd8586c1)
(br 97
(k 8 13 0x182236e725a2d1ca08f260d3c4954aa68c530a2b4aea524b4d094e145749d4bab458a968d73a8853d275a66e5729294c34a7b55834b15fa0a524a58211f572523068ab7060aa68b27a6cac4a44098b1ddbd0ba783cd3eee282948ae0c5b0ca50f4fa384a68f490d643d3e4f2329aa79278f85cd83bada66e0a59ba24a914abaca4b492394db491de58a2dc26a52874ac5b8a515ac134e8f1f0b3308599251abb824b0462a24b98459a4be39a96d337b082ba2ca930460aec34d45b08b1baa9a5928e4a75614740d845b6e737b49474dd1a93ab6933b)
(k 8 13 0xd315b2ef739ba5612646d66611a6c1928b586d648b825ac539dce1657d2b91d2413e47e82adb6848d8389a4ca4599820c1a29375ad242d56361698b1354aeaea894a4b482b8d359b28ba91369566820fb5946822683694a58b6d0c12b6ca6a89353cb9b2a69226d24b6521839ba3e932cc1cd5a0b3569a6ca15d6251d376ab4eb361022c79cca4c546ee3491a73b981e4e6bf9184f165b0d1ca2c5c5dee65a577ba96551ed73769d254b3b0a55d94d95807786aec4fb17075b498c5518a2d345de6e4ad8a26ea2dde933b28aa48b6a1b45a685290ec52ef499d91f5268f5b699450bf52b150d17e434f219fa2b04a2b165251cd320c6268b5b52d264727))))
(br 96
(br 157
(k 8 13 0x14130eda850a0db50b750ab70cc6b58cd19a8547d94be82c4ca9b5a8c99a75b1676f47d1b452f22ad3607fbba8f234785f25245e477d16d4284ddfccb4959913089c7cca9b15646e26137c2d0652b3055a16ea166cd18685b28bca368a8f44cf41873744d1e123692268d598699dc30d1b4716661cde3e0c3349f4972267722644d2e44cef571662948523587371373e8c38fc9eda47c93d3430d77506db750d34d98611e6952d944dd174687d2cd1f32d169230c948d24a6f27d2ca2b9761f44d65291ce842b0ef28f12e618694daccb0847de549b28b115689b4c7e7aad14a2eda60de8f1413296f2da5d6625c4bd5c42ade26c5)
(br 143
(k 6 10 0x1730ad99d36d31a65dc9b59b34055a53492ef0d4dd6da72704f6e745a395795840a6c10e8da298321e4eada5b0c49e9a61d77a0894d04b590dbbd36af13)
(k 8 13 0x3144364e9913d6690d93a24515122259a30d2393de466886b0d2393da44a67aa5847c94478aead6184bcf443444ca67b4d21a436d6c18c593d062614d4a64f5b09b9e89ec369a14db5b070da0c4cef5719a24f5b6982fe4ea591894a7cb12534114a4791c14b0da6a527b8983fab6b31565f82fe1b275284bacd9b2325651e4657ca2ca696c329aa094d504334a5a0ca48e5054d21a27d4144ca4f7134286b1172ca45efa65c5a6e30aa2df6527d117113296692989acc5b59a2b5912fa6522e8da292948e268f18648e4e48e270d34d2429e61ca626247494a455d522275742de68a46c61957a2a9f2b2aea7a9b139287715227c8dadc4face9ecd2524a4504a0ca67ab4ecc5a19ab72535723c4d8b2d)))
(br 88
(k 8 12 0x33a94194ab429f491a26cd14d4ed021e51ec327624f3b45e8a2eb3b9b956d30335aa9910aa9be8994686aaf2bf19a8f0d52c885a4aced223c4ed671b30c0ca5b59b4c5e4659b89b55afd133d0e2272b4964619ab79186894893746c8942852a343494b6918630d128508121566276c38fa46c208b3eafc2cd4abb14a10b3b409372347947b0e92ad08fd154a11f59c6d9a14d40d2ca291f0b618b306a98f065169b572af5f89c9442966918b7899651673b0c62dd6b9dd3ca78899dcf491c9c4488da267a24c46d1285bcc4d2212249cec225160cf3b49a04224f28f61861a24b3276126891619c889a49968a24cb39bb4c34c97a6a46113411128d59c6d9a5243c8fc770474b0cee6f69448795488fa4a4d4ac5)
(k 8 14 0x932ac49b4c16c9369b3424da68d88f13b528b649b4c47c94ced671b668fb3d0c359847e36b366c940af796183eafc1a65794869c7d02c344889afd2e1aa52425c5e49ceccf5109b9db4d1b59ab46a966157a6cac4dd173b618a3294b316120cbf529612cc2997ea529229f89b0f04c223a8f14a61b55472d268204a5ca54d61a24b30a68ceb3a8a36224309328f1128769cec11bbba1e2648d8617cb32569766cb4b60a391a1ca8a369111249c43d864659b0d0a106c313d69b346191b6688d8b9ceda65719c8da1ed210e12794a6e5766b4eb68909dcdcceb309ec6d224f49eac31b66a5c146e60679da3eb64b8a7c4c25e9f1b418d53ca9526c5))))
(br 148
(br 96
(br 157
(k 8 15 0x62a5d133d081568899ea6cb909ea5d12509738326e93b4c3c8c54b94209ea8b5bbfabe8930ab4a5b4f83844e3d7babc4cb0a4f332d2458ab22f1ea78ab93c8c449350c25f0879a914a7866cd4f22948b555085bc4c2aa958a44c44d3244d42bf20eab2cd72d51365ec25f4f759b8ab13337a6d399382b6276d1815dd8456cf6ae2ac4dd6c1beaec1859dff7e7f83d4c283755145b9533d4489b0694d8a4a6a694e9bd7247c5f0ce9b0fa51e3e870815253534947079a4a250a54c44e657f5ea3d5a1126f05f2ba2c113574dcae1acb0a938183a3c169a7dac30d868e5264e5554915535e0cb48c34783a1d42c3)
(br 137
(br 143
(k 6 10 0x2d63b43a6c515410f61ed4143d9c66d0f274d9455056f5b0f65a479525062b4505068916941e9c1ef1e9bb38526f69b93d4cd38a4a842249ba09e56f57)
(br 150
(k 7 12 0x975985495d7e8526c29ebdc6883b35519a87b4d86aaa5711513a89b3299aaccd6c213510e9cbd2a699e34b0d44043a70ed0a4d1353294f0a5264ca9f3099b54cf69ba4a8429e435294908e53cd64320e3b8cb354f86b4d8a991c7d5f93526b55135a785b9ef2f6109b555353298d52d2542b90474f823a7c764d44d79a2d0c1aa2a19a8693549f4291f4ec5)
(br 164
(k 8 13 0x16b57c26f1e214d34fe6c56d5f8a83ddd7622eb152d735a8e241f4892e71a15c8f56b0ca2b320a5196c2614674291c1e4694de653e18ba29944d90a796196128a66cee9b06067a69264fa4f52744a14f77d26a2a33509b4fe6454d367b3bd5430a92a17024cd278a8a52f44f9022b4c53c84ddb4cd44a16eb412de27d363376f0fb2507d9ab3454d672d7335be6a92a17024d56b0c24cd5b3da6c0f6459a99b3343d8b7224ae7d42e04cdd849997f41ba95f2bfbf1364f8c3dad233de24184b9b5b0cad907b78b65dd4e8a2949d2d74556c69ed661dafa9c1ca9abeadc8ea2a1)
(k 8 14 0x16d3262bf0db4c943aab751175938619ab5f5bd344ae4a06a9529f1eeda8921a66c950a3545a69f25c6d0405756aa6da2675f3074f92d1416f5fa69251753a90d2450b61a89791a793db41dab361a985b74f272bf3312e83dbcaf933cda6c6ae4eb7dac216c21f48592d469f3521a25d6610e7156899e34566a335508a12dcb3c7820b535052eb312241415d0ba92251e4bab499887a294528a7d63486494a7c366aa1c0af462854a8442b16da1942b706cba864a13fa315b50a6eaa58486a1454e1a434ee9b9e8d5b2ec1d3c27ec23c8d590f062c2815dd4e8357))))
(br 147
(k 8 11 0x11f08b508a623f930aea141936c310d293994d8bf26c86e6cf66a8cdd2423cb442936a14fd6c66eda27cd329ec38697a1175f8509ed76284226cf8f2cf174ddfc63ece66eb775a4ccc5250a526962f4a28c0a866b495a4a8830d0f9fbfdc69e2243da1c96aac86a5a534a2dd6929fadc8c1692b9131f568a4a0d7e14c1dd72509ec2f55a14a770eead50a0d7615c285067f0578f883509726f558aad24aa98b2d0f62b67b3b8b9244c31d8ad14aa3d2506a14f8a49f4a4c340bf472922f8df3313e419fc6e1fc4f887333ba843f841535bac34de10d41e3c6f3b886a947b33c7d3753)
(br 162
(k 8 11 0x2cc4fa149d2a626e7a7d2a6b495747e8223e5e9967a16789a4a245242148f2d4fb1453d661127b4d96d5541344554aaf251333bb2a20f4f26ea7494fa842f5253e88128253ea6bd5698a4b5712f43165a8ff04820655698b8918b26eab53a494f26c53cda27ca4d3ea6830874f832a1e9ed324a22a92604c4d269e5254143c8d42a514f9696d4b445f1213767a9d266610e21a849684350afc8390721a9e5050eab9194925a16f4b8fa6c4fa3eab0a09fe9e27c7b4da8566b9292123556928314941cf4fa47c23e8fa9af4b4a0aab93948e3f7913d3284089265aad255a24a9ed5ca0a0a0a9a0d4e4a4167b1f525124b4a5aa71f5c94f2af2b2d6ab8b755e5654d238fdb4aba3f5514bb486168f538f856d4eaf2512359d0e2b2267a7c2889c9d4d6e48d5383d2542c3)
(br 167
(k 8 12 0x4b49a8da54e921366560e5b331415469226cbf48c4dd4e5a53027c12e244da5b5338cd4d550acc4d854db43bad3254f8928a1c0acd7a2ceae247411364196d495354fa842866a504a192e369226ab0a92a11362cd42b913e2dc9fd3b165acd086df585302a8c95350a5e5541c0aa285a482ba94872cd7a06b4f936b99682ba0fa70b491c574193699d1c54ca4aed06224a995ca993cf6b70354c2356d2893589191c6b16d504b65741a7cb4a9267cb0cce5a4946a8eab910a418ea61c0a1d42c3)
(k 8 12 0x9aa1419d662e66a224b4889a08f5051e5531f01953ac32ce4abd2a6918c5141baa2a8999d24a3a922f8a4a7d0e1699ba4699d852b618d34cc7d0a5baa6b6f20aa94da8423e5ec95494489b2a6439369f50896a6c1429b0a79b1552853753a4ccc23e969bca14dacd724e43c9435760c9baaec98ad24b1f13e2d32544a87074b24a2b52b5ea5a1436b0a14dd1e933307d2241372b9bd1ead5e88f2d282a263e09b37ae65a23e830de8fa3ca4dec6aa0a5d64a891064ccde9f50d4d8759))))))
(br 92
(br 80
(k 8 12 0x41c8391fc49ab1b0ea41d8a2f41ed7a752e89dc8c39987076ad448d845091d5742793a8912da246c245155d09e66a0d43d84d4f6bdcb835229d6a24ccc2aa611f524c2c31add4618c322d368a9d1132cd23a88a7a374d20f5112b9189dd860f5d628636aa636db5120e46cba20f1b3ad75aa1669d46c23675bc92b2571fb6d342ce36d5a2aa43564620e3520ed5ba8ba83d90c8b354d8b354c4d9227b4e90720eb38db345481d7026d18a6aaa6f208e3d94fb48a508b61cd4c26d18aa9b08a79475b03dd869f3329f230da1b6d2314d55495722c6a9eec313cb8b09a445b0c598bd51b3426eaa53d076a851d3c22d8651c1d8aa92f93753cb88b3b034d5d4ea53c44d8707628753144d6ade445c7bc8923b8d54f207b4e9844da46839e444d4530883a9b353c99432b1438a96932d)
(br 60
(k 8 11 0x2aa9d18b39185529139194983cb49680d6ab2dbaa7225a7518a4362a2122aad2da62a2b39c0a042ed46136779d81ece651d6ca3c8e3e22aab28c17d467b115568aace53ac35ea4462837af4aac7c8fc6eba26d9a4ec91c7c47d46c529a91d567244c54e4e294ad898d34931689af62a04d6a8a362de4528a562d265b4116da9a2615b15115569a6920c5c09495b4fb07187239d94d15738d2456eae9cd565a30c4e90c9389d21c544ad467b05938871a08714ea957b51)
(k 8 13 0x93a8c275155dc4c6693a115a894466a8b7d22b4134d242b52246d522ecee54461cd454b14d33b2b69182258a8b1671b549715853a08989a6c91a8c204ce282895bacd9b1f15211e38a453a13a7b5b89d599591521ed23510711863da46b29d51af426d669193d1ab07548ab9d41a5869d0756693344daa135524d5154e986c22a49d12318562c1d524553a7113a276c261a8849e7a584dad5047904da614e2c5a0855139bcb0244ec26d13e4d94551b343a93b1670762aa5032d2a62cc911374f4c21b4b0aa49b2d0b09865b1f6a8aaa44518a348d5222a5548d057aab0ce9692d45829444c6699b0a832d3684dd44752a22669b96a955248c184ef6120e07d389fd4a294ee5ed453abf)))
(br 98
(br 64
(k 7 11 0x12cb695741e9b532363699a3360a19b91297793cce4297399d9254e45d4491b08742b4ca220ec346c30d0ad350d142474111d993c830d43450be85459138d86f143cd23f992c242a3e4769da48e9619d8aa186a1a28510c3bfc1cb342d442397e27d2708e85838cd0a5d399a47186a9cec26647b4847a9c76c32d)
(k 8 15 0x474584d2a505749b0c10a890894995d86224692f247d13450aecd20f1d43849c94b0a3c1b4798fb554a13e113275b483c74de528d31127943b5443907428a53c81bc5a27c8ed34495c528499bd9a8f20d0441d86605274746660ec323604769d063e34ec2a5ae8c317983c74a510a9e88e9bc9188e8583dc48394a2963b619689f47491a0e872464b449cee0ec312db0a96a5a89c40d53a8d3451a8963564e069da5125344ecde42c1f024108b839a41b69a51d279192d0de34a2e0f456191b112d31867966a842cd060c3449bca14595314489a5c5292ebd0bfa4e0e4bcec41c62a1a88a125e362462255b4506f44da5391425e833a263fcd2ae2b4d515b554f7723782ba263f9945da691))
(k 8 14 0x5ed44479222f64a7d2ba186b32882ce82d5668a54157a28a5841366759d059b1f2f64a20b45125a0902cda4a242e98920ec3828911072fe4e24682a9c4ca6b0eaa2fe3ed14ac8d3a28a59eea2c39283c92b41cea2a28fa764a544accb41eeda851515a6daaca76c2c36a813a1b5a7253569a1134749e463549da472d08321ef69d83b0c8291b2764a08949935aab366a844ec9d22e8a14345c08bd2eea28e8bd2268eafd0e2dcbb0a0a25a654469d1626bd48817c6f1ba0536143450413792250885a28b6d060a0573ca85aa0578fa14810823ea864b691494ce4e5a443d3e8f230792768ba08496d28b0a4aaf45c8a75420de28d5d3b33b49a8c1c4ecce28426753379c4bf4eacd86ad))))
(br 156
(br 92
(k 8 12 0xd333060d34ef5393d2456ca9aad2246c41d47273caf4a08ce2d6de4ce4e2cc48dceb31f0c1a4848e8f955363e48ca4a3e732928fa2c17b5509b8b97b4958a7445c8b9a69248d338fb068a4ad532f456ee669c28d0f6799c7eb3152a648c586468b9a6922cc8f0bfb9aec3c96683d3c274b1ccaa3499d93b4ccb32c315056d7561a3c8e3f1d0bcc1ee22770708bcaeb315b0862c1d15a895b29a51eb773519370bf4f29f5b05fa7ced6651ca6cac9596183ced8653c9396116a62b069f4914fbbcf493915b084729a7b60d56a628e5c6b7270a0d6ec256d1795cee472d)
(k 8 11 0x34a5a5589189a8ee66695f855d54c52a70d48886d6c494b286d4c9295322e6947e1b334dc9c4e9362f51e23c4b4d29b3293557cbd47e1a10e9b16c21b6b276634d93b2c51e6904ccde69a751ebd4489189dcaabe9d9a44388726b598a94b5361b1f087488419a46f125ac9e4aca766747af55ac308d5b62a2c48292e29269468bd1a53ab323e3ba6c47c47d62774d95317a7b479c417b8118d6647c61af51e899293b08fa4a3f2509f54cb58acd))
(br 150
(k 8 15 0xa511ecdd4aa42f6a6479574917a49c6aa3617b91a9ddd5359053ec38534823d9b6108f2354b53a499453f0a2a6a5276690b52ccd6b219a8d214d554866aa4668d233553691561b48d5491b5457b599295909bb1b34536c3132a6aba4a842ee9f8989f2a68a102a4a7c79097135022053ea9668c2d3c691252688123cd2a908e47d254ac52b627e5613f132ce9e1346d3149d85d3888b36a8443aeaaba34152d5142c5368ba26ca15a82a5aa629b43c9aa5de68b45644d6a9ec83935a78a2a373550826c1ca7b155247bc90727c43d3c60d0e194cda69ec839232c72b44d3e1aa52d64a9b0b8da78872056a6122653ebea68a5185c6ab3134391ec20ace954a2766f2970a6d11facb0a62826a35aaa99e92744c48cc3b1a268708753cb53095323d7c30aac14265628314cb8d52d3692b9)
(br 146
(k 8 11 0x55d8c2aec651c44c7ea69b10a216a25ea928f9ab105509575250a7f0b4c16a71f4dc4c69ac62a6a609f2cd64a9a28869a51f23e5ed64a911e47c8fa98abc561b4989a94a9a1a14b692a4bc96944953652a6c088f52d250a5148724ea2d34a5969a9c163e29411269428693c833d255952a3d7a4dcd50bd3cda4b4b0269292a50790d26d479ab59185226d21b6b2355534550b0c23cf2b0847d4e9212b54a3c9b388a4a7c5b9e4a962811e77196d2ac9a454f0a46eb26a9e495936a9509712f5695241a90a54ed2a4e145e8bdb4847d4e926735450a925ed6443a0a235425eaa512cd)
(k 8 11 0x59d552aa554c52aea6224a95568a55cb2ccca9cee6f271134ed1e1529b0b24dd136150852aacb6ac226a6c3285ea251ec3568b362c7c89834a6d864dc5897a8f668acc7d550bd528d217b35ac953898a9aae4f495691315324f13a68d3490812a61e62749a692355c7d73151499188726620ea153483af647636191f15a2c942a516f9195316e43dbe3e89246ab8ad19c43a9b6f8fae68a2ef231125e85ed7c5ea92b7cb8bdb3ccc5a567a982d69b43d9e66abc7e270d)))))))))
(br 130
(br 96
(br 156
(br 147
(k 7 10 0x2aa9d13b251869ec34559779e8832ae6289152558652255ebf088a453ec51064585f9a4cca8e2fe66cb2f50e484b5578bd1642f4b35502baacbb5e95f0d48ab4928592222acbc9675731434869574366347a993d1133122265c36b624b5519613f3757cc4cd99657c36669b)
(k 8 14 0x2faf4b1aa71128e51ea628e3fc96769b0bda9854867599fc32cbdbdaaf4792b344448ad0ede27494a76ad5d90dadb0c1965ea26622aec3334a193330e6253c51f1f3186abe4213a66af444844cc6a653c44cc61aaf928b0931a9c965b0b0ab31459676b3147b2a164eccb99a6e62147b0c9499899cf44091a85a67435696350c50d67c7cce1b452c24cd36023c9b1ca0485a64db0d3296350c4dccd13315783da1622536276b383cc52566c5c17ba3dde4a5f423e86aaa7aada2833a3c19d1f6310711f37b1c945a9229d955a2ab58632d3b0a399ec251c7f4cec72566883b0c5995e8113a6185eacd2271045e22b348b14488f213b48917579375a5845e93b48986b32ac51400dbec2af47a266323))
(br 148
(br 147
(br 170
(k 7 11 0xcb4542a2136ba4123e714d838a95970d11f529114fb1420975528411535050379a289b2eb1f0ab21a8fb0eea7148ab4619224d4a92759a1fc548755fccc2a53ecd076a514f52c9b1d83bc2a46ba574bd1b4cd08a26cda28886ab50726c720c32b914ad41caca6cf291ba8ac8e4328da490833689d3aaa68aa1)
(k 8 13 0x7741cbf86a84508a1a5b1404742db45a6a70d2bab42958a21a772fc61c1d42106a51425f936872db411529991f24637a85222467a10f332a29186b0d5a2ac436674b296abe0c50d0628624586286670da5e6ca2865cf54fb4aba444cbadc8d3f7f18a484652823dafd07508c2a8a26c2acaf53065be9370df85cbb0e1aa1315222f443522ab0e6af28a2848948842db4af4108f9432a5455095c5e996da2942149dc085150e3e9186b0d5a32c44cc419d0a55c4294a6565c34089998b54309b21476a586a8412142d0c1525790a8aa1b6a1aad0a5248833f891378a1244489266a07fcdb0a9edf4ada5b153f711238696b55e625b448d977f55c4f50b434f8d34cc8fd0e821571f3148fa8665cbfabcc4b6aba47d4355ed25b491bac36a747))
(k 8 13 0x18654e4b3f09b27ea3a254398c5444a8a54e6229741053296b357d4e8e2bc9b95721d12c356a5a5154709be3586ad90c7c88a0e47e6e2bcf62bcb320e47d119ba858610f5f53ca2911a7e1d0729e99a2337065cce9ec3a0f7f4f9534f53b1214ee6eaf23e9ba0ec356832e9e0decb9bcceaa16157d3d3112d316a7a859a4cd3151432ac24cd0a21561cdd3d5e9f15a9888f27d9a4b69e2253117f216674f09ea638147eff4557d4e8f2317a4494555ca0a86aaaf55a2ee5a181a0ab40ef5f3374f50a5a9f0bb07750b0c2855e96a7ebeb70895c6d215e6721efe4b4876986908756d0450a5a9f4bd9c2b57e21a8526ebe14a9f24a27d4186a1430d5a4fa6ee217e9baa8aaa44bb2be9f04490cee27d2eadc6d5e6713))
(br 144
(br 163
(k 7 13 0x12710d5f89f42d27a681ae5491dfec3312a4348d34f93155e1647d0b10d57c8c960d3b0c7d0b15f231318fa16262af9192c988b7cc51e86891a268a35bf92314a92ac33b21b454685454a27e62ab1655d6470d93de447d1a4fd373993b4cc69a76a1c7d0b478a0965504962b52546c7d2755d641a5779d80d38540d845aaae620cd42d968fd858a48ca1996112af91cc44c8d248f4e47caf44c9e1b69)
(k 8 15 0x3a8252cdb5422ef3762d643a98a26e5d2ae45e3e7598898c36d20ea14275b6cc4c5aca2447861a247991854a944966e4461a79939570a92676fa794fc38a5d3eef232624c4f2a2844abc659e491a961b27bfa7c5863e9b886a6e85abe9e22423eaf4488fcdc57a26c28da291f0565965e55924c7d1b372eeb2c5e7647d3710d4dd5e85d3c6182485d0e64157a251b450573c9129288fa268a565330a1ab27915ea92b839abc2851f2bb0d136d15952b166e534a2a261b27b890d2468fd1410f1fbb8bba962f3b2868fa4a1531fa287928a8986c9efead28a0caa15b8a1099cb6625de76a514292899a8662af8b861839cdeb27726ec51434ed4abf28a928c1d5cb2e6e6e86ab64ebb))
(br 152
(br 76
(k 7 10 0xb542c89a4e8a927456c69f0a9c9ed2165615662b4723e898ab5464e15939d4ca8cde6616622e52aef138506a47976bd96a842ce3e4de4e2a3530529244dc2cb44b6c2334910eea5a9da48f91f99a4f9940b144fb121771744ed255cabe4c4f9778916aabde42fd762ec691969fb188932cbda3da64f0d)
(k 8 12 0x5451508fd562a24a9d0cb4fa965b71061a0d3a2cd22bd1572da4ce4b992f6a2494113cbd5c6a2260eba5b1d5e4b7196a845293513abd38892b0a5eccc4ec9c5dcb54232ca3c9c266814b54a0c347aed3a49e1a65111488c68832fcda0ca9f96a050d52b16d26928230aa1a9a1a28eb52a69bd5ea227e2a20ea113e50542ab2e337968554aea514a2966e2d5569b23cc509bc9ea204fd5c6a9297b7196a86b232c4dc9c296a68689f43491479944354ac5b49e40b313888ab65e4e1272cb2c2756abd8a8bd2221357b1516fa9a234517d04d5ee162b59127888559b55e23d7b6917a1d53d0a1189968a0eb6d062658a8b6c56b22222d21a5d2f6d371489232af13113b4c9c4088109dac90385b1913b8c553e2a7975ac2f40c6e36d13a2acea20c38a457b858ad644d9222be469f8b5b2cbd122af93da68e89))
(br 136
(k 6 10 0x112aa844cf5558f96992cfc044d7757aca864a62cb4aeaa256c0c3cba740aa9a283fad28916dbc89ddec17b795dd5eb2a19289f13e910734fcdd8a1335117144d161b27)
(br 84
(k 6 8 0xc5169b3aab3322608189d4e5b25145a3844abcc328a51457a251e9bccd5b1f0ad578ad6188911f5568aad2a6c54088910e41a855727)
(k 8 12 0x106a55095a604c2dec5c70b57a98cd2d4a1d5e6f27127a9a1a4953349d5a628bd12747d5a86a4492a1aa52c852852ab6a727bc85d965612262cc34939332c32d49d4ac52c2164204915ad863e16486c4e6616440de4bfd164ead34da458e4e14ac517a9aab449d3e58525b195aa139826b15b0ab499a3e92a851e17a6d58a4b64a710bd25a8fa98abc9d562671f133aac9e6ea13c8529cc478f22772747d22ad11f186a2c9eaa92a84488899375164e6d5088723f1311e34b0d5b3507724b07508870e68f24e2ad4f269130abbdc7d272ba455abd2cd64568628acb368e1135799c618a9a456d5e858522bdc2d655b3f8f82b2c356c7c5145155a47d5748da61b1399848ad2628ac9fd6992d4c9eaf230d79b1cdc5fd164e89)))))))
(br 84
(br 148
(br 86
(k 7 12 0x698972a6bf2f646af2d218b694b8b3d056713282a99410835a682bd057bab15120d2bf302bd91849943752ec43afca9a82bd83c9cc297d42850883250b3aaa4559c68a12ff49a289c8b6a8b1f9f91f0df571219dc9ed28926eb32da2853b93c8c5d551b48a0da54f9f93b9cc1cae133a4d4499955a2a853ac3)
(k 8 12 0x12351091247518c9c444d1e20d7e7d049ee35324f41a3945496728922613b07619075d8aecfd22a12a20bd48c64fa282246eb19272a0c9512495552eaaaa442495e9f50b34419764f8aac9c41d2361ce4ae49dbf09cda69e83d4d0244c9727a23c9c9ca5b0728e44f1225b134f9252a35561ee496a424f5079393948448d3e5d6f690c9f72572c89fd4d4313983ceccd28630d7e9e8c355461ce4a1aa6446469f83c9c9994327b2d4cee2aac4cde30f4f1715569e9ec9e96127bae154713f5a64e96cf63ec5))
(k 8 12 0x91998ad9caf42f667132469985e96672cd04db4c1235d50af64eab041ad586122a0d8d9a2449f91ecd53e72246c313e1228d5996347b366617a81266122934cd7a6688fab4b88a0ad6ea33b71ae93ba8a85865793cdc9c9429e861cde3228b5528a3ec4c839554eb0c5093f28a61c1cfabb1862c94544ce4449134e63220e8cd5542915e85a65a48c4c8f891a9a5a8f0934f893d44accb493ce5873762c44224a3a7257c659a2462bc44c9f528117656840ab67349a284e587192329293f50b344fd2361ab466850a23236184492356b0e4ec518a167253159a8118a12d2daccaf66a3e6e4655721))
(br 80
(br 144
(br 86
(k 8 12 0x39c8c4de46cb0b248e524492225c42916cb2ecc213fa19470b292b68894a5972357d145de4618430d9448d1648d5e8da3847d23bba82a52beff3b021d232307911a91ba96a85d6448e5252d0b48d1345b88a516194929a288b1e44fd1252a46b31f03cdb491439292466f23c6b0c1a5435d9296296b1e4488f35b02bcdc2878db6ca5873f44965129458c33cd6c2bb1a1869144894a14619e4876d918930e6af15b398ee8b09bdb6b2157b8cdef209ba536da08971a2ec9f0ae31b6d94b0eea7921a618c362a445d986a0941187894484f9876d94a154b27)
(k 7 10 0x2da39a1a1e53f7110b5fd1c6181fd32bf2b23490d3c9dd4abb252177294c5222467b10d5dc2c9f1773b176151a1d661a23f7594c9d4a2d42965244a44253273baed86c50815a89fa5b23599194a44a462a3cfc8b4885654b374a457a8b0b2528c8628864594357d868e293452c329bfc8d3ecd))
(k 8 13 0x10e61a743e92d61aec918a2c3453d0794d553a2a32955494cc67e912524a60e4a67e176c396b14619228f9499893114d4c6b30d939590f22658a9f07961aee5ab527e2cc42aea51618ad15a1ee23270ad15a25c696112993c46bb3f5e8246c3ba8418246eb95444e6c39f82bcda226e35907915e4895ee35d0e61a8bb445652fd464f3716361a622bc988bf5193c356a48c244af6317b290c33c857ca42e323bacdd3f3318d598bd518c35a8c32e65cee33717a606e32948cfd9b19))
(br 76
(k 7 10 0x11557c8448576349e411b3b5da44938adb28f685898abc4795a919c9292664d6c21ee531326e44d0b40885abd1f318aaf49884d95e739b8cb27d5616d6589cc2d5f31123bb91a4fc9e1ab513732ce61c428f213aabd1ecd21a2ed2a12b532750d34893ce4bb468bb4f8af08aacd2249c96c4d762be727b5e825b6347d0d89ad410d83ce6620a3a5d3c436730793a458b11)
(k 8 11 0x24f39139599c498a7a49c93ce61a8909c96e8986833a250d5988910d93a3e59d649c93a15b93ce61a514ab0c2cd0d1079fa2a9ccc52abb28a448c4a26628c85f8a89dcc517263239c8a2a242268b314642dd13151121c489a5844907466aa9ecc4b3395988fd740d71991d4446662ae90d0f719a8c9c4feb2224448892fd4e631505f4ee628b96f4ed3191919107aad6e4f394aaf410331b4843663699384dd0dac89f94c9ea248c27e532790923153838c6c1c83d6e1b2721aa7a7a18da9cfc9eacb6383cc672c5)))))
(br 134
(br 92
(br 156
(br 95
(k 7 12 0x28e2a2b526288a7616c322e618bd117a59194d4a28cb5a9b29b52e8e6385d8c26d6a4e8c32e23a9568d25e93a54d592f49ef64a6969b2984e9372f0c1aac9ce753115304afcc62e938b52f422d3a52d4ed983d0ca0927a69418a82bf158bd14536ab27608872bc1bd4b31a64c6a969d22e16b6b043674ea79659276c98157a6e6333)
(br 90
(k 8 13 0x3c8cf2f14661c9c8394f5ccc328f633aaa30b063b19671b122ad84dd7e628accc8f9078d94f16632e0f1d23f81b88cb2cf4553e9a46d6723751afd04adaa6a1951599150670ea774df0cc611a7313346a6ca1943d6aac39a7cf228659aac3a967222753388fcccbe9b1669fb58ab27c5b12a2ad1ad91773a9dd77370506d22ac8ba6d828397c6b68e50e365de2f67a286051246d1759dceb21665be0f19286545671ba790b217071679ea0f1b12f658716c8b3dc6231998d2ca08a753ca9c9c29e3693d8e220bbc46368fa9c123119ea9f37091acc5d66122a0d14c0a83598a845e6621d8649c676715a1e48d4d94f4c91712f4c81ceef17559344bf2a8bc45225f24e8bd458355)
(k 7 11 0x2c699b64ada0e29eb3aa8a09b4559aa2a910a3cc54f29e1be4f5b20e98d2d7351865a444552245547b498c9784dd7c6f85a96a3b19151968acc666790d528e4e222d58d80b75ed66e6a1c7c5391f5ba0f1ba0868d1f8dacc365118dd8cac8732ee4f531775d91f23f73449153055a83d0e6e0b3cdc64839075d8a1966d953c6cb98b9d068b1f08da2c5e96ab)))
(br 138
(k 7 12 0x13ec15041769f54e521376398929919594c682ab0af1dc57a3e87898ab57c204912285146e468a08d5693ec16c857d7c41c9bb189b36549a3cde62b52a255c6c90bafcc460a82182c6a6b434ce6267a384d4a2127128d2a260ca411b4560d055a274a0d5c98a82af08d60a62d95dafc2b56a245965e80adb1af6832fac92928e9128f51938bd27cbb5440f35f2fe1615f7f99d1e6319)
(br 147
(br 140
(k 7 11 0x10711128c8eea75123baa54444569774d4a94d48eaa2b54b098abc727315f3307b4f8a714d2aec69f3f85557c8c449421ecf2a36ab641d4bbb69222aca30cb3aa3b6d2464629b831460eb4b91a9cda474519874d26e56cde4f69723838569222b491c997c5692367111ba9d512b5)
(br 145
(k 8 11 0x2d4a2b02810f6c120ea112a0a2874e94f2c73d155c0d0c4fd355627c2329d6a10737a7ca2a454351196244cb608911aa9f6c8d915ac15f8aab64356661d4d56ca7c52eea5d4d5c28aedfe9e83a454329112838509749916ac1b8883a841aadaab0a7a6d8c6c86cdf56a32e839bd43714f945364b50b34f16b3d296514d93aafe8f3105ad466e2ef51a2855d44aecc42370653f2f4514b53e636314bcb94552e9f55488a5d3c98a8b5b32e1654ba7d54a6d8cbb8552c9530ef5b3794fa5dc53e059a7d163b11)
(k 8 12 0x56aa2c11831107b6c94a2b49495388aed82bf2221aa5141ea254c35653436089b54c35652a6d0c298af1e512a36c91133aa2977311965692944576c1131a395a05560a3576d95f860d2427d835104fa8cc3a2c44519436e55655ca758c1b351cdac6bb16da8d1e9a19c61aec18daa3058691182aea7ee3315ad2cb18cbd141ed5754736bba68a10246a27550a7427caad4d562aa9f2aebb50b065220f5118c2d5820c19eea2a2a44b5adb0c1e69a2ed8220eada4460aeea35388953287772ee73151999024743a93331dc51a9b073a68a190c3a9cd429f3364c4c61826f19654622a69cea617e6ba1aadb337)))
(br 153
(k 8 12 0x4c491a3a98b645c68224771476328d09f017a7cb347918a28bb98cdc27cbb60d04ee45c35523414d97525459a4635662d98ca84a881447952d45459882853a1434757c8c2ee9a6acc5b248c4c87752aeca0822a74a543ab582bf28a0c7578988bd151309f4084eab49f48d0f516c8a1166cb16691d3c45d6691c763223b1722e3668f9911d43a6e48e8e354659b2752ec6cc762f6d15fb395fa3d04296c0b055e22ec165a448bd5e62b5)
(k 8 13 0x6acdc5ce6e2ac838b69f91a84439431320e8f82eee659a870b4512214d8396737508a5cd46a9662556a41c732cd4337031b2f6310b1eeef55a2843a9cab8ec8ea2d902463f535054b5a829d66b59785dd345d85dd14e76323a2451dcb9558f83793eb55dace6e36429d6a1eca76ca7caaa964df3e4f5b29116a6c97118146b522d77355488a74fd141775ad3e7a978aab642af07459bc7647110b353a6e65c7328691923a7a7cbb3b8b312385a7cbb838d5282bb13e918899bb6441e6a9b91720e7f29e4635545a0a45561650b122cb14b9e865c4faed4f4b506bb11043a7d2353b656b310959ba62246a6cdc469432f1765c6464d44fa84abb1cc5b226f6f15a2ab234fb544485dcdd675924636483e3d11b1cc56b19)))))
(br 108
(br 137
(k 6 9 0x24e56b05152862ccc1183514845798290c555a54410653570995dc9c60c56aabf28614e584c1afab6920876094f14e43d0d7ead90850d06bd1825eabc0fe9d29d06242a756afe4f23)
(br 142
(k 7 11 0x15e55c8c14f4de2323938814c666bf0244b399c64488329228d318439c491aac8d965d89312791a1c15e6529e47215fab4598975688d65891c8444c44449232ca057e2730b2d25c663334d94717198ccd55151388ca194ad5fc8d0eb5)
(br 147
(br 87
(k 8 12 0x115156c12ee18287a393518226f23479991511a4cb06a6bf10e4d8892b460a7d6a22e43d0c234871ee661eea6532626098d7f4b0bf33849a67a734e21d4cae0bb54c86a106736819ce75b60ad53e24ca12ac5e8a610e8677bbcdc0d5a68a6d1f274b5191751c2aeb6a5d36c6115d1931a5d1c4c68f3999c642355a2acb55e94f11a234e6ad60852eff33060dfd11489194f81d6fe5310ea356d6c3d8a11f42b4b22199efe2b53da1d1d964cc196993d94d43855746432a65fed2b1964cf4710e182873185339ab57f23)
(k 8 11 0x4552309d2b646ab1515381e506a78c8a195d56bd22a21542086ad05521a0ca889f515432355b044cca6d8d962b5aa4550713ec1aa8a314e51ab48327e9613ec112a4688d51b2e46b51425688d3542b58333aa9330a7a18c199ab455963a38792754e83a58ad20c7b0fa595632aa341d543a384eb055a6991afc4dd2654c438be8d0a69f5583cc6456915224aeab5e894c8c1b8a12b94318c284ae83a5815d5b5128665a8646ab6081bd5ac102b97d5a4c46093f2950cdc1d4855091556c6576912c64de62063b1954839e69622b1913307e679b93141e96b508d27ec62967fa9aad961334f90621d574b3069aa9a1aa9f508218df5355cdd8230eb1983550989d453672a399d6b330a71a353d1c3fa8e4c54f6341d2d7e9b))
(br 87
(k 8 13 0x9328f1928e25e3333133a5a33210c14f8c129d5a164546aa2aba32c929246c34799c8c167394de220b59cc645ceef37a6814f559eddc48cde471b1439ba724dc5916517f478cd866609b9998c227033924218d7f4b0afd1d4b64d46b19470d550d84a3ce667198585a511b196a13ebb50cdc5994b4dec699c663616b4715628479b896f4dd3f1b26e079d19645a6ff4b0bf31a5361a3cce47310a13a854ceacb15a4fb0499d556a2b4a1e1c21e877709b45667471336067218d5a50d33a5c5d7e287772be24ca6a84a6aaeef1b22225cb52222ed828dc4846dc56317739bb865d829117e50ab42cd42bbb2c5e6e58ca88c190d1ca38313475c51b21568972346597f471825e92146ab75a6313e61c538855b81021d1ac15685fd1c50c7dbbc6ea288d564745)
(k 7 11 0x58e8e9ccdd4b0b1cdd4ba38bf2c658ed6b59ccbc51c4cd15b1b5460d2d6a06799d1c58d6b395fc2c6aa6a182b318244835513170d55f6c7118daac1dd2f1ab178da866e304a117a609436108baacb8a85822ad7b1b918791715dc6c272554a8ab8aaf63291)))))
(br 96
(br 147
(br 145
(k 8 11 0x2d45f8b5d59fc22f693493214369b8a441aa8950899d36c632ca119d43b8a7ca28cb0a132cb3a722421d42bdb4d1c15e8d1a51229aaf2acae0cea1a1c3caac89a653e2b44f91365132cbb8844ab41553244d943c8bf4cb2c2a8a12beee5a4b4aba2aa950b49a3c8430cabb1862de415707659715554369488673553f110ada85862ac52cb6d3daa29f6d5a686a14f829542c30aba98baa6aa161a442eb33508ce14383a1a7ee2444a4a226f2d33519950b2a2d38f5254b4baa84854acb0b4dfd7565d2c65856d45565257e5448950a168f29)
(br 155
(k 7 10 0xc35c45a8b5a8997b4d8c13255ea39b5d8bb4cc5ae669b30e734d28626e6634caaad353bc8573549f13f8309fa184f8e6a199e6c2ab698f8ad2e29f2eeaf532091f29214348c7d49b88b4c7eaaa161ca45d84a6e2a109fada6da665c5a4aa9554f9772950d6d862ac5449fcb88531577715aec61f49112948d449885dcc52260cbbb187d246ab694e6a711)
(k 8 12 0x294490a198a227917e29ea1488bd2855b2914245e62516237f0a152850c5e6208fa26a74588885042d0d42a510a4d54350a4455d11ae8a54ecc6537105dc5d425e84dcc6236311f6184a63ead48911293332b71f4dce456e922fc59a29071225453aad26c47c814891f4db4c4d88bccd5ebf9c877176bd14a48a845694a4884d3ca6c4e9a71bcfa26d4abf94d544da66419532fcd32e2b1951a3ad4089aead663110c3a3c86f25c4578fa2867952dfd2f14a2447d44d1c2c66955e6a15e892f68f310b8a268a2d55b98c46d227cbb4bd212aa2ad3e5dc46921ab430de0af8541d4c568a55d95341afc17aad488a12f54a13b690a14fccc52c844f936568a1d3c4497b8550a46e20bd569429106d5097aa5aab4e534b)))
(br 152
(br 156
(k 6 8 0x45c97a2e163858af99a6d7f5f25e559112bd7e1872f1072de171113d8895f1b5ad2c32c83c452217f175796f51c266d72f0d51aa59a4c5d3737)
(k 8 13 0x42d96a509b5a996112b55ec5432d11141a9c56f259d17142156a15993726e5757e5c8395f0b246be923b282d512bda0cced248444885c85153cde48ba462caa1c8e42194b516a791aa5aa2637690575098a285aa8aca6e2911118d843c6e96113b3a9a94ccc41d571ba08a5524a4c845590e356bf7741e462831326f232f22675f2aed2594b7c45331b2822d4afafc56c60cb91c846a8a169a162dea14de473314a448af4cc6ee29f0d5919234a522297235a81949991abd7e52c4cd7f0b044a44a492d4221cc36586917e6714bbf8b5b0a455f239085f95741266133a4ad4c24bea7378ad1c4cc5e9331b9b91b4dc1331b52a85561374cabc57942a55f8a512222ea152da46194b4911799ca5a6bb))
(br 137
(k 8 11 0x4bc55eaa6995f918bb077b898d287710a556ae357b48b3d244dd5eaad399ca44d97e1a44893f79449632ae2476334e043fa46a5a495d55e5213ebca244b887c385123e87bbda6362f4a89692fd435f0a127ebe8f8bbcbadc0f834d7cafadc97508afa5c47a1da76716e9482f71a30b5fd4ab4d24a4bb0ee1a52ead5297157c22753851a72948d5e67411aa356520a152ca5a6444af9197316f572aed32ef230872af2950887699115de477f4f850a5c5fa1c50d49bb8a0a5371ab95c48caf282bf2837743857a1d494b9412537faba255a55c5b852a5371abd057721)
(k 8 11 0x4e418d415a97f2109f1ec6b2fe8e35456d443c8d5949433553e2955aa190c8c5a8bd2649f4b85d91216b774ded3411435ace55a133512669bc841766a9ccb3b4d05431b0a3c8d4226f4714a51d6b0b2a24a5432390890ad67251c48ef248cd49a491a969315097c556b39b1b0c45499ad3ad4445c547c4c851210f21a491f23ea1ad67223e8dd046b6820abc4d1c21d5a8f90a2415b2390d244ce2e287175588fdbc1dc9b4b13347e978122e2cd556a18c4ccb3175fce55e236bd17a250695089fbfd254b45))))
(br 80
(br 144
(br 86
(k 8 13 0x4dd4114134f0f4331aa3d2c94a8f2f42c91891cdda6043d054b0b17e091c6b565214739afc3bb0d4b2357d3c2154a1479b8a55dd5b2ae826115e1dc6952a46b21857fa4d144a6862dd57999334a5a62ef439195f05aa250f872864a6fe5fe9a2b620d774f18d44d7ed2b71712887922d8718b1b43ddca6a5207ea508524442a96d2894a6e357a0c4c6197e0c3b8d35a653423f43c6ca421d7e0f34d031f715a68785c6ca5a74b30b37528add0c429232911630d0a48a945f98a21c57659e64727)
(k 8 12 0x1594a429652c3052b0c89adee29f03cabd7e0eaaf14a852529161d1c698f2ac8a0c4c4494ac39485154910e893092936a9408930a9516245a7714f852c8c1b54a4192948a2c48e4e79a38abd0493a62912921dd4d94b0c51549264c21a729369414dc534da5908393d2cf2a55db1424689a4e85265aa6986a9e55910b190995992e1aa7952a7ee2244c314d3c932a55d8b3133312949190c1c499cc923939e4488850a542932bf0f2d53aabe8eb5))
(k 7 11 0xa7ad43168a3156b691315aabc5145ed065f1302f52341d2337a88bb20e44a44a4844da77126f5948b168a29a65e635913e5dd2452d8598aaa117989a4c6a8a894886d4f883a4577695ac9c30cae49eea2557a1c453d85aec449ba62af17e48daa28f2308791d8d8615f472d7512824cac35d98ccc3c84395f23296a3aba356a3312f8d32bcda2457512f69e0429759535a76b1aa7944c9d6b19))
(br 76
(k 7 11 0x1270af5fce424e90c8d22c51214be262443169e246976909b9b83fa176b2ee97399880bbd2da6634b263230914693f3793ad4998b5486463541e4b59caf6362730b4445b515b195e2c72f42d22cb15ed522a5a8a8c54b548af662090abe2a126651271548b2cbb15a54521a4b54123559c8af15a918aaf45457e469aa4f91123ed52ee4687597b2d36247772349f034c555ad557848c8d4bd965f48ad64f19)
(k 8 14 0x98aae72b716689a4e2268a23cc688d96459a25a6164ab4511275141558aa95632959caf458e728e88daa244da5299182cd12474b4c9eb3452532111db991d2fb319ece5a6c50b39ba8a4be265a47928262a263a1a689297590b75dc65451122258a171cad2e33699891d1e40b78db163a89908b49693ca325f14e29c79b48ab2fc8cb49318cc1c11db4cdeb252c61ab62978db1da66204961a3b69a2a264e34aa7df469d1424cd32f8936b0276198c93a3a7918629f374664f5b018d131b5de3a9718646e3ab31370bdaad4e4f0713646ebe0bbc6d4cc68eaa7d6e6e53e322ef3d4bc61c2d07a5cc672b5))))))
(br 131
(br 140
(br 141
(br 92
(k 7 10 0xbb23c5da845857632c5d94e7931d8c509395589123c27739d1cc4a1538cb29eb88cbb1a853f231422b4b61a4a7a853e4fd4f2777327e16b659dd7d77130fe538a7b193e0fe33dbca78679da9e7207f9d89f6cad43fa8576b3)
(k 8 12 0x4ecb13642ac955884c9069cd556acb2c69184b8af6f2ec3aa773d59af44982b646494b5177aaaa506a75e99724d9620c505064eec6bb0c2c8cfe58d26cb48c9c5093e106a74393d12d365061525aa0d0ea75e8596765053150ad415a47d7e76d925a9a94f59676366be238a9365067d0279d93f53cbd57d294d506915dc4c0e70b2856a588d909996835e0d0b50ad53e247391426d106d913e48db22aa9aced22b108daa92e27cb64c4a11b208db889158d56766b91898a9ad929a4397aa141ad54e5544de47632aab194f27ea7a76914e4549624ee7a4ed1b55d59ac11b5f11a574bdbc5889f16391a0db21233b46a9d66cd))
(br 150
(br 108
(k 7 11 0x4a48897e5ac7420d4e5e89f8d59d907554757e1cd77130d21c63a989961428126250875284989656ad55fa6c20d2a27d424c57a2cc0ea714d96627d42d55ab344f88f08c4d9951508f4d98ec62ec93a7c8ea8f0b0815d93f4b51881176a11433b5994f29e2371a2847b15f9fa768db0aee26b9)
(br 92
(k 8 11 0x31d8d13166a922a3087198a225ccb344d42bb1632ce72173a8cee3a185368c7631764d846d8e76b32762869f13c69fc56e7617f3ba382568ea8ceca7c4e3a1b50b24f134f9614d4095a69e6265b31a9a935456c26d5dda4379421318a9435fa38558de7d08ad7c4655d9c10d355da86b60f2bb2723ca7e96a307f5d8c188732a7d8627c3faed462164fd2c9fa76c31361951539947069c2d2d476309927d768ec4e621a44f073898b1995869f09f4a89f28cb4d854b4084fc4cfebb508a3cc54f13f26ebbb1cec1be3a1cc7f5dc4d66b5)
(k 7 11 0x2ca9b226bd055566d58981a53138b5536b50d55ab346191330c6d5e832844e6ba1aab541769db0e6e51daa6926e51c4d987716acc56a2d25ac4d4b51c2d5aaa3a1763169598ad9e4556e29aa8ed55aa7d9aa104fa84a313b6a94653c46ceed2b3668519293ad5451ad3255e91d103372ac106714d88327d42155285069b0e250acc9e2cc5919aa153b556aa9)))
(br 159
(k 8 14 0xa7a8c4a494a4546cd172aa8a394c9c5485ca526f4dd2257c949bd461aa4466e9326a5fa1d6ac31662d537b18879384194759b559a17e65a2ca70fa50a62a32c6a7acd734b1159884e546bd47458b0d1e30daa36657f164d7061b26f56ccbb1a8c9c888e2c57c6f51b2e62c35cc2c6589aae576244cd051c8f58a55722e6a76ab642e56a8e9aa73b182b57ed54745853955a529149858a3a9125211f476ab343791e2ac6753ae56610ea906f2fd520d5b9aa4b7692be2e4de9116d9c8875c88715a50a4daab561cec4d57a5d8d913b5acc45e9861cd768fb096161cad29a5895f98a6abb2226c85ad46771d5c8d91355a9316c857d6b31b1a0c5496a6cab4668935a8bf34e2fd0ea76cc75ab13)
(br 156
(k 7 11 0x5e9169158cc458c745a952c3276334bd919160b166c8ede8f01e56a1e45692b5158b2c2d562bd48aaca3a9a668c311161de6b606b93a62cb0f2c31963c91ecd91cdc56d461173b6194b276c32ca276a89e56b230cb2dab2e04a5aed6b639886cd8c366c6672ac9da2a48d3b9a9e51e2d44698c5aaec4c45ad8caa2c36333c8c33965b18b5a8ced66b9)
(k 8 14 0x2f4544a8e0e7651887246478b262336ea444ad2c665b28a11415089f2ee6295cc95122650d044f891a7cfe5dcc716b91696189f23a56afdb22c4c3668277496ca62535436315250dd42da79aaa63a72622db7524751a0e2d6ad50913668219a6ce6e92a78aad46462aa355556cd26b63652316954822eb72348b0e77292ca888b8d6d265ec4889f5d8b5bcd6d8656c913061569127eb771183a7c76462848304e9b0836c84ebf0935a89b2fddc4988324d7e6f15188835c8d329fb1cdc2bf9330c2e57a6cd8e624a6b69b827d722ed0729283632aa2cb4d9bd6e4f15)))))
(br 136
(br 150
(br 92
(br 176
(k 7 10 0x4c8a9509135ad8c55855d2a28d8aa9509152a4d946859a341cec61dc67cda04899779d9fd6abb26e918b516a690bb5aa76771d0d92a51a2a542092a12764eefab1b156a0734798a8d152a1163628bb50ad49e23d1d11e0934150c4f0e1426526250a553b2b)
(br 152
(k 7 14 0x274c6a3a57cb2d5e571309d6ca8b231660d53991aac3cac6348c11e5761249d1e436b0656a10f20e27910e59c91a76a5ddd6f14191c9ca5e5cfe1dae8b3834a7f0a2976344ca589fbbc8eba7f0ce226494f92b03b5d3aa1cda123c7a7c285764fddc55cfe4ad3f859bc51d2d022cc3fa169f2ae42eee27cb3a5aed2ab5)
(k 8 12 0x5953ec1176249822ec61a7d52a104d44ec6226c690c4f9be5626e1fc5b771774090d76b506dc297a1bc7b3374bae8d923ada8d4157544f31dcc935aa24eb1d6c26d1a2c93f534fb2b8a89f0fe16d764f9b4182bb0fe2489f60cacdaa1628c507f598b313b37a96470ed749cb32167390b39ce655dce84c91abb4af0a2964fa358a6d13923ae2176b30debba870a1324facc4f976a11a8a714b5da269f62a056b790a5e1c5a93d7657d8728a6caec2cc599a53eb5b18b1d5c6a96b791824ed135ab165653c5ad8e733d)))
(k 8 12 0x56d4b2ef23a2a8458e4731257251aa94b142aa4eec287629b31d05aaa58a2858228450a56494a141af4508a2a8646c55386ae8445a7460e7e8347420d6b2b5f82656a2fcbb62a84274b55f976d90992629f6289f25d42c139862a9caa90b60a7427eab29060c9432f7154cf4b2366624c44a5535550d14fb130aad74ea2aaa95081e4712666250ad5961521d542b50b52ba9d988a992839acc89a96834e45553189cad2ad95f87d22644d3e44d550d5b1cc506a160a6c3e86aa5413e815ab1552564918b5958790fa2f68aa9aaa0c2d5454395b48e529f26e2f4f25bd6316953e8a8127d5256d3b94aed42c3))
(br 147
(br 145
(k 7 10 0x1452725ade456d162524a53f37bc89c9828db6b14bc85496a60a7d434915da5833b0465d8291b8853d4e722e29f14d4fe5c5aa9ec73115d4e8b529ec617ec13e89cd6cbe9aa9bd452a2fc30672b562860da43050f450a9304ea7d0626eb5b37b1a549313ca454355)
(k 8 13 0x5ed4d3f58c55861a2b31a9a544e4e6a2b142a769988a9a2a841b31d9d8475273b56d861ab3f5dca2dae260a9c6aee2c63a7d0b149b0c6c84ecab589fcb5ba84a6627f60a6ea6bf14e4c536137534188713eb95184ad07535f8488a7246aa0fe2be5e575355d2c24d8639a8a6a8959764fd353b5c89db545356a5e6a2aeae45daab4550895c4c399835de765ed4d7e4ac2d5965f87f608a14c5222cf1d14298cad735355d04958a4c745ad6d2627c83123691235110626d26b5b18ab0fa50a6c5a8831cd56572f226eaa3144d87d4fae4e75b0d92fc98ad5364c4c548a4ea6163554c44d9315e94d2f4937d29b510c549cec56c4192613e9c7e54c62a575b37afc123554ac5acae2f53bbbaecee24caaa452b3795b0b53cd4c556a7294fa858737))
(br 156
(k 8 12 0x2c753153a5aac5557a608c162c8c51537b19552ab4ba98a2e04316c660d5646b512a04ad4d3a12a9db1ad4c102cac53a1e582bf98a6c18a919b823d8a9191c744eccdcc6aa4c54d2f66e27495aa57e131a28795aa242c6622c6aa950a95ab1646c316362859d151e159a9cdc98d2c4a8b7b068b235582f515bc96452d3f1e6a60cb651824ed1647315f85dacc4750229f4b9eb1451442ca221edea327ab3a58a5ed4a5a7b8191cc56ab9)
(k 8 13 0x5d97e1b22a506514735dafe27252c62c7419d8a6a76b50a313b37a454221d3b5ad04b1cdd8618b8124421d3a6a82d8e65cad4554fad9afafc2c29150843ae56b4189cac4388710f555a8398d995d7c5ed656c8c1398d94ec85ac35f43d557e0b544e835d0ae16a5fc4d63afaed724dcbf2269b889a84b49e6aab5618b30d5ae95fa2a6ea1060d56a6ab2e2b2aaa2e68a0b9a5e6416763a9de6ba1e44aa242f543891121d13234b16d2b548cc42556a364c32d5621b25aa1c126bbb99453552e5cd7f1266f172875fcec4c5221673b54d72aba09553641b293b88b19bc6c90f07539bc7415398d5454e63419f9310a4ad66355958b90916ec9f8b5b1a4e625c42e487838ed4c173498ecae6f15))))
(br 148
(br 92
(k 8 12 0xd923631a37a7cbb93d7454ef2afd1427ca1aee4f3717129256d53b89bd3e2fe37a7e3723060de46354a2af27514cb492878751d3e103130a1e148f8728261834c4d3f5f287375dcb42f53ba18c10ae16ca639a46a6236b30d550996515155ed4c2771b6aa2b43a08911969f13f7115b4fae32717a9dce6462871d1768e91ddd8d491927a189f5da3b8726a8ace65aab06d4e89d4d9570db5b45898a6cc30a14d9cea629c2ee5a7f11d96896f0cb6bda1c8e8a3cb48e30ef64488ecb4d99ca2e861b3151438ecb62649c18345a1ce646bf)
(br 108
(k 7 10 0x237254c4cb09285998c6e9e89acc5564ead272475318aa4696a5c4e89d2264d9c64a2de28620d063a31b5593a1d5a24e9b2a6aa8a9d564e96c4c2aa7156c74fabf153a099a3044fb34898b33041dd060e69fafaed4b418d89f2fcbb28291d24226bf378bb10ebfc68a9afd37559389f2ec5dd842ef361d5aa335274fd565aa1)
(k 8 12 0x12d0cd53af42769312344cb649cb58a29d7a9717aab1451865b9d91d10f27428c30712486f1868540cec3885dda5032d6294125b132941e53f2750ec35eafc9d99a2aa9128acd8d8bb293470d5b4947559684b53e5db0c91122506fe4dd454b6e3790bb42885246ad6ad245057aac8bd1d461b5427b14de5d4ad1455e9d41ad86d5c684fb0d375593a84296761224dd4c8ad0e6250e4e2a6c316628a835289f89c6ca4a62a286faac9d4222b5302bd4e4eab143131aedc4a1aa75593a866e226c506fa1a362af610cb4989a8e50c526a31328ab0b0d761438d949584cfcd6264745eaaa19685eb353b135b88b7b2d3baa87f5288332c65a7d9b1b1536584d6aac3085448de9f508a10a148cd427ee28555c9c2bea7a7d8a554aaa0c378afc4f1a9f50cb646504d5127a9a6c9195524e73a9a945245da864e284bb96c4d7ec1)))
(br 108
(br 150
(br 80
(k 8 12 0x564acc943daaf3128a5287b13b89e0eb21aa85dbc6aa17710d55a982655275fdde6355051cf6516693132a93a945289b98b5442d472794ecd5a98310f4160a0c25d4a1069b6a86adc49910b51a059a10b2349989a6d8212e730ea89a6d7e0e636a346a985a084fb094544e928113691826ee34914f61328bf4a964516166aab262559b090b35662755ccac2ab4d6689b0b230a94aa8398df23a489998b356a26c25ce60ea5941a95821cc5293116d34aca6275216918b1c8c3c8591854a3fa6923564eb875ca7c6351b3e83f8fa3994d22e7b40d1439933372b2504534b3519294db0889eaca6c9e631b5297707557e1617e9bdde2e256c12eea5c5c2e377a8a634dea8d450cb38da2e23777634a0a2f9b8993c8ba9a296b22968245c255598da2f4db094d11b17a4e1d72bb)
(br 92
(k 7 11 0x2c2752541647d4089889658cb31d43a9c164c143a740eb794c4c607b95cc6269b04752c4d98d17a48a4b54e227c9d22e4ee7281b088f5c55d22b390a527c8e2962f496092b4e4c2de41654e4d98c5d9364fb045294b5393651a0a345183044fa073a0a28d9ede4b229c9f0409fd1a10d3ebb1021d53e14a9f43a8e8614a4f9fc5d8a68d48eaed3e81598a527ca6a542549b3386d3a8a54fa1e62b5)
(k 8 11 0x136c10970d2bf98a74989663052ea509d30536566262f59a25c26daabf0b36692e5fa7425c996697127c20daa994d84cb550eb5989c404da3692a56084ba96a25155928a4b97f519288daf44eacc295825ea5c4eafe627d159504c23345f85fb572b595846556b5138889acc6697a970b389afe4a30e356848988d2b33966d8466d449d83ee54a509f5ab36a281aa83db344eaf45ea5c132cd8d93ab51554acd589833966d54dafe6295)))
(br 138
(k 7 10 0xcd14156c7449cc423671988b90be5c4b966d248e91d16717a1947a9cc66e237712f42f662535737d1492e64e136d52e66367a0ad449e8204de92b156c74fa4c48ea9c609416aab50e16b4949460a6e3982bf135ad8c4ad47afa82c16acc53614e51d37310bd98d04569314dcdd72bf)
(k 8 13 0x32c11abbb88a193bb1a7f71a491b4e6623331b0439c6a2adaa8d52b44490226d1ab911bb18b9a1b06871754993d6a89b21d5a14f734dd733ba0ad40df63b89514c460cc613b494c676b1aa8a722d7215b514c41aaad2e67741438b11361264dd96e34904ea4c8756d545a95a2775350d7341938b94de72bf15a5e572554b8cf6a21729f19a5ca9ca19714ecfa50d6343afe924f45a811a48d56e2cb568b316214f3b5ade573412e25c56b318d85268a5175a6327a2d663819cc8c66a7217a60cc51d14e2f662cd1690b2d8cca4ad54205315ea0d9b399182ed4b4109313ec1159308eea0aed4a13eb366c6ca9a76304bba0c9d424ec8717b2cb319d8b135531af94143c4c0a3d85459dd8ca3849ceeab534dce42ab1d3e84dd538ee0c20ec695d340fa399fea649ced3651444d5ad543c9d7f25)))
(br 152
(br 92
(br 150
(br 90
(k 8 11 0xbf529564e8bb28cd522b0b4c8695c4b8a834d24648ce29904d9caad3e7f2c65c5aa1375f09b65d8e168e89d30c476269b3389c94429d85289b4ea06251d74664f25296389d2411c923a9b53e8703093687338ab5d89910e6913a21cd23108e51c9921cd2a14fa5437850f151517741bb853577d523a29656cb1a8a31469905fd8c53d7e5644d76a127851e04bb065296a1aed3e4fca1aed2a5b1324ab2e722ce9f4ec2556651c5c4fa1cd281)
(k 8 12 0x1e48986d34a2c1fd0ea512b0ff8b85851cff0b0fe369a6c60c67f918abcae26990c6618b1a26609b4899fcd29b23a4741fe570b3192b91818a1d860da18a1c7f5e8950fe2d3894ae143e8ca4ad944ad834534a7451e46474bb18dc9d1e863272b16f9584fd35766e63b4306adbe563563b231472ae51c76862ef4791eec6a2ec1b5022ed2b6516f47687159caac18227713459181b54585d7d4d14142d823cdc428b0baf94ba39a53e113b788ba476fcf9fc1232fd86de22ebf48ec74522e14f4d89d5c1b58a1849d1e4eaa3958c505baba8a17f132ccfec131a18a815646a26457e16812784a8993ae2460b14d26d14b3da7576a1))
(k 6 8 0x14e5d996b51aa4eed29bcfc32d6a32c2feee5397ba3cee47392a6a095f29265cdd6a07f4eaf57f15))
(br 96
(k 8 13 0x6b276bb282a4d1c32cf2acad31b1971569f2eed215779a0c9c26d5617a9730e465fce42a6bfaa85e8bdac826d6b53a49c455947026af712915aa268217b430b52fa5adee8f539bc544097d1564d93a1da485e9a4596d2aba06722b2a50ab9c8774e89b5289b0d2a5c69fc899665583f996a55fd5cb88c313a52afcb30f2274d29ba489b9cad4e2294b314a59a5c5990b2466952afc52acaab3e85983552a5c27d0eb56298516aab8652cdc432af455a362ecee938bb2463ba4f2b2f48bd5d337917aaba4f592de6a9255bf1a4dd6fab88bcdc4f92b5059541b556a0ca591179584fa16652cdc4919a68b491635c6825e8591e49955d412e28328e694f8990d2c35dda5432d)
(k 7 9 0x30c285765268a9ca745964650b345a81ab3b32ed2b58d8ceadeb5287172ac559479dc8e731d0bd282cb55865a6c0d73a1aa9332849a6e6e890a64d84ea4d86955a82aea71d2ca52aec2aea6cb2f57f15)))
(br 156
(br 92
(k 8 13 0x56455c6ec341166196b5b18a4c5e8b371962c38d13f2ec2ff3223552695ade676524cb9b869079d58ccd4565538bd9a68f3b0c6cb91c745d98608ade4c76348cb22c213a67b4a1c254b6264da8b2e293831a47619d9fe860f3351438ec54bd0609343cb2d3e135618e9d40bb309b4a9b0a5556104c10e25f5836118222ac122a62d05491432cc9df0cc64ed1f61cf9fc456c23143167654d8682314b299583690f231502524565178ae4582a089dc744ed66b1c5d15b0d5d1a2cc476de476fb432a22648d60cf45f67648d17c0a7e4ec9d93ba1c75776109f1355221c8d628a1a1c438a9176664bb9d46d04a2504ca935b0b6a4d21691cf446932c53888d09aa4a6b8110f3f0594f936796089f0b27710e658d44c83baed3ec540de56b2d)
(k 6 9 0x155a2ab42cd9b2d1531662ac9d3f963a3ced3621646cb44e93e276a99fd4759c8d9a194b1a8a42d4746c8d8725))
(k 8 11 0x55d4517f1314a2a68ac313e43842eb34552c6ca999654e7626e85c18ab8369a6d359073aba940ff53bcd15420fe1fd4b5355c9c2b32724f49568b557cab5c893a275708d226b34592c546ab1a2eeae07f52d24ca2ec5a68aa926a54d641b54a11b4554945b48b1d9ca2caeb32508dac855a267f0e2b552d25421424f8548d29f43c4c1aa6da585dced5dac952a562823d4a4d88f2949b07f278daa125855a1c8f26cb32b04696caf979b8a84918c5af9a50e0864acff8755a7c50d563141b516a5508632ac2acc385ec22ae6a471674b46aed732d)))))))
(br 140
(br 92
(br 90
(k 7 11 0x1428f828e3a56cfd39bba1c4f93f4e50f4728eb389f3584ad7e6231a470cd26d3e56a1c6b152629c898a22879f8cb284b3c74961333159c28e9a4ca857629c43d9c208d998942cd4f827c9935d54a10919ad0e53c4426cc25086649e9cd5503313a9b4669393a816932cd139409d662334159baa1e7e2db5b9c9d63e0a0b6666366628fa1c8fa9ece89)
(br 60
(k 8 12 0x16e31d8c4d50e53c8c556462ab8998ccc4a981446aa2ab23246a331b335a5521238147d9a2bcb191c5691318d5e5d546870bf8997551addb33f05ba25869191d47853c8d1d8f888d341871a244ab6d9893348c2f4cb66d8c9fd3c9186d69d6e2f49f8a7bd9d6ee8bcc6ab3912b898a344c4ad13889b69a1398e89cc74f77105d899b22ab1d51c467e1d51122e61ce488a9b8518d52e222266d364b1adea5a8e9a9cd56632d091162489f45668e8fc585b94e2dd87632ee30f995392f5bc4c58a8359aa93325b590b7998a797c4ece17a7132a2fd7a2f52dafce66315)
(k 8 11 0x27c6191396d6c5555e3363658c47c767323123578af2b8ad244489d4995b896c4d235386c944669c4579522bdb31108ec8e3e9143cfc53875244a49f48fc592d226d9b38911135890fa7123a0a7f8325a579136cd7eab1515506db0b655e25491336a219b512be464c5330cd4394f238d84ad5418da7d46aaa9113c68dad90a748b367e28d1317389895c4cdb4d1aa1b4ea1cd773f04adc5b21764fd541cc32751763aa54db3196a8426c3aa9e624ac2ecfe2699857ccc539fc1d4fe5798458489a67313a889a9caf5d9b62a1624dcc42b50e1fc8ba3c8c15a8745d5f330b7aa89b988bb50c4db22344b4fa5342348799cfd23aa9d4889113e92d0f6bb50a5552bf)))
(br 106
(k 8 13 0x44c909128a835a5e3a4e5152aa1b53250cb490d46629b0ea1d4b2539212655a1021cd5a9750abc50946998a116a25aa1083439713aad5b29b988ad2a49895a4fd5287263178e89fa849094d96dcc4c6b697a660f6a19f9bc8a8218e6a19fa0e26b7050ad48ab66c628450a5c284d9b1a5ab599939243234cc6c87524323a385aac4aaa5a991b2959ccc55e2629b2b43184db6666262af9cac63a29315484958b5aacb48aa42b1242a10569f4a1a4a9e14256a1e7ed989afc086874191f24c44a6444a4212e7521ce2d9285361c443a854e1071f0891c50e4844b9c4ea0519adc52146b656e22a8d2544aaa42c8975392a992855e067369fc8922a790716ca5c499124ba9c4ba3e2ca8562cd2564aa464e512106b721c9599a334a3310a695e8f2322542c3)
(k 8 12 0x2daa10755b5425dc4c6591d23aaf5f843aa586ad14211aaf6588b23aaf5f86361ac45f82850ea912363618a1142695b4918989198af43a96211691142af5d819d2e9125a57c4d7a2b42151ab1618899172c662bb05526a795189cc8c1b273ada5d5e45caf89af6de8f024eaa975a8b75d844542972ec41add7a246cb0ee5b94e5a85dd63392452ebd06c962a5d54b509ca4d4e2455a975e891ddd974f578b3b6413275bbabc47c9941adc2d5674fa84106b52bd0e08e98ad439abc20eaaa14bb2c4889cabc4c672bd9196312f734991f23e27c8750ad42856abd41a9d9b1b)))
(br 150
(br 108
(br 152
(k 8 11 0x4e5362ed472742bcef1b4a89f26c950ea4fa1d72b52563043eaf51e2d457af52a297770ea3eadc5a94bbbd7c5b96b674da5c50d76176a6ad40a37745d77853b8b920c9f22ebbb088327c20e3f4d1821ab4d5bc95361458bd842c71751ee267ef34d95a843e9615089907532a545c6aa95a85aa09fc4e228716e51c2ca5f3295a6c284da2852eaf4e84cd0e9b065514b52c8c11b4ea9d22e21e725d843936610f6a13aa5572bf)
(k 8 13 0x1515645a943586a25647d88c4c0ead5a2a2644eb21829b18220576a50c15b97e5d89f2ed5e3043aa2ebb52d14cdb08bb22ea505bd5e5608da2b04b0a957713a4a842a6b0a5ca1b18c127423d2b5552ea50cb0bcd36569b4b8bb5f9f49091eaa93e3057666832b2cb728e95b044f87545ce6bb52a868a286bf17e2fd07552be25eaf2b15222ea550aee272523a1d4a34d91d1575463a772fe8626cbf22e3baee2629a6f2be379dc91d1ca2a9aa8a731717e45c399d51ab79592b111a288bcaeb22ee268d08bc4d762dc1cec71795a86c213fb891314d5bcad43590a15289c9dc38d1e475109fa356e10e5bcfe2711aa860aec8bcac17146c5d6e45d77131174688d2d5764553f5928210f23b8c7692b9))
(br 96
(k 8 12 0x8f272651f51b250d288a845b81948e9f43835a7d6a4ad1150ae43c95227d722e672cd24a46d8a4ad421f46aa9211b21b0a858621c4ad0f5f27b11061c7d1a2d67b395cd6450ca38d64a142a925749468c55267a4f6220bc93fb0a1d732b2b254c96834517e55d1e55d425255914a5c6d26526a4d6921ce4aa129ac5a996916950c9434952c5a28b713343a7cbb5c8b514d958a92e70ac5153a69695668b2528a4aeaf3d889570abc5d1ea2aec356be4b96e0e77311e97abcae431328e3148b89585bb3a7d0eb95a9170a3a7c8baef0a650b74fa6c438b98b88ba7e6f2a6835bcad4224739177672725be56b701326326d738fb1a671712318d325082e4d52ca655e20c19d9657a1d4a20d534cd37475f84c942650a13286506534afc9b41d8c3f96b39073b7b2e2675f357638bcad2f31)
(br 92
(br 152
(k 8 13 0x8baec6257a3c8cd4f9778513a4f9175d9dc1e46daa93e9b16e4fcb1c5cde51e462c3170a229cdaa3afcac40a3a5d94a36827d5429687b3a8e9f14ebb1534093e45d7677c29170eb5f52d361b5850a3710cc9d4da87176cc947a0a567a57cafa9b472c658cb1ce6bf1795ad451d6a2949b22e14a6d2750e3d8e8585114ea1d1728ab8ade51cfe5acac3f96a2749ba9947a182d6ab7751e47392c84552b4a9844e51681102458654ed1426c30a1d3b3322e4cc99c76ce115c6d0e8e7f14d40850a04dab53a889d4d4308f4716331a26a716399c5d76bf)
(k 7 10 0x1691fc9e92b5562ab5034ad4bf8a97751e46c315747d1aaaa7b59171a18b1c5c91dc6931d06fab89fe5c536f357ac8aacfe3a1d40eb55a2857d59aad14da8d10e2ab4591ad67a179abcacb518dbc9422eea75acfc9f8b9d3495cfd4228aa95f9ec2d50e554b1d84b553c8e2711))
(k 7 11 0x12512b4b92b4f94719a61cac95c4cb0c76465ab1444d2e16f31b791322697ab898b5545a393106d1e54ac55d89899b610296af4d04db0cfe26334b598b54b0a4aa4866d3451d0e4354d1656a126210e5ecc4419315d9a6d24ac750c336b142575f1e662b5ac8b526c5e57a16b5362c4d321594f67e91b0c5567f1d0a2a86aa9ea4a16a25d7f4523cd562c4d5311))))
(br 145
(br 163
(k 7 13 0x57e6542d907957847c654797f4528a5151ac3106cd60898afdb3390309968f9a672152aaa4b514c5b22925863e16a512c269cace498a8a545315c8bf51498ae74ed943c7447716a194511e62e92a1ce582515b3150b2a86622bc50d951d16550cc4286628fb0850b0c56abd1d15e6c8a49b34d50cc5aa0a6e2d4262e1c0a6e07173f305425e4a962cac3e91262cf42855e608af9c85794aa16ccc68b21)
(br 83
(k 7 10 0x526bf452924fe3f1d2724e57331113a495e2fc31a948e8cd44abd6219a48dc45167e3ccad432126257822e7f13116476eeaf5f9451f4af5e84bce40a287549690ea9748c7445969242d513d54854a0e93459fc4d8a284a310e21d225542d3a9398f94fa5ad4aa9559c98a0da91508750ea4894415236d54ead55a93f4e51d5fd157311)
(br 75
(k 7 11 0x2931524a4951347692d927e89c4457e923053f9593d4ad9a111525823657f45898baa7e8dd3e3b210d68d895a8643311258aa72495b21964fd8b1d23b1388813da2b04faad11319a60caec2a122210f4565b16438719a30662066af64b390a2cfe93156c81b2cba78226b7319c922af1071318a2a4ea152c527ebf43c7622222c519b5b09ea9ead6099aaf0b88af3a90665a291d6aafe4377)
(k 8 15 0x476621555acc622af28a88c544455e2bf4317a3ac457209d1e57e8dc46621d63b3911d62850dc475618b88eb451154e6be4e532d55fc844945168650d1f8eae67214fa08ad5ac744e6876118251943256c895284a2a36c50a9619395793e30b7947c3ab156a51542b9888a193f95a844458a4ad4228460ce4d9328a1314e7450afd0c66d3d3f1b90861ab42b5862fd5f252c29f945a48b8d0ca8cfe3ab91733115e2fe72262af28739048ab6aa2a2b9a4cfe3a0af2873fa2d262ad904f507310b598abe3644c2a34f4e832d163eb913a58d868327a30d812decbaaa440fb45628b92d59603dd5572a902a2d951706b9aaa757f1d9f861dcc5c8933d172a2afe731118a2628f3355e284224a9b8ab447ce58620c284cb455fc86ee87))))
(br 95
(br 160
(k 7 10 0xc111a60ce42625922626d86675889b2bd82890a1898a14d850e1d4757b649c9318a95f29c60a9449abea6224a923a972268895f4bd2e2578b5bd0f8716392d9c18d5e61abe5ed1e8a812569c862d0f3f0cb10ed99fdc63a10f1d14ebb26689933a1ab62ab9)
(br 165
(k 5 8 0xa3b0457b64608a9d7c6cd1e63390107afa9cc6731126222e8d08b8c6afa19968a5153130dab21)
(k 8 13 0x2ecb4b04b389ba3b646089d3045dac6633914950d72266a29945d8a530cee5e89b28e2cce432aed5eb1176958875e9434cc4ccc650d333ace4bb57ae66216a58858cc6b52bdab31262409ab1309ccc52a4cd36b96cc5453827b8789cfe569cc443041a582ada48af44db2286af9c8a1abcbca87130579b56260cc49ca224e54718c57c5d1b4540899abcc3186671b28318b39060d1e62444a789cac10f136c92e52ab5ab2108bac68aac9392671d1392a7494085797a672ec675965ea92594ec5412b332d6a213344d32af34e59e2ecb0a8ce4b207f28a74eabd8aae6620d51593aa76633309d2c571988a8ae44ecc67f1d16225502116b116298a540f33343a6d73156c8c34bc97c5416ac5ddd5b899139593d8e8af15f530a7d38b517ad9bbc4c2850ec398cfe2355)))
(br 90
(k 8 13 0xa4cbca2c7ca289fdc4b8ac7679e93d46f2f310c52b67236547057b068739328a12b5aa19b3d19b7314a27d9a57d0e372115a354d90a246cdeb99889b17a95122a894769c8b9bc57d7e62b91025888da54b998b662a16f630a7af93d4acdea5cfc5794fb1829a46a71b0af2e6622fab92ee133635bcc67253c25532548875ccf4619aa29d732b9f9b49e86ccc4ca9585dea669c2667b77b1cc6722651d2be369713627f314a857f0b3114f2b5cc56235526257a3a4c62a26315262c127e4770eabc44e6182ad11360b14112c590a843055a1129cc452162a04222894e58a4466265a28432e67319a832229895323e5ea0c41cfd6e11d44cc52f9709ec859a27e6cdc63b878d837cfc1be7e98dc4256879f89893f95a1ebe102bb2369fa6c441bd0e4be9a1b2b3ccd31afc557341)
(k 6 9 0x20c4f99741d3d2e5bb046099a5bb645ea3e2f45eb0662958083cbd8d83318dc44336365e443b645c51254b144694a2bea9256d9a6c968b21))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 112 238 (0xa000000000000000000000000000, 0x2c0780008000000000000000000000000) :=
  (br 123
(br 125
(br 140
(br 92
(k 7 10 0x594db6d10a9c889578493ed7447e0e91c74216162144d87d5190a5dae84a90a2ced74914e19d371f8e8a314f2f13227e3ab396b1423a7f558ab0ab99a6eca26c419324dade3e23c4ad745f616198894fab41356b4a91f1d57b0453859a468f57943157234592d10a5f2cc92c1c429435173a06f92a1c218be8562c8d46bd)
(br 148
(k 7 10 0x47c1256b3111f2befe928851265b9567da49250ba2ca8ea4cfb495989f20cc7c955ac11231bf2224660e064a23a911e4b514b585220fa914984944d241d52e4982bd153344c95660af24a668911e3c8af44acc998b59387bb1cfd4ebd)
(br 85
(k 7 11 0x91a5a14296ddcd297ab425491a49334981b901249fd42b309ec8d42af139092225227d09acf64683b3425482936e641eca6d50b24506925694151c59c9c92a93334993357b0420e4db09990da791b324cf4899292f48c83a5e91923ad93491a5f25568594933e9134927a2429744c95660f3412671d4bd4ebd)
(br 162
(k 8 16 0x29c15b85a46af56b0426a4a23451a4b0b569652675f4754ebd0834f88b539338e91f91b14254a0a46a157849c94113053da8423a224bb7558526910c2495128d598969270b5685f15ea76484ce16a0a46af0b3a0c7d824cd2360485a3b4926a29cb3a08b391c7c2ced62662667b4ccd6c32d628a1246af12624b234bacc15e93af8a19a8494963aa0a9d7a650aaccc10e4d50c8d5e0fe9fa842e8a124a35666489f25b0b48c48cee968adc8d778facd8a24c8facc283559988959895c2c46c8d5aaf6084d01d6da24d8448c9a9fc9542247251355aa30be2348992acd7a7311f08fa254323578932022477751cc2495128d59848cae5f29d9209195d5ead058eef2357824d9b778facd8209b610eb2524651ab491a82a390728f252bacc9e94243a9d7a8f)
(k 7 10 0xa7085a5eaf56b0485851cbd4215e2fd0c5de670b4754ebd15a2b53e2453353896d0c2ee7b53cce5e51c41d2e3ac515e598a164824e16ad1123aacd821672b10b3acb429e8228d2d85cfd7a0daaf046c7cda48accc907320c93568bba564e646af24d66c125a1355a5052359847eef4153af6de8f)))))
(br 130
(k 8 12 0x1949b1124c444c7d362631f11223e932350abc3da622349989344cc63a11349044a947b50cc6462345d51a13a93b0a84071a0a75265054b3111a236ca5dea61a45b6d2792a683018facc8585155f55057d5ea731918b35944dd5e53d4c698fab426f318e8892563e2831f23e2c31f44cf42255e1529511d3da263f315990b2762728d15398a055f2308d5851211e939e854936812a69398c7ca8855db53926824d5f570925e6a35544c855ac104ee0f1d13b8ea269216944a0f1d11e5853b1f9e921093a9c7c0f33bb9893a989ed4e671d98855c1c5853357c7c112cd2744ed253d578214af7711e98a7b5355c8d42c9)
(br 128
(k 6 8 0x13352ce49baa7311335794e27448939528a2ce51a7359cbc4d89314b335796e23c9d273455dc4954d3ccc5674105fa0941998b92b69a5b8a69ed4e0f24e51a734d44e83f398b4e7e8abbd0566c5)
(br 133
(k 8 12 0x855ea9c2f54f3d2b649ada554aa94f295eab415e6db689f29aaf6087329c4795542852d55024b55aa35eae44294e25a5e9d4a49323b97a8ba286d14f4d0be29a9b36cb421546bd5cb1447a522f54e3052a0b549b044a45a493455ea9e7a266af15f2314642c1c44a4620e63538a6c8d0751af44fb057225ab92929f083cad333189741a9c4cd2351d3a0f2b5d1d72a362c74266a75e89f15e9b6089f29d8a56c55d36c1478135424f672544aa8e75944abc236f224d4e22447a8692bd0ace5cbba3d5e16a932eeaf4db0451896943594e502c5a2852d5fa4a6cc08972668953af65212d2f8de51d0ea320e9f1234794e2b47948ca2c1d46bd12923d5e4fb057325)
(br 142
(k 8 12 0x5594b27793498831cec6c1049a553d04e9e56a55cc5924ad3b24d3d12651c957aa70ab4981e66292a3e3e11a73055cfe7d34aac498513e89531e92a251a8fa49254dc3384adbca934d240ff313282ad251b1f668cd04bda46544cf44488951693255eacc2828555839ced3e214a72769f0d242a8d9211623ca4a2e46ab2cc9b9699da92a0881a2a42a35eae4649375c85ca8ca28a39182bacca39b9deae1925c8c92e6c29ce1429d922e6a27d9d84e972b38f84bacc6493a35a632ba795ca8d7ac5)
(k 8 11 0x11f0a342d340f2b1b990e53516146b142af49b8bd5cb141f4b9a485ccbe43ae45caac5888fbbacd7b230ad5e9452ae5ecdd8b351614dd624dc1ec50a368b2359811f77a4a3eb30959e8beacd1b41093559722c47307f19d56934dced8215939d145185195eae24655d47599dcdc66e9a4ec8f90b4d3693b3eae58a55cbbaad370b15255951ceca28a32ac146592251b45acc8c5c8a2a4d4e5981a5428f2ac4288f21562b951d057b25))))))
(br 128
(br 130
(br 102
(br 80
(k 8 13 0x57cc54506959ccc9c93354859ccc1675f9b86096645356669b13722aa66311141356862e6262a2b06b69b28acb99c5ca4a72272c12722f8e6b34693354c6cbc89b2bc4d91ab3a493320c608d29320460a35531f08b96741c3991b778dd1672304691965dd6359c6c59d1a26c478cc7307b2aed6b3bb8c12cc59aaeb62b4308e6acb067f45998b315fa282baceb3112b2ae832b068ad6a3426ebe15e115379baca7cc2d066f19)
(br 86
(k 7 11 0x113311aa349151a5234904ceea69448af40ce4244d245d1f44d444f8c327c4f974369292d9a5120d247d863948c641b65211f3690693619194f81be3f290dec3047cdb2949b552227c8b8f2d540a6c4a63e2143c8b617cde5952941c7d22b725258c9e09f1f4188f32820ca9cc4931fab823cd279262126659751267469609be6620c06f8fd9652931a522a9)
(k 8 14 0x26711041c7e8617ca599a4447d1a11b3354abc46929545564cc5b23e11b454a666af44894ccc8f91f94a36c30fe99aad524a4891332671fa2a349496d0a2c66669c9951aab139388714683ca52614da9494898ca6ae3f89cc6c448cb2999aa582cb136a187f1e54a2669bc64a48e71b47d1a4643c87fb1ca43a861a4d0632d2e8901ec88db68b334de324cd459c9194e4e22669bc651b47d128d6088f9fc1b96d4689b55ccd520c9d26871b08d232aca142a6368c9a6922529b20e52e62a90fa34e6b15ec62b67da2c66233704dd1a55c66922969ba6c57d373da97192368d2c627d36ab88ccc52eda304466227d5b51a08da2efc6d41c7d22b3)))
(br 97
(k 8 12 0x145434ca9912e11a93236973b91f11b1b41883185362753220c8d44a948ba3e2631f948449fe36a909d448949321fd131f4191b47cf22341cd4b2368b1f0ea4684fa362211b458fcdc8889726596236b223e9525c8da2c6d8226f192aa25e7a1fd131b23f3154acc94846b2c869aa9b90865293298c81d886a4d07430ca1e53a4c49986b2e2e5252d091a4a5a5252da1acc4598222cb38c859b051a54b2e3627c90a2a2a65a830b1a771534a6c524724654f4ec2464331389311950d13e4ecde6b4d8609ac8aa251a779b84a5064ca9499a6ac12528908d5994a56c46d35324a48d44844a349aa531960d143c9172ca9ad5c54d35061534d99a965449baa6a7311369b94311b4696c1e48e1ccd52ddcc59561a1aa3370a9c08f250e526fdb8b70e6359128d1454589d4d9bc5e08aa24ee8d146a95dcee3ead)
(br 87
(k 8 12 0x33618319a2acd1714559c7c1828aa435f22a26cd590e6e620cbbbce455eef350cf305365945de730d65cc62e2dc2669a33637cd6ef458fd0c4d9774a494cc426c59a36ee0d244a354b4565886a34cb26e869aaa125226c528d3390478ca694da245289bb4ca61b310cb8b82371fa10b3c7dde325b453d370d0b31678f8ca3622234894d54d29eb9dde3f4560ccc4d8a109b8a649d0d5b1f23ea75d890a2e9b13350d1b1f1374d937143b2ca63ead608a3097a2d0c30e6fa1c7cbb91fa294194ccd973b)
(br 82
(k 8 12 0x7f50acc3b81dcd28d568498f634a0d3223e47ea28d4481855a8d2dd42bb08f9a51a23669121b6a1a992373950b04304559a9a347c7b505360b6da5826922e2e7438dce451a251acb137598b32b4a15d824cd29b10db99438ba3ea160894a433314199857506871709a95353418a9a5c7d973113646e7a1a51a0309a4e69b5688d023f7339a34eea1063a1a9d762b7531a49b0ab94e3340a3425cae2342355f498cc9739b044d8adc5c53edb1b46aad973b)
(k 7 12 0x10694c7c17e66a716656b3c1d49a9b56625293252b356b0452539508ad67821a794a4d2ad65849a229f0a13680df1749d0c9f5691457e1a2244e61aa136899a851f1154f98427e86cf26693569a415fbace61ad56084ba848b87324c498ab4a71210e9dbb9a48d56b2c9e9560ab349b4355458f844dad6d90a354223e8d266234e66b11f34852ecb1f949569356b06769b)))))
(br 140
(br 102
(k 8 12 0x11f5999e8ac6c50aac32d5624aa1a2c5c4941aa7a915985a52e892faa2a455a13eb30ab4793f3f5c8548355c95d515136928a5492d5ccfc59854b0d4518697cf596c13aca4575661d52a4e42ce37334942be4f59855acc722acc508d9eebe26e51c1acc93454682ac1f5568d59cdc2375f598b1936b355ccd22183332672d23e53d741ae660d73392d8c25eb3558b3246376d5489f4b492a9eb1aac18333aec6c5795f59843b04599eeee2cc53ccd3e2bc4aace83451564cd5e4dc4dd9f1b07f254e6ab599a42ce669b8b38d892cdee223e092c199d151b4382664960d162e41c46e8aae93313c7254b041ced65167eb355a354311)
(k 8 13 0x32c48b3c33e6a94ab456826f35509d4ae2bf11050b2d569bcd51ac1032b3c910bbad99e999aa520f67d07d88a527506b3d8fa9915968499966246875b9a86585756ebb3388a35834513f34850859b04242c150df4fa56d94599062dac150cf65e05d9e8a14f4da99a0897b2c4bc15a694197d973f28ab30ab9e8cb20d32c194ae42b5824dcb9252889f4166cb94ab6c6264c52e40eeb34c89965ab6b22b45cb048f9299bacc2ee6a32d1f8b82ed32b9979119bd6ca088acde6a25a3e8449a55b6994d0c565322b4c105a4d29156ace5218b3eace231b41846cfab32522463659aa4444fa5165ac54b810673adcd460a23330976295b1726a888b36295b37196a0859b04c588c6d1ac3))
(br 85
(br 155
(k 7 12 0x4ecaf0a12e6b388b3457822ca6a72cd9b5f19a445639d921167114eef60c1356d1ae67398acc29b310decd88ccc90925446c73bafa6c4ee3611ac1182cd0cd19a9198ace22a9131598af5d89b242a12cd8335)
(k 8 12 0xa52bc20ca752972bb11a579315142a6361e49990ced4a4a572cb0659954f97a56111a8cec53ea72f22b2bb491b4bd2925311a284ee9a94c6c26d671199b345794a46d17018edb1b65cec4cd96af0b6d14539973b8d8cb8b8305974f41e22cd46841d8319622cd2e42cd9a4a51719b1165a4465857b2e233354819ed2a2ced0d2622be679d82359623c8760d3e67110cd99831d8d3395819d1b3365c5d374b14a0f2a5508af12298acd9e0b741a94a75d883a629b2bc4ad4f4695222f3351536a56591109b32ac44d8654688d26d2229552cb23623777256b9d8e5e11a53173afa6e22b32228b869a884922269469110f3174d952a16684ed4ed5132cb1074294b511314ac9d8a565cccbfa566594b738ba6c4091752aa42848b8a186a95156aadd7341))
(br 80
(br 160
(k 8 12 0x62cec51ae4669255c85c9ab2517296946be2959e2bcb94cc34a493153d724c825aa54cd15319a94514ab91aa8394a8d24a3694383a7453a622bd4acd9dc7c4c80eeb339dcc3366252d3ebe0cd2facd9e162cd1aa1cc4f9774383ae46597350cee4b54383a96771b062d7e1a266b733c41d3726ecf5891f5bced364bc67a8cb34cd5e13340aa44c666af14e25e7667ac41dca246d9eb366c445287723e20d634ceb69b19e5c817683b2d8d3352cae8a50c529dc52c7c5cb2c3694a28b5b50c52cad2e67a6e76514b91626a84ba6cb9aea746acf44944db55730d988810492de794dac42c4988da814dae4a2853a19310d2a599abd9b17)
(k 8 13 0xbbe653345151665894cd3c8da3e236a1a3f45b8ac425ecb3989350e362e5210a2dcc5cd0e0f1b1796265619b4f286b3c1e376558cec515325163f3514599a76578598f36912fb4aaf392a68daa59b1119aa198a4842630da193946a96ca304cf242af33466b16b23348d6a898c7c0a55e6b7454c857922abab6b3219a867a6c2cc46a1b336099eaf0a9314236b29c946be11e69136b367b362223e8b09f2bcee18bb88d545c853625a5666b21d4a0e19e46d9ab109f60b54a74313e4d85d8bb629dc9bafaa24451bb1aa6730409bc4447358b15364455e355075ca8e7737))
(k 8 14 0xb6b120c0e73b4d95e16c90a6c832a24866a73608a94ed2966ab4888b19889d1dc94952af13658953116188d4a4549371166acc186774d69216c195622c6b2066923698aa36136ad90ac4f20e68d28d32779d82a6629b0b32c952cd0b314d31ac4b24bd321369154b0e22c503babd3226d622532f2a49a890d0d5ea5658a90735894340ced8a46c8daa451562b3166658b11328acd44cc466e1634f8db15862c4445524456222286cbd07cf9fd456688dc4452a8218a66c6e9a133219a8c3107af865aa69acd88d3c5884b966c52b44d55aaf4cd145385e4536567390a668a2ec579760f24cc5586ad0b1b48851177930d32c59b8cd1432a596a58dced1b2d)))))
(br 131
(br 92
(br 142
(br 100
(k 7 12 0x5890b3153a20d4abb1372f4c653447e328741a9c12340cb58a15134d2491cb50e0773e9fc39b16769f07d42a4648c8e2444788f238c8832a35310aab88e47c8cfeab2b2147cfcad3b9696f2ae95a772d388b148409cfe48d0413b9cdb44390a71a0d7448e424a847257233fd1ca8951a6828a543c92b2d9dcc58a10aa3d463223c40af616a3)
(k 8 12 0x1851e3ba5a9f10213196d2c8547d4a0d3770a998d2c069abda5531f43aec52696918c511f409d4a58a391a1f061d4a5a46872ca62a06e229c91a8d7a1d48f831b2ee2197833aa0491898b2c4dc7e968741c649d8c526d0e544a898a28e5a28cc591a1c5b65a759093b304529fc519669b08720d7610628cb8a0d0ebb34996a9276255760d296a8c1dc69518a3254bd9dd77234385dc8d02c5988a728c9f0cb01fa054ebba594691a1e32b52569d93b96896a934717b1b90f574ee465252d48c33acc9196713eb3a09fc2f24eecf41a98a4d4d4b9191e4e52c64e8e23c67a5acd3659cb3246b48c124789546ae1648f51ce448eae5184d18429a8248f3f3b021a8e7211e9dc8dab2d34831a7e6f1fd973154818e1b832929699623d7ab328e9b869a49415ec8e32ab))
(br 145
(k 8 12 0x9d86286dac93a66a8562216a3152ab5ece425a5c59aa158854a0c54a7caf8a14ed52ab6acc42b6162145b546bd62949a68a8a17475b485d265a29b492caa109f6a86ad9455daa7fa894da198b2d9887702caef0b5dcb496aa2ab2923165ab50bd4f6be4f455cb6a228c39aee162f58aa1a289e8b6cdd3d42d940d5c0aacaa988ab0834caed5b490b355af64f210fa55890d956d244aba495d508287279ea66822627d1814f87fbd89f2ed6a51d743a921216ca0fa50e76928fcf5922849b8995051f0b2a8339264bf77a2a8c5153d479391a6caa0aad7b19)
(br 157
(k 7 11 0x14628e632d2ce98d04316f258817785a1cb6a227d1f13e4893ab10a766d469250c0df43becb4b395f14e4fe1e873d027d2b4da1d24a8a4e4b58a2eea727ca3a1de6821a42ac3164734a8ebe7f09dcab142be531fd4e2ec4dd76534f97357c16ebf534dd474398b244b4d5504ab39850ddc31542b10624f2bd50d0425aa158cc54725)
(k 8 12 0x1462eca586d64a38959cee65c6862574720c4fd32a3acc84a2a5a958812f64a204a2a1a52a1c9697353c17d8b5986a6451af6434124a28ca6d0c378a3a65374190ad40734ccb6821bc286d31b17328eb32d49e7225609fc1a0c40a56a3a8e5b59167a0c9e2a50c7d0509d451d7e72266830d28e4fd734194751cb486a7b4f2a72790b24a79829c8515430d29f210c51b54228ca5a0e5b594c892a8c51ca1b0e2ca7924b81afd3d46a15e8a3c353f27b4f29f3904ff068328ea3accb59319))))
(br 102
(br 140
(k 8 12 0x234832f4a926e88a3646c88a3b7341aac9a96328b2388888c8c88a3d1b54b14888ab418236ee47cd42f6370ba1a9c50a1611f43069a4a3f239a8ab2ee691970b08350a7e0aad26e57e8a316ab4348e89f476d64c737370c5cb8c5c6d16964447f23e658a8cdc1071d9bd2e229154847848d2d571d062a4442c8e229f15666c48c766e5546317a8fa2935a194514b4de225b156852f6461271cd130514939cd6368d608a784ff426146cd49baa2435453087991c446588d9b94527c55ddea21967b27c9b848e7260d568a8d44c1542b3)
(k 8 12 0x1fe5a772ac314accd646a123a9b9493146288d2c49aaf567259189194593d5449d5165c3449cae4f92786ab60a4748a8bcc566a2ae3b371aa3163b2327650a3e598b1cec285564bd4d970598b04868b1286d2254a1436ae2253511b47ea6a1c1416ea641c76920c73b23e54d57052a71d98b244dd425e843d2c11b3b39dcc9d90e3982637b8284899e972741d4d562973114246898a866e2f60a24ea143454cc5935312d43a9213a3ad4e6249d56835384d92eb14b458829a8421d428f4fc8d8a47c57cab9893986c9c18a978ea4e2c4c52a663371610915153b31050d664f0d8294f13e9b1221962d99ef6a2c9d5624f0524aa7936972e2ac815691c6c9ea7319bd2c4b88d054d8d279b8f2a1a484696250d142a6a337928cb9ccc52929c83fd4d373cc9cb1a4ea998c8d6711))
(br 142
(br 98
(k 8 11 0x2e9d6d240ad49bc6459952c10a73f8e61cea62ec9f91b2431896898cee6eb151858cb53728a5ad2d669b2322a4b560941173a9c4429ea69196d11f535197c14f53408a9153b9a46a347d4439aa614e7f0fe5aa553a17753cff41246a7cc6373b64a1ca9854d1311564ea4467632f112426093788a5e4618211254d2e22b348d6a10d3ab3759d2c223459bc8e3229621cb6a7151549624b83fced4e6313e730635487358854a3d3f230922832b151b6c8d1e2568fb089712b310a8db51f2312a858bdd9d06a6869532af3b9ba8d9291)
(br 101
(k 8 11 0x1192624490d5ad3fa48339274b8cad426293558ab297314888324455ad52d13f2994b92a63373e80ceb355a4632a91668c84e52a5461aa58287126e7d27e8909ec36822767d9bd2421a93a5c656a093a8849a6e325916a8c9314d84667f3143a24c1ae61077b11a73a982d569c1c945acc6967d55b048cae64dec68f854a56622ceab868bd10d4fd462248c8fe9549ad48c9192a8a33faad0e049b066a54cc460a4e4e467d06170d5284f6430d060a4d6a548935387f60d7324e4ec8dc9c9388702b5d4d57491562964ee6f539a88354cc4fac9)
(k 8 12 0x2c427f4b44832cc55311119419113eaec8c851c44fa58af43f97a2ad06112b54986a88f4486328d2b5123e2a6633b488bbd2d3720a44556830634890b2226a9548d5aa4cfa54c8cdcc2d8c62d424e8c9556a5b49d2c4649149aac55a3246492466a28343b248894a5887148c24e9648e22a909b55ac59e1373ac64b15e92720a8cd9c5144ad2e327510d349054490d2ac55c8e33510855588f03b4991f050b218d12aba5a6c4691960cea4649aa32975e893c445dd27a4a4b230ea9885495e233726e2f4830ea23c975edb69719559f582b3)))
(br 82
(k 8 12 0x24ea14550d13baaa1ac9042d26a149c49e0b0da291517942cbd27a5ec9d2382d155a2aea764ce42ad8206a98e76a764a1a434ab8732aeda26eb2137579cab424ea624d3b015526b593d4d96c982cc433d1a4345e4599cab5822347346d5310653c9b59d0d35025ce6cb4985ad4c56d0d070b11242e7242e7b235098919215360b2e0b0d024c83bcc152360ab4556a62a755506162f22f4acab71b531962cd7b612a6a2a72a1c360a17aad0bd56cf646a1938a12a75515956cdc2b6ae968cb21a1c55ac1060c9d96c9a9c14508304aa4e4e2a156c8e6321)
(br 77
(k 8 12 0x86943a2c14928a182d04858a1ab4ada86a182c845084df06b1849a8b0da1d94a5acd822d45ad8d971901566765ad696c1815667bda8ac133d666347f20a91086b2d2659ad6c711044c44c121a0ceaba0b2c32e324145aa0c13ab565a4e236303aad62226f1167857d571113e434ab49c1582b3a59190a96789322b5760c1687310c59291f07350e6e55c544dce62ad272560855846867a0aaf26cb19626fb762a8ca5849ad59630b3762d8e233b)
(br 72
(br 152
(k 8 14 0x11116488a24a90fa8a91b50e3215343127498932a63f538297320c86a4c1c66a15fa594c83939535388854e6b1145676c90ab60ab409bab632a1829622e337075a693b2388856ac43e94b86c44889114f90d49c1582b31192968d9461f515a9b266a21a3d94d4349da0d2c21ab50ceab938b5388aaa83273f9535388b2c32ac99d84f49d53b24588a9d853d0cbafa474d64c85199a834ad4c90a71f49d64db40fe303534a9349d64d341be6ea5c3622c5)
(k 8 11 0x14e86854d4ec5a0b240832ce6eada98326a755506162b4634c9aaa1aa182820d1aad14950e8a14256d26a62b4a4b042b59e5ea866eb391c8420d5627d4e05756856cdecaa123e24ca2d2c9bd0ecac10a19baf5661825eaac50899a48a4924ab5eace47192a614d40d564610d0832aa1c399fd57530ab9d90d6369620ec64348682aeab8dc4a86a693658930a143443696935ab2c85855d2c86e4d264345593b8921b05a9ac6c93154e1196097aab1ac8c952435825ec156711))
(k 7 12 0x33cbd0ab5e8bb82c649097a20c51577230d25d9569382b0444696398c92a45162355918254b5a2c8d76c511b418551fd5621ab510b236555aa0ec610d5a8ad2c61936d2aad506930730a68d0a1828fe93608297a763e2222b318295c2831141662869a592aba9b2c32cc51aa111cbad69655b26a62d45e8d56496c324aaab4984b44c622355a96354cf646b2506a7)))))))
(br 134
(br 92
(br 100
(br 152
(k 8 13 0x8b29665d3432d57192be50eae2664cce31915353c9d5e2574349c30ceb1965ca42e22f8389d4ab5d8ab2ed4aa1418a5028a04e26a9d4519075f2acaf53836343dc9645195f524afa19bca4981578a127cb1a9d0661d2cee35e2f937467622bcabdf9d451956a10a19dee657e7a8ca2d972f0afb98a14188324e5925a5054223277579be565cd5f4ac619dc958ee7149c61a824f6bec533a604ac927129cc659717)
(k 8 14 0xc50c72924e57d8a8e91f94c8453e865958b410a3578a6ca63e08fd365f4906bab94349e9b29488244ef4914e47abc2334f97a531fb883bd2442c8637abc143a6d3e5f1f90a2423f4f49e521063f9d4939278b97752d81686173d50896a3e061da63f4f94d0c8fc9c9c8cb0cbacda4accb5330b9085dc63ac841894cb4ff2fa7d0c485b14c899c48a11dc2869f39a5c2e82a514d9481466f95d667200aad51c4ef434ae526f47c0e26a9be53814884e6866fd3951e570b028e172b578a5265972f11965844d0e5285c9e421373bb35770c6c2d964e51722f2fa1d668315))
(br 90
(br 148
(k 8 11 0x216bb2bc619518ec7c1deae8f9572bc1fe4f1f44d3438899a7896a65962434f19696d6453e5ad50cb47e3a2ed2d3631fa79c6d232ca7a4f1fa6a9425e715293207141a942464e99658a09a44ccb40489d696774cb2c46696a7a4f1f61acc264264c29b6581aa9b34d241ad3213277a5936af14321d86598874dc7e9e52c8f89f26e97511964da970b4663a2c74352c2964fa4a3f830b326d5e6594b8fa464ec1286137439b853c9bcdd0e96137ab89ba09a6920ee81122d55789d296928e27507f48a049ea564da959731)
(k 7 11 0xcb13695857cac774084de454b450c32ce5f4f13342e7a2941fd4bb91a6a262c743a94d4482ce8299628a6a952d182132a6a6d4b4185865c6d3329a65cac26ed3378ec8428432cea91598af32a0c7951158299a09754cc2e31fbad44b3196c18ec6432ca1628cb2854a13dc095ea4d0daa31413d41d0ca1a9a9ba0a942867a4ae5ad58b93713362d2c4dcd34906ae5cc6af0c54f69610e9b52b2e3b31))
(br 85
(k 8 12 0x4c4730fe39d8c55e8333055ecb316a86acc426d19b1b044da96832b14a13199a6e82cb29e90859d3e8229e83266a72cd6e4b64e2cc60842acc56eb3154cd06332f098ccc794d857d44578f25bcc6964ac99d5c15130b2e560c2c155c30b2e669b2564ceaea4ade8231223c95d4502c10d349036dce6226c4ae661cee68160abc23ee60bbdd6969ca3cda27242a542e8fe915983fa448160b2e331d15e26ccb488939033712363418bdc9c2c72f8ca4f37599372ce96816691a69566f27a9814160a6d97672622331d1ab314d885524cb93cdc29b6555d0a1aa9b57a5b4f9981e8af32e829b0b3544a8d06ca57adc2a31d608c7d8cb2ccd5e4548eb053165c665729)
(k 8 15 0x60cc4988ea4c426d5ac140ca4a48b30814db063f1d21607d21522b310abb9783158251b2c4be864beb22ed6621417e16cb6b48f2ed8299a094f08fdfea32b1224c41232f4cacef6b4d2c30c48a642a3654b533850c3a8da5660c9a464e9960848d9485d24a8d645970619691cdc9e2a09156a066343948658c18fcac5d44a5968127d822dc9f59d2e3a83021473195d93108527285aee5b59528bb9fd3d12facc84a8aae59657314ddaa2dc811439ea941fd4a204a528d7c465760b7399676b2ed822dd4a9914f28841d3e86182871761074f60a654b0b2d29289b145aa28a9960852d37430cb26c8e7309b98aa24c67a8352c5e82a1))))
(br 101
(br 100
(br 97
(k 8 12 0x4912960a6449cf69d0922f93a4aa1c4688d36a62255829307f3149a25e38d0cc5122a0c2e7a20c389d48ba5e3897e3256d37037c8522a0d0c2645b4b3ba5c0ea715a91a1dc6b0ea3598c93ab3294c87d1c498a527526630686859ad2212e7d4eabc0de91a29112227f4a8ee094a668248522774b84b9c49d2544ad0409ab49dd8a38a46622b21bd2277262958aa8c4183acc4e22be4e0fa972828385883252989c41c50657c9c244e23e8c15dc38d85070b9e931121506161322da1e3422f313898757e4e1c42652e61246176124e2bd2ceea5)
(br 142
(k 6 10 0x3e9418babcb2b04b09539b888d34a4a52c1a5c9c41aee2c92e20c9749825ed27d282a55a98725231f61a0cac45ce631dcd5f0b05f5a8c1488c12669119e8d57c644394d21d4ec5)
(k 8 11 0x2568d1210c34160c2c5949d1d4a0c5c1d70b1146846c44bba8265133bb933889338ba86324446787d294c1c2941446d3a92665195529419a3ce6a185abc948518d8559ce5e05f5392eb5a18508b1cbceaab08a1c4eab58c897a9d8a0ae49b044192e17c8f0ee93609c54a294591bc25ab54b9164309eddc1deaf418b98c1349108ea14794b097479c42691ea13a8244e2755ac655f311313056a4bc2bf5329b154e4cd532a61446d49a9c46662609fd56126a70d2ab16a538285826955ccc29cf695d4d0e156304ef61077afa96126a75a86355cf52b5283bd64329f488892732c22436139d4c468c62969bd152118d17430871de2e4a4306aa653eccd5f27)))
(br 96
(br 140
(k 8 14 0x2d45455f4504b8bcc42ccafa2a3448842d43636689326717a2a645a9220c3c9a464e06b48ab66249d332912a579952356a24c4a9565ad422e847a8533636686689961cdc50430a3d5e126a166cce8a254a58922fa066215681174a2846d1732236da58c8fccd4b488ad9dd7f2ac4dcdc8b84f1429149d2c43a71424de660a333a58eca58a5ab6b5618b5b18a2ad446a844daae665593c44296a10a1bfaae66126a128a32849ad76d2aa34b1a664cd427b133626822d4f7314d96d07b5b666a19541274250ea2545a128647a6543450b19ed4140cc55e24c8d26425ea2950494a91a1ad32af0a29251ab52a246a62ad618932bca0aac4b926ad2661ee4e262932666122a8416b42d45429966c14144f6255264b91a1029722e8d5782546ba8a34a892e45d5e815a8912a2668a4308289742ea144cd0a81a8965571d)
(br 130
(k 8 12 0x51e4327090ccd362942d4f69b93cc429447682989c6a20a5a0ccc8bcc4724742b62f319e84ce2f313cda4a889312769a28cd11799d168226d611434590a6449cb3c766658567a293108db368b0b2fa156ce2669b2693313799a6d611cc9ef21261c6f20f6a130a9459d331ed575291b2873149d4269117a294593a667a49d571899887b9389ed9c2351e52dce3b33a8ce44de664cd9a2941ff26852a2859c63a294ad26c568af951c4d9cafd0d3733988c9a14ad28652d6a4f14a126a5389ec5595a4c9964f29)
(k 8 12 0x11a48536a5186b32a233c9946936af08d5cc9b888a52644e54a4ad3363072a898a3167245c6522e9b4cd1426d4b31a0a84515174cc131476ce6799a4d36094e4cce915144a4ce24d0f33938b287d1663a9b13654e524a63b279b8cd234a5a6e58d6d9584e62f45069c4cc51d99a6e82ab02450226d4b279491d1278f93711131a1a4e30d1d4dca66e47462a4e49d374cc5bcd24cea536544c5b9c4450c9b989518e84c984c08f6155a515a6748a4e4f29a59254bc294e32912b13693267174cd1494929408949c49b52cc42c93d38a92544959370b94c7682b5)))
(br 80
(k 7 9 0x4b616a514aadd040c299a889b4ce62030a9533515964f0512f93847a5d9a4c44bb36821315aa6cc089a333454c55aaf262c69312cea2cd82c64488313334dcc452499b09314d898a4c49ccc48ace33275a89907347abcab0ca546322325111993c14f624e7f55acd9b11)
(k 8 13 0x7506549a0c978cacc8c927283192889b24d2e12b1959aac538a70939451ab38cb142664dc9c349518cb0eb6252c34b83491fa89298cb0c4ce331d129c2861d2ec20d5858cc9d6618134b14b0c9c5bcd29b18a1664917cd212fd184d34d2ceb1998ad4599374b85998c97a522d76712b51a293725f6b16663acb0c15bb0a967b3b87b4d828d2d2d32c9d6a25d9a2cc632b44b85ac46d665e9125d664a4af2b3155696b2529725249a8a4dd2f2b6b2b35ab0c245115992f41430d2267a2b29568b5b0c3092f25e774892957acccf5ac9c11eaf2ac1e52948ab52e1232f0579572fb1d04a18aba88612455b298ab363299))))
(br 89
(br 96
(br 130
(k 8 12 0x4f53908d4994b07749d7d5b12a46522b6d3eca15f1d89544d3e2215e42d1c5b93e55ddc19d85888cd509fc0ed4357819eeec388a2416caba38851361fafa4ee73309b284afc2815f1f4b1121dd7d264444e62385ad894d2e87271a751cd624e9b232cd5089b464448892344b852336f23226319b2d0d5e0f69f02b913a32ec6461a4e5114b9384f986894d99c46b1a4de16233708dbb9330894695c2ddde8a0aacceda5b27a50e528323225537cb89aaad15862da2da5293668790a8dae671909ba5ca63a50ca1ebc25433333aad96322ff7b94d2c3d877c28489ec5ae328d2bcde4f1f)
(k 8 12 0x14f318b54658741143514184cac3a0a64245864c45266f275593726f4904dd251f61d3ca88a4aaf43cacc424c499449fa5c9d6a5245a89ba5cb561d3c5a83266b48d2633274cca4224a0a155626e4b82465f4b41ca49ba92ab8c83181f6975194ad449927a4a829baacd20938c937b898c5ad34a4893448faab46c744689b136c532e24e9f2714f4da4eaba59313354f0c326ca10e657d36abb9ccc334c31dee657c8552e9f2f47e82132afccc99a972f112a2969978ab19b5f8d949165a5932afa56674f13324f4b4cc7c49ca24bc46c9d5629644c9d335b8c855c642ad366911a2ac778524e4648cb159a465865109762927156a5b344cb0e3252c5a9569f57d366717d546321ad5f4d84bd12992ad5f469f66f11))
(br 80
(k 7 11 0x2642360aa512d5043c93365528a1a66af13796a960acf099abcbb2d62887b1c856944d244b360b1902c28cd664e525199b9ec2cb4f99a4e8fa4ca895b2675114e4a933a8dae325114f2ef3347cfe53e4e33c4adac256d7518c9a59b11)
(k 8 12 0x4dc4a696226fa2b74b4dd4524c9c948a5e4c931924e54c56492464af4b9b97f2937352c31a533799d441593b9443d8ea89169a5898a8369cd8a7c9c3b93737ac9a56a067419594698c3d91e30d1b3192f4dd2e57c8ea4f71469444f92e26f59469d632c50a7adc9b0d3410f337558137313cccc18d989364f5901c9f66749137a594f99ca60a2e72f18f0fad31f2b23147511fb59f462d66d33718a176f226337c6c6c949293c94f4dd573318a546e225e0a5052f5584fcdc1e667774bceb5b8cb345d92916524e0a2928fa968394a45862ec30ab28291f159a1d2652c35a848ab208324d64c6c362817c30912498c97d11249939452242da8b0c4dc8dc65222449bad44b893a6eb51bdac25b4fd284896b2f4dc53d455accee26361b162299)))
(br 98
(k 8 14 0x24e8325a4b5870b0912859a20d872f12e8a88fa9d9b414cc6407323d42cda0847d6f1904d9a69226e3eb58eb048f93614e9766826f6b2eeb6b505163f4b0ef375aa2431a5d86011fb9d150699a6d6f1904dcc683076268c7334dad58226ca701075b93a669b5b8b19449b899419469753c644c441a972709b33ad84bc654e2332714bad912c38f93126c11a6357d36831364b912536ce22497a8b0e6eb548853c641471953e5c0eb1953a3c1348f99a6cb5898a9d0e2676b4dc9c23c834f9364644ba654ecd50c4425aa7888a723e5f22e3a11f8aa3a163abcbca10ba914ea43c4662a74892d2ec14f46697115a84be92634536fab3d2e22b51433792f4471aa33bcdc222446d28910e28288dbd2141d356a5354356c45537a985dd16b65f51c7d86c9)
(k 8 13 0x176a535496c2c98841a9576176a5286af26d9f051316694315f3713757a6d9e20c96a570b08ad859a61cbc6199a4bc1433461d64b0c9e2a53ca1c9d9f294cc644dd4a29424c694daac93826d874f4c48fc9c4da4f3734ad4b288fa0cafa784da464e122832be631994857c2c24c57d94be4a89ca62931312463249e536522f5741d0c8588ca4d2a464d1a0c123658ca568621423632a1ada6c54c8cdcd5e0a19bd5f2926248c66ca09997119b65a1a6e6329abcdc1232744830f0b2794815c93b2c9c2872961b341b48d11a39187832b640a46cb458cc7e0ac1)))))
(br 101
(br 140
(br 133
(br 92
(k 7 11 0x23ab52528ea0c41d6c3a84cebd364386f20d1e1069b1468f136479bd1208f64a8c28e864775e6f2c64b51dc198b5dcacd0c475464dd8cc3e1a0cbf3f0ad2f44a506cdb1866a6448850d3fc19b5464cb26b31511d3a94313f41c750256494ab33d27aa092941b3532c1)
(k 8 13 0xad23c50d5a99ca41cea22655b102cf5084b99e206a29926a8893328d5540a856a1cc359124cca350b3c19eaadcce651d6d922565e4c76308f2b273b9ccc58cc666d5f4ac874360d14b2922ac817b85a1cbc1af162f53da1cfc1233f4555b592d29fd3e52132556ee9716356686c114360ab4608244cbad687632d2246ef4f4baa6360593153228cb564a5c0d7514c85d0ca8d64a249f829e875695e6bbc857ec62b6378b0ae4a4cb3da1b068ac312e6084bd1d33478678c39fb24c1a2823d834f0c3548a9bc84b936a947cfe531d082abd82267050438be934baf542264af13f4c81b67e9960895dcd335784fec64aee6975ea84e61124555a2b4e6990911267ea905ee0686c19482b4bd50d1491091ac94f15126548910f22f49a9350b0636cd))
(br 136
(br 141
(k 7 10 0x17ba7d7d632c62b23171a8d28abd59a629112e248992f82ef4faaa5cc14c5524b4225522a60a1dc5f4ca34488979dd32bd59b0c53952284a99887911ea90afe143adde8a915989125411e8d32aaca90559278d269453085651b4562a8582cd)
(br 153
(k 8 13 0xc693727152225831d0a16095b53d66cd131b9862ad498a849e52e3e29f4b19a8edcd1e25ecd06554c74336823365e53e3a4f0cd59a636d55d842688ee8cca244af08d324da2bc9350e251e68c2bd422b76b4fce789af85ab14a11661866b6299430542599cc6690e17a50582cd50a3ee6304609b4668224c146e2565cea848e83fa441fd1aa166acc336833155d141959a25eab2ca5765f5fa7ca46698630c37896cd1635491d33f5c6e30c2cf2e47a7f1d2896928ab1cfc66a5a5663a5124e49d636691d34e571bd5e3043b8ceb3619aed6146bf37)
(k 8 12 0x13faca632d23e8f0b1abc4c4e6b187f59b365e4bc7308d3f92f48ace4eab066986838f95f6cc41b0e4f451639396f4d88d58d5e106145660e7730a2b3a0d7c2892db9ac72f6683f15c4b53225d7b2f61cdc668aa9252bf17456191d2bc3156ac30a8b1b636695eab19a2bb7b166b1da69f299791d3068f19a98ca433653458f848ad45ad8c488895ab0c59859ad6c657d632cf16ab1222aabd4b56b29312d1925112af2cd87459393126caf09b19b2fb1854956cdc1a0c9392f0dcbdad2516682ba5f6357acc2b82bacc6e2b28eda49128b0e6f4b)))
(br 130
(br 96
(k 8 13 0x4cc99aac2d5065fc5399855ab45ea84b18ab9995c2857b4147527271429e95a58ca5a5253c338453fdfd5657e6f3328246d0e4e2ac55ad455cce3a9b26e11f1f19b2ba8f375988ad954126ea2a36861948eca458cf656531a096b8ecdc2368650e2f4599abc9b93741927283375989acdc9b86166eb32dded6923e8bd16964dd1f13747a36864d44988d143411b846accb77b2824d6ef458d8ab3127b26aaca6e3425b6eea122e65a2a344dd1a55c74c2a36234ca6345470b370da30d15434199b34569739994328656c5cca4cca299407557dad2a2876b4b95e6e4c4b516b3730b1f16a93a3f430dfdec7233b5f43cce521264bd0c998fea911a438831bd26ad26ea794fc787f25eee05b3ae2cc59dc7faface36c3)
(k 8 12 0x8107319586bd11a6187315f2134ab46188f2aea2a0b34b194599804da2a6e6998ab5362624c66e0d331039348b346dde8aad5791b0999cd7a55d6c2ac8b310d25b555237a1468999cc3faaea21ec9ca3512b366a8411269558b5263338e81a67b431420b69b5436398ccd5e2644a92911d2bcdd12a32b698ad586c9133678ad988b54ce3a0cf4c66e2b432c7653335795b2b69895c03a996d6712b5662b6632916d59a831b6187f13754541285662e32998ccd9aa9))
(br 139
(br 161
(k 7 11 0x5e89193a6281056b053f618546caad4f66227f4b16a2455a8393ca426c8ba584a586c14192917b5b0bdcecfc2caad408cd4cb06b205f40a7b2932662b926217257bb832a56af469691833d2b294e2d863344b946bd0bd508bd9e8af770bdc59299eb0c56716146af50a370232430ed3290a160cd63e15ecf04c6528156b04a112960ae6cb45)
(k 8 12 0x1834509b8fc740c143aacc58edcc8e8cd14327c985849b54c763e11eab06d55c76e6931720b94a6b2252c1a2d549fb171625210eb55cc744e4cd60d163ec313623b4b12251c89b49cee623a8923acf15e5cc476a37fa3cc5472b15966a6215b5911298dcd062242ad5f451895d54525b6164cc5461255ea5b594c45e81be053f4c8a5a0c972bc4ba8d9345035a1c9fa0d325e89fa6498a8d92b961d6c23b2bb592d1362c287239313bae44c5553bd144d8ad28c4c54560a6cee01f60c9c4495560d1494cc50f7faf863e8ac14aca292732f45b0d6e962623263a810c1aca3a1936198ae6e6474cf11a8eb049885dd1f1dbe898a3b41b0dccac9619882245e7321d55cb836982872384b131bb8cd1f5b0ce9388f182674d8cd02ba8d726d0c9bb91a8ea24d0a724e4e611449d7a5747526c143dfd5733))
(k 7 10 0xab0ad618ab66848aad72bd19a5c8799394333527a08cd30cab0ad41ae6b2991562ae622ad5e2e2a36183697a99131b9ac6ab5cb24a18c12b63617a56956912b646eb228737b1a659a1929198cd45e99a988669877b4c43371631aadb2d8e5e4dcbd8992b73683938a0a5f6351ca3d0e362865e8a1cbd9b5919a56cc65729)))))
(br 146
(k 8 12 0x2f411aab9bb0426e822621874b8ead55219a5ed0454946ab29a8e820696894c652b55c9594c52904dad6534b2525c9735597d2f5434160c5c40a422e434a3626e525cb0416166af582a1a0a5b0b01125ba5a35662d2891944b9373703eb0d2e4dca56a11b4b14c4551a9b081a08a0d251a651272bc9b9b89b0aedb4fa8da5a25562cc2773751a5c4be969d8fe518390ce534b48ecde66ab13b9b8449f4418de1952f3717a448893eca5860cb292ad36b5548ab20d332c255d8ca58b5b193799875504c49a6626248d2e628c5eb1d06769b2662969bccd1e2a49d10246a26aaaf11a1be5e2d2564452f667615165a2a41ac4113b635e9e4b9ab345a0897da42993759266a99bb354311)
(br 143
(br 130
(k 8 12 0xb3041a6f7952d6c9695356cc4528ad5048e9c5660adabd4c61aae2b56b4b98aa4274bd4480c39d9f51349266a5cc55226cbd046d259ab319b3150c442be8aa0849e8a90a24a905e99a99a0d854214aa917a54a84a2854d2e3b299e879039db51a890e224d5206937a4d372956861a0c9bced3315a939521fd350a956849c9c40aa51283cd823e66a99bd4c948814a64e05ae4e52934d86f55d3354d2e62c10a961856e4eb0c85424751511ea1a2692455299e84eb0ca589d6187f252409c6a6531534193ba5d3c252a9aa6973d094c74e21874b26f3313b5393a2662c9)
(br 136
(k 8 13 0xc515e2f5312cd9b6129641d3c2674560a6c49cc5a28aaabd12166cd152afb086f4dcdca48959884ea64a9628939279898a890de9b1224d93157844931549bd87619b84772e23aa2d7462945cbb0d36129c1a0e9f4929a8e89d4d91da7cc4489314d91da888ea24aea84a9cc64e2044cb0d8b61a584c66a5e64e790fb291669893119441d3d864daa498b2e4c6f61873ba8820d0ec307d5e8bd48d4e4e89aaad4146c3628275860a361b169a6d09130cc52a73f56e4e3163a7b15b54d063141ed3a8daa69630e6e0fb694dc52cfb2712261b148331b099b2d28daa683182476634ba78c315e61d244751f5110615c61a36652769630e6f2704ea1ca35ab1512c9)
(k 7 10 0x1296094b4c452d0e52d07415cad4282a3958b999854cf4c5a5b249699299864b0c2e7061cd86830af30d9343a29419dc8430c53b1498931b493baacac24e955291d5c88db0c5067743c39539bcf454e3a379064eeaa0c3459473b9ba259315)))
(k 8 11 0x1311334b6624c556b90c52ae82c1049d4ab919ec5a0854529b4d5c2af694b6c3932d2b3957330a9316c37398b24306824f42c2bd2c2cfb4d2411ea55c8cf2e58b4164852ae41bc9b5c92727a5eae44697b4550d044c899528a5285732d07d3163a11ea1528aaa249e99ea15782bed28929572c990c2c8ea4e2772126a58eae23a7390aad824c65a287211559388f8ed24951462454ec510a948ab16457871245466f2768ea5285a894313b51b143697a93d5642b90c549f46146b916436956579bd35b48a523a9596cc59315))))
(br 98
(br 140
(br 136
(br 155
(k 8 12 0x2bea102471bc6acd1a5e88db2840a34ad9672d4dc9c29c60d0659aec679678ba5854e35490b360d164616a99aa53619e8324e1d4aeb317d59e83332fab2963a49635c5490ea2cefb3facc8d231d0a9b4a7e1bd4b25a09141aa63a51b88b32a57a60d351774515939a6aa292f0ca9fbea3425e8abd12e5ad6628a9f9fcb532c3042a7c8d11a75145348754b95f0579f9d51a915983109f30cd247522835481cca28326ccf04fa368a992a4358f641a9d42cd)
(k 8 13 0x1330a196d6c4b90b4183fa672dadaa447527418a199a9c195a5cc63b1f19a47d338e891a3f1db7a3c99893df4cd4b6b64c55b29224555adc8c46814a369333599330b3dfe834b0a1668aaddc66d071a08d51b0efb5b8f88d23a7d26466a8427c750b399a359a14c878ea454e4cc6693349d6f5b10613773999771324b964bb8aaa470b5b91accaa97316e4da86665cc91a8407d4cb0efa2dd9a83adc7ce62669f846df52dadadc93846a4666a708dbe97a3063b1f4081d56628c4fd4e7d6491f4cd2348c744c9335389159b351f4519a28acd19a28a9961a662be8d2be8393d9d6617b4a83ed9692b319aa4a9e9e49c2cd1a5eb0ca2b363f1b))
(k 8 13 0x1515cb251f02fcdd865caf4122b35e88dd26b246ca0cdc23566bd93c8ca4ab20918da5a2449ba3677b1a659a98cd4a28246c9afd252d8d8814d8992362866b2d668c11495fe5617b4f4aec28f19e5e983458e8182a11f4cd22b2daca6406d50d0ca79e88ad665ac917125687a4a5b1d14648d1e4554ebd5cc2c2cb2b083b2a829b93826e671f8e896a6c98c7d8615d91c7c3b93652c2fc8e3f5b050532c34763e83142a185ba1c9b958b726c282834cb0e3e81a289b125548a38fc7411aa14db351e4b4265434113219a99325425ed0c508a14192d5d9232476351860c75372b123518918d261ddd920439875bbfc8e8216151b26624c44d898a8cb08b0d04f29bb9ccc20d834b8ec7d7317))
(br 146
(k 8 11 0x26e8d2e41399bb0ccd4bac42e4b5a494228448d42b99c8a15052d90c2c4d97248c3044f63e28b4195c8d42b99c9414b4588b9c6e834316a41a76162b991c7e62173411728fcb643171122769b508a9018aa502b50a74e89d08154cb53604540aa59aa1b0866accb50894b96ab111f29d9a504accb536a1a28a115b30e424c450dc4d3590b5338fa0976199c7db48b9d9c4ddc6b28918616ac34483aa84b54daa66f11)
(br 136
(k 8 12 0x139b9acc2447d616e71d27e14665225621cc7f598a2ac4eec30b70b739cfcbb4c99a185a491291061d34ca44aa662146910c33288730d12a98ea0c538a713b3148845e8a8d2744ecdf374d89913254d04a766a846182364d98d349bac31d0fa8ea37a95484392244cc4468994e836d869ac311254cb99373732e4df2a8904ddc66ea998c76d22471d0912258618626d631d32cdc6351a11a91a6c6c2cc51224145664ed3669489329da4ad426641a9c4e88f2754e275471d4389896d4b0db330da8308f2f9372747e065c2cdcaa1948f0db4d11f1d27662a3488a99bc8d9322253ab5131a6a3a194f6a90a34489ca7ea30b6a2434a354745328992a6365f1460a2a3146579b9dd86c9)
(k 7 13 0x16199ae409b99e65734198ad44494198b24325723265a25a64d86665cd3d9d86198330d075b50e8b21040c74aba82c191820e624ed32b906323a83488282bb98e774320d72a713a6154909dc4cc5222e65ce464c6571d2e623aa691373063b7a873d2f83b13195c5c97a83433bced72a310e505312141de76995c85c9dd622829899498898c7512224992167ab9276988ae1b7a1ced727751b0d9315))))
(br 133
(k 7 12 0x1073f0c94189c92daca65375b17aad8a5d2453af67e1aca11068f60d3c5250617b73668c14fe9e29c5dd756267e4f56591b242f67e9198329a2810685b2a932915e66891a867a9927e66829d4299106859eb26b3430a1608431829fccc17a8f9fa2aa32878708f60a2b732d93f12d64c54266b28eb04de15a8e91db9d248acb460a85062bc2df59475766f027e99c5db57dac9518ea16472b)
(k 8 12 0xb318296a0c4cd0422c5353823d654629cb355af44c66e4c6564b4539075f2f6868fb249791e5997d0c3c5d250619a99a08aca8c24566ab5e9215dc90a7a5657a8547d932315f59a8e214524fa6c57bbac9e6e102ad524636c32d122594c5e06c6282a793af427c6a1bc85c3b244c95a3369213f6796a0e86143b2d653195ca461899a085e8bdbba8c4c8b9d0592af1422fa99a0a529b0c14c93d50a0e8608f55af45ed6c2ae528e92d0911467737abd933119219aaf0d694af682264a09b4a2af6cb2323a16347aae662bb655092f17355c755ec1958bed04106c3a1aee20e7e28729608286cb4b0c5d767e2cb41addfc648c394856a0cbdb2d0e47452522bc369893a8a0d74baa364cc4a2860d84546d7af31a60aba0a344b26a37399854936c34fc2d58626d06c1a5c763f17))))))))
(br 125
(br 130
(br 134
(br 147
(br 108
(k 8 12 0x30596ab0274ef77ad81eea29d09d2bacac51424eb3706b305853ab36589d234b36089919ab32fceb5516524659b2c59566c5166c1418652fcb2acc2fe4659566a733d1c51ec26084688d83a9ca69324ccf6b3628c5133bb9ec57a262ad0753a34a895f0b5fa440f2a716352ec29d5985dcb1eb49a244a8a7702b3628c986f2aa89a882667bb19bd8a0f66f24d2ab360a7c53860b2c22686a74e8890abb1afcb1983194a841cf24ea9d8ac9)
(br 133
(k 7 13 0x28f2d27c5868ecb12db0a42a70a3aca422ca890d355d12a3034d1345aba5aa7668a73344ea659613149959abb3414f5732e8b2164ab4648ad658ad4fb044886090aad286ca1234ce8a853059651e5abf15553c5fe9e48eab51998abb4665d8555a2855d235914e55c4ed8d97619e8ad296a2b2662af)
(br 98
(k 7 11 0x5444cc9d166cd13e28f6123aa3d2d66c149d9456890dc51d5b8791164e90c91a0d4e243652a31d51829d9b595085a55ac120e4494aa312266a9d2757056a66a209fadd0c545473390859acb470d2b2ab51d6689f09f8cab4b49320f68ecf5478cacd82cb060ab432268a0ec6a3a6561b485df1a2943de6d475b334a39e6b32d)
(k 8 12 0x14348c9132491a5a8e889b2b344656616e86042ab4b777064a76c2aac7646cb2ae2fea21660de9356b04c695e60a24194329b55a13ecb60a6455e8a19649d1449996c1b0b253b3d08956889286325452209117721a157e21596ad15ac9908d4a24226a22955ead19719668cb2ea2b6cacd51418357568f232d3250c669836519a60d5d13514e8b2aea596d2c10f6cd0306ae1bc85b2a271213f8f32cc4a3b57bc91d32c8ed5c44e9e10b8fbfd96d3512d2544476ae89a684fb2c5fd5ebe2fc64b442250aadb2c84af95fc095f6582b50ac1b2c652733))))
(br 153
(br 171
(k 8 13 0x48c4ca9f212c6bba63472822fec653469d04d917f49b885f9a2646d26cd4462862d457f49918712a35590a443159a26cbf608cd31466a26f2304539825e58a7914e6289544d8289b4c7450571968a0a3b9d14a224a5b487998dc59a09ba6e5c2665aa5629774749d13a3ccb4274a5bb9775044bc76d20f69ba491347512cd5b96910b2d2d22569ad95fc044c4819686f305318e921c094f58cbb9364050b8919e21319212032d68847526c1898cd1ad247558e8c189d44bb90a52c8412a8511d42d56a25fca5085a7d5643790add3c53dde422ef51898c106092aafd189542d5460c4e3b694489d226cd16fb489dc4cb5214cab40bf91d240f29592c45b229c2759e9b0ee539252ad36af0b2da662ad6683ba4cbf2ca4d856b36ea136cdb4cc5822bc57a9c44a941a512155b8abcc1b2ab43cb1642c9)
(br 163
(k 7 16 0x366c62b46ca5455b2d8319262183516c8bba9692183b6a6d4f2db630183735599c55a7c34ab4825c4569a4ea25ca52ddded32d0b4dcd266586c9962169e3643cb2eeec18c8c191dfc13769263654995113ac96583c96769099b4cc498d265a364858a7cb6ef312ab4991dd4a4a162a29332e3b4d04ab66f214d4dac615660e5eeed9a88933342859ac9988bbb669325)
(br 155
(k 8 13 0x4852d222c109d56b2c4998ad1126ceaca54e5a5155129f21177a8ac613a514cb7729ee280c451389126486ca58d01888a2cc43394f49c8490c45124851d40490d9468b2c60a03113cde4123a8dc58a10a4eb3c485224b53ac54f94f15398b36034916618b23488306223cdc4b188926ea3250856098b214f865d6777166c580b645166248e926042629b66dd46087b5de474588856b042249b668668db6556abe42c9)
(br 167
(k 8 14 0x2ba4efe4aa031dc7abcb4cb43153e2fe031113e808af30522d9101568ad47566474c95248e84366c0464a024851da696d25b0115e879b578c104db3edaa4a02af07db8a3ab34f92d13a1929d4dab4ab202544d348afc69843202535373634c324cf5097e53bfabd0e142c5226d905b598b3bfa7c50f1abfab45fd6d5955f1d18a244d936f2d5fc052f7719e546eeb48af15ecf306ea19eaf3062213652da45255ecf4398f20377232a49534760289dd45de03114bd9c23365568af8e92d1119098296dbd8a12b6922698a228913e9913f494e8cd0af134b444c7602b7)
(k 8 13 0xaf13a2755a0d132cce49602732025357dfc255b214b01428af28522bf10a28522142ad4d8b19ec4e996ad0a8c46263664b0159888a544ad8c4a99692ab4b68992759650e4ac91513664b0157865ab4b6997b7a021b31948686af0497366713a7db88928dc89a4a67b192580acd3e7718257a262a3793664a33c1c4bfa555ec11832515b1333867abcbc9b32544d0f672b646456c4d9e534a58b38ca42af1a6cf9364955f5318a5457e14abf32c52b255e3bcb94d2335514b90cc419333c8cc0992aac655f4544f4e18a9f08ce055e65ab412a59b664a604a8c4627010a12b53a34c3349d3489d3d90d5ec9bba9c14e7b88877579411ec5090188a6c2029f88c4c50d362d3013dd9c3d8a75fd3e2bc8cd955a1123dc4603770f84ca32ad2aa809eca2a4260a7f4eb7)))))
(br 150
(k 8 12 0x5645dd8b010a514a67abe022955b430852aecdac89b2b4c39595a6b6a562831a5c42a957e09952da583470a514abf80969263595684cab4327415bc068605955b6967969629b36315a2957e5243cda56f01a7c4c30456d4ac5ab8858679a6d219f5142eb3575685998a5d54e17fa317e87085cbd8eaf5319a157ac9658a58d822df9f58d7f0b0a16c94f52531ba8d90a72d98767d1769a186cafc56a9eaf77a3c8c988c580b1251c58c4fe7d21adb1458eae3cb3eb220331042c06aecfa489d314608775b46559862db53f6324aa4925acd1c166a166861536b362c05b337)
(k 8 12 0x5bc55d8b410cc96560c1cacae28ed5e822beaf989875dc2e2adacd5c5260e2931dabd0483cc6870b0a8d5d5a2b61608ed46ef572aecb29215f6f1498ed46aecf192d92ee2be9e8386f08b57a1429dc314ecda2d5f77abc2e8723171ba8b3c388926582079ba98371ad8c10f371a895515b510aaaff53acd940c14d93157d4eca171acab6a3572aa0c166a4eca304ada8dec1062bd277bc1a86234abc76476f678c1314a898b7104da35835515e62b25b337))))
(br 155
(br 144
(br 98
(br 57
(k 7 10 0xd12669f23e4fe669b11f20f5ba9a66a513fa895167a3e1dc971263ba7eb6918bba5c9f2e260a6e66ad2d62b9261ec2b73657ad97115c2bd6e465c468d6e66a309f4e4b24c9123057111a3dd6c4f84fd6d9e8fecc67ab723c2847c7b5556da233e0eb3)
(k 8 14 0x192448f3754b4bb9236797f556a21134b5deca2ce3e306a314e4f85f51a349da4c9d98332e9e9713e1c6ca3e0b2d9c892755512296bdacc24d465f185c1c9c3651a17d13772a635b51c1d3c4e1226cd44489b3911b27119a3370a564d9aaa24237120ea78b720e4ed12b34b8cb955c1acd3e5bd0723e77528934e4209228956b04968f22b512079b692566d66aa0935d2b59217cacacb2753e735b272648cd6c8496a296dc4488f3554e6b62e2aab645dd9a554e2555135923a554e339157365391b29fae95732d396695b7960a049692d0b3b294955459d947b8712d3a96f7125b5b4b8b68f55b488932aab32aa596733f4b59a2da96dc53913966d558265))
(br 108
(k 5 8 0x155324608cdaa859702528e2cd9c84db348389b5a9f59325)
(br 103
(k 7 12 0x8e9924694a14ec966abc2f2a5668419923063acd44cc426e7211a9f324ca33513250544bb5d648a9a148daa85dc71b6ad63ad109b649252fa4c59359188bfccc504a74da9e931654cd365fd5542d5c5de66089ac9cea71f9f8544cdb293348eaf4f0b2a3f8b5dea65951f5de6673175506a28f84d096ca9b609511368eaa65a126753241a4e252a04349920deb34495c26cd21a28524d9250557449cd5ead)
(k 8 11 0x60eb29b224ab8b2b26daad0acb035509fbf997afdb55a192692ada33f19653c60c9d5a2af5568d6c0ad5795f464d8cb1376d55ea60d22af6db2a6ebf3108556857a2457ab41ad5aab08915a69579959a26c66a24b28af26eaead64a9c59814a98ddcfac94d83353264a955a13664c9466992d12a60d24689f4e32ca8b042055ec92b8197676b4cc6696560e0cdead498c90bba4aab95c8daab343373253aae324215937d0c4d96fecd928609967349cb89830af3354ca6afaaab5131f))))
(br 147
(br 98
(k 8 13 0x16ac909392ab69ede496820d4a57057c1ab6a32e2aaa9eeeb2853b07254fb6466899b06f229b9930563093598cca9b7153a4492a7db3412c64d6aa17799b2c5aceca0d5ef24f49109f9a93bbcad59228caa94148acc266aa0af7764a9c4492db0a7a504b8cf60e9f6cd44546e22677722507aea5a266a32ca9986cd563eb3163ada669f398b3125bf82ceef97b1d74a08aea555525a6cd8eee29a9556f373525a6c95b47c2b64b2d29e8395b4fcd73625a8fad49eb66ef712bd643d9578e95f20e5455bc2e6cabc74b386ccf6e2123cdd6f0bb92c84ea8c56f0a2867ab725a505b2b337941474b5a8630307c1d96c339)
(k 8 11 0x4882bf069195d6ac906f549122acc1a829f56979264a94e5965155d2af5106f5855a1bd6550ce5929d123569514e67a247719895703752eca0f75fabb24544b8cc53dbbb2d4e55c852ae183572cdc57b0a5dc69b832622e2ad14b3d92d7d27330c9538bd95c344c1579bd265445aeef592ce4b6d65556b5eeefb30a924456b06e2113618ee0d66112b72c29897bb8aaab319a64a9e265044757fbbd9c15ac1ba8acdde8a16777a8dc6671f16648a7227d966485053ac12a29c89d53682cbaa84fa54449513e84ed949f50b242826741853ddc4ed95924fb2e7a0ab15d5b59d8c408b341ce45353d4ab042ccee4f87d336aa9cb2c2bcae10b834f94d4f55d6595150d3353b264ad9))
(br 150
(br 142
(k 6 8 0x2cccf1530cbab71357b8cc41a6ca33e625942c365abe158b3913a28c678a6c7ee233cd2b5628629a3c32ef451836696e62d5e0349)
(br 146
(k 8 12 0x54d63029d5ba9b2cc42e3a96048f56d4455ca995b3366c042a59e4cccc9525dc9b99d4c629529ed768e088b16c6830a9468c52a6a6ad0c5b1856dde666b2eecf859316c651860821c08c54f54a591e6669fb8d64c1971a3858ec25855acf27eacb02c55a8b1b076514e2bd6367d4eaf39015660e14af832c2a8b3ea60af530c2d4ec36d4f8c502cd3f5d54d3759a38b28a1bb89b58566cd136b0b1602026d0785c1d4cae95ba9d6672d9)
(k 8 11 0x18b77a6d649993354ab4a483ad658a564acccd9e315b363060cf58a10256b3c9e936c55a89e8469073d5970ac56cce49c96e5c53f5358a526661533b936cd27ea793f294b34db15b3012a65a9312355260c526eb53a38998cf626aea928a536674915e2eeb366852a9c1dc9bbbacd8ad980c7c628f23455227ec56c8cf2b2c504cacd8ad91130f7596798a315b29fb1828d1a5904dad6c6a14c467856ecb6b1422cd4c6c94b7056b7162cf6721855188d6c8bbcccb72a624cf668acd52cd272177b8a5c1dcbbd853ab36cb160311)))
(br 153
(br 145
(k 8 13 0x4f5577109edc6a2ad1819ece453856a155ec915e15d4e166736293d53d3a2c7a714e570a7a469215f1fb8adf367b15760eaa24aa9b8a2260e9268e7234425cc615aaf39b3d47cd94556488888dc67a91171a8ab4d1ce7128d089b8a731d19f0d953c4f5b3635995653ee4b232ea8c95114282f63f399579f07367abe3f5329e98847ee2a4cc6ea302ae99d47ea75913d6491f56d464a27b710d1578606e33d53b262377)
(br 143
(k 8 14 0x8e949d7b3c606aeb796fa4d3468857b46de151688344f6b7cbabc1827b5b8d167a6c65d5e2bd6f6f33f5bb8af617b4de9c5fd665bcbf8aaa9365bde9d5e57155312aadc426d92126c956d96fecf9fe6c34e67558ad97c98e9f3e302ba89fe057513e9cbdb360a247bf951d9b3d361971de6ccba4cbae9c35f8359c5ecd8570e647bfb3d5f53149a689bb695133a524d9a6e067a544276eaa90892ba4abad64516821cccd264a9a8dfd5a27a89a9c284ad358f666d535c486244a2aa28929abc29b9b2cb7fa28cda8a6d920a9a9d063a324cd2a229375152a4d459ba92a64fd71ace5c26eeaa885659a56dd54da2b460377)
(br 142
(k 6 8 0x145574ae9934d0bcdc59b5717929b574493d13d65ddd53412eece8d1b283129babaeea9b8cc433e4a58d652af6714b65a9b71303539e85feaf711653cd4e6339)
(br 146
(k 8 12 0xc118b631b21937753abc888a9304cd6c9775395d15daca94aca635565851abb6314e5dd96afcba2427c4fa35826056d9f84e6a6624b8dfcf6cd9884c6e2c0b34c10c56c8c966857a7d828118219ad964aaf2e029d4454abd9e3341ed9ac949d94808cd545931115e4e582324fa54d9ad9d4a6cbb977bd9716b49fb2f53ab93f564113ad649ad54d4413731d6ce6ca09f29b77b8d64adce702ad2b2405b25c4bbd8d01ae95d192b5055e5d2ad92a6a2604add8e733d)
(k 8 12 0x1a264ad44d809b32aa6e27b80b344ea02534a494e9d07b50b35934519ad48b8aa7ada7ce4141b385993763a4ebd9e4e5492720df57182408599bd3a770cf1bd1a4fa4d3771a6856897332775987b5bd8c5269adc964a48c1a68c1a0a1453ee204999d3f3fbf8cf2254f088d46e235355b2cfef635e98d949fd04a4a7e2933fb8ab311b1a6f36404bdd34aecf4a696555e7f41165bd89d0404cb89324f6cdb88bdd96a331af8b89975129232c3b91268d26eb310d9526e22ca65d44c14f9652ceb8b2d5a57462b6603410306e33dc082e30166d26ea524be866dc69b012e25c7133da8c46ef13)))))
(br 156
(br 142
(k 7 11 0x12b4932c658c9578aba4cb3b243ab2c28d96ad4ecf42d64a16b310b54ed24bdaae59d7b55cda525225acf52a1821bd3a49d5c515824eb2cab83893702af56b3c609465e5615a96f18293ab9631361dcc29a6f29da484994f5728d96c5)
(k 8 12 0x2d455d9b0112a5959a09aa116a954e81955250b3603111b2157d5b254e226a76282df3d89b1441cad4f71251ca8c1cad4f6a7b92c8d933c6c89ea54ad0919ea359e1cd6315b1362e24de58c2b4c5ce8c551eba32c57b3cadd6a3427acf5793d27acf8993d54547b1d4ec323039b15463153f0a5ab59e336c550ad4808a162def023353113f4c52612781629b415a93808a11e58aa319a2bc2b5034b679590f260f029362ad6ca0af53c042a707ac90716566ae35bb1b14126c14d92354d5e15a9e9656106d6099a9bb1b3eae08fc38a3a7cc1d970205593e6d4ad94ab82560e2970a83c1d4ec73d0e2595020ab24cda4086554d9541c085494a831528f27e60ea681b1b35b325))
(br 143
(k 8 11 0x5dcbbaaa2a55a28a6cb36023703360231341aaddef640456a0381b599c53815d22671512ab750d2a0d84ce9b0cea7bd8a48cf498bb97cbb99d365c4be99b6153def37130a8ddee22ef59bf82a33db8e245394537751b88598c95391a67aaddef60f6177aaa442bab4e6b32de5ef4e6787bbbabc18d5a2a22b6c26bbda9f372306096d1e2f6674d86297cab941bdb3452d1e0cdbb99d36d9c0848d54a0ab45ed9b01ba93d17b9ee241b8912a71216b772b254b3efead29a55cd966c0426c93bdb26a353)
(k 7 13 0x4045256aabd441f56aa299a55ca32c74580c440c086bccd94a3bdaaecd15aabb3d5219a15acf3156b65165b1839d46a7576484fd54bbc04596ef432ca2bd5164aaa20351446ef530cdb2a7ab0a82156adb3603636cc946c8d98896d524abab43d95f1b37746d5453853a25b254d9ec9a88cf192a117106fcbd8ec206b3ea9d92d92c664d24a28c519f7158d2215e28d4f7764c467b23)))))))
(br 162
(br 78
(br 86
(k 8 12 0x18d4e49c8aba26aa0c936a4ec256cadcb460acb7b31696dc6630b266217619394f5553da99692c33966493a049ca54197799c889aa9694ce02a9b39394cc9ec9ee31d0c8a567e2bccbb8a72152b8d0ca9ae3399e92d19f57988832053f14e4e55565dc535b0c8c34c67a9ccb98ac219a69ace0215548a5440555998a74067f6906312b5599de51210680acc41a6acd0404da6543b2d321798e8510b721f128923b79a0d54556eaa98cbb493f10f53c497519683e261632cd33119a65c05525e531262aadfcb0834a17714d66327262262b09a54e2af3180cfd931f)
(br 80
(k 7 9 0xb348d3920e247395aa0ca4a7a194a1d246ca929ccf646911338f901194378ba48a024d59b341341b42b934fe43aad060afa7c7e02cb2469392729d01247493289195c29e47434067a27f1f1814fcae27b3fa1c8d5623e919ec273239ea9c05d98e25399ec9d52c9)
(k 8 13 0x29e4f46494e6513663330c999c74598b33194a26c66cfeaa19ab329ecb268d358421d770a93dcfd929b2c2cb32c7c8e854d25018f89f20c5563e8ed2411a2eb363f0159857b3c54b341a4ba043919ecaa8459ea8d5ec95391d2022031f528c928f1d14f1faacccb0854a0cc91529edc6632765a240ef772dd9903ab267ea79989ecec8385ac1e93391822d3555969f338e821ad4af22218c4343a76c926a3793d36582b3077bc854ccb7954841c251210e7a54d3598943083558f6a9a4b2e462775516760cf40c1aad9d974d9012e355b9a9a2929eb2453c0623330752929167819d67556083da1c59e664999ca69734f622a764cfe3e5c48530432d0a60d0539192608418c1b8a6acba7a0f31032d9331c49675c5316097159c196a921e346f9ccf64e95)))
(br 50
(br 86
(k 8 14 0x32c57a6ab397f5cd3b9fc648c8cd34d064a81b50e8b20e671bd971f0da8c89f0995f936b627d0623ec14a90725caf23e93b049cdc4b0d9c66c8596245214e449c959fa62c904dadb3483a5acb49848d079ca62a92b625a9b4189765b345791965b04eb0b12d8f898a5490b2d524c52164860ab615ec14ad9c135422cea3ccee656c19d22958fcfc6594f52d5b8fc8632cf11617e993255e5e465c650a33c9eac2bf4893d139aaa7a591239c91f55643790b7408814588b2fcbab3ceb31548611d42cdc46491f24643c2e3321024e17313aaa59aa7054a5e6625d331472bf75998a0b36e69dcfe3229a6d29410aabb3d5208f67aa6d32d12215ecf549750cd679a6d210b35b4136b36321b436aaea9169b6ac25859e8564cfe3f01)
(br 74
(k 7 12 0x4ca2233d83192aa0c154e7355919554063e13e59b063202a4eac10af60b66ab1f0c18c906304eb23b6a34426f2324918091f9884055e5bb44c927e8599ec18cd349990759d499c9431b2c3883b66be2c753a3ce6462fcc12aaa3d5e3e1748fb0460c64306f7399386c983331634fcc199cc4b1a72064ddeaaa79fc8ca993f649b5426ab1f88cf41129121556689492939d29280a1420f0b20ea79ece5531d)
(br 102
(k 7 11 0x12153abc2a54f1f2464fe3e61c856264349090a9c4db05121966caac8e8eaaf0af30512b346867adc33c895ba9c0ce93449b2b348c645482671154a5d5e5b888aa42a4d399adc2269244552af53897294a194d14b7799abd970123a11aa99d40eab3ad997471122a596a4c763e2333315f1f80b446c9222322cf338fabe0204290e7e14f3f45927c3aac49cbe0f68b10d4e2233380abd92a1)
(k 8 12 0x34457a3e85c640c95fcfe3f0119215f1f8084066a4d23e8c919809b5422dc32d9247e024049aaf68d34679a213fb4aa4a496e5085059f7554c7e032d0a4a255e0ae93a25564ec5259f0154c744063e9084891f8485e63e93212cf36b4501a68a494750c7ca49522929150c8e7a31ad115232db30196a94202a95392350859d2f331a228632b19546723e689432d14a4055223f0150abd961119eaa42459ea10752463e1223567b45662a549088c7d5301149152cb8f854c7e02d10a93a8269b253c8d1f48888a9b1f80a857e15e4859659c65828d))))
(br 85
(br 143
(br 153
(k 7 10 0x4f43354ec9404474c95e5a23266227f9b2eea72de034d1a2224d12a8569a2cf3388ceccbba1c66a9e7e19280a849b23a66b455e464126cb33ab5837f2aa3463a54c96d041412ca94895fa145292268942cd808c12aa8512242c040d33542a9d5b75)
(k 8 12 0x2d259e9a24e930b7cfa4e83ade0c28f8b9fc8c57aee2ce11377438bf53dd73e476ae16d4dddd979fd4c49ed259e9a08d5699327ad853e7d274189517cbf29ee61fc19eea2eb479f834d2436a56ae5319260a0ea615b2d161bb9892c377c58ab94f915b6a73f91a2c20fb39d82fe028712b570ad9094d202879f857256af7720f3b26aab84da4c5f99b019fd1ee628f2d02ba45133f9186711296a1d6f112122898383360375212406b37fa3cfca3a3a2255b57a99cc254a9a8ea59e8aad6c89344a0844d4e62ad90851eb63050659e0e4e14f77101668875687362e8f7305395eee14e9114ead46c8c17e95ab866c04335377f3384aa8e934389ea460e05f499a46753d4e7f7b))
(k 8 13 0x2cb7b59e4e282337419fdfe8f191964ac741ac45c8c1a52ac94893f5a85ab2450b341223fa86477b15a245922b59a8ba39234648caa32713d91891324cd8ccfe66a70ad464a4c868629f1d2ea15f779f939a3c66662af634e44b4adabe0c4a95b710832b6ae4669a58468c26e229d0714f1cd0653c7356d5f128d29e5394f838cb4b68e2beaf530cb2469ea38ad346af1d91b3c2367a08da484cd7e912229ca8e358cea79ec8d2a2929eaa620c5253d5fa451b23508bf24ec119e952d432d825b5925a8c494d2bddd414a9742457e6096a8d12232d1a51d4123542cd8cb64147bbcfe328e853cfc08d4890abf06d42b245d6eea0b367f19091a7c766701))
(br 57
(br 86
(k 8 12 0x28e2ca306775b28295b3c6451cc994769d6e3215e698d383ad42833f8cb052a2349917e46d64839bd96157aaafc60a0c12799d553f60a5431aaa2ef33a0953abb2d131f19a26799485821274fb04cd127498c924ec14f8eeb6334c134d0612642b248c9b718889ceb052a47cb3a4e2cf995c68f4123e24e4f5765c2c9f89f97fa38067bfd7edaafb3c66664b4216a556d1e57d5e4620c9f926950959fa42891a69995b0b5bfa567f198fb3c4cc5fee62ef339dcfe3215e872eb670895f810f778cafd22102894659b3f2c24ccb63f01)
(k 8 13 0x11f1069b1014894d05748975b21b3011014588f9b24d40462914688d1d42e91ad92324b54d4fe3f014284a93daa84ac249e91a89a388980c7d4abf29220460c74c96584ca14678cd8fa95a219a49e16c95088cccc336333f0852e6cd9f85f99b7799c7e0206d68a145fb64a08bf3a8774fb052aaf067a768fa45a2245015086c9013657ea12124fc1ec4d8e91b554485d6cb052a48d271a62c24acf480d352227aaaa45013d867c248946c7d4a51cce824a948daaa244487b50b641ab3c8e91999844ccd6751e3f0166acc6c866b65590be26a4d3624d7e0ea4d522930ead912d41922cd5094749c4d8add1d1d49c7c2f9333b906cf6889b0b2bf0ff0b1394754749e664763e930d247c88ccda2cf0a6927ae9ed6d8c9395b5579eb652ab5))
(br 71
(k 8 14 0x1835f51e7319474182adab9196cc844768e243196c93f27f19476033b09520e46d2672054d252a56ce52d8e898a2453a5aab8b6b069656ca79fab6430b054cfd922b4cb15ac9a38ababc57a9cc1050992a3578a560b2c2bd162926b177a499663b1afe16284d130468907b1acc4fcc1ab8a72a65aad67c8c8eae20c12beae477273da988eb442957e51d67012b22026d4c853d5d524066a05fdb6aea9b8ab65a192336aa893445981baab0769866a4d19b682590ecf41854b24838af34efe506aacd53ab64209dab4a9305275348cb324651cb3b98cf15e932fab3a9f0c91860ab429d5ac9498a7598930c149967070c95792659a9c279317e17f47192a791a2c4055e0ad9d95e8e2cc912b60e1665f0c92ceee2b4c5dde8f3b19b15ba72b85b1aeeeaf53b4e7f1f)
(br 86
(k 8 14 0x15527e56c95b3c64938cb919190635f9972399a9c4ca3aa391d439592a230b245fe4e596429fc64ae22c6982ab21adb4e4e832542cd33cc843e649e49eaecb448912d442952cb2aa98889a68b5246c224c93b4e0ebf16ac953c7c51d674fe669085790f5391969594a9d6c98a322a693ad9a454ab24fe328d2a610f7f998a79fa5a578fb3c93883c9f3215371bc927ac848eaf272ae55d4f3f908a9c8cbcc86722af2315bcc983270c6d364f67346538cd30597710d39389153cfec232ca9c7c47f464a927adb4c5f85fa4e671928b548615aa9e6220e32e8f3959c5395b246a78fcfc56da62475f47d3f53c86320da63643990c8d5e42c927e47d3f90c66db0b0919982269f338e9530d3a9d3454ad32d1661b41b6da8564887668b2e4cb334ec2193692675910b6352319a697309b49d4c18d4ed3abcfe3f01)
(k 8 14 0x11d2d48d14a192668d952c7eda336aa214428a96694a1d06698c54cfc2fe7e96a963f6d08faa51a66d5482166cd042afcc2245326ca949b01088aa4c1468a4c842875511aa357b2c2685d306aab366a242bccb2fd1a4065a1d5011741b31980a342bd092032d1b923528773a47cd91b42fdb28d16e267015fa143d95ecd26899c64678859d68e64c8c584ea29aaf4b45357f3f8086d335931fb6a848891d23a4d19b5509966a245796625a8eb3a355aa4e3e266919b45aa344193f2d67842d34cd0998fcb416f4d8fa233380b448597742d47998d9091446ee85c65559186cc664e54d3f183312ba4fc7bbb89fc7e17191224e553988b7122bf13ec18c82ccaf9fc7e024da6833afc4e57ed900b3395fb6632b513e8cb051a3441863268ad44263e2cb2742c49ecf1f8cb063a95)))))))
(br 169
(br 78
(br 150
(k 8 10 0x59c045c54b9e8b331603330cf3068618331a3854c06764c6671d14e0cb43ebe9e585492de99cc6ae2eea726357a3c8c6086ca5d8a30e60d41cba5ec6163cba5c5a916a79f858d0ec530407b3fa2d8aa70a956b2eaf132625486d262a9c68538f2a48ad54cc41fd4da4b163a06cddd66cd16656b2c0ef775994e2645994ed9208a52cc26eeea7c9b16021ccb495a524ad39e7d4b16980a9375173ca8c2cc73e4c716136a718acca6287bbd5e8f1f)
(br 153
(k 7 13 0x2fb6913dabce455e62554abcc55a4fe7a1237751e9f232aa2f3972f2606733dab9314e69f1d276524b890fa94d95a9e89b4f416998e944ddc7525467a6709b64a0223a34e02b318db8a6e9a526ea77151c497952432ef397b48ad2eb71bfa1eee15b412031d18d475774d95556dfc9e93d6493580c46ce2ce67806e53c0e4c8edfd9f43a6c4c50f971928ecf6af1f)
(k 8 12 0x579822bca357060d5e7b3b166bb88b5bc5a4cf4bb391d0d9b3a8f4b12aa38c18ed5e7b1f18a31692132c59ac8c0c9abd448895749da626544b0cd429d1364891045c4d4ec96ccf64644c4dc042d4e77f0955797f44c62c050f5704aacd2256d5a057c8a4d5b64c1c4f531c597f073b5afe95406ef470c527ac94242b66acd48823d669133419d2280b149e845c4626c96c869364338f6c95aa9e3f3f1579d829cc10aeb0b2e7b578993d19e51e160c94db3e9228f0b0c1abc4e7a95296b093db994755d312af6185ab4b8ac22267fc289dacc9d8814996934ad6f2c58e8a72ac2e75789a2c579cc6288156889e0439af78b0a36350d845595e2268b5390c58483aaf49a8ab735292032946fa21757c2d854229ca1d858562c264739)))
(br 64
(br 153
(br 171
(k 7 11 0x5fc8ea03790872b2ad14b015fdb452a7e2db3f4d890b249cc8c568ad2bb04b6a94648325014de66ff3f5f8565928eabc4d89b21d8f2f25326b496d48c91e04566daa55f9a34923e49857b3454b245e4eec14d88fdb480a3ea55f8b6da48fb34b6cb5a225b712b2c6db432b8db6ae2871365fd8c538439d4c910e47caead49abf2f31)
(k 8 13 0x12d4fd8a9b1255792134d2d8f97f243259fab488a4a263212434d0854fa0311a7892db53110e4c464c955f3f53e5c8f847edb315264247e3a18a98a93211713391d25b01598b8c05360a6674385c537a90a51ec66bf53c7e9a29e9f0a12a57e47d6701889511b23c94ba9202576762039788de4568ce5ed661e4af1a9b6edd362957f438a51e54f1f0872fcad1926ce5eda664c92baa8b66ff3f92ddc9c98da8911a7911065ea36dc992d0f2cbd46ef258fd9c4c63a48e72096db7778f5fcb6cfcacada25b6d98e7c10f2f63151cb99701dde4b47))
(br 150
(br 143
(k 7 10 0x2a2a9131ab8b5b086d4c9252173154e34a4a62526c25a69a5a509526af1d0ceac2a6da418a79a6b66ee584c2d2c53db214b93b4d36ce14ec518a428da52afeaf0116d398569a2432da73cfa965c46cb174b08fa89314271b9f928538d1db4d1e156b43e7c5667f8b0a4e752519f991373143ddeaf47)
(k 8 13 0x2029712eadc8c062da6026ca5d1665ec713139929b24749cc96020bf29d8a32f6367d46465345397e29caf5105270ac59cb64658a76287b29458c8bc692639a5d7f01898b9ce54913992d2c42549a69492124ddcc60d86731324644d1dcf91db6862c06ef4385d5c2d36b4e66211e6094b7705fa2c73cfd6c4e71a29d6b3192853cc417d4fb78bf3446798b6dcfd0cbb8bf18b6dcfac7250bf438a7bbac75791d1cad892ce5b236511809479189cd6cad89ce1ecacf16592b649c862a5ca7b489cb15b214ec52feaf0189856c845870e4052e538a7abc4e173f))
(br 156
(k 8 13 0x2af132160cfc3a0e41e630b5696552456f0e52e0f5562c846794219ea15a96126d8a086b5314ba1ec45907bda9d57226406778d4690b085c86ca42f4a1266555cda4fd6b7d15789a778d568b3aaf012aed92af1303be16aea3c2c678675658a2d4c1acdb30766c94126790b329cf33b097306af1362858582a6d5cab84da4e970718a0a4cc6d647df447b038f4996b65d1e171d0afbda7e223134956157f0e494c5ade2decddc9641438bc3ac7618391358c98dbc335424fc53c4d8a0eeaf58d9f5112584925c68d7d8ec30bab8ad1492cafc42507bde2c6c850ad491c5d8e8f23)
(k 8 13 0x306af0b011621c76aeaf858abc95b32314eab833a976719664a9e3f3b2daab8cd15755616ad1b265b164615756c8ca5aee5de9e32e0f0b03ac1d9a15ecd648cd0d2af20eabb0452e0eabb4c33edad48b6dac8fbf892a9b77c6d455b1f988c929e496aec50c9bbc7e77212a240480d363e5fc85d85574441a55a2b58232455f1aad5a8c68abe358229d6aada88a3aaf8d15e49da59b1f9889f324595920a953ea6a21c5a9acab4858a7085b2c1e3e12e53e3456b358b5519a0b6d64e31f0a92d4faa756cc6425745ad442a2ad8fc845686d80aba15b570cf56ad6a3992aeae829d5ab50b9edeeeb68ad3377357a8866c7e42c9053b263e193574859f092022cac923f559085b4da66e344b8b53ea9a4059b9928f5db08a3ad4dc8c52d4fb5d04b64a034d192cda8b664b3f))))
(br 85
(br 143
(k 8 13 0x51c9dda4116a551c4ac767b572f6106a7bb8bbcc46495a5466b7b838306fead15198b26af212022168e20254b34b6afd0e31a41539010da8514ea3dd51614ad92ee872da42d1ce62eea7b784da7bbd2145391ead1a256c76af2d1265dd0e21c364a7bb99d360b36c94e670a7258a6870ce057bfa1eae21c6710b8ba3a4ef60d9c5b245388c6c92256a0253147bd8af2ff2e934582fd5b0751c4958248a2419e8ecf28f0139cfc24d5e69d831b26cd9f77338bf97fd9d6c17f016c86c91253bfddccb84c526d1bf997cdd5d0e19c64887568cd126c94dea45acf4439223fafd4f33)
(k 8 14 0x92cfc4fe4b470a8a54ada3a4a90b3c24b3f8086496556e7f2515b55e4b216ccec809970a764d5e6229f770c92fead98d5e422ff311a224f2e303399ed5c24d0e10c428d1c6a4d2f4f8e810f8f4eeff77049ad592a7262b18a71b2366da5388468d4acbb2eef472ce27e52b24ad5f91d58f2f5792ccc9f86496b3f51f1612d5a916bdd1d33bb8a7273071336592d25a44a7a1948f2a71fb92a24894f9522865e5448e3c4294265e9d1a58c48d3cd347025b97a895ec61cc9757d5d9e4cc972ee0716490d0ea71922fd224bd3c4ce924e4a699ac992d5c9e9592ef5792939bc866c952d05fdde4b5708321eeea720d1db323))
(br 57
(br 159
(k 8 11 0x3149311ecf42c49ab6496026785797e16971119990b578ad8f8af4791f5f885cb53b20267a17bb2178b12599dfd2f7717e19e9532485892a263ead57842d1f23ecf56abc2039b8fafd0e2ff332c29ec2d2f572fe4b6462b5572d42da931d56a6705a8aed3ac8c184e2c4896a11ab32b90f778fd1c3675b498bf51c4ee6a9392816d4dab6ca938585fe2c488891d5675531ebf827ac152d671747093ac8954c92544ab63f07)
(br 153
(k 8 12 0x24aaf222bf05d6db25d185692580acc88a7eb6773324c9754c44ce66f62251d5791d18b014d844ab440766bf43c7c13d339eeeeb688ede51104c8ff9f59d6c579b34db6f7711d11d57b3f262cc568898ea6eee6712d5f86cccecf57a1e3f67065dfe622937f918b1cc425a6552ddc3255a5fdb64b4719619ea54b892a624d1395664a98a955e04aabcf252a5cb49715e662774d85aa6c9ca3e8eabc9ca3f812029ca3ea59e8a895996ab40ed2e14a7725d36b509956992af688b1a242850e7b139928a12be93231262b4aec107b48cc18fe04579595256ad114990864cd44c6735f929018fa957f57)
(br 144
(k 6 9 0x5dc2a2ad98d5c9a8cf98c1cadaae6ccec15e8717e60860ddd6707aa889234990cf5ed5e5fa1c5fea25fc4ce4e6a5fd775be8307125a08c198931b8d5d5b1f)
(k 8 11 0x19f5748d1f11f16351eaf3d92b042af1d8fabc5bd6751e3eb319fad8ad989590a5abe2cbea8363838b52b43cb1424d3620e9356c2e3a0f31d20240526adc967612ec514d85ab42b428a9617254c62616607546a845beaea3a557ed928e2df5751d7ec50d9a38d9838adabb3e473914a1fd26b7856b3d6f1739ca930b918569012957f6f0a55a8c50fd774b84f52e60a941652ead65c2e261675284d95ac147c945696d5997f23a390123a2fc6cace039f15a418ad20f3e870ce4042ce034923a5a48341cf852d34d923ab520256a1f27671695b42655b99b585fa1c2655a34c34ccb6d5291eeb470ad8e89b14abf2624cab60217ea515c659232957e87a3d5e3f2d))))
(br 144
(k 7 9 0x55c43a9f230c91933b92b6450e4a112a9688a93051a56c92b054a2b692afc5388583925abb2483925abb055b0b0891124fcea41ddc5dd6707aa98d1b415f4d68a14199072254ecd6486797f41d276d08767a0c22ca64395152d3f83860dfc9fa6371abc946497f1a75b66a9d5b1f)
(br 150
(k 7 11 0x15b19f8715a2a6023059f77182698c1a58c1859252db2367d1c2176309b5d56b8fa479fa39fc23f476885faa60228e53c8c0cf54c067f131015ae8e53c7d5b691820dac152852acd9ad90ea36412e8d5491352c057e27238c95820da0d26d80afc4b854c7d9ecd0574989b67b055b57)
(k 8 13 0x51c57d5d3b10e53a8e192af2869d936c1abc94324c185a6b231690d32cd4f779d8a3d2c8e84ae3593579ec7c898608daa4891304859b67a9511367836d5e16ad8e83053156f3f4716319b4b6cc1c438cf1964bb0480cec3261642d8313c28ad44e62093c5d1d3b83d5e4a2c6bf2c6750ad6499a2aec945a9c5094e48aaecf91ce42ef6955e2613d64a0267d5c296c2326a2b18335276556e7627a5299b3914ec989b664a324abc2ccf91866993071266988b34eef4713d848ada886997fbbd1d0712aa7c6a4415aa93342b5162b4b777539553242d94ead8396d2c377a3da414750afca641d4759b6480992175a8aa41b5a6cd5686cafc89b252a0da56b246cafee23254726c8381b526af44caead60d5e3f3f)))))))
(br 85
(br 183
(br 143
(k 6 9 0x17b5ceaf3d4ecb9841d54a7ab6823267721132b889d247578ea032d20e5393b20f8fb997791cfca49a73385f11dba8c99fced4e4056512d33603410afb8c756f33)
(k 8 14 0x2e6a1b3e32286938ece4a4c8411b0127e5a0a091acd808468b366d9db3398c8a190c8b4f454c063a90cec17f3f80864d5e623073b171baddcb70a0ced774b866ced4f3f2c60dac1bf9819cd1e32232bba9d4f262688974b55b57908654b53b2da48adc5a6ce2eb672335dd284b5a35d272b4d9cdb471212b9a222438b057e53d5e3b330cf19eada794e263714e6ae0df39838122978cb644f67e3246497ee20e28b4cd7b25b43a3a9c25a99d1d4e2c33d27b196c95eee2b453a0f8f1576c95cab95741e9a41ca7d5ee2cf15a41f1e2aed92b84f6e29102425765a5e9e39ab53967e24122bf32d4e14e830c12fe32916cddd1a4b499ab49da9c5789cab4d196b3e3b23))
(br 176
(br 147
(k 7 10 0x50b2420ea164d6c634da4268257535abb2c1fc864587f22ef20b33fb2c49992912d67aa705399ed613a3fdad3b39989556f614e670fe433137b3864593d506f68323a9a916506f693c1c7c5285754ecb4e810741529943254a899285f9b453ad460a3417d4e24566cd8c82c74165a0c46a7c4fb242ca58e82cb419656493e41057658bf4893e5949f64e4d42d9)
(k 8 11 0x157474ab8a1b643349da4c768f2311d5eed2abc7c49422d4f19a39572026cac719476762ae14e4ed268f1d91ce480aae2dcd91b3579195b0a4c8e3b578fcb4988a3b6466c063219aad963a3b64519b30192892a9e0e048b64284d964a9e7a0a733b644f5b2479a68f770cf29e7aa3a36462ab7b4ed0729cbd8abe6c5785f98e768b498b54045a844da55a1b6024116780c44e77315a648d928e8717e2764364a9c648ad1b2c92091e57bb89116aad46c8e3f3f))
(br 190
(br 142
(k 7 10 0x272849177923c5a851e473918242597274ecf40b373127439c94f139a4d5c9c94996d1e46cf15301183938b5d265b1f0e22c8c14484a90a59182891093140492a633946424e936095767b241a2e6aed3c5564357c993927371095349135d486f2274a7c0492a03810d249d2625d365f98c49d57c992191865d1e63550a8e25752eb455333)
(br 79
(k 6 11 0x2724fc9fdde4b4712e8c8a7afe43ddc88d9ca79f8c115325a3ccc92a7e90c1c6c94e112d9194a76598327)
(br 52
(k 8 14 0x99ac69ca024e5012b8a8ac6ad2673914e83b250110125ac63f16356a728095f1e41c32923272675737cec36533b18aec9d579cc8c4eac641d924ce0223eb1ab44e9b253b25019d86cd8e4647c80a3ecf36480a7448e5a48e7e8f23e919259995d93de68f7713a4a88fdb4ae92a47a9e8e0c1335b32747d060cf9cc94a8c7d1927ea8a73215693f48492a433b0a4a633f9295790ccc2133d4e9b253c9c5eee62af9b27ea8dfe671f64a0365)
(k 8 12 0x93a4b5d24e41d27cde4c4ce3e12a909955793e9c29f5799c441c68e47d06808d12666793b44c855a2d24e16b4724f33539270e3471828327e4fe4ec96ca0260c9fdcc64cce3e2119247e5a9094715b1f9f890a244ce3f011163650a49c3eccd124ce6ac92125a49ee0592232916c880b24d9529211926c9c4848916ccec8493a6cc8c420dd692347cb4aa251d1f15a64a166a46525aeccc51e3229cd99ac9c22444a155b21bc92548d1f23f2d143abc8451db291a3f3f47857983332673f266838c99fc9413356a159e6cc84999b323133539191933d6cc9f2777))))
(k 8 11 0x4951927b3f1472cd4e4b43363228e4b3f809192ae56d479fc949c993216ccec25a4bb64cfa78a4a4aa733cc4aef3d9f92d24b3f0cb9ca5b1da3c8c4986915d42608849b464cda51d05576585acf54e02770a8917e9584cf45056566864d3512282a52c619d92959ec9424d92122cd5986319b8528e6724d9653464a548d5fc65b32724ed5860cb527458a0a432724e8b4989fd1c1b557968808af412ae8d9f846ab4c990a2ca395796a42082ad4044656b479f9cee628f2d312564bfa1c4ecc6a7bbcfe471f))))
(br 78
(br 176
(br 147
(br 98
(k 8 12 0x2b4aece4649394fcd432565518650d93787f32e640a39ac1e76914f8ecae8d99ea5a40a6a4d441d4659a4efe42c9ca6a910d9368aea4e729a93560e5a9fad9c4968124daa56c8a136456e86af9dd4647c213938fa4c9eb46506aa5053ed959a0cad877528349ed460bd4d4b49da5a4f5b27d91884c7c348ca1a4ced90ee4fe3e6c9f48eb272d5988e971bbc8c349444b4d941a9686a711f59939408c3982a52b48faccda167414e42129f2b6829c9b442e7281bd87f364296722cc9f6c8c459941b58f268c9f529b6e227a0d09352821c8d4e599049daee8ede6ba1662b4c991947775066acb)
(k 7 11 0x26ac92cc364cacb19229cc1658fa8925a6987f51e3e15ecd0fac9538c11e420f0a891f5973106f1b2afa456620c98abd9629d92a101929360da53908e9b6737106d648c927ea3359e94151d1d081c2a24a089adfcd29906947526c98f8990a2659833906d49b2616ad))
(k 8 13 0x1158b3b29228f499ec7c4769228f49a1c8c9e8889276914ec989859c4c575719ea9c0a134b3c53b15224f57164d26460ad47b3c6495aaf2920a562c06e6698ad21e269b089b3c34ae260ddc1ceef473394983accad89aa7a69103092929ab3522192c544c194ceb36c9472b43d88156b256aa78fcfcab85c616ad1025767624c2ce76a72d6cb20b163a18a21cb1b14f79b18a276c5aba8f1d1575098a19747113c0ac75756c2e47390cf306869d8c160d0b5dc80abb3b89898ce45258b1d2b6462031d0c5ab95a5463b23272569b280c4e9e06cb356662c0456c8c25eae19a67da45060267b656615acf5a89cab583139f899059e4e931d06dcc8b355e9227e7918a69b48cb166c56cc063f2d))
(br 183
(br 150
(k 7 11 0x22a9c5082d7229956e4cad9398990447e9e4748ee4d8b490a73295a1dc19e75ab90b9c9690fa29e87332275754ab6e21dd4fa4cc4a4829e26c5c28c50a4acd9a5dd8b1f3b91f32c4ba3e5bb169e2a49c9524cc4c4cc7d5b012e22035d9d8974fd57899892237791a3f3d)
(k 8 12 0xb33058b3b060d5d670b360c74b3b267b1f2a218b57aac8c2237729e2629cbba233d9186f41c41c9da27a72b8892b4324cf3dbba9e3f3f157899492e2a4a7a952e29eab438a9209549e148244d3bbcb163a14262e1439c1cad4f41df0a22657a9e7a838c2a7b71d190c18b85ab95d839bcaa8abb170b0991ce414f71cb8a79f93d2aa9ece42eecb44466e9f57b8cc6460adab9674f977599dc6096656a7a1019edde9e32eae9710a29b3dbb977ab93d09fda6ef31afa9e264ec9dd3c0c6b7404ee12ec112e5e4ef71568cf085aad7457dc54f578e8af0de670ad578a6ddd667731e4ec89a7657d3931524adab53dbba9c07b1bd52d3b498214ea92034966ade3f33))
(br 142
(k 7 11 0x2f33d57464ca9aa8aeb2722214c55c6f25742b552b32ba9eda60251c5555375175a7dc6633320298847cd389a487d202ad54cb42a67a62c24196a91c57928f3107f5489b0fea964d252a33cc1b046594fb89c46594fb8de4a3cc55a0714acf485a47491925ad1334de58b39)
(br 147
(k 7 10 0x424a19ad453921253c89a7d659cde42b6a242c3299260b6438af2c5216ad9cd546495257eaa17956a9b779a90bb89570c1b4e14306aea919d536ef35848a11bcbc94242ee2d69b450aa48588590f1a285131b3a337a56733d21664899d0ca70af286173fb2856c2c2a617719683496e5aab4cd15e5444c95b6953b263e29f1f42c50e641b50664a6a7b15164a9d9731)
(br 143
(k 7 12 0xa7c0693772760b3c469298b26ca0a4c459e98b24a4a6b01bb9a455522149abe6c5369229aadd266b77648b753456ea252551bbcd6027b2aa644c8aeea744e7a2a2c90649edb35588888a44a69134ccbfd4622c9a49471696799aad2a22fea744c53b4ed2c998cfc1233fa48a4d1c28552c99ec245c662293572ae6959462c2e8e1a4ad899aaf49bb8c9b149918ad9a69ec14b4962c2e032d)
(k 8 14 0x9ecfc5df5eaf85a54ec99fcccbb880d3d3e4c43169f0199cb459415a9769ddc15a6964a9e7e4ec9e84d52ead132b780d3c4f4ea1779eaccc54f8994e55b3f9689f151bfddd67286595753a949c9862b2622a7202069cd53eb2e9d6e4d50b596ce4f54907b15d6f01bbd3c1b27b8093e9e89f151536ef014f6222dc88a7f7798d7ca49554f6ca5355f85d5e6713056ccd1251d334b5b228f49122c5849630df390adb19315268f77348952126525a8327e4f54999a444ccde84907cdce4f628f314fc5268f2d4249ea62554a3abfa3218a4d5cde84ce61723))))))
(br 71
(br 183
(k 8 13 0x13b47c85a772310755e3a2b7078c8cb51c5691a8eb3c55d5b0b9184699b1947692072a927a50c8c334a1468c11bd094ac66bb391014b91d15f01ab89ec8e8e0b3a7c4c54832a9d5780c7e9244d2351c404a5182adabc7ee32d276918b4c4c0ad80da4d989cb4217479cc643059f234b8166d99cc64699671f83889b3c5188cacdb2cd0a39886ce34cd8f8910d2a391b254f3f13b8c8ad0c14b55a2b51a14f56d5e3b236785195f432869fa5c324c156d5c55ccf5697f07858830ea296c9cc53b648839836d2bca756a4caa90756ace3f21)
(k 8 13 0x51d7528ecd59852d1d7514a855fd2448eae2772548e8f5d123ae8858cf2864b5d36892a94a10ca8cb051a20e23b3b14f23a3acd9a33c55d830b4d55b392266ca022b57729e3e14b71202cd14252afc52b044e6e2adabcb4b886d4289323301093648d380c7d9a1a6a50d9328a3469230ca3cc7d22cd59842cd950a1442896a4cda48a957e0d992a9424d4abf28e46acd820b49a49980a16bf33c8524a51e3e51e8223f012026db494619f231413686dc3ab71fabb348fa4ab484995c89c2c4bb3eaec11019c866a9cab8a757c2e4630422469c0682cd8fa455b3f))
(br 159
(br 133
(k 6 9 0x1231815955a334bf14ec50a757ab64739182594b4c7d9b310a16ca6214f238f862942aea34ad9cc64284c59ca021b428d9a4cd6493946abce55b2d)
(k 8 13 0x202cd4b48f91f918c52091fc9e9c29d1f446e23352dac88fe9e9a570b54b8b553864a9e3ecf29b5f10196a4a19ea754547918cd2b429e9b9318d534af118f8d923291272ad06ce9d4e14ed9b3c075a8d24e51e4a0a7a3c955a31492ad4adbe814736b667725b69592b680cee5a49c41e4a3664f5f053c952762cef5a49492d1c98a5aadaa280c4f369f25a48db249c3364ac930e4958355a88b1c95270bfd75b25747553c8e8e4960212db8a32a70b3338d93254e7b0ce48d0e0fb6d2b52d539a45285a6e7471ed6634d2357884a44d9064dee4669ad54e578fddc272b58984e56a6c8ad80c4e5a1b3b32fe10755d26d9c998d666e73b1920d2adad59f1392892b146289f13e64e4c53c4e4ad993892b3492c252d5ec56da689d5c24a9364ad63f65))
(br 150
(k 7 10 0x2cb130b1dc6724e429d8b1da4c8c8ea021b2c15a6cf3b19b2b51d918ad272d915ac6c06274f2ca1659cdc6b613f6316592ce5b218db8971b1913b3d3492971add2cadaae316bb3985c9cb89651b34d8085ad263b1f)
(k 8 12 0x28ebbb6457632a4c2c648aeaca4fc95b22d347059c7697678fcec2bb518e86658db2d35b230492b64a5b0669c7c2b7776cd76763334d42447e13251b22c6c1b64a792a1613ec516aa78ed768e12685ab48fad45ee16cd98c9c4f848d4ac58596533cbdaaf0b2fab8a4418b2744ecab5568ab98b230b3cee4a93d942bb47928c52aead918c51822bef6ad93c2d9a28f8d28f5d1852c75b41e8e40677250a16c82cf1b656298d183710c1a3d76172718abc84d3675a18acd2ae49ebeb8e3462d761723468bc926b50abb04609b55b0b05b4885993e5b608b5b04539e6ba122b3182ad669812d36b07724d4e795ab163b39))))))))))
(br 134
(br 132
(br 148
(br 94
(br 98
(k 7 10 0x50a9e87072832321e296ce5a60e4768e0d6b741f665316615d1d51895d951d13841a46b720ea71ee1c504a7caca0d1e46274216d26ca9c53f0aa1a8e0e245666910f256b3c28c8a0c9392ecb11d2fa9ed32f165939222743653aa720ea36486ca9ca09a397a8e8e0774b94183a8e1f5b)
(k 8 12 0x2bd0a14da455994898a3c3e4abf28ec6947baacc28f75878528d392c3c92073a3a9522a109221e65658c9197694b5a20cacb21e64b448790f68a170a32c15683c18c9ada8c52d970fb28971a36529b539aa74559072cb274acb0a6a92d1d66d90cfb1b698395b1963dd964e49e3aa3855afc14b5b494ae14d5b3da861e93077939658389aacb27287076c87b0f72713d938364ae9da1c1c52cbd92107a1c9cb48c95a69b2f8e84194b6948c0b344abed32f050d0b654d6d2165a1a8269b1c1e564bd350a511285ce82fe7d27b496c58e0ea30959a6a697b668ea7))
(br 98
(k 8 13 0x8098595d4d1320ea32024bd6164deca1b121b49d1c41ad5d24d85936926a0aa226add74db9d1c485a0c3c24e49eb79b40453e830f528a19ac3592e50f12492d2159368aa7f529c4ada0f255084b99e1474383a9ca092f44d9e4bc419472b0c195a0343b4add0b650a59793d48c44f2f2f5384b94f2fb38aed2c295853b86bb0d0d3d93864d052783b2c2bab4a7e4e2a62cd5b518b294b431474fb4cbe024bd23246a325f69a3897d042ce5bd06d74f0b1db6d2346b74787cb44ac9f538a705159a7d2213e0e22ecf5353da9c9583cea492586a2b34e89141d2313e4f54b3da9d42d9)
(br 82
(k 8 13 0x29e56d32d28781fd01b4cad0f67adc41cdac928240469a9e5ebf16952d4f9589f939012025717e64a9e5e40429ebac917e33d6e2fece0b690cbd4f2bc0abc9194187941838ad95b24d829f938a743c5bd674b82dda54f0197b2c5b85bd3ca0d1e1e12789071599829f93820397c6c4c4fc9d0fb08c128f2318327a18b7d7467d845a68e13b6980e5410b69586038597cb450c5f8531fd6f4f89985287691695ba034f24307958a0cac284bfa0d3c2856f4b87832a745998214e75aaa1e575925701c713559e9ec5b869996491559e9c56624d829f938576f6a72bb8d067a0d255b8c3b136953cac59e8213acb0b744a869b0f2960da710bf4b96e85b487132228cf28596c065f65)
(k 7 11 0x93a0ea1146af2dc43d96c129a41d964ad5e256d9124a15984f892b3608d10b3659c46496e59d84ea41caf2dc65b050b65127688b324eaf216ca2cc59b065a49cb306593aacc9156c16585594ec911364d66c10a1a7a65b09434f4e2cb6cd5415ed12cb9d388af2dd0a1b29f54e9b35))))
(br 151
(br 128
(br 89
(k 7 11 0xc9dbd332b494629532dd47958add054d18a52d26276932e928bf24ad9a382bd9b2b53d2c46ad25a43993753050ad33d3896f4ce4e5608e5fe8cbb9369a9464a14229722b4cf5490a214a7fc4d0627570584f2d90e64da8d8a284a38a3a8cd23bb151a4d4d68999a99346b153a2df7716ea3d04a70a2173b0e5ede0e33dc4d5d4b2d)
(k 8 13 0x53457d6caba9e538346aeaf316b7930772aca7adcfe53d4da38afad85dcee970eea30ee9b2ac0eec95084be6d96af03bd344aa5d4212f4706a51f0e5706a25f0e7f52afce7730f226c538bea789d4da0c32f161dd36735285294ecb558a551c50b3c29e5aa68cd316d225b4f0929b67a0d6f530b744868abcb72ee5a4a15bb152e5145ce8b2516f18aa7a28a3ad80ee4357b2c68adcc5b4cb54b430cb4b867a6d4e07b62a5c25ede29b6f29a50d5cfea514a2d349536de14a4baba9d7e32f410d25950b4919e5258aa10c545808521e2f57691a34d3f8891533fa954f572d210ac567831643d59167f52cb56f13))
(br 108
(k 8 12 0x1a31fca728a6b26a2d28ccd58b5b08cdd692a6a8b6f166659822cd8a9f15e5a5710bd60e3432cbf57ddcee2bc2f0fa5fedc3d98215f6f9199e57ab9231fc6598b5b9391333c28a33a1945bc961466b72353b24a299e18295b48af338919fccf0b339a9e33c67967975795eae514cf0be2f55eb328a516df2353caca697a286262aea70f0675f9432c2bba4f2353893dec49d8bb0c8c2fdcd662979559431565b4cb4a9ad33517959969a192591d34c3a46ad8b353523c589f17e1d4be971432da9eee2ccadc8c53d0e4fc33c8971c42fcbda6a54535235fc9448cb64da9c598b6e2493937a34a8a39285e92f4348d4e6317e25a75598bf2dab32b89699ab3338bbaf32726d4e4d18a4d923538df2e2cd431562fc5f5999ca98b35ccb4d0e322ef6d52428cbe62ce75b96a5ed747)
(br 103
(k 8 13 0x1139695f93156578c12bcee55d2153b2432d8255c3c958b72244ae46b9a754a19323628658af648b787a969a0b787a948e92d878f6c5a48c1166b38af2ccee53a74648b78782bd4f5795a942dd3a2da0feaea4a6ea65b52b9185fb9b168b6f1530c0b169265dce3a14eaf15f5795cf414f93ad869e5ca2d9ca7a983bd5c69a26a764846b4c178cf7310a515575a53a15f6f1f51b538e869a6c29da6af05155eb3cb85a55f97a9869e5d6e1a745b3e4c0a2d7726afc893d29ed35795832ece9719ca0cb44db04ab0348a7534d8a4dad5389ade1f652b6bd846e856910fd0ad2a1524a794f2d55ea60b74929f2d918c12ac91adc19ef639acee747)
(br 98
(br 163
(k 7 11 0x85165236db2d0bdbd855ce6b3b98a12457ba1ddccf97ba7817f3f6f5ec5299f4ba8e86254599162cce7772f74fb9da42954e0ec25b4b2fe2d275cc29e4f435185c4993a87526cb4398a3244be92af5675b05396f574292506e3c8bf52a5453b254253ca79d65a32475145b0a4a4d0475181d4bea34b816a0d6f9f2d2a4945b0c757b23)
(k 8 11 0xb9abb8d4ac306e62e7493b97a6154365c742dea6a187f5bd661cc0eea5b7a0c8e84910ede53acf265849927a4b6c214f2b4ca949688521f2d418a565b070a28621e9735e5c4768a899676f12e59a9eee36a95286cb19287c4c1974344f2e6b2e644f5610a9532c87c4f2e7f089cf6ae2931d43d2e4aca1e45495bdbcae9434af124752b5992ea7b4d94524ee2c2a35e88cd65436592d193969dc93b2d3e0eea51969f14fab85ea964ea30ee8c8a31e5133d84f71265083c69dd4aa764852a7c5254152a8e1f5b))
(k 7 10 0x3055d44d8d093b2cfe2546092e59b2f2e51459a56df1d1063052b2b0b3348b7508b35ed1c8994a44caea971a2cd4354e3a624c4d745755eb30af27457d754b69958a529296c8c96942b305b528a591afc52b248c8a319fb492b519e467ed254e8aa52f80c7692d2a52dd0c52aeb2393af68ea7)))))
(br 145
(br 108
(k 8 12 0x12b15731829d3a4ab272f4509511475a281d52b5d4b496f64f218b2d49429d8a4ad172f47163a2a4e29b2741e9e28a93a6b5b05fd566a95d46ae1573189daad17127b28a5455b9a945b1945648b0c94969e4598b1d154f97a3814f5731aab4514e9286b29ea244c55d6755adcd4f64d44d6c6336ab5115528ac9a1dbc92b2a2cc51592a7cb85fa9c4a89555aceab472bddc648c92ea0c9bbe5dada2af54e28e95a54255562452b3254f55192968a3a54a3a9e57455f84d44ca315fa2a86a394528b4726858e8b2ba8a9d8a8d1255568a9a853a6b630b3839632beaf2ba88af30e872f6a753d07ad85994e55e5b450cb578af53d0ede2cca2a4a370b3161caa9e4a790cd59d568f53)
(br 103
(k 7 10 0x26a95d7ca4d3c3b9560ef635995957d5c55c12da09feaf634193503fa860e33ea1abd05935b04aeaf2da2858d970723a0eeaf64d5e836f18aa49734ac55e8a2dc2d906a562d054216f0eb9fa9d3c95c94cf8a730d5e5b47)
(k 8 15 0xa529296adc3c833a146352afcc928a175b4925ab92da2ddca2d04d20ea31a82a317792d5c248b696825d8c87abd151a287754944a90a5e561abd163abd286a485fd253214f57053a16aeb0a46c62934f05fdce6aa1a83578e8bd0aca868a5ce6b579592725a28268d14a3571779aa822ef352ae52d06c69114a2f54620ecb09a4d445d070b5753b26b614628c833ca9c43a4eb705296ca35b9455057e654a991b590a5236b267e574509a3c94552d06aea10aed0e3a2454b490a7a1a8a084a48a2c949a3440e79792d657da8e6d1a2af25516a61a45b442cea141ad868216e5198c55ea2790795383ca9f06c8d8428ea2ab997a2c963abd16d5194e25853d4b2b3450613453cad4f3acb68ec5)))
(br 154
(br 147
(k 7 10 0xa69ac529575356747177a6907359632ce8ea72ca56e0e41cd6125ada7cb1ddc5dc5e4b5655dc92b3a3b14658cb4f8bd2aa32a9e5567b5b3d892899b584cdaf5ac509d266aa254266d6c54fd94ad892d8d551970a264aa92a5ed367a5fddd66d9)
(k 8 13 0x3144650a9ec74b9ad2594b9acac5a582cb5162d2c42977a99536797162d5e4a17324b5762a4c2aea762a144958a306a18bf9f0a1a14437753af63b470bbd960e292854943f97749d952e14abf808bd6c90714a83d9449a9ad94069e33c62c1c4fd3413ec5b58a4dad4a17362dd4a5b499f2d05bdaeee8388567c7414abfbb85fdde9a14ac583c968f0f15143ea65d467ab62fcb780d3e5b131571543fdce0251ed20fe0dcaf53d5c4cd1d662f45944dd5e8ea70bf29c55e8ea34396555d36c58387b085496a6ab1b25ba6441957265669d16e598b1a5b412af65ce8b2d5e4aa50a3a0d5796835a8e83508a742b159f2b))
(br 142
(k 8 13 0x14f5749828a49276eea75ecf4316ae29d7a29206353b16ae9318a5dc12517632c6458ce514939709dbbac68f53af67b4729e67862d1e4b0f0c1b285d563b4af428d7ab30915a56610582c5a380c6aa9c52acd08b2d9193a92abd0a732cca2cca70c12a943c4b2eaa189b4d9460d552a9d2862c2b33068ec59ec9c608cf30453c1d8a50c80cf4608a30a3a8e0ea762a16ae16701145abb3d5e2cc952c23162af9f43c1e8ea70a728ea38388329d2559b157b2b)
(k 7 11 0x64b14a1852acc4b96ec5a78c5abc4c0a3add2c44eaead8aba4ecb4f62c3cb38bf2de02326c510a2fd4a2648562c06ae09fad85ad4abf2c25854ac580d3c2c6c526cbfb5d1e1f2d0a5b499e19e34edf4f0a5808d367c3c64d89a7a1f975b93d28b0120225ab9c054b6918ac12be87b3ece3574f2ff4b14e96e7e8e14ec50bf53852acd9e10ea31477f62a845173e29e7a254142875190aa762af60f2b))))))
(br 144
(br 98
(br 142
(k 8 11 0x11a44a5ccd153838b7a6a4427ca4da5125c8655a652852ca55c55f3a85a0885a68a189b29cbfb2a1414e85a6af70e79149a58a6ca4b7d069e53c85d5e861139e94913757a0d3c44a0f4b16fa4cbf564a412f73b28a4d4e532f064a3489308abdccad48cf45251a48ccf64d0f0e8b25221466889a247ba5b4828c9b5ca142e513aba268217a892e51a14e93055a6af42d2d8957a08f73a2af43c3a14f35105268289428850790ce8d42ae5362349b0f244c15682cd44a4d6654442a82b708d65ae53e23455d6550527694a55ac1)
(br 135
(k 8 12 0x25a14f60d2d26132b727c96a8ca7a4f066652d4de27651964994fc69ab4595344c56a4d82106cbaee25eaf4f96d6c4f92655d07518974b557a992d55c2bd3c2b52eabcde27512eea2987a68b9cb43992d4ddbc4b45fc594d93d6d4602578d3bdbd36832ae9b9cea72f0a55b8514b53e53d2713749d3f834996d29b2f1413c94953e5b9325a4dd4b2b92d4f89ba0f4fa0e0d462922de834f19ec398337899071264f937371365b496d3d061168589adea729)
(br 149
(k 8 12 0x41c5bd3448af44a60ea6b642cca7c0c448585073a53633654284de4759093aae49c9a4b4d6c89b08941eca852ca52c85a6af40e6a320e9bae829c93934969ad9c39e426db2226cab487925229cf3530865bcbfd2a36462240d9b6e947a48d0742a36221e483ae44ce6e8929ecb9239baf6835109b1322da674d93f654284dd5a235729b11a9f6c80ce9b5ca356916f4f88b04678a9a6d824cd59099b3d370b087a2c8eae2db230b75c8c19bc469f2d)
(br 100
(k 7 11 0x2643a93244a8c5194e9114ec39115d52267286a694385a5217a5f4968224b0b2533714e5a5232df4d51cbf0e172a308d2ca9eea79246a7877bb852c4c9eae21ef1a2869ec4cb2bbc8c1e59e48e16287879485970ea5c68a5b8cbd4e3574109b3b8a553c2c68d77a1c8c1deb2136a4dd6de29cb7a96e217e77cdcbeae17752ab70b0a1e6eb666e9b290a75e8a2d6d4365c8e4e8b)
(br 86
(k 8 14 0x6125a29c6c95e27530459820c522cb2f43984f5166189b67461b296986ee8d1432444ba2c28a496cb051a4ccc3aeb3d8c84ba64adb665b0b13246499969450e78b2872765822d22895e88914331a2c0c7873263acb48b4b8491c5828d6ccbc5e5253021b54bb2a4c45922bd448cd227991265159751038b36af2d4cd0450c89d3d07a98654b414f77a1a9e83c6616227772274f09945aa307a094328a2add448cc652a2c32cd94bb04a793250d4f8c83adac8b6ccb65f8d0add0d163658253d5729a339833385951137b2da6522af1322655e47ab0852c8cb4c8086ca852f5135113e2aeb2a252665b06837f)
(k 7 10 0x28c5916e5994f7714e9b10719d448554cd5e829314b5994b12ea5a354e2642c9e54acb2ea0ab19a6af4a68bca651a25e9ba26d3110d94b572538b2a249bb2d2da089932c4b8a746b665e11a23573330da46e0497a6f6b2664ce9e4ce6f1388829ec193ccc5954932883b2ed32920ed589332ea25941551252a4ccb60d041834f9988999ca7a26c19bc46fe9f))))))
(br 82
(br 133
(k 8 12 0x32cc12e411325be9293291a15e69d6c94b0682282ac92d24acb2928296a643060e96ae71aad1271453aee4b24d8bd2bc60927a2a4eee4a43055b3d0932bd5acd2b2a49549295a4f5835dd48a1a93b92b660ddc4c74294d2efe2fc17d253aabc61d7eae8af5692562c2bcb32397a9c4f492525314ca4a29c9356c9c61cf224da609ba5a4d8307c6b2429caeb255e053d64ea990933ab2414e5b57a255a2b42bd7f7714d5f889569645f97a3255f4b4883aa644a4ab4d096d2d433ac94f21725ecbc468f2af1725785ea0cf2b992e17a890eab925244abd5b9924e4a68664d730a74397e1c17e754b93348d4eabcb50b5509390f1a24eab95f53abcb21dd360a75e8f3874b42fcf2af0b93fb050b2b)
(br 148
(k 8 12 0x2b71abd29a13393dff1aaf05ba0eca1e4af5f8ad5ea146582b52d36ee4b20cb3ce2457ab465886c1c6825f87c6cb53615e9f21e344b90f38d566ab6d15e25aad2a8c114f2badc60c1f1b4105bd3d8257cad0acf21e5542fb5529f0f60dac559837f9b8c49ec2ceb660a7e4e29ec126f5d21e459a78183a4c15b8d29a56d2caa96856d2d226242ca96aed34f250456dfc2f70e57cac57a920bf0aa244b9e6ca2bd4922765c396b2db2f96d550aa7)
(br 103
(k 8 12 0x4f42b55e5909a850ad578ababd2d2f29eee4b250c61d5e96d3d07c69574ad5542d4c134da9e8306ae969dc6096634cc156a4c2b6adab859a7c44acaad9babeee25a609dc69982934d9992bc569993049f2b6aa95de426e95a0f068988999d950a4b4af057ab497a7a1f9716599a1f7715da499707c6d041cd5e197c096d969671a0ad27d66afbb90f0d1458e75542822d4f232cc3255ed5b2c578af449554aef3570c14dd24308cb9dca1a6c30ab71b2db78b714f569935715a2bd93779984ad3264abc4b8a9abd4e0ad3b95eb716e34269333b97b34d3357ddc5c8793ba6c5565a99a16cb2f)
(k 7 11 0x41d3726f772af130c9334864b464a9aaf2cc8c668ee0d12b6ef7f9b842d54ad0bf936eec9ab92d2bc5797750e6e2e2ad2a6c9abd04495232b71a1275df2f5b50c5f9376db884de5c224ad32e6757e04b88add2ef327aacbd4f33))))
(br 86
(br 133
(br 146
(k 7 10 0x1434cc3297a30343c3a1c6782beff4b3168544a9c4d86cd552e09b5dcc37162d4f2f145a5c1c5362641eaa4c4c0d16b66357f20f55a5c9c6599a08d5793350d0acf5c86798365648af3345e6feaad2c44e8233eaa85449434ac4187521f0f552caacb25b357)
(br 162
(k 7 11 0x49ca893d83aa78d554bb893dac8fc683ab36aa23c5ec1f460c6cd2a25512e366aa479d722830c1938936696b1b355216a2cb15e51851abd1e61c19e85a89174f085a88428af24a3423d9f2d3ad5d0e112c911260a364e15195a15191134183ae4978964d9465455e17a63458cb4884c914556ae969d59a1728ce3420cb651cac44d550aa7)
(k 8 12 0x25683959abd0c650b995a352d14e83951226af4104698dbed0eb208753e877fa6943a88a1d655114e5e9933d096cf5a627ac9ab9b4999512af59a1a144c69e2e464994a8af4acd5e86d93add41a6970d6c1248c112b9ea82a5926fa1b2bd17a971b4c145849cc4d9668a0d6c41e834f47433cc199dfc4190749d7d24e83d457233d4f2b4289792f336b69714f998cd9eb3c5c52b9ec1c49e7a4669ea8cc4eb6525241cc9668af41ccf132334e2976c8b94b46788910ecf5cabc83a2c5ea5c2251655e5a25d262269b106a36c84492f5b05944a9d5ecd3a8144eb190933ab242ae9724caf3aa6456d261c43aa96a757a241971917a3583894925514b912910a321957448ababd9e2eeadd0e0ed92a875232a717e57946431293665e97143ada3307053b2e521c5b2157a8a1c388eaa75cb3c6689f19caf678af5ea250b55)))
(br 108
(k 8 14 0x236a343045dfe869b8730bd4bc4ceb7508d458752ae114752bddc546ae8d31d144b887538af4dcb8d5c4deeaa887160a149b81cd5f27516ae047a89647142eb45f8a8a1421cca8b538a1a9cab9cc27a2d5f774684b8adddd1abd03320e8bbaa5aa7a9d54c88ca5645372232a16ea2fa71182851d4579822869bdd7722ea711d65b53aa9070c234e4430475aaae4c88da49d8271b2ca456cb915bb8993373a94d2340eeb65c896d4e6e7529e4c6a665b2897215812ca639289b95ccf29c3292b46de425acd9b9714ad4f6fa28c1181adcdc4592e24637a4ecb4dd1a64d5bcc9952b05cc9c57cdd1a494a7a252ebd04922d1a2f4249168d329273aa9a326b34cecb5729a2bd4d5dd2e4cd9e49caf91a9eab2f)
(br 103
(k 8 11 0x26ecb3718d39a269725e688979d6ca55cd15468a4dc23437c0cbe4aaf12d2ca939b8cb4b84bcbca2a4a22443810b93ab4529579b42251d698d305569d9469864b4eaf1d4992f25e1d532979691d4bca2a4a2244381089a08bfaae898e8752ca8997d555ecd26697a5224c8d2249ea5265aa9190919551b514f43786fb2a268a22444cbe4ac10ea506a225a75544a8dd41be83653492d2ca968a0cb5069b165a0a5a8f0228b341096a22bc57cbc57c74ea8d5c812c73a0d444b91eccb045565e19c99b0683652aaaf4494326ea1b2cb5afb2d1370a2a71959696dd42a2d59659696d5421f37a9896cde260a7d3add3799d965285)
(k 8 13 0x1d4a08a08834fb06ca5a444e836529e49d821c4b95784b8f6cb555ea145de6e216ae22513aa8752263291264d9418285b48c164d563a3049bb2c968da0acdf56993d0c6597b3742dd44ba0e324da117070929717e092d1649b4ca060c1e834f20e2257a225833742d9417a55c7859137c5c1c14d7a894298f594b2a15835594a4c23a18eef2f4b91310b552eaaac7457955abcbd1230223a8593d56461192ad54ba9921547544c745e94315e91aa857e052da2c8e7a12e3ad9491246968894aeca41c1a6ea2ad41aac8d962245051283d9441ce25c8c5d9513555ea1652a7))))
(br 94
(br 83
(k 8 12 0xfa9723a1e488b64ad9115d6461f4811b279a6956aa224328654088899512d9a283367a2ab232672f6cb242268a66a671dbb864b64204445067daa9544450251428ad988d551265c690c95855a690b222d9a28d96a52b9284ba242a84d195021952e7911108b3ed359244506d9aad2c839195c82d926974485592d1910b93c1d062828941d272a2aa97525f555fccc55512224c5cbe9a2ab4383ca63a20c20d723648344d3493c1c578d9a2c8e5685)
(k 7 10 0x4b9698ea14558b708532ad31d4bd9421522215562ad750b75fa152f551256484299355a083455e2aa7559a242accac98e8850ea2ae1e156652163b652b656cbf5795b122c1598379548555d565293126488244ef7725e9714549c9d7e5c8c934498a0e7551c2c91a5664842a25564ac2f88544aac8390aaa891d3cb2a172b41a8d720ca9495c7b2460af7712f538882f96fbba5e5e7515e3068351cad66d9))
(br 102
(k 6 10 0x4dcaa8aac2e4aa714e85a442144beaaa75b87b2af0b14f2f02c886a72dcac25f373a85509a479d54ec957a64558979322650a3255e22419512855bb3d0b4d966c1)
(k 8 13 0x1414fa3ac109b57b246985948d0a2ea536ca7b0f2891113a8d6575233d64a9c5982c919226ee3ca9c9b64838abc929123255e9b60829c4d42d0442892b044da166e538a7cf9aca29514284944b6515e8997a04448ea04dc755e753c857914556085960eab18395a9cb294e546828ea6d0b5d5cb3c1223cc1c0c28953977918a767abd92112af6089f13f0710aa709f93885539ac2ef4f55d0e4ac39a7e0f7312b2253641d3e2154e815cc2c1d536194af6585f0be10b2353cad0f5f9231e41653d91a2c48d7e091d349259539270aaa9e468ba28ea13613321a9c9b97b3c043bbd554f2332abd920959368a17c5f9374db24caaf17e2672f4daad8218288aac93a7c4ae22a7222538af156c19592f4453e22260d5427d832b22d1441d364bd114f9d487891d46560cf9b90b83cad362472b53a1572d9))))))
(br 150
(br 135
(br 148
(k 8 14 0x14aa3b189760b074f044ecec1c1ccca78a7adf0e33ecf53059e66cf56e920c115a6142d8c306c69fa396d156bd068af52f5b0b2c4d6d62b3c5689d4298ac1a9dd4a7a8e15acb314bd9b834af4226ad4fb145d449a157a7bad84e926ab2a65069e5068e7f28e27493559552274f3fda42b4b2b0868a749342d6d4a16c68ac7472b261e26137872aec615b132dcdd9e1375309b9bd94b1a26093a9f651cab5262caad165208e4b94ea14a3ac227d55a48935e94f51f1aa51651084759553d38dec560daca0949c98c9d26de51ca48c9a6eda3274989d9e665a4d31695696f34acfc2961a08cfa4c4ed62660854fb162610a02b70a85b2e4f2f135b91322697b3d0547ad9872b76709726ecf330e60b71326d9f370a50a51d53647b6d1ea72f)
(br 151
(k 8 12 0x1772ef692c20ce196994bddece296b7411962957232ec22e4c14dd2452666526b628279266a49330df13a0a6519b48b926626499a2679a0da499ab630d254a54ca4c4c2e349e28b8d26da59d5b13e3193777a0ccd82c514728f534cd1315939a275b157a3949998ad89ddd2e44c4da26bbccd82d926e5b9472df13332a4945526c3331962b5b2a4d6c4e83cadd8a17e2ad9a6956da52e10aceac27907918a5f986ee992aa54d5766589b895ba08ad2aaa0a16d2b952c042e49b92ead28f9f3982b4b939dcc1dd6ea39654076618a5c9cfb753016923f1edb73a3854d82569decf334d852455d2ead2e4e773132a396756e822c24d18b812c225c3ba6ee6a5a4cceee11c7705c99ece9ba7ca48b8d25822b6b3d055a972a65ad53b2a6635ac9d0549adade26cf)
(k 8 12 0x26ed92a62f4bab16c7474cc53cb0d45b25cc62d245f8ad62b66022a6b9d5c8c93e2f46ece7736cdae8e464318bf89d243156e28aa7e655b6199ddc524a9aef6999981085a4dde02a5137b5b7e55c5666f6b2c747b29635ac4fd1c1334518b49b0cceee26f5915ac508344d3213365ac8a1a4adc4faae406eab9a9b3cb28b759c56982514df774e8b3d444d8c110eb9b3cac28a6f596ef330bbd4cb6d8ed615b6392d1d9e1429d161a290aad09d5950a2fd4a790b0a5c9d568b752b12990b72fd4b4926a428b70aa51d1d4a30698d1c9894b4fab867d4d634ae4ab980837b041838d2769e09d15d2f4fab86354a47b09e4308a5608c134d24304c694697a795b5a68e1474f16eb386fbbccec212f4faba646088729eb79584288592b3c5ba8ec14dae58b41)))
(br 163
(br 151
(br 162
(k 6 9 0x2eeb92eed909ba989b5de67692e61a3694c855f0a6173210b33b4dcd235cd045a6a602fe1ce777b99570853a8ad6cd54187bbe8d8b53cf64759)
(br 58
(k 8 11 0x1571e5738516799855ee6b36cddc50c55f137354d363656d189b6a169e32b6766c4ba1743332abdceef6933eb4826d17430c5cbcceee3345eb645397ac55982b73253ddd6d67c64a98c6dad5359975ad8a9a6c25f0e61ea631f8999d3c14f8542c9ed32914bb88a5d6d6605cdb5376955ca32ae678bd55db2b3b996d56c42a9e2da734dda6a6157d18baadb535c71a33f535750a47053a16a649746610cfa78d95fe664759)
(k 8 16 0x2ee8d33c2af73c583117e8529d36a789bbba9448d4ead099a344cc9aa54d99c0ffa359a7c56d5a5555b464be2df23c582e6e7694d929267192522b7a38c899146856897c52ea6918628d14673e7f36480a8cbe6148caaf5b48ce78b1494a5824a4b9b3e7f55c59a8f0a50c23d4c808cf73b4a6eda2d648c8bb6e3456f0b69143b68cab374354ed2524216d301b9e1cb6880da6e733a784f95c2b4b9926d2406ae17c5698c55ee6736c8b6869b8ad30199a5cac90a2ca8517a49b4855646b99cca1a468b6c85f4944d9a30c6529a3ab4bd9e6667bb8bbad6b350cb8949b4c8e4e4115a1cd19b680bf30a96021954f850d9acc8f162ccb8ad323938b9b3c33cb2b0aa5b4c069e05fa5cc301266cf01e54b43b4a66a717a25c4ba348b56b66ee5b)))
(br 145
(k 8 14 0x875546284bb14bba9ed229db229f865b067a16caa94c50a50b71a42955316ee490a7add8a49d4e5bb4977555b28b2de3150bc68cfa1cb698762d3d2742a8c3156d239311892659a3cdb50e938bf54c5fb8e870a7b8c9c5b6a63136d197a9dc50e9396746062db48a732dacf96dcbd8c6889956d0412f9717a8f6594f0bc68b4e15492c6a4e24b1d0411c7a3f96de2a8b59428172756cafc4c55aa7bbd5c316b254e5215a590ad2c9842d098ab5325257b0bc6847e2433c56c2cea18c3a9e58b592da0bd5691ea7294288f17e56d64cb89d4783657a6917a56c2ceb31bbdd45dd6d2ee60dc419f6342e26a21511850aad2fc23551428b2cf19a5c99f5fc2c1e50a2b52b2cb16b22fe92163a895398964524ca1d57e56dddb325)
(br 133
(k 8 12 0xb1919b5959aab2cb18f2b5b148caf44d97e214a9d145d4864650b635eda4498c65ac196ce53b348c853c66d6aab2d5a0c632ab57e0cb4905fa1c657b770186a6b9a2ab655d5bac95ba4853b14ad89b4794eb92eeb1dac32ab9c38b2b0b63add0ed2a514e1b251e5c4ca9d9a1466d0513aa7465a957210e971253fa957e13b451c4ad33e5694b430b9364eb751b3255ecc4568b5ab4a4a952e2e4293779ea951e0929fccea5172ad5f85f172b4a6228267a4a943392ead4d8c5282b591ead1415c93da4a953ec1)
(k 8 12 0x29f494ad271495ceee93a57572c6958b1da44f949528b4c65494bdde67432ce1b3779b96b23e9375059ec7692d385429336282ea73dfd6c4d55a3055b62b644d6c653c9bc4da4b495bb598233253dad8959c9c58d75b4ccd3e163c2dd4a7975cf83add6c7690b6acf63b4ccea7290a1b139f53cb5d1572624cfdbcb7d0e620a314f6296f3f43b480cbdc74b0152cc460d3612f97b182949b3cd966260c15a87678b4b452e04da74f371202ab529045f8c524ee65bbbd0e6741))))
(br 151
(br 128
(br 103
(k 7 11 0x31a9b1933b9cc4dce75b15b15e15f4533d9c28a776294156a5c524a4d14ee166770a556a5c5f5739dcc5b4316da2b45696677abe7ce6157a4db45a72f454d85be1ca4ad2b6e4cb694e9f530cf8deee1325091a7757973053d172f6f0d9a2b5e092c5296d3874588b0da8304bab4a7628c55156e293451b4d95790f274305c8f2a567cfe1e450b342e4da5945b50a16d22b5b313)
(br 89
(k 7 12 0x19929c275a2b94a462a82538276d7550be4cd37535b8d9524c487732eaf15399a6ee2366936d31a6353713abe4c1bd734e85b6aa5568a9d3a89b8eaad2758a2e47952da44cea6a5a8226713227b75ba6e52c99b1ab0c4eaf5b1572939315721dad4bb78156d6775383bd5c4bb66b632ed19350773dd1541b9d84524ef5b27a29277cd83b8c6730ee9b17d5e6777)
(k 8 13 0x4dc518659de66af05a53e8162adc3659a181998b6ccce6af658b76284917e275a3990616289d3159b4915a33e3cccc3c8af2b6e67344d965f889ab431a6689a9d8ad9bb839820597331cd5e1e56e9d165429b22fc21556cd34ab41e4ea0728536438824947b1429e6cac5b4a5c44c89d07321e455ee7412a6cce05722a67f28e5212ecb08568ae462d245b5815198199ca6b60c2a5d9610b335fe6451429cc2c4965ccd050ab93121850a1853349bb88513a2913a11330d0555514b98cb40b1229d5b6542ae44b936505551573094f654294113795ce941b09e6d2a5)))
(br 170
(br 86
(k 7 9 0x7501d492974c83176952ca50aa70cc96d322d3294292960b3c0ea972cc9229f330b7249b9428b33ada6529d0ca388cf33265267572f4ea1441953238a5c38b05162ca992f426566679131326555cbd4b9d4fa5dccf30491860a2d453291322665c8c65b3ceb6124667d651ad9)
(k 8 12 0xc14f42e59e60b641365cb059ea506c8c124e4c60add662676722d9615e59a6412567296894f345729d14a4c93a146bd0b32ac608c1c9a94fe326a5092b351a765224e89a9c9493ab98583c982a533429e54f0ea55b91334eceab9fd9e833128599eac8cb2fe522fca75e8296164914e52da5724cc67d945dcb9b2a52a509752e16bd3c8a729426c5184b96492a757a659a2e44cd9615ecb4cd840e2b3658102b3b49c57a5a573294e89b0219dd965f9728d01dec265658584cacf2e612e3b996c2cb598a7937115ca745f8408fa9759af5b275))
(br 86
(k 8 12 0x308aca9732751168cb141248c984994bb3c62ca59485ca52a5859196285a54152889a86cb2916e2dc564b2a752ae59e8512e089996cf296798ac10cb318855c975020a7c92266cf3050a2cceb6594a74b0a8a4f889a53b7226a1a8b992284ea5c4c8973ad95253e9433052344c3a9832945b64514ea4e8cf19e6d28a4ce6a33cea9dcc9134d411a6565d1418d6b658bbdd4a1d9626756c8651655158a83067d94196ca9aa773256ed2990cfb293ab9a08c52ca49d8b5b2ee2bcc9ddd9f432ee56cd959d2e3242cb7b14a2cf44f4ea31a754f59e629b423455ede75a2825d16750614ba358a9ab66b371)
(k 7 11 0xb960c2c141bbd96663068acf0b93ab642c2791365cb059ea50d9598116c1a2d24993659615e0ef9359a65a2345729d0a5aca3226d195c8992e4771693799e0cab7599a53a1676b6c82e70365133a49728d29582c5))))
(br 147
(k 8 12 0x16765034da55956d6c53d614193e584aa8ad3153f6b15ab5856d0763b0ddd66d91b2584b0b16a29e856ee214e7bbb9612655b3ab66aa2e4d90a2d4686ad93db1b12690a1d4460d85b28d56c8c2b94f598b34f98916929f85b58c1a1d9426b693646915ecaad04e8c5b0e0c5844eb14ff6b598c5306d9608b4d6c6294f4f6d67f52a7ec62743c93aa5304182c7d0f0a570855394a146585b3934e8a3364a53129d3a9ec60826b5b193659fed6b30cac14e8c11fd9b0a3ad8ff6b52a7eab2903baf4b95189e9d54e2e4ad85cd5e8b2317e13b899ea8aa5196295235397283aa8b92c652b14c14f9250c5ac946abcf4929631292c2add64db8d529834b04edae6256d23ac95948eaa48c6cb06e345568c12ae306d7451511a745b5cc6570b)
(br 155
(br 148
(k 8 11 0xc1306a99b4b48346eb65ada8c33eca26a37acd7a1368162b64a88606b619ed9c2d0c322d9c28a19a6d36bb283add6a6ad2ca626a2182c5a9856c673328e862b6750c1a1e6c5598353ba867982d914f69b5a7c52856a9c68983b1a76b660caddd66654c3070a27eb69d0c39827d1d70a1834fd8eb6ad6c965075baa7c58c2149d3a9eeca4fdacb384cd0aa72756e56c2157b873ad4ed35514a27c53d8b65ada66555430a52171228c7919e52a16cb6b04ee9d360ec0d3634cd8ba742d4ed301)
(k 8 13 0x5152b0b1daeee2c6aae0d7759b64b1aea6a52babb3c15b63bad6c2b72e33f0a1b36356f362d23075967d8ea75118a14b9f08555d9ead5c8cfa48bb8296adb8dd55759b15b3011b20af2e6ced14e868a74606ca46b058a09756eb22044ba66d2c52cac4a8a2ced225cdacf14e29cca4d69e13246b167a304cf4db6413368da49a9a2b929e53b653a56440899c4cd14cda453b658a9fb18cf0b33049f172754e8a9acc755eb66aa17ad9267690b962925166c56cb04698b49b365b1899955566d365c18ab89ba7ccf36cf9586510ac528a6698a9d1e42a28562a645159a5dc27d32b362b645985159e85629314eae60311))
(br 171
(br 149
(k 7 13 0x5953d19b594c4d4edb33615692662756ec116d53eca9eb3c20ca7a7a754ecc41159e2664cecab3cd899da44c8c2d8cae5bacc2fb63a8ad2acb3ea7350ac8855ce269e53db221c9ad8c51959b6d3c29eb92b96353b642b34546841d8ea6cfa8c8c2bd69a98a9da6c617260a6c51abd63a1a7a0a669b3c546a7852e25bec2acc8e8b0b)
(br 128
(k 7 10 0xbba5d0a15bbba5cb36282bae45b31ea99fd4b410bbc4d25a88bbdd525a995b54c1a29d598d93452e5254b779a8cd2d2793125c572a4e94526ef35306b181787b9d286b9dc55bbbb168333059626cb33db20a533ecb432ef33578d9079b499ea7132a5628a185721e82a516322d0e53b3d730b)
(k 8 13 0x5945dec30b09d4c8b36c829d325cd15350bf5cdc6a3230a8ae45cb6647110468a33db6646364b985867982a0d943667a294c5a08a714f4385c4c2c2a791ad92386097a7753c53c773fb3c0a3238c7ad3b9a2c5a88a49b25274ed7d861723b1a0cb49556c9635dea2132c526ab1852aef6f625322757333a081259667943668db9911e8997728acf306cad92ee16d9a0593bb2d5b6c858d45b2d0d9e23cd960d44143b1b3d7341566160cfa89d4c50aab2c929d26631682226c52a299d8cd3690a7b16a228b6185d6410acfa884295e6f4eae42628710ba2d8f2e2a2a9cc626584b1c2cb88b89d6a2afaab6646ad)))
(k 8 12 0x33ea69725355067dad535bc0454e9254559b58b7a0864d6f6b1822dd67b5a96525043053a8095330b415955b2936e3416e16e851d99b16f45d4f1b439499710ab913eb3d8c4298a1fd4b01a0da413b552caad94856ddc8720230ebbe64bd56a5e6ad902fcc54bdd4b4d1602625530b0a76aa54ca9d6e02b715a2b4aab3f26b4d9e522cea9b3cba8beaa7015bd6c314a5161a8a5e03779accc5850e2e483aa9751160af8d4b89730c4c5bae55b230cfa0a2250457b3e0240569088a6d72404b957b3d8743888a6630523dab14a08a2cd511b28b5d0511b7864ecb1199b3c50460d94b4ccd8a5045068b652d2a2dbd3367db454ed210ab910b69c985cb3e6a88c056f2b)))))))
(br 153
(br 96
(br 98
(br 91
(k 6 10 0x2d31d2d226e1e5a426ccf0f24e5a5774df64722fc9f368b4c76ae850d25c53e2145ba38428ee9b2837114e1f49149b49130a74f226b7dc53e095b4e04a6d3e565a4a2c663b11)
(k 8 12 0x6c9bc470f64ad7722222377b8cdcbbd1d1a6710f4d839a450f6596126c3392e3b97e9143d26a524a89877214a50636ca352e252939bc4d88d6599ca09ad8e86f0e68db29dc19e1644d194a63a9749ab4232cb3644e96934e046e89937072a0a4c49828da51942b64408b48e49394d0acb9498132d371b32712b2266e5b2221366d136531b888cdd27c0865d06268d5c894b2c3d8ee053389245949d254a9f055d029712a4e91a13b69498f63a5dd371261349b3d9dc3c8a3cbc8cc75024997346a5d221dc8d08e9c52e1291bd94ee9356893ca49bc444de225f652d912e252d909b9bc44a39b04bca4936f0de1be4e1bcee16d2e934f94726f53141a8a744bd5f93e4c2c689df4b1d466e19763a39654752f93da413f3788892dc5479791106f22479b4a32938eddcceb3))
(br 78
(br 170
(k 7 12 0x11324ecb2e6364ab9dd37492a2b0c8c1bd2a5c885326c31d2ce9b842c8f3e2af23b19611728589822a2493192773265bd35374106cdb536366265864e15b692f43b8671dd5acb0454287b32b6410aad6584492e56b5b69b29690adb3eb5756cf647217253d27b4d954909f569664db642155a49ec2cb299512de4729)
(k 8 12 0x325269b16187992a5b2c10f1ecc45cd26d2122bd2e68213e50526ad64a544d95a2526521e8e9569b2e48ea9aadb489b2e51a0b9318d92e627693252b750b7676521372b2c729a08b94684ae8226d926328264e052a1663255a2ccadd698c092c9a6937a0e04128cb26d921839bc3cb7b4ca4ca2c3274a44fae421656879929b52d94569116492b59d516c8889bc599368d5c82cd1b915048e8b91b2a8a228dc885cdce83972685993464a54568ad1d8b72cc9a17b41364c94a8b75cf0c6c86ca54b9b985cc74c988e5cc659cd9cdc91a3a4746f771378ea6c91d3ca491d236a327c089b2e54b45))
(br 73
(k 8 12 0x55c1971dc98d42b6535316617f192251a23b370bbc663acb56d142cd7a224c95251a4a4aa95594d4d5a0c95fa3464aa294ab4aa166bd192446928d1ac941cc175339c633275597e0ab2989a674d97d464226d232e331d1128cd04bf893dfeca92893da6ea49493a6f653684fcdc1066e9395c898699399ca72956a14262c95264a2b456d95a1939794f555a084d90a71127b08c95f936067a99c47d1dd5a5315a2a6adb29b652a528e465473385fd1da193833d9d4706ab6aab13a082ce6f71326220b34c6eb515942ab51d087713e16d5a5726e2d8f267b4a244f56530244d055ac92ce5fe8e167a193c663a95)
(br 108
(k 8 12 0x24a8904da2a44328e219c651c556123a2a22a49944892735aad7e0a2c44caaf06597aad3606742a6c14e8a9f5ca344d8374f92544d2e514649a1aac940e53daac665e1254b98c4b842d456146d564606f4d9f49109b17a31a5d564ac14eaa8c8e53e8594ab4898ad4d92b5793e15a1bea2b315aaf918af122b327c93a469e8bcc9c1ca7b67aac665e06eb314d3c857cdecb2b32412ba9cdc9be6cce26e33b7a7e2295)
(k 8 12 0x69c9ca69f12524a534fabc22692a5d5abd08527e8e2449527e4e252ad4b835af49b12956a7c1ec7393abd1213eb9172a53fc2c9e89a3892a2147d5588d2ac87a5c0cc772d86729a7d4a0ceab27c4f87357a542ad0aa55c9110134b285a4a239b0de2bd2e2ae12a94ee254428775292c55702256ea595bdbc255370a66f5783725c2de3a5f42897d9d572528ecdcef432224288525d6e0b285529f5362249b17227d1226eae8511a073670a6774f919073294bb2c3b92e15c39a5c2184ad7c7677b783ba6e860e76733abd5acf)))))
(br 108
(br 78
(br 148
(k 7 11 0x2e4ad161598a1569925e97275137b48bfcde6253d61ad85697a9715a5cb3d0a2cc5a55acb2f498850a9d9ec932d9467893da4b3a1f5327d56535132d38922775978cbab6b75517f938ad60cadefd9b4f8add9c59c9eca14457e6c2fecfb3a8e93a9cd4348b32466915a918f73a12f6914ea3a1f4d9790f16353a4f6113f4f151b494264ab6b6c5)
(k 8 13 0x15751cafc4c113495469a514bbac36598c9c254cdd5cf62bd4720357598a1d859e056b3ecf65143169284f751af8b321c97a7dde2614fcd862b079ba69ec1551d6c267169bbd4526b393cd45de9a167358987d0bd2aab39ac4c18d27a69570fb095b09a31aaa892cc26d7255c3c3254e19a50c056713a4cbc53e6a4d59249cce075bbdd46f9893551d5519c554ea488635555b9b2aa7da883aa8f631674f147cd99c25eb62bd9615f452154f6f155599f6c3231669186512a9a9e48db88790f32f4f89712aa2acc5165ecb098dd4dccd4f246ae4a2a26c5808a899b9719f672de4c54d80965c88951dc2595e4da9ed35727a30351a6cde560caaf0ce1130157a6cc518a1f4978c5ab9eca2a7a1eeae33c98cfb38cf28b3166a9d9311))
(br 87
(k 8 13 0x5944c8971372e25691afccf0922aae467a9a22442c9c0d14534adc665e1965c99cbf0a764d86475512f5387505553b25324d49aadea1b250150b34325264b89197c892c24d545a6935220a28ca8d3d813555219ec9344b254e2252b161aa8f2448751e4e29159972bd12e978b325e6a19e48d1345143250cf43cd467a5e12e7721e6a37c0923091c9ee2a28cb1132597d849192797c66aa0973aa4c5ea44a7a4e8794ab4a68aaa8895db589a292f1673510b98866c052e598df2e175250bbdd6324065e4042056655d9f2b88963918dc97a4627eda15b2344491cd4d24aea621c08bd19626f6d5ca7c26f654962233e6b2b0b34c898c459a4dd575cc04f2534cf0cf4faa7350711a1c0a4ead8ccbc49d7e4dd2733c8eaa95)
(br 168
(br 60
(k 7 11 0x222b90674c9960ecb305f33aacb683dd8c494ae73a9a857e27d230578097e5d4cf3512b9bc45729510108a3aa549aa4566cd05f3a92b0952464644afd560b649cc6bf16da6a632b538229474a99c4b9754452a7512aaaa6a9159af44885dd6669202536567b25692d4e6a0f61e8d39d56e52c5)
(br 51
(k 7 11 0x598d2c517e2cd7a1a418ed345629440f6bf91a34948c52eebd9b85ec8d554a68e9715a5e82ccd4c52475505698d55a2834ab55617e99204894ada47a2f49a831da555a28cf48d56ad28851e8aaac8d1a85)
(k 8 12 0x4aaac2b64aa115651c9e3d262095aaae4b33a862a4b11808b32242364e43c8d5aa30bda3850c949ac4e022ae1e29c2ef13a7925a3af448caa8f74abad5d5a9724694aaa534cf958b919eab4a61e5345ca246297e978082ef358995b94a5c94a4a25e16cf33acd8fa4a41a4a246d8d55238aaafd2b2356a14568b3aa8ad5081f5667522301046d5646ad518aa9447b2a6bbacd2214f51ca2d8d23231379189bc8f2e6314758c9bd3e475502b61f779ac4c17e3d5eca52e3116655859ab44a92356afc59af4d28badf4a250b152248c9aa6291923ea8d42b691d14b2cc73e4d69e131498fb5f29b6529a91dc64e4f18a1137d2891a695182891a44d3419929e52cb56972cf0bd2aabf48831a536311b5556c8d0a55)))
(br 177
(k 8 13 0x123262236462468526291a8faa350959a929b289aa233dc09314f448f3f35ba828c6f97246a398e8a690a4a6b234890a13e55a14e753166558ab36856c8c5c97e9b1725f9122fe4667aaca699e57c8980835c8d5aa7428315927b2da23491b24d2870bd112ad649dc2b4fa4d537809bd462cc94d1c3164a4d627010cb55c3cc0ac289834dde3228f3126ccf85937556462a6a7a14429045e9d652ad4b90c26b770c5329d56643e9a2fcbd1d646092a9cf62545caacdb4d172cf15a495564954f23429772a7290bd2ae5291cdc8ca463148caf72e2f653474b99c287694c6ca2cd3e1753aa54a79ec8d1729f2d22e6321728d559114af546a5343d98b290abe6cf64fcd42cb4798a9b0bb689ad0cb8aca94a6b4f08cace6a4a6d2918b2a566347349254a49194f88a535d24643e9b811574466a446620e2ab94da6a679)
(k 8 13 0x48e33550a7c45921313a942cf598a7262992857e24a4dfaa3526a929a426f2b88db5729524a2566a13d6daa97724453b274a59438d554d2a833d1d0abd10ba68599a42ccda429ee6a2143da8652c50ad558ab12ab3398a705ecd56621e479f17791cdd2228e4f077cf9cc4c73e8726a202a68df02aad3d462254d14faaa8f23252cf429132534d0ab29eef230d228f2f2f93751ceab328aa68a3dde4644d292e59e85089831d1d0ebf226cb56839adb774a42ce931362898e7c39ddd7a9733811167a6d92598752626712553b24a15f84c68e4726e5708cddc9bb68f6675ca540a74ab3d3646596223011479aa4566cd2c2a692317792a270121f199a90f51e52c509199d7e4a4b951825e8e7525291598b09318990ec953af4f375)))))
(br 102
(br 180
(br 87
(k 7 11 0x12e49c44d5d4f1d12753b24476ae9392f55d9e53ab414b41ca8918ad97e051daa8a0e54649a252d179e2232b10a3caab1d69dbc4bd5a93867d050b95d0c85992568aba4e952aea70aba254e2eb779b8bc29cf22cc44ab6ab7f8ea4ca081e66375516222b4952ccc928b8109529f77546ea7912a6492f44d563b01)
(br 105
(k 6 10 0x9728c32526a10438cf224ef575251153adc4da3a2f5113a87f1dc8894a4ba9d222551d28b1180acc9a88ea4ee628269113a0a26ca19e7723a93224a8a829a9a6aead)
(br 78
(br 186
(k 8 12 0x26c98eb4d123b550938e992263112af1d809fc808ad0ea958e9010754ac74f2194952f4ad648dc0bd50a5e5e2f63b0f0892cc3b9664b16e1d5665712e158793246e453e87715c5696653498b714e6923a44cd2b322602444bd224328534a911223ad3193d899a4888535e9e4a37b08914f23358b323a8948e8e23b65067966692263b5756844879226ca650f2759893c5595a2b4a123abd448c7a237712f4f0b725d5a5398c5987b25d6f133489b24667aac5ea9d9213)
(k 8 13 0x17bb0913aed0480cf40f434ab682a4812271aed054b950b0d5cf29e995a4b14a4824ccb2f4ca2250b618ed54d885feaf4723a970879932fbba2773b086b25e2335177ab9655de9e21f221cca4d3e5e898a0e55550a12f6c288cd45e887b2cbba9ebd3c993b128955223650a4ddd9e1ed2f4dcd4fa067d055a50567131135984da265569eb33c9931d4989ecbc42d04a494b950ca9e682a4b149789332e3b5580eac6b646888aba9d9144e3a23b572af1117a14ebd3c993b128888acc54e6aad3e889d04556af1d28b1180812ead89d0489c2e876306fd2911a29619a8cf2cc973191d14156d94afcd626142c50b72595a8544856a5c3e95aab4c91d4047523a3aa027f0b39aa44f351))
(k 7 11 0x4452712e1318c93b448095b132922b6ca8915a990a219f3542cfa808808539457b9d6043ea0349b094f0fa326033788895d050ba1d8c50c3b5054e0eaa75e8a74055622226b7931762511f4aac056617a55e031d0c94aaca308953a83b62cd48ea2223a3d3252a2cc53af4eb31ba8a0a230116691a445d68f1d1113a8b7aa8bd2de6a2cd8bb704b428a73a8b36293ea279))))
(br 140
(k 8 11 0xad0d218d55604862ccbd3ca9c506b60a7439456f91b143c93d2b70233cafa4c49e066a12a712247912fada461d4f38d10a4ab7a65d6744e06aa124cb9a26158e8aaf0af5684ae055baa8cf0ad67e066a29c24d0fbbcd541a2b4c1d456cf4c52a93d126755788ea5488a9263344c256d2257cb72b615647970af192952845092f57ab59f6728a5c52f9e82b51d57885121558b77c091d50c2563b4f112286af3ad54f375)
(br 164
(k 6 8 0xd318a6128297e0407b62c4e223029d2be5f010a79787d91857b3c4d9899ea9cc2c92462cc59d6da62249aa9488acc3ec8d3a91)
(br 100
(k 7 12 0x4c53aa30cf4eaac808a52496148f02af07998837cdd9e51451623371119bb3d5e9b0f219f11b193a12b63161ba9e4181288f27b88943439129d5e849b3c2826549a9426ede809267b2824bcf20e341587028957a9c275364c54613a871464913651e05424c433d2736b4c0953bc759e9d498a50a5c48a5e4924610e2538aba1c52a268280e055ead)
(k 8 13 0xa198a8233c91a5ea2ad2830f0bbc770224aa2b4ca2abc7924a4050f978af918798ee06c22bc1e6cb1d14345095be8f3759882555e34e26ad17b0f10a5e853a62bdb195528b3757c768211367a62ad042d555b4107d56c8c28945a08ab844cef5753d679348eaa1fcf31da8a24a896f24e822626511dc991da8d5429d7a4bd5e2cca21a69112256e06de47527414491116653af48eabc24566544535e93523b514c44c63a92a6b11d894415b2596148e368298dbc4d51117a2555e29d671d3a9271519addca0d6d229323aa0a5e16ec512b2511d62a4ab3296ee22741ad83aa54a598c04f379)))))
(br 78
(br 168
(br 98
(k 8 12 0x2e52908935929568b92244d626949a4a214da4679121a499498895e856c4c449731dabd04949292269917a89b489917a89a0a5c133015989b5caa629a95c45239ba34404cf48c89da4d20eca0c4d1233d0f227015c843a8ca71440d2adb2d0c56a4e52a11616443387b80ae4b9b737907b48a1e95da66a17380a1f1329a26f4dc094db1cae8232ca3a44508b35ecac4b99f0f949891654aa14a6ac2932c22550a5c495a6af63a79)
(br 94
(k 7 14 0x16e20a548916e53ae4bb93158c91dde8e671238e8428974492c9109744856822e52924755043aea895592f691e825a14751228890a953c84bc3c59a44888b92e9d5422241ed6eb926e1ed6e4bacc95a9ca213757ae44495f3ba9cbba6e33e732ef73a3acccf9b0b3097689665092652053509d457a9e3ba54f29311d4b814e63339229523a33a151343)
(k 8 12 0x14c7d87913809ec1ad0a8911180a6a4a8794a4eab314e256793a8949f61ecf10e0f2949d6c25267acb0694b91247535225295984dcde930eea10b49a431a250a50adc10a2553737a26aa4de52af67849a5d131134ba64508a13a8a1216caaa8690faa19aca596ad0f65995a12b57a224a86b42a24444ea1fd6eb30a2c048a26301258af56cea7b698a132ca399c349425dd4733837d5cc0a27771de6c298c60d2871bd374dd0c8890a378cb214f24ad427d67ae42a8cf25c9956894cdc94b2d5e2f279099a29144c95528652550cb298b0cd6d24c814a86527559867a6c46b2c136753cabd72d1)))
(br 162
(k 8 15 0x48cb0af458c65d868e196972be5f731961439562c4450823a8556b3c4381111628955e98c021a555f4128256a8702308a08ed3d2233719e444235ea9c9214f610a6a5f812456e0c36587d06f22845bc445994ebd2ca889dc17ab74aa03731015b9552959e12ea75e937405a2afb4a244dc194eab3689654458a2d2d114e93e4d6724f0f65a645791d659239885ced32b177136bbe0e6f4d21f2fa08b8e5d816242035fb989199c1d567014693150e6622b9057cbcee23b7725f69b38bd21ecb2868e22493024b2f324ae8298b4428f99b0a96ca49c53a4e4919eba9775a6c36709393832d8646a1c0868dfd4f01b9a301579dc28662c08cb8de5ea71a2177b4cc4065c4da662d150cdc2bebb9a2cf97d9e22c91359399310fb38c9d9e4f690c65864e0ef7387dde5e18a29ca164e6e4749)
(br 98
(k 7 11 0x16e2dd2e59c749792f5ccbc992cba68ab9e453b24ab997958ed84d886710a79d49921e581c48ca867670ad5950ab72560d2ad89a86d257d2b626c610a5091334842a9b133cda443ca1a688956b242574d5091d4ad0ab9ccd04ada9a405934af2a12b339e4b7a844df32baa4eca296ad093eac836165ca452929cc901c09292dc94c3ef21674da9f2929e87c4f2749)
(k 8 12 0x1bd9e65d0489113b482469a533ca84a08a6c44f250996285a6b9037a8450e0e9a8894d2af115c8abcc5810754998d5ac9172444f22e54214d8887998e5c48d4381648469439910150e048e8a1949e50a064622795cc7444542649115e4c93ccc454d4248d3164ca4eb752d24450f284f214134ab456ae626324a68b756d07022e53d23a5a6233109ba795b5a697293a8b906b5097289094ab596970792855e4ac89c3d6e226692821254329568ad2532b07994c7572cf42d945b92967889d042eca6b6293572de4631256d05494a91d25e0a74b247ab65ca4ea11d67a24d108eda51229c752de460f32930208a4b3cd059eb942d544bca711a26c674a4f2b9428b3498b30e244992d157855ca498a5221ec9d84e2791613eb2468ae596a5))))
(br 72
(br 168
(k 8 11 0xc0d145d4f2a4a544cb44474a710a9314e4d6269923ac0aaa9aca52e26493598b72264aa8aaaafd12ad23a4285247a85aa8af145bba8e97246751422852e2eed357a26160ea7915b17d136926a89d2414ed2ad969428a0d6eaa54e6b2949af449d475f9494a4a22349923b294b9292641dd7e469a56650455e8299247490cddf6b65f69a15b53efa93d28289423bbaca4aa2bf2722614567772824ca534d0d20c668d14444ea224d375148448d3134a4a369338baa3a32d8194d8422aea1975d5d6f20f64532cbd94d3465a64f2c5)
(k 7 11 0x4d6b657e4617f11246cfa3b81bbc6418eee4d6b62fe474925e9388ca5eee5ccad1328ca5ca4a2289b4a9a9199c246adc66e65d57188923a491112e25d19bbd9c62c3ccf63033bb9499396732cd18083314952b2c52b254e14f5f1779bc7446702a4c9d26af2325994a524a0c66b6a6840702a117344a92a516e50ae6ad0a5449422848949af6d2d3))
(br 87
(k 7 10 0x2fccf2461ed4e2a35567ae4808aac9c33b3d015ca549794d958449192254f811734485fa257391d563abd12e68859cb744d5467b46e6b2846ae51923250919aaa2702ad12ba0867da5424ad014c85928692a5)
(br 105
(k 6 8 0x119294b2ab45254a2869a07544a9493ab6d2bf044a9493ab526bd17e808a55385f0cea7087a1a6d9eb9)
(k 8 13 0x332c4c44ada474921ead8ad47647192321726334491d548caaa31cc88c9a4b923289c0846e4519308628c5e3a6c888ad319a37729327b499c46712466f223b7749480a848c9d44f8bf3f828c8d4619cc888e24a4919c4f24232d1208a4cdd47c8e64922942830f4b98c9aa835b53523308b946451e4ab3923495670ce64344a5198466eea6c3cc661065ae761a3a6e4df7e51ece4761f69338a528cc529c4c9415c9238cb2c8cd9511524876305557ead31712282c54c923a4853a348933c5fc8d7215a5118cd118b4910f4ad8a9908d3d99eb9188bd4445e98cd11412858a14f695ea2488a64809235f8bf2d8bf65ae54921850555345136909b2357244d34a3ac6476eecf1720b95f95544a9d7a2d2bd56c8ccf51))))))))
(br 147
(br 108
(br 145
(br 170
(k 7 11 0x50c9d55c305669113a30aa8ab50e06756d4556a715b5fd579a83ad14adcf71255c39d6cadcd458ec33dbb9ec13a435384315939d6d5e0c1c4d1c8c8bfa4de411ef22fefb51428c12869e9aba3b2cd08a727afdadb091928b5109ee06320e7574f6a2170a1d867a3068a6517e5268a99bba3453a9eaf839dde8e2e2b4b36b615b5797c8c93a579d6f32f0b1aa2ad0ad42ae5464bc64d57b0d155f0b)
(k 8 11 0xc12a2526262c34d3cb14ab8c1c095131d14ad8add5d61bb93d56e5f3530a4dc586ef3d628bf05f9eec3779a89527ac514e2b361bbcd507630a15468a25ebd9a8a2aa343171a8d5c545579ad8cc62cc1a48da8a9e2642e52ad0cd65cc63c8792d3971b8586a34d151a6e5c4eca70a5342d8ea37083a69e52962875334ad961269613197742cb0cbf72546af97a2d1c53b1a1833114f49bb8584a4e357aa314d3c8a190d3aa7628c10c6e2726508c11be043a89d6698e8a53c56467b0ddcbc851adcbe6ac9))
(br 133
(k 7 11 0x51726ad2265444886960ab526bf06f5c8a2d2c5686f0f74b5cd8d0649a7c3ca9aa48bf49abc0be9e3b895b1495ae69a15ac929ac52aa3c843a0c516b34b2169a29a8329b4b216d2b944864ab4a292a56ae456af66213aa8ab40de9d4f95a95ae60ea3)
(br 151
(k 7 12 0x1795ec578af3dd6c1f53a57cc45394ba68a7988cda74acabeb79315b27aaddacad9e414f4b3c860dae7aade8ee2123690e260e4ca713e27cfe27d4f4b09d304faacd6eaa2f43ea74bc959bde1c494e64fb068eb301deb6ad13dadd55665241927d4ecf54f130914f96505399f33472265554e15ca7b283354e67a3da44e86b57d6d123329d2e2af988ab27d8343)
(br 148
(k 8 13 0x2742744ed26aa14e3293a183b1d358b492d656e9b35cd9ec1e59610a451d6aa07159b2cb99a8599926094f55041b24da59cd55a58d07056d8cdeb3083beb045fe962cc534a283326c7ad14d3da0e60e6d8a9f09f42836d3507508c90a8a9ca690b6341992a309e2cd06166833da4d7a5345e9666095c609ec3d9820c124e4d51598b33ad5441c3d983631e8c12e6aa2e4f29f1970f20ea6982c94e94d04ed0f1a15bb1d0d0b071060ca62a7526b3085558c52153e0e234b14546868549b055b65)
(k 8 10 0x93196628c1ddeb29f15a5462613a51b191310e2ac55a1ca3632b851d69b19b6ca2e41929db5ab44aec66d4fcc44c9225f97115747499471236312a1dd22bd0ada5a4cae25441af4b9132127772bd56ca2c29d1061cab429b2b4aae4034d453a37b4b153eb317232c1e69ab94e8b4acc1b9929d628659729d3177e564b0e14c99515a6d7311721d46f075c9d7eaa2d2c54faceca2ce306a395d44b5a2617ea7b1cc4518a3b194d2bc50d470a28cafa7d6f362a36b60cb089d9ed8c89997106a7b1cc4898a8d6429d0639e16c75b09fb8841a9ec62969329cacaa35baaaceee7b)))))
(br 78
(br 148
(k 8 12 0x59d47a49fc64aab7b1966482a8cacbaac3c2b5938106f62856c3d0a5e8931fcc298a1249152d845294732d2c51e1e8565da427c5b9f4932794e48c4fa3aaac1d46315554d5220adce8f4c18b96994cab26a911072ccb9659ff1a32c659e46148560a0f553124c507b2a861e28ecb28e62547c2a14c519652e638f296166ad3a98308951d0d0a4c450a0ead9ad96d35118a172bfe3d5e5544f4fe1727f3d95f53e8c4994a4f5473ad84142b397d2c9b9373d8a353a159631448a1eca8b0d358ac90c16260f55a48a48ea6f1a62d250e16d6baa9b4b051a1f373c812e147d50a16cb5d)
(br 133
(k 7 10 0xa2e24a3a8b691827d0aeb267a264a390664d96c9a2a4c58c53c8e8e0d7699e89928eb2da46070ab9a2d4424d462c2bab3aa35e8a2e743a8a2b254b6114643658892e4a7aeaae8c1a2b24a88c951eee2bcdf69b2cc418b69244a353ca2c1f363e860b2c60b152749)
(k 8 14 0x98a92a2d842aacb91ab52b085668339257a8912fa68ad9a88e8c9a1d16ca32d35196ab98349d145968ab4d368e28e23b6551e876116e4fa8e49d3e9258c5c6877712256e6c5a4f62ca79a39652ca9956cd44ae9a60a461e526526871da8b144c945196c1649756245d6e255ca3d94a3d0eee324b2dc4df2f165569654ccd6d22aaa2ab68918197da430f45c4945bb9472cb5b0ea2ef234c68aa79794528aad51e3ac923a325422d2990ab29582c9659f432cc8996c98ea4ec24d51d0afc489517ba38ea24659699aa66a21068993591a9c34855da465325964d513509f4a38c0b054b8ea4e933d)))
(br 102
(br 133
(k 7 11 0xada0e8a2243bd16aead145c9b2c161ab9dcc9044d945160e91d5caf59568c95ea8c51cf24f6b222444916326b2083aaa26a357132cb568b4a2c79045da5923ccc43c81d96d13515ea9cab875b48ce55eb24c47b28aa78a5ab96da61428903a95a89112c92bd65461a62f0ad29ec24915d4486956d1456cc526af)
(k 8 12 0x14926256d5c3084ccc4adb4d94556be3480fa865b07baaabc91bbc8c89ad65a42bd4b5d2d33115e65ab71a14933b26e21324920c912cb69aacbc5a4e24885a4e224e251224c75197231970756c7456aca4c42b37bc3acc4c43b2dd0e5e0a2a4d7b8317b631694a922b38e85172ecb52450875658951d54534ddcbdaba46489cc949c398bba822cca1daf4ea564cb2f6d1d5e8b2f055c65962c3692d2516c3195e955a4c76474712f2331d9e859a47972968e1599eddca3aeb2f2d615b3d8cc773a233472333d11d48d47565e43c8599e66a9eda44d6ee26b698ed44918f697d66ae1224f66a43e5f131474f6ee2865ea5a48a3a14b495115a8b509473ccd4a4c76cac5))
(br 96
(k 8 11 0x50ecaab21e9f42ab45683691d555651c83d2cb6934ab50a0e3692fc4fab54a930a299c34d269f24649abd5a2269f0c9568a5192adc9a4d9611a1a526ad01fd93a149a9435926af5fc2c0a3a0cdb434f8c9841ca7069f23ab3498b72cc8ed46ae14ab70146971d49acc5996344f3623b45246862534b295269fa4833a9494864cce8356a4c2176924d4341a7c4a53e3389903bb08831fe969fc283f8554891b1d49acd96c5)
(k 8 12 0x183151abc8c156ea4754d56c5972ec0947cc93451d06adb451641c2cb6bb4c74a3a3b23a8b14628c52d2bd448bf315320abd5512bd0764ad235fae6a2069d9d42b4cad55ac883a471da4c2cbb8a1aaf5529371978ad8e845c8cbad5e8e4bc8e8cba399c8eaea5649348eb614acb55e8e8b628a31275b32c226d264e0449d5c64865afcc532702326af5911db08a32b25fc8d5e60555ba8bd14abf69d261623411d44d5d7e0d30765ab42251d5eca428b075681270765ab57e1d4519427b15a57a257b0b0511e5662cd3e3d850a7e525c41e4a23de6caba920aa46a9d97779182cc67226d63cda465ca5498eb16a291)))))
(br 148
(br 108
(k 7 12 0x2e832b053658596ab0839ed362ea754d53eb9089a9a9741d7e26c305069f5cb14bd29e0c14fd3c27e9e93c183296912e83d5d1c5d5356b43048f831832b41a7c25c34a6e6e4dce619ec1cdd0765b1825ccfb2cdd2f8993717e5ea5c56d9da3c1c5d6aa314558834f92685b4b044dcca1069b95b3ea6ad)
(k 8 12 0x2242b4a14b81ea1512bd0bda68a7a26b7ad8791fca98eb5b4b8cb83b1419e4ba0f63a38519cd13ce8cb192ad142b70cca84922849361ed22856e52b16ca0cb5297562e6462a46925044491334a8489844c4d8a4dd1350adc33d0a19e855c98b4916360e6e15763a3b2cad9024de62284773452e44c8544af6a29d29619e9b9b85ed3737a98c5137b1ab506136ad69854e6e9b16741e8252e6f4f498556ea8510ab9126a50a5a7caa136b727d0a2deeaa8b169224c9b8aba380dd0b3713e1cb174741d8c4b84bab66f1365814e9e93041cce83b1a2649b2d7ac1))
(br 108
(k 8 12 0x2aca3c64b194b466ee9f54c399194ac9d5c97a7b2a615156a546697aabbb8b2d2cb485eddec7478ca5c65854e575925701275725644deb36310b5146420ec72b56b3c25e962eb4715a93b99370ad34aca4fa3347065ab4bdb2947bba0c51ca3d955615ca3d955a63b1a27310cfb48b9a49692ceabe1cd9dd69a65dc7092e657598e2c26b9732f9961ed377a3867a6c5c826d72cfc396726f9f155a4e2eea73a993509b5cd26272f)
(br 128
(k 7 10 0x16556b342f2b9566ae5159b2529a34cc1cded22d7370cf5bac68566cac197314e8a1172a68b967a168b350ce54ca6dcd1629a679cd53073b999c19e73b98abb3ea7754296b193aba6cabd4c4d8c5196b939dcd3a1464dab4a9aac44c8991c4da2677ab9695844e8ee9ba4add9b2f)
(k 8 12 0x2a2668a5aae895244dae5832517a60c28e0f63b2caca88b0973cbd1e8a107b1b2c24d47a7d266f1d1758393a41ca5669072941965ca760e0cb4bd8c48a2e3345a38a4879b4c742a745959692e63b07a8cd4ba85a575b7d153a2ea972959a20d821362ef4539dccc299fb4d4e8e2922deeacd14989b06b72f26e2c7410b1d5e8347929512cb41958abd4c5caa77534e5e0a4d966f1d147cf9734d85bb4eee5945bd26272f26e5065654c2b4b939dce5f4502e6c735959490b99ad1e3b514e81e5429b24c50aac25e67a48854dadc4768e2824beb78150855d8cd326aa087724e629dab8a3cc44289b50cbc508a123a9364cd4cc92bb189369d06caad66858e6e0569566731d8e8f252c72b1412c731a396f5966f1d05be929ba984da15a6025c9bb4a96936f89cbd82cf)))))))))
(br 142
(br 78
(br 135
(br 98
(k 8 13 0x2144a97b451964283cadd7b5d5441bd4d4a865d744fa055a0c6675e8aaccc2550b131945e9e56f690bd17b794485b97a49a4844ade124e41cca42a76b44e726116e7916e545455ea269a5b545033ca502bd035c4c4aa660cf798998d0a076635eaded29712e4d494af526272952b4b94d8cba8e73069514725aa4d3e53c43d2d2949c5455a07f9de0c55cff73a3cd44ed6504fd3e7729c1ade07f9de0c9dd8e8f5d51c1c5c83bd24b924c1dc6937a053604529a34832b4419290ef4949ad53e2aa29955b8ccc2825052a8942a5c1dc899a692b55bb0420d3e2c35d2e7491921ecd43ba0e95498293474695d41cde14414c632d43a6c1ce223488365a7d7219626cd3694e46589b348c918d740cb29324eed11611c8a0a4d933556821c299be660d26f89a6c4dd36bb8a3d243b81ecb53737b19378998d6ecf)
(br 104
(k 8 15 0x449533317a053e235d4aae3330cb99a5c85a3e3266677bb89703ba6e2669c7eae2df5d0de69c7c5c55dbbcce6e34d2d2f425ef69ab2e8f31139658cba88b51473b0e215671baaf4518b1516c6cb94829aae3f070c95a8872669f5c899ae44d5732d113379472389a92ab943a6cab26839875255364e4318e63b14932cb52eb12664187939818e92494bad4ee0e6b90eeb125c29815c4bb1ae506524b3d46269f04188939cdec61fc19ca67399aad96cf)
(br 92
(k 8 13 0x11e4525451a1429af46147d2b88f27ccecb17a196e232cbd16e13b9865dc48fd24d610b2914f4aac333ae89530a4ad745eac3454488f8cb5ac4db09944cd1fbca54b536d344e52a4ce224cc89a669b28cd24cc9a9394a934137392b52a10e9b5a9a5a614c25a7b32912b75e89ba54b1a0d97312a22153b28abd07f51b2e5201b9bd5369a6e3f07041a3d1a19c3788e23e99d9cce7b4d8cb0cb41c2c199112aacb29ccd3e08229b4d6ec1033dcce634c3291c8b13332a222667b22cd2535b8569941cee64cc9b11292398a296b61299a48992941b2d3e1ec7955498aba4d454d163e149a2a6a65969343686529329a28874a9a45853b09349c285de664f2aaa48c65a0f28754a1536cf)
(br 86
(k 8 13 0xcf304bcaa45e6d2aeb245e59254d446492e26a4ab24cb83864a54b522699d9d824d49b9358f979d698ca6c4d9f390ea20460af2a942836a6ccc9031f5aca42a295a0832f52952f34519e113676082aa5d97515482ad12c11135d20e22582812f232d12a994d542d592152854493325e41854d152655b2d2e20c55db4cb0a9126c91b92d55ec62c66f4d8aeca6773711232d535526e2a73761cd20d254cb53b3323a9536597c4d9e2a45110254a14b52261d44e732b53689155d02035a5d9675014d264fe0cce8554d9c349262056a5a464a04a942d4d836104ad1c5566ea3d9467d5d264dc3a96a6919e4db04ab0c9a8864a4c69b4869df4abd9672958f8289d4506fa4ce6e95658a912665a5e349d434cd264ad4678cf55cee2a4b7a6ec94995765a56ba095b499ea90ca32cfa51d572fb518fb266b31)
(k 8 13 0x134650ab608675ba1430512111b4b0552848c142c6994f89902a3c7c2a6aa2c4b789b3e92950cf1525ab24a4b04fa1949aac4c106960ad4e251c305520a988a1c34e3f0751d937d0a960867864ad6ee5b9dc6616e670c9cb946859dc8608360aa4c91bdbc1bd47175b18b789d959e1bc53ee31199860a72bac4d338fcdd2b311564a57a0fac915265b28ab2f45590689aa6aa17a60e1441aa68a18288aa50904786749b255242d7a5896355d252a2bb294d475107548ea2a66a7d2241134728307be85569f339ba5662cb)))))
(br 132
(br 98
(k 8 14 0x6995d8646446aa4e511111cbd1441a47539a8c90692f3394459323246974aa9c12fb7d0d8267877149a88955263e3d918b6ac21dd23233c86348d2eb70f2348d1254e2525820d24d539444e371306fa1a371306c2182234d257149444d23d1824e51130895348de8a182510f627c127127238a3e7913e1e51a7708922871288f6cb111304a247d2710755c28da6973b3880fa711389ddcc834b3ca4c51ed610419e92c14448a2f2a7a93394466a693f868d8429cf68315d3fa8e9f518671dc1de4e930ce388d149994348f62e74b499e42287724da28d48acc50d4e4f428e7aa78381bd5c1a6f2c4d144a906a34289112e55d4f6f0b9da693458884bd4e7910a69029e462134912246429a46f4509325d961638398c468d20f631904f323539246587920e6953906a320e4484bcce8359a46c2bd)
(br 104
(k 8 13 0x711e4969439c896b2ec251eda20f39bd865b242cd9e83ab847ccf65aac65ac494a3e4ad3b67accfe6519609332e76c29fd6624624dc43ca455e157558ab09385c4a22cb2a832e0f9f1965794959a445344b63eb312eafb884ed9e49e3eb33f89db3ca4c7d575732d54518bd64458d5455b26de4453906d55aab4da9a5488947292c2b3e7241cb8d5c41d9f3927b11becd41b412995394443295e5ed34a68cb5e926ce32c88abcbd3a865aacbd9d82ae9723f0765aac23f233b92eaf083d26721031f88acc2563ebd1e85546544b2c25f0e0ef2f0ef1fbb91f202c908965b3eaeaf11a6460e47e9abd2a21d6021969a35a9edf6724f440c7e22b32b8ab29a20eb0b2c9232d3d88af51745)
(k 8 14 0xa49941975754d545f623351615eaaa2f45ec44c1a281fcca42c35c7f0a8510a668a9c7d835510a223556586513d32c4432a157a0818fd542ba358345a4a245e8915158207f8fb341e92f5969a01ea068b1f88af485859a0c8f8fb06d22aec2c2ca98911af0b1fa08659930b0c916d4db06564ec9dda6a63241bd365b86f59b068b1faa82c747bda56b2939c298d550a9648771529360848d0d4e1fcbd1474997ac159dbc326f658c47d2fb9a8f7b3f955644609677317b47488c15cc6072ac2d06af5317a648414ecb4d9c14566571368b60d167a95169214a0d35854a83fc7c55d2e55d673baa99212f559529726ab0acca2d359701)))
(br 156
(br 131
(br 98
(k 7 10 0x20495196408c94ad9c5cd3b499975d126167618fcd4a18b0b0a418f9262042975159a4c614831fec9e4664bce15024a84ece36d5e465a8b619ae0428c8230a49ceeba0f2649045a4b59dde50329043a8c935a87f0ff6d4dd66d1)
(br 74
(k 8 13 0x498c959596cf0cba7c2c3255a5889355c7c1b51e2086338832c73470c965864b2c93da8c926b3d0b6884d63e4d05ab3e768f9a46491f51ccacb5cdb4b7aca8591128ecb14fbe98b1a247df68f1fbd865aaf950cb85a8f850b16891f65a9cc42e50623f450d15c9fcca134ca8fe2cf1fa2aa47a1971f2168feb42a68e5f5458fe0466a3ed21a420d26d15a88f86953b348fcec636a62d5432a6fab7d4593492fa524cb28e691537d19ac929abeeb4c61a465aa47130a65552a2d2702144695a466b251f3d)
(k 8 11 0xb526ea283ab2cd49170a2d232ef3455486d1d434cd44d4d24ed1f94ad6da594b598ab49aada328468cb4507f5163f352691f2834515a1e48db69d44a6dab506353853a2da6653481975a63065a2ca596b90a648832d2239accb93f8671e4c39535588faaef6ab8b314765ae432ceab13f996ca0ff471562ad22127473fb3cab81a93448aae65b0c7e6a13f872da7f07f3ba6e21d06935a877594235974730b292c248d9634d23a4c7e8ad1)))
(br 136
(k 8 12 0x53ca7ae71f48c55d2aaeb3c5363e2d44d0b96496a9567b449b8934d69ec5352b9a9e1377306ba6d3d7248cb3d35a36d182ae94d33e9e55c47b3ee60b4c4e9f1f097a795729f13b9b3d2a48c91c7c4a95d6481ca556acf6888fa6c2d4d2102b309297b48cd4ed67a6dac32826b7b5aa4e9e25c6724d3713246a6966d162d24a796d157999575263e65b28d111f4dda2655a8a7df489a1655d4f998b6d5cabdc49baaf498fe5447d6e53d7b9bdd499957267374d9578fd952b310b7ad65be2749628aba8a98aa433cd2b507b5389bd344dd8291d24d698b252a59c24698df5675a9241d457a54a246aa448cd698b25a33d)
(br 133
(k 7 12 0x69a9c47d9e32d2f4f14d526c652432d3ec1a7c9c8f91f2464b8c560d24d21a636cc40b513a7d5a4db04974993113e47b0458d1f231522b6c29765d1c20972057d0d1f4ac8ca1895a7b3da22e2713441c55a33da2aedbc8f8a6ab43a95b7db8ae6da19e755143ca8ac5b0825d96c123ecf14332d9ea6d4e7a13668ad4609735759e24795a88c130b6906967982c945a54918962e4a34588ba2b169357)
(k 8 14 0x17bb797ba99a4a4aa677276b70b519ead2dcee27b230ea62877488b79dd6acf53e1c5a4b7cecb4d24d22b4d13b8b329cbda669765d9c3a8d7e0ea21621b55a1dd6acf4b8344c53599e931334f99ecb29a2b49f196b967a1c6794d689612d36d569dece1dc67a663bcec94cb56f4f276a68bdd3c4ce9fa75b94953f0e0b7cf8cfbdd3c3169ea4da42ccee53d36cf1f23e2349529a65b28569d48fa54524ca62926d21499e9498fa54c54894347c4f59a596e2b3e0e662535d47c3156f4925a2dd79a49dc935acdc27b855992d9897116d25eb356a631f30b3d3284c5933d2624c6e3332f71f262b4d94b48ad64949193c11829197d59dee3f854a8a734c56b044ce863052db79dc4c50e935a84b94f6f4f42ceca8fe1426d666359649de58b57))))
(br 150
(br 128
(k 8 14 0x5545bb14629e4659a22dd8b292ba5cda2b91726d1720db57b88b90f232d525c9eeab3105b832b456262d5c346c345249332cf45948174ca2adc52f276aa9241d55aa494924d14328752e2a2a6a65d0ccc5d44ce6ba9659b42e357aacc5521a4152654d985075a2aa55acd2520ea1d4cb610753290d52cb053a06522dcf2c5b4a5c4cd5219a6915aa9252549568a1561f56e2aaa488ac2b99a8a2ab42b4d32915aa90d2b91525cb2ccd3a8712922b511b491a691611c6d2792e6ae9119aae58ab3)
(br 136
(k 7 10 0x1331f413653ad4fa6926a2d535b0b144deca859715966619f610cb452662a859d950b26b3332ea5a2a9161678cfbba9a2a571c48abaeecf2c323cc86d2aac148cd62aab5155b7d5c0fb7517733f3335b0833f3335b6cceba55cb52576542c171ccdd4ea1947d5acce62b9)
(br 133
(k 7 12 0x1672ce14920eee8729f3e0b5a499c6593767c9d4c6094e4c4cf43d2c9486b5c8a2d84da52646172a4a7d83272d2918b9346a25bc18369b5d4e620b9a69fc26d6ac1a4d1c12cd222625d9761345521892b523aad443a833c5275b98af3044794e5d4833326543b3d5b615c867ae5452d228d162d26089492c518a5ca0c094925c92e9357)
(k 8 13 0x33420b14328aead4fa2af3111fc29999ad855a629a42dcc14c498e64b08da304306aa490ca3a9b63f692aa2e337989a110a5d66259d71b2ea433c3eb2eeb99b0ccd5a58499cd5a2a91673f96a34426d82c5a885ab4440b163f4916653a6e262cfb28cf2dc3f96b2f10a62d5ea214d6649ada427610da5258253e466b165666c2ad171ab8752d6a7318f8b55542155226ba915d67e64eaa695d4d6d22836716f4f16757c9d843a82f6ae75b8cc666b932e53ad660cb761e9e169b5d54b0a5f4f9b8c69fc3697262da4b5a98b5a48c69fcb685571f2fc9ccc2b561524125a2772f726b5199aa8cbb0985153555c94d62da6cf29))))
(br 147
(k 8 12 0x1334aea2b94f4a3a7b7517a28b49659555157262d8494851652c50d6b93d85ea9c398a741d8ca8ccc2bccb288faa344d342eb711625750b41aaa7a1735728e6eeaea714ec2abc2a54faeb2ec253c516af89534a2d86932302b4cecb498998b19eb2c31653494fb0459f0aaa8599a7458f8ad2d2c19e857682a2c2ca28d62d33b515031f17a658a935cf6c25a4bed74b1cac4a97345302b48b396764e76b334e8b1f302604c4d14aa2c658f02cb35cf69227b8b05ca1459b06937d05ad24d6525020b99db16bb610a4df45cd8706146aeb154f431166988712aa71a7451b95711669d14922cc95abb8b1a2ab3faa4b08659a2a9a2aba515619a8952c2d1a4a4ea20eb3750c5968745068d82ad345062b57216bc993bb1a7c8765d9c2d555a894359e8b49276519a61725ad27064dd3b10a5a90f49b1d765307)
(br 128
(k 8 15 0x1ed0a5bb142a2cd4aa246886525545668a29ad96a90ee5b8aaadc57d9e5e0fe3b979173992b8629e56f5d0f351ab8b0b148912a5f66a2b579a2aa4b9a8e58547a2937aeae6eeb310a35857a541455d46e95569a44d92a1d55aa96682e6ada29a425345554caa96585b9e58a0d2ad0ad54865aa432d532f15371aa955a29d41be3e578889e48895aa28adba9a59a9512944cd22bb613cb1566276ab214175526528a17244d5a95a8b241455ba14a2ab40d2b78f95f754ab35136931aba89baa695b48c0dc42bc854ada51264847d754a83ced58b53a88449726494129e9bb26ea95089ef6ae4b84dd267959b16ba2a31f4ec4ecdac90ad8f95d1b592c0895abac931da529a2d3455ea22af5d2af5164854b34069e5e9f7d4ded2336e2444d34dd57aea56ea2d24dee389534192932bd2a5c55d18dd6ab31)
(br 136
(k 8 12 0x4d4d62df792f26b4ab245452a59ca8895c0ae389a2a24171b4aa4fa0a9a9f6954996ca05eda4ca7914e898f2649f56a32f4f0cbcde962fa37a78c89e513b2da453e6e09be5e9f69b8abb754acc4b08b7304d64084acf4a88959e98d695e5120a8de52ab52f592c515759d3b1d6ba1d59a515124bc954ec4aac2c4d141e53b4ad75924c419663a91314ad74649375c67b4554b445868a1371f332b0c4ea22e34d2c34516d5872f513594f2aea783c9a2b5ccdc66216fbc913b0864a543ead6635715e518a91f50e5bd3ebab9)
(k 8 12 0x2538f3365cc172d1b8d950e18c4a9e52f770cf2e777a8aea28c9f04bb2d9ebbd96c3670c1b09614c4a7acf73498a3155a2a9d7a18aa2d858112ad108725e9f5565d1cb48c9a996f2475daa851d0a2555b550aaa559e60ae37d54ea22e4316bb7112ec1b0d5c5869a58565a8977a795532f512c34f8f8b2da498a54baa3ec0b066e544a7df4a78a8dde5f619a8d4b03552e4586ea586f2cd2fb512aa2de9bd5e6369b8853d3bb4d54abd0460867d555a94d445459e546ee2d2a0aa2cf304609ad720cf4bd6a2d49760dd4bad449d93b29875554b5609756565f6956d86ce4a45a5554b8c1ad3675de77612ee2cf559485c52ecb2cebbceec32f131b282a597412f34dbbcdc59afa2dc3b94f6f5dd3b988752d22b45eae4eb55172b5b0d5ebb13))))))))
(br 98
(br 92
(br 96
(k 8 11 0x6584663f6f232679c8891971928b1199acc2f9113785f1bc21e5f46d1c8e1475747a8d0de1e4b281839372825c4b89ad5d9ba0e5168e8d338811114a95d51d0a832264cc674b49a3493348440c3d0a795ba6c4491a2d489a342cd6e8396e7602d3a8b31cc0dd6e5b26a049b9133498b24e5326a365a266418b6b7073b283d99cdc5449b07888750b64d10222a2428f853f93316cce950ce08eda0a27f2264cca667a0a35969f)
(br 90
(k 7 11 0x29d49053dbe73110a799a1467a0e1cd3e41d362cd49136851079cc46c6671216654e5196911b3934883a6c40aba90a9d0a137398f9e43f90219cf64ac21c1c48e565ac2d9667983a354e2e641cb73b20e41ccf114f8b306792c1d360853cc1c48c7f1151d448c9230e842e472b4651a0fc8524687518b34d8464b629d514ce22b30fa2265b46b3d3f2d)
(k 8 11 0x19c1f69b2d25aa30fa4094f41cc6226268b0a35e98520f5d0a1a2d4e5748b5196c5bd36635171f9c80b25ba6a468d065918cfa764967a2c204cf2cc9a21c26add169b15751e4612f49e32a3a0d66a3969e422e8622e46546661cc8f99c4499e236a3334d95d0875124e8b5188b5cd2b2ae1e48b91c1c839163c88b20f51aea8c45aa222d51a190733a6e422331320c9582c9067b10ccb230b29585924641a2ccacf1732c95d4190b91a8c6a4b20b28725eb7c78a296682282631ec18e8e8714e51c34d756e830d22423d16453a2cea7930a90945a0818a93a75ceba8d67a6e5a85)))
(br 148
(br 64
(k 8 14 0x5fa334b26d614e52222644d3331adc49a9d0a5aa5c10a1f56a9f11334b33428935aa9cf617a0b24309b12d2c9942a6342adc26f4a4bf16a7121a484650ab09193ee2e5ab54bd3424d1f2c65345596c656a4e4a2a736354522b30a1c9c29e8721428ad29cb1aa2b34896113e850b34f8c790d26b092542cec49c7d6b0707142845a0c914d8a590abf5a8b0a443b996391221d42aa471e52e8e931229b5991919663d475fa4c41cde9b568551662cf162525a1556e0e56bad25a114555986b20d6a2d25a5993496839a8e41d264f4af1649ca6167968942145b2d677ad1cab53ec1)
(br 36
(k 8 14 0x11449845a455abd13b4297a2b64e146799bc8422c2147996e2c626aab0c26ba53c4deca07b37b5a5f554f6422c2852128926e21361539e499a6e65a457a9715d2d4f225a90e24968833c9935d42851af522097cb7168517a0bdb4a432dc59e4465455ea452e494a2a445e8b7aaa8ba4c85134d13b47d2225a3292d3ce9c3ca250a1062c92d31a152e1e549165212129993344cb64868a915384b9e41873b92d2e293214fa1444c73c993344cb691588594845455d514ce915684b92648b448cac35d2a22165b495ab3c19745488933455d5a94354450e8a912bab59381e526b50d1c2a467226e851162c485c3af4cb9083ca8c9097ab10b29083ca157aa784c1c2b49f1623114b9d87996876ba122b713648ad49689187ac6920eeb70c192293aaab415db4a270a32eaa0ba892452da4ac642c1)
(br 50
(k 8 12 0x48562711214484dcb449c8424e425357a97589e49c8a7848aa11665d344ee43092a6b18be2d23d4b96739d291f121bc9a339093144ce45ab68a9129229e4e5a50f665162930fb1843cf2b4a5cc28b1a4b3e5a107c2a9c53af6121c497de412f9da7b0a109b29874273a97aaa24c491243d2f4d12d5694e26e4b69f135bb3ca98a7a1c1e42850973889347cc948841ccf14526912c824ef29dc84f21a33b526c62cc3e8f34d1a2a48f22174942b3e5ab5)
(br 43
(br 72
(k 7 10 0x1455a41670a515a35321242539cca975d09bb3caee16deb6849d3cb6a7ba529eaee16d3212da212a29670a68c7c44d2e5688b25d6e10697213075190959af4b08a2b054dae825d6ecf162c1878a5decc3a6f6d0c19bdbe4349)
(k 8 12 0x24cfe458714bac44baca92a244852e28c51c851220e44a8c839669303d5ea5d62790bf1e850513215681d52483c8566484b7044c8526ad02ac84e2505122428949ac52e1347512138ab4ae82ac3e9207b550ab4190a253ec120e21d4625a751f53e4b855059a6cb4c1059876ba64579909e526b529a4260e58d2d4270a0a383c2434913455e82252e162894fb06923040d6b14b84d4f9463112d426d24268a5a84be0c1a53f4187874224794b83ccb69a1a50983af6ba14d5194f8900f512b14f9075390751d742f20ab65aae2c5344ab49d93b978a0e14c5ab66e61c60a5e44e9a3962c8727697a8709a78a9cdd4383a5e4285))
(k 8 13 0x12e891461c52eb111226c49912a317a97589e41f41d12d3fd2441c9f4985d1d52f21588c5d742c4e224d132156b048394526f2121d5a4d877165348b290ab53e12144d3456c1d46850b384a9a9c84bac460e947a0ad33d4422642c10d62f68f0942859e3c608ad0eeb1c78b30851befead2c756cb243491092136b4e73264ceeba282288eab30bd2c883304d228ab68a9120e8f8a6d9e5a09b3c9221dae84890734d452d68838a149bcb53b90867a7c9725a679827f09f3eace92b5)))))
(br 155
(br 43
(k 8 13 0x4993e8913e5954f070b7449139ca5c87838853c4d0742d964228d5747e7216b0f107b2c8483841d2765aba3f39cc9e428a516d29741c514a4d76decf8787732c4f5225ac46736315a5953d908484e2b09e4106b78782a6c1a5eab6520f3d90a26d22ca44e7b211633b842a5cb144c3e9258c7909727ca9a4e0f81014da48d9ec4e72c116627d821669329eb0a5cf228f0f068a8d1a146b742c0692068e16ca8fc4e732d)
(k 8 11 0x890b549c1c449139ca5c55642126cd2422c6723db893934893b3412685b2c8429cab39c39e4067a4da59a1223d0b3489a67227c44848c46729713342939488f44ed222f50b41a2d8c4283b2f4f20493ead44b99e85a48979ccb45992d4281dc699cd8d2d5a844da54916a44cb7396084189f49b0449849b05670793a0427b2149a2626ca30b54d89351d33519214e567993c899da4679464b96999b3425e8e678325691ec46674509165a2339b18b3136519e4a38b180d24588b12b59a5856b3996827a8990da449ce4a493359939266b31ec4416b399e82d6733d2a8a4cf53344c4d8273))
(br 162
(br 64
(k 8 12 0xa3a7d2f13e49cec608c9526a32120e68853c1cd1b18b314b1cc4dc589155e778160ce425c24e2561306921672b8ccb44b95a24d4e1662ccab6329264d452225c41e76a48a49dcab63544216932d5a859aab3b494276aea452b8ca5405a590922ca5d6a465674960afc50e0e2d307a885356719968932dc0f648c6526b30cb2fd26ad272a498351d338ca7d8327037934836084da0d2e20d3e04de0c918cb04336aa89569490498c92304b19aaa1431a454e8b)
(br 50
(k 7 11 0x66a3464a1429e321a3394b85767a4420d6e890c0a9d1a2b59a29c56c3ca4c850a33d2250c5395acd15a2496590a1467a47328b196a394933c33e933b4ce1e14e8d2d40c6554b966919cd8c428624c285a489aad48d12e858ccb42228929211a254f6721271f88a456624634a2c6106eaaa141d47e1d48b249354872e16521aaa454f09)
(k 8 11 0x1dca397e462452ea312e14751c24a8a5acd12e24f2b5053ec14695107f25cc3091273d91ac14a89dd1c3488933d444688d5ac46b46724bd3d47e23090b65253e0a37346b0522b309f25d2d418599289f1829b42834a0d250c1248d3494688319f491060d28da4b05222fd510d216669326a2552561a522670599c96718d3349e32c14aad42cd7a96896a3f19d188fc66fe24c18e7371139abd74bd92907193971344698c46a32234a3d048b3185e8aa51cb289aae2c4b9554f51fc2a5a2ef334988d964b602ad)))
(br 169
(br 64
(k 8 13 0x83a4b043063e2d4c1a8cec203513c9920cd809e6d3331336085edb4aae44f2334429e6f220ec8d4555648c115560af78742cb5a2751a4c844ee261049726ca73c84d2174d044d555aafd2e4d89b4fb0442ac226c85a7d826913626c9fc99132dc9f2d926932d111608c98386094987a4cb31824db58b327649a929129283949a6ad5a229c2c9074dde4bf85ac1d4f610a713b49ad60f253c8a6d445690c0735fa5d6a5b94e29c8617f512ce345998560a6e2739)
(k 8 13 0x83390471fe72bf048a4cb25fd4944e7297077609478392e9b0304fe915f844f2ea38913b9214e60ebf498c133c4263f072ba774d82e9dc248c1449139c880e4c754e5793cafc2ea6d2eb112124289da5122a222517216480932ca5eaf139cab442507328931dd2e19283a14c15689cc1c969935521e4392f135aa7c3cad2149608f35741e420d34996825eaf1328f079c84a92e5b13e5552a4ed554b9fc51c4e6de9716f4be947a51c3ca5f1a28f61aea4612b3))
(k 7 11 0x60a0ea898ec60beb549cec27c5690b4fd75822b59a1e4aead2c15456b270b4b36c649c2cece326ba5aafea2234aaace85da49295d93c6583330599e4254889f1d58209a25304aba7679ae8b32b59a0ce608f3190a73cc1d6b392a2a78419669726ca73c90b9c860c2e9212e8512e524a759ad4c587bc89961371fa4b06332d))))))
(br 90
(br 133
(br 92
(k 7 11 0x27c4fc9c429791852936856a6c4a861ccd1e6291a1c1ad525794606d34a1c21c1d36106c14f9d4839511652a0fc692154604447a8f90d7e874d860cb452e0f114f9fc439074fb3c96a3e9183aa4ebf3d8419112150ed38381af0641cada892d2bcea8d1a652c2d90aadab92d8fa1d9ea7)
(k 8 14 0x3b9392ba4c4e506579074fb444e52a3a96911398a4b3909c8f6ca256a34949afca38878392e25d064cc99b24bf3da9c57883964b14f898a4d3956892ce451e62d125a41e7220f31b4b046090749b253673067182934a8c8a5418e728cc955a2fc649a65fa54838c930339928c12fe32ad4094919ab3a9cbc8ba9b6324f5394654ead16ba4895acf19526f2524c24e67a9523252567c096734c3aa7b6331875aac94cb450651f52619492a267d0999ec86319c52e097588ea6498271126649827d07d609cc9890792907649953649c93c1d4e09b52d2630467de51942d952d13659d5349c7d5a1b5311674fb3c526429cc1da329))
(br 103
(br 92
(k 7 11 0xca48ee32b0d3472325683c98e660b68396c7c2d94390c1c55841cb7832cd4e579131a289dcc1e6da44d0fb993343e4a25a880d6a94855a1e60e8ca9cea8d0f64e4398ce1ac4b51033c7cd2429855621d5e950673a8fe1479a9d49bc4e5a4944be266730441cfe0e679b9a4b3b11341843ab4a59f4760ea89d9551b9cb4d2087999d44b4fa10f774bceb650f21d47a4cc21ec32d3ed462221d5e9f)
(br 104
(k 8 12 0x939cc1c3b8694bc3c2369241824632611a52a05e6ceb29863295524cb4504b52e07d38af4b47616331243792a8af4e4baa5a578ec1dd3e4b954e612d03e9c9695e3b24264a72552bcdc2b4e219c7703b34cb4fa2eb3305534c3c15332dd65b134b92d0eca914d5d4ba8b713969f52619c2ccab3b2731f2bd232904ad9eea24caf9c85f20e5a24c2864349ce60e24408396d949981f4e1d81ce769520caa698789724c9ca541f5264d51f4a9844acf622ab)
(k 8 12 0x5d67296aac4989324632650675bd3e711221dd114f92615719969f45153788975516322de732321b8c63caae72950fa4a84ace60e2727125a7d1338c95e5212ab8c452d48496a432908fa563345328309944a90b2b091388fb3d025267349c673070a3cee664ec88a3f33ba8b7dc65b1955a9c44e722269f12a8988788476936483086329e6a1852b190da419394652a73a29a7090c4eeaa90834f926c90762ca9f24d9244c89c7e727321e579b9390c62549364c3c19e3e29c9d99d2610693608419865b1955832c3d39193b3cb42bd2e0cb6721f534988510a970591d889d9e3292a4f326d069c782da5c92a14caa914b216ca496760d31996d7420e9334e85b692daac8652ad)))
(br 88
(k 8 11 0x2627109cd1e0ed30ee83b040b292a5ce2524fa0690ba59a8ce52abf12612e49a493141e72d112634e7a4f4126d39ec1cca4c44e64ad33042a5399290707dd3a4b31699953624c9b2a483a9b492462566283ce5a3370938388ca4c32a5d7a16f838927114783a6265125248fac14d8651073d9314b9c498816e8e83a4cae0b693399f57e4c428d2e49c1da32915e494ca3887d1c5820b2166df1920ebd539392632d2472725a9ca5c25e630f23e3c895a8c1da2ab)
(br 83
(k 8 12 0x137064cdd2b392924c52a26d731f2c619cca558fa92855a5464c9455a6f31246988326ae872dae4c62467558412b79a695154cabd764725137308eb313cccc4b4ada6a62535494b4a9a9290cf43492b33099cbe9a98ca4ca263612a656cb498ca4075aed86af334092f0f648d1a438d396c7c908ab9a66259ccd73132721d65a1a6b31793493149ce68e5944b87934d667599858d9a968614f6676f558524d3394b41d67296c7c91967335c93d26a9989c9d4698e53d5989db2f6391d1c4ed33918969a663555671fa281c57ab31632ce4f4d4c653190329573d4a887204254ad6488769d1c329573d1b85589b21d731f3c93b948aa8be9f6ee1665217b755455613750cbebedd443926d332cf64224cb3296d305ea4787339a612667126d30c92f4ce6995e6e0bd33ded573d17ba189dd7549b1ca64f07)
(br 73
(k 8 12 0x26e5b13673145a5c642cec25257ba29512ac2eeb39dd160f271666895a2336904ab46334d1a668c1e8a345139b851e778312a732637b55ce4bdaa620ca99dda641c494cf3705def73141da6732ad36293530eb455fc3c4657e689192fc2fd82aaab64a2cc43afe26254d143c3c9a2879cea6232d10b3329732ef1956c946896627b192058295a288cacc51632d110e598c156c9451d57989669555833c94a69829ca62ad131486ef130fa13132c95360c3314f52a27c2baf64e6a73113164ddda3119bccc699665f87934cb31673cafc1b549698b0cb47959c64ca1e43bb048c82909740d1c49d065760acc1838d2f4b32fa2643e4abf3e8af4c42a8cf0724abf28a8ca6247e0ed325a298b3eb42a98392d74da1adc1c95025556d90b055a4c41066d93d34b3a63131462198d2f4ce49d2169c1da329)
(k 6 9 0xb92cc545721666968aac465662cda29126243c54a7b4503da050a0ce871ecb6b95f8a29727b057147a899cb6173391fa05669519219d4910e951a725a28e60b397a0e7b21d720b3a399d0721d569b))))))
(br 102
(br 85
(br 128
(k 7 11 0x504654b969a3cecb4c7c51895b4cbc556d204556da42b6d2cf428b092b8ca341770a268cf32aa68b2d192254255522c37128b6757633770a9554ca5750a29d2b694b8a726f251924dc531b4f295989190f3250a9a88933ca556733)
(k 8 12 0x8d16691122424cb20e598b34daa64a6510a4d5227109b59859b2d1a48b4493916b9aa6988bda3240ab58249d530939fcae26d2733ded661c4988f264a54d112a3055b0f27b1999a4c6592325a618c817b5792a34bda56122468b10a490658c9fc22d519ca463e193250c31999822cd238933516328d11695119bdac641c5f45a467aa7084887c24e28d2a64a28b3d26a32a463211f491933d14e54567072bab3a7b1924a123819e8af8cccc3cc3d2a0918fce42c64dbc842b26cb0f25abc8c19ec655acf0fe175a2344f25250926624e1f19388689e4478f2711a214f190b34792ed138919569566a1e48488f2363e99b44ad2124692229cf3190f225c4792da223d5b653293351c99922a715d25a99cd632ad42826ca2a184249254a3487a3cca4b27226e1e4e499d8632591618cab64ab1))
(br 71
(br 128
(k 6 9 0x33c496aeb312e15d92acd6fa38b3143b2dbc59d4eaf3b1539d8b395c7c5143894d2ad55661345519552534ab9e4989c42c9d4852d233c89a5eae655888128b1919ea2aa55b2d)
(br 143
(k 7 11 0x13d596de95494205662055e29d17452ae41d8755ec3352f251e7ab2846c1eae41c83d3c2a60f57b09070ae37d5ede2cccf05a67a95a4895abc4e6f7b034d4d5756858da43ad16332d2fe4654e21525a48b5d2cb990357bd82ee57accaf5713d4ad67072320eab34aa9ede194a3cf42af739ec940eab33fb4459883a8eb33f8338eab353a56a7092625dd3b608c12c59630460ab460ac5370f)
(k 8 11 0xb34ec4a9671108954d6f84af4448a9c4e722e72b0b32a92f3b84d5c5684a95a579ccdc1669d9a60e968968a94b4d249acc9292a4f519b7889466c2bd84d1c4b9253444c6aa56c4eae5be0e544c117aa4c1c8c9752bccb3912e5be0e5bceb099e8a4c1d2d0ca42860acea61a36f3ac246588d12d8ca5d470fa3ac424a8c9dd62254b1a2631ac54e1532512da396248c6414ea4994752a72584a2426e6f2774b3492695599370d3216af0712646677390b2cded28ccb55acf)))
(br 64
(k 8 11 0x3ca55253445deae3066f130d33055b0f0928c13ba6c556124e68a9559856cc444c64c955ac12661dc574e6224949dd4e12b349854acca8ccc2dc9b60c3c12b2baa92fa69559284eeab25b0c25131f0cb44868d3d57579554e48918251e6293568578af44c942be4a9b3443053630526123aaaa4ea151aa9d512adb0857865548af4dc94644cbb08226aa64d453992ab68b0b2baa98bcd453729a534b8abeba536a3619282573a42da6aa2c657da4648d32bed257a28b32b44b87559aa65a15592acc2cd1a54d861301)
(br 155
(br 50
(k 8 12 0x9387ac458cd359936898526eea92461ee0eb585589ce456c854f3d12d598575794d12b31153252c6bd857c194dbbc4d4e1a37114d68a62aac4d63332ce127651661554e959c93196859a629312a4c4b349ce62209b49cc40ceb74da261f1f0955b91f1dd625784f52a5c627334854e47d114852d5980da7749b24a956b3c9ea8a888bade4c9a697198971034a5c89539454daa423ed35695e95b485396349037dc536126a726d9e04934962a715e9b0eaad4baa65b01)
(k 8 12 0x12ead2bc0d244ab5271f041e7295598226eaa09bc449d46994189a4d5acf0b329abbabe670108d24c999556893956a5caa12144da5393a851ab50ab10ad879635383aa0f214e49089544e72a79e8b8a8c9712f1313d4a8892b49589a9c4a8850b3cd982958984a92daeab61e93998b312aa72d22567299c4c1829a9bc36b4d5a5bc3e3e1074f672950b34cd2a48512a7057ce52a34d221cc43e7696c4d2ead678c0abc2554e25567790a29b4954c55ac91715155a16679079bbabd2b6915a28a8da4cb60257))
(br 162
(k 8 12 0x11268877112974dabc0699ca559e11946cce02b304488d0e15e952322bd120dc6334a5c9b67887a66bfacf4709512632349131f49ab44484499d0a10a6928e90a251612a67a9c116899292553af55212f010854488b48a6c9199e08b34a5434c694aaa4d62cf19a3a9d6e091dcc9753a3453867a9e0268aa499854b2c93a9e165a6028923e8582260369169bd977b3c666648e729557867b4c47da22733d5252b1113d34853308751852a23f7534d222bd13195989716759c7c4ba0ea71795861e256b3a5632cf272664bca3e958c9930b0954644ced2a94b8a967c055a65)
(k 7 9 0x9da5c49b2c4b91a3a90925c7732a6c4a8752c48fa55a21627725e974dabc89a0210790d5490da51233cb88d29312644d2eb19c83ba8e87a4d92ad21246825e128d8084a9d41dd364aa359e1013aa442b484d55252a96f4cd47329013aa5d62b3))))))
(br 86
(br 96
(br 133
(k 8 12 0xb94644091e5856d9494749d732d15315e520e4692af134784b4729f1528d5cdd412146d45415c899b244bcb65243d33095758c95743d2d064ca44a326a22a70f55e5b651333991e5cdd6c28517b41d579c8c911e98ce6a60eb390de4f91b755ca545c94724ea39b424c4b1fd5e724e4c92a65cd1c9c9732799953139a98c493e0e1f25322659394a8648e6cb047d5cae15e8d27e4eb9b0865d1d334acb2a675d12a5cd9e322c6a8dcc42b3c46a327527a3128eb3a3e08d3ace6ae4b1024b82bce6ae93e0e4b45)
(br 103
(k 7 10 0x47873b39dc9488fa7a5c8f92a9089747e661333ae9e5b3715da38910b98fd16ce5965a039b2ebb4712e2e473126ab338733bd9e671906d478a99ccb90733b9268f4a893929252e450eceaec668a24c0e73747847d550a2a73749d5ccb90c1c899694e52e137429214b95e521bc0a667469069f5c96724a494db9912620ec620ea785126a9c85570f)
(br 88
(k 7 10 0x23c8502f48355428734aa24478479d4d22546b4db25047d1cb0c7e4b414b4b33910fb78aea14586672555c642457a12e712264212d9097a972428f3a8b09a40bd208aa15aa899d763289429331815d61ebd2828c9b64b29)
(k 8 12 0x5e90b5510a0db434f9231908524ec5c1eab2113e2152e2d23512fa18cccc49f062157a54e7617b7517a54a1462ec68985399d9d2165c3c55529465662f7270e659957670ef13998a9aae1f1f2321679dd142eec9d16f719938a2a3d1308b558e76708f3aa277b9c8672ac216c2169aadde6f7b15164961b4d4e1e125b09253687719ece60555a9a04298da19ea60de339b6ceab1579293d0ea2bdd4c1d566f1315d3a95d59c1dece9e9ce8a59c92d15571999820d7a36c64548aea44ba9c57a1bd4b90d5451e66089b3d14b3a828c9b450519369570725242baaba5a41270755288715b561968bd12736dec28e6d99d763275102b3846523274871609b15e1f4708999c5787cdc8cc9ca61927149430b7513bc2da52d87d84b3893d76eb1936a165293))))
(br 84
(br 92
(k 8 12 0x25b010439a54e5125a043578af2fcea87030a2cafa2a9e17232724e44fd14ca4e51a0c68b1278fb4cbd53c1c418630a2914486aa752da2c9299d4e16d5e13f071164f99d96117130bd2354e5a485c8516632869182f50f0b908a285796d2a879990d7e8913623405b92a1d4e4d90ea209f23cb73b08d5391347c7c14d1acb3389d96c6b26c8f698ab886874055e0a746891933aaa265b439d40de41a886f9488d2aea0a1c5a4737580a165acf)
(k 8 13 0x144ea40428d550a890d22cb5d87cc4aa9399292534a8b070aa3254192821f2dc2d852542b3c598979992325c9ec1d4e50434d21133484eb2d89dd59e19f2d80849c1c4857542b3c13e49a159e530cf9692d20c0dc5796d2e75ba890a5acf429a48092d2159f2f948b0963a0b3c338bd32e5221422ef2cb17793af54e67c1c494cbb085799c4957a9708b5e92ea791853af45e6eab1b2e0e242a0de46594f6167c2c2365abc8752fccbb480e6ea8567c068a650932ceca202b3094a165314f2faea5b553a8aac2d07428854e443c91a6333aa88396644b2c59aa6bf4690764d764a167791968949429e17610c991a0e8b0bcc1d4e2cd12bfa2a0420e515386d41cb34984ee0e6f12ac96792926ecf17a9499f0712e17aa7838a2a9eaf0b908cf0aba5ccf53c2c4b893598ab9559f0196831afc4a57a9314798c2e1e8f))
(br 72
(k 8 14 0x1ad84beaa695202404a2851692ad2a0839561eabaaa24b0883a16ab290b323294c1d261a665c1d4e24c9507343956cb0af428b342d2abd448319664493b94c04203352ef678f95559caa53ec640577698852049196653d9e6557c666632c1a7195e9071292aaa29765a4c8c833c652965b3c2ba5e8a45e946aa2f4b9d76328987d14a8a6a64579067ddc6588f3bac4558a285bcd551233a32dd49ed140b12a8a57a15697eac5d4525a57544e75975594c848c8b136919ae833cda59c28a091f8cde46797b8f95e8fba8b1058a3ec35311e1a519bcaae6a32c08dba9948b155969312e83a9c4a9a2b085507226a553d8cb3e8b39)
(br 66
(br 144
(k 7 10 0x5d68255e8b230cecf10b458cba8c1c678cf5454d25aa6e1419e0e2a7755959e69948a7c8c5456285c1c2bcabcb616cf5c80cf2983a4c19caf2e4c2544b2cf64db432d5699a1632d5119caf678cf26651b48a2c2c42c2a89157a195e3385996b3d7242c164aba26a2cf6482f61f690e262d12a6a5c54e1ecf24e28d53c594543c1e5355)
(k 8 13 0x4a4a0c2c2cf1f175ccca63247caeca6d28914f85c8c659a6173518585e997552cf1994c1ca8a5248eaa4a64a2e6b2ae6c20cab9324575922761b6c2c9b4a2444a5297808ba99c24d7eaf0d3a38808c265bba5c58d7a9a8afaec8e33331194092e464c9196972324ed5394c1d2658c5cc9c266bdb49cc28993531692f652b1d751260d6334d290d34d6c2a895c94957b3a6b751293393bb192969aa34167c3c21e49c2a024a4b12bac2c0572317695142c57b6710f20258da6cb5d8c8a8ae64617f01058af51e202cb55c641b492464c21676157e6d232bd2aa348c29b5635db4ca52e06dc2d840df61aec04baa022c86db3825d626d0412a6b4d8501369a459c2961058da487dd6c269aeca41693ac0454e028f3683a8b09d51e6dc28404926316980ac231037c051e6dae83aa6c55e028f9aae59f2d))
(k 8 14 0x4dc9ed4c54ce633d1e69107a9ca467ae4ba8cf469319685cd5c67d4caf2528b27a62d3d94a5ccb6514e4e4b95899f350ca6892932c5399265c2e7b452524e52928855e273d089da65222d72107688ab98a4ccf64996ca24ccf0c932e7b0ba28b127a4b95ecf9a8b142c33c9243ec233eda80ca4c996995ae31915e169a6c0516b9094d1c2ce53533985e97e679a51e23d3111e57b3d720bf80da415e0ca06322028f34acc47d1e5e8cb9c89baaf715c88f2e633311619ca320d28f2bd72cfb29d412ebf33e020af679d42bd9f015c82fccfb3c06520bd94e44b93222eacfccc0451e032b8cd149c84795ecf5c85157f015a4a2acc2c52ecf8ccd65a6d)))))
(br 83
(k 8 13 0x60c22d26a1a244594785c8c91a3e94c1c8c895155d2a26d24969a4648ce045ee335591ccca28a4ae6464a42c3754d5736917722d1222d734583854ccb255a4928b8c96232315d92cc666a9152444650caa925ea28c3c2caaa5628b555fd4646855c83aa661d547554d49492934a53473474ba16332d28a222655485568b0b4a50a25375017d16579968a8906924820f4b88d1512a99e81e4cb4d0f271988a312983a2c328ea792a44bc89a68abc2e464a60e855cc844791fa290a444a391e854a94d12eb0dd41948fba9d5352ea1268a2c2493aa24164aa959e85992b4725e83ca42160e254f2558bcd4c91d859357252a30254688d2152a25c5e68f07324b8ace51ec7a532d164a16524da451e4a11ea342d84041d233498d1665204328754b95e892494716348e8e8f42d163309)
(br 88
(k 8 13 0x4a43b8c11826f9b83066e839be529310794a8c878912264e4260e1133724284c1cdeab21e2a70b18257ab91943e8e25a44d830f9ba3c24aab1298cccd8214d1c4f260c665a2627d0c13aa26422544652e4ad3423d2ac12532584acc5261e4b4858af2127a2a6624263210b094adbd614790912223d1c4588eb0c9c12b6f84c1d564f53155425b55b0931ba9d48549652bf0793283c9c54920ea6ca64225ccb2544b92b4d84b4411ea33a92342841d0aab15d42a8e42b9)
(br 133
(k 8 11 0x4856932a24ce4786742431f293a9f4928813a82f99d0932a252ecb10725e8a49432ca4fa01ee8b5191a1d7241c971027d0868383da1d0745ae4ea2e4898b913e1c87810d0eb93a88f19c9732dc42e5161254ba2c6731817d2e6510eb921d1512bf1b729a516ee8712a97a78494cb454a64e224752ae8f24484a55a212134e9e226ae87035c8d53275cabc2568a41c97949a246484a3d4520e4bca40868151d0e2434f51e622632183ae4eaa3)
(br 73
(k 8 12 0xbf45022ccb452f851e8a6533a24514da4492a9890921d275fabc32e7649d16306f6116bdc26e612d255a30943ea6ab06723c339572ba06124244785ec6f33a546f4524a6d6094542522b323222457583195584b8ce895487904bdde8b1910a2269a98aad7e4644ad35316884dd45c4ad289a2428e75609563068b1959ccc41cde4b84b883924de33aa2c1cca895483ed54549940e2c18ca1484c955625b191250ae43a269a9888b83aad7e42484a2caf1d5a24652127709212af07d2a86f28e813ab043aa456729)
(k 8 11 0x7559a444965e68835921424c6bf5b81d472c10eb2124b0959a5ca68cb6096520fa31166f27b09328b30f3099292512ecb11641e42b942aac928b1d2483c94c68982ad0a0ad544948a4950b41195962bb0f5a490a8a92c1d72a90e6079339cd22514609233317e0da8159c255e2544a835abc5fa2d0b4520e2667d2b92559b04a9822e8a65255a212a9296930757a4c8d7e4944aa4567095596910a45aa2ab2bc1bc37a2e0e1948f33b2c5a66628a2af4592c264689afd531f))))))))))
(br 146
(br 132
(br 98
(br 148
(k 8 13 0x6d4d4284db3d03c90128ac495a945288a891622fe79188bf22a84ba0f2a722428e7643d960c93cd85b2a53e93b5f44b84fd64932fe0ea136d744ad0f3c883c3d4214252a2c8564af44fcda9a935147509b6da4ac9fcd67a28452e1e659459d825d7ea16c974658add2ccb8781e6c2a56c9f49d8a527651be82fd2ba3a0e4d33d426dae8a7294a10d995883a8cd9a394741e1e790a79f88528e0ec95e95ca39479aa7e4d4509b6da0509b6c7359e8a10971456213651cad4a5d20e4daf6878a56c9f42890720e4d09f83a6d426dae8529614ad4679146c912e5649351a857a73)
(k 8 11 0x12320e4d2033f5fa8431ab60c626c2d47918319fa8c5e92a049519a44b98426936c146acc58e8e203572f58923495a7e762cc33c9bab90b28f3f28f77c3a3f739795723e7b17b0b0cc5197e4d2aecf91a945e83ba5c25cea9b1075092e9f5881062c9dd2f572169d8abced2f459074bb2c969073d8a3b06569f19a969073d94741e5607e771b233c861747e97aba6d4a33c675ec3fa3451d1a11b073fa7c2d947468f2951473ca6cad93fa3a5d6753))
(br 94
(br 148
(k 8 13 0x59b66caba8871b363ae95114f5d20ea419e8e36657a514a4ad0f2ccda4fd0b910d95f83cb654ec90a929e8ab2887a5745858978db470ada5f475fc3cf28927e57e8e51cda14ec92565868f4b0baa5d662c3752fa8553d8db228ea5afe1e2c78534210429d0ba12cdb4b1de4b18b1de7124ae177d14e29ef2c9a29941e483aa68e0eb47368c9107a3a5654947369d54606545b244be8e959b429d924ee56a9a29450b3c7e8a126bfa3d6c25c42296a3afd2651d134d11fa28b1a3c1e1ea1)
(br 162
(k 8 12 0x20e4fe5f2b2e6b19970cac8cfc8fbb8b198cb1d5cb9ac75317d10ddd1a41c8f4fc2c663839639f9a4104c62c6672b8338ea6334dde7613f5dee65f97d1c9d8284928b091cfccaa9538a12e68987841d233290a27f232c25092516a72eea99674fe7697a268f1f04ab250a5782b84ba24953488112a529ce5f4759832c8c069b1a0410a2c48cd297a14cf4725e518654650b2b09fa468b32830ac28b5283da049fa468b4ab254ed902ca547521fad268095124aa9cc64b4a152834d4aa139854a9c5f95e50831a240de8e9753e5c538bf29efa50850e2561053d1cb66cde592a532848d935f0a9c7d9252e1f771924ad4e10ed350d5c5197e2a4195068553d1d1f0b)
(k 8 13 0x34abaa92141d6ba42924219661d6ba42a8c51eaf1f0a38429946ea7ab8a129d470b097d1c51cad6606734a5f4710b2b0fa0f4cac953b64ab84ee7a05b46c8e8f5713f58c46c8e8ea353856d425c55b53d5e162b622632546699da9c0d33b958b2afa69a3acdb28f085192495384ba9c91897a0497a954e4ac815999495a25b221e8910a90a9c329121948934b6490a1eb1be89321eb10328731e52a67a3b644ae423244fd929582b99e8e65225b2a7c5aac27b0b6492b0755881e4e69524c33a7e9723db3475995743c87a4c65c2c878973aac5424acc9083a38dd2112f10641a38851e6560979ed2a7922d92d9123a38c919a651231996651c37419a43a99295ab8839046520f2b9093b1935b0792c992956ca3c6488525c6e1952b908a39639583ca9592656caad4f53)))
(br 102
(br 169
(k 8 13 0x324969959e9b2024b83ba4d9625c4bc0536b10abc2e5664abc1fd2a27701469472ae55e5f010ae80ab68f867a3b6446b3d4a2770158acc5295e33c64aa44babc8099eb74d8364cf95992af508cfd1c9589333906cf1065543ca84d9a9656d92560fea5ab855d4296a953f0a16c93b3f9e65f0159a0464a563263e6c8932c42ae4b589e4c915e43d62a19a94b4fc52d7c5385b24ebf8714e80ddc61cfe6cc1c12e56152cf648b324c5888d59abecf12b59a9e03579d95119e2937b55d4f4747e468f091b65068083668e671b32b0956ca0c4ee5f01598d92c51120e33eaf3b32e8fcbd36545635dc589595449de15b222d9f5712648db287163075087925c37123a38b1a866a5448d2c9fc332a49954a256711952c995421a40ca795995d2ad925664c854eab)
(k 8 12 0x2af2b055e7b2bb29a48d08d5399e5ddb258c8c518d959901059c9cce80d94ae5757162490aaf65348614f5014690158cec64d662af2b19e51b2457e7f01b992b2574791cbcb2a165295e2bcb723e85b053642ccf10b95826b6592af50855e8e890a119cfe0fe5920eaecf11225f2b50b64ab84fc4a52a365f01598b313f64a3e2cac99eaa4678abd44898fc8c08a69bb93f20fb30c934d7eca47ccf22464a573d15e5dd4755d670146ced1e067cad436523429cabb3d42143776cc8c55c4054ad9bb91a3243667f01b2cec59851b2429e7f01b98cf29cd991cbd5761))
(br 148
(k 8 13 0x155afced470a94d50a21e95d94da2a535bad2c4f8c9e1ecb3f049afcf20ae2c41fe721ed6656cf16587afd424ec42efa28e9dea6aa8906dc292643d7ea12e853b2c58a165845957e65a247b7d1539dd542493b3893bb0b242fe8e4fcf63654e1b285192167592c59e7f95a84fb5d1628585f9ec3ee250b1e8b13289ad2eaa2ba7d648850f616d4f5d0a728a6c9eeb2405624d21e808b26066a324c498dc0c3eba5d11324c4bc057e16f0f699b5434d11fa3a6a1b363c28364ca6d14728f8d2174532aa43aa023653e0f6cb35be91f36438d75921546352e4adb26d0c0d8f1a6ccd4192493644ad47699b70e1799d9b57b514d9afd75433d)
(br 85
(k 7 12 0x389426d0c27d24f770fa658c9957b1cad9f5313f808a31b2b30d95994761032b64ce4fe0257b28d911632ce659b3c326abb3e0e3254e3320257a9880afc59b3d1b3b032cb5b2112cf25ad90a72263e6791f51db257a988946c8c324fe2fccb808cb0bac96c8c90e75312ecb1065ba84b3678cb13d45b254f2f)
(br 162
(k 8 13 0x89ab94f1f2021a659b3c4d8cc5998257a99471346d4f8cf17f0146cec32d5e6097f0b1b2217576598228e44b4c34d12cf5990f15fbb84b54d3fdce5f015f9cc2b2756784d21eaca2432c80afc9aa1a694d5c480857996d9aca865a029cee02b33043091f4493b2560ff2fb99ccb380afd1a811526085fa437930885afd122fe02166cf152bf3045c57dbc8bf166cfa498421f1f5f99e890bbced7f01c69015845f8ba90df444a02a10bac9a6860a9261147679238f8c10c2bf85e3465982d91965fc065a2e64be55a147ca1d7c54d1ca4b424af133b0a4dcec2d095fc4cbe7a65)
(k 8 13 0xc6912cf13fb9a8f1f3120b367916ca28cc14e53e147cf9fca327aafd5d1b3b064abcbfad8bf3f95751d830b0cf428da2146da689d90b95d946858250b665a27f1f0c16ca3e17e7f80cec5090196cbc226919fd7e04db665a7d60c2f5a0d932cb44b602bf3ca043259625c8fb4c80b2d62324ab9f4365164b9946c8969959e27c1f5b2c93f81dd924fb3d1f9d86725e169b6091f155195573fb3c83ab6a393b67a3ed3598428fea1142af25e548abcec50a5b2f3facc9c8e623eaf050cb4f2d959b2c679b20c21949acf0973e92d32b6536c1408284ea4f833aa49d83aced35aba8e7f59b3c2bd4e1b2a79fa3e4ec96dc495abb2c5754e1f4cb54b2409e9f593573b89c9935732895c1c3259f5728f0b4db051f53)))))))
(br 136
(br 102
(br 135
(k 6 10 0x2a4c5ac6ab0cf25a93bb8ab10e83aa44dcae83e5c9a4051e54d1f42c49935013ca841e66e4792f5587933d6e11b1f065a2c2c9b956d95a8a2937b2aa467aad829b04d18ce636502c5)
(br 100
(k 7 10 0x91d442ad0e262931be5d130af9b8ab2a5262bc43aa59f3f11a2d4ab3e87321c9889a3ccde6626e6b11e55b64cd8ce43a4c1ee6ecf9fa6ca491a2a69bc1cfa18c15e7bcb8f258c49abcaf370fa284fe3caae663646721c91a667b0d62eb333d89b11aaf4987b23457aee932bcdc1b25f1ed7a19422cd2cf14707226514d2a99ed528f038b652a1b2953c84ed634a9e49d8b290ec67d5aaae7ea7)
(k 8 12 0xd948c316b212f536ccdca499e4bdb248cb2b3cc0855b3eaf33043d5d9e3642c8f22d4ceab53cfec25642cd1ed91074d86ca6ca7cb8d947c843054dabccea627f3325e20552cf25ac508527e955584aacca9a5e9b40b666f2b12b2a73b1572f16e11e4559cdd521668d11a54a044c437cb8b692fd6accf35311a508a9255b28cd14ac80a9b8ddd5e37cb95f5342a6e377c08a6a56b0de42a69b4ad2a6051b593ccde6612ab315355ccc579666d03cd85562ef3ba2c6409b4ad667928b194ab644b82351ed328a5de6f335787d1e48d0d922a044ae6eab59aa67f01)))
(br 90
(br 135
(k 8 11 0x12618d2999a5c4ceee5468a950c90f649b04fa2a69526283b24d3399561d460ca498b6499a172d1533d92949a174d32a6c2175d4dc54eb49a2a31f42cf2103510f224da6083b1954d367d741cc8749af652a11534d85fa9a98a1e160949f50699a7d9e29aab07b1068736a6c1023cd34da067678f64cc2f6116341d2cfa9f6cae46c8839824f26f57ba85cb043384dae5837d468d92e65a4a421c36a6d3eb92ae59ca9a1c9bccd146c8968e5573984fb65023329f5cddc13d839981cd3e8195d8e9ac5)
(br 150
(k 7 11 0x2e4409525cb3c0ca97a9aa234321b2b641734597c2c5165e26e6e2e4546a72319e6ccdec6831655ca7665d67152a728a1725485ec229d377199829d727d2a69fd948d28a2cacf316c229d3771979512664cec24cd37710b9678b9629b3639ba7cb38ab2cab953881194a8ae44db653b0b2ae6fa546e359ab93f314204ae4fb3c30b674fb666f2b)
(br 144
(k 7 11 0x15d1b24cd3f27f075cd345c8b99a8652e5377114d4d945838629f48d4f85c9b27d0a2afdb2bd1735d3ad545966e13f629b34d5c84dcf6761735f1561d467d7485d3573574deb32b20e3666e5594923f4d0ea2e66cd4d373ecf4ca2aca49954e09f5169a736295d0ce8d14e4f9f572c9)
(br 159
(k 8 12 0x46df42cdb2bd1b35d25e25f5d9486781a653892536553d76c60d69b364cf13646a9c678872354e4bc0cac2e58a09999d72c50cf54818b157294840b1429ae5b27dbe82cc599b572d90875c9192cf2b3eb3eba28a0fab9a8b1417267368b1ca495a53513eb3c4a8b34cc933688118d2c39940b14b0a96b93eb669a5dca4d1434d4f6312fc0cae7a9f13d0ca7d26a2eaa2cf4ca934d8a6a7a310939e9733ecd58a26a9504326c933e83ea1caf2904aaf4f2276b1cd4faab0793e83d8c51ab91352a42a4fb3d07b49af6ea12abda29954ec9)
(k 7 12 0x5147917db089b2a2699f50e5b87d538cf2a698e5c40adca9ddec61e6e35f153a69534f6c626c79b8cdc17d25d5eba4dea213eb30f294aaf4db189f183930b9ab8afca56f4dc0cac27ce61f5724dcae94d574f7310933b84a4fb674dccec14d95f2a75708723487230fa12b372b85edd5453288d1f5727b0ba24c873eb3d4ec9)))))
(br 94
(k 8 16 0x18a6cc8c62853d4db3371b211fac86ccdf528941e422a26268b1f0af0f75bba823eb34795b5e5737514525f61bbd477a11e5cde4a9d6ebad90566a75b6c92f85cb42bc42a9c22572a98fa162e4bb92e54afc15eee24c97a9a5eb36cc84eb55053cbdb20aba6e79a6a7ed91b2c19993326628d8a6ccdc53a7a66d53998b985d5e5a23ca31075cc2c9bb1441d0aa790caca898223e62a140b19ad4f3d32aa68a08f1955255afc1613eca4ca54c7b4795612a8f2aeba11689a2a9db228c32aa42aca95f8950f28953b64c199855afca711e5595d539f455812a2c579847953a24c50a73a9122aca342ae642c90975f94225d31518c11066996321e66a9153559452b6bbd45531f09754c2d121cd772fc41c8754a852617e97aadb22843689742a8d8b0f)
(k 8 12 0x50ae414e319f88114eb9c6ada8d050ca4c9d689fa7cc9ccd345c8538f667ae656256a727ecc853cfe8b1912b2568d5388d4dae5021815ba8b1916e113b39fd3e29a9fa2c35902854d946b936cb411b4929a89408a491281a288d13695cb4c92266e26c22d3e8d25625a64dcd4611a6711b2d4da1573210814842067e955983da3210251268fa85538465364653e6d29a4fe324cd3fbe9f44f853a2d032d5cb648c8859683599d1a1b48788b23ea69b506810899b8419f502975b812146a5c953ad541ce66096d94de46ccd372b5984da5a4652d36a04266734a91a4b48ca5a6d23502b30514645ba6f2d36835cdd0746ae53ec1))))
(br 140
(br 148
(br 90
(k 8 12 0xb3b2427775b3d54918ae9a74e5756e2cc56abacf1355759f750b6aba6d4fb06cf5f1822c6474717a183332da25799a6d8db20d69b535a5ab6ea2cead2f549a28a5a8463d47b1a5c149b3ccd4bba9a6cf3324fc1ca2a262ca36cad47b1d36bb0f2da29d7a2f4ea57421cb353af6565694958c2ba6070e63edaa7c4cacf620453b245b58153cad479795d136aecad622675f4ec2cd72c79ad2eaa2db676750d914758e675fc09ad2bf6d9dcd4a4d353f3f)
(k 8 13 0x2924ff025d53487aeaa6a7aaeb0457d47ae883a9aa114d4d87d4fae61e4f54d09fc08214d389b1d767ed90becff3215bcc90baedf7021dd0713f59f5a4fc44d9eeb9926642e8a8116d99d758233c60d9d2f15d60d1c4b85f89b60e64da29b83aea6b0f1634f963a0a9a63459e8381163a0e64da16d99e24af2db63042e06669192c479633eaceba4ec9dac66b3f6cab45059d1893b6749226659e5656cfd0fc084cd6656a24930a3a4e675d02ccca2b44a89a0a174560889897b1ab4b1aac28f23518c1499474bccc2fb41b1ada2ad2b024cb36da0ab4958166836d56a17024ac21f13332564bd5b8106921f122b56363ae83da041ef1258e8285a2cfdb2bd))
(br 162
(br 133
(k 7 11 0x2734b096d36ce5de66534c0a9b67a5c3c4988f5186070e194a732555bbc86866254917f7b919772ee65ce75d59e675f11e296cfd6f02ae981097b1b02b9d9e1e0ad25c6ca6d83772f723998c110616a5e9cc5358a814b98160d9e5b47)
(br 160
(k 7 10 0x5eb06cf2724665cdbe66ee537373f2424ed9a13b56cfdb24853f1679da7e7362d6c4a97a2f59a3359e0da4a97a736284ff2a9513fbe9994aab42245cf6e2ce695b772859faf5b34713fa68d95689d9b49da559b01)
(br 157
(k 8 13 0x4e6b72751c90d7c5fe6635aad58eb63336158cb1e468f3f24215549ab53329b0134ab0ac668777479f89fab49fd8d4727e4fd5a4fe0259e8fa113f0c0a7ed9b3d1d7a039a55b21b79fd1d0b672b72156df4d3773324ce7e56e4229d7a48cbd628c8a8f3fa689facf8d27ec92935513fb3d1c9fc074212139ab456b153d0c14fd5a9cccc4fd9b01d682ffbba3cfc2ef239f816a66c8f773fa39479ea9c668b927e90ab56acf20ea392b29e7ec5c4a3427f2d4f4ea172cf4693fa689fd3493e0c102b559a9c51d019fcad8a342bb84cf42bba56aa183330936cc9f5b672c62fac4dd732163ccddc6ce252a2035b2cf33d6cfcada7e14f5bafc855a9f)
(k 7 10 0x4f7135f0d957713472ee62577ae8acd8d5da3ccc534adc482f4addda9eee57caeab40d2d953d8e7a0cbe26bea71ad576fe2fe69b985fb646696aa764dde663026595d2c38b377636c842dcd1b890cbdcd4e102a76646dccdb2fb9b1aba696cdde8f3f))))
(br 92
(br 90
(k 8 13 0x1472736504b4f67f93a760f6a32769fad92d25b2ba3b1497a0e43859c9c5564f2fb29234be8ed9060cb68f0b26a1ecb3978611d68e15b227654f92a6111a0b77725eaf14ea3ced3e509d59e4b44b69a2b4a3cb6ca6124251d65369d6165948506d9ad754d036d1e772d6294714799d9427f479ad749fd3497acaae84fcfe9a7d085558834f84f93f36cd50ead15506d3c93b67d1eca28f77a6cb5b3990d09d66612d9da344fcaf4b53e4e542756794d574938adc9ca797cb58a534408d20da7f25a814fceca489f26cda25687a843e95596a7d032f13fa3aea51eba9c84f9b4bf56cd5b361)
(br 98
(k 8 13 0x15d046b2d3ec13023e98d2ba7da683ea8d7ad90b356c99cfe7629627eb6b30755b94f731773acce5f2d04fd364fe35b25dc27c4fd1db335ae827e76d9574fa0a742c846593628ea0b2d3ec1468a314e20d46d95e947079a386d53459e8f899fcee5b991964d85051acb4f8574bda3cfc3399f5193f276c95d9c8cb3649b28e4249c599474707f13e5bd6cf628d7b2f0c1a3c2e5b8b09fcec5361685968b1c9d2d2149fa5a8b09fd74ba25b9f3e8835ea8db211acb36442a6c3649f96cda51c1b682cb46a7d837d)
(k 8 13 0x404b1075536033f33cdb2d0acced122250785830abd9f2120e13e65d1d0767b0449e8248e7228e6727f014aaba41e42266aa9274fe824ff5a950b12154f5d27613f67d6e832127e27e8727f473699f35be96749c51e7e2254d97d746788b163472665067e8736cd6c222c0e4ce45cfc8911693a8ec108b3688341c6744820cda512666714749ca641d0d829f099ddd419f91227f4183a1ca3a0e21d5ecfccb6459666858879e5620aacfd0aa70afaf95f53a0f0b908674fcaf087ad9274fd2da3aac4b71249d0641d5aa321e2b4da49d3f4289fcd6ba27f5543e4296df49d8a399867266ad9f93f1234494733ae92f96d84a182ba955794675aa80aeb3519d42148b23d56266855399e8e4fc8f116578ce8914707568ab87e65b2bd)))
(br 85
(br 197
(k 7 10 0x51cd909f3693f67acc5761e4ac102679fa5b476caf42725943e8e28e5aa433f6796709359c9c93a5a19d630874f70b239fd1db243c4ef1a10ea1518a0a5e956ccfe02cd2723071a51a42634a343e8e4b42773f36b36024fc9f90f7725f6704999e82224939dc9c9ca4e968652f59958c22c8733c8e7f476c93f21e28f3b9f9cd9ead)
(br 176
(k 8 12 0x67cec203999da14678b124e66c110a30421c8b22cfc999655367649d3fa0e64da4fd2fae8339166d26617e6d9fa166ad926696860977b1d1c568bf2b50a14e19d5a85c08c92eeadaecfc604bdd05272725f2d6caf40d293998c6a859e09de35639cd1c4e4b256ccd6221e1e4b2b108a9a89742845a4c6736ab449cb110a25c28939b52696a85b229a6d14e4ba72b106d0db3b9c8b31b4f28d80b346784b93e816c8a3982b1033cec66cd6ce3368ed94d809b334fe76cf135428608e46936b655a24e21d2356e7ed924e04391967639fd1c21d23de8794b425ad9bb879366773fd0ccd4eb5)
(k 7 11 0x33cdb2d26632e7e33e824fd279dc840a79fa149a13f34a14ce135922c653ac4577061b66a855f93f67b646c8810d94f9626d24f219d842b6427e93b67326d0d993c8682c10da2c4859084855ab160887ddc56cec99933bb89fd8cc927f479d93f919a41355ab12422c612ab4da183270cf3f42d05b2bd)))
(k 8 12 0xbf27ecf27e5fa1459d476794b09399d1e16c115d9993396825f5512f9fd1d2e49acc9fa563252b3483dcfe464acc997a9db2bd14eae89fced2f13f9d899cff028513f9d8adcce5e799684dadc28e6dc6af66355d4b666b31362789f26e56ad608a129c49f3251d4dae9b4609f41d4a750cb44b88b0834b9f4104ce2ca154ebd6cb1446846aef47998bd064ddf5b3311b479f85691b390b3b283acce7f2d13fa3aca2f4d25345367e7d0b1cce7f2d4fb667625b331650eb5b96b3cae93396b14256a15f8c10ccddd27a3cfcfa2669f12f0f96b665eb510a51d8251c25d7e4ad830f0da51c6d9da6b3f6c8aeab616763a3b652d5e87f0a7504bb9273b9f9411079fceeb6d913f9dc049a82c71aa3296b1b667e276b19cd1d9a8f)))))
(br 128
(br 135
(br 102
(k 7 11 0x51f0ead0ad4d9392c452ab4e75312d19265112649cd5b4509b297993c86515a589cc3caaeea26cb089bb8aa65b2f0a3c185c53747b18b12b42b70651ec6abb091f58c8fb4c32cb68a34cab8ab156836cd8e6e18f5682959ead674e7630d3a2c7c6994d5dcf35708f54cb6a741)
(k 8 14 0x4dcb426c9f5cb64162735f8d9a6aee9717220454d36b915d4dcb50acf153506722e46b464d34e689252971815c8616826364a52cf18167cb50a055d34e6892c62a8ab33b3c136b19b69a98a2c56e6e6597e976c8bf1a696ae443a244a5969709726cc649823a6da6cf54ab45c929408a099261c28282b8b2f328d5488b17e2058a5c985469e67215397961102c50a654d319a942196fa2a77558e82b936db41b57217295d8f1b4d0ce0ce6d181b18a1153a0ac2c9bacd50a0baa9b35a9b249a8bad4c41d8e82b945ab5b22dab95842e69b2b2669cd4c5cac2a9861147b6e645df327917265aa6e32f2b651d2bc19712cf2bb19670da54854ae5b31f2daad82e73ecf2ff0b47a9d065aa5))
(br 133
(k 8 10 0x15319a2b4c5a3d1454ca9d85b2585812c7671b353a2a945cd815085cab4c56c87936573179abd4c5dd47ac8af6cd159b4d0d9a2953438cd53854db2ad3368f3113153a3e2a6cd2e55b1655665615a8fa9b3eae2c6b90535159666d4c4795352d6c5f55a66cc68f3911f4bd0214cad23cabce4102a5628370cb36a948f56b66a62fc32b3423d2e47c47d4d9ead18a102c55294114a7311ea956b668a0db4d0a742b3c11eb8d1d4d3695329c4d8c62a51f5767ab429ca0d5ca09632ca366db9f98d1ea63335b153a0e146168eb086c9b4a9a0a1ca7b3a95732d)
(k 8 13 0x26b7506db08a0dd6a654d81a6cfc29b2f5794114154851e82a936db4948a9d05b34d9fd144a56214279b28b9d1e824fd3b46ce40dee2c48aba6771625726c80f37136ae432f0ad905fd4d1e558b35caa6832d03328d4dae67e0b936a7f6d9c82e4a1033ae536a536db49a9414d67f4d6c8a72e29b364a9851cda9b5cd065ac5014a8b30965ccd057233cb911247acc97ccc4bee61b53fa9a2db21574126b3325e59d4d4a4cc9ad369ad2cf4d4ad067f451032d4289b32cbf1366597f3f08d173419fa24408d347acc6c846d068a1a443d048d9c85c91f4196b3d52ad2e6514d9a99672cf4513753998a2993626a6a50b6aee8fa9aa414b45ad834e8ab314559d6ef7392f29cb1a54d77ab8bdcdc5588f59d4db22ee599a77b073cdaef73042a55b221d5353a2cfe82283454cc516e65168e09555b644490b4553cfe76cd)))
(br 133
(br 92
(k 8 12 0x2942b6eea308f56abc2275b8f94b4acc0d0ebe0d94595ead14556aa71f43eee17a56a242b4da2b5134d12d2bd5acf17a45a5a4e50f6c86ca2d5aa5aba1c4cd2b5250a234ad578bf4ac41a24a55e9450895697a0cfc3d0e8b7162e5e33cd30f62b4d392d1669844ab5075b0ad6990620eef538f94d14d5ea245a88318d5acf25a2b57a5552b42a96aea7182183495286088152df51a1464fad42fe1e57e56a5a6864a9d2b1a632666bf5e8a53055f0fa5f8beaffa23103aa349f6088b52994449820d9bed654b8356c9c1cda62b2ad51469ce6ae31b45504c9a9869a9cc1a8c69b075f2735b938a0c7c30682d907d6c860d055b7f1a63ca62c911a182d956ce69624ec3d7c2f69256553a2d5e5707)
(br 162
(k 8 13 0x196af2fc39b3423d7e2054ebd24e4b546296e65548fa96a613e53d54a50593251a4e4c914b55c3a2c5ab04a4cb502c52562f2a93257a5445f8aad459331106cf29430a254e56464e44aca242357dacde6ae157a8a5aa311fad89724c5947eaed315e19adbabeae9584bb365f7309bab97755e3f5339864eeea5d7c5deb60a7dbb0777a9c7c2a4d95e84b15e5725d82614a73042a67552e448964d5d1ead0aba6d5e192225a6af538a71821cd5ecb11257d535488d64afd4a20ea912b5795354afcaaa56a75e8930ea1d4a557e7a12f53bca9c24c19277a190f262af7354ce6a5a6d6a2735b5dc29469305b36d1539c865d4db213dabce430982c9126a9b67b25912dc6847ea7a16ccc40c1bed5e8243d1f15357a9de55a65)
(k 8 13 0x1771364cd5e2cb87438a4d458753d7ca89775397796c7c5792e50c314ad65c9a52d659ea6899ab6ef5702f549bbd2e6295c1c4e54a0b2b110760a9483907608364c9bb9dc9741d9ab54d84f83091360e7536b520e4bac4adb0e4ad82a562959060db577abccc9ea0e506af1f10e8f84ba6eaf13569cc6597e324bf3f95712b257932734b4dc1d820c943eeebf083a0cd2ada9d7a41c83cc4af898ddd078f8c933eaf712264c5418fd6c2bc39a5eae1cc39e2d7783b055a8f)))
(br 135
(k 8 14 0x83c7c47eae54696b92ae60e97371135958a60d4d6c844d5b656782ad5acf2b307079ab8d9ba89b2aea3778fd4c2275b259724dcabd4d5a26f65334ab937adacaad67824f37568a524ead5c9278344c2fd7a528c1a148920eb688fbbde4bda6f5b56d4db22249b977a9a6c2b68917741ea6bfc48bf6caf4a995b54f3e15716377a9afcaa44c41d37536ca942eec144eaea598334c2deef13ad93755cac89b63edb071926782f6c95517b6257f5b248e1d6d6da69132b67358ddea6ad8f86728c9354c1070cf774dc7c3ca5b5b157898f351a99cc26cce4ae5ab962d049b9a6a98a9d4465e6ea9d6d8a073add4db226f5b04f92ead398b2d54a54dd4d9f2f)
(br 131
(k 8 12 0x2b71f0538a756d6e3e2ae2eeadadc7efab9173d9a6234d3f2eeb995198b2455843dec21edb3fd9975546eead8fd4c60c3eea5925882155b5134d9e2e41e5265955b42b258b371738f8958c5dce72b96c8a2aa6326fb1f4684ad72d91931fa68c94ae7a4f456ebe9b93fa99cc27ee627db219e9a46ae58a22432b649ecac10a898f844a9db262b257a56c95a3f8b1126795b6c8b995b69c7efa1b2a309b8fb4f16b913fadaee56ebf45151606be34eb7372ae31e9fdb63e2e627e738fdb4b989f9cca5a7e878fd1766151b6aff1f17f8fd5c6357f8fd2c24e3e3643990f1fa2cff1608fa88b1baaaf1fbbd4d5b41)
(k 8 12 0x5dd4f5b17a56c9c27e4ebbcfc556b647d559395550ebe49c366bea79fdf45297a2ee93aaed92a2aaaae29eb71f568af8a7bbcfcada3f570bd448a756c9f1615b8f9b2a515b8fab6fb4104592eb6044a2c6bd3d6e7e3257130f8baf856c7d6e574c92b6af3b165bab0e8f95b1730d28f2d95b15b8b5dd8745a9e7e5fcb2b653dab8b9d44bbdec5b81cd5b5115556dd6ee0c15696377bdc7c5c54e073b9d445395b1fbbcfc8f91fb893d0b9cfcbdddd1f1f64a7357a0864d44d3aeea8dec2b5654eeb7872ea4c4506b664aab77bdc7c11ed9c389c9cd2e02b71b5bd393d2b70f7b13934ab6b953cfe6b53))))))))
(br 150
(br 136
(br 98
(br 155
(br 108
(k 7 11 0x41a7d720cf3f27e9f5a9b4644368419bcc299d1ab94d83996341ae53ec108d5e87720c9b27d6a15c9eb0b3913209bb8cfd1b0153a5c20c4066641a4d3a24c32a0d322ee0834ed86e24be42992029313a2752609f77998b553a7cfa27caa837d5e0361126614aad852e6509d3797a770de9b09d378c14fcad02b3)
(br 75
(k 7 13 0xb0a7b632b660d5453e96207025c4b8d9553c18d11a35516a68cf41beb7852495b0daa115759a34b3390e22767280838943692f47a16b630b52cd0258cf658d832bd94202b339d4c54d6e2c67b163cb9956a9fad9131672129753979832907b0d11ea7ec6878b529eb09a29daa868dc4556b681ac96116b0f04943d3b01cc9853467299)
(k 8 11 0x85163cda8c3e932b313615ba9d54aadc5854cb04c2a9e688a2895a9e7e1a355ad9ec4e895a154e5ab3f6a552c25d536508b93e85e9ecc10d22e4ea90b3d0a24c499ec5a9214293acf2a8cd2e290ad446b04538914e4994f2ab2130a4f6aab5898c119e60e26c64fd6316e2e3614fd6c4ae9b830c1b8a1e80dde666b2660de9db485389d599a67e1292566959a7440566931614ad3a2ee42e144a6c7615aa9c44d9e252b55994f60a7cae24c59a7c0e6b54fd845856a27c93429945980d3714eacec606f97586662cce67707b4f96e2d49c9329d59b46b681)))
(br 171
(k 8 11 0xa10835aa6c4c88d4bacc14e8343e1220d016c86cd6d0f20d0139d14ac891a0d016c86349bb3ce468adab9c0453a025acd1b6caea643d01564668835aa642642ba5d6622c236029753b66c2811b21ec9198cb3538c10775b1c61e12429d02226a74ba642cca72f52f092e22cd554f4e216a71206c2d94186925cb88819f8d9226418c6994ba9c5a4b4a04d2277994c8bee64a9afb71133356cace029d1b21ed4611c6d2567b0d93d880cce7e67a6d0e284a30c29a532c11424c8cf4da142aa756e40444e020f68b106b52170a406c26522610b019f89d67a6c2d49db88a8d85654ec4293b6d349632cd233fcad4eb9)
(br 135
(k 7 10 0xa329e3bddca7d9c4a57228c14c8332a7eb6b7077399064ed2613339a7c99a1d720ef335bb3c365195a9334ac1956a77b38a797199ae4a993254d36835bb045ba32544a2d9c39d4eb62a63084ea6519161b88d1a9d6f33779d8a9ebca98b728eaa4a553addb454eb6bd9796725213b674696d1953fa7183949779a95c4d9261020aec1e9e52b741d4e9e97)
(br 159
(k 8 12 0x3dacc19e7b59a7459a4c22697dbd335ca6c4e96a44c5ab3cccab3335ca7c808ce958a34f8a7a7c29f995cc06ee1015c8b9406677706d0ca1ccf6b54f851ae6570bb3a1c5e9532a6cb44d679c95b44c56c4ec4d6a7b16621d6359c761263eacd9654e26654fa029725604f6a71397b6440ad459cacce0cb5b4653d4ac4848cad50226a90ad573553a80ae8d4ba04b9334338b0ccd0211b452ca1426d024d48133a760224c4e926276267b113cb8810ca7b4eacd3ea7)
(br 151
(k 8 12 0x52c2eed94ecf44eec24eea75b19fa9c4c2f54f2a9712f712274b540854e9e89ca4994b85ac4c5c96594acc8588111535e29ec2e53a2cdb210365235836d226678a5ad4a5a7566a74f85cec42e66a2e642991364b8b93d88ca0490ae54eb50c9acece2d47b5b459af52ed92da0cf672dd3e1ec28a94ace436d4bb04eb552a644d9e9195356d6f5b96f4d4554616273d53d4f0e0d1616272914f532aaa995554ed211953c4eb76fb3ce4284a326a9d5b9136784cece5b9ec2649d1dece5bdb4a7598e2adc2156e7b09d5b89988d676d08d409354ea9d2f01)
(k 7 11 0x5a4a3203331694053b2b051dbe4680ddc40563a6890ae59e29b01999654045cb3e564ae468713e9ca0215341d56464066658c809394056fb3865d8ea69d2a6809351ec5a96753c39530b5679ec5aa7ecf2989a5ca993e2b7539ca0212f295bc516ee0b6a5d076fa9d564656ca99534bc06664044874eb906b4f8af2915bcf82a9fd83b1d4e26205011659082de054d99ae656b7))))))
(br 90
(br 135
(k 7 10 0xe3190d938885a0e329b15b9484a6bb5b06e9d959b1cdd9e16f5b8c8792b62cb619bb3d0b98a8458652859330e699cdc8367b44518555b2c11334fb3cce2669f060a35361b4c14fb6420d334fb3e6e4cc6c8d93dd344ceef3116799b3d0eb9)
(br 79
(k 8 12 0xb95545cccc177adb453a2ee871429767c4c5ccac4ccd933295b3d7211367a844e91367b440d67b4e8999eca36c99914c7367ae50e04ee5eb627626d14b88134c252a12e49a2cc932c68cc4cd33eb3d4f3f2329e8b913ad1156166a75cc6429ec229d373db885cb3c8584eb44b9e29ecd3152102cf8c8cf5ca9eab2f0a7678b88b0dc4a5a9d9e7d98858d4b9e9350d73f4ac4f4db71b0b3d4210252e622e3310ae81b0b3c0b3b2caeaa26a40accccac6959b6c2d95c92926625ccbd2d3594a7458d35041a86c797171286ca9eeccfa5f53b0ca494eb3da337)
(br 65
(k 7 11 0x42ca7ca51926f3109be2f464d8a7cde973d2169e898d864610eb907b67c4e9e4f42f67aa72625cb6452d7712e344aa69161cd8467bb8a6acf9bd8ca29319184d97313a784a54f1903cda53ad114eb9978a94c4235b267ae44a53a2759ed19bd546c850b3d0b19fa30d94f662a719e4382bb64b1b3d4eb9ab8d902870765b1b3e6f2b)
(k 8 10 0x5ba744e8cf09bb3aaf0b43ae413a7d9884d508634c43d99e85d55720d9b8a7498a32ab1b24cd63b2ae67ea727a538b96c8284ef653367b67cdc59d7246446ae54e13ad11854feceb9978b915524e52d19b8364cfb3ae44e99ea71a29e94e0aeb96ccde566714b2ccb3cfda62759e313574de6229e3227498a324c53aa719e9ecdc5767e0aed9312b2b3ec2032dc6675798ae65609b32aa41365fb64fb3128a102aecbe53190876c857a74a76789b19ea79086c8ba9b2343e91a26c26c973f85a1d5228c9940ae6aa75))))
(br 94
(k 8 13 0x85c8c172d991d3c4f54e166b96ccdc3293a48c486a73714f2f948b911353cbe1648d372469ba9c2a89ba9ccab96c81954ea91b2216a9364fb310798583cacdb31925e4e95705faa49d438b892c319954f3f85889a468705747acc9193a2cd1eaf0b34dcae43a8db2b93ad540a7b788fa98a7464b946b645c67f0baa9330ab99d4e6b2b232948a1344b907b5c85b68aaad6da3294e9190a1a29d498aaa9d858262b954afdb30f)
(k 8 12 0x13d26268c8ca98cf366274f0a1679316ccdc98a7a464ea9ace42a42a566751063889b32cc44ccca59a8485b46ca13a6cacccf9acac2752e6c9196088cb3d6f0f1662289b09b59826e7e5b9ecca9d548b30faa915e2d2af50855da6af14eb754996ca284694650a0b36148aa10c2cfd1b1909f946595793ad910225c9d93b97acc59cfc4bd67534e8ea0d3ccad213653b3c97b884095bb4892d31b3339fabcb732aa68b01))))
(br 140
(br 90
(br 148
(k 8 14 0x514b4885d169b9913e85b445385b6d6a6e473242da33f02d6cfc9d3ecb3516e29ab79ed364b9655693e586660ada8ca73d829cf7890a73dd2726830fe6155d3aa7e4e42c538656eaa6d9e8a172b6d9cadc9ca73aa7e7f6329a8f8b4ad72729e56d6b9ecbeba30f2f49c9fa48a325e972174510247c53c9cf64f55b1371397e4c38902858559039397ab489a4e316a6e8d139782e49a790e2a69f4408d93e8375aa2a7c608d4b06b644cc1175ccd6f0a4ec9dcbc97e6ed275b3d54a28b5dd493d869265c62e5f674b8b5d1456ca626f174960827c9789cbc0873e94349516cf334ed9e041d9e272f02df275d09f1ed0f67c1d3cada9225e60d3e6d13e5f9427bb3c9e9b0f093acf0ab49639fa861a61d7133b15b9fc9c3ad0ccda1f4d4f85096c39a867558834d3e7f1a699a145b867a7d425b2d226769616ba9f9d65f47)
(br 92
(k 8 13 0x9f59433d5a87ddc999778fa9c34aca364b333d3f4710e539474f856a1c56dd51f19f0fbb97509f43ab6cb451324f8ada8c99a7c3693e21f9913e369eeeed909f67d950e2ef332ca20cf71f53d849984f91c4d8474fb144693e06d4da34b3a7cce2349f2bb668e28cb3a7c30a4f9b51a27d02d9938671d407e389fd3eb311acf53cec2ca9f2cb756789b27d8a2669f1132ab333da6db25b42e2d9b6e2c13eb36c8ab2849f67e668e28c598f69f13e468b8d6ec2d99387b33c0f62ea0672a10cfb281f5669f2b5b22667b069629b2b30b346b3ec21ec20eee50e96cf2ee9dacedf7153cbc26d7e4f8ae26c9f6094711fb38ade661f4d0d95686cab6ce14721a6ceb3f27ebb93f536ce7b33d0e27f450819c8922055aa2b3d4f0b)
(br 85
(k 7 10 0xa73cddc47d4eb10ad67d94428cf4cd142b5b226c67ab426c4bacdb2710c14d9475997eda12e710d94facc67ab6b61855168e970a2d1ccebd1715168ecf53cec679b24e4b8d854e12eb133c589b29b28e678716cacc67ae24cedea7208678a7568569373387dbf272f)
(k 8 11 0x29c4fd674f95bb2b3cb3a4e508bba5d7e13f3f53b64328be19cadcfd4ec5072555b220ca76284fb64b633c44eaad9314823223662767272aacfc2b765557424e70b713acbc99a7e21f778f8bbd368e43c5d6669f2eab1a8e51e3e2933387ddcb094eb6ab7653286cb04cf19e51db25f0ad19962c3eee16ba3ab45dd8b0fb2862d9c770eeb3ab46298267877399353f5b09325cea25d0a554b0cfc392569fa8502a79d8ad96ba4b142c8adcfe42ad13fb5a8414ebf28f5bb596b167629428329e9a8121e2ce53cfed610fccd6c9fa9e9a56d4da39961745))))
(br 98
(br 148
(k 8 12 0x2c92420d46b908ba6851e5e53a5d7a810f64ba8430e752852ead2d26c8b924e8343d01b08b90922e5b280a0441a8e1142f7535d87a02a1a694f64d3559d3f17a15ed220c92a33325e90629f0f898a180a5d5a6d13f5e851936b9ba841d542dc9758c04b2c3ec217aa3ac6830ae9b6d301058a8cbd664a792744ecf6536c3e9a7912faa9678092f51cc192f5ec3c126fa51e6a53c97d1ebb694b8b4cbc60e9f0f0406d265146bdb3824ec50f20369ae9b4083b3da6aa2bb69809ee9a28d434cd470bd368b3d353327cf7639fa142cb0f09f4fd021364fa0693c53285750a40a7c6c8ea2053e10681527b7553d86d13e85a044ce8f5d10a20c9f40d2706c1)
(br 92
(k 8 12 0x9b28c9f08b0960da759fa15361b53e5342ce2f4bf693acfd46870a3584f227e7b42a9c2668d4d93e09fb399c4285999672194b8e1e9a47a389f0daa313eb39386910f9089b36ac42274d36814c9a8160a7d6e33c5c4fe3cacd4f3b1b2162b2a9a4d1f428c9a0f64dae859a8cfb613c8b129a8f8bbc067e7b428b703aa1cb73d9629b1065b94da3a8c508fa9f36cd4366e280a1e21f2729c1a26cadc9c3ca9c8226c4295d3c982b7171adc9c3ca9cea13713266b702fadd46bd07b508599133db644187b24a7279b8a9ede2dc27cb3e29944f87f1064fd6e4e5cc3fa056e7b08543c2b96e8351af7172f)
(k 8 12 0x13329629f06b9c7ca184ae9b69366c699cfc95901b3880ab769166d912e53cce7f3b10f3c8b36c982266a71b23cacc8213f430f2652f44ccf2a73acbc4b8d913e849b54218427cc2974c89f4fc9704ce7ea780a567b4296512bb3a8f9b23e0f76199ddce60be65af42baca2cd1a10a2b49b994f89fa343ba7d9680859a9b4711642cfd4e6514729e5656ca6d1ece1a45ea5653a3453a7e7e819d827cda5e843d6e42ad0933d92e24c8342a9c6655a28d7a7309fab4da2f4a74b94d15a6105fa4d4e99428ad60a061745)))
(br 86
(br 154
(k 8 12 0xcd2cea3b643650e0d287b29622028507547b66c214e6c8baa160377101429b365a28b12d6b4d94b2b6652972e2514ea10e3ba5c5152e756c8754bcb166b3c1842f4ae34e66ee1a6ca10b2b25d62404b129f654ac2ead9406ee8fb084586ad910a5bac419980ddd0e16bb9e668f3f15ecf5c8cb47c25f1a133c6ddd3e2bc30a5ecacf2ea326cf23f5bb28491a630e442fd2e2ea2bb3da7810c399bbc068a33c5ce6c3288b29a57a396e61dbf4bac418dc9b3d5ba7d96526d)
(br 162
(k 7 12 0xcf21f5b16660ab643d91a6914b5a9a33f3268a7c4fcfc9385970f4da395b908a7199bb965a6d1ece2b36b199a394f89266808c251f33779fcec8f94da3833b045f8cd4b99f991474b982bdb385c9a66d28ec10a7093328e6cb4b90229b915d4db990da21c976594ebd9f85954dadc7ca6cfe430b)
(k 8 15 0x2fce25cca42e6537d20259e534d2165593f3455d94a5cc1097b7844eee53dbe765c5212425c4db2f2433b5c89fd6c3667f5d949d46c8679b2b90fa43ca4da2e45ccbc12e499845371abd664db29c98b10da3044b0b958bd1435368e52d478582c71a67ae65e6db882de9f3b1715ccbe424bd0b30426347b7853e42b8dbe768f21651c34ed6af6788148582b90d95e982ad853eb6599b4c1aeca4ea21d0112942d02931471ca5228d72b10c9a1f4d29f5d94a5c2e68e50d473a95d48439498730e562c142d943042a9c5b25c8b8b64b3ccec21b229d99b7aac36582b99784b99ed9584b9859690975eb6424d7ac10b1b496664c58da582266c142d765355)))
(br 94
(k 8 12 0x5844fe16b921e51ceab10b1a38b187ca438a9a106ce418d942e561634d878b38a733d1d2b43d0a04959a6389166c1584eb650a6d1d4e51db243e52102a70815399410e755194eb913d2499a534daa185d149487b25297253b142832cb94a61eb1a682ce3f2bb0cd4172ab6c8cb2cd2625ccd093329e4855385393f3051ad9025d1d1eb1958ab36462d56304979488f1ed72b187859a4c05551ca4f20f24bca50aa71355987153b650625cc128a216a3624855c88525c0e2d9c4acc25c9359b06536b05994f674b81ed0aa35ccbc59e765a65e267358f85a449599e4c19489f9e616097a5d6713146b96cd84eb55)
(k 7 11 0x2e35580ddc608d943eeb6f11f58cd42bc8f4c9012cd422bc14e908b27528f0159ced1b450c5a34938344cb014b82c996c2b1aa84c90b771675de028da28b12eea714e4b8d94699429cb1809828597897b642737d258552cac66aab)))))
(br 132
(br 98
(br 78
(k 8 14 0x12f43d23101b58a32cd239cdf42aab350d3e28e0329127aa822c73a9d261e25f692e62cdb31f14b0f80eb491829cca4a4eed99384d5b251ca45c54e51c8eaa55494a5e36c4c5186d35838ca4505664194146d85b3274f8aea8c55d0a14ed94cc4c4bd41126ae368a72cdb31f808cf30408683328454d8a4a641c9c4ee5265e0e27712e2b8733bdbca4d4eae0973bcec3c8db41b0a961f93033cf2b33f96d29e8e87894cd49a8934b8a0c7d1ab38089d89789a4eb34f9043450a608526b7572af5551e4620c97941b0c063e33c308a499532a516ea4b061f4513e51850adc91acc4d56e7114748d6683b693528f411475293e14a8351c2e920ee265b2a5136b3808469e442a7269163918c5ac723504134910abd14793cd54f2b)
(br 148
(br 36
(k 7 11 0x30b656060225c4983d4bc045569e07a9768845345219ea7ce23049b0f660a2c3b97a973aac45a6025744d2f7122cb0fb0820d6c3d923cfa8c67c3e72a1286b08aec9d06615618785778aa2cf68e49d4718207b3eda49392f5b38dac29d67c2abb61aa88996cc2ac2752b6c2c3c56cad8e7063da8e72a52ca14f4bc3f0a2de0228e28eb697aa8adc3c38ad1b2c065e51cb4c045be4755a19554049dc3ec285)
(k 8 11 0x10f9c84fa4c9738ac410f369e672608971b4498cc1b6d2671824d38a948786d5846a2c24d3886d134c299f0f9ca8454e0217e64d4568d6d55ba9554044d6d347a193f2036909f28ebb0fb0a142830f9791f2033f25f0e1b2a523e9fa1c21f538f9412f65e7727e227414053997a5ece5549caab672ea9ca1f5b1462b76143eba585b363939754e42c6da5e91c5f8b154da399a39cc1361c4c14f9fc4847543c53cb63275b49e7ce2975884bc3d015849a9c44ba4687ce5421e46cd843c82a8f38587ce42a8aac844053e6d4b9c4c15284ba022ab651a53eb1175a28fe90a9d0a65))
(k 8 12 0x19e2b8cf12c60a7cee1dc808ea9b0e265d670f4ca1a30f3ba7d2eb10ee0472d994809dd2e1dc89a3e8b03a996269765897a8f9707e3392f6704b9c61e774f8879136ca8e6729220c4cc06ae7714987a26974da943b87f4f8671dd3651c770eea3b053248c5b4bd9796f65eaf134bacc292c1598972c24953848cc2970972cd844bac249083c298536865dc6c24bd23a4b054a43c9707725cdb6112e4aecac4925422926709b10ecb52a2c1491ea95060a4dd47aa58794990a5d321231b895965019faaaa7428b0924c12142469759a644050f5fa846c84b8f4c2b0817ea120eae4bd849225c4b994770cb26d160cacf4b8f532584c289a36964aba574960a94e745)))
(k 8 14 0x10b958a9a3d9485d5457a6a0caab4d5b24d451ea6b7c3d620589ccd9a98830ff2b55a967a3650f16557a146c8596af392932b5986ccad5ea5b0a8452939256abc8e3e8588f4853915b4b832ade9d1854dd4d4b0f58b4454956143492ba2acb126ca122e150a65455dd432dc42de65ba856cab65994a1c291432aa54a12f69136b71b33f165588b7528aa9539e8a9296c38959d5c4d83e8cb65163554b8a9ac42ad36b752c3e7614a296c2b313659862eaf851954b531661b2a54e8a52dcc2a744d82c6ca972aea5599cea71313626ea613a9b5b9570f9789d0964b8529dc974eac61701051a9e162ca5a6ea67a39612965625651eeb3d2525161613a91c7c05f4394f3fa294b0b95d854212794a169d10b41d1c4e8859069db0cac5292e58c3da2bd))
(br 128
(br 98
(br 135
(br 103
(k 7 11 0x113b3936b914a21d728b089d4ce62c458942ad94a5c5b8a59497216e39d4c5bac72904dd4f32b945832677399024a4caa52c52e79126204493c941a48294b1a99cc0ef539da0672cd13e0cb134b84dd9423832926cb2956834a6c26e6e26e53130ca28432a6e52835b8a116e438a3db54123a6d7285)
(br 82
(k 8 13 0x714dc811644592e25ca39a851ce36d1474120424c7f22d3e65b3ca428e8b28ed20a64d9968b0b6a39cae40a33996672cd15b4bd2e5c82990681116b90b9ddcee734f897085867773ba6e731328129a4e54d3fae536d91359489b2a64e70a9aca4ca135cca8c4e4994dd4d293985970a22ce4b484dd9672cd09b9ca3502116b7036d35b29b06d2da8d7279102388356c827ccb351b5721dc6c9964726a136d90d6c238820e1673993c8b70ca28b2f3bb2d329d)
(k 8 12 0x572048d1021c832a06526cab49c9474de52b114611c6721d3605bb310261089a2ca3c1a82474fae45c45ba7732a4897ab5b24a52f2c3ad15a4086d58df4898ad6c9713c87908ecc9b652752aaa78a9cbe6f65b4830d24d926e2725215394d975eab89da09fc4a6262a765d7a825dd3babcbc94d169a077a9ca4b4a7294a8c1b70a6884a4db85346a644c89b640929f36ca6baad02174136ca5620db2956afc4e8b2ca54942adeb697)))
(br 143
(br 148
(k 6 7 0x790a144d6e1e4b752d6c15a81428d3d4c204f6494e8cfa8f531535f9676736da42b51613556dd42cf6940d353a29ca6e0c4fccfba881a6d4d0b45)
(br 154
(k 7 9 0x2749f99e28acfa3a1467a8f49073506fb390a9a159ead89d2af532ae99d84abce453867a147f99b99452ef57a3ae42767e13ab34c829d42b90874d93f539570f241ddd669d3d91333ebb8ad89a9c4eacc3993a25e672727b5ca6d4ad9)
(k 8 12 0x51c52c5268b574d95753a0c4e9695268a9329a27e9b5cc4c2939d13b71ab8851726d172588695c54e49b48b4a93755368a07721d4a9b2fdb3530596c843d5c52a1667e8f6d10a6cddc2b6d2165b3453981a4d9a496e7b0796ca944da8a8986d0f64cb66eeb34e8429b28d14a3cdc410b474d9b573410a59984df0aa789899ddd135984dcf369173b089d4dae429cf62ee89a9c89961516e69b5284e9bc9b9e566d9b88a74dca69452754b330fe64c99d153ab3a484eadc26cbf1421e53ab7226a73dd343134d5ca92171204fe1c4da79b489b29db2a50a7e4d575149236b3c1573b9cf3e16f6d4d87389acea72f)))
(br 137
(k 8 13 0xa727e9b16c9f82ba9497aba2c6c8a7b48a529eaf0b14e36425d4a3654e4114a7545cbc25ed20da6ca5e5e0a53fafc872ca27f2f185b3cecea334b697ab9cc14f779d96912f672e2a79783faaf395a44e66ad9a99674ecb384dd254f2f0d9a086ccd69f7dc9a74ab83dcbd4ead9691b33f13f2954f57b3836d045b88b33c999167b53cbc2148b13a6353cfc5282826d33d9d3e2756e53b9842a9c6667eab94f430a7a98999b2a79f87b14ea5abdcd3609b3686b4cc4db666a872a6b7a7ae49ca920ec1b70a68d9ed259e664cc3685bd3667a714d999569f290a1ddee206d2c63ba9da6520ec536de6f3642cee2a686fb4d5e762cca71363655721eac2cca9994cbd5d5a4d9ce5f37)
(k 7 10 0x21d655349b09d5299ea70a289d4b470b94389ba194599945145a6d9ec73f13362ece54d610bf432c22c769516b61956dc3a5cb192f25f9714787b0987a1a9c28d33398b6a8b434cd0e6254db1d9e7f29))))
(br 102
(br 133
(k 6 8 0x4ea8b571a614ed39fc7c4b8529dc2a536974eac4206ca528811454ea5d521d4a50a0914a932d1444d454ba75b2ad)
(br 135
(k 7 10 0x2ca1dea65085bdcc6f4db3c2b485b2aaa2c6e266455d5a5bd96a6970a9588a3b28b1b884b8ee9b2dcada9a9458d562c4aeaac25eba689a42dcb124d250a2b4b096132aa68a16e452a45528d4b4112e0ab1dd2ed12aa3a8732754a9b58897106a502ca96929b5b889a5c26d9e344a94bd4d5b2f)
(k 8 14 0x214a5ab822e15492953b610abe16d23066172f5752d4c34856dc4a92ae2a4fe2b5b3855284b95a194b329712614ad194a9ac2b30fea59cd5c5c6ae61d57a98d3e1c1bcca52dc66f6914a12737161b89528f56b66ca1770f2a52b91ab32724dd52b1aacec29566569552941954aa914e366e27512e5693d0a9aa9d4409b2a559dbd3a2dc6cacc6ca2c2d916811360d3693655a056d952e52d5d6673a9867eac599cc539665b2de16d4f570a559b666f2f19e0ad34b3cd119f494283fda45993a2a6515bd56d934430d244186516f6f5588747aa54a344468d253542d9065568611a4528d265ba86794a65b0aa68a16256d4c89a662c333a48d91026c9536916f49a9a943b91a554b0a942bee7454e8529e440b644daa6a6345450aaa5a4ace5f1f)))
(br 135
(k 8 13 0x6c947129c2929a288fd4e6a8b043e1492855f854cc385061c2d149b92f3069f2c48e27cc3355ca626d10a595353080d36994a15625a49c9b2730c639a3c5495d428871b69a2150badca57e594850e654a534510b5d04eaa4d9bbcd5969709aa644d4e6b13652e2a7450b943cd55226cb1102a92da25d5334c8e3085b8a158924a9b2ca42c29b91d36b942b3c6594654d350395fca44ee6a994b9674d45b9810d1a9da48e0aeab16cc2b9428a094113753c2851ea7412c34d9aae5b2a5)
(br 143
(br 54
(k 8 13 0x2a41d6d32915294a9a5c52f4a4eb751726c8b3abca0993b3aa68b17371ba8993670aa517294aee2e43bcbca795697ca6ce34c97941ccaa42db713095250752282cfccae489ce6ae2acb9957a9cbd2912faba8fc1b4d94216d325f53b881270b359a77519e21c8a21e1697aa48599e5d6fa2e25c6eb0b3aae732085bb8ee1a50f6751c28367b9aa72fb49472161cc87a98615a69a97d9e534501beee774c8a7aaca6b4d720b9116ce670a2915325ca1d961275729f472726ca52771415dd539fa1d7e4a4b908f08e9b5ca1449abc9788f22aa59f35)
(k 7 12 0x1b2346529d12f3396ea9a2869a72949b29d0834e91ea99aacc5982ea65abd94479726ccd49a865a083788399366ae9788fbad15524dd535d454eca5056106b999aae4b3aa2ba95126b6106b755c8bad4e534508f28a5cb44516caa9a09673269fd4e536942b3c65839984b9b8830ae4af9a865cd450499e066a16e5b68ae50aa5))
(k 8 17 0x3654d17f31051ae54a172852bd9f570a69b57258408736e44eab3ae6ca61d4a1526cafc43821cdb713a887b3ae68b3f0c3a5d67196a32eb330bf0bf3694354e5d2e5382a50e6f28685b3d167f290b9aba525b49484dd4d57b898413a9733d52265292c37136e665e4a4a9b3c94a9a6d25e349410925367aae3323aca45cd34db8542897a7a4926e94999979b456c12f6fc8b062e6b62f42c4b97f2f36d5c1cc8f4b93f858732e65ed90b60865b4baae17e976c832ece2e6ae8b16733aa42527758a5cda6526e3455d948c3d3d3726e4dd2fa992f9f9259e0cfccae44becf291379da522af3b2af2fa989d9a445ae67f6936a16ca0774c972cb2524ca5c1366d5cb642ae5b0b6d11065f9b5728552859ea73910eb930f29065aa7325ca533302cc25ec33fcca75965f8cf14ea55cb666b13)))))
(br 135
(br 98
(k 8 13 0x44eaf3b55464e5f4902b775b6a926129399bb889a6b6d1134b94b49ab9ccc8852db45350391347322a619e61c4cbe934512e51854f32c4db53227c9b227856c8c8b3c4cda4d99a839d4e5f372b62dc9f11aa6a6d8227c2dea69b6793b4d45baaf4110b4391f5bd354ab9165a796b0ef5b0499469fb5d3d2e53c9d983a7a8c47eb6a7c4c2d8a7d5549c3913149a6d3f4f535b93b27628f075b15b39d4c1cea72f29e27d2faa873a981478bb4ab75529e28f17853a867e1cc12ddae6f29)
(k 8 14 0xb516a6c9f50b0a9aadb25895b2b76b2ab4d2177714642d0f570cda6db3375aae48590b589554c57a2e4858b1ad9c4859295889767a14b6aca2ab37525621635b33e53755ab442272909dd6d4f94a95621cc4292941cdc4ed3789e159e26541183a9887b5ca455c60cad5ba2c2c54e269b87117e752d6b61d410e6eb560832ccd3093b4dd82411576596455d16b952b644eeb669c8fddd37a995b979a512e227295b94554d599b9b45dea687b589bd4eaecfb68990b15c849af652850b945b646c8c5dae52c11b21638b94a169713794844d77b5cdd539a96b1375397b3eaa33c499574de26d942e62ad))
(br 133
(k 8 13 0x2e46153d9fb145f9725b68a56c196d73d1176dc396d16d32e1d2e2622db53a1d14549735b539453275327e0fb6d20ea656f0e870852a59e22c8552a9e3e286addb65e2ee4c56d9f965abd4c5b53dc88a9cfe634523e538ad9d48fd148fad6ae47ca798ae6e2ad15912641d370e4a54d14dc3a9e960a5baa9a19f2777a997718a5df625dc4bdc55b530b915b45bb853ae6b22b45e92e53e1cb883aabd5b77a9dd445853ae55b4d9f8ad16d4c95a26d8b2b6529725213f7310a5aafc9b05b48d9ead5ca9e5e0d9adab4a897326cea199b2a9426799b2aeecf56ae44c86cae2755c81651ad919119eb96cdc55b45abd5429ed628aa79f8b933ac50a72bc3148f67a6ea62bc62e7e1d51e8fa1c9f94a214b515b7167a9d736d13d538d9b68d9132a75258a0ad3a8a547a3e870852b94aa75cd16af2b)
(k 8 12 0x9ea64b94dcad8ad9656b17530d05315bea64ec5488b6cd4cb99f81b33bb6a5c205175319eb912e07a8510ab15bca69e058acaa1d5e77312ae55e6255d8aba957b2d4c08f29db3579dae41b357b2826357b2b653d5284b96c616de736296d9acdee2ad15a053a0edf575c93fa989fab42b6d737187ada7e10ab7a78a6cfea65ae6eb99a8832caad16fd3d4cb59691836bd3953c3d3c61ea618383a18c11621d4e787b5cde5355)))))))
(br 154
(br 94
(br 132
(k 8 11 0xfb3d05942b648785748ac4177a6c9e7a6897732628e57410a2348511a73a854458a9d0a3a4562535b221eb1509a22434d029e7f2f6495741e57119e888acc6c839cbe229d62d4c42816d534b2a742c65b2284850a507abaa84ba56d0a889cc97a461932342a229d62d14648a7a99622ba2455641ef7532c54253c5fa0ea7b2453cac2f2792f26942d944e94e43d0728f3dba89788d4c43c91ba99142ac58a6ac9d24c2744e8cee4492c942d94535114e94749d4c9590787ac5a329)
(br 136
(br 151
(k 5 7 0x64868dde1f330a9b267a99a9c9b93a43cc9a2a42c50c9998a9d5413a7b53b267e4ce1ed9)
(br 169
(k 8 11 0xa72dc6c883539444a98a538a7af90fbb9742cdb253859b64b1a9f4e166a7af82bd931f05f64a9eee7503cacd079093305f53cfd9287a4c8f9a64df0e193ada9d920d98f95b10ebbc7ceb5520e41d2644d4e1134aa9eee29c5392d0ec99f813a7712aa7bb8d912d0ec9157a6cae663644a54293879ecc394d41d921b248d544f54e34e3eae9b216aa70b4c7f369d12ad998b267e1b2574d93db24ab95759cae663144e9ec5ce3f0713794a5e1e57)
(k 7 11 0x5453d16a44db2365454dd5548869dec5f85f53dcd931f0c99b8b3325732113a2e593332662e707276b9cc63f0f0c59b8c58f8d929f1f8793726e366fa5757c8c92962a446ca5244e3ec99f94f21e538575be5cb695bb0973579981935bbea8b1f13d5398b372c2a89614de7a2e56b2c25fd2229c69a3d93738fcfc4e89556cb8ab7612e49f8d14fe3f4564ccc0aa98a763e6cc3eee7b)))
(br 140
(k 8 14 0xa6ac429b47b18af50e6629b7715aa0963679fb6447c9deaeee57829eeead9fc84215622c4c5cc82893f10aa3a3cdaad0adbb94e1570f06d56cfe8f996cae4538b147d9a2ccad09742a9c8f8a756e268f23ea3ae5b21468719a1b5232cc5395a976caae676113f5396143eca2c22467f695893f21f6515e244a1a5ec629abf879479fac5b3291224cec22d49518a6ca469a13f62a8ca7429330b9cfe3e23eb6d8666c92670f147d0864c7c42d1ef20a79fa158a13fbfa86cea1414eb3cfd0b6112a90ab5b2691475a89109156a9b8d26842ad44d9991f0859fd1d4e11f9fa444594733a7e85629334fdb257bb81a5b2ad1075c86ca5d0734a16ca1224d09b3329c1b52258c5395b3f42b14214adbf885b0b668345)
(k 8 12 0x62a7a1374a58a5ce74ea1532c652c548d540931add449d354a53b242f75b6c93dc382ba2d4e10e8fb64e612653b2425d4ed99b864cc43654b555c8bfd6ca88afb2f7b2bf8745d4c48eaab194ab4a288b5586895b650d12b69f5394833a625cb24548a99ea52ad53929252910aac9e52ad588518c956cf3372d210a8b0c3a14ea79aa851d955364ca4b962c1c949514a58a6c955364c5155948ad6c84badca36295f06098aadb220f5355652ad28a1e66e54cb194b15262b41b25cab6db770949b35356852d4d8a54eab4d069dceee34e9e1a6ada9c1c5588f588ad49cc63f0f))))
(br 102
(br 140
(br 162
(k 7 12 0x29e3e6c933122c5364e621d332f2a70854a825d0a43cfd5ad9558999ccf62b457ccc2455acf3649f85f48b149f93f998998878fcfd4e2859e033a452a2154f3f6caac6789515ea10ce49ab63e47db28f2bddc2b6bac7d2a28e4e667730a3d6e731f268acccc3373f99dcc50834cbfcfc9a93568ad29d0a0da67ab4568c3754e52b1fbc81b596ad628b1ab4af0b38fa3c1a90a508569a4854aaadb341)
(k 8 12 0x28e65ac42b4a18f245076a19d563392f623f773a8a358856897589d4856ccfc1b2852849e33c9fb65224ccba91fa6cfd4e2b4912f29ea9c2152a0914a96b42cfd5ad934842ab44fe8e2b93447cc29cde499cf44286d0920d33f28a155a0b451e724fd0a694ab66824250715a9712b25858f0aa1ce4b21f48f2428b5695448825ec73323e26cfd5a855893f4e45dd819fccc9996d126a79f856cfcd22141b48a4cc49cfd0aada089f99c14f779fd0e5ed90856c95b2b6a3a3f7f107ad973a3a3f99488bfa4429c6cae75d5a67ead998659e61e1365089a568d4a18a39670a459cac6c2ab))
(br 136
(k 8 13 0x4ac9bd6c9f98ad901435795d853b33029d931f4793a4dc8f2629d3d8c903eccd3b6110fa49b264d144c592878c590cdcaf77142648a7c7cd21f49512e1c46959b143493941a844a8211a542c94e8285933343ec227f3127264c7e8a322cdcc5210a1678b562c3e6f650c9998c90a164cfc5de670f4e8a4ccc67a670f30a61569a4ce429d42c9a290f9bcbc5753164a56262c910795c253a66c649f493055e56b3ae92e9d998b98a2a9e62c943e3e2561ed9298a55b208633966731b24ba758b53)
(k 7 11 0x193312ee1b355c3ab4535394b9cc34ed6314d10bdcfdb28f84b9cc6c95ea2adbfcdc648c1aa6162ad69cdc62a16ae2c439b15962ccbbd1469a7e648556ee832b2732a29faad5b538fc1c8f9a2628930499cc8f56c7da70f04ae7b27509a213d508b2ce58b270c5162d1a8c8d3a13b3914719ea3a86930f062b3ecb2b019f5750ce69227264dcc9cd26b7231a25558aa6c86a709)))
(br 98
(br 132
(br 148
(k 8 14 0x1b4406b7752ca223515970a674a8c46aa85091ba820b7b65121a7c450a244b128453e22429622dd475095c59850d95626536db4488b14295b10a2b695a86ca2452b9dde46cdb4da276b12e9931966cacb7f0a7a84da14f509b50a2e85d83e7451eb7750286f33b36ce4ae12bbfe741b54339276674fb5524d74b28da07a56cdb6b1773a1426d888d958c9dd1eeb3d1b25995f20ecb53810b91cecec2cd2f110e2d914f658a788e6c64f3a42828cee23ad4f9391665b52f11a983c942a70d250c441a4825b55d3cce4126b36c82ba7c3fc3d2e4e53dae9c6ca9d)
(k 7 11 0x41eca35c44525b2166d9ce9479cc9c25757a8ab655c91bb95ba0c8c5d5472ea6db69219e939ae8556735d15590cf54a2236d0974c84fa5e227d0d925e233d5984bc441b2a54b96e4fc9cded4f132232b149a88c9185b9ce6b7234ed4c2148cce4245662cccb6d368a4c452b1b10a39da893914ac9adc8d3b45))
(br 144
(br 92
(k 6 10 0x11113e21e64e66e707056d464fdce0e47e1e6d28633864865ce4f22729f26ccf87079bca3375368cb2148cdd4fb5d0b54c864a1ca326cf23250a0cf390cf0f2e89b1367920ec2a94da27d5d5ccfb4d)
(k 8 12 0x4cacc9ead4675578fc3cad8adc389e965446b73f4bc4c2ab5923ebaa7f6dd9856c7eef071735a95a54c9fad6da534a0afe9cc1eb615b56a2c56d5b3f8c8c92b74d23e5e41339945ce60e59450eb6b2a2c8f98dadcfe32ad32d145556d5688512342d54b56c93d57427ca342ab59225c389b4216a224d74f22f26d4fd9d0aaa97a7c38759f9690e26d3cdb416b55c38649d67f3d328c947d5b1b43c923a8d749f911a893fb8cf42a757a885fe7f875c6265461ead39cdc459872d28b568854f54d0ce1b516ad648b6d6c2ba79c3d3d279c8850f22b50acb15ad908556c7eaa4f4aa992554c9a6a14a9836d353d4fa462213e58ab449d169fa44ae9e44f67f110cdaab5356c7c324daaea7a1c44956d960e294ad0715695c276a7a4c45a8f0629e7f89a7c5e4dab129ac39371d8a69e48fa6f750adbcaab87d3d4e1f29))
(br 140
(k 8 11 0xa3cfc0db9950d74ba89fb08ba13f3fa6b6459428f32cb2cea3b64da0f223f9b36e669b3929a29f65ae8b2d76662b49e95b755767e53d47174ad29b0f14d6493f3f6cca442891123b19739fa14da32e852448fcfc4067ebb9ecb19169f93f36a7e9a08510b9124a7c4b8b74288795c9f339394586913329d0a9f043eb52223f755f50b419f9944fc4ee7e16a46ee19c33a7e48ddcd24fc429952b4f899dd491d8c188688d37347d233fa09cd5b45)
(br 136
(k 8 13 0x25291364949733925209f678b983d440b9b0d44865456933ccc5cd7294cfd6a7d28a948abd8c679991f28b299f815db31fbb9455cc19d66d90675a9f4366526d4f9511459fc7c284a2a149194a5c4c9333d85caf2b52e8b4a44b91064d92ab536b66a74d094ad4d99fcf42de6687ad2277070a764cfcb0957beccea2202b914ec927f2fa287317db28b341f36670a73285caa67b50c04939c89f1733f25e04adf6ef5f0a8c4ebe97d6e6619c9f13eb50bb87e66a79f9ed073584ca7ca8a8a31b539c85b4cb69554b54ccbc5b4b5389421c43da8493294b84fd3eb529a192a716b4d9983393eb510132831a266564a9e7e7b025cbd321c56a97038db579b48539ee7e25c51194b6da49593eb599acdb29d)
(k 8 12 0x14ed906cddebe29f7d3335d0874eb657227e533317232d3b94a7e5349d97ce42cd3a15a91544cc95a9da28bbaa2a99cca6ae40f6872a757a68790f20c773bba954e29c770ee6f59a75b21669d129a695a2854d192ad428994a456b253b45050ae69a1955a10f530ad43a6c226650c69b3da9c1ed413cacd3ad99f9292e4515b258a5f4d122ad28a2dc2613659d5ca76ca5e2aab32c2a2d6d3fa0a76731f1459783cce4ad172185926c8a0afa6533a799ca745251f4e8ad2eac6a75b3775283666ea2850add3b2f28b2913a2a6792aa9d9c98d0f29d6ca94302bc93ac94a68a4bdb22749487725ea6a19c9b69a2524c85d1b572136c956856a64a9ca523452524a41b516b93cce59f0f)))))
(br 140
(br 148
(k 7 10 0xb4d849ddd451d693e94f51cdb5d05d6cea3e0424ecf3b6786d09367d7ecaad175368cf4ecd9296c9a0e63663655699328fbd41cb2cc6ba47ca49b29f17e36542b1a6c3c17253d35922ba3378156cccb08fa2ffad56ced3e27c9dd1d633f)
(k 8 12 0x14f51c7d25f4d31a2eaaecccfa47d5aa713e5b4ea14e872552f27ea3a669fc68955b47d12aadb2b3c9fa1e43c9f29b473689509f9a5364fa1c43887a1b3d5ad915a53aca0daad6c8932647d0faa727ead67827d9ead03cd1cad9cd944fcf209f4e49b5d0f64f879a3db4da27e4ff5a8756b6573611a609969d9451da664a4e3e09933ae4a16785cb646cddc2859e6dae8610e624da64d12a2e542d911f2691f15ef2255b3770612b64d678cf6ca7e9a29d1f12e5b63e53de45992ed90c2268610da4d8f89d8c24325d4e1848fde50f13b99a3f8d678a3ccc25d0a2850f3f6c95c4b9b22654367843ae44b8b74a8af4998426906a12b8ad90d3329cd934d944b94e5d4a11260e693286f3730613b8eb3b132264a13a8af30d959e0614a8eacf6ca7d5b45))
(br 136
(br 158
(k 6 10 0x252912529f07d4e8d98f92625498aa2ae9f54e2755d68b24b285cd927d4e8d1053ae6aeb24fa9db08c94aea7331569481ccf6930f6d4882a7649a321)
(br 78
(k 8 12 0x3eca5a231a266fb653643eca6629f0539f6c22e71f4a5a22d27d574124fa1a52b7d98b24989316c97d5a5313663f5507b5c8a2b460e1a3659887b137074c63e1314fae5b25248f9064a6c6d12e59f0f089a9a979491f2261ed4e83e6d720d71fa48145937d07194b44948ab9ef36b9aace48f87bcd8794a494b3c0ca7b5386b09f2992995d74fab9b08b92cca694d4ab244bb3e921e43db243da1c438a4972aeacc12613b9abacf33d9c57593570fa9c9492927d24a5da333)
(k 8 11 0x1491515ca92a71a22854f290ab284d2243734c6a613164cfd4e4a469b25271f2ee29c878b47527e5cddcf654494cfca497568ccd3ecf2724a84d254a22a72968a622a729aa81e6521b24d5cd846ccc4da5846e498e6572cf17f9f90faa93f98ca4fb5d1b20a16894f29366be5b88fcdc43db2b926e364539b2875c95eee2846cae466e525dd9e0513cae5b24d0b99999b949f53e43d3110f325318f84c5a6a10fad194a4c2e57e4fc5cd7531269214ccfaa70338da9b27c1b536850da955cb66a74d)))
(k 8 11 0xd1187339a6ad1a29e841d949da7c28afe6956cdcaf8ad3464e5d48747c4bcfea62b461eab6b0cf61d5b7f9b9cc14e3fd34ad8f8ad6cae45689eac44c94e42b3eae13d1a65267ab4678ad94b45261736d058aa37368a634d4f4349722b779a28a71925152934a4eca10e4da9c34c328e655c98a79fa4ea6ad8fc1c1627d6886d26d5333c5b4da21c9f2969ad95c841c1ca88aeb2cc483ca44b93754662d92aa8f931177a9c7cbca6255ba913a887727c9369b3d5b0f))))))
(br 158
(br 98
(br 132
(br 78
(k 8 11 0x5cedf3914e1978530f6f9cc4c294ee33d4214aa75e86b19e5267f7312ad988cac327416ca8e50c4aeca97a82d925e50e835d179ae94f47b0c9c9ca5624caaa57531492f2db2b16d95a4444d4ec9b984d8bd53b245394959cadb220c671f46796693a3c7c2254a1b3632db2b1829ce14da089659b2a5594528a0b0539b29b4585b2225961976159916ba0aa9c6ca9315528acda21074714f2b049538da125112eb257b29)
(br 148
(br 36
(k 7 11 0x44e96aa5506253950d14ba5912ec889760eb6899b40da71c88a144448ceeb64e626d10b4a9e5644d07366ab2102c6d389364ce8ba313533eb2eaa09cd9526585b258596a5648899144ad4a2727bada266d192c4a725d50d74a3a561d45854a8b24592bd)
(k 8 12 0x154226b6389b451eb60a2915987d1166d0713697a91838a314252a2cb68c64ecbd5889f3ea47a63305ba5c9f4484bacc9f29d2247cbd2ab2106ca0f46899975d5299c122b725da2556420db6f32c83ceebacf2c6888aaa44552aac13e8226aa25ca35095452a42c12e89c8bf5b2c69cc4cdb8502a9c54a508589546895590dd432cd9aa8a564d74fa13952a44aac84595215a5622d667d6c48b2c93c4d4b5d1e85503aa86ba51cc9baa22915e95d364b6cac54d1350ce449d0750895c1c122714fc9db24fd2f630bd2395364d1cda73052974b22c452942d92229ca5cda14f2b1b355908a725d7a65))
(k 6 9 0x44d2b256136a54fe8f1f1752eba952a5620f41446ab211859ca329586d14aa3af5498f895aab0b0a795cee422ab1f051d26562e6a58fc2ca3a4295cec18ca3a963e2d73988cbce745)))
(br 136
(br 156
(k 8 13 0x284b31132cf4644d36b50a7318a9e16aa338c08a9c86aa8b19eeab188d11a9960897d9c91c1c166c197d5ce74513e4189f4889196383a9d1a2c72317b89cbd2e54452d6a0f5225453f5197d4f066acd1a6092313c484fc4c9b0b34898389099598c2a454ed90c19786753c9f9831390a5cca1b258d334bacc8f9593124bcfd36b539cdc3447a3686d0dad15095305b52fa916b891ec8523292f21a52a688be93fb3a6c4a945a4a9cb7e38156cb1f08d3254e0d2b52842eb252a3649736dc450b44608c13592fb992f4bd26de4a4b9c7d269d)
(k 8 15 0x30465d811a3bbc4ee37509119ee25249f6097118ec7450b3831d44c1bbdc563a29811a768eee89dd45dcc689d452b0a391831c8d2f639b9cc2937362429d1ad9b885beee1be27714f96314d6ce06561133da9c2a323539235a9ac8992ba6a46d964a7432712123232ab2f4b8bd1b37156c5eb2c48864a46e248ec7491824f9922ee97a3ecb12312fa112fa7b8ac749489ce8a5dd63059e252254eab1f0952ee626ea25c29c5e57a8dc42ef59a29b36348848a9d93234ae6e302d94ac51522245b363949810d24497928ab1a5749b98a73585ea35b2912c614f2fbba961636caccde9f0329ed4e14f45136b53589529cbd6cb253b3f0c913f4d9956a3649759864dc46cd540c28d5254e32489b88b8b66aa65a28d90b5c48892d5b2c9276224c9c493b6ccac4484faef516cd566e29cd916a244b560a7f2b29e6cd565321))
(br 140
(k 7 10 0x12313fc48baddd899d865ab432d5ac185a44bd133c094ea496b62642046d568777046ab53990a93899195b2cf49066c855acb16a5e89ca469257cafe1caacfe42a7859942ab7515d56ac6ba99d6a2b49158db2292b128e9329236a7d8236547175a59622d4c185d8e7f29)
(k 8 13 0x12325d570544e632dd6e21b3714e6462eb879dcdc2a775458b5e1c57e8263d3747ea7751626ca3ec1aa8cb05952b64a7c7e73290d98f8c1aa654ce7519b85466ecb28a0a346d466ed9918a9cfc23eada2f0e23f5312327ba8cb60d54192a52445aea4be3a848da46c9975545ce44d98257e7f2b94c1c32d1f33845b24fa25cad47cb10ce9b27d260cba999c91e14a9a4e55464d4e7e9310620e93539963248f927394594315414a599c98118d92aaa2eea5d4ad045a9d93899f8cb609968a1d49130e9fcac8f88fe1c8fdd523550ad459138f89165ce6530b))))
(br 102
(br 136
(br 162
(k 7 10 0x695ad2497a84524a12b31948d8c08d2467e6553848ccea7053cff6f33053cfe67634a89b9492550e2c66b2a2195527b53cfd42c904be1c64dce5e0cb770956ccc42ef3fb9cbe670112f8090b4bd2a46501c084c74631b87d0cbed626eaf8a7a9c8d1e47d5b4c446c8da339)
(br 90
(k 7 10 0x2cc1dd262bc676ca6c9c99e272956c89f8c990a9c47e722eea79fa549fa84d12b93f27f812e295c84193819f85b8f6a724e7295284cb371923035395953244c999853a6d63163338a797cac4392f4db267e09553e8c46895346cb1f14e978d946a6e72ab)
(br 74
(k 8 13 0x15648dbc64a024c6c775091e544072b8112fb8a02404ce48ec77548dec80ac65f53795d5c8cac6958b3808ab09d5488b55a9d92d93122eec9c090bbe92f55981303779b89f8c129f02c9b29373245ba6f010d93253a13fbba76dea98d99bd8eeb3311f648d95bc29f0a6cd4e57090eabe8751a37d3d86caac6ca673746a1613b6f1b2bdcde5e56cd90d92cc8cc0ccea648c48d1a97aacb5a462347597cdc6485926d1a09bb67465915795a6efb53c2891cdc6c891a8455c66de2460aa866e691530b26e8ccbf2a09fabdb33729641a8423c4c5369d5489d29c9b55b2452c9b9593f9894b4cd578fdf6cb39)
(k 7 11 0xa9518a353b24464c93ea4440453b266e04c7127b32aa453b253b3323f090549a37d4ea6ea9ce429d924e4212b3479f4d14689593719e4c4f6a7648a7605a54e602a90a764857ce6028d053ccd928490115629d52c99ca84cb65))))
(br 132
(k 8 13 0x404404ef5715f2b25616757a3c7c29656506ab2112b1425292ac951e3e28e95c7c55e57219da3c61e7254c6ca96025a41dd3653d5cb0a8e5651c7555468a949c961aa92b2aae62a777a385e9a3655549357292548a9344eaaa94a193414bc1d582a6d4d2a7f14a4ab663e14a50af451cfea92ae2f5b2344ea196aa2f4a93454b6193a7412b52a84598da958f829ad941a5450df452d864e19327484aa8b7c7c29cfa58cff27b2cae765a4a9d5d270d9599463651fb7aa6951538fa965eab)
(br 140
(k 8 11 0xa6d54122a7c6dd447d2a555633907532caf5891fa0c8465865c9c5ecfc2c647213292f1b32719e122cf3665f3f4a819e5f3923eb195f2716233cd997cfd6a48456ac52f504998a717b2f9f941909942be5e58e6629c53ddc6c867b389b53cbe7e95175998c595f2f9c96d0faa709b589b253cbe7eb5b7829d5ab10a72ca3490ab74113b468914ed62486824cd394852e651399189cc8cd248d334feee06129eeb27a0a56faab0a4dd4af9c8a4964d93d847e7f5551c15e5953a3f3946850aea56b6455686baa9eee29290dde764cd474fd1f1859cace9f857efaad55457f0f39909961745)
(k 7 11 0xa732c596e33b056b274ab2aaa25d5739d4c366460c1abd5683370a75e854ccaa722c2b4e7516c8a72aab165c1c55e7247cce3e91f27357498b6ab665829ef29313149ce498b24caada2c2c56856d154202b27356cfeaf455780d9cba5c1ed96655b2a74ecbc55ca9a9a0d954d572a9d2d619f87a98a6a8569bdcde5f39097171599dc4da9e5e57efa4bd5516e5392e6ca96c2175b4e0c5d693779bcce2701))))
(br 132
(k 8 12 0x285610a71ad069daac508a152842e22a1a28a7c2d1314a3655db2c9d07292ae1b569359b2584c1143753a91f4a4126baa1528ab275274a8aea7404dbda9545ae9b329b19290cb0caa79f983450936594e4a44a6bb0b6888b08b499b447c4949a4542a506ca4449d2f3da74ba60a571ac90a1584ad94933aae4e0d15282ba95577d13f5254b611072eb77aba7f5327eba8bdddd074fc9a14e97ded3f33d163e41c58513411a6a9cbcad8675396956ceb752a697d16534709d366c260961304ea1a224543911564e9826355d3649db0d244ea9d4a20cb0afc4bccab0a9cd12ce625672e892a1a29450ca4ea8b8913b54d458fb049fade29d6f1b353c2c452b2b)
(br 144
(k 8 13 0xa0b6430941448eb751b29493b8c832c9248c6446931075b5de4caa985d1429512282d915275083dbd37a0a176505f6f26585d155b71052afc5496aa73e80c2a788d1475295122de85a9a6d10b3add4538cb4556885ab48595d5d5123056f2ac8910bbbdd55aa50673ead75204356d4d2908729ea694941175a9ca60e23d2985a9415615e6153a26220c29394ead85d171ac90a5a08488be43e2e5229e220d15a93fc0ca429d5b4585caca9a6e156b11634d8c8bb9b21b25558dd432d62c18385d6ef37060a6e8d6c9130715719a089b95a162c165d3c5d68222491122244aaad58c9c29927ad91f0ea56ac58313948d914e3668a10659b666f771291525994ed93e8549b26511f48929549d513538886a6b6a90418ea65226f28cd143e825eea654490756d45488d15aca61755)
(br 136
(k 8 13 0xb5044d15664eb042d424d14caa90a1a292a284a94656a0d625e17230cb85ca6c648c6ca271f02ba55b2156d944c6ccde3eb307525512cbaaa44a89822a49d04bd3153dd5b265aa937112a708f22443a8596539d4538cb0459edb2a74486b14ea9509968a30453b6423ca7b79269d4a838b6e1f496254870fa9332a9d6ac91b23672a14f5d2b2c489d97b66aa1669d1b2c4a344eac32f42d6b2b12a0959fa868a4fca94656a1b29db182455150a74545634e8671826cd8eea9530213a61ba87b53ad459d961129d53814f3f509a27502754f3f449942de5fcfcc1db889304ce95b88cb153918c65bca99fa9ec7456490b1b29893fc093f5374acaad65733)
(k 7 11 0xb1608c158db20ca0ab8d4ad8cc1be97d9986cd54bbdbc5a5634d1552d6ee2aad9c5cbe7eab02c4599d5235daa82ad55b2122a3e2433ad34d3056a32497d1e7f2915551d6a2528593f65d55474892342c21691aa93fa3e24ba2529315585841b4e964aa24ae9654a6ce9fb655a2d6b31234693f85ab58345))))))
(br 162
(br 102
(br 136
(br 156
(k 7 13 0x4bd33083d951f1f1078f9331031f4ea54b295741c8fa66b2eb4c656d653650bb591f478b9a0f65024aa4ba32a75433108d2c9425acb50b346964a1c29855ae92c530a61ed22e6cf30ab9ace3e2a416e6554da4ab897dee6ea198c044a8aea55b25258a2679b3d847c1c2d749629b38915e2be03ad4690757617191374e92f17b98d963e19c40adc19c9d40acd8a1668d4bc46c6602d1)
(k 8 13 0x142246c5b0891d469221723b1949091a349132a9c0d6a484598a74caa11238f83283d8eaa74de6e6211f53b6632956482c797bb827a6eca29e4dabe173109b29d5e316e626e53abda6136a7a997754c408ead34ed671f30a29ee62df73a484d96653dcec32f80cfc1599fb16c23144a98b3fa48a12c2a4994318a79fc66c60caa71319b89fdcc2772f3127f1953a5415332cc53a2621ac35d25314e9967ea164815f7754cbf3f292292812b8d1a994946acc604d1579a62cf5957d779fc642e7779f84fcf65b9944e92ad90654e92a4dd4213f329ed4ec9cbcc432f51b48af2d35159973197314ca53d867f2f80ccc26c306a6b709ba9c1e3e13b69c7e6e34cc104b996ee34ebab3c66664dc808c19996b67d265e324adaa4b48698f5521d5012859371068a76ee8f8a1678652acb780d26630f))
(br 140
(br 133
(k 7 11 0x14220c5ccce954dad48fa7eaf2664cd21247b96c831445d69b491a675d0cb9fc870248d334aee64fc27e9336e6434e7e95107adc863ead1961063652a9b5a832d0e9719e3a90e9b09790890cc53f2e68fd34da9356891ce4239973f080e067e9703b32cc0a5e7f775785ee721170a5e93f2475f90e044cc93afa8f73147bda4234c64eee586f7239fc7d4e65)
(br 160
(br 50
(k 7 12 0x23f2304ba8f6f60ccc5fccbcea3f2711f49d5e2dc67db5832b080d3447cdf5b9c8bfc7e4e2b6406eeaf30667672b65cd235782b50659c7d8321121648915991f5e82b49149cccb6b3c246aab095b3094709342a9d131fc682452733166538c90daad49c7c535754aa42cfbc853a441979b4384da44d11232149ab58a15b210b0a248553af45e95a956c96317b3368b087579cee71f1adbacce033f)
(k 8 10 0x13f21e8f8bfccc32d5b1f202979fddc4ac43cfc406e77716f33cee3e0af43d7c28caf4392f7799d9c1269513f49b446cd755a1828d59d1c5390117348c21d2a42a9e7f1fbb8ada46aece408b618fcfe8e8f0cf2693f285b20879fc7c8d2c64589da3ead9fa4445a7ea1808d926653923485b2ad09d9338fcfcdb0142842a9ccf23e2448f99d4e2bd9e6113f8f89fccd4e13fbe9345691aa69859f7927e999679d8536e6af5d45ceea5ce9b3f8fc04268ad23e93d34c225d396145ad5a9caea3534b652aab))
(br 157
(k 8 14 0x224c50ad4e50fadc8435b5b56907b18d0a9cd92db91a3cfc6290f90a7e059538bd4a86756a1490a924075a12e7522c5ea16da6521eb3a7e909cc47e7e2b50f90a3f42484366ff6d2f243eb6a3e2efa47d63404be889317130f1478f93349cddd1efe224919a68517a7553cfc43eb7212bddc45ac69f8a71074293260e373e4b9212db615d5b22c33fa39332fe556eb3f4843659287a0349be8d3cfd21a681958a4fe022916a53901559ac8799e4fe6680a5c2be7212357ce6fa4069ad9d69272bea70ca4889719e8e0cf473252a19299a3e61599a3c8d4f3f31a1951214e65628c9343396cd27128d)
(k 8 12 0x1734cc14f7d32b6414e57df5b229e8e36547c39473989fc7d1e27ed924e15ed99cd6c53a4f3320e2bd4f1fd6a3432d1f3a8cf27f1fd089127e65628912429f9945698527f5d488455f52aab6c857942cf0a732b1414eaf328a71942ca5448a8556d9064a9d479fc7d1a14f331334853f32b64f78902b55e879f95519b4598c15eab7b1619fd1c21e7e15abacfccb33538cb27f1f053a3523491cd8a4cca48af909752eba12df89149badf429d9256eb67e65147c2ade242ad0a710acb9fa444293f56a54d22448346aadb377))))
(br 128
(k 8 16 0x2833f0cf1a64dd36af392ae55d369d85bb4c58cd39bcee822b55329aa097398a765f0f0579676730e958a129a8db3d945549d052a850246abd662ceaf99cbcab8cf127470caa7bdc2e7227424d5a5bb4c5bd6e4dcb0ddef665c68ddea65a45d55ea5177baacecf331732e6255a6cf1994e95e55d4769acc5ccd3a3da455d37c1a8f5bbd99f173cddd44a873cdb4c346b799b3ce434d7357aae59c2eea3f16f2c28b2ab377c6eec9beb466ee6acd5d5a112649b42cd12d10b32293332aa6c26b456836eb6d2890ba1b88f36aa419bd6ccd2a3373354d52d9ba866d2bad12ac90d69852ad9a6cfe831f)
(k 8 13 0xd930462b0e315835b29262839ab5b35109db049d893b2b4d5a08969ab4569a33b8f85694a934bc44949528835bb058b0f0c9538a0a4655e7f5b32c34c9a41996810b22a465952d9bc994106d3408d90af3aa9c458d3498d94b8a953d6ccb310932bc8332d324adb26485aa64c940859324528d214acb2cb64cb6d5688310665ab40e69b41996a529c4e4ca5e559342acce6aa4e4ad29f328b2aa95824c97659cc6556cfc9c86556b058b0b))))
(br 132
(br 78
(k 8 14 0x5456f48a73490157529cee67707326ee767a4c3c399365968241cb79d89f07752a8c5199e2f54aa785cac294a795ae60651de76a52f52606d658a4b0536a52dca714f7d16f6d05be17124fe22bda9939122586569cd045eb5a68d73318bd5290168cbc0986f23696234e73b59c7c6c8b32967619eca03bd9c97c2a033b47d1136911295a21238511f508a13273a5d0cb44a1412ea1b6c457b2909a2854910ebd538b717d129941ed6e2dccb4457aa10b32694e8d488bd28cb086c9423b9752a4ad1101ec824932845924d3615ea9d9229e9729c3452bab85ea9ede4bd1f14e009634bd5f0a3b1475992e5394421d4653d0d0723)
(br 57
(k 8 12 0x3b92ebf122b3091a96c2244a10c94883fcad42a59c8a08a2a5608948c9c4a72a105160942a52ed741018fdcc4a9a21a29126c8d7e09cc06e71f19f23047cc295a392148d2e48c2ea5460c85b38d0a4c2e56292c1908cf91d754a41c4a97d12b0714dcc838c13bd749189515e3f472425455b888ee9759a344bd2e47c8722c4be1e975f817d2ebf23e5252e5d5285744411a9124a5d660d19494791d6c586471916daba16a3cad46bd)
(k 8 13 0x27ca32229116ea12b680a7620f5b53cd9112ada573b2ed7412f8530ace9b542224a7ab6b6a462250c64a8ca742af4b28a736497cecba2df4f47c626fa3273b5b0754890f0aa097129150993855e92424d4216691286fa1234589194d22a10bf24e3e919791834990a94a484ba44be41acc4b92212491dd5712eb492c861012632c945b641353224a4642a70a4a94406e2a4a9c51d22b38f9492925d958a4a9c68dbc2c94948afe477d1235085fb0483ae6a3a449759891d244fe3e91964244c64bc854f6d4683392464a842466167ea12c2a564a9c48e56852462db2948e8e87a5d7a65)))
(br 136
(br 78
(k 8 12 0x1715bacf3320229d933f2e3391960f7335b94e55149489064e5161273b4fca4ce4ae810b54d8406ef3341d4e2739b0df0159b6429d9241d9f9ca7e149aaa445854ec928961325391933fb7c8c5544da9f01409535e93f20e4052f531013d8b34fd9da259c49afa43d6b4f1ad10367ccb4693290a74fd925456faa84bda61e21f495577a5845ed544593fb086317785b135510119ece53cfee749c68aad4cc9aee6b4bdb4d9c346720f4949a37599d273a3250119e2926560c3c91ce6db2f)
(br 94
(k 6 10 0x51b246d14e20cc90e68d51b64aa85787841d543b8289de4217e7ec912f0f51841d554e8509ba0cae25c57097b49167350839926234574bcfc978933d88fcfcae675990b0a420e299495c9f9cd4691)
(br 70
(k 8 12 0x13b0ce59c6d6097f067ccb23639fccc998623391634b490b348d546cb267f1f18264559292233ad566aa919f860e8d1f9cc8c12ec159891175185b25908bad86c966aa18693215384c9ac4b9b45ab4459c84e627d3f55ca710e539acd95c841a9c2154e5713f53b642aa9cc8c47e033f53a2c2d4ee4bb040bf3f5399d038d2c229c9c8a412301aca72812025a820259b8ae4406ee8153b663e09da7ea7b9845cfe9e22d3bade1642246b3ce42e7018fcfe334d059d4487b06662e68b166c19c860a4539918b348c5984d99d72c19794910a2e5b2430652054e41d72670aa9646ca054e20ed95ca2c5989b26e9f5cb06436d)
(k 8 12 0x2dc329665c99c329728b0b927ccac124223f019f97108123e8580cfd2108fc067e99ddcf64a42048594db414f3f4a50b01a9894c3c4a50b0112a2d50250ce6162849fc6460a7ead91643c4591960ce76a6b2668c8b522d633067373122909194ab6448d29c289fa14c1c8860ce494df4ca13f515089cd9c4fcfe3281268932667b27c4896a608b0c6450ce4ca565190952ece57373028a453e1949b95d6e04fc64aaa15aa5cb384a5195ba7d8213eb913e8cadd1624459a5ca124253e529f2ba04db4d))))
(br 140
(br 148
(k 7 11 0x8389360d946c84feff894289726d825d1b259e3e04285b28d910b40c7cba24e8513f50c7cdb4d12e4fc59947912968fd35221070f09220d7220ec69fa8c0f72b9fa9d0abd0cb60967ba8b1d34b70e6439651d98147c429836541a036718345ac75d8797f2ea60d043391660a7cba8a7a08307075b29d3f670854589f60d764e1979350c9b191bea14539ad4f8adeccadeb6833b0a7ad96691c7e7ead)
(br 160
(k 8 13 0x2cc48eaac2a9c59833a145d4912167f8515b91c854f8d06dbaac62144fc9a46c854e15b36a456656cb360d3412251538244cf3f6589320375183ad369812b680a45a21977527648d173f13e32c5146b0642ad0976c9632b44fcd2a742af41474d234da2356327ea697aa317a46a2db2064c869b7558c2675d80899a6c5ea8d933f4284d9744c92a2689b27cdb4d0da27ca24ca3582b915ab9a462774d2be406ce90ab6ea6649c9332f53b33a44aea66d9b191f15a6d17a4ce768f89da3f991893b5364232cada8c8fdcc0635dbfccf028523e1968d5997a17347d0e4d2768fc044cee641e768fb2d5a919f811a674d8d94fae432d1ab304cd7e9327c9a27d0624c487168d65ab58273)
(br 133
(k 7 11 0x12227e8b2937d42a9c47d5b5a92153d34539964fc9fdd460923ad3689b56ccb136a790ab453af415a879c818d55c3ce5160ad4896b3924733b182588d1bad441996ad608ad50d3317b490a791c7e7e810832549c922526575d10f6452aadd356a32c6d484a38cb99a7e9111f9fcad5a47d634cc9fa8d7a73139459824e44d94e8513ec1be9394fe9a08543a8c50cea41a9d7ab9)
(br 157
(k 8 13 0x29cd6c849fa42bd2434d1639584d2f4538cb8789393ab643652ca9597d091bee267e244539a2855e9a42ccce59d8261e7e30460a73271832b0c193c84d2ac73f268539999f89fa4cc1d695b9099441cb53391660ccb60a055a9f02f8da17c92c15992119680cfd5a27c80ace560868527e4853f45c8d4e244855e84fcacbd10a22e46a75c89fe456b051a4dd49f95b90d3405ac1ad93f99eb41885f599a290977a4e2493a8f2b10a215a2bd39885056df48094f4d4894d1277d428d914ec4a14873f13e196ad4989f298da67123a497358cb7c8e7e47cb2c9c2b4a7adacb8790a2c4f890b2d5a122250ef6f59b04ca8d)
(k 7 10 0x32c539749fab445a662f4ad9f829e7eadc49a45f57713f6ce24ba4fc9c9345ccb9935b28fe6e9a29b3f09fdfd0a22c48cfec3775e9ec47ca18a7b7977a48878f8c67e23e2b2cbbeacd8229eb9dbc58d4d838d1a38d15571339155a4c9c51c53dbee617e872eea78fcfd168d)))))
(br 128
(k 8 12 0x16342cfc276af3927e65a9214229b5d2ce6db2a933f4286d10acb5253b290a54e858e6f3ba093309ba6aea0eea54ece65e6049d9b4459969dab4ba8b2ab59e60440d969a850b74b94952a76530f2a62b54d10a2cce75129a688a6a548d5986cda6ea11ab3cca76662daa6a44b68b9a695a85036ae53610f335380cf67bba766f59a767e54c4e8ad67dd4c1aa74d0b354d5a15336ab6ea2cd53a6cfe522e68b0555672f5d4ce19e832ce39dcd169114d3d8b92666520d4a25e666826f2768d59a76731f)
(br 133
(k 8 12 0xa71322f893539d45a8e70f132878be65893d554f932864bd435eca192749e4cca20f5339842c3c1ccea112832aacb87ab4309225caf4ab750bd2e36d47c29d7a244d94ad55b6f54ea322c9257292e4b6825ceb6ddb8c456a64aa89f26c43a1a461938d2db71065b657956d552665c9cfc9c84f92f6d0b946f54ea3649fa3f711074dcaf26097a9a0c2d5029387b042967256d1f1298789347e736da697a2735b1646c8b36d2ca41939adde55a29a1947356d6c55eb656d7b7914e5c53983db682364318b99fdc4a4c3c8f826d6c2e6db4dc08a6964b92836d1416cde4dcd254b394695d2ae53ab4ab89153db4272a54fd1a5ed259214e5754b39264bd14aad04dae51a29d7a2255a85139529725e8591128356b66aa8b)
(k 8 13 0xc1272aaa2c554366aa8bba846b65836f17a609392eeacd55175b05756895b65732575746d444e43acaedac896d1036547d6a01d55a5ea173a2b63f53aaca43388515a739f81b3793289b27d739b32d8217a17b55c9a44be2fe165c69cd9bada4c8fdcc568b9a7c21cca39ab67f532b632d2229cc156c8d1617427ce64ad728d25229b5b4dca9b2ce6ada8d04ad92e2d4296b69ba928d27d2622c4dd2f515191f56cab92e2957e7329293a989b96d2f6936529aa9d465e4ecc114626f75112c10a5baa4cca17ab714a6728d7383177306b65d5513999f5757353a085bd049f27656c93ceeea2b58227f0693127ad860cae93458a6e0ea2a3106d3841adf0e5945f9371f83d4e530f)))))))
(br 136
(br 98
(k 7 10 0x1673f27f33043256675a8952728d5986c89b16b6561672b3226b740d4c958b0cae7e3459144c50da49936666132328928d092a19ca748092395851cae1e0599be468fa344089b95d95539c96554c526e37556c2352ab8b666737)
(k 8 15 0x5a5a29d2348786d64836b248f89bb4e73015788159a849b9019f89d1430134666292368c94055ea1346ca484486eea9ced372566485393750abe033fc2a144cd2b4e901293339b9732df330b780a3f37bba1604daaf6f99a743449b99cdc6c887984d9cda342df31131648c9526df334e85c549878932dc7b80cce6f7742c8fd4eea47d7727236656365014e49cdbf5aab20240447e039b46aef371b22dc6ccfc95ce60353c282670fa493f4e6031f0406c7394cea6524c0c066f2b182525378790147c55b267331b2a546894223e933644cd266ca06a6325310b32bc7c9c86599a9c3d89504aa1b2b3c4992ad99b8d11314a91f68d4c4652a68a3556b5))
(br 140
(k 8 12 0xb4cfd0917a2c5090d98fcff0a852462c4bb90112e60a45633b5070a17a63235232ef414a89fa3467a8eb10adc7eef41aadbc196590faad5885bd4e8d6c9010fe1267f3e8f23045c4627948ac4ca14256b650112f6c85929c80a6e925ea435523e43c9158827f2365a3449cdaa16c90f0a136cfe03854289fb3c505850ae9128e7f0128e51e7221c80a5cc8a5f479f8aa99cdae164ed92024bdb21416cc8c6c94f2f9f850c042c967bab6ad99c97723f414be1f6f27e1b2bbced1a634cf273010aa2ea2130b66837d4a82cb6453ac4308956c8a714e1e4594ab651a26ca758cec2bd9e47cc226ca75889b29cad27e10a3ccfede956ccbd6aab)
(br 144
(k 7 14 0x192524ad11b85528c9b2ced41083d556641d362d452907aaa2662364a89b2b513232723650d9194c952907b2cc4c3aee1b29cc2e0f55568b147c6593657c2da2177aaadb0b0cb16d2f1327f07629130cb552aaa50a52175544cc427264d96622d289aaab45a9b241d2f15a5ac2eaa18313a4b15020ca989a21b36d4c55ba534e67d94162225b377a0d551f53107569a2ab)
(k 8 13 0x10b0b142d3a42c292772aeeb2fb79759bc3c898d90d9a9aac1e46db4953ab9370a7536ca563e1374ad534a8baaa777688bba6d37a4c7c5e6ae556c255cbbd266f139989558412f954ada4aaef412a8956b4d6326629f498f867cde5f7587d0455ca7a989dd4d371674ea6e26d3ba9cbe1e26f330ee508cb554b3aaea1a997b2866f2f8984fce773092505577d30e97a7e29459aaecf6f19d256ce97cde3f391b2938898f90f10a32b254244c14285142a5162479566dc296f30b534ac7e0247c8fb44a9953898506ab678fc06722aa113586d30120eb7c3f4b3b21e2842861ea3d853a43d4155c9c0abda6a70189854ed3014e63e26c4dc4cab0d910a4054acf4dd4c5950a2854b6187cbc41a3e2c52fa3c8e9309))))))))))))
(k 0 0 0x0)))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 112 238 (0x20800408002000000000000000000000000, 0xc0282000000000000000000000000000) :=
  (br 148
(br 145
(k 7 10 0x1530bd94f48eacd6123ab22d276b1822f34550f025562214256d54c9a4d6c62d16b58a8a8b6f958a2cad7a2be53f566b24e9216960a84458c5a8aa422caaa9e5dea3ab54a4e770f171a1854b24aaa9f0f169648bfaa61e939d828c8bbf8a317f32a828b0bd508a3b896f3e9f0a12db26b72d)
(br 167
(k 8 11 0xcd31a66abc4384158287bdccc578c0b74c0c15831510e5d893b38b4946bb5beef2d15ba98305367709b6484d89b20542775dcb6ef870772d32dbb92d25abbe0c8adef861276b60cc0a9224583152d32d09b43ccf36830516b6172dd46576a1c0828d4319a481b6d2a2aec66cbc93550d6d76772b79f0a11426b326b6605614ec8ada42f583450a13ba8d779396d7c99933a4a5a21ca4a669bbd96f10f7b149499492aea4aa4d7abb582850649850a0c525429bc9ddc498c50c134a84d69f5d82eeee9b17754a4cbfabe6706096d5212d544b596d53ab49b061551ddecb0ada2aa5095ed37f99a1e770f)
(br 68
(k 8 12 0x2667b2ae99a6d2b2f61aeae19349ad95ba1ddc25b71ad94122b49084cf6df5721e2bb0f9ea830395d7c5f9576e9578795f22b0fbd86488b5fd7c28b6fa4c3e0629315a196717f5b4445061f579394369d6f17fa08ddd7a92830ae43afc58542818a128b67a4c3e676b1692fd5fb8887c0c878b4e6443f3284dbcaf7b56cf62b643152934d86ec55410abcf450d26df0f95d4c4386ec252dbb84cccf6755c24d33abdfc84a5a40ece4ceff9b379454cc849937709337d5d7e0ad9f55c96a8b5baf81bd53570b335e0c5861218a508acd596c18b692ba2d52934ce1f3b)
(br 79
(k 8 12 0x153167b5aa695809b64d26aa0dda0e06ff6b99b868314695936143bd9b4604537037fb5ccd064b484969ad8adb4f81446d7270bb1d949ad88a9818496964e5abba1ddcb79b1ab9685087f2d999674f6ae2ed7b05dd26f757bb9412f435767a0d5c35cac0b91d86747d24a49aecf33b5833a4ea70f192bd8bdd6d3605091d77152b72d0b89932dad8518a12dcb5779355e8640cdd15781b2440cd61af0615c6b5dc3e575f)
(br 189
(k 8 13 0x9586f57d1d2ed7220d5f2bf2b60b744cd8a2857705267192d218b69848bb9396f1065fdac2feff3b99b248186fab8afcad53a482da2a6ff5155f566b2ee7614240ea259e936b0a9b6cee670f256a1887d9c3ddbe6610f9595c30f43d59ac585420a143c3e0659d61a4cced628cb786ea136f2b9eea643d512ec2c237aa6aa43ea333266427376706b37d5e7615740e7a45450c3e932b4eebe471579d93304edbcae16cbfadd4d3bd3899a1f670a13d8bf4ddbc43e66b3ced0e56cbb66c87286232a993a0c5490621c8b56afc59d53a48a911f830a2bb9dc3eee26c40e7a454284ae5dc3e932b14222c771428f84ceebe1b)
(k 8 14 0x2766521e3881befe157330f62aa44d848b144eafd5e1c42766b49b1552c930243f3632896b543346b493144ad5387c955210fa4aeacd1229993395a1f5142592a11091772dcd84d8bb84b74c9af92b324de57d1d3257e116a119c999bc316668787ae4b596b54ede0d76b54f0e5fc2933321f53b7efcae26621f274cece0aaa92a187cad33b7dac87acf3b43983133b3887ab68babcecde2568b28c426869daec4aeb6605154ad77870aca2a8f5dd5ca18c92fcdd135c0a86576faf92b11f6724f5b28a21f6f16f87c0e5614949cb79b2c2a48a123e070f99dac52503a8887d26df5f0219476f958a3add4c67d7e21d538781925dda65b9bb385d850aed1f9fafcef4e47))))))
(br 132
(br 92
(k 7 9 0x8b087cb67643e578329a05d87cae6b6f11993850b265a26a26aa196de445abe1464337b16575b077c18959455be6aa11824fc1d51f87a0a9b2daf95f04f5081243e4d93ebe7708e12423a46be2bea187a3e76bb)
(k 8 13 0x17f312821baa3a98bb9dcac5da86224a19dcb41935b2ecad9774da185c61f659d8499773b988afa7f41112aa8a52ae2ee1ea1b2cee562832b29a98887d0e6b5f0bfada5b3ba2856cf64dc9c2859331086285472ba9a048c8bb6489fa835f1762ee1f3b96856ebf410a0a5b5b21ebb50cee564ac5365a9ad7c87895a1e5da865b3ba293b1ba5ed935ba981435f96d3450965648346a15cebf2b87cd6de8f13f968afaec5dd0d3113fc1ad6a9c9e9a15d87d243750f32d146497f312320aab24da87e9c89192aba1f65b08dda2cb6760aacad82a10b5cae1e5d12a2575f2f543652d287d4c43c87a62655090f56d166a9d))
(br 136
(k 8 13 0x131149aecac54afc928b58ea57412a29da4a13a5cd755195b7416b0b2b28ca46aa5d9832769102bdce76bb92837522548832debf43c2c2e6a292e0cb98b93745486b24d2233ad4de2ab0b5fcee3a0a1a48d554ad41bd225f89d9bc85a1d6b412b213a5a9bd72dd95cfc9f850522a6d4405148c652a4acbb52d74959777d5c84fa56876a8b5ab7552832ba9882d6c556b723123b886355b50aa6ab6ba2c9c56d0b4f8d5079bca2451d6656274cda9b6905ed653a79465762ecaed649f8dd285aa7928a2b72336ae255c4f6f2b595a258249450d842864a5ea749fa8a256834391d9db555208721ad4c1a464b05a90f062af3f2af3b12e171d19f91a169f0a6a768f29a9d91ee65353b2daed732d)
(br 140
(br 92
(k 7 10 0x955858715f43d4243d6512a4cecaa1a8a74508a8ceca14a8b3285aaa910e5983ad5d313b847cfc2ff65a8aeb339d833aec999770f50ad4176a1a08afaee6252559043a87061e57b419989f85da869f990a1bf8a187d866b15050d3f322bebb12b5bb08bb56e9a60e3a0959996ac914f99c3c57c4f3b84e91cb547aee7616ac908f5aaec649773f151bf99211f735dcce172d)
(br 106
(k 7 11 0x2b411f3b99d8499a764dd040c28f57b3426c895acb4578833250f4e90a2bca4b16349353eab4b59170f8a95f09fb489faba1f4d0af9993323e1f3b6684d702ad2929a8594d66266d549aa770f5aa8469e4e504b9cee664cc9d9c49da9aa1669332040b687cee66a1b48812aa8e9619d9c45c50fa6823666c92e30f9da865aa9)
(k 8 12 0x1274c443d3349ea28122a23d766684ee67515692d12782999236773364a84b490f8a93310f4295b6920aa6c9ca488740a8ea2b10dd255920a1a793ec99684d522b18a95115796b24a893b1a7020d7552ee62a15a8545759dccc43e768ecb55213b96b340b35543cce21f3b96ad42bebb9f8676690fa8a2ab10af288ce4fc99d456a4cc6766812a4f9dad65ac947849244bb28c348694d8675dad441a1ecd14234850cb5335eaa499823aee2a042b36d2a8cee1eb127e998474d6814c499a1ea196899b3424d0219d432d1a93f135c18cd54677330c1a1f352a5432d3093326775054d65432d46b253b61)))
(br 152
(br 100
(k 7 11 0x13324682a744167e27eb7a85838124e4ec2937d4ec16662bc50b0457e768288562ad67f69123b0aa62d224d7f3b1535893b5f277038e85dad5274ccafaa630b7f99a4e9d82d441133babad216d6a55d771125c542c12ae284b595dbd1e2849daee950f6abda44ed4d2b2306df950e895524723549d3a11e4f9b416534943612674d4aa7421d3e4d8abe3d414aad5721273b42c9dd5c9590ba4ad49dccdab2d)
(k 8 14 0x2bf1548caa8afcfd158ead442ebe2763abf22aa292508547dc6d205aa3e7f5f5dc1496827d1241a3c0d28f226d2658284da256a27d2d5a442d2b91d240d2a2aec96dbebe10b2ee2b4113385cb505418b7cb6468f105ac92b34a74293718a843d265ad550b045d8a1a670b0a3afcac1379b2d89f9476527ebebb968bb10b9fc75230af84dd7cb70b8e8afc2c28ebf6f95827d025b0953b9414ad1d47d7d772d5a857e16b7cb414351c2e5a81c757eb9))
(br 100
(k 8 12 0x9d54c4eccc16ea25a449aca9ad461e2c45cd467f1d2760a9b3d8443d3a43d1ec1ba82c39550a743ea0421487a772a355bd3eb0466d364ce76cdb4812ecf6154ea32511221542112af10a36a8420a6d2154361478496c28924a8294f2046db789a8d525b0a853a22455cb64ad0b99a85aa036a846a9d35423ec225687a8ad5732d0916a8911228f2c24793b6ada582a88c53544ee1e1aa556eb3b9fad424e7640cb55cd463a0b54a9aca14745957626ac1aca3a8f1ba524822d25a450c3f070327733ac9ab2064ec87838eb5423c9f3684d21c8594d21cd29f26a9b5aae65b41)
(k 7 11 0xaad66668f1ba2d50f03aaed435f5c865d176b2ee4e1ab591426ad245090fc1ae667151aa21ed59e92b2d22a5aa2244d61e6947d8542514696e84d9428f43c1d51ebb1835157dbc8475f69257c87a1cd29f5ccb44b4b3468696e90f15ea62935f12257e1f754fd575a4acd4d1e11b0b2be9daee8a4ec5092b35e5c8190f21e0dab25)))))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 112 238 (0xc00408002000000000000000000000000, 0x200c0282000000000000000000000000000) :=
  (br 153
(br 100
(br 148
(k 7 13 0x14f658c0c9c605834faddc43d95949c631ec49c509dd064dd261dcaf3de9c7e2af3726ebb26ecb4f8cb37e0ca4949ad8185829f08f4fd5d494d82b93e9d16d6049bd5d3ec165d4c319493d9815274e2b449cf649a84ae0b3c9d6d4c6a38119b4943dac91a1e15f2343cf61376729e87e9c7e0da2fd0aaf0a14eaa4631670e77fca95bcd8cb48ed735439753049c93560ab49caa4df3b)
(k 8 13 0x13a9b8b4a750da482a29da49af98d944e83bdcd8f59858a8a7206f9be2eae43c4c6739ba4a6c2629d9c93713e8360b2ea617e13abf37d4c526e6c79dc949ba764eea69e86056a20d83539a8c74353702752a86d95574d95130597539889b56ccbb1ecb16792824ee6c7aacee73271962b665d564e9d8a7d4d374369209160a84256da48ad4449af509535c49bd250aaf1960ce93c78cb23cae43ac6632314f4c6ca9d96b12a54cee4e11c4a849d3b73479bc83276a7c8d8e1235d4e61a35ec5d4430b8ba8d64574af6b0b1dae9223d6bb2c8e6f19))
(br 128
(k 8 12 0xa4a5a10f4f9dca4535594e9599b94f9489aafa9d09337b1e1627c9be2c27d823560cf67d7b05065fb2ea61599c823ece6f2fed353055d5369378336ce9d5fca67725066ceefe518932e70b638bab365219b592b36b9bc644d8accdd295d849b1c878a9c0863d66e7452af372ae2fd9729b581953ea7a6c4dd5c2b93e1dcddb1e57d797ecba99252b219773aa8bfb3ce4ad95b5553609bd79bd1f5335e2a460ce6aa4e48f0de4e57e9db3d142feadacea99c84daa55a1366f60ca67727)
(br 96
(k 8 14 0x2f4b355acc54516cea18592a45d4b254a86aa9e88909bb586f9d977596ec9c919152469fb88cda0ca9cdc54e8b23b18a99a420c8593691b1c344d89b20c4eccf2324a91dc52254ca9a9f234fa26d2277550b25ea0c4ee6d37accc415e4d95b559d9313762a2af655644dd97534ee4a11e8915e32c9f2bf3265276911254e93b47af6473925aab9570878fc9f50d65762b2a7a0c5654fb8aab37658bd21a27f3627eae9b0bf99d3e131b4eec98ad38118519ecfab2feaa8b3d5757af41826279b8eecace0c4fd5e6ecba9853d3e2fa9f35af52d0bfeeea6a7887b7b2e4620caab2c59d07811812bd062aa833b8bb43c4fa70509ad1e0d6bd2aacb4195c437022b59687b588724aaa9bc56d7baaa9e067aacd6ff2305eab4a1aac3e7729)
(k 8 13 0x714545d48528859c34ac9653a293595c4acdaca0ad7378aab454563a0931b5951918607135d1237586ad42d691dc66e5ac2d73fb8a449f94b34214576838db597d0a8d66faa14e8bfa0c0d763b5c8c16ad624456e061741869230b348e77510932f6b21be769117685859dce7741638c769c5ea926f09bd455a9b2ae31eb2bb1815255b3d8a12aea4ab5375329221449d7f3790a6b2727badc8c2e367c0945a48bb43cacb02a48ff4e18d50af4ad2b95921e56e044da1e56d250f6b0aa966ad316a2166ad316822b45455a49155c699a5695d433b94aa424cafb8a4a49442a4b23b497626ecb059777372fea72505f8de9ba9c540cb914e93b489691976f27627597632cc8e7249c49e76592ec524faad11e1dc8e15b0b01ed1e912b677733794f91b1c45551b29151318ad06d6544ad2b73991cde32b1))))
(br 145
(br 156
(k 8 12 0xa8a74c0a62193815153a66ac43751a4e97157512c10af2a2a96497b2de49d4c65a22a2d6d622bc4a95ba493b9aac4ad857bdaa6a9ed9ec628a2316222a44e87da8985920ca43cfa4499c1a4936393b32e620ca49a3c798896437495c099ac95889e96f15e6732a2457b758399252316223341e4faa2c4416a8f3c88f4e8328e29d33cc56224a9d21c3c94594a241e4b1218adced0bb1a3d82bd0c9aaaca2c66b24ca28bba3ec70b57898ac435a16c15e82bd4c2df8bb1a2ca9aac58ea226eaed554527aaad8d175b888556ca4d477a8d8492ca431eaa94a4c4a4ab2d817ddd16253555764eb1d6e7691)
(k 8 12 0x111098da49eca58213d60ca4a7ab7115ea7cb1a764f7324ecf6c92a2b9945b58cbb18aaa6f114c6a65ac44529b5d54546629bd8c559198697b2e23633baaa4653ab359192c43696ac919232ca99493d2bb378c8a90a2965429188dac13d556bac9b5a2231f518cced265549dab44f53e246e24eeaac125a544c0d7676c92eab2a7a246771918d177b8e7ea24a676a2831291a8cdc18254a86ab454fc46b72709da3d97434d62c33b499491273b09deacd65245455b3b49aa44b42866b3b35850a1c8bb7b065251424d6f45d8c10f6f55d3c5253a545555255661549948b9d3c54a937f49cee230f))
(br 157
(br 147
(br 93
(k 7 10 0x124ef7715cc70a14441dd5b01a2823c8eb10b147c4447b258f732aa5ccb995cd189cdceab7747c3c2aa56dcc8e12a1ad4247578531ac5f4d78f272b9836abc852992935ddc35ab631f454a68627345b995d1eab0e6464ca2e61e707752e7512035d478b9a3cb5efc5750123ee65ad7b58cd7a72b8478b53bc0488a02a9324544304935d39ca6ef37)
(k 8 14 0x5ac049c95580afcaac3c9ca02ab2228cb1c6ea02ab82a4abb3ce6aa5572659e872901f4de3250f4794d5631cab4d88ccdc5096255c3c3795955855b065217711f63c2d466f0135e0c6490fd38b9e9d8f34f110b701a982ab395895b01a291923373222808de44541d3de66e5fc5f8df6710e5774f6b948aed9cc716aa9957949bc58992a9a52bf2a663a530fd584f43c2d51f3717e9b8fd8f073b989b98f633584dd1e2d53b634d9bf0626c5ae03451678889d80d4cc195d5d6d737dfa4c196c1aa8c98e7372fcab98eab64855523852fa94d9e321565a4559ccb191f4f558882ad8258b742a455a46222c49164855ab583550b1ccc66722b4a9843a868b7308b948730caaba2d3abf0b617fa29bc5f6d22b68a872199b135c9dfcaeab306bc97360cde614245835dd389b2c68fbbcde035b))
(br 150
(k 7 10 0x1595090b2ee721574acc592156b0da4296c29bd5e032527a26b294f58226a564da62a7b29648ab4a4c0d84558ab13750a3cd7832ae2549bbb8c913a691779ba851ebb1525056a585929380c3c152c516354cf61e18aa90b5ce8abc9494d8706a15d8a91122ad522a6a2b515bb39525470aaeb060311)
(br 135
(k 6 9 0x2d39303e9bcc155839acc5ed82ab35e0c4eafe524892a34fb597533f51af8a7d44a9aff39d58a78e7511bf069315a0d75727239ddcbe2849d1424e9cc49ce51ebb)
(k 8 14 0x5a4b485fb371a2aa61193a3a89619ac642a57609135a84164e6a78ee1beff51648ab88ca488b06505119489112964da58315294aed821bc2ff1ac960d9b252fabc82ed566d067aaaf71a37454832aad83019483ba6caf99cb0d8c588a91529164894e7c26ebe4a553e9d5e0293136638c7b98bb8cd56046a3d3b610cf9df472919258b1ebebb0da4d477488a4da455d7b554329121fb491b614e9696e42a5835755825435499753bb24c163c2e4a0336ea3525562b513fafae6913862496a09337dcc4d4d35f48888d5efa9d0791533fad8ad2557633e9faeee62c45fa029504aad4b6a92f7862d480a46c22ae9d0faa9beaac4d44ea55922be24ee68f08b3e93a17a5148ab424d3a9558855926952ccaf9569b54b1e3339))))
(k 8 12 0x2924c5831510dac90da7856e1aad181a082c6aabd526bf639c8bf22aa10cd2d5438198c64516025d901c18bb0bd526bea9ce45666a1bb359c9390bbaca8662c18a89baec285762b55b1776554e722eebb54e82c11595daa626e86965b5aee62c9036d95565ed835ae6e56d6ba2aa7019384898339063543579a86b2a64c756ab0eebb5ec54225225082255a50a458256caddde5a0bd6eaac6f54c2aaa8dc6b62ad7777abc9e5343))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro c p hlo hhi hF hr hb hs h3 h16
  have hp : p = 112 := Nat.le_antisymm hhi hlo
  subst p
  obtain ⟨F, hF, hq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact one_case (q := 111) (c := c) (by decide) closed0
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 109) (hq (110, 0) (by decide)))) (redAt (p := 118) (hq (119, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 99) (hq (100, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 128) (hq (129, 1) (by decide)))) (blueAt (p := 132) (hq (133, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed1
      (fact_or (redAt (p := 111) hr) (redAt (p := 109) (hq (110, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 99) (hq (100, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 118) (hq (119, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed2
      (fact_or (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 131) (hq (132, 0) (by decide)))) (redAt (p := 118) (hq (119, 0) (by decide)))) (redAt (p := 97) (hq (98, 0) (by decide)))) (redAt (p := 137) (hq (138, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed3
      (fact_or (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 131) (hq (132, 0) (by decide)))) (redAt (p := 118) (hq (119, 0) (by decide)))) (redAt (p := 97) (hq (98, 0) (by decide)))) (redAt (p := 130) (hq (131, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2.result
