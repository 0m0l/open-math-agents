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

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1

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
theorem closed0 : ClosedState 112 238 (0x80008000000000000000000000000000, 0x200228403a2a20020800000000000000000000) :=
  (br 125
(br 104
(br 134
(br 144
(br 93
(k 8 12 0x2a42ba524feca26e61828bad940ed17573aab41e6aec6879bfb1466e7e0da7544836cfd8b112460da679d50656ccf2ca6d328165266d1263a94d5ba444184fdfeb64bd7f9ba258aaf15e2d2752255b04491457abd45324bca88ea331129f549512244388949abc19a6c9f628198ae931c44fd27372464dc57499bc368414990918d9e835689b9733f2af230799b8b92a551abb3d1a85027d0a79988ab0a2ad918914bc32aacad9319ba7d12bd)
(k 8 10 0xb2d6cf2bd027d2eafbfab456ca0d5d75bc94db4d5421d4a5944886b42d557a1334bd9415b99a7efe08557d6cabaaaf52729106122bd24efe648a9a0e1e0a53292e54d077f10620d2222536c95782155e93099dfd5e83137bf90697122a509157816f5b57ccefe7b4fb142528552842a944454aaf2e4ea10b331273f109bfd5c4cc712ff374992317234ccd06af568cdaa499c440da8352abd9216f53151a9d5e1ecf))
(br 132
(k 7 11 0x147404a51656295780d146789eac656d275750e7e18b4397c642f5565555e14a9f09eab55e4fa4d8a1d43355ea514b35808316c220d63a6a25772725e09156cd54525ebb19b516293521d9f2327e12691a1a460775b17c2961e4985b10691a1a479d5e9431124f6c610a4bda4649b6866b12f2b70f4185dc9ec610a2dc93691926da1a1ecb29)
(br 147
(k 8 11 0x25f4d263655da141e5769325e4bcea4beceaf2b2808bb98a52246bb1335dcc45293a4056e355773d25e0854fa1d2fb2ca6d2a913a2dc4eaca6aaecbe41424d5e5710549a7c2b2934fb54468bb6aaa417a20d0a9fa5a7a9d44d449f850aec4998aafd190113f050bd449af8e2dc5eaacbe0a55796f0109346aed5241452c0421d26c525e4c4934cd23438a92a2a115191d5c20d1299d944feb6226037382aed0a13e60456f13735967a979ac5d8bb2f96727d0625eaf80a1d3b450abc05060d323498404d2930694494a8357857c0556cd)
(k 8 12 0x2034513a28abba9843a6ebb49cc497849d6d3d20a416b735a28c566c64b1951a1ca49ea524a5562a3054f59e2f5574dd772327a25c80cfc336022769e25edb69a293d0d50bb2f90705b4aa49e82a5768582d16622a254d84a285d92357a8c149aa8a15f5d516832f0af0a9a0ab7122aab710656abed2cd9189f2dd4721c1d6eab2857a229daecbe53331474199e988850a9b2a1e5218cb2aae831292750b5d1574050655b344c6ea459314ed165f0f))))
(br 130
(br 144
(k 8 12 0x4dc972dc8d95e2df1aad0a6d047b0a69f5bd549995e1120b7c98f68599dfd3e12e36a655ab10c98889b1232933364933aaa0cee5fc669223cd552614d488894db24ae95a25c44a329366d555e2942954d8897f499f48d0934bab53ec50afa98b1469332a6524c4aeea9976675d2a69f9570f6b799d35921273f26e127559fd5c093a9cdeca2549b9a666af56b3c9f8894fca49539bb3eca21491a0c0be7db6cc4a98a988591db6af37044a46853e8cf5751b49a880d38f14dabd4d077f02fd4c214f257dfeaf6d07d428aba14af41d542beae224855bd24577362befe55d775585b6af313fcde6607d2253e54822e4641ade9204cac4fb5512345a7f9baba14439335ba6f1113e9b8a8917234fd272ae5653fcdcdcae1632315acdcfd67163274394103b3e95ab11129f5ba4eb6bb)
(br 141
(k 8 14 0x29a6a9938d9ea44cd31abdc243259e2a2855dd1427cee2b6bb939235b814da7c046dd45a7dc66659e6ab709fad95927f4180c9d27730bbccd35a19018c8a8856a0ed2a90c4c649219ec9b0aa220d01b4ad5099e9190406eeada2880a8aad54a133dc08809ed6724649adc9e89fa4e0327b9abc5145aa8b539e82d58a2dd775b2125acf66a322b52da80d144b866d35455bd6c3c85ceeeb75485b989566eea9a2cf667110a9cbc579dece59c44cbc2ee5f232de534a6d769e19a7729a5894d4fd3f4f335b95312231485b4cd44fc5b4da176853eda55266cce8f49)
(k 8 11 0x13d0fa1522a4c21869b755a89fcf42da852d5766da2cccb48af13d44aee122ed065145755215f0166d244fe8b3d99cbc15a9758862d0e5e1763d8af4459e2da5a6b6b598dcc6299e4be03432022f757ad975534a0d5ee62c6862b49e975b6ad662939fc642af3709ba357745a88af15e4dd7745292a913757ad67a1775b29a24497ac2bba488da2d46123555727aae99aa2d245aa8b3105ddde922e7974de9a54c3369335abd466723049cfcbe0aedcd0abb0af2ee9a1cc80a4e7eb5093126af80b34da0e256cf44f95e27a912dc9fabd26c504fec2c544aee1222c9327a1de66af162ab15122d0627ea155e6e424516ae8badaee4727)))
(br 154
(br 136
(k 8 14 0xc6db59e84a7ab713110e9eb3d3abb024d2443ca5194e82ab4d94a16421294badca50933d10e27d5e5da7612c512e9892a0d3292ee4219e754044993623693ce93494a03552544c57621c9567919809f6ba19e83242bb267530c53d94a2ec9492ec53ea7e9a2ba58cb9a4e7f19243299e897d6d5512427e20c936543ca420c9fa684192680a1c3208387a7e8724c64c09790f641abe72b927a27e872acbe13f8ccf5333d9650938cb559e794ead425d3e1214ba7e6620c99aac293334f52e9f4e84ea422a69f84a5c0d6974fa4d8a56d3d09d10f5b4de7e5f5daf49c820e66af4e8a994b0f2bd8acd)
(br 140
(k 8 14 0x45956971479da360f655d5c33c67a567a809014f5ab4d043d6d7680dd67e087adabc578af2f55697b19cc8d9162972f18b1b4f99e149adc6c8093e13ec58da5ec6831095b8771aa8b06ba5a7d2e4844bd2ee612f574872656c2935b13f474be0c1dcbba7eb7738d9814ec5ee021215ddeeb7572b612b474069a2ec61d675ac06ea2ec6055b552fab8b375b1779ed1c59d8a5d56b01abdce7e9313a0b59ea742da1e5aac415b095b93f5ac044fa92809362f4935fd8f1dc43824c24d69f41b152e15e9d13ad5165509562b50120d26b567d0c3b96e2c4d5678aba1cb75d846d6ab1948b1ddc6696b3f4867b23)
(k 8 12 0x99cbc4eaeea516acf15a5d82eead4b8835b97fb9d6c56cf55e2b6972b448d6ebb5e8a533d7354e1f21202127272931b48d6249c2c64693247495d89e95e2b556b1669470d652a7c2463627e529d0485269f2ad2eb10a4d4422e4e5fd2f43d6e46bb5e85ba0c41a944eec64dc91ba8b115b58a5e872912f418b14fc9bdd52619a5b50a972b459d37b4dd6a7210af27c9352c9c58a8e1436351e7a09f4baf45ddceb60b14bda41ed3e5dd6ca3b3e931b1622aa85176d5a885feaa24d5aaf25ebbadc8d8b09)))
(br 158
(br 136
(k 8 13 0x142cf19ea92729984192489a293f46d3154aec97a668d849977a312624d42479074b27e9b9cad458e8a909474cd261d404524a268b0927e0f35b98ad5764fd2927e20edec90795a81e4e649ad67e3277799d742626b26244a56364cc4a4c273232939fd1427f294be8b094eaf459e360de9f10ebb9f8948c31b23294cfc192959fd156a13fa2ca52f8481129f294c236b2454e1254c4992a979bd5642c50a2a669d9c893808c51525dd2a2d4bba552e52c056e1069d13397c0556cd)
(br 140
(k 8 12 0x5aa4c9d16ab109322d2e1173b2d562b703a9eeaea28389d562534092754e8935a9ec3ba7e9780abc27d6227c2c4ba2d69a0cf3f38aad3a4fd3116297c8d76bd1765887f2aebb0935dd153a49c50ce56717a4e45f2bf5b405273f5ab54b8b1e4f8336cf27484486369733c4871f23d197163c4ba7c57cfc4b890d348dc8d6e2434d5792167e8d2a246bb28e4f93f11b4f9dc76555472ecbe9305bab4aac857163cee25d3e2e3754847b33ece83ad9472368317651d27732e3232129f923a2d8e92c5)
(k 7 11 0xb749c26d6e4ed24282b7a49452d407b419df1e9fccd5ecd0a4a4c6495aaf62862adcad2a609f41b156ec95e85aac6732116214a8324c41926af1699faae4e9093b4a494c6c5292b27176a98a55253f9382ea94b3d16534709d2ee4e2954594d8d7a15549ac655563b3a7f2913e09f38e74578494fd86d22bc9f13e93528c6a4e7f27056c6ea69d8a9abc93aac858b09)))
(br 162
(k 8 13 0x10f48e5ebb17a5b99e21c16f4999cbd7711093a7f5b438b567c644650e27649ab56e14d35cbc93a1d7701149948950d7298d9495645dd674e9334fd0f290835e9332a652667694fd3b2f888526372949cb19499fa462ff674fd2393a1c15e4fa4e4e958c8b1acf290adc467e2364687246951434d9761ac4aa945261e888d62f49f6948d072f8480cd6b9faeca5aaeb392f3b842af4a50515ea5d3e83073ad8b719e9b20d2a4fd0f5305eadc5bb6ea9abd0626441abd772327e918b990f3f49c46eb6adc6827d2357c642529f4bc6efe2d44650abd13fada12adaaa4e42c5083579262a687c44b3c64888b3a0c1a526ad8cabd8a232431fc8ca4c46526ad045a5e228c94917799854a965f118dadc526665252f4e49fab7418d9278cabe02cd)
(k 7 10 0xef390b12dcbba48b152647092722d497a74cf98c449f89333d01ba8bb27f6d2d424d6224d769d9c93b49d2384c649c8a4aee1249ccf19f7505aa4d236797739025d5b015b897da577098c820e2220c498939dd06b78cb144244ace63215e15e9352ce425d5e10311173a8d056f338dc059b4d))))))
(br 98
(br 94
(br 81
(br 145
(k 7 10 0xc1d25212437b0b7cbc31b4da4cf5b33f18f3184bd8e7e2faaccff3612f630779f87793b644ba7f2d6a8514ea6b10ebb5bc9fcf4c699fb8cce5f0d2923557b1ab3fa2856cbc4bb566a60cbda7e8d2c6521aa306d50c69720cd76306b92b24a7aeea309)
(br 82
(k 8 12 0x1de1e1224997c48992779fc443189517e7e1269acf5293bc24968790f32d868c924b472ee120f27725a29a7990c344190f324ef092bd944b4ee2743cc844e8f32d868af4fc9d364b9a9f2110e1d52e41cb622043d0d92772e6cd879318a1a5ab48c9c29df06570fa41aec9f8974fd6931d1e132f129968c92752d19248c861a1dc9d27ed915e192779fc840a66d5c8b90ea836ccb6220fa25cc32d083298933b9444892a41b26129f)
(k 8 15 0x4fcb449841a744ec9e8a05cd9c63850832e64f6b96c6497a66938792693b49ed72114715b372b947299734649b8d65c527093b91912d3661a4f492dce126156b30ab5dce3347169286224f6325bd19aa84264b734f44990e2b29352d3b614ae2965170a57b9c668e9100ce5e2f5dede5ad735a68ec913718c850b99cd42932b88c9f50ebb2fcfc25b354f84fcb63228b0f8693b24a9ed46421226cd44949b32d091a2d2413f2d87c644f947b589f14597a4a91319291294fcdcb598331cbeba24c49a7ca5a6e5c415f070f51e5e639ac24a5884d15512df6b97a661333ba7e6f21bb8790979aa913598c318de20e5e4652d6a849c2562770b921a61968244d73720e129fb484a9734f08256cdc27ea24a551a794cb89554de4a24448a669f4a9dc6ca3227a414668e23347119aa824e4a8cdce8f874897e7e97)))
(br 93
(k 8 13 0x13d14b46daa97a920f2a5d952faec640ec834995a1353f210470bc5388890d14b1d24b1927258c93324ca12fcfc2968710f09418874688720c8d4983c89e835083197c35467438d510f2f21b4d31a0d3a09bc84ce4f21c54c4f41a4441a7433a4d5e0cea993c5b9ac3590e0d6438ee9a13c6bbb93719c879f98c16c7619c3b27a4d3e890be578af8493f938909aa935b8471221127346ab497a750f2317349909a9a5e5844986341c24f2244624f32d096cf6a620e5f11125968fa0f26525e4fa24762f86c9235318d07094388324c18d3e49904225062b657499e4ad9272b83d514b3d6ea64f89698cb39121955a3b0c68397a1e42a5)
(br 73
(k 8 14 0x15b2321e569120f210679bb98c2e8f3534b95c0f291449530833c8834de962467a634bb54278b99ae7e21c869e6a625c4664a89588486a7374fc2bb4348c9e59e7f19aa884a0c27a7e36519486ca42521a995c27a355aaf232908b1033a4465286e2a39ae7e0d77106b8c858dc61226f715fe426d0ae2546b33b6465e6e41809f3726e37378ec821bc4dc765758813f3394cde414aa1426e6f1d8849bd622ff27109c1cdc770a586c9f8da390d4b66735a45125283b0e68d9119984a61a25a9ac6e337f12986a2337a5824b64419b49da6e0eee699a46426b085909494dc4dcdb2584ac52e9f)
(k 8 12 0x11b3b8ac9de660ee15e12a53c899890a133d2ba952a9106d84a42355219986146448cf46b1e4ae10f4ccf24bd3335cb44b54d97a6721c7890e5c1304ac445dc8b2131ccc55642122532252a5e50f3c95ea6970434384bd228929446821c875b4493ece4bd1b2c7672462f11ab3852c370612a43a364625490b06879790cab92f10d835b88d25890a5f11d1cccee48d2110e64c6c2f15b9087756e46430775dc96cde1a19743a962333a9abc1ae329086b21c4393c2b7834ce426110e21cb7359b4266af4aa14358af4a8534250e9d448d921c9d5289d0ae2a3979994c44ab4364556b228c86b60a73d22497e15372b91148666951b2485095b92108936c24d9569ad2e9f))))
(br 134
(br 79
(br 96
(k 8 13 0x1373fd4c4aa0b630af828b98cc41495cb8dc4b85b5b98ca5b88a7ca49516d49cb7299120d72da7c84a791305bfccc16cc62dc63a18773992525429463b8cdc2dadcbba6e2e73f23d1e669b04b6e69b8cc63998b3a666b97835c9c1ce6e0e73720d4c26e6e5b9270b6b735cce424dc4d136113332dc4444abcad83b2669b9bb660abb099ca6fe2533710f949c55a25d6e49446c9d2a53c54f1b3f1b2c1a53273061dc878b69ba9cdc15b7f9492d235124a8972b4b735cce4249c4de424843197733bc890a5a71b4a249f976d94660a93)
(br 82
(k 7 10 0xd0cfc470c99f9dd4f14d938a5a8e520c988cbe8a9d1051867e24838da4b4a8e5228d721bc0df69519c45cc453b2d064c467e16c779685d94c73266a3578325465dcfc949732d2521076764abcda2233f0bb298648ed4649abd232102dcb4c62ece64184dc952a2bd2d1261274357889145b589da19c65b69093298933bcfd4709)
(br 75
(k 7 11 0x73097ca72e32e12d6ca869e535c86b0c69494d6f331333dad62e4c615b474390f1b225f6996d0c258f7331726335a0c1d899876895b8999c454d4b9b8ed5a1b231ccd3f0c69f9060a4fc9e894cde974315a9f97714c9b96f5b336adc86533335a4c48a421b48510a0d0610ead956c26d212ad92d649ab67ea3)
(br 68
(k 8 13 0x2533321e4a66649d3b512221564a4a841a8c9542857a0d3b4526614b26f835786f8113a51dacbb93b642ff33a88b8cbcb8925bfccd5f2109d35946578d54457628caf0ca428931eaec761466b0d61226b4985b518ee6e16797a4ebb0829956e15e9328e4f7f12651cdce214d90abc2dcb437b65724dc871834cebaa30fe4390950d476b13a630a31468596896ab6122bd3d4eca507690b72be6654d7609e912ed090486525793835dc66eaf498358bfc9d0eaf0b92bd2a438dd6b0af90909274d643ca5075b0bba98f60412a64f3390ebb318bb4988d26e92b25473f)
(k 8 12 0xd912f4cdb290dd43192648576671334892912941927276c8a9dc52724a5c57f5bcce42af0d994a5e0dea59b32999919232af1bd45126d993a74568999339bc055e25480ab52615c4dcae6b0de32437993b31995a775186706324cce9b2d6319ac2989d3191d773f15eb885fd274b0ff639389d10a5cd222ff212a891a893ab7066404d69ba4e0a6b70ca3be5c6e4049a1a52f94abe6614f99a7442812b332d94d224eadc24e4e485372de809de66afad84de663286b266a11331acde50da44ce5a65b181272db392f93dcc5ce0a4166f3380abe7e7b)))))
(br 59
(br 81
(k 8 13 0x50e6627b3341d8c4ccf70109d25e91368a6a74b4a44f6086871ed12c90c643e6e484c9404307514289d36c3e9a149dbb2646b71b20de91a0c9ba259248c24729938a1cb95d334393f48c4fd9927f6536912a126e9749ab44cd064065a6492d404c9c48a1a7f2d4f43fca44b49d5ba6e486af33a09aa5c42768a84b2484a1f2927e968cd099b9a872d21296e0c8609b735bc57864d5d6984a5b832b85a613733fc043277a5796996864937579fcce5e2029f9c42745541a24b4a0236f69419e41464224b5784b26caa5)
(br 91
(k 8 12 0x4310f9bb3c25f0f21d0c0f245cd89608a9786c3065f83db83048b8d242a6c96a613acf21ec1318a533c87b042694a4b4f3b7197c697792d4c67331332d84be9294cce022129104dc06669d649ec4887b4e887ca5424041823d173bd99d2b0f3ca4c17cfe67a464dd2f07536a1f4348c9ba5ead8855168614b2f0cf96c3ea7c32184b54b430a5a18c991edc919098792d40901e1d4cb621448a4284a54cd2861fccfdb92148ea65b10a3c896a959a43c992115ecd2d24bccdbbcb4406a21e48507952b365bb706324279ba90f406a207f52b347996d4e6683)
(k 8 12 0x24213341132848b753669aa4050f4d866cfc6695390c3d26a519a6a93327e99c950112d1657990cdd360d2cd21225b3709ecc66a7e55d2d9ba6799112274c125acd34d9526ad0339f92f258abaa64b1823259e4066e33998a1c04e64fc58c6606f19a442748667648d914acd069828aba6cab8cd56f379797cfe0333193233d92108794a2494c8c4492743a9448c876f09ba475990a4e50d534844e94a42a432721d6c5285146db1cb4b8c866ecf28626ca1ea43dcf6aebb92d6ec90a5a13cf77733737a9ccd06af)))
(br 54
(br 93
(br 159
(k 7 9 0x12328c4ccde123469bd5e4705f378531425f4984091a7324e66e6e935795c18d36284a28d5235829b28e5ec3cdcece534999c3295a274d64cc2dd4d3626e9e26d2d09b6c8ccad972754948e10a0cd5e2149b51927730a3cd8c763b389328f3308141642a527451d336a8794448597a8cbe87)
(k 8 12 0x4be468792f4cc99d6c17e6687d344d66723aba1c0ed269794956d4d99adc09b60a4e6e91a1e0b74df064a52149d352399849abc4cd5e91142d914a41526c10f224ca56093357c84777b25eb1a4643c999332fa1f574392f12d6aa9a0be9bbbccd6e48cb9c3c1254d99e6e438935bccef615c1832107952cb66e4b419c4ebba366765099cde5ad5d198c28d4a608cda839360e422bc28ee72d9792124c47093c196925f4db9a1e1e4bc51b54b594d5189e4f670d99786ca0b23157439975bcbe6621d0510f2f2925ca9426e5e82b045b8a4cf50f239684989b99c3ca66b74db0416ec14d8b2ae54b2d0b7d9e5e32eb799856ee325136b79babe4353))
(br 81
(k 8 12 0x8716f2924e2be434d10f230c9948af24e9da6a460c0d34a557d143c85bb255f2115a52a47091ddec5169a526461e64248e1217c17eae870915295a9704493329dfe1eb7c789b28625e6612f2d9b9ab6928a4be434dd198c5b8270ed0e0f2872dc5b83f92da3cbd0ea5b492724f4524f21a6d9c5ced640480965101b28bd5f97101053809372f57066b98bf472c680cdcae0752fd1c26d4b01126ad4b8ad1c56728e9b0b9a397d0f3f)
(br 87
(k 7 13 0x25cca649cc6b2feb394c998b8c955a07b99cfe029b010e04929e49e13dbbc9c92ccc7610e9397f9282ba266e3b00cd0e2b8eeb69b9942963b9ba5d5a49d672669393c20a652b45326c938bf2e0d6ad2669b9b8a08d6870dfdcca667b3cfe029313349efe24f6325a93d0cad833f06472b6379b84996394d340b94eca49343d6e4e4fb38bbace9b88459d0e15799d853d1d9e44bc4f66f331da96a683)
(k 8 12 0x15ad18a5a9a0c20c6727f0143d4a1fc279bcb399c3347641a1c9756a4c99aa625b534ce8e08596ae4ad43921142a5142ad4ba6c49a4212721ad84d9811e5264f2d288a926399850c944295350a0c13367887024b6524944b9077125a1a6677f31a4d5a13a84a8450a0d924cc99d4c54c96ccd0a6325ad1890dd5094b6a68318284852c6e9094c999ac9ba4a90977486537b2794b069b29aba316594decc642424379e19e44de4381a9a4e1eb7))))
(br 64
(k 8 13 0x15352a0c999332921725b96d4e6e294b94b95309d569a4d543a6c19a2cb3fb399c6aa1d5a9312f19f0f31860cbc8084387cb6860b619896a4a7929d4c0f353178cbcbe1e639989789b12fc798c97d4e67010a14eb24f61e454622914184de43510d531ccc33e5aad2a293a5b0114b0d2532966b1837b27820d9469354c62932d06721a9c3d26b7246161338cc731d854d3f9990ca992e734d8792b41ec761e48d25c329367b9fc05260adc9ec6a18cf0ce7b27d9c3c8892b54b5341abc578508dc5099c876c841abd3a083439295a4f32d03cd4c761e65b2152873132529fc4dd2f3182f98e669b11a828f29360821c7324c777b1a39688d4be426326e12641c856e2fe3b2ae5f43d4e461265713754ce617d26672ce359364bd2310c2690a6c98c932fa1e7ebb)
(k 7 12 0x48536b90c149a94349422665380884a75924bd0f33c0cf31c3d0b4310a404c988ccd360baa134f26c275308cc3d0a4ce22634192704dcdd9e1e5830f49adc10e2254a834889b80abc1927b5b8b9a323bbd88c8b709d1327b384b9514856f3303ce8d6f0f31844a3264dee4626e370a6579472f95c52a5e7ea3)))))
(br 79
(br 144
(br 153
(k 8 12 0x27b4f6dc496fe5b8ef771253692d4fcfa11325bf93d096d369e5fc9ed3f4e4953dcb9b4ad99753c96dfe9a7d5b892dfc0db4d92a7a4b6fe2e33d4b69eb727a12a3264a7d24a6db89deee1715b6a6a7cb4648c932cf66f11151b6ab6366aa2264a5bc13773a6dfc5c46da6d3cad8a4d355bbf94d29555a7e9c326e6aaa9e446b7975b9970a6545074f292a78bf94c1b5074f0c93696e222fe895255eb72f256d4915b256495b11264c96e277bb8b98d9add549d9924ed13259393f13f4daba564ac89f8ee9bb6d4e5b970daaea5b4f15996ab66f05)
(br 169
(k 7 11 0x873268d91b3f9ec14a23512af8d96ebb0674dd1b14cfe4d843d9d374fc3396f775d98cad8a61fc2f9e860a6e7f4d8874dd76730972b8879678dd34fe193b3cbc87ab239911c9cdc4f4b6bb87fb3c6eb6830a58d844c6d364ed1b0739f8adc3e37773b91b4ec832b69ddfca78ee0767758ddd974b86315ba7c3c3181dd9d771b5b8496ba22444d465b97109aea0a96d3c4fecaadab436622b8cf66e93)
(br 185
(k 7 11 0x3067e2df490d695b39dc3048710f3fb383327b6b93aec59cfe7b29e15e2aab94965b659783f8d69721e151a698ca5b7ade762964e04b6ee77cb95c32f773b92e6b2ee7ea3135a797f087ddcef5b09a38a7a2de834f8d8710c618ca77f2b60e2bfa5cc6b70a6a5525b8d9e7618dbda365d94c51a3624b5524b71b39dc388710e3973ba5e7e12aadc642f639d6cee3053fb3c9451505addfe4e93)
(k 8 15 0x5bd4b4ec27aa8d34aa27b3752c5ac779bcee5a7f05b448a6bb24e12ab6d55259f8a0aa294b666e12f3f06ca123766d7f1decb2712e3b8774f62337ad8b3a1e2ab4f2eeb8cf66f1126f7fa58b3d6c25ca641896c3cef4f8d8addfc255295bd3ca78879deb7379da4c57a5a16c9695f4d44897d2d3b0639b9dc9ba764dcee6c9ad2e25b4b0af3b0fe4b4ae7752927056e350fadc6c4de5a49d4b2971ba68af26f59ada244b4ae57851cb428c92d93fa94a58772be5e28c22411d6ead579ae6e2ff5b8da5d060bba1e77adc6c2ec298dc8cdfc51549bd9deb7272da566960eed959525adcdc5bd465fe961aeb62dca794cb8a1e77c9ced2783))))
(br 159
(br 140
(k 8 13 0x25c2b92e6b05ac052618c80a4ef6404809aed6770ee2ecc11eece3646ccb53d0b58092531b0133a8e40460c964f050da51d824049ac956ab104d8d951ca667b38306ceb53ba552658489161224af2753c1b8bb43d9c255259e89d1ac93141cb905bb86f24c6bb39b4cba5e027751dcc3584164a06b2390f73b3d1d7610e6d1ece65bca48b592cf42d64b2924ab3d1d476312a338609ac31d9ede24b2d5256704b4ee3318f2e570c625d27b59ad460b59ac94588b151c0480a9e16399254ef77101298af304d60db7116b013bd9c808348da531bf3599ece535293bc9d2743)
(br 136
(k 8 13 0x7b2ec4d90524a4970e875d86b24a4f5059b90ebbb198c4166e438326a6828cc2e64792d1c304ee25496dc4c7374d8b509521d6a406a2531492546b0b53252a53c92cf549828ccef772ee41467373dccc17937998a64dc4149ea5482cde66774d882cdd767313313584c940b5a7b66021016cd4c2e29ba9cce6f2d8282d67b254aa4c25e5a1f512254891f67a4dc973585565a92dcc31a1c49a7a2029dcb69e972992d0de44a746d1059e86f4e8b0c149d96a9426b77998da414934bad4eea3)
(k 7 11 0x13396d2499a4a15d92aef3656c9519325c6967a3849db3052e694d144885debb655ac96031b13d4dc5de4d460bb96cdc9ed86c630a666032d10a18c96a4d5b35a1816476932d652468e5b0112996cdec2a303ba94664a527439389ae350154c56d0149d0e3617628e9b2ecc65953b4b4e7532ceb7d0c123675889ae367a0db7b2769182a4cbd9771ac9aa4e8628e4db1a8e4b09)))
(br 82
(k 7 12 0x274a6a5220d722e53a534ad6ccb453425a4d50907616cc140daa30a794d464eae65a5548dc14419474060a1d5472d6cc44446aa149a99fd362ff555688d8da51eea7112f9bab67a1063309724526b129e24c2d9ea545766ea19264a69e2227d50e7a1b29720d5aa3bb80db639ec445894641a02adc28a993d3d9cc24e771992a24e531dd629314749c57438534aa0eb709)
(k 8 12 0x2744a4b9519613654997cb41b22ec63bbd65498dc14949299984a893adb66364a5612530196c444065e24c51b5e222a329693bba745d54697cb61e56d0f13dd798c59e9643ca4bb8dc645a9014dc20b7f53c829deef3388a32253674ce3627b9746494877bba329d2ce6160a23287bf85b96743835a0e336394c6c24e5257c26b67b0fe3187f3991b096d3c366b72fcb8771043ba54319aeef119992546c31aaa412122165a06514d0b095690925a0de127736ac40da915785a4e309232d9568912526d589ad2613a6533ec2c648c93a4b612465b2ad084c951b53ca62bcee60e329517f8d8add3c99dfe8e09d1962333cba1d06222879f4308a7cceee14c77888949b26b51c97a8f770ae5c906b50b936e16332d2325886109bcb652715692f15b37bbc254697))))
(br 144
(br 74
(k 8 12 0x28c2de324647d534cdab9dd11266519670428741abc588775b9334d86695ca55189313d88926b70cfa9a6619b4123526af09bc2497ddd4a2837b63e462ae24ee699edd9b9fa8cea294b5014612a53ba8cb5893c989bc46a64ccc6212a497484b34eeb717f43897e0ece04397e0d234ccee11a66a24a6a6d3da9abd07550851dc4456a830853d99e9b5b96d574b293f8c87b0ef2f82d344fcda28adf3d51b245bd36232b5498cf11942866d94ee4949b53ea6831253358219b416784c95e9a935b8b70c6213733bb0aa5534a6d45470f)
(k 8 12 0x4452d5a85752a0cc78770aba44853ba355a54c8d52a6c20eaa468489dd5a9308514a7797816ca6450cea654c4ccc6a9c4433d6a489dd06304792b6a985959a6314f87d4d2e2471b5695d2624c49aaa91324f6b72322672d24c24d1a912ce2352f48c97cccee33499cbc97c46a683aa84669a8307b63cba46a6d921ccb392f234ee226a68308c994ae46a4d5aaf04b54b1b4389326ca55b841a1c9b06094a9b5b9330e67f56d0f5322824a60c655a930652bcad49ddc2f8a610ea5a795b532b848cd615a6d41abc2b8c617d0e41a643652d3f863063328ed0e2bd06a5083b38af5ba6e5e49c5795c5299d1abb))
(k 8 12 0x46c4661e8328a9b07b5aa4c266632665348933808cf0d667d0c29ab5929512d623334d84659f0f19f0149893237192122991142537532122988d911a6ccd36424b1c6e32630f24453215bb1c6e3215c7f48e127741adc2980cf679fc66020a69106d92a33014d824d191dd9c446aa4dd4c21e128d886153a6c15119999e7741abc18d6e4444bd27298830c6417065724cef0909ec264f85529271192b9aa97c3e9a0ef510489dea3334641dea309918cd09ec454b470a3c254a91119ae919a6c067ea3)))))
(br 77
(br 134
(br 96
(br 153
(k 8 11 0x16ec92f2524a949c949685f19c354d64aadcc651c2b4d5bb852ca4f24acdd3f4b09a0c94ed166e3252a09fa393f6a4ab935776d067a9ae23668f37968baaba5769b792ca42a5b310894692a10abb54d464b050324ee31add3a19c57aae7707955a5db20be14f4fddc5f31add772f06cab4569714994f2b59e77bb86cab4679deae36415277679b254c9f05324d3e675de6c6c92a52dc417d6cd4eea1dcafcfeaf559b84442d8c6855da942f27949a556f21)
(k 7 11 0x1250859099c5a47782b3c033d9eca2eedf2128f2d6ccbc1dee6242bb52c12b216cdcc41577471de7e535512232915594d2c2364213f292de97839ba4c4140ce9f46c866e4b492a5b05092cfe0a07e2d98e5e67a382a33782cb427c27ccebb9bc845d8bb31cbdb20eebac3c64c149bcb425e7e24d5117687d966f2167d4c2765e52d2920b2d1560ee9f968ab31831aac872f6c81dc5cdd64b0f4159f43))
(br 100
(k 7 11 0x12912a52cbc2544acc5b228cbaa7b539bc845489d6781472fabc04a1b3cee05dcbd3b4519f09509311d455a55b30f0ce3b92517667c845782953e675d9cea64dc94e5cb3dbca29b2cfa1856b646b2d62a6e65da1d473f13f2bc9115e79908a52ec9f89f9a64a528794ab3d520eeaf09bc859ead0759fa55b21dc255499f8b716e770cf348953daa663110a914a7797ca53b33)
(br 103
(k 7 12 0x3ba860835c976d52af3d416a72d0b2a0f060a5b8aec96959baa4b55a9c8421c1776743cb6a648454643539b8b5aa74725c5668e1172d546ce872de870f06c8d990a5425d2b8d5680ccee4166f438095915b21094a1d5a80d0d7224a9bd4c466ce6a997099cbd5c53e5b87a9a1d773f0a99285dcb67a0b9d5cb728e472a7375dcb60a25ab917275087428aaae65a55d3757ab453d0e4b4ad5baee4333)
(k 8 12 0x13e0da8722ab446843cc55a750219b49fab5568513326721a6879466624c44ceab214667e95090a669a0be97a64a19f8871264fd534bd0e6d5690520a6d0b94f849a840673c8d6ea42ae4db3f46aec4cc3ca8e3393f43cb44fd3343a8db24056e0875c93d52953294a9cc66f2d2ea4c6a22146d2e4a91522dcf20be5bcbed2a5054c1482a7e8e5a4d9b8cc65b3325a54d33a39192cf2f3380b597e8f7396a8c5485970f2db385fa98666ae5f99cbc21347366e71943cfd76d5))))
(br 144
(k 8 14 0x4b6a6b113388b24c193b1492ee5b1b064c6f2f65152326133da9a66cf26215743d4d161d49707f4fa957227c4fd95294cd82465530de692123ba345c93354e6ea9678c109dd94ee0ef3bc193b1533d0bfe1c4996e4be5e3765a983bdde66cf92ab44f82733392ac5820e29f0ce56899aac4ccce9f2369faa4dab92625c8714dc38a6ec105dd4d339b90eb94fcb5b2b507d12d9284dd3e8946b057613ea52242c66e4dc2dd2695aa825a679b812a7936a7d6e932ee6213e3bcdcb702253e679b96ebb03ba4e7225552b192b066609f46b043e867234a55dd2424d82126c1b2c65b22dc254939be0c5de4a30e19756cc6af659f89511a4ad444692a30f250caa7cfd5b659bd4c609255292d0ee8d24a69568892ae15e6115e759bab55209e4b9490874f3bddc5b8aadb4ee1dcb6cfe9f570d95254fae8c12bd5b374accd9f05)
(br 154
(k 7 11 0xa54648881066d889478caad2a4c420ca9d1d3336c4436c653eb50b988a0a142a51335293719c31a1cdab54faec439622a709568286931b16203ea1ea6bb4295b258282a53992a322dc579b2b18dc152acf176127258d86cad45a8999b5b2b913f3693d21d4abb1b22629d266cf5ba5433d721b52d5daa6223640daad6cae42734d8099eb702e5b280d34a3cfcda3da7e32d5)
(br 159
(k 8 13 0xc48d20ca3d49aec4b4ad54666c1052cccea544d61747d5db24080dd46dab98ea62a61b6cb57a1855eca5b6a72d5242e8fb5199b3c51947126c132449b3e4b0913d09ed159f0192880b6467d0c4067aa188792a4cbb949a3cce0b1b0875c860cb553176b592880cf42ee66cf24ac102159eae9f480a744959eaba6f3d9984acf546c9828a4a4a24b2d5caedab1104d99a3221d1932680899d25018da33055d8ba8e64466701031a1d4abb1b223692aeea614abb3993d4c51b1772599c15925b51116b1907758c94a88b106592cde6649492dcc92d9c92a6647a3c15820a988ccc4466651c40623336c91b4656203cc04db050da7749ad45885cc45196cb049992514c88cce6e1534788ca4b73b39259bc1492911998e620b2546526793393343aedaa9f)
(k 6 10 0x24a05144aee22d5099c6d6249451daa089b3a8f6952854c8f4767c6d7609d98ccc0af67dde67250a3c06d226621ea74767c6d9305)))))
(br 86
(br 134
(br 103
(br 73
(k 8 13 0x3b2550e4b4eed90eea913a334da2032d17699c9552a112a3ba128313f8c9531673390f3f36810e6d9fa3c438ed5221c2b73f4de1224b5f4cd52cd14ac13b929266a9c849099a5492ab70af9086f11283368279bd528713a609dc434124a42859cce3b9bc97828374a4b38ca4bcfd5e25496a673d031a0c97368bdc8c41ccefe54e1f215b890a5b3709e4392d24337243331be0454c909de6e8f28e5fe4625b2125b619998ca0aa6928a2a6725a3cfd9a692124b5520a996c142663b3793341a1d7624a91c2448e3255d3392cfc4ce4a3267741cb59ad5125909524852a3042546b9fd9cce4b9254149543cee8d)
(k 8 11 0x332796f670a55784b95ea52ae8f368af4c50f2ea26f3357c852b5312e19a974cd0a17f43a5db2632661d66e0cd968cd849fc2259a4aa156e2c6337272d4849b8a5556af232ee29555a9ccd5e7710a242854688513a50b3433c14d24849fa8ecd12da3c146690a335216c93333492a4296c14d3651053350a41433b3543413684493b411736524248433c64d246b652aab0486a646a0d5e0ce8d035a36428295d0a0ce80a6f2d13f9690a23db28725b0512d5c91e595b22655f21368469b28708731ccc5b88d43c8d52bb))
(br 108
(br 93
(k 7 11 0x3543388d43937087a9a0c87230418eb45469311072d6aa24438499441ad1a49b0443887bfa24e211f310af23c9390b040ba278a46a8ecde899b823e5b532a628c8c1d51a10f2d6aa2506bd051305472b92f51cce11c54d87919450e8b04d50687a98871d4195321946b43cd65e4bc2ba4c13fa9a4cca41a1eca4bc12697cc4ca41a1daa6d)
(br 81
(k 7 10 0x25aa3cdc4b6d6831655e4aa0df653ab2497aca9a88b20daab910e0ab37324ee1dc66c9c20c97b24ef912e415c779fcdc872310e4182ba7c8710aab5c891a0d371d41548b4f9373bd143ba5592891aa25a9f249092ea96b549f87d27e855c9249f9061ac46c24b4830da53e1a67f2d9b9d57a4b45fcc7230ab4acfd9a97)
(k 8 13 0x2ce4f2ab53027aa643a1cfc10f3e2f52a21d73231121d49543923669552246d648952aa8d28a236aa890d2975ea0c194972b8952326d34846a24975e846a55829310e031cbcfe23a984b9ac4ba1e8629a3592a46a249b81d6673735a5c2349b95538a16422aa8cd3490a352ac14988b15e45a24484ea1d666212872561e970da49d12c90754384709da5a1c2390f4d3689509bd5482554573592a43d2d1225b4b10f352552eb941a7c21c894f86d21e894a8fe28e6713e874588b0db3512145a14aa9430d2678c8434b916955c88f5952f2ee56e5f230470b5e5c764fc8e459784652a6334a5d9a04fd0c9e47266369ac4293e48d172160890a14469172308b4a8848dc4591d0a890b399ce29b8710e624d0b3790b0413e5309fd08ee1e2478745a5d7aab)))
(br 93
(k 6 9 0x830ca41da50906f20c41cccdb2d12f26e41da552106ada2612bd266246999ae5e24d330939b88e11a35c96668924e267659bca64207624d5337049c854154c960ac1)
(k 8 15 0x955944fe5e4de5a97233231461568350893a0d5ec924648d9a6086348cc1988adaa406341aa65ab709b8dcd22be469f8a512ea916e9f820e6e952055e89c48ada7f21bc89fc845fe4337b4b3466871828974fc12a672985786f3726e673792124b054ba7c4baad1206d82a7d52c149ccc2ca5525e6d5785c8892ca6d41abd3a10a930894cd572f0b28e35b2aa4b565bfcdd272160ca4529262bc284af93d144fd46a90a10c2af52c2592275412ca254d544845da4c94254a24d57146abcbc4bcc952849aac10b6934a8e7f65a2c9c32541578af4248f12655ddd2e08b57b2509528a0a4cab2ae978a9326caa0a8e7f250518630ef3f499a55215e711848b15308b95b4a054a50441cbc5dcb588552da506b727e59449d044250e52cbed2a344cb59b01))))
(br 144
(br 103
(k 8 12 0x4b4af41d4c23d0a5790657061928834785aa9a0f6cb2d13f19ba7b2c140a65dceeb53091325499a443eaa9b8b2cdc4fe32498283b877c1a4c594671dd275312d9bcce4a8d04743a664152d9185aa1c6690f5a9dc5a8ab8d2cd3b85a9dc82d0455e0a691dd6c4b61e2ae75594594d33182cdc3b8773293f2362154e820775feef1b16a194ea5c67a3b15f87934d223c1a6ca7746c9526a91b246e662af251b26707391a66af4183b88d9dd6aa911b66b643366a4fe46416661dcd920ea616ecd10d045f6323646cc669a0b29deef1b4e67a4ed0f099a7f77b2c6e4a1399fd943390eaf829a4339772aec13b8671827782a352695)
(k 8 14 0xb2cdc4588b3795d2655c9b8ae938292525c429534fcab125969255543bd6e4e564aaa7f659ba7d260eb9724b272a6b2a5b3707f46926a95dc166624c99cdd5594b0434937a9869495520bbc945ad3cc6b78d87724a52a4d62cd28a4feaa27f8d848ab15f77352b8d9e3612e9f28c0d3652186d4faac21e36bb09fab76d2e33d1778dcc6fa14b87aa9232466706d58a4c46d2341ab6518caf66a06943a545351b247194aa4c5551ba984d057bfd553d91a2c4381273f34cd4ada7a126698cd34da5292e24c9ec8d16ab049a567a2de49a5632a3668bb12338906126559c582246832366713148ce2875d91b465728b0b5097499d4e29b90f465729f232144aa2aa6f3a931bf8468cac1b6953131a9c6d3348d064c555147195c90f9baf65ad9))
(br 94
(k 8 12 0x13f5dcb42c64a1760da48d1d6325aeb04b3841d965a0626be71a298d5741571aaee54afd152b3d17628eb925546d59f93f15751e625127a97843ac5764f8b119c20caa42a1d566d27a4fd2d978ce4b73e979ab64498891269712ea310f2baab92b05621061beb68906b2c64ac15d895247451aa44aa65866f2d27e14658ca52e56c419b4418674aa5e33352323288ca55120959ac652e15327d0f5b2544fc9c0faa39b9072952cf5b309)
(k 8 13 0x24c505262d59e5dc9456e82126959e8cf8084e66f3d91824c1beaea366c045a898a72b52187799b3c9685acb4c6ce59e1266d4cd82bb92c14137919458d91b92b3d2608767a457624acd2ed470915d51828e32d923241410301829b526b56a82d4a18af8dd160305648516db29129aec6424ca3e353358c9424cda496670560a7c24d9e24a9328249455e4b5349b3e0a2460ee650d74124ad549b3e1203490e32ab0935bb54555b225c08728e6734aacda2ad2ed98cb3449857ce60a1aa87a0c27e61668420c241b35aa938cb3d2a08b97cb42ac83369ad4bc6422c4b8db196c82c52e935b828f2f310d928d2f195ab553f35))))
(br 92
(br 134
(br 140
(k 7 10 0xc11114e891a15821312d73f51cb5aabb12da192191b3c94a4e13f3f43c2553eaba18bb91859c4aa1d5656c971312c74da5d1d3f0f0af29aabb38aa895a6d2d3f27418b7cbd2d0356d29ad1d3e5dcfc4c489a3842d3531b2c9d46d9)
(br 68
(k 8 13 0x1271b22acc641893b652b5925a18d8218c55556536ccbc5d88b2ed2317733298c914abb31899b3d07212223652a25b1103ca7ca396b65aa156d95ee342a4ab1b295ac8c9156d908f19d1abb90969051cfcf76705db565b590956cc871a364d512993a5b67051c9db21aad996d6494955255b321d190c938ab2ed0e24613ed51569593b64152bb6acb6b20aaa93336c94c559766320e5e48c4f9252957733909bc1e5aa49c3c9b2a3b392d0ab93b66b20a922e8f2d0c6c10f22aeaad9978bd20c67c3cbb90a1488852ca642444546629fcb5aa1336a84fb54cebb609012aa830c64cc873d875254d541a7c0fe2392d43b55520d631d5421cc6d54faec29a9f4a83cc9d2d6aa8db34b)
(k 8 14 0xc94042975304ae5d2e93ccd3ed933c25449d2b0111a4aa7db2ab0d58092351c4ac044ba7db2a32a6338559472da38a3938a511aab0576aa8d022666b1b293a8d3ebb1461b35991a1e0bba4dd40a8c450635a7eef4b0ab27c4ba8db260cbe6624648cf359266305774b0834f852b05772f27e04fdd66a3aaf49fb55b2a396857582a505298c3ca0d024bb3c2aeaa43c419564dc9751d552ad990841a472d106035c466e9f99d2c9189f2de672f0750a95d85d99d5685468c108541b3d4b2105b4f93f1b22da7c2fd1c22cbf572b96ea3179232972904f9ec8515651c8eea5dc2ed8329a58bab665f3329b0f1765949f28daa13b3513e246bd519d44f93148d46d56c8286a691d659f2d14a0c94aaac88899aed0aa56789192f5510f4293e8d060a7eaa956cc84a74f)))
(br 106
(k 7 11 0x29b640dad94fcd45d8d92ecc61b32d518890cf13344aecc651cb55216d968cf32aa45a8535d820e9e254a66d6ca7e6a15398a0c4fa6229f5527e7ea35ec4431847cb496ac50102aa247da694796b6546404d916a2c65a4b4a190f419b5b29f9a8a3286418aa93f3f51b657b19)
(k 8 13 0x11912f4d29a2eeda6d146b68ab36aa45186729e8ca9a5d05344519348f66d55a543d91112141d3c9094ca194341c64da080a8c83a7c4425d063dc653a9f2a62b36d368ab1ed52121a9a0c8894f90a327b4ab3c54c87aab2f0a320e9e12a90d54a69f88825d069f28e4be7e908a1d1e1eab09f9fa8e32bd08343d9e29452946d95d85184ba8ca62c66328e32155a7ac31127e3d92f199a95505e5b55529d3d1990b653e444a7c8488a42cf5490f021ca6834f89aa7d2f5580c7559f9d452cbc4b8530ae15c533ad3d4a9f51c444c46c556650a3a2d125794675aa8a3cfc408ca979ac657b2d0c188860aec20d12cf908065464f7354aa42cf5a97b25)))
(br 134
(br 100
(k 8 14 0x1753a7508b0af055288b1557a15651a5488a462f92346aec91b3d5229aab0774fe661770f97a3217731037146ea5d53fc49754d939bc1ed5e4c54d519192a731119a6a22895dd2d3b451564467a24a93abc52a7eab808af2ad9ecd09f9ed4641419c8b32d14174de9d23293a55561d467d15762accf24e6f1273dd2c11448cf665a2b34439293a893ccc418468933e8a8d57b64514558bba98bb399474d176535b3199783a94d4fd2a52cf64e1d4a5948a50a5c293f25f4d566e70133e4a19e5dd6c51ca64709)
(k 8 13 0x22923114f6d91331464dc409de673f3d87b4b94a2141033f294f72544c04ab81b377c4985429de6e0cf5327a26f2da99de660856272e8b010b67b1cb4ee8380b3c56ca5c3d5222444c9e0243d9eb724659c51cfc9f938bf99c214d648c9ba033f829b413257d170e404af8294d13f271b8b2cbc094df0533a251a0da21291d4cba1693c9b54a2bc6b46cf410b57a98194af579188b26f2319e7e16f4925b375cd3d99c159ebb112292972252256d52152a30be51a759abd))
(br 94
(k 7 11 0x4bd450a304f9e52e44b56669313f4a69251c4fe8ac99ea7444aa2548244679fd167abb0a1a8e7e29448a7f3d5d8b166c244453a6a99a2c4cd9a92d27c4f8913244894564a8d3b3d4a4518a3a2aee7f19)
(k 8 14 0x27a33e222028357b34919236783d92691ad6cf5b85b99f1b13d6c93b236489ec8cd91262a7372de46cf5dc140cf55b24bb8293d0929dd0ac924a24a7780b340da6b6488766aac55aec4155e2929ec1577231982973d8d86d92c14929339686928f612bf4b9ec4482aed26404d52ec6c93d3360ac95193307d2c52e930531193680cc4b46a3cce9382aec2ec7382b253f3f12548c195769d092c15261dc4067a933dad59e126cf13ab76a80ef1149b3c41abd9a275191393c87944428e73194ec040a921e9d4987941addaa50448d075328a1271ba0adc9cac60a46d330f6466ca496a68311b2322699c9d1f4f6935ab3c4659e4648cce55ecd4a919096867b3c6ca6a514a1cc58a0a5336ad48084669a7901f4966b3ca5d261196c9627b162935ab553f35))))))))
(br 77
(br 129
(br 110
(br 155
(br 97
(br 173
(k 8 12 0x13909f6ca661437b9cdd4b38924a9163f13a415626cb046484d53215b35b8cc58358941445359e827e67714d44c5921aca9cc672b11394c4ee36a6aad82c544267a4e5412a2750c5dc6735f445621b46093b333146484508a771b672b182c949c84c9e53e4a82726713548a7c9c9de7a6b0c5b89e5721ac950a0e2e7a2560b15569470fe4b8afce4ee409e415f9c9acce2d4ad32462ebf393bcfcae95a116722eb713044cd751640a3d6319088a2612105bdc466628f194456216b1944452c258a2c432563052233d131426ebbb09fa44c988e0e2b17)
(br 189
(br 153
(k 7 9 0x17560cc46495560ce4324a9b06732509cb260b0d2ea52d0587849c158254c82a974d8b83bb24b14164b110a49e4c158939554b2d2464a229d2a654d41888959cb060a192ad10f0eea1a48db050f2324649e4eea30339acda324ee2b48147ac6eb15)
(k 8 12 0x2229d2224960a4251143e5e2732525f1158d440d621e7f3e9271197b640f25f238258a320b5517ddcee425550771e9b27921e18a3d2226c9f4f32f1620b92384b3bb26ba25e4745e1e325550ee79bbdd4ff152221e48f8c812548c4519bbd458a3253909f0a23e9dc545624f99cd649c65b2064b14f2aaddc8482855a5f2ee4b3b850c1447ac4ce9306d12f4f897944ee27ab8aace4556ea60971556a2770f2aa99eee6b8ae0c29b395d4609555361f4b062d466b2f16958c5e22254a30b5a5946c512ab18c8b111e21f313683c9d54645c795552b7532a19d3255897cb87d3189caa39d127313ccbe2b47))
(br 165
(k 8 11 0x424a388499297b165b0d1328b951b9aee27b174993d155a8a2e911b2524954b6a2c9c190f4b497b644cac4bb86ca755187b168e2752d09d8ba5b6d0c5255935199c4410fbab16ca5cd8b09f43d393cddea2171c598a7905899f163ba3e7a19c6c95a59448d45627749835c143a86492377a8b144c8912cab1c591e62cf4a684d69262dc52216277648c11dd3ed9c18d92c4990794a93e28c791465f31b168f19)
(br 197
(k 8 14 0x4245261f7513e64a1f510ea4562e12a751dea35309f123513ba4c3250f4b99b16c6493e433b8928d94f9dcd60b5219dc0b1b8c96a218b259e827309544ee3f979fea79722223cb91924fe726b8c888cb4436124bc1fc85244eec98889f27ebab2633516288bc2425f5148c441237109f99cd7391f93946c667a07d649dc67105a8855ea305b2858c1482b26be254b519235a8e9b196c8588cf3911947ab46cb2433848cfc2d47e1f16a433ba4c4b5624bc3aa8cb114658a2caaa547e1753cd2428e2355bb9fc15a589fcee57c1debf57bf92f45f6e105afcfcce6b8ae0c416622a70f8883262b4920b310649de7e4ec472e22e54e5b111398b8c94c6a655c2e48e64d4e2315b682a6c19c9150d13a43481488c92b30f96c46a333)
(k 8 12 0x16712524a4c62b5782e5c5a9b2444fe93115655322c62f471b210fba9e62aa88a3cb9672221e62b75a3dcc292c98888f11e518c83c91f19a38a2c6511095888489dd099283f87ac927e335117796d1d8a27c7f51c27c86499dc4e48b5899db225cad07f3a8eea31553fc1428f77508c9628c59fac62b83064dd5462bf391921d40ed9277518c558dd62a28cb1161566eb9722f6d15632487d665b518885691c239fc428abc56aa970d9af9b48b858ce64a2cb6d57e2a7706cdd48ab06daa8a7e0b33)))))
(br 85
(br 100
(k 7 11 0x88a54566ee4c6ca12e2e1ee230527265d2fa8830d1e2e1fd478c8999229534622b112a0ce95979112c43fc142160a18d114a99c4452a1a60a58a5e32d92861af2e284ce50c98e5c97408358ba4ba06aa1225d44c99cfe5d6884f86b143b2ccf564b08a25e474087f689844f9a3118284ba0425e6605c9d48e550ab51274fed1588910ce4b8fc6c8d6999cd2b15)
(k 8 15 0x19c4d62a25f591554693e67889ac9a93f8c93f8aac41fe2a2e96a46425cde5444eaa37b3fc54546324cc472cea1d941b6d26ca67ab02d24736877753f93b7b8a99c2e632154510feb98a8289251453a1d5b3192f62883f91c8fc48755cc54cf3913d28ad98c93123cc49722a9fc9ca762aad58b44465b227c6714baa9ac1a2d933848a4cba18d5535c565e0d73945d111412728d33a4c4e666235231511a8892e235114f846c541b51b1933b660a4cc6d1113691947d1c8a88fa3919444da9108f40ab412535a048b9478ca2a8f1a823eff3308ec083947d1e229f58816eae1634148c55eec1))
(br 79
(br 98
(br 123
(k 0 0 0x0)
(br 51
(k 8 12 0x930c6aa8a549d1c54a12888889113fd1e5e5d21ea3aaa111ada44af0918caa67a22f090996090d48891578c926553191514895e1329dc658311a59ac4452223448a67116094a9509998a121ad3f15bc2d5622124d95290931a6368ec14cc915788cd44a130424c7f9893f27f518c904124f610f289dd1e9f9ad5305125306621759fcc62a24427b0f549228f0c192691b8cfe324548aa445662e8295b4cb0622b1)
(br 35
(k 8 11 0x17b119a5dfc54e1e7f2aa545090f66bbde5caa8812c46cb0486244af2ffab234ab955bda96c135e0c92a1a16282a1e98d4e2a06cc16a6416e2c1296bd9930c647ebea70f88ccc546969d951c18af11ec1bd8551632d4248aa3210e0460af64162b5523c4e414a587c4f109466969de1c3047a0da3fc542858311badecf6434416624bcd54161315276416a60c6aadd6f711c9d1c0a945d830545662145b0c5c82c961251c57a346caa30f0de0879b51cf62c44ccdb05a9b062243d052c410c5790f549ac438123cc1cfe335b)
(k 8 12 0x2c437b060b310478f460dd6caa38a910c4f12c58cf6b7191758a8a5dde5a18c13d624fd33829bd831112a2635b4560a4467b09222444aa2aa7f978a905ec10999a5526c8bfc5c54c9612250b652933579092133112719549060a0873113331aaa1324387c4410d82af2952a15260cc41837598c54488c1182bbccefe16a4387c44ad8c18b5ad90d1e0875b9fc6562097c2742912c456e768281260a2b48820c14b8ac4e6c11822a8b92c4aaa84da06f0f4aa268ac3d8652492d22af1518c8a8a4b19bb884c94a8aef19bf9092a319b88a5c64156a30587aa4d677))))
(br 96
(k 8 12 0x52c546b245e97111512a27792850dee2f05133122af8293b45c3bcbc2450f2733333817a84ef0549c5414519c1882c56a61ad330a24bd05a1dec8cd2cc609397ab2792548ac14ee4148a983aacbcced928651fb29f88bd24a3a651e15b339ac9aa64297354cd1f178899554c45c3bceeea9fcc44c949d78ad21e99996ea8f8a8caada79604889519293f8ce2c4672a28e47a9d0c45c4dc085c62a2047bba9945c67260539999b4f21b55715364cce7f310d210d3222b6d24b5199a3e0ab10a1d5c98a462af7)
(k 7 11 0x9aac42873b58c643a94235af21ad9718c799791722f7712d3cc641d4f2a191f155889ac64564a3cbe220ea3ccd53d0da56d833aac633710c3943bacd6322b4588f3758a95b5662246488a5e58c54cf3b6cae4245055783b931a9c14b93f82665f154640d7058caa5b21318acec1e62b17292ae94524aa495f51488a992599ce44c64a8cd4552465b24cd5b29215b4911662798ac1562c9)))
(br 87
(br 100
(k 7 11 0x1ad112b71906f346228cd1ca28258de3d9ad221ab3d84892c7bb29ac1ac9648d6cee125465aa2630d25b11466ca6b10d98a220f69128ee211a3de255384d1cc6c50d158809783359dc68c14544d72f489471527209d2283bd4d63512629cdee4a4961a13a5892c7b344546966298e221ec60da2b104b3b875318a11d4284f677cdc162b33)
(k 8 12 0x45424e4b190b58a83c91e1d6b7618ca2347394368277698c879889b68e07b3bc5492911999492562b3922223e328ad1d2272b048889892c439d85ac6437c548e0db190a1998b49b6b7153392544459c50ddd4336c542d6320a25c9b4b58a9d672025d0ed31572b444e9151248a9b56218b452222862b331790f64458268d9d620b49e563191624658311629b68e31422ab90969e632b13688cac45a5195ac55a34714336a66288791461ec6b51cdb155c88cac44bc556b393a86b24c8489cac4c588c5c5895121aadc258b25079889a28485c9b449b468e4cc930d649e2c58d6e7315488688458c6d15cc555ad5))
(k 8 12 0x1155880eb393cc642127513b18cd6ad3bc55aab91222230f528488ee72c54878ef1121e25a79a39523bc6562c503f8891556805d989e62ab14080ec3f3db1492a32b1548d90f24684d3d8139ec36c51192a5b2629ac4458a2e62b3331827f19c18fccb9ecd38e6466f61e97b21a18e33ab0638ce0ecac51838cb640a0b56f6632ea354c63ccef5607eb14b43187ed5c1c540e79b088b15aa5886f067f0b10bea650435ac47e18a4531915223514b49d3dccceec9)))))
(br 161
(br 99
(k 8 12 0x504afa94689ab19079baaa260897992632ac9794b29e6760a4e1b3314a296c18e849552d52623a93e8ea961209d8870231a7e32c50a59ea1a2969f12f3588d43aac8d94614a9710eabbe897dec938781aa4c5f551bbccc59c932acab6fa5cc4a588724cafa3659e96635285456711a1cbe91a6b55cf63a52c46cf4439024f44aa3a1566b8112ad146aac438d64c50a21ca310e51d144e5569da5702c98cb6497a7628d7225e08681346cead05b206a69dae50e5249d2ceb915aa33182855a8724c978b3ab50ed11395a8d12755a636a94f2773d2772f27755276634f88d55447592475a367254424c605db4b251d6898b4eeab2f0264d1d5d1c345094cd56823666a24434932d92be1323fa0d4fc5a36d18ecf55715)
(br 85
(br 100
(k 7 12 0x6b063359a52f4bc950d169a38989226b2632f12f33928beccc2a49fa7e0a4ad440c2a9a8c963a4fc2d8fe4eb44489a3478cac4153318e882d1c4c459ecb7f4ae053f8cb64979398c82447f35963692e66217cd5b762f6d197d3c1625a48a7f6892b673383fb443f84b5a4d64a8d158cc62e414274feb125e58a0451ef6bb98c954b87f16909d68ac51d21a049510a173553fa7d0f15)
(br 96
(k 7 10 0x10511d45cce9323aac88708e9af2e97133a089398d1e5e06748a4c2668f1982c5451cce0853191a9735846d444991da3c660a06b04b30a4e3b5715a24e3b6704f9a3058c89cc35318ed1d0ed913ba397d41436ad63a10e4b2062a4e51d4cd159282766d82d1cb78ad19d273f12620b510914093f3ba3a3e32b1)
(k 8 12 0x2c42c51d2a4d62c68e6711a58a5c8e8cb87c7f32e43ab854ce42a4d6294ff1db3836c5419e3b51424b38a99ec6e8e870872963a25e6b21c5ce5e2b4439d67b1d8a811ba0a733d8a83a8b3a4e7e876cc756a09d2be631501fece0ff67b28badee9f318a99c98967338b9a08154feb91658b931a399e333909cd14a2b66320da7f4fc8ca729d11b3fc140ea7f2a8978d93b418aab49c86d5c9992bf399e88292a1549533cf41564a8292d5222f6701dce67a751474392e4b5a87f0fe0ea369fece672a215a7f0fea390caa33a1c0ea6b9faa2976cc7562d1)))
(br 79
(k 8 14 0x276b18c8354f2b90c93c84c6b279caa6458cec60c162b9b0ea4d5199d8d92c59212a97a0ad920aa9ac5830f11e978c12fec5378d94551966ee64ecc9232c11199d98a2c50560a3c64ef74f8799c4f5538ea321722927958b2416d5358b062a21f3127719475b22e45cb2487b042339b2d94f0f24651ec187ac423a9e4657320c3c93ba78474f24347c3d725cc8ca9e2324347c3d82d9a3a1c5c88cce53313f589752e42a69dd24f2b198c559222a9313382893119a3cec6a2b298c56a6b16097351d7f056d338297f9eebcde064df6629515305418c18785d8b171155882e68296e63150b6b9c9582f7)
(k 8 12 0x14a1b24748354cc41bcda24b055484b2a632b1628b9315aa4ec6f2764cd4758a04378816c91906b2ac1562a932e4548ae5e662335111b3ba398d929708ab55720ad8a962812a59211d58846502751fc0b6798cac5aab92625493131840c550d04c7263fb386f36303199db268e8708bd9cde0ea4b4b94745c51c96978c8671472392e4b28e51efe45c4999cf7b39bd8212f151338a99c4b8af9266d338b919cb58cce48aa4ae50de19d2628e670d69725c75a2274b10de12c6f0bc5c424d13a88286d28ed13a92d62976a80d18cacf479d9bc26635e5d2e4ce2e4b21a20a9128c41522519d62a2668299c98922976298d92af))))
(br 167
(br 140
(k 8 13 0x4e53516298d44ac9599ac5526b794d4d4b3ce68f7b1354e6ee18fab4988eab3311b21e56335b7d2c2e4f64e531273474fd6c6c8364ceab2728ed5f1621e960cf671773b8bede1823050eab0751396cd45673b90f4b4984d706872829ad5eb73f14b127673b95b4b96712f3da3858926b790f6708291c87b3838d9e5b47558c91b37124c98d6c62d1d8f1b0b16c8ab8a89fa5aab23d5a1bda5d5c1b2b93050e63e1d3e1624c62aab43c62a7c6489ed2d673b82d863a5a7c4aaad8e2fb798b05c833a1e8f6090d0f8726227d8ac7ad9390c5a59dc60a1c05d62aa53e55b1d260f268ac40674fb04d158a3c19c68a1d6213558b051f7908e20ac120ac4aca58c6c8a9632d55d9c638b16489f18268ac4da156439a2b14ccc4969aa588b491ea691c9ec3d3e21e9f63b168f3b)
(br 146
(k 8 14 0x43c06eb64983bb0ece4be6305183c590fbd84b90eab8dc7430cd1588c3222b150887c44445861526768ac6cf3d12628531588a8dceae2725dd516486098d8705276c59420b9bbdee62b14b9052be55b4443cf31125e21e7921ea38893944457539bd931556a2c982a758f33097e0f165050fada3630caca1c0c93cccd2ea30accc61e99a7610f49a66c14793b68ac460d336484b9e455b46e32fbd8c91750cf6758c6c63ab73b12e63a2333afc54444da133619077343c43e661873320c82c3e6210687ccc87ded5b88ddc3f95f61d9cee12d7b43c31854b249693b54ac6624ee2333266408c60fe414811466399b26624cd5b88b0d2e097c263a87a94889092a60a97a7d8ec50b4ac446963390aadee369dd0556f7)
(br 134
(k 8 13 0x3cd2db28acd427c876c864d662b310c98acb426b1598951055ae50eb788749b6460bde3a3de5b3f18e1b288a64a90d96389d64aac31c3268e97bda8eea1e4970c7b07511754e4f3771b3a78eb1c365753063b57a58c50ab183756c8b4b04c5988ab366731d8291d7bccc968a5a5a8e5545583ee0c93a5ce5652f747079a58d59fc93bc82ae72cb8f268dee8f1d6c86cce42eb8355c47539c1983d9ddeda2e255e734b9a84bddc20bafa5b6ec70abb4ae747bdc466618d8b15613131b0c9a899a0aae8e0b961e1c9a8b9a0aae721e461556d164dee2b2f)
(br 152
(br 138
(k 8 12 0x2c42c66628eb1adc1430cee63a36564a3ab24fada64588ba91c60c3d3f3b186ad8c32c55b8287731d33973161571d8dab6414a3a5ec92ae87ac6775105d505c396f87a7c56582b19dcd425f59a38b121cc7499ee0caae32facd1c8e0b199b0ee65644ecf2b1075b893382b0d2e4151d2761e50e2c6ea13949b060a10e3da76b9126c1aca7c828c725c2567217258dd72a5d4b1b8d1eb2c38783de3ac6ddc356cbdd68e2eb4727ccc58863a4cf7a0cec174871b68e18ec14995905d21c6d666b347cb89331828d1c9368cbd577b)
(k 8 13 0xea4b992365570918e545822a2617b8c109cc3e8e2eb5912f77272bad1cf799dec2a60a559a212a9f608c11161ea4587515881ef4e87152aa94a9916243aac544bbaae9fdbe973523615797a88ab43c25ec755d45262c458ddd1bb795105d4ce995890f0fa3851eeab115154a8e677b6c8b79ef73099aba9a5872e55d61a8ccc20a97a8882a5e660a9a8c161f7b1336f431d5799e9d32366e215260d460b4b1871b62c744e63a09e55a96c7099416eea3ac4306ea4e69a21f77aea766603b9e6e268ad42ada228ee3752ea6894756452dd52b4d097df53bb8a722b37587d75556c8b92c430c55b1d264ec9ddd443eae63d2eded99a90f013d3f0fa399c13f3b306964ee1e09d8bd476fb394b21e23a96cce969f14b5ee66a3bb9dc5890561a5c8292a12ad952b1d8b11))
(k 8 11 0x1fc9350aad8e15555b1da31b0aab1d570918bac8a12acc58495f3144caaebaab2a0cd5b2272afab42737158a82ab68c543649fa96b16883465ed9638a89513cb6586545091865458e10563aac4cb0c8ed9aa821cab6cae42d48d58b44588a4d454b46db2c34786390a0c355cee51c4d44a8c258b1d1715bc96c3d864bc3fce48dc745055f6cd1d562642551ad930cb50d92758e5a85587921d1ad95c91eaa364b51156a82791d43a7c43aadb2b910f33aaea390f28e5cde5554bb0d1e13eb534496a72526a29ab0c0aaa349eab4e88de5cd15562ac750843e8e670fe61887cd52f2971dab9dc589aa18d869702eae53e237090ce22526d952b1d8b11)))))
(br 97
(k 8 13 0x11917510558ce6329292536d9c494b650535b9864ae257cafb66731905b5888cac6bf25b39dc51e3251c9cc64314b13b8b116305cbc9706971738a83aac427ceac58c85153f8ca22c514158a7b1592858d5d054243141174747ac49e0cf4735c545656a6281b4cf471152eb25625b147a2858a443fb26ae9798c5ca382ce77589f42c6cea385c5635f3ba3e72123114640d9a6d9d47a58536cf19c3ce67a16233d9c9714d8c89acf62b87135536321dd6788d2e6209c9dc9758d7e4b1b0b13066227c0ef7745ef6182c94e6db318883262e0b71725f2e4148bdcef6163170f264c16db3127e4f8b93a8972e2d3dcd5f50cf62a159b8abe88ac53d2a213ac99c836a741aceeb160c164b33)
(br 79
(br 146
(k 7 10 0x31458941bdc5498941bd9314466a31633570c115277aba7a1926091c60f364d42596d0f5708ce0ee60470db1737175889aa2ec17bcfc5888b884d5e0ac53dcb618222b7f62c5c2c50e18ac7bf96c2c58a47c3cec588c1182c582830498aa58b05ab905639ef33)
(k 8 13 0xc7509116289fb1462b666b154343159210fbd9579aac4b2932264a9bab15820cdd5e0ac5849175b445c82db4b688bda66b4760ac44d4b16093b1627521d72d9182364c1998c14cd3b4feae305a75fc8791e8e027a66eac14262ec5888b126b3b06d58a1c82905aab1c04bbaab4fe54440abaa49e562c904cd65b2267054999b61d7328ea8c3c999264d62e8f096a9825aa7875ccb637cfd62c1065e7b11416aa083cdb5e470b635aae7b9de7e13245e6a82e1d7316282c3d1ec58acc44588f628790dec3a3e7631557099276c547d1e7e53447d1cbc9056c87930e5c9828f58cec2c6764ed1e0b12da3c2c73677ab88fa3cfe721831718e2c5824158b3b18e17f1de76b1609e44f62e41677812762ea152654cac5821874eccf470d71762a3c276c58b93b17526562c113ba3b151e2e6c5337573bcfe6319))
(k 8 11 0x16b2524b19122456222d2a2cee334739422e4ca462a244e59284febe9da8e918cb04454679897725c98a2a8c99e72495cad108bccda2314b54ce22869331a288cf42cf5f9cac64a0b558ce44f54b9a8b19cd1e32d507b6289110da5cccf259412e779992315151af8244ef3f266d18ac944fd231958b241ee4a868276a9c0c65b221c4c51b0b73bb3ae43466246ab62a4550d2b29e9333160b250c554821cd69d56c65aa2ce1d4979ec6d252369881f6729d3164b054354ac7))))))
(br 104
(br 155
(br 91
(br 73
(k 8 12 0x1aaa121ab51746a9e462a1a979aa27ab53148525c148a885828852d64a03f3cad61a29b05094a9a8d11a4b82c940da60aad1a2535d5a92982c35220fb150bb051154cc962530945716416b725082e2e660d53cad505adc3507550b55792984894c250d09e338b5b8c6442494ad60a5f9f894a430d08a589330598895414ab1aaa10d29fad62aad11916a56a862a1aac11aa468ab11257ad65e4f1aa4697490a4a8a9e61b39)
(br 153
(k 7 10 0x4b1ed6290c5429a8916a5fe425dcf6c515ab125c1406762a349ec3e2216ac50c95aac45894d62e0e0b251aa1e6821392bf5b5790457daa799083d91b050a590c551212943d1b056c882cc4ae891b2c841232164e341224b82dc494c3d8b0d)
(k 8 14 0xb5415150b2b125e8ad5484a0a4255a13f45736730f592c50d90ad8aac6ce25d4d109ba9b2ad62c6412fc5b54f232446ca51216b7116ac96283ca34b54e48c84f94ab5b30d05a9b4ad8a8a695a4b8286496243cc990b145898a31462ad497050c9629ab159288aac456a0ad929a9dae220ab56493b87b16322532104692c7b94a24b881e505cdad5924a55387b143ca0a338879a4279213ca34961e6a6d98687b21a66e825a4f66a90d337412d27b1195092186b54eb15182436423d8b4ab22459325465aac5362a0b641b6ba2850f9e8791318aa2d5ab10d82ec35051396a8f235494c34325396a9743564a799092a1ab83828a120b3112990c3513150b582898b24af15eb58aac4b48b52523cc3446a330525b645f5b)))
(br 85
(k 8 12 0x5c4ea7f56ac456a521fd932f0a52c6da12a691413a879b2ac55ad912a5553a1629d256db11056dc5624a41d42e6eb6556ac5b3190b28d37b8ba524a56d0d2ad8a833ada7d2120ee2a4cc7f4bab562058c555a7f0ad33a4c2bd09589b259cbfd967636643478cc1425e58ab65204e95a7f64cbc3253a129ba9fd5ab18a9334a45a65299ad427533878979629d64c56221272919256ac60b2506cad43642fa768e274ff2f2781fe5e9d2e860ad45ab660a0b56cc146c93a794b851e0a8d28e9d105568735292546a4c6cae40d2793f94a4552f4eb24cf0d)
(k 8 13 0x9750a0b4762c84508484f2755ac541ed8a03cda5395ac54f71212a5094bb14ea18286b15272503cc544862b39ad82d4ea49c5424cb49ecce0ea4b1ed2ec5a3c64a190598825a86d5445314b915414908889ecdb19338275421b40973336a752e1d56b159c8b6c442d33b5096b2572ac45b62a2d521c5a1a4351505684e6bed5869d62a1aa4b1bcc68967b62c84628c52764a2d49d8aac6b64143366f86a240d8de9dc54414242c537c35121210d92137e6e2a22a9103a942c586c84f6670ad3150520843643153c96297a382764b110c662c962ea5692e630505ab160a272bad7c3aa246a8f6c590c3666c9)))
(br 161
(br 134
(br 85
(k 8 12 0x16e3091b1d6cb046092f4ea949e9412ab2997c545a93a36464a74a225367528c718e5dc258b521d9d6e932ce2fb67d5d1c55c8e14b8ecc69f33d1a0c274d98e92f8a8871ac97d045a91d60c165229a2ee8c16eb544823ad4da52e2451c8ea7d55062671d28e99a2b2f157478b4c1482e8d41b3ca4e36d14a5a88d2d45696b1d6c8a51a53d1931d55a52cbe2ab9097d053a0b3eac969d3f9412ce304b7abc152615a6921e1fd932f8a849c166725)
(k 8 12 0x4152ec53dc19d124cd4706b2590531e5d2ec90f214aad9dc419254a6b767438a51334ea2ac931860a844f4f2b529526c711252d8a224c508398a2a14d97db512929e45e18b252965c60a4a72e18a8acc4af98b25cd92c3164b53ad96965c6c98a770d92eec53b9254bf2e4b1b216a82b6441a4ac53b83160b25cb98e6620a757b84164b9722a8c92582d9c9288c9c45aa0b25cd8adad8b68b54164b9b197aaa735b2dd7c4e41dca6b638d2c8288cce421e322253182e6c4fcda475134bb385113f5a8b54164a4feb66d3ba0d26b7))
(br 140
(k 8 10 0xafce4928ad9cac49284bceefea3a733d05667b1d35562354b131c30526b7628d52ba57d3b6aacab18ac242c42c62b5b22a62a4d6e2541d5290b9bad9562ad1621727556843a0cb95ac7556d90c633a2e354c516ab1a391749836ac5170834956a7f15a6094f1bf8ed9d0e8ba4c68e621acbdd565223411e2a2b52eb19dd1d564c4297775a931cd92caf92f3b18b18ba5d5d5f3b860d2c23a7923ac1ab93efe0b536a2aad3131db3a4d6f05)
(k 8 13 0x25e5899516aab8e90f16b1d27b5b15ab3d268272c54312ad8aa9709041ab62a25d4908b92e6683628495248ea556216b174a43f88e4a8b48b53fd9edaa4c5422a3ba49091675b67b154aac55604b629ee2daf7a08ad24cadced631707d2833d22856a5c4eeb70f58c543171230551455271d5bc14274b72ceb14bd9206d236b55bd05ca57c528adb4ac41ad2e5bb1425f4d16297ab6d215a4eac6bf158484bb144cd8ac92c42d56716a9710e9394825eaf09252b558aac469621825a86d8a544608c125889304b512f7b31b1494ac666266911831d16a165cbcfcb523ac12dd7c2d4da12984d7d12830c14ff2e2d460a3652ab49ade0b25)))
(br 167
(br 85
(k 8 11 0x12a9d2664e68f7b0bec4451cd98eae487975a0d26f7150c72f7478e884d1c339512a52e95588a4dee2b0513a16b316c858cf4588755696ad99f93d26347276d982846e8eb10a0acaad58b6418e939dc162b1920a20a23b059fac67a43c2351d10d8e16a54a5d63059982756297b249794d2de33a75922837b87c462b2518e31c3074b97db427ead0fea3ad63ab96c8486830f141bdcbe2a23b0f23b512be8786096b6d18e9382eac1825ab652582dec4bd5724377b6d2e670d)
(k 7 10 0x8756c54b52be1518eaa41d52ead62c1429693151548c149c16670d13d62a2a097628978aab6771914b98887c752f8684eece1ee5e0627b19d0e9d20a4ead49d9318284bdee5e19d05318849fc9d43ab62ac905ad2d0f8e89710f0f8a81fc93bdc544bb160a4cc1270923aa982b145a88764a1f159291518ca5cbc468f652d26416a24753d2972f4ecce1aa5))
(br 91
(br 134
(k 7 11 0x6cddc27377258bbca4f6629dc6ca820f7417379746515988516bf413141ee82f79294194cfc16a82a4c9628305cd87b43c57d265b178878879ee0ad920a4149a1927941506c529606d48c14b541a4cee242a5a249329a948f7a09114a696b532e24c486839bab89292c7bbbc14bf33)
(k 8 12 0xc92d4b14f41e56ae50833d9924f68204a9eeeb3315788cee1f1513f2583ca444567e83498cd92e87e26762d3174548924e8221e6d0b5879f44bab56207dbba7e8ba0c2c56b0f0833388321e6db6816a838be25619eda443e7a312832434d2e96d0e599a7f973ee74f70515a242c5af93da083aad418b212d51ac911a9e95965e670f8884c6d207b4eed27550d05ca234596aa69d9b41955af85aa0c8d94a4c5aac446aaa2eaa8ccc3ccee421265b43d82234535927b5ab160b2509cd7d622cf5f9f8c90b1bfab6762c46096a58b16222833f2aa2d92f3b276554aaa3652930b564ac464ab22c47b98816ce6b2d54ad4984bcec9ecfc36c5828b107925d62ad314aac15b319))
(k 8 10 0x7baaa86ad42d5218a9252772162c644956a2fe9722a6714b0d66fb386f3387b4ed2f398cac44862a5fd11162d509790c56321aa57d5a1bc1dcba7b62c840f66f04b3b933bfa5d3ab192894d2c3d83592c2583b92eef214bcce1ac905d69699c353a16743a74b51338687598ab62a21f1521e24ce65ac140f6c582c94439473d887139a5a4c4e90f4692e2d4be7b99c354a193150a92b58b052428ac3415b3b8a84ec96ad62c65aac7)))))
(br 98
(br 134
(br 173
(br 135
(k 6 8 0x11a791534792146a7c498609274b22a60c853f290ce4856ec90c126f21242948c1225268d5b851f362a526127652eb539bc84338ee61492aa4549839b2581a49ac149ca53f05)
(br 155
(k 8 15 0x44494a221594ca5505988a9dd4b2d5e424a53123298a545756a6cc14c183cadd5954e0aafa53210d81dcbaa7e5305129ae8afdd6cb21999cb9b09ec65216a9194860a7291912298a545d6bf212625d6430564e340ea8f2421b4ea796a848592464d2790369425d59321464f2d50f2242796a813e2329324f7055b90523c82ca42ea0a7be6c48992244da7299d86142d51b260c142423660ac1509055aa3c84982a50509adb25441dcd21dd8324c2ec182ca53f710b4c640afd652f753ac85aa159af91f210d7292534d2324a69619e4311618416439723c0eb756c8c182ca494882e4c92243053a94b484304823594a5a65217129909218293542673dd3f47)
(k 7 11 0x3260b2519224c3be6e0b2926a948bbdc5470772de0b9b25898dc54749c6441652254252b5b4c16622d30505ada60b2507727e0b290d88cc144a9322d60a2630592b271a728b4ac2a2c644c84782cc40f620f364782ca68f3f0484c324a30e5290add222e6c11b2a8a0d3f718292109faa66290c14afa962760b7112e0b7abc148e484262b79f943bb87b27eaf053be6d9333)))
(br 155
(br 205
(k 8 11 0x2e2ad077909119f9218ab2482860e0a9fb8a1e0b8e2c10d838382a7cee11554c609dcf37120b0f5ba4c0c3949758aa8c45531bac859214711165525922a75d546e3216a8246226c84a42e9f60dc454460d2e530f0a4a9697bb8aeacb499f96517124b6d96d4e62c982ccc88bdc23d294f8cac8494cbe2a17554f0e65ee69f989ee182d51522e9eec31053051e4154a242d91823042f0594a7cce2be04bbbc860ad50f66a81f9ed4aa32be1b2a394b0d2f47)
(br 165
(k 8 14 0x1216a9198290520a3f93f2970765175446a733649cb8d025c96771926761894cc4a5172674f88caee9f20a670c5aef19319193cadd2627c52b248c8566334d449053254a2b44a60a9f6085c568a56497f061866097798ca444642d5242948a8ca5752a2a7c46eea695398c16667bdc44b9264c4c111cb7d594d999311877724c0cf774f84f98cd649eacbbcce0b0f1514f86ac66d269e6225c30d2fb1bb8c11a761d774f92961cc6ea13f31050932a56a9294c60a671aa5292961a5e5e323114a4515b26ac669b47)
(k 8 14 0x444465216a8b2c660a72825f31bec5450cc620b31cb890d7cfec1d944c60a416a73364e340a8a96429fa98a554d8616a19e0b534989f12c6492ec312e18ee66b0a12d53e4159354d6e93cb9ee565815d4a6da4a4a9a2433d05964c56a79f29a2d2a69e4a5b39910c9529dea7b7c18a694a31892d37077314d12948d460b77063296234f11151a424f418d2f216a81e593251313194b1112d636632182d4e677125213e6330c98aa6546533382c3c15190a46e21826724297a38a399c891474ce0a9764826691b88795468ed51331ab473c931454a1dc41ab151f8f7b73bb254614290898e5e0a4155b711826cc3c48505648c90d5a9c8498949324f6485ab05b890587ccd6e0ee275093f915c186727666c91211aaa314da8c15223548a8ff8313b3364dc488b942533382c3c33931254a36c8a8a5c9099daa7bd1d877b)))
(br 161
(k 8 13 0x1926b4be5c3b92f25e2f5bdbcf70ee32ec94bd4c43cc70a343d9297cb8a34f52fb78d9060a7cb70cbda56e97bbaaf059998c415065c43060b1dafa4ca98de28ca9cbd2e3563228e631bc94a8ea98bbccd4731a5e0a1975bcbc97877365270587dec25277b786cdbeee7b86a830632d50c13b8795bb645e304c735dbc4a6ae4c42e45fb8ca498c76ef333dcc62ee77060c65aac70c18288297c836cadd274b15743c5bd2db22946494a971773ba7ca48c147662b782851b643252e6084fddc5bd5e6305258325469731e8e7b8b7232d50ee12f87a3a79464d95bc15279b)
(k 7 12 0xd6c939460e325460b1d32e3265a5253d32f6582cbc1872582c3c97a42969512e3490c96185498eae63c94ab98e830639094a648928eac961a5e0a0b2cc64b0587ccc8aa8e4744852f478287957c496be51c52b1c2772ec34bc166648449899a5d870587dec9a93523b3182896d84655838ec467e5848ed5c988e55c51dbbc466620b652d25a6ae4757125b212e349bbcce5f4b))))
(br 140
(br 108
(k 8 16 0xa91dc3b93b63b5421f4d27a0a060a36764d11ab935831ccf3b0eeb54aa7c3392e8d87725e7ec309f1294fa4e7a04fb1efe020a774fd2f1b77aa85feaa11d4b47a7c3ab0e8f3527a3047d4f60b298d80cac148f474f93d34f055bcd49e811e8e9f82ca67e2b42568e414060ae6fe5b43cd68d63a7c1226493e418288788d36cf4f2b79dd6c5bcc64b89716f31926c76a84aa0a254adc16ee7712ac74f89ea2431a8c82d6c418a4d7cb3d2c8382a4d6f4328e1fc46a5d92484c91056493d878d50dd6c3c8d25683491a7987a4d6e20a7d274a59054541f71652e8b4dc18268cf8d12b9badb24a5c3c1252a2e4f233890dec4e8f34b4bd1d86063b893c60a124f7022d449adc9f0506d306962a60a296634ecb890561e775b15ab88c1bfe0c8e4ed3d15305339ac5aa553f37)
(br 130
(br 173
(k 8 15 0x56cec4dd3f5a89f992b50be143378aab4ee09d9fb2427f312fab552c309d64ab2324ad9884eb25591922c55b310c1408339dd862b5625a4f6910d89ba747913f48ab460816d836548d5526b72120fab148811e8e8ba3d3f548c6a340cf7f8b88b81ad1ac19ddfcb64fcc0a433b1219da7f1723e1c5dc7b8d91732b359fdce4a4fc60d552a4c4a3cfc304ce16a433d8c135e1c618c127f5d1824eeff4dc38c127f5dcd96c4fdaf17f339318be1d826f182262adc685a93f60ca535ae9214c69b4b2687f0f64c93f50ad4a94183bd7409da3d829f94b0db3fcacc50956e343d8a92d45a85d1e2bb51948ae8ae9b71a910da498b121ad67f7121218d48542671424760d1e6e9f)
(k 8 12 0x14d14b3b92e49957055e3b51b9c954bc1cfc60c7f1aa58d1d2e12ead638c73062568e4752d3f3b0de3396517f51d462e2ae8ba7cfe106a5d5c55d7b5fd3f172ce474476ce5baf88ea549fd269624506b749858a5c324b14b80da6bbf9469704ea49889f338c9276b14b8f68f4318248756b887b4858d60d923f8576fea6d2e8e66c08f60a7efeb8a4c2caadc6827546c92ba30642305229f1152bac14fa4effab09d4f5864f57f4f90909126b09abc555a09da8cfd1564e0c4b81835d36ac55e2973b2bb514fd1c7a1426d02424daca3583831521b4aca358293151548fec1dc41e498aa4c1b28c6927ab14984e0e2aad01defe7b519814a4c0a53ab3f84a4fe971024a4ff15c1b26eb37))
(k 8 11 0x52cc74729e50e8f2d04ad16de494d6a3cfc3b8619dcb25895f4ed594ac542c67e2562a2cf3f92d6c4a9699d91d28d3d9f818d81a8a7ec91821828f1ed1e6e2c4648c1aa9637d059274a9a2cf6b64dd254742e4adadc8428e6d3cab64754756e7eb123a090e36b64ee8e9f46b061226e8f24263107712420813c9a45c676a6955424fc4eee27958ab4484c628e7ec90c7509379d91b50f521e48f46d4308f4fcdc7a2c40d42bc79b4e1e7721add1e2ad5)))
(br 130
(br 173
(k 8 13 0x60a4c7b1829da12d521210936ac43eaa5554882c4f32102e88e6d9bc249093798aa55a0ff1716a9707fcd8989fe2e45c90921b893fc6cdcce2427d2a29d4baa41f4cdd5c2d6eaa8dde661ec5d509cfa5cbd8adaa891c699c0f2b5ba85da8e6e6e266a92445ae6e7e7764b0cac9122b4f24840f659226a291888b52a215a7990a456212928a74486b2236535511b0f6083ea441eea29d09d3d92ab564adc4f56215a369fc326aa58a46420f6c946c26eb19487b64cfd6a4c4cd88663da44f4ba4a48329ac93ed443691743d1e4454d52c8552276c70b16a856ac4924883e95b7154cde1204248a34db5420ee1ec77be86c153c1cdcce3ba4cde6d0511a4ee084a526f228a26d129424de6947854cc52940ab44485a4da87db55d94811eab3784a35829f)
(br 155
(k 8 12 0x25b3114fbb896b2663212133d13f84abb292aabd9fcae8aca9b2d8892d9897790ccc30d525449985be5ea3216482e29348c24226a3111924b622546139b9f85955a5461ea91220ce9325a4923d529f2a2546f62436554756153513f84a9532d25b2199b266226687adc569265ee665a8aeca51a9f608f464864d4453d93339095194894adc236122b294ccc2366667c98166435908d50ca6ee9f608c90cab2737299f82b562791974faa487879908fec916dabca5511525c586bb8a8959a7ddc96bd8a8ddd7355c2aeb8d672e4bcdcce6375151ab97790820d529f498c19424b6621139728531536f7513f92119764c44c1ca4ae8a6dc55214fb8dde4260dec4b496dc66230751888c194e6e66a5)
(k 8 13 0x318ff512d22a38bbb96912f3733182192a917754df6d2968c921e4b16987a4c12a5493f9b649fea233666eee7711d6484b58a5c595622d26312d92b799cc4b48770b1cba5caf906b7b297325ea3091090a941e6d5f3b8b4a675f5b93318b66e67770812c4b7258b4ddd7b1acc7974bca465e5ea19098d8c191d5f192c1a5e7608ed25629fc267a0c64fd86cb88ecff066b24c47662a188e9925a4fe9797decafc6ea2193212a260c3c325864184b54b1109f31cc61f8b03053e63159a8b0ee757151c59214c4b4def2e23a47593510ad9086364e2eee4844ecc487ddc16279096f5cee65c1e4a37731cc59225ac990e2d86971732bf3b9084fdc50f88b1e674f)))
(k 8 13 0x2763fa5c9f2e628d673b828cc63fe5d2e454435bd0c9f9714fd315ecd63f897a7e989ac5c6627f948492f62eaa3d592dc19ac4b7062e57b61852e0c94ac53e65d114ed2a7f8acdc2bf673b99730d2e6342c496772be254acabe5dd38a924267bdb0c2c4fa9d83edc6529f9bd6c286e25c9552e2276aaa1889152e2aad6e1203051b374fc444fa2b09968912ba9694248a8c1e55a96ac44ecf253ebe15fcb8adb8d766f2115f3b9334ed2e454b489098e2a9f8f45493aa59b8b1486b711286a886b3184b642795296f9f857ea24ed635d25e9d9970a53fe0e6f718a84866ec32be511559b83caab374ba7e751373b9374fceeb70964b5496a6e4b49d8754f86361cde22e5))))
(br 134
(br 92
(br 108
(k 8 13 0x11916a3a91930eb543d2c4554b474eac3133a5a32d505d6b37b8aa32214752420ce8560a34564a943ad63a4645ab048c983aacfe22ab0ea4fc10f299ad2d3e57ca3c444e432b879cdd6969ecd4a5987298c88d2967b0acc551a12d6a9f87d6c11a9492eb64761e14b60a348aa627516b1d11d5adc452d1a1dc875aca53e4e457e725c66b196a8236eb1546427f3d8c8bbcce97290a8cfc10c6b42b051a26260a1d6b1d55d0c3a9475595b2b65c707572e287dd6322629ea5eab8a8b8b0c9f0c125d6aab888259a421e7925a3428613c7933879369a55a28ec14bc25e96791824b823c5672879ad1aab0f28a852e62793a80ab2152d826b1828a9e51a21e3048e795aa7c18287833d55159ca34d651b0e524e4b522a7524225e33710979089f8c3a7ce5478cd7dab37)
(k 8 12 0x24b2f28c4c4974356c31c9d469415d52a0bab0ca296cdc35d0d46131506f74714750537bd9ac4de529d2860953a94b37bd9fe5f150a5081496f7299b9392522f7299287f9ccdd5624b295a91d0b50ceab9bca4558b52acc34160b9457e82244acd44c12b297d067228c91092d0eb297d059231ac912e12e6e1933761ce42a3219b8a39333751dec358874fd6cfe2d44bd37909438cd1caf8a1e555f50943968a0d6c18ebf438c8a1081c088190e549795f90d066f3911909bd7d5940ce7022869ba8d594be8210257d7b318cadece0d7cf33790b24ea18350ce5eed5))
(k 8 14 0xa5a7c618c315661def0635cde52c1092b067254c8eaa64112ac1146a9946622833725f2507d4b91d60860dd6630594843925a6d9c948a0d0e9b2f01866b9ba8eea146a0a36ce5eca0d0e5e7514627e8654c52dee5e7f8ab247b816f39b8cdc9087d1554319424a19219b8a39f8c0c84f2146a9954793fb262ad5079a18b89e66e1e4a11153cc856a0d60ab2999d0c1ab493184a6cf4755c64524c60ce791499a8a4cc63b4355c3d8e2524aa3412f98da66e23a7146aad82182304abd1a544bd5f3ca7f4929626294cbcf22af4b157674394b25d4604bcce9687096a34193128c556534b1534395625cc1388ab2fcbe9230427f22d1cc52b432624c52a11a0ef434fca69654cafaa73390d6c3594d4c52a4c515034cc4a1baa5d46262794542136952e8729978b8cc43c95b4582679bafe0531bac54c190cdd92d9))
(br 108
(k 8 12 0x2a5370d246d0cc30a907721e969ed0cda9f17ba3ade0d78313e55dbe7e2dc5b84b92d622eb31304b7cfd56ad0b3a1d56b5a1c743a93d4851a0b146d045d4b136827cd68d4f687354a81577598a86949a42435b21867555434f89098c9555a3498ace9a8ab4793b0db4707536a422ae8f4106d9893da1cd4f21e42c331bacd450d3e4b81386b37559b652b156c549c83bdbe7e22aa5a7e7615faace452eab35044e0c7b43cf457eaa51d5f9e843db66b3f1422ce87aa81e69236a342ea8dc396d3f3bad8ad2846351a2ce6b13e8f56c549a8adb8856e0c61d6ebe27e773d9b87947421e724753db892c3598c2b6fa9ecee86d5)
(k 8 15 0x1022c53a57c8d11b4112d9d896d7e87654ac549ea5a1672b7433cd1e1221cb6a7a790a1438d61392b48f67284f227d1f3b0ea58cfcada3657ca3a5e774f2421e5621d47f50858afead1831875bafce40ad58cef3ab3d1d1e3257b12164cec090b2490ce716c3afa778308fc6861d7e735b025d1f3bce867b3d1cd73728e0eaaf9e55a137a387f12d43d1f37952586b31856ebf6751c9ba7c96b24206820a3c89e562ad9dd0e2ad5))))))
(br 141
(br 161
(br 128
(br 104
(br 157
(k 7 10 0x2be7704ccf6de2ad274f11a6a91543d3e11a630da87a2d2f472a6bdafe27cb8dfd7b55841706773077fb9c9c55877b98ac8aaac51f7ba390560d73c7905169219152d30549dcc126a4c16d2555baab152ac8326d29743c1b6d39f9eb3eff170a7ade0a29e23addbaf7)
(br 108
(k 6 10 0x28aab8ec9c3763a376e33d0b5ac85ac767a7909eb7515a0a54171b9cfd6e171b9a7d4708ed3d9729e294ef77b889f53c2ae9f771718ee5e7eb799860d779e9778ed642d4b79e8a8ad63b7154e4f05)
(k 8 13 0x11d11229682b516f051ba09eb7829f40c30557e66bb86eccd8e7bd3c156c72793d1acde16b152acc733dfcbba4e13f93b04929eecf2de0a3548e83382adc8b8a25285960a7d6a770b8b56322962de7b1d19ea589112ab79eb54b8a3ab16e852d632708eaee60d778b9e67a0d54ba751558ccd92254326bf05066b1023dfcc6cf27e3bddc57c58a7b41161bdaee2d6bf05cbadc375564984767c9c20cab2785598c1baab25ccc558ce93478ef17c7893a2f8312f7f22e09f3ba7f7745e4a0a2c74a2d660b83939ac1f62ebfa4c2ac9fe0d2e27c3bcfeee24c4f060c14c6778bccee6af2b20b782d362a415590b782a4c8aaae82162224b782d142ddbae59486befadd9c8a3a8ad54548e8b18ab246aa825cd627ba96dd2822ff4b8e8b18aaae4f49)))
(br 114
(k 7 9 0xb509ca860ac11425ab145a83ca5e0a17c8ba5ca0b758a2f657e2edd60adc49825d63a396819ac44e582933064a6f6273658bab60a2dc5242fa9f3b348458cd42b16eb3c57e921af57ed35d0a53b92e14b0556dc65ac3)
(br 139
(br 110
(k 8 12 0x9167a4f654e42de121ab65a4a14bf986a990f4e59e931aa6786a85f2eaf09dc55021829332eaf4a847d049dd15521876511540a8467956af18693ba830cbeb08a3d86d29715e5b88150d7c8edcf06b10af2cb498ea82083a2d942ef5ba2eecb4a1361948afca4bbd94256ef559cd2c515415099723d5e283730c344d26662d315307459d89166457d7428aa9ac59e61d249d8c149867e5d5e952a673050c319eafc0836b0eca169a2b3e764e49cb3cc328ac94a93b2bc9d96257b3d522d4a90b5296822e77fb2a4ca28b51881d6cb29368c954a858f3d)
(k 8 15 0x23b5943c5ad2c24a85b295e23e76164666b26b6726d0ada2aa543050858a95e22a9f1051fd3e85081454878c78b524d33b05ac546b13f05d789747abd5a28aad27a13b4158c54a887f14da4903338a93ba2c1542c90779e99201154fd23655a57d9cd260a7716e09167c14eeaf568a5ae73d1925153a415824f49f1dd6b712965153382d24a0a964cc4293b4582a0542d521e6484babec92ba456eb4124b0f588b10db9923a9513b4a9734fabec92625464a2e77b27cb9ad62b41ac85ac74a2ca69629a678a5b04b9cce3a2a45ad664b5d2669d8af03ba4ee7338e865e9a9fdce4b510b557aa6565262be6627e922ff739dc560ac5))
(br 99
(br 158
(k 7 10 0x11952c3551dd78355656eda48ed572f831ba679263741adbaab04f9e5aa935086edc4649ac956cddc1ba832e65fe8f2d649656ad7487850d05aa3645a8958a9312e6b2b3d5b2d19e5c48343a85924b42a293c482656e9342dcc51d77a783265a97bf88c47052b132db8a85bb53)
(k 8 13 0x21e5a8cf6ea4c4fa826e8199568527426aa419eada6819ab6626e9e5932d067b75263754d6ccfc92926375b20fe4559e0fe6788d5ac929a0534ba9682c50c93331d3c8b7aa9392a487b654add96d4c4c92d649aa5948325d8a60c2acc5cb8abbfd1c9c82fdce4f536ed245cd410a14bae6c943ea60c93599e6324eba0c956c546095ad51298cb1692324aaa831d1093655a46542d53c91d36420d920858ab24d5a49b2ad0995ab152b59272a68c0d35ba17793b663a60c23b2dc7c9eba4a48e8ee129a2d6eff8f139498c9354d75f129cf8d527efe1277f60ccfc7c9e934b))
(k 7 12 0xc92c5bb7505d62c141924b562ddba89cb7431aca4fb244f8aac582d1c649ba25ac519e64b76ea4b4a0b74c7c769727058af6c95788620add67847abc29ac54159e77bb824d8264aaca599752c5ecf938829dc8c9b38282e33360c14ef7304644cd824cd8b05c1dcc18f66c1d2cef7706490c2cb1dc1aef4b4788c818a33c7a4c23b5162e0e0b7306298305c1aef4b3bc9d3f3f)))))
(br 110
(br 140
(k 8 12 0x5f1395bddc5bd9c187953c861d9f034715eb38bdb3e8e2b77f0ce458cab3e0b4716232464ac55767a49774e67ea9049ddc8d0d63648649ac5560c6cf4b818ef652410d62d9b3aac8288d22d679e91c9d88b414b157a5e8e28f493649d93f59db2ab2b611d9ea3abe4e0639ca2c47126bbd3c6c915364b1c69922c673675bb446c86ccd4f20d315365a24d67e1a264c5432556d9098c55921838946939252ab031c54d2c9b28836aa1ece25a49b3c3496542835a159329102273354686b64b66965741aaa9b2a4c94cb421d064d51a64b649a8b8e0c244d62b4b2b2486abb3cee7ac7)
(br 146
(k 8 13 0x1275f09363b140b2a4e1ec563c246488d14946b24326bed563c54282a92e6d15789cb44639414eda2c98a82e76754d42c72e6d184cf4bf8b38afc1d26be2b4c9574182932855a1a4349125b64d2502157390b4d0573579399d9d45268294ab44cd5e15e552769212e5b19f459db25a259d39514548672dda293093549332a49cad5a2af8eac457ca0dcd82276971679dd7ca0dcda23441b52e4ee2eb167bdc9c9820d258b24589821ac9fccd92af15e09131d1d17a489794b3d521925b92729112b1173047a3a2f4954b3da305)
(br 158
(k 8 13 0x4c4a8a62c7276d112a4e4a9abd732633b68df46389ca8f7d4eca8dcda2d52e672cd472a6a5758e12e5bb444ed2e1fee6c7a9977169ada853b15568844d5593738bd0433d5245d921399faa5b24ecc78d9588e53656f411b32968c142c45485ac5c33adda37349917266a2aa42dd26266b133d2e16e9333e96504a2a675109559ec259d5663545a5ce702197aaaa71522b312a623e7e24ecf51b9b455e151b98c94393916755d464f3f01637d5cd576733855d4452d5767938892d4a5a2c2d4d2a89e56ed12a243d4b98810a93989850e19e49b074b2a22ca69236eeab35b1db31d09512a9ca74276cac30c1cec935b95e54b162e2acc922a43d5329aa9c75b2b7688ab5cc94953a0ae61929d2526d192a9b2a84327062ae8e3143270643e8e692196749cec23b97c1973b3864dcd0fa9b658f09)
(k 8 13 0xa4b644e58e324d94ad9cb3d2c5fe822ca5b9566930d92204bf99235672c71895959295b3855ae7654ec60a4cd11a37f1024a97f3996768b2412b65af8b3df5a3395881a38db496c689b41233b28562cf7bc5452457e2a8115f9fa562e1851522e122af68b3c6c9779f8d99a8c32be2eb1ba86ad4457d736899315063358fe0c78aa52c10a9d3d8ed949a1c126ab6890e3456e2bc8aa4e2eb1b39352df3f1264394da8853d8ed994d9e971d))))
(br 104
(k 8 14 0x9d95f588953dcad8c9117ada86ff3da0c54314afc559287c2454e7a5ccb9abeb164819e9314fb9ced43417283595f7322a2cf3db496f51ebf3b055ac6930f84899a5cab2675f0b184a6616ec533c4f8ab4cd1267abc27cce5b82a53eb5528b74cd822459e93a8dcc2ff699e8b4d9e533b0aeb3e3a2ce33e8f5d548adb16134982c9456e6a5cece24cb3cec5a55b49588b115ad513b6a897306b211ac116239a5e6ac513b4d53e6a84e6cea3cd563158489e8c14fb142b66a9e80bacd6ce6755ab563156c95f1274f0c19dee6122cf2b69f2ddb3771358a820efe5fd829f3b84555b8d5c56f671266795d566e64f54d6c94d9dc9c1b48d5596959e76454472f697a4d1e0b19)
(k 8 13 0x5044fb25090c14fd3e4245463b3f21264887d46cea3d255243c8e8b7733262f050286e6694684b5634198b942cea39629fc55aa1ab3f22ac72eeca89e8b3aad629f0b1b3afe2828d4b6721e581a3a562a282a59069f6a8a384c4876743a7c955acd5b22247721e8749c0c69782d1c6191529620b7349e9b8d5553f3f1053bace87925a397743cb3d1d2a023483b39dd2a0c76743b642b677bb8835fecea3c153f3509fa855a2b61211b5543c40821ab6a3a1c9546a7c20d3e2855ad56cb1d8b19))))
(br 167
(br 128
(br 169
(br 99
(br 98
(k 7 11 0x14d88c3eef33052a5e9a264cf12e6ea96bf2d28359025c14c8a19a854b4d12f1d96c849696d063b6a5d7361dbb2f0a4cb55a4b421c662da4d522b5aa4bd3311543e6656d33bb90fa3db44fcda4fd6a4852d60e253e21e4ba1c3d8cc2a65a4450e630f62d85b6092d87a4c286925a5493c89696d732670f6c94d4b05)
(k 8 12 0x11d10588b4497aca5f50f4e42ddba82cbe92312dd6c9f496896b24d916a415b241622d12c8b92ec2ddba242829dc679723d549692d48497dec6c89298d9e20cff5f648b52be888afc865ac95c849e1c2652a54e2412787bdcbdbb3117bc38c92b4d590987054b759f891bb6d0ad649ab210aab76e2a6cbcba294c125edd2826eb54f225b210d5499538913341ae687db40cf56d365a6ad7d0e5acc3b5f3f1aa2a5b243c994cd836d2eaa49860ddc396d0f4990f99dec25906087bf94d9e4e4c6a4b8705b60e5d2613c888c13566276255c085698381c6e5d7799d7e0aa1))
(br 104
(k 6 9 0x2e77118a18b5bb9c1482a230f33c414cf23d1cbc98a9da5c30e5897397b74fa093b9a76b527637511cb91c37526455879d93916a9316abb889f6aa2762c622c943d8ab7)
(k 8 17 0x9ea83730bbb9ddc3256f8720a4159e33caf8d9c4a1f0e5e4414aac5a382d26ce250f872e64bdde7ea925a57d922ab2d8e89f23ad93256a262c96a8d7a3cbd85950b25af833d0ec91a1b2d7e5b31568bad7c64d94b514a27c57f82ad64c942b5922a4a3a7d830509f6489757e0ad55090f0296bebba2a042be8564a1e5d45ddcc325778996a54aa84ad365a2f295af850d954910204c593bf863c9a3ba57035f31edd9f2d4be5c214a96788118d0509298d5212531aa6ff2d2b6294fe9f4392d0c68516a9304ba1e5a8112dc4a7d6f8721e177459689925b4d4f8a6cb52a1330a69b76ecf31cb52e0d999c14469974ce0a0ff4d50cb4ef7720aae9554163a0970c687b2e1c3259f8996d1d8b21)))
(br 153
(br 99
(k 8 12 0x21ed921e6b20a888a8c15b379059d388eb7452c15b3550a6b76d2aa8b6b65af25c60b4ad7aaaab1aa0674dbbdce0b3f0dd27a5ac15aa0795cb253d16f05968aca0a22ac935559414d77913d648b74f5bb3188d74a694d9eab2152d13149f3541569a366b2c3828a6cf4376a257652187976269b05105c4d674e43d2d564c59ab05a39053741674f8b105c592d4176e9735ebcaf6ab16e312ab50989d3dce5f4906aa8592134ad0c129aafedd27730a1a696d5365ea3d245287da6a3ad98283bc14948972ae3a0a5a8a860ac12be5a861a3b5f56894ab50550b24afa5225e9a2d257ceea582b165b21)
(k 8 14 0x3160ac312f968c582d1cbb81833b82dccb980c5199eee6b782ddd3f3f105a4862c145d8c5318ef2d2624b5720ef05173c7cb58a9510520b3bb9a7c4b896e3ebe15fc7cb52b975b8d905353eb72aee627c4755918647d358a776cc142794d4a8a6dcd3e315a34b84bb04a6836a5f4ddb96e53434b4d4aa0d3ec53bcb6ee2be2aa60c15577b043b05569fa3c8455806da6d7f1f2d61b941067bb9882c461e36e332768898d2e126239115655531dec8793b23a7e8e7b816c8382dcd0f0305265b25e0a0c705879ac09b855b60a12f28a76dd43c454a55a92f053e8235824bc14d77912eaf88aae6b525c5a8e4306e78b3560a4161ec52bed388ea0b7123b3f6c89fe9c43f164fca8cf6e65c6f7b79dd556ed1))
(br 97
(k 8 12 0x3bb1462d1c27b55095bdcc6222653d4145d856b3d8233dbb4b968566f695143050bb56d429f0bdcc5baac8d3d7e96126a182944464dd349b25ec97b76621aa3565e5d1ba6a9e46e84b6967767c1543a3a4b1ca4a2215f98ae425da3318eec596b946a8a3ad4e54c45aa3e5a63c9f093c591e3266223d311df474918251d1e496632d568bb9dc5b85bc14ef49262d90bb3dc7b8cf51cf74be8cc60fe67b6ed1ddc2a6ee6d3b9474c41534da3a953f2d6295b24cbdd7c6793f4b1aa62a5c0c149e1d3eb705493e9a4589698703e4d3e1aa8b11243d4a9f3386aa2d2f4715a5a89333e0a0798cd353d6ab1d4321)
(br 185
(br 73
(k 8 13 0x1210c1315533f0a6b1642314832d5a267ddc0a15d93c77c7af6f713b58a7a0678782841b541833f27e8127d1a6acd5edceec59084f5edca06de76dd27823583053596c4170a304d64bcfb7905b828c15583a90a0f667a451b051126093f92ad4b236ebba773f09fb74b64f1dcfb55282485452425367f258c8c596c8382b15a2b720a2d45364297a9582305aa20b2f1ac20b4d97de420a599285bdc65f556885bcbc97a84aea969e98997cc5ba43ca6a832d1832f2635d0b2969c3854d971f0592cfc968d5534e3c16d229a82a94d53bc858ac7)
(k 8 11 0xcc4158ab59ac3156b90d6ccf13b5dda29718a2d86b27ebb18a304d60cd769f90882cec277b7679775505d9ae76c568adc2471aa293b18a63d1bdc4ca9a4b58e0d120b2121adc9796e69d0ec7ad846642b706acf56ec75d85b8c518ab71b2c721d6cf612e37462a5f1ef7192314c996864b1c3158e689cab7428f72dc62b1e22bb31820aa136413e62dd6392f18f3121d6c484c2364a19e86ea846ecc7567f3dd5683))
(k 8 12 0x20b2916f3b0d59893115998b16cac705d9824f16b5dc7af6e50c1bc8c14786aad662113054f53b6887736431ebec114daf8b541b554243c870dbd7f1e33cc661d0f4fadc6debe878dbd7d4b13f0fbb9dc989316c894a0b5d0c12961f4d20b1db2b1d8b2129618262aa50e18a9f1059096d9db444f8b5242d968a0c2775568aad6e1ba285779e99c374c5c7a1c5956a2ef115bb5e5049499c23ab2cf5ba6aa1f0e831ba262dd43aacc78464c5438cf8fc3b4e165d599c77bbd2d8f3f)))))
(br 110
(br 140
(k 6 8 0x2df1aa3b4487b1c24c7719e97064b3e62b76881b33155d6c55a1e9363dcc889b294859e9296aacb53e88aca45a9e4444f29fa5662c3)
(br 146
(k 7 12 0x4b90ecf0c3a8f534cd9f49093508b7b3812eb79992715588932dca4aaa50b3e0ad10296139354d26046a4d5384a8424e12c59e8a4b444ed823e855e4cc350ca4153293e8a8922c9302c1425429d054dc73a21293aa9391270950b3c6085494353142475529384b160ac7024e3b3113157f1ebdd06e647455ac666e5)
(br 152
(k 8 13 0x33cb28876c92f59d53a4c741fc93b9839ac4ee4cc58aa699b3d2e3646de7acf1b22c4d99e83650697c56b667d4c679114756223a0d92c6df7d88e5e7b3313354e2a4e6223046cad63a935bb441b2abad8b2a773d165b3c3c4f6aa2961f73498d94bc49cf6a65c59733c43eba6aa5a9eccc3c96732ec4cf529aa8576be9ecce72314b730e1e93888c6b0ccf068952d92cb3fc992f5949ccf6a6931519ecce3a56c55a4c97a3ab98cbcf567a9a1c20ea65553f618b719e65e22ab4f666554525a31d49a562ac70b1b993317267859d26ab60dce3ae5)
(k 8 11 0x4a539424a8c744cd9228ec3d4d3367d242e767339334b8770a199a5d9e3646c99e998b9a4c3663b33223971ad54419054466649a856ed11a2e511161854d2623e5cb3aba27693b993b4766623b3323d46aa0fe830b7a9a4c24f2e4b539b6971526a3112661a311b6849dcea31526621eb9a4c4e526a9c486cc3cadb68b8ccea305508a5c453f57444526212526229387dcca4a2333282285418489921e52a4cd588d4d8ac7))))
(br 104
(br 140
(k 8 11 0x157671dc2ae4a12f8aaad060838a8fe33aae8e5db1c4193b162d95689fc444fccf8292f8adb6aab7058aacd65d8b5d6ccf2e2b7d9cee36ecf4b86c98b5b0addad3b629ac0bf3d629aabb0ad3b9059fb3d6e06cadc7b62d6c8a88ab1d567f13f5b8c6bb418454b69f22a41aec18a3320d3e20c3da2a33b39dc829b2504d55d905b893f13ba8db4506a325aaadc8a92520b7148860c1482b644156b154f8355066722a4f5db1d2773)
(k 8 13 0x11d449b355888c7bfab6b521e3dc4b9ee95bf9152ee7bc46b63250fa48e52bf1522aab0ee2f89ec56b6b549888a654d13d2ae238954405db2693674aa427bd7d077309e897c553daac456a2c4535062dc5d98e77090fe4565e9ec45935304aa7b116489e857cf24aad6ea2be951b55ad66bb1d87ccc72a0a04fca60ac716af79d8c9424a3a7b0513d59e2b3ba98e52b228f5d28f219d821ec563aa4bfa8f21a4c16664f431849a8682e516e418739d95f87c240adbfd058a23b41a889333c54cee9d9515097f2a31d49b167a15fa895590adc62cacd5526127215258ac799c16e725))
(k 8 13 0x2bf3b90d4d930916a6091d2ba848b4e4499d459349548a108349943332a616d0f2bb3394b0421ea927e87dcd2627ea1306a70963859d27730fe6795543d27650adbf95387a7f5b10e638ac959bbcb6a7470c7549424ecd2adaa10c996a7e3bf5d2e31c648c93dddee65dd4712ab72b25094754b1ebf3390c1431eb1968c3a0b940b39a50ebb6a915087908f6d56c814719f6596a7a51d5f20e9b216ab658602dd06d56ca0b2120a2ec90a0daac71264bace13b6ca0a9f9f8b70934387721d3e20c49906815bb64bb893b3827f25aaa4d5b5bc1642222630835b85bd560a55427f1110e8141aedaa9363dcc3668e4b86cd1f460ee2ed6e9f9f95512dafa0a1dcb72f633d1e9ad990b0d8b19))))
(br 128
(br 97
(br 164
(k 8 12 0x3948ab24828e5be96e7d23c930e5829dc4e8b4962c98b8534ad90984a915263a7425e9e83fa6a958ed9828244c120a9d63a425d09f13b556393d41642796aa848a8284ba13a5d4a93f1722ea964a320eec3aa44fadc25e671782b1416e771a52a82860add8949cc4a4fa72e927347450ed8db289ea97274489cc147707782e5ca585eefba797cc4364aa93982d454a4bd6e7d093e8d8914b2f2e9553c894a664722a5d07f3982a858edd)
(k 8 15 0x1173543b96e515058bb143e89ecc62edd1ba107392663758d9cd7d878286ab24b88dadd13d6e9e4b115209fbbd167a2a4a2dec2fecbd562a5568a5d27e67058b8ad0751755222e6d4fb144f5053cb5642174792bec3c142534b3c8dd5892782c5c57e0a648930c7cb8a6ce4ef5f6a905234a2ab482a334d62c86caa12ee9393d16e3bc172e1aa6e8dd2ecf4aa9926ea5505d783bddd7f2637b13d6ee621519ed050517f829455bc82a7b7fa0eee67af4b8c937556145c1c9e9672c4420c99a735f8290525eb7105afa95ba464a6a7aa1063dde9a0c7a6dde660ef7797c1426705b68408f2b7a6b1642d9))
(br 153
(br 139
(k 8 13 0x1aa8ab246394d159a6c858a53454d15820c218f97a9d344f9533d64c145160a5b67add1aa322b14f5ba57c6ad045b67addc7abc27cab649aa1316495617cb858b74ee13ec910e8320a6089f6a89f648cc13f056292127daa7b090c158227b0545592ab509410a182b046e9792daacd560ad110527ceec549dcc4560a20baf20b7343d3e13d4150add13d6e9cc4c6e650557a70d182a2482905d3b172e11568c14d522a1749f82b171227ad513d6493d6898b05a8d24baa7a4545f62b5918af71a2545ab3da085359258dd61e292a694958dd4b6cf5ba0f6b7152c928a5ee9ac111564982dd06052b1562cd65d56916a27d53453e95f47b44ba89f2b3415262a2943d96ab70bb9eee69fa8b160b11)
(k 8 14 0x7725eafd54a08eec51aa978d54bc2f92f5055650527739fa8420b411ba899fb645595920b41df815649e560b411576bbf86898b053542bb7b82d071e2ac545398794d2a33d23e3c416a3af97d244158a10620b4155cfcb982b60a6edc6be776895d06e89791e0aab57e7ed9082d055620b41bf87724c3760aab97d258fa712109fd7cee1defeb14bcf6345560ee9fc1482a54b993f6c83f2be8793c16b05afa1e43eaa773e82fa0c4f10fd29dd8ad15b83fb541b305afd4c18b41828a0c3c41682abbf905486be4f2a6314b5a08abbf8366a7050d56489ce060b21afa1d8f970bde74c520a5f5b95f20b0f1ba82de4c522a31441dce0a41482c461e9f019ac5baaf3b83169a1dc3bd46e627c629515356e776cc1642575211515360a57ea6a11ba82882d7c9ea0b0fa983ec1642d963ddc55911bbabef7))
(br 73
(br 169
(k 7 13 0x4f58ed52b2c5115496b29e80f243dcd8ed50ee4f962c50454ba5664ab105b964ead5b98772de22d1aaad44e64262c3c3155221e8e3149f0eed1939451433f088c9cfa47b44b2ae65964a332accfe4ec58b8831f4275826aa8420cbabf8eec563c144f4d15b96541487a0aa113235507314bd8edd)
(br 185
(k 8 12 0x18317182305496a89fcbdbac713f45c82822542876ab1d06090cc583171aa6eb1c5f9716e2def609eb465f2710227a4f59782cbd4168ade7e4c42deaa35b4427f055bb162e5f0acb453e439414f62e56527121529ab310dd8bab33d0a5b76634163dfc5c54d9087527f059383ead4c10a919b162e26260c5d9e062a7eef2118220d0f62c5c16a82b046631506d15b852d94374623756b5f1421ecdd5ba0c5a93d4be0a18b2f18b2152c3d8e77)
(k 8 13 0x4c45060aa5b1427cc7a390513e63d541de5e939f48fb8b4431d8a41457d42d516e51443cef4d63a8ec5b2865e0b2f4f5b32106098b655480486cac547b3d5287a38c527c2f91e3bb464e18ad1105315a25f35e486be775b84fb641ba82d954143e5cb286ed96be1bab7419dd8f3f094b1452cf4242d5316ca03ee5d6f3f45e23555a868c5407916d82c75089ecfc2deab4968b549088ac9e924a449eb38d5767ec58c8638c76a8c7484a299d9fc5d82a114994890d2e5e17c3bd7c338be45cef4b09f3b8b72fa0e7ec511a4f4567133f938ab978b71dc5ba4f3f45e2218e46cbc2256f29a4b460a14d5bb44414d21ac30692a16ab1c8b85ba345bac5a2149c48b7b29a58f29077688296967763cbdbb83)))
(br 169
(br 65
(k 7 11 0x64b6418b738b88bad4b7aee93b14ee9f0d51ba47aa832ed956b24dd9882550a6eb5463a1d8ab716a3752f17d920a0a1eb9262c5bba4e774f9fc5096a49d876bd925cca8b1c5bc50ddd275a9dd3e324255931503d913555a850a2424247cb9d592d5063cc67a97b756e2f0ce1f9155b9271ab172381fa82b516e242c543b2445cde3150f05cb8c516e851a31116e64a84bebb)
(k 8 13 0x1170215022b549286bf87438ad18b492852e6890f24e2b50b4924245a862ecf10ebd84848717b9849c8621e1e5b47a7c36a922bec9908afb3aa15546cb160a4c498931a4a142d864cc6e687b645cd3e1ba0ad3072e174ba1ecf43a86fe31421ee621d2e294c987a84bec730e36464931a49b2c516e21e772dd3ea1909270a2c164ed92be5155f93c45a2143054f525162af9ba4954715fced160b270dd608dd4444fa85924f06d57d42889311bb27a48ce2e73))
(br 65
(k 8 12 0x8b86aad41b52ac53ba7c6c9aa10a45e22c516a2d487629dd3e0d5988d562a149893d4c642d95b90c0bf279f8238beb763aec5a89f6c88909f8b98f1507f8b98edd64827e2e326424acc463cbdaa2f2226c91722e9f1b2c7628d15546ecc45a85c905549b53ec53b85aa2e27d175bb545bb245e7b06c97da217c4709f8b9fc2634127e2e2f6481597c20aa16491c1bb316c90c415426c833cbdba2f63aac365a21727704fb557247aa86cb1c6391cfa14963a2e20a5f1176e9dc355a2339fadc429b210f19153053ba7d8a4e5ee45c6288731d17aab2437c14638a513d9f98ec9b2864c5d1a45cc76a91c4f51924f059f843862b456f3f1997d7625f153545258edd1aa445a2368a2b240d2ab2de92c76e9f45582f9ba7516e896a822a6ecbd8e5d22e3751563c14639132164a845f83)
(k 7 11 0x20aa6c85830bbade436b14168dec65d2768cfc3defe17728d34bbc147b8344b728c64bb93f93c14678308cc9c90d34a224f1943d336b3ba7c50860e92b141464aea2860b2520b219f8d10af93d5427d6a64a867a5acab192a10779f94919e95ba8679de7a7bb766317))))))
(br 110
(br 140
(k 7 11 0x135bc89fac42ee77c7a7f3d98b442ad8e3b8a907f25956c71498a9b27d317068313f54858d9c772dda21e48912987d958e2ce88cfca9035ac6ce3b96ed10a896e6b9cb1f061a2b71560ee7987b1ee6933123667e27212aab64b64a49b27d0c96ccc58ec3)
(br 146
(k 7 12 0xc71672e2a168868d25933d1860c32eb2464a84609229340891186ad3b856a4c498c957dcca388bd4d3364849aad5b4968ac43555349849846a4c529935330d42c7252a9b467b092822c692e525284831e7f0922e1294258aa963d952616163c244fe13730a3a7329187091876763a2e425a38150830d421429d64b1c998c584992a915284b469305)
(br 152
(k 8 14 0x55a56aac70ab6398a2e93d2aac713d8b975264f51739dcc6ca5e18ea5152c99ed4c3c8d94a93d8bb0c1dc59eaab76884ca5355638c70b764a5449ac461f72c0cf52fa98524408ef918bac431c64c5f033d9985245942ad5a28593492ee45625c67b1712f4ab1d8612e93b443267b17192c7095638c70c98b98e2fcb91eabb9c54aa867ace7719e2d5332c46acf52fcba5c55aa7270d92c4e620c364ef0f5a95f0ef339cadda222ac943c2dd9e62841d55865266652461d556375115a9d9c949925756a3262a84cf62f11)
(k 8 13 0x1414e44d4c9a0dcc5044d55ab117150b55a25059349056ac5a2133413258ed9063a4d5204ece58e2728354a8459c176a2a16395120d534964839d4419239912a1a8dcca3b164798b6054550d25a216ed1156b2a7213254549a691c244a550ce70a0a15bce526c7028672c74996714264b1d06a96cc1416552587278b8b995357b25a20c29524b508a155a0c616aa156594d94199e4152936e154950b0c022d960b395089caacd6aaa4d8f0928e628d9aa85aaaa266cf879dc31666958b8932844e4d650e5c4e50f4793950db4aacd5a311))))
(br 140
(br 104
(k 8 13 0x21ecf10560833c1921b5a7c9704fb06486d7773badc4fa7e5fd5627d3fb5c9c2ad8e24f3f31cbe1056cadc8a9fc18b774f9ecee176a10c9554bb5bb1431d563642faed6e6d0b76aae60a29f20ad5a489f6cc545ba5f068305bb5418f051577b2e8b739a87023145b8ee73056d9d563b9670ad2fcfd6eb56c8296bb2fa4e2ae8f3f25e0eeb54182d5573fa3d9e2235451ef6354e63053f0514d9e83bac467b561212f48adc41b1c558ee5b9cc37a529f82d246095527d8a4a456ac62a1dc5b8eeb50fa60a7e0ad902d5565f145d3939b3ade7e4e4ef11c180f67562a7c4f8b8cbd5f9f9053bc9c5697616b2f2aa41683879f85adc420ad94fd54eeb72aa19c16a7b3060a9fbfb1ee693)
(k 8 14 0xb393e2562ad9155235b21b321b5890aec0db216cd54a1c1b541dc67455b22846c9533f1766785552a8d6ccd41163cd544a82bf7b23d1c9b4d19f3d6cc85aac32421b22ee93890ddf6633829dd3e4fca6905bbc8431eaa2dcee20a9fbf9ec70caaa4ea3987b391caa9dd3e0779095563adc4169220444c85b29f2192112f2e6d52fcfc5bb1d77834186728e2ec4fccf474acd42f6b3d960a6cc840b7b3c16ca07741addb2c7165c6a2a88851e969f0a9b39dc9093e48420ece9faaadc20c9fa48b3d557fb2b1e0a176c715563adc1dd069f6ce0c3bafe176c710f63adc484ea9f6c812b3f2faec908939dd3e63d5405dcd43e9f63dfe0b734986cd544bd1ca39b220c44d2e7e9f12e59e7e59d272cf35bf90912ad9a3aa427c77b389fa384fd558d829054f43b89f5b84491e8f4d6cc8586c5))
(br 104
(k 8 14 0xaf5cd92163536ac24171c9a4e965d93d2535d5a6aa2eaa6b1ab5059e9ac9167b5c3d2a0b75a9f56345135506fe28ac92eab5aa899c5e1f3d6289e87545d62b50bb4e8b12768a5c6ba2dc8be267ac96a89d2d5cb110beabb2f3133d889733dc366e2155b7c462e54c8bb14b4cd54245cb8cd5573da091757c5acab8bcf49781fed7179ea0c569719788bd567b531624467b3364c5415a4ed25922a6316e7419e89387350dcc526a70f849417284267e4f89f6393f4f706932b3331092ec27a9f8b89f63dfd8a2244ce435924e9fc26aa6353d2128d15990857c6d49cfe1355192848236b321426aa8789aa82ad0a9976a33dbfb15437309f57d8a27c5dd9c7745cb7498cf2ec20cf642427d8f7f49b16e62d3212a33533f3da988793ec799d260b25)
(k 7 12 0x13ec905793db2c859309394948af9073f848b6cfcc9d064222e3313e5b112ac96254c8463c26e627e54c245567e99c844fe5209354cfe1218e1e58d61d053390e0427ea20cfa9b1e1215b7f15936d54564dabfb1b4116dc6cfd3390dcd4230ea8aa44f552c9126509814ce9aaec84a389f5466a31d472a70f9ec269305)))))))
(br 97
(br 161
(br 110
(br 99
(br 81
(k 7 10 0x6cccc2d817ebe1e6b075224852fed931a5c4090a11dbfd2db2336d92d86ca348caf619b2da1f7f59eca813593c4a51da59291d4948c98ca3b4b358d914b44c041d52f150d9a5c766607998a024d192850b7c0515a399e2e2751fa861e5f)
(br 74
(k 7 11 0x1194244593906bbac3cb73c94b012122669d648569e4a5808ab28e3a8c135899294ff012dcb48ca148489d0419e532b50f2a5808990b64049eb760a4c33c64c9e1a17c9eb262a02f9ad933f8c89c8fc45a6493c254ad9)
(br 151
(k 7 12 0x13f84a331514ab98b999d423041fd4b09a4a5b0114b568aaa525b5b91d2f699c55566b03fa3349808f235894915b0c34949092860349129406de4044e2a235a676b119a5e0f5f2d15b0aad6e666b558586ab0d46696d9e391c21b8b063b9dee2a26b152d294c36674f11d25a8e92d8caae522d70d46435a321ae3aab14ab5c3db367)
(k 8 11 0x266932a65cb650921e8e85aa4c94a6aa18bc0421eb549c643653fb3867c9d0f142284bf17808d910159e4e7f087c056a9306ccd572cf8c96715a87850ab62f012524a5b21aac1b0917142b9dbc66e52b9ddcbe4746167f29b3c346084b67e856499e25aad8089fd9c8e91a4e992b70858e8814893eb96cc64d74b050543093262a45c50a5b712328acd602133bf95b4e5431704054ad9b8c744048baec24126b5a58990934cad48eae48aae8b8cfe6b193c8afad6b906d08d36aad425c96c0714048b5d4761e8b1b22bac9156d98a90f4d51780ccc8b8853663a3542159221572451b3358cd2cd73d))))
(br 134
(br 74
(k 6 10 0x2944593ab718a6082dd8b09306928510916e52c04c9348c1b2484992c526a24f09305925c46152c04b72d16a4250126680b056e931562d48e27e31aac3a94731a8d2ed9)
(br 81
(k 6 8 0x25a066e7f09bc04c9509bc368c6284de60d6b66e6e4043671f33a5a3c51e12404b9968849d5422a72d23ca8a123267f972f628e63b99332dcdd02970be1b41b22f4098e662149bb644f17cd6b7)
(br 130
(k 7 11 0x9cc9e7e49c714e894a4ea15bb6480929b289cc9c4a4ce4e64ea12728eaddb2c101295ba4f3350b650a13f9393333b6522151449270105ba4e5224ea180d940893686b33a366e0da6b06b11e9619e66ab9383592936a340fa156ed960a7c4a5421929d2de922521328d35addb28b)
(k 8 12 0x8b27c4fe16533749c2447f9389d8b880a2e4f0fe4b19cda1fc60c04468155824793b653eab1290b3a7e6ed92380ea6d4eca44fb14ceb909f6c82066ad9278933389499c814284a5428d13d3a2ce4a46493f839bb6516b70c60b3b063a679f909404ba0d93f841aae8e4728eb399c6ca1eb72787f156971334badc18c8e5b9ac0bfab5582ac8e7f938d940449c3d6e4f4090921233a44293019986749b044b48e156695ad55294ce7f25a0feab6c83573355d3d6733852db24793842cccc5296935b93c4c8d95c826e7533b64364ceab488115ade7e6e51c87adf565b4cc5de6f4b609ad3f2f))))
(br 139
(k 8 13 0x2034b13a8086b2ea5f0ba6246bd596c2cb758796f338aac43f862c6460a1f01a59092460a9f202998cf4cd2e162912da54849722026b5b828f394e94748c649a8b2d164e19f059cc0449c4a4ce6d55f3655c47c3f171558a2c27435c54cf4589f21f7b52d0211598b2498c242d58b194a84eb043167b09b288b56c0c935add1699a548aa670521256d298cd2e9285122246022e65bc15822442c54b27add02304304b64f14a7f2e6a5a1e2d417b04b6b74aa4c498608bc15b3cc04ea1333cb0512472d9332966b0994f54b809e4404dab9a93053381547903593ef69d58c5412f01a5c25022749e9472b498c3c524d6c958c5411a939ac6794535eee961ac3ca967a0d21553b390f249eab1558c04456ae4068a5145e2b3012721459f99c8f8aac4d622b0167c1516a1)
(k 8 13 0x66c690798aa32d925a19e3fc3d156ccdc588c12728c8d3019690127f1527e4ff13196ca5c8a899c065a13ab11324ec0427b0526b7031c565ecd8d913d4bdb3018792d0ea4b4ff15147878829562ad99b82ae9f2f0c9b661f6728e0993cdecadc162a52e5b3733849c3c4560333193878998add4a5cb450840666499e5b2b50ac91543d726b6ca2c4744ca0a8d6c92904a91a1f3cc1526c15b89498a23a911e5b26b0d60c523a8cb64b66b0562da4ece232a59e445455b64d61b28d998c104a48aa160a3527059b99c4199b0368f2c12d8ce93a7809f4b07904f4b8e83c9828d8c96db26b08eb64b633a4ece1ac6c8458f2d93596c4148296e6620a6d0c1828456b6c1364f25b4987c3c8235b26b3361828ddfccc05ac146a4e0a679bade7e9f))))
(br 128
(br 80
(br 139
(k 7 11 0xbaccf034586a74518d70915a414b15288922caaa053b15082947151464896b512a9374f5052451613d67ce49ba7a82c54f252ca30d28b2053ad510258899d6cba93f1515b998a91def75182899a5ccf04bd6ccfdda325519f73a588d2a4455510d279999dd46c50d5a582b64ea2a726d08b568adbed5c19d4b16d26294772341e6ea4c6a26799dce0ac1)
(br 134
(k 8 13 0x5c65a8792d49e96c518e43e624b4ab43e2ad912d43e8e24f4b43d26c112d8a95231d3a6a845985092a44588363a74d50978493ac51922f70fa689f19cc75584fa24a54cb065e5d12d4cd926a91550463ad72d13e112c963aac2fc3c3553e67d1609d4699cb4ab68a9def7379782365ac10d56082e53b2dbbb1cad846b0413556ca58277bbcdc6a8adaaac194c9e966b2660afa96b5cb66677bb891304126c1999dd6e2e697c3c9999f2d9b84f93ad92944b58b3133c98ab6aaa520ee93a989491a6db2b064f050772656a4688d18e9d648454ab51272449b2505378aa2daa12e6d20a9494b19728cdd1e4b9dd8aa3)
(k 7 12 0x96b144dc9787c1405cd025d6494d96cbe2a28ec9879150c0aab278cb5692c71056086d2127716f3aa5d8a4548489bc14cec50f2a515aa58ab2665e0798accc47887a73554a51a6b015914779b88d5ba4e0ac14f843e962665ec13558f35)))
(br 98
(k 8 13 0x454adc24e522a0f305bb83cc16b65cc416622bac98ae6cb61e5510ba5accd094b95b33e971722e45e2a131a8c5c8bc560a4563228c3c93b0552c99a4e8b83caa4be672ea8a94ab78794b22b7b22ac91518b91727e2b0522b193bd243694a3b8849dc3694a4f99e6a2a54b2dc2652ab50ce5b97393c161a45482ccc99d6c1fcee16a5f2d85891582dce6e0cf0587dec2a50f5299f4b8ba4c0b54c93f1507727e6f4b9a9ca19381064c9c77c1a8c4c8a554c14f722a266634b8279472f4154b8b24e7b9053dcb620b7718f82cc515999531dd476b52e1b2d12e126ca4f90f0b58a8234931507e24c3d2e9514a9f9a825a28a656a14593310b54a8649dd47151531df2e47828ef73331a5e1ad9)
(br 92
(k 8 12 0x728ea14b60c7472aaa26a8eb0697173fad48b88d9a867c5dab1922a544a8c54454ff098bb244bcfe4c5152044f54b989094f499e0e2a95ae8952942e86b97889295476908b2553a2556b3109d978baa7b895052a60c29712a0a6547158685a9dc9aa943fa649aa1b4b08ed2e6a297354a61b2f6090d72cb48e9192671d046d34ab9798e08dbd98c466f6249827925a9c982a54ac566a2d51d0c10c18ad352a29aa5b04d68d3561ad9)
(k 8 13 0x1e54b0f26e5f8add464879276ea84b54638648bdd361f2f86b04e504ec34be8a94a43c87a0aa907f979730559fcdb2782c34a5b1d827285185f456baa4b1c08b1fd3f4963b04e526cb48b88a90952c5d9211582a6f3511d08b47c1697176088bc15ca454c11393c9cb05052a2c551e62a4351560b269243493a6e8b1624360b9b2924666a2530586d2c4cca59fc609ad8e2676f26661116306967f1375dd826b86b241171582b965a770a90de46a7c49e1a21a9146824a3494c156a77608cb94a94c15ca93))))
(br 134
(br 98
(k 8 11 0x284a3cb44b52f0907f28e124b44497309428cf47496ad74754c642a2a10a8d263b3f8cc14e527e8293f3b905083548489acef095084c4a53b92ea929613a4b8ff314a87f12f4751c245945a4a9afcce630596b24358fe4784683fb25526b0a11135154c14ce4c45a8bf1d14626ea309a4dd4731288a90753fa8cbec93b94b43c429ac509230504dd925148a8d6e1fcb8971a8ccc5bcea5a881235729513f3a89b9d4ee26e773f8a99d463a3a8d2ed9)
(k 8 15 0xa31463fcb49292aa48204824197d0550a744244592d3fb262a67b546784a6cb0560b9422d425041169d35a862a0d3295252d03a9c652b57282f737979ac6483ba84ea324fea325a5abdc31a99cb52acf6a836a53331567f0b7115aa55893c650f232465332ac96cdeaa87cbc6393953487e04da448a6836956529f2533915612d0b1d43d834b469ac3545f3a92e05f3a9dd6aa309f608968978ca048d9a88d122976aa55b2b9))
(k 8 14 0x2751522ad511d27e7e354235829f04d1068d8aa566a182c19ac46c558ed909ec5d9225496892a9149157b4a3b3f54ca447489488a11421a9b2cce5b3113305d2dcfcee1fd334bd25525262ec9829177285289ba467e9f26e4d662049d463a0d23b93a6b1373ba4ee30505f35b267ea93961217ccf2dc1fd476ca5c82a5a2d4c9041526b748944899fa7c678772e52e19ccf0cf318ee97a48c90bd9dd262f677ab95b23b51a4c14324d60f4670ef1d49b667ea913d989424fd316a8a8a2454b3c56eba24c4192f572af49a8cfc9e8ad4f66255eb70982c5e32c5))))
(br 155
(br 110
(br 134
(k 8 12 0x4bb241a622202a8c4532b51821494fd26c14c8a9a229d64adca893f5b9293372d23a64cfcee2daa8e2cb896b5552b9b2d6327373f149366ba46deeeaa3094d4410b2950b04ee24488cb42dd029d8b891088c064ec14f9512744a6a2770c64047f67cb8e6cef535194d5445bb042022f8898cb88296a25127355d4d4c5ee024e52d88c5c649b2446a222377968992dd829f4ad2c888d99f8d91511fc453a203116091113a4767e5bb646c90111c175129fa2e675090f27e675bb04da2029123a253514fd46d90994988d2148ecfdb201fbd9ac4881f33a4ca886d9ca52d950b04ee111252a16ca14366a2911b2a88d9b9846a22675b44e5b219d13275083690ad905146a4c49cce895bb053f05)
(k 8 15 0x25b7125b594f45b56bac96b4467b1d182324c15b96b9ec544882aa50a156f15475b217b8aa3ad90da56951222d3decce088e5d7b60cf25b306675ba4d830518a446da2db2d244d62228adb42860288decf245424479a490136dd53f0a11fc93bdb060a2026499d3f4b488888c56b6a59acad8c907fb6c4488d6e7a2db11111bdc0696792224b460ce511c1879475011ac96a9355ba91d4048a9833911e35aaa8e97b80dd511339990695145a1accb752db8b2237bbfac48897b9c813f15b6d248091507f3cce5626dba8a4b25119f8b2b375f0447326d9884e4775524d437b60c14ee4455b25a444f34b292c5894cb501456c265d7b1493262a809aeea1231588ac5024b4afa7217b98a4e0a2737b8ab0496b2460ab21825d58b97a4c0443d3a5d662304b645487cb58a273754b6da5d4baa831518339bdc452b17))
(br 128
(br 139
(k 8 12 0x4ba949d0b6d5151a6851c36eac50c2d3457e730d82b042a23c8795a9dd8a544a0a2a20b5186a7b752ea20aa5ab6c5356a24544694b33c15834d50dcc27712a898213ea16a999296576e6173cdb1715c48aa931aee6d8bcbdd414b9bbba635162d245493a14d28b5bbd8cbd343bc36a305608608d69f6a9150436ef3da8b5572454829152b70d534aa0c94ad6d3b7510d296ee4341529dbe98186c16b6274a9a6d458b11)
(br 79
(k 8 14 0xc52230504451a6ab064e536a22a4d51926a9ae7a14d25b11a8d2c36a2a132b532583754a8368d9a8a5a2eb5304a70288c9d1e44dc582a11514b6624b54ac582c346c9bb1e4c0aae829b4649050f2c9a9a3b150c93f96a324d9192412925d338b9a937b3ca96ea20b0d22455ea6a5a888e8a9d459331192254829fd8aa5968d94b4325053b882aae6920a773f9290cf0549ab4a9ab29495925b5382a85832129296a22e5)
(br 169
(k 7 11 0x22a8e856a3a79baaa22e2c59692d0c52d65ac925b1d0c15692d62c15523052d0d56c8afcc65ab92ea576a253d3196b152b210d94a83bb246a91562d2462c444852e2562ad9ba814b2788b1420aa14492ed9a880ef39131c4c440da3bce7022550c142eb115ca5582185a8dc4545824c58b05031adca9c59715aceeafb265b0d)
(k 8 12 0x96983711835990d5c41682396b215756642729e4ab985a8a96e37304b64b0586850dccd92e2306c32d2e28e8c2dc65b5790d7c0afcb4c1abad5399082aaa6a860ac18691172dac18b118290547423b753caa2811b29511d6c98c57551b99056ca528e9de4248406736a860ac11b2524ba0aa975187b1832112e608ce6d828974add46098a2a2c58889d5444a94690ae5b2632924458a6c8525932114d4c58b0533848542c5a882d52b112b446a4212e610249b43e9306707d1a6b82a858277869cb7b))))
(br 134
(k 8 13 0x95284c112633d4264b5460b940751ecfccea4a5a5a9114fc4b5519ec5c1a6924865a508632faa8c5ccf8888c0cf8328cf79f8a14fa2f731214456a08390b3d2e33d425b6a867b543b8753553e3553f9e85d8ab1154fca5828d909ac6a92e25c474ea775aa8c888976aa55b2b912a4b6961535117251d532d88854cfc4c5532d6495327c55143510b8e2ea72d23aad864a5d2b3f90888ad5ca56d0f47449856cb71a8e93f3138d2537150c841314ff1b652cb715084e8289a5533196b24368992b63faa71a4852d2a6ade359227c484add449f94a4498a4296b26e3118295313e5c505a9cb490a3b3f27e13e8914729a8d345baa62e3319694720b7125ea2414c928b1d9fc448aa7e147150969764895a389587833eec98b2e630ce15467489dc4ba2b532622562a9fb8dd5b2c5)
(k 7 12 0x9e93d27b3f1532d90c445a95148844a459225a33765c4d3cc495b66d92644ce8924ee6496e26e31102ba493be5d4fb8ca552322aea221e65ac911264a7c9687d4fc54ee2297372d2481ecb5aaa990c14e5))))
(br 167
(br 128
(br 99
(k 8 12 0x14ac921ec120a55d927715f9894a0fa6b20a559fd832d1058692112d82c554a05d3648933a942389e204893582ea24ce9d64824cee5d0995a833a4c1ca94ad829e42534b86a0a1f55a6b60890d2c3588920ccec922a11c5f4b983056aa8450a228792925e476a38b09d5a9434b9690f6c9212848a8b5a5c442620d29d454d695ae8a52d6421294e96b6d2eb5f86cb592b914b1de5a4551d6c831aab1518296a6b1d3e95f22a0794a9477b88d7409d82c5482aeb11bdaa349988c15252d2f64169227d6f5e66b11082dee92147752df799aaab15509112ab7509743eea2e3a7a5a8cb093eaaada146f72f14248aa2222515553a274772aca160c161add)
(br 79
(k 8 12 0x10556c243ab82896c84529ba9698305cd96cb98798286ed4490cb7368303cca4609bb059a85cd322a38f82c449aca61a25a4344143ea160cbe434b016e0ac155452e5ac59a8626ef7319282882b052996e6c0aaa59690525aa160d2e43570a1909214c85b558d9242c919b5be432db992f25f0d1b25be5b21c98376a38b12d90e6c8610d55cbc64a5a3572d55c84cf471254560a0556ead5061bb11476e620b9b0dd27dde1e25ed91051dcb6c112a3060ab520a87a461a5550526b2d20c306f6cd98320a0b6c19ae6eae4152dbbdce42b7)
(br 169
(k 7 10 0x484dd2224155286a74908a18292a54b045d860b252d908c94b52f869211830dcbadc4b64209f0f4a90502ac85b202aeae42d9add7cee1530562c1e6f6a30d9af92dc5e0d2f77025a5f2da673643cce10fbdc3496ae2631b2969d52f47)
(br 189
(k 7 11 0x152671052fbdc6c90d2a5429721a1844d61f113f8dd10dd58a94378f0f2f83da1ea93383dc84a490d88a556e4f20a4362a909478784baa497905bb96ea3c34e58898c90a1aaa90d6e8791ba3cd4450b060a1116edc4afc845a9820b7053076f0d5b824ac58292b35125648d92860b210b53646323cce37488c16a2030a860a970d66cd7c0d6a1828a4a23292ab1b4b60c36ee415ee77)
(k 8 12 0x96cd4ab9926edc44866aac896c85773dc4b642b72da64ac9ca868d93245dcaa92cb6435f0b8c461a7b925af921494868a311bb9590dd4b58b3526aa9abc145342ae9a7f0969fe4288a95ee4b46edc472c149095119b96c84829bb354a9cb732424a9cb5f5b88e89aae412e5b4ab16424d61b2d0c52dca99a94b2de1a72c44c60c186c148287920aa5b9c4425d5f5ce0b2112d9091d324ddb8890b6490adcf7af9251259aaa4e525a9c8b6cd559abc843064a88c360b9b1351055c6230d17125aa8c165f21bb935474c4a6b21abd2cef8f)))))
(br 110
(k 8 12 0x1110b8c4515107573b88889944505cd96c835b915474bbaaf11094c15822d58b259aa7c4551d6c8649594e5b315296c5c454220a0674e9277b8880ce9dbd84ed26a311c5a8494d564a5ed3f17b51c54214b552caca5451ee6a5a8ef7111829f92a4fee25ec159bdaa21d4eb26930598b1c5dcc7888d9133111926caac275822229d64adeea139cd85b64adc1debec721e65caf8554bd1ef775096b649d13a256a3a763d2d463253918e968bdd2d47291829697b55b2e274c61929d528bdd2ca394c465e4e4a51b24283bb641ddb3551b285cba5c4fc7727db22744fa4c3b887882674fb6582b71112859208d214cea11321c47750a4d820c19c84e9c623296cb1e0b0d)
(k 8 12 0x25b110b10493ba5ac99085ba453e4b42d856e6d073f19b20e7f5714223a774b41f55b255933f248a14ea5d53053945a9056084999ea16a860a75924b4b5192050dcd3f473de5ad504692127ee747094ce4ef4b5a8c74f495879474d490cbd1196b657212e60d3f47147548aa9f8a996b245ab942543daa59227e9565d2e19c96d4c9fa392d25e41b244fc3d6ed914236551b89251ed3f1523d94b2d649495449d088a55933f21e0969d56a770631992d4a89fb549d92aa593774b97112948c445a93ac913f3b93ed95bc158b0d)))
(br 128
(br 80
(br 96
(k 8 15 0x18f1518e53592555bb0d07d2259321093d2c52eef8f86886b2449d2f86b753e374d513a484fac9639ac45cd5a586b454c7135a5c5dba792a68b86059fafc9d772be3026b366ee0289acda2d4a5308bc4a4d64e4d91aebe1ac8e6793dec3095f5b86bbbe3c3752e49c5cee2755216c0454695a6b3bddc0cc5b3bd5c1acee2357603bbbdfccf272ee32f739382b4d677abc8408f359deee23c0ccbb9ac3e7793c34067975fcb7174f8359e425cc221b4b498ad359dd8f05)
(k 8 16 0x10545492882c855ac513e4858ed520a20b778a98e4f4bfc562edd117a5845d1e4869a86b14d58288a83f1764297648c74348a993176e86ec9c948b593aee7724ea91522a60a4144161b5f93d4c3745de1b4b2ff7393a7c296b54f815f308ed93151ba911bab53b953171922ab156e8bbc15216cb1cce4f51752c13d5a549aa6cc146385c67a9aad62edd3cdd42a62249d3d24a374d5b5e4f99e4f0586821aa982b145ab562e52c2a69a868c76a83eddd270fa79155b30503ec15b254b2643510416a6c588882c9d8f25e49e0b5386905374aca968103dc158aa98b9290d6c90c9358278d64797c540ced51ba6ba5835b24358972eb567b1729220d926c88b99cbf88b9f48e6b6ec158e9d))
(br 136
(k 7 10 0x16b350ee27e4e8bc3422ac98bd04868f78b8bec5c5f62e4bcd42652a7bc369645cbac359245d0d15249d77868b58b99c45c4cc356a14a7d43553510c93652a45c8b9ad529d82b143e94a1735bddd571325595782c9d3e49d7d24f4b060a7e4f052fa5256f2f8686081fd3e792556b7d05b608b127c955aade2edd)
(k 8 13 0x10d484ee2ea778bb1445d824844fc9c0cb753bc5d8b0518e263755e5590cc5a9d42656ab78bb744f8c511edd8b98e0c163c540b9aacd6e2949714a4aad3592262c10a6d453ec582c841ef355054b628c12a20bb793cb160a2423055b05455921295a9e49ab05bb173bd5c728e58288aadc5b9dd9245c8a8f2549dc8a84b951bb89fab9de4222b7f27417cd2485153bdd44c5522a53aaea1b518bc158a2dc3049d5bc34304ee2b444a74c1be89d12aacb056f176ed244d4c19789796edd8297b07923dba3160a9f2eb0d05ba65ba16edd60b1e2a156b51324354d6484faa7751522a52e5354b5182b1642d9)))
(br 134
(k 8 12 0x27ea139410660a7542c916a649ca1393b89f939574b6cae4132a5b956a154cdcfca5a422dc4aa76e2d96493f2a72745ca98aa4e8cbadca4c5e7ec91426488baa44f56a90b26238d0b55086c9dd2216aa116e4b8da912a89722448a42a1122d9a88649b2954edc60ac52226c99245c2729d509b2c723c0916cae6a24a52725293609dc3b94a45eaa95a583b897cbdc45cdb2a08c794d5425277a5ce65e11131d3ac918e13f5193894e5c57cce429dd6ed909f888c76c83bb24364b63ba7d6e19c365226d15f9c939193296c9dc4a5b245d269f50b060add)
(k 8 12 0x88b242c43bb26422d411321b9a453e5d49ad444909fcd893570ce9f84ea7e510fb2164a5c1734fd46432754c1428aabaea27c6d25466c19884d4b749b041154211a35a849360b1e4a063d045664f496489fa7c4fd42c76ccf40332de5d6e15964a545253a60c158e4f4609494145893b3db9dfc4fcc182a7b5720a292ad589571975656f4964dd62f318a8828c55c67a2637104182de5ee7713bade7e9f2f656424d83054f8b127c82aea956495d095649754fd3f159ec5e22dd))))))
(br 153
(br 155
(br 128
(br 139
(k 7 10 0x4f43091ac513e44982c917b8a9520a6a148d4fc15820c1829269f62a842d69fadf12414d5a88c49a452a345ac46498b588c8fa72d654d6bcbc34a9833b586d304a899eee5ac632d68d9fa7d8b4922a508214aca353f05609aa4148a88ac17167d20a8f14582c35a204fcc56a29592950daa3064d35498a824d3e6f60c158b11)
(br 91
(k 8 11 0x629b24fbd8649b25117e7f050d5324ad8a156d4ac5278bf210aea3b7b23b3f12753628245060c6834c99210546cfc15531a4d4cf2c586a54428565332127e24d1252c15b24844b50a4688d9088d86c158232559046b04e61023ec4449a367f051aaaca2a52823a6b469cd832162a7c9ea22364f2415295a862cfcb50f25783ec14aa10639b2488c167e518a90524c63063ab8794fd49499b257d5416b713ca4256d3f82c351225427ce65ec46cfc2361a9f3cc1582d1)
(br 51
(k 7 11 0x4144c88d9fb14305aa3159263105bd90562921415aa09962cfc6297b4fdaa6498d2b0d13f498c931aa4588792d4292d582cfd26292306f705112c931b44468b5a98790b225b5d159a8b664286a34c627e491928910a1b35146b05a25ac192a53e895183054698c2543faa460a360a9362929171aaab30520b532a610d90b0446b16d67320a6090562a4d429f)
(k 8 11 0x364c918b753c9824845f31dec1e4be0d5a8c34de1467f17c1928186863549beaf5310519886c452510562a844146679ba855e0b530d182a24a5a884861aa1079565571995955f061cc53a9c15829f0536897b10550b14d50a519aa4de3448d3246a9526f13f3060a10b0d2a54a5f318c92bc36a1a1b11255c4e20b7b9f882a146f0de0c415822eb0520b9ba882298268c14b7531aa255825283fb24a10fe35d34a2182a5316525c45292160d2d5318211aa13591155cff9b828cc3c98a0c142b16422aa79224494aadecf2c16886d1a285060b46f67911a3c85ab67065b20ab5abf5e5457b15390a0ac59f98d3e47))))
(br 134
(br 104
(k 8 12 0x444a8a24c123a4fcc4649815091124c535155b8c0a3ab7c4a4ea8dc4a0a4e444ad8bd6cf33d0cf11cf227cce33c9c93fcdca6b611a9960c8456e420f2cf28a2b69f3389f3ccc6ea3540d9b89e69a1e6ae890a945c8d50b3ea23644499f455788d54c932ca88aaa16e93cd92c648a9b2a3a2d75b59623459f8b705d398672fa7342a7c16e4530618d329f4295128290a238924288de5aa79033b649926867111449216c89f94e0c990ba358305)
(k 8 13 0x2bc4aa4217190ad5aa0633cded3d4856ed904aa348e1291452d2386333a353e444a58c133e4351111a58209b49927eb898e4209d46b522257b25aab90a24484f08f4b0b898c8e252411424f33c844688964a553e234608d6476428127a90a7d6e3048bd1c988a98885125a896c95ec96a9812eb3118d30552316934fc44c90544b66fa98889b3510e6c14f84b4fe1825296cdf118b89c364a52a6324a519aa4de1b25f2bcc61fccddcc60abc1d52a16c36a3582634f91c5c4c62424103c91b899fb05262259218c935299b54c469bb4745b4498c5aa422b6175488ea25b2142469122b60a4d3e67088cfcbe444235275b27849c44d91175097b6cdc4aba9a18ccac1368c117188e0c88a652a089267371132444b64328d924d1ac14fade0ac5))
(k 8 13 0x1210c990c4464a5213f111926254a94e0c27cc66252667548529265651ac1324a996e81098983656aaa43048a152674983048a2b26749db776182a12bc9f98cb7cba7e43051426a92a3564216e16f71a5ad51506ad151da583cc551d19e8ab248ead6ea9509d8a8b58eac6222a65f11e5ed3f170634f95366c60ded2667060d4d3e4848aabd51514c1318672dd26992d6a98abd4d3e1837b19d267f29a5684fddd5e0ccb588ccda5211a8433a4c5c545bbabeca1f4ad29b532e245e8b7fa493f2b7451522d4f3755b427cf2a2d36224b82931242c92a29894227eb227f5130690b143fcc6e62eb310c5d34ba13fc1b051b51062a6289c499227d53acc86ca2a67f14da8a4383abc144860a27cc192c82a4c54eb2a1c58476e29513ea9d6460c166245464a5460c14416db2162c464ad1)))
(br 167
(br 128
(k 8 11 0x13f4a8c13153e34449a0cb893f9aa5f7318b2d1351aa63c78a54fd2d6a2940f34b9098c29619c87269f106b9cfd928714a629152e73f6890d29a9f3044be422352a14a60dcd3ec59692125b0d19741abf151068930592314629829f2a660a7b0d27a156ea44982d187adc4554a17c36a7ca5a423ca958a2e62893ec508949a22d55a91522462a9462d4c6898a9f8788ea74b528487af6afc5441887cd85ba0ea631a2418e5a4c50d8885d50a9592c7)
(k 8 12 0x306431109f2a622c90bad7d925d61e15f8ed749f8256be5de965122acfbab249e8b14f62a13abad7c5bdc63b0f8893f090cfd1267975af8b121c2253ec7131acade1f1192b445c8b988842a22b95a898b142a58b116494b26b2d0db0f13e20d4b6485112a8951c97b069892918383b6e6e5a22b7587b140da875a99b678c7131288879e52d368cd3eb96c8494b654d0646adc20d26d52a26a92998d2c4491a31d3a1134b88b24366529ec3da30d))
(br 128
(br 100
(k 7 13 0xb509d82a84485aa16cd51a52a28b5d2434d4353ec50856281558a117629e49b75a685ab44959e8a18688ba5443b44c74ec544162e27c82a1f179d89d20b51a989d31c8696ed13986f22e63e5c4754d068904fc9c4f21c27e4e33238a9a7c1bd3e7313e438cefea505d29486a353ec1)
(br 135
(k 7 10 0xb71058ab1c639e486d44829058a88f36aa2082dd4ab155b86cc14a49b23cdd4415535122e63a754ac5087111604aab7223753c93a2742de0b5144b4408f5308e9f9396e095acc550d2762754d88c162ec1)
(br 130
(k 8 12 0x13b0da9312a58b0408d5b98e205395353ea590846adcc706d1f6ea9fa7e2a1bca9065c8f275342dc670d4292745cb746a7d82a11b221a870db17408c136493c8443c5d2a22ad924d8e20c8bdfc9f97c5253b888c117d26951262fb1d6e484b527f150a624d534789333a7e6d10e11ee611c3324e9608f272971737b053e126a931c199cca0849b065f0d06654cc73982ad44c14fdfc46a7649d17a984fc9c664752b1427d0e32e7919727cf2c15b86095544dfc5b8cebe09f608cc224f22358293a588bcfc65e7e45cb760a3427c66e7e934389f9395f0872c49f19e6e2e1f44367e4f89fbfb0466e7e5f5b9e4b665c4398e5f0437373f2fadd06d1)
(k 6 10 0x31ca5a5ec504fc866a3649f6a89f11a99628438be21d12d527e4fd5f22b7349ac5a210d97c4454c9f5b8c74e855cbe5ccb7cbcbe7f15111aca7b17a088694a3310e4858e8ba4e96b5))))
(br 134
(k 8 13 0x2bc354daa5a1ed925208719ad53e14b93a2e791b20da7919a1c4f95ec96aae4cd99216e9925f293261e15f71242a0a979b6a8d91118b89f09e5f49d2c63927731279093124f214986d04cb051e9f24e8b85f4989f97d06a988e34609261e551252c16cc3c648831f8b713e8f17cb6106b722f530c18792c27e2e3256e33508c0cfc9f8474fb05b22dc93a3c19788cfd6e5f49e6e0ac52a620464aaa878c943cbb3d08333c162e24d8e0e69f0d68713f2d4b74984ca0a9f45c13f82a4d0e4156e17cd96c6cc3f2e09e8710e16a874988709fa4d0e07949a1c7705cd96c45c93aae87199274b10f0f4790510e1e52713fcd96c63a0e0ad53365694b1315550ed5106a59d56a63cc712105bcbc47373f82adcbed1)
(k 8 14 0x2a48913f1510e4fd6e24d53675354a866d268703073721a9c9d52113514fc23d4d24e6f3692146b053e242a163c14a585bad4a2b267a4f444b25aa0f2b132464c8413b415a8b993bafb55922771787cf62a27c57c838bad427eee93858dac4453b9edfe2f150d25894d4fc842a6224ecbb89f8bdf4fa17f41c5cce0fa5133cb10b516b4d28a7cf3750792e8a6c845f53d2a8f317448bbaff212fd4488973ab8d7a0c0cd1f5f8bcfc3485b2964d102954f85bd344f932852b542c1828af2775f106b9844d4ebe87c4418eb73692144aea2a6cf13ea9a26a224cb716e31c2fadf2e83098e6eae2dc9aa5e93cbdcd5f9f846a1c2f8bfa353eb760c164ad1)))))
(br 128
(br 155
(br 169
(k 8 12 0x1824158a22b0520ac1354cc88e4545ce2a2533b153e0671b247aaa62b921e0c639a7c27e0a6746882c556ac54acd42d4c516a9e89f8291e2a20a67a2b8d2ae564adc164b5d93b442bb0562e2a116296a305b08c91428b424286fa326bac1928c9284989424f02e9cd8a9f5b8498c518b151933131a545896e294ad2dce6324c68b11e988c614ac1132731625260a535090557464d4b2d62a7cce26aa541442942c92a2d52f2d10d9458bcb3da27303ea2cbfd462a41496b26626323c84456d262d87aea96485052e31513d8aa0b4920a575718ab16a2424295310c913b064b2120a2cb7f90c56f717)
(k 7 12 0x6c92b2108ed10a52dc27b28c54686490321346f66320a4158229452b2446b06427287d6884b4c19ac1460c840c14690c4eb708a8d6d98287d1456094a8d9099cf762a7c2a4c62349094ac126a11b0590b153e0b53eb44908b56886aa546a96ad1d198c6288a982c590905234b568a7d6e20a4784f5bb44adb162e9306c99227242549ca5f13ef66257b31440b54454cf478c537e0e2ea3))
(k 8 13 0x354c9d78628fd2a6bda3273dc067e0b354851a415559ec9efe9f17f8a850e1c1a3050c582e0f0e20ad1064e36be87c873e8f93820b2792e1cc3a1f7f8b85088e415a255468ebc315a3872f8324ded130e9f47c9c49f0ed78a4d46ff1739d4c26acfdcc0b705c1a3d3e41468a4a183052d64f5316a0792c5a2b5061e4f5368c151f3f438d14fc454c1bfa7d6e093c951f875fc828b29190c13167f0592a3f0f838ba4c64a2a4b61e0d59fb4413f58c55a2b549852b254624231a7eb519218d3f54a8eae4fc26a9f3462b531532358a2344fe335913f46c852a242c54f846992c522ab56896c54da2304c528c29a18d0f5327d8bb790c3d6e25aa109388ad5ef4f))
(br 104
(br 73
(k 8 13 0x2b7150b78acdc3562a16216d6e952ae5ba2f5b4de22b530e61d8e2a3878b82fcfcb731f2631d47b9813c9f90ae6b79bc141ef4f8880732fab612b79b89bc542753faa97357e9e11527ade6f115a84fb042dc9f60c84cd80433696daa8747862dcc6f2dcbf3f424060d6e43835bcde0b25088ad4b79f82796d8e27e59d8e7d04947f8d9f98e8d08d29a81848c56c8c70c1e38beb782e1c08f5aac50e6fc1813a23eda5f5acfc4fcb6b70939e4b6c7b981b49e18ebea5b54455aab503cb14b52dadc9f9152d93f66c4554790d7d4bc9843cfd0916b15b9b1e9e07945ca2aaeb9d9c9e11ac1183734fade6f19)
(k 8 13 0xf71aa7b96e4793e13c64a0a4097d8f250fa4145f5b67e5b9152128793c5f63c6451cf78889092ac73de2a22ab513f908c78a8c72de12c99281988ac84c64553ec718a4253f23a1eb78cd3c82888cc5622c59e4156e0c3ac62a679bcf724a90adc349196790511b095b89ece2628a91c27acaa0adcc618a3944951b05acb044a9ef154fcdc5453f828a8ab7059095b888b52ce9e8e6c91672d9878b96731cc3c5ce75b0bdc86fe55d212a222eda56c148e1ccc92d56f378a816d6e2dce6a7821abe6ec92b2398c533c4bdab1564c248a96e56457daac92ff17ad85373f274f44f5928bc566f1127a18a9f0bed52431702f96daa8b98e73adc164b53))
(k 8 15 0x63311e55245e6ed505f4a9ca4258e19c82dfd3e1878b89f39b548b911059cb69fcdc864e31c8899b636432739c16a613e8b8ab8b391a9fb4b067e2bb4755da92a75f09f17d7f93dce422a437a7cc784c152617388b24e52422e621d4752c859309a784fa949088ac84a364b5427e128b9472a6a3cc44f8304ce9f45d275b90c14e59b82fadc11c679f86731a549ea7e09522a60c85b33733892c844dc4e6b5ba7c112796a84705f6cadcbfa7eb6c703069b99d1a954f8c711a5b2ce29a1f19c8fc38c113fc399cdeb9a7c60cce45c24241c1a7d6f3782881044a55b20369252a6760a3419e6e5f54f9f98e796aa4c0bf3f1e5aa5b846b558e2ceb72a5179ba8e32c5)))))))
(br 155
(br 65
(br 129
(br 104
(br 85
(br 153
(k 7 12 0x22a1a54149c146483486746a4e0b252ca59573c4833afe930a9b2ae643c68a1a8f5d5cc326435f504b22dc6cc141ed5e3f893339515bc86ee4545b57f06f7794c1419d2698a2b21cd8af11c3c95eb7143a085c91c674693f1648462c4c8ce4856f77a8ca6970d)
(k 8 14 0x141a1c648c843a191c50e339b05a91e1a15f438aa2452d3116acdc548e0a5d55223368a87c34ce9d26254632b18a510e8622a4690c98ac66f16954632b197c8e066d0e2ab90989438ac64d246af4ce05cd0e33154c736098c64d217d1a3708cd35312f91e96d929a2953103786884c950d2e8a8cc60a899485aa0b192cb316c905184b917288dcc283058cd8ca0884b3e69668abc265e5043788a5d5512ce672dcd2cd163a185a6c7433396f2fdfe2e2a7f08ca5e1223fc251abd21a668af8280da8f4684c4925f11a8f54cfc796c87f2822c6ad34c662ab51b8a910d1b4fead05f2961a29431715b4d0e5e2446ce7e9197d1abd338a14c4468d30d246424cd2c705cb931a5819e478d21b3912382882a864b63d5ca430ac658cb1eff164e563d5c556e93))
(br 91
(br 165
(k 7 12 0x2524a65f0509925c963d87b0d99b6c83552e4b2624bb64fe1633dc14568889eec6c506927e8d25b6527191316c88c912a6a638b1b294ddc9636444a9ab38d912f29bb92f561ec43c8dbb911cdb64069b8ddcbaa239b258c93db16b62a72104b18a7bbbca6660a290ce41052f55088afe9cdb551908b2b663219b774be524b17f19b77949ed270d)
(k 8 12 0xb2a5e25f3144c5482b644262a7f20a668aa4167e1b4f2878c5282d90855de2b532a3230793e89748905494be93aa84b12f0d096a9c5402baf62a99288da79cf9514fc44490b64a0c5436456a60b52fa8527551216c8d50f25d73f778ace6ce19a82c8c21a57a9953b382bd4d67448690ccff150b20a9178ad21d961a98b651625c950829747942a8442a0a2cf0d668484cd52c342ea862a89155828828ce1a19b0d2aa2d6c7059485ac34a18aa4c669052559219b05444888cd82c66c620b25aab14f75b))
(k 7 10 0xd512c4f5214b9123543a922a97b890819e52a166b1445632212869e58ad521a22494b16424550d7bb24f75b20a416422d22f496c588905484f754425d0c648d5242c9b499a2f4c925b161a1ec648976a8c93d84bb546a9ee8ec504b8a6d1cf6c56aa4e334b)))
(br 98
(br 165
(br 140
(k 8 12 0x7f09715c4bb54f74715b0f7471653d828c6e5373a7ba3c159215128496972c6205260aeb621a3710d2046dd9a5e8e7b6aabc3184ba9b772d21e463a6a63bf2583c8d936d34b29aa974c45de1e5b13fb19ed2624c19a82e6f02177b1c165220a9114dbbc3c3ad8cf24b2c6649eeb6b71466694731844b35260d94bdcd7712f630579352f470da0eab9448a8aa488ae52e63034aa4ae0493aabd2e9335886a6aa6b648496e2b777a8c1416f1131a5218c56e8f814a6626d28e2bd9bad8cd1b9773190594a24544a135a52498a882c93088ae6a26b31a5c9608286ecd54a4c436624369a4c54d238318dc474bd1c66d2914268e23636681a9262be8ecd1b8a119b66836ca4d6a921a6aae48e192435bd6cf69f)
(k 8 12 0x3595c4b92c20ac9998295525f15c32a5e8e7b03557a97318245aa974982257a06b94d0d93851216acf49624288c14d52e6c93dabc3ba7a4861e3640870231897c165385129ada9b3d259732253d324f6b71b24a5723291244482d452d3dc82d1cc62232d17fa3c86a612e3346e892ef4f151bfcf5261b49724c44896ae52e63358ad29eb920a15b85949114a69a6d27a1292e9dd729729a4857a097a8ae4c66165289258a9324047a3dfe428915b29b33bb894ccefe7701b96e651bf999de2251caf0a5bbaff5190dcc545262e321ad91199d3c5fd634d65290cf4f69f))
(br 79
(k 8 14 0x222b9212548cd1d5295c9dc2a60a72820b7752d542960b7184a2484a2232450a523de47095690512e932122af0594c8d126b2225c82a48f09394849921b43317315b2eb1b3553053b8579744860acd26624a75127b10908299b51426e3bb3dcee2e4a5448426539f28e932435348e7a15a9eca49309ed8e532335857a24f70578dd63668cd0a554c14667b9dc2c6cd54888b3489066775c91c1548e19adcf70d19a9181b96ecd4988ab350f19a0a96692e8f09cf93f4249e20a972b25868f9719a82ca48f0ae4ba4c11d5a08eadcb91e67ee23346cca42ba3ec723358aca6450ca43a857a84a9948474cc444c993092423592ad501a48e6b1212184351c6e23b35520aacd0a921e7c4f5ac14f719)
(k 7 9 0x34b248895a44490994ad8682f52f2124c23ec7238cb542324b8ef21395920a1909dc4867b0d1459ea43196a9ec143053b82b9dd51121a9c3e1a17749c3e3222264c148a99209150d8c5a922c982c64668f22d44364c34f6b7)))
(br 92
(br 134
(k 8 14 0x6aa7c3653e630426461b2b9293646ca52474f828daa66c546692351b656e7f0c9a9bdc2344559b196483d8dc473ddaa50c909257bb540dd43094e6e2a478c844ca55222b2922b531635573e16cae1bc8cfecd26a4f5aa335213a82466b289124706b2386b3fa5d7a4548c89745e6c56a421dcb19fc8ca6a47bac8e52d94f83c8ad0868915a7566c544f4ba3c89f668569e4b895591b3516d95bd6c12c7b66808e7b4fa7ecd4e898a529f7b84baf42b731289196a95b4c622224909358ca5d7a4d437ebbdd6323375b9f9b45688a5aa5e529f1aa25e2215b4bc849ac657a0973f8baa6b77e592e52b76cd2c3de12119282ad3a8949a4ff156684f03c9a48d2f8dc48d154699c9493e4684fcc69613f3148f567f111253430474fd2e6258c94d0c4f9292391933e6e2b471525b93d33a2250d3f94ccdb2ab)
(k 7 13 0x265429a84f9568d2b61fd5699a0c54a08ab51855d059ac90d63f8972840f75f90abc504bda1a7eb6d503fade2a354cd19a8b25219a1b067e864766a2d239a90948e7a9fad81129fb8b546aacabd0a14c4cdd6d6e17b3125d3f35a5846c8cb2af458f569187951ca5af663352c6a188e11ea18dc4699f564a446d04047a1b372f9b3f94304766d8c28567b1810c67b1b3687aba3c5556d9))
(k 8 14 0x7d6c91e329f1b26498c4f864c54d95b9fcf7119909127b86c9922426cb2b9b04330a6a8cc8d9a473dd3e13ecd04364c544899a2f4af99a4390b656e22abd19a46646c91b250c466464764825335466464766a7cd75b0bacc42953e5b952cd16e31ab612e633587f2ef3314298e1496c9948ba94b29027e62975eb666a09f66ca4252c912ebd3353e244335264fc79ad92d6ed98cd2c48919484596329acc4a228e470d2b7449190f2a1895339a490a34be22a8292313ea0c553319129368949fd4a22a7f4cc242869f94b659a1b2283ab3fd7c131a594bd5ca466a5f153f821a13aba39051418ab3494d2e674312128e2a6c91514652f57293f929a3c6592ab))))
(br 145
(br 104
(br 93
(br 134
(k 8 12 0x2449ab6447557a9c9c6c8b755a333f153474996c91508b8ca4fabbf9410d545a4e4767f19b58c0c544d42ae7f27acb65512ecf45a6a615cb72d3538acbc5ba8a63457dfe3215eb749c6ac64151c191cd190ab7abf2d1617b2fa9866e325591c167465150a2b8beb717a6c96d2cb270bd2393e8a05ee355a4f6e66cd3d578cdae7f212a20adaa357a2a2cb5ab753939532d6132c191c15f46b7aba2e422344711a11f76b7242173cdd5ea3450dbcf6d6abc667f05)
(k 7 11 0x1aaa92f482d9420b3f45f0241782a122e24f36adaca416af550416a2b4c26a62a3059f951b284fea305abb145442f66a6ac84f78493355d452a22be8a514e52f22f51dd1c86ae8b15199c5c56e4e3deae2be662b74d0be67af6a35382cc4978ad9093f628ada5448cbcb9a6b218489508d9a856a73655ec85b218aaf424bc96b2435798a2cb1a431724ac48366d74911b570de2b8afcf56f7362cfe0b19))
(k 8 13 0x1756a509352f6420a20679f8474fe0c874366c6450db2454d9ad8d922f630b79fead264859f0914355e5224ccf8495d0b9e2e7f519980929fa1963adb6421ac623b3f23a43d5a4c4756ecf8c917213290d28eb3e630505ba2db21b26d10c4fccf63498af2dd9e494b2ddc4fee659573579b24329a58f02b9966662dcc6854b24bd0ced927ccc2ddb2cfb58b1913152748e96e58c2bc8e16b5933c767e19a474fb645b921af82a55e4719c90aa3839f8af0dd3f331219f89fc8446a3b055bb3c4ce3a2dc9486f630d93396f1d9fa4f5607e33adcb89634ce4a4ca7c4ce7a82c5eb70d))
(br 98
(br 93
(k 8 13 0x9fc144485ed4c7bcfee709212364d516eaf426420f6544d96aaa46a95e1ab2107b0537af41b29097d2a2ae54693050a229a82b54bed95495c568aba43054a8d917d7ab79f8b2c8458e7ed9175416922f5b3098bc64989154256bb88850d9c995c4894ab742411d6eaf908356424843b3d0de1bc9e17a5f31a24848bd6cab46c95c5461215f211e4a36cadea629b190b2a848c986d9b5c9c6c89ea3295d598c17c909bd7ac3a8a2a490b542f92137af6321ab3d10a3da24365922bdab194a91ca08a292b6b908a1089ac9aabd1aa9512a57159ab890af4a1232d9b597f1a46448a542363224521a791c2a3215e8a3a292a2af518c97f36b79f882d948ca7b490b724d22131368877557b662f0d)
(k 7 10 0x4872e9f9aca99331852a442ade673f35c348297355c7358e120289ad3e7326a5ce2f638c84fe7ccf8d6730b2b271a544c9334b5b66e3331058bd8e1b5b0a90cec9e0a0de5f485b2bd2c6624cf9fc5c2f61227f414c46687d5bc85b29f358b8d5c165924fe43732433d0a1b1869eeb319986457b6317b1d1b22f4d984b267e212bd2620aa84ade42d94f9ae1aa3))
(br 92
(br 134
(k 8 14 0x15ebb4a453541978af2f45ea85471508b35890a2d9e1fc3f95cb7163c196e58cff6b5193d5445192154d9422d3f8cd5c9aa7a5a5218cabd76d5115293292b89d0fe37a1315b58712f42f4a14f9fc48499a426d23916cf55b3413e459aed622d274cc4ce7b5558eb611d5ecfc37983233ab84a7c144fe5e84fd523fb54ae307095b81d4fe60ca906a7f6a95c60d0a4647f84aded68b519934cc90921c18aa9ab8ec856e069669fcce8b2329a9224288e3576b33aaa2ea5664f218ecfd170a3054ccc7f51d346e60d3312935a664d6c68eeacb193d2b6ab5b23a7d5611aa113546a548e86b0ce9546aac22c5d4688cdd6424ab0c255319a93da893f1573199f218cb5576d9)
(k 7 11 0x12f11622e732113fb5a8cbb0bba8822d7aa327ec927e4593f55b362b0905bad810a6bc5cf44567321458bd45c485aa8aa7c4549fa2ed52b8cd2f56e27e3553e5701f9ae7eb7c5a2d460a92de7ea31159fa2f6319aa14c4519351352189aeac8e9f19e06ea335cfd9b43558a14c576d9))
(k 8 11 0x548aec91b25ea7c4c5b21b30964c5c1fd923641d5b2168d984b24ae8b09d99899b367e58c2dd27bbccc6ac5eb60cd948b1b541d48ecd8ad6d16c3051c54bd848cf2149307f4589d28236b3c8ea1668795ac93121848909fc27d175b5e88ea2c49e429f6691c8e8d222c486126ae6a5f5e86d22d9a670913493f8e9171233f5e846d6c46e0d16b76caac2b6918a854c86324249fc652612121aa55e264508d52a4d58fa57a2e42b713f9e82f8fad590c644693d4863a23b6b486a62b290ae76b9fc9c256ea284a9c9c287033fac89fa449fead719ecd5b2bb))))
(br 97
(br 153
(br 128
(br 139
(k 7 12 0x1dc8922a0ee44d6e0ad93548a8a9828891515d6b73d286226b6176c9ab77044c14c912a44b56a211ab9a26874b15ea48af525aaad0eeb9a224f40bddd610d5a8d2db2b915a1512cdcc868f6772b6b6614ba90da8dcc092954b8a8dcd4a105c2a5c96174a8a54f6772b696c5)
(k 8 14 0x15f90cb45497225a339dd8a4445d6425dcbbac3216c951396225bad862c8490d441ed4a2af0598c9e9625a4495a208ad3c92d1e5520c6792632d4ac845de5a4f6a2364c549c35775324249ca90a6ece2a2bd12b7bb8d91ee2a2cd43455ea257e7cf73bb145d4afcf86e4ee590ee19a772ce7e42a106f6345bdde1a2b482a2529909aeb62b4628ad31a5218aa1157c9877bbab60aa69b4395721cb2710586d0d5a89053e1a909dd8a97031642ad578486b6473686cae493ab5126b2424161a6a8a9668d53957206e528cd4b9943694a0bbd3caab9c35214b9dd8a5ba591136496ab41e46ea12bd569f))
(br 134
(k 8 13 0xcd19a5fe7b5325a4157306982ae6892422a46788cf67e6b1928b9ee3351715e2ea57b673e9f394b6113052e33d252889ca15f8d64cfc324ca1bd8d16f7744a7cd75b089908c9544215778ba7ed99e8d95cc174ce8ba7e19ee6891516c95331abbc5e233d82aec485519e829a89a8b6529151b8a8e2ef719ec462e1dd4f0949dd4f989b4a88a9328af0a966954ee972429483188e7a253111769e89032d6cda0feb72535b449ac1299a9092d5fc548ca44e9d3d2a296d3e2215e969b43ba5c57a25b25b4fd2c9f92d44888cb53f57ca58955dd467a52cab72844a7c25a8953e969513e4467e27f11448a596cef212222342d976c5354ba2ac54622bb4a8606e7172aa8ecfcd73d6cae427d3f6689fd6cd506b62b34ad93f6a8b5cfd9aa990855b95720d33f15fb98cd57d6c50aac4f835abd17a1d2d92ad)
(k 5 8 0x5ec449084f552679fc1490921396222a32111190d4c2a4d605988aa4c9c6cfe0b5b)))
(br 128
(k 8 12 0x25d17067b662eab1b20956c89558e2f5bcb9dc02ca979d6cc162e0bb051aa6b152cd06ba58d955dce1a8905d62a953566a20ad93562f192965cce59684d632d55090d08b4fb5423b4b8b9e422b5b52e6a86a55b2b911913e8b88acd51722f613b9178c96eb61ee9f45c3699e6b22ec19ee7722e45c8b96cef6109667c6696c50891ca3dc7b8dc7f86d9cee20a4369a6d1053361a4a5ca894fa2e13e8babc4fdac45eb7632ce1ca894f88933e2f4b358a145ccd558e520a2b76935aae5d4576a99aa10c960cb3bde9660557ad9dc1b59a12447359057babd16ad)
(br 98
(k 8 13 0x3999f3f27e18dc1cfce6b1c3484927869278c93e2b50d4667e4fd17212ad3224a512303294255b0d1b24d6ae4fe2a27cc0c5d3f44c66c62a69fc246045c66b57849dc6c8e53b92944c342264e365059fa8f192dd6c19b29448f79895b3df0a252a8b644f95b84b34f71b27bdccb61b4284da56e62ad1265c494d44f72535bc29513dee6893585ed5d6733c25e6a365055e882af4adc36ce770ba21acd4485d3352e9f15b82c5c3c9519f89726b313f90d45c849099aa2e9720a1b282dc77f3fc19174fc66a7eb65b27e0a91530d6ccfcbe27d17082d467e9302deef0d4fa2e2e3b366ca8efe7f8322e9fd6d12679ae334b)
(k 7 10 0x115296e50a150512224cf13550c563225b290aba09431584b343695e142cd44825a8b84cbc1554256e82cd8ab242b73515b9a95b6ad9c474d58b87d5e89ad6d2a60c5963a9aaf427d1267b54d74b6c8a119ed50c996ab6262b4d244a56b2da5b944fcbe13fa8e0c8cd6d123074b0d655dcc32731ad94d4d6ea1ac44e0c9fd6e97194ab661ab9))))
(br 128
(k 8 13 0xc51aa1ab5f5c85699c56c94b762c845c9772426523aad29e53f778962c348698918b4ba68c549c316bfbb8ab445b9aa2dc65628992dda23544354a4856ec516ed1498064e5ee33196898a54f32113a3165a938c5a8c344769a1e5632762ad1abd4c649b2579a2346a2254d1628509a2ab0f66287b68b255234468d44a92b8a520a2bcf6414bed110550b243652a688d1142c954d7c2e6d19290d90d442a2633452a3460a25a54dc4294c668a5456d6e42c5339052548924254b644a9b2ad15b9092ac51114a8af15c238ccf611d12126ab11d9e8c543623052fb456f3f105688c4cf4c5508c4cf4d507d5baa2d10d12ea1ac5a49510a8c167aa1354c512ac49025145358b1582b46222ac89047e4ca19f9050b2955790554d7c4351252d44474ad52b14238689648533addb317)
(br 134
(k 8 13 0x9fa4caf1532164254a4ed912d90850a2e8d4a8214679fa2e8d55888cf4ba917a5db49ea2e29a8baa56a87d45aab921e1129e9bd924fc112afb8ab7535b84aae46cc3ca58d92bf12c96a93f1926ce14152648672dcb29537f5b9f8a9a2e1edc437911319fc6367f5bc2a24545b25442a48952cb6233d242ad82b144c47fa99518b939315270b8e062f5108eaa4c0a3ab7c4a4e45ea2799e8792ac6499e55ea2544afadd4c4c9262b9a75b88d2a4472dc5955cfe421fc55955dde24c1aef270ce33e4e5d467d44fe30351add4c9886c8a9a2e242c6552be8b6d888b2a246cb3ea3171520ce8d157238beb72c8a92eeb7a28a9264338ac468cdefcae19466b7adcfe0ad1)
(k 8 12 0x64cf64311096a26424445295b21a98379925baf42c9650b5226e2ad93d21378529bc8ea99fc14255210f227b154a94790d4c42862dcc62e267a1a57390cfe220a6d450a2b2cfaba235315d9482fe0c24d6e912a6a2554b6d96433f8282bdab210b75a95392a9622e18b17bb93f45d0b7552d2b1124248455ba95e3136516e49dfccf15e1645b95285bac462e12715069938858aabc4aa9a10b6d5964a2f64351a98a9a22a90ca67a22b79fc1662d1))))))
(br 71
(br 129
(br 110
(br 85
(br 123
(k 4 7 0x54ae49c9411625051b514d64a4d62ac1)
(br 138
(br 197
(k 7 11 0xa190546a24a0b44a19638ca660d6c333422ec6b13fa444968246898d94b2a0a6688daa835c5ec741a185d56365097a195fd59433f8c13346749d04416ca19a7f24e83630cd30eeb718cab48288d17319588afaf41548d1b8bd4be5caf95f33e0cd69985891abd17a58b05265c446987110ad5ea8c6189ed7d7a165258eab968ac4ff39)
(k 8 14 0x25a339aca091a0a1e4e32468dc6756a4c9a8d627b3523622135a4d8cd19494c6ce526c79f232afe4e8747042af6ea0c35cdd45ec2546292286a260d1c1866099cd7830d903b688568ea690eab96c9fcce4cc5ea8c2b57a4e4a1d1da27f2a9112346160dd5621093f85c3088c8fe55a882b4ff4184982370849fc764cc33fbb0aa2b613ada0d1e8647119c19111ad6eccaede8343a399d9b7b20a3051a24c5cd5fa09ae32037a1a4c1b4a08c13366ad9569194d51719b43489aec668c609515e9ac58e0a58e8233eb159ebf439c9350bd5ee73191311653a8cd1dc466ba30d99a91ab084251a752828b8cd1462f9ab66eb731119aa324659a61533609ac2f4c1345620218e563650b16898341b39352c23895a689638cd059a634beb64c69b3672ea6ca677382d0e8fab))
(k 8 12 0xcd24a8bb0433c3435a73111392bea24e49cd466627351918a2d1c336cab6cce2e123352a3632a33909eb351a5a66a9887f4d65b47888bd30435a7c66897cb85ca2cfe910feb9856a4cb195a246727fc58bd334d73d182118b53895d525d9a08388d64167259574bdd0ee215f4b0b2334d6b9d9e7b478cac432819d5f9ea349ecd43368e5cd5f9ec245e854a7eda4f66a2f4c108d60a24d1a1c162e27c4153e4b8b9334ce0b17256dccafa921634916266d7ec6234b18d1baac55a1460eb5d58e2c2e563439c9fc468d20dcbaacb8b2cb4356a4ccb867c19410a3654145e99a69b18430b9336c6135b1def06674f8bd17b3d0ce5e9836556827aa8d96bebd20ac19c9ac2f4d230e9227ab0d8ca2d7d49b989ad8c546cb6715d58cdb05a1d1e32d9)))
(br 97
(br 165
(k 8 13 0xd90d6a7a1ec51096284fb14c188cb44d5b213d50947b0b161221ead92c589ac359876c8cd3667b350d62449f9e86b27d1a0b5336eb8b1ae1ec588c5ca3858d1ee60238af5d62a46b614da89112e34d9e85e9e4a32c6ca7f2a2545652725453f4d6c848a1f1121f6522215d234d9ee0c0812f6ba9127d8a315b258cad4e4810ae544febd58d6c962ca58cf4d920a264b92c67a5954d6ce0c0414f25723a44ae947c489d244a27f589b35b458992e42670a339118ba4443eca59559a8879122af12a99a3ac42c75bae93e29a536c35d0ce8da38b187b14a68518a383c284fa8d2627c9ca1eb18bb64d719)
(br 173
(br 53
(k 8 13 0x44458e2ad913992a6a42458c9512710289329d5c845511a8a45622e42062b09569fc1b55f15a731fcee142589d44262aad1b8d91b44e95a7f139445637b0d92b6aaa3858acb259cd7cce8d1b213e246c627b17a3af612234868bd448e69127e22c50915894106e2f7af33d7e2a1fc9f2a2aea2a6c8555882c44e19944579025e92c9f62a46e224a39ac4134651456299125c5abc9f1623562aadb18d909d367173d0b9504a259c2587f33e2f0a36526b19c915172c503398b633f93948ac68f19)
(k 7 12 0x11127a82c543060a2d4eeb11155d6aa41515466722731524b094673e466ce751159aa325c44ac4473629350771ce22c509562c673e232b12323fb16ce91111455b21634515f2ba5758a442c6bed912212482a462a27ab88259455e574a3e24a3944ae915882e33958d7db2478c88c892b122e13958d7e32d9388b92c42637558c545d567a89751622c73e998cd745682195c4647baf8164758964fe8b))
(k 7 12 0x8aa85671518c9193a865444a8c661e23347b3ac48c84ca2f1146522464eacd24a3586b1152c61e2c5b209143c8eb12b80c44e912c5150a327c6715b64d7838c85767287c64888b98c899010cd763ae8ace0e1f1958cf460e32d906bcb858d2587c455f2c719c1c54fe8b)))
(br 81
(k 8 13 0x15c15e2ad509f2bb3460e329e9196c8532bf198a9eebd28e4cd476284fb1427f564d4b311968cd09635b140eab962b5427d520f257488c512208b48d94be576caf41fdaa2458a1ac333064b3a89aa8ecd828af1833c926575eac6334b13e4661e23425c64a63642f6bf1519a6a8d94557a2128cb142f4b98ca46574fdfc2c6ff0f1155550f8885cb542b6f6b118a172272ba7e3383358cd076c518a16d3e19a5ec555a3704658a5f8795d2618a18787b165b111aa21ec5888c1af7119aa63150561d82baf42e5aa3157a2717a97359094b551a1c668f3b)
(br 79
(br 69
(k 7 12 0x9dc55b25485950c551220ea43524c595db2478cac43590f08c9561e792456222a24563196680ab3b9ac545c53b2a8155633b8a9353342bac4eb190a226a432391526b192bc5db2b9232466b68288291c4148f5b02333d9d944ce6b1358aa2e62c02f17050d63cd2e32576c808e2f38b64a92640bc19c64aa4c419c655257589eebd1222468e0e35b8a82c5225cc65b2c1)
(k 8 14 0x5895cf256ce6bd20a58b145a88c8b562cd02c4ae795e82c55269629052231766d2c2d54a06a2b668469b46099ca6425612ff19a182f4c13394c19ad95463343a580b18cdd59ab50d92351939af48c8b122246c14d22233366b046c884a222944839934348d632c508d1e4b1608a93154a232829198bb159a670b15488d225822d54a133608b1cbc14bd82f1822bc39114672f176695eb65b05516d52099aa4aa3c9dd821053bb04e60c51128d82952c1232ad062c446cc662e464c52a60ab1669ac6099a304d605566854c1433cbd6c860b16691510554ccd8215509222154eec162d6c6e7b))
(k 7 9 0x6b125ada96571622f4d61a2bd0da7b1825e9acea27715568dca3a122c425a5911998bd058c457a60ccc305aa6d3599c4881ab3d489d57a7b8495cb4503c8333aaf4ae22215e32bd2a81acaf1954a45628b)))))
(br 104
(k 8 13 0x33d2c7b0670f7398c9e40ad8a92c7b18e3262ad415cf24b9127b9452732158a2c1d90d2f4ba2a4c5d442f52284d0e0a62cc5925a1c14a1c340fe469d4469093fab46e07f8686d4ce0b4333ca52617a4993d2e462e7abd3f9a4b0905a1947057d0cce938c8ff651192337350d333a9190974349859584ff418a8bd2b41fd7b190cd2863faf61a2f6336509fa2acd8cd0466a0a121a3dcc94d0e1a8d6c82e55b755443e95305097246cd9e89912ead82866a0b8b07133a4c176ea9c8b925ca1cec348691d97284e2d5a7f0a142687478ac6456c9562ab)
(br 98
(br 134
(k 8 13 0x33522c30ce5689ee7c3060a66e5c4158246736a19292f43066b05cb8dc46736c199ccd86360b352d72e26b973b9ec15f3e143351bf06055508ac6695f2e6b4f88287fb3a444689add4339215693f71039a529188d8c9099b47509ad875b06b3395a0892586094b050cdc660a2eb830a18ce6e52cd15d6c182575489f8a160c159a6b4f86ad444154a9127c5e93ea192c0c697b293e6a9ad4627ca6819b1994a449f88d6c51c4a6235b489ec889b20a388a450f37885414d9468b1cfd312637f1214a5224fc448c9b34d509ad874b)
(br 140
(k 8 13 0x356b6672b42d99a5c6763344492c2c71525cee8606c99ce6364b0ac70566cec2845b19d9b4b35806e5b4a8b51ac2ed906bb1ae22245bcd83702e6b16f2e284548c11b8ce290549a439a84d61715c16b69f13fb989f4982452f73a394d4c49713149d0c962ca9115ad920ab113100b9a58b60ee33f82a7ca6b54d60bf95d7a58d1c98a1e17a3756a4c4f86343c50a4c778b0968782c6ff1507750a1e43c97ab498bdd44849b369a3d0c2b5b20a9a3c156228e595231224689eff054f89f11548cd24d5092fab45fe2b0f6a9ae76a3131534fe191b8d37062e3052e25368e238912b4fe8925eb64c422369534fe29b0529ad9c18d5a3a246a89f2f60a112cd2042860abd0bd848339de0aad27ee220a5117a8921282ab49fb18a2a2ad5a3d6cd615b82a44f6c3)
(k 7 12 0xd548b0c284d51525ab36cb89ee7c5ae5cee2a460a342241582e7766a84d6197b8884dc6c22a67a4118254a24b7054f858e0a84ace91088b55422442252256a8466922b1829ad875b15a05aa1354a19210562bd5cd62aa42511b18aeb7054f884b54c1aaa1263b2ea6b56c15473b)))
(br 92
(k 8 12 0x26a0eaaba0c5456835aad3eb102b88e794f88925d461b42f53b3ca7c0fe6bad851ceb5b90b0c2b9422af0f51e76a38ab54545aa24448d94d54b84bb0eb609757d16d59f80db5b239e4988ad4ba8c45b0c3f931a3a864c53f09f36b34d6ab9a8a188e50cec287479da8c9c894e0c5ed6d16c328e4e4d62882a9fc3fa8f7308da0b62c19acce0dc58e764e6bfab1634ef7e7f2be6695f1b6cf47a1aae2ad91aa3646c8d99a856c8ed9a5c64355b2a14f806a92d2ebd16a9f6cd2d461d46b1421ae435b05dad89487527267ada84d6102a145b65864a456975147a1d0632504fe7bb3452e7a4651514fa3b0a2a446c26333514798c46e64a4668dfd94ff19a18c32ca46a5c9f92f4b11260aca2b5654b8a5ce4a5a6b0f4693fab35b65570d)
(k 7 9 0x2b6698333a7c50850c55aac313e354cd5198619a9f0976c99aa32528cb0cd74b252a18d98c8232cd14a7c8cb0eb68b02fa3408e3b0fe1fee66718298d0cd2bd6c893364454c30818ad06126c9fc416826c89aa83ab8ac659aab)))))
(br 97
(br 161
(br 69
(br 110
(br 140
(k 7 10 0x3645199e147716cc349ca8e8a83a9e466cae9167898867c5ac4a36caf42c4a3a16924d494a970d9689719cbdab64728eadc242acb18be2db23051533c4f946d91393172d3c89ce2db206b8b60ac57a231461a45893ed99a94925c6793927db25885977f350b16ca2b5d3f95c454d9272bdac4ae364c48354e572b13f91d7b5706ca543662eb1203592e256a2eb5c14ae15c9a9898691eb62ce4715e8eaf)
(k 8 13 0x3045ea2e3069212aab28ce2d908eaf5b3570c60a33195db2af0d99a8952962e5e86ccd4bdab85e91c45e0222e636c95d5f610ce1826cc14b15e86c9c45e8ab6c9fe2e06735947290a18ba3ad98683660a30562bdab8436b64710d239c55e4a5151278295b1c47f3c860cff1558af4a58f23056257c5ec204748ac4669470d10d238e2af01fe2ab115323c157b57cba24016331badecff155e89a88ea12183c5983bd9e62abd3f95c23ab11272b8b1414ff155e91eae1178098c5e91d5ead))
(k 7 10 0x3541d62a23b1727daa1918aac49506758a5c2547dd08d2795eb6432546364a31463652a238c86ca54a33b83bb342bc4ea859b1556c344365a1176a9e5b20aa184cf38c3419a47cba243552a3549d3362f19508aba845262e1fcad9893fb242b8d52aa861a770a10c6c98685514260992578babd5b01))
(br 85
(k 8 13 0x4f92a12f354541fc975889751e142f92e955eb641024657aa328e09740a44519d632956c8cd2320d2cd8adcd5b0d0b98c93e1828d2e4ad86895284af8bc04425b2424b2af715668bdc556222e1b8536697b33c298c6d951dcc6c99e037414cd6cdccca0dc475b23646b60c145092ea3449b61a464156f7150636c8d929864b66330d08d1b255b98cf21484b652e0ea531ad5f174a842942809d40de0a51a2451aae0ce6bb98a344851d1c339ae32d94f87f183050509828982c5425d2a5855124e27d1ac108993a460a0c6998fe9751b6406b8c99c19e328e89ece119ada66679f93308c35969234ceaf8bac57add)
(br 53
(br 165
(k 8 14 0x6a8795eb6409fa89233f4260a17c5185c9dc818b89f5ea25b2c523a5ed658c846706570544af196c95149a8c8ca52670678ccd53e0dfcfcea4a6cf1d0cdcfc488d951a7cae27e4fb152933c657a272d92525cdb31d2b70915e43eca13ed994ab7198bb7419e775ee3243c1426760c653e15a8ce2c535b2b2dec3761f83033e92ad29a6e99f61d1b37670dd1bb495686ec14a29bb098cdde2f011b213f19316a222ead8085188093b775c83bca467cef0156d9cfe10fa8c64a49778c887a246c51ab913e29b192bb76a2d906cb145952d44b770a2e428d3edd8c8cd56ca46a8c15084f8eec156c0706404407772914d6c8bbb662e66cbd9b3771bb9f94e1494aca2bdb319ad8570ad9484698b29509dc4e95a138dd5185ea742e6896eb04ce9f0a1449736ec5e670d)
(br 173
(k 8 13 0x6ea4c8c915b293f3509fb163208aa32d99f9195799dbabd1452358a365ba3646e18b19404ee18b1557c5c45db265c3396922ed957b370245494cfecb0d21a31515129cbc367e41419cafcd8cd4172f0d4062f330ee285571b8a111730a4edd578ad22e3b86e3755f19b388ab7462a026ec5c0ff196eaf5620ad8bc044a91a2031715f0d50b14868ad0614aabe2edd66dec13e5961a8bab6021dc9f06caaf058caf419a775695f0d6281b8ad2be2e9527c138d9162af33af5ba73)
(k 7 10 0xa36ca328a91d99b741e5b236505628c1a856722a5d6f622a8cd7456a333f5195c8c88cd9d3f5893f8299dbabd14251828d437b568895ec9f8375b29f4493f11d9faf43065513a7e32a31188c9b32727c8acfc59e4e9fa8c4c67f33b983790964a8c51ae4304de468c127f2d64ab4364ad4045cc64aa4686715a730ad4044ea362a84ef0d)))
(k 7 13 0x970fa795eb6436484c157a2b7098bb1428c9308957a042b59e334b9057a4ab512778bc04585191435b4cc2bd5c6c9199a8b58ba4d3e162225b31d1264a6b70904e8b84fb1427caed949851b64b155c7f0d99fa2e93c186c9e4b1ad92d1273f67c657add0d94658a2f5ba091224ef015686ca02930d91269f44827caf196ee0c2253f335181dd8a9709f62840ca45f0ee4fc055a891194fb759b0d))))
(br 153
(br 110
(k 8 12 0x11d07fa9c4441488cf58b1709f86880a22c58bd6c1dc2bcee371273bd559a18219788ce6b75382973a595f07780b149c939badec475112c30162d2e2e7b22ea889f4fd17ad831c34435b29f1922b46320a5899d1b3f0328cdb24c4d9afc5ee6ab23a8a925446a21dd8a1b29f45412260a7e23490d94451a455114748aa235b62cfd7a14662cfc9f0c59f8c13253f73057a58adad7059f82ef4b28e4e57060d445ec9e96674fa24669970c557b341a733af53f05ad882860c151a62a8458e4e32496db49fc158aa3b5848b66c5043518cf2724e476e62731d1b22858329c2dee967786929324ad956d90ab2c6ea50547b193b111615d6b656cff5f2ea6656108a9de621de0375332ba89edf62a66c46b65cd61111b9ac2774f46c8d94b6236d16180a237ba5b162e6b)
(br 128
(k 8 12 0x2937b0c55d951c5ab7530c13595f476f625a20862a5cefbb07649aeea695060a35421b2abd6c2ef054a5426b9386b07735a54a8d6d8a9f18a18277316f6315761dc4a8ee0b2c69eea619c60c9d514fa844faa6d907719b85939721943d9dd8b11ad8c524e6285731857b1452c6962a84ef7b14236677628608cea12b6930a599d427793a7cd70d1422eea16c90d1aad914b3295b3b8891125dd4bc08cd88d6d1aa1a8888d6c6c8af4093e6b296534a5b6511ad858abf2e770d62c4411deb76106d5dab58b17)
(k 8 12 0x2a7210c990c444fd7a242894f84eaf43253f21adc145591a354c13264e0a8d6e7a2317b3597773156ad8ab3593d35455a540dc33a7c9d448ee6b46827ee6ab1734f88d3b9ae4ed95c86f0a1428debb2f65ecdea58a2cfc11c8289cde08321414ce9f5ddcc4471a0ef171129fb884462f4b58cc93d822450dc6424ab643662e9f8d919424cce894fc15775b1b213ed91b3053785b5761a51d82a1ed94689f3345d8bb4f98d2537190c14414ea8793e13f055db654248436cb40db319693f90c1422e4faeeee5ee96d9649ad8b0d)))
(k 8 13 0x5ecf42ef8b9cc862ad520a27cb1976bd848bd1769f1255d835a7e2a2f51713f57adc245cd762ed7a06b5eaee2e24273121b986b2a373cd890dcc90d5eb6bb4fc1632c522a0a350ab645c5484aedaa22e4fd6c57a2c2859eab669152b651a4267976d55c84f97b3be5ccf2125ec84aeb63b9857c86cb5b2f658cc9ad8a12b6af359ec424c96a89f142a8cfc5ae7f2182aed8b0d03bb3c4f915bdd244887728909accfd7a127948a4dd62b9733e1a03b943154a9191151dc351766decf619f7b10d33e320ee33af4fe02f051179fe2a770589deeacfbd9ac33ca38c811af4ff8b4589fa2e371738b9fc868bddce2ecf55862c253d06b1cd3e21327465170554c4a5192f62af194fd8e2b352f65d6c6634badec94a83638ac5c8488cb1515ba88cc55096692982c36b6dd)))
(br 93
(br 145
(br 104
(br 185
(k 7 11 0x27f052a2829ef091092124f9084c8266b757bc93d48457551abc9d8b054f890e350913d4689ea4e4718d9e95d8b059fc645fc30c84e51575457b2719f3dea22aec590971634c3dad5793d4e0b3113e849155442a3334fa7e799e84ca845167e4faf456d51cda3b572caa981cd7ac14fdfe422a2adc84236a2133508730eea3579395790a7c6ec516af9ba8cfe0b0d)
(k 8 13 0xa8a4e4d6ae8b85ed4430553332ca636af27a9c14588ad90a125255745c4553da4aaf3f82c64998acaa64f6336b5e8a113e7324c5684f9cd4227d0b6bb29510de42c842653e11e7f05abc34848b2ebd52628183330ae45d5d5262894d5e4f059885ae4ebd0935492162d944a60a24d2731643578690908eaa4c549e0b312424f505486ca10b21abc3447a3099a9b0d9390912199c351a1274fdad398c85ec1482c34414ab191ca19255dacb8d360aa9105494326670d39a35424352721aa94655e394514c5054e06a7279894d45e330527a828576ef2790c36ca4642b9274f9218bc14354ae41493b153e28a4169b878bc267615cf705495e6a4348695e4fa30e58aa1b7b049d0b9b8680b9f44851a7b88d2be5c60ccde7ce60e65c6a39f1b8691f4af2782a7eaf5b))
(k 8 12 0x2b60d68b27e2ad50a990a122a44690d5e264468b52faa5265ccaf11713d46b3d52518849d4c927e8ba355ed55cc343373f8294f4ec27e6f5edce1224a8aa8cadc845cd1a9286352b35486b627ebd27e2ad50d617a4715257b99514853f8b8a493fabd8c1a4ae6b2a231b51908aee562a4853f93dccb0a2e245099a97555e435b4fc16322f45783788c9be7f215e8c11422708cb0542914fc1446926414915e95303a9218295ee73f27b1757b561ac5))
(br 153
(br 128
(k 8 12 0x23439a7c2353ec107b4a84ec14d20caa957b24a5a42324d59e81b33d86a7c5467b17209272a546324d521a558d58b917afa3427e1b2729ae46c8a9c9daaad17d6be2246882d5c2b28d82c84305b24169317a887b192558ec45c5d27e0a2acc986d6c414ab2f84fc14d2935494b24b21053ab9275303253b9911187dd62a2351d24282c35829f93b442b449b460a454b09bc578e67b648470995a89f88d922231725b21b09045360a1053488e92968a304f2711eae650c94a94b82b453ec5)
(br 134
(k 8 12 0x9513d0679fa2e5346aac14d6a22b3d242a5aa227a4a99c4ab064e5346a7c3653e2a67a1fca951852d514fa343653f2729b54bd97a15b378cc17e429316b7b6a85ab545e9ab5393ab43788eb241268957a357a11ca590450a42444db3d2253e2bc7311d9886f2b69344af40cb73198e69f8290543c238b64f5729f27aaf1b2ad24c4f44e3248d1ba8daac507ba68ab608c5988674988d49ca621488a3ac549c197ade062f5111762a4e189c0c5ea2799e8790ce24cf23b0f255ea3530bd20b043c8cf02d39922bd508a12bd935b07617e7e2f48d1985ca34a6ab90831527cd8cf307763b0ab5493f731522b4a90b927488a954cbf5b07946855aa55e56d3f2fa4c3650aa89776295b042a35829f939cc1487fa88c9073195829f9394e0ad1)
(k 8 12 0x2425ec4490921a99771bc479fc1449cc59091547449ab7771173fa1447552b1062ad63b5917ba28c58ed2e2256c56e235f182a8d4c559624f89f97caf49aa42a78932aa26084f8ceeea5b14596422ae8a95e2f582a1546a727829211514488d6085324e67d278b17590d6c2989394f1757a98b2ca4bbb1460cae085b2d6c66a99fc1441433938ad9cd8a17ac190921bd95b069c58a9566b693060c851a4164e53093e2ca7830a61d4aca62bd2eb05ad8cea620a414ce41466a9082a4ccec59fc464ad1)))
(br 128
(k 8 13 0x15b1704ec540afb391e2ab133ca649c8b45eb6d11216495a62809f428d3259389c4151a37689090c950902214a158c843254351142485a21926aa542b642d1afa34b08b13548d5688299e8ae3441490a0b8b92d75a32708aa551a2d4a14f8b127d826a85cad5490d91a6f25768cd4a7531126c8a7a0a9f6288d15c9f13582c5da211a2bb449f2f71708693e0c908376883e8aed14f88cb44c58b82f163044aa2ead0fe16a5b16a61212609a51a2bb44a6304b1b44569a2344ae27d4c9a87d9090507dcfc86a61a39f59c6285768e0e4e9f1636898a5f48ae24278cf9318a27e1d673fc5eb69306d15d7227d8a19f090ae6acd4a612a4f8409fc8d29c871604f6711562a7c456f71719e5484ac562f631529093527862cd53e4d4b095ac58be8cd6a3)
(br 104
(k 8 12 0x20b152420fb578a9fc8885d73f5b4164213f3510544c9c9acf612090b25ab278ac94889598491145509299092ce426b327ad9150fe59e4f5b8c859e2b3522b2510590a2a1114264f5945e4b5ba988a99f6722a9f090a0b270a12c6127bb3931a9862c5441583274f8dc4541e5055e9154259e27b3867d6490882e147d8acc6a647b99cc398af0b1278e67fad8b516527d83051212f9155a82af533fc54314c69fea72182cc44564222ab122a3e8f721b9a2e1738a9f53f192b8ad314609fc3154282c2460a1262c54908adb0428f5960c860a2d62a07f5a6b6a12c6152a1236f64f15b39a7e1325182b9915b188ae2c84a2b73bd8c9c262e56cc10b3c9eb76312739843274fb734fc646e93)
(k 7 12 0x5893ed909f2b9638bb5456e624557a13ec96a8b99272eac6c86b75326290c5c9088498251a26c24254d9ea7e0a06caf6e6a3049e0b21ad82b9ad46b184848aa4e953988a89d46d924e2f64305b9a7cc1890c16b651c5e32c5)))))
(br 85
(br 110
(br 123
(k 6 9 0x49c64d053911256ca42c516594a4ac67e2f42b489ac952c106554b253f0529230527b59414c6f71d)
(k 8 13 0x2a48ea0ac1027e12bd1272734334b060a334416723708bce45acfd9a6749ca46493934457b25524e427da3511334f9339fca59a27e8bce49aa7f296093f082e2e933927f338e84fd2459505a4845f17499ece4ae8baabb8b0d6c5d267a17a6b0ce93a8cfe32b113e4d517829052c50d2871764821954238432aa2cb50ba2bcb558cf4578ea0c2af589271264f60c15a21195187f2384d4aa4694cceb10298dd4658dd4a4a724fc9f8ccf44694511933318519ad33588ada2d173f91749c157a1ac60d339f9338babc292692853e15f5b4cda2b11427f23a1b4ce47428a716899e7e4e4ad8ba4d9b1527e4761a1928b0973f5082daca10dbba4cfc8e10d8cdd4475262d4a625425aa5461462253db1aa4d73f1b9092725ec559f840af6cd84eec112a94d6c61416696375bd9ae2ecf))
(k 7 12 0x1152a24d45eaaf3f8ab345e8a3508a101a6caa09b542cf0c13f86d14240ca4ce93668aa97a22cfe10b411a51d67b35730d15f19aaf5883364b2919b1549921678a1b172902e373c5cfea333027d5e530909349e6622fbb67cc456d6223a6745d2645c16f773f67c660a2af2133482a422a50917499c16ae4862a8933c1056099a6756855643338ea4e1ad1))
(k 8 17 0x1218ab5484858aa41eaf490a7f1782b1490a128a82059ea1669151438d42592212c9119b1b55720a1abb24508f284b544255a64c5c5e867c25933f27d8b0d23a84915213755e85cb251d728324ee4563375252456338386862c3458893491223dc922e4913aaf53e13eb10ad42542cf05495d425783ab14a927c633bb244aa8a33e321d4b10eb1db8867c16c2bd9fb746691564845612c922a45464c359a00aa3183615ead8335ded8b2bc55ab195c83b8b1324cf2bcfc19267cfcae7bd0c6bd9e454cf10d64e0cae7b88aaf4cf0b15e9dc669926795c64a3af735dec7295eb288290a324eea9a4894a72f75ee2dba8b0c98a84fc55aa26b09135485178288bb248bc141629f9ac56131962909109232a4e0d7b1512631509084a44b13b8b149af69205d6feb1ac633159aa7dbb3b)))))
(br 97
(br 110
(br 129
(br 173
(k 8 13 0x3392535a351122e0c1a8ce64a4e62217148ce40c5dc6bf393c8489ae7f6717bb89921233f17b829e673518cac4566122728d4d49cac42728d0fa7f45a960a16346c262e26b17888b51929cac42728b58d7e32d90bab66c628286e5c2455e1ad5b5f0f215a579aebe2bf2e390cd414358df2e4f4cd417023068b13e6a9acf2478c8b121a2e6aa9f06e86aaacf9ec2b4ea4fd6216383218b1122ad49a2c5095a4fc9c81fe5ec78b589052c427291afab52627eaaa853e6b4686b0b1a456246435d053122e795555a8b3fc5449612424b11e4464f2424f6464d6930f6604790ea6735abc848af25449c1623551118c8af06788a12933d8cbc44af35d8d22115589ec07619c660d4692594baea44d6af64884a23170cdc0c648ca22424d98299a27ea8c4432f0552c26aa5b08ba7ba148842622890473389291579ad3ec5)
(k 8 12 0x599c99a27f3948c648883cce44967e031929ae0a918cd448b886a0b51918c909c9f60ab18cb6453d46a08a886b58e0ebe1b3231622b448ac6bf83238b124c9c95a15a4e5635fc1822eb11fd8f2e6b468264c219a9948ab4c1845f076335ac460c7e0c1b247f51dba8cff1523206b48d458a605558a91909135c1435803d35c155e91a8b14b9862b26ea2ff5135c572e5cc2c4d68d22222b7564b16677b232147196c827d47196291920a8cd4412c6b8c888a9a82c66a225b114667ac52624249ec462e29a7d24c58c5e32d93f8a8c44b287f166f20f29f9aea31922e8889f8c89fb993d1194f9094444fc64178b25845d23110488914fdc57f51c64d6c51394249ac462e22e9f12e4f8b127f164b3168b048a6a546ee9f519ae32d9c18a88b98965c4d69f25ac962c46674b))
(br 153
(br 61
(k 7 12 0x4b55b10157dec51911304579ac5a96e952ba5ccb2a3bddd418b63518a5ad84a51a93088d452ea50c960adc49c4059ac51d8c1b9abc2896e404c5579ac324aa122c54054557a8ef70509331494911a7d6c2855e2bd65c29ac8edcef74b141b9ab62b6afb68aaad433a442035f1737bdd9014b696972222849180abd8a5cc6b2734b0b54a46b80d6d6f17)
(br 53
(k 8 13 0x690d95b8d962c74629750cdbde9d6f15082df62a3169217b4453e8eb167ebd292182c99f84058305509a71839712d3056ecd4f99732e9f30a31462a7c87634b4255924758562cfd470d0a89829f8289f0305266cadc66b153f1104a541cbb1420b7b26294a8397d3add3f159f8d93244467232663970c557864a6494a7d6ecd00ab7b3387d8262880b65110674fd82a15b8c5e9c5055126a537734f730fe488d924d83974fc161a20219a6ca7eda8d0b94f9154044f62a66c455ec529a13f8acc4d3c06ea19ba72e26c99a4f541364cd64e5e22b78bd6c4f6225dc0b750b0653852a2c0dcc4a6a22bcc19389393469d46608af1feee63b989cc746c85cd458329c2a7e1a21a8884a6225d44fa7bdadc5851157864c465a44501bab162f4b)
(k 8 13 0x2a30d09cc46db1723a222c58b8d93361a230446a305869015ec88db62f5b09ce161a2db1d8b91d05199a9f13ed986d442e3114f92d8eb14464744c63a44460b0a96b64c98fea8a4f014fc348e89f88a0317b9862c546093e49e2a13f62a7d3988af436413d578d919e5e22c54faaa1b2a11b24c623bb11116e4fb66ea5ed772b39757b16031722210188a645555e18b974fb66ea10127e2351304aa8c54fabd9a29469efa444bd3072e9f080a65b2b782c36b65b)))
(br 173
(k 7 14 0x366cf90593a7c6c8d9425194898363212979391b2139a8b65221fd829f82dec4be124553d4bc6c86b4498b054f96c8aa7a2c44e51958a460a8b08b9c9398a8c0a7c8b84d4c2a2b1a7db2232794a420a8b256f61e5294fd8e2b3522a28b0982905145bac26c7172c69396b126bdac6d949ca8c56ea17ba0c565e3660b0d)
(k 8 12 0x8cb648a89ca45b34922b0d0b74162b171622beb16c833c7e912c60febed9468d95bcfc358e20fcfe2ea2eb199fb645bc561aa32c6436a294846a4c59692afaa67f1196cc5e739f22a8b9158688ae8c594c16c860b65298289541529d1a4c0a38ccfd096c8ad07f5ea8c5ea2eb18a89cacaa8b6529050a4423522ad5ea2f15829ad16115589ac508a12c4d70567dec94ac6ae84a64e4a632466926b458939ae1a22a2328b6c845aeb15ab8d91b245c148add6f66b2c6949293664e5252f8ac372e212911231909cc652286a2d9f6b))))
(br 98
(br 165
(br 140
(k 8 13 0xbb8c5aee89b8ac66b13eb98a68478b25889359fc25d3e27ee627c15a5fa69a14152f8b258ad192bfa8ca6a7e9f35e0c448f617d814fc44896adc693d43407f4fa24d60ce5793e8925c44adc961717ee2584414fe971ac489eec75b084a5d3e1429f1714b9ff0641422a7d01ad90d17a86a2498926c193567cb4a887949897c1ab7092593f1fc86a7f5b11a3c8bd474a8cfd26534a8cff06435094feb68910557b3cd743)
(br 134
(k 8 15 0x2235b2feb9929ada7c88b9431a5260cf70592120a66ca6b64b0cdc46b67b0bfac6a98293f1bfb8ac729508f720a7f18d7b649ac296a218efe8e9ca474e505929129b889f9ec4480888dc67b4dad8af3951d4048099c81dfc88a025dd4dcf84b52730252d462371111d2c774e2d2bbad711bfa7ee653425e0a631318299b29105a682c4052e44480d3702414cd94d6c963948b82c94a9a2034f88d6c9695e101d3c14cebfdccf64a48882a6e701a69ec326d244529a6a24548ca5dc5bded925aca8ca5433135ccc7b91d94a122e29f475b236452c046c90580cccf7b990542498c0428913bb2a225e1225e5298e14962a46ca5ac912251a8450836542b9c293fb99b4648365294fa8498b242e5ca24d743)
(k 6 9 0x48482ac22c297258f71722e45d1d2e28beec6a48452c5e0a4845790533c5cf77302beb7173d8e5486626b067cd63a56d4d4262f43)))
(br 173
(br 45
(k 8 14 0xd52b240e52848b165f1265e425bc145b867092ac606b782c64284ce14329296a21058190599d45094b95f0d142849514cc336a222642a102e8e35126b3fcbaa424438aa72f098285ecfc9e92982c8c2e99a5cc0e32232bb8cd4172f270bac164f2317233aa284c0c2864214b512bd9a2245dea2d982cce1a9f20a0b78292d2219b0912150a13054fd54909728882652eb986b948a97b8b84b92c286ea66a0a7ba7f2e455178c85459aaec843642cdcebe2bc67bb82872f51a98cd4146f20b8d20a6c9978889710588a96a257ddd3f0d1112e658aeea1ba882dc45296e4bb64cbaeea1a886b066d150d1aeec509712872eb757c5e6701)
(br 61
(k 7 12 0x579ca466af7b1ca5ce1a2462f63155326427284162363324e58686695182905359ef0d2bf2154c509730b52bf2f11ddc5e03331114242c4a13396e15284eed2f05489091976ed2f05649ca0cd1d86b2dc97b1c148489782b2632143053346b2124162363082829094a820abece35b2488b961b03)
(br 145
(k 6 10 0x10354c145eeae12256a4e061237bb189ad5c82c0d3f09105b88d94a6c62dc94abd930d121398af4250504fc0c862a29fcbad6c9c683253ed9081837bda45264fc16e2123050dc489e46cca6c719)
(br 129
(k 7 10 0xad0afb8929b1a849894257b24b19525684165290894a2612ad50836912a1578488698a8672bd121530536a84908a92260ac94fc946a8670fe9f828ac89a9fa7d922849116209133c155a9320a334a8c16521b248c167e9fb88abac23519a82ca4142a92455a5793f20b294fa26c719)
(k 8 14 0xe504fc272f25115648a1938c99fc34c0aae20b0d9390955e7f1921a2447918186a842b61a73498435929122e4be1aa15790d02275f192b6e2aa9151b6029319221a8950abcce4242a47f82e5cc0a52456c30120ab8a2a4fc9fdc513194fdecb08c940450a03bb0891429f84e5e4a117cbb649fd944555e65d43818690d302ab8d48b8b3e061a55e7e898cd8c19a1246727d533f0f2448ce24e7e2253f218292145c45e0a6d06c9e4c90daa18bc560215ab70da0866f44a7c488918a8af6344991a59214da2bc9f2e2416c61744a84153113653e2448957b261b33)))))
(k 8 11 0x2e62a4648c948a8cd705048a8c245466b10d90a4e0a553dc1ae322445454635b24489056493135abf2e223257bc0c8883b358c99089132606445ca17788911b89218e9210a2549bd930506f64b961a22b7154c57cde58e14223914bd8436886abd42b0867a79acafa2a22f75a6854964b1484ce1212c8df0d57dce03330b1c35467b921394af5cc19d2d12d66a5f7662553214cb9859f864c16a78b27f7351c366608ad757a454cf9fc649faf627e7327e19b978ad8d3e109db909bda84324a1c1cfd470d24221321cb8ad67850c9d09084a872e4fd8d3f86c8c728bdc1515908489bc9f8690e8eac9246968c958e7ea10ce3251d9fadc635772dd921547319d429f86cccd76b)))
(br 92
(br 128
(k 7 10 0x93e84869827b1ca1b30d394b63dd6c868296c146c35425ac90a1a7f649ac1fcda39512395614652e2327f394267a1b9c346a86ca562a728953661b5b2d8649430d21a1cb7b4cd3f5b0da448a69b44699289142c14fd2cd617b848235b37b8aa54455b3170c1b255a36450a8f2f0d3951743)
(k 8 12 0x454484487167d24267a8451d0c4c94615b8b3e943038ab544f5aa09f3cb541e52ebda18d511212a9f26b833fd0c27a8ad7e735b2d84faf4509460f2307074b56d3ed535846858e2cfa988455624bce686bd45b644582dd2a6b51828d5b45c0cfe03fd0d16a316397858e92c912fb1d6e461357b2435b819ac45a86cf6a85b0d625b4345b241fcb6458a596c8ba1a5dca25c1fd3e5095b4cd2e5d1424656a27ee613e7fa1851ad44a6a227ee6a1a5e6627c9c9741d4bd4fa56b65b23a48d332675b18296d2d3e272b706d4681f1aa67488156528d60a7d426b1233592e033ce4d68d50a2db30d))
(br 128
(br 80
(br 153
(k 8 12 0x20aa914a23494aa55ecd14a359210c25495fb98af35c34dec10a95cf764148a97b82c845b8c15dd3f0d35dac2a373af9294f905606a61130520ad913e57b3420a6f60859252a9669ec6c92101f3796f05608a92bd9a30459634c0a53774f9ae1a3642da944690554b34668a935ddc66ac62f5b20a04fd5e4e56d5354c164214da8b642db04536f661454d3452cf6a25ce86cd8b9212526b11166905554a560d440aac15826b94aa7272d2b5ae6334965352935d0e1b4b)
(k 8 12 0x4343352656ccf57ab466a0a9aa2f1914a6a9172329f60827e2a49c4a99b8119a2be4ed9868cd17584e048adee2f97046a7e2a8bc66b65b2aa4345de1a8926a5552986b070645c9a99b19b778babd9e4648a99a6099f0db59171254c7030dad9ac8299715a82c6411b7b8ab64d59a83c909c0e4c4d62a336137b2b65a6734b8b8a91293594b4981836735deca5a4c337035bddab493828d8d2c8de15e125119a82d56f60df270d53252a66e04d9ade5e1a8b))
(k 7 10 0x1571150f2893944c6424b61ac1828c12d6b7152a4dec2655f5f649ac10d649fcda2a46699c649fd121745ab3526122cf0a966a255e117b1864abef76555c668c1468cd394609cb29828c090594c351764d2c648c917764cb61a415cb6b358c11392972d60a34a4a1a56d9a55d2d6086f2f71572c148b8a5d2452f072d86b251743))
(k 7 13 0x1432868966ca4f719e7b9154a8425638ab56463348ab26662a4c10a9499bc72a344cc6702a9a65267abc2a90320b3354a4d9aa119a2dcaf8ab26b6324f70e5448b29432960850b064f33256966b0a114246592891421bc82a852743668a133452a121fc66d6e061fe86c98a9ee8b)))))
(br 129
(br 81
(br 110
(k 8 12 0x2726b5cc54275224cd3ecd2661d835e5c2e4d7158c952c922a889ee212913947bb245c5227297764eec765444bebac92224f9112a30564ccee6244b12ea2a47a9f15235572144d557b24d6c50575883fc55aa2c59a035ac7067f1527b9bc9f8fe365525764a2c0c962cb61a06b5c9fc9e9b335096a7e6604b6ef73b8cccf64b4648634fdc49ed550f35b162232496864dd4c0dfeb2a68606a29f17135b250fb2b142c59a0c0d455db8a7c60cd70f62cf4415621724994d2e335c19ad3ed98cd2c1518cac4334c0b2633150c6467025fd9287b142335158866993198a8b124648d22134638ca7ca884beab858ab258b8335858b3442522878912c4d6c54988ab25ef3b)
(k 8 14 0xc90a51bd928b091af6283819dc5592246bd87f0792a8c66bc97c19ae77156a86b22db23246a9424245b8b22dca9b065784c54f764a2c4e8b716a4ba7db34b86ae425cfa668e5cb8f765c64a667b88f461ca97284549aac93588498c82e5ca6ccee60cbc157135a7c414aea9b7f65cd6c98c9731ace50de84b261a27c44dcc7b04ba7c82b24252c9bf9ef563644153f7f0dfcfc974f8777143d26414b8cfc64a2482a5f066b13fb98a521f5304bc16a296a7e662cb733d88c8914ba9ad51924ba7cd70da587be2d430a52c55a20a84ab592212ad499ee3b15a244ad6a98325d3e4a515649ac4559231624e8621e6914d64d9d5f0d38335c55aa115c0a526b02c6eb7f35ab4595815fcd6c982c6676c5))
(br 69
(k 7 10 0x32464c54f708a9eec986ae446491648c1324235821535164a456222ac97bb74232758a8dd1ba750376b71936b256224425d0c54522a97bb4482846b65aa1fc8a866877216cd6d92324d50cda18fa11aad3cb640f2d9468750ab9fe121216690eb71564c35722b6ad2da56a331536456858ab60a13315879e4569255882453256c35b28d1055883695a958ab25a2b7)
(br 91
(k 7 13 0x5ab34ad8bfa7d0fc2929568a120b3116a3ca263250c4860b5b0ec6a8635fd63828a12d477199d84154291066a7c224b881d856b5b1ca64a16b638ca460b5b3db142b55594a42424414a1368a33f8c856a430d416621153ca12910a184ab4a896a1f482a4494ab5423b9d8b516a3ece42624f22a56c970550a44f6d1)
(br 98
(br 53
(k 8 13 0x732c49f89d244de2445892d2e1221839ad8d71adcfc5e60b295085c09748ac60a4d252209050910bca50f5484a5422b5684892925efe26aa4274d2ada5c348287a2feb1c653d21248e0b839d88d1090ba8448b542a43e02eaaa8454a5c960a8e0f5e4a74f7b0fa0c124a452f97198348492467ea92341b4c1208490ba845705adc9420b7152e7e1ceaa19cd51221195c4575b9fc15522222b7978c93446433adcfd62dd)
(k 8 11 0x4254315521288d8e0b5b20a4152916382e6eb6252268a115d6f071916abd866a0aa9adb7444882a52a1549055a86d25c9a18c948a1448ff5b129548a98c95b4386882aa4b12328bd6dbb4b14a2529ac152e082b35432514add3383746667259055c484d3c82ac71913582ae2aab746e0c11b96325c870504388b742245aca466b060a10560cd61a18244c45bbbb0608a94bc945eec719829196e8cf2e12325071b1aa4608549759a38a841a4cd1360ab5111668a514aa982b74567b))
(k 6 10 0x44b341b3354a48c9535b669ac8c88cc447b11935ab43f8f61fd4215b9f8f31935ac59a5ec99d6c489191499a9a450a462a2aa46a335b6c84162b6d20aa9999ad82dd)))))
(br 110
(br 157
(k 6 10 0x115048a7e129318a84884b542138348a7c4893eb108aa7e12935ed241636acd7198acd42a5923262ae5)
(br 69
(k 7 12 0x648d92c4aec9ca923a3f5e88e962bd9f88ab54c90d91195cac4a26a891548455225549af48a915cba0a1b2589d4c9c1adef66b1722324667ed93941ab838ac35922444663ad92c41f9fcf705f5691948a4d7b8b)
(k 8 13 0x21a58b14454a915e1ac918a109abe5c45613199787ba04629d63a2c4aec9c2495d3ac643548c92522508913ab14de24449119ae9d4c6bd0b199a12455332fa5086cdf4c63251d5bd257a0aec9728c518a548c6c923a1d4c6bd06ac547364ade1b7b2324e8d92c48ca72915e858b14bd10d648b15eea49246424632bd1cac53a949212988d940c356e9f10d5b893a32754f8a9282145594f952b76489546458d842de3a58dc57a454a913e41593611ef4123a7b81d5229fc1dc58b3f212999ca2525d62a6b2eb338691505d72f152eb3386b247ba0a4cce52667b872e5c7749c58e510965e1a72d5c488b12496e1ca5c90548e5ea22454349359154cc3261a4353b97b9b16f67b)))
(k 8 12 0x18d2ed914222a484756ce350934b24509b20fea508a9fd4a5764a2c18335cfe2a0fe509351925ee732135c55aa27ad52cb1d03ab56425ec54569428b6c8508f6285172834345c54245418486b3d884b2516d516e4b94245b661ab92122533f4242852315175326cb21828c91223aaf49f0894faddb221235522bd27c2f52e42592750f20e78d42592b717a2f55a6350964a861a04f5159fc1509d59ac16592275632429f92984eacd6486670d06bab854c26e65257309f212a92be0a6b0a8a7d4d2760b978c91d26684b261b7b3d91506b949ca3de6b090c94fa1209f8acd517057d955b2182c6676c5))))))
(br 161
(br 65
(br 97
(br 110
(br 141
(br 99
(k 8 11 0x1290fe4c9b31912d2855b0112d465098a85c702a14b6025c535132a12a28098f3198f23b6723335c0a7eab6c8d917b091b3191426c94f1ff46284b5aac04f33d03aa5b3d09acf556d98a8d91b33d84864a7b15017f034755b66321852724f671266ccf42a96e4cc552dc6f8108eb38a795f46289e4238fe14296cf56f5580a54338675b8a124eb3b648e202c0a848a92780d24d91786717c63038a84235684288d50a742ab646c85097d3a23558be8e3646cc5451e9301998232992dadd26cd)
(k 8 12 0x606ce476cc64156ad8ab0a2a53f8aed90a1c0aca1fc576c9e67a0c65c6b62aca53fb649386c9fe7301829294081233982b644fca0a26ca1b341287030922a2833d84cc46cace0fed9238932bd5a3648288914ad946ce46c95f27b082a93957e05653462d46e5d56713944d97821fee2d99ec052b1721249e324c46c9719fc645284c522d9b2c241fdb24e4d98a862d2c1446ca454a569fe1251c572ce6725e32799e898cf49c95a3646cd2e7b0903128fb3b668e2b92f194a8c54f493a2ed9049d56d9388972cb2748c660abd))
(br 85
(br 99
(k 8 12 0x8499315021522bd8c89126a998e819c4745a449aa862ad909aa65b21c543012122860210a84a7421a7150c049f2f21222a99f1c8e25b01b39154248aaaf5b1b2366328493f8aeac6c90127ed98c8bd4fe1363050b662a28603339e84f5b31d20219442a25b30d04eb653fb3c66966b06b33e7e4056b0d6276663710d6cd546c8d91bc648e21ad90d70917a64810e053f6cc64aa17a50c242862a4d4a186a32d946a5427592244cf12a48c044ccb4d23250a11b090e301509274544c89146c748aa3b010c9b984ab244fe6a99b087fa7c343493f27495648b1a53270d73f46c65b2cd)
(k 8 12 0xd94043fa241fcbe2becf19212578a5b64d623aaf4257b3d1b21b3331fd3f0513a1b29d2f95b17ce61b3090636ca749e0d6d901a4d68f295b2551016ca355e95099a7c2026d3fd9c27ed93284fb66328f8688f2046c8808631433d6cccccb9fd3f052c636458db255236b64e527a38274af52cc62ab6666958b8dc22abd04f1fece59cbf2d2bec614fd5c366642413f5b8cb64255b34916735a0a3658f0fe67d9c53167358994aa26c222a6cd6c67e3c364cf1cd9e330d9394b424a3915094c2726d9ada2c4cdb2232d9b186c9fd1620a9e9818cb653b8f1155e89d5084a87f82c64c9a66a597f51eb73d6cd5e2e470630d667cfc8ca2e4e33c1b5b265073191924646b6c8d90a16cb359f3f2032fb384fd673588c95193d9e0ad95e864994812f456db21b27f45cf46c87f1b2cf4584791656ec2d95ec162e67))
(br 69
(br 165
(k 7 13 0x22f090b942c6415ac92e50a5082ae6b8bc24b3a7e4fe5b190215732d056e4f85b4c24d649d9b0d44ca45ea32cf2324666a55d2e464b3cfca7acf0d5b89f0cab0a9f0d0d61e57215c42a7d6f19639611395063a84cf44d49d5c96e57c662ed924e1e4d91356ccf4b886ba2ab6ad2be2f01)
(br 173
(k 8 11 0x2ea466af310abcc62b0508c9ad8e1c51e0ad8298f2902f6396f19b3cfc21231e039744841663154055a149aca030922f578cc9c0ece29493d13547c1482da498dd62a06c9c62e8f2328698e232d90fd6f679fd7c23417ade2a424d90b18e36984a0b290c74696f159f89ec5494929595498ab242aa8994856a7b550fe22e58d7b9723da62b0914a2b54257c064faf115435b263884b1f3e45463b343648f05ab845d0d358a14eca49cb3c848cbe357f8cc564f23)
(k 8 13 0x6cb1c18db2678ae931254a9cf4fe57ab931254426a73da3947868cf16e4c6b2951aa2557aa9cf58f0f15f18e631b2b7232cfc185f35cfc809120b948c555a8c89fcc456ce4366329188cb3e63754a892b2e6b1396cb3e0a4545fe739f2becb86ce0efe5ff3f0f12257db21acbf3f08e2de1e2b8913f884d7c1314748fc72fc3e8e07f2fc3d9f579ec5c24f3d2b8954144a8ad82c642ff1993867d9d279fcf57a2dc5254a132d95bc144b4fe1b29929e7f5bb361a364a10f2b9183968fe808b925c996cadc969018e8cd27f3d8ae3c1fe7a2b59a17aad202b74aead8f6b)))
(br 165
(br 53
(k 8 12 0x9f8af938314d9b3cfd6f0d0da46522ab8a8c64d923a86d9c33c8e6312219e913651f3f93af44e89d10dd5821329449298cc36b64793828450c9d678688eaf1fd6e9f0d98e8aaca4587071d84894b644a55bb399463cbe21329b3a261a27c9ea3c33ec29ed9c948408dc6747ab60213a57b650f15a4e97c9c8bd3f880c9eb6122ad0794aabd9f678cc5c508a2a862e404d9202ad8e8650da4e86cadd428986842a3456ece9f19e80ab632c7)
(k 8 12 0x49c643356a3648ba2459d5e142d93356f6153cdb0d13f21ec0c5e323649ec2415e4e4b83151eb3a1e918bc64f217d545b2af2860abd10fae82f63a8c9e66a29f0d46403cc669f0f9ad5d2e464b3cfcbfa9eb3c356e15c4e9b33f1b21b3050fecdb08c5366330d9391940493a3b0914280884936b699c143fae250847b64818c95723cadd9e02798ba7c2844f91d425193c89f31d9a8994886b2421e8ec5e7a27c45ec249d129586c242bc64add2a19a192b742944814fc658a4744fd3e5ea2e4fd17849172f44c93ec78ecf45794f5fca7ace7f17abbafeb3a4c4fece49eff5b4fc64a889f5b8934cd5e59c5ba7cc7668a8abc93ad52b0d6c82464f0d1b2366ea24e955cd3d84c5c8c91963893d4493cb61a0d9254aa4cd273cdd62eb521a16b77052ce527678babe025b))
(br 173
(k 8 13 0x94a2b17cb92929319b3cfc8491510594c24564cdcb92955ecf199f91915a17b098cd642b57b0593e6c8284fd8e8bb248bc062a18e8bcfc5ec9e13af1052ff278bc8c6689f828c718f3f45e3249c82c5d1e105cba24ad1594a64e26b719fc66ce24a4a58e19d3f31e4f0924f15d7d8c564cd8a85bb361a32e89202ad8284d53f8ab1c28602325018a8c9405b317af8292550a156a7446cfd8f150c93667a8297512aaf80c5f5f3321a41482c356710992e5d1220b1722a8be5ec217a8b98e1b37f2036718e86ead3f270c9aca0a2e2abb14d9b3cfe3223245c50b1d13152ded918e8b9194e48bc54f222ac7a885cb1d1784e5c314d94f8ab8949318cc364e9fd5dfe462ab090958bc043361ab890925f1549c4cd274ac5e03610d99982bc57c062f8118e2dd7f4062e5eb662a3271731cbd5055584cf75e5b)
(k 6 9 0x1b31d1226cc667ea39231193388ce6ecf3f93af44657227c4fccc4f9cd6f0d10a3252d3643493d6cae46caf53e21a8927e8acf5422661cc98ccd931504fe2b3dd5c2425487d24d221f6750c055ac7))))))
(br 128
(br 98
(k 7 12 0x13eb73292d09e4fa855b0d1333248ac155a8c91549cc99593dc545b30599c5c45cbe12ac9414ef61464b75b22e105939ef0d0773df1b4f98872c5d9e21b8f10dc79dc10586dde9e9f2664d633174b8abcd493c3417386a964f670f71dcda24e775292e9f12e11a93dcd4b172d9172cea796718c9f56cc4729653962ecf35d2c65d2e2a9054f8a6cb5ca22ab50a4cce2b051058aa6694d84a4ab62f1b)
(br 92
(k 7 12 0x1928b3dc1ab093962e2d8c945d2c0f295568ee46d5d07f8dad4b62634b1ac24e63a2cab8a85de973398a561a0fe0ff771dd6b1b72cb445e2a53c3693b3d868a594b22d1b9ec5c5a9170d6aa845a9aa06ac666b1721a08ca262e9f6a9ae9626aa507d8bb5446844a7daa6b0546968db548d9de2e63a1a5d9e846e7a11a9ed062b172325a91756e2b3515b52e6a6ac352ad9)
(br 80
(k 8 13 0xa5cd44d67a1093ba7b172b7354ac542ad1a1359ea34d629647aab354ac348695b27a44c6e2e43456e4e56c4491b9edde67172c8155194792752c5e9645c27aa58bd2c14b3d27b158bd6e6b05035ab58e0da3585bcf52b1509d0b89d2ca97058b88bccc8a94b2708b8aa124ecbc4e9b296c14a78ab22e7a952660be368be7a17c829526d569126b86b24167a5c3c3c92b1b6389c96b2515b22e5f158680d73d99d6c828c7079416b6878b5b8964959ec6c33e724f48999d2e2ed51194b83bc151222a8b0a31b252464552a5121ab0f67d9c455294094d4651564897c65ab4963852cb44a52ea90cf82856d6ccf94822d13c752c9e1acd)
(k 7 13 0x8dc5d1908a9e445a3705a49dc86a4c3ca3222f0548abc8291249c33e4e5ae1e6b24e8b0ce96aae1a12955a5a691167763b344ce2a49ec645499b3636079a49fc8ba928b3b8a587f5587f22cef0d03aa563625556454abb58b3aac4a89ea54cd8aa531b2696b3bb1e5a11635c34226963c94b35c5d5ec922e8d894c6e5a157ada2c8bd2c4a69208b1fd12a596c6e0ae5))))
(br 134
(br 92
(k 8 13 0x22c0ff6b4a98a5b08c9ad3a2546b62a8410f45cf4d62dc464d75b03bace952d8d74b6288b67b545ce922e3290922525b5aa674b96b94919232ee47a7f1708d4f9425ba588d215561aa918c745cbf190c7a8a7e467022f41fca28d4e87516ec53553e45d56890d528942356a20b8d4697232970f17aab4490952c17b2745efe13ed5b3a24355522766226a94aa28d5097ccf8ccf4d6183aaa7e3fc649f9233bace63a4f4b14b918add8c355134b8c9ac235520fd428b0a12f64e2f433e33358baad2ad9)
(br 98
(br 165
(k 8 12 0x49e12047a7e4e23e2ed99e97413194a7e66b39338b95b4c427c77949b48993c14224b7266974f8af12759e535b13e973bb34969494c702f721225c4badcaf6c8a109143e12d515b8b93359d27b5840ad67ed94a844a7f1916a96b24b393349d67949612331d9fb660a1273bb643bafe1323714a7793a7c56e4e21f0952d9d9a2bdee5b27e1225493c5499e4e7b8995b85493cb745e462ef170c7312322d8a92ddb33f2f898afe4feb627c98e8c5f3d048b255e549948491728592ad3683fadc2126c9fd6e7ba7c3dcbe25369366cf3f0c0e3c94ddd3f2fc5d126b)
(k 7 11 0x19f0f06cc67573f0cf4712d9485457b19828a96cc9c1fd3e9989f39adc59e324667eafa4633c5f15a2263367b1856c145fe2f5f998204bf912ce71266918beb3a2427ed9829dc82a4639449d234ab24ef61099c5e8227f174a6be0afbfc9e473d2fec9915225239399b9fc64b75b))
(k 7 12 0x16b4b077ada465a67e4fd2335916cd12f1426b8a83492228ca428248c5439b3e922536196a642f84cc5434ca51211555b1d9ea166c6425a8b3ddaa2924565a992d22532d56c7bd2cd64b516891271562a31d2d94a859b0916a22caf0c72aa859a1ac20a94a2c8e114c78c91722c2f8da6b54a853a1fc63a8431d435b2621b55e18e8950a2c1accd50aae2ac9)))
(br 98
(br 140
(k 8 12 0x24f6733af4d58d5b657a5b833f376793cfc4f97a365910bf150be27f2520b27b3a26c60b725c77cb889b3cfc2f444c5e4e1b29511aae89f5557b059fe6c5e89aa5484dfd3e0a91df2f278bc8cb75b2ee25c829279192f495483cb6493c157a42424e776c9e42af5b93c162e4b43c9444ab24cd07724e7e1dece4fc1de7e899389fd6c4d67e950be798bb644d5238b844c5e4e167a4a4c938be526cf5b9fc14b62ff2322e5f1aa891238b848d4433d1f17938bd2a3b1127548915eda67f0527e918b745cbe2f53f0bf1744b64d74b0d5415124b9050eead850d55269f9f85ba8e9f0b53b9635b8775497c5260a979a87726a9fa5c2053f4493d28b646c9420ad3bd9d272ee9748c157b1b)
(k 7 10 0x22ec9192592120675ec260a8919213e7384ab48285ec8e1219305424544598292384e5d124267a5b0594d4c98293d20a9aa7c878226935182aa42ca8912a0ef97a4889063cba5f229121ea182af6131b))
(k 7 10 0x3b86b9fc540a13caf62ad508ec5d6a2b69f6a857089389fc25a74ab5e863ead83123b29659685f9aaf48bb54d60714f87f55af427d6a27daa22e146369d0893faad7a5d13f46845c5daa17cb8a242f95528a7452ca29f296ab5e9ae7a0ae46cd42866b152969e8ab48902bd12e5491725ccf50b552ad9)))))
(br 129
(br 110
(br 85
(br 138
(br 99
(k 7 11 0x66a733528e9cd044e497a66b24bc812aa334fe4994f1465fa3a6682264918ec249ca3aaa91d23b31b5853e82cdcd498c74aa245318493123aa0cf636d90913353205d488237412ea44244ba66a64ff3d8eb4410d0e6686f519253196924acd3f825a68a559e6927c42a629cd0632c9)
(br 67
(k 7 11 0x595ab55c2face27e911b28dd5836922bd3244ed5c70ebe15e91237560af8e91d21e7c28b199ceded767cb9ac23367668489c57a930d909b31388b3e6e32154669c526234c992d65ed62b3811924dcdc64be4d4226d2af2745ea8238ad48747)
(k 8 15 0x8f0ff9711a3467ba31859ea662338d5a44b6d363d19811922749e9fda37d1053fd9c8cb373f6b0cd5c9922d5196893a1a2af4499719a8f6ceac688d198905336339b09ae251d2df419e88c9a367cd836da5331a2b52742bda2891414c53347b67579301566b19668ad28319648912d456a339b1225a85d3fdad7a5f04ad9e6269459e72969b63257c8c9a367cd8692cb050af4a99b41b5b3c11d9e34411d5a68b260a23ad10abc757251c9f091214fe1ace31d5e85c688849fc8dd1d7a1233f46d72479ec5c678d13260a5acb5e3d5f9e89cb3c67a444f4d68299a7f1226689a9b49aa62916792f1ac64c14cdb34ff690a79a30598ccc11a9eaf52a8284f7033566b668e19a3359eb920a4151d6697220a7f5eb44a28097374525a6d2628ca459e16998c14cd3fb24a09054f67217a9598b66ce67)))
(br 108
(k 8 14 0x13d414a0a0b1b068d1e7218f51998389528728e6205d4287f52ae44e60abd0218cabd334d619aa957d268737f571a3b196722cc0959689350d1669755ce4e8363d58aab45994e4c9a9e666c7418dd1c688429ac8da125d5c8ace44b3b45315ec5c2831ba385558d092cf51b59091092ab4411d4f66acf41afb1e7b1d2d61725eeacceab8c08ceb5d8e8e4fc9fae452d3fc89a2bd8b94532e33a158e2e252cc2cf6cabd302a2b24cd946a59452d67b1d11d4891d11d23765544d6915ec16720879ea7ca8a3646cd246e7b650691052a12a22d9541b3a96c92a25a8751925ca1443ad6eb1d98957302438b8a836346e7a82d1c33e971719a2373d11acdcb8c4cf49edf418d1acdc0b1e6b19)
(k 7 12 0x232cd13227c319a28d8cb1c0fe33b1e3a0c764c353b330c98b8c714131c4c541a7d1d932d86847272671472393362c6d338cd18d8ec906b2567219cc7a8811d73392556ad18e827ad148abca0a740bab59e9a51b42d6ce2760a66eac4167296dae8e4709d192cd0cd66e4a416728ea46ce0c936a550520b69a399c9689d2692d18c4d64827662546729568b1e32cf)))
(br 141
(k 7 11 0x131848a39926308eaf6129333882c245e9266b4bb1482849b467a09343a0a9ea44b90d625d26d15e8489ad931513da982e5155ecf4c61195eb64849672cead6493d27b4f09a31d9d7b15438a923210f196caf526c7)
(br 165
(k 8 13 0x42453cb3a1c5d4f2c76c8c519e63ddc6c97767d9ea23445f0e1e3eb34f31c1d6eb579995131e258c73905cd44b5043efece62c358afcfd9e2f3967b44aba2f0919e505090a0e3eeb31ab8a0b3e2e2a36f17a6b63b667b1d064a12c52ae2f58e544a78a8d3d8f772e298d5d3ed98e8326ef330afabd92f796c346a89328c2e66240a7c51848a4d5e22e8f4f9ac8b9570c7cc6a3774b92d8a0aebd0c6544795eb1ca88c7bb8930668b17a4bab8aba3e2e9f6c8af1725ac631b24d59b754fc24c8731ecf2d568246723389ca3a9143d9d5e6b02e4af51bf94511d578afb2f0c25b65b5e7c8ee8ca0aa24152db2e6ece28c2d6ea2053a87057bf91e97ab85ad9c23f1f3509d2beca2ca1ab81b5e3cb2e2e7b398b92d9f19)
(br 69
(k 7 11 0xd9172119cbb657aa30fe465465cb3c67c5c465b2358711725798d9e9708acc592f71424657213cf7066ae44c60abd8a9ef9b05c93d4157b159891592d4d3e5a49125c92bdd5f5b17213d8b92e9f6c83348e4b93d8bae49eaf4a32d24884f53e6d4babe2a2e48c9723385c8c715173194bcc4868978ccb59f6b)
(br 173
(k 7 11 0x8aa54b39b28709521d7a932120beb653d98af44f66a17b3d98ae62a1c420b09cba2484cf64a2054109347c3c4c5055e8cd5c85ec14cd6c892a042bcc58b9b8ca7c4952e1178accc2862e87cc4bb97750517d7a1f254f88ca5d1721ccd08ab26eef757825d5a57b3c45caf13ec78accc17d5eabc9ea7e2a12ead17aaf43e3331b58c72324fab48c843aa58e4faf45e8bd848bd68abd266b)
(k 8 11 0x57c5eb1d17998af1475ec265f152be2a2bd848af688244aebd6288ba7db31d0cf8b97351e124f52d17a5193ed98e856ae451e82cf1464f95e68851d9d5ac912db391d6467a15f7d689394775e175911a256d946ca7ee6bd8acc4628c9639092ced94b4449a3155e89cdc4bbacf4112f2facf7318ed15cc342f53d2f8bd19715162d1c915e95d2e1226a9312458abd1398ab255e28f7f0c92f44bb16622e4c587e5d3e364a0c550d0975186957d94b38693568f2d17221e975696757ce59f19))))))
(br 104
(br 134
(br 85
(k 8 12 0x23ad91b225377db93da5b567f056ca54a5062a2957a9320acf11e62c98a534b08fcdcfe662246d21e20b1d6c90c549150a548af4e293b3a1c232d927b1523a226534b20a225b3abb39515fe662523362b772620dd137f1418a89f9131d4a6962533f0b5246528945757674984756a7917723ba311b895ac159eb70b1ca494929b4a245a929b3cc515d58146973113b152a221d3a8999834ad73d67b1cbaaa2bf8a0d9cfe59d7f278cc92f23ec7a33877f3384c53a09d3a9fc8f8ae7ccf23847acf9f13a535316ce8d0e5453120acf2d22cf694399a087b1e8d5582ca49792fb3c5410f29b399e5650598c673612f8a94a67131454da44866c548a9b42ca94ce30ab3e8d7f63e4c949192269a13b1d10f29528994745c9fc9cc6662505198a90c2d46782b3f5747)
(k 8 12 0x12deeaf1533b843e2b2f2febb98ede1e50567929415eeb728e455774b86ac3c43b258e25cb90949deeeb3b564bc3bddede59d9eb745dac5ad0e498f72ae416ee7722a41498a2a79ba9ef7f1159293924e521446d8cd9d6e2e433ece4b9eeaf07bc56623de4a0cd416cf6b94add16324931aa64926af093928d994b3cd75b25220a35c76661336492cee06b6494b29b38c97b854b1494b258e23ad93dc999ee2945feef333dcc65dd33b585fe3a509b4974996c2e29f9b494a24ee365292535b2a294ccefe0da20a9344ca6ce7b92d6f4b))
(br 140
(k 8 11 0x19ea695baf97d2d6add7e733d036aad7a15b92a5c64cc58a5dd651674ab24d58ac2427eab11d9fadcda2dd2e12635d2c4bc6c668912624ba5a36b7628b72ac2f456d056e322d190d57298a9310e22bd5b2929a2ae4b5108b5e95a22cab5fe631527e98850abcb725377bf8579422b457c752767d18a391c11e7e0971d57add56b567c1414298944ad866c6d2633494c1552415426d11643a0a975b8691734123a2f62a510b5d1846d9ab59488299b298a894a342e4d629fa349c767e4543a82dcbb3d21d6b1d989b5564fd6511655c545ac14415562d425a744fcd6ad167238912758e2d56eaba5c759ed9)
(k 8 12 0xba855cf63a087adeb73da094172c54728b2cbcf78aa970923a4541a62aad3591612ec53242462acf0f78aa2c123518ed2d5e395411931516b8ac3c123518ed2c8e8634bcf7089b78fe67dad5b8aa2d6e2d4a8c745baa25948984ca44752a45e8a0798eadcd18892eb654f713175ab3c5aa924f4cf27a6788f1719cd1837212478b96533e6cfe25ec90d1daf2f0f312a48cdd5d61d1c756f1555c145c8973dd5e43c246de67c156e10fa0cf41675be6e82e5424668964991667c16b64241ac59e129362c14c702d72ee5a09156482b98cb3a4c6696a2a2b7dde12c582ade3607f97c54448b7ab9090b5b3cfc43a945a951b3846aa56e89948b70ce5ba948d030dd420da56eb567c155725)))
(br 134
(br 98
(k 8 11 0x13e17564ead0f51d1c212d51195e95c6ab3c6aafe9fa3a5cc710f32498c656e3dc4244f8cdfc67e0a2a305bb9ee774f820b294fa5c63dac17cafca5318ca4cd75b146475195b9354a44a6ef333dd3e4c43b9192331d5bddc334ee2e6775bcced614a194f74badc15c988beee13196dde667ba7cc61b21237f23a5f8cadcbb909aba7d260c924d2e7babc0b9bfddd2e7ba7c2a99a244bbcc57a6ab1cd64640cdbba7cee7b847653671221e542a8ddd6e890f75783bd5cf74f86cc752f07bea55a414f7c29058cddd6f3111d98894a7eb67b8465227930a4755a416325f0d67ba7c4a6664cceeafbba5c974b)
(br 92
(k 8 14 0x97dbd7f06cd64cd67ddc1b29767d5c2632d4a592f704259315366debf8b7099365295bdbccfbb894b5ed5adccfb38cd28c4bb3e8e10e51d9c0aea38a811e2a9f33d9a1fc9f09796b3dab4704559aad2828964b1cd76b26294a1e59d0f358a0c9464ca70a2634143d299e851dab3d28eafa52cd0d94f827ceb150cd4fb64360369509f94b35179b07751d3e36466a2c94a73775bdae335b1552d59a27ecd4e85aa66c918564ca5ee2f44c53eb50669deef292ae0c66b639aa2ca56ee35729e129ad96cef774f88912e2af35989fc1e6ee08735cdd6d6f196cd2c3f947069a0ab45b8d191e8ec59fc96a521b6325a4d59fd0f1ab3fa1f673384d683195bb3d9a204569318ed2c2d64f4ad3ccc63b0f11511db3adcfe11a66add9e1654766254653672c64c7573da3c65b2ab)
(k 8 12 0x3cadc465b2d51b27b84092950aae7ba7c94add12cd12eab88725c2dd9a89948772dc94d5db2c90bbc659e51ebe20abd33526364cd05f55d67948bba5db2c91b221e8cb64c6c7a5864897b244548ecda3a7c325774bb3c475b24b4af8d93aca494894b36825057398c5592c7b59ac1e5b209f988a31224f4f2b78cb657a1ee9f41428cee56d3e364a0c556f196692d13e5bb3451a74978506d72f848a125e2dcfe51d059b1523a28e5252e62d964a2c1562a8284f52963b3c27e6aa0c55324a494949a0c56121339fa624b5132903fd1e5e0ea3fd059b150ce5b92d4a494a8e672dc286524cd15554b1a5a6ba0b1d9acf649494c429375b2cd4a399251ca3b266213da3eacb2d2e6b1904559a9f64831d0f672cb3d1224fb36324fc4fcc6972908c9915ecfd222cb3d1939ec64ba8c79e8abdd6674b98c75b2ab)))
(br 98
(k 8 13 0x1053dc96a9a7c19784c153e894f45490544905569266b0a8b260a25424d2e1273f5b89f645422dcaee342257b69a8c16131b00bd98c154657a392909fc16e7318b8a313d96b544fb6416998ddf87054b86c8a8d549fafec982adc2b9294c4cdc273e4fd0927a7c8b8bfa7d2eb58cf27d266bad92d4d53110945ccd4f85a97ccd2ca915b85fe635159d5745cd62125dee335142b48b75dea32915e5b8ade6eae13f5bbbcc4970509fad84a53e4fd315bdbed62e4b7044ddd3f6f318bf8beb74984baf4142cd3b97526a98c26ae8ba7c9a8979483cdde62b725825d7a4b17f2ff774ba2e9f0c6354bd49b1cd6d9a5824d433d17aafa629ac24252cd51c4a6fec74f8509e4cd5bb64649aa2b67716a4492f474f8a105b48d44508aca86c3352aa57ec7295bc163719)
(k 8 12 0x59d3d2ce5468f2d0cd0ea874f892ad69f35d6c258b73184d59b9bad8a8d1d39b5a2c337474f8431fd6f1b0506be9528367096dad46d509f2bead957419ab362b0906a9655ed9c1a6cb311565694666ca62a14635dac21487b38cf66aac6793fa88bd4fc5ab3e525bc67a745597a85067dd6e25c6deb598d2e3a10e8dab69f33c4f96e0954fe6eb62dd577516a6acab8795d6eecfb285e9572af758ecc43c94fba8b51dd4fbbb3ede09fb889f98e6eb74b9a82dd16cf0b74286aadc9fada3663d5f45e964b0b78d86b0bd989fc4eabe55d1747b3e966305bd7d161655e9ab17358cf45e976b09aab498ad49a8b8cc56a5d8e93f2969ab3d15468544d73f45443a3a426cb315eaae7ad9)))))
(br 141
(br 110
(br 142
(k 8 15 0x549338288299aa9345272922a14f2b5b287b38b3a7e6389faf4c743b6697310715e8b522f61b2844b441ada373117b9af62a51463e048bc245e917b9b452622cc7052a0a7f5b9471bf5bd2c6fea373089a8c14c65f4a5c9cb999c9e4e53152d8f670c7a0cd419ab9d9cce2a2c1d9d0e133514c56e2ce670d6b714bb3a1d7a2a37316735c9c5de9e151b9efeceb768849ddc2cfab238912fe0d8f3f177b98bd12298ddc98dceca181a5ce531b3c5db33d2c2448b9cf54f1b2a7b267e514af24eaf93db3b662e19b270b58ba92930e644816e8949cd767b9927a4abc2948a9ac0bb3d52c156e5c4b9a4f6716753d6f3f66b65a225a9ed9c6692a31885265538327e0d99fa9261af91514ba4a1493cb421431c5522d9b3eac4c8d94fe9e25367308a9132d99ea4d8f01)
(br 70
(k 7 11 0xd9161545b2bd10522f416cc54555399f8bfaef8118e5ed9431eab738bc248a863a0a4e67b3f84c9463863a8ea90c72a526cd9484cb1c5caf62a4a4a691551652c71056894b2529cc157a33494d154d63d242cac7b183368eb912291b1caa09182d84a2b457b3529a948b096152f03359ccfdb3191b20d9338d95bcfc6cb459b01)
(br 160
(k 7 9 0x669491fda3270af688fe4d46c94f49b456e630cd23a4e5ba6a19cb768a2c1b33d27b151b3056894b22a456e663d7357975425156ccf5931722a8c8aa9852780824fabbaacb01a584a5266cc6424f65a4c059a365011014297f49d74b986cb262a3644a72e9384c5c8ccd67ac7)
(br 52
(k 8 14 0x525a24658e93117848948a6a558f6728e4598f3519226a919ccfe32d92529a89ad9cb745a2e4c6721a38ccd529a3866d7c5e93dc09a34764c543459a53cd145d922544ab2444c558f010d92538f5b8a6a52b70fe4999ece0fe33527671b28aade6a4142f66ad90feb745827acd4999c3360227acd498730dc5f35ade7e06ca4632849298094d050c0509a2ca53535cf427a6b28f7d5c59227b01a6a6a951290a994b66324a602cd638a6901ad8c9272bd17b730dc3f8bec735cf48a8c980a54406e6405b24e49cb657b058bddc4d46c96e8b129364c980cfd528b90922e2c31782a32d91274aa0b155e93d12b1522a0c24f69e089c0b26f3676cc649ea5a938a91d48594c058f65)
(k 6 9 0xa904067f0554b34365162b6b399c1ae8a6cade7ec90a922e2d50e8994905465b24162abd27a255b22133d508953e812d80d9d032915244a2a185b2bd43864c242549ea7ea164c059ac7)))))
(br 104
(k 8 12 0xada3b3d09f9ea2b0922a2dc16aa5b393f5ba669382c9427c45adcc76c8bd116c4949a092731d3ed98a84fc541567a1e62a4d49497b1566b64a208d9fca482a83151054a67a58d474fd71a6894cf4a3ae34dc49475542ab89a697b3d246a6c151a20b49a0b64db190c9829278a8c727a82c5d4f125468b713f5ad2e3b672ce47a7244d25261933327245d3f5a9b48293a45d6a8927a49a955e534a5093b349ec5e83150a0adcb245eee14ab52ce9fb364f0519a11b178291509310e0b3f9384169b7120b670438291731e973f9ec75b301)
(k 8 12 0xcd0a6cb4656ce59d1f155e88aca4334aaaf4d74d9f8691528d6549f9314fc860d660c869fcaa1c4f8952820cd2191d3f8d2c2bd8ad1c27e8d5eade6ad914d12b15132438d227f71527571d56849e971d1999e8b9cf54b8ec5d7209d063c648e5ba562a13f3f45e0aa1035767c191e4e06f2162b49085a0a3ad98b8364a13597c8e91d6c9428714d12b319688708593a562a6963ab59211d6c8339b5421b4307592395b0ad239acdb274fcfc3188523ad99f8c919240cb4255933f0c96c84a984d3498a93f15a8107124f498a8359a423a7e7ec950b1d9b01)))
(br 85
(br 110
(br 138
(k 7 13 0x13f505b33d0bd8498342575a48811595ea44d19fc64c485ed66321898c9590c78cd97226948894c344fd25426886aeaf0d45e82c925e282d96393f1b267b1d4633c890c751d046ca3516505171a293c36d65bc4f58e8b91d9718e27a2eb7552eeab9ab9a831d178b16fcb959abeae7e67c8b8bce4565b26053917368d467f1d)
(br 103
(k 7 11 0x48b65931722f65234688d9648cd252a6a0ad9b891a3641b269c4b264e20ad912a82aca6914b9aa3463a2f419cc6455c414cd19a5dc4c9c6c949669a6caa09411b28daac3422ccbcfd6e3064793842b24d105f5189166b658f1d)
(br 108
(k 8 12 0x28ca4ae34b29296c7414baacfc93a2e11a919fce57a45c584d24fcfd925bd35091127d5b46b22dcc704735c9ea33f8ecf4828c7ae91d4145baf4c7a48c94154b8b95b18e5f0d114b239ad3f7f18e254a36691d5fe9749296bfc5e4e624bd4a4c48814fb249a85fc588ba7aee5dd3f712ae28ca965cd62afab52d2632eb7296c7b7c767e2973545cd5dac2f4a5c755ed135645ed65dc9ab128d2aea8c767e5f2eaa894631d1627eb7d5e5e73190688e29f4feae08f654764e23aaa97caba4fab3f84fe3bab08491b55b2a3b4b49863a7cbb93e31c4fcbf278ed4427d3f52eae0fe8b4fd6e13c7f1574b53fd590d8e5849f8bf1d5fe4f65c184722f7f0344869fbfc9eb70d)
(k 6 9 0x57c640bd82cfe12516322ae2f6feaac244f89f1fc6ba5cb61a1a23455ecd13f93917a088ba1423abd3ec90cd428669470950b1d3a109689099ceac2f6ae2f62e63d2d2729))))
(br 104
(k 8 13 0x426e24999f051514a67e18f650b8d975757456132527e4fc8610e2a51457ad51567834a5e6d26a82a5e438490518e5fe96930c7dfe966b0b75e8ad16ebda59712973f18e5fe9613f7fadcd59a5123aa591d82b3ca2a2a09fbfd6f3e53d7fc184fd8e8b19f9327e63a4fab9e845a345fcba9f02bb7fd5c9d3e65e7f1d8292753c4f96e04766a7e4f7fa590db31910f2d4898a893a1d3a16a4eca4d5c555e18fc8c9d572ae05bd969757d1d3c939160eb274fdfdb249c93884a26522ff276cd2c0436c8439fa1eae27c8f25209f21d95b37f93eacd62eec745c939168f24e2af099491722e19a4393a7db37fad97f06cc758e4fc4fdb31d21eac4fcaac265259463c75b34b4986caa31d27e8ba4f3d11d22f895ac159f0d)
(k 8 13 0x15527ec911dab89f9385ba2c412a69255c11d21af516b79a89ace42f6aa8d0d69f15f53c911975bdbee22d4bda8c767e0b2ce57b3d8bb648a92619e93ca44cc5542142aac561212da0c54bd0a0a76520a3358a33fc262a146c767a85924fc56d8f2916e1cc28d425f63b24968919faf418e61b083fab6c7bb8b0e345ec3d2d094a471b3fb29a40be4fd22bd06128712b2b1eaa0bebdbfa346686b4395b29e7f63a7c60c49e45499f89127ea2d65319ec75b22552f1fcad8d62aa8b3f99ecd2e227eadaf6aa34852e7e45d551a2ff2712723d6c10d0e15257d2c8e6b1fd3e27e4fea35727f278eb65730d)))
(br 165
(k 8 12 0x11d9f98e252cd0eb1d4f89721c351fc4b97f17d6e6b5e84fcd53f45daad922e177a8d267e0f223abb9dea3830ee5dd4f2b977b78d73f6c8ae917b28bbd248eaef3f45ea38384b1413ac99482bb1c4fa4e8b92c8b92e6b6c80754fa259b2913f8e95527f1d5e830709abd3c93dfd3e6ab65722dc1de4e364c29f1511235d6a929123198288e82ebfc9db25712dabdbc4a45ff07274f847e0e2e4b1294f84fe0e4e0bf838b9ad8b0d0d99a83647e6b1b2306d92dd3e7e21ad921a5c88eb65295ba2c424e22e296c36524649a97d16e8b86d3db29fab9494342ff0dc1a7c4671a544d98e99f3f93816eb9a795c5f1b204fb65734f2b96d8edd)
(k 8 12 0xcb96f490b717db33f1ab1724e2de9227d7749e7e05e96e8b9717f82c9c5ccbf3f8bb142128a8bc4673f491b25ecfd6edd172426fe1ba5f9f89f9386cae43271e1ab8f2fafec533e2f0d0c727f6b8489f89f90d7ab717ac709fb34218a2bd5bdadb2077c1b248a84695db2c722e63dac4262a2ff096c9153658e454cd93866ca4c1a4e31d9a6ac548498e8bb66d6b98686c886b653d2b89690d6c8b6570d9868d91fccf5e8fe9eb703656eb92b85733cbec7192f7197434449194345e434af7f16f868db95e7f4f5b85b95c2f11a5f63dadba8b))))))
(br 97
(br 110
(br 139
(br 69
(br 140
(k 7 11 0x9d0669fccf33aac87947488a3a03393fac44ea146099e123191abd1c597573d9ca4455e8ec158af40ae91589471acbda962a95e02af13d9888e8af4b09e2be713391d67aac8ea5e7e163311622af83a5cd61e28f5707fb1eac4d562322c1ac4cdabdecb1b0660e3a0ab95ca2b12ad9f4b06497b3d4a875256ca1ac4b956cf82e2e72d9)
(k 8 10 0x3659b0d1013643099eab202af4a8938ab0182d843c8af5891541494a0a3659b0dc2835c3c1b367d591f2e8916215e6321e51d5baf9fe2a4a43f99a0febd58c564a15c2c66a55296af80ab48aa628495e21e551c48a87f84af4454a5c04da15d22afc09390af58c743895f0113a80c26ca52cbd1012b709a5a6a5529633d562392e7107924562246127fab87305e9f26a64a124d60a51467aae3a7112e87a3660ccfa58cf5598cad855cbf8b878a515c9ca1280a3a47a598f115c485d2885d2591c67559fdb33d))
(br 85
(k 8 12 0x67c1467dcc6684c91ad9829941b3851b89cb660a8909ea85013a9124650509e2f19b4709a1791333091339adb29f0ce366123040fe2a9764b1528493b656210a6c909214d9b9994174a18a92728602ad66a04488915090a435191233f42428f894890b1b6c848a845a927464239d522d90aa851b8b1214d94b8808ea530a63644f470364ca75198c7330aa4f4e21b9ad5e95084cf62a4c44743f89e966b075488755792e951220ff1960c15b2304d91474cd8211b3d6cc749487f989313667b150fe6256a4893f0ce3a8b19fecf396cc6562bd)
(k 8 12 0xb12024067a4055b330a19391519b09bdc8c4255a142ad15b193c8dfb65770d927d5c17885284af5b056c06af330ce19d5a232815aa4d3e3650921219e9109f6cb0632790d9b08d960c157a13f94848af4af9cc744e6528ec243655e366e60c536522af328998d9c2ae449cdaaf44c34578af9e88124ca12bd5b0119e2449d5895e0796cac4ad40815c4f6cae53e2c44e5222bdb275212578b1424d93c85889c4f6728499c67675ec64d74b050a2431ab59a36452d0f8ea0293589493649ecfc2b6023250a1fd266ce3431501ba9278295a02fb2693b3c3e7a3b4a856ac52911d58cc48e91d98a5223b0f6c89cd2d0f84cf57b1b)))
(br 134
(k 8 12 0x46436ca4b98b4ca69633cde56ccf55c146795b33d56cd11635c3c0c644aae660cdbd98d3f21e8bcba5c0d9668ce13eac097319959b7b558270a532a3251a2e1f471b2424ac887d36a2d944860b1eada7c4cd3ecd266a3b098356e32232232a337dcc414b928c4f0f27e4fc8c91d6c63c8edcf0616457d846cdccca2855b23b3f18c4e84e518bd33a7d1227c4c848a7d72c505c94f06adb66334b3584b4af80d8466b3687866947299185c9aca319a51d8501a5a2443d238a99f194582bdb26b33c475476c99f730c8964369c5b225a57c0432652d9b085463ad9b99942668e3f85ea14b3a04af2131d6c8d967c64b393f1b894b0436b660a2a2b92663fb24a113e3751a255727)
(br 94
(br 140
(k 8 13 0xa4ded314f4d900965f174ff7b13ac412ad9b3c6c305b24f85c92b7b3645677e0b9bdcd70665d832fac51616216339afa2e7e013e2496565352ba172b1bdd5d170fa395c1560ec1237113a2e1f7b58827bab13513d1d628b13d3c891828d92446c8c7cf5238928e22cfeb958c6c3987313d58a2d1baf858ad4ad99e91a5867a2cde1054f46635b65573fb399c13526b4714b5ecf2454ab572bac5164d45c92347048c14454fe67ddf1e6321e8b8d9572368e82584b2aac6725708b8e8910a595496b19cb3e7e971af2c4de878a3b649ca8eb157923246cf1232792345ac53227d1b28e4f9ad8a2ac23a912ad16b10c1a694594d9c4a491a1f152475b45822e2a60ac55759116165c1c76a34ba493d13148eac58eb35b2e6a588bc7b3c36756ad8992b59e6711d4e4de2d71da595e7f27)
(k 8 12 0xb1354912369fc542c63b291278d8559175924e9cac62a2d64fe72912b29cac42ad4b25e7f518eb645ad3f9388da7f1d2a2173d59ad5b5467f2748846927b1a733f50c242ea7f04a79588911533fac62a4544751a22c8aaac06b1608a2a735f183050b19fc565220a8d15b28eb29ec5421f3d8db16132524e4e52349d2224eb160858c6c8d94b3f99f6714b2bd5c13d3fac61f478e8a9a7f9708ec6f2e5317b4592f5703c9fcbacd61f470ab43d5b278a851db2631478a90f6c9fcb090f9eb161331))
(k 7 10 0x87d2c22a4e5018cc14aa2c4fe8b1ab45a36364ab1678cc6c8f472328791955857c6636971833582aa2c2663a8cd2eaea3891a2c848ab8c926232ab3599c8c89d45825d2c6caaeb6292691298aa8415e9628cb199d56d935c9e7e9f))))
(br 128
(br 139
(k 8 13 0x22dab4b13d8aa962acb083b92e7b4b5a91513536904a5a246acf61e2ad1d11d12f35a5b5632d90999dccf19e6ba58288dab519e254b199a53618db1443e364144092c6ba5822a84a04fe31bab33881109409fc8ecd55809ca24f2cd8299233c64a2c849161fd9e3349ac15824babd2cee20b1b326a4c3c3051a0c1ab92d6b4b49882c6c6084b1126b6690532516126c119d2d5ead10d3685545484915ad91c56e7a42632970b1bdc3d160b192b148d0a2ad11c9ea5c5255a9ec3e363144484d69b19225022d411ac156d646792e55119238c1464aa19d1a893b92c9e895040a8daa12b1966ce59e19a6a95451a35126b2b626b3d2a8e224e9cb5433e4e33e72cd8ca2e9619ecd0ce998cd8c91c6c8a566a32711464659a60a3556a1)
(k 7 10 0x14b2ac49aaea3c3c55e2aa595608a934ae4ba2cab87a541b2ab19a9695f18296d2cd677bb896af6aba385ae5b6712d15b7b459ab25d57478785094582d6c19a7764a5b9b0b3c144e1aa8286bd5a85170f09f19aad448ad608415838356d1643c19d3d5088912d94b055b0535d2c2d5b2334530c146a2542334c919a1b5832d037b0420a6f30b348ea156aae4f0d))
(br 134
(k 8 12 0x5f50c55091564a4cf56c5f5084a4aaa184856e0a6f0d252a84149949a41fe9242a059eab60b34969492bca1668319ac8b4e89551c91d6c3f95e465428b29250aae2ac90ee5097b24ead96b519accf6a82d5471722c4284ba044662e4baf5460914b9198bcd4408eabd4aaac3053a57c938c18cd2c8bc3d4208ca147f468512257b27296296bd2563317559adb2b9096ccceeb38b90c999d6cad95f5de669748e2e20b5b2b73119a13e87b64c938a264e267732f7232e6878ef6706689e1f470a105cc65466fb981cd3e56a8646335671b29f87c9c22f33af849eff7b91d6c5ca5a60e7e56e463250f35677b390515b48a84adc8c415426d13e234e25ca264e324364db4d08eb660a1b32964cfc4694252593238bd2cd6c5)
(k 8 13 0x424998de91c143244f90f0b4a450fcba5d7b0982c6c051af517156a8ab01d49a46c552b351563066788155ad63a27a8b29a9ea3b4b6ac5c0ef4b3595f1170f0be3549d4499f4b3c917015d0a6758a2d2e5249e8b127d6703d1c488a38b91558cce6b2be8ea6a16315a49358b9fd56bd6c86c92782af46c8a8c8c5c93e5ed6e13171271466f13f2e64f235e81055ec26ae938564cd8bc26f723ad8939129f0d99f8d919eceab844b644ac164ebd2924895b9382e64e896c856e4e8919b27eb72384c5e966b097488971d891cfd3e13a790a5a4651123a8a84bba5d23055ec6d8b19))))
(br 129
(br 85
(br 110
(br 139
(k 8 13 0x59c6099f051b220ab16099f730091b4af4ff1558a0aad1651b3670d9b9afb758e82aac446cff678a8424fe2c5536582b442c60a24c68b34a085a5a341b18304b268d0672b18ac944889cb657a365a219f310b533562236b567b44344becc4ab98ba5d06ea65c2d6beb5d65319f96559e36d98e8692d29caf45e824512bd9cae4099bec767211d38abd1ba0b442eb3146e8e625594167255d5f5ad1b8eb662a11d3faf428268ae4bd8eb66133d2725a8b51ab3fa457a0c4b527d9a0b52c6cd9ada4afac75d08b5e90560ce68e152b119d6507f0a3d24ce9158a2c2c6e22c6728ecfd9e2c4ba93f3517a19e69245633917a66c741174b9a96723a1166958dd66233cc7a0b633043071b759cd945893e4d55a1059faf445ac67227f5f55d6b19ec5d2e3b3d1059a836af4b920ac12ce82d8e7220b390b141673638ed1db319)
(br 163
(br 140
(k 8 11 0x13d5cd04968a09d4a0a666acd0756695782b042e4da3a8b9624d210eb93051a2253ebd1522a49145896aa40ea4343ad4e21fc3f9543faa438ad5a2123571312368238a1d8220b3b4b44f84745cd59ab126a506ce11b43af67a21248b060a05757367b2ce45067b35af93920b35a489ed8d5113d2c572416a22d4b130b0560ce63ad9122b8a5a282cd8d8b904b1526c8ccd248ac52e13566ae42a4d201d92c4db4a2d225c53d6cac4cecf)
(k 8 12 0x1091522cf756c8b1678589fd5a33cd916ab113955d627f688d9b59572ea368cf9caa37d0da5d6aea8dcef615fcfdd4d9061673a36cd8c665b284a731b9ec7423b39688b91639cc74be8a0df6c71b6c858ed71d848b38cf4aa0a5943ad0482a936b5ed2e356c9c14953398c678cf338bab3c578ce17af67a26ac1329c45a458cb74665e6625ab125f3e068a8247ba82f4d1c9dd4ceb1bd9fe63150b967882ce4449394c5a39b14666dedb233e5a262bd26656663411b232cd62b0d))
(br 171
(k 7 12 0x48aeb1d23ad90adbac54546328e8afc75b24752558c4b8ae2ca882a84e6b38f5d716bd8a819c742c63acd90d090434263bbf6c9fc4885ab44c10a35c98227f8b35b663a3049c92e2b330de021c767a6b5c8b1c544e497190a9258d60de154d6a9489731d58b3c11d5491d6ca2a43c591918254a7b1d1823a95a1842a2555ea8d3d8eb64b1a72304aa4e51d38c552687)
(k 8 13 0x2be8e8fe912e42fb5f8e92a4760ad130431e7f9893d05557d226b8c8475526b6091d2d49ca3b1568ac498a6657c9a95f9c9ae320b938ac427b6b19abe7f03053d3186e304b921daefeaf9ae3ad923a4a94613f46e3a6b5c82189647446cd319af9fc15325af84c6f71dbf9ad62cf27228adbc751b9e82bd7a60ce46ded71d58e2a0918c86e46c873958db2494d9457560c18cac4751b22aab4a58a3146d9cd89eb649e946711b2a9dfc75265040b99cc6682d91b246522b11a2273718c91d9e88eac48291d58af4bdb362a5944649ec757a5cce42f71d58cc5b24943367b19082ce632d9d59fc23ad13367a19ad123ac18a91917a46583392625f67b1d6ca4c2828e9ac8cb357266c2f67f9cc54568d928a7f292afa4673191a254827f316ce6ee22467b1d58b3ccf67))))
(br 104
(k 8 11 0x1731d0b13fa93414244542c63aa94ac145fc34ac434b3c5899e6ac54a4d0f670d65899e2c4588b1cdccc9343d5ca89655459f1782c9428e5ea5d15588cf0cf8ee4467867c77229502b62ab194d245899f25828cd22abd19f7f0b1bfa544559b49040d042bf395e87556ac62a2caad3349ea96b58eae5b319266182d933e3a4144168e670b4ad60a9705a60b4716b67b6a1e520fe2831535cf48a9153f93d6790f670d64cd0f5709eb3e3a46541948c6d062b475c867c144cccfcdd5c67854a4d1543d9e4b0d)
(k 8 12 0x5cceb41c0858a7ed335a3c545e8b2ac423673418a9358b8668dc2a46e21a1c4f55a97cb8476631722a4296a973f89cc54aba5c1d4b58ec5d9e15d56a931512915ab0a1258d61a0cd62acd11a94963a0939af929a48b52163b6706916339afa3b3da3b648c91a2f4c18ea924a8cf36494a828ec6487127572321824b4cecf5a44f97326b7ba0c5692364a0c552b47668a0c642b68228347339fc1d51d218fe1fc464ff4733b3c8c8a3c666a2b42b51a51d3f199484290f67266296852d52f5709ecc61e4c633478eb65730d)))
(br 81
(k 8 13 0xbd22c2d2cdabd2c2844b9aed626757a582b8be4752e4545ea5d622d53ed912e4fdb22be5ed1c4bce42d70f2ba2c3f8872bf0f25e8f3b8ab5632b920a25284cb50f2af4b8690559c17b1596a0a2a3054bd1c41663171aa24ccfab89fcd5298bd2c25d1533eae55e2e2be8795c3546a213575460a97a3cee32c5232163316288c8be6f5e88aa335f43c2c58a11d4c632915e8bd5cd1d2e7b887af48cb3c13d3ad7cb16a84661e275ed1cf74588ccf4232b18e96c2a632cf0b9262d91b375998571615d71e4b212939e866c96cf10e938cd5e961bc8ace412c6f8cb3c3642eaa8e6cde273514bc659f570b583157ab14bcc62a354cf1630f0b137a1e4b16c3546faf8c5162bd8795caca0a84a5a978cd1e76dd)
(br 69
(k 8 14 0xccda119a3b44dd48c5468919060c6523476eac43762e7bd2c58839562dd1627bb468a1a2bd36a5c1b32966a4a364a11b2087ac6b6d50ae4549eb661f470476cc5cf3195c90f04150f9dc65628ad6cbf88795f2e232b104323b64aa93dbfa1f15adc5c0572dac6320154ae798cac426b1958b648c93d415b24643e815cf3192a90d62bd20a58b061f473ddba9f14b296790a399db2978c8b11522857a58c14508b25886755e960af5751cde1d51d0d95892c2c4ea8ed5c5c963474bc65a2244d90cea111b828a8c163a59d472441e46ba5c7632a91398c9191718ccec244d98cd1cce28a48a2f19068aa55745e3a244cdd5ccdc5e3233a591908eaa5a24902ea72558ca44de3948e91d9892423a7338b652eb105c632b1048c6563473395745cab9398bc66961e4b14bae5bacf)
(k 8 14 0x58b746e8ce16319a3cec8c919688b16ec6c465a216268cf5ba232c50a4ca47982b4436b74ce7b91d424689bb198bd2ca38f7a5824a8cd6e0a5b43c2555b8cd2c359dc8782da1f5b8cd1c43d4b8cc5d8a131a3a2f0f044a3305cd919a38c99314672f0f8b96c4c5198785b1318a95b5ee330fa388aa3226315466af0f8bcec82a1e8c9ee55e2f4b6ea7c4164a51e321ba6ad5aab99319e8f199d83355a678d819d5728268c5e3add07f3391d68817aa92b4fe676e8629ba67358c521eae0c58e85519d5aa9105688a0acb39475ba4b8bc669615b191ee3dc7651c2b6ec6c0d13160aa92484294555d52ad1b9acdecf))))
(br 85
(br 145
(br 110
(k 8 11 0x9fa491d127199f8a5c34426975b0da27d52579acb10552a57b27a7e939481c6ca24ef66ae7ebd0d69f8ad5c18345bf86b4e67e32435a7e1a4fd1d02f53f51a488e9ae7f19588bd34458847ad90d3fb244f8fe2f621a7eb7554762a4653f3448ec344344759a4298ef6344aac371e325554e67e6767c9c326725fd3f1265eacb398c8c6849e367f19155a599b09948c92c50d033d2c8ba4927196785959b294f4678c63fb24506e6335a21a2cd86a7b551595d5623459a3033f9ece62b17)
(k 8 12 0x11d5eb344fd3566c548a8969a59e1826720403699d278d1930f34c544b4a1648349fc5264e6d60b3d9a09faaa1e1a4fe324649a5414759ecd5cc3492925669772b266c965215b191358cb362a2a5492a267a54ad9154995525c578b65688e96ce243588525926967c64bbaae4989faf49fddc5dca4d6ea317212a8d5d621518bc6d9f25828c188bad89fa8c9ca5c2456a4c5c919506b624d9b1516a50b3e1ad1))
(br 110
(br 139
(k 8 12 0x15b1929cc548a99f1d12721e2b670499fd5a596725cc6c8ad5d6675f8eac4365a2162bd18fbbb267230260505556ef391b2649735deaaa3d062a2f45ea4ca0c5464a8ed9849672cf812522f5b224c892aabdbf899af4cf296d9bbd9424da26c8d95866284dce3b3d13d1a254b35266784694c94a7a9358864b3e0a4f4a0b34a397a234a619cad49ac62b250c18288e96254b046c8cf2c6f62c48144b26c21fc8d0429b2c94a84a6ca854ed9a63568a5c74952c4318d94a86f0de6554b3418d2a1a46554912c99e8cd19a449a43483749cec19ce21f58d31abca691a19b8d2268220a66d05674cd3d8eb65a301)
(br 104
(k 8 12 0x8eb640bb895ec145a8b13071d6c90c54823b3938abcb513d16b838eaa67e4744a9442d45aefe3b8931a4c3343f90520b1d6cd9c9e0b3cf5b31d458bd11d3aabc2024f3497ba093d8eb64c6356d91b2081c4b652614c66a4ef64f0cd3a8935e8cda496740423b39b3cf5b2630d929a2ccf4719e218589014694c29abc2d562bd266067335edde7e33d5f0bf8ccea35abc8aaf444844e2676579155ed1c809155eddcc697035b36f633d1636467ab72919f4d9f88a962bd19b2c51d1628e89ece9fb648619e472354106b3659b4923a2444163ad9358673fd9cc727)
(k 8 13 0x28e5048d6cc64a3b3c334ce32867dc44b90e33ccf391b2918c96751cb3916404c727087202b160a24808d911a5889ece458c149882d9493a8f4131c669211d218406cab523ad949b3421b24325013071d6c8c149a1c57a5c0547073d8eb6487279faa44648d12a82d962a093a3947afc656218d771b25489e3192623a9309d0f672520d9b3a3421ece57ac633479a8b118cbd814d16b18cd1c2c55a458c72708ec555a45456ac64a10260a3419c86b18cd9e921624306cac49ec755e931528a91d6c91d2d56205b27b899cac42c67b1d49a1c20b2999848cf482a2429886b1cba5c8e836d946049ed47071d21c9e7ebd)))
(br 128
(k 8 12 0x253195c81b59a1b2436482e5b24343d9c304cd0c9669b243c1ab7274fcfc828828a6c912629b367a4546c843282a598d9a364504c6177a0a551acd29cf45aa25721fc4a9828d0a0ced924a49309f42d2449ced9a5246d1418aa55b26356c5c24f19234a64158d224c64fc6699c66c5d2622b270ff1728e67847189a3a5cc669058c15412825251a378ba4e760478c94c11dc08a5c764f3f3384496c670d633aa62e932ee24c6ba09498e98d5e2953920a2cf05448cd416b219f5933d1c4568215f4127cacd9d3f8294127f4b179b39835de7f058ec9c528cd4f62a159bbcf452a8a9ed2e3a11d528a0db59ab582c5db2d1)
(k 8 11 0x162cd02b6ce2453e51c4358c557a0bd8aca44550993d367e584b130663c9890eb69f09f21a1c09f6722ab1115a486090cda9fca93da0d1e6ad927a4aa3a1624acf5158493d2c50f1691ad2e0b552d9d3349857a5d6224d4967c164a28e16e7e973124f963151494d62a52447a3857e448a99e954964e5dc8b4fd2f0508d3696327c9cac62a234bdd049f19e5a539273490b127e93358a99e8e08d505726d0d649abc2c62b4993b6632d1))))
(k 8 12 0xcd17a4fd931511d5e8a4ac43a92f3924e3ba7e2ad52fe8499e1431914294c259a115a4c5c8aa2c526534b648b5c543249f94813e6b84dae2acd2fe0af2724e6bb5b55730d084ded3fbb93f9397f4fccbacb098b854756bda7f172323549fcb99f2786917177a4cfc23b77a489f2ab17b2c241fc9384864c26521658ca538393864e0c3257a4f92c6a9926b8bc36964246b55ab2cd51702c6fe9f59612938a8c262f199db148a992678bd9094fc349aa1b29a584fa73159d90d33cbd90d4fca44557b27e6b3b438bd27c4fd0d64a2c22d518c95121445858a7ea2bda48b5ce5199f8a8a2b191932986e0c8691d4653b27e56848aae8b4fe32275eb3e4e19282a2deedd)))))
(br 129
(br 110
(br 85
(k 8 16 0x2631546c4567645519dd8ec5fe1a0a99eb6636830c5c75b260c834984299b1d5b42838b929a72d26ce2e3b51030691c5c96e21522c5238b9c860e7b8b8ec659e33c4e6323b9d9052e2b124e36098ac62b3b26a8ceec1196ccf636835ce8e671b21b33f55f162c46cb0e61d3f3fb980a99eb65071ba38306831923a8ca9646676d92c4668a95aa0d26870ea589b262e76a38fe2c4476a38b10da3dce662b49a95222a8ccef763b0a92a299cf63a5464a4ee338b23a9989e98c3192a5899d1bc397b4368f7367a5c548a95c854683254c582f7)
(br 97
(k 7 13 0x59c444f256cc59889cc3e335702c63209e9529dee1e11d8cc8c5af2f0f1192321d4158791da67777b87d1cae11d60858d6d23233b8266f70f52d2e7b13151e32d1935a58679573fd444b8c193160eae5787a4719c5838a5c4c63323ada2c4c49cc659e0b588cf47dcb95f19ece59c29cb48c9194bcf68f1b)
(br 81
(k 7 11 0x59c679111e667572464d666365870d95ea4c91b3d0e23b3361d2e4b0bd33d0e4bb164449724a8d12e4fb158b29899a7c30e8715867d5f16532d858cc44451598828f31589574735212a913967858a7387a384b82470e97dbb3f17191dcec48d9e2476b60d72464a91fd7a4e458af4548a73ba38a52463f99ab13b9ee8b)
(k 8 13 0x1ed3a1edb35b0d91232d95eb62a4bd0c515cec418c510954905609a448d331622b82b36b65b21e105628ae961826d10c20b9791d6cf6774985c8918bd635b17a1ab5b5c80fabd2e4a78322a1f5635b23c6427b19589b2a945d5c2d319ad915464ae0304672db16635b878464c598d6d062628a82c6735b8c91c588ad963195c84f4b18cd6caf0f45d1c46eb623a4756a8711b5491d5e99cb61ef1b0b51dc740ee3b3123a56c66962d443d5e462323de4a99a463dd6c172498973f8ea461723666a2e6a31d9883c92c8759c5aaaf238cd2d063647f0fea11227b8f712892c246ac6722a90fe0f71d5491d106a399c7766ae41fe2a1b2711fe22059a8e2e3a0978a891e2e3b51296adcd6622a2711fc4754a48c9798aa64a19c15eb75713b33aae3652f394743652f478cac516cf))))
(br 104
(k 8 12 0x67147ad8872dd7c4760a21e334b082e36328e86b21eaf23162548a950858aa60a0b1918ee790ee33a840bd909b273588a399d72978ca2c20b2546825e6292c158a2e29cd6cb88d59cdac3567a2e43ccf63a354a8c750e5056b126b599ecf4b8c94b9994b2962b6c50d5dfeb6b5c672e970ad358cbc16b610543c66975791a0c5e8b527aa8c15524140ce5aa344699aa958a2a872122b4d211d54aa305678c29fe2a9792867b046cb34b28d98eaf48a890d1d51999fc19c92972976789faf64fe971d6ca34a3809fccd068746ad5b24e51d67aa61a22a6b22b831631b11d2c70623aa5ae46cac59f3f1b2b98c6b64b155c91e5cd60d9c1e2d3b3a6182548dcd641d5d26871b2c58fe364d61acbfc8c8aced9e33c67e2c9e96225552ac9af2e970b5a0db24546b5893d22b398d867a2a4bead7f1054552e6b9dd1e32ab)
(br 98
(k 8 13 0x43eb65549748e76d5394618536632310965d3e65e1e619dc4264648d473bab90930c12d5aa34bc1448c96851d873187957919aed620c25d072304c60b97105cb9de46418674c68e9f246c3ad8918ee9324655cee4cd2ea310fb3b0e970d15b1ae46b3854abf473394b55c97035b552f234195b21e0ae4620acd2d923a5891c9487d6e7632f233ba4c56cae17b33d6e1e56d1b41d1d3e51c5893e7717a589aa971673b81ae47874bd2c33eae16ca620b2343c48b3d471aab39dc5894741456e1daa9735ced464c455e0b232463561e3568e43d4733856e0b233b9ac4b90509582a5e467b28e2cf3d82c6d8719)
(k 8 13 0x28e9f22aab0aad1d565a55748d06cf025a5d464fc41c259e0979d897a3a2c6746761f4745a7c9e84c9473ac3e42c303b9d61e1dd1609735e0c8792f479da8e2ad528e56d0e5ad8351d16354ab96ba39d425d16bd61898aa445483a399d562f4a0c5636085b8cf409546ce62b411aa25c5aa367b1d29633cc3adcd67e047ada1f4712ecf115c8a8c292b1a3915c588a99c4bd5cd6ab9db64618bd28ec309f33d9a8314661d2c48c3364683679875b3589f08ac6542c345846b6484855e971d6ccd45062a2f53f6cc655622a119adc553e28458d5751eb683678a0c64a09fc5965a33b3cf755b34a381fd4641a2c9c91996a466bb588b30eb67b96b2667b246ada2d9ed511da581aed71d139adcd6324849ad2e6651cb5a8e8b04c6436ba392ec311541825d87159a8a3a668725e3aab87b65730d))))
(br 97
(br 141
(k 8 11 0x3142ee974a8adcfc1023ba845ca7d8ad98c88d0eeb516a34b248eb644b59246862e9b2d0b3d365b938cab4415b26683353e671dd1a2d5051398298da6b349e9655365b938ca844c5264f92d1064f99c47a38632852e2b656e97772b696949cba5ceec580c849092159cce3b96727c122b1908aeacf3d24b3f27a4b8cc158a54529454ae95160c14b384bac62aa889522a48ac40ee915892d8b3120a366222229fddd67a891d4a452b646c85148c44245624b62cf44f6462b6969f8b12b69fddd974b831739aeded3da394b126671622548f47b3c65babd)
(k 8 14 0x5e93e29b215c93f27c9726a4c6421ae7e7782c6452d8a07fa5b15aa0f6c54bc3445a7ea58a5cd48c9deaedd24243e220246b127ea3773b9ae0a27c88935ab83185ce3a8d9fa5d56bd6e94b2f7472f6a5956970d67714baba8e9f2aea586711a629e5922ae5a4d455d1c55a5c52eb62af4b359dd2a2975725b474fc860215182862c16475b17b25864ab433a84d74b060d4c259351d9dcabad8a8a6ab98bd92cef4bbba5c4b57319f5618b2113fbb5d82a9ec8884baaca3172238b9dd8dd91d761555695ba86cae4c990dcc3361e6bbdd1e1b33))
(br 93
(br 128
(k 7 11 0x1a3632bf53152316ce870b55498af727e51887d6ea61b2ab135c3d4c51aa687b3887ded3f27c4fa7f8316a870d527d3f2ba8eaf3b0c930690810ac590a1c4a643556498318220d0f2196e6c21c4c56a474fd2eaf33)
(br 104
(k 8 15 0x9a9158c91592dec0b54ab1464c941aabd3664243d3e454356eaacdec3562a9f4ff0e14790a2b7b1ab3fb3c66e68709527e32ab83152588ad4ad9152a6e618355b0f5b14b6cd6ab3dce7f1943a4c2be938c857d27198490f167b1c668e315257bc6c4f58a0baa543c8bab95a8b510ec96aaa4a38c943b162203dd1ebe2ea60d1e1f1192890aaa27e97572eaaad1e1b3319115b218c89f4fc4c93e2f85f5090b218689f4fd31169acc949f8c54f9454fd7f4f49fd657a242bd16d2f48590cfc077215657a9fabc350f23)
(k 7 11 0x879db644fcf243a46d517a2e6a3146b3d4e760bebd918c91931105493e4764ced236a9ca2472112359d0f3f27ea38bd27ece033a552610f6710a9ad1ee69f9db6413ac3a36e652c5454610f15b3dce7e91b5632c50c143c88b258a66d4b04fd5e9711043aa56a855c89a94b5c8a5ad49acb4ad09fa5b150f57087a7cb9deeea90d1db209a5eb14544a39f93e2655a0ea855cb56470d)))
(br 85
(k 8 12 0xb3b643657b631823955a152e5b184fb04a3b2446ab425b47909cab999c0417b935cd26116466ce99a0c9288ac646b327674999e8e49431f2535e5d470415122380c44bd06b5dc6605de0233349055e9acc7334bb4434459f47473dc463dee60c96887f3657b473dc7be3c2d2c97bdcd063dc2f50f7b17b6718c2a50e689ca3dcc621e7f9313d6897a13f5ed9d0e7bdcd2627f7709f47152f799b7419b150b15e886cfcd62a526d1054a7d1515b5eac48623b3f49b740b15e90c936e9331529368905126dd46424e52135b1eae2b0d9f8d115236b743461a10e324651315043689bab14fd5d0e46418cd2cd01a51d67b361ab9067cfc454d66798cd222446486b15eb452f23)
(k 8 13 0x4549f83ba2d3b8ab549f96584905426ae2134b4ec414d6109649aeae770ae870a4d2e0a1973b92f5116b55cee2a52f0535cfe32c5064b14b9318526324557220abd4fc1a48531884b267e4f95c212c93193e77629aeae27ec521c5c88c972cd948831923566a6b0574192d12615ca4649dcd69f62d5e970d13e4fe7622a67a0d161928b27645d5cee0bd6798c9f0c73f0c6465619f93e5b55c4fc9fc3ced0edd)))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 112 238 (0xa008000000000000000000000000, 0xc0280000000000000000000000000000) :=
  (k 1 1 0xe9)

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 112 238 (0x20000a000000000000000000000000000, 0xc0280008000000000000000000000000) :=
  (br 114
(br 101
(br 140
(br 142
(k 8 11 0x12d20c5a6c2628b916954a3f1616ab9173072e24a71f310b54d8cbe6c3ddad5ec18fd2c0bfb72d339b085f12e9b2e628b814a52ec3bf97f183738597325c22aacb9848c35566328a4c5578112e55dae0f47086d1c19f8347d3d565fd4f08fbf97c478bfabcab60e5e962ad454359718a1570d60dac1839705790ec186d1ca3d3d568fb9ccc5487560848aa6f21945495952f862309b2258254dd71620c1847536aac1314da1d6a06c51922874186b21cb59368ba3d578b5c96b2ea12f75b1847a5ed78b0beb198630455ae5377f9482eb7947d0e3155148b242838948ae68b3f)
(br 102
(k 8 11 0x12d14546d0414baca3d4230556bd27e9994523682236a75ec2c558559d48d5481b58d2694129f899eaf54222aad10b1834150cf42b4e63051ec54ccd46187f09e91b1a62282992a4ad4195729065558468c14c682ab48847a34af2ad320f68f041cfed24c6672d18b355495d41c55cc49a8a8d066e4dd0d99b04a28e630435af51e0db4114e8d55cfd4311047d45124dd598a889157315484dc9a44af531508bbaac55855d2eea26a506634b26a23e6f63c69b42266250c5b94da486a5228657eeb419bccd8305)
(br 97
(k 7 10 0x4e4086b54bc6c5ca533f0a93790d578a92d52f370c91530526f114493726c80a1d8255423641c0922c54bd3c2a4b99691a1554b840a5d52892e57a46c26d2f3786d644c9365184d899ada4ab53d88d24a1928ba5a6f5b16a0b68751cfd120956489162a8c4ca4ab54bd145c93d5491121b054a864a8ca96281bf26490b94d92e5f20a9a94b43652755a9294155b31)
(k 8 12 0x2ac56e24829ec82d04348f6a905f5048a0bb05204f6c11299e8a0ad4999419bc461a0d32956a4421681b0860df556282a12d2add1e6e3251511186ddc43592122a9326cabb9a44b8da52d635a9eca793d20b0d5a93d11f0d36d06622b667a649485b662a1829a48d15b06e94b3d320ca992222b8ca752aa8150ad42865a45c4b6f2a1dac8bd56b611a8911a9a836d56662365aa1678a198b268aaf282448bd4952dac89caba96b26624fd3108bd0e6365263419484197c94a245ed3c8691596d6616b9))))
(br 128
(k 7 10 0xcd88a6626266c4522a915e29e83c459a8d098c45173489aa4b1746a6c47edea2a1a0a54dc5d724c426e8a2a662a50a5548feb927a144469b4a5b9898c469ecd55d042a6220973369b1b4d42a59b11a782a675c4adaa998826d4a992e68b2d)
(br 146
(k 8 12 0x3aad4aaabc578795e93111b0755b344744767e2265f8b5584cd5e66a84b525e8eaaec22bccd0514bb0e6e0cdd9d418eaac2829b8e89761ad652a9054907a0c75562824fd6b1d9889ba248ea7e2a54398ad652b904455f2f17a3351b41509354bc66a344d8a22a49bb493946c740daaf97cdc11a4d9b6f629e57152469aed20cacd2e4469029babd05564750d187370b94dca4349865c8958ed049a9023acc56ac1)
(br 134
(k 8 13 0xab094a5d868e834b1662b508598ab56199a99262262af2ad9aa10a096b1d98850e62b594ae44a56a4bc55ca41a6236d6689b252b515741272085cf54a7194c163a252828af31d0c9b97b50e822872982a6cc598b0422345618cf8e85ca8c0df2f51b0caf23a65b993118630d464bd3750d5e6f2669b897cc6878d18a4c529a1d2c8885a692a1cbc62cdf1a222c550e9797122a0a2298931143a0a638d2c89112f61ad4a1abcde31697733b8c51314a4c64b616af0af85c744bd8a25d5e07797a5d46c3b0862c760ec9)
(k 7 11 0x98cdcc909b52854d05671413fcc556262ab505824c54118b4f18b4b131b99314b8a9cc557470b9be931a9cfd931d23a5c45c58b892a73598862cb41bd362ad4d336a7319bc4441d9229628226e97315c8b94a45cd0582b510254572262814a4294e262ae6d22e6822e48d2a453b1696c98e8ab8b5a5cc4335429492911f3515e2951ea926e9492944a6e62c111da48a5d3c4a8fa3fa6b6198b260b1f)))))
(br 98
(br 140
(k 8 13 0x2848b94286c449a8cdb2f4556469e977188a444b61624685a857a5dd2342c8aa9c53a469f64ae45c9338588f41e462a427c9b29d428d13e5382853ead2dce61ec53a34246c69f47a666a136a91224ca9c53a344f89ba7c4ca6d824349953a8622cd19215b80a666a0c64ca8e225143268b2307b519014c4bf358f81d48aa666f3506f9b8818b8b54cc4536c307bbb8bbd8445ab53e2b4e6194b9172a391b8451d3e2634b51f1e51d16244136812f553614793332451e0e91b868a324c18682fcfc998c7a9e7f4f15d9f973a78226e29ba596a0bea329d9229c5bdc51741c7c5e96a2f5930703cc1d239c92399bed731d)
(br 128
(k 6 11 0x24a97d648fcd44c53666c441531111a098da4f31558ced362642895b9dac42c62a18e229b61a5c28b3b588b10819da6d864d42c6762a59b115094523e4449bced36c316288a92cd46cb4fb)
(k 8 12 0x4ea9b1d11f61a3b0d02c5471f61848d3f3692341d7a86a8428e3a1471d838812861ac95cce426d2306193f4b48d6ab98e92d1075ac74448f24b5362773712d36ae422ae29ab35425ac956241c30e9a0b95194f3b33e0f1d1078ec35933114f1836d5c826d725170b1f53c5f53b3d9c891ae4c4a734528a4ee043065e304979ddae9247c28ed2892922d74997a5c4fb044e54e173394f68e29caeae4b49727d9dc1ec2e10a9276acd165a53823d52a2cb69e5c54d09712e8158cec50b344b93654b0e6e12d99a6c988c9a5a5aa714e53536132a76682c8dec926cc6a964dad58737868a928453ad4534cf26f3b4f9464354ec9152648c948d231d02668b3b9689f0976de5ab10c63a96327e77319ba6c0a325054cfed229e8b2d0a923d3f2350b360f11)))
(br 125
(br 140
(k 7 11 0x15599a46af0a0a855e5699447cb1c8d5e8f16199a7e2b646ab28a0da24685c6934895591d2049fca49faad4e14136db4a08fb5d20e91c7572c927a0af770b7add06c2584e22b64d1c55a12345aacaf20e10b233aa8d7223c4fcf729129c48852ca949e6c3412671d53af45f53e4748f2f69fa66ab165574a3c76fe23a9111d3ead693294d84d93f2909f36d044d9564fc7572c1)
(k 8 13 0x1425b94f310a54d8a95796f4114226d6e1a55a07ba9cc4196a6098d850e9d3da9d922a73126d830517544a92292af2ad924c45bd56c156c8c226922ae36dbc226ff61988478a4d1c8955cf4ab8f223e8fb08ab9f5561c47d94cc58225e8913b838ab44b24055dcc97b4a257b3d13a5584d16b610c64ecf29d10e978449e676ab0a5d84fa44ca5933153857d85232830706d13e651f6c2918a314628f611453e5303c936f2586525d45853e6d4e9941f6ba2533b0e28bb4aa2899889da9c9da7c55e461e676a383b2426d6e0679da669b06d5468e8f559490b61e4ea5b5413696b314fb05731d))
(br 128
(k 8 13 0x14908fb4a66a922319162ab04a5369113b4d99aab9b88d2dcaf08152b0c5bb365a182c30cfa2ca632ad060d6460a0e5211545d36b126329232528acc6652c126ed555ae44d89ea1aa524b075c85ba94af67888a6c88c1c4697319097abe9e9891b11b119dcdd8226e8da2e4deb2b1009fafc1e4b3b9bb5450d1f8b823e62815c88d47c50d1e4dc5d634111a2b259137928acad3254b6beb69e53626d6b23d5e26c92c1d19098aae4b3760c459aa1)
(br 131
(k 8 12 0xab15696a8455cc41532566850a3a2ad3788b3632bd04ecd6224c50d5288ccd455a760fc9f9bc459a23e9512d558719a83ea0d4d4ed533143421e7f198eb2448d3525a060cde769b92ac66209f66cd632ad25a4d8a0a8c595441fd3e04f9deca31cdd4743648a957cb515235536ab9286aa7c35552ab08fd157a28531131b2a82472968f5594105326b253f19918a5cc44c54160af6ab0874f96a59c60adb3931260cc556a90b483fda64696cc459c9b60d055613152a8c1f53e519311f5567f64d4420eee36f73177b9a0d4e4d89ba58478875dd574b91831b249f1833ca6c68cb9d3c8e30536aba3829cb7731374b08727ee6131b1ae687cda0c43887a78b591f1660d36ab9fc663ab9)
(br 134
(k 7 12 0x3344c59aa10a1c559b29041c148ccde5252c4660a4dcdd864169e23226d199bca4a19374d947123658cc1662c102953260d0531a1939099a0c6458d3e52ca54554ec9858ab32421eeea096a648c10fb338cd3c306331f8e827d0614f1564d0c2ad366349b8a89b61cdc4dd194092252864d0e2b5908cb063f1d0b507146506c9a182cacd9127164d0c9b053d2eea05aa0ec69fa189b5fe8f199bcc652b9)
(k 8 13 0x141141509065053743192a2856d06c998c7c25b594c850a9d7a25a9f22a20e7ea764c2c64861b17594284e593311395e8af30d6517b3964d163f232662dd0b9f8913244fb3627c9bafa0c9f9822f4c90b727d9a838ad6426e7f4533731a1941244c324626c7d1238b50d3e26d8759151b28a589f4d94b0b54fa6eea5c6c39baecc66e52d232473f04db0d41a5cc63f290bbcc66620c2dcea9b06ba2dde7e11f4b3042c3779893652cab47ccc438a2d9d315394b20c17323dad0eab47cfe9e2bb3f2e74f133113694dd2c4d82ea541d4bea326d86b51232eb3f5b89b60a0c579230bf3f5192910f3f53b263f1d)))))))
(br 116
(k 0 0 0x0)
(br 125
(br 130
(br 143
(br 142
(k 7 10 0x54d822d34bb094b13aa9d469a0b784d3454f16a7b3c2aed225612c1abcf4548ad2045aa758a525a32d14d5596755d4da98d1a2979246ab2ef452f2b6a7b53a88bb8b5bad1633330cd568c6a4d6a2b42bd1251d262d54e81a98af28e306aead478ad15acd0a796aae9ead5562242b4c154dd42b5532d0fa312a9568b73f95399d453b31)
(br 100
(k 8 13 0x2ceafa6d142bcaf370af2b94d5849aa9b4543a7466ada28b3715e2569a9d3de246696114ecda28a7b68a8cc4ab96db0d168e2b453aac4c55ab0a766a53490cdc2c27db68af16aa7a6a044c69a55d615145495f519aa74f626e4e8774656aa71599b850b349db089fdccd3a6abc13f6c94ecd1429db0829c5687ab845e0c17d4f7318e9aab2bddc558a75368a16156d167e54427e45568cd32d145168e5388b19b51abaac4cea251c29d5b3fa2a76622ef3309d4a9a256d14bfc866f651572aeab4de4229d4d2ab3fa28651425455aab14da4856d46c29d9a815acd2a68a650a75a8a7112690cd5a26d9a812f24849a448cda8aac248492aea9a29452af331367fa8a766353)
(br 86
(k 8 12 0x9d2fec4b3e62a913360c64c28fa312b4cc55289131b485a4d4d96628119a67a1d52225321b46697990a946753048b3e8a29ca393a6d4c8cf0a20b737a75528919e14ecd9f9852a5134713a28a672a59e6145b9445b91ea944e348a27454b3c5b9895a70a23c4aa74a21bd3d23d528910d04485824c8556a72150552305210b567d16328d27a55d3d98a321b49bb046595353b3d52274c14f51226221ca7bba9f530bcdb682197455f6637515143d5cbca324c5415ded361a38919bd47044ddca2aa26f9ba8e6706b57a9efe69)
(k 8 12 0x13d4659ea704ed156e5aa845b9455ab444866e2772629cb6c509ba994e6088d274224a7344ae46b355e2744deee5713a7b5b8a93449b8d13d82259aa719ad1a0adcc104e9ed6e4dcb7a6e8d0ca899375353b152259c5def643d5d372ae9b837aef374db041562bb354eb713a11353a767a2eea7122b79bb150755157a093f2e64c537bdd944e983412625a453cfd8a11cbf99d835326ebd957a0f1d360b51a6636509b2394e43d4c439825bd04a0a4428a34cc6ca4b44d98331a99d73e2c3412c24b6eb53a784e96f450872dd3615c98a32b53154e750ae439193154e4dc55d041b95d6e831364dd4e14a9b60843b2d565ecbdad6516c34114e575b99eef47))))
(br 98
(br 155
(k 8 13 0x26c4f746312b2e0d9b4dd345fc53ea37188ddc9ca664ce1a16a9ece6232d09da7d512776513b4faa22d4adb2e15822ff3314a569330d92272e3cd46e259456d46aa9715a565555b8a514b7f5553ec1bb85df2e1794193f77c2951a7dc45d7165d6ef554e6b72102bcd57752866d6d39a9e7b2c28d0ee4e8c9242a52bddd4605f51a44544be832ae5a8aaddcbe7b5b93d0eeb086513f5466b612fddc46851ea263bbced4f23)
(k 8 12 0x4fca393bb2c64a3a5a16a972feb6b06771d12e0979dddd1d5b8123779f97c18eee8eced4f2329e53e2614a9729e461dc672d49caa248e8ea78e825aa54bd3d579084f93644d472273f4bad49189789ab490a94e7532729f9392d44f939a9d3c14ec93d94957d4f4f8a7b7cce262677716a971139e897306764e66757292584822ee9733ef3478e813ba7d5cae53c56e77573ba8c46a3a58cb1d5c5295b4f65a5c3d8a3c7676b71550c28fa43458c761ab91da3a9e469d29e968183695268f2da185a6ef4729e2c751abcd4a3897a7cf64609bbb9dc569134fadc4d8ad29460a7eee226ad4bd3cb4951a4921569920f244d463b570b4c752dbba928cd1e670d))
(br 103
(br 159
(k 7 10 0x29c25d575088713aaf53cc42b6d20b2d8672ad5a8ad29c4b8ad2754eb5988ad29d6f99c4c3051e4ccb52661cd6a4d59aada29332669729c29c6f4755c644baae55caf5388cab4a7149a294929ec39b12eab8af53e251a2da53cf6a723)
(br 163
(k 7 10 0xadb4d0c53e7221ac199c640b5baaa35798a5a0ad60a3e721192b4d198e7cb99316055a8c8ab68ddcaa8ab68d3e671d08fb197f17c56a1c2b4e61cf3e5872f632c25d561b6d3ea6213571576889721d5b9f054596ab2b51e5872f631962c29756d3e3b23)
(k 8 11 0x27221c56dde434308c9cd5a28b1957851632af4391312a86abece1ed6f332a65bc8c32d0d15a8f66ec6546ee15a68dde4248409d56c35534390d2eaa8b46ef1d99847945e3a1c1af65ea731a8ab76391d5c4858f4cc8ec8d564742b65b1331a12d5f33056a3e47570a185b89ab53e16f35a7c1a3b33dccd5f773b88e93eb50a1b692a1acc792d9691829dde66af1199e91da89535150d9993d55e4632626ad4388ea540931d55ad49989f1069d5aa8457886d453d21b3315296c8c4e53a1136986c4d82ad11d13e812755e2a444c969d5688e9ac2bccc2daabd463b2355b2d2f4f)))
(br 108
(k 6 11 0x28428e670679b865a39475beae8391b2c919424656a434067bbd1d339fc6414f5d434334be275961c45d5395eee29c584aea1a9c8d56c910d1332368f195589bc8407146a5d4755c6536c1)
(br 83
(k 8 11 0x474b522644e6ecb07b5b8a0add554890d8e822712bccdc8ccfd5a21cad2264e4ad57cdd9628a9d131b7c4d230cda2c642755a2a6cda1f2e5bcabb9d5c52c4872e56ddd5e164a8dde26334bbc4c5c6ef214dcdd93330ad658b532c5ab24999419893344b36321933b2aa9dda42677765a5c1535164856c359a272a8b2421d122a4b52fb368613ac99dcc63a32c226af1d1618c8b0a04b7b4e1fc19f7663c1aad933b15646489122466762f95d6e21d5a0cd1b99cad6585f173262ad31d5c4493156dd4cb8ad2d4c76164dde4747)
(k 8 11 0x44c9c95ab525a55c84a73478e827cdaa91578ece55ac110d44e5a8e851c87451ec28a43c49478ee0e46cb11956a3a23ad123aaf11d43ab59a1dc6710d4d957571318ed1c57936a98b2aa7319084fd5a9f89cdd925049babc4b8ceab21a2db0da3856aaf0d3b898c8427b5f39c4c379130d9ba6d82292b7284288b744ab49c91d44d3e19c8eaa48ea27394db0410f23559235791d2473926eabcc55a4dc9bd5c4c6a31d16a56a1a1dc2b6cabb99e6f134db2426f318885794942e2442d4c4359256dde4621a55e624d19254d563a05699eef3715a9789b2d3b33))))))
(br 134
(br 98
(br 151
(br 96
(k 7 9 0x1dc87a8e0ef0f678cf56a5c9b8b6a347b338a4ccc2536d33d1d4a20d1356a6c196414ba8e25f2665c94d1d1611c771373787a7cb7a660f733489491077708994c4c2194999a6e1e25c4b8f42bab4ccd36798e89b5dc4d9068eb7)
(br 103
(k 6 11 0x7728e9f2ae4b49091353d4996ebc96db484d5d4a971094187bbb8b6a0c7b2f8970d1b6a0c5a6027b89adc4b8424ee7b428851614f449a2a428b2f9094ce26a7)
(k 8 13 0x3d99c9f0795ca8c336ea3c8a3a6d134594784adc4e8a2a42d956817d3733167318634d92d2fd1d6e03d9dcad2a8dc18cca596c25f1026c901aca6d4e42417d4fa3a8c96ab426775908249328528e79968898912f9fc1a23197eef4784adc17a6504898ccb611333d2f896a0536a7b4a5c8490925a849271203fdc6032d485322428b4b55a2134951484a672113256949999095260252559a3cb6ee149878c6d96438712e3684853365bb8992b5369acb4949659692d202a3ca49ea525dce87925a3c99a71192a39271251d3309b4a9490829d372914eb2877136a7b7c870e0ad94b6499a9e17c53a2d9287c86ea60444e9226d1394d74bcac3454ed34568a76489ba8c516c2a7b79714767a14ec9336b7a752d9989b97c4b961112955b9612b54f7716db9d3e8f23)))
(br 145
(k 7 10 0xad37c1ca397c1ed42568ad32f47528ad11a8ed1d5767a5c9b88d4768e1ecb090a84a34a3c74e62122d15c56e2428ade68c769ea332e109bf86320eef472fadc3266e4dc4592d3c94b470a8cceae9b91941e8e37bb84598ca51473aaae12e630f6a5a2924649ad4a506d9031a34a22946b11a634b916911478492e4b4d93c91d2328342881234a512e6b2ee63488dec6a7)
(br 148
(k 8 12 0x203331134993667099a7e2680adc4753627cb7a9c9bb1c1c4b96e2dd67a5854cee4bd9c4dade670f09fb6a3a42484d4c14f0784c74be5b441cea34d4c2138383a7c0f485b495d4278f1d4d89f0474fb3ccbace9713f4308b14e9ba989b29e3a424d90ca50e644713639b253f07b1d1c21e9d83858e8e87a6d8240496992b1e6cf629c519bc3dadc10aa32fa26b195c56a02366c75f2b6838c9a6e6eca26d130c1baa0f63099c4efe3046bb1d7c4d82b52f75626c7470773990f20ed9b18a1e16260cac14de6d3e175c5d6ca8c1c4b8a1a88b4a5e5b350be29c25a7ec74b1015b7165a54d8989f29ec68529a1a4b19ec43e9a838874e58d122c707aca6ea737)
(k 8 12 0x12d2a25a48d16e236a29fb8975648c112e1829fb4d8c4bc065b3711a236264e982137a8c4ca789123460e5c6e2ef3789dc53e3649d6484bd454d4b603332a2a7951af9330c68b58c45a4429cadbbb342ca4fd1d2ed9197539470a3ddd4f07a1c2632097b0ccc54c80a1f774bd3c80852602ada5eea25e233719e2ef4fb585a6ca9915c9f2d2cf292b4a96874796cd44668a84947b494f2aea1d1d9e50d5109da2aa22d226f2ea784d1e0e0a710953d8f2e630a7b1dac15a97a7c4c41c2360f918490951633439e8449615169a11264d859e9d16e44889226b967889a686311313122669e6d35123214733da5195b85ba6c9f5cb06671d))))
(br 103
(br 86
(br 151
(k 7 13 0xb9d06ce73bb99ca2a6612a330344d74532ccaa0d9ceeaf0924e84ea6460b24ca2bc87b0439a7682a3a7c4286693b132bceeb7059d072d899672426b578898926cd9c4ce270f608c112d4ea642850fcb8a5b3ca4328734eb65969710a25a852669d8983aa155ea7)
(k 8 13 0x2ce0733bddd67afc4c60a27310a1d950a21e9d267452953228f0f0bba9f6542d0d732d025eef4f89a664f45ca1442d56872105053a366a377998cd8c9332325cd3cba969a1d1e5b35024ecf4187967165b3a275f99890c4d6304fb66c707a184f89fba94a9ad8e8f2909ad3e26262cd28a9d12a42b045872eaa8c19888594c3e8e17264d5c466ca9ed14bb885839514f6af21a188989343d9c172d144d3a60ddcb0887169899deef4f2aa5459a584d1555294e825d0a5b60d1ca88255935d5453a25d835799c741d485ba86f085a3914b090a75a2837ac2c1173a89b2854690710ea3a9c60823ce731b1d5ea658cc1d3c28b6353d1c53e6632663578e88f060a3e0f4f18242963b0d1c43aa225d4f608b95a5b1b1d5e8323))
(br 92
(k 7 11 0x25f775140d990dd4b24beee7514221c53a79a248e0e8502ad137353e5e20e462229f1128caadb22bc33a0e9f60a5458e4616f2f53c2ad322528342b465a1e445a643c8e2d750687a164253c216530760a94438c64bd1610f0753d2d4bd0614f0721891a347508da390707b99a26bb1d16f0f20e41d1e53a0d0a15eb708e55d1e87246a392d444ce87f366ea8894d0f4f28ea09421427da8c1e6a9d)
(k 8 12 0x10907f41a743349d83a846684ea26c6364448d9a3a2cbea71b22154227a8cb652a43c855288303388f47b192c99a5e4cea2262550ce99a5f8d879cd3acb10a0e67d21e83328b2994364ca8546897a469692f28f29c2994c6a133d26694a4604bc5c3c8b2ee9f979dd0752b044cd234385f44e5e13a87a392324241cbc2165f0104543d1d4a25f091013b94141a15a20991e443cee85968cccbc97d1e12a5089d252987a7542b712194864d9c64dde662de4648c3ba7499a46a1a783ba2c38a745dd924b45ce5b4580a843268a4cf524584e924649b6ce27b435dc5a4caa0945a9e5c8e94580d9d2ecb112093452667bcd82cecbb26a67b33a9e5eaf)))
(br 108
(br 92
(k 7 10 0xc1aa97d98cdcb893180ccc13f496097551443e6e26ccbdd68e9598cbc2862f68e50ecb073a855b045d6a650ecb0742ca44e95a2f4ad2aaa3a15460fe2f68e832b5562b42750656d1406f634195a8553c8c8985509b466ea88a541ec3ddd5429d0752eb1907545da4a2ad9888cd5443ab64735)
(br 94
(k 7 11 0x87123a3a0c97a46950376091e10ac14b839a5c214e6c133cdc83891a5ea245a8c17e4618c37b191321c2250f4726a10a691ec3290b07948a3d4d770dc4d4f28791d8d0626f234c49885f91d851904bd165f3287925e8b4aa244a6aa263234ac1d92129a386f6312f4bc4c41d0a20e7145a1d5aa7)
(k 8 12 0x12314e4da744bd124bd119895991a548c89d4b89ea748ca566209daa9948513d1953a46e140aa919ed644f66e32f77a399e46cb0ab18d53918ab9792320e9b1b48392344a8ca2871226759a89f3695729d1229e468b053d864641c97a8453a5e4d53e5194a759226f3121e32f63a3c64c088b98829e268b4bcbc4dc53d1e6a10a9f2c7478388521c51ec69f4bca425cd246867163aaa5c964a5550c626347949a48d43c8d96ad0ca2aa6546819e5e8d12f3392f46a1536234aaaac4f8ab3293751c9f44d0b2908d3b92e2428d4d8cb28f375584f4fcbd5ac1)))
(br 128
(k 8 13 0xf69d09794912ad04b65f0952b4444853d57439454d56e9d9889d2242d34150c1fd0a4ecbe5aa568ae42452e4c443cca974e82d343a389729e5f2d528266a2a5d3a1333b94f2d52cbd5e2952d14a9d020d3b2d52b45722e42668a91165b48b9528b936cb41466244d294ba755acb094cc4ea2631d4a82961f2f0d197c768a14752ca42755e52cbe12c9014e56ade272f1512be662dc51d6ea72b65f1d44884cb4292b787a5a25a852b70a4b496947a0a1426d475b8e21e48942e7464838cb613892b6d32f528539114db2499a5e0b29e52b119babc2ee773c88725f13448792943ca7405ea3c3e5e8ea2536b7053da65e2ea958e8a54bd1d44ab662cd)
(br 83
(br 163
(k 8 13 0x7f0958c898c751250498a471de3a1c05f3ac8e3244ddc8e94a1d6629b232294abb18a0c64a08d32323216d131d439194dab45286711d838b1d164691668488911bd8c4a6462444e98c669225b8386352a1d5acb14a2462947594a1c9b08791d153a246a1a96125051d5e491d1410e8941e3a13a8791ab59ac901a653094b4ea3344a60f098e8cd14a854cc2168a4919a1e43d0f24499c2de46754296c4988cc252e15a83a337b0968e5094b91d8385599c515566b91e5d0a37bb866c64a523a4ea24514a1adb094c63a94c1cc4883c24518e2832b682262cd0bdda49ed5e0f098ef1c84a5a13a8903ca1612a2a63078e827485a2d842ddd4218c75791ddd0e23c4b8c64b5167506e91d5c4590a10a45c8d0e11723044a74c623248b3aa2851bd16c6bd)
(k 8 11 0xad137a090997a94528a557848a651956b2c6354b44897c76124253abd15358e4616398a3b13ab857ac7239b852a244b56956dc4b4a4755131b4c765ecd31632487a9891b18c9242bda189d0a9d56d32d2fe08753aac866e0ad57af44857a89090af50aaad353110948592085b4cb521aaa965f29121444d3aef23b892948eaa04c752892b91148eeeaf19a11311b8a6d922249b0ea428f2192611922263a7966dd426d9226d1326291dd59a9d0adbb88edde2751ab87933496c4cb795314b6fcbaceaf192abd35230912c2adb88bd3363a1e4524cd3dabc2968a9d64dde5f33))
(br 78
(br 148
(k 8 14 0x1472f54b1135681374d9e61ed35c89114218324ab4b9aa9d451e462e60e8507d21e7155a95962b49b9721255a751365789b5ca9aa564d7456887b4d721a2ab0a383ae4918b1a1535839414bab596123aab4457972895ed446585ce24ba21ed1429470bd1eeeab0c3eb658e472d0a5d8e1e1cd63568ad4cc64a5b0f4d8b930625ab44890f5e93343cb74d95a65aa91d5d44d89b8e8cda5e2755089e0c4d9724baa8691129b05ba6d125cd56ea165a9a6ca3d8cc9aeac2c4e5b0f428c2c3cb902632f33d1c64ccc25c830fc6a6d4ac1)
(k 8 11 0x56c8ca292b1d123aa8abaa313a0de45056f65897b2c32e8b23c4a64608c12bd97491474be5a305078ec24989a22bcbd658bd0958eb3423a954db0419d82569a379448d115627d5e097e665a9756b2d3227c9b13187a84989114c65a4c4a3a3b23a89e5721964dd057509544d3618341c09350f331bab3447622246952968253d372ea60d5e635d25e0f691b2ec210e621739917263123ccb462345648c095ec9091052dc65f0f609312bc1dd4ac164a6c26f4564ae44395e89ac29eb2e9333))
(k 7 12 0x12aada1c7726eaf066ab6ea4dd5ec91462948ea255e0f2a3508852455abd0e64dd5e89889a14958e867254a54db043895e41d5a20f8d11342889a8f411373698d38a7d4aad609092448512284a840ce8220f2110ac18eab57a484a58b1aac4193789a7d0ac115684942424ea2bcb92aa5557518543ec7696088ed5642ad42af442a9a192adc0887add37898bd84a951329)))))))
(br 142
(br 98
(br 92
(k 8 11 0xce9b0b7cec844e89da9e2fd1d460f2a32756e2775751cbbc7c5268e17e3e6528f1953c8c19d3a0ca9d5b82988e9d4f88513a28f8d4292db084e91642cb6e6654654ecf0b74e86712a51d0a47c210f6574ba890ce0f467b4dccf2b74d82d3331c82de942385b3394f060e453b6d1d3ec108d4e81e6ba5751c574ae3268e7f5191f2523cd1c576ee28a1e6728da399c1f9290a679a39fd361a513694d76727903da6cf2b524211a94a2e8a85136586769d5384d5394e939609345868ea1ca53f07)
(br 78
(k 8 13 0x87d8487d44a28bd60ea2890a2a9cb524d24978a79d8891068b0926618f4da9c4dade3e18f4da26b727a08c23e3d36a79792d0922d5033909b40ca42669b5b8412e69b539e52e12ebd0f2aaadd134d17a1dd4632f470584a355a3ced4e097a3ced6f2307d4e438ca52e51c930d19491297568a5ac64b12f132765552d194ee8b2267b5b94728a15d233b06597c4d4ecf1455765224c40b26722529728d7a277294e4955a8bd15a40a8623481a3a6c4f4a3d870a4a5093e957145556137725387a1ced4f07272326819490f21212e93554b412a9b9989b87a5d6e4f56f4443be4c4d93e5b9a4524d339071aaac24096116f6f51d83a4ca56ac1)
(br 148
(k 8 14 0x12284d1c3c921428bd48522b732e4ef16109b0d9c2f5859ddfe8e44cb38721fc1e57aa7c5d553d97a5c61cb759e5e1998ca4285057a38491bc791956e91448136a7c382c481c5a9ecf2f16240943b1d1d2f4d12d4b89f2969d87765c4b4ca524e76797835a44849968e97588a3a4c1950a19d2297569091dc2266741ab44198bbf82268342d9e5e18e8e975b89ecbc123451065e465630762acee8e491852ca92909954ecf06f45837a6cee59c44d4948997b6cbd2e26cae902ad05ba4ac68e51d211220b69125d243b9474f844f2f2f51d2e5725ea392e1bd36815bb0429e8a2425adb4b189b58edea7a18a3212a70c1bd9cc2f86528d4e9b2da27d962d4c96654f63a38aa8a32fdfc608519c56b6d163d1aa20c2d568b632ab9fbf8a3272a8aba912bab5c3a9e7707)
(k 8 14 0x89ce56a4247916711e5f1358a5c56b2ca6a26306e6568772269758a6c4bd2ea3a0e9f0c125a52582b54f8974ec8fc4c3c8aada71e225169b5b897dccb983f1393cdcd369748c9cc1d4e147b183b9d88351cbeb7080d1c48c7f1e305169b1365bab41064b49ab7608c15aa7c9690a20f7931b51488b99e48fcb56aa7b0a042156e8484292296adc27224b2eaac2522a72d47a10120ec6b716a9f09da46122dcaa8c73bb1a9cae0854badc2f99a309554285f48a9c8392ead45812ecb45ab44d89f2aa5ab5398107474badc4888525e5a48c838c73bb1a9c5b95a119aaa141251a9153a2d0345))))
(br 86
(br 103
(br 186
(br 92
(k 7 11 0x2d906b71062750ea7276214ea8f03ac1d1e2bd0e13a755396e23c5a93a8316a16d5221e6710d3a8703e9c5485ba1d3a20c57a1d2a55c0dad33a9a45b478ec4a8a74289f05b5486b42a9d1a0dc969566d10a5b4781d4b6a915eb502d9d6c28088d16ea2850c626a5139a750f7313a08d33aa44195713d1ac13a84fb052a2ac75157413250a89)
(k 8 12 0x668831d47261202234c2c90a72556a429a44a91a5e50142aa4909214284b93fa71a2909556a20237a1553292265a4d25a51227c41c7693648850553b9471da4c21e32d856a979492f2769316a9713e2d52e23a29cc2a454d5c225524296c548ca8c9b59a10a5b1b5130da9560a3ca78554b4da126479b59a1733191e4ec55949a4146428920e24ccec94288314f2d14e4a86114e69419556a112cb1c4b52daaa88e4181be4d968560aac4a961548c94484a89544b244984325cc6a916e32d2e0ea635384e6614564d85291412894132666a2ce4da21c899a42a8cb292249899689b261e20c4aa266910634ca429cfa439791a3293096134b256a9d))
(br 56
(k 7 10 0x51c989f498a7b6f08ca5243ae9439ced4449929c89cd8cc1558851734693eb55c84bad652272b54ed944652a465822d495b492911294aac5aae494a76ba2ac97ca444ae64355093649635589f5c8b0ce53b35)
(br 160
(k 8 13 0x1724e92d1be536d05a6cf2d9493a4a4de5751361152aea5b01286918a902a189a43795264dbd3a069225235119244a75565a55106db9ce5722da9d1b5c113939dcc54a7255226a6334abda55d29e0d1bea763f39c2a544f49d2a8549129566848a76ba2e4590c92a4de55d1285064a752a50f2289956a219577157a8a16435513a15143dcd0a32425a6d216e6b9147a19479c96e9dbe9572af830b996ddc50c76b9d1ec22e4932ee0caeda1f263b1565a53e19c730e69d43dcc13a8764a7255a9cd432d012aecf9512becf798f88f1798fb4501a794f34e322a4379125c88564d5eaa1944293457a2499a9e08343ae411512cb8fa749dc06c345)
(br 199
(k 8 12 0x8faecec51ed3292c32d09cd4d1e1524cd935110f64ce53a1514ecc43253a36ce5724c43499223d72a9ce70a9506d479724e5314e9390896689741d828f2742d89d418a946ae4ea2db332c32d428cd48458519a6947a1cb4cb6519210e8524296996522a420c9583b051e55ca8a52251122a25554c3c57652914e8a92744a64226751b9912855cd5464a7221c2592132a0c548a9484caa794896abb2910e5392a24d07394e821ee69f0c610f473592141a9d72b5)
(br 17
(k 8 12 0x1129ca5c44ee69f0552253e51c32c3d2f2908757843ad4438d641a154e0b5aaa277315260a253eb90653249221c4b9cc328772552e5398e6610639a5c418e69f8785cd852925b395aa742e4c11be76274852275a21487a76f216ac112e53cb410a37ab93b87a435120aac4f897698874bd5e5848f90b4510e53906b50554f8d32bd2e659488727c2bcb4b06a69739843abc10e7554857a1d6a1ac8342a9c2d65a579829f5c853a342152ec15582d57264d740a25aae4c9ae8a9968a914e41b24449062ef9943ae68b6125aa284bcbd4725985199b3adf4532ca444d0660d132478b43ce53bc3)
(k 7 11 0x9d1823353936a1e5b4486db2942e14ab86d69961428cd167252412a66687cb4ca157314e457727295ad941532d30666225292529d879295a897a1460a26435510a4e896aac9dbe86d2141a92d428ca4b4da9db0847aac2e50639a1ea735))))))
(br 68
(k 8 14 0x19a64dbc47e8290d4c5599213f4b47d83291565c94e275922ceaf0aba09929d0a9aaad28c9928b658b389dba89d45b2cab450234ceb920440814e5bbad540c66753a3572bd5495711faaa048f669612ba60d99bac648f95d0565355609d46485eda42bcc194aba26694836ca402c1ba865c7e8b410ce3bb26c219b4103bd16d2c980866d844eccc5a545a886f2dcb2d4666534a8c8e831f08aa8a422bed28381bc5154da45a5513257bd91c9472993b14f2fc5ca6aa12965d1414eaf2528ba2af43066651e535d8ca14578bd3249115ecda28cd4083356fa8d544f96f5bd0460945a89519893180b253a232bd3249118114e4cd0f43d45929d55813f5164a74a93057295)
(br 83
(k 8 12 0x1292a38b4f42d696a9933bbc7c266431755cddd522aa87192a34e8875ad1c2e481549550d22553531b253a27440b4d6b57043cceae13da2e5c4e9192a59a585928704945946584c2dfcc73ba395738f470d6af8f8b51929d2ae4d445d170221f2e4d02c2b56172f474398caba3e2af77306306abd1cee8f5521c8c16335aad962528527a13b4bed2659491ea95ea5c2e45acc68e4c63e1529d10645ae4bb8b50c95486b5adf551a38dec62af1f51c1ac63a3e9ca3a8d364f4276ae54421a75071f19a18ec6a88cd2a46694516196648ac3282b2898c0d3356493d3a2d454af4cd21d1d0e5f52928e4a494a7b4554af45168e9eb367707)
(br 88
(k 7 10 0xcd2746d2424ea5c379821948d8384ec4d014b90107345b2c3693ab9ba9d44ba0e465824056114183ca4aec64b9ba90118240493292e70a851820b928979616829d9ca544ba26478cd32d569c866aae3241d7335)
(br 78
(k 8 11 0x48d31262cb304125a221d9660c7c6584ab2c41d9665be8d15acf44b81ad2e9f658870872341d9a24cabcf53360aa44b4652d443eea8f996510d3b2e3f2341d0eb90a0c8e8a5144d6630fa894530422eaf3108babc8c6b49898cd1bec1e7258421eae4e4db310ce3b829f7528d450f2309b51cce0aa9f26ceec19984ef034526b3180b24092b5688c951489ad4da25f5d2ab51988ab1367725cd38bacc4ab47608551725bc9743043c19273b051596878f83921d0a69ca34dd1e0f29)
(k 7 11 0x28a66c64c928a3b9841d41d5732d192cd36cc41955230894a14a3a6745252750ca28f1955842d1e526b65a5ca38d13344cce694b24ee16794af4cd08b5595ec9438811538fa1c5a8cd43d5c146cd43d1c809538f8d3ab894dd52d17a67a39b6624b839b4cc928abd0831c5924ed7b298384baac51d1e19d571f01c6db3b83883a3ca58293))))))
(br 78
(br 92
(br 152
(k 7 11 0x4cca3c3cb0933c4d9455e3e99ce44e52d3c9855b4650fa32df4a38f22f4cb2dba8bd17a7917a65aa9d453e02554751733e8d575a8cd41744cd92404abcccf311306ba2aa326ea5d2aac1a891f54c47e0e194d3a3df6729509b27c57a389b2529f8388fe4c839464b5370f0af689d50e079bacd54eb5)
(br 131
(k 7 11 0x5453947d291390e613678a78fdccb790fa896794d74ba92a5868a515490a355ecaa2d46762da87aa3750cfae96b4ee8a18355efa7da8d866a087879e4b51462f55d879a55f4ea03ae6edb5d5add45d6cf45948268794a4d132de49a92a5a84a91a8f346fa94db46597d1883a96b6d0a23ca52653494507923f073526d846888d47d267347)
(k 8 12 0x5711a672dc292a7a38aed5d5128f610b0d1d0e57d3e6629e8f14745a1cbbabc448afb0a9cb78fc8c5483295361a28554ba95a894f47e722ee50f26c4d84b0d144ceaa60935b0d4455d1e6142def25323ed14ace4097d14ca7b3396e0ca7b5384ee627697aae4cc1e56f2f55ee626687a794c3388f43b4452d2a1e4c942a26ba254b0cd42d6c24b044d873e9dd54449a34910f4f10e5146710a87478631954e28a655bc8c4ecb0d8cda10f9f4eeaa25a9c9fd0fa48a28fe8f28687a7e142aa534f90e0a6875b9551248310e6353dde8ecf)))
(br 104
(br 90
(k 7 9 0x4acc46796199d741f59e9693da2d244ee9a91a0e263531073283d9d6db613c94923e65098df6273d24ce419449a567226295998ab10e575753ba4d9ec91932491328e83b39479894721e3886524a5d9e5145850eb1963a1a0c1fd564b9c60f29)
(k 8 13 0x670874aa4c9b0cf418aaa0d39328aa9552a86732a0e8a0ae1859cc7d33439744e5512699d2a1ac44974849c42a4898fdd51119e33caa50448954d610f672c30f2225544d14a699e4e60e4b496c26aa48d0725c19d9e83087b384987a268a650ce0cf1f43a5596ab0a6d2e3e33ccbcbd2e2de9987b679dc97835a266615d9e438cf1333d8ea2f3bd3c33897d1464cccef1fbb93311f658a2c0421373a2c7cca47d2b4d312b9a5e32c954392e1cc999eceecfb3abc8f8505234d4446504cd974532933282914ae25125142550f33648954f61214532d345368b0794af44b88f25c965848391a3cce4548f3753a809b289751edf672a94252ab1))
(br 101
(k 7 13 0x4d4750a8c1d523aa6a2c43ab067a7d157aa85550a32b3d1f97945544af2a425b06524a66219a650a9228455251a16757aa4bd32d167a890be95d6051364b3ea211f7da3842a9a9c99443d3c31c1e3e47ca095164d4c3b86323f6b83df662213530a9426a7410659c94f2bd537d9e95317b454245e8a8a2556c90f619d56a9aaa545792919345192ab2c69a0eb554d66301)
(k 8 13 0x10711f4a61e24cc43292a2548516eaf44a0e0b1879e4a912a8998b342bd12139a4a560e21e952bc5d511267394aaa44cd2ab598b24556a206d9493da49f56a086970867719c3b8cf6f03da5c6754df52ac117a2d4a8b24fa2bc54b3455545a4b24bd448335125494d64d0444952445935142429ac9c2a0e334a6b268e244b567d242dcfe1079db256a5556f137470c9ba997a9d5e67310b56782a4cab7669095ecf52a0892be62cd15d1135198b2602a7))))
(br 90
(br 83
(k 7 12 0x4919426c873caac3aa52811a6b08b155883d8c41d7b759494905357b752aca67a7d07934e8e246b1096d1cbe67a0f6f5593d23e4b68e20ed31eaea65a28cf1634b93b67d1cb1a8617b639dc1e5319292bc9193089c8f42cdd67a515020593092f4723227a8cd1ec6550c27955a545789c985293c826e3e02490d06870923aa6e8f076988ca0e46490e74ea8d01d0759adccca51e3234c20cea7983a1d9eb9)
(k 8 12 0xc934caa883329293e8a99ccab4a8c15b443a0e650c1899f43995695c6a4ca4931388c14a907306520e2c155ac4559362bcaba8f4d2a655cc48ca723d843aae6283c7ca3a6283ca526227391364bd241c52eab0714bca5620388939d9ca5c418af4a883254cb451261752ad8cb3cb42bf4e2acbc38d1d2f290912f85ba4408e43b195e973888d245066349c8c90c283ba954af1e52aab67b4425a8714769c1d3604195cc246aac4ce9e53c609733c91e8e2e67983a7d9eb9))
(br 94
(k 8 15 0x194830cecb12a16e43aa572af28a84843c24c16583290aa95caac212655597f57841d0aab067e3ea3add0742aa57251d070ea970ca42aad9729043c7d5e47d3319a9555a4c0af474784b92c75255a220f215cac43299a2a419c99c850a1242d8f68554d54ab8a90ca44a168e0aad150a2246554d863f232c29085d53506345d16c34747d53075c865267212a4549121e556cd988a28a2b36671f1850b79da5a0890ce951944b6930a32926c7454296106524832a3d0b458485f11251d84ab20e58d134566d1e3203aca6eaa298d51492254b194625517072ac2425422cca8947956cd08d1951e312516226544aa67aa7)
(k 8 12 0x2550eaf0918caac55c04479352028555ac40ab2a66225582931455796e898f8559c475047a26ca65588af28e40adc588895bd3454aaa3a8a08daab4acc6029b26283909809015b82263e516029557883a3c7558b448095730a232854a953475b89503b0fcf689296b98d71f5784f51222602214752ca65b0875216deb14782acd40ca8b48963191452459f0102c949464d285a29191e66610a3899c8b48a5556a7))))))
(br 150
(br 128
(br 98
(br 136
(k 6 10 0x4a4a2b3e5e0fa979ba14206524a49926d2e9d19e5dc4ea5e6e046d17329a88d40a144d9334ba767ea7051cdc4d8f64ea9e7e2159eb9)
(br 148
(k 7 12 0x14d0b13c94542cfcaaaa6998851b6d20da42da66f13272ad885b480d375d8a168b1f1422c52e528c591c1cd9425e9df14cab6b3d0a2dc32a953a09b92f531634db294d0b5ab785c0d1f8a650b19d8a3d6c23cdd3f8328e2952f6d36c3c9c99e51eb64fd4629453a168a0da71189589243a93fb2a16d309)
(k 8 12 0x169534a9d3ca6cdc9f94d4fe8a1b4cf5cc64584f214a294975ba04b90414e97223c1856d3b39b689f09c9dd6ea507722d6ecf2322dec29ca5ccb0f29e9b8a38a79f9949fae63228e7f14e5bccc2e53a5250a59577b0a9b458f9195241e73361051ccb539c8a4dd6eea51376bccac1d34a38a39ccb9a9b3e1f350bbadcbba9cf60b6d1cce4dcee9b0feb703f994be0ff734da9d4a1b45b94f456786785c853d9c8353c69fc65d2e10475408811b57225c6d9bda42754f338984e4b9aaa9252539a6816741c4d9e99d4f5e6514952953514b967db61f2f)))
(br 102
(k 7 11 0x19e4dd4b690d254c3d191339f8616eaa54cc292cf42847d4cab52da45a42b59f6154d163e14a7952456945b0aa61f411492a68a2dd33514204f254da54a2c333081a9a6f69898b729254a94cf87cbc20424a155e28a8d8c90f29f691d49f93f0ea4dcca372dcf62859e0a70f7375796e65b4d155311)
(k 8 12 0xd14b997394a4b919e3a8679a4cb2e4948876792933eca4942941172a506721d7375094a5f0ebba6f6536da41dca726a54a529765ccc1a2b9528505729495b53ca7e14928517568a5e2eb995c9852b77594859c83410ca47dd52f54d159e14a5d5a6b91721dc049a2d9e828757b3c3384543b2cdb1f1356592968977594b2ca4177a28ea9f2c59615b27f754fd159f3536c645945a50ab1295a209f58e8e672ee770d610aab4a4c22649f4ea5d9628a9787358a5c9a89321e8aa915251c25c92b108eb7948ab5ca159f0f)))
(br 136
(br 98
(k 8 13 0x1822b345253694bcdc14ecf30494a5e5e2ef5b065d6f534be52970b79096ac19b85b881539215ca1425d6ec109bc844de53db3d84bcdf062e54eb53ad542d4459452d4f6a79f8949b49fd1470535ada7a0870ab59b93d09d13a7b53cfc274f62652e6153d60cdee216a97242c11836d16a2d67ea705aa9e7e25cb72262d67ea79796f14eb75466e7baaa7c13eb52768993dd3a9e7e1554f54f5327b2997894cfca998594cbece13da59754dad66f392528c89f2e44c93ab76795b4dc4d89b9bae42b6654f936b7608adcdccc8add54ca9914f4ce8b19276b3967978a9a775b13f639bca52f0f)
(k 7 11 0x4e99f0f0908f697ca6aa1315ca529d87af43467220c9f5384ec3e6627aa12c2b914d48c9741b4426ed3509a2930b1a0d7aa79480ca2a67a8ccfd3e7d097a5d06d112f41865d4e97ca53e56e1ea113f29f774f86b1a47b0653da7c196ab2f53ae59eb5))
(br 140
(k 8 14 0x33ccd162bd057b3d5a6289cc7c4e4f73f014ea39d53f395a8b556b3f32b929e4feb60adbbcfd0f998c52c42b6a7ad59f6521e5690f2b573778fd842659e2b73f4fac6161bbcce1e33d3f0c5bbd368f4511e2ad2e18a35a4733d4f5b2aa5c555b0cce7e1626798a3146798b453bddc0ef5b6287767ade1e17b651355951e17b65082b5b7aac19f35589312c57a29d6a29d3914ecf3058ab90a71e8ccddc56d96b62ef5ba6d168f3b10a50947097a3a154e43d6255459e669dc3c3053e1833b1823ad8d6347628b2d544b99e588c565ca74fd1c59e669da8f0f5a817502cf06987d9429e7e14da1e453da3a7c0c825ce6348b75cda4da60ac55b29)
(k 8 13 0x55454ed291d1c2eaa1106d1a3af444d2e294fe5549f51ed233caa86541c8e8a47c5868b234e8a755456e3e4fd473908368823da67b4794b146289eb16761859bb165e0b967a1c6591e55952971539482656ecf2ee67a9e831f094902a914eb9b6cbc4f68227aa1cee6e13747d736d97dc55a2ef230b4ddd4da9829b87b2d6ccbd4e531f2520754fe0c5b6d2add4eeb37052a46ad5385b54fc38a7516eead678a298b94e5c54d36cba9c418b694f5314a3276d60dbd36b72de5668b772ee3354a2a67b2d2bbdb5833762cbeaa13bada924dd5549ca42de8256d3794c7c12f3b4bda24a4b6935aad4d2f0ee988b7adced5acf0b9a9a6e54c56ea7379497526e0b7e0d6ccb85129badb6764a5492a73797b161f21))))
(br 154
(br 98
(br 144
(k 7 11 0x56d1f27b5741c9e92faaa5c9da3e4ee32025d5b998ca2d0932d14b494a83897ba8c92f2192adc89cea20e3990ca6d14f41cae24d7410b6583af4f3370c3d4eaa16f538f9554f456996be2467326e0e5a50710b7554436907ae97a799bca43c8c94587910a8b3e8a326c13667c384d9e6ea6d13e32519ba9f6ba29c324f229e79418a745a8d7ab9)
(k 8 12 0xcf9cc4e5815169a9b2a254452a768b7728a9cca44f94f57eee2dd7214f394de5e5353994c4c2dd3a534ad15a850b73d8c951d4a9da285396e97a767204e9dd4a9b14d3d89d52a9db31f32e4e53a2ae48ddc556c6a78a539d4ca88bbaa6a5add164627b5d1369e89b4f54f3f1759ed1ca393f39853d0d365fcaaa9c64aa64e562162710d6a74fd6e770794c2453abea797236537293455a44b89ee0461ee713514bbd854f3f0974e94fa2b3e5e41c20f9fdf89bad4a7b29ac9ea6ed921e56d3d9f8b4ad44fb666e9794c444fd0a488b53d8d69353e5e84fd0a9f568bb93f3f13ead1461423dddd2ebd39856a7c34d945353e9115b13ea79f858d74f2b513f4fb665213e4fd772c4ba20f8336d744fd466caf57319))
(br 94
(k 8 15 0x54ca1a3ca453a662629bca42e6c3330b999ddcf6064a9db33109fa9e6229c935089fd85075cca6a629c2554ed997c44152a7aa8a798843916650a36cd3d075c86708fdb593411464b83aae51614ab94292341c34a5d52a712e5448725d460714590b7710b4112e694bd4ed908f10aa725db294972b156c84a284fe8a1573f99ddc9ed05420f29fd1c1d68ea312ebb8bba8eaba0ab5b212964cfc2d485bc8ea2d69fa15b251c10a97a3b64085a289b47bc93f6c95d5648456b657377145ad81b2ad584d297a39212d50983d94214b9bea8a10ad9b0d054e042a9c976cab429db2b9042a9db3610a76cca56319)
(br 102
(k 8 11 0x4f42ad42cf9794f1936513a5a853b252ad94f663112aa0c9a8a6471988d91b2678a6aae7749d4c589516ccdcaa957a0a3c8fa7a5556d6c91f14ed9458554e69911485a8aad5b2115a51d07589772bc33cd92d747a0ab456a3e8a0a3c1ef2a716153a46d90cf0be60e8ed95093327f1f0be83d1d4e5728e28f3fb5856b653dba8308ad6cdd68a0cb56b66c3410ad8384788553ab68e2b5072ba2b6d347b0ac55719)
(k 8 13 0x4cc94cc4d30b0d9464ca469cf4fa07b4eb252aa7098d4c9f94897a744f77f2967a849489f67820e9f679f6ba29c3f933364f65106bb0a6214d07ae9f53ab90d3989315395b28a9eb3c12e7367abc53929679070ef1f0ad9dd26cf39b4d5a34c679b220ea73edb4839b250cba3ed746c853a0c8767ab5732114e27e7d2b59e24c50d744f91f142cf14e67de4d9bbd346c8d933caba18d319e0da9539a7d26ada287d06d4fab41f4f6a70e228e794fcfa10e3d8e22b8929f508afa7e57a7d5acf27a51cca27a65539475095ad39499b564678a3a0c9f539f44fd473e9295dd65679b35d14e29c20d3ecfa189f3eab57319))))
(br 158
(br 98
(k 8 12 0x61ca2a8f1f15b29c4fd0e0e0e30729cb0a467e16ed12775daa825d426d16ed12ab5d9c8bd2774b16227769ae97a47a3ca462646244c113e58a77470a4b05620c141d3f5fb2d8e53190af897a7dd68a5d5554e66e06527e6f719d8899792a876a52c430e8b48983690b238982b513789d565321091cfe8a4fc5ab04234a12bd466e48c234f72f4e87325e11ad990cdc1be5e9d4f829db241aa7230a2a46a616b374f89f6cca6c613f5a8914bd2132d14365220cf892645393ed997a7490932516b20b791a27120a720d1b234bdb3371374bd2e274916cca6aa136b524639d1491a5e136b539890a4c29e4697e14cb37126615220eab50db8550ca41956e49a767311)
(k 8 12 0x58aa7570afcde83330b74e8ad2dcb4a9e6f2f095283478fc244a96251e8211b232c426616dbd7d4ad055617591d5547a2c64506a6a28a72a6589379d93759682adb8856844ab4aa1526cab4cb41aac8429cd35a8d929e89cc565b184fd3197abca699e98ade031114548855d3ca588314e509d6ea2868b29a386cd0418489a08eb750a93291b4502c66f3b112b2d055b71029c6556aa42255ad9a091f4dcbad1653559090719aa724651d2315aaa9094ad06de51c635212ad5458db295beaad45050e0f65b18b5a3965506ab298c8a11b214550ca4b794524694ad54e83a9d8c515522253a68819512a9137a990e4be268353d5622bd))
(br 162
(br 98
(br 136
(k 8 14 0x6d13e2529b21d8c25c9b4893f3f0a39194994a7420e20e8533a6c4860e9f4692f48d3ab9163ad84652281185464cab19b69a1328166867cbd234eadca99773d939247632690702c8a5165a90142ae40c692123c2b644118d6cdd4b21177542642650adc8ec663559a88464ca9112fc6c067e8146907123b185267f2f809959a48c83cec0f73f97a6d3aa713a2752e2744bd2926f5b2ba5d6e09120eaa649ec3993a8d2de99cbd4620c17d164eb254ebd)
(br 144
(k 7 12 0x57c11b5babcec41d7a27d5b292aaa186ca5ca6a165e57d49465379d82354a569cc4c9123682cab5b22353b34464a94c26516d2651a5eae51609da7c4b94f2f32ab4aaaf4ab750bd879295692919e1b2bd2b6472faa853af467912ad64862d4faba6e15a732e6ef2f292ab8d19bced1b511579d8653265e5565309)
(k 8 12 0xb192216e97065a5936a54eca4ba84fed2ad2443994d4da76531f19e034712c9c2a754a294a4ade20cb7a2c855ea9c56cbd519cc28c9dadc9da9d2228c9da9d929d91856e724e450e24bb5d272c4939369a29d14e41ec62b6d12a707a3af6530909f177bfdf46894734e267e0c2d6e8f8920e56a9b659c85b93b2eab0cfd4e27ead337126920e2724da699a41f3614f3fbb9ec51851ec22c39b6ccbf3f27f6328e5fe7f3b53a364629c4890abd107b18a79fab44ee1e8f8ad34d944fcba313635e90158e9a7b13f58c6da6840a9c42885a69039956a7e5319)))
(br 136
(k 7 10 0x2752a10e9d509532332304ecfcca7b53b24526630f098a32c94a80cb3f64a755150b3c165920489954ec98cb649f83da9c0cb7353d8432942cf978c9192950329576964a845de9e0f6951153626c22a5e27f8527e5bdccf6a732aa66301)
(k 8 14 0x2dcab14a666629d2eab28c9a684bd5acf27e33ca556b6456b24568ad9b8226d264ab4324c24ded2afc29b42bd12d115e0d624d12af16544add0a5ccd93269a19f752244fd4a4fd9ed93255a95069b3d2f568b711e5b9741151e32ab6ea5948d0d6368ad67916c2a9a0c7c3265e29c29d932f989a253444cbcad94e56d4114f2f699412835ba8b3c9796d554ab23ea2d956c8413f999a71233c9fcceee20ed927e8393fcda345391215acf29f4216355a9db251c36556a7468f78915e08ba398408b31cfe3e58dbba39954e2c65867ea728eb7842a9cceab6cdde4623e47cee4cece5ae8ead23e3b812b7780c7eceaf0576c2ada3a3c53848ab5b22c299cfe022033f028a9db3234293f51c10b8d30856985b24fe03750b3cfe3f4d4aaac9893f1b46caf6c215e3267f1f4069a27f330c69855b1f364b3a6701ba9968319)))
(k 8 13 0x175151abc7cababaa89575465f130a8cdc29c3dade6f3326f31898ab4dcabaea14aad22e1414a2c50b8944b4498b12abaeab4d24b49534dd120c3856c83caad92958fd0454cb7808abc045a54180cbe3e1074991c2453a0248d0a28f23b78b3b65312c73b1476c9632355c649d86cd56824ecbbaaf411574be3f8b2aa36632688cf364cb2a245a9d5b6f5586896d1b33156e94569a6b51312b4d197d944d94940b14838d9a098797d56a7212a248e763266e5dd65055c3cbab252ad903ce149bdd52b0198829d1ac543c275314a942c916e98c066711))))))))
(k 0 0 0x0))))

set_option maxHeartbeats 0 in
theorem closed3 : ClosedState 112 238 (0x10a000000000000000000000000000, 0x2c0280008000000000000000000000000) :=
  (k 0 0 0x0)

set_option maxHeartbeats 0 in
theorem closed4 : ClosedState 112 238 (0x10040a000000000000000000000000000, 0x2c0380008000000000000000000000000) :=
  (br 102
(br 135
(br 89
(br 157
(k 7 12 0x22e11d1e584ce8109d3fac409991d12a5398b1aaf8525b07242aba73173f91908f372ee4252da3c1cc191bb6aaf1747a348ba0ea1177023c1a836125a47d35579b89311b49d94ad8addff5a46c49d548fbba34c19a6abac62e0738fa6d6e1fd83839bc6aaaa94929127551796d4dd2127a47c6d2944882a8440a15364a60e23c47a541271b469635513d8db563297)
(k 8 14 0x51c4a6731f149286524a63f530b96093b4b0a147e971b22e2dc46c5d3623eb761ccc62e8e29b2d9b86707337ade3e1295bc7ea61574d90a4a542287329d24292a3e13661a253d94b06960b9969cc5262e2356e4b52e9b26e4b56ec399829a7a5f1538f939999ce37451614498225ca999d2626d7723c6f0e64d99c54d0628c9b37ade3e30c3792e732371913e13b4b4ce2e4ba6c1164a4dd1b94c1d435911f08d2871747ad8a6875a3cb41438ba389b8fca6a64e48fca6970922e232a1044b4e2f49999570234ba4c52ae625d366063220b3783a864a11f051425c8b920ea1e99cc256a626d3da0e4454d965b63))
(br 91
(k 7 10 0xd62ca14266c13bd542674560c7c8f92273037b0d126088942899b04ee9d12e0ae5b2942765a9754843a12536771f44a54255450952dd365a0fb3b0e651c7d124b41532daaa3f3360ae406542ac52e03c99506a508d99832a15069f0b62526542a5d82c5)
(br 97
(k 8 13 0x5cc50a1c514b8c94cab112aa90a14384dcce9304ea3cae24a799ba856205750ca4498c550a0415c87509ec8f84ec15428954d3421251a865229aa19588f14705b949ad0ea99dc1c10f1f4d88f25609f22a3c654d86f1129f23c8f370ca2a73723c9295794a7d1257020d3f479488f9da57070650c28fa29aa106276d6352926194a1d42c10a94189ba0c3f8f91f12541b1428e634151a47d2b41a3cd21073716311f3b9b99d260573c8e68320e9b06d1cd069f2122a62b9b44d8f66160a3d42a5)
(k 8 13 0x28c9f41c23d4697077409090968f508a90eea1418509cd2651a9421625c9d20c45cee43b4cf60ca8946a844ce3e5091f4e96547a95364cc10d1b96a0c20c9b2a610e69a2a3e5aa91364b549a788712b4395b3d843995374d10ea794f3d8438ee654dca5a64dc8dcb44de9b2b0a7d4e932941a853ec105f2b93b3b8a96283bd3c1dda60774983db4c3ba4c5aa1a7d353e155a686a97e2ea11633185f8ba3d4624a4511faa9548f942a51559c8792a64a9d0c13b9461dcc649a3c28eca4dd19496aa1193bd5526119aa9c49ba8b4d2d28cc95420d3338d35dcef3b8f99536b1094d5d2d0da142873ddcce61ecc11832d9983bac628450ca433cb51fa99cc609173b86099543334d91f25a25a7ba68a6cb52983a8546b9))))
(br 105
(br 141
(k 8 13 0xa12a6934fc286569708d0a9a0e15311534d368b98eea7a4d2ea703b9ed422de9996794a853ec103bd35424fd310ae29a4f9b4eea14981dee6a7a4c4e4ca3bcec5353b28a2ea14b94d04b28ddcb9844d36cb4f0574fd31d3815d2215efe93bbced4eb10d64ef1a29e8a23e4228a90ddc4ed421ad1e972be8ecdc549120ae899097721d3d0539da3a8d36a9e7e12a89112b1112bf8afc94d53ba866225415cf61ac8943a8444828a25620f77326ea79ad42224b10964090e4f899dcc6b3da8782770f62254e4ae545892123c9554cf69aaf11f28a2e4648be7c4ba2f772f896a3f3739845cf6a92049089525275be88ba34570a29d4ae7bcba255e25c46a3c478914b9378f86345e660d544ac42251e8d53df42c67a8c91676b3)
(br 139
(k 8 11 0x7b5083d91aa14db040f33113b3ba5e6e4cd450bea306e4ccbe975093903922673452aa27265a2a040b2779ca745083c9312cce4eed54dac4226d23e87a536961aa085634d0a3408d558cc6661133911d9b9ab334a8a2937929316ac8406ef60f68544ccd42af1129e811b496ac84b9a33399d8354e21ab692353d2bc842047b28c1eed347579814663f39a58af25d2908d4488d1127b4da744ec1ecaeaf4491d0af9b8dc974da04464ba136819c84ba6c3181095cff3b44b5666b3)
(k 8 12 0x50a5c143213692ea70ee508a1a692d1434798952c30a128921af89fa9c31a5e760ee3554321a6ac45082351ea90d54383bca53e21d3b46a8642c126e28aa990858ced29848a714eb108c95d1e1273b53abc5f9f82ee7726d02af1421dd46c326e424da4e4a24252b26c6a94676b19883ba8c29e764ec619deee19c47b0c56cce8da3894d6d3313751d1e24d4f3b2babc19453cfc790ca9094463a687726c19cae31a7e4fdaaa79dac5120899491aa10289dc4dcce3bced629b60840a3c15f29b08af448832768f9b8bdb264648ce4d1f3b15b47abe8e570479be7669e6e0af44a04b1a399c14c23e76a4a251a58a9d671f)))
(br 130
(k 8 12 0x4e46599929ca99da5a08d9d85a6a783b1ace7f2504087360d4e4a2e69f9394094332d16430b28a08d59dacb9d0e6e2de9d28650e6345287379c9312be4b859dcd314edbc58d31a4cdc5a582262af606174599c5c294b70a147b0d160d285a245485724aa544a3492a9a214acc954d25a855e1739dd1414b593b823d135946cdc2876d61ca58209b54accc1153509693ccc65a30ca591f6f0b7b9d14225863bd4c12dc4d26621451658391183baadeb99cc30d3a26d822dd1757a26b33799853d4d4513a40aa42ccc5348b3378b7418b3205494a483611823ca925b6526508d59c645b8a5ae6474dd5e1cc1334695e6eaf1273b59a267f1f)
(br 140
(br 80
(k 7 11 0x46c5ca538914184ae2a4d349b8909cc46ace3616d999ec9f13eb3236b1baa144cc9da672d9b84b9cc46ace364b43d91b555d40fe3528cf64fd35729527e9992f5365a486764ce520da90a4c10bb9ddce6af0554373b46ace372502376f3b59897acc4a92ba4a8e7e5a49f917599492552f5512e8b93e60459b89174fc8bace936d9995911e2bcb39fd3642d5)
(k 8 12 0x14d59c7c2256e215669112a6191b59aa42831f1271b57812a898fadd222524dd2a571268f549370929b52699c6c4cd36d558857e344ada416c91b99cc15e7bad86aabe7f335c9e43893d11fa3d76721c4ae899ae65b61024c6d6658a170a45caf2c46595e8383aaa49159c6c57a6608eaf9f88bce49c88bce4da7515e9559ae6aa4fd2d4ac57a5a8ba773718da08579b50714154962b39dc6e4a2dc4ecd249acc4d92a8f84de673f12a45cdab357ae5aa8d2769b8af276b38d8524d249acdaa11b318699facc59abd2a12a23d0ab34891b07511e8d9d93b494d22f71b49acc46d6611e7b50666af548b308f99ae6af1336a9372669cb562f490932aab38d9330d242acd1e24d332424fd12b36aced6297))
(br 150
(br 80
(k 8 14 0x46c26e3ba7d824851b528a2c2e0e4948dae490c24a35f2925c8549730b46ec646e9e205814fcb9a283b9371f849495a50708dddcee2367b2954f410b985a377112b4dc8e11e7b294ee4951b83a045a204d2c24a34d183b48a9a292b90890de6373b20e2e45cd161614b41172a2d1c20ede5bcb9988a9a2d363e29a83aa499ae6368723e84852c244394ba2c7d36042b16d32103ba169b1ba793b166619534346e0f29)
(k 8 10 0x84a944fc92c1eaeb315e2bcb384a7251092b0d4a2955e51cabc1d6663037dcd6623d0e41c9cacc8da54eaa905797e7e09b65d8d43838318ea27707b9d8453a671b47d66b90878f8a957e5e2d333242629730917254d16162a51b15284c8676c119626c3bc6d5e11d9dc1d6620eb327a838b3314372913628d8a870b38d899c6e9e316562ce0e4d9d5524244ce5f210b316d524a64216cb0a9f2999c6c5b890a95961cc9d4dc2d8297))
(k 8 13 0x11d106998c12ce5f2115e24ceab29592dc93112b39dc6c0b373579260770f6af4dd266621446abd8311b9da4567172c64a63e2d73116b137af2baa6c7e6317998ac9dd17159a2cec2cd73318d88908f34a52d53148b8932d61de5ec3136b39dd94af8a5d662e06952da4ab88fb4d66772525e14aa5a37732575b1263058614a8959e16760a544ace2f459093f494578a2dcc17287518a353cac26e730a2a1c8ea3579294eca759a267f1f042cec1957229c77a9d363e1124dc7cbacae530910e948b312ba6dcd4e2c6a7a9c418b65c92287c385112641836a4cca1453b44a9c5c8932be7620caf289dc20c93a2a1eee306b9d344cc2e69abbdcce6af11ab39bc6e82a1))))))
(br 92
(br 95
(br 153
(k 7 10 0x98a9a7f2bc22eaf4d89f94b755365a790cb8ba8a4e52a4745094586d3445eaaa2cc4da2bc32a6286d15122ae2ca62869dc1cd0ecb52a742954f9695e21e2dcb4234f6afaa86d14d3a8a69d68a7b50aa45ba1a32251d53a7cb61e1999aa843aa5f550d5578af2561a4f6a1c0d1442cd54da6e356ab3109b6acee2ec1)
(k 8 12 0x43c4d6131726a9b8a52746a2949a2952a21f17aa888c3d1750cec4e89a23b2d4a90f425432b27247498cad9609b98983175787f13183d1459d5536ad3190f24e9611245d36c765a14196c3c4be1317096cc60e41e3255498a33098b8a6cb61f3b0d26584d93b2d35a6213b0f50cace76323a4fe224760e4748ecb61627426f3b0f62fd3eab2d87896c744ec4488cac9cc1c4a53a58c792745354aa196c3ce753051c5385a56874d81acb54a16e9b1432d01a9b542277071652b094588396c4e52b1114a277074a90f14a1ed2a35aa87535cb412a3ad34f61d496a560ea15484a91283c44959430914a0a28da659da568728e9da2e0f2d2229d8a195850c1ca596c3d3ac3))
(br 85
(k 8 12 0x25a6d29422d431b23a8885365a6d29a488de362961f370a94c4da52c5c5284246b2d3e9090db2d5092b16c47c4423d2a58a854601e46b1d2dcb451a86870711f23f4d368adc4451c7d1227e5f2baa9a2243d4307044cc5078d86d23e17d42734de7f452368f86d4de621471f2629fc45133948b5423a27f438fa8d0e4ecb323aa38388bd541b507c6cd428d0e28e0f2d3c88fa8d172a65987f56d4707848a09cc2873f8fa8c848b3a5c5c27c6f178ff0748b2c8fa0e4ae2e1771754ca61734acaf8bd8cc612317237075992b15339c7c246864ae222cd438fce42ed5e2bd1fa693d9d88d28a59b56231b9b91f46c2de3f53236276c69b4b0937446374546e0c839073fa8b2b9692d20f1123e9a9073a91147c478ff3b6aace1ec1)
(br 80
(br 150
(br 97
(k 8 12 0x107464439553a88b21c93890a2438b341cea4ac59c6450e53071add42aeafd8cb9d161625483a8e325ccbccad3100bd2a772ba65b9a33098f813e6d18a4aaa7962b2a69d89da2cda314955497c4ae9e50676792a6b7d8e1f4d143839452dc878586d4c42d371328654d97195d163e0faa514f94b5a6d20ea92f2257073a82fac78932cd61ec1094d155536845924408daa96294d0a5cae9a9dd5c3794f1673bbbc3d2b11)
(k 8 13 0x23247eae5714a51a1c111addcd160ea7f599470714d95a322524fdd4bb93f4d2660e06d4f9034d181184da993290f0368de3687a333707ba69dc13373399660a27b26547074a85991b43c7f4d06129f8936a654abb04fc1e9a16f1b10e6612936a7c41d968b14d3c94d444dabb3994d29ea91b4095b2985330951b142ee0e10e9f9591b2631f13e4d887d3f124ad318590e660fa629450a2c7ed3913293b2f3452cdc4644ca23ec50ed74a392b8387513ec5ae85366e83c6c27d8a41ceb11c29b4516168fcd4e61573f9d566c1))
(k 8 12 0x147119fcac839671b11f0ca59c6e220a28d2365d6ad144ed4f4a90762aa44a90e09128d0e94e24ba57c6294b29ba8650daa520e8fa569b092568f89f08f2bd7647c488379468abbb99ccb38d853d1786dcc2ba9b9894d45e8b1f99cdc4a861a555220e519942ce2e83a5428e6a8b8a33ab2c9596683b0e13190b38d85d9460632b61c1cb3a880ca73a2a9e7b0de26d292a2a2cacf62dd665153b135aea8b2b83b0d3a2cc5160e232953141d53b45a6b0d5228c26b07b9895c1d4659aec8f8a5d36520ab9766a0bb35bac1e56c384821e9e9f28a54e520773d9b49d1966a9b0b723536b310e11d160f6b721d360ba4f83ac1c3dadcc3a0e87bacd65610e9b41c43cac5b93e4d8a2e050f4f94b0d830f))
(br 135
(br 60
(k 7 11 0x277572b8eebb25a9b1365d54d968314a6b79dccc27daa13f07295767313a14d8fb567244462cb69e20e62cb51f84a8c8c89caba9ac1c9ab04d2182305ab29179a69ab2b88841c9a304d36314715c29936b7a994d95d3c2392a608c58394b3b9689ad344ad3326ac3aeb73a6ce44db041679cd2d53a6c24a684396f3960cee3ec3)
(k 8 12 0x1075365612aaaa746a929aab06b22b6b346c4f696a9ca68b1109cd35694e84dd55822a4b483fa6a7416e9b598c89955529a948cb6961b068a0c3a6ce454d872984c7c21cd217473268a327c4393e7d29a10e4727d8a20e60a7ceaa9069618949943b9d5829da295b29b532b618b4183cae132d1362a4c1598c122eb35d84263f4513736d345bacc55d370a98fade8a2ef399ab050761cec9589ac252b10759c6c6193a1533d4d5826911b5d8bb54ce6999de764ec7326c4c89d9bd6eb3276272c13a8c143b0e3e13e6d20e289074caec288752733b5985dcee0ec305bd4e769a89cd1d353d88fa13474d48ec1968511367512d839cc9d84dadc0cb71a29714d94495a1d82c3139ac88dce44ea732d9d8b71448da5a7527656e6f17a2ace228d))
(k 8 14 0xabc1c306af0918205bb8b06e7451363a94a2cd8a18c556ae7521d8626b7921cabdc4858b8d0460cd4be97d868b1f06352a824bc54d044387554865b8a5ec1a2853acc5387f14550565b18ee6d5dc1c15faf3294b06db2cdf06c19dc6c43897994c59d883cec556778d3f8630ad9cd334f2aa3058b3bab86098c83b0c304a93aacc2772f36953a90b24f43912459cca628c4da54e668b1120e1b4a94a82e27521e0e49c484de76210539d93a10acc3a93a2746a29d9723c9307b08a2cfc55e56516770788c7451eaa555339a8aad3c9cad33b5d859d544ed6735488b32671710e2672d3ab0d5241c57accc6a5a12b655563ec38494d4fca69949d8a396cd43d88f83a5428e3e83836a8d3347e6a21c999ec21c84d35466daab2c21755579339db5412db3aab2f47eb612b0916747d2b39449391472d83b0cf319)))))
(br 96
(br 132
(br 135
(k 8 13 0x12b11bb2cec8d847a3656852ae157b2ced0b95cb45b93e2ad1e156b741d375325a4b57e4ac258aba7e5c51d565f50885a944b61695a748bc351bb985250a11b4528b3550cac95cb6c614a9f149a792b25adca4a5a8fa3c9490795a8455b0e4a60e0bf29a3a6ea68315712d949a4874f845d1a770ee5dd4f3492b43a7c2567f8b8469ad0eab5088d94743a7c5dcadd1d0eab47822d1a86a52a112950a1d7e10a215428f0858baac2c4ee51d0e8b99536d30b71a53a32852cb45894728e9da354a69478a6d152111e4ee8aa9cb48388926e3ea5a772916e25345087219773583cad42c322e11c5f99e8e2e72d2ca94c7ea608d429430d4851f09b50a3f29a582862e5f54e360910ed2f1b27244a7469985488b2a84b2a1536ab042cf5070454698a1bb289b176a3c1e725954544a3e76b3)
(br 150
(k 7 10 0x5b942161b18a5a99cd2f5713fc1953236e3450c3ab8ab5168e2866597943262a1a7a173ab9cc286e6a19951b4585c849d82d2454fa86862b6a1a8a28721616d2a125e5f2910ea983ad168e9789b11ea96981dd1f4d28e43a9b450ab9cd321de9b530ee56d3729509292dc4dd1d571f)
(k 8 13 0x2768520e8bb2c2362e83895a1c46c5c8da570741a84838854d86d4d425e76659427512e8548acc486562752b4192bb18599634d67717aa811a858bd144be1a4844e98a4be1b17a48218aea565a0c2d3299788508dab90d3d9a43dabe2eb3a5afc11a50d168e04d4ef57afa86520ca31652a11624396f1fd2e16697b3cee361dc51455c36969499395a143283face361fc8555cec13b4d9fc8755889159b2a1cae2528734894d2cf6293214acb9aef3546a862e6045151a509343688baacfe2849a0eea194d2c8b855a3e761853da84ab94da41dd42558910eb615987d1544ed62654dd563ed3)))
(br 97
(br 135
(br 80
(k 8 13 0x51c8e26ea92ba0c4a44dcb53309f2b3d906b70691293ca44d621a69295069f0796aa1a52cc0a5b3394a1c9a84dc8e54de49bda64a14952cde5b6306f9486f4e806534ee7372f95d1614934d9422cae894782d307a7ca50f3b041d4e4a909214aca3a0f5307956a0e1d5133747895cd4478591a66f254e85d6573534a4ec95216a83ab5490c14a7cd46a808b9f43d3c92495127d0573ca941b64a53e6a1b6d226b57909a6535906dc2a1a4ad570dba72436515747a7c29447c892b4f966b22569d15f4ec8a4444688b274bb7132924444b5cd50e5967669a495f4ec6511e92da4268699171f47d651222c55495aecde43a755241d332a72b26626cada595395a7c1150e4cc4652841d4caf4f08a6a8b6a76ea4588fda54b2ba265345)
(k 7 11 0x9f0fa20b2944a744b68e8f867a5a0c1a53a8d25209d34a1cb39d9371471be9617cae8b24a1a91a878fab48f83eaab11292869a44384492245d156f1f32837adc2dd2b494b20b2449bd524a51f2532518c44698874693b514de694ea6c95822d5a4714a5695e3e9692b524a9a671f25aa492bab9534ce3f450a596d8c16745448ad13a569857f9c8d311f569bc529354855a8db2cecd28f))
(k 8 12 0x98c7c4d4ea948b5a46762768d9589dda49da3435676949de5f210e632c599a53a44452c2d3b09a9a69345478446766d26f210774466e0db25296d27926aa2834d163e0d2a590d24111a2914aa9d53aa920e1371f41e8a41e9f2950cb411a6911aa1129aba6e7790850a3c459361365688ea147cdc15a44a851e571294ec146d246d155a28ba713b267a71f8af3725b77509de3ed325292854d5c5cd379dc465a25a43667250b786c86161e454d149d8830a1ca73787439292868f11e57ab9295b8948508ea52f06b277047d64928d9bc8428a9d5493bb49530895bd142b4e61e41de436b057cda3d1337accce3f05))
(br 87
(k 8 12 0x4de0b331732ee1ee9a287773acdd42137bbd0d338288926d4355d14166a1a866e2ac15d4d90ddc2ce436582cec82943908c49aaa11aabf19b3dc16662c66aafc5948d55c149b846aacbdcde862642466e8d59c84555ab339d87b296ada3482d0c1aba3a58bf52ec6234aba1ce469cb5a26d2112655f84c4cabf5883dafdab33a2c5c434afc9498a4b4721a19663179986529254d165a2249c8abcce42117999b6630d045d1e63a189ea87179993323f7339d160b0b1430e6999392769159a5c194329b53329a1215ddde77733989fa2566a19b88d0e6971529d9560cb334ba3cb30ee069b4a527332a865b1b)
(br 82
(br 162
(k 8 12 0xa14b47d13b2aeda629946a90f4b56985b425117eb106aafd0f8bdc45f8ab9285f9dca21071f82821ccc23cda831219b921829cd435921e0828d284509170a42c8fa346a850cdd0539dcc82d0e4228eb3c3c2fe7b1718320983508ad2fc21a848b8510565a3e8d91f87c36d24b455d2e968a1c865f5f13750e433b2664ce6e87c5e926918396899a85aa978851948f88520cbf7114741f0a6d0831561f492761941d4bea1b88e4095424b4a12290f4b69269a9ca42fe662fca6055a36ca851534dc7c1f434f6ea62748fc18b8a935395cb506a9)
(k 7 11 0x4951b06d85cb441e4a8fa360d36923f4996d4c96996256cb55895a0d43430a4c2e5a63447c5939ad242e932d508969970b09b9bc7e0a04dc354265c2ca494265c5d7f330cb9688b9b8a799721558bb11eab236105c0ca455ed294cb61f53298524d365236cb20a32d57433184d87f16e13a6ca77b147252c587d3c25e97218a6cb998a3a5e99c84369251336590cdc99a43051718d96925f3390cb4e73b))
(br 77
(br 157
(k 8 12 0x11747c59a2e1aa7f88afc1fe4a51e2f0509151c5549d589667f8b8bdac5471626a9554894ba2c5e3ed3011ab3bbc1d2f88cb43c8fe22eab26858cdc4ddab2f105398aba5c5d6651c6a86a9a68e0f2d53fc5c5888d2c68e28b4b1e62e163259bc7da72116228e8fb2847eaab106f5890551d1f46a3c968992251a58aad660875588f34d9428e8fa3cabc08653ea345553a554a3a6f1f32ac5a65dd571a65dc875b20ebb9fc33877bb9119bc7ea70f23e0871f4a4a9a7547878a11cc1426587a3ca286534a74b793a5548f1968ab14bc23443a84b169b562f33)
(k 7 12 0x2245591147da69110d1fe2232c2dd5532a0b112c8d3414d29d0134bf112a6cb559b482a960eea5c7ca3cada72116523f054c855a64fa42c829a53b2d0d306932a868a9288fb4cbf0ee20a7b8ba84da45c8f91f5892d85d1432d2d85c940ba5ac8aa13d96f054e96947c2e93a45da69ba85ab33))
(k 7 9 0x10ea109741ceab316e599532a71f167115593326753044aadaa83112b350cdc1a53a0b66d558a78eeb7629534cc83a42835089d9858fa244fe230759c1447c8f96d560653b93eb1629054f56645c871298da7c1948a4a415e36896aaad42d3))))))
(br 98
(br 132
(k 8 12 0x2571b048cad318dd7c41f3b3b15d554da1b73a2af55185c4d74e214707ba83da8c7321d0b2908f25f29034a9cb347a35321872b0e660e3f53073bad143b94f9793f4ec16d0e0f2950cb424cb320e54b0e521431786afc59a6228c54d570b1a9e5cef310910734c87b2352241b0ace3e28a2665331959390ef3b12258da44a53b5393b58cc429e764eec2b38db4c96a5224ca3ad89dc84a9a772dbb8a111e48d8496894a4c7325a94a8eb64ec95a53412a6949532dc29c423e5a12d32a8eb6995281cd1a91026a35224b47311ea911a9120d8486afd6627639d1430d42a0a768f2762a68b2d09312eb39dc6ca9a6a2a661caeae28e5a2cd532c2c39dca60f0f)
(br 97
(k 8 12 0x252a5034d3c1269a41e234594a849c8bb29452893495084594529652a136c841a7375887b26e26e7745a944966f315094d2d32507752c9da2d4a49662a19689bac6727902b4b341e530fa2886c141c4ad9b9aa791a650823ead829e4a152967299089492b87c1cb39ca445155b3d89159887a2c4ed172d8390f0a587d1c96c1c284f68f8286232d83845c1c4ad06a587cdcae19cbf28a3db4c459267902d418de1eda620e8b5fcb4349211747b026c465b07a2a8502a9)
(k 8 12 0x2dc9cacc36a521c511106b79ba840eea7a6642223079cc1494a4204cddd4f1b0a78de5cee5945893953cee9e07758a5e56d301c5113aaa65a2c40eb2dd0ad2a9698ad05725a814baa50e153452ae9dc840eb374ee364a49bceed29891b2362a483610514091aad598b9a4d11169bbcec5ccada2c7d2b9fb4d231d050e36362850598a3a21f2921a94ab68a17e810e32923e9b8a6a86360db3743c5a64a495424cc6e768e9e65a24425c6a0e75950838a84da355225921e8290b25c1ce66a12fcac9ab3b30a6425f4b46c92a8737989253551f12dafa6f4317f3326e06b576aa4e76799089325abf0691aa9a47e4a24d2e4b57f451264b8b35fced52a5)))
(br 106
(br 97
(k 7 11 0xd320e41c50a968b0f0509130b5f9a61073ccd444883a44839a54329222107509e64b51107508a15a4d21664ee0ea19488f911b48572b4c2915432944d161e9d020d651247d5a0f71f2fd0f03cdb43f8885f9a651087b6a34d2894e898c7d0f48ce45291f23cd34888c9a6a32528ca16af0bf98a2c565293d894cdd4a912b2529e54321)
(k 8 12 0x9d242b10852761467f0d26f99a762e9b15a5248b93656ce53a27542047ab53a90ced32af0ab4284943d3a254af26c484f31943d62252a52bc4cc99c655e28d334dd3b3c85354b3b0fb4542c844cd5e9d5091f0e641c6c1859fc7d1ba2a8458c99a5cc64c48915d0737242106a1a2c3d22b705922e4a61eb34482cd12a558844e14295122bca52cdb5421ac498978babe7222e113698e83fc441fe23319ca6c4c834a042ce1e89a2a94998509cc59859a068a58c409633398ce62eaf4e81e493589429b13b6989910aa15993199886a8e8bcce16af21e07939a86e643436cc6661a43dabc4f6768559a9642bf))
(br 88
(br 97
(k 7 13 0x1079da9b0911d5295217ea2aa69a2a429732225a7219d93932cdc51642514a554a120a152c8447e9b091526990950d1422287d4e724de4243e1241c83d541b542bb17ea5a286e7648448a43370652961248d14c6812124de3220e8d11a55244839e61e8f019755b4c7492a23394257e15a9b87b9cc7da614550d349ca8b0720eab94288c94266b759854d14a28a1d391ca297416e9b3d96739a6c7e1e9d)
(br 95
(k 7 12 0x45ece65d8a734508b914553692a2a55609cd16126d21279328496d31d43c12717aa8d61a56649492d4c516a71198ce449967094ea6c4fe42424ca2a4486665318c214f628484a14feb3408548b34526238c253aa5193326a749a6624c4268a634089724ca3ccd3a5a40db6328b09486769326e55569a284bd1696d31554ea6e1428514d4c6729da2cce2eaf)
(k 8 12 0x277332ab1b15a4293d54d15212224488b97c8ccee3a9102ad162e244a95589c8ff1725d3a9b04893b449371f13717a2842c5c4ee2e53c7d5623e5f044a7a7f8b96f4b94f3b8dc242cda64ed338c883aac2729569cc52211ab32769521e255a646c5b26a9d509a428e1e154d32ad2a43c8bb4d664d487a74a4a8a2ae6a85509f612424791450e2428f3379088584a854a05f1b636d3050e7e6d2b86d8baac45d568f11999857131bb9dc3d8313bc5da6a157aec0db078482771b48c1c146489bc9b8b8246370983d2d5615e48cec57c8424507558ab42c2632cb)))
(br 97
(k 8 13 0x252598a134d134511f5091d12b5f9a682d15129d1458fab62d63cc7ed247d66a920e8c90716944c7c83a9e1151329a289328aac9535164a2774594a84494d207350d1652b3028ad22aa0a6901bcc32922a868a894e88fa5345125509055163f690693e92509d94a574550c1c19d0228b294eacd530f21e5ad29548af20d225b41a61e9d13b34926a9232918388121e5163f290d24957e5a4af69a0a9d04e9bcd3228634aa0a91286478954963e7944ce428eae55ca2d1da612b5f91f69d141bcac9e4d38fc16b6276253434ee3f05b4855d02a920a9159857a84469429115745850d5d5e28522890baa861e82847f0b491028d123699b9e54b21)
(k 8 13 0x26f1f2d71732c9e90509150932142b74dd3350cf2bb12f3c88559afe4223424d76a12242fc5099619d7f29408ab24258e1ebf44a1446ed2242a194850d059691a2a948c85fc364216e4994abb232cb8d844cdc2ae9d2456626ebf07359aee437711e104912948f0b369cde4365046c84e6125bdcdd1e65c7c2cc39966a15d815e6e48517399334bacda71b9d82456717166a112942850912852760acb02365723d528d0ce2b84ec85b4cde362725490b658ba0566d324208d24d0214a469cd12b30e669a66a18bafe8aaf26e12954cfe3223691465964cc2752144c344495eb35f82baec9713a20519052469a52222e42da5190ea2062e8d54acda71d))))))))

set_option maxHeartbeats 0 in
theorem closed5 : ClosedState 112 238 (0x100040a000000000000000000000000000, 0x3c0380008000000000000000000000000) :=
  (br 92
(br 95
(br 137
(k 8 13 0x11116553b64111b2cb6f230575446aa7d0891fc9d53cc49d8d9b093baba2226ca598896a9421cfea70fe993e83046b351553fa94655092c26db24c6821174d7128d0bb0b5065a2350b2b65ae621b74e5d2b6cda82730879fd3eaa592eea0a6a66ca294b41948872ee94d6c55eee7f9394510756d434129e83cd65614183aef5b10e573568390729e294e72dbb9fe770f0a59d8a52891107b4a87e25e95d093b4d0fe2f65b07f5b2f6ad99c473da6497ca64e2644aac45551ac1294a28956c9ee2e0ceb1117238ce8d05725b779d9fcbca4e15e7e7b838810fe3da644c907454a28d0a13fa954ebb)
(br 97
(k 7 10 0x9fcac52a6c9586d4aa1c3791a4490f107a28bd36a1e5912b658879857a6743a744e95b51cce20f3b27f0b8e836d350787a2c5e8679c93b8e915164d399e4e28f1d85896929aac54b0a4e4eeaf319582d97b4d10d5ea961e7f)
(br 161
(k 8 12 0x9a8a0ce65b154a41567196c745d8a0a1e3b0b2168e8096a111aaf45d1423516d95dc5c2aaa0c76521418e964a399ca08b66caef172711a2346f55894c54509572d2c74122f4b3f8254b67f22eaaa5b4543cac5fe4e5048d42c9399e72454296c2585032d094c1d17418e845a7414a573fa5445cee45d5e29cab6ca35765308a94a81b08a3996586cb15aa820f6140cb5410ab60824a9c96915aaa644c86aa53fcac9620e8d1458ac2c3c8874e8a0cc4a0c1d153fcac8aa5a11707a0c74b207f969292532da3853cb63b07155868a70a76cd1f172710e1b29d5388aa82a5d4493a0f3b3fcacce115469dc5b0952d8953b9fc5793a304772bd1b4512745457e2aa746817716b14ab657663)
(k 8 11 0x97aec8bc3c5d9078e814a5796ddc52c761f3b08a94b1d1e97614a2dd3a3d0ab83aecfa2ed4211d96de44a9364ed5497a82a12ccac3068a2643ea94fe21c22a599c97913233cc6567f5e90b19c3f93b1d2164e88ad5442cb24e92b313fcad962171d12729d1a4aaec3053a11735a355620e8aa34895387911ac14dcadb225e3664e671421b31755aed0f24e339272b7175d9558e852cb46c9428d5051d87cec5150f4e846b046caed5611a4322e3396e6b4d92711a8e92f2fc5c45e5a28683073fcace763))))
(br 135
(br 80
(br 89
(k 6 9 0x5fa7ca4a79032d26a9d9354ecde1354eeee8d2967b3fc5c1f6529692d378cb99752633354a49dcb4ff0712912d4a4f62fa79358c88d26a949ed36b7)
(k 8 13 0x1d4a50a5858f69b12da38959ec4ee928d83aec4f89fbaa0e20e4dcb52b52d8c49c26eeb4d3d9491367f12b93aed4a0fa9f30a4aede9b83d4c9da5a2537502bd3cf74d9382927dc6873b99dc1ce565de768f8386f06f939dc1ec8d60a1c378e610f6f218871bcff074d89a837a11573b9295364e1f60f534f8a50a9c7cf60ee3b0ea62e34d6c15bc4c4a45e4657a5cc12b272f88cc9c5d97c8e28a949d50e2576b28b292aacd15393aecef5b3d8bba8e7b4a52721a93d2c4d7021ecad85fa3916535315b2ecba1ece72b83a8c4d88fa6e9654d27898aa9945ba6cda22d4a09da5257459616150e6507b5b82ca750e9b0ca4d6da21c43a7f0b2b608b0a4f5312da388f5dcecc1887b788f5dcae0ec3))
(br 85
(k 6 10 0x5044483552b642ec7d1b30d554de41d1e11247d4ad92ece7530a50fa4ad1f075ea8c5e9b20fe5b0febd83837b056eb3)
(br 60
(k 7 13 0xa31539cb0a4b539baa5444576283136cd54ba8776284add6d2892aa4d5622555588847e266c98755a089c9114665a950959692dc096247e8233acfd3e235505edce1a58cd4f60bd145114add5134d29a1648f2222535344db29b21aa321a4e5114f85ee2d0d51a56ea08b54b0c5057aa36285189f5d9dc0fac2d4d46bd9ac1c0aa99d364ed555bb66ea4b51f43426caa09b39b650249d6355a685d9dce2a5)
(br 70
(k 7 11 0xa55d8d94d94493a0e2dc9f609d405b4cc1d764d89f12241c7766a6c52aeea613e5547511e3396e514db66c673182448d94b6be47c9f26d0e4b49686b26db2c19a83f91f0726c23f7f60ade771323e2ee0e0a9296763ab044ee5b072688f93ec128a4fc1cb6c30994ed6e8b91d47ca08fe54cb49a12d5c4ea4ca76b707f9dc1cb6b3)
(k 8 14 0x584a0a544fb1421c531cd3654d130eea309d4d93e1dd466522e5ed1451a54f75b13a2232d4f4fa3349d3291fa282a8cab19a90d47c8f2a651987552aeada3f134a9132b689a7c16e736ca6c56d7aa313d65e4e96896dcc9b8fb0cda08fcee26951874544d345b895c9d3e4d8a91d45563e9d61b049395339a2651489a1a7f4d8576194b4ac4ad2d269295e9fc13622314ee2a7274a48f5ed6d470714166e3e1131fa994b14b66d534dc7eb62246b04dc1a962ab3d27a448d89452d4dd5c2267b77a98a0a6e771f5b84ecec46e9623b7f12b779d9fe0e25b5b1774b26ab14762eb3)))))
(br 85
(br 165
(k 7 12 0x26c2b9766f20e22e8d3a88720ec7a2e7f958a29b28b5d83654f1b2522253da6c9d074f8117ada457a6f04895d7a13f2745db2870bb579176ca2ca7432362f4cb1976914e1972b97cfe504b137b664e304d98b8bb1b245cd95da2c3a8bd838c7c9d172f9fe86630ea27cda0ea6f5484d91a7527cfe0be9b11a5e88d3289d95cea7f48acc5e87f3a8a0a8e2263e452c5221bc2c5327f5d844c9c65c1d3ea3)
(br 160
(k 8 14 0x28c4a57a252914767f5313959929476a73b25a4a542252915ed0ca18a1a1ca1b663a2cc59cec478a73f9462dce75316622a8751d0d231f2aa27c9894c35abad54a24c65a73a9915176a516322d2241d761645ad553292a9f2ec862ed478b0bb3789f28cff53a1c9c8f96e838939442dc35c9ca273b1883b2c93a0e53a9891122b7177a9a9e9dc1d6617ca109f21ddc2cd421b24308b2774f6c94eeea723a48adc2f4dec786ca7cbb218a8b64a72717b07a1c6ca396e2dd075089fade3e4fc93cc41ad6e939cec623693cc43056e30531938c2a860e73a987f0971b2ec2964e49f0ac10b2d8cb2a864f310a396d8210cfe17a6348c1e862954708fe0e7e2c77d98c9c8fadca189550c1d472b)
(k 8 13 0x26a9db6430912544ae46a3a910a183aec48851e4e915e91b2632b6c86ccac5dd1d288fb271b31739d8c49c81a3a2e5d9172ed6249d3e4748aaba9fa4f4704b2c6631795a8c11d9d9d4fe11f1728e4e62e83cec2de771b48acc51c8d3a8a391a7547686476a60bb27ca3ad88d27ca3c5d8c8e8c7d1e9e27e53430ea5d8c14f84c5467f0be658a673a78235b230f554c4fe5544fcc46e734dd4e4e2af774f45d9668d073b18469d51d59cee2e5dca30bb32a7e2737d59cec2af478a89f29d155d9424e57b4383822b876ca348ac74608bb98d4c16d1a8e8a9304bb2993b04693f8bdc88d27d034727e83ac31d21d0c2ed1a1fcbb8e8136c15095b455b28d27c8ac76c655c8a8d9aa91198c9c60adea67316e41c5dd85118e9074fa8e572d)))
(br 80
(br 140
(k 8 11 0xda9f02d9251abb2829126223576351224f9174b44c9f57627c4c8c69251abb15fa0a466a0b3c3a7ca0a444c8b346aeeaa65059b64fa61e5a0f281102ba8634be7ba68d4144f64692410712e3432d7492995d8b2aba0f6bdc48bb4148a54546daae81e6ba61e5abba684b4c29915d4b576584a5cc68f4dca94b2cd3b12f545774dba8b98611b733752bb312ea1b533819a935534a88a31ec6db0cfc9688d30e769aacc9aa8e44e9a1446d15ba6e6cde2166daf885a8cc3a5cc6aa75)
(br 150
(k 8 12 0x2b694c1c93d3c52a8b3106d61b222e826b0a6526ce629b1f2629b659532c713a7d5426e26297272c713a98948e661c9f0e9f20e6089b14e1ed0ea3328c10bd438a34ccc4518e665c1d8a52d4a14e0b613cdc4c0fe6599536732c895204870c11835739a653e51c39b035f07b54d4632c8ba0e73b9839a3c77af8cc28a9ade4ada77618384f9ccc3608c4d85795f6626f0e6898a39ed0b5196ceb2b0a0c4d27a7975958468d47d0ea46b15310ca52d260e265b11821d5534508bd871229682d9268a79fca314583aa420e7506a950f6a5b0b650249c2671a1f46563582599fc53a0e8bd145050261d3e45d2739966d911e1fd322a5022b72715356e4e8bd54938b3a5907ade6c4ca2f2b3da8f0abb)
(k 8 11 0xbd17b870735b8cb50e0e6f1474b1131cdb218b0751d7c3f8cdc4c4d96e736c96f2a68a590399451a1ecb330c608f61ed461ed660ba591f263291835f0a1b1653470a1cc50751cacb61955126cb68ca1752a594cb62cac1752a1cccb62d54de9129622651e17314bc6c9232b16d98a5687af8a1a971b107a1c4d2f10ea58c1d0f0f27a68aa9941d836d0cdec51820c35fc6a96529f20e5286c8e641e2688cc453d4f2b289134bd2720e978a32a43f1465193a569a1948d9dd672560ee39d7e370714a294ee19457e36a58393c8dace93d4e761023fa9652bb)))
(br 140
(k 8 11 0x22c455b2a721648907534369c5b29b03aadc859bdb215f21b653e1d4951229bb99cc98a562bd2d4f8915e84dcac38a45b22eaa69d46869a955dc4c1027f244ea152751224fa5716c323e1942067e22f395366275aa94d1399f93197c2c97a8f2b8a893e6c9f504b9abf2f12f28a2e4d44fa5e751dd2e1a41ca3a5693d5448aea13196aec9fa69b12a498cb67295336af92f51e1651e5715c5a8c556261626d5784fc4c9daccb658c9f8752662a2765b83c4c165b9c1e762455eb35d833a5a7713e245525b618102350a2714d8554ca8aa9c1c62a83a6cc7630456aa9b22aa7958af0a2a75d89b29c7d48c4db28d)
(k 8 11 0x16c3693a16d9b573640a783a2cb626d3f41db37127227295524364e24aeeb55b8883dccafc4c9c9442bd9a2edb26345ec281171ba8719e907257130da24939408e26318a38a1c9c85d9cd398585d9cd39b9946c34128a41d8331a7619c9f439551522ad157614f0722e2c3712560e7f1073f9b58a1cc5dc4c44eab3f05398ec689c1d156cc445b86b4d93f41c9b06dc6ce4479453656e1bd372b3382dad27f07d59ca2318af8bd14171288c48152b657633e4716c2af351b4ca994f9732e63f8b75736436465e239faa89f144126aa99d69b46c92ba2aab350be2ab5729f4528aa4eac1))))))
(br 98
(br 134
(br 135
(k 8 12 0x4a53558441c693c8bd26a6928d4494c849490756e724e4beca48ea7261b09474a64218cbd4748fce4674e242c846d6ae2b6a32963f29a0a249a941167350bb518975b93d22f3559a16ca1465044bcf526a508d3f926b3ab95b0d8e16824c93d506c2a505845e44a0d6eb38f8c30f35126a0f6524c8799ce441473a9cd057a911494192e10a20cd2995992149c3b8d3575253e1dc41c7d4ac129e1a6c1af9499395310a41d5bae94bc2d06520b9a9e774194f89b04a7c1e6aa1)
(k 7 12 0x46d2925e13e305235f2f63763061d2c6a6d2838fd1c94aec20e2e4be8229d412ee2614794cbc2950727176145a4b050717a5afc52849cbc34947392529f44845e5ea50924bd5f504e221d1742d9429d26899715a64e2ce2f57097a5d175985152af41deb653844d04586871d528a759c7d22089b066a870bd45e5e5a64f63169938a58baed42d3))
(br 141
(br 105
(k 8 14 0xaaa5c4eeaaa727b1716749d3e49c3bc5d7614550cad2e2ce93a7c24a42143552424d48a5f26c11425d843e5250535b2a849ec453e29c48c7c5daf444a4c94a8a448124daa725c65d2e730fe51492bb95a854a44d3b17a9709f4886927d32a707f9dc5d6785077508b2a85114f89dc7cbd16190961a2994a093e890b0a448949cf54a0b6990a62c4ff3b13b177433fc5d66276122939ca8a90d3c8e911aaa433d4bddc4d5428893210aa7276911424ca942464ec15d853d0f7759e1e13b42a449d90a5dd634f8e8b114aa11354c98588a4494a76c1aada48893b0fe1dd22bd2ca596c2a7e6c0ca99aea838d5d84eeba57522a2d7e7254d2f49ca8a2290d7c444bd4ba4f41959a76344c9355884ce35436515394c7c284b11438536c441fd762ef1f1335348ceeab31)
(k 8 12 0x890ef5514fb4ac22f488d7e6214a710e6b732eaa910a5106874b8a7c4c5ea9e8353883044506915e95c418bdcd8574b9cd6f2b0931ce0e44d6360d0e49d8194a7c1cee641a4230420d82a508e419ccfe41d4b2560bcee8348aec049ced3dbb9dd4a4ecaa9e4a9027d5626135b9ced26a18384ad0e94d0495a0f351354c84ae829aa850f6508360c453e2848fa9f412273b4f44ee9e9e94fcb817d3c20d0a244895ecf6ee9730a24450cac5070a9ea250620c4eee65dea6733ba9425ca189895d153d4d45712e26a3d4c91f0d32b508ed06c15b91329e2f51fa9add17024eee7f9d84c9cd6e2ef3b8ba343f85edbc2fa2693a98bd22329a793d53c037774880ce7b7758f7e7f089a24aaa2665bba4c30289dde9e227532de7b6f9da5d670f))
(br 71
(br 135
(k 8 13 0x30caeadc7cb9d1c45cbaa228be1573a48ddab7771777f23f75167579ecec4f8bbad89f60830ebebb83cac9e95b8f93d0c196a3f5ba38a516252b0cbb1829c8b14e4c1d391712f7788ace7613ec12768bd6c9aa770795d14a3852b0e3e14659c7eb610750b0c83aec96893244a98ea3eb39d9171225088c8bd6c69b049dc1e57611418f859c742454a41d42c39d89f64cd30c2adea183b0e5617aabcac61cee2729025e7b77127079d93d2af1396861a77072ae27b574ee0f1394837d9c2bd5c1124761d1e3e2b63fc1e5753)
(br 105
(k 7 9 0x4a4890bdb7cf45552229d773b1464ec4e676b3b38a30ea14ac34895eae56c2cca5aac4c5991d0da9152ced4e16150c6f7707550b0c9eae6244a719f273ba3c7c2854e476ae1cc30e8e890d62bea539a5eb628e9f0a152a5d822276f13f5f65d47142aa8994fd5e632b)
(k 8 14 0x41d46b7ac32b2421cc5b58656872268f96128a5d44656bd17695ceccd9065560e33f5324343959074ae27291075386959839acc3993243a7d822cc85863539669920e28e56a94b8bccac4a68a25387aac1c5d85dd84ca2ec9f83883917d8d841cebe9dac3211864b9961cc61b2cea4fd5c44ca38bd16564d107aa841c96a32aecb2be9f95e7c32c839cc8327eaa45c51a76a1c1d7654c8bd8c8710ea32ae83b0c8892e18b85a5eae839ce578550cb451e8612d527273f28f43b08b315712265913931136398d862e13f2d12227d1255e7b31065c2a7a26488a444fa253d98d4c1bed227d1255e7b298982dcfcb3d04b98de1bc73488a750c4396553cfd07552c2b993b5988351d1e3f05)))
(br 148
(br 57
(k 8 13 0x17f4709f1895870741a7c3caba8f1f2aea3cbc0bb69a84a329e9fcd8b4b4e5e1a6912aaa3a85872716927b2d9795714661d1e3e185b4cb4c2a9f05131ab85da843ba9e9fb4b4e4e4f4b0ab628cb7528b759c7c50a5a134a2e16234f87d4c2656647409251b08e30f12e6990f25c93b4ce29106697a6425ea6c152841c49c9ea641d875517f471a6107ad95ea661c3d433b0c1a8ca9e1f0a2a745b797e28a25eaea128aaba95a60e2912425ea84abd6c6195751c1e1f2b12d47d4a088af56e971211c6eaa5448a52cc88a7c1c7320e2a5bfc3c4453ed34895513d5d87b27eab051664fb4c389513493f0f4c8bb4ac37a6b550bf3797bd31078790f9593141eaa4d1319595b4c57e83d454313)
(br 43
(br 80
(k 7 10 0x10f4eca7837c9eaa20f5b8792b17c95a1f4f112a7c9d07532564ae965f955498a3a4f410ef2d41d0c5b557a08bf20f9b5da5627d5312e4d5836d8792b2fca9c1eab1324e45d1f26b31a391387860b0a7723f612feaa12c35d6ca2aaf3195b4c1131f4890f4fd0a43d2bab8c89131f27f2ba39112aa7721e899399b4b4bf035ceec295c3e0ec3)
(k 8 11 0x27c4f97e4b832ee23123e96c850647c459a5a6a505eadd2e12e41622b74f8289fc4913b47cfe7152a244193e52c835394f49c5c52f57898448c341a94bda9e3e27c608830f241a24e2a58782f42f67a31bd8499c512a52c24bd1fbda72a71264f53124f4b88a7da69127a8392d52c61df488d448988761ced7e1619692d55726c12569794e93e144ad2fcb93ba38aac4444d2f3daba4f5b698712a655e26c11578992769d6c498bf25a9f898a99bcbf61c1e1e53c30e7b1f10fa794e2aa87d6eaf130c327f0a27e9e504c19ec9e0aa9))
(br 50
(br 80
(k 7 12 0x5ed15351a62fc5f656d360d7417f83c3cbfafacacaca3aa66cd0e9d895a1d4741d876b17627707878c334e579faed8489834e057617f5b50e8e2b655e62d30a3aea4341958c187db4304da4b66a18938983411538393bb586f262a3cfd86bb550c3097d4d4f2db43938a316996d0e0f9b5d81b64e9f09f6991f49e8291aa8a330c51927a9d3ca79461474fa9a770787843a8c5290ed330e5785)
(k 8 11 0xd25da7c1dccb4b81fc971dcb53ea5030ccf0f4290f1f52e43d3e53c21da682b0d46124484aa7152a245189d93e97598934ec1887144c7d4a05a9f1dc5394a931611a54b3b14e0c48952c7c53967116989729c52a1e770c327cdb1114a29caea9682295873b167a08696446230cb328d131f82a44989054898208720c8471166c12265f88fd2d136991382e6cf6146a520a529ec4e64e9589cc9e0a1bc77879a6a62ae90afcae9474ad4a57522d39791124e89c1434a22d312f908e260cb53e99))
(k 8 12 0x2b26d96a0c4f5068b1969713d6988edf4515864453e8eda61e30c2964e89a7e0a8909f5b84d662d3538aac3d0517e829ed2f11382a7cfa16469a5b2f1ed4a1056097b6126b3134a644f8b314a2dd671f4191d07a88a7d2e0895195552d74f20f24f47b7d08a27a2942da4b8838e1427c6371d2859a2d55a65853d17a53c9f93e1425c4fadf0a16f85d28f4aaa7a5524e4ee2654c898fd760a9125a30483da66a21ebd48490b068a4144f97695f4c87a579f10f8390fa7a564dae857d69d6d15355766214f56d0787a0b5db0943105cdaec28ad3a5cac5293e27c5ea944ed2707348a52570761c3f0a29425d4a4514a489ec529229f045458f2295225ec9f36b0eaaa1))))
(br 57
(br 169
(k 8 12 0x24a95050b389985033c7d1d30d84526e225693e151da09c54b0f07520a8d4f8830a227e0a8d2269752b0459833c7cbac9d4a294a0ab683cac52c7c55d1f444ea296771d878abc4c599471f2ea4f8419dd472782a44608ce146abcacabc4d2e49da647ca7c9e0a16e47d666710795d461e992569d8bb4ad7a8292f0995eaab7596893a627721f0721f2ba889396e49c5f4f10f4b994c9897ad85ed052d98cac87c1c9a09752d5d412169692d979b155cbb556571116e282b795c7c4d6ea9785ecc622222bda085dc460a12293122bb27da72716e1dc97969079381a6761c682a595c3f0aa1)
(k 8 11 0x96acc898969d51a9f1215d93e4852e4ac34c4d7e1a51f69a9410f5eadd2e4ad4648443c936152a245a69e4f67614a5bced13216add3e422963e41e561134bacca3a5e23e6725ec260a95a6912568790f12ec2cb70621f2147c9592ba0b2c60e269f84fd050b95a5d0e14996c2c5b93f4bd2f13af89712b4b88325cdb8930ab092489a628f96397c457a485491b45d21495a3e25e26c115b41e5625759908b716e4d8fd8483a42978b78fc4676a1))
(k 8 13 0x21d1a9f10f3b99621e8b3492f0cbb89712c8db2d47f2225c8f996491895c6c25990a9428ca56989f2d6a32961e891072ed4608d90a3a975988fa5624e424f493613054a28c44c934ba9c47c92428854b88ba5d4644d3eb30931a42764be3fa590926c247d82a569a4425cce554428851ec745299c9f1139a8a5c5cbe30a98c849223e5725d114e676916989f08514ea59112160a2289191c288bacc8e98f2e8994b3d182c884136d549aad212f3b88a7227d834987ac41450e09743a1412d87a57a15e9312462e49c48851a49593b8785e924d252c95cb48b8c39dc3c43a10bd45c922f51710e248f8bd519076458741b0853d4e9110e9f25b0f8883f90f12e43d7d3e2ed7f130a521e1e2947f1ed760693f9227521d3e27d2b4bb4d82a1))))))
(br 96
(br 80
(br 170
(br 58
(k 8 10 0x27c9aa343f89d9fd22b31526c8da3fa0c9483dcc62e13e55d3e4e574ae99417586778fc14097accae8a2e71b9a845f0a616ba54d8495c4652d311f2772ba28c3364619b4958c383aa6524a4b99b23d12e1fc4b8d1b4c89296469e9d9ac3c368c4d4d296c895aa68a153419cc8f1296cd74a92692908a21cfe6cd742b72b11a43c1d561068720ec34eaa4acaa694cd73e08a1d4d4a6aa42ac9dc195310e24a9a64114ca6268b112a6115895e7821dd53b0ca70b2d)
(br 82
(k 8 12 0x1074139883559b46502f9ec7748827a0a654590d0ca41fa6330c32890d32e14e6bb0923e8913882565fc9cf649107a9a3cda0f636c14ca0da3f07e7b0b216e833692c6191a0b7419b44ba4682513993495a8222820d568d11a43cbb229f43d9132a6d3229c4be34e510a21924e94c140e6494fb34ca26c46aad0f0838cc83a3556831271f8e632a7cda7f0aba6931828a3a9b2d24fb928949071a4cb6b25953147c61c9e8230c32d74c6c3422d3e489b65257)
(br 50
(k 7 11 0x1170fa69aad11166a9ca416622a0e44488db05129438fa30d3a2229d2c9744d60a43c918b896e259124e12657498891f4ac95afc4d51f49eee21e0f43a0a34364e6369352c83d91ab313a36b0e1e1869d12db98d99fa35760fe39aacc305f0c345e7c928d4894422c7b3686d1650f18d36a7cd611a3d9f57699)
(k 8 14 0xe6571f43f8da991292b93a5d256256ab2762e10f83cac2aed727a9855a1e5dc1c5da0f2b8da3430cba4b41753b670ee2e9251a09d178458bd870f15394a7c04a44da2a6ab11796a769488d2cc5f0f1173d89d95cab46aec598ab69a44fa1441c556a99074ae36492e66244b0d1658da1a46eb2948912cb0f1e8ab237594a455ab2948f71a4a65a7d055a6e1e252c326d3e1dc2aea707489b45d92229f594a4469223eaccaca52c387a766a451292e9274d51a47c51e3e93d4c1de3e8f23e26e4eab2ae2463e55c832464e26d5b6161f2936810f4b2797d3da0c9384594a6b0f05bd3c823b851174594da453b05))))
(br 134
(k 8 12 0x44e824fcc4a3cbca38a09b53e2e614529a59f576053cdb8194d4d1b29e2a60db81a7ca64f1387cd4a6a8e2c6d397834b4e6248682234a0cc445d772fa285ced2d35054714136a7cb989d5144ce4428a5225a5a82bb09b9396653d6d18727a9a3653ca7b072789c3e6a650b30bb41a6a94aae9622e93b36bb11a97a4f636991b236cdaed6323f47a086f2ca536da8949c52ca5aa71fc2ca4c19868ba5251d830c3c08bf29a994f181a785369f8194c9e261733ed4e373587a140e236a0cbfa58938a6d6e5f632eda620f4711f41e8e9108722729c6a7c4a626486364a43baf65ebba095b49c2278da0ca61ea5)
(br 164
(k 8 14 0x93d0d1a9f0991a5a62ae82bb18d5592b4ec3c90890aac55cb68227496a9aab54893aac2ae5711087478b796f2b3072755d0499b694113ba0a3c25753235324ae22256968d450d5393a576da0aaeea52cd343c978ab1570f95c4413fcda35569910e49c1cf372b55d06ca852829692b13e1fd6595d0443a2e46cb459676106719589f96c3d1e2ba6503091457166b208b2d5d565a09c45da5a4b6ea14b43cfb590e232d06ca8d55a949596507a8d8b88511a4288532e651e05d16477958cb0f21e8b4e84ae5b130571fd3ea395725a7f958d95dc9c5d93a06530a6d85969a141c858ffaf13a42de6570fa9cd445e5a25b634f811abf9aa5b170d38bdfc96e357655c45cca11b1755d2c0d2bda98c69f6b32d958bb994bbc7d2d16534e2e646772b29e2ccd38b88516b34ab3c195cd61f45)
(br 152
(k 8 14 0x1125e89097b89b4b4c3697a9093e2f5215dcb436871ae97b411415e9415b46d252969f4961674109a2578511295db57a2acfad348894e153e4b45ed044b712a0964505569127c2ce8f5eaecca2ed291950e842ec7858886567c4d16f88a5785c4cb4eb450514cabbc297e34e5eb4ebe17ad313227e52aba58b7c6c93aac958bb32af6833504b90ebd17628f89b291fa2da5a613e6d69494d745ea524ad0b156bdc4d169609a32d7432855d74e36523e5e97f45236949761566d03fd4f235d2a74595e16820fe8f06dc2d04506564acd9ae8b09a643a528a5e8b4d1e424af0b8996a9489a4e44d271273f917a2a0c25e26515ab4462e0da5ed964e91b1851687170ee5fc9d7616534c5ca1c9e8f05)
(br 162
(k 7 12 0x1a6349d55d484b1a1e3a88bcbeba8d25aa905e9844ae4285228ea2f5052d67534854c7e836d087a8721ca8592374208b5d25e9592bb5af4c4b2a25ed65dc352277f2267752845d764946c84d216482d742c976bda099414b592c90f28f2128f2fca91f2772129645e1ea0caefe505052a43289321469344ada64ae824ee1e2c695d2c95cb496a770f3a95f6b446d2b47e82e09dc4ae1ea0dff1b85)
(k 8 11 0x21f855945de1f1f4bcc297a574479577511a22d950a20f851596348d3697b6552cac9da564ad4a4ee1e594b2cec9dc3c9da8705478b286546cec46cad57211134aca0c3c6a484ca10fda8d49095682aca65cf95d113b188fd961e2777515290d96568f2685063e2ecc6aae9f0f09df04c22768f3b98755ea72bc2cb4a190f4b49a1574bc28a9044d1d2bae93495a86116836d141bf896d3e1e2dd5d95e150a0cb2117687e1431b8587cb441d765054ba39756154195d754a2868944c268a5adc4553f0a30d4f90c3e0b29))))))
(br 134
(k 8 12 0x8364c41df421cb741a6c3f93e0578b97c8fadd22b30659c45116f438d815f47a1a2c4dade3f4113e8da3e23e4fa95360bd8da5e9705f3f8a5dbd2e245371759b4c8f8bd5d8c34f88fca54a23f535588347c94a74a9893d4db224f6307f93a3f5342aaca094793a5214b54e9b3d2c329157534ab418fa9536514c291bb2a142169aa3826d0ab78fcf4535478fce45b8656c9695057542ca455e9636557a98b9d24bbcf62e20f538dcd5670f0b2c3cbb938a56985dcbc57c5c214fa90a530f598a3c852f1772725e14abb07f9ae0e2f490ae60d4acb129879358ba4ed9419291474182bcfa8d5dc5c11abba582bd76a3a36ab2728e0eea55dcbe8614a69554d92829494993c3c8b8a5364af93aee26bf)
(br 68
(br 158
(k 8 13 0x14b3529cb4c19d1f0f090c3d1e13b59c3e361626d1313181c9b51e9b0b65e9474e69624495a0e836b5589b1676b27295939afafcb1a7223e8d2689f2d8975eb4c2ae3e15b88c851f2fb2959c3e8a651a68788f46859b4c56d670f0b369a1e8da29d451da61568f87846e9687acc47d9cb187da397e59447a538587da47a4ec95afcb4a92488a3da45a473993697ac2894d1d2ba2b4c11eb39091f021d6e42b3a281629745d67212f70b0f3282bca42f5a68f12208536ab1a64ac54c3e3608fdbc429b55d944865647c25e3655acc1e8ce54a3e1f85a0a1458e268ba4e15da1a3c2bc935313facd144ed5347c3e3e12f134e450d538fd1c44459cec61aa71f36834986b35ec3e5305)
(k 8 13 0x4ac50e57411564eafc5a4b64acfe2ae42d312b13bc33188faacbfb59214ad1f0f058caefa4ae8250552a6887c8442e563d21f6911e0e72b55d06da12e69a3cb4887db4478f682abba9212570f5a45f9a64ecc8cae1e6521e069c3c8a9b55d06ca851a6a0c5497895afc909132568fc8b4c8fa725f6570f32818e56bf27295b4c698ca8fa7223c455f6570f46d14a38b332817ccb454545bec6a1895dbe8a6da094112b1b49d32d1432a83155f88f1064fb4b6913e1545b522bda095747c5ed7c2d9478fda4cb4528ea28bda0c55a60b389c442ae4ecb0a2db57a5b48895e65b8a44286b8ca64e55ca9c46269f24e0bd32d950b8b80b3cd996a66999e3f4727ea38ab287539394d595432870b8bce60b31))
(br 62
(k 8 12 0xfe9120c2348330a91aa84ecff6ba3acc4689158a6c0ca9ba2895c84a94795509b3991f2b4b92b0af8511a9b55cb42ad224c9554b890ac454d4a730331633b95aad362771f46ca9a9a471767347b4c58d3b8d95626497134671884bc6c4be169e0615292158d14165189962242aad362c6830ab2bb4c9691a2434932acc4747c3c4282ccb555528b308bc3d669b2aaa53285d8b387ac457a35562cd131a52f94afc5994a2ccca8a87b54c89a0eaa136a52de562cc59ac42e88365883b2d675328ea1ae2b292704d91f5719caea72d5592b0ae23aac8b935b4aaa19c9739847d335512e1cd32659ea9eb309948867081969346952848a056255a6da60ca9b4a49d07350d134e85154a9d2acb222ea54a4a1aac972b1564c93a0aecb52a0c194ab4c9454eaed7f31)
(k 7 10 0x27454c7527eaea508daccca4a4659663baa8cb196a5a089d06d48596a596aac5885884dac4ab55368690fe554abcb49a117969fcd29b52b4c4d95647c2ad1f599d522196ab2cd3a13e3499477039c7d064fa6c41b2d4b050339fcbb2ac4be7665ca54a18c58b6422755414ae731062ed133ba942ef0a329a53abf)))))
(br 94
(br 140
(br 141
(k 8 13 0x81041a9d32489f48794148a24aea7a9d8a5ab2a8db42cc7348d74576733d97840d449ccc4b1a68a8cbc42d04289233d051284c4a465e586835d1764ee1f4dc2a54a69222c49d907a0a451206d4493331087a669aa0a04506de5794d3eac45061e5da84ca1cc9c8812c61e6710a8320e0d30759aec1dec2262679c93d5050a914ad941634ca735112e93cfe5e1772f4e69a49c58ce4bb0963ba4e91a0c54176999889721e992bc5d95e951762ce1e7d58847966591667d14124989429671de729548895296ce9749f883a5a640db73b4d354335)
(br 134
(k 6 11 0x13550aec13524e97e3492a15da8c1ed2f5db649cc3ca89414d76221532b091525f359ca441b34d0a3394a850922d2cd47a24565123352ca9ae94aa4bc51e5f650b8b629548cd50b4b)
(k 8 12 0x43c58e162ee273f15f47122429475dc9aac53221458a66fe45d0f47e9a595172cb0f9ccec698ee33f6334e7211741d8d1334eff2b089266621b43f97b24a24a92885495e8916625c6f42d2b51a55220b2249229506d98c154212f4285da169a2141cd774d0736ccb70a9512b4b539328d920c5090a6caec3b946914ad941a89a2bd121644929ad91414ba452b1528e04d10665a39b6622fb0b9cc1503611274890f22eb334c59e2e962a30f21fa126b719d82ec9236a844494249c9cdbd614aa44418c49f5424e56f263895652245b290f2724fe8f1f10e1670747c9ce2c51e3f6148d2c2ee9a21f3d428bb12a91b2a0b3b048a255d42931b2a6b2ba0829b654d51f87847a15767d09da151221437903394aa4562ab)))
(br 134
(k 8 12 0x244a129e2467b1b09ed8d07271179a8a6d0c509164f651078d9478f883a0e4f531292a25bc6c2256f1f4891b51c2542c72fd2a96c291145898a51454c6c2918daed43410993f93549db245c97d042ce294be1a5327f13193b65074ba394b9cafc2965e2acaf9c8791313baed42286a5c5c50c9c27a9797898a262e2864f6311b49e6a46d1fa0dc4598989e5414ace522d328a5d52a5cc226833d8f8972cc25d074190750963598995042dd2e59a4424ee6a1a9c6e6a26b692a2bf0c1c4d079aa864e0ab44d04508894f50b7514da0a7a29a42d070aa5122181a6ada6550cd6530f)
(br 80
(br 176
(k 8 11 0x89a2f0518da0cbc4ab0b2d141978a0d150520b1198a44828a6aeaa5416521128313f82883a5dac41848912838288f699363f47024c1e8222253e374197882e3545274528ea41622919883fabaa5416520735a73629e9dc1c83c471b8596aec11e40cb6ae5052d519764b4ea4c4246baba824e34d2a46cb412ca2ec75c2cb52a52d4111753f0b2d24451da6093a52de9fd96820ca6d96e3496d5d4a13b25d044b9dc3a8caa32825294121c9f9655060e25329268b2b)
(k 8 12 0x41493d8c4ca8a2a6264ca972fea989932c1e6a1533fa654b2b13a5049d0e832a0f6912da6967539a92d82895849559fd4aa2aec8294a5dc82cb45d54b2b0ca9688f1a1a6a742735b79274aca6aa2a525b0520e398308d6ea68527a6cd6a6a2c3c8d8a728e4e46d2717852a0a7f4496f29a61623455060e25505624a2a0b114888941c911659397e83e2496a964b4eb4d25244a0e99a3869c5c16d322ec9cbb9539391749efe12251127a994b8dcb9dc51652858a6a23458d92d294a09a7654d64f4f14d446820cb650cb452ca2768b8996c1d76504ae93a9517e4a6962c78da0cd41574edb5419aaca5e56d16fc28cb4130b2da2e2412e35d5da60cb35a58c4d4e5a992bac2c465731))
(br 74
(k 8 12 0x4b65eb3177a3c7c588d3415220a52ce1f1f1332da9891b0a3c889112d6a8d04b2504216d6574491f23f6154ca9a1e43ed247e0a30b1fa095d222eca9a4562ab1b2b48d92c691a097b5a5a611eb3162651514887d245636912224562122b78f84496442a45674187c6c8d97e2acd3c891b1394455791a585dd7458d06bf0912e854e8e832ed32d3b48cd534455022a9225d2fc28d06276d95d88ac4522aba08b0927a9b4c446565f911222cf9648ba9a506226155b665a1fc28f8db08af08597e5a8a9cc5d9e41967a55a9a6444edec4915889272c3179ca460b31)
(br 68
(br 152
(k 7 10 0xa6d4c29445a99634514529656584a548d040e4da28f456c895d1696145b1a0ca2cae82bf2d20b388a4465a28cd0e41d8a91f28e834ac9152b4c1b5321a7171a71fb09610fe9916d14a558514e874ff634197b674586871749e7214ba3c7c5ba26b1c4539069abc8baacbe4e4399da3d2305)
(k 8 13 0x1054e43294716eb3616770f1459ccbc21f4130669df55634d0fa9c9c12d562bebf34c88c3f22296bf34c3e91147c3efa295752c249d5765a0cac08fa3d0b0f58887a152254c1668548ac4bf0b34888f1236b25785428b0a454a4448fa3647d1e91a2b4cc28c2a156230a8523f4588c3ca228abf099b2b4c8782cd7e69ce40e75330d670fa2c4433823ccf6510b4587ac4ca10a216521571fb0a4487a3f11828491842112b47833e94ca17e8799c144ce5903b43ed2276abb5a46ea069aad1e12f2959c3f0a850d2ace1e23f474ac19c1091b33e950a0c220c6742886eb0f288ba823f4a5142b4cba893b0a6342aad22a51692a70f8f90f94c16833d))
(k 7 9 0xa58788f21f1b4c9442ee8a23c87c1552614878f7054cc4447864566d315359c3ca24a51f10f94842e463eb382a442ad0a17648a3c1669142aaca22fcd3099598671668547c3ccab117ea5915b4a0ac497d4b69a2ec9125b1516705888a9cacbf23e8d97e2ecb32951ed327a245472eea62a74794c153331))))))
(br 102
(br 140
(k 7 9 0x2729dc7d131754488d54acc4b93b498975992b89ac45084488969ced135794d4ec82a24a959d84898d94191f29b0f4a9310db391a69f5789e8c24ed1a892764a8573aaa49da856614ed91b21666d9c99c6ca7c276b316665aa9731673b9ac3d631b)
(br 80
(k 8 13 0x46d3b34c47cd3948b2c30a3c84269b54a0ff2d4151b11ba7a0f550a594a0e2263f4759a0c49ea6594874a50511b54ebe9a844e52af82974236b3282b1a9a8e20b534a6ff4d10557a666212d8980fcca52d350593d4cc6a6a57d4da0c6c898206834d328a09254b29aa8a6a0a0db5d48652a52268dabc12e8189a3682889d045754a83d1c528cb5594acec29f181838a9a526d20e735289da0aba96f47e9b53a484ae0ea3042a3d472b851ebb2983a96c256d4d236a514d4ea373514d9a89330d1e2eb3b26493d36a7495892d2832912d4baa74901fe772d277298384f8adddea613f4f828a9a06772d13e21503294bd85670f)
(k 8 13 0x54c843291b2351e2cda6b111b588b713e58b4c27d5f054c846d62d3414e3311152943194b614089cc7c52cad1e27223e76b31132768fa9ac44ea142de3e598c32ea8d47a961e0b7b0c3c8793b08d59c3ec3218287314a214a558a3c08b8979dc6d6265b291b4a48d52acc485623a90a1637d504930b285121a3abd4ad39e890c6c58c54a0a564989f57a940aeb312133abe8e44d4d4f8af4c9691fd5319657a043f9653b0598a24206aab08b32a52e28ca908fcc512b323eb091d098a64cf4749ea62248eaaa6d8dabda62dc4e896a0454e5a716cacc224a959856676b33888da24a9a0cf61e95)))
(br 88
(br 140
(k 7 11 0x9d89f89966bb096658935d848c5cbb69825afc2770745d22cb0a11a69593a2e0919da4e0ebbc592723f411275dd1c47cfa0fa551b41b5329cd94ca2ec9142cec32d4669caefaab2764b93d5382ad22932cd9641c83acc594ca1659a9f50aa11426989dc1e1e0faa12adb248a55771b)
(br 152
(k 7 12 0xa34ec2969a9f18da690baf94d57d4abb07f93907488489144ed2295a0832a8410291a0a5576ab143558652564aebe2766d1b23ba236f254899f6aa9d338409f4117afd0cfaab07da2a7576bf127a691f9d827cdaa12222869a7d049a694d3691111fa5d34fa65a291f12abb558245415a71a952764453b9e897a7ace36d3)
(br 158
(k 7 10 0x698a0b2cbf559b421ed38d8505969155a1434e36a504ee3a8f9961e2cc4e68643d66655f8bf0ca0ca854894ab369d1432859a351e11248853d250ab311759c6da64442ed26855f82a27f4fb2c47c8fa9c4ee1e48c5d66d323a49c49c1d7624c2fa578787afd567d1535d91f32cbf20ebb17753558a8a44bb1570f13b0cf1f59b4e3695)
(k 8 11 0xc72b5fa741226f6185d9233b69d4c9a94a15ebb69c6c8f891659075f8a1c9c93a571541d76ab0559b60e2ac8a1866d3294a256bf24e1470795b0e1e24ecb4f90708dd34aba0c9c3e87f52caca987d8dcd576a10528b5a6478268ca8d2d245c634691d4e443e228532afc0c73946819ed7392568532b4e8a32c8e87d2ce1ebf55953514ab1173f848566ab26a95d157e29a9d29a4b61c3c2cd4165a7c28b0703ec3d3a359a8af10755a8a7d06938a9a9d32849da67b30c26a8bc3d3a559f50a143938fd4552aed4349))))
(br 95
(k 7 12 0x9526329106ab10741aaa2ed0f89857aec1ed76b30bb3d91a83a5c3451440a6e2641d2f2527b0ca4b398a0ca4253554d4ca4aa4c428fab310a254b28b2852b894c4cf641d1a738789520e6350d2ad2a2cc56c8e7b429cc4a499254858688691485a29f576a124e16e4ad549aa8a236aa5995a3a25a40a548e92740c3489aca85cc5061030d06542c8d4d84ba4d0e4b52b5dc8d39a861e9d)
(br 93
(k 8 13 0x4aa3c4aaac48451e529ac356625ab34ac3c27761096d85029ec3c206aa29a5798aad2aa52620f73f2bf31899661948ca8a751313a8753d966712625d10f86855d063285488a3dcc8788789c4793837c650f8bd6ca6a320bb414acc48786543c40c662eb308f198aeceeaaa292d464ea524c2a93414650a4b4a6a77414ac1ce64ac546ab292aa98cb41d50224285554a2175a6cbe1b193e84a83b412643292d39a8a0e72b1955749009365a4cacaeca61e4bcafa8b1b4a42774511b6524cae82035264c3851163f8a6c1ce68196d844094d0ea4095394d846a43c41d2b20e59398be32d049212d839ec858f6654cd554aa1)
(k 7 13 0x232730eaa3aaa840fa994b84ee376313b091a0c6e0f5550acc8ea565044d632106a1a0ddca0a3b1f438aaa62734b89312210e3fa86828e89d294ae4fd8ca5895a8683430e64f81ccda44a84ff539392b4762eab)))))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro c p hlo hhi hF hr hb hs h3 h16
  have hp : p = 112 := Nat.le_antisymm hhi hlo
  subst p
  obtain ⟨F, hF, hq⟩ := hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_case (q := 111) (c := c) (by decide) closed0
      (fact_or (redAt (p := 111) hr) (redAt (p := 127) (hq (128, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 131) (hq (132, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 109) (hq (110, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) (blueAt (p := 149) (hq (150, 1) (by decide)))) (blueAt (p := 89) (hq (90, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 107) (hq (108, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 83) (hq (84, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed1
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 109) (hq (110, 0) (by decide)))) (redAt (p := 99) (hq (100, 0) (by decide))))
      (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed2
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 109) (hq (110, 0) (by decide)))) (redAt (p := 129) (hq (130, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 99) (hq (100, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed3
      (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 109) (hq (110, 0) (by decide)))) (redAt (p := 116) (hq (117, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 99) (hq (100, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed4
      (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 109) (hq (110, 0) (by decide)))) (redAt (p := 118) (hq (119, 0) (by decide)))) (redAt (p := 128) (hq (129, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 99) (hq (100, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) hs h3 h16
  · exact one_case (q := 111) (c := c) (by decide) closed5
      (fact_or (fact_or (fact_or (redAt (p := 111) hr) (redAt (p := 109) (hq (110, 0) (by decide)))) (redAt (p := 118) (hq (119, 0) (by decide)))) (redAt (p := 132) (hq (133, 0) (by decide))))
      (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt (p := 126) hb) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 127) (hq (128, 1) (by decide)))) (blueAt (p := 99) (hq (100, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 128) (hq (129, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1.result
