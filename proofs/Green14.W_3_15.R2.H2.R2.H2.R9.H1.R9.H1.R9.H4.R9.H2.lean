import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H4_R9
import Mathlib

-- Credit: @para1lel
/-!
# 3 specified red cells in a 216-cell (3,15)-colouring

The propagation lemmas and prefix decoder below are adapted from
`Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H2`.
Source: https://github.com/lefttosolve2/open-math-agents/pull/230059

We start with 104, 107, 129 red.
The remaining colour hypotheses are unnecessary.
Each 338-bit lane has 122 guard bits. We deduce red pairs by comparing
neighbours d apart, and bound 15-term starts by two shifts of length 7d.
No raw shift in a forcing step needs more than the guard width.
The prefix search biases points near the centre.
We choose a branch point by weighting its unsatisfied 15-term progressions
by the number of still uncoloured positions, and favouring points whose
red assignment would force many blues. Each branch has two children. The
packed checker closes the remaining choices by forcing progressions,
then splitting on an uncoloured point and repeating in the surviving lanes.
The new picker favours blue progressions with two, then three open cells.
Within a priority class it gives preference to points in several
progressions of different steps, then to two nested central intervals.
This certificate has 41,417 leaves before the last probing pass (at most
6 adaptive splits per leaf). The kernel replays blocks of at most 280 lanes.
The colours given by `initR` and `initB` are the only hypotheses of this
search in addition to the absence of monochromatic progressions.
-/

namespace AP216Cell104H2

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def Bit (m i : Nat) : Prop := m.testBit i = true

@[simp] private lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]

private lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]

private lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

private lemma pow_dbl (n : Nat) : 2 ^ (338 * 2 ^ (n + 1)) = 2 ^ (338 * 2 ^ n) * 2 ^ (338 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]

private lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]

private lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]

private lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]

private lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]

private def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1

@[simp] private lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

private def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)

private lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]

private lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]

private def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 338 n))

private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 338 n = 338 * 2 ^ n := by
  change 338 <<< n = 338 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma one_lt_338 : (1 : Nat) < 2 ^ 338 := by decide +kernel

private lemma pow_lt_338 : (2 : Nat) ^ 216 < 2 ^ 338 := by decide +kernel

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 338) : tiles n m < 2 ^ (338 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, Nat.pow_zero, Nat.mul_one]
    exact hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (338 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 338 * (2 ^ n * 2) = 338 * 2 ^ n + 338 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 338) (hj : j < 2 ^ n) (hx : x < 338) :
    Bit (tiles n m) (338 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 338 * j + x < 338 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 338 * 2 ^ n ≤ 338 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (338 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 338 * j + x - 338 * 2 ^ n = 338 * (j - 2 ^ n) + x by omega]
      exact ih hh

private lemma bit_xor {a b i} : Bit (Nat.xor a b) i ↔ (Bit a i ↔ ¬ Bit b i) := by
  change Bit (a ^^^ b) i ↔ _
  rcases ha : a.testBit i <;> rcases hb : b.testBit i <;> simp [Bit, ha, hb]

def AtBit (j m x : Nat) : Prop := Bit m (338 * j + x)

def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 338 → ¬ AtBit j m x

lemma low_lt_338 {N : Nat} (hN : N ≤ 216) : low N < 2 ^ 338 := by
  change (1 <<< N) - 1 < 2 ^ 338
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 216 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 216 < 2 ^ 338 := pow_lt_338
  omega

lemma masked_M (N g : Nat) (hN : N ≤ 216) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_338 hN) hj hhi).mp h)
  omega

lemma masked_and_M {N g m : Nat} (hN : N ≤ 216) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2

lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1

lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)

def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M

lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 216) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN

lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 216) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN

lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 216) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 120)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (338 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 216) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 120)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 338 * j + x - k = 338 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 338 * (j' + 1) + x - k = 338 * j' + (338 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (338 + x - k) (by omega) (by omega) (by omega) hb)

lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 216) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 120)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (338 * j + (x + k)) := by
    simpa [AtBit, Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 216) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 120)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 338 * j + x - k = 338 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 338 * (j' + 1) + x - k = 338 * j' + (338 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (338 + x - k) (by omega) (by omega) (by omega) hb)

def force3Fast (d r : Nat) : Nat :=
  let hi := Nat.shiftRight r d
  let lo := Nat.shiftLeft r d
  Nat.lor (Nat.lor (Nat.shiftRight (Nat.land r hi) d) (Nat.land lo hi))
    (Nat.shiftLeft (Nat.land r lo) d)

lemma force3Fast_sound {N : Nat} (hN : N ≤ 216) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 108)
    (hm : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3Fast d r) := by
  intro x hx hh
  unfold force3Fast at hh
  dsimp only at hh
  have no3 (a : Nat) (hb : a + 2 * d < N) (h0 : c a = true) (h1 : c (a + d) = true) (h2 : c (a + 2 * d) = true) : False := by
    apply hn
    refine ⟨true, a, d, hd, hb, ?_⟩
    intro t ht
    change t.val ≤ 2 at ht
    rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with h | h | h
    · simpa [h] using h0
    · simpa [h] using h1
    · simpa [h] using h2
  rcases bit_or.mp hh with h | h
  · rcases bit_or.mp h with h | h
    · obtain ⟨hx1, hpair⟩ := rawR_at hN hj hx (by omega) (masked_and_left hm) h
      obtain ⟨b1, b2⟩ := bit_and.mp hpair
      obtain ⟨hx2, br2⟩ := rawR_at hN hj hx1 (by omega) hm b2
      rw [show x + d + d = x + 2 * d by omega] at hx2 br2
      cases hc : c x with
      | false => rfl
      | true => exact False.elim (no3 x hx2 hc (fr _ hx1 b1) (fr _ hx2 br2))
    · obtain ⟨lo, hi⟩ := bit_and.mp h
      obtain ⟨hdx, b0⟩ := rawL_at hN hj hx (by omega) hm lo
      obtain ⟨hx2, b2⟩ := rawR_at hN hj hx (by omega) hm hi
      cases hc : c x with
      | false => rfl
      | true =>
        apply False.elim
        refine no3 (x - d) (by omega) (fr _ (by omega) b0) ?_ ?_
        · rwa [Nat.sub_add_cancel hdx]
        · rw [show x - d + 2 * d = x + d by omega]
          exact fr _ hx2 b2
  · obtain ⟨hdx, hpair⟩ := rawL_at hN hj hx (by omega) (masked_and_left hm) h
    obtain ⟨b1, b0⟩ := bit_and.mp hpair
    obtain ⟨hdx2, br0⟩ := rawL_at hN hj (by omega) (by omega) hm b0
    cases hc : c x with
    | false => rfl
    | true =>
      apply False.elim
      refine no3 (x - d - d) (by omega) (fr _ (by omega) br0) ?_ ?_
      · rw [Nat.sub_add_cancel hdx2]
        exact fr _ (by omega) b1
      · rwa [show x - d - d + 2 * d = x by omega]

def Need (N : Nat) (c : Nat → Bool) (j d n m : Nat) : Prop :=
  ∀ a, a < N → AtBit j m a → a + (n - 1) * d < N ∧ ∃ t < n, c (a + t * d) = true

def Run (N : Nat) (c : Nat → Bool) (j d n m : Nat) : Prop :=
  ∀ a, a < N → AtBit j m a → a + (n - 1) * d < N ∧ ∀ t < n, c (a + t * d) = false

lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro a ha h
  refine ⟨by simp; omega, ?_⟩
  intro t ht
  have ht0 : t = 0 := by omega
  subst ht0
  simpa using fb a ha h

lemma run_join {N : Nat} (hN : N ≤ 216) {c j g d p q m1 m2}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 120) (hm2 : Masked N g m2)
    (h1 : Run N c j d p m1) (h2 : Run N c j d q m2) :
    Run N c j d (p + q) (Nat.land m1 (Nat.shiftRight m2 (p * d))) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨ha2, bm2⟩ := rawR_at hN hj ha hpd hm2 b2
  obtain ⟨hb1, hf1⟩ := h1 a ha b1
  obtain ⟨hb2, hf2⟩ := h2 (a + p * d) ha2 bm2
  have hsum : (p + q - 1) * d = p * d + (q - 1) * d := by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨by rw [hsum]; omega, ?_⟩
  intro t ht
  by_cases htp : t < p
  · exact hf1 t htp
  · have hq' := hf2 (t - p) (by omega)
    have heq : a + p * d + (t - p) * d = a + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rwa [heq] at hq'

lemma st15_need {N : Nat} (hN : N ≤ 216) {c j g d} (hj : j < 2 ^ g) (hn : ¬ Goal N c)
    (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (7 * d)
      (shR1 (tiles g (low N)) (7 * d) (tiles g (low N)))) := by
  intro a ha h
  obtain ⟨h7, b7⟩ := shR1_at hN hj ha (by omega) (masked_shR1 hN) h
  obtain ⟨h14, _⟩ := shR1_at hN hj h7 (by omega) (masked_M N g hN) b7
  have hbound : a + 14 * d < N := by omega
  refine ⟨hbound, ?_⟩
  by_contra! hall
  apply hn
  refine ⟨false, a, d, hd, hbound, ?_⟩
  intro t _
  have hne := hall t.val t.isLt
  cases hc : c (a + t.val * d) with
  | false => rfl
  | true => exact False.elim (hne hc)

lemma need_or {N c j d n m1 m2} (h1 : Need N c j d n m1) (h2 : Need N c j d n m2) :
    Need N c j d n (Nat.lor m1 m2) :=
  fun a ha h => (bit_or.mp h).elim (h1 a ha) (h2 a ha)

lemma need_left1 {N : Nat} (hN : N ≤ 216) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (_hq : 0 < q) (hpd : p * d ≤ 120) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (Nat.shiftRight r (p * d))) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨hb, t, ht, hct⟩ := hs a ha b1
  obtain ⟨ha2, br⟩ := rawR_at hN hj ha hpd hmr b2
  obtain ⟨_, hfr⟩ := hr (a + p * d) ha2 br
  have hle : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
  refine ⟨by omega, ?_⟩
  by_cases htp : t < p
  · exact ⟨t, htp, hct⟩
  · have hf := hfr (t - p) (by omega)
    have heq : a + p * d + (t - p) * d = a + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rw [heq, hct] at hf
    exact Bool.noConfusion hf

lemma need_right1 {N : Nat} (hN : N ≤ 216) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 120) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro a ha h
  obtain ⟨hpa, hsr⟩ := shL1_at hN hj ha hpd (masked_and_left hmst) h
  obtain ⟨bst, br⟩ := bit_and.mp hsr
  obtain ⟨hb, t, ht, hct⟩ := hs (a - p * d) (by omega) bst
  obtain ⟨_, hfr⟩ := hr (a - p * d) (by omega) br
  have hsum : (p + q - 1) * d = p * d + (q - 1) * d := by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨by rw [hsum] at hb; omega, ?_⟩
  by_cases htp : t < p
  · have hf := hfr t htp
    rw [hct] at hf
    exact Bool.noConfusion hf
  · refine ⟨t - p, by omega, ?_⟩
    have heq : a + (t - p) * d = a - p * d + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rwa [heq]

lemma force2_ok {N : Nat} (hN : N ≤ 216) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 120) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (Nat.shiftRight b d)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := rawR_at hN hj hx hd hmb br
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

lemma force3_need_ok {N : Nat} (hN : N ≤ 216) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 120) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (Nat.shiftRight b d)) (Nat.shiftRight b (2 * d)))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (Nat.shiftRight b (2 * d)))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (Nat.shiftRight b d)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := rawR_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := rawR_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := rawR_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := rawR_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · have hc' : c (x - 2 * d + 2 * d) = true := by simpa using hct
      rwa [show x - 2 * d + 2 * d = x by omega] at hc'

def force15 (M d b : Nat) : Nat :=
  let d2 := Nat.mul 2 d
  let d4 := Nat.mul 4 d
  let d8 := Nat.mul 8 d
  let d7 := Nat.mul 7 d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b d2)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b7 := Nat.land b4 (Nat.shiftRight b3 d4)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let st15 := shR1 M d7 (shR1 M d7 M)
  let st8 := Nat.land st15 (Nat.shiftRight b7 d8)
  let st7 := shL1 M d8 (Nat.land st15 b8)
  let st4 := Nat.lor
    (Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (shL1 M d4 (Nat.land st8 b4)))
    (Nat.land st7 (Nat.shiftRight b3 d4))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (Nat.shiftRight b d)) (Nat.shiftRight b d2))
              (shL1 M d (Nat.land (Nat.land st3 b) (Nat.shiftRight b d2))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (Nat.shiftRight b d)))
  Nat.lor f2 f3

lemma force15_sound {N : Nat} (hN : N ≤ 216) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b (2 * d))
  let b4 := Nat.land b2 (Nat.shiftRight b2 (2 * d))
  let b7 := Nat.land b4 (Nat.shiftRight b3 (4 * d))
  let b8 := Nat.land b4 (Nat.shiftRight b4 (4 * d))
  let st15 := shR1 M (7 * d) (shR1 M (7 * d) M)
  let st8 := Nat.land st15 (Nat.shiftRight b7 (8 * d))
  let st7 := shL1 M (8 * d) (Nat.land st15 b8)
  let st4 := Nat.lor
    (Nat.lor (Nat.land st8 (Nat.shiftRight b4 (4 * d))) (shL1 M (4 * d) (Nat.land st8 b4)))
    (Nat.land st7 (Nat.shiftRight b3 (4 * d)))
  let st3 := shL1 M (4 * d) (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 (2 * d))) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hmb7 : Masked N g b7 := masked_and_left hmb4
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have hm15 : Masked N g st15 := masked_shR1 hN
  have h8 : Need N c j d 8 st8 :=
    need_left1 hN (p := 8) (q := 7) hj (by decide) (by decide) (by omega) hmb7 h15 hr7
  have hm8 : Masked N g st8 := masked_and_left hm15
  have h7 : Need N c j d 7 st7 :=
    need_right1 hN (p := 8) (q := 7) hj (by decide) (by decide) (by omega) hm15 h15 hr8
  have hm7 : Masked N g st7 := masked_shL1 hN
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left1 hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right1 hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4))
    (need_left1 hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left hm8) (masked_shL1 hN)) (masked_and_left hm7)
  have h3 : Need N c j d 3 st3 :=
    need_right1 hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hm7 h7 hr4
  have hm3 : Masked N g st3 := masked_shL1 hN
  have h2 : Need N c j d 2 st2 := need_or
    (need_left1 hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right1 hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) hm3 hmb h3 fb)

def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))

lemma gatherAcc_ok {N c b j n acc f} (hacc : Fact N c b j acc)
    (h : ∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) :
    Fact N c b j (gatherAcc f n acc) := by
  induction n generalizing acc with
  | zero => exact hacc
  | succ n ih =>
    exact ih (fact_or hacc (h (n + 1) (by omega) (by omega))) (fun d hd hb => h d hd (by omega))

abbrev State := Nat × Nat
def Valid (N : Nat) (c : Nat → Bool) (j : Nat) (s : State) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2

def ValidM (N : Nat) (c : Nat → Bool) (g j : Nat) (s : State) : Prop :=
  Valid N c j s ∧ Masked N g s.1 ∧ Masked N g s.2

def step (M : Nat) (s : State) : State :=
  let b1 := gatherAcc (fun d => force3Fast d s.1) 107 s.2
  let b := Nat.land b1 M
  let r1 := gatherAcc (fun d => force15 M d b) 15 s.1
  (Nat.land r1 M, b)

lemma step_sound {N : Nat} (hN : N ≤ 216) {c j g s}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hs : ValidM N c g j s) :
    ValidM N c g j (step (tiles g (low N)) s) := by
  unfold step
  dsimp only
  have fb1 : Fact N c false j (gatherAcc (fun d => force3Fast d s.1) 107 s.2) :=
    gatherAcc_ok hs.1.2 (fun d hd hb => force3Fast_sound hN hj hn hd (by omega) hs.2.1 hs.1.1)
  have fb : Fact N c false j (Nat.land _ (tiles g (low N))) := fact_and_left fb1
  have fr : Fact N c true j
      (Nat.land (gatherAcc (fun d => force15 (tiles g (low N)) d _) 15 s.1) (tiles g (low N))) :=
    fact_and_left (gatherAcc_ok hs.1.1 (fun d hd hb => force15_sound hN hj hn hd hb (masked_and_M hN) fb))
  exact ⟨⟨fr, fb⟩, masked_and_M hN, masked_and_M hN⟩

def advance (M : Nat) : Nat → State → State
  | 0, s => s
  | n + 1, s =>
    let s' := step M s
    match Nat.beq s'.1 s.1 with
    | true => s'
    | false => advance M n s'

lemma advance_sound {N : Nat} (hN : N ≤ 216) {c j g}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (n : Nat) (s : State)
    (hs : ValidM N c g j s) : ValidM N c g j (advance (tiles g (low N)) n s) := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    unfold advance
    dsimp only
    have hs' := step_sound hN hj hn hs
    cases Nat.beq (step (tiles g (low N)) s).1 s.1
    · exact ih _ hs'
    · exact hs'

def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))

lemma diffuse_shift_eq (n : Nat) : Nat.shiftLeft 1 n = 2 ^ n := by
  change 1 <<< n = 2 ^ n
  rw [Nat.shiftLeft_eq, one_mul]


private def spread15 (M d xs : Nat) : Nat :=
  let m2 := Nat.lor xs (shL1 M d xs)
  let m4 := Nat.lor m2 (shL1 M (2*d) m2)
  let m7 := Nat.lor (Nat.lor m4 (shL1 M (4*d) m2)) (shL1 M (6*d) xs)
  let m8 := Nat.lor m4 (shL1 M (4*d) m4)
  Nat.lor m8 (shL1 M (8*d) m7)

-- Count the unassigned positions on a blue-or-free progression by
-- combining adjacent subprogressions. Accumulate the two masks separately.
private def candidateFields (M u b d : Nat) : Nat × Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b d2)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b7 := Nat.land b4 (Nat.shiftRight b3 d4)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let u1 := Nat.lor (Nat.land u (Nat.shiftRight b d)) (Nat.land b (Nat.shiftRight u d))
  let u2 := Nat.lor (Nat.land u1 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight u1 d2))
  let u3 := Nat.lor (Nat.land u1 (Nat.shiftRight b d2)) (Nat.land b2 (Nat.shiftRight u d2))
  let u4 := Nat.lor (Nat.land u2 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight u2 d4))
  let u7 := Nat.lor (Nat.land u2 (Nat.shiftRight b3 d4)) (Nat.land b4 (Nat.shiftRight u3 d4))
  let t1 := Nat.land u (Nat.shiftRight u d)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight t1 d2))) (Nat.land u1 (Nat.shiftRight u1 d2))
  let t3 := Nat.lor (Nat.land t1 (Nat.shiftRight b d2)) (Nat.land u1 (Nat.shiftRight u d2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight t2 d4))) (Nat.land u2 (Nat.shiftRight u2 d4))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (Nat.shiftRight b3 d4)) (Nat.land b4 (Nat.shiftRight t3 d4))) (Nat.land u2 (Nat.shiftRight u3 d4))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (Nat.shiftRight b7 d8)) (Nat.land b8 (Nat.shiftRight t7 d8))) (Nat.land u4 (Nat.shiftRight u7 d8))
  let q3 := Nat.land t1 (Nat.shiftRight u d2)
  let q4 := Nat.lor (Nat.land t1 (Nat.shiftRight u1 d2)) (Nat.land u1 (Nat.shiftRight t1 d2))
  let q7 := Nat.lor
    (Nat.lor (Nat.land q4 (Nat.shiftRight b3 d4)) (Nat.land b4 (Nat.shiftRight q3 d4)))
    (Nat.lor (Nat.land u2 (Nat.shiftRight t3 d4)) (Nat.land t2 (Nat.shiftRight u3 d4)))
  let q8 := Nat.lor
    (Nat.lor (Nat.land q4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight q4 d4)))
    (Nat.lor (Nat.land u2 (Nat.shiftRight t2 d4)) (Nat.land t2 (Nat.shiftRight u2 d4)))
  let r3 := Nat.lor
    (Nat.lor (Nat.land q8 (Nat.shiftRight b7 d8)) (Nat.land b8 (Nat.shiftRight q7 d8)))
    (Nat.lor (Nat.land u4 (Nat.shiftRight t7 d8)) (Nat.land t4 (Nat.shiftRight u7 d8)))
  (Nat.land u (spread15 M d r2), Nat.land u (spread15 M d r3))

private def gatherFields (M u b : Nat) : Nat → Nat → Nat → Nat → Nat → (Nat × Nat) × Nat × Nat
  | 0, a, c, aa, cc => ((a, c), aa, cc)
  | n + 1, a, c, aa, cc =>
    let w := candidateFields M u b (Nat.add n 1)
    gatherFields M u b n (Nat.lor a w.1) (Nat.lor c w.2)
      (Nat.lor aa (Nat.land a w.1)) (Nat.lor cc (Nat.land c w.2))

private lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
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

private lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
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

private lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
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

private lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]

private lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]

private lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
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

private lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]

private lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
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

private lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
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

private lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring

private lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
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

private lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 216) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (338 * 2 ^ n) := tiles_bound n one_lt_338
    have h2 : tiles n (Nat.shiftLeft 1 216) < 2 ^ (338 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact pow_lt_338)
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (338 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (338 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 216)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 216)) (338 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 216) + tiles n (Nat.shiftLeft 1 216) * 2 ^ (338 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)

private def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 216)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))

private lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1

private lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (338 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (338 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (338 * 2 ^ n)) * 2 ^ (338 * 2 ^ n) := by
  set S := 338 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 216) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact pow_lt_338)
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n one_lt_338
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 216) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 216)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 216)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 216)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 216)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 216))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 216)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 216))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]

private lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb

private lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 338) (hx : x < 2 ^ (338 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 216) := by
      have : 1 ≤ Nat.shiftLeft 1 216 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 216)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 338 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (338 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 338 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (338 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 338 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 338 * j := Nat.mul_le_mul_left 338 (by omega)
      have hle : S ≤ 338 * j + y := by omega
      have hle2 : S ≤ 338 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 338 * j + y - S = 338 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 338 * j + z - S = 338 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'

-- Within a 338-bit lane choose the preferred set if it is nonempty.
private def prefer (ones M preferred backup : Nat) : Nat :=
  let flags := Nat.land ones (diffuse 8 preferred)
  let nonempty := Nat.sub (Nat.shiftLeft flags 216) flags
  Nat.lor preferred (Nat.land backup (Nat.xor M nonempty))

private def pool (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let both := gatherFields M u s.2 15 0 0 0 0
  let ones := tiles g 1
  let m2 := prefer ones M both.2.1 both.1.1
  let m3 := prefer ones M both.2.2 both.1.2
  let best := prefer ones M m2 (prefer ones M m3 u)
  let middle := Nat.land best (tiles g (Nat.shiftLeft (low 110) 53))
  let centre := Nat.land best (tiles g (Nat.shiftLeft (low 66) 75))
  prefer ones M centre (prefer ones M middle best)

-- Correctness only requires at most one chosen bit per lane. No
-- assumption on the heuristic pool enters the proof of this invariant.
private def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  firstPerLane g M (Nat.land M (pool g M s))

private lemma pickMask_props {N g : Nat} (hN : N ≤ 216) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (338 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let x := Nat.land M (pool g M s)
  have hMlt : M < 2 ^ (338 * 2 ^ g) := tiles_bound g (low_lt_338 hN)
  have hx : x < 2 ^ (338 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  refine ⟨?_, lt_of_le_of_lt Nat.and_le_left hx, ?_⟩
  · intro j w hj hlo hhi h
    exact masked_M N g hN j w hj hlo hhi (bit_and.mp (firstPerLane_sub h)).1
  · intro j y z hj hy hz hby hbz
    exact firstPerLane_uniq (by omega) hx hj hy hz hby hbz

private lemma pickMask_spec {g j : Nat} (hj : j < 2 ^ g) (s : State) :
    let pm := pickMask g (tiles g (low 216)) s
    Masked 216 g pm ∧
    ((∃ p < 216, ∀ x < 338, AtBit j pm x ↔ x = p) ∨ (∀ x < 338, ¬ AtBit j pm x)) := by
  obtain ⟨hm, _, huniq⟩ := pickMask_props (N := 216) (g := g) (by decide) s
  refine ⟨hm, ?_⟩
  by_cases hex : ∃ p < 216, AtBit j (pickMask g (tiles g (low 216)) s) p
  · left
    obtain ⟨p, hp, hbp⟩ := hex
    refine ⟨p, hp, fun x hx => ⟨fun hbx => ?_, fun h => h ▸ hbp⟩⟩
    have hx216 : x < 216 := by
      by_contra hge
      exact hm j x hj (by omega) hx hbx
    exact huniq j x p hj hx216 hp hbx hbp
  · right
    intro x hx hbx
    have hx216 : x < 216 := by
      by_contra hge
      exact hm j x hj (by omega) hx hbx
    exact hex ⟨x, hx216, hbx⟩

def closed (g size M : Nat) (s : State) : Bool :=
  let clashes := Nat.land (Nat.land s.1 s.2) M
  let roots := Nat.land (tiles g 1) (low (Nat.mul 338 size))
  Nat.beq (Nat.land (diffuse 8 clashes) roots) roots

lemma closed_false {N : Nat} (hN : N ≤ 216) {c j g n s}
    (hj : j < 2 ^ g) (hj' : j < n) (hs : Valid N c j s) :
    closed g n (tiles g (low N)) s ≠ true := by
  intro h
  have hh := Nat.eq_of_beq_eq_true h
  have hroot : Bit (Nat.land (tiles g 1) (low (Nat.mul 338 n))) (338 * j) := by
    apply bit_and.mpr
    refine ⟨?_, bit_low.mpr (by change 338 * j < 338 * n; omega)⟩
    exact (tile_bit g (m := 1) (x := 0) one_lt_338 hj (by decide)).mpr (by rfl)
  rw [← hh] at hroot
  obtain ⟨x, hx, hc⟩ := (diffuse_bit 8 _ _).mp (bit_and.mp hroot).1
  obtain ⟨colors, mask⟩ := bit_and.mp hc
  have hx' := bit_low.mp ((tile_bit g (low_lt_338 hN) hj (show x < 338 by omega)).mp mask)
  obtain ⟨hr, hb⟩ := bit_and.mp colors
  exact Bool.noConfusion ((hs.1 x hx' hr).symm.trans (hs.2 x hx' hb))


lemma join_left338 {N c b j n a d} (hN : N ≤ 216) (hj : j < n) (h : Fact N c b j a) :
    Fact N c b j (joinBits (Nat.mul 338 n) a d) :=
  fun x hx hb => h x hx ((join_lo (by change 338 * j + x < 338 * n; omega : 338 * j + x < Nat.mul 338 n)).mp hb)

lemma join_right338 {N c b j n a d} (h : Fact N c b j d) :
    Fact N c b (n + j) (joinBits (Nat.mul 338 n) a d) := by
  intro x hx hb
  have he := (join_hi (by change 338 * n ≤ 338 * (n + j) + x; omega : Nat.mul 338 n ≤ 338 * (n + j) + x)).mp hb
  change Bit d (338 * (n + j) + x - 338 * n) at he
  exact h x hx (by simpa [AtBit, show 338 * (n + j) + x - 338 * n = 338 * j + x by omega] using he)

lemma masked_join_sz {N g sz a b : Nat} (hsz : sz ≤ 2 ^ g) (ha : Masked N g a) (hb : Masked N g b) :
    Masked N (g + 1) (joinBits (Nat.mul 338 sz) a (Nat.land b (low (Nat.mul 338 sz)))) := by
  intro j x _hj hlo hhi h
  by_cases hj0 : j < sz
  · exact ha j x (lt_of_lt_of_le hj0 hsz) hlo hhi ((join_lo (by change 338 * j + x < 338 * sz; omega)).mp h)
  · have he := (join_hi (by change 338 * sz ≤ 338 * j + x; omega)).mp h
    change Bit (Nat.land b (low (Nat.mul 338 sz))) (338 * j + x - 338 * sz) at he
    obtain ⟨hb1, hlow⟩ := bit_and.mp he
    have hlt_cut : 338 * j + x - 338 * sz < 338 * sz := by
      have := bit_low.mp hlow
      simpa using this
    have hj1 : j - sz < sz := by omega
    rw [show 338 * j + x - 338 * sz = 338 * (j - sz) + x by omega] at hb1
    exact hb (j - sz) x (lt_of_lt_of_le hj1 hsz) hlo hhi hb1

structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

def ceilLog2 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, sz =>
    match Nat.ble sz 1 with
    | true => 0
    | false => Nat.add 1 (ceilLog2 k (Nat.shiftRight (Nat.add sz 1) 1))

def compact : Nat → Nat → State → Block
  | _, 0, _ => ⟨0, 0, 0, 0⟩
  | 0, _ + 1, s =>
    let rj := Nat.land s.1 (low 216)
    let bj := Nat.land s.2 (low 216)
    match Nat.beq (Nat.land rj bj) 0 with
    | false => ⟨0, 0, 0, 0⟩
    | true => ⟨1, rj, bj, 0⟩
  | g + 1, sz + 1, s =>
    let n := sz + 1
    let half := Nat.shiftLeft 1 g
    match Nat.ble n half with
    | true => compact g n s
    | false =>
      let cut := Nat.shiftLeft 338 g
      let l := compact g half (Nat.land s.1 (low cut), Nat.land s.2 (low cut))
      let r := compact g (Nat.sub n half) (Nat.shiftRight s.1 cut, Nat.shiftRight s.2 cut)
      let off := Nat.mul 338 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, 0⟩

lemma compact_cover {c : Nat → Bool} :
    ∀ g sz j s, j < sz → sz ≤ 2 ^ g → Valid 216 c j s →
      ∃ j' < (compact g sz s).size,
        Valid 216 c j' ((compact g sz s).red, (compact g sz s).blue) := by
  have hN : 216 ≤ 216 := by decide
  intro g
  induction g with
  | zero =>
    intro sz j s hjsz hsz hs
    cases sz with
    | zero => omega
    | succ sz' =>
      have hj0 : j = 0 := by omega
      subst hj0
      unfold compact
      dsimp only
      let rj := Nat.land s.1 (low 216)
      let bj := Nat.land s.2 (low 216)
      have hvr : Fact 216 c true 0 rj := fact_and_left hs.1
      have hvb : Fact 216 c false 0 bj := fact_and_left hs.2
      cases hcl : Nat.beq (Nat.land (Nat.land s.1 (low 216)) (Nat.land s.2 (low 216))) 0
      · exfalso
        have hne : Nat.land rj bj ≠ 0 := fun hz => by
          change Nat.beq (Nat.land rj bj) 0 = false at hcl
          rw [hz] at hcl
          exact Bool.noConfusion hcl
        have hex : ∃ x, Bit (Nat.land rj bj) x := by
          by_contra! hall
          apply hne
          apply Nat.eq_of_testBit_eq
          intro k
          simp only [Nat.zero_testBit]
          cases hk : (Nat.land rj bj).testBit k
          · rfl
          · exact False.elim (hall k hk)
        obtain ⟨x, hxb⟩ := hex
        obtain ⟨hrx, hbx⟩ := bit_and.mp hxb
        have hx216 : x < 216 := bit_low.mp (bit_and.mp hrx).2
        have hrx0 : AtBit 0 rj x := by unfold AtBit; rwa [Nat.mul_zero, Nat.zero_add]
        have hbx0 : AtBit 0 bj x := by unfold AtBit; rwa [Nat.mul_zero, Nat.zero_add]
        exact Bool.noConfusion ((hvr x hx216 hrx0).symm.trans (hvb x hx216 hbx0))
      · dsimp only
        exact ⟨0, Nat.zero_lt_succ 0, hvr, hvb⟩
  | succ g ih =>
    intro sz j s hjsz hsz hs
    cases sz with
    | zero => omega
    | succ sz' =>
      unfold compact
      dsimp only
      cases hle : Nat.ble (sz' + 1) (Nat.shiftLeft 1 g)
      · dsimp only
        have hgt : 2 ^ g < sz' + 1 := by
          by_contra! hh
          have hb : Nat.ble (sz' + 1) (Nat.shiftLeft 1 g) = true :=
            Nat.ble_eq_true_of_le (by rwa [diffuse_shift_eq])
          rw [hb] at hle
          exact Bool.noConfusion hle
        by_cases hjh : j < 2 ^ g
        · obtain ⟨j', hj', hv'⟩ := ih (Nat.shiftLeft 1 g) j
            (Nat.land s.1 (low (Nat.shiftLeft 338 g)), Nat.land s.2 (low (Nat.shiftLeft 338 g)))
            (by rwa [diffuse_shift_eq]) (by rw [diffuse_shift_eq])
            ⟨fact_and_left hs.1, fact_and_left hs.2⟩
          exact ⟨j', lt_of_lt_of_le hj' (Nat.le_add_right ..),
            join_left338 hN hj' hv'.1, join_left338 hN hj' hv'.2⟩
        · let j2 := j - 2 ^ g
          have hj2 : j2 < Nat.sub (sz' + 1) (Nat.shiftLeft 1 g) := by
            rw [diffuse_shift_eq]
            change j - 2 ^ g < sz' + 1 - 2 ^ g
            omega
          have hsub_le : Nat.sub (sz' + 1) (Nat.shiftLeft 1 g) ≤ 2 ^ g := by
            rw [diffuse_shift_eq]
            change sz' + 1 - 2 ^ g ≤ 2 ^ g
            rw [Nat.pow_succ] at hsz
            omega
          have hv2 : Valid 216 c j2 (Nat.shiftRight s.1 (Nat.shiftLeft 338 g), Nat.shiftRight s.2 (Nat.shiftLeft 338 g)) := by
            constructor
            · intro x hx hb
              have hb' : Bit s.1 (338 * j2 + x + Nat.shiftLeft 338 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 338 * j2 + x + 338 * 2 ^ g = 338 * j + x by omega] at hb'
              exact hs.1 x hx hb'
            · intro x hx hb
              have hb' : Bit s.2 (338 * j2 + x + Nat.shiftLeft 338 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 338 * j2 + x + 338 * 2 ^ g = 338 * j + x by omega] at hb'
              exact hs.2 x hx hb'
          obtain ⟨j', hj', hv'⟩ := ih (Nat.sub (sz' + 1) (Nat.shiftLeft 1 g)) j2 _ hj2 hsub_le hv2
          exact ⟨_ + j', Nat.add_lt_add_left hj' _,
            join_right338 hv'.1, join_right338 hv'.2⟩
      · dsimp only
        have hn : sz' + 1 ≤ 2 ^ g := by
          have := Nat.le_of_ble_eq_true hle
          rwa [diffuse_shift_eq] at this
        exact ih (sz' + 1) j s hjsz hn hs

def probeClose (r2 : Nat) : Nat → Nat → Nat → Nat → State → Bool
  | 0, g, sz, rStep, s =>
    let M := tiles g (low 216)
    closed g sz M (advance M rStep s)
  | d + 1, g, sz, rStep, s =>
    let M := tiles g (low 216)
    let s1 := advance M rStep s
    let f := compact g sz s1
    match Nat.beq f.size 0 with
    | true => true
    | false =>
      let gf := ceilLog2 12 f.size
      let Mf := tiles gf (low 216)
      match Nat.ble f.size (Nat.shiftLeft 1 gf) with
      | false => false
      | true =>
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        let pm := pickMask gf Mf sf
        let cut := Nat.mul 338 f.size
        probeClose r2 d (Nat.add gf 1) (Nat.mul 2 f.size) r2
          (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
           joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut)))

lemma probeClose_false {c : Nat → Bool} (hn : ¬ Goal 216 c) (r2 : Nat) :
    ∀ d g sz rStep j s, j < sz → sz ≤ 2 ^ g → ValidM 216 c g j s →
      probeClose r2 d g sz rStep s ≠ true := by
  intro d
  induction d with
  | zero =>
    intro g sz rStep j s hjsz hsz hs
    have hN : 216 ≤ 216 := by decide
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    exact closed_false hN hjg hjsz (advance_sound hN hjg hn rStep s hs).1
  | succ d ih =>
    intro g sz rStep j s hjsz hsz hs h
    have hN : 216 ≤ 216 := by decide
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    let s1 := advance (tiles g (low 216)) rStep s
    have hs1 : ValidM 216 c g j s1 := advance_sound hN hjg hn rStep s hs
    obtain ⟨jf, hjf, hvf⟩ := compact_cover g sz j s1 hjsz hsz hs1.1
    let f := compact g sz s1
    change jf < f.size at hjf
    unfold probeClose at h
    dsimp only at h
    cases hz : Nat.beq f.size 0
    · rw [hz] at h
      let gf := ceilLog2 12 f.size
      cases hle_b : Nat.ble f.size (Nat.shiftLeft 1 gf)
      · rw [hle_b] at h; exact Bool.noConfusion h
      · rw [hle_b] at h
        have hfsz : f.size ≤ 2 ^ gf := by
          have := Nat.le_of_ble_eq_true hle_b
          rwa [diffuse_shift_eq] at this
        let Mf := tiles gf (low 216)
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        have hsf : ValidM 216 c gf jf sf :=
          ⟨⟨fact_and_left hvf.1, fact_and_left hvf.2⟩, masked_and_M hN, masked_and_M hN⟩
        obtain ⟨hmpm, hcases⟩ := pickMask_spec (g := gf) (j := jf) (lt_of_lt_of_le hjf hfsz) sf
        let pm := pickMask gf Mf sf
        let cut := Nat.mul 338 f.size
        have hmL : Masked 216 (gf + 1) (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut))) :=
          masked_join_sz hfsz (masked_or hsf.2.1 hmpm) hsf.2.1
        have hmR : Masked 216 (gf + 1) (joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
          masked_join_sz hfsz hsf.2.2 (masked_or hsf.2.2 hmpm)
        have hsz' : Nat.mul 2 f.size ≤ 2 ^ (gf + 1) := by
          change 2 * f.size ≤ 2 ^ (gf + 1)
          rw [Nat.pow_succ]; omega
        rcases hcases with ⟨p, hp, hpiff⟩ | hemp
        · cases hcp : c p with
          | true =>
            have hfpm : Fact 216 c true jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            have hvL : Valid 216 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                       joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_left338 hN hjf (fact_or hsf.1.1 hfpm), join_left338 hN hjf hsf.1.2⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
          | false =>
            have hfpm : Fact 216 c false jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            let j2 := f.size + jf
            have hvR : Valid 216 c j2 (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                        joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_right338 (fact_and_left hsf.1.1), join_right338 (fact_and_left (fact_or hsf.1.2 hfpm))⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 j2 _ (by change f.size + jf < 2 * f.size; omega) hsz' ⟨hvR, hmL, hmR⟩ h
        · have hfpm : Fact 216 c true jf pm := fun x hx hbx => False.elim (hemp x (by omega) hbx)
          have hvL : Valid 216 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                     joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
            ⟨join_left338 hN hjf (fact_or hsf.1.1 hfpm), join_left338 hN hjf hsf.1.2⟩
          exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
    · have hf0 : f.size = 0 := Nat.eq_of_beq_eq_true hz
      change jf < f.size at hjf
      omega

def leaf (s : State) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

def decChPt (palCh c : Nat) : Nat × Nat :=
  let t := Nat.land c 3
  match Nat.beq t 0 with
  | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.land (Nat.shiftRight c 2) 3))) 255, 4)
  | false =>
    match Nat.beq t 1 with
    | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 4 (Nat.land (Nat.shiftRight c 2) 15)))) 255, 6)
    | false =>
      match Nat.beq t 2 with
      | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 20 (Nat.land (Nat.shiftRight c 2) 31)))) 255, 7)
      | false =>
        match Nat.beq (Nat.land (Nat.shiftRight c 2) 1) 0 with
        | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 52 (Nat.land (Nat.shiftRight c 3) 63)))) 255, 9)
        | false => (Nat.land (Nat.shiftRight c 3) 255, 11)

def decNcPt (palNc c : Nat) : Nat × Nat :=
  let t := Nat.land c 3
  match Nat.beq t 0 with
  | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.land (Nat.shiftRight c 2) 15))) 255, 6)
  | false =>
    match Nat.beq t 1 with
    | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.add 16 (Nat.land (Nat.shiftRight c 2) 31)))) 255, 7)
    | false =>
      match Nat.beq t 2 with
      | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.add 48 (Nat.land (Nat.shiftRight c 2) 63)))) 255, 8)
      | false => (Nat.land (Nat.shiftRight c 2) 255, 10)

def collect4 (palCh palNc : Nat) : Nat → Nat → State → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true =>
      let ps := decNcPt palNc (Nat.shiftRight code 1)
      let bit := Nat.shiftLeft 1 ps.1
      let r := collect4 palCh palNc h (Nat.shiftRight code (Nat.add 1 ps.2)) (s.1, Nat.lor s.2 bit)
      ⟨Nat.add 1 r.size, joinBits 338 (Nat.lor s.1 bit) r.red, joinBits 338 s.2 r.blue, r.tailCode⟩
    | false =>
      match Nat.beq (Nat.land (Nat.shiftRight code 1) 1) 0 with
      | true =>
        let ps := decChPt palCh (Nat.shiftRight code 2)
        let bit := Nat.shiftLeft 1 ps.1
        ⟨2, joinBits 338 (Nat.lor s.1 bit) s.1, joinBits 338 s.2 (Nat.lor s.2 bit),
         Nat.shiftRight code (Nat.add 2 ps.2)⟩
      | false =>
        let ps := decNcPt palNc (Nat.shiftRight code 3)
        let bit := Nat.shiftLeft 1 ps.1
        let nextCode := Nat.shiftRight code (Nat.add 3 ps.2)
        match Nat.beq (Nat.land (Nat.shiftRight code 2) 1) 0 with
        | true =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let r := collect4 palCh palNc h l.tailCode (s.1, Nat.lor s.2 bit)
          let off := Nat.mul 338 l.size
          ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, r.tailCode⟩
        | false =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let off := Nat.mul 338 l.size
          ⟨Nat.add l.size 1, joinBits off l.red s.1, joinBits off l.blue (Nat.lor s.2 bit), l.tailCode⟩

lemma set_color {N c b p m} (h : Fact N c b 0 m) (hp : c p = b) :
    Fact N c b 0 (Nat.lor m (Nat.shiftLeft 1 p)) := by
  intro x hx he
  rcases bit_or.mp he with h1 | h2
  · exact h x hx h1
  · have e : p = x := by
      change (1 <<< p).testBit (338 * 0 + x) = true at h2
      simpa [Nat.shiftLeft_eq, Nat.testBit_two_pow] using h2
    exact e ▸ hp

lemma collect4_cover {palCh palNc c} (h code : Nat) (s : State) (hs : Valid 216 c 0 s) :
    let z := collect4 palCh palNc h code s
    ∃ j < z.size, Valid 216 c j (z.red, z.blue) := by
  have hN : 216 ≤ 216 := by decide
  induction h generalizing code s with
  | zero => exact ⟨0, Nat.zero_lt_succ _, hs⟩
  | succ h ih =>
    unfold collect4
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · cases hb1 : Nat.beq (Nat.land (Nat.shiftRight code 1) 1) 0
      · dsimp only
        let ps := decNcPt palNc (Nat.shiftRight code 3)
        let nextCode := Nat.shiftRight code (Nat.add 3 ps.2)
        cases hb2 : Nat.beq (Nat.land (Nat.shiftRight code 2) 1) 0
        · -- RIGHT_LEAF
          dsimp only
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2)
          cases hp : c ps.1 with
          | true =>
            obtain ⟨j, hj, hv⟩ := ih nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2) ⟨set_color hs.1 hp, hs.2⟩
            exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left338 hN hj hv.1, join_left338 hN hj hv.2⟩
          | false =>
            exact ⟨l.size + 0, Nat.add_lt_add_left (Nat.zero_lt_succ _) l.size,
              join_right338 hs.1, join_right338 (set_color hs.2 hp)⟩
        · -- BOTH_INT
          dsimp only
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2)
          cases hp : c ps.1 with
          | true =>
            obtain ⟨j, hj, hv⟩ := ih nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2) ⟨set_color hs.1 hp, hs.2⟩
            exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left338 hN hj hv.1, join_left338 hN hj hv.2⟩
          | false =>
            obtain ⟨j, hj, hv⟩ := ih l.tailCode (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
            exact ⟨l.size + j, Nat.add_lt_add_left hj l.size, join_right338 hv.1, join_right338 hv.2⟩
      · -- CHERRY
        dsimp only
        let ps := decChPt palCh (Nat.shiftRight code 2)
        cases hp : c ps.1 with
        | true =>
          have h0 : 0 < 1 := Nat.zero_lt_succ 0
          exact ⟨0, by decide,
            join_left338 (n := 1) hN h0 (set_color hs.1 hp),
            join_left338 (n := 1) hN h0 hs.2⟩
        | false =>
          exact ⟨1 + 0, by decide,
            join_right338 (n := 1) hs.1,
            join_right338 (n := 1) (set_color hs.2 hp)⟩
    · -- LEFT_LEAF
      dsimp only
      let ps := decNcPt palNc (Nat.shiftRight code 1)
      cases hp : c ps.1 with
      | true =>
        have h0 : 0 < 1 := Nat.zero_lt_succ 0
        exact ⟨0, by change 0 < 1 + _; omega,
          join_left338 (n := 1) hN h0 (set_color hs.1 hp),
          join_left338 (n := 1) hN h0 hs.2⟩
      | false =>
        obtain ⟨j, hj, hv⟩ := ih (Nat.shiftRight code (Nat.add 1 ps.2)) (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
        exact ⟨1 + j, Nat.add_lt_add_left hj 1,
          join_right338 (n := 1) hv.1,
          join_right338 (n := 1) hv.2⟩

def Impossible (s : State) : Prop :=
  ∀ c, ¬ Goal 216 c → Valid 216 c 0 s → False

def reject4 (palCh palNc d g r1 r2 height code : Nat) (s : State) : Bool :=
  let z := collect4 palCh palNc height code s
  let M := tiles g (low 216)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => probeClose r2 d g z.size r1 (Nat.land z.red M, Nat.land z.blue M)

lemma of_check4 {palCh palNc d g r1 r2 height code : Nat} {s : State}
    (h : reject4 palCh palNc d g r1 r2 height code s = true) : Impossible s := by
  intro c hn hs
  have hN : 216 ≤ 216 := by decide
  obtain ⟨j, hj, hv⟩ := collect4_cover (palCh := palCh) (palNc := palNc) height code s hs
  unfold reject4 at h
  dsimp only at h
  cases hsz : Nat.ble (collect4 palCh palNc height code s).size (Nat.shiftLeft 1 g)
  · rw [hsz] at h; exact Bool.noConfusion h
  · rw [hsz] at h
    have hle : (collect4 palCh palNc height code s).size ≤ 2 ^ g := by
      have := Nat.le_of_ble_eq_true hsz
      rwa [diffuse_shift_eq] at this
    have hvm : ValidM 216 c g j
        (Nat.land (collect4 palCh palNc height code s).red (tiles g (low 216)),
         Nat.land (collect4 palCh palNc height code s).blue (tiles g (low 216))) :=
      ⟨⟨fact_and_left hv.1, fact_and_left hv.2⟩, masked_and_M hN, masked_and_M hN⟩
    exact probeClose_false hn r2 d g _ r1 j _ hj hle hvm h

lemma splitAt (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) :
    Impossible (r, b) := by
  intro c hn hs
  cases hp : c p with
  | true => exact hl c hn ⟨set_color hs.1 hp, hs.2⟩
  | false => exact hr c hn ⟨hs.1, set_color hs.2 hp⟩



def initR : Nat := 0x200000900000000000000000000000000
def initB : Nat := 0x0

def palCh0 : Nat := 0x2e27b5ada8302d2ba4323ba26d346131a69c335ba0993e3a89a7a5a19335638b39a33836597d40839d98953c5f53429e736f67489f573745875d64775c85757f714349665e4d909b4169706c518d80503d44967c4b564c7b603f8f624a888c547e724758867a8a785a92918e4e748494526a4682
def palNc0 : Nat := 0x2baf2fa22d323ba43e34a69c31a73a33996da0615b36a5a33889399840483ca19e8b429593359d639637599f834590435c7d445d87504c714a75678d49886c5e9b5f70867f534b41928c739466644d6f7780573d8f918a51853f47698e4e7b847262607c547a4656527e7458786a5a82

private theorem s (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) : Impossible (r, b) :=
  splitAt p hl hr

private theorem k (d g height code : Nat) {st : State}
    (h : reject4 palCh0 palNc0 d g 4 4 height code st = true) : Impossible st :=
  of_check4 h

private lemma not_goal216 {c : Nat → Bool}
    (noRed : ∀ a d : Nat, 0 < d → a + 2 * d < 216 → ¬ ∀ t ≤ 2, c (a + t * d) = true)
    (noBlue : ∀ a d : Nat, 0 < d → a + 14 * d < 216 → ¬ ∀ t ≤ 14, c (a + t * d) = false) :
    ¬ Goal 216 c := by
  rintro ⟨b, a, d, hd, hlt, hall⟩
  cases b with
  | true =>
    simp only [↓reduceIte] at hlt hall
    exact noRed a d hd hlt (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
    exact noBlue a d hd hlt (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))

private lemma closed_to_case (hclosed : Impossible (initR, initB)) :
    OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H4_R9.H2 := by
  intro c _ _ h104 _ _ _ _ _ _ h129 _ _ h107 noRed noBlue
  apply hclosed c (not_goal216 noRed noBlue)
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 104 ∨ i.val = 107 ∨ i.val = 129 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with rfl | rfl | rfl
    · exact h104
    · exact h107
    · exact h129
  · intro x _ h
    simp [initB, AtBit, Bit] at h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 121 (s 83 (s 130 (s 109 (k 6 5 6 0x59aefc0f887ccdc5496b555a5cb73166694a656d623 (by decide +kernel)) (s 133 (k 6 7 13 0x1337d56b0503ef205d19c5184172925bd922d6b0582de81459964160b7a161f229aa68fe23e233c49f187a3155e3ed4a01577d666df73a365a43588ab7190d16659162b335a7cc47d9628279af5b13 (by decide +kernel)) (s 69 (k 6 6 10 0xdb4f82376b462326faf013b1659c1c97eba156fd2d6d0332ced08c09ba742b373a7565b3c742b06bc559232ce0eb99a728f555d24409308f32344795d50b3 (by decide +kernel)) (k 6 8 14 0x1f6e9d886b50bc4d559399b8e87aec6e85ac8b99b04b4e91668cab26aa59dab2fa3ca164b33da2dd0bc4af7573e8ca7058e56d7859a72b0915a6acc49b678e44eaf5a2f4c1d4f845ad733459b4f54cd730b4196911b8e949b813468a05662c12749d02096e5373e0b961bd32743cd0a066533cbd62b6c8816b22dc9b658bae60b99bb40cf15608c06e8c2999b53c60010558b832470b40fc4080cd53a33ca0d0ad0490105823b2f720df46aed0b1684704c54c0a98626ab5496819f64594942267a315a2c11f0c558b86d46e84c4d1bd74972e8376f160933c88e3fd729fbc3688cad6b61b174964e8c46e41b882232e92442193a3ae2d6cb4f345bd7893cc73ecd7259c16734d22324c37c2fa3c5025932bdae2b (by decide +kernel))))) (s 126 (k 6 8 13 0x1ad6db5c767c0086b69bdedc0fce46db741e459d933204db6d90b28dc7804d79e572962325dbf0025976373204fabeb2a6035dbc01e58d91db74600f06b2ca1efc1e60cc60346832bc0a68a2cd15cd7203508acfabb9a3dcd6c3735bb4cd88cc0988cd6cad42669825a94b716859a17b9806b558c4742346725966a81b441b30db64cac524cd18e432f47e78322f1205e12f9c125f0c135ce66ae76ba9adc120b311dd3 (by decide +kernel)) (s 122 (k 6 8 12 0x239b6b982f0db963aa169d64924bd68ec58d82f140c4ce68b169eb2b5e7b911b6346ac94b15d09234ec1531515e38d3b1a0cdb6d8e46a5d8dba47705daae5d2460a85d151982dd30551b8c151834db556e923715c5e7d5a28b0cd5449dede2fa5202c1695eab94b5c146d166bcd075b59546ca35a4eb2dc466e4aa0581311b640a3377d102f1659163d1d2f311a0588db3c59b549599523b1c960b258c9572c6c8ec824d06d1717335b8359e44572c88ccf3888f2b9d6eb5c3c9e6c9d71f9d8d11a146eb6473a335ac8b (by decide +kernel)) (s 134 (k 6 8 15 0x3168b2381b6c9236dba2869f31ab3f16d8ce899e2d553e6b9aa567d59676acbda4e8f98b24bb4e520b6a16b16098262296895be4f4195c2d4034c122cd16e8e06b93a1ae8b5fbae51985416b9d1813bcd9e6b141a6b99282f164f94c4e66c104daee830b1ac51a5ac8b5c9cd5a22f47aa895194d6858637182dfbcaf05b63465341a8415058276b160a8d73585a05a972331a6350b5563d0f59bac0ac4bb125a8d4162ab41a7973856808b9c8549e63e182d0de162412d8e1d62cd96d9fc245d339ab5b4a5a2f22ceb9d8d2236f947356b694b56126c57059b6d161d7259cddad4a2dda79b5fbb17206acb3da95eb982e10d117134b30484d412d0aceb7192dd2bbd4d0ac54858acd0fcd7965cad86e8c501475813c416956aa44b5aa89266af302167a9dad0623 (by decide +kernel)) (s 142 (k 6 8 11 0x66d7213f3284400cd92e5a321a7dec8ac620e7466315065815eacac120cd155d64088bd5cdb94e92fcdad68c703350ce5416a35059f540cf11e6d68c09824480b442579d2736c9ca825e8b0a5cad7e2022cd546833d162abe1e8d3e093695769b8035c9e6dcae2cdab2de80b5ca916559f56795e39c26d319824166591a7293e3132bad296e5aaed49c5b966e9e66e8e321b5ccc623 (by decide +kernel)) (s 146 (k 6 8 16 0x6b042c91544524e78a4068b14f41c90162a0c0ca901097839cd1e89c19aa1f2598ec68b0d6d7029c66883685391b6d306b688e80b95b2772e4b41b89a23bd8a415e8ed6f912d4689d6f44633dafdd188856e5b8ef6c85e29cd6b65c6e580d16e05a0c4769adb9b76f5aa2cb32598c522b506b35ca90b28b02e16964c60c3daa405e0e06aa4a04278d335c4a90170590d738b31395d9f294a39605502eab0668911a25f17bc4b2ada51a2512e372f13adceb69480b11813 (by decide +kernel)) (k 6 7 12 0x1a884486d568916201b8533cd9e5952ea88b0619104405a259c198d55686a34cd70e0505c6409468e16b1ee0292952a6f74550adcbac9ad92c168b106aa341648c0805e25943c2a4b31f0cb213589038f172b0556767b6debeb9335e96a4b14c8f55e96809a051eaa0d02e83298b1e80b451ae757990a92d06a3029c66b549c6a8b199d71079940140404dcb11af3 (by decide +kernel)))))))) (s 89 (s 103 (k 6 8 12 0x1d6c265f9f0a334dac36509bc5856a9c60090d740d4cec384c299ee30183321a2433c289716cbc5038593c001d034aab8029190e194c9f237cc88e096cb64f81b0d0b21a84453a2065864869d7e963ccb2a61351294fd61b85316eb45486c4658966a6798d4270304c228f139e2edc2e52bcbad172ecb21a8e178c7308cb6e7e92cc7361a16234605df193e4f2e8cf03d294118d78a2b6a919fa5cbcb0a21a6425c021a23e2dd409b3c5e79746321c2c97a447293af2d8763 (by decide +kernel)) (s 133 (k 6 8 15 0x146baa339aec80d8bc2648061385d54e026beb4a7995134016bd31e6b730b75754260910a34135491003fadb2208f8a00e2f762799502712c2a92a74015344b3414236cb7007f5fd332e1a1a7f5b183004d3a41895c4846cac085a90b2e4b9203044bf109066e800110c4665e53750cc942dc46efc11cd52611180d69a0d4135e99a119e4191b44603fad6bb5a656a1589f798a0e57016d5cb00517803eb1238e6bb5600286a43843d1f2666f24cffaf8bc48904987334cfa1d8c96e1213d2043502219962334873b3047a6d973a042e4b439fd6c4fcb (by decide +kernel)) (s 123 (k 6 8 11 0x32409c84f85a8485b259ab90137023c503f062da3cc7e9939a58b119a4a86913fcbd4ed6568a9dc8084604eeb54ae409a6dc271d9fdb6f2ab4f9e8d71f5d97235c9865f2e2b54ead93e17938ec61963c33624bd481311f1669b06962e460d489ca8698af2c0980d03eef2ae839ad56ee606223b2d3204701c41646e78963f039df204df283b2196eb479f0d863509884ccd204ec8699bd072355faca5be14465197058b640e7967911b5c5603 (by decide +kernel)) (s 128 (k 6 8 14 0x10b728c422315b47202219e324047521a339a472a16a15892f92252248166f719a90cc78963dcf3946497999a02799422110c4665be4387b728c2e446fcfd486a6c08d09d2b8ac88fd48685c2889ad00adc4818f102497a4862332d49babafdea59485c2c96e4808d1982507899c44d6b5e2a2991241a85234043b2e72b98a4221b811c16aa0aa4fb269623d7f5526d4e99d6df552669fac69b66db9654b7520c3eb14ba8d7e91a6a4e2b95af5ec6a93c5a82d97b6d865fd75b56b126ea4009fdcf6a9138d4f922087de9c32ce6cd680e6ccfcb (by decide +kernel)) (s 108 (k 6 7 13 0x1735460f6d93299ea45a31aad5265c18e0635a2d5f79cabbecb0278ac91a65b1adcbbc6b7198e6b34b1f55778a46b35ca8a02623d4d72c08a1c6dfad4e538db155c527a965faae76505c2792836533ad2170bfa71889481332c16c698c4929facf8b580f16812cf81ab5872c93331e2d26624f804c06c3 (by decide +kernel)) (s 88 (k 6 7 12 0xb2649b7127ce3e82d795a6dbcdafd6658978c025e20221d015018ab2d96a4036b44d68bf2d89a2851957983dcdd26d218162aa5bb6e979d0ec6af786e04f3569d980e0b656cd1eb4e3e3db20378ba2b5cbd6b218ad79ab4a596579d0ec74b4a54ef2679a68bd4890f8b580e6b (by decide +kernel)) (k 6 8 16 0x6d8007e2c5cc60d08114d520721a3ccd8c1e28a21b23b15c9ae15cfd95a10ec939c4828e69498664f5911a1f3505e66954735b58af1501a1962dec90e1a8dc57a9328278923f108b2f1e3e858fcb12fd50ff2461e4445f22b8c007b99afaa1587acd0801f13858fe7cd72443826216500e79dab0000b1763583700e24ed580d3fad166982e4067cf127cd3e5187ee0b48f97c263466737d5733cfe8f9a30182c97398e6b39b34ab747e587305b0b75aae518107cd96c82642b8d0b84a9888f1ba2398d19d2e03135c2e061a9b1c461860bae5234fafcb12d6b (by decide +kernel)))))))) (s 91 (s 133 (k 6 8 17 0x15267a005efd4f973592683df695ac19aa40f61c4020ba561c56324f130016a0284258645fad0000cd6681fb28311b55e515cd709c3d287365bc5623e4f130c5a1d8cd9eedfbccf34957494db63b26ea44e9b3c0d11f9719514007577522e2dd488ab32de8182f0b758acf6f241803c4f11f16f822a22ef20957a9362d60891eb11a5371eaf951e3680d56fd30c14f905fa811c2023f128d16030678ae313479f00659faf2e6bc1c24727cecfd60321a23ec9168abce2b511bcd5a01c16d975a1ea68f3e00debb5bf7e1f89b5a6ce2b0dab7fd073f2f4749b021d5b9858b3 (by decide +kernel)) (s 103 (k 6 7 12 0x7a9a658237da2781aac3b1ee683000bb612e2e9e8d86e2950c999c25c5d311e1709800213a3b561630e7e932a58e7ae8e2cf263c2d9bc27d409d3c588ed407091e18c15578b3185dd375a3e96f94f2eb8b7260f0610bc77488fca599909342e14042800660c9188db85f0b42ed519261d8c726cd9bfdf0bd53664d33d6985b8fd6568d76311a53 (by decide +kernel)) (s 88 (k 6 7 11 0x49a0010f1554c33b500ecc8b6583aad0dc6aad5a93e0dc00c19de62838a35d28588d86f1580dc2c062af795195578aad0e645cd6d91261e45c7dad5e2ae445cd749554e7972543b18e5086965a544266c42cb6b9ed264e736271999a5ce6c12785de4153be1e65dd3d596232df090954f55c6a3448052dcd9c5623 (by decide +kernel)) (s 108 (k 6 8 13 0x18d8b22122e0aa0e7e93204917261865e165b619a08839d90e699216cced3692ad46a89a0e6192a0842dc9eaa66c38b26a366b0b11a64b48589304c070094571c022c920464cd702ab6526ee971cdec91be06c31e198d9680d3a50b45b1c011a533cb8b3c4682ad7b4a5ee5c3de5555b266f81c1c18e86d2c8dc32813f1b7c5a1ac4715f65cbde449b2529f665385953e1a1c3252f04b485ea9a6c99a50b34e177936084a6e301b05abb4a4fe673689872b6d9307de7952296b5c5603 (by decide +kernel)) (s 98 (k 6 8 14 0x4a4c687345b158e40253a5600301a70f854a6e364a570e40e1404298d01c8c69d3c7d570a03c96936b93c1c5735c2498c110114ef8bb5c81cc18571a532ca9f65ea15e33c7d163583cb15938d60019640e63451e2203dae2bd1de528fb6b202a98e708d9a28ac9c07a38ac468a6d825aa65d136994139314fae0c3203ea7f58af9e026f15f3cb203d18aed79023a2d368074c969b74f23159388f8be1aea65a970576d93eb7a197960ad624c196ee5d28247af10183cf07025048b598d0b (by decide +kernel)) (k 6 8 12 0x272455b7eff243c49bed8511895201a1774c5698104494d103e9d92b5c0ecb659e5cd68cdee0868f331833c7a96e238acf3a942d3c8c0f6946c743b48e6c70355be7c821a4cec1edc1033cc57359e54f3cf96a9f222dcbc2f94de39a1891e00f4715ad61cf72c19305ee5850d1b251641b7c1358e6868e2b3cb1d36ba64735a6d92a1a17c9e4b0a1a3e4b0a06cec69b6a914c69b4c5563304cd0246f21b3598ccb71ba5c4a4dba1679706c4a7c3646e46baa36f1588dcb (by decide +kernel))))))) (s 95 (s 133 (k 6 8 17 0x6e496b8c36b9799af4e95cff5a13d52aee3d225d2d8ec9fa8124ad2eded314d95788c1af056b802b12d068d2f1cf51536cfcaff5c5d0c480f47334142bb50a396001f5cd6e3dcb28909689e6c32fae3341e982f1ea00056e311a2711222e520109f7bd029ce234182d26e8266fd71f29fa7a50f13c7a8dc76ac24bb1e178b63936052233660894640289ad56a8b1c2bdc486912c956b85623719acd60e669aad7ea278ad5e7b902feb1a70e273be10d569a11c7a38acd58880f90b4d986d410b581f04bc1dcd23ddbda91e0b502989c5304cfe3c1fbc2989cd64b43042d6a61b616fd724c4b71c2029713c5b25a843f4b13719a9f3d1873 (by decide +kernel)) (s 88 (k 6 8 14 0xdcf15051a05d976705da90878a2b15a117c168b79328ae2ef327bc99659528ae8634c4b249ab370cf06a708015e1b930e74a00cf86cb902bc3c2d899aa2d72d9572ecc0b02e6a6aecd16b8f8b45aab6a8ec0eeab15817c30502ecb8027660322d737489a459a626dd1398b0688d9192248b71da479a26cfcaf0bcdbe952eabde4a9091942196e31551c4295272cd9c4d91b640545b95f1682b6b2bb51481634e2b11c6457878a8025ef204f75ea78e078d6498bf18beebc62f72e32490af24e36af9ca42bc2f8b61af4dac3ec94dd1d6717d60be5d197b6e80b52ef3d5dcfb372b50bce8763 (by decide +kernel)) (s 84 (k 6 8 14 0xa5baf27266a696e98df54e392d4d936502c716dd7c5a66c98b64743a2d332522c98b6d5c66cd6bbce4d5efc554636c8df43c50ad5861725b6469962fc2e2d8133c4d2e73645764f86b963dd793925850266d99ad9b145efb4e26e1f7491d56a6e97dcf22424667a933a935e54d42ba7531adc6b94e0517264e3b26d9d4b9f8b4579435cb0e4b72db24b62fe2f6bde78f91b66f315c5933b592db2b98ae2ec9857893044e445d78b50841240bf499155910b80872c6bf4d976542f8b6552e245a618b3 (by decide +kernel)) (s 90 (k 6 7 12 0x6e6cf1591b0c62bba42b9f36c541386cb25a045d17a92260b9dcb89115a1096b5ae508554f8ac8ee9c3f2954286de2b026d96ae6587d9e0b436cb84d9c56e372e722b15ce6d36585c39dd120b4e2b71ba5954764aa05c5e04c2bd4a374f87eb1372b5ccb3a1b2239234d21565b8f2b0b8cc778c8055a2402dd6d972360858b3 (by decide +kernel)) (s 81 (k 6 8 16 0x569ad13e39870176e24596ae247218e68d68d3718a8b16976856cb4384b44e3e3c55ca6b64b90110e321c1650d768900751b91e33489a6f8695adc625d29e48735db5ab9938dcb0596a654b21da807185715a2d350e550b0f30b8155cb12c6b719e51d3e012c39335685990d122c01d962b4ce2b340192e5d13158012225a98b14b0a5ae0a0297a5101725c8f56d072c1935cf000e0e6ba5e20165830fd1eadd4ed732f79297a616d901c46ccc7ab468d489b238a6e36534fd7c7a2af1cb3545d1cd50cd4b2e49af07299bf400c99d5f7a914920066f03548c3548f4a665b538ccda9c2e03c80dc9873e1c66459735450183865b46fb639729720a64ccd56f05b2772d33c392e52a5c56ad62ccb6b256b6ae4945c0b5b930e6c3 (by decide +kernel)) (s 92 (k 6 6 9 0x2e4cf6ae46000245bb3bc8738fec8d60346cb8d9e35cf7e48d1ad0ac3c39c5c8f1a3f8fec81772d970645b29379037e0920e30c4b (by decide +kernel)) (s 80 (k 6 7 11 0x1722b409c0d785d3966490aca4211769b4a13b4b0caec9c30d968bc361c946c887c2800667b99a85c1c32049d380cb2c37260f1d869ee9873a5ba3c89517ea03d4071335a39e406c961fd70ac3009f75ad68ac95af93eb8347c4df69cd5a6c95bf09b246865fd78e0151a775f0c92bc20799a01f26eb0ae2b (by decide +kernel)) (k 6 8 14 0xc6892e448c7e9d1c0d5a19e8df33ca23412ecf39a6268cb72c3235cc42c53b533e6b31a3431ad4c16df3d1f0cd492bb4696589e63b5e3c85cb3723f100b2f462cc334dcd3c199c678e4731a652312615e167358974ca006a8a4346c4b2d72896aec4e467985a259cd62453e1c2cd051a8533385a2414e4ee86587385cbec9c285f97d2b9604573d4601a64ae5802b6cdd11c6b018c4b6489e7b41c199735d4da2c073439b8d5af79c27c389acde6b03976a002bd1c5779b5a0d4f12f432cc69949f0223587389b151370b64d578a07331b340a6332f86aad5d980c9f03936cc8c1648ac2b455af6433f281938d0735ac8b (by decide +kernel))))))))) (s 97 (s 75 (k 6 7 12 0xb6ed055ad9d82d609602ccb6ed5806e69da418258710787c5ac727cb02cdc9825019f534c82949aed120b35a46c9ce7c41636bee7b9a4b90538cd4587cd1b22ced117d48362cd680dbee0c04ad62c72694e144882ed0bd69d25c901574904a0c2949ee5c47080250096b58217b9e10bec749b083dae2b (by decide +kernel)) (s 81 (k 6 7 12 0x59a0971e84e3cd8e381664940154a2cc28492174f565c3c287d654d13c05880b2142c2a72046e8520b0f3f5853c4837d0e301d25cb815ea947e9c6658261a271c95bdc718b3318278e80294bd7f715ca998260457d66582582d725c64598aca2ce078ae42ce2d1700dcb6b705980eab (by decide +kernel)) (k 6 8 15 0x4d220a85923e70a1945aacc0e7ea4e747c0183346a8c04d01e8cb2741584748f169aad3a6ae65916e325a64179d1a586e05a6259ae8e06e970f7d242b6ba5208971e844a735a78997094498ea859d8c56da64986088d6274a0ce944b4192d9223da64a867985166c3b19e6c05e2b7d4c75425c2d4183a7b02ce0684cd27c708b579825b2006e72a066a8020c19e38a001aa4c749400fde759536270934b1e942dadc06ed4c1461d6e3156a00e39d40c8b2ae12897063078e150774e003e18c912d068b51263c50a12dc64586594688b45aacc22db4d52d0cb01b9d1680041833b4f30d569b9cd607a301a47d51824d0206cf56da98aa32e11e280a5a6e3b5a04798d1d8e2b (by decide +kernel)))) (s 99 (s 81 (k 6 7 12 0xe9124787535068b840840ae06824f89c0aeeecce66a9e9c7261cdd6e26301858350f95b532bfb3535a9e2b16a343287e0bcc4856e535366749a541f072705c6780717bd24490072cb79b7c0e29649154180deb (by decide +kernel)) (k 6 9 16 0xf94e09d1b1be44f449d31f03bcd8c870ac7be48b353e6aa9c1a58c99828931c671200eb61a1588f96b135396b51d58b0af1285f38f35a9e258b3ac8b71aa92549531c0a29437018a8f7c48538c68a49c11b16c37060d420d34489ec5e168311a85f0f549f18b548089ac4e306789f705ac42315a4c716372d1692ff0f226279a67d8ce61f4a228bb16558668bb1f05c4dc289a64c5bd729c3da9134cad689b17b5a0f2b448f000305d2aad01ed6399aa3f8030299bf268f06700a7261911ae5c8b84afda31c93530585e1b90d384dab092f12bc8b3aec74a43ef2af4b2582dc2ef3959248b5dac474b97260324f254b93d289f3454df213706a35d8a580caba5912594aa49face80705e3956791f8509a559bd720580debb48055a07ae78be480d4bdad068f1f34c007258007af1e3e6986203dacf9873 (by decide +kernel))) (s 81 (s 92 (k 6 7 12 0x759bdd46b648110f17b283296b01e2004102bdd46f20016b54882105d968a1ded4b30435b8ed48763048d666c10d1447d5c262111d24066ab7a2d1041cb92d868ac1166aabf4b811f65000deb (by decide +kernel)) (s 96 (k 6 8 13 0x495eea589011e21ce3830280754a5e1b520a5d2fa90ca9a2b01efc115c64961897e6344331bad8dbc180f37c932e8e1081cfac07e911e2e921a3608e1cf2b5ae15cf1b6c84637b65cfc18e031f0c551702d74b5570bb2c32e590d54c12446eb72b861b3e47c30be2e1b3d1448dc5a31fa6447046c37552a1be50920ab92641b3804972f3cc15184972724a03ce36e16031662ae5378a853869961e34305e3a3028f166030caad0c328b1296e58645bf00190deb (by decide +kernel)) (s 90 (s 103 (k 6 8 15 0x4515ba5f8b300155c974058e40eb49c05780543a4c9015d68346978e5b73c9a5421a0435092a01af389a290d01cf3159395202f2eb455dbc5af1e690c0616bb46f5e39765a2af056ebc67bdd717b36d8bdf11adcbb1d2c9f0b84038cd002cda35bcd9252a2f76d9015100e468b4d9846519a000ab41f0e56b57158e09107270a534573c0849bd6f36e9257980cdf2bd1148b484de689195498ad5ad8b8da245aba8e6c3 (by decide +kernel)) (k 6 9 17 0x2d6e90e0c726e7530e18b7744b9756c1951327dd247c3f66a5f15eb8562857d7542b766e1ee48321546cf36e1e848e32e13920f36a1232838cc73366cae4faecae4e4a6689faea98b5262a0c65a15c31c52795ba699298afaf2a3355824d93c85da7d4c2dc6298e21ed685d4967b709c60a1574d399962a14aae59255538e5b0d0afabaa8e464181484c3359a2d16a819ca449b23590aa72d94049c8056e324f1e0352e585351d6e70c81c3d4b3954d4c29c6eb5562f8daa7d535372cd9de7a92c9e1a739b502b2b44b91b2e5fcaa6a69cf86867861ee4d4c69a0cab050eca34e5d2f55921c56b872d79c64180b4af41c338cf12ad9625c64063c5d905705ba64e4724b063e4b70f923a061b25b87cb8faccbc4b959ec109b64284995ad7aa244218e7592084fd355d161804243662a24cad0643632b424c3225b8deb (by decide +kernel))) (k 6 8 11 0x1096cf15e57b90dce6339b89976ac059c960960b78678ae9809609e3cd2030ac140fe200cac3167087751a03c4c708772fead0b113f7996c5c96636145b0c32ca80b0628d93ccf51a5598e47c3818addf0746c8f6d8f8b0cd8027221aad0d56a20cc0609e3d978809c88609a1e65d8e360e0580e4ba500e5195eeecd564e5405a678b20a4b4480c0b6cf149f63e188da5c38115789bbc0f11b432a6c902e27aaace6b24d8558afdf8465ca56b2daa547ba68f02deb01cd683 (by decide +kernel))))) (s 77 (s 90 (s 67 (k 6 7 12 0x3d617acd2a5d1646d704b9c211aa5df3f5fbc79744af5ad625c3099655050bd6091297ca52daf1064bda525ad0603594c6e7d5da418333530e7b546497d56a2454835cb84502367a086e58219b4b16e3ea01b77d2ddbca8060e57168304f1ee4ca0590c2b84dbe81a22578016bccd5a7afaf09c6697aaaceb (by decide +kernel)) (s 71 (k 6 7 11 0x9aaa15a25cb51a13418a301342bd415c8c951594060cf32f99adcbcca86c80cebc1ac50dde61c969856e309a0c31a6c55466e99adcb75a2a0cbacb6a939615813c1bdde7be32a846ed3edce7d7546cd89f33cc1b8cdd6ed795e0da5b0c27dd0dcae58fb7298b01a15a9753418753dd55cb1a683 (by decide +kernel)) (k 6 8 14 0x2340bb89220391cbd5d28ee8b78979b7a9d23492f871340bb820fdc569046734e58334e76501b404c19ba58f23c94224e33ac57a9f24375ae440db80d52e1d181375b273530c59a9d71921b8c2ba9a395aec4b589f88101988d82460f1cb11bb46dc46e16734d448b5ed31683858f83f16e90e73858bdadf321d6dd3910d6985795fed21b57443ee78690419b325b8c4195bed74a812ee8d90203dd38ee47525bed74f10ad96625b445e520cf6fd1df890ac26855d6e44362ed23fae954b462da7ca1cd819513cc4b3dac4636553f1187221b8ccb (by decide +kernel)))) (k 6 9 15 0x23204c0c265c4d70901b25dd3c4805769b0cbc4c30096091a1d6a35924ddc4d64b58b0057aab4ba7ea479a49b81609ac07c381a2da4c133850ee6a741484c866a15990bc064b78703b520f5b489b2e4f0ed15364b9050332b25c03599a1f6780571645a256ba2ad7b463e9a134c2235b5873053ac155d6bde4c6d613e1b2d45dac1980dc7a3bc81c1e0140833c045ea9aad3a4cd197559ac9719063e700579592d32227481de96f3ad182a16f3a9adb24b76a68066b357585654d720f1c288b44e8d728922ea819c0c09a8d021ae03492c7e0ca02c930cc8b7ce5e443465e292c4bb4e55deb90183334b9f8fa0691a49f5445c3b1d2b90d0af7a15c4a950ca9a8daaec46c34f16ca059a70645bed1565e2ccb7aaaf54e6954b3c4c3195eaab05e222f08cb01cd683 (by decide +kernel))) (s 75 (k 6 8 16 0x12805bc10ae9601a820cc29c7a3c46f3544b8f8ba48ad1a5ad86590a0600cf98e5f28cc369b0061b56aef600019b92adc60353cc83129aa4a98b0ac099cd7ada34ad0932cc13d1f1c9a2af20fc40152541e6101362d52395e525c96aeb0261b407c40f15d6d6d4d068b4388043c43961d8ed4030f5e21cbd00f470334d93d02d0a2a6ca3c7a8181354b24088749b0606bc4859f0d8f8b84c4930e9300067ce969527885c469f056b979e60375a158f1123c2ac538dc08e315a48d16c96d4d2ba259ba2529d0dda2a90da98d30b042bd28c0a0dae5dd6ad603827e99480d5685765ca5b2fc03ad6c362ed519eec502eb75b02cbba6235dad4ba52b9417b262c4ebb5a80b160ce1e2b5a26195ae95b98d3cdb63418b3 (by decide +kernel)) (k 6 6 10 0xcc8cda3c1bcc7554993d500cd74157026880d3a2f10ad618967cd12c04f46a980338480aad1c0c548fc48b0f11e301bccf6b559f385aae1aa789849763 (by decide +kernel))))))))))) (s 109 (s 83 (s 126 (k 6 8 13 0x95ab474e1634c00e165428d1e9d642800eb07d655824b6534c32d8bdcc912d119b3fc8909316956bb448b4f2bada147502634f16993860f29b659244b2c93340304c97636c86307ef12187c81ec6b10d644c46a4c1264b3ed6fde65c0724b9bef65de6fd5f0c998e5297ca67bbb0d9ca72b59bf59559526c588f6b24812c59e0153624b0498df3c4b94a6d62401a74d9b21acb680c89826b8c1acc6231673351549ccd35b81b9ad31480d51af03aa9762f2b15a2901b4eb32a03b66c4eb2475e0fadab (by decide +kernel)) (s 91 (k 6 8 13 0x25750143759a7ae63c04ae4cdef955c0d85fadd20702b5457a1b35231d021bf7e0e6be4d0b1956c950a9bca960c062b43a534d5735f26858e9605834a29b3529acc64acb4494304c67b48b8a8de83688066332c46a4f92072a02af74a010904609b511a8f938354d1eeb25f9320d9b801acd7035820816bc52296a99ac198d6ba51e3668fe20515018d18c468a67b18b3 (by decide +kernel)) (s 116 (k 6 8 12 0x61414a81ca896d5a2e202302c764d73991293d95798a3302aac5406d58131c89406cd96d013cbd3399025e0132a60a631c84d818a8130199325ac4f9224a4ebfc981232f29ee752e385427f91248d0311ed63df225826332d49c281e36d975516a46a4378b3ad6b25b9c02f835c6e932418305ecba8e98b6add2e14994b92da0403826cb05ec627589381b67a0d2da0403827d474c5ed623 (by decide +kernel)) (s 86 (k 6 7 12 0x17324202f5c881a7c92bf6a5367ba9d6d5d561935b1b5b646847d5d6516924e92b29b948ce2935e96201b233a11856135af115580ca6af21bb6403b3958a67b6484b91a026bc1e3b4cae006ddfc523b676aabb575c97c90cd8bae8b0db77e0c56888bdb98e304596334448f16e3705a2247631af52dc0da641104c0663 (by decide +kernel)) (k 6 8 15 0xb546c92543b5ea44c759a188d12602d0c2b070db28c1cd031997068186ac16b9f8281812e9436db7a23194d22e7c01cd62b68f6385248962b43018154600cc983271593d90134401f3400f0e6b91bb9b2cf6fd1d6d5925058cabc593d1c56801e61b6484b4cc800826ba51be4a890224062344ea8960f8685dd61992d50c9d3576b34235409817b96bc400eab5573e66ad35153aad3e4ed6030af1e3f19135c8d6e0cd9180cd6c9d103bb31198f1681104949d5401979a11c344690373464900ad26763c4af0abc9001075d0c49a207fc852e42f6ad546981345a0417e032e7b6c7c3648d19289e1a948ca88b5928364b57c2ab4c86d91f00bea80735da94d42ca6a9246fd6d6c585e8358f82e7555da8d311853 (by decide +kernel)))))) (s 87 (s 126 (k 6 8 13 0x7689118946b6dbb4d11e404da69504757194ab6f25ca8ad72cc8437a6335c92842e45ba5390d399ae9facebe51508985315a5c3a25eb9f23064e522439318b36c89cc6e4b9ee72bee6b8dcce9d911315af3549959d3c9cb1af3324ecfd72bf7bcd7e1b0c7d464d52041125dd7ef4add72bccfdf2436644d66ee600f0d844dd47863166036c89e9789caea4b41b752401b2b9490b9ee566d0c69e59e648077cd772a6434081cf2df22305b25fd675c2fd17176b72c6fd6b4e36d77b1bf5990e848a99ad7c993cac2691e03289725ca9d79783 (by decide +kernel)) (s 91 (k 6 8 13 0x72fb4cf3ae7255152c227b972c13670cd20dd2fb4eb9ccb089a0dcb96e9738f066cd643f30331c64598a85c6458c59d3ea64a334886c65fac180f5245df31475b920aaf9302324331c6500b08874e19f2408134070b4326f08119265c59038a70a412b8f3c5855acf6803ada69874e0fbc0644e2b5a6cb0719a843dc269105903019e5b38322e4a83218cd3a3a4e479b8db1758cd3afae8654dd2e9323ac17db1405913b50241e28b35244ce998d1e3e62b8f0cb1ca0f73c780366a34505003444c1e21a1666309a434a9141e0b3dcbe5c71c367899e1b71e20e8623 (by decide +kernel)) (s 112 (k 6 6 11 0x95a02254782b5c6b90260212024a874a23126e9760f00ba244614cc68803da8035a359d3c1031da278303c6009497d9360949f9404f7245c48d2ec1e20c46a3 (by decide +kernel)) (s 84 (k 6 6 8 0xd5508a61438d15440c16851ed9202d41a852a9933190f15a6b9735e295f8a744cf140a34593c8743 (by decide +kernel)) (s 133 (k 6 8 17 0x2644bb115400da25e29f1f8b37810d6ef21817b9d56253c870b8f73a372f1bbe548703130491a1ccd9a301d5f89e42804f57cfe2e05a8ad02c8634e195e292e1c4893c4dd6cbf504c06159ab2c0e12d9faf2d95792590f13a2e806299af06834731557f949017bacf377fd79f25c59edc7cb358125a566374e0403518ac526866cd15395538aaf0862492c96150dcfeb0b9aa9c8413c49571352824fcba1c3a22f4a4171c8e5a992d096788b12989365e2b9b741486e80b1a72356ba903f58560f179e5d7d28f12a7a1b1623 (by decide +kernel)) (s 77 (k 6 8 14 0xa5d16a47a1a4e133d08272b073c8526b850a08c5203fcc2e05ac86a9218a2300a387154743e2743552145095aa74051408d13a70a2801e2a57e6cbe264ad752f25ac86eb4780c0a735401443a1cf391b0785c003474b803b85202210d93c91015ee489853fac524142a744a8051908269942c79bab26892839aa81f540a63a1b951cac9f8312f552f15a27be446a375ca52a1e0419e4082089be504deb9026202bbac5689e3c9a025dfb951b35853e481347998a55e6216860f2e17009f2590dcb (by decide +kernel)) (s 147 (k 6 8 13 0xa743260699120e52e08a64314c2c0d1380c68fb22464a541a8d92e3410ed776a0403f274c19a65011481a6d9221e0cf300818f14c847a19aee43991100264d4784e103cf300805e033cc020638686ca4280cd01a8e09dad6d01a2908a1918c520445c5507559aee4898264d028d548e34aa83a189364a65c096997015a290c0e09844c569d21a3eab0e70b4300b3b5abce8a3034da1a0d0b (by decide +kernel)) (k 6 8 14 0x42c979550974db25b9aac05d709f29215ae7d5601f2634dab7e0c87835ce03cf3592c1026a37569b2554e5fe44ef9abc8605b28290e72206b31ee6ef050a10c56a56a315a74f210d3443d3846ba192ade941dc368104113dca375a5cdd615b28b3018ad3002944f246295400fe99289c6a15e99ada0a028074cdd61319280d69c2a64850c151f96293a7d9a3d022a97226e55599704e53748a038b47d92220519a4384473c6614c9910999ed15518d106990e55fd91a780f9fe4a990da6c2e791105561b4a82b19a1c40a30264b82a8e86095548e63c064d922cc142803005703c52ba8d2ad94290039b4daa318099e280a9cd70a2dcf2a082111307421400a056b94188ecb (by decide +kernel))))))))) (s 91 (s 84 (k 6 7 12 0xaca8aa2c99c6bfcf53edbc99113518e4c86c1bcc623d5957ee352a679501755a2e97e7aa45cc88179a8cf3aaa59b0cb98c870a65f54898b206692a9aeb3593064eb2e5ba9d114c62cf542844ff275b0da6c2ade6cd16409c1468c6592a52cc9c2f939779322a41c24d22321be59d743 (by decide +kernel)) (s 93 (k 6 8 11 0x26601504264a88a23c480c89a6532071e6a340f03658079020184d61953ac8034e1153f48a9b342ff207403cc46a31cf035a5cc2e420e4b0fc9500c9998d8601cc6b091c0d1d5d38170e0302a78347549981cb6890090f11de57b8116449fd22d600455953a198d902a231da8b80c680d6b021e6e90293b0a008a8d6232a77903d2b01e68e09ac99eac97d552e1555380c6a1345b165b4b843628b5e0e0663 (by decide +kernel)) (s 102 (k 6 7 12 0x31a53af52e0998c5130a807a36f693007d7445583d493287c3a505c1d2e04ada6982e39674881c4609498d6b3667b7084488561b8371b278e744cccb1da6455aa05e314544cc1b4d2cc508e8683 (by decide +kernel)) (s 90 (k 6 8 13 0x493a22428b363cd6e16137811259faf1cf69d18fc22274a6059d29d665fe4d8c7c28b7c2e539dc952f855044ceb0b32c96f265d298c3c59d29836694dc7293da058a828a63a0b59b31c9b18f070b6c8900af354a4ccb1cfd01d6b2260a03a8d2b543e1dab668b02a3ba5282402318b342cf6d03aa530b59b705a3d570c96ad1138aeb205398ae3c0aab654a52ebcd49b240f00b5182a971cd1ebcc14499654f3a1cd1605d0d060f571c14689fea5d8f226397c9d316703 (by decide +kernel)) (k 6 7 12 0x22a290cd2e5e23970b780c89d2de5c6eb6e80e8b431e62cf120722e492e72ae5c0cb078e3c166c34c929d71923a50045238031ee4028e3274c3367d37186c9615feb0962f0a28a949c24c2d644d170544cb83a63963ce4060de52835b8cc6391cb0f062ce12f916e74d32e7bed704c01d572a8dd69971a54e4013f341acbf5d100c146b8db7c84933eb61e0f87a3 (by decide +kernel)))))) (s 95 (s 84 (k 6 7 9 0x1d655b235c372e54f235b0d2ad0058d33c8831b6715c256a335c64202ad12be3344744cc49aa8d62951328b4e6135ce8af106a3a19addbc16db73ac9b80d3a92c298b5d509dadcbe326742764c6719918d6c3 (by decide +kernel)) (s 90 (k 6 7 12 0x1edc516880b21b55829ad1acd680cc7a3353a4a02a51d4566ab93266321864d4099a449c65991de5d3846515e520fd384948a3ae55d26475de5ce0490259a993d49ae160bb595a0e09a8cd5140104266a2dd28e8098cd3a1291b0c97409e693a71e1e6b44f4a60a95b42ccac498a68a5785568ba5c0b14145bb2872b8a67d16a34561a73 (by decide +kernel)) (k 6 8 12 0x35a6b5c9c69915a2c26381260bc4e751964cfccd530456e721b012f184a73606b49538e3254e20f2b45c04d09ad4cf84cd92cbc545a532a300928eb51a2bade145a7360258d38da7521068d61cd43867055a3ac190d93c73a6196593c31610d3ac0654e2684dce21364b57cae320b7070e145982d51896e60cebc2c924b80eb64a84e6561cd92a2d78e34e2b71e8d149683734ca6687c3a5854675c20b4ef266c3f50251bea4cc0a87238db0c8e14a3ad57871b587833ce1e15400fb3221499d0d109b8099b0ca9dae09551ca810910fb384dddb2659a4eb914341993 (by decide +kernel)))) (s 93 (s 120 (k 6 8 13 0x5282dc0b5c8621156f64ad38186d64ade043cf9254c41970984f100d1dad0004ced680adde0342c556994084b21c22345010dc988a00f983758381c8e724c05c035034511baaaf9755de6350321d974a27c081b23b6e6a2086eb67e90d835ba4abc021a241180d1566cd384c0b2eeb06c3f5f5a04cdd60516ea8b0fd21c91031afd2640b85950d7bc9568d14b3459b3bca64ab52c8763 (by decide +kernel)) (s 130 (k 6 7 11 0x4480a582820c5fe5d9999a266037068c720410a37c9308ba8c0c314e844dd6a1815654c924990b5a2558b21440f5e5d7832dab425db28c0221d0e96bb341a4798851c0d6e173e98685acd63927a932c32278b4f8b92a2670cc6883e7561913e891ea9d615ca88b3db223ab59adc618ed2a3ad461b52a46dd2f39afcb0f0703 (by decide +kernel)) (s 90 (k 6 7 11 0x19b04714c0eae5604aaf029ae60217162955a24e60582426f16aa0590c2b9ce52e4490b8b04e511d3884058d38408d9b21adb22434db335fea4963ab61bad02f2012834ef59748139161875991ab4c90685d0c32742935eae7367d83a21a13bc99317a44b84158bcac0992d1dab4dacad723c32d06a3 (by decide +kernel)) (s 80 (k 6 7 10 0x5344ca04c2fdc8d3148171c6bab651daca9c52f87830c9d195dea381a7405d1025b3c4af06814ff2358657983c4f5318ecead866a24f55187a2bd079dd157394e09012749cc3cab52d724ac169ed565836581d655fd743 (by decide +kernel)) (k 6 8 13 0x4204ecdca650a6b41c2c2c7c9850b05b81840fd6c6297202b5ac48519022ac69ca538c34afd2604810a320457d8e864b58689e8500abc1a97238cdab90d314f566b0012430228f161819244bc19292706c961acd63f56496049ead0b9c8f2b225a0c9241858f0b8cb014b0eac522972c69924830f581e0e465cd16d0bc93721f65925dc998ed91f0df31c903cf5549ea2cd3323a8af24f5371698b14b05ac142cd5e31f06f92a63f565cc4b0cf1e178a4698a469870c365b051daaf069b2c3eae1454a205cd4a15e78381d678913d4a00992b67068b7ab819a5b82a35ecb21d6653272512c82f3a1a0f2b (by decide +kernel)))))) (s 97 (k 6 8 13 0x5c897c486595a273b5c1039502055200b58ad01947432cd7830d0b0513e1125d0568d92e62b72e5374279f344b2c5ec04b8198f125b039ef2228b2946cc14cecb17e0c4bc672e2470b15b962b75c5e9ca4201ce72968dcf102021de076582b7ae76b54ad38ac2b84ea407090183060e0953519d6c913e1275b930f4669da24aaaf0e84302c92e5cab0de1b9f55aa7ab6583ba68f650ac866309a4754904ad468945e1fa4abc92d6c354105a7294523c9660e8658ad451218f6ba1ca4825fc0d44861cb15a5c3af521ccadad8763 (by decide +kernel)) (s 81 (s 88 (k 6 7 13 0x3db94e993c569288f99ad60b5460eaac89f99d4d226565ccd78a3243a01905abcd925cce9c325a07b5450ea9e60b09a3e860a15f5617a9abeeb119ed69b43bce0e6b354490e68f9996aaf41aeaa15de61965d47cc56af1a5061b839acabb5721af194a0cf160aa5758572a05c7818375bc89eeba18b3 (by decide +kernel)) (s 92 (k 6 6 11 0xb2543b5688b96439d965b4b88903ad6dcd9227dae030e38515aaf0a6b4490cf68a42b30233db80c3a5c60c23a0560332d522114399ed42e438571d8ed6f32495804488fab (by decide +kernel)) (s 90 (k 6 8 14 0x3d4491e1be454540727f515ead8bf6644e10ad4bc6d90c3a84fe1597a517a80c89973c5d3c00f2305bba26cbe1cce46d8444b550ad09ad74a8b881ab5bad73c728b0502eac4b8589c32da3c6a86cb7abb52162ab4ad768d5112bd3ea00eb4791ceb202472340fa3e52a4018abd3ea62c89a3c3154ef74428f65b6b74430a65912e8e5f8575b4dc2ba2180c2b32e559407c40a0582851102c6982ddf236cac0d7234066365b47dac7196d169cd1bae862b42803a9d22437809182148e684618b3 (by decide +kernel)) (k 6 8 14 0x148d1069b4771fad0204ce14c374d0afd616c2d61cf53d4c04b44e065e2618b3449d3002dc0740e68952eb408b362d16c5247c3819ed3a3013d12661f861c46cf3a7b72270800ad4be3199189e098a73c7176a11e9232260e1e4fc365a8490880c2b84abc2638528e9d5000640161ccab8ca2c13322f98960c9c9987e1c2f5fd4298d6243851644cb9a2547a707272524e0ca9dadd0e5c0d6092198fb3d951a2887331aa713edd09230ac06b5e32052c315e26034d542b0c97306ca3c706354c80244c6a9bbf0603167a3 (by decide +kernel))))) (s 77 (s 90 (k 6 8 12 0x3cc265bedce0eddae670c225c3b4759e4805684f154ec286b821fa9042665caad1d29e004d05ab590f41e42b5a757b350a42eb7a2799f90acaf6b9584d9fe42b46591a689cad69e2d54f04f304453fe5864b78bae6a8e93cc94e81585e3957590ccb826ca27a0e01444354bd01d7ae5e44cb9fcd0a44f335acd4291387f3327fcb317816dd00444d94805795ed7134ea156bf5fbe0844c698bc0ea15ac892cf15a844cac0680dcac2b5a6eb4792a744412bad4ec3f2b474fc9d279a24c555d64332d8b (by decide +kernel)) (k 6 8 12 0x424a2920a181531a7aa1461358ed652eec24f12ed6ade27ae409fae0e18d305828dc1cd70351a050a80a12e86f051a958573db42eb9ad06b91a2530a526f005406d0c862b499b4c3c498e455f0e9594ab15a0435083b1a240f751901b40706a3f3c028a9924885df0b89b7dd1857fe4b9fe42b6bcadc68983a2d3d541865c191364897ea3407ef06ebc1f0e17000db3c26d17800615c0c93b5e150b90d72e38c98604cec7a3 (by decide +kernel))) (k 6 7 12 0x449d1809ec344f3e7eb279d04f81b4d017990378031b9c144e9c0d92600153d1c2a522ed49d87eb03fcc9e74e1d8e3200c4242f14b01a604e55161a2f0ec66a24f54449bb3856ef64c20889127a3aca9782057fc9852ec3ac9891a1589362c46eb60122029fe42849a0c5234c700f91258eac33c52963c4e030aed46982d75b67cd015e5d7a3c1c0f2b (by decide +kernel)))))))))) (s 97 (s 131 (s 115 (k 6 6 9 0x292e529b4d812d2bc5166650bcad28312f8bd54aa9a9425a3e942b18b3410335716782892cfd1e20dd29c9728322c09c2f9e6b94947198d86252b9c05ca0d321c4da94ec7c3 (by decide +kernel)) (k 6 8 15 0x5a40b9242bf166a6aaa0599381ac4c15a6f93d34da35833c41ba6d53c29c90b84a1193e1c25332485ab2128475e4856a1fe5bd36190d2cf91710b69ba34754a9993ae66a3dd19e4378e557cbc1916d36152da6c2d2e0f34246202daa4ccf2c6b15aa474f27a763a1d2f01db259ad0bc866b78e6b6873b4135c4663360328b7b18566be590e8b9daa5e1e0a79d0ab9c8b3248ad6190f2de9e2ac806b448c9658cdae6473506e6a842ccd60193618668a1285018788940baf878331e215d36910248829a57636c3d7b4e0e86d96ef493259604db6b1754e519325ab56321d6d02071724465f06c351d2a552cab90b18685cab02cab395a08362689f54a3e709a3fa8f3ae66a1503b54a419176a4287ad092ed528168645ce729285cf17d22cc28e9d8fab (by decide +kernel))) (s 126 (s 112 (k 6 7 15 0xcd45ba58cd164ed12cd74b350239795825b37c5a49a643a926e44270b633631e7098160c9a534c66acd166294adc90b49ae464ae65cd92334a9bcd7c950733e709ae6b36061b52fca45a3cc1e9645ae572e59af6729096316674cd5156b5c82559b96093aee6a30fb89e95c961b6123c3e256a9561d7aa8b641f31cbb189e96a9421670994c0e96bb241f332603 (by decide +kernel)) (s 124 (k 6 6 8 0x4c99735ba4ecd16866684335b7c7e5d625a4da1a00c9c0e76bd002cd12c19240f863980c44bed275ce5899445a5b64abe50e48b326a3 (by decide +kernel)) (s 116 (k 6 6 10 0x4daac26e9352a4b0242e5791374da04e4b6b9ca674573dcab306eab599244adb32485bb4b5b7216b33d2d56b7168b324726d664c06994cd802796db44b80e48eb (by decide +kernel)) (s 120 (k 6 7 13 0x2334196832c8ed9bcdae10db6c973b732836eb45b4359933b9ab9162b11990d978f25ed69b4f925c36e57a136ab395b15a5dedd12432609f2cbf5746ac72d968271989eb36460cd336126d1f181921dd09609a6e852316635acd7e1978dadb5c9dd03359b492a7038739d216603 (by decide +kernel)) (k 6 9 16 0x23e56ded3537cbb6fb5da4eb19a7cb15cf20da25e7ed6744359b4935b00c9266aacb2e466a40f96786d5e79586dae2cdcad2c8b249d31ca2adc4b3e4a76ab922c7e58d7195ef97aad923917349b008bb1a3de3363f2c29a66922c322174926eace923dc06933d2e5255b50341b67c90f980e10248ae1533274cd50ab963cb55a4702266e681322ec6ab2c797b5c2046cdb0a9a640845a6612458958f2ceb5ca4db10ab701ac4d2eb89942572c74cee6932b96079b2d86e4cb0859734ce9f5ca6e8c22c66f0161d31c89152724cc06d8fcb1ad26c674989ca84dd26e56324bd10b92e86336736089498cdb49d04be124da686d22d2b69a2cd069973cb96d348a4b865b4b84495824598538490d4c8116b5211649d292f6bb49e5fbe96b34069f34664cb6c9386b35c819526934f9a5633749085980deb (by decide +kernel)))))) (s 116 (s 94 (k 6 6 9 0x6ce9ed9022a6a37468160309b77d2b8dbad4b65b2d92bcc46d57d93a84993d219a754554c07a37ce52e5599edd2f5357f95d6ab95a9b26e696e9262b321a659474e301833 (by decide +kernel)) (s 86 (k 6 8 11 0x9a8940643afac5355b534c138ddd9a1c6970aa417b254989aa85e756305d4a9664c87d904b1319a00532609aaf168846fd29029916434c88fd4b1392d2b09b8aa580d7a24d325166395a234bd3ece91562659d645f8f548f6272e8b4a5769d0b58739502157611739f1a0e532dca88f6ca2d8a25604c4cb345b5697a7ef4554f466354fa231e96ab5b9636c6916a4c96d716b6ca921649a568faf136348949c2d5ad4bc4d8d52f6b32633416abb6d32db6c53f198dd19d603 (by decide +kernel)) (s 106 (k 6 6 10 0x44b6d0533f96538fc6594a858db222bcb0ad0b9562703613941dd4b85ca9ce545296158a5b254d2b6db64834a99d763d49d652e4c13355b1993 (by decide +kernel)) (s 114 (k 6 8 11 0x4cce74a8b47c9c769f241e298da2e4e99709970db6b9a523a2cc6095cd841f97b5aab66cb2b054a7396d45eb4188db19178b2b44e3f2c29827156596934524cb1a4d3241a4d0cd1156e322ceb19aa79371c9324217d93a262b331aecb4e51336c8f309b23d2dd2b782a56037e96be5480666356b9a48b9195a5ca4c6997176b15d6bc82aceb71b6516b8e2e5267ad1f6ed657e554e93aa85c8d0603 (by decide +kernel)) (k 6 8 14 0x14aabd2d383bda47d80a6292bc8ff2923afeb048571274b68b45a1362991eaa63c50a6d2275d8d26c83bf47c5b9f158ba0d43b1702d568b4f31f64e8abbe5f254f4b41a07a0c19f641875a3c5d2555ef442357ba56f9125574bc0906c4c177ba5e052962152f33277b6abe521c16abc8d2c19b6642cda2aa7a31e68352816d2fde409309bf595cd855aada241aa5fd6d60cd9688c6594a3a0ee83419b8d31bc5e97a37180cb247ea9d7a781d9203a8a9da49984dea41d66c7592aec922e4a9203aaf0368b00280d798f3ccbb08f5c9120d0183371bc463849822a480f55c69530075e8d369118b1b8fb2c5f7f5fe40f521669223c9d6e319a0cd15cd16831069940b9eaec7bced2db503135ee08168901ba598ed5e989d75b555f9d100c1980db53adb3d5d8e4743 (by decide +kernel)))))) (s 91 (s 122 (k 6 8 12 0x85f247ca06f1dcb48c685a65c19d16a2d41f960a0d03d53de22dde21654e72e37cb405b54916a500b5980e460cf14784c3ae993182e34998f1048dc6a20cf17a80607668816898ca99931c8e592ecca9c2f8ccd534da01d9933649d52406678e529b8c8bc406e0c6887a4068f322c728465ce9ce4c6e941a64dd2b588d2a2e1d683789c03301e8e14a924e991daa298c2690d098ad25a459d28f3489309a4384c892dac798ed455bc9674419a5ebe28d7b44376699675f9763 (by decide +kernel)) (s 120 (k 6 7 10 0x24d15d3930c983276e926d72e33c5a2a95de0dc06e345c39fe94201a5a651b1993f1ca48fb1a780da29da8c1af00ad129600199381ce7c91d3b872e725b54b040d55069b3b199321ce752aa8590d564bccf93a5c4842e8b9cdd2a5f9e0d06e375e3e7971e90b7cc5755920148cd864c07c3 (by decide +kernel)) (s 114 (k 6 8 14 0x3146ba886285334993490b8ed1e6792cbd2965c42f55e813b58a4b9a0e468afc34a5077e1a4e43cfb3a4f932d0b34ca6290b5dae41258d07558249900124c4262a94e43ce54721c949d69754c72c5be4c9c68322e7267a5e798a58324272cd2392ad15eb3263942e1aa8d3de5503468cb2e20ce98e4f81b4f345ad073ec991d7296da25e29a112d41b54867a3d2d151a3cc1409c6a943381aa933326a3556996f9aa193450b41a2d908fdeb44ccb3c483c4a938e527cc1980cd2e3439a285386e362b34f65d9f662aa9a0c523521c929141d8c86c8b3ab30da0941b938fcb (by decide +kernel)) (k 6 8 12 0x2f6ded1ac486dbacd803719a52935d3315e5a2e0866cb15d2803e1da90d4adce2a2a95c0f106e95d94196dd2c064580d4be32838b49a9503b1cae939220dc38035c69603d18ed000c0d524334973524355c1033a693503e4e9c1c8b49a748390b1f56d92e1d115788c024a8182aed527d1565b51faf6b018aa538950ee6c21d8da6c873c8e134db80d9399301ae34b01e8deb (by decide +kernel))))) (s 141 (s 115 (k 6 7 12 0x39411782874a42e729786d0202e30678c0e1d250655ea7290210e402095c419a1665a93c60584bf562ac033c6058e1ae4a907b5dad3204a53e506157494a42fcbe50c82dcc19e8c5d062c65788e6c694ed6c832dcbade6cd342c59f6da4f0c8ac5a6cb84b742622ade6d9fc1f6d8c59bed628a05dbc06242b065a93041b927c7a15363daf4b (by decide +kernel)) (s 120 (k 6 7 13 0x35549cbc27243167aaa4c7cb9c91f80b3a2e146f49e1f79d0cf2a162178f9e810f2de9cad2281a55aa5cb3264c1994d499942167037172c1809738b3f2c6b458382466917e3cc8ada20afca86836cfb0ca15990862b50690e8b87b5a2419092638a4e91924702a374925ba58b1b98cd2dba59166b50f71aba5eaed40f8603 (by decide +kernel)) (s 122 (k 6 7 13 0x274225522ea49a0349a75b4d1bde875490199794ed369924075dedca70acd0035ac93d4a7829d3c592d26916492206fa006a4d26811183c23de69d3553a3d3cc99742553a20fab55223ad54cbe91e4eb01956099049b1958264b19ae2c1169341be801ed649f3e2ab019e24580d26f6345a200f442fcb (by decide +kernel)) (k 6 8 14 0x53c709bc5ea5368b10b3cad7dad2d5803053ad495212964924d9615c69e69902a33c743d8166a5e2f1f6bcad32141ac49944343cd176a69a662f01b9584dd2d064582ce4c8a9e9ccdc52ac6b3a7490aa25a16693770daac448b1c68e969345903b2d7254e719b03d4e520cb6ad6964586757ebc56b3ac06035e80970802980c4d55990e322c73a02acd69939e459cd6d968f0d0bf2fc7b98080068d9da844334f0cb68b00664d526b48763d53ee390103b49d32ac6b900acdb6c522dcac1ca2ad06691649cb695197321665685f8db3c7049ab96435cccd3a6db6cbf19672f924ae66b4d166b4030afab (by decide +kernel))))) (s 106 (s 120 (k 6 8 14 0x1d381172bd4f036f1b78590b3d4f0b2c19ad9e2b238a5500f5e8d0b64d9f1935bade9ea46b6543deb80d13ecb35721afcbecd1ed943d29c3729a64915a4c12d19a6da3d1815b8cd303709a6da2c4f4da8c13c59a658be56881a679704b72d59b6dc04b6494a8b13c154b0012ae00242f860bb407a31482b81ea6c876c8cc69b387ab4b6cbd5055a7c3552bd69b5158964b769f2a4d56cd2eacb064925b15e66cb52e0664d145baad13a4d6c331adf98cd35a64abda3334f64d945f0749939a633476bd2d792a2c5884cb6fd5dea53b6ea8b0ad726797115d345bd6ab5eae859a1763 (by decide +kernel)) (s 114 (k 6 7 12 0x9cc0b0ac1c850ae17352ad0b14b91736da85e688565c8cb22c7bec8164687aa8b0d6ed0514a1982a50c8b4e06a9262b301ba439190a323e669a3cc69951eb4dc7d9c50a8f0ac4a068905f48d695d8cb6ce4ab9532d6864ce9ba45479ea6cb4687f67af323e63914856e3f48f0d6a161563f48056795c0da29389e193e68b723315ae4d225d96e315b21bc3345ed09eacfcb (by decide +kernel)) (k 6 8 13 0x4e72f0db0007736730179aa40b25afde68259d335355665462659cbdb2144a2a6334060b6429aa5080b3a615965b2fc19a2ce2c08d68d674ec78834449ea52d0bcc89365180424acd89a2d8622d918104de0d944f1e294bcad56462a74c4b327093a0006e69533af4659a3c6826ad72a6b95a29659a3f81d02a90572582a93d068e984dd2e8c2e6837886b4ba336bb1d0e95c9545274d540685e64286a8c72d281042b12354ae06c4fd255aa9471a27cd55d22c0a6885e88b301a17a369a94893af149442912a84c29c26402af06a4ba1d8deb (by decide +kernel)))) (s 96 (s 122 (k 6 7 10 0x1036f6ed7692a1d689466def4849d6e359a8cdbde82a55f548b3ac09ae4a87431093ae134971d0d2669645c29327261c7631ac06e5e74652a7e91e1573ac7255c72e31c8ed7e7a59178349ae078041daa45ad3c8b9ce938023d76a3970c4c76b134f70559d603 (by decide +kernel)) (k 6 9 12 0x8b6eb8fbdafc73a4d560139c9f24603157254c640879b25c9c635a4d027202f535b80503bac06d163a5008b3571634af1425603725a55b41cc1713e62cf548fd2c07558aa4d02ee5758a61204c52e5a57aa05cabeaa51c689d5167aa64e06885e2c32216aa758811f6c0e8b151ee0a05036267cdad2c06f5e289c1e21545a0d9a69fd9ece378e69739327759ad43dc635aa5c0dfc59ad9c85739326cba42cb5ba0adc60374b52f520c9b2d1057030198c069d0319579c519e2d664cd5768ea06ed1d6938cf118d66e301a746dba5620556e3778e2018d53e9b1ab206d521723a2d46e513749ab93a7a748c763c670b49d27ac3a71ba418878ed42b1ab24635ce749ef6e58abc3315632b8c830c87415230a70baa610b3e69065568b81a25f8679256d067acc15bb82bd76414c07e3 (by decide +kernel))) (s 136 (k 6 8 13 0x8b6d37581704e923c7a17c36552edcfa8dbc19980c728a01c64374b868b516a0f8f9906252ad06e940371a8d4ac502e0645caf110d7670d268b12b840ec75582956aedf3205c34ad53e00cc9c240b8a807640c8b625ac1ec7d5e64b6a5649024002f72e5a2d4a02154a81a4d2a70c069f055192bf5956033272b2116a538c552a06c4c5529c66552958100e55d805c342d3285c765e09503b1bd6b990e9daee991f1fcb449edca9000799ed9044e372b267a590dca566b9323775db97f0d1323d6b95ced1332daf5b45c62c8b1da4475a0f548fa4bb3b5da2acad32c45494c32f485b8d1476b4dbc590dabe41165133c4a345e27cfe2d0bb1aae29739ccd10556994391689c4a56434c3e054580e07e3 (by decide +kernel)) (s 146 (s 86 (k 6 7 14 0x4da21a92cc96d1601603040aab048aa16ab1cda1be4b56cf6e60e86bf742a2c4b55dac00a9f81f9ced002a85d17a5aac9f44a34550b01e0e180da21a457eea5be6a8a40325aa5833260aab67b73860d7696d7a52f68061598d1b6f5b506ab1dd011187c8cd8a58166636c2b391d17e3 (by decide +kernel)) (s 81 (k 6 7 12 0x193880d544f35ac98bc4b0a71e2f5e4fa245c00f070cc72a27a2038cea419b8eab3daa43439e08149c00debc648042b9c4a2b81b44278ad318205c8d154b15c00deb45c3d74da5c523035d8e875b7154b4503d3358ee8206d51254b91d17d9e1274c9f2abe5473401b6c7040a58d7e3 (by decide +kernel)) (k 6 8 14 0x125cb8b72e0060b9125c801278b06755e30b4c8037ad5733e414e349a6405d48337180cc63344826833a4b9e174b09ba78964584d353035a225b5d8e866b72aceb9160de74b9daf4b5545da62c8faa01b95a0d5728f9a2a91d6a6c1d6d6acfc7b9e0246ae30db4971aab57d2c8bb481f0b4c8037ac269ab8f499247c813c547ba30a98ed52418a80cc98cd2aec912d738106e189e28244e3c458778960ce8709a382881f4be182e012c17009fe78283006e331a6414987cc14668d7b475a59ed9027991576b2b41f8cab (by decide +kernel)))) (k 6 8 14 0x35a6784d54975ee12b4535ae7aaf8b44f5eaa34f5e32580c7c35daa557a219f3e332330e340f4d1f3c5be2c8aae8bc5483395a4d3e3d557335e8e99ad706375b272cb8fcb1ad54d6ab15b21c8d795aa8de056523eafc788264f52c66b116b4a4e59d28ad26c9dc4970e16d8e1549eb1ac1469725491614b9592fab5c9d2b3c0a9b8f292c1d0f16c04dda1a04d56058aaf7b48e6c635f563358983c46f15b45838663b54a02b50241e2db341aa78b158aa05f56436c2155f2ae0e99118a2fc703 (by decide +kernel))))))))))) (s 91 (s 133 (s 113 (k 6 8 13 0x675458b4030cc90abf766490062b4159924c201c5382e12e1059f99548114682ab4cb8fbca9959905e256b0183381bcbf5bcd6e156ab576bd307c2ad61d1382f158f9238562d639b5f0c199fafd7b59164a7345985a4df55e6037eb2a69902e3cf4a871917991e28dbeabd1dac26555845f8e1325ab5580dc2c862b7548baa81b0b19a4aa13192ac06c6d167a5cb3654a53ea80cf6f1734ed7d654f540ea2067374bf500e459038163cd8b3db3ddc9f6ad7f3659b5f2da60e5c969c1715e3035b855acda2f05866ea492bf5ed71b459e1623f503fde09332a25b45dd2c7fac0e0ad7fa11826dd2aab8ae57011ea9015587324f108604a04d6680f735791086e6c91ee8215181043031a21800febc2dab (by decide +kernel)) (s 115 (s 89 (k 6 4 6 0xe53e1054d9f462f8f6b874f63cb (by decide +kernel)) (k 6 9 15 0x3cdc45479933ebccc647982a5fc4a354e900cab8dae4256665cdd2637efc2f12c5b57ab2c1cb17c9fbf0bdae93c950cced479356aa3c67195004f125c7a01f2820cdcfc9367194da03d1933a5a4a00ab05c8d982a1c808d83cc969b392a0038e2985b57c91e79637a4a2edfc58cdc7c91a21e5a3b5739036763e482446e3796698be4b8ccbe18edf37a806703cc8f1402891eb25005ccf335e2c6d7a5a5331a4a01010d02e03cb0678be4f5b44b8dcd85c7aa1ba46cdafc92992a07259b479732500f592a0dae5988e531c5572513ea5997313e5cd6ea97bedaa7c962f932a03e1ca92e1f2caa68325728c89f8bc480cd9b5715f260727ca476a83d524f8dac5504def5f912b776ae8b04f89a2a2554cd7b58ad1f37bd7999a6afcb19aa785acd7a006e8f1933953c956f5e51b4d314fadab01873 (by decide +kernel))) (s 119 (k 6 8 14 0xc6c1e636180cd165b85c32f2e9918096735ee681b34af309b301e8f17efa1a04821272ba1d24fbdaf14d843259ac6e4a04c04b311a8d927da2374a0c2dab49a2ce4b9c5985e3a5e781c283a4865cd768b053e971fd72b7eb6b748b08623748b24b9571a0f3c30dba58b0a6cd1b374901180d29d4d05ab0b06c031abeb04c367c4cd784e09a94b0e72a81466579aa4093565d2e9d28b9b64dbe24089590dc21662355b442e1b246b328b055e0169e489423eb01993 (by decide +kernel)) (s 122 (s 95 (k 6 6 11 0x31a1c8a01bf44dd29b2de28bc869339aef384000c56070938c26e94f47d93226e692a65933dc6459a6292823a1a69566794a763 (by decide +kernel)) (k 6 8 18 0xa4d893d26c153d5fbf125cd76827eb051ab3d33dac8b01ba7b801b15e363118cdb1231259da52cb8090e654d9259a2cb2d424df267b547305c0a5f7aab736a2e156c92ae79267636b22c06d892d14d6c9e3945828101392118f38693624749d00a64ec351530495e64b4d5f7f139fd64b9333ca560cb2d5459172ac1aa4bd5dae273c914d92e0404ed2e706fa44a6aa2c46a3dca4d1cb5760a6ed51ebc266458cd5624d5651e4c22d6f2e6d48c06b551e5340988e6b29a0c2afc96ab0034c9902e60992f5769d32cef6b576b2bf7970abdab064c46834cc5089328056914536acc691426abbcd827d4536ac0b4ca0d23fd60ed546d9c4bf302f4699d4930174b5acb8d5359644bf15176529f58336c81357120de2093b4ade2c6aa2c4603 (by decide +kernel))) (s 116 (s 106 (k 6 5 9 0x14af8a6c4a08cc6ad01cb9a9119937502fbdb8e35066415a1cdabeca515963 (by decide +kernel)) (k 6 9 16 0x39377867c6c1d6d324212b00c2541567e3e59ab1a25585d1172a9961810025304c9973e4812ef6033406b5824cf56e09c2c3894f2c136e95c13262b400736afeb74b9c422991e117e537da714a6d5a0477594dbdbbc118ed22f21135da443540d2b54a204d1a2040672a95d06c022f43508c078c508f6dba246836000cf2e047e3a2e92e74121d4180404ed34b68f11da7ef81a56195214a55ed4005fd7037e9b945f8d569e649cad663728ba4b5257551064feb01b2408b34060dd25022249fd6c32af5609aa8bbab9ec2200463008b2acd36101a559a5039e58ad1001abfadd56b0552e08b2bf12b5824468f2c16adb9f16ea3341935634383c88f8bdccd50d73a5702d023bad94bbf9490861b2d11773cb811e2dde04a5f8f6b (by decide +kernel))) (k 6 8 14 0xeca520e397e7901305954a1f355bb5cd72b60803d4821cc876a8356b21a44e4cdbb2b912b657260ed52691fe47cdd576917b5c9361a668693058359ad219add6426c081da4cc6b04c021bf3c4aac16bb5c9f45cd56fd6d62c8406f163b6eb01bf58aa4d8a11ad74cef28a54f122f10211bf3426aa1c2afa92e68aa7a53822d14094b42264166231e729b3e4f0368907b6d5ad06b33eb6b34b5645aab8058ad585ce6b2ced412a8cd6afaca9b6d2e6596aecb52976ae44aed5c63b51262d789666d6acc8bc5b22def2a5993558cb8e2b11a0e1ddafc95a2209d167c41a59a2d9965965b944667161b56f8dad58b0b8e4d5408af2e0aad723758c1abfac07e3 (by decide +kernel))))))) (s 93 (s 124 (k 6 8 13 0x8b4a84991a0b3d3254951e6ab58645aa4cf2a8dad59d3d56aa2f23688d4b45ae46dd36759a9301a2bf0010f4cd0098aaf0040d16812030fabf56cb00004c06e1e634983c22e6b6cb04a51a03818e546c0e284351de47baac8f93d4e55d8043dc76a94d6a206dd2900d19a7620cab45b141db878f3904355b0990a5916d74359b74b4a4072caf20b96548a575b6648fcd22dec31e7b3566ad00cb305d38c079cd77368fd63f7608fa8f3bad6696dbac07c3d4c9e28d9603cc86cac0c6c9069940b7e7092dbae69925b3449c603ce6b41abc5bcc6a932e2900e0663 (by decide +kernel)) (s 127 (s 88 (k 6 6 12 0x7cfd09c7297917d9423a9571584a5aad927d00ef2c46c2270f841a03e281d5cad9067eb0847aac584037ae1201d22351a34b468a9ca44743 (by decide +kernel)) (s 105 (k 6 6 10 0x2a3de9519d6669fa58e01966f0063ea055aa1f8267aa0b160f8e7680ead54162cc703ac98f4f8cb237a284e8763 (by decide +kernel)) (k 6 9 16 0x56d7a63f578a199ba5a0251f2b1e5455c86d6509d8e574b74c568352f62a53662cc2e9586d792e434092bc9a6ce402f9e828ea62c1243fac4709902372c044d3d70911d5f2600820a3b2eb69ad7e724120ae88a7ce8d2fbb9ade2efcfa6e4d174f5502a6435084a54d262c46f913f57662b7ce97dcd49ea51d2fe8cce54d9a2dbe64469e2ba3c15362dd486b3417ce04c5d2bd011b3d123fadd6ef92297864317d6f9904199e16030483a58949c9342205c00d10a190d52030cfab2e7291e002af291196d1248c72fc9a84c02600fc6eafdd19080fab84072953866bc61609011a8d4ba593fab2c8ed9d2f841bc39a814b4a84e693523a2c725b74f80c5aa6d9ca6f2a5ca54a2bc4a92d6052301acdc3c4bdcd5af94d999167a2f99e62f02526b36c9f8b4a58d6eaa7a29b3d1ab846c7e58df2a7c0c8663 (by decide +kernel)))) (s 130 (s 119 (k 6 7 12 0xed3a3979232a97ec8ed62d03cdf26e4f33e46665586408d9adc32a4df2812badb218b4679b6ec5233283a27ca8244974746ccfeb15fbe849213144095aa459aedb63148d1e2c836745a355e123ccceb781b162a3dc992347ea3c9a63c68140a466ce12a416663 (by decide +kernel)) (s 120 (k 6 7 13 0x2bf7b532a664634ea430502752a6eba5b5316a4eb68d02a802838f05446c582c30980523926ea49103c62c72206bfda4c4592016b361232cc510cd98aa29531cb1e3440d9f26db8d13351a4b4998148f470bd3e8afb5bad4bf3fa527db5485cd11a20b5ea709ab52ef2d48a27659195374c30798b3 (by decide +kernel)) (k 6 8 15 0x59aa4d4eb0059ba498c374bd733d66bd0ab59bf7b572b245ad4844e92ebab03d52a64cf660a4089aa41cba6489c9149ad7138daea5426293c2d66ad13166a92d08a2d56a5490b2a58163ccb68e58f908249e2a57abaaa4d69a94b2c953568febd571ba3558b526f95af4bf1ee443afa8836639d1db3d9b1c2c9132a2afb9d5118f34b31b1dcb6ad4572265b7e8b80455c0d52046ad8b71a3de03a478542341b8d43a8d818a8f354c5371b84046dd0f8a8a08c86a34ca8062aa9eea8bbdaa38b3c93735b6cc73a4c58d5240a46e941956596a751acb6ad48c54dba0c49a2d0536288a65b70f9005de5b205e8c8743 (by decide +kernel)))) (s 112 (k 6 8 12 0x4c811062d82561ee784332e6d9024a02e8bc34565a85a0f1e2a8a1ced50c32a74a8b6721a2b0f15a9eb59ee60789270a1cafc56ad4b84a0a3ead9c87999a20210316674d16d1fd2992a20fc7999da54c09cedf551a64388381917ab67d28a21b67d2958ad1998d4a4d371ae457d9fd74b8a427a9f5766848e216b347682a935a62c152bd491d4b51fa70af254dc6c568bbc2ad0623 (by decide +kernel)) (s 106 (k 6 7 11 0x8ce5808cd25474d564e0af4c52bd4b3a7e9d4a0d54588588fc60955918250901d3a182688bbba6ce2a6dd0b8a9cc0a2c477971b00af4265c252eb51588d4b519ad43ca6cd3463a646a5a87988bdb399a23179ba5f9d8e7688024ef03a2f26c30d8043dc41e6a82076ad26b9b3b1c01ac76ad1662bece120d2aec6396ad06a33b314a381a9663 (by decide +kernel)) (k 6 8 12 0x2329936082bc48eb458150f1448a9a2eb6a06cd90d6d94389e8b4cd10d3a95f6a9cc2d06a5f8d154955078aa7f178b2753e7280478a74e8ba1a35b54b47c08a2d111b36a84de8e2185674b8a4fc5ac798d663166cb5d4ab42f2bf7c259688d498b10b4c91fab239ad57e8abaa4a845be5382c2a11a0e12447433fd28c1e202ae76c307881ab2278bf7ce50596394246202e6a902703a7898e6650156237ac1280a83c1ccd72a814f958e644e281a8d2ee5402639e27caa6d8c58cd01562351853 (by decide +kernel))))))) (s 125 (s 103 (k 6 6 9 0x1ce88488dc278ad90232c4709a5c00229fe68181e6d5e169954c0d6188d21d8e94c42d01ee9cdab0e69910391ca736ad15147243ead151486c1ebb1a53 (by decide +kernel)) (s 113 (k 6 7 12 0xb4a65c400047c25c0f1f255dc00c47290389e36a7187e0090bacd1051e96332f323cd3e647903538836cc91eb80c468a14c0008b14f51041632ae728319221e35aadf5fad16e8b0d90242e8985345a2ecdc14488c54b37927f580d1529e6b9395faf0705d4d721ed1ca131c29e0b5b822fc20e00feb5da2bc555e06e6c91ee8038849cdab (by decide +kernel)) (s 88 (k 6 8 13 0xf97a1388db1c30d0d86d011cd629c01e332c7360aa57abc500180cb3dbd582f9b57192bcb9299521bd72a4782c4e3b5f223aa5f1ab8ac1fbd54867359265cd6c34cf7a82b1f29266a8004674b874e1976a03c5536ac39c203aa52054371ae18939e3a5f05cc1c447560f8df2641cc2a1b57995203bad802f145f2af00b12a590db247f07ce0b95abc288a8be3218ad1729a1cc06f5a172a35c9c1ca4076a0114008fab151ae20501f8c8b (by decide +kernel)) (s 98 (k 6 8 14 0xe49773ccd087ad168806666807dea583350ca268aa442f9c172ae301963995c065df1ab3da001c06079c004182f44d1871e20e8d398099a5339ad5e40fded7f9173f982c7c1f44d96e02062f9c57590183eff2acb372e6aa03ef82ffb8a400d72815162ad902c2d4ba2629eac06085f314a205f7d001be7ab31ea946008860a67c199629000a34a545ef8437ad0be4f83dbe0c797535168af944c534403eb9cd17066a001ff5a9705f2cd4aa911d0b7ad46c001c7de64a191ceb21436e94a49c0501f5330d5873 (by decide +kernel)) (k 6 8 14 0x39839e409c2b0db1e821ce5aac50cc691351cdd180d66a903a3f1a2d73c254f0f4a0380832403b30242f1207a2e478ac56f27074385e6c5f0d1742c06f5d4d6bec25729b1594d7a42eab0503e0bc95380840a7c03f8ca6cd61e86ea0b560b63e4e162abb700076685d5665b261f1824abc95201abaac1789f36c03e0faf5254804382c533955b04fa6aca69f30182486f58734acf2797094ca694d71e165358b754bd89c45699b099acd8ea6b57858a7a9d6abc094d3691f4ed4736a8473515d66a8b9e50b374502a2705a291deb42cd9a2d63cd08205358be5aa4acf6f270f5a67b50f62766e3866b0665eaf2d579629ea05d390f0416399a02786ad15186dd2a72d4a5bd61cdcb (by decide +kernel)))))) (s 77 (s 87 (k 6 8 14 0xac8ada1bd28c04a271e55759c48f18287a01e030b5e242b8d00acf8eb2344249f243efc201d0d54b2a790cb203318340b263c1a8d9a64ba7051301ba700f3aaf864933c2073185a8d51258e4c6f0dc6a322895d561cd46ee7a8808cc42a3792e723caac73358372dd5d4870cd08018acd0addee5903cf736623a1b8d2ae21c681e4c01f8c57c0354df20d5304d988d474b4794b478234bdf689cd9baf1f6403c6d1038e4ed4494b6390c21a56eaa3aa7558af1c787b66bc1a0eb2141af5fbf0655d17a84660b6a51b31383018aee406a14bdae24066cd94140333ebecb3149a5629dcdd7f7b730755913 (by decide +kernel)) (s 113 (k 6 8 12 0x3db8368b20314ed6064c963923c8c00382c9406ad00c0692d63d5803f186649125b84c5e001c1714d76c380abc93e7eb12f4df2ccc0705fae1de8f901ad685b27d70fb5f5c214bce3c299e0c964fb5d97ea63d1ce501654719921af1518e7a892023d3d5522d757abcbf7bd04905aed6283ed6e8ab527835896b01b2b915f55dab0003525d14025639bae6ebb60b0b62962937cb8f1acd5201799503cd1ed623 (by decide +kernel)) (s 83 (k 6 8 14 0x5db4afb546614be50afd58196bd3041f1d0ea667c996472b3c5a9d4b65bc4aab496755c0daa648052cc65ce0680eac05c2504c6a5dade503f560966b4d6b3da7b407ca0cd11ce9335a28b15aa42be2ab12729522955eaa0331bd779fa2e057bc8e6049623ab7cfde246600df6e0e0b21a4a84410c0668d9009282f06a94a92f521752d49badda431099c4a78b2cf0696d123172c82c47ea67c9a85d292c6211e8f6b (by decide +kernel)) (s 73 (k 6 7 11 0xb2f407f24da881186de034da01d98330592634618559edc12dfcb557db55bd7359281d168f2a8c00e6344022ec31957080c0c92501cb3f2d1659e780a03900a3050786c0c7b5e8ef2792a60354bb32d76a99dadfaf13447a6d6160364c524be5c1c48b6284364cb3f2e0b (by decide +kernel)) (s 88 (k 6 7 13 0x256180443106460cdc695701543b6aad40723f18ed2cbeda1bd00ce6e0f550a5955cd60b971564b2032154c969517209698b2cb2d1e6c121640b0182f57430596e199ef7455badc2ba5a21aa850001716a394a8d362280aa6437af56ad154ab55a24b3aaf940a185b5c252977371a85d8a0b5562966b35c79fa9eaf9ad6d623 (by decide +kernel)) (s 108 (k 6 8 14 0x273e993f97e77595f1c585dd28d46c89488deb44c52f88211a17757bdd5496bc66219f2d2c8e038025e446a3f4e9e4fe7468663cbdad178f2b2a04ecd2804c479ea9023288d472aa4e2d4c79f84dd2f7a53964d62350bd59cbd744eab4dbf7e27ce62a94996dfadad570b6f63e4528d76b55d6ef5694a94992b082e89e26ea8f6a214bc6caa331bb679f5b5ad603e497752a5b228fe5a6d429abaaad56ad5d00cb2a9bacc783 (by decide +kernel)) (k 6 8 13 0x3e4680f8368841e090d180d92a38241460ed02a086f5bed42aac46c925aae6b840ecb4860f933964cd7f5bacf3751e7430768800d1e6a31cf560aa4ea3591e17a42a580f92c307b4630530400f0a414bda7ad6b39a299acf6a5ec4e0462b60fd1354b0bd62384c69b44f559b372c5234197ae344301b4089fab4da0006e0f3ef203d1a6d748ac8c062364f9e5c8264fdee4b5a160b27c135d0c76a1e8cd6cb52bcb51b55dd58bead4682f97b5f8d54b3a77a2910dd746d6e92dbb4c59001b2355da93909cb16b580c12ca16599af06631cf95ad4a4b16843659f7dd1565ca24d76b478d05073d5ba407447211d57c3 (by decide +kernel)))))))) (s 69 (s 124 (k 6 8 15 0x10ab7c10280f2c3bfacd183670a0ce948181675907269b3764831f0d0f4da6297cf0e6e42cf59a6501d00669b6a80037d14b35f0c99cacd18e4983670bc33daca63000cdc719e02cc3c96e100dd21c72e15586d8a497d9167af0cc6d58ad9a823dad5041cf93c39dbb7d5f3b6ef31833819e4185dcb6d130ffa018307c966b78e599ade680cc68b81e02ecc088b34970ab6aab0648e6d1722c06d56e4f4b (by decide +kernel)) (s 115 (s 83 (k 6 8 15 0x1b9ea7db1cc600ed5c99992f1f1cbe5ac719bfd6eac7a53836093acd2407d5e38098d49996cb556d328b25e2c14c60a60065cf3335c7d90d0066e83648cc126e4059b891c944c959bd0da2c296aa1c80809aed01fd6ab4146a99802e655d0dc1a25cc6b3ea151efe7808cd745f2b330530037ac17886b32fc9a257d4279595500cf40131cf8ef6b9c68288d16049add528b6eb7fa13bf355bf40cc065559027ee94083395364d7e1d36332f6b (by decide +kernel)) (k 6 8 13 0x1d44690d0fe48223718e7af2521d8f93e1cfc9f10387c389a816384dbe139e04302c6b4c113a1e0c940d536302ccb7ca71c6ab20fb5f27c796396ad56bd6236ce537687982d5ab5eb076b81a561cd17499ef4232561a6c9ad101f82668f9e8a2314a70d935d8f9406eb70225779566e6d9852ebe4930083580d72ee9faee806e36db35d46ae37260a5c735c0c19e6403a400731e30dc481f464cca6cd7149326b7501c0cf3340c310a0371f0ca6bd21ed90af7494343cca6cd345f2db374dc021e6fb8d76bb04b833c123c2ac123c5a6a350878d5ba4cbcbccbd6ccdcb (by decide +kernel))) (s 127 (k 6 8 13 0x630296c78d66858ed24de148f71d85acd982a95a31825f3034a74d885ea81ad645a67cb0e60d28a469eb1182591acc6444b0b3580c2e97c6d7e51ae413374f2a5f406a69c76385221122060cc1044799006373d27c13345a6e2792ac973e52129a60d7e91e30cc68b20c79763167536c84eeb25d24439198037c8d72830592303e4d919364553be0d08e968ff48b06b3ca8a3d180331cad88292e9982880a3f811d2c960b990198febac92d0f1d42c119289e4b25864d18cb6fd3300785fa811d9539d78f6102d9d64c5061b4f97a8c49564c3011b170a0be3a1ca20180391c8d527ae882a1e2998d65cf4b (by decide +kernel)) (s 130 (k 6 8 15 0x152218f20a7c601f3abc70a9e72e1eb7543c794aa094c76cdd5cf0a3cd8b757be8181ad6b367cbe7c1353a5eb45901b60353162b5158e6322f2366996ad1ab16b25f0f49587385f23520a6e821bd6635142dc13286a970c7909063e19e7808900bf4a0b227f1ba9b0c6e385a0c3c5b7e51ae4133066736969294a38252749a22e70b054dc1646a90c7ca7ccb9ad70bcb35a28b3e3d7ca5b568c7aab543468ec20b95b84f5d13d5a550a4e927cf3a2a3a05cd1596c8e0b0daf5b33d2c568132d1e23d18c8067476582525aaef526890026e76a24f19cb5081e63b699a5ad66375a27c26abcb8c768304fa58f3c7cba34c1011c2e1216f58b3 (by decide +kernel)) (k 6 9 15 0x72fcf2c6470c7267103b61409cb49098f2460993f97e395a898e7325d264fe5d0f149b84841e48ccf24f58ed11e5197ae7253479924d8e31c8b7b1c03194d316287d95190c76f2f962136b918c76ce7487823a1b22cfe5a6d4db4ce22a11d0e52277ae1902036a178cbd23371d2ba48774c21d2624103ce86c871a598c59ca9ad7ac7240d69b0466385226a74a1e3c11b6db1d0e4b1adb324a4d11c9ba599bae90f0d68109d0bb4cd639a48b2c7e5f8d7697792a4f0d29c91c5988debe525a050b334ad36c8102ae4dd5998331db6accf4b51853e59cd866ee5c31d2e722cd33a507b55859a141af1c332e7b9e09501841fb9e101abf5a16392e134b97888d722ade58ef285ca4a8798b39cc0e1b6580d0b77059452e6c5e9623f536e735683982478e5d2f8e280c06b4b22fab (by decide +kernel)))))) (s 61 (s 105 (k 6 8 15 0xeaec0e22f5e27a5aa027e0cb4bc5692893abe5dad6b45ac795ebd80d08fc11345a591e006655dd2554aa299ad1d867c2a836eb58267f199dbe5344b57403a18281d460cc06c12d1680f15c06bd16968659295e6c0388fd2e901bb3226e3d5f0a097c19fb40d5e099ea34ae4681d42d61cf129c5daf4ccf31a1cf6e4a63438ec01996a4d68568a2b8700e8cf5021e7b596dba151e65591345193414a8c19c0f5495ce0ad66cdc836cd52813e4c8d01a8818736af95d54781524a23952222ed7d5e32a6a99a34b578c39928a80eaf182ecc122fb4231e683 (by decide +kernel)) (s 113 (s 90 (k 6 8 14 0x1398119302cef287e9401e0b7921ac146904e5cf02955e0128c96064325026f4db2e48ac3eacb6c14a54bbd7d552f04ccfb9ba50f5a162ad664b0ab55aa466196bb60bfa788f16f5a7392a16297f5aa5c4905e17caf415fa667ad367c0920b34a053bd71239149fd603066b96df007718315e41540f4b968f3f5aa5f1599e16a3549a3c017d7b5b647224c08cf5dae4120115709421e7b01421e3b25205996a4cf2a402daeab (by decide +kernel)) (k 6 8 15 0x206ed2a64ea986639fa2a76b0770b4f080603701579259bebf5e1157c4e1696e006c9b2925da242afcae301c5382c53b461133dd934c22afa4697638c06935c40aac19de61acb0f13078b02b8d78ca99ad35a65e760a4cd22ae4febad75fdb5fa9766416692cb0d76c17f5fad52ff5078b30b018325e20407fbc1122d7cac901c31e0b3319a6ab42d19dba5844ac3d706bcd93b5f595341bc7618731ce54b956d557a3 (by decide +kernel))) (s 89 (k 6 7 11 0xac9ad01ba5c838c9158600f4b0506a3401b70e3945382c12a18a5c1ca033154eccd698c155880e298331db047356b2cf2c9e0b41b24018aa0660bb791a5f2fdfca5cccba505123953f1c2ece5929198c59a164be02b86526973c1e28734b6bf5eca1fc740069370fb4639ae934942ce6ed073a5aa02fe2140f81d9e97a3 (by decide +kernel)) (s 73 (k 6 8 16 0xa9f289441c0f099fc5ad0233cad0daa5f8c06b7c22a7c0199fc551970901e781acc8218c59aae2d116d619f3e94806aa0731d53d685a4de5c08d0f0032a6049daa206801988dda9388d018380c6035eb4f34c0eab9adf6fa99c0eb592cb72ac594971ac007b5c2496800c13180daaf4b8436a8f14006b7c0d6619c59a17a301ba78287d291aedeee03699b274ff5ee7c7290e2bc3a352ca98ac57764969370b82f54930dcc6a9f536e7cde40fac141014b92e76c3144d74df61561007cb55d0785f2cd18d01c3d9b55e2903aadab (by decide +kernel)) (s 103 (k 6 7 13 0xf50c91caba2cb726d163cc468d51d779cf348147980c73a5445cd76c7032430c9728bb501e17e344bbb2dea1a6cbed8e533a2c46ea0547c970f15100e862923d90e61b9b08f4584037ac11c8d689001807235d335bd26d6fe088bca428ba665cfc6d11160982af0680a99bd3e51521d1e007235893051a66663 (by decide +kernel)) (k 6 9 16 0x192089c80128e85e5afaae151b8403aa7ae97a8bbd65ab1db059ed7adcb47abcf4116c29b3c26ac1549e9440105c282c300a8b80debe1d281ea8182f1abdeb067ca5de94d984d5d640291711faffb92d1382de6bd68325455231c2d092c558413529d17af122413d0e46af7d004d4c0486301fafa98f074aaa6392f533e0c46d01cc50d8d46301f0e95eb569f3c607a5c1a0e1436a2a365a1ca4c70403066b58aa0a503c2e0d6b0dae4e17a42e0e06d1d44100faa999285784bd325f14006ea54eae1383052480c938331fd7ea07e51ee95a081acc72cb98e43683372aaccb1c81fcea3aa97ab018fbea8cbe55069a181fd6860d6b8542e7c1ce77c21965cf95c9caccc2b8e7abf5a004bb7c60351a058382c17cf57bed307c01927ab7af4b (by decide +kernel))))))) (s 141 (s 89 (k 6 7 11 0xf35e9cbd5392196d82f21ae94c3d32dadc0dba4b5f9cb698f174a8603b5d9ad416932f0b4b6b39b4dce6fd68a022fc908cffc8b399c2a9734f969376bc2d99a6d79b05ed4e7cf39318b3a5d2d4b (by decide +kernel)) (s 81 (k 6 8 15 0xad4511a2b0cd680f126913a9524cb49000d49ad124cbcb55f2a5be5a52ccc859f8c16a8407960ad68a01e8a4e9d29669b4cb1666329be437a91a502d10e928349680743c5fbf1297a730bc499ea4dd68ff93630dabe575618b3eadd38ae35da01dba568b449ce9244d204880c0566004af48cb5260b209800c81bf968b408cfb5b2cc70b2274b4d80cd616836aeab2c9edd2c5234a42cdeb (by decide +kernel)) (k 6 8 13 0x4482214cf221a86bccbd304886a41c249855a4d4032dbaad5d57036aa9361999ed2ae06d53a80d498a4547ba0aaf1fbf12a4c06d5c0da241785a64d92de138a3cc727b506e384b82600db6e35543cc7239f1a0f39f2a1e284c966659edda000deb2e58a6a801132ae123c33cf26cb0d4e58a6a8052ed699f2c1982a5e0816ac8996d6aabcb699fe5e3aced683c2f06d5ebb4060f72af32f5708f680966a4c52020b5ad2c8b (by decide +kernel)))) (s 149 (s 89 (k 6 6 10 0x1492ca0c88634d984f9360890f0923d816609d04444d09f281f045704588246658382a99354ecc96c8f4ba4cd6801b6306ab0999073 (by decide +kernel)) (s 81 (k 6 8 16 0x3a90e5239578446359ad23faf8facab92748585cdd28753f835af588c29a2ba458432ae694208fabacb1c16872592681079bf5957052e6496125e0e568af8c1f5dad22fa41cfc92d0a662b8107d665a9375d0a7f1c4fc8f33e692d65979b4cc93ca8364913fadaba5f087e0bb74b2e6492ce1107890e7a4f5c3477523bd6ebbdc7847f18e74bce44c5980f1780331419c16be5e5a0b5b522f5873b5a2a5a3c218290a1c2f58b305faa386d7af4b52d9229c1490e00c828c1487648ecb4ca8b1660ab41dc18699e0b301f8fcb (by decide +kernel)) (k 6 8 12 0x266c025098354559cddaaad2dd405535699363cd439cd22684c1aac00dc8855d6400d0e7ce831ca1eaba4a0c1e2e2e0ea9d380f6e02a64bb966a9fcad38cf6b9c73358341f7332d17af0029a501f5333d552d5707aaa4aacf697764c16b59ceb21401814aaa59e9645c25c68b00755e46b40e0d5793b307cb96055665833e503f92a748069920eab9ae954ff545f1d02054e964b2583cd08d21caa73c755d8d1a480c203b7cb32a64be5bed2bfcb9406d755e8c97a8060aac5c5aad2f79b83e543a7332c19ae5a180ab848303acf841996a4d15075ea941a4035ac1f3e0f2c8b64fdf8aa24b14801a41c9618322c170f37cac0d46f17264a1983e1b8dd043059a41e305059266cc069f22322895e801d56d5873 (by decide +kernel)))) (s 157 (s 45 (k 6 8 13 0x1d22a2006e09ad2a603459a58f1008cd6e8cf695eb3506d76384c071a8306e9b5dbc520b54a09ad55382c93a2902a7098d52f525d8d66830003a5d8d187354950f2a94ac39b96a99150f6d8e003304c0348255a11c644d153d2c964bd5d6d1afc9f24603ac802bcf294e45ccd2a4eabd2fb297fa4e6e96cbe7dbc39d53f492996e341917f9a572b3a0c592735b14e92805985d6786d6769c5335ae482466598d064667ad34b34ed4143701aa3a4e801cd7972a0c39ab307a81a1a8ac8022755ca62f284f3a0fd3a5973fcfe509c254680e4839c17490439f9679a3c66ca38808fe30cf9d81133c98e10e70de5060ba5c34322184262cd0b (by decide +kernel)) (k 6 8 13 0x2100e2120cd66832c639252a6631cc8f3aaf101b56b352858a3419cd78c4f94178b0a0c3c070803182a10496d5873fca042f09706580d43830a6d138486d30e332f133c13b58e5ab22785fe6936b55c89c93f56bcd980ddae340350695e80e645a8db16976785f923d0987159a26b509929832e9b92af785ea410ce57c689086194178a67b57f59ad078f748f0867c306597325f04a63c197e592795065dc1f2da8121e704850e1519832c15efe138a433e100d5913868e0a43c6199222788def34866316785fe5afc573a2f100206cf93e139fe483b74accbaad0b (by decide +kernel))) (k 6 8 15 0x1a55c06d8f48d6a97fa1cd8daf0b456f03e0057a42e0fa9f6adf2701f0ce6bd5f705e82354bc0b5a0ce6ad55113440ef407a94baad2c46cf24fa48c7309d2dfce9684c14694bc29737a27015ef20614bc2c59a170f2d05bc59ce616c6a5f416459825398d74b098d6f8552704a592d0f061e99e459399ad035acde506412962cd12335ba086737ce8301a6d4da00799f0e6bed03e8c1854f93034183a4ee4195b407a3046b9323d2f9283a593a9f648a40c763dac068acdf63451e03eb95ba1a526a49caac39a314a4a016217848997a58b0f9c12631668e96a5a29cd52de9839418599af400ea839ab3 (by decide +kernel))))))))))) (s 103 (s 89 (s 126 (k 6 7 13 0x993ee76a723588e728c710f7ca97d2c460354b2d13e2883669234222848e216234672238003eac5299b109d7b4142e61346b682823ec8de14f2cc6c001f8c268d6d420445b53af6899f976b1cda1194d4292e875b64a4266c10d3320d6c10f6b01b74f9c2bad2a189e195a7226f608621944927a1f231ad3689e6a4365767830db212688c0663 (by decide +kernel)) (s 86 (k 6 7 10 0x4824400eadb203af0660d15e4902850e8472b74a5800ac52a5b5e93acabc285c472366bd1f67aa81723f4be629870164603f1be44fb57c8960cdf28411fa50b89a1c31b3dfa98b6ae76a1212c6096a3aeab (by decide +kernel)) (s 106 (k 6 8 14 0x2b279c80e739945799334db204ba18ed0054c384dcc9538480e866a0567cf31261504bab41a8c0075d56d5c244b320196a1ee59138daab538e495d09d582052384891d75588eb285d00652be17964d421b046e3650067a2d2d01f5609d73b77bd9654eb2750dd2aea8809f21cb2c4b9cd5e5ce21dae5c267385c32cb26739262a9d596434e9ce4c72c069d09e058091f8dc6ef0a8e0432be70b12ecfc466b51334515bafcf0cdd23312e79c2656d1e6c71b2c770e3109665a0d4263445a02a3c55e9e07db84a5a162a5401c8cc6192e2af57e92ae43586a1311ce66923f1aed727a4eb51a84424a755b64690f051a4268a8cc96a116ac833c4df9e65142c06a13bacc763 (by decide +kernel)) (s 131 (k 6 7 11 0xab6af0a04d5e95a2f155f6a159871a2a2436c755a3c46314a2bc52c2b7cd50d756237575226194446196aeab0278a0b62edeac324dd336ae56ce47d56a8352ed48814df38bc5e287864b934f19efe5a012c48441afc6aacb5d8c465a2d35267037d2a5a17239cc9ef911f5743 (by decide +kernel)) (k 6 8 15 0x2251261c7f9c0140c0268d24eba1a347ed0654bc50a52da3af16c0306bf1a2dfcd558d120cff204eb2f9aac46034890940c59ed9ae148099f8c29c27f2aa03c689938031bb3fce3d5e2630593d9e614bc64cc49cada98718ab97155e2a3798c475944cf5545dc0d76ab40527a2c16332731a97e3349640a8f1a529182f5743e500eac94025d978b7365b250a14e332ff3401702f3112c00118d542b8cd12053fc723c4cefb64ea7f8ec775fe4f688c12828fe22278c29ba82a415baba825c635aac9c06637531478d0511708007e48a052fc624d0b (by decide +kernel)))))) (s 93 (s 120 (k 6 8 14 0xf5a1037c74be19479b4c365a0c10f7afb523b66236732329a25609b8aa1f23f1b2b2a710a4623a2c724df944093a504f8c79a3e51e137902374bdd2d6889c0b42d14cd1c138ce7375897d9da9cf92d63ce5223618d6191591c656f26e37b0cc6a303bd1e2b2301be7a1232cb0cede34c312d1b2608d93012d1608588d33ea258f1abf4aacf156eb2ad069b369a37c3247a56b1e76321a36427865ab1cb542b3748fc5bc79a6dbac4b61e0e7242122b77a17233cbd6591ee21a98603 (by decide +kernel)) (s 119 (k 6 7 11 0x292bc06d861eac0d09952a0f2b74140262980842309aa9a2c695214fc6eb35d1884c3b2d52c048379e605164b4ebd53e0535e6eb0008815297d169961ab031ace9ea8a880a02ed68ca9be4a82ba0f559586147342c54e8af3cc511875458a72f3e79972ea4dae0603 (by decide +kernel)) (s 112 (k 6 8 14 0xea0be31daa543bcae498d5de4e97942db38c01bc7bb301b54f2b41de54f55ab5342e60370fb2d16c808e989659553a6e599a2b269a05897ab84e48588f569509cb82a3474ec6435cc3e2cb87c2968b392165af17284a588e1284d47c01826b6086b9761508ce9893066855ec34db390df3bdca8cb50bd5b188c298672f1ae204810df8a1534219d30c812f06846d95244cd2cbf180de5b2c522472e749a0178172273e6038186d359ae845cdb3004bd36365a8588d06bcd7a4d3461d39c89c36c0c06c3 (by decide +kernel)) (s 122 (k 6 7 12 0x65c54e643b257b650e4325a27b244f41e5829d30511cf3826aa9913c12af6aeb79a1c35a3d4b4e60abc0213c872381ac368b45c043cf0e70d133ce290c0679c56a450216434513fc9c48d164355069cd4b6e66bb4d9c552c01569b75768a9b500d194d40a4d941e5e280c86758e4bb9d026f646b26fe5a2a163b4e8d5a26a04c46c3 (by decide +kernel)) (k 6 9 14 0x9a35440582ef13c268a8962a54f4e991e65150298134456e90b7ca162d9ce8ab0a62314952a9d050680bd512653e783450a1d717038db8a7cb2d56c68883aca6c042ca5ca108da688b185355b342eea93a69991004acbc1e2a129f3b50583a7035496581643bcc8b3cd452bcc46f346b55e99d34c8d1644fc186d0a7e5b0c6bb2a127080dea90a68b960961c0d9c8958a2c29235b9199182ed052c60961db3f2e5254402be295e406b04d16a9139d6bcef3e447d5208badb0432609635824a82200534cd89cf911c4b8446eb220745fa428ebb2e329c84de7cf42238970213844cecbd5422a7a4476361a3c352a58f2cb2ec65a22005a1614092bd0aef127a78f4e68391e285211ab08eb52e114e82a6291c90d070e86ad1b242ca6886184de2e89d517bb66965a27405c0c07e3 (by decide +kernel)))))) (s 81 (s 88 (k 6 8 17 0x42d9a3de8191ac46ca4232954ce173e1100cb1c5d66c256ccdd78fba20094ac49d56eaabc303c92e59ede2f4baa5b3c4230a669e187824298640b218d379ae06f8cdd052d9eedd2a2ee06f75a2c936029af381acb458d12429973acb5759b4434c16e999892ab94dd394a648e44e5e7489c12397d5b295f6345f6e56eb4abc2e1a97e36cd94951ed992b20a7198cdd09386e9c9a9615ca69691c4814d142965c4d050a093aaf9429ab84d421dd6ab514be5049a96f5b64b925a369913599b914b4515b45a95d6aabc0221d0c3297dd41e540b86d992a1e0d95548f49bae99b2c77920a3162915065d74aebe1eb21b9365acf8d56e82b12603 (by decide +kernel)) (s 95 (k 6 8 15 0x2d51018ad1e02d688835789a24d4b45351be8a4603d4c8861ccd2eb3c12b2e3205478091c7394c9e08eb69bad5975b640d097b1b8fc6d973c932d21e3e7e188708745c23c0ee59718d6ab5d6c73700331aa801a15e3a9e43a245168b86c299b57459ef0b50cb051aec90f860a4246ccd121d9921ad101a53a1c2c0b3c333a6639228783656ef13699bad905465ca41a9b330ca91980b734a66a67cf1c13054048c49d562b71b6773456dd6a58ad06552e4a9499867cf4239dcdba71d16caa7c95293374adee31ac564f474cf0f07ca22d5c614d9214618d3 (by decide +kernel)) (s 90 (s 61 (k 6 7 15 0xad0a3de68d6ca038e4952c8a3de6c9c6b8c90d532279e1967b98c2a800e1685280e4b0a41385916b1ce8ffc98a2e35c304120500e482965d2f2d01ae946a4b59a052467a0030a70e185daee921c90d619922308b980182d0a6c394b0210bd068001226a80a8b2ed9ed12e41d80414e323780a0c24b0584977252d171cfab (by decide +kernel)) (s 67 (k 6 7 13 0x8b45ea03acbd1852c32c3cf4114c70d9eab6660b67c363a019b13cbad231c3d5ba48e078429a93d6e4eb2f4893143a98393d08daaf79cf2b25deab4b4a68b3b6092315856bb2c1788c3a48763842ba93d629618d3 (by decide +kernel)) (k 6 8 15 0xcf5f0bd3fc98120d72b568cf4216aa98e4d202e8b8520446aee41242904a60305a4421a24318dfca148a40c634a2c5587572922f794a6035da94aae89eae961224af44e16cce94afa5a2f88f204630a95accd610da982f10918857a21b9315d0eb68095d6406988d0a89accc46dd62374b126a5b2b9eca35c280be245ba31bed31c54345ea61c965352be4db0d5f2b75b404883b0cb3488dde72b679c66ce0c76655a3b4ce025a9a2d32e78f46cf94ca269b36923e5a6f3cdd6f56f52b5d93dde869e16e315a147809561b43a3ea828ab528038267b6ef8c90c1686436af01b7375a25e7310bd2882834c1020aecb8c91d4f8429b2a5006f5c640852e4044341b578a90d2b157ee03b9b43eac569059bd58ed0a6ca0361c73 (by decide +kernel)))) (s 96 (s 132 (k 6 6 9 0x192298e60818a7070e842b72cac10c930006ca8b8387034cf54891a296436512052cd7e18de80723 (by decide +kernel)) (k 6 9 16 0x64b272bf52e72b29f190aad968f7a60048d663a5a4dd72484c39301828d028d6064c732e70d9c6fc0639565b206bc70ae443aae178e94bb5cf21c34352e1ecc7079f6786c981ba68819824603b0daad51249b8d74b607e78614c32f595cb55b8c3387fa549efa054d14c6197c891ebb15590d96ddf07210bc3a18311a6dc8fd9e1c070032cdc30d96a34a967e10d97ab231afcf8d11246b3daaaf590dcb557a2cda2c17861953de84375b8c8f1b18d6630c970c0dec385857a6a54395a5b6790db30b75b0e17874306b364ec21b2d964927aac324765ae14a8b7ad172f24319268603a67ea67e56cbf0c745a254fcd0cae1a2e3921941cdc18c6b849732a8124c783458597a64ee0c78f1e870a84911c70f580e155b6563818e80241eb451218d352d6b (by decide +kernel))) (k 6 7 14 0x7ade5c72bc5d40b586258af1600a6503c69a289fd4c381ba5286016c263c2e161704961cd9202482855c13185b17090124b92a8a38c320016c96c5da80c0040be391c0c146baab365970282b271aea5d2c97ea030c970060d1a25293d101e031e9788de9921e5e54156035c2a4bb573aab82198ec7c3 (by decide +kernel)))))) (s 73 (s 87 (k 6 7 13 0x2d6b1611d2a8c300db00ebde48f55982cb134d84c7549cda9a3305b9567fac960b586b5334da90e1b17559ed3a734c16e002e7b4c277e1b4d309de86c9b292313b46f3a6c305b67a902d3ef55d2dc23190e1982d822ad4e6c35818cf30115874ac1399d31e6c3744020a921d5b4d0a6d354b85c1856ab58836c173a70705e23e18d1c8d32e1d4c7a5092e4c870a4b5299d18603 (by decide +kernel)) (s 84 (k 6 7 11 0xe42ba2f12734514e9d540d736b591ace9b642bf10155643148d1061c27d72b84c8f18522a78d3f51ae74ed7d3e71e0d68a3dd860a04391ac8663850223a52ad4a0d3c702abd182d1bc80a4688153050a2a90fd5ef1ace982e65f8a7e676b2198d160272d486390a755f0c529c606a3dc0b8980540e4b (by decide +kernel)) (k 6 8 15 0x1a634e6a6455d2852e4c8c68f8c862931a431ae1991a302669872b33ae4c8289cf18a46b864e8001981386cf8584ce8be31a02daaecb013ce33578d281801c39da1567ed0003247a371c2a2d066eb4191e8e1429d6c8d1a26ab018ea4e60359478671afaa17cb06c312cf9d2614187ce17c70c36837f014e921992006386882eccf9b0d54c006eeeb5ce04b2c16d0c002a8c70c3260030f47a58ad71aec61e902d92418096c96114c69ae5abf8d13a22d56193a013067ca140b7c051539da3c0a91e66683c0a3a601c6a1236b27872269a23cf54f803aaf4703 (by decide +kernel)))) (s 69 (s 87 (k 6 8 15 0x4c9060d36fbc357b33466002a146fd3fe4f8611837b0da6bf11814e94c2371da607990cb3f93e28d1e10cb99d629201586d3a1d31e1746cb4087c2180e0992dca01ebd5fa8dfea0331c21596d0a3a609ea72f642afdd9406dcc720149d5624e97aaa993a70a30a52ae7c21c3331b0953ba3e7ae960314902af1426056c5a2d0753a18c1543ce15a68d61424812ab467793a51e14c015a73 (by decide +kernel)) (s 83 (k 6 7 12 0x196f03e010f69d09c07f9f063940649023b2ab1276a77bb709bd4c589cf6d8f1c305a04c2988d09b4cc26b9c08bcc46a2f8ecb148d745f1d02e60a3463a1a490a71c11bc1c604aaf7343860dd69ed3af18e18a1c3adb54c474f580f46192497309a35290a7e9b291a5cdf34cf6b11a2e031cad42e8c92cf204e00348860482392fcf83ac06c3 (by decide +kernel)) (k 6 8 14 0x7a4788c01837802d0a2a604c46850d0c7500d1aeac0c04b3e799008bb363fa7d304d96c88200f46894206d42e1b4d8030a8264345b2b568ec21a30787945d99001c291c2b127434788b5440062a470acabf5ea1ee196029ead09f29d036c8ecbaa1587c0072920490a615b1623d54490fd51219f3c7184ca1a43e1c2f8e51af9429c2ed7e9aaf476315bb4c3596c8d184d61c2b021b2d0a234ac3daf2b118324146ee79219cd3240cb25a4c8639f0c168543433ae93a3c48ca9f2857f5d1b529f3d5053c67eb2592426ed30c99daf801ac391d8fcb (by decide +kernel)))) (s 113 (k 6 8 13 0x24111c0e54189754884074c36c01029418d3c566f8a20e9baa01a785dae9f9592c34703c49214f576b92b1c23b4078c0691ec6838582283d68baed6e6b4dc4909305ce39725a65588da9fae9e48d4f9fa80d466890ea5af24d4e32c3a879b2b2d92126cb7688729f0bc6180c47083e3ac897202341b16ea0441559dc4bae4c081a67b404912dda76e54233ad768a74301a7cac3d447a0ebc2e17c300da0412c323b4eb8561e8c3275d5591a6c80d862362f4b65b15d86b8c9839b5a9c8a6d3499f33b5a298dac169bab8c49e570a032a36924080045135255625d724c40291227079803a7298255e4b47b80c72233ae5984d75a8c3ad182d661d10c16b30e800e9875943b53d4e9a73c2dab (by decide +kernel)) (k 6 9 15 0x7c89e14102ebf55eb1190f1b3f83a807af46089d86f985a1a334d952f17569cc161b578b611b3a02ac5380981b443ad3e0f1064375550a20cab15bca04814bc50a703cad326cf5426a9caca7eb9c3d51edca0a67504d726309e2a10922102d32af4bc42698a1804f266ea14dd63347a275c59871e8dd587aa8b5d4ab0a61b456082bc37a15b2d062086eac3caf727cf488f72134af11853053e713370cbd7052c36f11d7a37566e74c3d2c33043ad3aad1f8b8e6b65d4dca6173ac3262841321c23580e986d5e161b5b30c023ee15df6c9703549060141192da25111f96c9e829a0f727c10f36390379bb91e2d31cc73d1c2e50861dab0d3ee58656135808c29e966372af27c238521a670ccd26a42cbe0b93a4930e69c30923ad3856144e48288ce13944741b56c58d3 (by decide +kernel)))))))) (s 115 (s 95 (s 133 (k 6 7 11 0x29a14d18b8cd729b573a8ec70eab8e532921c65ce559962386091b41fac498a666a9655b56291a715c26c0242c6134c94d02655bae86ee796bec08fac49a530da804852a26b21ba325006971b9cdc6b533c80cab6ac398a740d74a356e49740967921e13dc88200209ab3 (by decide +kernel)) (s 73 (k 6 7 15 0x2654104ca806e295135b6d4a6437472b628e8d594ee1f3a6544d699500cd569d3464b179d1ab8266ba1c6f1e469e6a28e87c412cf92c906665e0d3245b54e3b5395728ace8d595788942504b3e50619699e3ab129866084359344e4ce9c36ad3982e565196e6d5f56caf82065804a7c94ae205f18290c140674d0b (by decide +kernel)) (k 6 9 15 0xc374426c30d419566aec73b562d5ab630a6096a71a32db7c29a82c3334e7859aa20cea6f0d325440cb8cb77e023dcc930d72f7325c36ad194c97634a64a4396d4800f0d5f2d8e185451623418a710af8e0bacabe4d8266aad790f862914baa1dc5d655e2d403428e04643c59275b0e351a568a012f8a14d10228c1416b632660ce66b5ea7b82bca6880a7cae35ab55702321b9715a66d480a88d57c7238498d35c62b23be6caa0809f642b4cbb5a6c8bec40d0065b8d2b148d4ed1bc29e3e20029c1c400998337491d54d9a08e4ce36d88ad4b53d4996e305138a68bc6e35c1b3410e46e5a1609c408c34993991c728bc40967b72c48be625a65c011320412e126e84dcc16a5226a1723c49977e25b8cc52218522ba1a256372d331405c1992904e09f6ac37c76341ab3 (by decide +kernel)))) (s 89 (s 127 (k 6 7 12 0x56488a7a94cd5d7458227cb61064ba34b667f9d24161c9fa56957f8ac13e09b90d1160878b03f4e95ad8d479951a33ac16ebb3a4e4ff2822b75d1e0eb8266a6a1c4acd4040d04a232267941be3254208cebe52511e8d2d8b (by decide +kernel)) (s 87 (k 6 8 12 0x620465b397181394940990a2d56e287a71a98d2f98964358a6bba9086629d11b7aa28869c6a70d644f23c738499d65c685b96990afb9d1aed4a28c16c134ca166a04b3c97ab62f4b21b14a925a43004cd26a522809c4d4a38c89d66b2478672367bd89a7882499446b0ceac868cf1800a4351be6093dfaa28061cd9789c88e7980430bbab17047e708a5e6b31c84362df21c23c13466a9d0990e10c066b01c0130bb2808276a40c688851981096c5a8ceb (by decide +kernel)) (k 6 9 15 0x9990047027a0d426321aba16e5da5c01019ee6438058b227596e1103107494034c53a086d314998a342826970f652b8a5c9d64898b8469bf33cdd533b5ac40cb4b1e44c86b1696a3fc92e862d2c1803f66a5c12870612e8d2c8809c512cebc5061e4686a0cc39da489826ab9aa335480066343af099e7f245fe4d4ebd211a648f3a066c5e2da6c03365661134e6b4e185284bdc908719b0d422025b960a247c02f0a7c718335db1509264503312ca42b083b5f127209427e20cd10a79c5688d86b8d86b3721b9749f044836a72b5c89461aa59282539b33be68d8a6fe97260a34140094c950a2b2db5b42834ea0c01c137231644c532b528cc51ee746bb609866c4842c33218bd2e5595cb75354ad468368f3e20f1bae87cc11cf12ec10c9484100675973 (by decide +kernel)))) (s 83 (s 96 (k 6 7 14 0xc98ce01a70c12236c217e389a3b4eb420184d09bc069b1e1346be17ab89221f00183a427293ac2c369804499d35322c1d522f850d6242007ad29b8c9682db3ec029801c30dac79d6d59254f6aec40b93648d71c698300eb89a341cc314003adab2ac33ca956304a9cbb170f94ebdac39be6cf8c9d68b40855c8eb4a613469813 (by decide +kernel)) (s 116 (k 6 7 12 0xc5af9581ba700a58b4ce00e6435c735caeaed7105765e25e516d9fcc93b4d1674039182829d717536d3459d5d7593a4ae4bc495f296a6c44b50864c515d64e8a848c494dc6fb789d224df691394a16ca8af329bc5c568311aed123ab51d66906e218b55bbc003f9a23abaf8846fb4ca6b09b05d7224d96bf762dab8ae52036a378cd35596ebd580d9a6a3ad29813 (by decide +kernel)) (s 141 (k 6 7 14 0xdce7373c18bb4b8c1a847cf87e5060474ee52b70c56fb2ad7205dc20b0600b1019264f40e0540980fac5403d36ac36f024933753e38d531484831592c08f5e3f9418139401122899c0e59a80010f2485ee41bf81084678284d5bd316a4dd40880102e94f6b (by decide +kernel)) (s 86 (k 6 8 14 0x12dce6324d4c8f25a64f4d5b515ee6492988dda6a0e7891e940e1560bf1af9a11b9066134f9f862f16490bd4a518a4f0210d0e310d10982933aa1820f80b409bf304b53d6d2570e0d3125c7ada62e69f66d702549685d24890907a4ed3f962c932494d96ed1122be59ae48303986d222f3e4d8dc9a0d413475864e86985355a1dd089699356d45789d7499a11d96ac56a16c5ce4920462c69c13 (by decide +kernel)) (k 6 8 16 0x3682df1a2d149e5789076b2588ed2498c9f323da9f29d65362b51b21c9f6873c78192e404f927cda869d254689037f1c3e49f36a62e938292038ce0f0444cc2691f23e4c377628d6ac39f1c10223e4e23557047870f9924e92b813fca0cab4ce0007dc17a11aacde21065344f5cc104725a1775aad8a05e291a558d33aecb974a45311d356535cf25d269203ecb97458b44699d4d67cd569d11f149409a344a156436286885caea5c8fcdcbaf3a62c4669cab01343bc5251d9f65cb9d250abe4f27c7c94a70976086ad8be1853 (by decide +kernel)))))) (s 87 (s 88 (k 6 8 13 0x4965724e09cab64b975ca70499d0ea59b0d1ef944af3539b8d106424d3275cb3356cf84ee3cd16e57ca4cda9916c361509c2a6a6e3518d5cd4cb06abb0d46644c49c2a0a8eb0448292af95399d3c2d966ff00851572b05d6559a5182b0c2bc4697e644657b9c2411d408e479a144ac49d5321ee5c6ef2969566c11a8e2b0793e099e33580ab09a4c2abaf1ca55b05c1c2754c86a3978e49f07c726493a69cc39daf8116b87a66883990f72490e69cc69cab871ae0684300c36e8078f531b5e8dbb53067bf53d1572ae517d57700f11b34e1960b73988f52141595018934e609ad0b (by decide +kernel)) (s 73 (k 6 8 12 0x2178986a14aa8c4b61ad5d1bcd0154684439ca2d4bd47031cf104dbae0f73426dd69cf1ae538c4343a21829d00cf982e0864ed1e23029b274814824d78198db08ddf334eb30cc7843acbadba72467cb34eb30b45e01e69ce5518622803e1fe4c32a540e3219b145c647b9d7e375a0b65d8cc8f2187590f33e2172cc20d1a4ac1f0e11e404ae01b51bc50eb01e8c14e80ec900741340f04f460f1c1295aada2f1304623ac29b2d0da14dc13026c77b4933a2c92754403bac2684d7184d4bc29e0d9ac91e745a8e6b (by decide +kernel)) (s 100 (k 6 7 10 0x64f1d529c2095b94275ca5db84d722672bc1c939de63294e55ca2b21a33a9ae94adf6e14a5298a58be1b0d20e5cd3a9b8c0363e6284b4aed4d52b3ad470c5fd4c7c4d3a5f365b07706c15b3c959544738af1385d589695badab8f524372d0b (by decide +kernel)) (k 6 9 16 0x16b0d4a60b50b09a443e7f9d1dabf2683c3c80f87a905aa371bc57a0f875a8d8bc4e7c72c95ca2f15507589719ea05afcd193484c5007c362e26b121729072c169d7080226435a8e784df180d1ce586b2a8f88280089bed8a4a128518b3ae6b2677974ba788cbb169ea11e84add2d5e521475a64cdd46030b4a5875b63471b48ba8008c89c4d22564d82372f575489928010ea24d29e11289ef335b1675ae4a888f2430b64e33a80253648526bc2853a919c2e09ac326cc00362f86e351a3c1bd06904e2572a474e23351b34fcf03abaff263519c3c4eb126a3629c73a2210ff28de6939f1679d4917e1a92bc4bbac92cabc2269cf063933c16c5097aba0828d7e40ceb02e1fce9d54869c466c3484d33c9021a9cc79b961920e93ad53994a21f0e52c97175ca90c8980f5277b2a70af964a4eb0b05c000e929c511351813 (by decide +kernel))))) (s 81 (s 88 (k 6 8 16 0x1235a6cde34b2f922068dcdd7ab6c8978a9af46e565e89ca666a9cf0ccd76e736a72bf7f1eeb75b9457734298e510d3874c113f836e0b8d293824f9295e03690c69f29f79501c53dee976b9623654e4d7ca4069a9332d86caa933069f5f2a500f49128807173cd726a2471a72eb5ca9250d138e582d0ae24ba5db3df0ae939cd76b3443c003e655d66b36299eac64cbacb5313cd78667c98ce294a57588fc456c9f1c494e434cb9f2f2ca52bba11f2b281735f24400deb (by decide +kernel)) (k 6 8 14 0x1f245cbbfa6c11704d169465fe40acf6e75566c39f2b5888997304832f14d10014cf938f578c800766c90042480b32e320c73a1314e603ae340e655e299d2e24f1a666b8c90c03d67cc32dc9089138cc3204b45c10a61132e6cb632449ef61c7ca02320299fe60100005c8dd6d8840f91a2030e655c4d23b873d1700ce1868b12debd1c6d7c917ead962f42e27c6db12abceadcb21b152358b2265cc19ef49a4bd1cb8aec7539e3317f521375b4782cdc566b0662a3dc19e644d868add65c22397232ae55969174a7262e55ca33d5a1374ba58b1500341406624e5237ca711b502ea62c89be6c627ab4ad9538e5c9609ea6cd26b2958937676a340086890912b0632b9715b8ccb35a4b948d141b9a4492b72ea00e3a9ba932d09bd623 (by decide +kernel))) (s 77 (s 90 (k 6 8 14 0x6e2f5b424c2699f2b3dce9699a768e909e2a51d14ecb6d131523333a33c26bd6136efdac4983f95e78b9549221d38eeb826a39572d5a843adefc574a0421d644dada6f1794a5ff5daca9d39e7294bf26b8eeb654a3a7ad950ee9426e5996431ccaa8ff3978d2472a0c3a427035ca9c28b9daed239539096794b4c56c1c568536593d9409a8d94e897a8d6a11341bf57475fa59619b964332d8b85062c93a4ca803adb28351e2897c64200a643ebdccaf120e936a830a76a979d11087493a4a05553ad2b8b51cf3f49de4424832dceb2248c94efa1b3c53913f4cd04d0183371820477910189404dd69939e86c8cad0775a20406e0dd2520df6928073a032ceb7afd30c0238408b94e129954b21fa5005372cab (by decide +kernel)) (k 6 7 12 0x311ccd053c4684cd468f0868a4304374cb8c135c29a66b0182d4bc8875f9427f93a4a1e70a94a392e072a2a95038469b678ac7ca6983917ab79e3c8763e182dc0b5d9265dd09156a5f3dc46893ba2af544ad678f57465c0e6b41eada81004024c72948254060503c5c51266b6df54c8eb5200e751b2a17403c51030676b0715218d3d511a5424c26b9d4735813 (by decide +kernel))) (k 6 7 11 0x45cca574901cae21c2670ec688700224c8626669a6407c31ccd14497036583aa5c7178d13978ff20c019f324820cdce494a2a64989a0ce0604cb696db55227332de9cbde4cf7ada1276b4068932da67a736a683 (by decide +kernel)))))))) (s 127 (s 88 (s 93 (k 6 8 13 0x16a956952f1f26c51d72a7f8f008da575f1bd317caf595e02aed3e77a81dd7a922b201608be2576a92ef54c93fa22ed325c07e3dce27c6233295993662006f58535cd9f613688d480fc76a5dc468d7e255976b01f803eadb6a9237b14321c367d654f1523d9795f2d02a62a4704d0c13e3f2ef26484ca2aacb16237ca971388df1acd02efc800580d4779caf2adbe7ea22d9485652bb2e57aff1b9bbd47593aa1a97a953855045f903ab01893 (by decide +kernel)) (s 89 (k 6 8 13 0x5a7cfc9b00966e7400980a648b62fc614ed3340f56aa5c349a58b22e4680fc703068566858c76f96500f190c56d68050960a5dc26a97e5a9cafc7ca8dd7c542c6a395006b6146a9b611e1354be480fc60d0c49be62ab2f932e28a98adde343b54bc63b687237dbcc6a1a432a4d4e88445a6bb439e5683572958d5d7e79be532997e322df6f6619f6749d9f64cb5da24cad731580e0b (by decide +kernel)) (k 6 9 14 0x1384fb4eba4f80c9d4d7593a53c108d8be5424a5522465226082da9f2a280827cb75c1ff20bd7e0298939407082d8bcac8b39aca1444ea0b9af960b2b0cd8c5304a082e7af23a88252c524144100d89aed3a0aff963da9038222e945243c6199074a3f2c39a6604178e539bc3810cc8f1583b8d4a7cd57e3c825a848181705ee4198a606aa13cbf1e56cb0396ebcf9251f290d152a0b12c76915972d051e59cd92ec60fd71e74142342809a3bd2e489dd655fa446dd14ec15cdd704d1394a7dde0049dabd639575957a364947e50201de54b8bbca9650002bad8b51b2da8d5d78e5405902fcfab71ac7e5e44d7257ae449bd643d5b954a3574e7ca45926190bd2b5a74b3dc78893a4abaf4909aadbafaf2ab36e80754e96eb86cba435b170588e2b (by decide +kernel)))) (s 100 (k 6 8 15 0x849ab03e75963c4f0409ef04c7c37c913058f0ae068983d8cd6c42c0d89a65822d024a604995024611322c26b13ace07a5025b2b0cc80e198e064b47ba56bacd04af323c74a8cebac98a1c3058f060b650390d954644c46b94a39ae346eca34954079ca91109d8e2b54b1152a0b274a762c46a9616304e0027562d0905dadf582e2413a8fd30307730339cad42705aa6b2c046c5a539521a04f52750383c17cc0c17cdd6a311aa6c644f4ba5314b638513e96c694fcb44e952a5e8e974a75824b438015b13950141dba280a04cd16ad1d30e141226f93a0ae0645d2a836ea9539d6a90390d811594a32264b95002b21a243a53a2a760c5e9623a53bfd68697992276b402bb1ab3 (by decide +kernel)) (s 94 (s 95 (k 6 5 8 0xea2465e48913320b3748c3a1ea71050a3a567358311294a485457a9d4e16943ac46a3 (by decide +kernel)) (s 89 (k 6 7 13 0xfad0fa8268575949a643a51bae50575919a74a30a52e95d7428d800cb6b3153d59e68645daec86c52264cf22088eb7521ae6cf520e70f5eab435a757bf4cd008607560d0d26e80ccd6a30c91000ac3389119e50b9733ae09de4011128654bab5a624ff21495cc8d510af2bbcd9e43407a5ae486b504bc4a57226b4c14a2a806661ce0b (by decide +kernel)) (s 83 (k 6 7 11 0x10d3c9d7ea64c86991c6f270723e49283382c2cf314645a1cd0e795d9749d089e4eb82e2ab2c93a51890c9a96ab4ebd642284ddba538aa560a09695664cb9ca582aa8fb28a2b0d29c17f94582539af5294d1fe683d1e40947896630cc980ef274234e94ec04823581d15664c942a0ba274a70a12715a2c0e94fd5ab9cc960ba134a623 (by decide +kernel)) (k 6 8 13 0x18c06afd95a0a4a64912126cac0481364752852f57d592a3c2ecb251e65e4b85a244ea5055973255af87a12b2f4a0296b8115793643b72a2521e56230792c0998aed73ac0a3a500b44ae1cd1b8d4ad1809488f44bb11a14a0007305ef5005a2e0912a077ad6995654c769a4a88b22f7351804c3ab09b64c14769b27ac965743d6038199319a8981233c831405170942acbcad9512a0c9d285287ad1953d5eaa08dd170481e6199054426a90a5d05645aa695e9419311b402b460c01d2851134ee961f0d15da720e94623488a0288759a01439c2ba51c135c991d29c2849a251244bac184e94689d0573cc9403d65588e2b (by decide +kernel))))) (s 106 (s 89 (k 6 8 12 0x2768de9b6eb46667c80bcccd0062548d6cb01d5cedf201e34add6166ba304b63e94d4c7e22b07cfc5cf8e4e140790935af5377ad1a72ad77a9f526702c2174da898c39d5ed549b832726292d312759604dd06a300bc50ea5025b1664e55190925caecbccb2e26cb5188c96a13d2a118c59732cb9333f57505aa7d499993cc8ab1f15e508c0644dd466d8f1e911bf3fca33553206548b96315702ac58aa1311a8dd4f343f2ceb (by decide +kernel)) (k 6 9 14 0x734541466566355b231631c85231728931d8f46f9257a366b79af5ef4959a58f460ae30c8d884d554675e659546cac780c899678928284b6119aad52460160c375160102eeb0ac46aa62ceaa01542f31c0dd224234eb650ac46aa590a0231d9c39b1385442bf079f10be30096e32ca51d0508e5436880acd441d694c1ca85d38978e5cadc67c0e7e59e68ea30667afcbe42974bd5814173151a4648cc8170ee6e06198d1c004c9f3e688c55c0fccc72a8de69a3588b9466fcfab2db7952f028ecb13c964117b3d8065f9d5de640640b3205d7a8d8b749521312d73f9366e92a4271588d125b2eb2a0b9e6712a402d291f180f941b202eac3274c7a8c46c9025ce08af330df00170d5703f7b2cc7035553d9e43709097942eb49055973f488d12bc38a79b1174663b1993 (by decide +kernel))) (s 112 (k 6 8 12 0x2d29569a1b0e5043bc17d983fb3e381f0ed7c002cb0fd43bb1395f1ca030587a59f3b480f3c2786abe755e1aad0c369300624d726b60a94300a3b4c8e3e7691ea5e3e54620d02c0703259a1774ccd7422308b474f74c9ca9e251925e06036199339ae7c54e8b882f8b258244a309845d0fb3220f14933f1fa4b24cc8f61da58f6952f1c0f33e09ba65c4882c5546b356f93b0f32c3c0140c06acc57ce73526d128e86b98044321cdd2f800eb6bf3488374f3206d12e49b0f5526b166b448c19a035184dd28be0b0606134962f12f4966965c8c59519361a130526d1d280416893ad20a6934028dc623 (by decide +kernel)) (s 89 (k 6 7 11 0xb4d8e4d87563fc614d368280cc0249bd0c49f25126344e88bc7038534c502c8cebc6436cf8532c321425b45c8c164e54f23ae6b45b3cb294a5246eb62b49b03489e260b856c59a568840582ec59d623fcdb790cb05c4875d8d46f92eea44b58a2846694bc881445be4cf7c916634451f2325b1580e0b (by decide +kernel)) (k 6 8 15 0x635188a0019fa438d485460300316243e608f0298f14891a9f0c32741dc26bd253bcc883e5419bd7800098cf992c1763ce896154597e9539d6f494c470bc3d2fd28c50144bc7c8d1254c728cb5a0159164a1df4828c6e368f4ad27cdb2405799a21a900cc06b95c83312cc8500d1d8074f00c7c339b0a8ced68f05e3d189505d28930cd8bac28158644b85293a3458251f0580c26cf34a8fa382e1fa5c582a0de2c662575fe418035188e2b058f6a03690143c16910159e5137598e2b14d2a28280cc7a3060b0e6c4d5569abae70849de508759a9274613449b280c034633cf8e8685e6cb5bac025a8e2b91ba7046b4e63d4853c6135dba27514c4b29461cfcb (by decide +kernel)))))))) (s 133 (s 100 (s 95 (k 6 6 11 0xd70feb8129a258073d4872e6af20847124ab0dab4cb0b1d0c14ae2614b78b3204d83576bd94ad8096a3dc857651a99a95c174a952a25a8cd4f80962091f3eb618d3 (by decide +kernel)) (k 6 9 13 0x14b08609069911a4382616314b051ab4c96907b2468f4c4e072a35d063b5eb992973a9ccb821db044a65b164a4736e735c64ac5faa81a6b4c478bdf4181cd1be0301a673507638ac468ab90d3c073516e9eb6503dca32c31a68cce69081291521d0ce6e0d92c301b28086874a471a60b62a570000e705a0df2249546f1482e1816b058730af72eb433510e7e2c03a90c78bd482f53161c12f5225890e7034afb3893660b5284b61a8dab04807bc2a8137557bf040d557974ea037bed58ad4398572a04018382cc6a52a48bb502406aed5284bbca53f3c50339dab9cd894b4c86b531623519280cc80509592e0d87a5a641243ac8d18703f3b980421618d34672920228ec0068b516c062740680b6858d076b2203023cd2b425ba588e1e20276607891230dab518a544033e52a2035615ab3 (by decide +kernel))) (s 88 (s 95 (k 6 7 10 0x19a08316bc560c1e1cd586b152a0039c1f8329b8f16536c54d2e0969594d1532643150600ef2843203895f75f14562351ca5d6c28c82aa5f80c99a5af858983039a6541056743dc88e205e235fbd2b51c10d3 (by decide +kernel)) (s 89 (k 6 7 10 0x2f24a403be258b2a7887007ca27a9d8f22d1652054c896b258040948613258266aa7a04a4029e362cb9c24079e872853b4970079e53432660973cf03a51dbe31a10c1e2809349845aa4c986694b9ca91625a36351ad3 (by decide +kernel)) (s 93 (k 6 7 14 0x4a272225019a568a9a829d6866a0c10a30c807ad8b7500f7ca686eb4700a39276901e70c973544601eb94d0f55aacb57ef1194d22cd4b9d2d800351a5729caeb40df04156d5e7752bda84b90a1ea4d70b5ae5c04b84b5884655a8d4b1ca578d511a25c8182a5e55fd2542351ccd8e170410c69b652ae89686caa00783 (by decide +kernel)) (k 6 9 15 0x1f2192e080044c5304999582c815344bd4a90d55ea0b018a48b0e7089e29121371db0932d68f5030cb24b98082e6bbcd8c1692d13f888869962d71266b2c5ae64c5a8fd3caa02a46b12f069ca5eb5a6235088962ccb219a5080b5284fe5722272a3421ad382df68d3efe52e62aa7f0347a0a52d12a7c0d2e6c58a4bba254bee21305aab19719b069dcc16dd394b35a65588e2b7c870520c0c46893d48244c3905cd6f939a5c226597a820e6c4ef322c729e253c13e75789470434c94aa088988e52c9f04cd1303b55ae8451ba436911098720b22f4bc700d213aa238ac1691d402d2af0b4ca81cc1645ba5c60854456995045c2a069da6286905ad384e670b2e2af9e85e4b8a311de4a86a54a799a14c4634f94d54645b160b48fca15e0941174b8155288704a0061cdab (by decide +kernel))))) (s 94 (s 95 (k 6 7 12 0x3561566eaac05ae3c2dd6e129f1a18d22bd5c5ab0b29baa54d29d244354579cdb6a514e4beab5fd0d3f523d2905a13d5156bc86c28e2b2366b06529b1c49003082e2ac0ab6ad46c950c192c1ab35539ae0dc705873 (by decide +kernel)) (s 87 (k 6 7 11 0x6aa57ce7ac77520a3178352b991583b58b525583d4625861cc068366b0fc97ad168972518e35192b1e5cc568f0bd6c982c768128c958603c2c526360bc3bcdeccd6b3406c304af4c893614322cd2ade2a584a242a4a644392a949525314eaa97158d3399e5851c2b522a25a8c9469b1623 (by decide +kernel)) (k 6 8 12 0xf22379265e16234683b4a9eb463b494cb7a9aca98ed7a2573a1052c599689657a51b9c288952cab1188d90aa85cb9fa51255917e92ad512c462370f0e08d62cb24a01ebc27eaa0cb1c80a38502f58204a32aca9fa6125c32420d3848051ea857d9322a00f5c0cc9de7921454e921403c54e8414b162314b0804599e8f2407dea454fd223f5a045ad66b843253d00520a7a189134265cd5992ca66fd0f5c1724e6cde6452e474ba77c9932bfd5954946b5bd3654a0b2a7793ca538ad5326a347879a0c146aa149ad8b19ba26b399cd35864d6a36970bd19910997394b0d52e29deb464af464f1a2257553c81553462cd5a6187382c064a14442bc16d060aaa32e60b5e6b85251ad7297ac158f1af0588f4b (by decide +kernel)))) (s 106 (s 95 (k 6 6 10 0x29b14c3b0f50a4a65960141cd5486ea5284cc38d59e5281c2a66343bb8db299618176747d912d59d0d46aae0b2c4f32e9971234a800736afd3295638c46a3 (by decide +kernel)) (s 89 (k 6 8 12 0xa5f01cace97e5eafad78b4c76c8e51a08d1261ac81da4cd69fe61343f0c59a5a839c337e7091045c325c1a68cc16e17ad0d3d82cf8ca99a56bce3411e3e704d0cb9a1329a3341265b2fd65335c3dabb2c126452ca6993958f12d5284b19737ce5725b8962d0865fa4b9de4084f63dab11a8cf3caa047cac0cbe8ccb05aed5b1099fab1046825a67f8ca9964cbe8626258e4dcf901ab0e603 (by decide +kernel)) (k 6 8 14 0x7346909b1a25484d8f46aa5782d362d344e70af32cc9aa8c142b5a6e3552bcd4d8144427fcb169f2852832d8bd505ab5bd50df50a390036705e2c465a1311c2442a64f8350854c16fa5eb11a1588e2ba57a2af670e6c4df6a518a66fd3d06bbf705af48cd462c45cf0b555a45e9425b85faf1d8b2a70b4f9a157413384ad30896a5362c927cd10b742d33c9f30b0e60321a34bc9285253719cdf00a041590d51a0d5034d8b11b56390a648d10ba3012a3b2f33991e2106994db14365b0dc4fb101465ce95426569bcdfa0ef85b5e4b2aa5e38180e5557c7aa15ba5544f62d464a3b5098d311993 (by decide +kernel)))) (s 112 (k 6 8 12 0x31c42982087361dada52ba03b5876344f885bcb0345c310720bd2c86e1021cdabe1fa877b54ab4c0d53e3016945ac4f00361e96a91cca80d861ddab3e7a9aae29528bf498b7ce9e294bc52c5eac050a5c5684d1200af8bc16adb2fc0a7a982cd6800d52209696098d7e624d5a8dc62307320099a2513e3f488c29baa4d23c42132ce0921373e0801b0d1325d12a5fa80c1c0d33628f0963d084910774ac4bf50103952bc46a3327ca89f3880a7e925aa36468422fd2234c9f24e2006c3849109e6348f73c8e2cc6d83489647d0d123d86335a806695a7aad791a1046a3b5b4b0d1284f198df1d96180fd22381ab3 (by decide +kernel)) (k 6 7 12 0x44a8021244d92bfea8807a583a712d2e1a24abb2c100f57488b6272a00f98a4c68902cd6a380acdf2ac2ae736688b066b0b6af5429d9d2f0465c3c69e8ca6c5340652f12f129535a8d56a5e0bd96260382fcb (by decide +kernel))))))) (s 139 (s 100 (s 73 (k 6 7 11 0xa585b608b8d029b24e83430096ac5f2627434e72b0bc365a1c29d00685caaf1aa8f2abc0194d026a30daacd289b6324a173b5094357396afe5caf001b0fd4c02d02da699f1425a23467b1fa98504582671a4aa8dab81e289e9782de194d0264b8206a9c380cd4086ad5d82cf04a81b0e0b (by decide +kernel)) (k 6 8 12 0x45a59139b3f510e582903024e192d03a0d10687ca633c102178b8434dab754009110aa06885ad6eb6104173982f2e3281ab8ac76a921ed5ed267b509364a1e5c6a8af4b5db8ae424ce84792500d36bf148422771d2b5e20d9da5a952d505e0c124a2383c69c56e94bd3314e5c2d1044ed36106ace2692d0750229e0113127ea6df0457a5ad33540644466ff93a78920242b22c1137488e104a57410634c126911e2910bbad192166b07957213d06220b8aed222c273f2cce73158aa1e59639b32c97089c3410fb0831a6acdb6c5317a5b1fac17e5fe495811714eb17a17a5a13 (by decide +kernel))) (s 94 (s 73 (k 6 6 11 0x5354f04934c84b42094b919e580d0969915457a44b4c8a8c9953f53cd0e92a3e491301fac11108b19ab5c6695629d09c60d59d361ac2958417c96a0628fcb (by decide +kernel)) (k 6 9 14 0xbcc4d3a34dc2c68d5ca636f06034f4b35d26af8961b042591199b28053d06024d16e301a6acdd4d74b4747e4888ce0d1913949509ff3a5a38448d5a8c6915cab9f8a03062929b144380c3ab55017457e640887a9d1b0a18a74106034cc9929179afc9166ab5cc86982d2212910abfca9ccb11d6682813ed244cf20c222e2644a0b5a64b62f61d44584f1616911d5f2489ba831462a27a1996aced2c332d35f9a0eaf52270074a19abaa0d46d3440d36ac7699351a5a84f15a9cf2c2863b54f37e834a9c4644f53238301a7a5da403ab96c961d5a3c180d3f524f52970b02e620050cc9b176925a079222268b01a6acdd741a58f227ea34f4bb4e82511ba95715de4b8294e11674003b441d138c069c3018757ea5dc41d0050cc9a13 (by decide +kernel))) (s 112 (s 93 (k 6 7 10 0x64f875d5f1f2e081e934cc8e38880cb4abc614c768874a502a5f8c33347e2a57803c1aa98d01d0db26ddb383523a64374a53119e0956a97521a31568e7441ea80d69b4d6ac498edf4b51d3016910012becad01225ada95996706c3 (by decide +kernel)) (k 6 8 15 0x12a4076d0e5538c3c468d5c88709a1f67480699620e30dabc52f203b6862aa7202401a0d52a982fb2c4df21c460685be7162b0439be5868733a6d5dcd0a697c39c87254824df1806185fae948f1438d7e91178b0dfb2d59d33e78ad370bc50316d7925044d024a89ae5f0418a658ed32226c5e2a1342c96eaa968759bea144ad4909ca54305a050950fc1c9694b62ce6c6486141220d1251b8e2b91a44f4a1714e152140682528d8317a588f15c25f01135b054c878c025626858c06ae2803fce931ed901234229c4729d2c51283da94bc5d28a00df29354623a1a4d26f1991da442dee4eba5b1769426087361ab3 (by decide +kernel))) (s 106 (s 93 (k 6 7 13 0x1399c973d4c2c7742fcb14aa5047332e17cb09ab7544c085ae168302e789f3d003b6d8063118a5cccbcc89f0b03405598d3398dc2dab62da6f90085a067957df8474a266b9c9e3aa1e65b4df28add5871cc76b4d2e0d3f1e414d098ed3a00106ad561fbcd100d304b52aa334cf97a92600cc78a4c554a12e058f194d6da4cf46a9e8c55f2c4b3541d8a1ad3 (by decide +kernel)) (k 6 9 15 0x6bc1f2831afe46aea8384f0cd5f3c34185b565936f294da21a99d1cb4615c7c3a51a1d1067913d03ae8227f9d3fe5c847237573cf27c10b5b0f954180dac31399679600435e0a8164c955ab31f0d8b85a0348590259134e8b02cb1cd9b4d32c47f93a1f304a0d09a166be9b1aae13560b49698c96d8e954f2af84c7be569b57c329ac7ad0d84b44b849d089e8ca6d841e2aa57a0e33e7220d14380a464af6a52d8b2c99154660b4272354e979a4d8c7c12d6caa741c2b978acb84a30044d6988f173f81cd13a0cb307b5325c196b4e169562a541684fcb8ad86fa89e4c82c88d5e15411049ba6554096444034d368830e791102804886a52e2b89b152a444034d09e8d663f71542c03ab9eb4c3751240a33593b0a1fa8ed329ccd118b5896ea6c329da8c12dcb319e4554e23226c5ab3 (by decide +kernel))) (k 6 8 13 0x3f20cd249a85c3ec8e6694008ac93d445ba0123c242df3851445a5e8fb254c2258222dabbc951953863859a1291b0d51f982c8b5660e14814a72088b3e659e0c37450db687088d22515c17c9124a51f97492513d2ba4dd2540c6683313a96e2f32a64a5ce16893514d8acc9e5b64e9d0e5557c8880be19cd61b390e2b22a0b918a53874f16a0e4511735f65f2acc8b1337c56cadb48a2a0b19aa42a3a644e92226bb28ab3e4888ae0b19a6dc92a5b849aacc49d0f5325f5205c1e2a24f132a64224930a7e3fc8908f6da0cd09a993d9566a40c4a6cb1e2402d89ca50f94c564b5c11311a8c0683 (by decide +kernel)))))) (s 145 (s 100 (s 67 (k 6 7 13 0xa58581ce44f0491696e5406975a246814f528942c68a5d520413d04e48b4b2e6935d62b425ad474a878ed5669ced229510039be62b7ce96f5f658ba260e224755842fb31348bd2e0b2514a81a7790e5882fcb (by decide +kernel)) (k 6 8 15 0xb21b600307bd20c8b54a0c5720ab2d13d582d0a52e895ad1305f0d0b05a625503917354a0dca051ad78af5c5659d491753d0970af48dfc6b5139445a42cb203e1e6493d485b960b5eb52f543419af5f7b615e625c38087856d5965ca95065954f5ed5856acc956fac97324d0ea6ac9305bd6960850d10a95523dc92858031c215aa50f1a69360e0451ad61b504023ec69420189bd608505744c0c13c04698466236820e94c00d52c785643a531c7ea42c9267c5a1a736af154f8126b508d03a0d8b54a00ac14cf1224c96bc86c46663904a168c40a069aa713c703b5674e0b9cc2d1251c4d2da07f1ce9c17e5873 (by decide +kernel))) (s 106 (s 73 (k 6 8 14 0x1511b0dc0906d985866056304f572e5e01eb3e649b08802af466bab6335026095ae55a38ac16c102d2a05ab5c142a84a0a7aec60ad75a538d20816b3003d6836273969b59e1630b9c857280e46498a71a4cb198cab44bcdb1dad6241a24e903250ab3a08055e5169e2a80acbc14989c31aa504500d6b32633680cd31f84e0cdca6b5f161680d6b5cc304baf91620b567135fba31008d11b878d324d9e8fe09234f32f5b5345ad5cf80b708c49cc2d063342bcad124b70a2fea31bc3a1be72b09ebbcf8c0689725a62e235b9add1b80e18651b9930559c6d46e9ccc6d5b24578e74d769d055a84902b16864dbb9cd4e3573c9d329a9c327c329a534ab8ae87393250d29a646666b4580b2da6991b994d71a55c57e3e50cb710b62452e44fb3e28c9a8fcb (by decide +kernel)) (s 55 (k 6 8 16 0x79b8b8ac7f0dab1ae235c84f0a346ac4689daab766ba2c08d7211b5353c51af6341a88d41b908df2246ae8983c740537cb2531d4f4e4235ad36e8b0490262449b57b9a6790972a628cdd091ab11857158256f25f2254ae97aa15f9f92d625a0d4679396737c52e5f856341ab3acab2b283e5e5b2db9cbd5ab7267990a508252d4dd6d1dc8950795972294c70c9681d1c8b9d59572962566194da15c3c550145ceaf0b12ed68918b2f0cc8e1bb7ebab2ae060b4b863cb084f8dbd514c98d5ba6461729a24dd385d36b50935665370b8af570af254836da1523b1993 (by decide +kernel)) (k 6 8 16 0xeb010224ab44d902b9ed5e334001b3a512debd3a26c913d588cf95989b97b11eb4196613cdcb395bd71372f83de9065951af5c0f8685c2d00a5bed69b7127adc428542852d7c78182d0266a83c5720a9540e41455867a96b11c56ea04757542dcbe5a1179644f178d341de4a947cc805a31de666fd51168c6858a99e8be2ad634f8779e3925065e492a7855911c5615b565985a0a12a168752d625a340c753970b60906acc10aa8fadf0b40b9aa4ab9ca007c66a4cca352ad47993551a118ecb2dab5192e6b9c2538509eea838055c4dc2cbdabeacb21798855bd0bd533c0f3215979a98cc680dabe1993 (by decide +kernel)))) (s 112 (s 73 (k 6 7 12 0x9257bd3522f0f1030492403572a040ac92d7b12c3d633559e30a653546e9713589afd20268944a013e878be331a03566bb70313cc801e206bf14099d382cd52f006b07ab3d55a4be06ad0c0193353201351b6d3a0d14de1ee558d35aba194db55678bc7b90d1f3f1a73 (by decide +kernel)) (k 6 8 13 0x6e5065e6ae481a8d59289f4b23c9289d543a8e008e2b9561a016b7261a0951c08241e92b3dcc8cca2d2620f2bb50934480410364817bc838455a0d4664c36eab13dcb1112890a703142946238ae5586f0d86a0dc9695317856d5baa075e083f9e2b909da9e28884c010d585685f2a51ac1e8372c54e405ae72214bce4484417b96ac2b5665355b88de3c042c9447a5aa4a6a0d72ca74aa4c49ee7c053a500210fa36808026a3326c586d39a276afa5c64af13c578be7004b178109e2354eeb5e82a0b4e20d12e5e298b4b11a164a0a1714c4c5300b6a8d38acdd54b97203a80f014f152f80047ce04027812866b479c89ec42a5e6237501a8cc9a13 (by decide +kernel))) (s 94 (k 6 8 11 0xecf041b740dc2b2dbe4d517b7069d25d62b5c837d0234b6a7ad72ca0cf52acd29ad128348471b5d6cb326a324b5e1dcf38a7cbac48ca47ab20b0ac5492450582815d6b340b474329a635af0e7a5696ad020299e68f1175bd62a937478ba4236da936392c124560ce9221037228c9a8c06337426d56117d60b42bc06dba4d5a33ccd28c32db5a88b82e59d2e9c33d922e0b7ca12d3c039a73d1abcba518976919a9ced315a3ec91417a975b1464d4655b6d5ca1722e368d33e783 (by decide +kernel)) (k 6 8 14 0xb6ad792cda4f169b7eb1278dd66a2fbbe870b519e040288badeb69b0b78ef4c5c2d7bd36925ab3a61cf46d10908ba556705b6df3831f284d20e2b7766845923db8940c6cc9e0016c4f9479ca0503327ab179906691213d58bc96c5e45b162351c2d3e791aab36530db5476594df20eeac6e7aab45abbd469d59e515ae62b56083996d2e416967c95ecc5057e5d24298f422b349ad5916f90e52a140d2614444fec98eebeca73e1da4368ed22e0fd1b51a28894625a5f2b7503d58bdb964d44419f2f2729ba445c16d9f22739ada6d93291707b65460319a4b1592b73a1d2f0d0783 (by decide +kernel)))))) (s 157 (s 67 (s 124 (k 6 8 14 0x3b40188bf4a9394892241696458672b97209b2008b8540d899a6d305b298cf9ccd252e69c2522d59f2448f2a3521c82d2b72f2cd4f8444499f942e4132db6932cb8c58cd4e76904c99569360b354a720679604c76a1fa73e2a58986401865a142e664fd4c19e5c5678a539193cb21d269235b289eec02f0179da60f504b04258121274b281a572a0c019a830e6a84ad39430c9141e890a69c9ad07f995a083567906d35819aa2dd09f038ae33e5e94178a446c89256c4c9526c1645b6404e5884495857f90a31aa4f897e930e4b (by decide +kernel)) (s 130 (k 6 7 12 0x14922320a745d05679a1bd24df256037d5326a34dbf9d2e0b3cf2a84ae54416d318654bf978e819375349f34216c432056693ee6434ab322643254bf4952c422822269360f2015c966979b15870884507eab283359b7505857a983c850ed29796d220662b57bea6c949c2d22c46a36dad90e457e44433447928d36c5e4359b4505f8f93e043d683 (by decide +kernel)) (k 6 8 17 0xcc11d0888bc8d6034f53ab044585619f2d58bc46a3d4e93d6eb744a812b25e2d84abab97a4c78c8d38cbd73960c4a182b918e150b2ba7208898d725f282d319d1d54f41b698fc7d61433539ba9d0c05270ab0489e4b8fe55165a932531e31558c471c91738cd082c94c78f2e16bd7ebea34cf2c0898cd405c3a4950f1440ed56664f1828ed5219372319ae8a38cd31ea6cbc7e5c2d7ac6b6dac42ae33507811c94cdf3856563344f614e1433666ab3f1fd6091a1d333dd54e14343a1564a343a72a8b2d829319a33547e0b986d04a0d88eba3172b753a715c16eba112c4deb2539b17f8fcb0a643 (by decide +kernel)))) (s 112 (k 6 8 16 0x72d822320ad3ee6442f960f09b2e5019d086db4c8c319a44a30da47ab152544064c36ab189b17eb979f75cfd1939242ccb85b6256d3430064c08a76da0404c9b0ed215e206b4c36a1f6032018992d9f2ac00664c368109603032645957ca47c48011478b6791d86562920a066a530c06a93570978051ca8d028cd8645caa9e55c98725dcd24a37b014e32c33a6d594d6258f0d91af1ca038194d5cb1321c20146f5aa514ebb57a4cb44a4b4546303aed7e9013c4c3e2cb00acd46d1d42f7b200870c805662b6c6c4e0b25f2e4a95f885b05618354961b517c306ace9a73 (by decide +kernel)) (s 124 (k 6 8 16 0x4ad6dac40da85fd67422bcd9e6001d0883200c1d08a89da716cb0a7d69c0a2adb6b10c844149c35b491361ac4d698661680ce9b922cabca6793e21e6422b486d42cc865cadc23a11156a4f14690a8c33c18657eaa0077353874c1354ad829e4b15a41386314b05045b56cba138192199cf297d274273a198d12d1346a40d5c73495a8fcb4da745cf91d0cb82e9b64a2b61b94045a5fc923d80536cf9fb93a749d105e28066b25b049bc941916358337a1f17cbfd511134809a6d56ed4048043b2e0b (by decide +kernel)) (s 130 (k 6 8 13 0x2d3ead5b2e80acc6cd307ae87af1d281944d35af2276946e15c174939ad5a351b64c309cc130f581ed3b4b1283d28dcc16a931b062e560f6035c967995d08596d3267c19b950311ac359978291149f2a84aef3e731a36acd3e70531d0227ac16acc872ae9466e99ac190794d59a97a32ea0b39b740cc2b45b340ca1c355e042d83e04d6f5b6d29a4555e02560c518299ed5e4f415d36b528cd2f4d443051a82fc683 (by decide +kernel)) (k 6 8 15 0x2e613f588d5165c658ed79d344bd4111689a4a8fcb6c817e04a95f14e587f91a3d4ed462130fd687ea398198c6b92da6d921e0b680ad518cd2556663f065b4d305592e530dc3f28c70b4b6028e4b6ae97c416db51bd1db2949dd461952270c76a9565e3f2c56e535e53589bd60b7c41053d42dc2a2f0329e8f3f595339af4fc4205af483e551d960b54053d412254306ae4bc583d0f3a689510934e538db283f1f9614e95eb2f05af4337c76586d43ce9d2bd0260b11a346ae4b6dad4e464319ae8a3ea5b965e331e58d643 (by decide +kernel)))))) (s 130 (k 6 8 11 0x7982505360b8e4ac173820664c5339323530cf9aa546260b567d594d5394d82e5409f2ecf03e5418e064985522542e0e06c392ff2335eb0af4ba3b4da56b95bf5bd1d20b19b8982d26b25ab226c31560d7e8f53260c5181385024e6075951af59f334f50b395c843cb397f2e5e958169c0cc99255692759e57596197a930da958ad39ab4f2b0b070b94b4c2d1b57cba096993acd57463570be0cb62412b32188d0dadb40bf1a261681e8c7ac96e53d1178c2988d62e2b47326d43372959e3218cdb4b5256f9aaec5cc805daab3c6ab419a8cb32b7eb95ad4ed32dcc9aa2b9c8312ffbce9c1683 (by decide +kernel)) (s 124 (k 6 7 13 0x2b279e1b019b0505e16e6337ab60594e41216e64361327d5ee4830f2b5e64920c314a681320a36ca57564362bd4f243a6705c30f5664ecb9cc2a20210d395a04189d2ee546d5ca8d0120b39aa18725f2506f0d87ab5f35ca6992cbf57e2d64331faa84e19e934087c321564ac138d5ee792d5a2a520e0b22c669a53994eb267a939cd64c9957b9808b412907059d3 (by decide +kernel)) (k 6 9 15 0x972f5ee43629c864e165fe429e88b11b17990e9ce5ce3c33c1e953982d4ae141860b4e8c20b454afcf0c13c5ced6185392c16f8c5a19a6428e94a992f8b2d12347a358a35ea304d0e4b85b0273a3bcb16527069a1ab2dab4d40b4cb5660934b54d3478585aec8c998cf22bc740093e7a10b61a84b461a659a4ab32674c950804dc9535ee4a337c765a2543d0d1849609d08443cc874c29d2bd780272d0caff23372ff1bd597f929ac71a6f409a1c9609d0234fbe842c96e52706940c99d304e9e01e5ab34ab3f5b064cc63590ce6fac1253d4b9156fd654e56a578a85ad4e4e56e52b73e78ecb2492f164a95d0602358501ae4b39aa206e58780a7eb020938359164ac2153a1656bdd5214210a8ecb54a8604599324811045e1b507042e11a8429b032674fab (by decide +kernel)))))))))))))))

end AP216Cell104H2

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H4_R9.H2 :=
  AP216Cell104H2.closed_to_case AP216Cell104H2.closed_root
