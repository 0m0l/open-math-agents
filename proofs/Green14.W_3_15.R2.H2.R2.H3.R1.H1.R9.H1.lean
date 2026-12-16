import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H1_R9
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a2fa1ceb04884600ef7048eb69a9703c663a784/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H3.R9.H4.lean (via LTS Wiki)
/-!
# Green 14, W(3,15), branch R2.H2.R2.H3.R1.H1.R9.H1

Assume a coloring extending the eleven prescribed cells has neither a red triple
nor a blue 15-term arithmetic progression. Two reds in a triple force the third
cell blue. Fourteen blues in a 15-term progression force the remaining cell red.
A cell forced to both colors rules out the entire branch.

The certificate adapts the cited bitset argument to this branch. Each lane uses
434 bits, leaving space for shifts of up to 216 cells between lanes. The split
tree has 80,409 explicit leaves before the last nine levels of automatic search.
The checker prefers cells in progressions with exactly two uncolored positions
and otherwise blue entries, then three uncolored positions. It breaks ties by
favoring bands near the middle of the interval. Any choice preserves coverage
because the search always checks both colors. The kernel checks the packed
subtrees independently, and `splitAt` combines them.
-/

namespace OMA.W315R2H2R2H3R1H1R9H1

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

private lemma pow_dbl (n : Nat) : 2 ^ (434 * 2 ^ (n + 1)) = 2 ^ (434 * 2 ^ n) * 2 ^ (434 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]

private lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; simp

private lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; simp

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
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 434 n))

private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 434 n = 434 * 2 ^ n := by
  change 434 <<< n = 434 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 434) : tiles n m < 2 ^ (434 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (434 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 434 * (2 ^ n * 2) = 434 * 2 ^ n + 434 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 434) (hj : j < 2 ^ n) (hx : x < 434) :
    Bit (tiles n m) (434 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 434 * j + x < 434 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 434 * 2 ^ n ≤ 434 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (434 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 434 * j + x - 434 * 2 ^ n = 434 * (j - 2 ^ n) + x by omega]
      exact ih hh

private lemma bit_xor {a b i} : Bit (Nat.xor a b) i ↔ (Bit a i ↔ ¬ Bit b i) := by
  change Bit (a ^^^ b) i ↔ _
  rcases ha : a.testBit i <;> rcases hb : b.testBit i <;> simp [Bit, ha, hb]

def AtBit (j m x : Nat) : Prop := Bit m (434 * j + x)

def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 434 → ¬ AtBit j m x

lemma low_lt_434 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 434 := by
  change (1 <<< N) - 1 < 2 ^ 434
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 434 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega

lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_434 hN) hj hhi).mp h)
  omega

lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2

lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1

lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)

def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M

lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN

lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN

lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 216)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (434 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 216)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 434 * j + x - k = 434 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 434 * (j' + 1) + x - k = 434 * j' + (434 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (434 + x - k) (by omega) (by omega) (by omega) hb)

lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 216)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (434 * j + (x + k)) := by
    simpa [AtBit, Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 216)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 434 * j + x - k = 434 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 434 * (j' + 1) + x - k = 434 * j' + (434 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (434 + x - k) (by omega) (by omega) (by omega) hb)

def force3Fast (d r : Nat) : Nat :=
  let r1 := Nat.shiftRight r d
  let r2 := Nat.shiftRight r (Nat.mul 2 d)
  Nat.lor (Nat.lor (Nat.land r1 r2) (Nat.shiftLeft (Nat.land r r2) d))
    (Nat.shiftLeft (Nat.land r r1) (Nat.mul 2 d))

lemma force3Fast_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 108)
    (hm : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3Fast d r) := by
  intro x hx hh
  change Bit (Nat.lor (Nat.lor (Nat.land (Nat.shiftRight r d) (Nat.shiftRight r (2 * d)))
    (Nat.shiftLeft (Nat.land r (Nat.shiftRight r (2 * d))) d))
    (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) (2 * d))) (434 * j + x) at hh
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
    · obtain ⟨h1, h2⟩ := bit_and.mp h
      obtain ⟨hx1, br1⟩ := rawR_at hN hj hx (by omega) hm h1
      obtain ⟨hx2, br2⟩ := rawR_at hN hj hx (by omega) hm h2
      have c1 := fr _ hx1 br1
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true => exact False.elim (no3 x hx2 hc c1 c2)
    · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx (by omega) (masked_and_left hm) h
      obtain ⟨b0, b2⟩ := bit_and.mp h'
      obtain ⟨hx2, br2⟩ := rawR_at hN hj (by omega) (by omega) hm b2
      have c0 := fr _ (by omega) b0
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true =>
        have hc' : c (x - d + d) = true := by rwa [show x - d + d = x by omega]
        exact False.elim (no3 (x - d) hx2 c0 hc' c2)
  · obtain ⟨hdx2, h2⟩ := rawL_at hN hj hx (by omega) (masked_and_left hm) h
    obtain ⟨b0, b1⟩ := bit_and.mp h2
    obtain ⟨hx1, br1⟩ := rawR_at hN hj (by omega) (by omega) hm b1
    have c0 := fr _ (by omega) b0
    have c1 := fr _ hx1 br1
    cases hc : c x with
    | false => rfl
    | true =>
      have hc' : c (x - 2 * d + 2 * d) = true := by rwa [show x - 2 * d + 2 * d = x by omega]
      exact False.elim (no3 (x - 2 * d) (by omega) c0 c1 hc')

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

lemma run_join {N : Nat} (hN : N ≤ 218) {c j g d p q m1 m2}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 216) (hm2 : Masked N g m2)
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

lemma st15_need {N : Nat} (hN : N ≤ 218) {c j g d} (hj : j < 2 ^ g) (hn : ¬ Goal N c)
    (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (14 * d) (tiles g (low N))) := by
  intro a ha h
  obtain ⟨hbound, _⟩ := shR1_at hN hj ha (by omega) (masked_M N g hN) h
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

lemma need_left1 {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (_hq : 0 < q) (hpd : p * d ≤ 216) (hmr : Masked N g r)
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

lemma need_right1 {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 216) (hmst : Masked N g st)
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

lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 216) (hmst : Masked N g st) (hmb : Masked N g b)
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

lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 216) (hmst : Masked N g st) (hmb : Masked N g b)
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
  let d14 := Nat.mul 14 d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b d2)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b7 := Nat.land b4 (Nat.shiftRight b3 d4)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let st15 := shR1 M d14 M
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

lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b (2 * d))
  let b4 := Nat.land b2 (Nat.shiftRight b2 (2 * d))
  let b7 := Nat.land b4 (Nat.shiftRight b3 (4 * d))
  let b8 := Nat.land b4 (Nat.shiftRight b4 (4 * d))
  let st15 := shR1 M (14 * d) M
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
  let b1 := gatherAcc (fun d => force3Fast d s.1) 108 s.2
  let b := Nat.land b1 M
  let r1 := gatherAcc (fun d => force15 M d b) 15 s.1
  (Nat.land r1 M, b)

lemma step_sound {N : Nat} (hN : N ≤ 218) {c j g s}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hs : ValidM N c g j s) :
    ValidM N c g j (step (tiles g (low N)) s) := by
  unfold step
  dsimp only
  have fb1 : Fact N c false j (gatherAcc (fun d => force3Fast d s.1) 108 s.2) :=
    gatherAcc_ok hs.1.2 (fun d hd hb => force3Fast_sound hN hj hn hd hb hs.2.1 hs.1.1)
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

lemma advance_sound {N : Nat} (hN : N ≤ 218) {c j g}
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


private def make15 (which u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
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
  let h3 := Nat.land t1 (Nat.shiftRight u d2)
  let h4 := Nat.lor (Nat.land u1 (Nat.shiftRight t1 d2)) (Nat.land t1 (Nat.shiftRight u1 d2))
  let h7 := Nat.lor (Nat.lor (Nat.land h4 (Nat.shiftRight b3 d4)) (Nat.land b4 (Nat.shiftRight h3 d4)))
    (Nat.lor (Nat.land t2 (Nat.shiftRight u3 d4)) (Nat.land u2 (Nat.shiftRight t3 d4)))
  let h8 := Nat.lor (Nat.lor (Nat.land h4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight h4 d4)))
    (Nat.lor (Nat.land t2 (Nat.shiftRight u2 d4)) (Nat.land u2 (Nat.shiftRight t2 d4)))
  let r3 := Nat.lor (Nat.lor (Nat.land h8 (Nat.shiftRight b7 d8)) (Nat.land b8 (Nat.shiftRight h7 d8)))
    (Nat.lor (Nat.land t4 (Nat.shiftRight u7 d8)) (Nat.land u4 (Nat.shiftRight t7 d8)))
  let st := if which = 2 then r2 else r3
  let m1 := Nat.lor st (Nat.shiftLeft st d)
  let m2 := Nat.lor m1 (Nat.shiftLeft m1 d2)
  let m4 := Nat.lor m2 (Nat.shiftLeft m2 d4)
  let m7 := Nat.lor (Nat.lor m2 (Nat.shiftLeft m1 d4)) (Nat.shiftLeft st d6)
  let m8 := Nat.lor m4 (Nat.shiftLeft m4 d4)
  Nat.land u (Nat.lor m8 (Nat.shiftLeft m7 d8))


private def narrow (g w p : Nat) : Nat :=
  let center := tiles g (Nat.shiftLeft (low (Nat.mul 2 w)) (Nat.sub 108 w))
  let inner := Nat.land p center
  let has := Nat.land (diffuse 8 inner) (tiles g 1)
  let full := Nat.sub (Nat.shiftLeft has 218) has
  Nat.lor inner (Nat.xor p (Nat.land p full))

private def pool23 (g M u b : Nat) : Nat :=
  let p2 := gatherAcc (make15 2 u b) 15 0
  let p3 := gatherAcc (make15 3 u b) 15 0
  let has := Nat.land (diffuse 8 p2) (tiles g 1)
  let full := Nat.sub (Nat.shiftLeft has 218) has
  let p := Nat.lor p2 (Nat.land p3 (Nat.xor M full))
  let q := narrow g 80 (narrow g 96 p)
  let t := narrow g 48 (narrow g 64 q)
  let f := narrow g 32 t
  Nat.land u (narrow g 16 f)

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

private lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (434 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (434 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (434 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (434 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (434 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (434 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)

private def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))

private lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1

private lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (434 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (434 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (434 * 2 ^ n)) * 2 ^ (434 * 2 ^ n) := by
  set S := 434 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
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

private lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 434) (hx : x < 2 ^ (434 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 218) := by
      have : 1 ≤ Nat.shiftLeft 1 218 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 434 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (434 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 434 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (434 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 434 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 434 * j := Nat.mul_le_mul_left 434 (by omega)
      have hle : S ≤ 434 * j + y := by omega
      have hle2 : S ≤ 434 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 434 * j + y - S = 434 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 434 * j + z - S = 434 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'

private lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (434 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 434 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 218, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega

private lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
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

private lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 218 →
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (434 * j + x) ↔ Bit h (434 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 218) 1 = low 218 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 434 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (434 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (434 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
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
        simpa [S, show i + 434 * 2 ^ n - 434 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 218 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 218 ≤ tiles n 1 * 2 ^ 218 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 218) h =
        Nat.sub (Nat.shiftLeft h1 218) h1 + Nat.sub (Nat.shiftLeft h2 218) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 218 = Nat.shiftLeft h1 218 + Nat.shiftLeft h2 218 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
            ← shl_eq h1 218, ← shl_eq h2 218]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 218) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 434 * j + x < S := by omega
      have h0ltS : 434 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (434 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (434 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (434 * j) ↔ Bit h1 (434 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 434 * j := Nat.mul_le_mul_left 434 (by omega)
      have hleS : S ≤ 434 * j + x := by omega
      have h0leS : S ≤ 434 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (434 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (434 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (434 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 434 * j + x - S = 434 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (434 * j) ↔ Bit h2 (434 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (434 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 434 * j - S = 434 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx

private def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := pool23 g M u s.2
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))

private lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := pool23 g M u s.2
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (bit_and.mp hk |>.1)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)

private lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (434 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := pool23 g M u s.2
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (434 * 2 ^ g) := tiles_bound g (low_lt_434 hN)
  have hu_lt : u < 2 ^ (434 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => (bit_and.mp h).1)
  have hp_lt : pool2 < 2 ^ (434 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (434 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (434 * j)
  · have hf_y : Bit full2 (434 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (434 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_434 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_434 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (434 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (434 * j + y) = true from hmy, show full2.testBit (434 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (434 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (434 * j + z) = true from hmz, show full2.testBit (434 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (434 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (434 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 434)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz


private lemma pickMask_spec {g j : Nat} (hj : j < 2 ^ g) (s : State) :
    let pm := pickMask g (tiles g (low 216)) s
    Masked 216 g pm ∧
    ((∃ p < 216, ∀ x < 434, AtBit j pm x ↔ x = p) ∨ (∀ x < 434, ¬ AtBit j pm x)) := by
  obtain ⟨hm, _, huniq⟩ := pickMask_props (N := 216) (g := g) (by decide) s
  refine ⟨hm, ?_⟩
  by_cases hex : ∃ p < 216, AtBit j (pickMask g (tiles g (low 216)) s) p
  · left
    obtain ⟨p, hp, hbp⟩ := hex
    refine ⟨p, hp, fun x hx => ⟨fun hbx => ?_, fun h => h ▸ hbp⟩⟩
    have hx218 : x < 216 := by
      by_contra hge
      exact hm j x hj (by omega) hx hbx
    exact huniq j x p hj hx218 hp hbx hbp
  · right
    intro x hx hbx
    have hx218 : x < 216 := by
      by_contra hge
      exact hm j x hj (by omega) hx hbx
    exact hex ⟨x, hx218, hbx⟩

private lemma one_lt_434 : (1 : Nat) < 2 ^ 434 := Nat.one_lt_two_pow (by decide)

def closed (g size M : Nat) (s : State) : Bool :=
  let clashes := Nat.land (Nat.land s.1 s.2) M
  let roots := Nat.land (tiles g 1) (low (Nat.mul 434 size))
  Nat.beq (Nat.land (diffuse 8 clashes) roots) roots

lemma closed_false {N : Nat} (hN : N ≤ 218) {c j g n s}
    (hj : j < 2 ^ g) (hj' : j < n) (hs : Valid N c j s) :
    closed g n (tiles g (low N)) s ≠ true := by
  intro h
  have hh := Nat.eq_of_beq_eq_true h
  have hroot : Bit (Nat.land (tiles g 1) (low (Nat.mul 434 n))) (434 * j) := by
    apply bit_and.mpr
    refine ⟨?_, bit_low.mpr (by change 434 * j < 434 * n; omega)⟩
    exact (tile_bit g (m := 1) (x := 0) one_lt_434 hj (by decide)).mpr (by rfl)
  rw [← hh] at hroot
  obtain ⟨x, hx, hc⟩ := (diffuse_bit 8 _ _).mp (bit_and.mp hroot).1
  obtain ⟨colors, mask⟩ := bit_and.mp hc
  have hx' := bit_low.mp ((tile_bit g (low_lt_434 hN) hj (show x < 434 by omega)).mp mask)
  obtain ⟨hr, hb⟩ := bit_and.mp colors
  exact Bool.noConfusion ((hs.1 x hx' hr).symm.trans (hs.2 x hx' hb))


lemma join_left434 {N c b j n a d} (hN : N ≤ 218) (hj : j < n) (h : Fact N c b j a) :
    Fact N c b j (joinBits (Nat.mul 434 n) a d) :=
  fun x hx hb => h x hx ((join_lo (by change 434 * j + x < 434 * n; omega : 434 * j + x < Nat.mul 434 n)).mp hb)

lemma join_right434 {N c b j n a d} (h : Fact N c b j d) :
    Fact N c b (n + j) (joinBits (Nat.mul 434 n) a d) := by
  intro x hx hb
  have he := (join_hi (by change 434 * n ≤ 434 * (n + j) + x; omega : Nat.mul 434 n ≤ 434 * (n + j) + x)).mp hb
  change Bit d (434 * (n + j) + x - 434 * n) at he
  exact h x hx (by simpa [AtBit, show 434 * (n + j) + x - 434 * n = 434 * j + x by omega] using he)

lemma masked_join_sz {N g sz a b : Nat} (hsz : sz ≤ 2 ^ g) (ha : Masked N g a) (hb : Masked N g b) :
    Masked N (g + 1) (joinBits (Nat.mul 434 sz) a (Nat.land b (low (Nat.mul 434 sz)))) := by
  intro j x _hj hlo hhi h
  by_cases hj0 : j < sz
  · exact ha j x (lt_of_lt_of_le hj0 hsz) hlo hhi ((join_lo (by change 434 * j + x < 434 * sz; omega)).mp h)
  · have he := (join_hi (by change 434 * sz ≤ 434 * j + x; omega)).mp h
    change Bit (Nat.land b (low (Nat.mul 434 sz))) (434 * j + x - 434 * sz) at he
    obtain ⟨hb1, hlow⟩ := bit_and.mp he
    have hlt_cut : 434 * j + x - 434 * sz < 434 * sz := by
      have := bit_low.mp hlow
      simpa using this
    have hj1 : j - sz < sz := by omega
    rw [show 434 * j + x - 434 * sz = 434 * (j - sz) + x by omega] at hb1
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
      let cut := Nat.shiftLeft 434 g
      let l := compact g half (Nat.land s.1 (low cut), Nat.land s.2 (low cut))
      let r := compact g (Nat.sub n half) (Nat.shiftRight s.1 cut, Nat.shiftRight s.2 cut)
      let off := Nat.mul 434 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, 0⟩

lemma compact_cover {c : Nat → Bool} :
    ∀ g sz j s, j < sz → sz ≤ 2 ^ g → Valid 216 c j s →
      ∃ j' < (compact g sz s).size,
        Valid 216 c j' ((compact g sz s).red, (compact g sz s).blue) := by
  have hN : 216 ≤ 218 := by decide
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
        have hx218 : x < 216 := bit_low.mp (bit_and.mp hrx).2
        have hrx0 : AtBit 0 rj x := by unfold AtBit; rwa [Nat.mul_zero, Nat.zero_add]
        have hbx0 : AtBit 0 bj x := by unfold AtBit; rwa [Nat.mul_zero, Nat.zero_add]
        exact Bool.noConfusion ((hvr x hx218 hrx0).symm.trans (hvb x hx218 hbx0))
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
            (Nat.land s.1 (low (Nat.shiftLeft 434 g)), Nat.land s.2 (low (Nat.shiftLeft 434 g)))
            (by rwa [diffuse_shift_eq]) (by rw [diffuse_shift_eq])
            ⟨fact_and_left hs.1, fact_and_left hs.2⟩
          exact ⟨j', lt_of_lt_of_le hj' (Nat.le_add_right ..),
            join_left434 hN hj' hv'.1, join_left434 hN hj' hv'.2⟩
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
          have hv2 : Valid 216 c j2 (Nat.shiftRight s.1 (Nat.shiftLeft 434 g), Nat.shiftRight s.2 (Nat.shiftLeft 434 g)) := by
            constructor
            · intro x hx hb
              have hb' : Bit s.1 (434 * j2 + x + Nat.shiftLeft 434 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 434 * j2 + x + 434 * 2 ^ g = 434 * j + x by omega] at hb'
              exact hs.1 x hx hb'
            · intro x hx hb
              have hb' : Bit s.2 (434 * j2 + x + Nat.shiftLeft 434 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 434 * j2 + x + 434 * 2 ^ g = 434 * j + x by omega] at hb'
              exact hs.2 x hx hb'
          obtain ⟨j', hj', hv'⟩ := ih (Nat.sub (sz' + 1) (Nat.shiftLeft 1 g)) j2 _ hj2 hsub_le hv2
          exact ⟨_ + j', Nat.add_lt_add_left hj' _,
            join_right434 hv'.1, join_right434 hv'.2⟩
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
        let cut := Nat.mul 434 f.size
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
    have hN : 216 ≤ 218 := by decide
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    exact closed_false hN hjg hjsz (advance_sound hN hjg hn rStep s hs).1
  | succ d ih =>
    intro g sz rStep j s hjsz hsz hs h
    have hN : 216 ≤ 218 := by decide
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
        let cut := Nat.mul 434 f.size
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
              ⟨join_left434 hN hjf (fact_or hsf.1.1 hfpm), join_left434 hN hjf hsf.1.2⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
          | false =>
            have hfpm : Fact 216 c false jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            let j2 := f.size + jf
            have hvR : Valid 216 c j2 (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                        joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_right434 (fact_and_left hsf.1.1), join_right434 (fact_and_left (fact_or hsf.1.2 hfpm))⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 j2 _ (by change f.size + jf < 2 * f.size; omega) hsz' ⟨hvR, hmL, hmR⟩ h
        · have hfpm : Fact 216 c true jf pm := fun x hx hbx => False.elim (hemp x (by omega) hbx)
          have hvL : Valid 216 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                     joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
            ⟨join_left434 hN hjf (fact_or hsf.1.1 hfpm), join_left434 hN hjf hsf.1.2⟩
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
      ⟨Nat.add 1 r.size, joinBits 434 (Nat.lor s.1 bit) r.red, joinBits 434 s.2 r.blue, r.tailCode⟩
    | false =>
      match Nat.beq (Nat.land (Nat.shiftRight code 1) 1) 0 with
      | true =>
        let ps := decChPt palCh (Nat.shiftRight code 2)
        let bit := Nat.shiftLeft 1 ps.1
        ⟨2, joinBits 434 (Nat.lor s.1 bit) s.1, joinBits 434 s.2 (Nat.lor s.2 bit),
         Nat.shiftRight code (Nat.add 2 ps.2)⟩
      | false =>
        let ps := decNcPt palNc (Nat.shiftRight code 3)
        let bit := Nat.shiftLeft 1 ps.1
        let nextCode := Nat.shiftRight code (Nat.add 3 ps.2)
        match Nat.beq (Nat.land (Nat.shiftRight code 2) 1) 0 with
        | true =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let r := collect4 palCh palNc h l.tailCode (s.1, Nat.lor s.2 bit)
          let off := Nat.mul 434 l.size
          ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, r.tailCode⟩
        | false =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let off := Nat.mul 434 l.size
          ⟨Nat.add l.size 1, joinBits off l.red s.1, joinBits off l.blue (Nat.lor s.2 bit), l.tailCode⟩

lemma set_color {N c b p m} (h : Fact N c b 0 m) (hp : c p = b) :
    Fact N c b 0 (Nat.lor m (Nat.shiftLeft 1 p)) := by
  intro x hx he
  rcases bit_or.mp he with h1 | h2
  · exact h x hx h1
  · have e : p = x := by
      change (1 <<< p).testBit (434 * 0 + x) = true at h2
      simpa [Nat.shiftLeft_eq, Nat.testBit_two_pow] using h2
    exact e ▸ hp

lemma collect4_cover {palCh palNc c} (h code : Nat) (s : State) (hs : Valid 216 c 0 s) :
    let z := collect4 palCh palNc h code s
    ∃ j < z.size, Valid 216 c j (z.red, z.blue) := by
  have hN : 216 ≤ 218 := by decide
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
            exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left434 hN hj hv.1, join_left434 hN hj hv.2⟩
          | false =>
            exact ⟨l.size + 0, Nat.add_lt_add_left (Nat.zero_lt_succ _) l.size,
              join_right434 hs.1, join_right434 (set_color hs.2 hp)⟩
        · -- BOTH_INT
          dsimp only
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2)
          cases hp : c ps.1 with
          | true =>
            obtain ⟨j, hj, hv⟩ := ih nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2) ⟨set_color hs.1 hp, hs.2⟩
            exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left434 hN hj hv.1, join_left434 hN hj hv.2⟩
          | false =>
            obtain ⟨j, hj, hv⟩ := ih l.tailCode (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
            exact ⟨l.size + j, Nat.add_lt_add_left hj l.size, join_right434 hv.1, join_right434 hv.2⟩
      · -- CHERRY
        dsimp only
        let ps := decChPt palCh (Nat.shiftRight code 2)
        cases hp : c ps.1 with
        | true =>
          have h0 : 0 < 1 := Nat.zero_lt_succ 0
          exact ⟨0, by decide,
            join_left434 (n := 1) hN h0 (set_color hs.1 hp),
            join_left434 (n := 1) hN h0 hs.2⟩
        | false =>
          exact ⟨1 + 0, by decide,
            join_right434 (n := 1) hs.1,
            join_right434 (n := 1) (set_color hs.2 hp)⟩
    · -- LEFT_LEAF
      dsimp only
      let ps := decNcPt palNc (Nat.shiftRight code 1)
      cases hp : c ps.1 with
      | true =>
        have h0 : 0 < 1 := Nat.zero_lt_succ 0
        exact ⟨0, by change 0 < 1 + _; omega,
          join_left434 (n := 1) hN h0 (set_color hs.1 hp),
          join_left434 (n := 1) hN h0 hs.2⟩
      | false =>
        obtain ⟨j, hj, hv⟩ := ih (Nat.shiftRight code (Nat.add 1 ps.2)) (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
        exact ⟨1 + j, Nat.add_lt_add_left hj 1,
          join_right434 (n := 1) hv.1,
          join_right434 (n := 1) hv.2⟩

def Impossible (s : State) : Prop :=
  ∀ c, ¬ Goal 216 c → Valid 216 c 0 s → False

def reject0 (d r1 r2 : Nat) (s : State) : Bool :=
  let M := tiles 0 (low 216)
  probeClose r2 d 0 1 r1 (Nat.land s.1 M, Nat.land s.2 M)

lemma of_leaf0 {d r1 r2 : Nat} {s : State} (h : reject0 d r1 r2 s = true) : Impossible s := by
  intro c hn hs
  have hN : 216 ≤ 218 := by decide
  have hvm : ValidM 216 c 0 0 (Nat.land s.1 (tiles 0 (low 216)), Nat.land s.2 (tiles 0 (low 216))) :=
    ⟨⟨fact_and_left hs.1, fact_and_left hs.2⟩, masked_and_M hN, masked_and_M hN⟩
  exact probeClose_false hn r2 d 0 1 r1 0 _ (by decide) (by decide) hvm h

def reject4 (palCh palNc d g r1 r2 height code : Nat) (s : State) : Bool :=
  let z := collect4 palCh palNc height code s
  let M := tiles g (low 216)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => probeClose r2 d g z.size r1 (Nat.land z.red M, Nat.land z.blue M)

lemma of_check4 {palCh palNc d g r1 r2 height code : Nat} {s : State}
    (h : reject4 palCh palNc d g r1 r2 height code s = true) : Impossible s := by
  intro c hn hs
  have hN : 216 ≤ 218 := by decide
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




end OMA.W315R2H2R2H3R1H1R9H1


namespace OMA.W315R2H2R2H3R1H1R9H1

def pc : Nat := 0x243329a12fa39fae312c35aa28a8a69d2a39a29b2e34849337369c9530993b69973d435d9ea4a03f323a8f67418e9a638a3c965775644862744d3898477f914e3e4f61878994904b5f7370658d427b4083455c5b596a7d814c88518b466d77806e5253587a49445e8c5086567c4a767985925582
def pn : Nat := 0x9d359f31a72caa24aea62e289ba83797439539a234843ba42a41933d69999e3f9c328fa0918e30679a365d3a964d7f75878a63898d983e47384f734583573c61948b904b816265485f7d647b74516d5b464e495977424088537085795c92524c448c6a587a4a80866e5550567c5e7682

private theorem k (g h a : Nat) {s : State}
    (ok : reject4 pc pn 9 g 7 5 h a s = true := by decide +kernel) : Impossible s :=
  of_check4 ok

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


def initR : Nat := 0x800000000000000000000000000
def initB : Nat := 0x1069141041000000000000000000000
private lemma finish (h : Impossible (initR, initB)) : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H1_R9.H1 := by
  intro c h102 h113 h104 h111 h107 h120 h108 h96 h114 h90 h84 noRed noBlue
  apply h c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hbit
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 107 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbit) with rfl
    exact h107
  · intro x hx hbit
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 120 ∨ i.val = 108 ∨ i.val = 96 ∨ i.val = 114 ∨ i.val = 90 ∨ i.val = 84 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbit) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h113
    · exact h104
    · exact h111
    · exact h120
    · exact h108
    · exact h96
    · exact h114
    · exact h90
    · exact h84
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p0 : Impossible (0x40000818000040000000000000000000, 0x1069141041000000000000000000000) :=
  (splitAt 112 (k 6 11 0xc1a9c4daecda94940a4a888b3243bc0b6b0a72944cb17bbd326ce9f3c0d13359ed5190c92f36385ccc849daf33209303321162a558d6093be5274a33daa4097a7290e635813)
    (splitAt 128 (k 7 12 0x1ea1c0a22a5548928f1423b3050e09e14436678a10d6fb10845cb34c993089911f9724c9e515c0d2af19242f8cd6af0482b22d4bdc8a957140465f10c0c8be2c9249ea5e166598911674d26f91518d92ba22f6b)
    (splitAt 80 (k 6 11 0x1476af31225f64065b78b6949fae8feb81a04423b3a542f2a459574b340226d6a0252efb24fbf503e87e7f91263658114ba2f1a5a2e1f263b5213466b84833ad73948d6459d3)
    (splitAt 64 (k 5 8 0xcd9bc99e0e9124dcf6f8c29ca90e3696d2afadac6baa43a60b6416ff6d5a6a7db6b9a9683)
    (splitAt 160 (k 6 10 0x3cf9e7bca579ea80e9d736a057a8ed712cfd5f9f16d72f9ce9906d36fe689d7255c297f96ad8e74d36b80aa5ed20c8333)
    (splitAt 144 (splitAt 40 (k 5 8 0xf6fe44b8049b20ae9961811c62b5dc833a4b25ff52fc4f331aa5b44cda883)
    (splitAt 32 (k 6 12 0x216c0d2a023b36a1da4355be02838e1f9e22ad59101259f2870b2e327dd2dee0138bda1da813325eb8497a635badf19d3)
    (k 7 11 0x8be0f2871aa2533ec91510844c844042ad4bdc92639811d9e237fa5060a75a2813dac9285c89686fba60d5e3e44437f8866b21a2f500a7becd702a83ae6d40a0513cb6917960a55658d78d9f03488eb8579623c631b)))
    (k 5 9 0x2bd4d9ba91035dc6fd7eaa8bcc322289b668bcd63b5dbb5057866305f13443)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p1 : Impossible (0x40000818000000040000000000000000, 0x1069141041040000000000000000000) :=
  (splitAt 118 (k 6 9 0xedebd73235ca5664f409e024438585726937ab66eb37c15e6a75fa4d1be49357ae25761d1e683)
    (splitAt 128 (splitAt 92 (k 3 6 0x286e10488ff22a)
    (k 6 12 0xbe7d90905e591228c16cff3d29113359aa314951159066eaf381614e5499f94ca6579f578c2b99bd5e75228d86fb48bd40f2ac76f96c592616ac0980eda21a7085643))
    (splitAt 123 (splitAt 125 (k 4 8 0x451a723572e58d2e217c306c5010abab)
    (k 7 14 0xc6288936c911317576a3485caf1dd50b1e6d94acc817c97cddbe351c8d23e29a9154133ee7cb7953c0d0af19d6536b15d3375193320e4d730cfcf0c26cd6eae30542150d6059aad038a40259aa7026a62c28b234fa29208832cfd208d435813))
    (splitAt 133 (k 6 10 0x5ceb3e9746362b8da9429518f395c6ca85636532d49d647bb8458ac7791adabace6594cbf2d96182b6c6e1c9d65c01765e3)
    (k 6 10 0xb5b5420f34a2dbd5daa17b9606596d32230c8995902f32a10bd832f2fc60b036d48849b9381a842dac3228af2d948fb2d73e7a31944f22e2816cb6c8138270a69321ac08d59d3)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p2 : Impossible (0x40000818000000001000000000000000, 0x1069141041040040000000000000000) :=
  (splitAt 128 (k 5 9 0x2e74f6b6a3dbb24fba5da6508452ccb3e76205bac09b5f1056590bc6b)
    (splitAt 118 (k 3 5 0x32dea43f81a)
    (splitAt 123 (k 7 11 0xb6bb765b74d142a0227443fad14088e1461a9aa4f215f57ca35ca83208b63463b91728133cb164fbde68baa43b380d1ea34ab619b8f365b65e30adf9dafde62d526b33ca695ca40cbb57274bb457a22b852603424d42b1db3)
    (splitAt 133 (k 6 11 0xb53bd76932b2e3acd880e079857aae702f9488756721fa489c58353acb6a1eabd5a529341b0d3a7bd0029905635d648ac82f65a648563d1e3)
    (k 7 11 0x5644f70178648908f5ca90c1508178d60c012848b329a4cb8e36e577225192158e12648be068c932e342eb2956386675da9905eb97ac816d1ae946f80e33335d824ede659d66a3cb0dabe485f5124cbf1bb3)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p3 : Impossible (0x40000818000000000040000000000000, 0x1069141041040041000000000000000) :=
  (splitAt 118 (k 3 5 0xd9452f0221d65eb)
    (splitAt 128 (k 6 10 0x6aeaaf77a6a431bb5a32cd9ce84c518d02d9151de34c4b04ae33677da74d47ab3c5ee0590c176bbb8a4eb05026eb449e5d0db2c2b)
    (splitAt 112 (k 5 8 0x6e68f2a03c68b27962cf214c69eb24d50876b00682b)
    (splitAt 136 (k 6 10 0xc6908cc90f18b1a3da7b5eb70a451dabd07919518d056aa17a91c0161b59ba90e947e2408eb419e58869c1ed5220cf6c66c643d1e3)
    (splitAt 80 (k 7 11 0x16b3459b3a9028022508b444d5fd7e9608932211abb5f1bb349a5cfbcc02ef7b2e1a4dfadef54c36c11a82f00fce8bf5bcd8f56cefcc173d5345a9c7618cab9582353ad8713475d2cde63cb05b2e94099d3)
    (k 7 11 0x8aa92005cab1e41ebfcc65063415dacd1de34f7eaf971f56c615eaa0ef6bad40f563f1d2f105e81ebc586c79ae65429810e4e835dadaf8e96a93a9b62a6dc6ce9a0dd500d4d10d2b))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p4 : Impossible (0x40000818000000000000001000000000, 0x1069141041040041040000000000000) :=
  (splitAt 82 (k 6 13 0x40d4aec519027f9022d76479c646b6acd3f43df14d4db0428b3ad5fa131ab6670a3d949ea5d92cd86a9ce989315a4fa9659ed053ecf6549f64c9b9da8acebbc8f76af8b)
    (splitAt 86 (k 5 9 0x189022606d260ad13d6b340b667a41c8af163cee6ed297b0744ac2691152e68b82ea3)
    (k 6 10 0x5cc9e069d1a282050e9c633409e68ede2d88eb449df09326ad482029bd7893bc769def58110c5641378c9d0c909eb1af575809ebd2899b85cc176a3a7ad869d781a1cf8886a3)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p5 : Impossible (0x40000818000000000000000000000000, 0x1069141041040041040001000000000) :=
  (splitAt 48 (splitAt 94 (k 6 13 0xd51a304a7ac4e86039e0cfe3c95d66a31cf841a2a17f01c02e06a576a95d64900a328312615cacd49254420d167b9160a02f8b)
    (splitAt 86 (k 7 10 0xecba48b14ba6ef8265582d80512ed923ecb65f2ce9daf700bc9d9f8cb3b4b5348922cb335633afd20a44fb2c504d66a1fcb4cec7e7480b8cde94624c72444a92e8b95e202ae6240baf76623)
    (splitAt 92 (k 5 7 0x6a8d14137ecbada26ae06f170b4892485aa00b1271992c2b)
    (splitAt 82 (k 6 8 0xa5a5be51317f91e48a20260b47fd2949bbcdf1b0c134404c49a375c586da26a4cdd3178e4b)
    (k 6 10 0x352a63d8664c68d4bdabd35cb0ba266bb5ce8950caa4f46058ede3c56c90095688a292d8ba5b56a62c168f6af0a3badeb)))))
    (splitAt 132 (k 4 5 0xcaf43479219e68f1083)
    (splitAt 144 (k 6 10 0x12a4dccff2561d90a5f46a902c69b2a00886ca04a5d9499b657bea883a7e341a2c17aee048aa149e3679d0178c2b)
    (splitAt 168 (splitAt 75 (k 4 5 0x42853d6aa0ff205e3)
    (k 7 14 0x14564be502ec504e17b365c791ad4d08c945ee4eb1cbe7ef426a51714640055c2a011c2c8ed9f65ce35aba248ca9525bd6caf4430a951ee833a60b2f65abf074c928c023b32a850a91faa032009a3ac7280ef92f6b))
    (splitAt 24 (k 6 10 0x4a99c721443ebe0a785fbcf2402a8bb553a51d310e4cb2f78105197a9765122850d1d342e15d2e9f185723)
    (k 6 10 0x42983dae4d2a1428cbd4a8d14090be52123a9a35e00a140f91d4df0140465e90d347a9761a7474ff323f0a314ca8892def650221a5619b))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p6 : Impossible (0x40000810020200000000000000000000, 0x1069149041000000000000000000000) :=
  (splitAt 118 (k 7 13 0x312cdde68b00b35cc98f1c37e025699af0b3da5dd94bbdb3654662b542563b61387cf04b7a6f5ba92d1e6134b894a3b9be390a5b2e8d56dd0c897c85035dcd1ee39a48b149b33cca37b6296936a8a7a5683)
    (splitAt 83 (splitAt 106 (k 4 7 0x59a9435e0081355c133cdeb6c812d3)
    (k 6 10 0x95ae07da4c1a8b149e17695aea3951e7d170afeb3449d4e99cdf0b48163466f37c83c25bf4d2ba5a2de888ac5aad34da95f4c2fd6c409e6f4deb))
    (splitAt 123 (k 6 10 0x532949b95971898d01361ef09aa309a44831aaa6bb546a3149b2db7657a6f5855aa87af2b6cf56a5634a581779bcdd7ca7e6745246e635488b62093)
    (splitAt 128 (k 6 11 0x2d56ba2dfaed8791222aa40e36a574b545a816e365d5be00bd1cae9e540fb66a582f88229e358a453e45ccf2ccf10305f3c1347e9f1041ac2b)
    (splitAt 103 (k 7 11 0xe9b57ae13529498176b2b63298f026cde136c7859ed1255b1996c34a75ed06333a48520824ea895bd64b66fb1e14b1da5dc76d87a63b6c112339515be199c0c2bf9b294a66e258e5492bcb05aa683)
    (k 6 11 0x2d24562280a178932db600b14992a85e814b40d5abb3f2d93241262915a3464a04b15b597ad00d28f2d924424e099d3))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p7 : Impossible (0x40002810000200000000000000000000, 0x1069149061000000000000000000000) :=
  (splitAt 87 (splitAt 83 (k 5 8 0x8a75cf6d9644036cf9664b5c8ebd17692e6aae103cd72f6b)
    (k 7 12 0x8a3929f89115e92acb456ae0874d196e7452e57a3da8351658132d53a2e55d35451ca8172a440ae472912e05e74a12506c4e1337a8802523cf3da7c73c03da8312507b52a4765b2c8aa60902dcb))
    (splitAt 85 (splitAt 78 (k 4 6 0xeb449c9a670b449e3f4a953269a8)
    (k 7 13 0x3a5d217c2dca42b1e334f52961b569c9126a339aa43402f4b4599ba59d0bfe7c39b54226d5b2cd296d3733dc47ce96a33f54da24f76a9f65d5089a28d3a2fb693f4cf5297ef8b09926c82f227ca7cc6923959a05ee9aa616041b7cf41b13))
    (splitAt 86 (splitAt 83 (k 5 11 0x6de252ecdd696b0019a1e735a9d586d7232c268f3b4a37223112b)
    (k 6 13 0x36d9f09126bb6d8947dcbf0d0881b60090e9b56eb5abcf1259696fb4d4f9a3166913848d389a65b96134681b4f824f9204df68d08965d16eb03387c949112b9253b12e12d45bd227e5b13))
    (k 6 9 0x2332086e12664644f93274a61b64f443cd97098697e221ed466f5aac850e5e2678f3569fad2d8627c585bcd02cd6fb81491cbd2ceb))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p8 : Impossible (0x40000810000280000000000000000000, 0x106b149061000000000000000000000) :=
  (splitAt 86 (splitAt 118 (k 5 8 0x45ad35783cc723cf065bcd42313c1d12b6ca518ea6dedf1c295833ab)
    (k 7 12 0x146a9ef55cf12ac406687a8da20db6c4658db3e7f53926b0dae4342cd99a2d16f350b89aeafd50bd27a9748319874ed508c4d13a5d10f32dae7f876ff508b77074e36d5189d146589634ad13a972c9265f6989a640954a2ccb))
    (splitAt 98 (k 5 8 0xe5cdb21cb5202c23ca270bb1e67ce058423)
    (splitAt 92 (k 7 11 0x541285e3b49ed3023c2c08f6d112d6adc673478d7da4cacbc63b509234cd16158ed2da638401d05458bce018c2c1fa8a510ed7074fab1da84107491bcdb24f7010b59b8302b7481041d332dcb)
    (splitAt 82 (k 5 7 0x4db204ab2e7d97ab6b8f4f389301b4567dd604)
    (k 7 12 0x132224814ba82f3e846e808e347cee3401699421ad173942313ac88d32d596db2f1a6d84f8e0b84833ce14deb84c2669d64059e093202c478d76cd7248824a1394d97e361811569972db237105fa8ed667a485ae79a4cf8f0b9ca10b6ed723badcb)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p9 : Impossible (0x50000810000200000000000000000000, 0x106b149061080000000000000000000) :=
  (splitAt 64 (k 6 8 0xf5f5f1eaa8e0f15a2aa3f014ea6a9fd7c6e7b0ef6a11d446e0f6a96359ed3da2b6b95411a967b44033a9ad4aa39683)
    (splitAt 59 (k 7 11 0x4589be5a3c6d9f017a9203a60ae48a5511409d164980fb78624d902fe5141276647c2ec427a590df3c4893940582e96eb9561b3389a5b4a76f36a6b0c49d5146d9c2dcba5aa7a9c268f70620c699500d3978423)
    (splitAt 69 (k 7 12 0x236a1750d464e9cf8590d71eab4d46d96cb33c20ade91f3bd2919569831074a2c66e8bd7e936ce16395af3409a4fa49c1146e5a3a069188b2a35a17db48837b33d23ad1bc79bcd51a968ae7aa51874e546fcce102a8dcb463b301ba5b136b)
    (splitAt 54 (k 6 11 0x1ab60f450a4562e8bb34268a2cc86b2b9eccc8bf2c8680d51a0aa7196572c098e595cbd1a480eb951e2ed518d32f569623)
    (k 6 10 0x2b1b54f1ae541b9a748a5d2d100c1e6838da040acb6b377ad66bd0e7c4f3a5a8422825178ccb57aa08d4b5186d4a283a649d78c6b0b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p10 : Impossible (0x240000810000200000000000000000000, 0x1106b149061080000000000000000000) :=
  (splitAt 64 (k 6 10 0x55a49466f784d5a491cb4dab5c38f36c9cff1a1136b1382d36b17f00f9d439603588a5e80a6a92da452752c6bf549a00891874df2e7fd60aece5648135d8e33aed3e7da4eb62683)
    (splitAt 59 (k 7 9 0x8aa1b3a093a1d9f8f95e6a9e35c8c26b824a132be89734c04601663649917a5f2d659b824c81985fa435dcd1a41b560a8a2cdf37942705a2df3b48df594182dd6d584d124cd0a0176524dcb)
    (splitAt 69 (k 6 14 0x1caa467cd210886fa5f1a55992ee58b1060a2c3ae560b8cd3e6ec82fa6d2f972b05916a4b90340b30a7135a85bdd68b797678ed225f7de50388a6ec72d14eb46639838574db05dd313)
    (k 7 11 0x1937c75ae5a2a8d2e69b6f8e5a299ea35098245994eef305a434808b7e5b259282e859d9769821db27bad43cd938d605b2b5fa55972d95325cbae4604f1325c8f04f0402cd166b25aa2458ceb))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p11 : Impossible (0x40000810000200000000000000000000, 0x21106b149061080000000000000000000) :=
  (splitAt 134 (splitAt 64 (k 6 10 0x3665746f3456ad3f54a4d247882d46f80a6f598d4af343a31be372df2c47a4aa931295b1dadab93ea3a683)
    (splitAt 59 (k 6 10 0x7ab2d3a647e9f87aa4174b02eb3e42cb3cc8093a71510508b04d110da2c2c098567b5cbf5211920cf691e2cebee691e2cc2ed323b9a7432dcb)
    (k 6 9 0x10d415972c06da9920e4980dd1e3b4da65993eac8b1998576927d69a5d9a458fced32cdc6c4b482d8c79690648c06997591605f491639683ab19a15c8f32bc8b3b1859d3)))
    (splitAt 139 (splitAt 64 (k 7 12 0x2a783d3550762b23c9135606ad56ba0ce9aa4f6d80aef59ed41823b641d3d0e5f8d1406cd66345998d6023b01cdb3f4ea87602361ae598d60ecd09ee60984e6d4498213ac99341b13)
    (splitAt 117 (k 5 8 0x76d153a3505322364ebb941345d9b2653e761b13)
    (k 7 14 0x86a0a7ee51952ec769d4b354e93f321aa58ed22165805b1a301aa9102cb0a5ed3b4d6efc6634c6bd48c4ae8ec45166226872658e70ac674db36b69767e36cb56e5c902f230491fa5856c4)))
    (k 7 13 0x3b2a36f204622965cf52edd92c446f904c452cb9c2d4ec63c131259a13a5ecb0e827d5225d19664cd3fcbcc162b84ecb948579f5428a39553e942b656a7639635c65d8e7420518dfa3a68322d33cb4b948b98b394ca7d98531226990e9a33)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p12 : Impossible (0x40000a10000000040000000000000000, 0x1069149041200000000000000000000) :=
  (splitAt 89 (k 6 11 0x169b59a55a2cb135e324cdf04cab6565f1dacd4133a64b78e83c56d75825f351b2a5124585585cd62324e36cf56a56934a986352355af3709d4f70834fd255a328b)
    (splitAt 94 (k 6 11 0x1b97651464cf72ce9b90159aa215162a0cd07191074e18a8f712e16f863b97d232de095fa479e12adc25111217a586d61043464a5ac71a51723)
    (splitAt 124 (k 6 10 0xd39b529cb8cb6d13df3fcb526b51eadbe616cbe18e158ad4a42c2348575b74f8228dc86bc4e9a44b44614db2a20b)
    (splitAt 129 (k 5 7 0x116686bb3e7cdeece19bc01564932528d70523d2)
    (k 7 12 0x2942b96d61a50b6b1cb6c1624c13ae5796d327443b4769d31dbe34509857974a8008c26f45a2ef8bcc6990d42fc42a43646f322c095e6b4f19264ea1c86b04d3459254e94e49acd2940cd0669b4fd324cd6493260029b668f720ad6b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p13 : Impossible (0x40000a10000040000000000000000000, 0x1069149041200040000000000000000) :=
  (splitAt 129 (k 6 10 0x7c9d3181f64cbc8d4208645f156a33abd4f1c480645c322f9d992e0505d58b325aa3aa42d6493a02d51282e1f21acf6a0e6b)
    (splitAt 138 (k 7 12 0x5face3046527af722843cac16099a6582c19a41a57e5da5c921b265825132e99da4ef0a41204ae0759cc990d6d3780928d26f948c863b5b335d5b912ab6cd28cc709900932e12146135b2d418d3)
    (splitAt 75 (k 6 12 0x2934c4a69527c61474794be4190533c9134ff04374bad6a8a6043512faf0cc8cc86b59a4751d2605a5aa97ab50b5e6d321a683)
    (splitAt 156 (k 5 10 0x2ad84ad700682a435521b4d76e900f1872151a4631da34ac90c2b)
    (splitAt 57 (k 7 12 0x4a9012bcc0690cd238d249aed01a5e30491d691469a130e32468c6090da640d10223e3922116b3c8cd9260f8f17248426434542e34c112d231dbed54c8bb74bc60923ad790d109aa8730748c781b)
    (k 7 13 0x44323348634926caf5c06978e15c86415871b3a5a44a64a8cc693412bcd4803491821a42d4a10e49a2d01a5ab055bbf18646884e1439864683348615a30463d5f0840a5bd92840a1a60c1e344a10d1210463b7db33))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p14 : Impossible (0x40000a10000001000000000000000000, 0x1069149041240040000000000000000) :=
  (splitAt 98 (k 5 7 0xcd0dbc78102bc49d70b4c4ab4ad717b414dd68d3)
    (splitAt 82 (k 5 9 0x32ba8f7516268eb4daa1ab1dacaccf8a8b855c8f6d99b5e3)
    (k 7 12 0x23f5c19341358fa2d72946a94fcd736cd99c4e93a8db6cb4f16c5ae60b0a29311da6c5acd677e33788c26d16c78ed5a183bdd6a8e0ba510a40a66a77b5510d6f5e260e3c50a5c00a8961b46bb0a3ec643)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p15 : Impossible (0x40000a10000000001000000000000000, 0x1069149041241040000000000000000) :=
  (splitAt 82 (splitAt 112 (k 4 6 0x12b4414612ad435b6596d9fc643)
    (k 7 10 0x10afde131fa58968818b523dafd66199e53953a69304486aa8ca54230d99b930ce9e8176b0f1aed6135eaf8be3542f1635f572b44875c90b1ae585be66f2b0cfa7e7abc5ed40f13b4741ad0b))
    (splitAt 86 (k 6 12 0x3952757216b2b61b1e67b4f6ef3b8c43606890c868f3726abc7d97b2db4a5c32c5028fb1806da74d0b59a2a03126c9d3d2eac540e89527634aa6906b1343474d2b)
    (k 6 11 0x666c05172209bda9d69605b2d66092cace940443a5238d7b95be5469984a0afab6a05a53167b64e950590d51adeb)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p16 : Impossible (0x40000a10008000000000000000000000, 0x1069149041241041000000000000000) :=
  (splitAt 36 (k 6 10 0x42c9188c09ce9974bd51c88e12a34b7e68b204352e4c112d190eb654ad2f8b450a9bcc8036b)
    (k 7 11 0x1091a10fa19054e92f7bd0054d7ca0321be941903cf80afabe55034d502c368d1878dea144328d34b59ad4f5db3fcd2816436a9829d6395023e2c72d54be59d59083a69902fc8e4eb9ac8680cc9b5ad3))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p17 : Impossible (0x40000a10000000000000000000000000, 0x1069149049241041000000000000000) :=
  (splitAt 75 (splitAt 82 (k 5 9 0xeca263a53a60b5dafd14874d960d5b2e9624ea6b644bad36cb3702c8634)
    (splitAt 86 (splitAt 54 (k 5 9 0x86b6518b37e935bcc49acd63b50d229acd0005b2952976ad2aa619160f0eb)
    (k 7 12 0x1e9027a120da8ca3e6ac6d912d6140f1e8e9d640f1e130062b499a5e31946619a3c04d5b3a9a4186445262a65d550f325145e6d260128ae528d3c635d5b2cd73ced636e9133ae033441ad2d465e9149bd28d9b0079f13))
    (k 6 9 0x10d03d8ecac5b28d6d98db046a09acdd49a8fd225c456d33cccfc74b3dd8a5469816433cacd1e68c4a63cea11adeb)))
    (splitAt 63 (splitAt 82 (k 5 9 0x3a5b334220970269415b7dc010e32879a920d309a75cea8876d82ad8b)
    (k 6 12 0x429eda3cb6cd6d7911063b6f907a8e548e3b4eba110634fd285f56cd4f249a1d29b2bd32bd1d3050fe33075b25ef520924937d17e6f9bad260d36cd89bef944f79d68a94d8b))
    (splitAt 54 (k 7 14 0x22d9d49a4437af320af33348b3445979d8520065d2d94887435a4158658f30b9a2d9257f2253292442fdeafd3f674bb6673b58f60a0868d3453aed990d53ea8d1ebcca119280acd3d4cb35a0ce9fa5ab49d6ade343af6b)
    (splitAt 36 (k 6 13 0x10d3a25e3c5221762438d2290a542f24d2d474b0963ceb7ac86a9249ab548c5816cb479d7a5abd2fcfd3f2d5d4d3ad974b7e68aa5ce990ddac2b)
    (splitAt 42 (k 6 10 0x1b2744c5210d6a53ae40b21a27434f3b152a52094834426ca74d06b35a8e9eb3cd73c22a4c2b)
    (k 7 13 0xcd4a6c816a25528098e3475a5dad1ed5a4436c78d122250d21362b56cf8c78a0e9a0cb6a1c094996d625035a44cd7274f5eadecbd7fad16480481c6519bad62021d0d6eb7193b509992d30d1a3fe844c2b))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p18 : Impossible (0x240000810008000000000000000000000, 0x1069349041200000000000000000000) :=
  (splitAt 109 (splitAt 78 (k 5 7 0x1ed739ed9af5274819edd222a5625a8d5248112ef5409ebb284f9f478f924a6723)
    (splitAt 83 (k 5 8 0x79b692bdf5e24585cf328547a73dcf19672a55f474c2e06f37c5aad323a0f9b247ad2b)
    (k 6 11 0xe5402539d0f442f215ce548a39cc04af1c8d66b558dadfc0f18260090570a1330559a6996587855cdfa2e404af1aaa520ce98252917eba1b032e313)))
    (splitAt 95 (k 5 8 0x376a576a1217273e58cd1250fccf170ab9cb0d62d296c19b746ac8b)
    (splitAt 137 (k 4 8 0x28db2e9b9c7631086f9684e6a26bb16b)
    (splitAt 116 (splitAt 83 (k 5 9 0x35d3e384e9f56340942bc66893c8d435e5ea4b8f78d0b3)
    (k 6 11 0xd4b1180a84bde3474f940929cbf4e47cb692e7ca04f584f4e0126d9a578c9393557abc655c3e523551a3a70a8096856337cf72093d7f5b56334a70cd6ac6649004cc09cb))
    (splitAt 130 (k 6 9 0xb1bf5a9e1dd35225aad6238e56ff3eb8fabdcba74fdf63b329f4259170f4d22d2ceb55d9ad6d9ce5d2c8cb)
    (splitAt 53 (k 5 10 0x1d34682c623b0ab176493b4ad17351a5595da672e3ba073)
    (splitAt 46 (k 5 7 0x4aba85ee0ebf562699925b3572b654a6e59ed6489384e929ba714a684db3e7b8d6b4b)
    (k 7 11 0x729334264e80ac6d905723549d1c7897253f40d6b34290649948974a0b370b5a59ac8d16e55897290a24c9d94ab5260b9782b85a4a6e5da7cf2ad2cb6b904bc809d449d9313a49d64fb))))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p19 : Impossible (0x40000810028000040000000000000000, 0x201069349041200000000000000000000) :=
  (k 7 12 0xeda2902276c9149ced927d39dac4cd3a5c78c354639c2c96c1779be3fa1737a6f3458a71a28dd5a5de4605db325a2419a24c25273b6099e4480c6add2d78240bc2fa695b0d6a11a304e1317f1042da2c2a84fd28b15b359ed43fa92819c86ac6b)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p20 : Impossible (0x40000810008000040000000000000000, 0x201069349061200000000000000000000) :=
  (splitAt 109 (splitAt 128 (k 6 13 0x126c8a9af75427db61b4670f9d6436f8f2bcb2af50a3a59714e96cff22aa1d9266f44899c42664c92c0f6e17b27b9d1916037c58ba61a343db6cfc914f76d0ecc989ba6045973)
    (splitAt 138 (k 5 8 0x954109e3d8726ea64127e366f65b63f2f326425a3134c99cdcacb)
    (k 7 11 0x2ed41e34bced51a5264cbb1ac3cf3e52d13fabcacb84a1ee6f8cc9916250fe0b9b1335ad43ee5c42a1ae7aa739b1a39c42e0b8cc70e8b59ac4f2f0b17316ce142e63c3572b098ec6cd664cab)))
    (splitAt 124 (k 7 12 0x9b7184c6bd2824b1a2423f5a94f5ac3c6a7fe4c96a53ad164b52a6b15a940cdab39ba1ca546b224d34278cd2d98f5f448cd714f2b748851b45f473924493592d502361fa4968de94446ae48d9224d395a630d09a8d1a5cd61e5664db225c99546cf9f49c89f6d953e1256b315a940cc8b)
    (splitAt 119 (k 6 9 0x492497342466cb8a0b0926906fab7ab01eb45d96d5a3649942c0626c847e464cd22bace5f00cfab21aec6a326008b)
    (splitAt 79 (k 6 9 0x4ce514fc86d17938563e6d3272f44d351bac06004db45d9f6cd97c09c572b51ae2cbddb3442664e541b96d9adab)
    (splitAt 94 (k 6 12 0xcb52b087989d06f42e55c901a74b3dbc3cc896459cdd3fc75e9584236cf5e2cd328048cb05e5a47973bbcb6fd3cca17223260b45c8d36be5ab606484aa4e84e6b)
    (k 7 15 0x648ad9134c3f3a28f149f2fd365d2d16265b489aba4eed63b120bca6884c86b1d890524b2c59bb5b334ed855924a8c9ce46bcea4621160a37fadf393187a1abeac36a5086a8d052693e4e936ccc8447b70869e8c1b20ce69abf2d2b))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p21 : Impossible (0x40040000810008000000000000000000000, 0x201069349041200040000000000000000) :=
  (splitAt 78 (k 7 11 0x24c9f08c9328a11a88bcb4ad5732359956459e523219250b924e88b318acd6863fad3265634eb3210025039384cdf0292446a91f964b5c8e780948126c8ecb05049933ac14b9274a12e2b)
    (splitAt 72 (splitAt 89 (k 5 9 0x29549e1286a11a29dd2c26498931cb83adb223)
    (k 7 13 0x2db6594d444d9d1d58edf3d2bdcc67a92845a54648f3253381f2e810638cd9d57c61b74b2489267809116206b21c4d153265b7435634c5690fe2bf91a8c8bc4c9161b4b94b03e06421aa97129eb65a497240cb8e961bcd226e3d583e8e2b))
    (splitAt 60 (k 7 12 0x3648f59e6faa67c0ec11f4bc76ae45c8d2d62b6a02d9797236ca16b91a100583910b9159976a778d256f5aed72e6a85b67abf4a51892b418ad5c8976a2bd827c0d1a9e9ca89187a02b)
    (splitAt 54 (k 6 9 0x15904d8c8f1943fab4b04d823a57e91ef4a344ad07ab6b944ac936523b58be88690b327acd389227568b5cc86a0d26643c0ad1452ff2c5469a24463b4db77a250d316a3)
    (k 6 10 0x5cb5fc4245222a907815e669834d3d55ebb00afc69b608748f8d48a36c907e69b285ca996a1ebccd169e2b5afada3c4a643958be68cf416b1eb068844568d2b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p22 : Impossible (0x40000810008000000200000000000000, 0x40201069349041200040000000000000000) :=
  (splitAt 78 (splitAt 109 (k 6 10 0x18ea973025f940a5cc096931da83c256abeb94cf8a432e179b8cde69331cf892511829da8e72e79222df1ce649e30373922327162523)
    (k 6 9 0x768b08966e902d3381e6d4a9ac491e55231da6590d3304d5e42c9cf975e640045ad70945a8ab8748a1d52b22cc634))
    (splitAt 60 (k 6 10 0x7a5892882cd23f8d723ce3d66a53220d1d2344ad07f92235f6be3523d639210af4d02900b)
    (splitAt 54 (k 7 13 0x3f3aa97e245143cdaf1a56479c590d2268315ac96ac894a75f8eb282782b4c9e98ab801c650f329163455262993e8c0b954cc82a5260ae73ad76ae54988c174b51b0df02953a93956adeb)
    (splitAt 36 (k 6 13 0x18932d20f3368f3368f1064cc66e9e3cb59a62e75a424350e3562ba434d0695b0d14a04a25ed588523d7eba4ea3285d095d65294988f57a203962e2a4605ae52a0bfa9d7a4a3)
    (k 7 12 0x1aba1e6b12576ae221d2a5e4cf32318ca9449a4d4bd7355af120f341ba69895a7ba5af3a41f8d66f844884be9674a315523cd2af3c5e2ac5a0c122346b9fbc7308904302e550f9532d452f84adeb)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p23 : Impossible (0x40000810008008000000000000000000, 0x40201069349041200040200000000000000) :=
  (splitAt 78 (k 6 9 0x1129dab62fca84e97861993854a65a6725e124dfc30e1528e680a6694c8b9523d08475a2da34e69e6d14c8cc929ab)
    (splitAt 72 (k 6 12 0x26d625ca847c8c545a93fc8ee61799a68d2869ab856261b68710e6a223245f095231675f81ca93408cb6a532b4b)
    (splitAt 60 (k 6 12 0xa90221b0088831af1aad96ad1549f842e55b285e93e51c8d356c43af1a43cd52a454bd7e06b482a463920885665d290d0a4a5d2d2b)
    (splitAt 54 (k 6 11 0xf5ab344197926b37c4d3f5b34cad952988e93afc1160aca80ef627d3c9c570915af5fd3c2918bd5aa4f0c33ce9d810d4adab)
    (splitAt 42 (k 6 10 0x136932b2f58ad02f10315a4dd40178acbd635acd53852cd920900b7ad1cab0d53aad5e1ebf9a77b529087b96ad2d2b)
    (k 6 12 0x15ab347ba0f76908a52fa432f48f30ae958b58093252605c648f323156589aa5ab55eaf5c93e264a2ba1e664a4debfce928c8691f72c46a7ad2b))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p24 : Impossible (0x8000040000810008000000000000000000000, 0x40201069349041208040200000000000000) :=
  (splitAt 89 (k 6 11 0xc8b1169568a49caed24595029515efeb9533d0a57abc70b91037db3402885257e739da349a649a2bacb9a2d1225a4370359e529844795cad60f1eb39a834ad869d3664357a3)
    (splitAt 73 (k 6 9 0xade833798c38196399335444864d46980672368b22ef2036bd6ebcfb30e597097bef243fc8f02b1c95e80c12bc7fb7ef8094834572e2b)
    (splitAt 65 (k 6 8 0x154a15e4b7c09cc9ee4011c15ac3680d1ad818c8bf4ad657893eebf10678993c40619a2ecb)
    (splitAt 121 (k 6 11 0x74da56fb521c50a7aad487e321ae415ed3a4a50490445d9c57b3cca2b5c538dd2942380d8ad8996f7182c548938a01a2c4a60358663)
    (k 6 9 0x119cbe3317d94672ba1da67d689751be4e2bf5620732b8a66ab4cb84e5e046c7f48932b01a672bd162715993)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p25 : Impossible (0x40000810008000000000000000000000, 0x8040201069349041208040200000000000000) :=
  (splitAt 156 (splitAt 30 (k 7 11 0x4b7eb8ad40d5aa601d6c451a879925288670bd116c6034136e32d980c4ce888724029c20851adabfae12f45dabcd1a1c296ad888ac6690186d6015f8e125a6403d02395451e7b9ba1a6e56b8033487859aa8f4b)
    (splitAt 21 (splitAt 78 (k 4 6 0x64c6e5aa2b14e9308c88634)
    (splitAt 60 (k 6 10 0x2e795ea8b6c86d7ac87e7ef0adab85fbe011068ebe540c4f96c2e483d3f196db222d02374b5e4485c2d3264eaf4b)
    (k 7 10 0x173f9fbdabe521e3e563ceb62664c3d10d023f490d2d523940a219da9334136c5685e8172347ac87d7f9027a4023f490c3d4697c4ff2f5f7b5ef3478758e5899e5e9008f3264bac3d4696b97af991aff2c3f1cf3)))
    (splitAt 78 (k 4 6 0x44c899ca9a629720a7ab3221be74ac8b)
    (k 6 11 0x172049534220907281558056c4e92244a4d1d2c59d7f9857ae0cdb2c12a79a6d625a7e3849377a41a0471366885ee833449498a65b4c4d32afd314b2c7fa7464dd29423e1e4b42b22f4b))))
    (splitAt 89 (k 5 10 0xafba06a4bc2d1a1d3d73451a1474a049a531163d06bc6f962e74230b)
    (k 7 13 0xbc88a26221719b9455a8db3c4ba53d39586dc261e364994a795158b0d66e33e94c9e6b421dde528c31a262457e4e29a8d954a657fa4afcaf954425432f57545a6cbc4d46e1684c3241ea15e869d9734c72a340b749dec4d20af54536189e908c2c8b)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p26 : Impossible (0x40000810000040000000000000000000, 0x1069349049200000000000000000000) :=
  (splitAt 117 (splitAt 85 (splitAt 79 (k 4 6 0x216a02610eb67e59be924254d3)
    (splitAt 119 (k 4 6 0xa5ed2c89674aa5c2d2167f95b3e2)
    (k 7 11 0xa354f51aec966a35d874d46f16d3536a524753d127b1d8a3e5aecf1e2026b21bac5045531225e989425ba5d998c66ee6a94cd17c2538b7c990b94b6bf78cd369773da64c392cbaf72c4e2bb9b0b6df199adb6fe189bb3cb)))
    (splitAt 86 (k 7 13 0xed8dbb5c4d7a2789afca5a74b7ce2baa66f372f4a715d0932492529dd4562a040b5f6c667f96a6931a7d59e46b89053737f9e40434d99906726295a3cd126a335120ed82ec4dad6a0f75b7376a09a53949d2d834d2b)
    (splitAt 91 (splitAt 129 (k 6 9 0xdf32868196209ec358965c9351ab4346afd24dc334cc10ccd7e312694c40097c44894eeb)
    (k 6 11 0x60dca1db22db9119186b5643c52924759a6ae94c998e96f36cc14c874c36b12e94b127b90da75d49ab0da4ca65d5b31a739325b7a5c0952d6b))
    (splitAt 92 (k 6 9 0x216b0d61a24d6b2b2206449e3af62fc59a9e76b9af3b449dd63b5d2055b48924040b667d5a24af107491d2aedb67858d3)
    (k 6 9 0x266bc3ad01150809ac92442ccad47293a49f0bce34c7691cf24c8acc4d74c91d298266bdb069da453b57cc4ba8eeb)))))
    (splitAt 97 (k 5 7 0x155b28a45897318d1e6a29d60d6198c296b049d287ca0e2b)
    (splitAt 95 (k 3 5 0x65c4b8c3b222)
    (splitAt 85 (splitAt 121 (k 5 7 0xab1563785d309ee5d20503f670a8ce14c3b3)
    (splitAt 73 (k 4 5 0x7261689319ba589e256b)
    (splitAt 65 (k 4 6 0x7a60329518d69962bca)
    (k 7 12 0x14694ff1bc93e94cf489f1aa6745bbfc9d02699f166791498a31867a9824f9224f4b8e532c31871d2c4e14c716a35f92c85caa671633b8a6094a53f72b52299900ce566a6a1c8acd56b51db3))))
    (k 5 8 0x294178f3dad5a8c699980b5978d06b4cc535ee94a51c5958d106e92391f1429caceb)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p27 : Impossible (0x40000810000000000000000000000000, 0x1069349049240000000000000000000) :=
  (splitAt 75 (splitAt 85 (splitAt 73 (k 5 10 0x85f9b8c2fd4c2dee329697ee2b9da24f09c2df219e32c5bb374ca9978ad89ee56b)
    (k 6 10 0x1524c0a20192220d14808fb69abb35a2229365b3b4883454913b38a76b7b54b02fd39976623f1c2985a89a64767a5fa62bc2da9d864a7669b16ccd7f234e28c9b13))
    (splitAt 89 (k 7 13 0x1f6bedc6157f94105fe834c1468209819238ad7ac98d5c64b85fb17678c5a52639f1ced115482695cedbe617d5b041a7db608c3469e30ab165b305c1cd6be09e0867366878d7f8823d6c35af95c6657910b14b1ad94f3d5547674b7a8ab3a66447a3)
    (splitAt 86 (k 6 11 0x246896d4528d82081a70b17d25af32c5f398a4682962eb42a34ed99731da47da5a1e18cae79aa217f9f005d58d7bb48a8a2f126ed62eb5913)
    (k 6 10 0xe51a0652bdd0d2dba510cd71ebd098b893bca8d36b179cc932be98edfa5b73ccd3827e394541b892a995e89235634c6b))))
    (splitAt 85 (k 6 12 0x358a53f40510749035bbc5244e8b527e9a3ca936db31914fd2540aecfcb265a9076093853a597e3edaec74e338cad6d5926f3378d066c69b6d9e352dd215b1385dbb528854b2023)
    (splitAt 82 (k 4 6 0x26dbbd86e234748915efebc4685cd8b)
    (splitAt 89 (k 5 7 0xb3469aa5608d42129c2a9389493315aa4231a6b368f94b56200b)
    (k 6 14 0x7a47225c68a7bad76933c6b11203065d2d4d0652bc2dd3c49fe5ab9a02d53e71a66a27d22af4c1354b56a382e951225d86c9385d16cd53ab5ebd5a436ac698ae93528c6b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p28 : Impossible (0x50000804000100000000000000000000, 0x1069151041000000000000000000000) :=
  (splitAt 78 (splitAt 64 (k 5 8 0x12592ac65b14f261e33a9ac7127036bbb5381d6298e51013)
    (k 7 12 0x1458336498cd23f19df119536f919c668c026f34088cd193f6ea8030b6ad5f6d18c385b244a12a176192ab3f5a75258120b71a0ae0a7604a9a24c16a9b577983da9e6b376a2354f49eae8e969f795a64df3b425c4d3a6a75ce2b))
    (splitAt 87 (k 6 10 0x59ae942dd295e66a94b7a94b49a9783311e245241561e8dc6e37920a9562c74b0dd2458576944a1322c6f2a53b455865ca84705cedaa09040d3)
    (splitAt 93 (splitAt 132 (k 5 9 0x9245d1805c568ec38220790da8c0269b7c06d526c30da8c82c84f3454b)
    (splitAt 123 (k 4 8 0x729084852123246ff046c32cd0e8ac26813)
    (k 6 11 0x295294cc652608c9424a2a09dd22e71670ecad19803ba99a07ba18fda66cf562ad9eac78cceeb667be5608ad620588b54577424e36a4d66f430ca33ab44c9dd473)))
    (splitAt 81 (k 7 12 0x5e74e0a05be5ceedd6a94f9d2913ba91a94caa246604c36a10896919b4e941c573344847dbf436d17c98a715c6519ba568d5acdb9b4325066a54aa45a62361c2d824d27bd04dbe16996d60890ecf33cd4b1495ff66db34630d00cf737922e290954e0b)
    (splitAt 105 (splitAt 66 (k 5 7 0xc0e951a8979a4abd5246d2e3235311d2d02024258675ea81ec06b)
    (k 7 11 0x56b1e12d435dd097b4b50df75c5928d5d41361b79b67e90a2268c851a051b33ae51add2c3667aac3afecb03261348e340230a2e863e48422bad69dcd461b08847e4f915213948bbad0685f0dd98758652832d5d2f4468c61833))
    (splitAt 99 (splitAt 129 (k 3 4 0x52a172284ea2b)
    (k 6 13 0xf95aca32f2963957cb7dd36a94a52b0a619cd5a35684dd2fb6ef12ccbc21cd187cb1ede449957447963d53dc9d71586696a1ccbf9673dca6d612cce803249cd96674e1c3842af2bac8b))
    (k 3 6 0x2944b9df457554)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p29 : Impossible (0x50000804000000010000000000000000, 0x1069151041100000000000000000000) :=
  (splitAt 87 (k 6 9 0x206da639a4c15cf527265b76a5227326440b45f0c1449c80a2782cf1c9e33b4e37f2f9500d0933a01a347e24a6373a12631c11833)
    (splitAt 105 (splitAt 92 (k 4 5 0xf3414f3cb529e75d249679ad02b)
    (k 6 10 0x1898da0c02cf6f150c92746a08a3a970b54f163539673446b514b949064a50d26a9e2cda72ceb15a3811d3a8b772d59aed00e378b860c16e734498f1619462b3caf6913c742c2b))
    (splitAt 93 (splitAt 78 (k 5 6 0x1c97c8b372f9916fc365be40385c9a9ca7d54aecda2a6e3)
    (k 6 11 0x12f1367137c0afd686ccf9569faa96ea01c6242f3a2561b33e55a78952ccf60c101eeb681e40615a5279ea8b719b8cf94e92934f89d68b76a526189365ac701cbb961b8e8b))
    (k 7 11 0x1296a3a046be5448b73ae69c4fb4c855e4b4ec61faf08ae0472057ad77f552ceb050745b9729c4856892272f921c24a13a52add439e0c9e5525088b6186d8bc08687cb9a6434916c3418d1b3))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p30 : Impossible (0x50000804100000000000000000000000, 0x1069151041100010000000000000000) :=
  (splitAt 136 (k 5 7 0x724f2151ccc68b32ca9e59266145902dc62a144c022c81297c3)
    (splitAt 144 (k 5 9 0xb4ef323be8d7a0b381a6c564905212a6d1cb01bed0bcc68b3e1caa939529276b16056e3)
    (splitAt 152 (k 6 9 0x5a79bda40f5272e1b24b343f1690adc807cae4e3952c817034f9c1c397a4f922ce57180d2cf102b018f3)
    (k 6 8 0x126c77164ada40b26293970c0685552038f963b9f058e215cf2c8562780d76f3058e3298f3))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p31 : Impossible (0x50000804000010000000000000000000, 0x1069151141100010000000000000000) :=
  (splitAt 136 (k 6 9 0x1b92a22da055a0a3a8cf530e39de6390347f68d73da4db751ce2da9e703756cd28533a986a5c97193e5d47226a37b240167b9e1ab3)
    (splitAt 144 (k 5 9 0x55ae4a521b57596d6bdd8436807f90ae1d2bab90d087b51cf563bea5c9598b3)
    (splitAt 56 (k 7 12 0x346b8bae835d9d91a6b8fada6de6e66a406d4fd6074a4368dbf29d473a9bb525c6d5670ba5e1419e4dbadb401b872ca9c0d7241b418e1480b31cba066e4d580dba0a414ccb6c71584316393)
    (splitAt 48 (k 7 11 0x68d010cb24001b3c85a15d8db27c341b7ded202f36e4d4cb2ace4b50542bf9d3341a84563b37570a5fab9e559cdac59c9e62a406432a603558896d2a02057054ce06ab026c530e094b20aae48409b1cc59b93)
    (k 7 12 0x94b1d01b7a563c73c1b25da5c94959e27fbbb086d291b785aa7ff71631cea39e0d766d0b2d3b44279a92b355bb5258cd43c2d06ea4c336f0b58f1ce52e4acc95afa6725dbff14bda92f49953)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p32 : Impossible (0x50000804000000000000000000000000, 0x1069151141110010000000000000000) :=
  (splitAt 136 (k 6 12 0x189131d00552d057267ce0c7478b89a24aa38eea4bbc9f0580bb4e305dae1853e4dd700c957931dd26c80c02b718b159c4dccd532cf9799e02363b2de015c73)
    (splitAt 144 (k 7 13 0x31a35e53942c0cded718b11478a4a4f48d5be5afca164568cb1a0ddc949e188d868ab744c969b736b0c29c16892459b2de02321926e8c6ed4731603781b742c727137c89264cab69c71b78659563900c2b)
    (splitAt 152 (k 6 11 0xd0600d8e333b4c70b31c66714d9282482bb682c5193a0b4c354bd0039214198f38564c530ed215b33127437390b759f0c69f3ea58ec01fa639d5365a15cc6dd7c058634cbf08e623)
    (splitAt 56 (splitAt 160 (k 5 9 0x5676c95b6bbb96e99e60c110accfd281af4552f282954e768871accc2b)
    (k 6 11 0x39b799201e5aed70011419893e5b235199f263801c5e62baa703447e98a49bbcc068d23b9f05803cb49b14d46e81a164681440ac6ad19790115d5341b147a380015e53))
    (k 7 11 0x64ab2abfe72ba31df8aebe125954d4b14d779e132a8e5aad92522996754e79495a2660ce76c52318e0dd0d3b48056f05e8d004305c4502b1553f2858c7561660b85b942c0afd2e4aa1590dc9b33)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p33 : Impossible (0x40000804100000000000000000000000, 0x11069151041000000000000000000000) :=
  (splitAt 118 (splitAt 99 (k 4 8 0x2da5b4a8aba100e964b8b3e164d234ecb)
    (k 7 10 0x18934c80da95e38592bf704cb351e5a2d56444645ac299cd50cb45f888b62542d35ac56a148c21a7c9b24ca842ba7e54392d9581a64700bd081cf2c1e23c953d48254e4056b5ab3))
    (splitAt 115 (splitAt 87 (k 5 8 0x96aa419a5f991a6a94ca174324a5f8d9e44c069d001ced04f55967443)
    (k 7 14 0xfb4bb9511e06d71e093be088ee580d0a02eca94844ab495092a7c1082b44ad017c5b552912102e2cd2a5b0e669d71cf9616c0f32036b3c80d6aebc2b25ae4035ae12010a66a7701d7c8420ad8681ea372a1ab3))
    (splitAt 117 (splitAt 130 (k 6 9 0x171d06e97e20ddc946c94a023c90f0b454f54f86ab5efb4a8870a94c345c989a247c2e5415b2c9f05f560364a0808e9d7aaa989153)
    (k 6 9 0x64b0c2666cf61c308c4f33c12b4efb7af8e286043f2cf2090af440d21917ca49dad1a26363990cab))
    (splitAt 121 (splitAt 99 (k 5 8 0x10fd2105ea214d2a02b02e1c354022af4b50b01fa48e04590aecb)
    (k 6 11 0x1d6b9e1b42b02f0a9479000921a10933ca96c3e5023ae3ba31cb27109a1aa55c8699aa2d709d6d6030a6992551b53d40b11b202b4ca87089e1a16691a32d0d42d6b11a85b580e4b))
    (splitAt 119 (splitAt 103 (k 0 0 0x0)
    (splitAt 106 (k 5 8 0x6973ce64ba8f8b9375cc805e7264f2d864b545024a9687c8b2e958053)
    (k 7 12 0x195089365d5a55280e250adcb34b559b0d19821482f94d6b8fbd19fa9f2ca46d9f25ccd60a248e8151cd0be54e00d0becb3e3532543e16f728bd02a60342f02eac0604e97898477d5b2366490a643)))
    (k 4 7 0x18d55da92cd887e217f561368b))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p34 : Impossible (0x140000804000000000000000000000000, 0x11069151141000000000000000000000) :=
  (splitAt 76 (splitAt 93 (k 6 11 0xb21916167b823e174692ab1f17697af7494e0a966f85630aed3ddee92960a9c289e86e11d82cd098aa2459873)
    (splitAt 81 (k 6 9 0xa58fa0d8e4495a367aa8e28afa9c0da6e94ba0e50c53a106d9e23eac52ab76aef6045f97aa1703)
    (k 6 9 0x5277ee62f5a80c374ddf079d616293bee98231791516e582e2486a744b5110560a0bc7b2f9294cebd4f92145e696a11beda6f29baf8116c3367898cf10d315bace89457ab61c73)))
    (splitAt 72 (splitAt 94 (k 6 9 0x35a7b539798e566eb9c0dae3974e3f32da2206dd393fafd2e554e56c0d427d7a9aa6a305a20aee5c3)
    (splitAt 118 (k 4 7 0x1c6be55bc9473cb71ab59cd509c71a97f0fab)
    (k 6 10 0xc98a050aeac4aed2b444d415ef2e24b24d53e959e8d96a51ad7251395b59ab9c274125ce63459d66dc80cc17c9c9c314a1722fac2bf581aa1c32b8ea61544c974e9414fccd6fd7c10b)))
    (splitAt 132 (k 4 5 0xc9ae35724e25a9fd10c33e5d4e348623)
    (splitAt 60 (k 5 9 0x18d4bebba0d4428890a41695b26b9b5341a15a271b857d1be5ab952b81423)
    (splitAt 140 (k 4 7 0x49a85a2668562126c77563910c57ab)
    (k 7 12 0x36ef6ae2b64c2806c5f7c9241a149211a1ca99c66292996d0abaeb9926bbd967268a9a15c279569d02085bf381a1492a0a92015d5f2cadae6b4ea6b96837a906faab38ac54081ca1c298d11dd7c4feb))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p35 : Impossible (0x1040000804000000000000000000000000, 0x111069151141000000000000000000000) :=
  (splitAt 80 (splitAt 94 (k 7 11 0x49a642a2246028a4d2b4fd982953e20e1b305466e44e8ce2f3264461a518b5d8222a61c8e74b156054a919c5c8d03a31084582a61c567b97da5cc0eab4b8c04683639e5c25cf222f73dcdcdd6ec2ae769cd6ae2a09a9a13)
    (splitAt 118 (k 5 11 0x8812b239c4842da05881e24fabf2958e05159c4b5ccd63c9e8a17e20e2b38acc68d3)
    (splitAt 136 (k 5 9 0x748d228d80b8fd7a9f662a096998d5638e2a1f660966b8fab)
    (k 6 10 0x667c8a919034d9408b41aac8bd18444bd405fd719022374ac8acc6adf0588d36e1422ef317d2ad45797530df69541684c07895bf33059b6b8a48ad0991353))))
    (splitAt 72 (k 6 12 0xc99cf9151123046fd6058a5883482058a1a356ec0a00f121456471c217ab05eaacc1429e8cc698de2f818d3e71c1188d0e2b10905037125ce0680522614c963b8d331a845639643)
    (splitAt 136 (k 5 9 0x4a95112055cd9c295756623639b13d26c21c5b8)
    (splitAt 144 (k 6 12 0x20d1546473408ae59cd7292e0a9be2588a360909e2558236ac554b64a1711bc04643bcc149eac8e7dfe563)
    (splitAt 56 (k 5 7 0x22e24eb55b0b419b324b72155665956470a963)
    (k 6 11 0xab418e10c06a0825573d17a0a580da2f41c6c0d39e31cb1b8d828e10d558f04ac71b4321a4dc9a0d8e11e8c2ac746ab6c7d6595651c079b68bb8d52a188fd26dd59b91a47321953))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p36 : Impossible (0x40000804000000000000000000000000, 0x1111069151141000000000000000000000) :=
  (splitAt 136 (splitAt 76 (splitAt 99 (k 5 7 0x313679ade3cab13d2a3026b0d6b09ac7ba95b2cf661445b8)
    (splitAt 93 (k 6 11 0xced5e6064196796aa74a52f0af6a925f4081539270920a78e305be16c68d011a958b3f1864823780447594a8d2b61c5c2aa897a02cf128dd2a075735a8de0633762d7602b)
    (k 6 10 0x394e833e4c3eca1d81d056d757cbe94db63f4ad7c5a910c521946e45ae3773689d8dfa46756136d943c482d8bae06e98a14d853e07ebeaa5d0fb2222ac29fd5b0e4b)))
    (splitAt 140 (k 5 6 0xc4a0d0ac968551344c52d3e5e2f6ab4c46a969590)
    (splitAt 148 (k 6 12 0x84d020fdcb340858ca76bd5d4d0ab195e121441f9c2d9c2bab5a7990042ea284688ec0ad1ee829de48f3670bd5751cf899ed0aa22d16685756e364a86430b)
    (splitAt 68 (k 6 12 0xb554bf314da6f970acfc656d0a666a90a12744eb6a916998dd6ea441a15f56e9adbc4c92b4d2b4cab239844331b2423)
    (k 6 10 0x2d3c79d2cbf64871fb43a35399acc0ad5385e4d5af1936052382389a0d56053330cd14568c2eb9c0d3620d0af440d0ab09590850ab50a9e29257a3a9f29b7a3f2cf12b41ab4eb9bf3)))))
    (splitAt 94 (k 5 8 0x5e6888f09b8416623708471df94a8fb5c874c8f3662340ee98adf38788ec512b3)
    (splitAt 144 (k 5 8 0x2685e134085bed311a14a2449d2882f42603b5d1b8d7db14342a78423)
    (splitAt 99 (k 5 7 0x4640f49a049342b22e9628469d3d2d41591603e5a2b08ce13a3)
    (k 6 10 0x2d3190a7ca01111e881b69566958d3cbd5c3cf35370a89f516925ce6c68b335a84c16a5176159c567914c97d61b7e82f028242e03b54a726a7a36b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p37 : Impossible (0x40000c00300000000000000000000000, 0x1069155041000000000000000000000) :=
  (splitAt 89 (k 6 14 0x1cf1f8908599e224001e4c1059f2f1867b11a8479f2ead39d2d00a65b73314caaa98b3c4852485b88de200ccb75a24e26a7485724e3)
    (splitAt 74 (k 5 8 0x4c92732845cd3814ccf95531666984e1215d33023)
    (k 7 11 0x1ca4992c289993c5b851327c16055a64b0a79695fa80e084e4dd0af0cb2e35a6636482a9982e12b31ee7d7abbab499fc96817024e65c92c29b5aaf572400531c9d6aa7dec82b25ad41475a75c642b71badd5e7cb11893)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p38 : Impossible (0x40000c00100000000000000000000000, 0x1069155241000000000000000000000) :=
  (splitAt 87 (splitAt 118 (k 4 7 0x312a13b9f0584931c3ba)
    (splitAt 83 (k 5 9 0x18bac8dc20b374e100c8b7586257d72480dd4c9d12133cc91aa4b)
    (splitAt 73 (k 6 12 0x17341d6f3dcf527442ce6dd0f3c290944cef23dcca41cd1eef59a4e68f3904ce8257ae1624ed29cd480f83802dd4021716111512dfae4553)
    (k 5 9 0x2d2b545091af136a909267c582e17f91250cb6ee58605b13a483c0eba132a16413))))
    (splitAt 81 (splitAt 83 (k 6 11 0x1459c7cd2d2a3cb94ce50b73cac90bb8b3952dd82f170951ad7b9224218e522c4be496902ef8c5caa56139e692951893)
    (splitAt 118 (k 6 11 0x21269a1dd735b8961c33e3a9771664aa35af92992e21059a7385d28f2cd6f0ba31f278f161e6828d8b)
    (splitAt 123 (k 5 10 0xcae73e5d02f73058a60a8402c16a981372346004c240c1b74ecb)
    (splitAt 128 (k 6 8 0x4962da44b5e459248fb239a17f131267d9ed62ccd20cb3f8993678b34cfd1a986ead7a8d6b)
    (splitAt 73 (k 6 9 0x6b134c1332dbb40586409d50f34b499d0adb4147f902513cc94b6a17d44aa3320666a0c51accc987a785fd65b4891244841260b14eb204e1285659d3)
    (k 5 7 0x34a513734f9754849500b25a94544ca11c217ea65faa12ca099d3))))))
    (splitAt 72 (k 6 10 0x150244ee5abb2c59a9a2249d301d2f8718305b25322048d5a8d4696f458734010cd54bf1b530e668d2d295890eb)
    (k 6 12 0xe96be54f2ccce6d1001e67352b06890b2551a958175634e26b1734f8c43a5ab619a4e8555b40031ab820862e13640ddaf4cc1310a35cad091d3f4d72b40305a2ceb))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p39 : Impossible (0x40000c00000100000000000000000000, 0x1069155141000000000000000000000) :=
  (splitAt 87 (k 6 10 0x35646a996c34d688c53847598f3227358bceb72e1e2743ca939db3423caa28eb24b1dcb366f3449144a622949ba9811a2e5dd6c34538ddcb2ad4f02cc17723188e0b)
    (splitAt 99 (splitAt 140 (k 5 10 0x7648392e48f5ab2918640964843a6ec35d6e6a0392c1b7432172c96bb084358aceb)
    (splitAt 124 (k 5 10 0xe94e3979010af34e64c9d165b40f01be5811d99d3d62a3324248a52dc8eb)
    (splitAt 112 (k 6 8 0x6cdfaf189579005ca9d715e609f1359a59c6ebea78d4b85ae42fd68f8dcbe5a3f51288033)
    (k 6 10 0x7268ad6558ec59ce73e4881775917634f8b5b8c5a803579d06390bab2f5609cb47b33527ee39e2f3c3bd49f5de58af2c544fa8956bc421f8c13440cd0b))))
    (splitAt 117 (k 5 9 0x6b4da14a7463353bc44962369676c1363e987b52be1b970588d73d3387a1643)
    (splitAt 81 (k 7 12 0xa56853c5c301b75cfbf031c65c8cec30488d495304b8ce939da9ced2d629da42d2bc6652a543a70f56287de46b0327b5146382c12ea6460eb3511b0d1097ea88be795b1799daa0e90210c5d6688069971198eeb)
    (k 4 7 0x1f345f5323ea3047ba)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p40 : Impossible (0x40000c00000010000000000000000000, 0x1069155141100000000000000000000) :=
  (splitAt 128 (splitAt 93 (k 6 9 0x92c0f945796065924fb88f324b0af4de8abccc57992cb53dac599245b88b2e13b790ea8a7cc5e6cea118a6c7c3)
    (k 7 13 0x10b58f27ee4b9640a2cdae4fbaed3691175b1643116e4392c7970c8b9e222f725c8ac938b5059ce48bdaeeb0a60358ec40b27acd619d3155e52c14a9abc5d9ed02ed0a4f9b2de0c37014c81b3))
    (splitAt 112 (k 6 12 0x1736b47dd78dde14e9429805006f80a0a30767b93af155ae76399322025166cf86a52f0c1a9539553f12c0f96524d5e64af63c599676b0a40f1bbd8fb1ab3)
    (splitAt 124 (k 7 11 0x12b0df929c36f7440b214a195325a3cf0293e6ab4a8db81196e12b36198d8abae0689fbdd820db812e8804d3e1936828ab4c9d484c42b3e1eaee76a4fbad8af255caf326d1b341ac40a6e3)
    (k 6 9 0xcb566b8dfac438d3610f195331a44849cab7167034c88d8a6a3509ab72daecf32adc47c331a472cdd604d48a579f79537490c2d16f56acec683428e3))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p41 : Impossible (0x40000c00000000000000000000000000, 0x1069155141110000000000000000000) :=
  (splitAt 94 (splitAt 124 (k 4 7 0x375e7c22ae83559e7c281f0)
    (splitAt 112 (k 6 10 0x1c9b293d8950639702026a9b1e33e73e711d66cf73aa948cf9d86c5235ccab0e064b68baac6acef340930019853)
    (k 6 9 0x2adba23f55825072e59276a84558e8959d2d0cb93d53e7756449b29611eb5c3366e37abc071a236c39743055855e058f18e4722dec9cf1cd9d86acf66d5029c8f0b)))
    (splitAt 82 (splitAt 124 (k 6 10 0x6e7cf73ab7ba01a0cdc6dd51dd274adc0974e3c2f06995f3c95bb939d2b5da0c4e31cdb9ad566499da74247da64f2d599a4cbc9416e315bafc603555599cd639b77282ba2db14acfc7c3)
    (splitAt 112 (k 6 8 0xfda2b52a4af214cd9d4ef305790a6e4493660cd12c449a0c575aaee68849966e98b4a567c9949dec3ba367e3)
    (k 7 13 0xad91d5056f040431b75a655bc1012ea89d67689797a0f1eb24ab7ba0a38eb9fd766e819864f85c9659e64da55b04c416e44218bba44c4d3ab29eeabe4cdd48cf7aac7c5396c362fa024c598a6858e89598adde03549868833367e3)))
    (splitAt 124 (k 7 11 0x1c6831c68f3ccab7824ae97abaadf21e6adc66c9013c2dcf09d9b8592d32a193219d66b2adcd9750ce76c5251b2e8b305b8fc64b0b528ade09ce95de616a5009741471e16c9baf1953fcb2d1e25153c7c3)
    (splitAt 112 (k 7 14 0x970befa5ebf0973d495d025f54af0a4754f72048264f961469b6240f3ea0829b5ced6ae200f5d932111d724c0286cd9343ae7eb624300a410335cba568c54b5a8544ad59a271bb006417e3)
    (k 6 12 0x15ca0c9f2c6ec629db3b58bda16ec2d385c887c8ad59925dbed5d699326d2b20b2db79f054dc6d8ed62ff256f4a14dc76984b538ec983d2b74cc16043da736a8e3f175c8f0b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p42 : Impossible (0x40100800600000000000000000000000, 0x1069555041000000000000000000000) :=
  (splitAt 80 (splitAt 48 (k 6 12 0x1495a292690492622c465a6c1f1ce7e8fb95fc9167c91623362e722dd387c55a034da644ee011987349a55880d09ee6cbb51ebe6549d0120063)
    (splitAt 78 (k 5 11 0x1ab2d7aecb549d8016b5c12f19d2cedae4f34a0024e56c1d70d80154d7689500023)
    (splitAt 54 (k 6 9 0xbda0329cbaa03b1bc2c6ea5b6a774c12feb35c6e043a5276aa401e3b1a17c8c1b2e641423)
    (k 7 12 0x627b691049c979db4cf734c826f94205573d4c97b65335996d7af605686143cdd2202f4ae9681f542bf1a2d4bc0a96de6e04dbe542653b1a5c91ae5081cd5020d6f1284a9dda7180474049674b8c02533facd408748abcb154d49cf3))))
    (splitAt 85 (k 7 11 0x1a2a04a19d72a0f121c921134bdf2e7851d3cd0a42537e5ba7d90e76287292263ce325c7204ceda61114b7212613436a9f4c12714dd40024c94b05cbaa7b925fda63ac954a96bd355b74aae03667e3)
    (splitAt 130 (k 6 9 0x3a5c998e5d96952a99d00df1a4957201ae4c66a0ca6ccc0bdcc2559704faaa7b32cb64a74fce2333eba5be325f1c7937678949a78c72d2b)
    (splitAt 75 (k 6 9 0xdcda2ca54e79b787e394cf3492176d863ce9033302eb2234ab91a54466d4fa7db23768542ad88e4d368573a74852a8c592b91cb167ca248de111fd70d2b)
    (splitAt 115 (k 6 9 0x3e5892ff16be73acc69d52d3af18a810e92ba1acd1122b8eb680f35dbe30ae132336a54852d696ba484a310413d366605bcd125acd7c675ca5af5f878f541334c0b4dae5df3c34adcb)
    (k 5 9 0x7cd873d76e902b1ee034ebc633439600b8dae495ca56817bcd72fc00d5202c06a57c3))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p43 : Impossible (0x40100800400000000000000000000000, 0x1069555241000000000000000000000) :=
  (splitAt 87 (splitAt 85 (k 6 7 0xe593c25ab8488f122b8cb672b6d9c40cc9327a5a55d66408d4bf1dcdae56419ced4ac92614fc6e3cdcb)
    (splitAt 117 (k 4 8 0x957284957917189a27eb038a6eb)
    (splitAt 129 (k 6 10 0x427deeb80086d317c5372ed315ceb07c9d9e66952805de5a992b5fc624ed2334f99d655ca9252987313e78f178dd723)
    (splitAt 137 (k 4 5 0x727897255ced039f336a548e2e2b)
    (splitAt 109 (k 6 8 0x179a1a2cc017012b5ae4052892eb2ac5455f9b96a444b3c588a5ca6467cc12e2d44df2314ab567cf8b)
    (k 6 11 0x5e78ae923795ea29cb354b80301b75ea85083e6e93af200d9a6c50911047ce123c01cab95d694e5234f534a9ef166be039aaf5cd388067340f124b76c81e2452f8aeb6acab))))))
    (splitAt 99 (k 7 12 0x5b66bed0a76f3ad1e20ef1792509f24ef1275f2f6b6ae72d404e732b9464d09ab79f2f6b023b3dca267cad0804a2f73b5b93e45604bc9f3cb91ce58e038b2f24a03a8adf2c7e202623)
    (splitAt 78 (splitAt 123 (k 6 8 0x4d90640963cf98cdcae184d63d46ca94656acaf425d65b613238b2db6cf19ca3362cd4a91864cb68571356c3)
    (k 6 9 0x113e7982a24984e6a755aab6d9a97130e1fbd88f996311a9e27954b962addacabc4c775a4dbc8969365854e869571e253133c9d6d097d603))
    (k 5 9 0x296c8518e562715759ac5273f495ec3a58215e750962603))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p44 : Impossible (0x40010800600000000000000000000000, 0x1169555041000000000000000000000) :=
  (splitAt 80 (k 5 8 0x935e66252b7c05e7484c745f2f87e18aa1938429fbda897d6e9f1d522b)
    (splitAt 68 (k 6 12 0x173144cfd394851d3abe53abe649e6ee44e193462b7a45a6b6d32978d9e2c0ac73698e9c8f321567ad052bb42b667b9fa29654f56d14529ee93ab263856830db679d126cbab4cd171563)
    (k 6 10 0x1721439e4df73218c7bf5206b94a00d7a7b342b91c387da58bd4c27a98572b7eabb95315b846341ecdc21ca0ae763)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p45 : Impossible (0x40010800408000000000000000000000, 0x1169555241000000000000000000000) :=
  (splitAt 109 (k 6 9 0x52e52d2aeef154e4345b0c46f9d045791ad5d4eda3e68be753e948a5982cab57c592c4d91f9e5419db311bf7c8daecb)
    (splitAt 123 (k 4 7 0x31294605c2262b9b896aecb)
    (splitAt 95 (k 5 6 0x1d2d457ce5872b546c88c8b05f2444654492a6aecb)
    (k 6 8 0x563b9f1872c9cd2233ab2e73b56922c56cbacd8ac776169158e69c22e26b6446691055c4d3af97e923b2f09d2d111df11660a542186d93ab5facd2145588b2fab))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p46 : Impossible (0x40010800400000000000000000000000, 0x1169555249000000000000000000000) :=
  (splitAt 99 (splitAt 80 (k 6 10 0x6b51d052d4a4a5e20662580da2c66736869d209f87212743549424ef912ea99af11d0e6a930da679ab0264b8495327d9a2e28eb)
    (splitAt 85 (k 6 10 0x6a4c00d6651de94ab9d4daa2562b890e0974781ab6306719d495516f049ee5cfa27a06270ebc43855f19188ea9e3)
    (k 7 11 0x8440dfe09418eb419e384832846d12ee4a40cf1856f991b4a1cc09bad12ed5e5d2f9e24158d71cd56d115017f2104a641512033e20af1daca321d67cc97c4779553c8b6cf822f5a57e2608b323572b15857ca94eeb)))
    (splitAt 105 (splitAt 78 (splitAt 92 (k 6 8 0xeb793059ad12f07b5453d5a25d86e318b6af2e76b571f0565fad55a647a6ab5487989130e6eb5aae9813)
    (k 6 10 0x949d257b222c819cab9794f9f49d13a19aa6419ca62b9d3c703a9a99066e9b2f1d8c96bbdaa91d3c7237db444b44f7341f9f84c83330a3))
    (splitAt 60 (k 7 10 0x942f51ca345104d3354f26cc53caa8ecfd2e4e51a09351e474fc64be136f8a188d615ba4898c61ba43681351b56f348835d83159f958940970a80a621ae8be5a0a0abb289623)
    (splitAt 66 (k 5 9 0xc92561854adae551078883a48a2a0235e9f8e5697c30c286b)
    (splitAt 72 (k 5 8 0x72c09162d42bc7cb47d2d6afc0841acd10a3350488727cc5143)
    (splitAt 75 (k 5 6 0x1147235b652b59ad4a33db6176d85a64bac33d6a83667e3)
    (k 6 10 0x22a5572946ba551826c0d5b36994e9aa85f7368688d1e9b335dab4fc6d963d284a34cd5286976b37f1856e974dd62b3cbe6e91145d051c13))))))
    (k 5 9 0x5cd1f98a795aa31d4764f9ea4b81565c8f3367d8fb27dec86b)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p47 : Impossible (0x50000800400100000000000000000000, 0x1179555041000000000000000000000) :=
  (splitAt 99 (k 5 8 0x1437cb6893843278953e5bae54e6ecfb28a64d6b11a0344be5c21938516ea74c8b)
    (splitAt 93 (k 6 9 0x52d16e27c274e670eac0680d11a10c9f66dbb930226e519d169b51bdb186a4e93cd1220729985aed0e531cba196dfbd92c3225299e224139603)
    (splitAt 78 (k 6 10 0x31e07423d6894e823c489f40e9d960b5d2d6a0d7022e8b2500d7b1eeb45875c66f8012988d76eb4c3448aebdc89e028032cf68e905a13)
    (k 7 11 0x4cd038cdba40a4e82cd6a9e72a5788cef889ff5bd3a51ac961fae55874a206bc2e97c29088afd1bc312b4046be368568c12e8b8598f5c9689ea4e36f10574b41be150c47b9442fb2097c068e9c73))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p48 : Impossible (0x50000800400000000000000000000000, 0x1179555041100000000000000000000) :=
  (splitAt 72 (splitAt 140 (k 5 8 0x892409544991fb414e5347888e72a80cbd100cc801668a011ab3)
    (splitAt 92 (k 5 8 0x109d2f22c8e73315a389292733daf59250b953b3ea88e803)
    (splitAt 86 (k 4 5 0x5a4038d22f00298ab1e0213)
    (k 7 13 0x19a63459b0450bdd600553b832f2c1c9804519540a47088173d821213a260355820a996d11cce869b5297488f7cc6b93d60c1e6e35c806833a1c0d96a100d10a4d1aa58522e555c0654d96ca42939f3394e80ce07e3))))
    (splitAt 92 (k 6 11 0x2ede600d4e72bf408b2e9cb10cc81a147201aa5e531e64a01cf1594e531e60b9470d8ccca998d01b1cc069d23b80d13d3980dba1500684e0685059f5619109df84710b)
    (splitAt 68 (splitAt 140 (k 5 11 0x69d7e600b6d6471a6c7201a1580d0ab0dc0d362b1c829c9881e62a54c13a057576b4290b)
    (splitAt 134 (k 5 8 0x3da151b7e8e9690adc9d4d0ae5ca70345961b1e7290a2a7034290b)
    (k 6 10 0x196a138de6e735ca8683558a4cd6f253964d18e1f059ccd4b15fa36051c9581580d0dac029c711222b30195331aace536683)))
    (k 5 8 0x2368805cb34f2b9eac1e7c3d9acdca8843c81828315b9bd42dc02b3d4aedb63338e743))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p49 : Impossible (0x44000800400000000000000000000000, 0x11179555041000000000000000000000) :=
  (splitAt 80 (splitAt 140 (k 5 7 0xccf9e45102688e86cef3d544e5ce519d4134e945ab3)
    (splitAt 136 (k 5 11 0x2e773e466cb36f63696814adface8d5c1149db668b5e3911ce96b1c088c9ce778ad33d5ab3)
    (k 6 9 0x18e128a2ba8939dc598c73fadd6ce62ba2f1e662a895b8173905e2f12e5a1714911b345b74161147364d9fc59e51449eae8959d53)))
    (splitAt 76 (k 6 9 0x1d5cffa39bc12b71bf7b915365abcf2faeaf5241dea39785a67c057e562a3e33e38e6eaacd0ba1ae7ab0291973e7214eeb9c9f305d4972efa055c650b8e60378723)
    (splitAt 128 (k 6 11 0x6244c70ae6cb4f17c90ae8ab3362d3a5a29a2726bb5e8599f38397a972716a5598b7666ab4f84454851ce06d5781be785f9d5093f5b9381afc24f8f99ea45354deb24fd2170f0b)
    (k 5 11 0x5e638b345254c4a2f1de639f5a374e5b930dac4346081c819b24cf207ac93c3))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p50 : Impossible (0x40000800400000000000000000000000, 0x15179555041000000000000000000000) :=
  (splitAt 92 (splitAt 87 (k 6 13 0x16d2a03dd39e0c44594307d3c40cdeb9d3ceb4040b5da9c0099e268a0ce8685ee68a7b86d400ce82575b753c27988d039d0488b6b9a1e177925a9de8723)
    (splitAt 99 (k 6 9 0x18942f94993da55d08077445bad4c8d33a9a6690391e6903a13c4956d582eb6cb3da954269f1013)
    (k 6 11 0x4afcd66f430615739a95ea6a8a335a85c2bc91a64589c11a24041c1aec1000d46177901881df6d96fb5469b4aaeb2a60d53bcde7d9de579c8fb3c2a8a7a2dcb)))
    (splitAt 128 (splitAt 80 (k 5 9 0x296fd2b7e609291c6b31cabbb8de272aa743c20a)
    (splitAt 72 (k 4 5 0x16689290adf015ea7c27795d2743)
    (k 6 12 0xc91a1d5d7176608de6e23579d51cbd1abde799ade0f5d4bbccf1c998f5c2bfdacc52a188d11acb6a9af35254daa1065dabcd4ba5b4b48357349ca6bbd51e9d0c06857e3)))
    (splitAt 80 (k 6 9 0x2d3b98e6bddc6a97b27b9962b7019578da0c8caf772e8f1b5c95b80e89f2e168d526242b3a4733cd5159a16b34968970837c259ad5c5857ca74e1007472c9685e7401b8403567c3)
    (k 6 10 0xbb42b12140df08068731aaca182f5d49c6857c3349cd2a747259e02bdde9a0d9244b6fe500f4731a55c0e0c41e160a0c2e1d53))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p51 : Impossible (0x40400808100000000000000000000000, 0x1069555441000000000000000000000) :=
  (splitAt 125 (k 5 8 0x234289c907b501668685810272f4223f06c96159ad254085813)
    (splitAt 95 (k 5 9 0x39788e8bc3498daf2bfd284dd4e9e454d7851088b)
    (splitAt 135 (k 5 8 0x2e4b88aedc39c2b28a85dd355a5cc09d6556a1720ab)
    (splitAt 140 (k 5 8 0x1894218b0ee524096393a60b47832f9496a23c09c5857caf545f7884541c8525603)
    (k 6 9 0x45a24154352fcaa0312fa4850ebf65d9d25db850ab2a74956010b923556f15132accb8cf2837bae4597073c4d7b115109a1603)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p52 : Impossible (0x40400800108000000000000000000000, 0x106955d441000000000000000000000) :=
  (splitAt 124 (k 4 8 0x8dc24e285ee4b44b34a528c2a1ba9d3)
    (splitAt 119 (k 6 9 0x795ae9569b2604564f72a179caf16e5c8a9b100dc6ad7a51a3d0b3c6c5c5439c9920f053270619d3)
    (splitAt 89 (k 5 12 0x6253b88d32e251c98a1e6bdf430b6572c0789f38401d38788b3)
    (k 6 10 0x1e40f0b5eb4a4ca724664a11505b6b274deb407b413a21720c940d37525a0350ea65e69eb4095d670bcec495a1cd084b559de6c8e9d0fcb))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p53 : Impossible (0x40400800300000000000000000000000, 0x106955d449000000000000000000000) :=
  (splitAt 124 (k 6 11 0x346b5ea10a10efe5436a9a10b301af4143dd2ad38592b90528d08f99e70928f6bd6e57b6887b9523295a128720af8603446f659bb928d0b0a878957508415a73)
    (splitAt 119 (k 7 11 0x235ef84ad146952c9bd3e4b04e3d285e74b2464e3d88c45401f65e90941a58674d940bae45bc6d51b56f4ca05ce64b97fc89c539aa53361d0d9668f6802a709e192c8c72b406871342c2b)
    (splitAt 89 (k 6 12 0x724c9c9001ccf680e184da5a8dcab89399a70ba3007c072d79f3e48b3ba60f1d468b375a028491f3f2d9594c8067c162f3)
    (k 6 10 0xc9a8bedb2ee85854df8cb85f59e54e9ccaaa64b54f742c615442cf6b10d2a02b75a1b64b3a50f481d2a02b4ac96a72a923f6ad30aa885d0fcb))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p54 : Impossible (0x40400800100000000000000000000000, 0x106955d649000000000000000000000) :=
  (splitAt 81 (splitAt 124 (k 6 10 0x24d4235b64d9579893add1d384da4f89c666a30a862b4945be1683b4ede458cdf86694e61596dbbc58a1cb)
    (splitAt 89 (k 4 6 0x13e46da0e4a3046bf16ab7c90b8b3)
    (splitAt 119 (k 6 11 0x10934a85aef4c12a179807553a11d3a5f1c47441b29d1cb04f9647b5462c0587174334d9f49426a61ba977167496ae2c2b)
    (splitAt 139 (k 6 10 0xeb595cb4088570af001d01264e5d65066990158d3f4b1c568b35081333916615a576939ab4c2da6693222dd65337505d6469b9743)
    (k 6 13 0x14b54eec42c4b0024a513932f08e6e121603c1aecece110b3e74aa10acb49a55df954424e669a50bc4807166961aad3242baecb96827384996101c12649cd798d3)))))
    (splitAt 78 (k 6 10 0xacd06bf2b92a18ba48118bb2a35ad958f650266311b4b579a2dc2e450f4b30190a287167462dd7cbbca831a13)
    (k 6 10 0xe1a898c92604b5e329d361ac78d3d205d5d29784cc06817208d3a1829c05f6993f211425e829035742e9ba9d02a85d3ab03266306083402616900f5d062f8b)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p55 : Impossible (0x40010800100040000000000000000000, 0x1469555441000000000000000000000) :=
  (splitAt 125 (k 5 8 0x1ca0c96d28d6bd76857d5f2bd40c49820c974434dd6c4d90c482c6873400776235743)
    (splitAt 74 (k 6 13 0x3ad44c97d6571eb8136a24b5e89027a4fb2f5f49d99a7c47cd768b32481019d293775b2479a44e469f391b242cc09891472359224d5695313cbc49b046870e9b1294899480aba202603)
    (splitAt 130 (k 7 11 0x95ab92a649a63e7cf2495604367191a75b479cb8c2675b7c1308b6c5d137dbe78977cbb702e6cc46bf0e8c58d179e2b91a151d7037b9b6d76e9cba465a99d009d0d86e9cf2cc67b589445589d6f9026d37381cf2fab)
    (splitAt 82 (k 6 9 0x6e68a968892ace5225c0a4b71eaa27298b1ce5fab498d59ad7a52c49ad2399ac115011d164cf14e93b5e59f32cd37ccf9472498b1a0b3)
    (splitAt 138 (k 6 9 0x3cdc601765be6e9a6356aa61ebce2ae576fb75659be3f179b8cb205f08bdfb2f503657a319f3)
    (splitAt 66 (k 5 7 0x1ce3441c027ebc4d5b2409ea99a6d75bc5e65e9aaf538d43d093)
    (k 7 14 0x192c79ade2c59d79adb4e9370a2b6b51ad16f588d24d1ff1904b4c92d431bd3b27994efa42cb8d727c16691b6993aa16ab7be67992dc645b71a741474c160435b957cdaa3bee7aaf8e3a5e993087cc58f4d92d57c51af3)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p56 : Impossible (0x40010800300000000000000000000000, 0x1469555441040000000000000000000) :=
  (splitAt 66 (splitAt 99 (k 5 7 0xbc925c601ea3205cebecb9eea4b1c9ed026a3)
    (splitAt 124 (k 5 10 0x303b69bab32abd565b26dc8d4ee01e8ccd16f53520193ca4b29aed01e35512553e649019d3)
    (k 6 8 0x2f3cae39ca3006fb6cbccf67e9dd5f0f6b84afcbb4ef2a5091c71342fe51269ccf6bd70331a74040bd056a24b6b)))
    (splitAt 70 (k 6 12 0x4241326d7abc4046ccf2c5c265eea0713517cb021231b4d5cf966cdaa5e89e63819455f1ae7cb6a131c03a72389de5e8b912ce93b4496415ad3)
    (splitAt 86 (k 5 8 0x72f2c0a66095707c6e3f3e16815893950bc018f95e9cab4d2b)
    (k 7 12 0x4cdd592267337c68ad751ba6480524978f13224f1fe5afca36ff916ee18b5da4cbe7178a66599201256f35afa665093667f91e331726cf1d254093e2769d4e592678b44bd00b4ce5f4c127899a09146b4c2b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p57 : Impossible (0x40010800100000000000000000000000, 0x1469555641040000000000000000000) :=
  (splitAt 81 (splitAt 83 (k 3 7 0xf698925d7f0a7a0)
    (splitAt 128 (k 5 6 0xf754032d3640dd55789cc2b95fcda6d120cd38a14b)
    (k 6 13 0xad267a41985ecb43e5e5264a5c7e33553ce6f6406a2860856d59d33db09d0c99119e94c84543053664a6c2e6c40b81a683409c8db2e8b)))
    (splitAt 87 (splitAt 74 (k 5 9 0x2b132589e58268936b13b2c488914ac736202d33692a4ce33123d700a5831ab)
    (k 6 11 0x4cd5005ab84a2ba7a6ab50968837a2ba3a74a75e0e8037ad46a263807f8ceb136e0c66cb4c81f6b22127036c92b6ad4b81a08971a2535683))
    (splitAt 99 (k 7 12 0x94f27368ed5a8dd3e7823a4158ba2df2f37cbca62326d1152f5399c007cc4a9016c35869f019893cb2adab0aef29cc68806047034e5409d20c7ade68902be4911af2bf16bf6b92116324ba01352ceb)
    (splitAt 83 (k 6 8 0x1cd24c052d54eba9e63edb7dd4f0da737c29615d2a0dd6edf038a52637ac49ba60817b0d7ad8b)
    (k 6 12 0x12e9f3d176de3c4b9cda1b5615e249513f45424d13038b2552daba241b2495ab51ca9292f8c95abeac269f04bb5f0335aa7fd3c725ab31b0c942bcef36094ec99250dd6f1704d8b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p58 : Impossible (0x40100800100000000000000000000000, 0x1479555441000000000000000000000) :=
  (splitAt 82 (k 6 12 0x650129653a6639481316511a80164a5d82cb0d9aa9e19a03add2a4d5c7735bc9f05921e9e9126dd1f11be2d6a0b3b49f0c6a3d4b8c02b335f21600bee8305bc8e4b352a7af5721cb)
    (splitAt 130 (splitAt 78 (k 4 8 0xa5badcd5eb029da07b320f621531e28)
    (k 7 13 0x165d51aac8668c1310e9fd0e680e5050066db54bb8da8d353ad58e358981bb0d0dd468d0c506665b4288287d6c96124ac021d3c2f5274c3c79a8da39e5070d1d07d7d9aa4331c8173a654c95af3a9481702566a3))
    (splitAt 142 (k 6 12 0x10685288a8f295f4acce96991b10d4122ced29cba3a01331ac4d4b84a0ed26194122ce08c473363d7696218357ac09cb)
    (splitAt 124 (k 6 13 0x2126e4b409e9eac9017b4816c415b8494c381a74d13a28d4b94de4e9a0c46b37ea81acdd2badaf5f9874c2f33849ce369d147433da3dd2946a79274f0b7ac4689ea540e84b5eb64a8dcb)
    (k 7 11 0x7364a08a2ded31cd428db2c747192d0a6af9e04d88b93bd469d0531668c363d7d97057b11c6a3302d79a2d7270bb5396951d0efba0c5083320c71a57eac5c5815c94084a2ce399b1469d1cb7afeb)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p59 : Impossible (0x40000800100000000000000000000000, 0x1579555441000000000000000000000) :=
  (splitAt 82 (splitAt 78 (k 6 9 0xea3df5279ca63dcc60c0a246d5e6eb68fd489450087998ca9c247f912769e35c5e7536b315eeca201a8d2201f5b8d52a7ef805a2d99ea40b89453c87998fab)
    (splitAt 81 (k 5 10 0x74f5fd91e19ca86bd5ca50b0531f5b57d933ab374b5e2b52ba94b5619e8b)
    (splitAt 93 (k 6 11 0x6aa795147525650733a4cfe38cf8ebd280f2aeb64895c66320385b7cd4b94c13c5f3c87998d9983134080188ccfeb)
    (k 6 10 0x28b1d2c41962124a4c675b2a9e67a2d86a91879a0c52126d5ba52bc71cfb364746ad5f8c588cf459b3))))
    (splitAt 136 (splitAt 138 (k 5 8 0x2ca883c088a01a28065732c966798324a5e10312b64eadbe5d30deb)
    (splitAt 66 (k 6 12 0x790560843bca958c486709027aca679f1c0d36211182f182a118437c21d65b4d855b6d02eacd8965b054bd06f53b345b6813567e18803)
    (k 6 10 0x64dc2ea34c9a2f5774e34ea4bd57bc7204c9f1b1158b4cf3c4c8b70951ab4d46f13c27a7090661625aff0ecfb20dfeb624258ef7a056603)))
    (splitAt 124 (splitAt 66 (k 6 9 0x3ac30081d615331b255c7a1e679c2db6b37b0fb6d2a6eb65fca6959660944ac7251a304c9ae60a56c9f1acfab)
    (splitAt 130 (k 5 9 0x25789f9666bb61bf8c2ea6817aa32599d2bd15079fa60bab1c81616a1cb)
    (k 6 9 0x6a5e856bdee58ad2a75710f2ccf32e5916cb3f7b932bdfacb26893647353e77292fb2acd79cf3d49175e9cb84d6dc2ec9ee72b9e636b9654f269530b64b0ead79bd3)))
    (splitAt 76 (k 5 7 0x51a55d7bea546951575e6f4d4a36e12f725aa4959575003)
    (splitAt 130 (k 6 11 0x11b7efde46d5e6036a8a3adbc7c2d72b46cdad4d1315aa19984bcca9f65892961f65cf5034d97efd67d5da7f961fb8de425e93afe3ab86cbf0cf154d16cf3af0c2a7034d8ac6622833fad2b)
    (k 5 7 0xb4da5889582b1059d5a2d39a3cd420d5602c967354659560b34afeb))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p60 : Impossible (0x40004800200100000000000000000000, 0x1069555541000000000000000000000) :=
  (splitAt 124 (splitAt 82 (k 5 8 0x4659bc6636d338aa024618e78a08248ca966ce55492b)
    (splitAt 85 (k 5 11 0x52dbaf1476eab68b89a8b61883c3b3a2327b9128a550ea8617257665598d0e7990143cb)
    (splitAt 91 (k 5 7 0x128022e0c2687f5c257825b97bd2806a541cb)
    (k 6 11 0x87e8aff201a2ce173f926ce1227aa244ae2bac89e1b5c807eb6d2ccc36e33526e9a1b568aa5414845d66a91b3254ac36a9752128be1325aad01d072ef6a90042687f5813))))
    (splitAt 112 (k 7 12 0xa5eefcb84e0909132bff224025adfabaf54d16fd0967ce1f0035f9d50c9d28204e8a56a864e5406d532acd9ea6a897c26abbf00609ce3978e5e2ff5ea5c9f9ca645538acc9e58a5ef1db8415ee66f6ad8b14c97814853f3a54a0a9af6b)
    (splitAt 136 (k 6 11 0x72950974db74a6ac59e675354a1c94e7c3f3ea46f5f54c072b493f5bedaa715b0f72b35e94a2ba5aa495d2d7bde6912b9a912a870582fc254aaa7097a01f581305f9e3e82b)
    (k 7 10 0xe51c857d64a29527f7ce45ba255f262ffac2b85a82a161c13ed761700980e6b149292a56f5f5925af91aa7f27c9ab86e8f5c5629ba51c535dfab0db3ddc9492b61aad322dfb98afcb53d5c16ab7ea87501301d53))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p61 : Impossible (0x40004800000100000000000000000000, 0x1069555741000000000000000000000) :=
  (splitAt 99 (splitAt 124 (k 6 9 0xe4f972f9f2809b4ecf3353918c732f45f640949c98f95122d2554b7261d2d8252df1b920cab14ed4a6c3782aceb)
    (k 6 9 0xd5726aaaf35b9aa2105233f4c9e8b964f4414d04574bf780e51ca958da90b34c8f5644d604cf6a37a2c252d022ae3235c29ca5a9ca52579d6c301ac252579d604ccb))
    (splitAt 97 (k 6 8 0x8c809a8029ab34edeb4898ceb3572f93c5f79d2b3c9fbdd86372e41a76f9ca322b5a6dbf47ddd8633ae4b)
    (k 6 12 0x13509243972cd506098bc2980d029ae46959a1d654b8550066a55972c954bc351d4a5cb31c7714d093b90533592e0b)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p62 : Impossible (0x40004800004000000000000000000000, 0x1069555541100000000000000000000) :=
  (splitAt 112 (splitAt 93 (splitAt 64 (k 5 8 0x4a5495cf1999ac46f5790918c92bdec8144912febd4b143f463b5bf5e5d53)
    (k 6 11 0x6a657cba501aa5bd6cd69b5ce6b0b74fde3cee6b515e7ca5f2cc9e38ad76cabd11399b5de6bc397b5cae13a4cb9530d16a94a7c7843c72e1facc739b63900dc2d8b))
    (k 6 13 0x63d5e424da01b471a72b68ee7a9417a96bceaa6fd0139604ee98a3b80d449d6c489a5ae59d7d01325be2eb92f535cc2f074e597c15d053))
    (splitAt 116 (k 5 8 0x46a2d03d99f572806252dd495f1cc09a2d0015545662902550d9a56390a02ec98f0b)
    (splitAt 76 (k 5 7 0x41a837eb41a03a9a14d5f0e5b59b731c0d0a7295e6cd0b)
    (splitAt 124 (splitAt 72 (k 5 9 0x357c466cb136867863ab30a764940bd73254adcb)
    (k 6 9 0x166a0d20d80dae6499e64aa402a9a0d9256210f02be512f54842969f5d2d53c1925ba51275ab28bc550d988d2556e6cae75472d2b))
    (k 2 3 0x212077a)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p63 : Impossible (0x40004800000000000000000000000000, 0x1069555545100000000000000000000) :=
  (splitAt 128 (k 7 13 0x3531780d3247c645a8d62cc6c173b4b68b0ab68068518bdc9702bc57400b44f97759cd029a026035f909ae64942e1f670f9af533465ce62f258a1230f1166d093544915b9603452ccfa92bf1ab34c816af979c18492a02ccb021b3)
    (splitAt 116 (splitAt 97 (k 5 6 0x94a24eb6a0cea5ab92ff6a9597619f495e12b3)
    (splitAt 93 (k 6 10 0xd5c94957ab49ca5c8cb01b5cf53e29349867f5e389d26b9c5e768c6cd546b9312eadcb44ef52d2b4499dcf848b759a64e7b0fa31e3301aa44cc79c271bc2dd66549049e22c3af0b)
    (k 5 7 0x8cee589c64969d7b90af24c4d8b81b2403429c1789cc8f772f0aeb)))
    (splitAt 112 (splitAt 93 (k 6 11 0x53f7925c8c70b6190b7eb553bed225ea7abcb31a572b616bd3a83c31e16635aa2f14991e90276b96c049c6d4cb0e998a76f74b572464367ab04124f332e58f748b494522999a57e3)
    (k 6 11 0x1c837c247c6c5ceb55cbdcc9f9403639b1729920a4174bc4a51992c2975a25af63d8625affaf12d780d1201316c0abc4f2c33cb1614a2d72790a6d6759b3))
    (splitAt 124 (splitAt 72 (k 5 11 0x2c8178cdd7134c854a5ff8e9be7e4494ac56c93964a2461ab3)
    (splitAt 64 (k 6 9 0x233ab44c336e1b63875299272c09ca64a0b95a2123a7c4f32575be333fb33d54a2970b45375079e1cb6dbf529eadd6b97e5ab3)
    (k 7 10 0x89606dee906a9e5972d59925cf89be4c356f7489d791b3667b936f8b0d5ba173b506b9796adee879ea9b7e22940d01a04e08669d75156bd3f06cd99a0d5c811cb449b7066141e779f06dcaf42c0b)))
    (k 4 8 0x2f339ba82601462604ec951b3)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p64 : Impossible (0x40010800204000000000000000000000, 0x106d555541000000000000000000000) :=
  (splitAt 124 (splitAt 130 (k 5 6 0x21c4c361b22709d15e6461aadf2a5be464ce9cb)
    (k 6 14 0x3986e6b7abf6f3352719ba89b7481951d875947df6806f1ea0fbdd1935e74b5c89c63bd32d4e28d56f940166a5ea4fbf9164fbdd40cc815e8d45c98b11809cc4b))
    (splitAt 89 (splitAt 130 (k 5 9 0xe54425e80b69abc2a393abc709b61711807c27c6b4cf3549a1da23f185d2e37e203dcb)
    (k 6 11 0x176b96262fa5b35c952d9a724e6a39cba62ae85c466134b900abc68b9c81fe2a864eeb9da078515f2bb981b4f581233f28e779bcbb3bccd15723519ed0b3))
    (splitAt 109 (k 7 10 0xcaf5740232034c98a997b4df172b77d28914709f77da64d87b37c3d615c30a733c89f0138f5f24d69932e5d66b44f3ef29424e09193619244806c4e726461634491864baf9448f9acd6a3d052734499213e70a3301953)
    (splitAt 129 (k 6 11 0x52a300e0a31aa39822cd43d6e6c858a19681118037a2a6392cb577ce2f33e79a2e40fad4ad3a61245b953d25615a64589901b13)
    (k 6 9 0x13200f3c5a64015306c82bdc81e143903ca9d2f8c56e36464f1d33d1af47a4ae06394bdd699299b9924ac2b4ca5ec4fcb)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p65 : Impossible (0x40010800004000000000000000000000, 0x106d555741000000000000000000000) :=
  (splitAt 105 (splitAt 97 (k 5 8 0x22513f7d11e5cb5a6aaa7d4d72e480356981153d49551396d073)
    (splitAt 95 (k 5 8 0x625eb912d81348824dd3c45c2a1a719f4f1e55b16ab5af25f395703)
    (k 6 10 0x19915157e7d4c06c9fd5f5e22055f9fd573aa2ad01b47ba7b92a62c96b95b14bcbe501c5d5ea956d7e394ed12596d1feb65663f14a29b963b512036ac9468ca8dd8b11caca42b3ae0b)))
    (splitAt 87 (k 6 11 0x96b978927ac48939c58a648f9a855b2b54b22ae544674e403cbc164a2954896c6aeeb)
    (k 6 12 0xd680b25005f12e4aaf5f9aa30f8989e24eb1197eac25a9cb49c258bd10861a8d7acd5cfa210a302699ba781ae134499862a3d132e5c62669a024625023bae4b)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p66 : Impossible (0x40010808000000000000000000000000, 0x106d555545000000000000000000000) :=
  (splitAt 80 (k 6 11 0xf224e21eef16d03339bf354899e3048336401704e769329528c405a9339be395e23a6298033523add2fceaff5e186c37129005c2645231ab3)
    (splitAt 68 (k 6 10 0x1531a5798d2e664727b972e21399e4eb7821e954199f374a377665ec1ab56d0dbce814d4a39fcd85b04e48d20cc280952eeb)
    (splitAt 76 (k 5 8 0x266830e6d330a4cd065314899f26ea0657d922153029b54335ad795e45779cd4e3918723)
    (splitAt 60 (k 6 14 0x134690dd67c0a42ecc97924cfebdcb5eecbbe09aeda0a4e76892d54899d16236c40e4b1caf714893ee14ceb722595a3cfe8961983c5472a62365ac7c4c8143e7398a22325d723)
    (k 5 10 0x34dea139d04fb003788e5d38f5f59ad7a01d4e52147a3d004e09e6b6066325b1212b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p67 : Impossible (0x40010800000000000000000000000000, 0x106d55d545000000000000000000000) :=
  (splitAt 95 (splitAt 93 (k 6 9 0x373e5f5992bfc8b9b281fe26a49198ed31a5c65466c00bf9a14f1c572abb4c6bd762c0b81c264f28063)
    (k 6 10 0x196c3562c7c13a5c2f895557c6a5d2b0a3c0d226063f1b14f3cb84515927ea04ed022e6c58534ca1e0a14ec0b28e73533e31a72351bb16624b))
    (splitAt 93 (splitAt 124 (k 5 8 0x1769e70a6b81a294e7348a7712c79aedea4e1ad867346b607e3e49d3e814ae668f186a3)
    (splitAt 68 (k 7 12 0x9af472dcf97397216f64c00757699230526a0a40c1511598d1dbd4e7a305980d01aed51b160bd5a6c828f5078a61d334cb0d2126c8a9340314a8de817a7a4f305cbcdaf47a00ccd2b)
    (splitAt 76 (k 5 8 0x14b015a4c609cc7b2e5af0a1258f4a166f4ff203a516233c8769936b4da245282456a3)
    (k 6 9 0x84e12a8f7e270b58a442d81c2d838f3557bde8012bea70909b194ad8453f3e4c5ff5a8f36bd2101aed1e7c9163d70185da518134b9f4e4dae13ef15a8e6b))))
    (splitAt 91 (k 6 9 0x2443922589a26680184968952254a5063542978ce9c24491b70b55e4b0c19a91d7f984e5e1452f1b96d3428a5e750cb4311c73)
    (k 7 12 0x276bb3ce49da3af570b123904d16f25a2a425501c11f26c8afee97a73b44895ba489b0f1a6776b1156998ac88eb15af49af4a578dcb0a6293ee4b6592d4e6027200f9b7f8e73b415e49f3b5278b360c5b13))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p68 : Impossible (0x40000800000000000000000000000000, 0x107d555541000000000000000000000) :=
  (splitAt 99 (k 6 8 0x2e4c9aa97a801ee64a327432ec331b29263980026ca07a52b71ca51d6748ad56810d22a068002623)
    (splitAt 97 (k 6 10 0x46deae516ef4c2eb0b26ed05a3a16ec12ba5a251925af84e11d74423594e9870abcc9d75bc471cf945bb08e2256a3bb002cf695f1dcb7b4b6f98b34ac321c0ced1d3dce1e6351ab3)
    (splitAt 95 (k 6 10 0x206b90801a41baf39ba4c0be520d69d274b7af26df8c1448b040056f1c02d99fa40e7956ee51580d120d22846e35c8c6a351abdc0fa5a030a3cf918f0b)
    (splitAt 103 (k 5 8 0x96f025a03160579205cf19ad4840a705ca6a8979ae160272b798802ccd70f0c817c5ab3)
    (splitAt 93 (splitAt 80 (k 6 10 0x19685e8de13b4c4148902c59ee44b85f8af702e2b65b5401b2788296f7cc561354fc20bc098b119ad7208e51260463)
    (splitAt 64 (k 6 10 0x15aa52d44d0e8a3163319b8425c66d0f014cb9a4e36c00c8970a3f3aa3d31672b84d4047b4af6a0082c4473a5bd45b56ba5a2de0603718a515c64c6c3)
    (k 6 11 0x59a00c23a5fa82b462fb583d0ca150598658a808d9bc6d63c73ab02f54cf0340415f1808ed454c00c0bb4bd735e1800af0b)))
    (k 6 10 0x2cd020a55a237399f147d6237a94353ccc042eca140e654726abb42cc968d18b691f2c06b92bd7264cf9e423))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p69 : Impossible (0x1000010804200000000000000000000000, 0x41069141041000000000000000000000) :=
  (splitAt 124 (k 7 12 0x1b680f5ba016500f6bb35585baf64ec37a38553c0a174679cadb6b9ea483a1dfaa9f2951a2a8cac66b92050434cc5029bb309937484f009e90229052fd418054451ea3cdcb7e70b3c53b2a96804b)
    (splitAt 138 (k 5 7 0x2cf1282cb0cd20341bb5a74292a2c11cb9283670c568a821a33)
    (splitAt 145 (k 6 11 0x149b3f6896df30b99117ab35b85cb8248cf5528ca834212a2d944643474f242485391246620d9c2692e08e2b)
    (splitAt 110 (k 5 10 0x1c964d2a4d527ad745e3a593f0b2ce1e0c14ed093a8a5a8c8bbd501cb)
    (k 6 10 0x58d4629d85d6e45345e28e135afb25565a0d2115b48cf8b6534a73349f301a03ec964097cc2f5bb349063df1abd9d96fb506a17a28b0cc0f6ea9815bb467e3)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p70 : Impossible (0x1000000804200001000000000000000000, 0x41079141041000000000000000000000) :=
  (splitAt 118 (k 6 10 0x293a00a0698d50476e65fb05e894828e3924d15f9d92e6d942f2853a3e2df6a88bcd941948684ed428f483436c57c5ba681051873ec965ab20e3)
    (k 7 13 0x15201148f0b41bbc57169b48f1540f9c2d04da47a054cc84a6cda12c06fb6cb5503c87d1548d09ad3cdbe3502851586409d2d169c8815c86e30509bb82a3cba5422ac8e9b76848b4079282e15fbea81f8aeb4609730e2145763))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p71 : Impossible (0x1000000804200000000000000000000000, 0x41079141041001000000000000000000) :=
  (splitAt 92 (k 6 9 0x5b75204009942dc68b9c3bfabd097eb3c42f28c6393119b271ca64f3a8be991b68684f466939b437a34816e9a0078314623)
    (splitAt 68 (splitAt 106 (k 5 7 0xb5ae7f592d2882d59854b51e6e592c50f056d8c0b)
    (splitAt 110 (k 5 8 0x24d012b486a52963d2b0c24962b7a940ad72e0bca31a6732c73618d0b)
    (k 6 11 0xa2dea1e20c150fcc18e613ca49a7de3885c2ee58e4415ae5c082f2909b2d0e8107e1112a039a4d42e2b948ad33a0d06c510538a479bf3ca148f7ca0e609730da6c9e2921763)))
    (splitAt 80 (splitAt 118 (splitAt 66 (k 5 6 0x1aa315891f3add8f4314ce43824cb697eba0e50c0b)
    (k 7 10 0x2bfa000b92c166a8114b992a16e90e6c3462f79bc4603824cb6872860592bd186c90b9b04610eb69adb305b95ba506591e2014e24c09321400bc264a0790b2304607325ccbe68605faf110cb9833))
    (splitAt 122 (k 5 8 0x4c109499d068a6720fcc121cc5247005cef691d0b)
    (splitAt 124 (k 6 11 0x10808be09ef34bdea463b8c856d86e81142e436496586e39e6e943a284e28b36c7c91c89c29b371833f540297ad8e04a583a90115be409c32982c38818641cb)
    (k 5 9 0x9362f4651e84ccb57426480d924421f641056b82c859639004109c2d16e3))))
    (splitAt 118 (k 6 10 0xc4e5e09256104090e60cdab14ad092c6235e6c1337eae410e164f39ead4b257bc0270947b7313802799ad52d0b)
    (splitAt 122 (k 6 11 0x2ab93f20812e688735a24950012603748e92a603479f518c0680d2a71b5cbab1cc8c877b5490b)
    (k 6 10 0x11a1c7ced37246896a1cb9457991ca93915321d045bf500845f234265b56b01b1b5cf726aa4103a5cb2a68ae443ab55bb5943ce1504521663))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p72 : Impossible (0x1000000c00300000000000000000000000, 0x41069145041000000000000000000000) :=
  (splitAt 70 (k 5 7 0x3543e42512a02dac362067aa85c7ba54852dd3b42a635db4c1e303a8af0b)
    (splitAt 140 (k 5 11 0x213b484d1178d4dc272020b2cca5425c60b579e5034e20426b36f6a570906623)
    (splitAt 154 (k 6 8 0x8945cdaf4a18b365bd5474e629dadba4ff282d2237a66badc4273c2d102ada2349bd1393cd26ed202715539359ad426614b)
    (splitAt 133 (k 5 8 0x5a4eff249a9c71b596d10c5ae5166ba2454262287ea82d29cfabf535a234063)
    (splitAt 147 (k 6 10 0x5b2006d1662fa2d66e1fe1152d152b7398f72678a3e7908ec89259a66d7152b24e2a1b10b3)
    (k 6 11 0x5b68ac842298d124904896d62cd0965ebe7b108d15ce20c64b074134296211924fb8b109a25c6891216da1d96997398f29c13))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p73 : Impossible (0x1000000800300000000000000000000000, 0x41069545041000000000000000000000) :=
  (splitAt 110 (splitAt 118 (k 5 10 0x59a81e9ca8baed52001668a14d38a114ebfe5e9000d0b)
    (splitAt 124 (k 6 9 0xe648b2a5c16cb78e296caf5b907301b8494832c966cb63912c73f5d18af588df3464b52d0b)
    (splitAt 136 (k 5 10 0x19620ca9ea731ad5df22b5ca05bd89d6d4a53d6f124254f5be2b61a652f53c098a6522cdeb)
    (k 6 7 0xcca87a1db152916695b5745ec8b149bd7d6cb37a325a045eac33e4c7659be2b1da8059a5603))))
    (splitAt 116 (splitAt 78 (k 4 5 0x146e1ef8058b8a55e2ad603)
    (k 6 10 0x126a382999ad6a5d3c50281e2b573a12d4a3a605bf68d803419edc49d16b3c9b381aa044b56f80c350a4cf6c03620eebbbc009c0542730b45029cade54c39e74b234a9860ce8623))
    (splitAt 136 (k 6 8 0xd5023a1e40619039d0998283457a657a01858e4388019a9365a9c457ac052811822bd60cf17161e1743)
    (splitAt 86 (k 5 8 0x3daa4a0007340035794145551ab580d318b3)
    (splitAt 101 (k 5 8 0x139aa7526e9925a403560582f8e5e2b281743)
    (splitAt 141 (k 4 5 0x250206801e14c93016a80b3)
    (k 7 11 0x45b85145eda1eed6bc0af873549d2df009cb3cd0cd68b2d2e5d07e725a38008593dcf33dc18f58e478a2d3007bd9372ed29c3ca85e6a4ef28e04e6145074cd6a80a4b7c5be4137a02a1873)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p74 : Impossible (0x1000004800200100040000000000000000, 0x41069145141000000000000000000000) :=
  (splitAt 64 (k 6 11 0xb22c0dab94a6f366a09c93132ccd791486ac4cb3b460cbf20264a64925bcc416b369b99e3a0c913c630f1304c617e1da2453b1da243b6474ccd7c6f908e890974fb6f1112081ce2b)
    (splitAt 70 (k 4 6 0x52b7d92e68bb9a448bf799658e442cb9663)
    (k 7 11 0x13b64860322b639249231b0c131078ed925bcb26361e93648a58660cb649ac1f6cc960f22799953a2de551c42c331c0cc161c119930f5980df21a4cba9ed1a4cad8447249ac38ad17231b1293)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p75 : Impossible (0x1000004800200100000000000000000000, 0x41069145141000040000000000000000) :=
  (splitAt 78 (k 7 12 0xa433451495e6d5be789482bda591625314f94169580c53444a7ada6f52508ce6d71e948b3689a281ce8959968afcb3acd4380cb2942b64f7ae13058966335e2425f223303cdf8c903cd743)
    (splitAt 72 (k 6 12 0x2604190d74eb89746b21c88030db1941d8c36e54f32193216c907924f5b4d1501d5c245f2886898d498a8030c77c913288743)
    (splitAt 60 (splitAt 74 (k 5 7 0x3b7c97364991fb2d5055cd9287cd293d510c922d8112b)
    (k 6 12 0x1374e81b6a680ce845b0db63358222072699244019d2c4f351b057b48694836491c99d2db714fad82e43226c3648b70f62ca1279b24b749210e9a563b40bda90cd9a93))
    (splitAt 48 (splitAt 74 (k 6 12 0x59ad4f504466b9a5f2fca9a85b0d12e74ce0905c2d83e06b570369bb0c89d2c16576aa5de879a4d1042c96b6eb80e6b)
    (k 6 10 0x2a6b0dcbd0581246c78c875340f635202c11e79933bdbc37a88a433003b0f5ce69bf53691fa8ad8876817367a91db65bb0430dac731a93))
    (splitAt 74 (k 6 10 0x42d2ca1655d335160732ca158d86c9654143391a1cfbd2f7aca659ca1e214d0ed019d31cc9f3523)
    (k 7 10 0x348a789f87bc7231b14b1297263d513460856c56a5cb2f5f5306685244b9a67a4b7aeb3598ac0511a5a680f68e49ad49a5659402922e6c8cadf27b0d4998e124c9a3a06da2b1b272a680643))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p76 : Impossible (0x1000004800600000000000000000000000, 0x41069145141100000000000000000000) :=
  (splitAt 72 (splitAt 89 (k 4 6 0x315a2eea7e512a5e83)
    (splitAt 85 (k 6 9 0xb59a50b5f198d0e7f9e3f197c52e76cd3c50d1866136c5bcbf719c668315a22bdd26045145196f912f1ce72b5913)
    (k 7 12 0x29305ef96aa58ced44593152bf09e4dc24e333670d80c8eeed2dca1ddaad7965cc6baa5412b068b298a77d6fe38c9d3d1c25b8224bdf253199e78cc89da5b8879264d312cb49379a3d76a624513525332d1d674f0322053)))
    (splitAt 68 (k 6 11 0xa4a01daf4e72e5d091ca73780ec5ad4e565e987934c907a3c428c326b33ea450bcc98f56f51926a2a88cb649de1b429e6508c391a96693bd0033)
    (k 7 13 0x19295dea528334d1cd2831c9de65833c608b54212bd6a08a7f7b54a19ca78675ded5261a304d42466e39d52d070aedb260b40fa149053cd86a03a52d29c274d0bb54b3bd28c2528332d2b)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p77 : Impossible (0x1000004800200000000000000000000000, 0x41069145541100000000000000000000) :=
  (splitAt 86 (splitAt 112 (k 6 11 0xadf00bd30b720db99c2d1b96d7a910e4b37478d17203bd343d61624c96b918c72cddc806e16c5a26cb89291e9a217a68c2c76e5076b335212446a5ced6007526872d2b)
    (splitAt 116 (k 5 9 0x4a69ead06a1fd5e349a0342a5d9a2a7a162c548136b4ada6d04a03ba682568f0b)
    (splitAt 72 (k 6 10 0x9506d0d67694ac0f697ae12e46c254a7a6198cd45be640e85e552bd58c47994cd108367937c3ad6a72cc7191023728e5e0c7d424ea689e4bdf2867b7cb8ac135da94c5598f5a57a3)
    (k 5 6 0x152a91ef3cf33244452dc9522b53f60a5aa405a44b72d2b))))
    (splitAt 112 (k 5 7 0x3a4d8c40b76ff24aed20216a50928beada6804e59191d863)
    (splitAt 72 (k 6 10 0x42453d4ea3142d394d475ab953cd2b2ad162497c6291a879c271bb5253d9bb347863d54adeb)
    (k 6 11 0x11b64225480188a365b954f3a5166318894e092b64a252b35bd7d0a4a56a4d88c079a26849d1337a57e31cb30790c3e544f3225b5e6449d9a5663))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p78 : Impossible (0x1000000c00210000000000000000000000, 0x4106d145141000000000000000000000) :=
  (splitAt 74 (splitAt 78 (k 5 10 0x5cf159ee88299759b6ef79ac379bc58f375bc7a5382)
    (splitAt 66 (k 6 10 0x23641f7ba2fc99164b349a2398013855fe440f3a5e22dbc5e059dd595a80e09a6dda6a002de0b)
    (k 7 13 0x154748dcf898908eb78f1dac5a13c9d2df348c5c5675da1c42621f22dc04d704ed25ff42313ade2c79c156d923cd9670bac4055be7c4ad8e690924827bb4af5d23129c116d92133c4b04e08f0b)))
    (splitAt 94 (splitAt 77 (k 3 5 0x312e52a2dd38030b)
    (k 6 11 0x52816123e515342c9668b4a87340513b3895a61a200e6b90559e5c8f33ddcac7c953dca6be1a6d95e3ec684c4810b3826b3418e5844c39a09c2fc680cb))
    (splitAt 64 (k 6 9 0xfcb915101260685c06f1e89beec4bad126c01cd62b5cf24a0d66a2dbe6c4f2818b3c4c961253cb8cd83df3753e79623)
    (splitAt 89 (k 6 9 0x9552131e6a03ca93acb5e4cd99a2e6466c0ec6aa84cc819da7697c002a8402d549ba3c11f16c364b52cb6d832ebed3610864bcc76916dcb)
    (splitAt 109 (k 6 10 0x5db4b244452d122ea4d66a9016aaf5f0b2cde686c90b302cb6c91ab26729c2061376a324b6a9fc381f8ff334459cb)
    (k 7 11 0x22931caf2bcc16f5767bccd6097c897d42cf5367a2c488c1bb0d8293d4bb4f95f248d5058911e17034da07912b32584d9bdf6f8224d109d811c596d02c2f04c6ad6693079342da64bceb3d5d648b6e59b3))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p79 : Impossible (0x1000000c00200010000000000000000000, 0x4106d145151000000000000000000000) :=
  (splitAt 112 (k 5 10 0x350791cd81a2f812609a23663b4b2aa81e999831c9198e646c5ee60e63)
    (splitAt 70 (k 7 13 0xb0e89fc2166be70ea812b775e45693b3b9394bd701b17b4d62c4842c76a2cf1c2b374198d42e13459d811432a769b16ae5da6c0331e62b49881368972163c2e1684016f0b42c6b981404723)
    (splitAt 78 (k 6 11 0x4b7489520e69321283b1e24157b350133af906ccce9240930490e550ba266f9e695f0f934a6cc53d4f66883084048975fd4166c5d2e50b04996d11c714f177565798a166958f3)
    (splitAt 72 (k 5 8 0x94a920e2b528a45211964d8944cf5221068a43)
    (splitAt 66 (k 6 9 0x10b65b28aa40a9c64c65752756eb0483b508333d9ab920d930d683286235db35412bccb57210126cd74561d44723)
    (splitAt 42 (k 6 14 0x17690c9bc7962f20ed4b511a04521b33fce93b4b1ff98ac79da60f692663b4876911a57691162d5888723)
    (splitAt 60 (k 6 10 0x15458268a55a505787f9d488a1e934582e2b37d82af8333851da33459a0c42564a4d89ba4cd0081e64ab926723)
    (k 5 7 0x23ea4d103cd26c04dac04743756a4084f1c46a4ed26c62a09483c4c6a082643))))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p80 : Impossible (0x1000000c00200000000000000000000000, 0x4106d145151010000000000000000000) :=
  (splitAt 86 (splitAt 112 (k 5 8 0x12a942420c439357af18f279c2b37551233fd66a03c785ae513642c4adcb)
    (splitAt 116 (k 6 8 0xe94a5043dd24472a0cceb3b5c66e4a0de7885f8c95c9280dee92b5555167c574c0f6e536f3600f0b)
    (k 7 13 0xd4be54c01e3201878a7701e199c5d2b70aaeb44a9b80cf57ef663d6c93e5914fc980de96f9c5a0d3db079510d87ab4387475d98f5a139cfad0e50ee28dc7cf9659819292dd7a913c07b58b31cf112a13530d545988f0b)))
    (splitAt 94 (splitAt 72 (k 6 9 0x19b2731bc4c08894b1a3e439b05c12d3c494e86099da44b1836791eb66967902cc298294c99a2d2db620b2a049967360f3272d29e3)
    (splitAt 112 (k 5 7 0x1daf439a2b24ac180972e32c7d583b33759a72c19e3)
    (k 6 10 0x3ad00a3a9d704947564a5006e59285209f2554761c25cb066c960cdc190972f182413d581cb964b3544a5c8fc623601a6c663)))
    (splitAt 112 (k 5 9 0x1d28dec814bc49b7820c9a713531735a2d4bc49e46c2c8b746491a9e98b9198)
    (splitAt 116 (k 6 9 0x172cc91e192ebd4526c441ac3a5822a63d0c79a0da04a03c2d13c765a2dc19c149df1888944cb7e13ce1dbd29c100d2b)
    (k 6 12 0x213422b92c14967c16eeb42c68d1d0b8e69b8912a849c944b1660911de657abc56492a006cc53d403c09375b0543b1e160a5f474da291e6c9a1d8c14e15714831e8058fc663)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p81 : Impossible (0x1000010800200000000000000000000000, 0x4106d545141000000000000000000000) :=
  (splitAt 94 (splitAt 138 (k 5 8 0x12ab95baf9e42882d56429685f990a04b)
    (splitAt 146 (k 5 8 0x8af7fe57261460cff27368946eb78f62921841e1609c0eb8741f1e09926614b)
    (splitAt 154 (k 6 12 0x84acd9bd0b2826a0f8f59b37a062d473dd95d6f1f6962e4883526172b5cb9583e2f8a2e1c809b3416309ad4b)
    (k 6 11 0x76b2a14aa89ad000dc137a825a839e6abc1e6a91720cfc25289ad03d3b272b952a5cf824d91a4db25adf1a4db27b301ac1287565db9cd66b60f2b64c420d4b))))
    (splitAt 86 (splitAt 146 (k 6 11 0x373b4b5bd514926274b246409b14f8b5bdd6f161f04ea7db14f1325a3769b87c975516c5b6dfa09adc16e9c9e6a463)
    (splitAt 130 (splitAt 124 (k 3 5 0x9692d92a2f619cb)
    (k 6 11 0x332e7e6519e7c4f8c2e16a2f4e27aea6a5a2dea72d6bdcc96e7cbb4ed6c5db8892cf96d397e34af16e1f99f1e678b1273946f397a6953b52fea72d8b))
    (k 6 11 0x63b449cc5179f506d72dae5449a500d62da6a9e63957a7da9c7a765c76a930ced0b934bcc328c9a52cd6af7c2e6381aed65526b95ef64ca9e684a356f4a1229623)))
    (k 6 8 0x45a6173b4b4d9173d1aa4523a4d70335659a72c06caaac474266f58975a2457d54981a9623)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p82 : Impossible (0x1000100800600000001000000000000000, 0x4107d545141000000000000000000000) :=
  (splitAt 80 (k 6 11 0x1d54bbd1ab9adb2d8885a1c34a731143c9ae5e2560bae4f99b1096fbe4c10d884c4db0d6e08c07696e41705b742ac1688e1d8cb6b710ba84b)
    (splitAt 136 (k 5 6 0x16a250b7364a7394d012b0c32da7c827265996d6e41603)
    (splitAt 64 (k 5 8 0x6a0159e6f41552c568613458dce025eaa066e2186c143364b9603)
    (k 7 12 0x9adc3ee843601c06d8c48196f0c620a4130948ad0ca9e93860271b68904d3630e4954139654c06a35b84a80a988da8b96e450b7210af056b41b04c06c16e4d9980d52eeaa58ad0c2689763ab))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p83 : Impossible (0x1000100800600000000000000000000000, 0x4107d545141000001000000000000000) :=
  (splitAt 66 (splitAt 85 (k 5 8 0x44d3e71f240e212f6f91692b349f75bcc6b500157e3)
    (splitAt 64 (k 6 9 0x316a230069d251b980dc023864a81c9aa83864a947a7ab43498b385a443a86702da94f8f45c6603)
    (k 7 13 0x6b4f9c3550390b30da54662100d36e338a36c87a60972c0b2db6c46013911186a12287ce49737581ba9f119e341cbe4913e2f13ee0186f135111cb8734d721c61a05e28de07169b5cb16783)))
    (splitAt 78 (splitAt 130 (k 6 10 0x4ab27ceccda6bf366cf78670b784f78226d8942df09482a1a561b684d12b0633608fb9b31426a3)
    (k 6 10 0xea13539a9dd54804197aea359a95f8b278a2a95b253821474319af5d398bc3c785a529c13714625da6f6a9db9b2de187155195763))
    (splitAt 42 (splitAt 80 (k 6 10 0x35b8b65d52679666935c8849cec9c2d0e27286134a8596962c2697189825b982d46e5c0e6bce46970af5e62d5e37305a85d8d36c13d9935b982d321f7626c358b49adc2a42603)
    (k 6 9 0xf36f8f34af5a61b0d1664c0da9452633680b765b41868bd3d560bdec9c325c4e0e09d52875e25b8846180d2b75755ef638b84e0a1605982de2624200c0b))
    (splitAt 80 (k 6 12 0x246b714bd00c866083b597526f9a1b53b1abb5b9af334a30d39cd722cdb82596d7a677e49733658c26c1719ac47dad4f66dcb266c4200d72b7c1325e99cd16ad4ac168ce560f5a61a73)
    (k 6 11 0x95a10d82512b0335e9b73e2e5409548b292c393848178d2709a1e009e98b3b4f12732525e24ac16a13880b4da9797118f4f180c941f2eb40c16959ad22cc92a01bd3c6c3)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p84 : Impossible (0x1000100800200000000000000000000000, 0x4107d545541000000000000000000000) :=
  (splitAt 86 (splitAt 130 (k 6 14 0x3da57a1257140874cb2c4d46f171c25ac78202c0958ae59933da7c2ad46c160426b59e497060b488e48c82c169172e23009ed6cb0972f09a826d17a0bb52b0b84b97830262d1021b3)
    (splitAt 142 (k 6 15 0x3cf5e4a0dc090b45722cc090495ded0629711e1c948e80494243cb1762cd8a384c25c98b3640a183)
    (k 6 9 0x10692a375e2245ba330703c5297b9ad5bf6988d8859d394d002255dbc14b724ad545bd842c2d469d16fb5819b019e261274d6f84b170262d4623)))
    (splitAt 78 (k 6 8 0x252c79b00e45f49a2315a4a4100d2b15b10b6e8b7a520807435c9b12b8ea352984de3ad70503)
    (k 6 10 0x49a33499e8d722705bc0d18bcd84dcd6d0ed303b19ad35a2c8e065873cc109ac139e164a4accc33012a86164ce13098ae95401316198aba532c072860b6f8040b4f8c381a9623)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p85 : Impossible (0x1010000800600000000000000000000000, 0x4117d545141000000000000000000000) :=
  (splitAt 80 (k 6 10 0x30d84e8216bb58e64b0592b240689b04bb0cccb68b04f000d0b1e16934e9498201b26c73ced4e689707871cb)
    (splitAt 68 (k 5 10 0x3e508abd11022b53ccc1f948006db50f4074d921c81a292d7e7b401af41cd06a1763)
    (k 6 9 0x6a44a181e6d6621753958c1ea4241c2737aa101d8c0686d8261830050cf68912f558f520341e1749072f120e2150e86877072b450bb1aed00a7da8344c12a60cd0783)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p86 : Impossible (0x1000000800600000000000000000000000, 0x5117d545141000000000000000000000) :=
  (splitAt 122 (splitAt 76 (splitAt 78 (k 4 7 0x136830af056b25a241c7ae0b33e3)
    (splitAt 72 (k 5 7 0x668e4185c2bdc0fc8318903d5b381b8ce206113)
    (k 6 9 0x2d6fd12a9cb9dad7ad468b0a9eacbbd380ea01c92272a39ce0f520fdea3c085cf35da81c9d42bf485aa953821c98f4c186509047ccf351833)))
    (splitAt 88 (k 6 10 0x312c1421e99bae9f1b9804c9f039b2b283305a07c2d0bfc837c212c89cab5f40e689ee5e56399c871476945c9c3c300f585ce5068737be721c51b330cb1de942af1619120e11306683)
    (splitAt 80 (k 6 12 0x40d14db7608583141c044b59b3dde90b227f99af3991ad45ec348943adbe0073c7c972d8ccee6c5f41cb82c16880e1a43945c3d5dad7e21170480683)
    (k 6 12 0x232b4268c742e54524cd3680a1b1dc81a094e0b19ae4290029e000b9e285890718644f28738b704033a039a2d968338757a95e6a5b964df884245c01a0f0f))))
    (splitAt 80 (k 6 11 0xf93487149b6d5da9c422a603348150ce9c1148b22d0e21c09e9a2d52679a1b33adaa5eb6d0c00255d0b11bc00e4590785b25cb)
    (splitAt 76 (k 6 9 0xab29e1830b6e2f1ca8bcec8f4f324c01c0d06ef45e12d11bc01980d066b404a788f4d54a81c06743)
    (k 7 12 0x1294419c099a24dd4f91ca4b6c37a65d12905a22c06073ca42a1ca57874a07b68033dcc3026953019ed03f0d06eb21eb92d4a133a4f2439d0d08f6d011af4da6950060f1f840cc13a70d0783))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p87 : Impossible (0x1000000800200000000000000000000000, 0x4117d545541000000000000000000000) :=
  (splitAt 74 (k 7 12 0x22a3010bb1716f3cdb6a1c51dd6cd29cc122fc54942e2ce65b43bb0c73c487a21cf28d9a32d3945ce799a60b3bbe5868cb4dac53ea3e002e7c9c5ac1c9c0d4ba4c2d63f94b1281cc116416e5da4396982ed395daa0c142f0b)
    (splitAt 86 (k 7 12 0x3cd478ba4c1cc67b652c77231b4d443bd8e074ce734aa7b9616d319ae585e5814e472a5e15f369a0362dd418697ac83be7b051a9f6965cade9be45bbe689a11d369ac7ad00d2b44b81cb38285e51b3)
    (splitAt 62 (k 5 10 0x8b907742cc9d0b9c5e59ca0e171098b3602542578b5f88d376252d72a781703)
    (splitAt 78 (k 5 7 0x1e54b8f22132253031e68358ac6b94a00a3)
    (splitAt 66 (k 6 11 0x42d4a7cb1779f2ec5637ce541e9bc51e60ec5a55a98de9a3e4464fe2a6694c43cc8bb17a2b46299ce518c58676bbe42bf96c00256a3)
    (k 3 5 0x6990797a71b479a8))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p88 : Impossible (0x1010000a04000000000000000000000000, 0x41069141241000000000000000000000) :=
  (splitAt 76 (k 7 12 0x4d23e03af53a1add3c4c31515a6656f3b125da93745a9da90f1584908e79f256a094a44d182b75de409c494c1c95a88caf2f40ebb526ef52b446c30677351859420d62bc942673f52ad87614b)
    (splitAt 88 (k 7 10 0x1aac3426a96d58654f1a69494fe5aff4a9784e169b068fcc4a4bdcbed92ca63dd3a4c92908d0b0e52ca8d306944b804accc29d29b781f504e66bd7d4092c730eb219b5080cdb9ad5c0c19fa739ab2435b005b0352c8b)
    (splitAt 92 (k 5 9 0x1d934f1065948b9168452d86cb41a8299d4a4d204eaa4b)
    (splitAt 68 (k 6 8 0x4a46b9a54647ccf17a4b3750fcd55c124c99788c79c28870a14b3da591e2d3159e62ba35c6a5a16c3)
    (k 6 11 0x2c9d3de893bc850fb240368978cbdf25b0fb214ba3487373959110c2689e2a3cd0986b4e9244472cb0e799ed7e04d12f2f22238ab0c199a44fb95238df265deb63a96a3)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p89 : Impossible (0x1000000a04000000000000000000000000, 0x51069141241000000000000000000000) :=
  (splitAt 110 (k 5 7 0x26a9cf234c28690004c3450f5bc09e67c90f0da84435392a931ee8801623)
    (splitAt 118 (splitAt 117 (k 5 11 0xd56025e97090f492251851d6f1e142e7f4c0860b430f03a5ca41870da873a60059b3)
    (splitAt 145 (k 6 11 0x52e3f096ad38ae9de51864f2f73d5ee428496a41e1fc963a30b98334a8fd21378b02c864990ec325d286fb4b85370bc11703a1afce2c38adc57a41e168c9787e4b026f16059b3)
    (splitAt 75 (k 5 9 0x24697181a68ba486605d309993b9b43a888c3325ccf38580d9957295040bba33)
    (splitAt 152 (k 6 11 0x7339ebc80174332409419a8cd247a185c2a970aa7d094d564a4018a4a3c5408a43c2cbf65903f1679831170b8552fc64b492414fe30ac370b85d548b2e2964b492414685ad3)
    (k 5 9 0x7db2dcf8fb4b9adf2b41bf2519f5f31d992d51e93660ee9ce70864c170f03)))))
    (splitAt 122 (k 6 10 0x96813290e950f87a802239579902e0a449a2d229130b0221a16882d6a0da14c6847c2c06196502c2441990f6896c0eab)
    (k 6 13 0x10a8a30a8b5a2adf41148684e157ba0d4e6896a6cb70f550365bf555074e1085ba5e654c926cc52187349b875521559d324f162903a6b5ce48f008f2a42723))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p90 : Impossible (0x1000004a00000000000000000000000000, 0x41069145241000000000000000000000) :=
  (splitAt 92 (k 6 9 0x6aadf448c09a2787108c609ed42f103cd609d72ab2e13bcc604cd3654a8702426579d0f2828b219ed3acc9576534ca579d18e0b)
    (splitAt 94 (splitAt 76 (k 6 9 0x1095120c6809cccdfaec6635435f4425b33a5a22511833c44e07f4d8f0b25a849427a2f1214b)
    (splitAt 80 (k 6 9 0x1b9a215a2420333ae8a8b049e764f321ccca1e44d04158cb6837c209b04c368376aeb6b711945896c9523530d6a8266743)
    (k 7 11 0x117a414018c9ebd0836a9e141a412032c269529f23f1ae60902578a22790545dd4b0e2e496030460d3caea7a245a1a05089daf9caf6aa56007465174ac2cf2b6196401d4d66f43dc9114b11a0f0b)))
    (splitAt 80 (k 6 8 0x7a58228cd10a683558e674428659b315467a44f74c5519e5f54a4af3a25b02331c166b59f3b56a56fea11a0c2698f3c809a23619aa0db2f6a46ad675813)
    (k 6 9 0x6959a9581761043b6cac0178225b16411817d92502e23c2e32991a62b6545d5b26e91bf96136898bb1a57ce5d9817daccb))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p91 : Impossible (0x1000000a00100000000000000000000000, 0x4106d145241000000000000000000000) :=
  (splitAt 116 (k 6 9 0x2d38b00d3873a68384c373bd068f77133cd492bc1e29d355a558a74d068a8a55e25d99d28603)
    (k 6 10 0x55ee7412801925b82864007d348f13c1407879522ec723e8b86f38713c8b2acd3875074c8e63))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p92 : Impossible (0x1004000a00400000000000000000000000, 0x4106d145341000000000000000000000) :=
  (splitAt 76 (k 6 13 0xd3f792a8c334236a1389071b70869b13ac164acdd46234550ec6488c884b33507049b56947f5b57d9621a28a2c4bbbc5dbc1e942d3f1ea436c138a79b2ad31ce1723)
    (splitAt 80 (k 6 11 0x62448bf4d272b5c1110e62bd40ca104ba22e558683305a1cfbe8bea15bad067341385a970cc8f1da609a6d06ed59134db2036df3a1758ddf42f904e0b)
    (splitAt 68 (k 6 10 0x192cdfa91ea42c17d39591208e6d0767d12957448339aab5c9f5431168b44880342f0bd4b316923)
    (k 6 11 0x22c4948cbd67b5c884544a419cda1985cb00e1289e40d18116b91a6571952ec71a11345aa0b0752d5c6d2be8b05b2439a84d162d86b31ab8b11a0f0b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p93 : Impossible (0x1000000a00400000000000000000000000, 0x4506d145341000000000000000000000) :=
  (splitAt 124 (splitAt 134 (k 4 7 0x96be60bc6493a35edc8ca9e1cce6e5783)
    (splitAt 146 (k 6 11 0x1e4ca8be896a8e9b0d5215edb7e826a93e9adc36ff4c118cce8b8da74d464b418048a9740f2b5cf20cd4783)
    (k 5 8 0x2538a850474f1406534cb0a538365a65858289d0d269288cd30c3a6a31553c0153)))
    (splitAt 112 (splitAt 138 (k 5 9 0x48d32516e7c7437394a5c3448f2265412948e3375c4ba4c10944db229703)
    (splitAt 146 (k 6 9 0x26d906d91d1026965383e2f6984d52c3c8d227d1b28ba5ec8c39ca70e458b230dacabccd974a2db9826898b)
    (k 6 11 0x18a958487e0bb7c702cb8aa9f078a26e7008da3f3862b82060b05b4c57a3f391af3c515c2d980ca1b4d45a23860b5187c3209e078b945c820e48d4b)))
    (splitAt 118 (splitAt 80 (k 5 7 0xf255d69337094992d5e6736878b50ac315381d3)
    (splitAt 128 (k 4 6 0x179c1b922825e729527393cd541743)
    (splitAt 76 (k 5 6 0x1292ae0c254be194d7a59711acdf08068335acdd481943)
    (splitAt 88 (k 6 12 0x76d3e29f292a729e1ca6065b60f6c4617ffc351ed00a5e38b4a3aaf70185a0ff6e5e44bb50743)
    (k 6 8 0x6e54fe05464933c29f038ca9eea645a01a0d932962e5254e00283a1b270f062951e127b599a0eab)))))
    (k 5 7 0x3da4bc28b45a74a0241b6f94b43325129723))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p94 : Impossible (0x1000000a10000000000000000000000000, 0x4106d145741000000000000000000000) :=
  (splitAt 86 (splitAt 112 (k 4 6 0x253478012804ad4ec9eea423)
    (splitAt 118 (k 6 8 0x176b2af3b00154e992b973c8f72a64b83ea9e64b75c46f96b509c05481f503305831f417baad16030c943cb2500c18fe25ad4b)
    (k 6 8 0x1ad36f0ed7a9eae46d1e74a5e2a06cc1a13c5e3d8b938109ad64a02d3c79d71b506a16dca2e46e24d9a0ddacab34dd7da11b033a763)))
    (splitAt 130 (k 5 10 0x1190225a2326e7952f01e456992d7026a30d136782c46895862e530dc4b0743)
    (splitAt 122 (k 6 11 0x3cead065128448164cce6fa64b0af6993c098b5593e0b7acb304c07297e25cd8316a59640b92604f2266812930da0524a4d582e5011d6c315bae636a0416597e09012931743)
    (k 6 11 0xf6e091aa65b28102c141e4287acf2f41930a3526ca74cd4d672bcf0e54d73e4b5c345ac7e2ad72352c1566e5ea1a9872b5b6e5604c5e095b2c3a416b99c91437c1c852e8623))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p95 : Impossible (0x1000000a00000000000000000000000000, 0x4106d155741000000000000000000000) :=
  (splitAt 122 (k 5 7 0x44c0c4e8220b55bad891c2a23e09c01b3)
    (splitAt 86 (splitAt 112 (k 6 11 0x317af81b489bacada666e9e423b5aa4fb6b7703f1e67c85607b4dcc970f8ad4c4a8839a26960f75f160952379a09b45d267be108d8b)
    (splitAt 116 (k 7 10 0x1928b682960ed38781dadbdabcd92c4a4e120df0a864adc2a5d31296236483743d16a10173641257d98210a361b2575046cc19d30da4b5865c44911841774c47b7124ab4d56e178336603)
    (k 6 10 0x69bd4ab89b26f4c96da679af339b8403559236717e578f53ce1300199d3c4e150d15eef352bcbdc8b3cf00c18b5a69a077a50d93e5fc981140d4b)))
    (splitAt 118 (splitAt 74 (k 6 11 0xb05538b949224671b607495af043666a8c05a797c1053e21db97c1616d360650c280204d82ee94b)
    (splitAt 66 (k 6 11 0x1e6a9ee997832f05e65b6e984dbae4697119058d3b1a5c608cba04c8dce7538b88c82d8bedbc44529472a04d6b91a4b699eae538797cad318a0b81d24abd260663)
    (k 6 9 0x2b6813f10af6d2fdf964cf3353c64e16cc5e6eb3403750c9b26b8da0c819d35cad1845a7426125b80178749acd982c140deb)))
    (k 6 11 0x15acdf0a92f4e6e7b5c9a96c909a25c328e03051648d0e0138295a245ddb97476190dbf660a469b3a180e6b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p96 : Impossible (0x100000080c000001000000000000000000, 0x41069341241000000000000000000000) :=
  (splitAt 118 (k 5 8 0x164b68168b4b24dcdebc4b884019f294ef0a4938c36a17c3d24eba4a0e4b8b)
    (splitAt 112 (k 5 7 0x18993f0f493ad13251545d256bd5e0a0c6a892bac8b)
    (k 7 12 0x2635aa4aef8713af2c2a60385b2e16cf2cdd6a24645e2d29d604007e2b2d1a135a54e005a3dfa4123c878319e207ba3e69dab048f42f54d3838aec66374e1372fb3c6b85086e3)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p97 : Impossible (0x100000080c000040000000000000000000, 0x41069341241001000000000000000000) :=
  (splitAt 112 (k 6 11 0x9b9787016b51ed51a708b35d1c648f9aec79daf58d1a829fa4eb050e65587ea683198fcf410c16b994d5493ac0b)
    (k 6 12 0xd489e6932b9e50665bf1356c7a49d68012434428410229002fc708705681ec88b338d62b5019d8ed40ac77aeb69132886a3))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p98 : Impossible (0x100000080c000000001000000000000000, 0x41069341241041000000000000000000) :=
  (splitAt 92 (k 2 3 0x1ab2427)
    (splitAt 80 (k 6 11 0x6dca40b54361b82d3a12da845c51aa3284374e2d014384332d96992770503da9c8d165691e1c4043b1d2d28161c2211c28e3)
    (splitAt 76 (k 7 12 0xf36eb89f324e24235689e292226eb92e936494420aa10c594562ab4846ad32459d619308435a265b78939d0d7e7141c9447acc4933cacd6b9a4d104c33a1389ab61829819b4deb99440884683)
    (splitAt 88 (k 6 10 0x8a1c9222db7da31bb561ebbe4967429412444df3a016c2d1812966f9ca33aa7c724425b35481f6b6acb6c2db0c30db248aed64b548a64b6af8b)
    (k 5 10 0xd48f9231e48e816c93898f437c91656835a65b1c822d467853f1a0)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p99 : Impossible (0x100000080c000000000000000000000000, 0x41069341241041001000000000000000) :=
  (splitAt 54 (splitAt 92 (k 4 5 0x722951c81c88cb2e3)
    (splitAt 80 (k 6 13 0x959a428937499eed5efc50e63cd36f863ee68a2bcf048cc50939a10e570795d2bd45e778513689129496aed62b21913b53274b518d8f824bf4b0c083)
    (splitAt 88 (k 6 9 0x15a59be6a91e357c5895278992b27ae59e213a732cf120e1f8cd6d64400e862b68351d11e1c31a2792deb)
    (k 6 9 0xc68f72cb0a563a25a8298f37ac87aa1e391e6c7f50a7ea879508680d6e5e3c35a628b46c7a57ae09cba92c172829997e3))))
    (splitAt 42 (splitAt 80 (k 6 10 0x3533df274e233cb377b031b530532b09cff6eb10808866a1c12564c496c7a9aa42210dc709d216c683)
    (splitAt 92 (k 3 4 0x4c9644fc5b8)
    (splitAt 68 (k 6 10 0xada3cc489d3885e815d3e2276a2166315b6e2415cbf8b02d8e8dcd3a594974a8413f17833593c4975c483)
    (k 6 13 0x558e743dd36866c909c59de4b97d724a4b891ab8a924cd86058aa0cf341a895874a4492d768f0168042ea4e871783))))
    (splitAt 80 (k 5 10 0xa717599367491e440e0a64b7aeb689723c870b2345b182843931b1dd2e902c86e3)
    (splitAt 92 (k 3 3 0x26788f2e3)
    (splitAt 88 (k 5 8 0x3ad22220596d0e50cc6b07aed5497c22011a76ac3d72586442adda427638b)
    (k 6 12 0xb289220ae3ce16b1c28743de86a9e3c48c755af7930caea4bf482a1e3c638d0cb0a683c68905a54edfd50ba6f5c254cd12d4d792f8b2b61fabd1d641142f89ba11a0c0b))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p100 : Impossible (0x1000000c08010000000000000000000000, 0x41069345241000000000000000000000) :=
  (splitAt 112 (k 5 10 0x2e43bed52e71b9c50a146abad38735cb8b8645e26737595233e4c9c498f240368aa8b)
    (splitAt 140 (splitAt 78 (k 5 8 0x149ebd287be288f3419423466bc78fdab1aade2da3a213)
    (k 7 10 0x52813092954ae2e949b9649ba04ac0999e38f93a4a73999ed3278955a5cee99535ea81352adc271684f93e70269a9ce2c46b4cd69ad9e7048a482ac4b158f10e1f27255c588f125f909833))
    (splitAt 133 (k 6 10 0x7b5890f79a3a02a689bbe4699f191f79615455ca6dd48c474afb4f8ecb67c7e26cff180d62ec68be0d680b1a13)
    (splitAt 147 (k 6 10 0xa43b83b59f26bc697228dc63f91f04629abf13e1aa19e6c322da696587de008a8f58ecb)
    (k 7 11 0xb25cb8898ae369d1864b559f11b00b5384582d427c582d8b2c368152b330a2364b4d1284b2e2cb6d9397c913d1226c653509da86db115d97e4d79aad42e9c14a12ab9ce26ce222bbaed50803b5b5ca11765c13)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p101 : Impossible (0x1000000c08000000000000000000000000, 0x41069345251000000000000000000000) :=
  (splitAt 86 (splitAt 72 (k 6 10 0x1b93ae2b517ad99c6da2faf5059ace9c13b545eb8b29a274ed7eb3af1638ede2eeaf344642bdc78833f18cdbe037c65d3072dd6c9011cfc519cbec30cf823)
    (splitAt 116 (k 5 7 0xab9766e0340feaef6ad01885eaf92f304c5401d018f5a512b)
    (k 7 10 0xc48f715ab4e3220198af1e44557ad99b916d1144ecda15a2b19ed0616db2449563c4a396634ad669d39217a4a90e912e5917994a1ca2e3666e545aadcacc85311816392a1ad5a1ad06685a57ab30425017e3)))
    (splitAt 94 (splitAt 72 (k 5 8 0x124de85ab91398b8c19e3f533e08947a1a76b20b6d0cf6c871853)
    (k 6 13 0x468f2a7206e0935bc18196392da54e33e592a99e54f4c31c8d366688331dbc0cf72fc6394a709bfd4cb04990534ae36c80ae39c4cf304ad33adc80b))
    (splitAt 76 (splitAt 87 (k 6 10 0xa53a42faa237815645fac02a0e5a95971c066745cd52416c568cd64523c64e9509ea06639a0ccc724cc2c46b992fcb56c1cb)
    (splitAt 83 (k 4 5 0x4b426e249b6ecee6c6649b1f2b9db6df8a49ab)
    (k 7 10 0x896a01b17bb795ac8f1cb01a2199d332566f8a9315a25af3cf1a6d72f2b952bfd6efb7df27196cc66993f3059673b49bf8e2dab6180d33e284d137795e45d2cd77944cd77922e479976feac38b2b95bc4d588d8b)))
    (splitAt 100 (k 7 15 0x2ed14b3706113264d06924940ae0b84065f0c924c5c247899e3d8666759ed44d17f92ac47e58725eb8b0b19d78582443531c12218bb51ef8475d0c6685719a15f6a4633412c33a26741cb)
    (k 7 10 0x36704c8c79d38d193f8de682d5b1e74493da03220a67b47bb0e6b9db343e387a0ae0ad7c95d6394da94fd6b98cdcac729496356596a96efcb1b0f0b75914b359d52d1e45b931b0d19be438448a8614ccb)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p102 : Impossible (0x1000010808000000000000000000000000, 0x41069745241000000000000000000000) :=
  (splitAt 94 (splitAt 116 (k 5 9 0xc59572d432e09e6a4b2e1b5abc01143c5655a6cc5e673599896660c4b)
    (splitAt 146 (k 5 8 0xcb431428a0e8cf78a0c3aa047c93653a65a183cacd688f6b5ea75a78b85913)
    (k 6 9 0x11260d48987795b65f16bf17982daac572e19d395abdd1ba71ce9a8e5694d51ace8645b2bf2cbb2ed77e2f3f56daa33a7eb43cacd6d10f6b8d0b)))
    (splitAt 88 (k 7 12 0x1795a6122dc4a93a03b789e9b6989a51d25470ce9b96ebcb4c8b5c8b4d6136956bcd661ebc4c9b45c226548d9ae860345a74008b401d099b4d80f5c8df28bc08c537f65805188399708b2a8623)
    (k 6 9 0x266888c88c2c982af5c2ecf542f6a86635cb2c910039f4a059524c7fa4299edf0747b4399534e5b0dc6a3)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p103 : Impossible (0x1000004808000000000000000000000000, 0x41079745241000000000000000000000) :=
  (splitAt 94 (splitAt 76 (k 6 9 0x18b370629daf5da7589f49c251e3354ed5a650954fb4b8559d7888c0639962d082a156a06743)
    (k 7 10 0x6c9edf1c658e1cd86b50a6c8eb1a052954e94c89c6d1cb306b6ca57e186f85196db5f184da2d1040988f0b419ae233466d0c69b0d41e160d29128bb22bc18bd1947a539628f2b65f16b44a84e5d8033ae889447226b))
    (splitAt 92 (k 6 10 0x62b449040f34a0cab426134aacbc4b20817459a4380340b426034e935c578a10275caacb9a0274362fb2bc917c221202acc6f94234b700605cb87b687f2ce1159e509a909a295623)
    (splitAt 80 (k 6 12 0xf335899f2f251ca516ba9302c19ae32b7cb24ba1ab527e54d396c329a0462c06bdf179ab9ec31a05301a343573d87a93afe705cb02683)
    (splitAt 86 (k 7 11 0x1d9618d8ca13820a1e2302785c65c80680e55caca6809b4d03d0118170901a97e1097d9b180318ad1e78b459a0c5a0f33da7485928c7678a4fab3db67da5ae95a66c1d11208536acbb075926ce2309ac28b66799660cddbd2b72eab)
    (k 6 9 0x5a88e3a524f150ae5962f5327910eb7adf244d56a92e8739420389464e9846440535274b4302c66c9e440c85702dcb)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p104 : Impossible (0x1000100808000000000000000000000000, 0x4107d745241000000000000000000000) :=
  (splitAt 94 (splitAt 130 (k 5 9 0x2db4a8b56909b044a2d5a4270cf07494a6de642afec19bb7b73767437811e5c19b2c6e623)
    (splitAt 140 (k 4 6 0x31691fe567659eebcf144b)
    (k 6 10 0x17b57ba4d5ac567baf7bae86af116811a9a285a2df2c467365a3b2adfb564c26a10978a2012b4d79a73868700d13d299ad813370e25bd609a2dbc72b5df9af345b2cdb982dca8a321f3)))
    (splitAt 86 (k 6 9 0x3703ae1ec689ade1833a6cbc1b804e33c1d90232bcd19a274722c811d5e96909b045d9e0c06e992624a0cd5a43ec30ec6f06e0002623)
    (splitAt 92 (k 5 9 0x1ab96ae23e02c95d62359acb8ab90a08f0b063d639c386447430cb9603)
    (splitAt 78 (k 6 10 0x1cb774e7059af7c0ec1edb115baa33a4d90d6f03a7c9b1d011aad32371eb73c391bb464422d739f4e5116dc96603)
    (splitAt 122 (k 5 8 0x24b6e360d1344af380a48db85437523c41f00133)
    (k 6 8 0xd6b03e36d5ef44c4b152a842695b6dbae5c422d31ca71a949a66ab6e9d0c066b5794a144e1d391a5c01de6f6b0cf84cf120096b0c527ce8623))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p105 : Impossible (0x1004000808000000000000000000000000, 0x4117d745241000000000000000000000) :=
  (splitAt 100 (splitAt 86 (k 6 10 0x61a75443dc720bc7c12878351889e8b12271e6845b44f4495f0d1ca5703060cc1414e98cd0e64922426c51343847f16ccd6695e1b4afa2c1768092475ad3)
    (splitAt 81 (k 4 8 0x6dbc91e236aa27da47f91d6f78e52943)
    (k 7 10 0x6abde43f3870a3130251afc58760141e61cf171546b9c54dad585350f378a2fc21d6f5eaa821eab16026cb9f67abf358b0674322d94e69ede2a38133acb6b5ef7853c4831efa04cc1913)))
    (splitAt 94 (splitAt 80 (k 6 9 0x579c0a815ac3304ba33d8257cd048c35299edf057b578f1fe03915913ecb01230d4a683)
    (splitAt 68 (k 4 6 0xa4911cd727278e3959f319a5565cad41c3)
    (k 6 11 0x7a48f0ce72c8f9c06995911113a0f936400c64a69039161cc6cf3e0022789f7019596dca1ce1e39066c30220eb691f9424838783)))
    (k 6 11 0x56d69a610b1e2260f87b7698f0999a8725b9d30f63dd1648b8b4182b171ecc070ba1be7887bf2407120dcb)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p106 : Impossible (0x1000000808000000000000000000000000, 0x4517d745241000000000000000000000) :=
  (splitAt 118 (splitAt 100 (k 7 12 0x1b414809e09cc94ef256190c4680d039d3868c0e405323c72e4bdce8a420b96042861cd66800ae5b5284385a42860580d15af5d0d76ed54392e56cb38a859001d2123359990c16a176292059b9d1c88b0a683)
    (splitAt 94 (k 6 11 0x6cc04079c243cf36ca05260a82ef3e392f3444e6bcf167bb9610112d024e61940040ce87794e1d3c5413df08e9c36ca0348de4b418832a74905bec2e016838603)
    (splitAt 86 (k 6 10 0xf285f2a48087b68008498b21d28007666b64a04b58f7474e728401a170931645e1d281cd01e5783)
    (splitAt 88 (splitAt 74 (k 5 11 0x11e20569e1223dc39e26e87254b4c3009c1e117793e00226b9b64d00b472b)
    (k 6 11 0xa1c5ccd00b34810ad029e3d35e1d3c6bb400f00b86bb4e9030ce541d16c8d16f0dd4688b73c15bc072359d3a48f7e380dcbbcbd4ad5e70d98f5e7939e380c16dd41c36f0ce9933))
    (k 6 12 0x1a6850b995249b40b420398d8bca808f9fa409cb11af43e2c15cf92bad721def3c4e7b5e1422f5428c48598d02deb)))))
    (splitAt 124 (splitAt 94 (k 6 9 0x156cbc65ef89b2cd339cba2acf295d14ab427b953e05ac4b6cd52823d09972b65c2419d37da447da57ad29f3224578d645b672b4003)
    (k 5 7 0x29d0062cf1c84f35bb4ec01aacf7723a683))
    (k 7 13 0x2a256f23c14e9b96036811e44bda47872809016436da5791e89022262916b5864a9b324f586360ba1289692844db205c9396695be8889193a116433db8288d69d72adc913c7b12d6b34e944cb8344b9684d0603)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p107 : Impossible (0x1000000804008001000000000000000000, 0x41069349241000000000000000000000) :=
  (splitAt 121 (k 6 11 0x4648e34510b838719dbd130049ee68886b55592c2c8ec5961b676a539a3511f6a85d7799a1171ac6c68d36b5397406803753638cb7713f47b588d3a2d603)
    (splitAt 118 (k 5 8 0x1a548cbe644ba290e821379a25e86e5c28e21a6b59592568ab)
    (splitAt 119 (k 3 4 0x1e9cbe49928249ab)
    (k 7 11 0x44a8d6e1737a42b974adde070a8401c60b58864b22acaa2d46c91ab8f74d29926843a003914a5c6ee47718375b9d3e507169e64498cd83d488755a1351a0dd68e7355e0e4dd69d53b7d5624c068d324c0cd28136a17076bd19108763))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p108 : Impossible (0x1000000804008040000000000000000000, 0x41069349241001000000000000000000) :=
  (splitAt 112 (k 6 9 0x2c9102c16d60b049b41699b0cc61b60f5ac333463c648b21ca7598c208e320ba196581656b2b221a619221a104c9150dab)
    (k 6 9 0x12b7d43983a452f48f322d002bd487035c2f512508b444cccd56846f510c69a4c156a475594d82054db24c4c160b94b0cc68c12d74983e86a3))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p109 : Impossible (0x1000000804008000001000000000000000, 0x41069349241041000000000000000000) :=
  (splitAt 74 (k 5 11 0x8505a3caa41b9e30430df20b48bd0d5867688aca0bcdaa43c32f18d28)
    (splitAt 94 (k 5 11 0xf9dc8704e64d5b444eb305e2993d6299356534eb22c1712d58332d1a0)
    (splitAt 119 (k 5 9 0x54daa79282f72a77a83f28564bc48b61d64e8a56cda83c48122dab)
    (k 7 10 0x329932997578941e2b2c7423d63348f4035e0c849c0d528b02af22e88b387b1b88c94d22ccbdac147b9531dad522ccb15a831cb50e4482b569b0fc6334af6252903618992a6657d15bc4c35a783454663))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p110 : Impossible (0x1000000804008000040000000000000000, 0x41069349241041001000000000000000) :=
  (splitAt 92 (k 5 9 0xc4bd11e848556512cc788f1961b90aac8b0530b5967691324b59668b85b2d08e3)
    (splitAt 80 (k 6 10 0xf532dcb1c896b1563b10c946b07ac49e2d9dc3e58e2332221a60b0445ed7790c7bc4165c6d46198c54cf04341563db30743)
    (splitAt 68 (k 6 11 0x128d2c62456b816d9fb445ecc9799b25a8899970b478e4e65b20110b21cf2a25a3231e0111c663)
    (splitAt 88 (k 6 9 0xe58f00ce3963c033ad3c494d92e99e2552d58291321e3542b60c30c325cb2f88698a9842594d0b6dd7c543)
    (k 6 12 0x4b759dc96e8ab9cd949f74f7fad0c79fa4bb910164f3251196df591a6b461eb2dab544642263db0b688227ae21a1738cd708990eab)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p111 : Impossible (0x1000000804008000000000000000000000, 0x41069349241041041000000000000000) :=
  (splitAt 48 (splitAt 68 (k 5 10 0x3f2676386dda5aa0f5aa99c69dcdb1079120218e4bb8e586878658facc79010110cb)
    (splitAt 80 (k 6 9 0x313341250f4c13a681176cdd2f4f13404835c2da1872da944da45c1644fd732842334d1dce201689e3c427acc6c3)
    (k 7 11 0x19bbb4ce241a4961b4168f006a1c92ee879997897a0c913c491146bd665a0d57422347a1e743b55dac129f1111528a53456a9844c9996d608ad62b569907ad54c8426d23d09a3a1e0c36a8d6034e2c17c88c54c78c9a715950c6b)))
    (splitAt 68 (k 6 12 0x4cbdee0ce879aa0eacd41b2804787108cef58f344cf89b63d046a3059324aa4588f068993c8976fb7cacb24435c15ab7a1e680158f04d444ccb)
    (splitAt 80 (k 6 10 0x51b042a34dd257b057bf0028d382b6659739644635ba4b2f5bd379b5796d5adaa1059130cfa5eb153391315a19a47b5b0b257b126c3)
    (k 6 10 0x14af4bae21ee59a51e7598cdd7a64b1e755bd6397000a8723ce862b7435e94c4a935481c7943059282b9ac10a4a08383cdebc186d92d2e3cc04df369061e48c0f5824450c6b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p112 : Impossible (0x1000000800408001000000000000000000, 0x4106934d241000000000000000000000) :=
  (splitAt 106 (splitAt 110 (k 4 5 0xa53246587198acf6d1213)
    (k 7 12 0x392a8a22160de0d11822161ed22c516625c02665b7122cc0cda2e86737890ba8d22f1247a11ab418a52969d723d11665452385aa4a3a0c4ed726fb7a4ed27cba60e4c06d1e68034dad457c1019acd914c4a209a3d763))
    (splitAt 122 (splitAt 71 (k 5 9 0x45bbc65b917f9374a524904f27111734c4cd36b)
    (k 7 12 0xb357223f12306edb4c97f045ed311e6960b41f595ee9497599cd1c873429269b684175b5684c02ef2f4d4834af14411e05196a41d2c1703a5d64920809cb39a67a4847eed9a35416c3))
    (splitAt 110 (k 5 8 0x252041c402913b1241735c8700a07398cc93618ac8a263c5113)
    (splitAt 112 (k 5 9 0x2522b03864e4db64c9d08eba91554bf1ca5cb832864a83)
    (splitAt 124 (k 6 8 0x129007b400d60a3544a18254cf6a0d92c722326868286829568910b20b1ac4b64a776483394bd75503)
    (k 6 12 0xc4a973a06d86fe7264052e52446386de2c5943250668254e8c740a79ed454b527c3b6ea0b1a54c50cc9414a90654d178603c4896a88111c6784a4464ceab))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p113 : Impossible (0x1000000800408040000000000000000000, 0x4106934d241001000000000000000000) :=
  (splitAt 112 (k 5 8 0x2b69d739b14a5f9e53c794c0e43d345aa0f224a419d0f4727ce6b6c8a58ad0d14e68e6b)
    (splitAt 116 (splitAt 88 (k 5 8 0x1e6e2d5834146957b494ed315bcd618666bdd504a213)
    (k 6 11 0xa58a11045b609eae80b64d9fc63360bab4668d439812a2d6949582e55eb666a991b0d4a02b0e1bd41095e4ea6894d1eaa514b65a0ca1b26cf0c12d59a136d369363278e800d2b))
    (splitAt 106 (k 4 5 0xf38316465b52bc130f43)
    (k 6 11 0xf25b738f41a52cb6ad11096740009f00a0c1635d0118274f3d0050e50c198e1373586c931cb16d4059291e4413c0b0763))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p114 : Impossible (0x1000000800408000040000000000000000, 0x4106934d241041000000000000000000) :=
  (splitAt 112 (k 6 11 0x1634b9a200ae28881ce439237a60bb5ec0e4d68d5031c7ab4e843d7aee95c9ea718a833a1fac863e7012e0b9a2d444c76edf13609d445c0fc7888f083)
    (splitAt 100 (k 5 7 0xccaed266936cb334a8da9423056382ad510d79c0c882e723)
    (splitAt 124 (k 5 9 0x1992a3863fa91380aba00bf520ff5064a9998d7095ef583)
    (splitAt 118 (k 6 10 0x73a57ad25208aaea5ce46234af0674a94609596db63ab8905cc13412b750640c0b9cc5e4bc43e30d0983)
    (splitAt 110 (k 5 6 0xd269f1e643364858d71b4a85b50b02e73a2c6973c723)
    (splitAt 106 (k 5 9 0x31412bc6f61b8322f166ea43a016042609a2f26f2646ea57e0e6b)
    (k 6 12 0xa340ee435a010b45a54d26f56237ab3239bb2de27dee8598b1006c1999a579000653b4db126802e700898b0fc70af139232da8916cb6e73a551b15b04215783)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p115 : Impossible (0x1000000800408000001000000000000000, 0x4106934d241041040000000000000000) :=
  (splitAt 112 (k 5 6 0x76eabd6a9e3e0e966f521d3c62b37e81582d16a22743)
    (splitAt 88 (k 5 8 0x7a5ea564993749844ff205bcd056f821130211fe4d21cf198ed78e35a3)
    (splitAt 64 (k 6 10 0xf9222025f2f045ae005d9d1681281623b4d13a817a30daf46bd1a2d888aeaf5633ae94ea8a874af5e808e6b)
    (splitAt 76 (k 5 8 0xed03b2dead4a16ccb1d2db2e688e862ab484cc7a79b71667a3)
    (k 6 10 0x34e2f5442c22d188d404a8588e368af1e444186d6007b1e38da0734d8f43d72a579d5108a1cd6c9b6f0088c0c7892221cd2cc7aeab)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p116 : Impossible (0x1000000800408000000000000000000000, 0x4106934d241041041000000000000000) :=
  (splitAt 54 (splitAt 88 (k 5 7 0x3cd3502cf3695e76344b22d3901cd63354805e9026a267a3)
    (splitAt 76 (k 7 13 0x55eb8d08d9a3027af05668a95403b0cccd6f0d2550ed95666f4c6babf58db55bd59e3220068583f99a0388eaad3c42bc3aab1a579b776c11e99983c12bd1ce6afe0e1eaceeaf4e34723)
    (k 6 11 0x29abb6af7ac730422fac8240a97ae80cbe48b1ebd815e1bd28ddcbb310039ad2b0daa454f1e95c674f3477a91eb1afd4c22d465917acc168192979100f697ab1cd7e3)))
    (splitAt 76 (splitAt 70 (k 4 6 0xb9b50009d1c9374c13c5a3f8825b3)
    (k 7 11 0x1d2d4398a6a5e24d54045a49f93b9b4c26e8266973b4e37a724fd5ebfadb3f1da8895113403aa4ad299ab8a53e714b5f14c4a426b594d82db3e0d453a39c81f4963bac1b3e33b571d5413))
    (splitAt 68 (k 6 9 0x5643bd66c1164a2790e0cac4176b68f69a0bcd568811a5580e722dec73582e0691699683)
    (splitAt 88 (k 5 9 0x85b37e8257a684ade6be5a869426bd04cd11a7169d49da83608b509adeb)
    (splitAt 92 (k 5 8 0x5dbeba3d512634e2520acd68122a78b4ae33690135be60f40233143)
    (k 6 9 0x66b07a50b57ad56b106688c068af43daf599697b26d5e87b43999ed60260b4ac6baf4a5526f40da806ac48f495a0eab))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p117 : Impossible (0x1000004800108000000000000000000000, 0x4106934d641000000000000000000000) :=
  (splitAt 91 (k 5 9 0x6a25ee8c1b85c358dae4238ada6c03aeaa23426aa75ecb)
    (splitAt 119 (k 5 8 0x8a2b358a583b7fadc88d33b474d0bb4b03a173)
    (splitAt 140 (k 3 4 0x4580d16aa23)
    (splitAt 70 (k 5 10 0x25345c8b75126a12d38bc96b92d36b15a262c96c0f26a9ee463)
    (k 6 12 0x54fa7e90b4e84c5365cd0b041805a79c2717d1f34fb62fb2c58c0f6c5e23a1d8a45934b93cc5745aa7c91788c53478861d94b3)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p118 : Impossible (0x1000000800108000000000000000000000, 0x4106d34d641000000000000000000000) :=
  (splitAt 118 (splitAt 78 (k 5 10 0x3e5fba03cadeb5fa8b98a5e6f4c76a03a67b4c587d97598120526296201d2c1f43)
    (splitAt 54 (splitAt 74 (k 5 8 0x16358af207910ab051a01605ae09693e417bb58f6c124d189eb)
    (k 7 11 0x1daf7b0d5ab4cdebcc76bd6f4c76bde74cd62af2bcce6f0cd4ab3cc1355c3e0b5dac457f820a4eb7af464b4a6912dfc212a2689b5eba5d93ec150995ea29798e7472cc729b5e9476cd95999a4e9a93))
    (splitAt 60 (k 6 8 0x2cd7a4ae4c1e5b5eba1caa97262cdd0f5cad0e2b64f07ad392d4a52639a1c0c728117c293a57af3f150d6b)
    (splitAt 48 (k 6 10 0x12dd62ed5531a326709d6ecaf40005e8526536f3e5c05a419ac129244b596d2282c13e0b16f060b22d96dce6a94ee8a74cab3cb1743)
    (k 6 11 0x1174ef43580a4c026d9561d0d76aae8e83f305e839d1d6d5ee94620293c58a864fb457a2ae8527c34063db54bdea4a080e9aedd1438b)))))
    (splitAt 116 (k 6 11 0xf9c4f9e375b25868cb179049cd86c254b09ab3a7af4ec92aa56da399899d12d3a781eb1c9d7c14301a8d55ac4018e528e9a0cf6ae6800dcb)
    (splitAt 106 (splitAt 115 (k 5 10 0x1496d6a926115833aa560c4c4c46c5e0f1d8b2ad72c18682d7ae0b16f0e2b14b115723)
    (splitAt 121 (k 6 11 0x29a3e66e0ceb527403d2b0e59a2d5e77b1179e260ed4c5b47bc3b1114e9c8e1baed1d506d42ac96bac8ca816270990a7ba62b0b6ad72ddf8003adeb)
    (k 6 11 0x11b74807c00c1ea53579ed7ad85d18f57558883c8bcd16af0104d140f54c20b35a80ab89aec35a80ab5245b00e9f0c9695e29c3ce94504d36b1384a9ee98ac2dab14b11d6f5a13)))
    (k 5 9 0x109d006a0f3257d11d08968c0a4d469b9603))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p119 : Impossible (0x1000000810008040000000000000000000, 0x4106934d741000000000000000000000) :=
  (splitAt 134 (k 5 9 0x2b359e66bc3e3d7d9bc4da6b3f205a0527b376bbf101d30cc9c4b)
    (splitAt 124 (k 5 7 0x36d123a0815d04ce14aeb45951a0c3304e3)
    (splitAt 109 (k 4 7 0x32244c3a4664fa34c8b1e92864b4e3)
    (k 6 11 0x566422e9e422e9c0117447b502d059992a7c80531c7b5facd7a4c17827393315161920c69bab04a3511191009dd49be2de223d460bece24220c060b8d6b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p120 : Impossible (0x100000081000c000000000000000000000, 0x4106934d741040000000000000000000) :=
  (splitAt 66 (k 6 10 0x1195a32cc88c9bb0c521d045b359a579cdb3b1349b628bb5a59cae939ccc8b42315b21d34ad46e3e43479b27fd18b5a11973053a155135113)
    (splitAt 60 (k 6 9 0xaa6032610b59ba04757b3553d5c0666a9521d033459e5898e529675a3ae9264ea8061684695aabd340f3)
    (splitAt 54 (k 6 13 0x28db6edb5989597089f40784936d54bc8994e12d7c258b92faec799322171611182bceb122a2e3245f5e8c36907e9488cccca948895a8526a93101afe21eea294883450959d3)
    (k 7 12 0x9235cb69158a262d537464a201b5c6402d62a84cef6bf5ee44ec43a2e6443a685e7ea191a00c4a33a3eac32e5fa854cb81acd1215a2d1966ea8ac6a3508032db44b3728e4b1880074d2b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p121 : Impossible (0x1000000810008000000000000000000000, 0x4106934d745040000000000000000000) :=
  (splitAt 70 (splitAt 106 (k 6 9 0x16dfbd8691e60e9da95046f0cabb5dc98cebb535718a60745aabac04ae5254ff38588d12498acc85459320320116895aebcb1a2d802314d1723)
    (splitAt 110 (k 5 9 0x14ad1778cef751aa46a5a76cc33f5c656889983da2503)
    (splitAt 118 (k 5 9 0xdcc9e5b4c824cb234cb3335ebdb00b75b1214b62d68c44df26e2e4b99ed32703)
    (splitAt 134 (k 4 7 0x14a1b40a48eb058bd89d102970390583)
    (k 6 10 0x25aa5d40cd86c28ca1723525c225c6d6986dc5facb8bcc7ba740da0cd98c34e998b4ce6c1172c4e8ae6a9c898352d2b15aa30629d12b2495e743a22663)))))
    (splitAt 80 (k 6 12 0x11952eb5f1759c6d52c045b5569984a266c9d601064c3330949d24c9290424893dcd10d39cb160ab59852c47aa1982b1a24e9e648b133d9bd460f2b4f09498a6d86ab4c322296e3)
    (splitAt 88 (k 6 11 0x3f2eb0323e8908a91ae6b012b695787858309bd6d4e7a4c13352ec64b568195a18266191a130c29623)
    (splitAt 72 (splitAt 110 (k 5 10 0x36ad081552d122293d04923dc71e0a996b4b4e32205747d5aa4c62a993a703)
    (k 6 10 0x6b0484b57096261b4eba2d5a281ce5e83c262964dd553a3d39c9117219b1bd352c326332a5c3804cc47aab5f58246b4368b81aabd7118ac1f544b267a3))
    (k 7 10 0x4cd061177a9001809b8d001bbd334d9c5680d48b4dc62b4182b41bbd326eb8ea411568f3a1e6b4f46abd4db64e09718ad4a91a38488d699335db2704e8c12b95a11d8c32c7a51c62ba24e844cd4b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p122 : Impossible (0x1000000800008000000000000000000000, 0x4106935d741000000000000000000000) :=
  (splitAt 88 (splitAt 95 (k 7 10 0x12ee62f31410b0e6e787950754a40c8b01b671117c8d2e212060ed735ca400a6808ccbacb1da92947fce268627c4b550e9ae26f1f6361a94e045c560a55016e3348b99b41ab3dbc515ed7a3)
    (splitAt 103 (k 5 10 0xea2c83aac50d2c7b91a00c132ed20b4de060a84e3994d7449982a531a789166d7a3)
    (k 6 12 0x21295c89405b96d0678cd3b53db47720182d3a39e0340665fe569e148c1ad0e12b4a7b93e686a384a9d95cbe180d1af41680623051ae7cf4d00186d4a0d066c57590ef4361e8f2b)))
    (splitAt 106 (splitAt 91 (k 5 9 0xd01a6d022c4ad1b38819a2cf0b254a706332a5dbc5be1f4bb7cd66483)
    (splitAt 95 (splitAt 78 (k 5 10 0x29580a58ed585e3b781f1dbc8b2cf960b15d2c56160a634ac17898f14b5724c00b)
    (k 6 10 0xb4fe6c6e3ef3522b59a6a131ab2af1c66b757163227a91ee768d606d116892ae8be4c5e296064d86a508be4f93112f5660ab11c6414c8c4d1d309ab1083))
    (k 7 11 0x91a942a4be6f321ccde648319a542dc54ca4f9a7af72e302ff31901a8de06a5599716a35874362fa3dc76358b32bc4a702a61f108f12978ad148f7e2dc3002f0814cb72f12e0425611920f2b)))
    (k 6 11 0x2b2618e6b058d1725de936a620b72fd22461b1315557af737425a5580d125c719a89e005865b1fe982f5ebf13023e9d092150199795a0f116e0a238c82c7982ac4196e2eb)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p123 : Impossible (0x1000200804000200000000000000000000, 0x41069349249000000000000000000000) :=
  (splitAt 88 (k 7 12 0xafafb6c9913e980d02d22e072556cb33805ac7329dae2d81aa8e72a76ef4ac39ce83e6896ae2fc9ea60184547108ff3a322dc57393a2632f13011d2e8d1556c3740220297aa7ddd845846ac16d906a0656636590016b0556b1347b5ad3)
    (splitAt 124 (k 6 12 0x55dbd8cdad5bedead8e8bd417743983d56d37b0c344dd605ca58e3dd0ee5558ac05a29390d7737e888393db8196988618a8d729c2e80f6b508b45ba6025b96a3)
    (splitAt 106 (k 5 6 0x14e91cbca46faa2a64a7407aa8d7d5d2ba681d704830b)
    (k 7 11 0xa4880f6caf7c4fd68922d89236a24d71d2c1f4ac3e1bd584056301ba51ebe8607b270b99aa4c7459ba90934686a34712d5810d62394ca7aba5ebfca873340a8393cd53a93502df276635c560b77a01adaeab))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p124 : Impossible (0x1000200800000200000000000000000000, 0x4106934d249000000000000000000000) :=
  (splitAt 92 (splitAt 118 (k 7 12 0x11a5c11afc6e7893e5d5d3358a148b209d0ef13e459ae504c5be5625ab5e68ae4bdff281c8074bd5268b709c42dc9395b5125d9a7346b9811474f868ee4b82cd1ba42ed2c0f8d592a8e0b)
    (k 6 11 0x2826b53a9aad13db058d368067b58552e4ebc1685ea459b8d568d76a8a16790a45943b24fd14d821d35e6aaddf080b739235d9a2dc2674f86896bcebef44e9c17a3))
    (splitAt 88 (k 6 11 0x1e943b94055b178d2c7949b5289b7886be252be3a5189c168d720186cd3519788c55c972eaea031a7b42a7431a0d1746b9d0274da97b13d67346bb11841d8ed4448eab)
    (splitAt 100 (splitAt 86 (k 6 10 0x272237466b9dd8686aceb828d18517e9da3da6362729061ab006257095e33339aeceacd5462384a8449d0f6c134bf86ab58894dcb)
    (k 6 9 0x146a801a2761a74e450cd400871409468e5dd7a9ce517ac8d96cb92a8faf92ec2e623253a68d8b65a0e4c3))
    (k 3 5 0xc358fd5a187c17a7))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p125 : Impossible (0x1000200804000008000000000000000000, 0x41069349249200000000000000000000) :=
  (splitAt 85 (k 6 9 0x526ab514a5aa82df15515aad31d333512452d58d1732378a707a3218a44b15070b03ab04568c521cdab)
    (splitAt 86 (k 5 8 0x36e1112b455aa606ed31ad6d3133580245abe6cb8581ab)
    (k 5 9 0x28d01ad5b70380479bacf2c5da9c86b9c92c526dda627a30e60dd315a714973a5caceb)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p126 : Impossible (0x1000200800800008000000000000000000, 0x4106934d249200000000000000000000) :=
  (k 7 13 0xdce4079ac35c80b40334a847737e8144a06e46321b2ca7064451b9dcb84441a2b9755fa7680f0a633487088d2445588c6b1caab96a3647853ce7063481e90639643f480721af123b110735ae5c86914e3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p127 : Impossible (0x1000200800000008000000000000000000, 0x4106934da49200000000000000000000) :=
  (splitAt 92 (splitAt 118 (k 6 10 0x3e5e874d1415552637ac1385dbb990b86b4399f179b4d03e8dce0122f36281c305a9c47f4af35498cab)
    (splitAt 110 (k 5 9 0x948115f55a31d075aa469865af3a61a2600b3)
    (splitAt 106 (k 6 11 0x42c0da30c4a370869a2e6a822755fb7ad1387f4b7716314133aa1d9ed3a9bfaa802dc21f306bcc4689181da25d5bb369f6a7332ecd8b2adf6f53ed4e0d75562f067b407c3)
    (k 6 10 0x3dac36820c572c060a2916501c1728e9a295e2590e018f113c1606745cad2f368af3a0658980e6b))))
    (splitAt 88 (splitAt 100 (k 5 7 0x2b7801c736325b6e4ab4c3722220e46a045b63e1a3)
    (k 7 11 0x887088068168c0419e6c202bd1579a5047e95a63a1e018d1800b6c6bc45a9ce7374a3fa7181900735c64f90469b3560ab1db031bda609bb129e8d56c691f6314c0b9a94559a6439af56684775dad368d3d1b13))
    (splitAt 100 (k 7 11 0x680d1a67b5482338a3568b992d28d3d191032cdd43968314e30af1a0ad0252e2b5e9ab82256b340f416cc5204735074346c5a29076228151485acf2410333620648206ac950396c3)
    (splitAt 103 (k 5 9 0x2a408ce199ad53e7c21a72a2a05cae9f0b41826696268d66929da982ad694647)
    (splitAt 101 (k 4 6 0x2d3693a4a6b447f5210ad59aa81a6b483)
    (splitAt 80 (k 5 9 0x8ac34890011d6a4b834cab3ccd205ac1504d253)
    (splitAt 72 (k 4 6 0x4a4895234ff2a5dabc30d16a1083)
    (k 6 11 0x8b4ac30c9d688d0af762a4ebf18641819667d4e5caf24afa262c324d986ad033321d695c266f918255e069d018d86933c5ac8f057825ebb55ad8b1541dcd9a4175a3ac0b))))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p128 : Impossible (0x1000200800000040000000000000000000, 0x41069349249208000000000000000000) :=
  (splitAt 98 (splitAt 85 (k 6 9 0x54a9208594a031a8e943845a1024d23af16a4ea14baaee69168bd54c5b7a662b598a424c0b)
    (splitAt 95 (k 4 8 0xa6e13ada0412824518120)
    (splitAt 83 (k 4 7 0x1aa6d23f286887a13691e280b)
    (splitAt 86 (k 3 6 0x15ad467d11b6ab02)
    (k 6 12 0xf68f7b1a25a919c1a1a9c53434f85ca56f9489394d0dd2640cd0f6baac738ca6f142402c94c927c29dbf402c73e3a5b61ac812e0fca5190dd2ca6314c8c171c1e09cac6b)))))
    (splitAt 100 (splitAt 94 (k 5 9 0x94822474521ac94694f025ef291aec2084b3a48c164e5096a3)
    (splitAt 85 (k 4 6 0x6be449e18a529c267f282d156b)
    (splitAt 95 (k 4 6 0x2260f351480c4116e902dd283)
    (k 7 13 0x213d427fa569c72032b451b2a9e493a7b543f4ad52db06bc173db05a256b39aa7db0e9b494d2b74a508834667095a0914683155393242d0f6ed41e094a7438a549310709034f074944d1e53b424e0b4481ce834c6b))))
    (splitAt 106 (k 6 10 0x8d4ab5daa1859edda9ad172b4da97a6dca82410d38aa18344c5113a737e0a55e414132b62f161382868bd157f1e652b04d643)
    (splitAt 110 (k 4 7 0x1e5960fea019e5008c6fca)
    (splitAt 116 (splitAt 94 (k 6 10 0x6b76986a5168a94b65b26cb4349b9c49a7cc1294dcd380b6c6956d4518967358e7cc7c69552ef69b9d8cf2a377255dc855b3339b34c0e991877457ca589a577376946395a05a55a530603)
    (k 5 7 0xf4e502d6a41d1203baf152680bad067b7d2f40582800c6b))
    (splitAt 92 (k 6 11 0x2d374f55b547078e5e9795e75b4090293f4c531202003a0397a29214063db752a149003d082d99b2bd5d203a623)
    (k 6 11 0x32500142468a5aabd69b46be56cac9ca449d20f0e28ec36c9cac407d41ea312c72c9063d5b364ddfb58160981b4c3f001325462386b6ed226896a7f105a92af802cc643)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p129 : Impossible (0x1000200800000000000000000000000000, 0x41069349249248000000000000000000) :=
  (splitAt 98 (k 6 11 0x2f24412ed44a4b05dd3560d120706453a62b6a05d6a9a1aa56879cad043a1834a6391107d26db8d10ee946335d221280cde8a0897483052e688bc734ba312740eb)
    (splitAt 106 (splitAt 94 (k 5 7 0xaa812b8cd7a1a71975a8a67b2adebd294d87e96a821d7452855b120b)
    (k 7 10 0x1ea2b43b82e535798a7e8247cb56f5fa448d475ca88a55e7e97acaa96ab619ed1075296a618cda155c16c346bfa7c1539a648d7dab18cd19a220ba18cd6ab20641f03c1a237a8d100ddd34186a34ebb3043d705fae5683))
    (splitAt 100 (splitAt 110 (k 4 6 0x13963e320786d1a635dd06da210d4c3)
    (splitAt 94 (k 5 6 0xf4b0444f2662b4361b0781d46b91a286163)
    (k 5 8 0x31592c4c2b6a728f29e04cf0763c57ad96832d082d96534361ca68f8359a6280d623)))
    (splitAt 110 (k 5 9 0xd274c58e03161ed8080474a07a063f15a618d0868a1eebca)
    (splitAt 116 (k 4 6 0x1797aa000f6e0a1006b041bad8883)
    (splitAt 92 (k 6 10 0xd280eba28701de4af12c728082f734a2bcd49da538a10901001b2d2e7e22b3383e874aa1d84328142e158e833a623)
    (splitAt 94 (k 7 12 0x3c82815d6d482d2c5cab11aa0b3c95e8034e960f22405c5182dcdf0d483a582d868b8c064d253b9e4d0e0b04188361a29ede2609d1030d462304e87b60fb1b28970b2e5605f58ac1ea42a8361b244a0663)
    (k 3 4 0x19acc83f0))))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p130 : Impossible (0x1000000800100200000000000000000000, 0x41269349249000000000000000000000) :=
  (splitAt 119 (k 4 7 0x653e30e213a4d949d309c5fb4e39a)
    (splitAt 98 (k 6 10 0x5a7472350f69e5b9e8c06a8607c319a80e5385c0f358bef98a51994d463500181a67909aa5a861b8e926780fb5f6db342c5027e679612ce2b11b2a16d0d08b)
    (k 6 10 0x152a517b9c52231da0b62fd38d1c629119ed528bdcf3429118f3a1da6581169c18bc16e9c011cd1e4d6101ede34d9586e3966883096a715b9c530047c3)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p131 : Impossible (0x1000000800000200000000000000000000, 0x41269349349000000000000000000000) :=
  (splitAt 98 (splitAt 85 (splitAt 75 (k 5 9 0x198a0ca772dd8244968f344e99bb1326442c3363dcf9c0b2b)
    (splitAt 138 (k 5 7 0xd6a119e6ae79aa150eab99b17ad40b1a63c1a8)
    (splitAt 147 (k 5 9 0x5385d88b40b6ebf5a6e0a646e2737c9ad32685bb2c0d3056e113)
    (splitAt 156 (k 5 9 0xac2ab6c5d31a60a64ca05b54bc1174cc62b03e4df0cf3125469e2f822715ee56b)
    (k 7 10 0x3343c4a96efd7c51299c8d323b3055186d5aa175ec8c995c2d75b15fcd85a8575d0d6a16bb10ac0d3b672369b9128fb9b2ba110d30581c2e7848bb730e7a589c5699322d629e4e734095d3348919322861d1bcdb998d4b)))))
    (splitAt 95 (k 3 4 0x3b2896268c448d08b)
    (k 7 14 0x626068720da63c9baddac3d42d314e5591e62f22ba694a1f656b0db1791093c4d5531685369953889a6646f83e7a3e4a338bf9364b429a7cb222a67030da8cce4031ad0a78f14cd3b21a78335a62d3ad2212789b21a683)))
    (splitAt 88 (k 5 7 0x1d9ca4532c520e562314b0cbf462a83440908af4a981d8eab)
    (splitAt 106 (k 6 12 0x228e520e86b1e36c17054ade90755a2d501236435d2a822c4126f592f65184405f934cc1344b9253ccc891a8332eeb)
    (splitAt 100 (splitAt 86 (k 6 11 0x11b5448d120132ac88a09d0d2263d26ed661790079828d36baa070e12a109eb256201bf48cdaccb)
    (k 6 12 0x2b6246d907109548bbad2698a1f5a98bee984e86e5749149150c0639a0a08b86508e86d91e90873f5d8e0317eb6200ac0961950d97819396c3))
    (k 5 8 0x44a5e7b769199a66f324182ed305c9832d12e3bae86a0cad135ac77a51b465813)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p132 : Impossible (0x1000000800000000000000000000000000, 0x41269349249200000000000000000000) :=
  (splitAt 92 (k 6 9 0x524407d27c90d22d018d94811e08168033578051c59588c7244021ae7517b138e14af63f688b2a6b)
    (splitAt 98 (k 7 11 0x2e5028d329ba779b1781679cad94a8dc653191675b2dd7e91219f546a41bb810c81ce5614c77933a8c8b29aa32b85bc517ad666c0d385b5cb024c0b6194d51848897dcb1c886999683)
    (splitAt 94 (splitAt 116 (k 6 11 0xe9c6ef62356735af1a71ef58b703254234628e12beeb62c16bde7cba05a27d851a531553e56ea47e5567837332627c03732156b4c3)
    (k 6 13 0x1d4f6c8c95408d568987a3f8c48022edc823d09e47a8cc6cbe2811255448a04592a96658a5b9830839958ad41318c3419d96abd77405d8ef2c1ea4e244b466e0ec7a3))
    (splitAt 100 (k 5 10 0x2a712b7e5e1c22d0c3ba04c0d183ccb33002e54174ad47676b296bec916d19683)
    (k 7 9 0xf2e7f5008732d17d2b5026bd18344420d02953e8449f14309af0795b28a439a0225ca9c400439976ac0e6a0f4604d10e2a91723606d63b42460839af10209136a53066ac3d1ae5838eeb)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p133 : Impossible (0x40000100800210000000000000000000000, 0x1041069141041000000000000000000000) :=
  (splitAt 97 (k 6 10 0x32a536f19ab5b288d95068375b8660924e0a873916e6aa300159aa9c36a9d0609712a0057695083568074341b42c6a5e25f321385c1661961a256807cb71227b7e2b5b8f0b)
    (splitAt 118 (splitAt 72 (k 5 9 0x5254b5f9e19a5bbf04e716aab4e32580c461685986433258d2130c3203)
    (splitAt 66 (k 6 12 0x197ef2b60f4128c1298d277db5c9b16ad263b4d9aff76195d55f9f0c94c273456f30a39cb1e6c479255ad603)
    (k 7 13 0xb4a8e09c81b4088299a683649b2f04ac52605b7fcf1fcad724c35532ff6d04a339b2f9c8d3e4b2496f3600dd6e93841c68060d32017c72cb35c6a0a210d256292660ade6146aae74e20d1ad279b499a841a03a1ad3)))
    (splitAt 146 (k 6 13 0x5a4c3d7354e66aa335e1b2588892ae28a76895a8a31ac7225af5e06159ab9f6335bc3474318aa1290af458266b9a3f16e216d6e3)
    (k 7 12 0x226068416951c2d29ced2b5d674452d0b246cbb5b968990e34514b976331bb7c51b16a82254ee2b29cf8066d37ebb7ad3f372d12a356b52d1369fb54e7c31dbdc6b5858252a841fd6815e844b64859ed7ea59166c238b59b3b9933))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p134 : Impossible (0x40000100800200000000000000000000000, 0x1041069141051000000000000000000000) :=
  (splitAt 86 (splitAt 80 (k 6 10 0x1cac0d867b1b489361330dab5c0f09dac96fde630da946cc09da794c66a6c018939cd8d2ac02dec5b972c2fbcc623)
    (splitAt 64 (k 7 12 0xc86d33c1472dad52e2ea38c353b7ad18166004992d72004cce6b80c8b38e4a458c33ad76b8e0d35785401eed822d471280cd16a5bd291c72d52e7c529045a166c30b11be769f22cd822432b4d4a39813)
    (splitAt 72 (k 6 10 0xecd73b35cd618fb3454b0425d86813daf54c7a30c89009693ac2b64b055bb79b1d304b5d03004c064ab502978bb54261864c0b3a5608d164a6c0e6e32531abcc0623)
    (k 6 10 0x1cd102a41b54da88cc1af8c6bab64b276bc60a2b6486d026b5b12a4c7d9a183735b6113472a9683569f8d0b))))
    (splitAt 106 (splitAt 78 (k 5 9 0x2d29799188c872444d2bdb9b5b8e175b144cc4033aca73acb73eb6fac98f864b4969d603)
    (k 6 11 0x29dad2f691e3a44616f4e76c2d16fb7c5133fcb016093021a88c19be4c3e4c08f87097a38aca7301cab4c54fb85f24c019eac930c2c6b))
    (splitAt 82 (splitAt 92 (k 5 9 0x128a5a9864462b0344a254373c589147cfb31cee9698a4c92698e00052eb22b4c601cb)
    (k 6 10 0x392b7ed183581b6dd49716992d81f8d9067bcee5893c5b0c80259cd83cae103078e59d7691e280cc56d6384818334602972a3c052b72c99e2b7c57540dba2be0623))
    (splitAt 92 (k 6 11 0x352d42ca80a1d6dfab4599601549baaa97c2d956988c9681703b288e861906f9159a80626e93a117dcd5ab32dcb)
    (k 6 11 0x11c213890082a25fabd4b0722e3ed2a6a317a2df6951904e740401ad609acb9ed5b16090e0173664b4cf5ee1b50b0005f6b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p135 : Impossible (0x40000010800300000000000000000000000, 0x1041169141041000000000000000000000) :=
  (splitAt 78 (k 5 7 0x1d95aebc80a49b5c286a92e96f825d1baa88f2b)
    (k 6 11 0x66600a52906bd7014b24a17244be57245951e5a5e264b46b4e6691721a1525e8a2c12e10d92f2b1397a149056b5f2c91ad81a31274c905ee90be4b46b4cc6ab49925a623))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p136 : Impossible (0x40000010800200040000000000000000000, 0x1041169141141000000000000000000000) :=
  (splitAt 106 (k 6 8 0xea0724ba76b919cd93951d275c34672bd4e9f3fd6d60921d17b9d3e57860a5e0c39a4db1cb0ec8338603c72304f01e663)
    (splitAt 101 (k 5 7 0x45d39b5cf04cce997c09375839300385023)
    (k 7 12 0x921aa0c9f952c50c8b582400b3116196390b459ed6491223365602c70435c1aa8c5984ed74f509461f9c960a31d3b5f6542ae0fb3c721c7089c2d67f842f085067e2c9daa3229fad8e15cf06cd4b655511f90105925973)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p137 : Impossible (0x40000010800200000000000000000000000, 0x1041169141141040000000000000000000) :=
  (splitAt 88 (splitAt 106 (k 4 9 0x1d6184de29e4499180878233049504a8b)
    (splitAt 66 (k 5 7 0x8506eaa41548033e1dad73b521e355f3c480863)
    (k 7 12 0x2d49bd25eb555512d938cc98158a6008c569304ffc8853e5643e521e09821c05215c7e44644fd4442d26725c161649120be121b8952668340232008f97d6008e4bfc887105ad3)))
    (splitAt 80 (splitAt 66 (k 4 6 0x72ecd7190de1f2f8e120cc721463)
    (k 7 11 0x119ba920db9525d4e32878ac9705f58325f55cf83264bc7498292318e42844ab8c36d1e43e531e16c94aa4f316f4ad2e93049415888ced2308ba272b8221b6d6a6ac1e430a31833))
    (splitAt 82 (splitAt 68 (k 5 8 0xd6999524846ba385b9525690085e8c2e158e6c3139819ae8d4b)
    (splitAt 72 (k 5 8 0xab27b16afcd574ac7d613458a5aa3c82e4b86835efa64320a4af2f5e40f34663)
    (splitAt 60 (k 6 12 0x7e454922463ce064f9f5a264002e6e9627e619ae4484c7ad19e5799b393242176926f7c354a7059ad884aa916fcb102946ec2013392cd7c856e33a221a24c26c8a2267a3)
    (k 5 8 0xe473e5aa88c99697ae2fa215f98e4c6a5bafd183552d2b))))
    (splitAt 94 (k 6 9 0x26d6ae24db8791384f8d8a5294ea6fe4199853dd6c0adb044dd4184cf0b94a13a60b04d1fa3f1b0c26d171ebb8ad31c67c74909be782fd6c2160cceb)
    (k 6 9 0xc6b09233d775a0cd22303a99b258330c81793d5284c384853f1866882baa608eb75a047a92f0b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p138 : Impossible (0x40000000800300000000000000000000000, 0x1041179141041000000000000000000000) :=
  (splitAt 118 (splitAt 136 (k 6 9 0x2c877252ae2ff261a1b40b9f3925ad154897ef196eb95f434513cc785beda22d451ad5a1231d1126e9659262839ad3)
    (splitAt 124 (k 4 6 0x18aa21a485107a30b25b2481cb)
    (splitAt 148 (k 5 8 0x5572549532cc50a419ad079a2ad12b54b5e9c548531ce8caf0b15a24a3)
    (k 7 12 0x266d865506ee4f86ad3140060e42994b4f06aab4b44ad15af4e053172bc2cb38b72f5ad46eafdc4af2e7e130503cc95fbaa89644c95fb892892d32a3786032b5515ae598dcac2d0709c2d1953))))
    (splitAt 110 (k 6 10 0x1271746d6014680d097aa44982846cecbc5fac23f146b0a543913078c5685e2c5173ecb08a92d6bd4c5e8ac4f1018355a512fd5ed68e8b)
    (k 5 10 0x2da69ca31a239018e5152c17ac2cc649dbc7289dfe4a58e70b3180b2427a3)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p139 : Impossible (0x40010000800200000000000000000000000, 0x1041179141141000000000000000000000) :=
  (splitAt 106 (k 6 10 0x75a1792628797991b97cab472418ad4a4204b9f15f8f7365ab15e386e8dd5923e2cae82b21034563d95d097230b)
    (splitAt 98 (splitAt 64 (k 6 9 0x35528f7f2a85a6198a163970b6831d17ad4296634722591399aa413419d77948308361341bb530a418e502d10b)
    (k 6 11 0xd0aebed20371980d83e4b2acb01a24c79a17648b965030f3307a092fad186c457af6c46110b281860cce6d083fb325ba506e5b2583d296a3))
    (splitAt 94 (splitAt 80 (k 6 13 0x3528c606cb52274982416dd192b07a061ba89470440d5a4025632260cf334464b61adb6417950d8227f7ced83d09030d928ccd98592d9eb680065082dcb)
    (k 7 11 0x2d47bf55ab9f2339b95e6549688335ae486f445be404d3658d0b19a3dec064078ce680a1c1eb9caed6c86c462163969bc2c097d6197dbc346713768fc1c89784e10341e164b6c4aa5286569906f6742ce6ad1d51bfd40c2d0783))
    (k 6 10 0x4a538d368729063928c06a65199b107cb428a1388bd5f0b0602d4e09ee5d8e926ddf6ff119b0e1b264ad5ef52dc916c033c2c5b97e138703))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p140 : Impossible (0x40100000800200000000000000000000000, 0x1051179141141000000000000000000000) :=
  (splitAt 106 (k 6 9 0x14c0fcb9fb59025a337cf74ed6e580dc221f8d12d35c979cb20a268970f0649804006c2e0dc765eac5f0a15e314e0e8b)
    (k 6 9 0x9cf07e2d146024b910b0b65b140279326cbb1ac108b86c519a54f81f3948585da7cea590dc76972a25a5c9f9f0520604d72250504d21b2407ea410bc2f4b))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p141 : Impossible (0x40000000800200000000000000000000000, 0x1151179141141000000000000000000000) :=
  (splitAt 106 (k 6 11 0x430c0eafeb8230d3e780df25480001e1a132dae146b9fc881b10b2cc1d09c3b2d549bd90951623600a41ba161340687118c5c54a79419c0f8623)
    (splitAt 98 (k 4 5 0x99cca9610b3cc90e163)
    (splitAt 110 (splitAt 140 (k 5 8 0x2b5f84dc56be603f339a8311866c0130cc295edc8aa2ec4288c4b)
    (splitAt 88 (splitAt 148 (k 6 9 0x649bda89799b3f9604455bd152b4521d96aab7c2d2d04192c082e4acb868b5a60c05be1a2d156fa16592d8dcb)
    (k 7 12 0x84439ec218bc8395a89e22c9c0b4c0cd93941c157209744c96c0f1aa86d800cd181858a88d01b96fccb6ad03715b2b145ed7c6fcce72a19f3bf30b61c2d9eb420b38545ec65cd0b))
    (k 6 10 0x4e732030ab9a26c20fcdf6c906d4a2dac32e00fc78f5f840cce6cb2a00feb855a4258ec90b3cab6ac67364810858fac3360b9833)))
    (splitAt 122 (splitAt 88 (k 6 9 0x12d13d320dd07690e7954912ead32d7f1065472bf585a168b9549c2dcb87634b84706e29200dfab5c9013c96c1c81730cb110cae0b8623)
    (k 4 6 0x199a103658b4540ce33c3))
    (splitAt 88 (splitAt 140 (splitAt 72 (k 5 8 0x109ae29f0a2786d63a964cfa94bfc9cb1450b3cabda438083)
    (k 6 11 0x45ca456b628493206421e581e6d9e624895cd07092af59a135cde99656a298a010266b951a97990bc7b96499d27a9d7169ce7f2438a11b294015864813381833))
    (k 6 8 0x41b69d2a03384a8fcc268374382a4b4a1d1381ae5d472efde890369a235f988dbeccb9ccb80cd0b))
    (k 5 7 0x68a32030b728566931060cc96ea58173a919c660cd0b))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p142 : Impossible (0x40000010a00000040000000000000000000, 0x1041069141241000000000000000000000) :=
  (splitAt 94 (splitAt 118 (k 4 5 0x312aecbc3800b619f963)
    (k 7 11 0x1190620da1aad1ac8f41b4bfe4a53601ccb81360483160975847a9416338a788b29548888cdb3408b2523c56ef746795ca7ce3c75b63951eda4aaa1c1624db6d1d40d3660647e64abc320233c59198f2c94688f2229013))
    (splitAt 92 (splitAt 124 (k 5 7 0x48ddbe0fc1b03852852e9916c912f834aae9e58e53914cea6b)
    (k 7 11 0x2943bd2f9e243adaca8c6b541cc6b57566376969a27ca99e6769d824fb245c938c7635493a536ea5c950c8b2564b178c45a6b5d903da7cb5fd5893ccc5315af912ea5f968cd134a04eac36c950d8a8b))
    (splitAt 100 (k 6 13 0xb343b476d0ee98d076f56f99be06c709b2292d5e4eca3a3039226a06e93adae0b5541a94a523f3d41d630711853)
    (k 7 11 0xed0a3141010d543e58b7ced4926f314325f4d09afcf95a899ac998ed62814047959ae30769337ccdff463cb8ccdfc0466cc9409e0fd2c4899bc9bf84aff20cd72b44a1e6b9126563b4c60cd52b05254bc66cc2b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p143 : Impossible (0x40000010a00000000000000000000000000, 0x1041069141241040000000000000000000) :=
  (splitAt 94 (splitAt 66 (k 6 12 0xfb6ea09408f256a12eab14c4bc91992f831cad551ee8c9237da8dca8f9c932740461b68784a48d1bc4f0ae11a745cab5ff9f034e3681319e38ba183)
    (splitAt 48 (k 6 12 0x227342b1efcb43975bf8e546ba50292ac339a158f3e51e0d645a2342b7c0566a340cc1e568a3e34a842b42ed7ce178d20b)
    (splitAt 60 (k 6 10 0xa50aec19586b3748d70a30a50a300e63cdb32ac3444b813c839924421724dd235f8987a7d38cc48d5a2579911823cac5695872a34c2844fd28df6a54c6d4220b)
    (k 6 9 0x14d1a0bf535caa1a4adf347b26eb82fd9ba6ad474a3c7add245c9224cae0879e3751a267e4398ae5783))))
    (splitAt 88 (splitAt 66 (k 5 8 0x2aad0ce3455e063c1b30bd16c26cdd60623551dbe04743)
    (k 6 11 0x7e408f5d92650c72d922ff963b46b199302b41b026fe0232c89c54cf4dfac1e4150c76d1cc3d7f9a1891ac2b667e97a9c9377a872f33c0d96898f1ac2b5511833))
    (splitAt 82 (splitAt 66 (k 6 12 0x2a8538e612942a98f19b7aa5531e782d06c0554aeeb8c91794cddadd47245cd40cd698c6b)
    (splitAt 60 (k 6 8 0x95553ad10a613476c0c28c2ab2550abe33a110584d63e82512d9e06c931dd7335ea66ed7006b)
    (k 6 10 0x1a4d3e74a0a74962cd528d3e3baff3e71105d54ad1e0927200d66a6dd89d668c251aa8eeb651105926ab64c94d1882f4435ad3)))
    (k 6 10 0x4983d8912202beac010c5bdf4a1c83b1d8ad44ec7d6d1e30d69d28863a9743aaf576f449174ac119d2b0a2c15194401eb948ed5281d0c6b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p144 : Impossible (0x40000100a00010000000000000000000000, 0x1041079141241000000000000000000000) :=
  (splitAt 78 (splitAt 118 (k 6 9 0x5ad5bcd8440a837f9d164b75ef37ba09143e796558294d71c2b9ba93329b64c2a06334d9057463)
    (splitAt 146 (k 5 10 0x89b8ee51f9f503a04782459c66d6d8d3e7b5957a99ef64e5a64fa1ac28d6acd51f026663)
    (splitAt 153 (k 4 5 0xb4be7530322d7255b65938cd990b60f26663)
    (k 7 11 0x1e92a00603237b05b05ecc32158b066b542d83c6904c4691182be668b039da6f26950280fa931a13a4d29891b505c8dc2670ab3e6d92e01e4698e4ba5a50e723688fe5bf46331b4a37be67b0066cfcb))))
    (splitAt 66 (k 7 10 0x7e46a168709bf65eb01b643253bf3f184a1992da809d28d09982802a3ad060a0b6e945ce6c900ab4648f99a6011f49fe30a2f558e7cfd99ac0167e95ae4b1cc700c988c32c500d5d69deb4e180c58d62a74044ac2b)
    (splitAt 48 (k 6 9 0x7e554668538b6b6271a0d6af3c7bd552a4fa51a1b32662355926bcb36c363d7c48364e513200d2ed821a0a7c42a8a0336743)
    (k 7 13 0x195a829d992d1205f8bec807ad9205ce89943ec8cd18da10b2b9e99225146d5eb4980492e1214de6ede05f8b0ae768cd026837ced4947593107e95aca0a71677c4b9dad5e567ec351380e729c0ef6b53d24ce334336623))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p145 : Impossible (0x40000100a00000000000000000000000000, 0x1041079141251000000000000000000000) :=
  (splitAt 92 (splitAt 78 (k 6 10 0x24d0039319ac4d123a35f2fab44b73c8ced491a4d93953249d3ad126a3aaf5247d5182a0f02b)
    (k 6 9 0x4953558e047ac0f1b4ab94dead928588d4201a0f1324a01618305b8d73412a01a40bc173553c37b0c80eb5a66a541e1aa56b3608a352c2b))
    (splitAt 110 (k 5 8 0x1a41ba252b02e69f00a57058ac1e6c0c9ded487fd08026a3)
    (splitAt 86 (splitAt 80 (k 5 9 0x2897f2abe08738a9341be926de3459ccc8b5e36a027e9f294b9316b423)
    (splitAt 64 (k 7 9 0x542fd5100a01866ced756c6f9620a9db74a9646a75755ea924005048ccf5419da8072e0bb549bd5daed1535da85aedaa5a78873af34ed6f9f2d6819a27c848abb5fcce6d52938cff712216a5813)
    (k 6 9 0x22d5a57715b1d5e08806e89100df499cd66654ce689c2956d1e441c24ed755f57295a76629e47555f66c6f5e34fcb698ac6ad60cd0b)))
    (splitAt 78 (k 6 9 0x1e9f2ebca94be78d2464919aa4233a4ade6a8dd275aa246a48d26f5eccf552b84d01228d8641d251248d984a893ad2b84a8e0b)
    (k 5 9 0x4a44f0963e08086aa711c07ad9293586c4cac7ad352a1aaba58f65026b4d482b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p146 : Impossible (0x40000004a00000000000000000000000000, 0x1041179141241000000000000000000000) :=
  (splitAt 92 (k 7 11 0x24d84c14920c1c24061b60949010d156f62058604824521fd7d903a25880691eb5e0e338087c3c416b52511788061c248f120269982e1b3e89948b21f56eb433c7e0e4a94ea49948f65c2a13459202eb58334c85762604752d0b)
    (splitAt 80 (k 6 11 0x95ae7c2d1211683245fd70b0cc22e64bc1a9ebe19ade5433f5e0e4969a92e60fc5026fb51b972f69132183342e54183c7e2962a1723)
    (splitAt 88 (splitAt 78 (k 5 8 0x11359fd9bb447bf3150144e5691f232dab5f906e45f0d330796d1aec595813eb)
    (k 7 10 0x942aeeaba36895990b34c8fc60b041492faf5448470cd35c2526571f9c2681a7288713ae7d7f9e1b3384e7016c0fb28dca802a9011f0c26b50048f06b5053d2c59590fac3240bb82ad7d61946685833))
    (k 3 5 0x348d70a2d752))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p147 : Impossible (0x40000400a00000000000000000000000000, 0x104117d141241000000000000000000000) :=
  (splitAt 100 (splitAt 66 (k 6 11 0x196a1d432d30a04b84987228b1d674c61d470e7375c2680f2f06fb7f246f9c605c62e3201831050944b066ce13471221953)
    (splitAt 54 (k 4 6 0x3adad051acf14c3d101e6abc2c6d3)
    (splitAt 78 (k 6 10 0x1d612a6f5d924083f0a55f49a530d2282c1d0f3294c920fdca9f8c36f836e1b7c0d349b947215049e6694a9d0c46d1d4895a0e1a39030a3)
    (k 6 12 0x32d83f57a52b11ae44aea3aa52af61a8c311a3c82e868a236868a3cd28868a97bd7097ac1e25a87bf8b551aab52c256cb52ba94293dca1d291729e050f5caa52821b33))))
    (splitAt 88 (splitAt 140 (k 7 12 0x12936f2aa0984323e524dfc72b901392fb6ff0c0f7f0a0868d8159adb0f750e58adbee0c9a28f0aaa58579584d33f2c0fd2c4e5c1657da24506b80d61cb95ad6c5837db8529f83798e59b32083)
    (splitAt 124 (k 6 12 0x34f3764d0ce6b5ef41494a08a8f2f24d9724b968c82d068f1449625f2bd2d75205b844af740679780d0641703)
    (k 6 9 0xaa6cb4ea801091753a26aa4dd934340fcda69510252290e56d12060ce66f8da6837512920a1015369a6c12d0b)))
    (k 5 9 0x1b9baa215afb62bd1106240ced5cbfcf3048a9a9b183742f32846906331c94663)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p148 : Impossible (0x40004000a00000000000000000000000000, 0x104157d141241000000000000000000000) :=
  (splitAt 100 (splitAt 66 (k 5 7 0x1951214e0984242bc2862e326df6906b94143)
    (splitAt 60 (k 6 11 0x2b4c22fa5810d73a414808333454adc9ae5176be5a1aa8381ba6c8488654c7288510d0216b9d2a123)
    (k 6 12 0x22d9e8a958e42bf68f2864233844195361aa4a39851c2c8f958883ed41a173943d8f8284c9e14f49a68d368c01735da1a053628015ca852528a221c8d80cb60f259a68b41b33)))
    (splitAt 86 (k 3 4 0x648f2a0df490b)
    (k 6 10 0x16083369ffa7e7842e56f0c5ae442f1c8e36e5247522cc5a6573360b441ba17334197973cd8c08b0da85c128cc68c975212215752942d2b75b75246799a410b519a4848f4b)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p149 : Impossible (0x40000000a00000000000000000000000000, 0x104557d141241000000000000000000000) :=
  (splitAt 124 (splitAt 94 (splitAt 91 (k 5 8 0x256dbc204842f1d2e664397ca4bd4e59163582b9ea3)
    (splitAt 136 (k 5 6 0x3f387cca8f1e2f866609f38d0e706a5b289033)
    (splitAt 101 (k 5 9 0x11620af38ad0bc6bfcf86bd86d0c6894c1c305f8ab6e244b5a6a3e5fc8d7c1a24451833)
    (k 6 12 0x41a83469d4d72c56b0c2b324ac30aaac56f531e26c9fa89649a90f1cb0a1ae368320fe9e236713789bbfe5ab618ada0e5fe7829ed78d7830ceb71e33736e735877b5a8e58d28c8f))))
    (splitAt 100 (k 6 10 0x5a4949b3d0deeb0c61916434060a0bc339a258573368e150385d76be104997c0b382c9613640ae6ab3cc122582c98562d04a968912c6b22dcb)
    (splitAt 136 (k 6 8 0x394499e1d2bc48d7be46ed36cf88671344ae8d9510cc8b95166b4e546b46a865da76b469eb6a60d4b)
    (splitAt 101 (k 5 10 0xe561f963f8c83b3b5481964ce68573cb9a6c610a332661354f6a7834610ac6b)
    (splitAt 81 (k 5 8 0x2b7ab946ba5a62301f984120a78309b0b0c08a3)
    (k 6 10 0x3946bb2d414b485186148f8fb215ca0de8986a3e51ade6f1078cbacc72c06a033349bf7b0800cfb3aa6ce946b49ac380a5e0c8b))))))
    (splitAt 100 (splitAt 130 (k 6 7 0x4a69419b711bb5a650fd5f0d914a556590e46c8de20da3ffa481b3f9d97994245d2722a7e5a13)
    (k 6 11 0x24bb12893d424f69126cf54188983c6b0396a5431cd0c0948398ddaf4b61b47a2ea21be5b99922d0909ba729548b248961c73e1218b3))
    (k 6 9 0x24db4dd216f9aef7b509f9f021da76895dd49f9694629fc309a01a8b7ed04d81833c1f66175568aa0cf072445a106b)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p150 : Impossible (0x40000100808000040000000000000000000, 0x1041069341241000000000000000000000) :=
  (splitAt 88 (k 7 12 0x276dd1643245b0cd6f9fdf085b729b9b029adcbc93322c7315c5329a89e191e0b48fda323031dabdf158960b4b99583706c5089f1e0e1c7501917c98ac465b6288a5bd2d5ea004130572a039ed3d60a832fcb)
    (splitAt 92 (k 6 11 0x74df7c495e92351e9d2636accfacdf0d4cf7ae2b1c990d379af98be964845ed19689826f348319287aeab)
    (splitAt 86 (k 4 7 0x1075988c1128b495a385a2a3)
    (k 7 10 0x1c992f3b4f8d5ced9a3d250532cb15d6eacde99597ac7b827c72ab7d2996947ac2d873b6f2d5df093bca202d31baf56c3ac8063b8d474bab24c8f424552a53a5512575829904941d029de65be529b0eab))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p151 : Impossible (0x40000100808000000000000000000000000, 0x1041069341241040000000000000000000) :=
  (splitAt 86 (splitAt 72 (k 6 8 0xb25d29aaf7a80260b63568b35f1da88d86391c9d7e22bd5c6716aa9587bd69877583)
    (splitAt 54 (k 5 8 0x10760bb32af34b33c6c356928959646974293bf8bc18cd02ea3)
    (splitAt 48 (k 6 10 0xa9b57afd5825634894a0cd52e8b7c6f594e54ea890baac36a2a7d87ae87160c66865ebc704c0a344425ea0b6e77c1b2a555603)
    (k 6 9 0x66dabc6817e944a4820cd639d695b0d518654e19618176cd0f2e3345f394115ac4659539331c9d783))))
    (splitAt 92 (k 5 7 0x764ebb385bde07078aaae9739549c2deb11d643803b2b5be44744e3)
    (splitAt 88 (splitAt 106 (k 6 9 0x386af1289b8881ab0392a7e00099aa88d4b55d60644779004cf0b7501ab55dd029dfc5ad3)
    (splitAt 122 (k 6 8 0x44b6ed5d7097beab3e7015bbcd603df559f0549bfd70d9992a340462bc72662a29104cf92c0eb7af0b)
    (splitAt 118 (k 7 12 0x232144db25f11d5ed6bc1cac28ccf570b7c803e2d14d00b581b25a6366bc966b48fe2ce81469fb385b753963f2ae9e9ce4799ac0f1f9314e511352c72f961dd1f1a691e03267190e1f0140743)
    (k 6 11 0x7354936169332cb56102c37e07582d42e1b4285cbadafcb55a441c327b1394a67b55a5cc09bd603))))
    (splitAt 80 (k 6 11 0x119f0d474047be8008c9905068c008e335ba6252411b6bd31ceb6dabceade13745ae38c890cef5be57bb53666b35ce4c7a63851d2d575e17a3)
    (k 6 13 0x1c963c282753cc6877daa23a718cd0ae3358675a3a5a263c66911c79e24a24db4c224138dbe31014c176912c404b19d6f5ca99e3c15aa5f670b63c57098743)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p152 : Impossible (0x40000000818000040000000000000000000, 0x1041169341241000000000000000000000) :=
  (splitAt 112 (k 6 12 0xf92212a802e75aa8cc449659a6ed443686f50d95009a1ed35db414220491eb32ca9de6ad77a1adb3437e6eb628bb449f90106f50d9914352c8b)
    (splitAt 121 (k 6 10 0x22fdfa006e4c68b42f3248f17a804263856a0a48e5992b1e1926d42435813ccab75254023c581c300c6993a120124704db3a25615198deb)
    (k 7 10 0x22e80da144a663609bd3e4ab45d1d92bf800e4516a94cf920c03e44a4684d15d28742663ecf64b6b5644e554b95d1a3146e0cd7630d52c09a0e169f0380b65365ca4b9ce48f7c37a4a49623)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p153 : Impossible (0x40000000818000001000000000000000000, 0x1041169341241040000000000000000000) :=
  (splitAt 106 (k 4 7 0xa634466078aa23c6a232c7150a774e3)
    (splitAt 118 (k 6 8 0x2e5b204d723cdb243146a86458ad5a0ad527ea3c7ad1a1c970a44c36e2d8dc0f2dba5435b1b8f1e2b14950d4b)
    (splitAt 110 (k 5 9 0x6aa275b4c525633495410eacb9c98d1a07322213a2)
    (splitAt 130 (k 3 3 0x15b59a190)
    (splitAt 124 (k 5 8 0x15a47f1c4a00ad12429299aa5e29d493d763950a61195191e43)
    (k 6 12 0x254ae0d349bf0cda6a9fa9c5f9f5acc9b50d39e3c16992c0d36b5e15dd2c5e02c9d6f5a6d6a14cd1ab6a49911d2d41460a08b21c239b1dac0d5416c624a086e9021d5150ccb))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p154 : Impossible (0x40000000818000000000000000000000000, 0x1041169341241041000000000000000000) :=
  (splitAt 66 (splitAt 118 (k 6 10 0x1092a0f18ff50a66a59726336492f2a789668778422352a12fab4182a1c8659622ae334b2c43cdc9964884bab864f32e86bb6c06da2e3c41ce50e3c12e7305e9479951128783)
    (splitAt 112 (k 4 9 0x162bc64bb95190884982f962404)
    (splitAt 122 (k 6 13 0x8dbd5c13e31e30d51ae68ba1ed35c99866e943c50f5967cf0434d1683956a8250cd6cb72ae1ade8695353848ad1231d041c26889931bd783)
    (k 6 11 0x18681723dd365c10981db3b9b241d0d8a2708fa7ec5309e8e1a29012cc6e91242edb5384582e8e850d0e170490ba3408b21c8e86f9caa08937cb680092ca421374e365d16e3))))
    (splitAt 54 (splitAt 86 (k 6 10 0x99e047a100ec34a909ab45b8c140905c56a502d9e54d421156ca5442967abc3b1ba47b966ce95e05063)
    (splitAt 106 (k 3 3 0xd209c18242b)
    (splitAt 136 (k 5 9 0x1b6a124e6417d0ac9001eac901189ef2c8562b408c543b18a4aace59b2d08e3)
    (k 6 11 0x1d924810c6b000e2cbc511873353bfce351900a323ead9c43d75991ac1c9df643cc2bb591d91065d0c8b4c81083aa1983c3ad768f0462b64e37beb343b5320ae4b))))
    (splitAt 86 (k 6 13 0x1a44bf111e07958221289c61b528b36b9e65d98cd1a3d780a64046cb810a55c9f08cbde59a243dc8a4dd23cfc51395de71376888878b03ddb047a4a25763)
    (splitAt 94 (k 4 8 0xe59439eab0e2f38adf3856f4a08b)
    (k 7 13 0x19596e051aaa0c713d550fcf66ea98f558a89a16cb873a6212f16fb401e7190aec474e3842b8adc188fd42ba128d1bd659b0656a65e7d66ca2799da6ba648c763327aed5a9826c1940c2b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p155 : Impossible (0x40000000808100000000000000000000000, 0x1041169351241000000000000000000000) :=
  (splitAt 110 (k 6 9 0x2ca5ef5a9a2f528484e52810bd12d10e12e072490915096b026034281dd052c978c916569a162301b17ed0103bfa428d4a12a4b422cad1668b52ccb)
    (splitAt 118 (splitAt 72 (k 5 9 0x7a48f9414a501e37a52142699668e838b34c971e62e5681eb)
    (splitAt 48 (k 6 10 0x3a99e0a4492cab0dde64863489bae575992df9e3893e1960378625d2baf1ef400159314808510c7982f42cdd7c483)
    (k 7 9 0x10bc77a1cf290e1981e639851e66306397ee248073834cdd10003cca9e24f949de5001c919749923189cbe48cbc5327ef0b82cf12ca99652b2cddf34e2a4bd63cd36ea8505344dccf8f5e2c971685ad3)))
    (splitAt 112 (k 6 10 0xc4dd00d57ad46a8938f50e97ac2b4daa7e205126c579512581169ba9285495d60199bad512784d0e6e9f25acaf55eb8b16f8d5c34e80914e2e96f8a3d5023d7c322dcb)
    (k 6 10 0x4adda2101c8f422662b1ccb0a9d20b68b0a3cd6e3505397c3454260a045ae5324997a50a445e25e8b2a3b212c5285e9663))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p156 : Impossible (0x40000004808000000000000000000000000, 0x1041169351341000000000000000000000) :=
  (splitAt 80 (k 6 9 0xc58e4008881082d70a84ec2a4b6d821812470a4ab452ea64ab475a0472eb9d27439ff5d274212978ccb)
    (k 6 12 0x26ad58a2b5daa21a6143a2c9d6aa332cad7a5c66c79ccb83a992a5093344b4e32a5f8c69ca853ac9d7ab87e9723d50a04d62eb3e246e5a0))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p157 : Impossible (0x40000010808000000000000000000000000, 0x104116d351341000000000000000000000) :=
  (splitAt 80 (splitAt 66 (k 5 6 0x1cbd4c50270fb3802bc663428b2c32ce0c0863)
    (splitAt 78 (k 6 10 0x1491e11c970e8a500843b15ced7eb8c91c4b930b275813868911132af925e3ecb0be629168c9663)
    (k 6 10 0x18dd6e4c7a61aa4a63d0574073a5ee64e25a5a72212916e9bef432b21c24cf21211f8a028657e912e44f164b022d3)))
    (splitAt 78 (splitAt 68 (k 6 12 0x35badcd68f3e552c8fdcc83e700e7aa232b7485f259ad33e8d8f0931a549219ae8deb54b1ce98b8b)
    (k 6 12 0x13a56086d835b60737f5aa4efd3f0bf275a072431e69b48827c601053a4cf07c365bb9e1dafd749a03c5221e0d0c754f16f55cf178f24ea95a7c8c2478e3cf4663))
    (splitAt 82 (splitAt 68 (k 5 8 0xd3a1538de4985ea8879be4c609330a59249822eb61a8a1e14deb)
    (splitAt 124 (k 5 8 0x3980409201e9698e54ba4ad792e252c1965492bbc9d1360dba1e983743cf0b)
    (k 7 12 0x730c104017ac2c55ef00b4ed54b35a4099a46b5c963e266375456ebc6713d297093236bf046b4c5552ccd492b1c9327693169a960e1c60ad223108c487585f0c722af7ad39e254cdc1eac1c9b0e479e950c2feb)))
    (splitAt 94 (splitAt 140 (k 5 9 0x253e293858aa979c16efe27ac2c69e25681b72b0bc1ba4405315be0eb)
    (k 6 12 0x5215cc6a50e8f99adc38d38b15b20a9a542c1ad939534ac5738cd8fac73830ac18e923c42d06b48fca42d185ad2d3bcc4e297e3618a8a8d30a60fa150ae47f8fd214604798eeb))
    (splitAt 98 (k 6 10 0x1cb5528e64be2c1bab37c6091efa523eeb0014e36fe5eb074276930d48849f8d86eb5c7bc152ba06b09e1a9639e2c2ceb)
    (k 6 9 0x3abaa9729e3d7099ca7c62725a6acc266a41cef1fc2397910918d4bb1d4dfaf1437599bc3c7a3))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p158 : Impossible (0x40000400808000000000000000000000000, 0x104117d351341000000000000000000000) :=
  (splitAt 88 (splitAt 140 (splitAt 71 (k 6 10 0x76406377aba2c8138b359a62b5e8a7dabd779a59a64ccb3fdd06cce947204e4b2883b609934dcb0ce552719f14d30b)
    (k 7 14 0x8bf95a68b858658e14c3e4b8868a582d8ac25a896135bbc53f965148301b67a3346290e70a8dc39d9b2cb9d28d26bcae130eb3b74feef5e57eccb23426e82123dc9882b8e5ad3c52612410785f3301b4903e338478a481eb9563daaeb45e2c2b))
    (k 6 10 0x99af7d1d05170cd1103f335b8ad5977482c513c6cb44f7eecb40513b4eaae17e3eae930313d9b3d977425fcda27bf09c90663))
    (k 4 5 0x9531a142585a2e1e43))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p159 : Impossible (0x40000000808000000000000000000000000, 0x104157d351341000000000000000000000) :=
  (splitAt 106 (splitAt 88 (k 6 8 0x12d4ee8a0311a07eacb6caa05024b5a172a47b2d17fca8727e68a8f1ad72301b4a4dd68a50399a8a852dc96b4cc0427c3)
    (splitAt 128 (k 6 9 0x39432141a3969056168dd3902ad00de190fc6934839073c5d7e483970f86ed1a8eb7ce8f0dcb7521ad6a3)
    (splitAt 136 (k 5 7 0x2289690e5010850f090d99a902db269a03426a3)
    (splitAt 80 (k 6 11 0x1f973d6fd5426397572753a8574270cc85a76dbaccc3381bea9ee997522d09d55ccb693372cd6907db6e069e6eb499852974368865e868968a14427b94501c95f2952b896b5e1663)
    (k 6 9 0x68f71c8e58fa5b910666ebe349d42b4095e26e806f2a71e9e386639a66505085e755eb0ae068ac7b2ba12f0b)))))
    (splitAt 98 (splitAt 124 (splitAt 88 (k 6 9 0x9b4ef23fd69d496825504913346f834500a8227c439b526725b33b52224e579e6ca67b4533634226db3c8b0a6ebdc12a2d4b)
    (k 6 11 0x2cb90e58e808050f3a4b1c833345eaf96cf5a42e52143a847815910c6852168ba58ea582d863b96834ad14cba280eea8a4bd241849333454b45b592c8396a3))
    (k 6 12 0x39a2fd589bafaf550e0aa582b33e1e1e14d20b44c92477e6a30587128a65d58a2e0be401f9e0e1415182a30060f8723))
    (splitAt 124 (splitAt 80 (k 5 10 0x56d1e11f948108323c7a7e7f347844ca74c1741e178cb1683395b330ceb723dcb)
    (k 7 12 0x5e469c4158ddec323f2ad50b748120ba0d57806dc3dcac76a3cef234c27a220e72b26733676b1c0985a0f064b5cb8f35c32c3e275bade83363542b86f595d0d862d3d5842dd34587b1f8ae9e907e3))
    (k 4 6 0x4aa1f7951f5e1f92a2ea460ae58751c3))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p160 : Impossible (0x40000300800000000000000000000000000, 0x1041069349241000000000000000000000) :=
  (splitAt 100 (splitAt 139 (k 7 10 0x25c3b162e761ae580569342fd0a97aec69710725c26139ccb8f7be5ef99b83d1b25c7a9d0442e300ae973ba0c29b4d1264e733382dce65769b9c2a603648512f2cd0c681cf17cc1694dadcb)
    (splitAt 146 (k 4 7 0x1c85e4b746e01371dc1bc339d582d9198dcb)
    (k 7 10 0x128520f12aa5a2bd3331cb8c2f1ebd14881463ba6d3978b063c7280148814e598c0699e4157560bb5f739ce1fca14d53610333c62f64e0dfa667b5b968945616390c933c8da72c49c53)))
    (splitAt 95 (k 5 9 0x3d287c0e3d5009345b3c88bd93b5b109229f2b9ee04b)
    (splitAt 92 (splitAt 78 (k 5 7 0x1cf27cfc18562bde3983d466335da64c505093c52a79623501d603)
    (splitAt 82 (k 3 5 0xb581f0022024b)
    (splitAt 130 (k 6 10 0xd3496e9af368c3258310499aed7a7e904623dea424f79a3391a6c48ad7b105392f2ff24b418f592d0620ceb)
    (k 6 11 0xdb5e94f8f7712553afc8f9fa58e75abc5eac96dcd9755eb4e7421324c774851eb74f168305b842af2d5d51a645ea57884c3d50a4945705137cb06e3))))
    (splitAt 101 (k 5 6 0x6b2b9416c4c97186469eb85b2f9f25f29500fe7b9783)
    (k 6 10 0x16428a7c0637d2243a05be580da6a71418fd7b914f20e639dadcb74852801a1441fa5683219c2c5325850eb462fba2d453e4b71964f720a00fcbc1b13)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p161 : Impossible (0x40000200810000040000000000000000000, 0x1041169349241000000000000000000000) :=
  (splitAt 128 (k 6 9 0x11229f4c53338a7b9da83f29122cb824e26e71b9b5f28b965aadba12e34b491757835b9b58cd8ac4b)
    (splitAt 124 (k 6 10 0x1976bd171a6ca9f846ced3e1c1e991a41ee5b225f8645caa841a36c90d1a40e4d2b0aa6e10d28c4b)
    (k 6 10 0x45ae4fa0efe782df3ecbb4b70a9d245b2d2a797b5e6769d779c8dda20f9eaecb11be580d5255fe9f691173eb5234ee9a2bedda110950f11a7d5a6407d43d5f96d913c8623)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p162 : Impossible (0x40000200810000000000000000000000000, 0x1041169349241040000000000000000000) :=
  (splitAt 72 (splitAt 106 (k 4 6 0x266bd7a42bfa706e91a30dc649ea3023)
    (splitAt 118 (k 5 8 0x25234e3ae48128d782e9c2fdfebcb8580ad121acc70e73ebab)
    (k 7 12 0xd34bbe734a1bdf75c9f49cd6933529eb4c977ce52d130c87ca4394830d32243598c869021b391ae608765c2c28d7a454f2c06e951818933258d21f2b2c449b0f3809509712b25c853cb2e6e3)))
    (splitAt 75 (splitAt 118 (k 5 8 0x1296c8d282f3c59ce81a62ee9b2d2a4a52b50436cb2e8cc6d34a9c04bab)
    (k 7 10 0x891a6ca96e7b06344e50ace88d48f42a4c68944d8d13152305319ae8f19c5307d46f42f291227ea37b022d1b3fa40688d18d060f1ca9a31268ac71a5ca020c2c6d9d22123d48d30d2719ae8c4b))
    (splitAt 81 (splitAt 118 (k 5 8 0xc562a175e5341798255fcb86c9a068c6a943a8fad4d0fab)
    (splitAt 139 (k 6 10 0x152a91aba6a91a76624676dafdf4171b6a17740e2a4a980e7243486d133141152b067a921a80a9ea50b5a739fa66763)
    (k 7 11 0x5178e6334d8c86bd48c1b12013d5aa76bee60914ed58d12e372609f5f4b9ec50ee9de507aa00677933dda449da429ed643503e509c62c91d5aa4698050c7659a852840cdecfcb434baa4669d1b2f56938c4b)))
    (splitAt 60 (k 5 11 0x11be43350f6581df2f4d1a9d034d284471a241152bb1c25068318e42a47993023)
    (splitAt 66 (k 5 9 0xca33546734bd3699c48e98ac89c28d22986b904c565cc120195c635b2e96011a3)
    (k 6 10 0x11566a0518ad22e158ad0bd078ec6bd7fa304414e8deb857a6c80b083d09586d6ad3c83d0242b848d20c73a36511ad3))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p163 : Impossible (0x40100200800000000000000000000000000, 0x1041169359241000000000000000000000) :=
  (splitAt 110 (k 4 6 0x2f38ba5ca428f9ca2e2161643)
    (splitAt 92 (k 5 7 0x5ca65ba82e92448a7522e93c5250ae598c0680f4b)
    (k 6 10 0xd058263b27c60818e7cea30237447e13cf0a8e0b72cc68dd00d520a647daed00d8014e0bcced22e46320a344ad714960e10bd57072b4870a03c2f4b)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p164 : Impossible (0x40010200800000000000000000000000000, 0x1141169359241000000000000000000000) :=
  (splitAt 98 (splitAt 78 (k 6 13 0x32d74aa90123931e71364b0ba0eacb3d43598d1aba19b74436a94b0c8f92a54a2d032354cef34382ea6e8dd28351f2aad0a30ee994e6a86a705b29df05a374ddea35419a0d2b)
    (splitAt 81 (k 5 7 0x991ef2955666e4d1eae66a90d688e60b51b2b001e79cd0a59783)
    (k 6 12 0xad5aecc8da0c0ae846682968036b04af1b27960889c6d7a52d1a4d61a8c160a0e0a95911860d9472a14b6566635caa8d3ca8d656838b)))
    (splitAt 106 (splitAt 92 (k 6 10 0x2aa9c5125c254053ccf1f9992d69a347a2f4a029ccd4e4092d4b0632c75002cbc9b4d8025f5a2014113748518e7cb200db547d464f0b)
    (k 7 9 0x25a4b7cee5d2d11c8288385a3439a9c92c28d34b214cb20c4adcb51b285715b2121d61e83cad869d49ea764a9f2b62d11e40449bd909106697239a6441030bf1ded8c991d265e19c644bc2ce6c371272d4643))
    (splitAt 94 (splitAt 78 (k 5 8 0x256db62078c6b16d1786580c896a3651a64b72e9c96325b8206d912c8b)
    (k 6 11 0xc964913a4420d874946ea0b22bca0d1ba40258d70b28d657f5de48b2986b54170325a87c5819a7090e45e761ccd438e50f52c6be2f160e19f3c1ec3c9ab50435853))
    (k 5 8 0x7583e10532f651293d94290e1705e28524b8b2bc4b0724182d13f0f42c6b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p165 : Impossible (0x40000200800000000000000000000000000, 0x1151169359241000000000000000000000) :=
  (splitAt 92 (splitAt 118 (splitAt 136 (k 5 7 0x12c5793164df3d88a829d0dbafc5bed0eeec4cf96390392d9774f0b)
    (splitAt 148 (k 5 10 0xa95ce8a26d372885d354be6eabf3d7c1d70f82e59037cf97934a8e5e9c2deb42f3)
    (k 7 9 0x126cf4501a67cff581af029de60f74bc805e7c5b0d5582c78c525b4d5e10804a42c364912d328372d320266b9612f30702f762f92026685345c2e2bc5c1adc92c46e00a623703972b5060c2e07c3)))
    (splitAt 106 (splitAt 136 (k 6 10 0x5a9c2489fb5927ab04507305a9ca2c16e6439b4deef74ca859f2c969d603a51aec0e90710678fc1d1226e8bcf292ecb)
    (splitAt 130 (k 6 12 0x8535b6db0fde66b4861f44c53e5442a7ea828bf0d9255fc12e74f9727e4f9de7b424877ba1508683ab)
    (k 6 11 0x165106e9c7ac2e9fa1c727893e27096f1393c1b2aaaf38b6592dc7c925ae351c5256454f1c2373cb56b36e47caf3052a0e7d60b607d5b2d3a83a271607c5aac9765c3)))
    (splitAt 136 (k 6 10 0x18a395aa582c19d2c1ec14b1cdd313cd220d360393aff325d01130785e383148b61c5d28658a0b4c8d3a561ead960e4b)
    (k 6 9 0x212bdf57c88fc4e115783c545a54d924b5c9060fab0198d0eea4820856a052822a643c48a2bc880f705e883f324c51012feb))))
    (splitAt 136 (k 6 9 0x4a8530bea73f587a8ece47bc97731b74c3fa470f23a8dc66364a0f62c41bcac3f5fa89033c2c864b42819c20a656d350e54626737f2830b0a10f07a3)
    (splitAt 88 (splitAt 118 (k 5 7 0x2ae5f74635c886b9648d373c297782c1cb2c5e57c3)
    (k 7 10 0xd34a8434a9f5b26d2c24b0a717540c86f1faa14e66a001b970ce6e9d33c5d24e6e8f0b9272a4e87ce95d71725e9cbee9cbfac8698dbaf2b86e301a47d215b9447fc90c3f4bfac52e38763))
    (k 3 4 0x1aa220fd2))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p166 : Impossible (0x40008000804000200000000000000000000, 0x1041269349241000000000000000000000) :=
  (splitAt 124 (k 6 10 0x294d65be629c19d6895194857976fc258458136ca90309bed01418a4f5ba5db91f14e582c0dc9b2a06efc2e84b)
    (splitAt 112 (k 5 10 0x29fe272c3979cdd0883264d8f7424f33b4b51404dd340eb6cd5efe50428bd6ba84b)
    (k 7 12 0x12d02e7564459945c0358a3515a17a329bd50305b75b7c001aa541542b1bff2b5ff274a5e0dd69df85c560e128046b5ae464b681df57a809b0218ac52b58d3064b62fc38d06b71a67861d46ad95d36a0557ab658182d7521763)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p167 : Impossible (0x40008000800000200000000000000000000, 0x104126934d241000000000000000000000) :=
  (splitAt 92 (splitAt 112 (k 6 11 0xcc83726e6a94a59ad5a68d54d04bb90d29c12c2b8daa4b4a1d2937ebd2a95294b5a38dd62f755aee8b5e66b32862314d2f73a51a09314d0119d011cb)
    (splitAt 119 (k 6 13 0x84d110f2a488167ba409e9b2d87c4a3b377f1a586c167f12895a845c6188da6b1ce9bb8126b05b39c208d101f8dc57e65cc2456e3)
    (splitAt 140 (k 5 7 0x1a6b134d8ae4691f037db9463138a51954abf58069b0046e3)
    (k 6 8 0x2f26713cd227a9c7e90248d802354888afd28cc54a528adc704cd207224c82d22f466a23056e4d68a6440d371cb3))))
    (splitAt 95 (k 6 10 0x3d205c482306b02e092c8d5891900884755a25cf9bdd2226f8155c81533a8f46b913d5f21c6cba0d49b880accb)
    (splitAt 97 (k 6 12 0xa60226374a9d823839ae86fa5290ee5c385a241a21c28e6a52950dca09fa4964456f5d563b6169d30d7a41d568944e96b51e8c06e1ccb)
    (splitAt 100 (splitAt 125 (k 5 7 0x7a752e7b1158a6d50869a0ed4048428bc29d0de0c3)
    (splitAt 83 (k 5 9 0xcb852b66956c6f582b1e23c5d182d0dc8144b84ddac56c5683)
    (k 6 9 0x16b002f7a5139c2232737422d8b01b17a308817b9a0c14c8c35531391a64a3441fa7066a340a723646916dc91b00b9b1623)))
    (k 6 11 0xed0a408905a1560cb52e344e8c4b25b2b499b9f4393c19ab1ec85387d1a2dfae117ed0a4431721438e6b2b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p168 : Impossible (0x40008000800008000000000000000000000, 0x1041269349241200000000000000000000) :=
  (splitAt 125 (k 5 8 0x34aaa1c6ff4d5623c57c972ab14e56e334a814ed372abb1c8)
    (splitAt 118 (k 7 14 0x6c8971a2d28d1a9bef3a30e19754b732e30d298b0b5d50093aae0f0a341275645b2a11832ba218cdf9941a955634c5bab10c1a707a11d1c9c2418d715ba60e61b315a6da1cb594d62f2b)
    (splitAt 83 (k 6 11 0x33416ed60376fcce109319a67a024d2dd2358e719c58f5eb46ad29891264322db2c586d4201ba3cca0eaff51ce8c6b8add3b4c403715c68b5798c1a38af2b)
    (splitAt 146 (k 7 11 0x8a235ad366011f79604798f4b34c81a35ab51463d1b2d2a756814fd6eb846e02e57d78350e3b0a3743844b812315d66b74ee4e06b9ac95b26321ab5b776c99cd70887791aeac8b6cc56d962ccb)
    (splitAt 160 (k 7 10 0xc4d46690e80d08bda6c8e46fd1c5629caf1540d39ec6a54725ea2f1af468f81a23c8fa4632660a41564556d9d223ccbb0d92207332a5e538db3d4abd55591fc91beaa2bd1893)
    (splitAt 69 (k 7 10 0x29ba795d4801ad438cd36345abc80d11e63c5b245b0e562735b67414db261b7441329bd5edecb578d116d962ccb29a4189b794d2bdabf562ec5e530559157cd364cb55abf4653540d2aaf30b7194d0490f098645f73)
    (k 4 7 0x27394a376b7533e9ee11d121c10c8b62)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p169 : Impossible (0x40008000800000000000000000000000000, 0x1041269349249200000000000000000000) :=
  (splitAt 116 (k 6 10 0x728cd53a0c14d6d829cc5e0d524419266aac4b423c3e57ab889f94499d0d18bca1af57d3c7749d75e65b0eab19a334ab2e1ab0d11a66a14218bc50ac1a3463d1dcdad1224eeb)
    (splitAt 112 (k 6 12 0x54eb8faa35faa8c23bc696b5cb9d30f4b852550c3aad56af3ab6b8f5404e158ec4042e78a421586c4ea02a8f804c39ba4e8092351b0deaa9e19f264643c1a3)
    (splitAt 124 (k 6 14 0x25aef3c0a878617641c8d701a9ab55cad53906a66c1147a591e53456f528d2d068aa34aa99445d60be30887a3)
    (splitAt 100 (k 6 8 0x11b17c09c87333b4778108b91aa58e889346cb0db95a112833adc6d37875faac2128381a234db2a08623)
    (splitAt 92 (k 5 8 0x129f481de852c58371ae4880d0dfae956f81c3caf522360fc322dd50623)
    (k 6 12 0x644fc3ec6942a672b050c81320196220a32be1bafd58ed7efc6132c9722700bc86cbebcced08e1e57f923d008badc749ba21a3c1b292df390f05d69d527782a8f4b7123))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p170 : Impossible (0x40000100800000000000000000000000000, 0x1049269349241000000000000000000000) :=
  (splitAt 95 (k 6 10 0x396bb04f8a11f834b827c5059e2e9d2bf961b5af54d52534562cabe4ff1b2802bcb1cb9e341425c5639f188ded5893)
    (splitAt 92 (k 6 11 0x1a9f23ef554a9cc7203a00f90e4cb6bf038fd60ba0f16a9ea28244c72c52e77214a0ceb)
    (splitAt 101 (k 5 8 0x6fa7cf73eabf4c129e0b925cbd180dabf80a553e59f30183c523f17d2e5f96e3)
    (k 6 11 0x4ae050e725b35c66b5783c3d6e97a2e78748940c2b958245066f86af2d068a1475da4a84b14a796334b3159d6e58cd6a1200daae0b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p171 : Impossible (0x40000000800000000000000000000000000, 0x1049369349241000000000000000000000) :=
  (splitAt 122 (splitAt 100 (k 6 10 0x62d7be56ad3704196b2d4ad060b4ab398e41ba5613e5699099a0c4bd07f58a700a70b05f1b05e5c965cd9691edc2ac103)
    (k 6 11 0xd4e1e45e48f31f25886bc0f8c4c1e2781f34b825065ba970f81c829061d48f0e60c86eac4c3dd4e486e3))
    (splitAt 124 (k 6 12 0x6cb928c5b8792e180ba21a49baef235e8c36b968bc8d64321a834f0c872c06a01aeab3491207201a82ab64a0218b301a8b578d68e2b74c1eea408bca1a752cc8d40d68ccb)
    (splitAt 112 (splitAt 119 (k 5 8 0x293040a5c92caa51ac868d41624cd3244068eb)
    (k 7 12 0x18a144b2581cedcc592e1e9705aa0dfc39f88069dfc321e2c55024f572435c8d0e612ad2a40e115c8d12791d497cbd5d56c9aa6216629e64f895dab4f2155e5c4d865001d5a792c1729a390ea84992e6487552484758b3))
    (splitAt 119 (k 5 6 0x2d243138751898a624424c6bd1ce5d2458dee3)
    (splitAt 125 (k 5 13 0x86cada1c2594833bb93e6065caac81a403724a141158d6e7)
    (splitAt 115 (k 6 10 0xcb60ff484cbc374c1e415225d28a30216972385f0335aa2a4b06a1c6cb60e69cee497270d192d864b2e70c0fd2e5b8e17bf4f00b274e5c8eab)
    (splitAt 106 (k 5 7 0x35234cb7a8062b93aa0755c3d78df0e0d470ef38bc31a19be78966449d5723)
    (k 6 10 0x75bac50a205972eab850db00b8e583513b69bad1cfc5d60f04a06437a6f0fc9785ceab25a8517d2dd64b70725d3782f3ab1adc7991bc46e2f1ca9dcdd877d5603))))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p172 : Impossible (0x1000000300800000040000000000000000000, 0x41041069141041000000000000000000000) :=
  (splitAt 94 (k 7 11 0x5e4f8dcbc9f1b8535448ca704c53e47deeaaa59f276a40714e09801c049f361be76aebaa82dd377de7c6956be7c83512d464ad412aad29c4df281a0a6a87246799ddfe34a9b7d11f312cab)
    (k 7 12 0x790a51ad5cc20c92490ac4aab44c5ed9fa22c2fa7ea25c9ea76914f97cb12aadc749750efb46cd3695e9487b90c5bf8251869362bf920eab31a6353863b1434a9d314c39b2ea6abdae0b7cc125216e225c655e3c3567a3))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p173 : Impossible (0x40000000300800000040000000000000000000, 0x1041041069141041000000000000000000000) :=
  (splitAt 94 (splitAt 128 (k 5 8 0x6a81357fae6f1b448754371bab608d424f26c002db69d603352aec91ac4b)
    (k 6 11 0x85ef4a022505929f7f2806716e906ae4f00794d569f733b5001062a70802a0394c79924ce493a566ac33019a8012d460c5017bd280cb3f2d86bd01783))
    (splitAt 106 (k 5 13 0xe5b0cc3b13e95864a271a1cc327cd92e340625b5f064d532479b255985b254663)
    (splitAt 100 (k 5 9 0x10a8c2cae54c9b47f8679f8365c1f582d2e090084a4607)
    (k 6 12 0x12980562797e4c70341b035e8dbb258b1a017434dbb93e5b47fca82627960349b8a03308351a83d2cae4fbe4416cb589ae4694306031ac17cb0ee3))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p174 : Impossible (0x300800000040000000000000000000, 0x41041041069141041000000000000000000000) :=
  (splitAt 168 (splitAt 134 (k 6 10 0x4b4f2f40b202b30359af30d6c9fe7c82be4bd58e850ddab5a05b93c8078306c61d07536796068191a30d90063cc72030643)
    (splitAt 146 (k 6 11 0x3291c6695fe4534aff26e68dc6d68922d1307ab34e14cb55d67429961990c064b547248763052a0123)
    (splitAt 122 (k 4 6 0x249701239270654d56973cbeb45c1c3)
    (splitAt 128 (k 3 3 0x11afb5c9b8)
    (splitAt 130 (k 6 11 0x11243172b96fe7c2e02e7493af26e74fda1be5bedde7c3b8eef0c6e6184372779cee640e70defc37d9443043b9c2b93fae15b691cebe4b738773e4b6d23cb3c523d56d7e5953)
    (k 2 3 0x35e3b8))))))
    (splitAt 128 (k 4 7 0x3c9729fa0555e003838207cb54e3)
    (splitAt 152 (k 6 11 0x3ce1df20b4f990ecee1d68f1a902ae14afee6078ad6ee6423b8403475e24772603d4b736f31c9b1b8e4d568c4b)
    (splitAt 88 (k 5 8 0x353c204281da9c0169319903726ead465bc20714f52078530d4cd787000b)
    (splitAt 80 (k 5 9 0x15347d885dacc09e535070e14af0e186a6eb8b6589893b5fbdb6b53e0759ae24372603)
    (k 6 10 0x193a749a83aa65acb606d4fa65a2590fd4071e0325010aa6a69340364c6c94a1501c870a94e103726cccd403977495ee5d8f75a92a72e0321b8552bc0e358f3))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p175 : Impossible (0x10200c00000040000000000000000000, 0x41041169141041000000000000000000000) :=
  (splitAt 144 (k 6 9 0x2d55b820cd2c81cd71b34dc6f169588d2a321f04680f0bd58bc9629e34b048a6c5da9d696eae5f08e8d9b261b9cdb18910d46196104ea4cde68576015a5a25850c46a0eab)
    (splitAt 168 (k 6 10 0xb54e7d02d7a4e551533eedb7e8a6953f2c46d5157c9a1a9c4db5454fcb2556e55db9fd00db6800266ee37574b4aea811e7c3)
    (splitAt 150 (k 6 9 0xb512412a83036c9862012726db629e7925d9c30cb0559f146db7cf761e709455156b9561f32a68354fc3)
    (k 6 9 0x3a89553a8f375010b934ac868103c2cf441c8c621f8ea8a982d725afd7c9f2c0d8f90066654ee6b70169566412e134c83ea8d85962f86a3))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p176 : Impossible (0x10200800000040000000000000000000, 0x41041169541041000000000000000000000) :=
  (splitAt 98 (splitAt 144 (k 6 9 0x8b72099b1a6629b5a2d6a5800833cb8d2ca970b6cc93b5c17b4ed616ce05dabb24b3cd9d0784ef690bda542605556894095966d30585101ad12400fcbc302c4b)
    (splitAt 168 (k 6 9 0x3cb57b9bb5b4c1e064f215b25c8dba5e4280c0bc27aa350966713da0f37374bc810b2df6806059177939b74756cd587376b4bd2680800c1e683)
    (k 7 10 0x4b5784a8da7b9f215a940521a9e1364eb77a21cb0525c06b04d574b440a0b146ed695a27b94cba226ebe0058970e90f2cc2a6aae5ca83ccc6d866f6c752a297b49598de3c72eaf2058d5548c8b)))
    (splitAt 94 (splitAt 121 (k 6 9 0x32d06a8a9e004f959c92546412f113c07d5830cc54e25b6d03890548f16069ccd6f53524f021807c5b1e53)
    (k 7 12 0x8dcc81e478d97b1d3f6eae82b6c98343f82470abab12cd6c32d6e500ba806cb21a9e65a80563c9bd4076a27219294efd52325aa00ac784ed6a96d3c606e5a8a7b2649b5a55993ab12e0b))
    (k 6 10 0x166d6841682d685495035abdc2a841681d4925564c4b1add365e5244583768129cc4b04c1e24d4c9653420b04f52704b11839911c4dfeeecda654e625a0eab)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p177 : Impossible (0x200810000040000000000000000000, 0x41051169141041000000000000000000000) :=
  (splitAt 128 (splitAt 94 (k 7 11 0x64e3721b94452b058939488d9237db62a050970b669e00b05ee10d862f1a914df6a738680d93bc6a6058395842e5968b6db08d1695fcdf12378b3f610d0ac4beae1c5a8912e0b8456f980cae134dc1be5d3d3f005e53)
    (splitAt 129 (k 4 6 0xf224d464c974e7a7b8)
    (k 6 12 0xb9aa5078d4e6ebdccb20f7a47286c90a7002c98b7298962dd4f78241431cfab1a70354f022ee2a1ccd6896446ce52048c9696d4004344b8ad1c5cacb88897735b80782d6b)))
    (splitAt 118 (splitAt 144 (k 6 10 0x1c93217383aa9f6ce4d2ef06cb312e8889a6d2f54a1659f115369a4469becf868a0dc882580e869179c83376327411059c354993f4a1ef264ef22ccc691312cab)
    (k 6 10 0x7cd935396e240d9e564d38037c91cd8835a9b9341a1dcf8039202c9c2877009cfeb24826cd39c3))
    (splitAt 130 (splitAt 144 (splitAt 146 (k 6 10 0xbcd1d6bca2886d4e7ca59b5cdfd8291a1130a6270b65da26d50ee66890a270803364dd050899adda0acab)
    (k 7 11 0x62da1d842e156d2274293e50689d3dd68bda69c26749da20292145fd1501749dada2948dd1d2e8d3eebad70126d9e5a3cab8605ef349ac9adda2dcfe52659d17e9d203feb9cc120da62765be7a6b37966d696eac4e068772afcb))
    (k 6 10 0x2a7bbdadb2c0a1384a086d09679c76f2025d9796207d9227cbb26f9f3c96b17852ac4b4e654c46e054896de6c85ebc730bcbca7c3))
    (k 4 7 0xb798aeec2adad069adc1e5873a2))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p178 : Impossible (0x200800000040000000000000000000, 0x41051169151041000000000000000000000) :=
  (splitAt 106 (k 6 12 0x893e0142c1156d597d6f9f3dc8046b6cff502feb018884d9c00ab1e45936f159dc084ac5569e53b50023ab4e6365d2fea44a5f4469b64f1eac062147c3)
    (splitAt 98 (splitAt 122 (k 3 5 0x664861664801727)
    (splitAt 128 (splitAt 76 (k 7 12 0x3a53bb54101e1224366d1160b4de0fb42cf934dc48bde36916e36f539c8940f1682d01c38455a1cd79e5369bf5a95e764e15e00eae2b81bc51b788f4f1207a2ee6c9a661cbae49700e64be455d6534dbdde99397a703439dd75643)
    (k 5 7 0x425eb320369bf443448b7228a69b4912fac87858244178307e5113a43990c6b))
    (k 3 4 0xea02d3d5a8)))
    (splitAt 94 (splitAt 122 (k 5 8 0x56f501ff7ea417c7037233d7e650d5600c0b95ca723)
    (k 6 10 0xd4ea70be545bd5f8c96c3ab4c97cba7a794d1689053d7eac0bc1a36001f0a7303b289270e6d0baca7f5b26f34329c8c6b))
    (splitAt 92 (splitAt 110 (k 6 8 0xaa2745a1ddf2249c81fd78bb78b745a459ad11f0f15790289198670fe807e9d4c160764910560e0fab)
    (k 7 10 0x3e6ca05260ec9a2326869cc0683516873227c9f005938c8045acb6898734e7f5e253bc394edfb4bb78ac8ac1de5055a24bcd8b55b042a3670de729c0e4649c562cd900926c25b2302f34e7c3))
    (splitAt 128 (k 5 10 0x2a6aa833949b76202f838d41aa5e10e5895be56d1b146d3419c04e4cb2c1b270016e3)
    (k 6 12 0x20a9c81ea40e9981f5609165453c900170d56c030b36b05aa9932ba276a0582ddf94ac63e9234c1533959b311a07a48f70ad14dbb0d43b1763ca7291a1b139f0c4787))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p179 : Impossible (0x1000008100800000040000000000000000000, 0x41041269141041000000000000000000000) :=
  (splitAt 94 (k 6 9 0x5e48f6e2e545d0f3bccb37da27d8e1ea9140e5b208f47244b2af9355b93bd8665cacab0e768912bc5d66a278851a53)
    (splitAt 92 (k 4 6 0x10360f8d5e34749d056e312)
    (splitAt 100 (k 6 10 0x2532af4e069550f1303f495fb95af838c2894afd18646901a98a908f1d1853b5a8c9471a9b80553ecbe0b1c05a55d9311965868d068a6d60242aeeb)
    (k 6 10 0xa8ad28504eacf2bd38c123130ad7222c1975996251127c6e156c15ba26874b1d255dd7a3ac98aca9f42c08f42b7351a0168367ea57f03cc138e5d683))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p180 : Impossible (0x1000008010800000040000000000000000000, 0x41041369141041000000000000000000000) :=
  (splitAt 106 (k 5 7 0x8a1c2a63f66ce543e7d9a079d2d015006cb62874e3)
    (splitAt 121 (k 3 4 0xead47511b8)
    (splitAt 131 (k 5 9 0x53482274b6ae4a831345c28ec1af48064ac58a04cd9a488f721d8cc6a0c099038d6e3)
    (splitAt 141 (k 6 10 0x2c6af720534d6997dad2c8353850ae388d3345f95b8c40222b17c301ae6c8d899d2c0842c6636d76a4b29b88d6a5b6506e3)
    (k 7 12 0x2ad9718cd03f0d2ec4a579578851b5427023a7f96580cd74b3cf67876335aa1a7190d35bfcb3f18e3177381a04c07d9b1c0ddc9555623a1da0ca68d02d5671cc409b108d4021a9a5600b6cd9f1cb5027236c1f34cf0d1925e13)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p181 : Impossible (0x1000008000800000040000000000000000000, 0x41041379141041000000000000000000000) :=
  (splitAt 118 (splitAt 100 (k 6 10 0x81a072ac63864f1c406a31a1e8a269943d02bd95000ca9864f9395bcc9d2705d7a4cbb0cab71face7296ba4f1efc8e72c8182b7762525c66206e501d48a444fd939da2f7327c3)
    (splitAt 88 (splitAt 140 (k 6 9 0x329f0c5d695a432979b8d96567f084b25aab729415301a64b8dcb184d56e0493c56e574922c2b)
    (k 6 11 0x16ef8e5aa8dc08db0e2d745a6c19b2b8f1a0343ae5c6576ae24bd144ce689e0a0fd2c4870395311bb342b7240d54f8e37e6e358f26e0a0d73638005c263))
    (k 3 4 0xe4e9c82a4d486a3)))
    (splitAt 122 (k 6 9 0x10340fc00f09a422b0b4b04320702f46e217828e7395f783380ad02c3359a89f50ab405e8c16d97d6a407c1c783)
    (splitAt 106 (splitAt 124 (k 6 13 0x42c52b00eca9cc4f65866ca54e4225577c2e43a566e304c10aaab051205ee5db8536aab51a594d36310a8c80a1d2804d6b)
    (k 5 8 0x65a054b25b5aaa28696f302557eb0b74a3c00c02a1ba5aab5d5723))
    (splitAt 110 (splitAt 124 (k 6 11 0xfb718e31d5889ee7cac049a314c39b65cbc50e88b45b15db275a0f73b4c44b70308a0a5668855d6ca6cf4a9718ac5245e48882b1ac4b)
    (k 7 11 0x295898bacd1efa434cb24415b2da4d97d37f8fde925ca263425e0f112fddce8b2a482cbaaf1220bfeb972f2be122f523403c190d5a2a22aae07496e5244f01c245e1e9257b708aabe1e29102d5723))
    (splitAt 124 (k 5 8 0x3e6490350128308890e6248b84125af4b750392f4d6a518d09643)
    (k 7 11 0x11b01052e00a30e502797c0dda0268d81c2cb41ad6f981c35639077cb1369c3de645aa80cbcb8b783008b919677804b20e7672f40b5fa40e07c5e79467d98a6ae8ccbc3955c8f4b))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p182 : Impossible (0x1000000018000800000040000000000000000000, 0x1041041269141041000000000000000000000) :=
  (splitAt 98 (k 7 12 0x2240dd01e54c171ea54c1127263cef247e87bc16ab008903d5586e172695fa6f2ece98a5b44210095c8c16877321509faa046ee7c01aad3222b1c095cd79d937247b5351fad9219b93eebcc1680e26c51f700d4ccb)
    (splitAt 94 (k 6 10 0x18a64763516a0e23160e9c113582746099a49b83a9b646a28ef327a008f3dc87228b4a3c2c4b)
    (splitAt 100 (k 5 8 0x6e5168540da9d92a1180c4068ff38749a01469483)
    (k 7 13 0x7c952f303a17941aa884135a2b1f721c80004fc1854387626790502c1a0bac1862b53c0d03e06e16159b371f65001d15a9997b92ae4990a9868941827c323295775cabde942a4532d599ad01e711a946483c4c8a3027a3))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p183 : Impossible (0x1000000108000800000040000000000000000000, 0x1041051269141041000000000000000000000) :=
  (splitAt 106 (k 6 11 0x15936e79f04365a2e67d64860b76b8a4cad65cdc6f122d13d86a3969b2eb41ae3767493645764b205db9ad67cd16993)
    (splitAt 116 (k 2 2 0x8532)
    (k 7 11 0x1d5a6973650efc17b90df384a17b9e5bb80e2f8545aa31a45b0080170a078d05645c2e0d63a80eebce720332f4b0db95492e3aa338a02e14cb9cc54e407a5d8c17d3b44781fa5a865638534f56196e36eb06e3)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p184 : Impossible (0x1000000008000800000040000000000000000000, 0x1041151269141041000000000000000000000) :=
  (splitAt 116 (splitAt 134 (k 6 9 0xa6a04bf929c238f3fcf0e60aa97f9a1c0d26e202b5c853dec44e3812f062b870ae5aaf0b)
    (k 6 11 0x1c991a1cf123d8f132960cd3be89fb08ef933e386cd539dea9b8579916b6a62bca9c1043a49d0823d8f86d965bf41421c619d1a4de3a2414ab51f25e8f49ce1837210c4b))
    (splitAt 112 (splitAt 140 (k 7 12 0x36558e3426850d624fd55bd5690d2d321a1495a357a3a5964886b020d345ad444c9e5c0e00cb2178734bb08ab1c66cf72adc08876cc965c5af94018d93c89c7614681106c5a2dd223d16880e643)
    (splitAt 130 (k 6 12 0x3ad3bed409b640becad7662ba0c4835c873ec9b346dddf26dd6a28f9965bb88ddafb2d992e2b11b60d9b102d8a620e6d4f1558f936604ecb16b9baf44a035973)
    (k 6 11 0xd97ca0d325ddd87c41a579f139be614abfaec70929a87a1b6db26f9a2e875e6413325f72440241c5ee589a248073d2d159689c30a9a321aac363110b1b53)))
    (splitAt 122 (k 1 1 0x85)
    (splitAt 106 (k 3 5 0x7ae049b2c2a75788)
    (splitAt 118 (splitAt 100 (k 6 10 0xd35c7d7e6c863480d616e45da02069f2878381b66061dc8d4c96e05ee4b406a5c3756a5ad81953)
    (k 6 11 0x1985726170e19601c1ba710355e1953550398dca03aa856a4936cfebcdb2d40a3e765d0a7ae56bdd26d1312e923790f8783))
    (k 6 9 0x29702843e28132b25af95182d961538ad5783aa56a30764a991619fbf0fc92e5564a290ac00d04d0009537260aae060a15492a392ab29a8913f2806b98034466aa2445e0f86e3))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p185 : Impossible (0x40000008000800000040000000000000000000, 0x1001041041269141041000000000000000000000) :=
  (splitAt 116 (k 7 12 0x3a9a8970c3c3753188db24b836a7596ae610619da71ae34399f0c7a35c9f7e01cdab18a89724c824d4727c913f0761a1b0d8386b9e065f68cb35460cd523bf99b6686252321bafd61e458619b1c72703)
    (splitAt 112 (splitAt 106 (k 4 6 0xc4f8d37e9a9fa4d80320ab4f863)
    (k 7 13 0x1c96a2e7866393c24bb58bd69b234d8855a803488b76a01d74b5a6ead4d3d06b100c86d8e89ea5c6b101386bcc5413c14b2197345ba4d4d4a6748085cf0963a7ed662a00cc20dd74fc5aa43c3271f978f2321c298c8b))
    (splitAt 128 (k 6 10 0x3ab50288fe501022bb3979716baae523782d45a1ce2f02e93d90e75588de2fb452abf548224805605917a5d80503c170689d3f8556e34c6e3)
    (splitAt 124 (splitAt 106 (k 5 9 0x3d44f7cf67e8ab3e28dc6b9d409077007c726f92a3e153)
    (k 6 11 0x1142b946f7265445468a5787206c0f809eb357805e0c46d0ec877e025e1c971e0258d623054155c3c03bb289f03811643))
    (k 6 11 0x3113c4e1902e200e435cbc0eab5494d1a71be46f11a0d7163fac2689f8785c22a5572d13c8ea3c5a04c0886909b32183118ab9f4ac7c3)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p186 : Impossible (0x8000800000040000000000000000000, 0x1041041041269141041000000000000000000000) :=
  (splitAt 128 (k 7 14 0x538714ab3aced18506cee9ce19da0c9772232596d1b314ab341b14b5b46009aad3e3517bdd7a3a4ed1f0c85ce143672b5e8e72031da1461a98663903aac76c1eb2031ad26c049b44c0f45ad4aac691691e8ce1a4d05e18918f4b)
    (splitAt 124 (splitAt 106 (k 5 9 0x1f27c326e689b2dfafd6a94329561c653e654c4680ee3b618a97951de5419325a54501cc4b)
    (splitAt 146 (k 6 13 0x18d502784ddeac3cb5ec49460d3429b4accc6b13c1a8718e43b853e446d481b03e5e18d6d94a51a5c6d1be69cb8e7860c970b759bd4643)
    (k 7 13 0x1d5a8434a1446796ee0206cb2068c57e1fd38c5487d02d01b50a69081e133cb5fb414521bcf375ba81e055664ea54fe7e4e829bab536bd2dd40f8a646a62f0e064322d97efc5e198d32e1cfa11c0dbaf2ce10329a64d4e6b)))
    (splitAt 116 (splitAt 134 (k 5 8 0x12d3cb9eaa898349b5790c2f53e60ec37c315cf2370955faa5385e1b66aa39b93)
    (k 7 12 0x32c440cbd64f9c2873c638892a76341bb423d2a356bdac3b8d1215b4d51f4e46e6dfa3151af73b454a744b9321897ca89c1895805a2443e1c0da0c50b97b0c0b6aa89a52598bc3219b31b0e9f3e0b5c2c2873853e665b53))
    (splitAt 112 (k 7 11 0x834807771a0783312e7d763f55ee79d05ddd939aa5e744db21df41536cb9301be46ffa6c900ee89fa02d1d136a6b945b44b0b971f64d834d2c817305c6924d5e10c39a2dd3dc22d21917c3)
    (k 6 10 0x84081d1c204e3b38219fae530701f4e3d21ae15187c54a9f0b002d0cbb33e15301b50191b84c88b988872703aac46e023f969255f09c955d240f3e0960dc70b290f4ac7c3)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p187 : Impossible (0x100a00000040000000000000000000, 0x41049269141041000000000000000000000) :=
  (splitAt 144 (k 6 12 0x3244895619f591af56d6b93c487229d5703353561851eba93130543254188eb36b4c621c6aa34e04b3529b750335aa6a74a579832118560a0b4fb88d0f63)
    (splitAt 150 (splitAt 100 (k 6 10 0x24926399a630f2a3656fe498e4664895afb912c46e7cbc180eb20741ea6280d86e1c1b90c99698fadc80e4703)
    (k 7 13 0x19249123392b97fa23cc892246381b51f389627269b4db8d192c59802cd768587c321504ba4d1e64bb3f2c06b93648223023c192ddc81fe58303ae6ce00cb41b260e6705be4d44ac42cdd20962e0b01825720332c6b))
    (splitAt 129 (splitAt 122 (k 2 3 0x20487)
    (splitAt 134 (k 5 8 0x227e1ff387c2749961594d29b8c7265344994d3af16a84bb278a81c553f3)
    (k 6 11 0x1a999b44c1ef3f224ee6d93adc9f97236df2f0e49fa7241e83aaca757de395f8b0cfe9f9b2d65b94df80b4c9e4fc31e4d7e70e438f5387aae52a55653e52bc88c38c4b)))
    (splitAt 141 (k 6 13 0x5348f29a3574c5e455e4dabc4ee2478a1595743555e9ba60b4c8446cd8b26f960349ae226f940c39d8)
    (splitAt 135 (splitAt 162 (k 6 10 0xa6b51960f7188b067048de2b8304d57039da2cc38503604416c18b45639b329a2dd82394dcd6b)
    (k 6 13 0x8ab92bfcfc1d501ca6c0d26b1edcc3d518118ab8d7215aa88aa0a7025d8d4c813a28d0540d9688f2c3a0d4188dfaaac078b81aaa12ec653))
    (splitAt 122 (k 2 3 0x154d887)
    (splitAt 131 (k 3 5 0x157d7601e56b5389b03)
    (k 7 12 0x52558d4763716f165a40fe5925c48ed2ec84418e419385a8c45346b080ee3cb6cd5fff8e0418cab04d5e0e0f142b29e2d53f31634df6451f9f5846e193f205be4e100d025f955ad703))))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p188 : Impossible (0x400a00000040000000000000000000, 0x41049369141041000000000000000000000) :=
  (splitAt 100 (splitAt 86 (k 6 10 0xaa946c5aa02340e235fbc0c46b70ab966134c855b909a546492654d551854646e64a4a03f1a2d44a4592ad00d185464e2fabccf0df66aadcc1f19f3)
    (splitAt 156 (k 5 9 0x23601887178a066099aed00a5e309a7c2a92f8b73318bc5b254bc743)
    (splitAt 66 (k 4 6 0x5daa0d499827c309ca1f8)
    (splitAt 146 (k 5 6 0x333434a9b70b3d7a70c61b7013286a853028f8b)
    (k 7 11 0xab2aa28656442592ff380d54ea4c46f0e63d3c4a732943cc91e4492a1c561b1adb2d030abb5f84b3665278be26ca093009b2c03ab7a6ab2013055e4273a1eb3757aebb7c68c1327864cc0b)))))
    (splitAt 124 (k 6 11 0x25a94c951a0d4c99094f9ed7a50a292891a9de87e5df20bb4bd79e2901783b5b60970b5199b38162b6c01fd789643)
    (splitAt 88 (splitAt 140 (k 6 10 0x43645403468081d24db9011b65c0967ca7cc32995e7ca54819004924dbd970259ae5c051f37e6d350e8a04bcd73c4e04b15bd40afabf503d7b892905273)
    (splitAt 128 (k 6 10 0x2e60fca925db74a5c2e1e8f358a0fa1f1319b9792b1417d4dfbcad03cad12d4819ae5390afcff207eac0b)
    (k 6 10 0xf58015ca00182e490513252af00141aa9f1c6fce115a15fe5000c19fe50016934940700cb)))
    (splitAt 86 (k 5 8 0x950212e940f5f04041a7d9aefe287b92a62ccf)
    (k 7 12 0x5539a2482d580a14367b962f32a32511a0764d0c17afb1a978f32f5c46bd701a908d62be5d7509799b181749ebfea89e116e25b825c3d7d8f86a3d488dfab26134f855c72a11484e6d36c70eac1341f999643)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p189 : Impossible (0x4000a00000040000000000000000000, 0x41049769141041000000000000000000000) :=
  (splitAt 98 (k 5 8 0x10b85992005c9c10e01490ad90fb40b923e6f9daf92cac00839c975663)
    (splitAt 94 (splitAt 76 (k 5 8 0x12d2bc96ed7143e6a629d5827c35befbd749bccc1448b803b4b77f618e1f5723)
    (splitAt 124 (k 5 9 0x659da7cda89b23ab1e7a9905524c3be64aa2845e64f92a24ec84a0b)
    (k 6 9 0x6a78652b3bf544e1a91e7d5f2628ea24df204df999f2b47ba0139f3e5349b15c08ca25f5723)))
    (k 6 11 0x1991e0161257260f33a8d933b448143a36ee9cbe48098b825cab30accb85a791271340895b10d3afec9d3b795a5580e499204aefa983c09e3a199e83)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p190 : Impossible (0x4a00000040000000000000000000, 0x4104d769141041000000000000000000000) :=
  (splitAt 128 (k 5 9 0x4aa50799d4e6b60f92339a937021164a943483e4b2acb5c81783)
    (splitAt 124 (splitAt 144 (k 5 10 0x71ac029790a28dae54e63cef245b2b5190d0288998d0ee643e4964abc1253c29ce0b)
    (k 7 12 0x50582560730af093252c142b83014bca6f9c0fcc9254a331aa20face0501cf15960b7e67cc16f93f0398afc12f6b7db08deacc2be6f9fa92c56e15d74193479251f28941f250a900bc1a73))
    (k 6 9 0x35387018ea40116b40a0ad635a8ead12791a69587c55af87a9224622493647e233e1e2ab51980ccb)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p191 : Impossible (0xa00000040000000000000000000, 0x4104d76d141041000000000000000000000) :=
  (splitAt 112 (splitAt 130 (k 6 10 0x95542bccc931f406b44f9c0b2bd87619006939ae5f9a0db6aaab3cc88d81e49ccb8ecd569774e48d1992e1e1bab293d7a70ab9165f27a812fcf1c27990e663)
    (splitAt 142 (k 5 9 0xaf91bd450b2c94c720d6a9f2a7ed06fca6537ab81e648f79a895180a839f159683)
    (splitAt 134 (k 7 10 0xfb6cf4c87355b20f9a64b9aad8648b2dae86ed650735245b648f91645cd324483ca73989b0b65e13e521808b2c9118d39ea813791423c95cbc5119acdb202b5e4ca1d971376ba377c972cb220afab)
    (k 4 8 0x27304a567e29160a6391297e4ad91af3))))
    (splitAt 124 (splitAt 98 (k 6 10 0x113b9121a749131e7561ddf684debc4b02f3385c496b75f22a2ce500757d653660e53bcd93dac8b)
    (splitAt 94 (k 7 14 0x4ed82092498aa5ba489c4d124162b46a47802d323c509dda99401c20667812edefce5eac4b65a09cf160655a24952680d39fa65bff339ec13f06b73d803eae4693492d4a3a7387ab8a64582811f16b)
    (k 4 6 0x7535b0cc16a7791c2b581c12249ddf903)))
    (splitAt 128 (splitAt 98 (k 6 8 0x21656d9259ed1e6a939829e48799122e11556045add2759782d02c88f224ebcf355e5b8d02dac398b3)
    (k 6 9 0x21ebe850df609fd780f968975e8b44939c0e1ebd38446ce568e0221201bada00086b5e64084a1818b3))
    (k 6 9 0x109c0fdf29aa2595df9b79538601574e6ab779658370b95ee92a4b36bd8ecc4bead127c4bf0ad6bf13854e9280493287fac928a25bb3eaff397a90cde241e0d6b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p192 : Impossible (0x200100800200040000000000000000000, 0x41049269341041000000000000000000000) :=
  (splitAt 130 (k 7 11 0x4274e4069d7eaf23454da6c02194db2d932e0939ae4c4161c6b79816c90a11a94eaa3219d6eb0465c92afa6a302a0b0eab4cbca7434b855c1f9f24cfa54a7c99282d39b93d4b64a855da51904dcc3b25b987c2d190ca78a349cc4b)
    (splitAt 110 (k 6 8 0x3332228668f0c6178a612acc60f1fe429cea5278df3d1a0d84e378a66b499c249685624e57af81c02f3accb)
    (splitAt 106 (k 6 9 0xb746de5c9fd7a37bbc53c6a5208c9c9f57a93eedc19adce66c972625d874f265e035ca78b5f9e2d86772298b4c097d5f0c6682de3c586584de1c1273)
    (splitAt 94 (k 6 10 0x194af4618654ae2cc66c1373c5b8638789f711a24fcea6e6134ab8763c9bd47c95bd42cf26f53f3870305b89518119c5564fbd922959eac59a73)
    (k 6 8 0x9681e65591ad96f01a0ad92fc72f290a7e70d96a9752a09cf062479ac94e3562c664c02c1e285763)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p193 : Impossible (0x200000800200040000000000000000000, 0x41049369341041000000000000000000000) :=
  (splitAt 124 (splitAt 106 (k 7 11 0x664784a3c91e32515b42ebea4da8287801e160b7327ce101a722be519ae4c792166e6448aba9a14d4a41e69415af5e164b643ad5efc00653ea4adc66b7843775f292e46bb3800cc89b78e3ceaccb)
    (splitAt 110 (k 6 10 0x28de576013b23aa58aebf1539bad33f03f34192dea7e0a7bbf5f647e37089aad92c4b14ed70da05c4825fcc53d7b7149df2d6f5e243df83d31305bd7bf139e5873)
    (k 6 12 0x72cadea11b43f4e7508da23f301d841da768010125bbdd59267c8062c7e6490216e1ced6f5097a58d32c1ec9ebecf0e6e983c59da99643)))
    (splitAt 122 (splitAt 88 (k 5 10 0xccc8ccf0d36c902b8a28d8cbc404c599759da49704bc809c371d24083843)
    (k 7 12 0x1e4f27c7ac2f4b93c0864b5c749829cae40f7e615cad719668bfac9e797efc006b4d788b5cf5dc920406605d5e8e5698246203c55280be45717537c38d06eafc828a21996ea47452065d65c6a3))
    (splitAt 106 (k 6 11 0xebf9e3d938dd2050b0ddf99653992629d5f1dd656d13800ecb21ae97e0ad6e311c9e5d5a73868cccb84b3c37502b26db7862e15334a167c659badf99cdc3c0babb482d71d9723)
    (splitAt 110 (k 4 7 0x22cad2e79500cfacc250f835ae1c8)
    (k 6 12 0x16592439559ab4c4895a442cfcc8b36a72ad37828cd6f5707e696136cb2f4c9731ac26ba8b395bc06acb4180d3279b274deac5984db2caf9685168b20b7abb2cb9c0d9204b5397e19723)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p194 : Impossible (0x200000808000040000000000000000000, 0x41049269341241000000000000000000000) :=
  (splitAt 116 (splitAt 88 (k 6 10 0x6b78fa77535e04312cd6f1f750bd7c2aa070b7784c679c67174a07e318b79a5ccae044323b3cb01ba9f0cfc41c24f03e31763)
    (k 7 11 0x667809481c99e0b5d9f522ab818e568c86fd4d5603b03364f79b149433925c61c0a7081790cd6be2992646c5e8d7314537425341e26449704ef92f15fa59788ebcac33e453f663adc662b46f02dab8da443a4a643))
    (splitAt 122 (k 6 11 0xc7c6169fd507abe34b21d92bf86902f021b851de74af3c0864971c8d97180a80a62c87272f223acd6f000441c3a2004ccbacd12f202c939f5d658f2a70df240c783)
    (splitAt 124 (k 7 11 0x116f21425a83d1b674b21a3342b9654e04c5e8e26bb0d6f515625e6466d0ec96f5096fc419e626ff3ecf961cdc6435d4c9218f752a4a280a64346a96cb8c39997d904c93656bc085591dd5d6f255c8f46a932dd6e9400d2c8b)
    (splitAt 110 (k 3 4 0x15552b5c8b2)
    (k 7 12 0x19e12cfbca88f75aac5aa5aecb478ddeb97eea3858155b2e97d92047e27b2a3aab2d1e92d723a4873329cd1eab54d144911fa5f274f23ec967071c8b6a713539d5c7aaca2e072072b4b9a11b80ccb)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p195 : Impossible (0x200000800000040000000000000000000, 0x41049269349241000000000000000000000) :=
  (splitAt 116 (splitAt 94 (k 7 10 0x2ea0e5312c14e7aa793a12ca609324e704d729419b15ea811567ccd786504fb1019295e2939c53b4c53322bc6d12c368d35f2b15e2c5816334af8a3aec9be4c0b719a5575d6609398cd76151d70e1aafab)
    (splitAt 92 (k 4 4 0x7cc1e171ea5d85403)
    (splitAt 95 (k 5 8 0x1699c9178b5494c36a535e94ccc53c809031655d0d0da55ead2235639b67ea94e2b)
    (k 6 10 0x79a1525694a6d47935b269cccf031e4e34da947025e365f542b052afa12e062353bd91dbfd1500eab8597ab4e6640fe1d8e5abc8f2a81e280f320a3401fa539d5e5b8f2b))))
    (splitAt 122 (k 7 14 0x1592ac0391a45729d64758816a971234cbd3ab8f07958e74f05d2c9f0f51a9e18314816e2eb39be7e319234b2ce944824be6cb3a31e96eaf9b2e76d961fe0c72b2375b2c18a412c581643)
    (splitAt 124 (splitAt 106 (k 5 7 0x31bbf49d64556a35c6c97566715c940497960465c30c8aae182e2b)
    (k 6 10 0x21438280cf3248116ab4cc5313137c8d6e36c997e933e4fb4c16f3529241cf32e04b79b05e29ab258394c96eac9917a5b6686936686900c8f21b25d283345989643))
    (splitAt 128 (k 6 11 0x6732408b8532c322c49b2542e88bd2e1466d56052b7eaefe0056b7aaab22cc8a6812d7a3cce66ab3cdd64ba594dd21660b72f2e596e3)
    (splitAt 106 (k 4 5 0x16afb4ad38e1c6dc671c08cb)
    (splitAt 110 (k 5 7 0x19923eaf21a47996d905aac06595a55e795a0d3078a043462166b5c3)
    (k 6 10 0x99cbd86e1491df9912c8b6db679d6a90cb2d9b3e2ba18b0ca1c086db68494ad2e073abd2da9d24b94addd32042cc3994dc60a681d60445c0f556fe5ac5cb2fdf4f8676580ccb)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p196 : Impossible (0x8000000808000040000000000000000000, 0x41249269341041000000000000000000000) :=
  (splitAt 116 (splitAt 109 (k 5 9 0xf983906a0871a03dcc918dcbb701cb3462690d025389a21eb)
    (splitAt 101 (k 4 8 0x19d56eed5e4c00761738756233)
    (splitAt 137 (k 4 7 0x82d5df3fbe135449b9baa33)
    (k 7 12 0x18025a933d28b564e97aba5f82678f014094de9f9aad8a10e6ae2df335f1314f5628dcc16eaa3392cb9be5f314ef9598aec3a58af84ed6e8948ae8cfd4cea9012cd5200cb4a3735660b64b865bbb57a709a196e7e583b5d3b0d8b))))
    (splitAt 122 (k 7 11 0x10d21136cf652ad3254e3eca0f48818e732bc1f855b8a490f4a472b64f8ae8a325973a58a65713729af2ac1a1d525842e07273840e10c0999788101b99e992a0522f1649d3b17c33183)
    (splitAt 118 (splitAt 112 (k 4 5 0x71a042ef2b4b925c2c5f0a04d8073)
    (k 7 11 0x7c9e64799e1234683103cc10c16a2a90136a754a3d49755aaf5e8a634ca668772c2a5a91be4c22a9e25a2b37858b535c857c3c1867ef15af41dd018cd6f0c56bd3f30da57ad48c6b))
    (splitAt 112 (k 5 7 0x372fc93f738b15c28130e6ea57993478e9cb98e56b5fabed9380e930375d1a33)
    (splitAt 119 (k 6 10 0x35905cabfb2edf28815f2b7a9b994d9003dcd93af51568c937331e8cb37c6a6e19c02299c0156e3)
    (k 6 13 0x156877c269f8bd54d53e963c909cd1a2f700a2917a2e0d764503b9add1d0e1e6f9e1a5009eab161101564350680e14d8198d91d96e3))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p197 : Impossible (0x200000000808000040000000000000000000, 0x49249269341041000000000000000000000) :=
  (splitAt 116 (splitAt 131 (k 5 11 0x26d32417fa3b05773146e1960b786f4c305a94eb7a3351bbb38a4960b648c18b754a2b3)
    (k 7 11 0x3322735ab7b5371ba72025aa44e25c36c89ea9e1b8c66d5edc208c9252af11928911d39b8919ad33f811e6b5bbad703c521c781632cb8d32e08ddb9b8d33f831629e3dc311935cbd2e5b92cf811603))
    (splitAt 122 (k 6 10 0x31d2200f07521c2a9f4b9595aa371c8d728df894277c5c70bbc108dcab87d90199609324c9032fac145448088ccaacb8783)
    (splitAt 112 (k 7 11 0x11a53606ece057fa8045bc30e6434827196e9f48870fa8d6c9faa52bce188f72dc92c4b1609948d7a4a15980d19e293486a7391c4d6ee55035ac5486a7791a4dea21bc32ad135bc3aa85c54e7c5c0c8b)
    (splitAt 110 (k 4 7 0x3cd5623584d0a012a86acb5a)
    (splitAt 118 (splitAt 92 (k 5 6 0xb357c2d978c28566b48096fb538bcf8609e003)
    (k 6 12 0xea9b40f21830315a918371f5e4021ca020e432983237988d62e20aeadf2bc26273e1e0cb259c09ceb88a55f84852e5668c08f920a64a4790eab))
    (k 5 9 0x63024e6b54696eb0b2c2ae1a523d1c4de3d5595248373d3c2e8d2ca6c0d6b))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p198 : Impossible (0x808000040000000000000000000, 0x249249269341041000000000000000000000) :=
  (splitAt 116 (k 6 10 0x2de394d5a85c4ad70aac8b81c87546f23cb24d9049cf02419305325d1b9209324ecc15b914d5243825159873)
    (splitAt 112 (k 7 11 0xb64b2a0f881006abe5eb97956235cc90ab1d72dc01e57a11996773a331a397a37f2b182635c68d500467d97002c61ce268889b07116a9cc555255f0f8b75b10186798388aac8b)
    (splitAt 122 (k 6 8 0x86a322f85b2e148bf5d291be41487a49971a8c26d0d22ecb94c11e0aac8a597c30742d783)
    (splitAt 118 (k 6 12 0x12d09a63d3e2f5c0ff060868a57c24b44c0699c4069cba91b4d2bdc90345c22601d79a31225a67282be1baa031e0c26f943659cda522655827c836f0e0624ab22eab)
    (splitAt 110 (k 6 10 0xab449568136e453c886f0920e22d4189193eca0f3b7114699566343b8081232acb05a55658b7007016b)
    (splitAt 119 (k 5 7 0x4ad6e11e0705a57bb2440d131a5ba95eea64f1a4b7391eab772aa1b2404c07a3)
    (k 6 9 0x20912461ad13cab3268df264bbf38dcb255a03d2c1120488dd63f0af01827840eab11a57e3c333ba54f94cb553cc16e50f391e8c8b)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p199 : Impossible (0x100800000040000000000000000000, 0x41249269349041000000000000000000000) :=
  (splitAt 144 (k 7 12 0x1ca42b3a3b16b59d1816a9b0a9b179b3acd6980e4823d65c75946f2039a3b1dcd5359ca6e58dc9dae217b8c96c20f96c942c10dd646f02ae0b462354b8548d23311a35a24761684b)
    (splitAt 150 (k 7 13 0xd913b25ce82c5674714e269d0864816dccce0c1e8a670065c56a91ee9462db2ea64030703c5503c96e2b7c04d6a51a5315a54900d0f0d4a382d94a9c309b29918832c86d971592a10d6b)
    (splitAt 168 (splitAt 134 (k 5 8 0x79f067d646bb533d070b8d4f3309bc37202d01e0c56e0329043)
    (k 6 11 0x1ca243afbc33c373aa5526721c311aa5c48f53bdc41ab9301b4d464800235afd08de4002188d23fd0070b5896234011c162f178e00c763))
    (splitAt 156 (k 7 13 0x48d062b804013601261c50ec798aaa6c08318a89008ae008d916ad4a321c168a6b8365af495c0038546434a76b75c18ac11120862a632ae16070c1b0d4158aed4410ccb49bc04eeb03150188d12d5448038d6b)
    (k 7 13 0x2201ba657cb129c18f11acb406cb74760460dd3d8e1b50c62ad412960225220b49a65c560996eab629834bbc8ccb09bc381bac06a00d488c496b65b8fbae0c183c14a66a55f0727a91065da89002a643)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p200 : Impossible (0x800000040000000000000000000, 0x41249369349041000000000000000000000) :=
  (splitAt 112 (splitAt 109 (k 5 10 0x24bb2285de0e0018023f5a6f27817891b2a70143bf33ca72e984cc68c)
    (splitAt 94 (k 5 11 0xac805b639552d54c88c5aa5b2c448b105826c6578b6791a3)
    (splitAt 64 (k 5 10 0x35ea2ca033c871bed4194ea81a299da99e7d7cf4180c44ade0677533f57a3)
    (splitAt 69 (k 6 10 0x89a048388d5a310007534086af9aa4ce64fd42a0fc4450fcc8046a41ee72b4516232c68fab)
    (k 6 9 0x2d708054ba785416aaa4b1a401062b456a0fd53bf8f478b25b98a5941659822e74b0595ad659ea006439bc068bba672b7541d564b3f09c0e269913325965aacf41e831d33)))))
    (splitAt 92 (k 5 10 0x1abe5019d6ac9c75b4cef7f0556212450f3220ad5a92c33c15647ca6302cd50623)
    (splitAt 98 (k 6 12 0x1495164b562d40be1695a048f2bb85153aac915de745ae8b2381e76b0b64f49f2d8eafc62955ae30459811e45bb80e680171a34aee6d31a8521cfb31525daf520d4663)
    (splitAt 110 (splitAt 128 (k 5 10 0x4a014ac0a7cf8415f299ec41e1cfcc979549b2f06391e61f82d7ca2bc7a3)
    (k 7 12 0x15b2b1f499c3856ae13250015630f7b680052b0a382d936a04d55f89c11d961f52a30e7536786b7a806172b6c6fb7a9f89cfa2a683a52ae57a8df2520f37ae57a1e0adc2fc7836c855fa92bd198c324963ec68ba0c7c3))
    (splitAt 106 (k 6 9 0x735f205f0d4f05e78e4f9925c1d8f523902e4f999db24f263f07c311a2d005dbc8c97820118e478390612e93903cf19295f043c7ac2ec663)
    (k 7 10 0x1a6f2b10109702c03d49caee0c5c817235daa285825a1562840ed50663550e72d831964b81c62f86f903f33c306eaa37551e2737cea02e4ef9c1d8c549405882e26d8101ccc643))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p201 : Impossible (0x1000000000a04000000000040000000000000, 0x41041069141041040000000000000000000) :=
  (splitAt 86 (k 0 0 0x0)
    (splitAt 136 (k 5 8 0xdb4819db2b563578250c31b8f17152bc18c466b63)
    (splitAt 146 (k 5 9 0x13e94606d0ac269174a091a98780c6ea84339ab8c6b)
    (k 6 12 0x7505c6a2c32c8e17067118c21706d331e28c13c809a0381558d7a44e01c1804cf84ec49789224955e00b6ad48dc582e608f10945270478632c8dec0cee365b1873))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p202 : Impossible (0x1000000000a00000000000040000000000000, 0x41041069145041040000000000000000000) :=
  (splitAt 110 (splitAt 92 (k 5 8 0x21717148b6bceb241e9a650f0543cc8d2639a5e6a4eb259c3c118c4b)
    (splitAt 80 (k 6 8 0x120abdc49c6d8d0b858582d660911671e76a85c2c111771b04c312cc788d2f6a4d10a4e809013354a82e6b)
    (splitAt 94 (k 5 9 0x93619f5a95e68b64c4aa6f8e069faf07490e173cff523adaa44247eb078463)
    (k 6 9 0x64c93272a9343e26b375343d67d9e66a4074079f4dfa03af10b34c1eb959f64db0b8c289a2787635818c4bd4c285f095e1f465a25080bc14d683))))
    (splitAt 94 (splitAt 122 (k 6 8 0xa8ad567e056890371512e19967956e20c7a94dbe387e8418cd44fe1a8c17cf390aec405ce4894723)
    (k 7 10 0x5940ac8a40a04fd00e32ac6591c646b6c91f8312cc68b42a1b950d5497b548bcc070d1ca2e2f14923c4f1c66d2e31824c617caa790059cd39a4ceb9858312c47ca84d48ced38ebcd66af38e5411d4d750678a631a12ccb))
    (splitAt 118 (k 6 11 0x649e66aeb1daace19502b6763410230d2a04b33cab33584f0dd60615ca9861abb582b302e87833cd2fe59c4eb22697980655263b51a5ddb11c12ce9335c5d0eab)
    (splitAt 122 (k 4 6 0x868bb2c159fd1aab7a20accf)
    (k 7 11 0x233553794d33e68a6a159e2559d4a24698949d5735857036cfd512aa9257e05644d4671340845c0db3c04b7cd11172caa92abe532e0735a0fb275e56404aa54e015a256bb965e48441aab4d2a708015d514d2becf868b4199603)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p203 : Impossible (0x1000000000a00000000001000000000000000, 0x41041069141041040000040000000000000) :=
  (splitAt 98 (splitAt 122 (k 4 7 0x85cbe491cbe17098700b33c8)
    (splitAt 110 (k 4 7 0x424ce6a17c2706432b31a472266a6a04e4b)
    (splitAt 124 (k 6 12 0x2aa0584118522625fe4928421c3771b0952e855e285186d28709193e5e188f2b0da472643745a9873fca0d4608e4b)
    (k 6 11 0x458513d09b2f1e940ca31af4a6578936f89a6725c2d5a02f0faa14c044a4ade24e3d070b58e7405c955623fcb5204e7144b2db87cac4723))))
    (splitAt 110 (splitAt 92 (k 6 10 0x13344895aa286701a89943cca693287a266b527ccc76d93ace2a1625e32ab4ece15688909f5965051603)
    (splitAt 88 (k 6 12 0x6b9c4bcd5a9f597033bde066980aa15f33852eeb34840e14e809f580db687209569022d08b5e7fa568c251005062364a03ac0964cd39dcb98c2d137e40c4b)
    (k 6 11 0x466ef56416a4d26cd28c66aadee989552a0b024d60b042a14e56cfb1b54434d8906913e8c64371ab342809acda105daa9040938db38921643518a9a444d683)))
    (splitAt 122 (k 6 13 0x38d26e690a5d2b0470255db82d43ec9187c1186da2d588ab710637cc36525c5489a1644a35cd1fe911fe49b2b343f52adc418c0b21caa9279c14f3483)
    (splitAt 94 (k 6 9 0x8cdad12e0a7bda235000c4b07092d13868e54d76a92878eab11ba89dd406b36895883447f9c189663c5b3c890895a9f2f1f94a98ada188d56d12b046012ccb)
    (splitAt 86 (k 6 9 0x19a2425ed84857890a12cf254a234db2603557a29282adad2a60311a0f1625d56238cb27f355c0cf33dd95498642b55a188e6b)
    (splitAt 118 (k 6 10 0x1a50685334c01a2550badd3420b561ac9e8902540624692e7a519fa607f91eef8cd9b2a5615e0f1409481b5af63cacacb327d05d0eab)
    (k 5 9 0xa6cdfaa4c9157996a91e2cd5265572a896ace958658578206abf98065d668603)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p204 : Impossible (0x1000000000a00000000000000000000000000, 0x41041069141041040001040000000000000) :=
  (splitAt 98 (k 6 13 0x5e90b64f41e34592e1dcd92ebb78b420178751aa142249015562765cbc09084775fad5560162391e397c961c550b1a71c2a89163)
    (splitAt 100 (k 6 9 0x4a992aa73149980fd2c537c1c2b8c92a1288c6644345a5b58b884b5c89e035ccdecb2ce212d49caa821c291219a9668ea916449ab670b54789ae2e8623)
    (splitAt 92 (k 5 7 0x467009f080e68d5668133593c89060cb6d91845a2c86e3)
    (splitAt 116 (k 5 8 0x2b4a2756f754a1b76b0266911d90ad46e3e583d8e5a1604683)
    (splitAt 110 (splitAt 80 (k 4 9 0x2440ad908e145611725522b1865936663)
    (k 7 12 0x2d78fe055098e6344b96a60281cf2a462afdf84648f74acf19a728afbcd17b9cbe490846ac318566a2a610bbda4cd6291e9d9f6f430a22cd456c99a896f5d133d0fd297857959a8124bc1f6788fdc113f0eb84be35dac12b0683))
    (splitAt 112 (k 6 11 0x4a2715a24049dece2b687811c3030af160e2a0525ed7c6f360b282b12708011448d8d8b052b06b9e286831cea73efae72c1c7bb6b749d8fc66116c66c6f912f8643)
    (splitAt 88 (k 5 11 0xae6488403cc789521c3c79eef475f00341c250f437c615a2aed00fcd17c6628623)
    (k 6 12 0xad9dd4428d92071202a7ec5040938d2ee0702feac723e5a04a2304d12b0429e332040f304d1082676b5194312df3274559fd58ed69b3e80663))))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p205 : Impossible (0x100000000080c000000040000000000000000, 0x41041069341041040000000000000000000) :=
  (splitAt 112 (k 6 10 0x5bb90e35342e1a4214e6f91281a1233c4b045c6b5a379e270559a68b752ee8cc468a179c3963876b906a16449c663)
    (splitAt 122 (k 5 9 0x226cb8f0e62509c3c3a651bf244685e309a85a1472a99e1835063)
    (splitAt 118 (k 6 9 0x3105a57de5199e776f8c1965965abce7ccb6d67f08a9c3c1f26e81bf02ce0e3e167361639f2e93996de18172375c398d924085e34c9f3801663)
    (k 6 9 0xd29348217474eb5c8dc43a09bb65b38099c33dcb1d08998ada9fa52a1c1a0c82cd63904c9d5f1828d2869c663))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p206 : Impossible (0x1000000010808000000040000000000000000, 0x41041069345041040000000000000000000) :=
  (splitAt 88 (k 6 9 0x351275465081bae8c289428c00ce6f27c7f981c349a63b182de2e3bd705a144cf978ab83ce82a9f3c623)
    (splitAt 92 (k 4 7 0xeb68f93c28e7c68029d643f581880c2b)
    (splitAt 100 (k 4 6 0x1ead40189131c292423)
    (splitAt 94 (k 6 10 0x1f2ea8cc269938071d4ab1231911a8718f7544d571894af0e8b95878669a2dd48be546623)
    (k 6 9 0x55a04cfcd87502d55203381e3aaa4a2dc7fb52b091ba22ea62b4b2444cc19bac026e0588c158f0705426388eeb1139871f8c2b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p207 : Impossible (0x1000000000808100000040000000000000000, 0x41041079345041040000000000000000000) :=
  (k 6 11 0x232934848e14c70a826bc9a2456e75348406a96bb27ca771219df365956597c99da8022bc6aba521d16e3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p208 : Impossible (0x1000000000808010000040000000000000000, 0x41041079345141040000000000000000000) :=
  (splitAt 100 (k 5 7 0x2656f4381f406d7a7a499f80db2483a55bd3304e72559128623)
    (splitAt 106 (k 5 8 0xd349800564e4c50fcc123c0ca8c1982433030488c0b555a4244d4e58f191ca7cc47c3)
    (splitAt 94 (k 5 7 0x626bb810ad06623649c5c3e4af38fe375fca01e09663)
    (splitAt 140 (k 7 16 0x8b799a49362b5e2c2816e5f24ac0221016e5e5cc67ca47d96292ee6b48be2eebf363c4d32fd82ce56ba691603052e233c4dd30ca2ad36e5e4565ff3455c851733e663584d32fc218ff3848cd2ebd9daf17e37cf46511518e72ac62c284b)
    (splitAt 124 (k 3 6 0x86c037b3cf90a73)
    (k 6 10 0x1ad2650406b6b364a8078bb505737e669807c917b50e55a2ad7790bf89083cc19825eb8658f812099b0da181663688b98833b3d16dd68b426957f361e2bc4e7395be7320ab3e7e3))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p209 : Impossible (0x1000000000808000000040000000000000000, 0x41041079345151040000000000000000000) :=
  (splitAt 100 (splitAt 118 (k 6 12 0x99bc13a30cf9c0934a05cf122d8e99952ae548b0a64b25c6404a9563b71f1e1633608554362c151855e5f19e6b48c906809529309bf4cb6982bda5319a4482683)
    (splitAt 128 (k 5 8 0x49a1792779b46a68d32e324cde95c08680a24c33c93705f185643)
    (k 6 11 0x10f02bd6f5ca02bcc764eb45b9fd68f9af1fcd07145e8d72046a523b3d507ab335251603)))
    (splitAt 86 (k 6 11 0x8ce344a4ea6952c353c84688104f85dab1c6819f24102bf1fa88c221ca99d46937d6c18fd52b39a9443554785d2333e08e6b)
    (splitAt 94 (k 7 10 0x2a67227f1f2e802e4e99e39a446c3529434a839a4d42dc69b47ba24cfc617f9f00598d57cf35f8b8eeae304c5e4414c1221cf75c434c1221f23dd79c67dbf33c919f2081e7d91095a53848f212238c9811e3e1b0e6b)
    (splitAt 110 (k 6 8 0x3355bd1224eb5c911869d785ced02050d2c3f1eab130d533e162a63c7230c9531c6867d5d1b8df074679a026a3)
    (k 6 9 0x1c93be8b9223bc9f0070e4833808e46ea272618ef20c9381f8415a4d861ad82290ce8455b6d33d16b34ea46a3)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p210 : Impossible (0x1000000000808000001000000000000000000, 0x41041069341041040040000000000000000) :=
  (splitAt 98 (k 6 10 0x2950b81d09338c52135a9183a30e8563714b27965afb0759054853e4cad93c0acb2c80f06081e8588e543934855ab0ea5788f8b69bc038032cd158baf113ad38ccb)
    (splitAt 86 (splitAt 116 (k 3 5 0xb519aadceb47ea23)
    (k 7 13 0xeb8709aadf059cc6e34e8ce1942e4d8c060f478b1d16d8b2e16c1f3c4d9c4b86ea03c3f26cfa0c62345ab49486f949da048274489d76a7de15e157e423ada9c1edb4890be79a363f1b0d33cf2c79d46e31a))
    (splitAt 94 (splitAt 106 (k 4 8 0x2b6c130ce05eb2335c4cf2351e0)
    (k 7 12 0x2b3556a631a05a5799ec195ad120067b11932c7987371a673271b63e511913c5138ade0178918c54c197e975c1d8f2bc5e389f19c00306ab75a2c065baba8091d8c1e5e1ca857aac4645821554200b))
    (splitAt 92 (k 4 7 0x148d008a5ca6bd300e7)
    (splitAt 88 (k 6 9 0xe5a10d895a03c4e3019e02b05fbf8a188ff26045564b07d65ad55011821991d81084aa267a3)
    (splitAt 100 (k 6 8 0x1550acb2edc76d1654e3ada5b4afa271ea689b698f566b26619961540f468fa9328316aa47cd1375263a30a623)
    (splitAt 80 (k 6 10 0x1654bb8d6044ca0acceb350a84d7aa6b75992864a8cf34c70a2937196418670ccd6c7d552053ba267a3)
    (k 7 9 0x2aa2ac93933e4a70478910564b46e8881cdc6c3c3151e6eb58981579582f9ca7e18c448f55ce20ce49a2b021cf23d1da807cad15fab45b8e102818ad7eff404b9e1f250bc62332c2b))))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p211 : Impossible (0x100000000080c000000000000000000000000, 0x41041069341041041040000000000000000) :=
  (splitAt 112 (k 7 17 0xc695f60c2d2336b12c0862ac70a78c6b05019a44e33e4649ced0d44b467b525c2a4d61a268b24d8d1208cc3992faa72005789c1e8ef2579f3128ce934c5ac3944db5a863353ac01cdac0b)
    (splitAt 92 (k 2 2 0xb2e7)
    (splitAt 88 (k 6 9 0x16d9396d0182246385be088eb488137c7258563c91eddb108d5a6da6e40b6e9e49abe2c462b27f9df22992f8b248722f2264942f657ce92840e6d35763)
    (splitAt 128 (k 5 9 0x15bbc2f54aabb30cb57f9cac5539b0cb6b5fb47581feaa3)
    (k 7 12 0xeb4484443eaed7b6c4dd12278041c3393f9e188da8994cdd21321817cbf9cbd868c9631d1e6d05e83f188d0a13c021c8431f2d4ccf0a6743e8b1ba4e8483817e8874071d255d910dc6a3)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p212 : Impossible (0x1000000000808100000000000000000000000, 0x41041069345041041040000000000000000) :=
  (k 5 8 0x315a900ab3406179032d166b453490aa427641b648cf022d70cd6e3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p213 : Impossible (0x1000000000808000000000000000000000000, 0x41041069345141041040000000000000000) :=
  (splitAt 88 (splitAt 112 (k 5 9 0x42c41cf167bdaf9e2b19a873884b21a90b23402e2d1be40e2a4cbe7c5e02b)
    (splitAt 100 (k 3 5 0x108043aac8d188)
    (splitAt 106 (k 6 8 0x1f901028955099ad060983e47c966aa9ce1d8d140fa4b5edc42051335add75881b88404b5e7c0ac5684d2a41f1623)
    (k 7 10 0x727133dc4b0db397522f8bb19e4066b6c88a07b084dd44fa4d8cc7e099966fbb8da6e7cba6afc1650fc5856ea03f225fe78e074526096230daf96ae96ef05ca01c13449171e87ca05b22272cf96bed2231f10970ec643))))
    (splitAt 100 (splitAt 94 (k 5 8 0x5100a0a239668be0ce1b50e0543c08cab155279c99404828cb)
    (k 7 10 0x152c744eb54c931609288d76d05c933d18169374f27fc80c156a06990e4674724e3057000cb0ad3225a395a9a3544b31c666b8ccd40d66b304ff2b22bc334580c9612be01f00533c508eccb24414c4683))
    (splitAt 112 (k 7 12 0x166d0263a9adb1807ce51d096af85aec1140c32adcaa88e9c61372ffcd002c928c92f1bbc8b118562be97ca130ec6a45da146095f64fbb83bc28f9d0f91e66785649b0e87099ec08cbc384a3cf04585643)
    (splitAt 94 (k 7 11 0x99d0e360b82cb3b1f071a3c9622871ce55f015a4a10411056a4441659c13858fc66387819c94c701181719561d7810e34ea88422b8ba8cab14794e09f24efe4ab3112cdc6d138d867e0470e6b)
    (splitAt 110 (k 6 10 0x54f88c889ad66a1f28e93255d91e0734cc979588861e0c641f8c564ff3c8c2b451a45229d19e412cd604e332346a3)
    (k 6 10 0x45bcf023d15ae958eac0a08e4607ba9ad6a5219d08abe56da63a2ed61bed032d4e46a3bdb646a22ac266ab645128dd6ce3368b468dd70149f311a0e6b))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p214 : Impossible (0x1000000200800200000000000000000000000, 0x41041069349041040000000000000000000) :=
  (splitAt 116 (k 6 10 0x2d5a8606a329cf1b2c2a823e68bc32561e8f9744138c97c3e609c4d123a96705ea2455faa85a78b9d829643)
    (splitAt 92 (k 5 7 0x13073538879ade06321bc007a354c30354a9052169954e0c2d4806e3)
    (splitAt 106 (k 6 9 0xb58af2972601f207f2d56c08ff221485569f0ed7101f002e14869052c56ad3454aed448061663)
    (splitAt 98 (k 6 9 0xb5e5e55a6a443521790c2c5499178a482962a430b02e4679156a25644fae513c31a842c986d6485204ad17c6b4e5480124d4095a9663)
    (splitAt 110 (k 5 9 0x6d94b0e5214a7212334f9fa36c453b210c911e407520ad0d6986dca9239a2741e1783)
    (k 6 10 0xb580a78518450bc1b8ad52d2b55c262d180b4cd56985435550236060d76a803e46f9c3837b1b2d132419a9327eb25b07b0cc643))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p215 : Impossible (0x1000200000800200000000000000000000000, 0x41041269349041040000000000000000000) :=
  (splitAt 116 (splitAt 94 (k 7 10 0x1c954f0d392b34cf22b42b1660b4598b508c0960b4c58d76a7351b2b8d9458143e5ae8c66a9b161be4bb3b5ba049c60cc2684d3013669f0c26cd1b9c27ccd4369f0abd56e6e305a1c838cdd198d2e7394662cd4b)
    (splitAt 110 (k 6 9 0x564c64d6661fa334af11429a3450a1d196359aa8f16e69c16997d942dd20412d398dd23799dd6e8e54cb52f86c504b894e4eb9c813c2c2b)
    (k 6 10 0x32d16edc3e5a41bd01aec0cda1690a729acad362c16980a310d7c3619ac81c37eb82d304ef3f3044a43352f082bd1b274f62d4e6e168f8b61a62eb5083)))
    (splitAt 112 (splitAt 60 (k 6 11 0x2729942e0e492ee84e39cd8fd7476ae3460ff3a715a15816c942b1a08633426c4df282dd3e5a30acea48d6b509805e9739cae542c92240268c6b)
    (splitAt 72 (k 5 9 0x34c1cd2e30be73e564075da94e341f678fb216165c7a5ce5088609ab8c59a3)
    (k 6 11 0x12ae7e27a21d9283ce43451ae17460d768f74a1a0aed3a7b0059e4b27435fa984afcd802d368d6d9f18572b5c7a3ade2d76a538d07534d3ca5cfc64355b1a0860d4b)))
    (splitAt 122 (k 6 9 0x49809a679043702b56bbac8d147ba520bd64785e8c920b52bb16798af4eca04a9224b3651e6a912e190df25c239e74785baa9783)
    (splitAt 106 (k 6 9 0x12e76ca075aa417a015a17a0c2cb2b4c21adc663840424cfa81fe54b870f08606006b6c8002e66a4d800cce6e0ce68d6aae02b8930b918b3)
    (splitAt 124 (k 6 9 0xa4e539449d172d93eca51012dc1913e50eee90a510964b548290b1ae5418a435a91a167091a0a71e96cb830be91843)
    (k 6 11 0x21349716b06cb9cc9e2cce6a5e4443d47aa149217039258a15a402cb51a87bf0b8b583458d7195a7123))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p216 : Impossible (0x1000008000800200000000000000000000000, 0x41241269349041040000000000000000000) :=
  (splitAt 72 (splitAt 98 (k 4 11 0x2550e44029246683ca16a153231a)
    (splitAt 92 (k 3 3 0x2a41d0e3)
    (splitAt 106 (k 5 7 0x16fe5c2f3453382df24d655fa99e6a40f305ad4044a66a40cb)
    (k 7 12 0x62279be92c0c6a0d506e707d44e756563e5bc4fb5c624623025822b50e2374d91777185665c364bb409488879e3933409419a628623f5b065e0d9716c68b8771c8316a6a25c28599643))))
    (splitAt 66 (splitAt 112 (k 7 13 0x213a00f2c9640b4bdc99f46358ed2e0d04d1a1271494634057b9924cb5604a9a35e00915fcdc6230af35248d781049f6448c683b58a318391ac79bc48d5b9c305b09566471bad9643)
    (k 7 13 0x1da610226751b9c66f1e0b5a8e3f52bf830e6f902b7c0118c861906e8b5cc95680b31cb589b86114a984d0af86275cf1ec78345d5123386406e31acd42f02c46b15c1e8c16f04041c350cecb23f51af4b))
    (splitAt 60 (splitAt 98 (k 4 7 0x55c350cf20b20465d646b)
    (splitAt 112 (k 5 8 0x690069b1b8b5220160f40d6aa162913d043)
    (k 7 11 0x944f6146cde60d42f624528d038c113ecbf30941a285623c1e298357182d85c657c3c325f55a0563ce6be482db29a9660b7876321a2faa0319005a57a50c0172314a60f47eba06b)))
    (splitAt 92 (k 4 4 0x5674f59d2c86ba746e3)
    (splitAt 88 (k 5 7 0x4c9a896e7f5201465b2c921502502c462ba3)
    (k 7 12 0x21a6a95f66b98ad219aa505667de42f4135d0ac91f4bc76b6ac749af4e6906093201a34c90c0b15bc0368f3d8dce388fb27c6e257e05535c200c682133cd38d102100a33e96a3))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p217 : Impossible (0x1000000100800200000000000000000000000, 0x41249269349041040000000000000000000) :=
  (splitAt 94 (k 6 10 0x29687373869d72d011ced12d19b2dde5ad1198fc6e524d2e6dcb1ee5b81cf46e852054e5b96364c370bec08c26c8b025ad3f56e6e44f05bec4e08d19b2d0210631512918714b)
    (splitAt 92 (k 5 11 0x6a8c1ef2c322aacad20d26857595a819a8737874e312)
    (splitAt 86 (k 6 9 0x16ba0cad40bf533ad58ee76a75daa93935dba2858557a293450b00cc26c535310c9829623)
    (k 7 14 0xaca92813186a4d2acc94bfce17b97cd862eb3259d2d3fcc812fc8f2808c94092878278647f4b4e123c52c947827c2d56c5a864087894a5e2b4f084665fe54b0b53bce130212a5aae16231271857ca24a3))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p218 : Impossible (0x1000000000800200000000000000000000000, 0x41249369349041040000000000000000000) :=
  (splitAt 112 (splitAt 60 (k 6 11 0x66c1f259459c2c0932e79cd8d338412fa81bac30342b0230af4265ce22c68c1bad9e21526354e558c86136c86b)
    (splitAt 72 (k 6 12 0x1328cf5e023b1eafcfae0637c605a5d9740855f9e2ece1fd7ac0f1856aae16f8ac1e815957e706e58c86ea63)
    (splitAt 66 (k 6 12 0x1091e2af8c2f55bc119a70035e3652b5cb1a3011bd8230c6837dbe4042ab3ec231142863d2c331463078a6721c2c242bc00423)
    (k 5 11 0x164d4c699d2bae23674678d076be7218d0243408c18af1cc0d05608568b0200b))))
    (splitAt 92 (k 5 9 0x99a6739b27006347cb539ca24cebc8ce592e2d764e3)
    (splitAt 106 (k 6 9 0x6a753a589ec3acad0672c062e188ec60df30ce12739aa37872711c2e0b18176b44e2aa42ab4ec7eb400902560913d815f215419071e1663)
    (splitAt 98 (k 6 9 0xf5b1ca40570ffac168705bad5802e4709f194a4a9c49c24f29594e1224d4b04468538f9446fb438d4e9363067290a663)
    (splitAt 110 (k 7 10 0x4270be886a42b859182b41c51a55f565d8b55291c2b248113b5a2453c56c80cd2be55a7d66351bab159c92b5ea7cf31aa85e02c08e1217d8b2ed4c6365aa9716bc2cd61816592c1e0c96235a783)
    (splitAt 94 (k 6 9 0x69b87808b7070c969114a0a46ea09e023319a72bfb1b8143cf02e6636461014e728a35a62b6926329a6729b92ce73c306763)
    (k 6 10 0x4e68f5dc0b9672c5f0dd7289c0a18cc6bf7022540635da618898802b8785cad8640164b44e018553015c35a729758385760c033)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p219 : Impossible (0x1000000200800000001000000000000000000, 0x41041069349241040000000000000000000) :=
  (splitAt 98 (splitAt 128 (k 6 17 0x84850158b481f79e2de01f143a8be860c2939b653bd85043712b728b9032c9331779fe480167459b2c06aa404b84837e10a05d0d5107fd623)
    (k 6 14 0x62c3735aa0f0226649b25a78ab474857abf06d099e8e183c0a942be0d190f174e74290ac125b8d000c1046ba49df6434e381b264aaf25218311c25540ffaf0435163))
    (splitAt 100 (splitAt 118 (k 6 15 0x4e73965803d726ca46493347cea79aa9ef4d490ce72a4f054c1518388052dc61b72a4a0a866be961c11ab1641934312c95281482c1a3)
    (k 6 10 0x42e9f2b2120a4c9504886036c89223535f2f0e10195ecb6c80517a342a870018371824dd68e266d086271c1566b768e00516db5380307a3))
    (splitAt 92 (splitAt 110 (k 5 7 0x15b5290f8c80c13bf46090df24565038464a80783)
    (k 6 10 0x1a7112c14480709f76e0b355399ad20818f8b4494663ada4cc521a001864a986a930033c40703d19ad80826b))
    (splitAt 116 (k 3 5 0x1aaa7cad3b8)
    (splitAt 106 (k 6 12 0x5618209c5598c4da8e94e00c7079cd74a9d8bd1425598c86aa2c3e2d1cd26e04430589da830041783)
    (k 7 12 0x1ca4c410282ae1d46a752059cdfa02c1d8e56ce72bc7f4040f314513c527ebd49700bb1c8df689415adaa17089d068b63c35416c3b502cafacc64304c004c0119161ed4040c3ce439952321e2dd6e3))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p220 : Impossible (0x1000000200800000200000000000000000000, 0x41041069349241041000000000000000000) :=
  (splitAt 98 (splitAt 66 (k 5 8 0x18b54d4c5b1b8d0e951274cc8aaf008db6a0b65291385a8c3d03463)
    (k 6 10 0x2ae2b8ec3a498748e0b2c4a470c8aadd340470ed098d465c140470b448748331926c911199fce99f244c623070886399c5706a384ce35ad3))
    (splitAt 92 (k 5 8 0xab870568759a400665903a2f4f1912095a68acbb49d6e9449d76424b4d5347a96e3)
    (k 6 10 0x172cb05e9ce68839b299a6a19747e971e56796278354a2e062097d00d96d1f6424e34c810948d5329c1a2c494245a28cd7cbce609cf0d529820cd068c1324198307ad3a188eab)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p221 : Impossible (0x1000000200800000008000000000000000000, 0x41041069349241241000000000000000000) :=
  (splitAt 66 (splitAt 92 (k 6 10 0x309823c8e002d5ee57a08135be50b101e303e119c44bb13349d70cdd60f83d194dc12784c7a5864ef85a2c1458850ce17c7a4e3)
    (k 6 11 0x54880b810c34aabc94455fa33c8258e9555aed81ca7495ca9d15e9461cd7a152632186d3521e84513d578355b213d8c3b2e091aa4b85789ff2c791d568ac785d198f4b))
    (splitAt 60 (splitAt 92 (k 5 9 0xae5c48032d8a09217a721a27d9229d6e390aa9c700912cea6b)
    (splitAt 100 (k 5 9 0x3b74204526605eba229b9076b86a454531e97204b9ce82bd12ae24039023)
    (k 6 14 0x24d104c639d01f2745b3801183450e63d3cf37b74b068b04c3be74bb1d8dfa606321de74b0ee35ce24353c28170b15c08460f47ea57b13560b91f2b85038bae6b)))
    (splitAt 92 (k 5 8 0x866f3047806ba59ade4ed18e142e070d1e2a1ef4d025a4e3)
    (k 7 10 0x1e64f2bf4c0c68a23068a6753f8c1a5c2e929f038ea6f0100587d1aed02f0935b8a2171a56479540e2eb9af97490681da43507a076a0d04cfb990dc5d1c530740161b7280b408eab))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p222 : Impossible (0x1000000200800000000000000000000000000, 0x41041069349241249000000000000000000) :=
  (splitAt 66 (splitAt 98 (k 5 8 0x2670265462719ad5579091d819b41aa966844c6b730a25b0c554e434663)
    (splitAt 92 (k 5 10 0x1a91d040559af125507485b298f863c006c95ae103d1b8)
    (k 7 12 0x481c141b8fc9a95513249f774a319b9c2e1110623abd468ac16a7023c88aaf4739738149c55c4e64755c66450e4579f24ab9acc10d36dd32d2c1679627a3951ae27aad52608783)))
    (splitAt 60 (splitAt 129 (k 5 8 0x2d70f358dd4de43840f34358ed91a2ab89be56474ec90e3b586468ba3148998f4b)
    (splitAt 156 (k 6 9 0x10a342b55aae9c860d152bd0226978a35eb55c304432521a5c2e1ea8462bb1da09038938d55a9a385d2b194d54e0c476a537038f1e1a3b591a59e7008ec9b33)
    (k 7 11 0x45d3827038ca688c18204ab21c2834b1db61b35581c67940235510aae5da99aa8867a39e76ba569e003465364607182687e0922c4764e15c08c3aab81ae11155b66470b0ba331fae243d541cd689970da53b2205621d4d3d562c9f74bb)))
    (k 7 13 0x1ae803d43ac288e95c66306434c4870ca04233ce8eabf51ad96aa6b65f1834f3503c8689326924c3a8719e70fa354b81ae15cf7535fa42893642089aa5922302eab27d9ac8c0406b44d32e28d6e33590d4d200e0f3a3aaf6b)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p223 : Impossible (0x1000008000800000200000000000000000000, 0x41041269349241040000000000000000000) :=
  (splitAt 98 (splitAt 72 (k 5 10 0x20a3344091a2e1ec6eb2b55c1399321880cb4c9d0d38e56833828f48175423)
    (splitAt 66 (k 6 13 0x32eb15ad0698774d0aac4fa3539e7021a062646bc5091ab88aafd3b5c332e168d3861d458cf2bc6a23189a2aa46ca34e3c5b0c40535a994d3e70118ab1dc663)
    (splitAt 54 (k 6 9 0xe5a1579cd9a253b267be64cc184d1ae0433c54c6136b204ec89983f1d65c0d6096cb8ec238046a3)
    (k 7 11 0x5554d8f0e6a05a875a35a28d78f55182468ca92635afa9fe6f894fc817c4cbe0096b454e8e57b41431f93dda57918d94615e0ac09892230db225a0d408fcfd6d9df3c5ba6005d336502f51adb2a009f9f6584b3ecb136b127eb43))))
    (splitAt 92 (splitAt 110 (k 6 12 0x2a697c296eb62f6a61dcc52c06914cd746112d727179a806186d22e66e10d31275923e86997f3c20960b59be6d47583e932ecb)
    (k 6 11 0x565abc025c4a0ccf018247aac5789be350d118dc8a8268a8e25af120c853b83169997a3))
    (splitAt 100 (k 7 12 0x9d38071299a3e0011a225ec8e9cfeb035541f8d018b0311cb345d3a65c64a2345749d5938c4033f510a5c13749d39fd5429e8047c3f59488e8e0a6436a313234ea6d0c46a5a0c28cb)
    (k 7 11 0x658e05d140194a28c0b9e5479782252ebd1b2b1f74e3dca646b980add364834562e1384a4eb54f61a1c099969961a357ef5a61355f1838d974e6ae74187a909604c4d13202783))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p224 : Impossible (0x1000008000800000001000000000000000000, 0x41041269349241240000000000000000000) :=
  (splitAt 129 (k 6 10 0x1491a8bc12ad880b43b911b3008bf52a226265714cd729ce6561c990d3ae148f620976a8a4432ecb)
    (splitAt 66 (k 7 11 0x2d2263a5066b16a358656d9aa8ae972a2acb05ac7322245b162891795da81e74222b4db65d8edb334b3fd2418694448bf5620d55456d962c52c7cae29b652915942929d990669173405c55e34c5973)
    (splitAt 75 (k 5 13 0xdda451445d00a746b902d89743b44e29d1d57ea996ae68c435a28d5512b138f2bd2)
    (splitAt 147 (k 5 7 0x6e4ab162db2890ea88b45228afd7d58795be72acb)
    (k 7 14 0x14e2c5fa89ea9726459a9d19329a57bae919311be5af51b21c193b2f46d800e721b0cd53a5031da8354b9ea952c32194dd211dae28d38f46914d004385d211ad3257385586dba354a0f4852a972604244354d5fa423b262a2a158a5ce22068f49950653552c321cf37573e5fea82ebe5d155fa8d78c52a58643d227dbf3)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p225 : Impossible (0x1000008000800000000040000000000000000, 0x41041269349241241000000000000000000) :=
  (splitAt 98 (k 5 9 0x18b13d334b2d28f9aca17ab10465cdf3658ab73349770e193619ab1f2b)
    (splitAt 92 (k 5 8 0x6a8a40cb55413582ccd33d69868ad656ca678af46b9e4c5f64d586586e3)
    (splitAt 94 (k 6 9 0xc513b83189ba3e252f255be4af61cd6ea27310922309adc26647558ab9d1335ea8871c3f50e1812ccb)
    (k 6 11 0xf584b2857c90005e8cc9944186260d16b3b583baff207cdedb647a785ac44cc656449d92871fe533958b1644a3c023a5b3c0f4a4411a0eab))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p226 : Impossible (0x1000008000800000000000000000000000000, 0x41041269349241241040000000000000000) :=
  (splitAt 54 (splitAt 129 (k 6 12 0x86a285f5590d51b2b81aee9b26409d3d5605e3cb57901a8ad5204c4fb982d0ef0ae08b2210db0e32b8a7eb57e5690d1d76b34e04bf1a3424845c0e1132acb)
    (splitAt 147 (k 5 10 0xc4c92ac723d50d116099f61c316a91a8ac5739c152037195faa1c3829caecb)
    (splitAt 75 (k 6 9 0xf38317c1964705626ab2bae15038d15923e6b408eab3ce9dc656a94cb8c6b89adc3231ec91caf4b)
    (splitAt 57 (k 7 12 0x28dbac3aa4c90f55fa8d709f0440221ee489a58a72f3211a30ea9aad52e71ac526557dd3021eed321134b7e749ba190a6997a9909759119168a05dcabe14465586deee04222b7cfde44325976fb)
    (splitAt 39 (k 7 12 0x848be86c816c7854a69b68ec5cab2b3c91f76d563515a2a2058d11529b668645bcd9a0d31749606405c09e750b542322e29e6cd0698bdcd976fb852229a34c582e572b15aa4144b250a118130ca68d22e9765bf3)
    (k 7 11 0x3d72f54e0baeb287ac857558edaaf05340b21d674f406b951a3197e96a945d175aa42aabf51ac1709454b0c862a45ec9282a1595e96fcd16810db0a3ac856caa9aac00169b5a98bb9829d7597047fa9936212d721440afc521a464c461b66bb510d90e0c9d976fb))))))
    (splitAt 98 (k 4 6 0xab1729a272af2f19bc41c35cac88c3)
    (splitAt 94 (k 6 12 0x626bc7e510e301ca02abd5220f3c49322c1fee4782e02adab9523ca70f10490098bc51aaa328afd4cacb79a44950a1e6c3)
    (k 6 9 0xa85e81c72e9dc60f2fe532c0e105d6a90249b37810240b4615ae7d444f3d5028bc68b5ae609a0eabfcf1ec4d3a01dba1038c6b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p227 : Impossible (0x1000000000800000000000000000000000000, 0x41049269349241040000000000000000000) :=
  (splitAt 116 (splitAt 83 (k 5 8 0x4b6210ab0b4f1e3cf8234c0b370a591d146b)
    (k 6 10 0x1b247f91e5010a01563ebd491c92e3f1b6dda4cd5213d984354a0ca6c0d57c65594d5141542b950a35a6b579a964329a41c723))
    (splitAt 122 (k 6 10 0x115c1e72fd1fac8d41a80053185b9d898382a571eb83baf527467baf89c91f0c560cf066bf587c8c860e1ea50a0cd4683752c1c850cafdef2a03998f4b)
    (splitAt 112 (splitAt 125 (k 6 11 0x7ad57a8d78094a68574a9483d92d52592e560cfd6d287c0f0bf51bf385c80a5caa96120f4bc5b07a110dc01ccb843)
    (k 5 10 0x3246aa9f3dc7cf97143ad2f54878c5008e96bd5e391d0365c7544590d20437463463))
    (splitAt 124 (k 6 8 0x49171a23c8f79ca22f4a27a1290d6e3f5212724c315956c4d1aa4894a35be646a162cf4b)
    (splitAt 128 (k 6 11 0xd96af01b2b4f08a6dd6111749eeed98a7042584b5e9c969169c86f965d3d52d7a594d920e42d511764e3)
    (k 6 10 0xc912848b7cb106aa803e70fa4c442f13871a5cb7006e97209216b5ba8d62d56a340645e8ca6d2c54960d97546b55a27aad3afcb0645aadc51ae7325a5ad60d6e556271486596e3))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p228 : Impossible (0x40000000000000a00000001000000000000000000, 0x1041041069141041040000000000000000000) :=
  (splitAt 98 (k 6 10 0x314096b14085984d4a0ac384da2f8f8b2371cad83fd4adfa0242f1649fbfd0148c46ea893be4aab9163)
    (splitAt 118 (splitAt 100 (k 6 10 0x627cb5fae56fd2e66b2a00f73e4635cf13290cc0972bc4c4fde131b90d5eb8f1ebac987229315be08703)
    (splitAt 94 (k 5 7 0x2d4143d802e570669063f393f59966b7c8c900f92aa2c21663)
    (k 6 10 0xa4f85ccd6abe0cb51d9825a62364de648341a0705bcc708365bbf007039bcf2a529f1c8c76a0dee95cafde6a0685f28ed52e14252267ca094eea5f8cc783)))
    (splitAt 110 (splitAt 128 (k 4 10 0x292672a2246791acd4f3014072a3)
    (splitAt 88 (k 6 9 0x2f68511fc73284afe58391735c3f93a9ac94288bd52609657253b46997bd702cc7592c98f95a80bcd603)
    (k 6 9 0xdb48fc701017204ba561e44a8f5610cc70c919d46eb2a030512318d70935220205605d943810d00e6b)))
    (splitAt 122 (k 6 9 0xd48152f8f560f029ae56fd21e89fbf81a7c665c67ef02d927cda02fa055998c8663609d3418b5cc13257678cf3f504c0835733601a79267428664cd12f59d679556190a2eab)
    (splitAt 94 (k 6 10 0x87150b0686d4b1556689745caa770102860c8b5556e2cccf8abc86628968b63225a17098d14b92cda7626768c2b335c1c0ccb)
    (splitAt 86 (k 5 9 0xd2940b8341ab902d93dce73b4edd12b50cfe9b3b795604c0699f262a12bab35c0c48cb)
    (k 6 10 0xd1b87959beab32748df8a7564b5f93a9aeab327a019281e53b46aace0e65eae044d578a039ac2b)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p229 : Impossible (0x40000000008000800200001000000000000000000, 0x1041041069341041040000000000000000000) :=
  (splitAt 116 (k 5 7 0x15151ad0051aed68f56b3870ad025c30046e3)
    (splitAt 124 (k 5 10 0xc5446b9257e5f2415a8d93c8827e0dc664889e45c572b0221eab9c40e46b0221a3)
    (k 7 12 0x1e7538365c023050b46ab600fd2c3287fd00802ba31adc10d71c309ba34f7123f5c385766c80e89023ab2b188755bc4b41fac9f56c9c804e1896960b804ed7a385a6d9e248584d023704fe190ccb)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p230 : Impossible (0x40000000008000800000201000000000000000000, 0x1041041069341241040000000000000000000) :=
  (splitAt 98 (k 6 9 0x116b4d5e38d06ad0914dd1a16896cb4de1c56b5237502c1556374d5e47a30151923b10329abc8023)
    (splitAt 92 (k 5 8 0x2de39e54f1231a6406e734c8c4c845019870b5e8cd65be250f310002d623)
    (k 7 10 0x83409757931346405e9d726cba0cc9d0a6b468936f746585683589c3b265f666b419a89c26b9f408cacd476e826604c4c098345baa6373a678eb93e78af7a176335b0ce1ab64e301e2b9e83d40cd6008eab)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p231 : Impossible (0x40000000008000800000001000000000000000000, 0x1041041069341241240000000000000000000) :=
  (splitAt 99 (splitAt 129 (k 6 12 0x35a491f0629331a7268b17e522a538a6a9208013a5817ebeba5a03aed4d5c6258edaa0276b22cb)
    (splitAt 165 (k 6 8 0x6afb5faf83e78ecbc00665bac09adb20b65a5a64c8e391c394e7dc812122f2887b912d1f244663)
    (splitAt 156 (k 6 10 0x5344fa5a0a6d8dd5c76a43442176ae386cb83800ccb21b00171c8ed78409ac1fbd55c09663)
    (k 8 14 0x14d9a43e00ede1aa5c48e92e71069d1a2942198e178e356a22ab1571026b2e63b6a8684ee0d40b7285559d5d0ae0f46994a4a99d8759c1a821ba8cd9ad07eb27acf0f4bb6753df2ed53462326e40990de3917496232010a691643b044ae8ec4c99386cb877bb758be12ac08eb65991d48bb1de227e3c3762e6e999246d96a58a57227be4099560f022fd44f326eb22cbb676fb))))
    (splitAt 129 (k 6 14 0x5ae76c80d550805d11ed98ad896a020157dcc86b805b63c60714eb207b101c9d246b48ebb59a12eb322cb)
    (splitAt 98 (k 3 3 0x292ab208b)
    (splitAt 94 (k 6 8 0xb510a942ed7860b6a85d562a278a892160b6cfe199708cd1235156646289b0789bc34514a7162591663)
    (k 7 11 0x538735c3a873f24c867d1a0cafd4cf03d58bbac14ceb4098af4e0ae628c6e3d4805bd66c0c539463118d669713973d900e94af003942d3234e92b5ca5298bb19a88c15ceb97ab18ed2211c0eab)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p232 : Impossible (0x40000000200000800000001000000000000000000, 0x1041049069341041040000000000000000000) :=
  (splitAt 93 (splitAt 116 (k 6 10 0xb51ac532d539addfc01301e2d8d07c9165d0130764062415c27de16e62c01d9124e7a30485e09c1e8e531aad2e017019a896e3)
    (k 6 10 0x62ad71e439cd38b44ffa16f23d1b6dd270a991c2e842cd3036570cb656cb41e801996c9028be1800cfd4c247e1e0c86c8ec78ae7b5004385ce64178168e1738d663))
    (splitAt 99 (k 6 10 0x4b834c8d502015540c0196eb87d594c968c1d576385b109548d1e2e331be49be1ece634126f83d1eac871e29d20e6b)
    (splitAt 116 (k 4 8 0xd4a960a01549ba1a71fa80c3c8d1a0)
    (splitAt 124 (k 4 5 0x428d425782c4fd647a3)
    (splitAt 122 (k 6 10 0x10d20cbc38512e3de407d7838486e0c5e265ce66bd3070137d24ae72cb769bf207a2ab54a8bce9723)
    (k 6 11 0x42a674f215503006790d16eb453702d0b2cb14cb8194d23ec806e3c56f43f46f922055acc8668b7bad1aa5c723))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p233 : Impossible (0x40000000000000800000001000000000000000000, 0x1041249069341041040000000000000000000) :=
  (splitAt 99 (splitAt 141 (splitAt 116 (k 5 8 0x1f9c3d9c126553e5483588cd29dc00ad56a3478b678000111a0c190e3)
    (k 7 12 0x2a4f2990035a1e08dff58387d21a9188dd646a7860ec7aa89d3115639c1d9d7257c0c0032b6c641484755daf090e3859084095ad550a4116f912fe5a7e0b18039bf5e34a57072ae0872b5588ccb))
    (k 7 13 0x1527499ca0bdd6a8e47492adce6704e9f49d5c6b5830015ae17418ccb7cc1ca689667be6c84aa8cbebc5d035236c877d063c5208053645435e3a5a1623a491d0693ad24c7833491188afb2aaec6534684ecae314cb7325ad18ac520e6b))
    (splitAt 116 (k 6 10 0x29b588982359a271ae101430ee37db15db823041f5686c1c4624e30aed6b202b22381a0c12be0a2f442808c7a3)
    (splitAt 124 (k 5 9 0x94bd205815c5016321c29978b8b95c938cb284271acd6951ce0440d689dc0d7a3)
    (k 7 11 0xc825c6f98be4f65a354f2e93f3023ce81ac868722f5a2085aa64ff588d52230f0ba405c809a8587d271c3b18ad8002ae12bc500b5c52642f00e08685016790bf4819bedf1f081a651822c10ccb))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p234 : Impossible (0x40000000000a00000001000000000000000000, 0x40001041041069141041040000000000000000000) :=
  (splitAt 98 (k 7 13 0x1d240c6ad684c523829f11909566cf8ff50a2b42f23816835369b72e10f068588e1568890f10136061c6b86e355c3838289f0fa8502c8f85426b4f90399287a40fc18b3c53211f1648d99e56b11c8c564fe90a55763)
    (splitAt 118 (splitAt 100 (k 5 8 0xb511a03b501bce5363525401ad30579e27cf231c2008789f1fbb926ad7eb3143)
    (splitAt 88 (k 6 9 0x45d642339526380a1a72af48b78f344cc28d9ba93771e0874092547cc4f8c3e4dd653d798896146cdd5d44b46663)
    (k 6 12 0x1d6d17264b33d05cca9b332c2fd1bcb78efc12ccf8cf87e012168b7eb75505475b442598f73233cf893fd00f52628643)))
    (splitAt 122 (k 6 9 0x5cdd6a9b38cb1e833cf090e35418dc68366ba50c803e6d1d72963f09f5e101acdf0c5ab05d0cab09a3b438c3a2eab)
    (splitAt 110 (splitAt 128 (k 5 7 0x1e6c948bca03b54ba9505182a1232781357bbd3a183)
    (splitAt 116 (k 4 7 0x6c9acf0d2a4f98bca183)
    (k 7 14 0x5c3f1e1a3e0197d97cd15d6ace486da1e0f234d898156ac21f64eafbd15092518d428de56b0f2f22e4c96135d57984d52605e0cc7d90bd831284034eb648ebbc99d59d244f5e3d70a6ca977a05596b34288b4260d0b)))
    (splitAt 116 (k 6 10 0xd536ec5d370ff4ec5cc8c6b051a8cd56c9468f7d61ceaab79b47be959206b01d0d9287993e4a96b894d8b5dcd8906bb7f2c0683)
    (splitAt 112 (k 6 9 0x6a840980bcf160ff991a960904d118f009699a2e39812848b6a56cb31030ad3217a1094245b5ca2565c0d0653573010603)
    (k 6 10 0xc96da2785216fb449096b25910e5e05831660d00647080a01b5870d051aa85745a2a452004dfc50c191719a3c64870b8a75f5435a850980eab)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p235 : Impossible (0x40000000300800000001000000000000000000, 0x40001041041069341041040000000000000000000) :=
  (splitAt 86 (k 4 6 0x970ee154cf6371a0583478baac4d5803)
    (k 7 11 0x14dc1a96220dc1bd78b4206a3688a6c5f796034dd4d9a2d00a5a3e79d4150d726c3a7af076341b54ab4782c4ec3b0c3ac6be49918b9d416795669b5845013ac0b07a305d1878cd56e3))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p236 : Impossible (0x40000000200810000001000000000000000000, 0x40001041041169341041040000000000000000000) :=
  (splitAt 124 (k 5 7 0x41a25080f1626913c561c381d86cec70951f0466346849d944fb46f31a559f047a3)
    (splitAt 136 (k 4 6 0x24c372a09128968e123ee579d0c0e3)
    (splitAt 130 (k 5 9 0xc7cf023cd8db6d811c28d317d285118967911f59660a8eb413e93e408867912d1953)
    (k 6 12 0x29f3c084892c47cc39b58893f37cb0d18d11b3726cb697be592439d2f76bfaf14afa2fa21a31f21ab4f1579b8f87a9e1193267c85f909b320e45e62af7e195623))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p237 : Impossible (0x40000000200800000001000000000000000000, 0x40001041041169351041040000000000000000000) :=
  (splitAt 124 (splitAt 106 (k 7 11 0x3550ecb2a89d683367aa250186d0fc3ad3bd068a05ab3d5f0293bf922351eaa0e0b15b413224638d3c7a976511528d3224418110d5695219b4021da32709f974360bd325056bb12818ac345a2619a17ab0dfc202ac6b)
    (k 7 12 0x6936e695e20d43d78a4d93452425e305431ad160811224916db79854bc89685e2a0d86c994f3742f112c00d78e30dc409e85c3e58280cd9d240bebe5ca827ee4a1485e4d0a822a22e36a92f32312e0643))
    (splitAt 106 (splitAt 136 (k 6 11 0x2365683193e3819cd41e2e3649b232544351a2d8cad68983c55eb5e2d58ed16c504ac849195be28eb105bb85a3c40f3152ac6b)
    (k 6 12 0x31c5a3fd174df3c48ab8600c434d214106e0d16cb0a92859b2d2f560b249d09299dc8658f76a281cc6b81928f7d93acec623eb))
    (splitAt 122 (k 5 8 0x6a4b8b5b46c93ea4d88378e23c18aa8c0e3)
    (splitAt 110 (k 6 8 0x10a05398183c51035a1f8af7138deb342a66e9783e18a488452706a3144697390e654ad42c088723)
    (splitAt 118 (splitAt 88 (k 5 9 0xd9623c8d10f1761b35c8df53b386c5e7272536e4193470035a168354f0a6ca64d9e97c3)
    (k 6 10 0x3358e83579e3e1ac9f66bcfac0a4f39361093e9708244f527a4b5e1d2ea64340ef91a1b18a46436c966c8cab86bcc112d234a93219657904d289b24c5059550c6b))
    (k 6 11 0x1e51680ce7ab0b6480bfaf54b9e2810d71362ffbc6b6b056be5c06ce72790ac045b644b81b2dc149a26336726c0ae080bfcc1f94c902feb648d643))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p238 : Impossible (0x40000008000800200001000000000000000000, 0x40001041041269341041040000000000000000000) :=
  (splitAt 116 (k 4 6 0x1eaaa3582868fb283)
    (k 7 10 0x366c38e3b674603c90c4e85f2ba8700b8bec3891b647237d01ca0f9223d1f65d446438536ec06b1d18943037198fb205a7966d40b0ae171834cd9d0804e5884b41e886142cd22483d043044b418ccb))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p239 : Impossible (0x40000008000808000001000000000000000000, 0x40001041041269341241040000000000000000000) :=
  (splitAt 129 (k 6 11 0x2934923e0727ea6a0087a48099f2e8ace96000b54d89a7533b8c4b1db5588d1c675835404ed6cb)
    (splitAt 57 (k 7 12 0x157179d1d65eb07ea358cd9bdc20c55d48f31bac87190c164e65a582dd77cb1d29748a6e62a6721a65d82ae13276ae2cb7e62b6287f538afc4390005d3b57165c8d2a22d3264edf6136c9d89929ba445c0c14060a1cc540e1c6e7ea22132ec156093274bb)
    (splitAt 66 (k 7 13 0x1724404b25c810ab04b73049935cfaf1cc855eb61ae40894fd62b1488229a65609b2d54a9321c21a208be199297714c5353a87370c98ac78a9a623429b8458ed320262ae18b05b8ac79a664448bf510c58ed32026fcd19ae644da4594d10c58ed320274bb2e639c3a0d533c4696344a27aae4b)
    (k 8 14 0xa4d0fe68d4c559326042523e8d222dd6af1ac0a90a32c54c8548bd2e4bf1aea99d2f0b502153bc2e905ac16e9d4f78e84bced405131dba1c40cb984dcbd3334ea7e29a1d8a8931eca29b9993d4cb9446c5aa485e74b22c769901327d8afdfc016c3891aa444d609e0a90144c15e640cb7cc0851a10279570f0cc60b25fe9ab34f73347a61a5055c201a62d14d74604c9f74bb))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p240 : Impossible (0x40000008000800000001000000000000000000, 0x40001041041269349241040000000000000000000) :=
  (splitAt 81 (splitAt 98 (k 6 10 0x224c867c2678842c36a31c5811c334edeb45df1489a306a47d923c015015c98d5af0d08164703)
    (k 6 12 0x109873e8c39ab9f408c3a0cac6699e68cb4e04eb3a771759e44874eae3d00116b1e2315006315a1928f3b32cf83d40eab558bcd56bd3867838e8699e808c6b))
    (splitAt 98 (k 3 4 0x524d320a6c0c8b)
    (k 7 12 0x2a70e6ae705da33e8d0657eb3464c575f2439b4e016ede85a3001962118ab89ad398df3356701a033c258e381d574a8933b722bd3cd3ab8c1699c4635e2488c08faa5523db92744c6e329a6068460a842480cb449519d08cb4643)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p241 : Impossible (0x40000000000808000001000000000000000000, 0x40001041049269341041040000000000000000000) :=
  (splitAt 129 (splitAt 116 (k 5 9 0x9cc930f435755f24ce86abd783b1c387d1b8d90e31ce1fc0e701d683)
    (k 6 10 0x19d121c6a1fc2ca438c1285a7b834e8c0196091f419527422dd09657bad92ba65c6456acc532475be541091b8cc6094533e8f542f41c2438d52a9c1997f9c39d55763))
    (splitAt 141 (splitAt 116 (k 6 10 0x3e70f4116d07cd5608d623e4851809ce84692439e0ec62b5b9c6b732a38d0e7a304b8ed7140683)
    (splitAt 122 (k 5 8 0x25546919f21d6b3f5e0d7257964005252c588c26b1c8f62923ad57eb860eab)
    (k 7 12 0x14d03f28907179c7c3c2f1df3f5a1001add405562305a14b4eac7851a6972a47a043779e0d731443779ad0d62391e287f011649991b8c1519cba50ae391fa9f212ad0b86c8c46434400ccb)))
    (splitAt 116 (k 4 8 0x25251aaa11d871aa2302b3478b1483)
    (k 7 12 0x63024126c9d920e9b6d0ebce8f2b0855b9cc6eb01d6c918c0485acd2e0840d00152075ad574e6332c1340c9f22404437534872462543066370696998a03c386b424b1add44aab35d188d33885ee31183848a49975563))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p242 : Impossible (0x40000000000800000001000000000000000000, 0x40001041049269349041040000000000000000000) :=
  (splitAt 129 (splitAt 93 (splitAt 116 (k 5 8 0x36557140844de83483352512c1e2996e3ec8d6019ab5db26441817a3)
    (k 7 10 0x1a482014a1f030dba7a0800333c130069c7eb39420065e8d17144b73b6d43de42b9273c568df225a1ce3598f1436a0ec6971c6db4019f234b6dbe01418136d0065929960f4763))
    (splitAt 106 (k 5 7 0x38b57d8d5401978b11690b856bd06a9ad9235f50956d962663)
    (k 7 12 0xdab5a9ba22cd3a7a051a03c5404332d46f04c977ce48eb30371a8d51b8340db4019f230696e2c7a931cd038f12c6c99ae259feb21ab42c320c9900e720bf30e58e6a07558a6c969cfea63f59ac6b)))
    (splitAt 116 (k 5 6 0x6a270c89c6b704b60020c540f3382d324520715a3)
    (splitAt 122 (k 4 6 0x22e033dc695e40430cfa3)
    (splitAt 124 (k 6 10 0x592b547004325c0235571aed521035bed86050e82a48725437b88adb688fd60197a3)
    (k 6 13 0xade135822dfac0a4fc0f285c34b04c2f0f06bb549a4004b148bc950c6b11a660264590246e315d1aaea50b859e2316464355c50a022a00238ac15accb)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p243 : Impossible (0xa00000001000000000000000000, 0x40041041041069141041040000000000000000000) :=
  (splitAt 98 (splitAt 122 (k 4 6 0x6342a0eca43abd948f23)
    (k 7 11 0x42aaad684e4f90d0822a940e560f55fa42b90fac1b8c090e02162315e3a2d810ab5d90842dc7691c96d2180cb6d111c4bec8b3890903c58c90cd8e3f4c25792981e0e82ad092c4723))
    (splitAt 110 (splitAt 92 (k 4 5 0x42f1e04d5ed7a61d0b)
    (k 7 10 0x1c6d033c568958631556f74049ac5508cf868f10638cce406634693cff204214b74980a077a1c8c8689e3801542e69066b352991c2a16a35c93746144b6f5a0039a80129e669306a25807a61358f1a0566b028783))
    (splitAt 92 (k 4 9 0x634447870e750dfe97323a1a903a0e6b)
    (splitAt 94 (splitAt 112 (k 5 8 0x25345273069c59eea54246bce95590d176375429023)
    (splitAt 122 (k 6 11 0x12ad52a5dc0f00f823a28ca8e1b2d6dbf40583bc11a17a9561a4466375a89b25b9f3d2078917301b2468a2eb9c81d450c26d1723)
    (k 6 10 0x224852b87be29eb95c936dd499ae479f0d52f180c1608894391c66522540475594de651c2a0e4a3c502a3db6db814bde0961b61819b3e80663)))
    (splitAt 86 (k 5 8 0x5541ac457b0cc53025542c558ff2da32ed2220e2a6cb1a0d022b3e8400e6b)
    (splitAt 88 (k 6 12 0x324085347680e87c354804de15ae64f01d57baa80c4899aa9890b99bc836aa61e9a2d8060998640ebc45a020663c6a58ed35f1856ab490a18e52f5e469b42803a188f96809ccb)
    (splitAt 100 (splitAt 118 (k 5 8 0x84caf13140cc42bc55b1bd7190779af128c29729fa1658b8220e9d743)
    (k 5 7 0x4a68437c5b0ca2267ab44f5b6da27ab50acd687036da77d151d4894efa226603))
    (k 3 4 0x12c3703a0da023))))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p244 : Impossible (0x300800000001000000000000000000, 0x40041041041069341041040000000000000000000) :=
  (k 6 11 0xe504fd12706f582d3e4304fc5ca6d218f403d192e8c5d1406b81fe77bc504aafb1de60e6b6331a5cee28df2c068371a0790e3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p245 : Impossible (0x10200800000001000000000000000000, 0x40041041041169341041040000000000000000000) :=
  (splitAt 100 (k 3 5 0x156d9f428d86e2588)
    (k 7 11 0x55cbcd8837eacf1924b0cd879fac07a98cdd1b38cb0c4b250a521265be424038190c550fe28125b8493e6870a6562a87f06ce5446ad13c05705b6da21501f190e93f96635151d4171b7c5110d47a3))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p246 : Impossible (0x200800000001000000000000000000, 0x40041041051169341041040000000000000000000) :=
  (splitAt 128 (splitAt 110 (k 6 9 0x41b49c1a89ce2bb72e4b207b46cd2df6a1edc36ef9526190d76f2c818cd05b43b7da44dc9666374b2e643)
    (splitAt 122 (k 5 9 0x109f3925cde6a16836c6b70b99160b44854b9c1795091c97302d926c13f2851410f4b)
    (k 7 9 0x2924abc3660af7808b603d65982a18d6aa63528d9807ce698cd5e716f91664b07834079ca529b0c8639203964ce6880b2180d06bada0c901d110c4b55a5cc4d91b331bc790c47434c87c74c1f2575d97265864850a17301c0f4b)))
    (splitAt 122 (k 7 12 0x226b036173e88fa97005faf0db6a1edb753a3c6eccf24c7a8513fea198a5ab85f1956292aba618b174921d170a979a7eb22306270ba5be4a98f057447e98b052a7561b11b364893700e547c2188eab)
    (splitAt 140 (k 7 11 0x4a428dbaaa92f32ba4914a7cb4dad46ce2b4be4e2c0ec85255af78c8968b605ed4be018d5e64cd55788301e2c90169635c20212a5e909eab0418023d21bc12cc5fa5e0d1689690045a07118345d56e3)
    (splitAt 134 (k 6 10 0x6da07044708015a660dd3ba718259d2e8222cb2c0e80f4749b3c587c06ee40183fae86d01bc8325e86fb3c5803462a37aed85be68e93430ac1b8d0b)
    (splitAt 136 (k 6 10 0x42d178550350cca9aa1b6eb28868d0035e0c369b06959b8db34470bdfd63344ca803f5516783455595433d1fa929578601c6bd023)
    (splitAt 118 (k 6 9 0x85f3db9236c3fcc9491e19952ab8585a04b659f2cbbfc0192f9ebc2aeab12c943b9290e643116d0202580e1b23e514203aafeb)
    (k 6 8 0x42c2b8e123b6dc1fd7f9d3ff3a7ed324c33c54cd16e37488d02fc88643619a9623274b21b812eab)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p247 : Impossible (0x8000800200001000000000000000000, 0x40041041041269341041040000000000000000000) :=
  (splitAt 116 (k 4 7 0x16adde13e7758bc3502ae3)
    (splitAt 124 (k 4 6 0x8a0721a154ef54c012dc7c97023)
    (k 7 11 0xe9e93273cb910bd2d1631480c5e18d38e9241d60e85e1c86e85a10d81d01ac46995c8968787e90f6345ac4158047c990b41b76b36056978a8049c60f2b8367a3757201040910ccb)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p248 : Impossible (0x8000808000001000000000000000000, 0x40041041041269341241040000000000000000000) :=
  (splitAt 66 (k 6 11 0xd3a78585466024ee3b1f9b3d57091dd400938ccbb58135c2a92085f2b832d166b45a438f5588c55c40010b597189663)
    (splitAt 54 (k 6 12 0x10b5794d00610a468e1741973439329ad080858f96861f45ae3a3a15594d218d08d33747559e0c362abc802a34034e33480c38d42c245c8e132f4b)
    (splitAt 186 (splitAt 39 (k 6 9 0x7a9a68e2345ec9110c068b6334b772a78acb8e15018f46f34898f942ac58102b19b957922f4b)
    (k 7 11 0x16a00868d55181190d818ed41aa6c083204c76b5590d16c9c04084cb98dc76b402900ab77459262a15b2a031e8c12bde8366074931b8fd447ae8cd64380194db190fd64f0a65e963db25504a35e046eb068c76d841a2d5542d18958052a0190f143bc93c365c7a5db3))
    (k 7 11 0x6a471159018572d248682c6aa6911e8cd4040078624e3b500240981e97ea40a6c1d0b462ae34b4ca1e40068a42c64b6317463b6c20ed7b203218e44e040ac66e55e48bd2c9f70c0ac80d14858e10061c7b5dad040142addc542b158080c7a306c08219a801281c1c609e532eb2e3d2c7b78db))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p249 : Impossible (0x8000800000001000000000000000000, 0x40041041041269349241040000000000000000000) :=
  (splitAt 81 (splitAt 98 (k 6 10 0x113155434d973f0eb3a10bc5a8b5c7236da4c416345a231498d22cf2a43582f0c1e15485dd0a64703)
    (k 7 11 0x7ae801878686c8f1786e715c3cd7958cd33c89a32c004c76a299ccb7175aa75758f4e219634cb9c06b9a06047cb40784bea22798f259f2f0ed58f027add781eb81d5619aa9a54d011bab8c6b))
    (splitAt 98 (k 4 6 0x19b945340e8422f3c1d355c0c8b)
    (splitAt 94 (k 6 10 0x116c9d16b8f82a606a98063350cd5fa0c7737200d132734c802ec7590da0ac331896ea6782d0121ac154aab3023)
    (k 6 10 0xc504a128d3aa4d5c7834195d65c0282ed7a3f5c1dd68b4c6845a87fd6d58d32e7d00306c0edc0b5c2b6dba38182bc5cb51102e8e0660475594d866b05c60adea98188c6b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p250 : Impossible (0x200000800000001000000000000000000, 0x40041041049269341041040000000000000000000) :=
  (splitAt 99 (splitAt 141 (k 4 4 0xa6499b1b8d900e0e6b)
    (k 8 12 0x3174f26e3b6064ba414e3b53043359a419acd190ed51aa6ab54ab73ad271ad3ac95f0a3523453acd4cb06091fa5fadd49c76d832fac93a595125d9d8eccf60929b6521c6097398c132d166b29a65a522c68a350a34d5fa991d7e1b323c16a65a58f6cd553359912e856e534ebf121c65349b89591d58ed4cb4b5a60cc12bc122c12e731aa504d779aa2be769d4576321b65853))
    (splitAt 93 (splitAt 116 (k 5 7 0x7650f8b03e512ec427dc58dc01a3e5c0073230e3)
    (k 6 10 0x2aa1eb4ab65c8739a493b5e05e480962de47a3f586e8b61923e16351748585cf4230066590d20e24fa98be1939d00332ec60912d3e2e4d0a494215e8dc663))
    (splitAt 122 (k 5 6 0xa971eb75aa7ea560755ca9832259190d3207e065234b)
    (splitAt 124 (k 3 5 0x1799394d6ad89a7)
    (k 7 13 0x555a0578378b16b8f3916f65a7b110b21a0b14dd90371ea7522cd6aaf83aaad217a3bc9062112d2aa2d8045ad696aaaa2cec9c7236dadb646db786a37400ccb29a34e740aae30fead5e8e5701d7d00e6b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p251 : Impossible (0x800000001000000000000000000, 0x40041041249269341041040000000000000000000) :=
  (splitAt 99 (splitAt 141 (splitAt 116 (k 5 9 0x22f1fe88bd439c84571a2aa068a3427fafef8a14f5558a301ca9d284163)
    (splitAt 122 (k 6 9 0x10ba7f0c62803a9164785d2e462ae3486a392034b32d7314122bd52c79275aa7c9316230562923aeab)
    (splitAt 112 (k 5 9 0x21ba1c726142b4b87f44a470ad2712342119a44e03)
    (splitAt 110 (k 4 6 0x3498d604791b674886c8ecb5a)
    (k 7 12 0x4402ad2ad1899a1daad204cc86d9e010b5498dd2fb294e3e680d06190e47c921af58e5082965c280c6b854f548532155f2c1c950fd21a44862315aae1659a45527d19164346a535582d43f46d9208850828d1e948d6b)))))
    (splitAt 122 (k 5 8 0x76b1d18adc86e574923e95242fe23065d51565374acb)
    (k 7 12 0x221423c9f142c6478321a5435e35598d21a85825c765ba91c6b4816c9d0b4669aadc2d70bd9f0ac3a76e2b65841292371ca5788ba31198c146faae731e2c5eac021549f1e1aad12c466582a068c689c060f42a4020e6b)))
    (splitAt 124 (k 5 10 0x2b80c956c0021bade52103718abd126fbb8c171e7fa860841daa002e5487a3)
    (splitAt 116 (k 5 6 0x2ae3158b062bf55adb2e340504d01c30703)
    (k 7 15 0x2aad72f92d405c8f1294187021c9d542bc29730672c9d0b842b8783457a2280d72b412f4a8210d6236c89d6ac9c7eb17c021274224fd2108ecb46a946f64b50b2742fa12118032e737ca0c4b527e06563))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p252 : Impossible (0x40000000200800000000001000000000000000, 0x1041041069141041041000000000000000000) :=
  (splitAt 116 (splitAt 94 (k 6 10 0xd401de69a2d56d131033041e1d614cd4042012680d26e4c322547b1072d43ad0b51a54f5576b5f1504e13a5ad47c5eac2c33cc17aba902c799aed1e4e848061c51ab3)
    (k 5 8 0x15aa1c466e988a9566aa615bc168354bdf410556e374e09a380c6b))
    (splitAt 124 (k 6 10 0x6936f492ae837f2150342f5205d269303261e49883c1d26d9f4c9fa566c0326cd46434563a291334d160439b3aacf2219879aa7268a42a90b5cc14ab51b3c654d990d47a3)
    (splitAt 100 (k 6 9 0x1935c84a54da69b7c188d726011c28a8f3facaf809224230153019e44b43842fd74840adc6cf3a41544cf22169a2b9e2e4a8723)
    (splitAt 128 (k 6 11 0x22adcd98ae341a45906d0c1407d40f9402d2a6812b711a8c524dd2608a2eb481646cf07a5838094db88c6b)
    (splitAt 92 (k 6 9 0x65b89c1a64078e0e3e495885aaf0dd55383148685b8d5214928bf1013350b366834a90fa1e248623)
    (k 6 8 0x2aa0dd283e9ec7cba561c6d374f6771ae354ab71a34d69a1cec8d988f17409d47c36585c1a0d1502f038d06d1f1e3c868342fae41d3243c1e8d0b))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p253 : Impossible (0x40000200000808000000001000000000000000, 0x1041041269141041041000000000000000000) :=
  (splitAt 98 (k 4 7 0x3ab81a0526e0a75f9011960b23)
    (splitAt 88 (k 5 8 0x1d4169372a0970c88002ab9cf67c839d8dd6cfa39cd9c82ae8ccb)
    (splitAt 128 (k 4 5 0x1e4ca6bd416858eab1a)
    (splitAt 112 (k 5 8 0x2d7429f56ce020056aa17d56b35ce1435acd7a4aa97491a61459b4ba3518285643)
    (splitAt 92 (k 3 4 0x10bf4026f)
    (splitAt 100 (k 6 9 0x7aeafdfe2c735aa63d5b3808531aada29ac76c0f19537cfdfe07bd9e68c393c41a2d0b)
    (k 6 10 0x955391cceb35087869f199e9558750df1f199d46e365b1b6d2af2a858f23234f52451414c8ee340e55c13bd0b41be7ef527823a8e6b)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p254 : Impossible (0x40000000000808000000001000000000000000, 0x1041241269141041041000000000000000000) :=
  (splitAt 123 (splitAt 93 (k 5 9 0x194cf211744d6a9020bcf3a5a80daa70a219963b440d6d913d8d183)
    (splitAt 57 (k 6 9 0x1ce89543e54cb2188dabd0a6907eb2a4351d649446eb01c635ca4469812c009ec68c1dab8e3c2996f9c38d48f4b)
    (splitAt 66 (k 6 9 0x691ac5b38042aac86c8ca688d0426bf5c5f017ef321a35d4e55c0510ccb29b5921b2a0c570663)
    (splitAt 39 (k 7 14 0x29a34534690b91ca4340b32ed452e3d009d2d463963dae89a60462c1da95eb5578d4d0ed51c8c1a5cac74a310108197b9d5c004fb2c592e91165bb7e68d0e14d94d36e19076c88532c8b45456e72454857898c09d666869c3174bb)
    (k 7 12 0x86b976ce91533551aa50b90a9d223ccbb51db81eb4a3656bb5e1aa428c197b933f4b92d950a42a7078ba5cba30696f32065973152aee41a9ae060d546ea6307eb8a35a5c8c7683a35498c81974bb)))))
    (splitAt 141 (splitAt 116 (k 5 8 0x2c00160ef8546ea9201cec2d2b30438471a11c8)
    (splitAt 112 (k 6 12 0x2570550d351c02a334bd0d91380c1249c2d8aef30bc1629bcf20bf4b5182c60b74550d691114db1c0fd22734c022d1843)
    (k 6 10 0x674f9388d0e2148c3acd1af89cbc2ba1243588d94c8eab11b2c871e2aad1055f5383f485296091d5763)))
    (splitAt 116 (k 5 10 0x5b2c626cf17f7f809a196191f43aa51690634acf72e2a8690583ac448)
    (splitAt 122 (k 4 6 0x6b82444d2a21b832b02197836b374caaab)
    (k 7 12 0x12a929a8795246a8174aac3a51b8cc60b8d03469aaf4a42d788100e6454d27440c8233f57da437581a33199679d291290ad1c71291a5834c85f40898a140e64b258d609aae150f99a05c919623)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p255 : Impossible (0x40000000000800200000001000000000000000, 0x1041041269149041041000000000000000000) :=
  (splitAt 123 (k 7 14 0x7656f21a81c688add7421ea932eb2dc9ac863b6063b5c20ace8cc6d962cd576894d6644771d99bd07a5a055c4d681afd7460d698a983235d1aa494954643413596efb267cd38a650f5d0d93c85665c563b455c0d6b58ed70c5facd40d17418e4b)
    (splitAt 129 (splitAt 116 (k 5 8 0x159d5a388d1e2101643251200e146c922ef464b92d6906ae217a341aa46b)
    (k 6 12 0x166285c8385e7903b520697396a404221f2aae0c08819fa334d961f946b0196a1c7215303eb0f390bd4603ce0d199722c70b6473f2d802850232f4663))
    (splitAt 116 (k 6 12 0x3cdb74ce3cd923c726f9ba01d188582d601c008c2a68ce439aad01a3146644715a6407e8d5592e5ce8068c54a1e5450635ac9b6341d65686b)
    (splitAt 124 (k 5 9 0x2d71595096b1043b5bcaa74c95e0bf07f5c071aa85e40cbe5b005934801197a3)
    (k 6 12 0x3c81da9a7ade19c0352902d2e0669b3d184333f14690f8167c871c299f67e8f964bc9695325431bc32a71a0232e52154493873060f053bae0cc88623c58399f63)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p256 : Impossible (0x40000000000800000000001000000000000000, 0x1041041269149241041000000000000000000) :=
  (splitAt 123 (splitAt 81 (splitAt 98 (k 6 9 0xb56a19f59b1c31cd11b3d4e56ad391da99566c70e66e70883523dadb3b527a1a24c834d90a91ad6cb46b8366aa4703)
    (k 6 12 0x5674e6ba0c82b40abf786dbe3518cf28cf40854b130260fd501134417b511b20066259eac0c1382059f43d620caab54cd193ac071866808c6b))
    (k 7 14 0x54e1f53873021cf8ba39acad5380caebc439b502ce01540fc0e33480806106cb50b068c455629d3aab8e9314231aca6aa48f606334b1e6922d84d62a6306db4690f9a3512f41964355abf8192aad48f4b))
    (splitAt 116 (k 4 7 0x946956d52051e3056a8a23a28d675c8)
    (k 7 11 0x3488d11ab580eaf06069eaba354b515303422199699c3a1e2b61459e1c524732c5235ad70dc759a0cb42e88fd2c86d538e473342fc197ccdd2ccf69bf7e8d4e85a759c103aaec60b8a44fe88e0b82082abacb53134663)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p257 : Impossible (0x40000000200800000000000000000000000000, 0x1041041069141041041001000000000000000) :=
  (splitAt 116 (splitAt 88 (k 6 13 0x3678fba41a2c74d6e00ed479aaed2ac8ec1824d1fe400d79fe6d40b3a41be5cb3c4a080b93600ec3d76ba3864a628ff0c03c73)
    (k 7 13 0x468204548ca295e0914c090b21c298419a59bd56095146f1206c3718da1635b8daaf520006b1e6a9a3cd394e068eb622b146aae36f28378bf1d50106588e980d643e4a579611dc723))
    (splitAt 124 (splitAt 106 (k 5 9 0x396a9d6aff4387855c63b0dd0b1ae3255c043900ba4b120868d8a3)
    (k 6 9 0x5ad566536d43cd9a3802a101a26c1188d42726041d56ab272a4668216836ab9536f2b0302c46fe5867247f922ca81fe5078321827046463b0cd5505d21983a08591c6b))
    (splitAt 92 (k 6 9 0x31e0e20ee93ab2c5c68592908cab10b34e0aac068d0e2f69863330f3ca47a02580c724b837c95f14432ce0a155e9723)
    (splitAt 100 (splitAt 128 (k 5 9 0x19e2e1919a1421b43c7164361ce48f256ccc6c5e6356b22663468477489056a301b3)
    (k 6 11 0x1138a6cd1380a9cae90f0a824e47e719c0e3864953e07e151c86c202365c18a40a980d52a93638d0b))
    (k 6 10 0x15379458b1a1b30e23710aabe7e0eaa3d1b842cf3c0db88d260508dc1a0d2e0164349a8342b41a1405a0d51b8dd4956b688629b38005e28851e9723)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p258 : Impossible (0x40000000000a00000000000000000000000000, 0x1041041269141041041001000000000000000) :=
  (splitAt 116 (k 6 12 0x1af24c814dcb1723b0b9019a48a420d3efe46341a8b76989eb31d97c97360f9367430182628f03c182716450c0e35b8d1a71de55867d646b5119aac15a9e9d5a1b100f0683)
    (splitAt 112 (splitAt 94 (k 6 9 0x2f384323b254c2b3bc992472b6b955e04609478e85fa44b0a1a7541d16ea4483c35f2b2a631a7c583)
    (k 6 9 0x372858a03c54014bcca689c0796d903e0dac57c05e3508500c19b3e5c506d9e18381b2c642b550bf0663))
    (splitAt 110 (k 6 8 0x1a42ffcc8f9486a16134b86cd2918165983c08ac8c9b333a8e15690f7daca77ab2f9c908d514598c6b)
    (splitAt 122 (k 5 8 0x25418d1081e62aa30c982217199ce4d8ca04c335da82c2923d2)
    (splitAt 118 (splitAt 100 (k 5 10 0x2344fc52a70f12afc048c6234064a0304f2b8192ee54e7364da93932723)
    (k 6 10 0x1726c425dac18fe5367c33495749b23348970a37606ce198ea69324f393649c128581739861f2cf863850b35f007fe479e1abe22a70f06433c9908f8750879e5448f4b))
    (k 6 10 0x1295f228812058d5adfc9b3fcc0c6bf17e58789248d309a058b3c1da488c9452734c804ad603aadf207d514d5ad13030e2cf4b))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p259 : Impossible (0x40000000000808000000000000000000000000, 0x1041041269341041041001000000000000000) :=
  (splitAt 123 (splitAt 100 (k 6 11 0x149ac5e44e4f1b38032266b9bcb1357ca8149d664f3231151178c49fa90d0000b1ccdfa1156f01867cea775c1d8cc809d64970623)
    (splitAt 92 (k 3 4 0x43669269519ee3)
    (splitAt 80 (k 4 6 0x564d3346346099a30e399b27b0e34b)
    (k 7 12 0x10a8247a8f742ba7a4135fa7ce6a8dd3d573a9ed310bc6431591c7306be30accb1da840ba7c8f12fde355c7a79ab9c2b32c0b54c83cf832c46e9056571213d811be028cbe19a781931d7375a2bd735ba89cc783))))
    (splitAt 129 (splitAt 98 (k 3 4 0x13b9c065d8)
    (splitAt 128 (k 4 8 0x534cf29a63b2acc0c2a14f2a26bb271d8)
    (splitAt 112 (k 5 7 0x214ef6ca856659f183019649e02b8ac783)
    (k 6 10 0x691e209bdc6cdfa00b54a8e14ce2b544d635da9835f18255d56ea801783d40c93a371bc7b10e65854c0737b8d222398f93e46735e26201e887192a04d942899d0aaec783))))
    (splitAt 141 (splitAt 112 (k 6 9 0xa57836159aa85e34334681424439184d012a1563c182d5a4658d2c8690c4f8c1ca85623)
    (k 6 10 0x7ae803d402797862775b1e0f171918248b04ad6634849ff29b6878311d5634d950ec6ca85676a0b406ab629e41cf06692384d3e12873c188d13a563770e11c4691f008dc48e6b))
    (splitAt 116 (k 5 9 0x1f315e26990eb3ca01a5009300b06acf5558dde29d9d24c9144771238562c55671423)
    (k 7 10 0xb64f1454956cba775bd992dc6a941822b31825cf659a5cfa0caab4886c8d6b65d2c123172f021978b8a55c8aaec6b90a0e71ed4c787c5d243c86d902a460590dc007997599059c1d5623)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p260 : Impossible (0x40000000000800200000000000000000000000, 0x1041041269349041041001000000000000000) :=
  (splitAt 123 (splitAt 81 (k 5 9 0x6ae2690e14093ced2d197a5e81dba4e340d6a98bcc0ab1783)
    (splitAt 162 (k 6 8 0xed53827c66b406b35c1ae681002cd5166b54816a2b337f01531e0cd4cf01a06b6670ba26ff5e1fae81acf3ea35e031e53)
    (k 7 12 0x394cf025183d46b659afb359d3a31b998d1428cf50058347a8d78a8069b2a39aef778acb358ed70c4359aa1c28cf9a0cd01acd62b06d95be28c28db2c5d5ecb77eba394f315baf821997eba0c70a8344d7ea0ad703b263a0c4359f3)))
    (splitAt 129 (k 6 10 0xaba52a4333d1604ad1ac06cb591adc78a00cfd1b281cf31599f23058fd4d2e71aeb3a33192b159d768d2841b865a64079281f83d186df398d3a1e7d9e3f078a5442900590e6b)
    (splitAt 116 (k 6 10 0x566b341c0d6a1d58f8a0511198dd6078365c0830cb9745690b9065e775a77be5863ce543935d850227160d86f05a4a01643)
    (k 7 14 0x130bd5cc0a48f5cc32610696e487e332c520df24a8088a32d1e91a44e63410c0b3525d2dc28eb30bc711d8453c9910c1362808cc7837db076a0035d18274b14c92d5938c6b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p261 : Impossible (0x40000000000800000000000000000000000000, 0x1041041269349241041001000000000000000) :=
  (splitAt 123 (splitAt 81 (splitAt 92 (k 5 10 0x1daeb6290f9a8060cb460981a58ede0f9606380e3)
    (k 6 11 0xbce9c2af267cd20cd4086788d18395ad5d0a46c504ddaf8667de4e80fc123d2cd3222f1a3118458bcc3109331b17b10160996df1460099284d62cc08eab))
    (splitAt 92 (k 5 9 0x74c299e55b5f643b680ed00b5c030c3ca3499f4eaae38afd58b)
    (splitAt 100 (k 6 10 0x2244449f036e834c8abdae4f9ef3127eba5634393a5052e6292263b48e61866ba38a60ae6c657a14c96cd86802e92b7b1103023)
    (k 6 9 0xa9c0832f5cdd60946f2c079cd66ba00b1db8b1cc7831da82368f3c00a0ac3f1996437523ad6d19f234b))))
    (k 6 9 0x29a29c0658005d3d967355b8e478b8b8b742e78ba3aaec78a47220d5658be8cc6d929be3b52183b4c1cb844451af28eb14e772e409cd52871c8e6b))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p262 : Impossible (0x200800000000000000000000000000, 0x41041041069141041041000000000000000000) :=
  (splitAt 128 (splitAt 110 (k 4 8 0x7e42bceaa55c98140591e174b41aa3)
    (k 7 10 0xc58015396e0901c16e2f355123190e72c7c51e7886cd5698ff698c3aa9700e05a2d0015e32188ec436287e5e8d4468b5c9032005c298e039e0bcce6b9207831cf0123cd37818d6a34b))
    (splitAt 116 (splitAt 88 (k 6 10 0x1193e071ab98e4f081964bbf0852639381a5ddb8c42a41a5ddb90cf81d663638c481b0ce163855f9603)
    (k 6 13 0x10be43255030063c647848f558d72c3780243792d56a34c20e17cc00024ccd544a1990d2b71a6a03c6471a1e7aaac038911ca69841c23595335b0010e34e1d746a3))
    (splitAt 124 (splitAt 106 (k 4 6 0x95aa2ae846374f4ad930ddeb69a4a3)
    (splitAt 94 (k 4 6 0x46d7224df38f34281b9507424183)
    (k 7 11 0xaa5424852280c4915a9e7b1f244755b2d4566556aa6c2ae05b258586a004734a88386c01207269594d606cb1c3618236788312d10af451c6a6a3e4a0df2ec69508d7863638d4d15e9035ab83381e0f4b)))
    (splitAt 92 (k 6 10 0x42d1e2b4a8a0ab2cf9e87c1eaeb098f440724226f943342e26e1dc8eb6485b6d03bd702a703d1e932de388d81ca82d2045b477ab219a16e3)
    (splitAt 88 (k 6 15 0x12a0c500b8dca8281f0db6952ebba1920381d0c4815df94aca4c71a88a686de069718b8afe67c82e188f138ff336f1427d2db692d9f0368437f2c0683506f0db6f02a500188eab)
    (splitAt 80 (k 5 8 0x13364bcf1b7c51ec40194d826221fc346535c6eae34b)
    (splitAt 100 (k 6 10 0x86c32c3e437c3932a3825218a0df26a6436e370d2b41a4352b20e4e10efc3689e440ab2a6238501013c6588b9b3cf2c8234ae549446042ac4219530192f9e188a41880371a10b)
    (k 0 0 0x0))))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p263 : Impossible (0xa00000000000000000000000000, 0x41041041269141041041000000000000000000) :=
  (splitAt 98 (splitAt 110 (k 3 6 0x881e678591a81a)
    (k 7 12 0x1537c4a9f3860554536c70b02c3cde22cf10162391aab029adb5a90307c4f14b778a64366aa1c44c9c96934462c0e8b05b97d2b1e4b6db00599a556449623470bf664bb19f3b1a443e1b2c6d663))
    (splitAt 110 (k 6 8 0x48ac832c76c29832c2b44d7269071933a0d261524e4302dc699e690972ac3648d47aaac04840a2c6b)
    (splitAt 94 (k 6 9 0x1c9752a01216799c9f3c72384a827aae5641e68137f18331a2dc3c3c28f6a6846232631579c8f93c10a408ccb)
    (splitAt 92 (k 4 6 0x133f161b81e6b900e1e19949103)
    (splitAt 100 (k 6 9 0x39448c908c36df3c6df087611b58ba2ec72a9941ae50516db5688a8b0603077b88de4e0e89b2d328706bcd73e4b901a1d2b4cd812a1b8a7ccb803a1f24c623)
    (splitAt 86 (k 5 7 0x468f3e2aa16496a58e488c46a54e768f98301cd72368e137cbc5daccb)
    (k 7 14 0x1cdb389130db89cd472035caa804ac2b04894d6f1a6f1d09a6c8c488b78b58b88a9e02a063b416cb246bcc13e4df212b057680aceb9391d0d32834abc50a8b5505b239a3e66311f2a2d1a501199783)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p264 : Impossible (0x8000808000000000000000000000000, 0x41041041269341041041000000000000000000) :=
  (splitAt 100 (k 7 12 0x234af9a1532d1498d4322a09d968871f0f11cad1519353450e14a38763ac9500f0ca9cc8a804dd4a965ba9915046ea27c180db69500eb92bcb9656311b0c0a7ad1a160b81063)
    (splitAt 92 (k 4 6 0xacd2b570067b8fd66b)
    (splitAt 116 (k 5 9 0x24d66e3c1532d2af2e246eb74f4ea23e4dd7081aae8f076ae1478a4154468b4c683)
    (splitAt 112 (k 6 14 0x9f512e59118918c61d501cc970e187005e973374f71ae3519a9ab53878e2315a003d18304e8b00c830e386c131c08c2b34c8f4e03a0ae1825c643)
    (k 7 15 0x4aee5c8dc507c8591e96db5bba8018aa10b84805063d184d0175b4829f20a8c2676db96b532a0517ecf96dd6a05096234072f0d55eb869e05a16a97a6eeaa7ccc623b01953c2c2e9723e0e3)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p265 : Impossible (0x8000800200000000000000000000000, 0x41041041269349041041000000000000000000) :=
  (splitAt 81 (k 5 12 0x294230cb826bd5dcd92d7b4610e1465b8ac8160d1aa5ce35aa44224cb3c98f4b)
    (splitAt 135 (k 5 9 0x75d1871a4571ea15d941c566986464332c1689f208e2ac5ad409ac86e8709344663)
    (k 7 12 0xb57020190e115a8a971ed6d9c0b59a4866582dba500971c2b8e1cd7090dd0dcc032b8cc7ea205240cbf5f551cd7ea63354399e6ac700431a0498d2db2c2cae8068d55886f04a8dc7c4c86c2e92032c6a68d74f51b28d38d69c258e14826fbca1c28cbd5a0c435ba89e6b460c76d835d2d171a8cb7757b)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p266 : Impossible (0x8000800000000000000000000000000, 0x41041041269349241041000000000000000000) :=
  (splitAt 81 (splitAt 92 (k 5 8 0x12699fa42943c068c53a7d29190d81aacd759120c80ca6990570c5695206e3)
    (splitAt 98 (k 6 9 0x22445844d8702386eabdf47a56ac6210b99a4ca0e2470e77f4913d00b516d51933e0aa172186633585a7575824703)
    (k 6 14 0xac85fd9ba70a31531378a81732d060810cf354c98cac47a3071b597c70cb3e865c14432e0d34a9c306d36a431000d32073cb9386e3a4f1da85c63c46089772010418eab)))
    (splitAt 135 (k 5 10 0xc8248e61b986454010cc15664b20ce560923d2d5634c59ad5086ce8e2b)
    (splitAt 63 (k 5 9 0x364af6cd96d7d2de6499169429a2b54c4c8b2b29a34c5b66aaca2b)
    (splitAt 54 (k 7 14 0x3499fd54759d3c824d308464aad5640d624db354400b1da47d21a3aed641812c86dae9557658387aa118ed103b6c7015285c2e8712334e8abcc714cd605d013c32b6234c560ae786559ab1d2844098adb2c5b73057399304c5ed981d9757b)
    (splitAt 153 (k 6 10 0x1ea238f59d2b1e2c0c550b21a8c53110dc48c86b71162656938cd3a2ab31a4d9bf40875b18aa17eb37c0c868a58886e2470aa17395a4e36e0a529868aacc637b)
    (splitAt 171 (k 6 12 0x5576e47c55d215cf0cab3563a50881315b658b6e7ea2464c1317fac0ecba59a15e3b58e64d1a9cbcba23750344c64592ad657650bb012dce2b6cb1637b)
    (k 6 11 0x76b3729b346219b67c721535583559060980912ceacb4b8533e68c5508ed7d46f44916977440cb8533c46d973ae6eb51c26bb511b8007eb6588aaf72e700dc15aacc637b)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p267 : Impossible (0x808000000000000000000000000, 0x41041049269341041041000000000000000000) :=
  (splitAt 129 (k 7 14 0x1a8ad1a2051358ed1aed4afaadb240cbace0d55c48ed71501031e966b543509403477a89ad955bbb0a8cb066f328531e0d974f02c3891da9169667bacc829a558245c2c9dcfa46355beb239ac13a56321b658536593e9ea88fb00d1ec3aa559bb244d76bca4159e091a465973)
    (splitAt 141 (splitAt 116 (k 6 8 0xb50077c2ab331a23529070903c02188e16a11070921de068b781900f060b6e8038550183503523)
    (splitAt 112 (k 5 10 0xa8ce4b8aa6a04d0e1570d08476b44b1480508dc48ff32417d509c06e342f51a563)
    (k 6 13 0x196505a8c20a16b93a168c055066438e174f4c9f005b755254c2955d84099f0f06ea15c901c306737861f4bf5f1808723b5a27f02a352ab1190d912a5788d11d5763)))
    (splitAt 87 (k 5 9 0x14d13ad310edb195992c856ca2b35b16be4e56a96ac186ad88ab)
    (splitAt 159 (k 6 10 0x3148682d02197146305b216bd5762ab891cd75934dd355a7404625637334cd00a9eb7246622b11d8f51162cb)
    (splitAt 69 (k 5 9 0xed1ab532db264758ed5ab0eced4ab6c9091a2ae6ab11a2551467acd8f4b)
    (splitAt 51 (k 7 11 0xed321db0cdd8550a3523ac85f5921d52011babd18a4ad62a658a66bc1b66cfb1a58ed86f59c1dabb31db1453409d93108f72d98aeca465344e2a65d82af7315a5e1eed66bced96adb3d93219734758edc1a2f6707d90acf214c588c53a5e53)
    (k 7 11 0x1b354a9761d4d76a579978155c48e16ab978ef43cc1c29962335acd8f4b21ae733aa8090b5824cb29ba56329a426b29a82b243c1590ac4794c86c519d540485ad2699e15199966931cb23850a32ea8465374ac70ba1d8742244d787b)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p268 : Impossible (0x800000000000000000000000000, 0x41041049269349041041000000000000000000) :=
  (splitAt 129 (splitAt 93 (k 7 11 0xc5b0c80424fa7d543ec96944871baa169dc429978ac0d4db28c43b8019978a948cd0633cc9f4fa443426a0ccbb1f650f601c3c0cd5c7590bf068f141827c27c81c3c386038c46a5600190e6b)
    (splitAt 116 (k 5 8 0x1cb0b5434d5aaf8e1264471a3adb690d00a02078345a477123)
    (k 7 12 0x2ae2ad217a721a878dea2a9c6598ac18bc3420065fe5690085e48b6da37c1105ad54869664434838e4759ce69f8b20878ba7902260ba7a570ba555a3319aa8d3995674b51b39f1e955763)))
    (splitAt 124 (k 6 10 0xb53295327015aa5c79c08c887093241a2c2f8c9480167350fb98a7ad2bd2fd4e6fb029a5a8cc68304f83)
    (splitAt 116 (k 6 8 0x6ce0d0c7c320540715faad68aeb83818ac049a2bc34661c154bf000d571406e24643)
    (k 6 11 0x22d80424e84034ee013648cf55bc0665bae93e40fc08685398483325212742d724dda8aa15f0f07cb8314184332c4679506563))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem doneRoot : Impossible (initR, initB) :=
  (splitAt 126 (splitAt 100 (splitAt 99 (splitAt 78 p0 (splitAt 66 p1 (splitAt 60 p2 (splitAt 54 p3 (splitAt 36 p4 p5))))) (splitAt 81 (splitAt 89 p6 (splitAt 109 p7 (splitAt 79 p8 (splitAt 124 p9 (splitAt 129 p10 p11))))) (splitAt 105 (splitAt 66 p12 (splitAt 78 p13 (splitAt 72 p14 (splitAt 60 p15 (splitAt 87 p16 p17))))) (splitAt 87 (splitAt 129 p18 (splitAt 66 (splitAt 89 p19 p20) (splitAt 138 p21 (splitAt 57 p22 (splitAt 75 p23 (splitAt 147 p24 p25)))))) (splitAt 78 p26 p27))))) (splitAt 98 (splitAt 124 (splitAt 80 p28 (splitAt 64 p29 (splitAt 92 p30 (splitAt 76 p31 p32)))) (splitAt 92 p33 (splitAt 128 p34 (splitAt 132 p35 p36)))) (splitAt 106 (splitAt 92 (splitAt 93 p37 p38) (splitAt 80 p39 (splitAt 76 p40 p41))) (splitAt 94 (splitAt 116 (splitAt 93 p42 p43) (splitAt 112 (splitAt 93 p44 (splitAt 87 p45 p46)) (splitAt 124 (splitAt 80 p47 p48) (splitAt 122 p49 p50)))) (splitAt 92 (splitAt 118 (splitAt 99 p51 (splitAt 87 p52 (splitAt 93 p53 p54))) (splitAt 112 (splitAt 78 p55 (splitAt 93 p56 p57)) (splitAt 116 p58 p59))) (splitAt 110 (splitAt 80 (splitAt 93 p60 p61) (splitAt 86 p62 p63)) (splitAt 112 (splitAt 86 (splitAt 93 p64 p65) (splitAt 99 p66 p67)) p68))))))) (splitAt 132 (splitAt 93 (splitAt 98 (splitAt 112 p69 (splitAt 72 p70 p71)) (splitAt 92 (splitAt 106 p72 p73) (splitAt 110 (splitAt 80 (splitAt 66 p74 p75) (splitAt 94 p76 p77)) (splitAt 106 (splitAt 88 p78 (splitAt 76 p79 p80)) (splitAt 112 p81 (splitAt 116 (splitAt 94 (splitAt 60 p82 p83) p84) (splitAt 94 (splitAt 124 p85 p86) p87))))))) (splitAt 105 (splitAt 98 (splitAt 124 p88 p89) (splitAt 110 p90 (splitAt 92 p91 (splitAt 94 (splitAt 122 p92 p93) (splitAt 100 p94 p95))))) (splitAt 99 (splitAt 98 (splitAt 72 p96 (splitAt 78 p97 (splitAt 60 p98 p99))) (splitAt 106 (splitAt 88 p100 p101) (splitAt 112 p102 (splitAt 110 p103 (splitAt 116 p104 (splitAt 122 p105 p106)))))) (splitAt 87 (splitAt 98 (splitAt 72 p107 (splitAt 78 p108 (splitAt 60 p109 (splitAt 66 p110 p111)))) (splitAt 94 (splitAt 72 p112 (splitAt 78 p113 (splitAt 66 p114 (splitAt 60 p115 p116)))) (splitAt 92 (splitAt 110 p117 p118) (splitAt 100 (splitAt 78 p119 (splitAt 86 p120 p121)) p122)))) (splitAt 117 (splitAt 81 (splitAt 98 p123 p124) (splitAt 75 (splitAt 98 p125 (splitAt 95 p126 p127)) (splitAt 78 p128 p129))) (splitAt 81 (splitAt 92 p130 p131) p132)))))) (splitAt 138 (splitAt 93 (splitAt 116 (splitAt 88 p133 p134) (splitAt 112 (splitAt 92 p135 (splitAt 78 p136 p137)) (splitAt 92 p138 (splitAt 124 p139 (splitAt 128 p140 p141))))) (splitAt 105 (splitAt 112 (splitAt 78 p142 p143) (splitAt 116 (splitAt 88 p144 p145) (splitAt 110 p146 (splitAt 118 p147 (splitAt 122 p148 p149))))) (splitAt 99 (splitAt 116 (splitAt 78 p150 p151) (splitAt 100 (splitAt 78 p152 (splitAt 72 p153 p154)) (splitAt 92 p155 (splitAt 110 p156 (splitAt 112 p157 (splitAt 118 p158 p159)))))) (splitAt 117 (splitAt 116 p160 (splitAt 100 (splitAt 78 p161 p162) (splitAt 128 p163 (splitAt 124 p164 p165)))) (splitAt 123 (splitAt 81 (splitAt 98 p166 p167) (splitAt 87 p168 p169)) (splitAt 116 p170 p171)))))) (splitAt 78 (splitAt 117 (splitAt 116 (splitAt 144 p172 (splitAt 150 p173 p174)) (splitAt 124 (splitAt 106 p175 p176) (splitAt 100 p177 p178))) (splitAt 123 (splitAt 144 (splitAt 116 p179 (splitAt 112 p180 p181)) (splitAt 156 (splitAt 124 p182 (splitAt 128 p183 p184)) (splitAt 150 p185 p186))) (splitAt 105 (splitAt 116 p187 (splitAt 118 p188 (splitAt 122 p189 (splitAt 110 p190 p191)))) (splitAt 129 (splitAt 93 (splitAt 116 p192 p193) (splitAt 99 p194 p195)) (splitAt 99 (splitAt 135 p196 (splitAt 141 p197 p198)) (splitAt 116 p199 p200)))))) (splitAt 144 (splitAt 105 (splitAt 54 (splitAt 98 p201 p202) (splitAt 60 p203 p204)) (splitAt 99 (splitAt 66 (splitAt 98 p205 (splitAt 112 p206 (splitAt 92 p207 (splitAt 88 p208 p209)))) (splitAt 72 p210 (splitAt 98 p211 (splitAt 92 p212 p213)))) (splitAt 93 (splitAt 117 p214 (splitAt 129 p215 (splitAt 123 p216 (splitAt 116 p217 p218)))) (splitAt 117 (splitAt 72 p219 (splitAt 81 p220 (splitAt 75 p221 p222))) (splitAt 123 (splitAt 81 p223 (splitAt 72 p224 (splitAt 66 p225 p226))) p227))))) (splitAt 72 (splitAt 162 (splitAt 105 p228 (splitAt 123 (splitAt 93 p229 (splitAt 81 p230 p231)) (splitAt 129 p232 p233))) (splitAt 150 (splitAt 105 p234 (splitAt 117 (splitAt 116 p235 (splitAt 100 p236 p237)) (splitAt 123 (splitAt 93 p238 (splitAt 99 p239 p240)) (splitAt 99 p241 p242)))) (splitAt 105 p243 (splitAt 117 (splitAt 116 p244 (splitAt 124 p245 p246)) (splitAt 123 (splitAt 93 p247 (splitAt 99 p248 p249)) (splitAt 129 p250 p251)))))) (splitAt 150 (splitAt 60 (splitAt 117 p252 (splitAt 99 (splitAt 129 p253 p254) (splitAt 93 p255 p256))) (splitAt 117 p257 (splitAt 105 p258 (splitAt 99 p259 (splitAt 93 p260 p261))))) (splitAt 117 p262 (splitAt 105 p263 (splitAt 123 (splitAt 99 p264 (splitAt 93 p265 p266)) (splitAt 99 p267 p268)))))))))))

end OMA.W315R2H2R2H3R1H1R9H1

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H1_R9.H1 :=
  OMA.W315R2H2R2H3R1H1R9H1.finish OMA.W315R2H2R2H3R1H1R9H1.doneRoot
