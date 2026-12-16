import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a2fa1ceb04884600ef7048eb69a9703c663a784/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H3.R9.H4.lean (via LTS Wiki)
/-!
# Green 14, W(3,15), branch R2.H2.R2.H2.R9.H1.R9.H2

Assume a coloring extending the nine prescribed cells has neither a red triple
nor a blue 15-term arithmetic progression. Two reds in a triple force the third
cell blue. Fourteen blues in a 15-term progression force the remaining cell red.
A cell forced to both colors rules out the entire branch.

The certificate adapts the cited bitset argument to this branch. Each lane uses
434 bits, leaving space for shifts of up to 216 cells between lanes. The split
tree has 41,062 explicit leaves before the last nine levels of automatic search.
The checker prefers cells in progressions with exactly two uncolored positions
and otherwise blue entries, then three uncolored positions. It breaks ties by
favoring bands near the middle of the interval. Any choice preserves coverage
because the search always checks both colors. The kernel checks the packed
subtrees independently, and `splitAt` combines them.
-/

namespace OMA.W315R2H2R2H2R9H1R9H2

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




end OMA.W315R2H2R2H2R9H1R9H2


namespace OMA.W315R2H2R2H2R9H1R9H2

def pc : Nat := 0xa925272934b331402b36b1a0adb7a4a6aba72faf373b3a9a3e33a5a39e7d3c35853f618b3999944d654544816b7342863d9d9f9b67414c6ca14b5c624f507c989c466e4795925a53726a788d80496490608c43834870745177594e977e4a898f5f7a917f765556849396885457585b878e528a82
def pn : Nat := 0x40b721a9a0312b2da629b19e3a3ea7af9a2fad33373cab7d3b4244a394398565353f9f4592a5868b9b989c46614b5a814f7362993d484c505c4d6b416c9d4a67476e538c604e647c724943a1968054907697958d587078745f6a518356597e888e558f84915b7a89775793527f8a8782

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


def initR : Nat := 0x108000000000000000000000000
def initB : Nat := 0x8228240200000000000000000000000
private lemma finish (h : Impossible (initR, initB)) : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9.H2 := by
  intro c h102 h113 h104 h117 h105 h93 h111 h123 h99 noRed noBlue
  apply h c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hbit
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 104 ∨ i.val = 99 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbit) with rfl | rfl
    · exact h104
    · exact h99
  · intro x hx hbit
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 117 ∨ i.val = 105 ∨ i.val = 93 ∨ i.val = 111 ∨ i.val = 123 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbit) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h113
    · exact h117
    · exact h105
    · exact h93
    · exact h111
    · exact h123
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p0 : Impossible (0x3400108000000000000000000000000, 0x8228240200000000000000000000000) :=
  (splitAt 101 (k 5 10 0x1f237caa9ca9ba4881bf1d93431264f10d7b4637db95df6ea406a4c187de06a573ee35890f3)
    (splitAt 150 (k 6 12 0xa5acef1586e4100d4f1053a5a25e3575511468374c97af01222c00b331bd50de0a769260907c5a7335b0dd0829a8ed86da41c97e3)
    (splitAt 129 (k 6 10 0x40daa4a09fc01453adb200e90e3c2add46fd7c6e479ee4893998b27b975bd5f03a22aa68348b6b)
    (splitAt 108 (k 6 10 0x2962422df8f6a31ba8ad40c4e899a5b90c7782a262389a496ae1225c3314c7052dcc8b756ee03)
    (splitAt 73 (k 6 9 0x7da3971b45b1e6e974916c4720b3048a18a34db0832cb7e369b631341a9fa7c70dc951de3dab3198d4572d9bc30523ddf28322cc053)
    (splitAt 157 (k 6 11 0xeb7e928828451d3edabe0b52033a12c9220e8ab44d1c126e25d2d84f832cd80c8ae13e19975dde7168334da2a77451668a6341bc4dc41cd3)
    (k 5 7 0x95addc8f4db13546638b75d4f10f311c331225a9e24e6e9166e96e0041ba8b0c27299cd3)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p1 : Impossible (0x8002400108000000000000000000000000, 0x9228240200000000000000000000000) :=
  (splitAt 89 (splitAt 127 (k 5 8 0x226c259bf1426898538ccd752f40d9a9ea8ae463b6c700a213)
    (k 7 13 0x1130362b4a10d42153d4f57e62b8f22a21edaa3afa829a0f1294727062863331c67160857e04592d134e7f9e3c2b8cd0e7a986213d48163cd16f8598a522b362627a7cee5dcda245b670c5526ee69175735ae686c334b75b5515b73a1b4353d515c1723))
    (splitAt 125 (splitAt 92 (k 4 6 0x8bb414e98e07390f96262714700b)
    (splitAt 82 (k 5 7 0x41a4354bc170902f168107239de4390549567c5bed705dccb3a60f2a6a26b)
    (k 6 11 0x2da8b3454df2a3649b36b8ef9a190d825ad32aca4cf9f1b300a0a2b9196629d81b52855b59101139e2da5b66ec027aed663)))
    (splitAt 95 (k 7 11 0xb3d47c7ef890a61b61261f1a9aa4784c4014cab4540a7cdff9f3c145fb52355452a41d5b5236a70362f81a8341bc455e2c81e208a75614cb9a2d0a22c8f68e69570cd46aaa0d1669140b52cc3e647c3)
    (splitAt 131 (splitAt 85 (k 4 5 0x4254554227345f3b7076cd723)
    (k 6 11 0x627882aa4547e659f3a8e2357258a4552ca83c69a04418532ac1ebeb6d5328abe2273e5452bc080a2b97d5853e5ebda997319a246a050cba240992a07e7e96da24d29d5b93))
    (splitAt 119 (k 7 13 0x3978e4b56fd275b158d4ad62865ceb6090aba9a041ce1bb3a5938f307a64767cb890a76cd29c278f424f2a543b7ab4e63cdaf36f1ca9e72552d66950f3b1bed6dbf7f517765bc455b9149b6d7eee44a6caec7ef8bf7a2f8683)
    (k 6 13 0x1adb65845938738e3c39a94edb8ad4e6d6ec150267b5c887765b3eb5e74ab3782534cb328b6ba4d101315a82436d1262364e5588d93f0ed98ed6eea3599d8fab))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p2 : Impossible (0x202400108000000000000000000000000, 0x8009228240200000000000000000000000) :=
  (splitAt 95 (k 6 10 0xa56a08d3a5c56d49d966bca549b5bed39b1c96293d2ce6c5683f4b8863eddaf52c40ae2879a2f5166cb128234d2cd9e64b1b138663)
    (splitAt 85 (k 6 10 0x192e3541161364a9cd3159b149b2014ea46cba60358f50c4227a78cd5406af731bdc51c17a9866a940c5b2f8c1404aa5d8df1d8dc74971a25958075ebcf365992c663)
    (splitAt 100 (k 6 11 0x2068d2d0f1382b6cb3c8104bd0ca9d6b1efc1cd86641173867568b3445c254f5c912731e38d06437168c598c4b)
    (splitAt 130 (k 6 10 0x18ae5f5aa67dcb96a219d5baea56905c23cb1c31c78915bd45cc48fb7af4e6bcdf6a771e2f78dac798c4b7cb2a5343c13)
    (k 6 10 0x64c130b98d50e364c11cb020ad3217786cbd4b9fe8ab3dbd592408f96231897c9ea827b912948971324982e7044a763)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p3 : Impossible (0x200002400108000000000000000000000000, 0x8209228240200000000000000000000000) :=
  (splitAt 125 (k 6 12 0x136a2539c24ae5ca849a9ab136988ad12a30e62aa7402c2da9ce6b3cf819b143ce9628599ad4e6058ac5637a1a6c0db15bb384d0da0b4cc60354723)
    (splitAt 85 (k 6 10 0x6ad4e31142ab114633451669b44bf2f567cd36bed0e764ecd172a4e9b7a83998f19be4f0a31aac8a938b2198cd8a16f0941816e3)
    (splitAt 100 (k 5 8 0x22851a578e0d34ce698e47ba95966953cd2b44e735929ed4a333532425c5723)
    (splitAt 130 (k 6 9 0x5b5058125b0b6bb14e61ab94cf056b90b9d58cdfbcf6a53ab4e64b2721a3cf129cc49af3454a277b9b23454a49cc625c2b912d95298b3)
    (k 6 10 0x13689370280936b334da25f90aecce3698d5a69b6c6240585626c848c7393c816cc34870c624f8b41a14bc8167353681763dc8b048293681735a53)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p4 : Impossible (0x42400108000000000000000000000000, 0x208209228240200000000000000000000000) :=
  (splitAt 127 (k 6 13 0x352bb5abb0b344ac28c5a29001cdab59b2b55bb3cb46a166add2727562414f544a09f16e9b1b9821d7e3fc9a78b6e313)
    (splitAt 112 (k 4 7 0x4661bb2b55862603449af621df600b)
    (splitAt 97 (k 5 7 0xa5a23a406817e1ab01a5b4b225ee529f17e1cb34c33)
    (splitAt 92 (k 6 10 0x11358bc30e6b9f29b3ad04aeb34d802286e61b6ca26813067c5ee5685b547c780dd2a43a71aa28b6e9622895ba4b183301ad780d5180c0b)
    (k 6 11 0xd3c79a5299e7868a75ba81289b8d02556bc06a8e18c4e18cdeae76cb74a456aa95c6b94f1e01cf8610d02626258b3)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p5 : Impossible (0x2400108000000000000000000000000, 0x208249228240200000000000000000000000) :=
  (splitAt 144 (splitAt 133 (k 6 12 0x2edd88e4bb656b8c01d62d56454d3b7a2614c069e5abe849d9b927344a0128a3bcd6f0d4ba596e79e3a0c92b4fd44b1670ad188ecf180da2ea3)
    (splitAt 136 (k 6 10 0x14a9de1f1a2f0918b1954b2db274e0b1d98b8e89c2e7f38b2152ec63b54858c4d36ea4063b6c6a3)
    (splitAt 130 (splitAt 147 (k 4 8 0xd5026aa0027165b5d9bc6adb8b47cc13)
    (k 7 12 0x1aae1d8e4e95a729e02a15e8990d6aca6f0b23afa9142bd2612f5500943b5c1331e2d5a050d6b86acc860c6b86a72d398aad10d41ed44d4a20d41ed09457232540e75c8d20e2e56f98b3))
    (splitAt 134 (k 6 11 0xf5a20ad165e4931c5faf519dd96385d944f54b6d133a5e614ce6bb1cbd4c765aa7c396ac3c598e09fab4d7612c52f3a2723)
    (splitAt 128 (k 5 7 0x1ab44ca24cd6496a65e1441669cd50228f8b)
    (k 6 13 0x176b5e74035aac7cb04a272b6a3f7c8aa09b68b8cd265a5128e8bb13154015ed9c3a8e68b3a50a1d7837490e65759b8d5c304ce6b91a84bd52da2482c3518d89ab7559dde20d4744f8b))))))
    (splitAt 114 (splitAt 147 (k 5 9 0xd5e3cc63a9f00cdca95b8b5917a98674b42a93881680b8539c38fa54e01603)
    (splitAt 150 (k 4 6 0x1f6fe7890e45faa1d49380580)
    (splitAt 156 (k 6 11 0x38df57241eb7c0ae3cce6c12268f379b43d78b41f8fd47bb7322f53137c70cce6a1c789c667eb44f3b30c62a25c7d83a53fd78f41a700b)
    (k 6 12 0xd1b1c6e3958626a48bf10cd501ea8002d768523bb3741adcc56d291ea5a738b8631226f8e184ef52d3805993))))
    (splitAt 150 (k 5 9 0x85bbc3c5baa1f8fa26eb41bc6db02b1494c53c3a220c0b86428a2e797628e1c337da03)
    (k 6 8 0x71a450a9e954f6302e188a3c4007d134da808fa58674b1b7820e89a2d4073608458122d4144d47c5aaf158452231d2c351b7daecf694603))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p6 : Impossible (0x402001108000000400000000000000000, 0x8628240200000000000000000000000) :=
  (splitAt 84 (k 6 10 0x7248f027864d880141911d93aeef8de546d54bbc308fa2637c0281bb3dcd120316537a93bf89da050390826b)
    (splitAt 83 (k 5 9 0x8d9382d4a0b35da5db8e5c94cd34195116810b8943da45a7319a5c720f3)
    (splitAt 92 (k 5 8 0xcd6ca50162ba54d1c9d920db6b90a8bb5299f3)
    (splitAt 85 (k 5 12 0x153629b7d824d8c2db6bf79e20d2907b5a7b449b570c137576e7c3144f56eb983e0b3)
    (k 7 11 0x13689714a2d3e55591139e177418449e10f5e8fc06173eb4e68381b3c7cb5e44547c9da479331270fd6197eee443c13a1acda094b5a442aec91683098d902e55d909355b245a83fae528b50704d6b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p7 : Impossible (0x402001108000000000000000000000000, 0x8628240200000400000000000000000) :=
  (splitAt 98 (k 7 11 0x4b7af5cc1c888bb2499d0e96edf846db669701993387eb54210ab93712e66971bbecdde64b4887b653c33a110db7a4d72979ed8a6b91edf25b697336dcd78926e5df12d8981b7d76d723db9af192dca683d52e111826ec93e7c31ca20e2b)
    (splitAt 82 (splitAt 62 (k 5 8 0x22d25b34866697a6bb5af9259a45acd4af03a19a779834bb6b3669f17c9aa25b5cccb2522b)
    (splitAt 142 (k 6 9 0x52b54114eb35e827aedfae869b4c6916d35d9f7b5704810cdf6b5211f2a331a64f8b6c9304fd9b04fae2b)
    (splitAt 150 (k 6 9 0x67a97de26c111354542adf26cb8093d351cade4888a6196e3528c3295c335cbd04fd9bf5d0db227ea7eb89a0ce2b)
    (k 7 12 0x18922a4c693a69429e1ba66b913158a91b8786f0b4335aa38a6e6050bc5d2c37dcd0e2808d2bdf0ea38bde66db25aa709bc59a686697a6ea69c2749899c479bc345a44cbb6d9ea1a54ef4dd44f5ae2f934336de93))))
    (splitAt 74 (k 6 8 0x4a7f84ceda4c4efd595761913618159f71e6fb4f69102b4a2d63936ce92e694e1cedde056ab16334893bc89ae2b)
    (k 6 11 0x656283892d454ed22e3c5a8a9da45f156b8a251e615cd345a69e1d46df9a13364c00a36d3422613766856739a2d63c648644b64c10488986d1e794eeb))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p8 : Impossible (0x6001108000000000000000000000000, 0x408628240200000000000000000000000) :=
  (splitAt 125 (k 6 9 0x528ad8e7f319a3c8a5274b858e406d266b8e493759bdd639c1176dd52937bed8e7fce931dfd2b4cc6b59ad518040cd511537b13758a62d960759dbe41683)
    (splitAt 135 (k 7 10 0x650db4046f0e2bc74b40780378e3340943f196dbe6a4ce3a6c5271e8617a9ee65057498a7bbad02b9a45d3d1729f8e1334337b8b443fc6cb85a935ad15569b1144bea0670f66f8ca1132ee866097cc25673452683)
    (splitAt 85 (k 6 14 0x6f9e38b41b559a7a930b51b550455e90670106eae7df09359b86f010e19b4dbc526fb639ce492e207e35a71a8941a930b9afd384ea67924278cd2e219c10cdda12c281f73)
    (k 7 11 0x190c8532525126549c6ad153b953164b67929570cc32877da14b5b9379b4752ef356b41a923c550f035664a24844b2a51fa503270902d714e2a15a92f3ee44a08c4d76a1d6a0694e6b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p9 : Impossible (0x42001108000000000000000000000000, 0x40c628240200000000000000000000000) :=
  (splitAt 88 (k 6 10 0x14a19a267315ae026d9c44d40e1689dd60a03489d10d294b2f9a52945be2e6982e0de2e1549867870bc53494f06e02260cd16833c7772e55f4a238939ba479b73)
    (splitAt 124 (k 4 9 0x3520b47027a78757e5206e340a19c71669c)
    (splitAt 76 (k 6 10 0x4d12ddb0c13f299a5bbad1399a58bb1430598656b98cd21910195a69ce26b11158b860b3d54a1063be60a9dcd68971c599802c068b730e4635285bca72982a7381bad2ad36fd09557e3)
    (splitAt 136 (k 6 10 0xa4539c4a679118a53bd1311aeb74b8aa5a35e280dbe7fc2ec19319cc19f0dd695ef97dab4ec40f56146b69383c066036f9cd349a93)
    (k 7 11 0x136a57e3ed0f01be93ad748b3148d517e062b456d1189888644db1838555a51969d0020cd4e63c81df35261369436ff3d2d1457f844cd98a9f0094a69b1acc6b873cf25596dda01b7cf397503527e3)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p10 : Impossible (0x2041108000000000000000000000000, 0x44c628240200000000000000000000000) :=
  (splitAt 136 (k 6 10 0x149b3d235aed12c0035d9c75a1281d560a637daddd26b56cb032cf169ccc6ad355ab226581b2837951281f1683)
    (splitAt 140 (k 5 7 0x1d6a97bee194e2978e6f934cf9527e36545a6986bd252bad13864737daadfc683)
    (splitAt 132 (k 6 8 0x17775779d96523ad17b1bdd06990cd13106b52f7cca3b0d56c06a938e7092a02278b74887b7046c96a6e58ce9e3)
    (k 6 11 0xe34ceca23658efe99abe70375bb951c0866cbdc15bbcc8b64b73f4d56254b9b2062b5038c54786c6e62a55d00f08bc9bc7226a803cb3883186578193a679e188867e3))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p11 : Impossible (0x2001108000000000000000000000000, 0x44c668240200000000000000000000000) :=
  (splitAt 98 (splitAt 142 (k 6 9 0xe99a43f1c3274c3275e13cd5623c2d36d57a4ab35b14c50302eb3ba9aefa84271dcbd260dd220e88a0463070d0b)
    (splitAt 150 (k 5 8 0x4247c32021497a4e6a859aa5faa0683758a16605bac71d5060583)
    (k 6 9 0x281e19166172494db5335db5139aefea888a6a06bd2c182a541f0f0c9ad31d28b302e12208754389513e2c1e93ac8b72a565070912c08e2c1b73)))
    (splitAt 142 (splitAt 82 (splitAt 120 (k 6 8 0x6e7a9794a2de7225d5755db62f24f6a82f7327ee61995649761774983463a5727508e96ebbb786703)
    (splitAt 80 (k 4 7 0x6a60b491b4bb7a95aea966ade47b8a4c0f0b)
    (splitAt 70 (k 5 9 0x3260f055ad76d57c92ad958a066366b88439da966ade5445e0d93030b)
    (k 6 10 0x31acb27f1096d5034af7238e022acd73b5403a62217730402d1325c09ac32b455c5a5331ae77a1476fb6d92aaad80d6a84c964993e0735b66015717c3))))
    (k 7 12 0x6afa49805d074a518da6a1f8525394ae138309b6a88a42d2aab79cd7255a8e7ce11b40f52759267e92acb5c2a9381d12b39d16d73878a9f0d37ab87c252613441339ca1673be70b4891413499d5f591663c2a373))
    (k 6 10 0x1097625613af1c0fe24a1674b70f85a448aeb5e0e949854dd3816f1e6cbc4b3668279d35c93386b959b034a9cd30b2269483)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p12 : Impossible (0x2002000908000000000000000000000000, 0x8629240200000000000000000000000) :=
  (splitAt 129 (k 5 8 0x1c9aa840e8cea2e7c905c76598d2500f5f098970cb072c4e52c412ceb)
    (splitAt 141 (k 6 10 0xf6d2a8621f359b893e17301b7ffb635759abcc4b064f3444e1b961b4c6f32784b4b9896cac4922f00b8675a2c9c0b8ee3)
    (splitAt 132 (k 6 12 0x1ce1fb529fa3e32e1fb5f4e299270f5a6d576f94088919e2ead6879b48c5671463605130f0dae4b4e53b5a8cc6b9f7bd3ac4b)
    (splitAt 126 (k 6 13 0x626c94ed47e2cdb282d66d90339480cd365f47a60b7eb076f755a7847ce54782407462cd13f2b3da8a3f89f09784b4e1b972985b6430da515c394b1712ceb)
    (k 5 8 0x3153fd78231cff5e124d99816e4d3b4b472c06ed4937cad14603)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p13 : Impossible (0x2002800108000000000000000000000000, 0x8629a40200000000000000000000000) :=
  (splitAt 114 (splitAt 156 (k 5 8 0x367cee9c4c53ca60df3c7466548d92b48cea52e9539c6d83f8bc0f3)
    (splitAt 165 (k 4 7 0x1894e05764ea6680be252d9647899bdd903)
    (k 7 12 0xb34b9658c076fc3118c700b88b80422daa5461700845b44fbaedee5780f73ce0c73766cb789b823c7480155dbc0e6b6c956203d2193ccd0221560d1dad5e3e18d52dca42a4c6b03705c537481625398f14a032d91cd3)))
    (splitAt 141 (k 6 9 0x54d7271d66d93e519278dadc3660fc5dec977ca578ad1a7270aa34c6ab391f0ee9caf540d727eabcb9d65853)
    (splitAt 144 (k 6 12 0x2ae542046e77c46f24a4734c8d4ec10345b519d2d10e8691925a978d97c491966b566cd21f6829e0d761ad027b583d1aec32053c7e9b2d045a603)
    (splitAt 135 (k 6 10 0x56770164691985810001a078e7c4a96502c00169b7354e0416dff20169b6d95028ae36ab3767e3)
    (splitAt 129 (k 6 10 0x23387d29a9396d5a61c06ed73403c1b27011b4c6ddecf6ef30260d964e0169b73d4996e70ef90a6b401f16235b805b4d1db35ab169e3)
    (splitAt 156 (k 4 5 0xcb95435b88ce26cd1b311be3)
    (splitAt 84 (k 5 7 0x25569352b1cc0e0ad70237339abc3221c080ef7021a767e3)
    (k 7 12 0x2ed1bd26a70b965c3c65b5d9e7e4d924d22176d0e0c8200f1367199198de4a1d6a080314e516b4a47293664fbaedba7d2dcd128736233c6d92a8035b2df0870648c78e6ce97ab1aaed8a6a85489b646b35a07e1d28d40fe9c53))))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p14 : Impossible (0x2002010108000000000000000000000000, 0x8e29a40200000000000000000000000) :=
  (splitAt 135 (k 5 8 0x44b2d16744aea7cf8413655a0178eae160a68d839362d340dcf53e38b)
    (splitAt 95 (k 5 9 0x6546452ed8be6865e11905b29b7f08c8ac1b2b518b182ccb56c4eccd2c4dc82b)
    (splitAt 115 (k 4 8 0x3642947b500d8270146a851b84c4b34bb3)
    (splitAt 100 (k 5 7 0x21801973d4096b4d4c8661168ad7f289644cb7481bb3)
    (splitAt 90 (k 5 8 0xe98223d93d598d43e1125d85cdc90922feb59af4763918d31aecdca075529aafac4b)
    (k 7 11 0x44c52709217b73020ba12c328036c072eae526da2b35ae425cd70b7579227c5de44fc26e406e1207a6a32275849167cf974f061b394d82791176dd44f5a493fe065420dcb41a07ddfb90ac46f73bc9b26b767c3))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p15 : Impossible (0x2002080108000000000000000000000000, 0x8e39a40200000000000000000000000) :=
  (splitAt 137 (k 5 10 0xb36c8c6a843d6704108d51ed76c5a1f371b24c083589059d604)
    (splitAt 95 (k 6 11 0x2b2149cc2959cd6221362f1a0d000a563ce26ca782d09151968c00690af54dcf06e34e6b1723)
    (splitAt 89 (k 6 9 0x16d10ec35aa35699adc1c8ba66340bde5692303b3d4f108eab59abc02fcbf584c420d6a76614c16e2f7a258d027d356a3)
    (splitAt 101 (k 6 12 0xe49f2e814c2ec4c3a542f85a4170ad0069f7dad471b418b513568cc82dd9d2805a756e7c423)
    (k 6 11 0x215890eb4b659fe35c9dad0a452a8b9b65b365d16cb788c934ec35b1df8b9204f1e0ef3871dac4f1ad20b876969097666b4f9c3e4956a3a277950d3508a0b6a9e4393fadab)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p16 : Impossible (0x2002000108000000000000000000000000, 0x8eb9a40200000000000000000000000) :=
  (splitAt 114 (splitAt 137 (splitAt 103 (k 4 5 0x31ad413c15e393b0ab)
    (splitAt 151 (k 5 7 0x75b49a380046cdecc4aff269364d7c59a69baf3)
    (k 6 13 0x296c98b9291772e27af31dabc22d576f40bde26c4d6a6f351baaf08b3e6aabb40a29ae65b9b34ab9cf2b2026809e9f1de6897f99a452b855e297cd007a5966340510f9bb3)))
    (splitAt 131 (k 5 8 0xf1f0901090054d479901c4bb66a0fe22a7e3c479bad2624ab38c81723)
    (splitAt 125 (k 6 8 0x1a6b54d4285239b12c6fd1f146ca4a8365b05350951896cb1ce282dac46cad415d12251de4709c1bcd13d9578d5c351bb3)
    (splitAt 149 (k 6 7 0x1c6fd1cd4e3977b4c8e404f95382504854e70dd99a70b9a5d6e17de7f5d8d5e707666344fea026a3)
    (k 6 11 0x2cd2a2e36d93f2a73a2d06a770a2831bc045b339b828beacc688e3d54178b6e273d48f35513f1edcf1fe5b983a55e28e92e7bb076f9e6846a24625ba5b80aecf1ea706a0922791c13)))))
    (splitAt 97 (k 6 9 0xf368b96da24f32255b3dcb205c43934526556597a625c2c16942e90d65912feb06a6e56392268b43244d2b24bd38623ab)
    (splitAt 137 (k 6 11 0xeabc84917536c9c854b34a84b94c1794e57aa4025bd344aed9ae1dd3766e934cd6bc06682bfca876000ad24d256e5e2edd12892a74b55cd72b6682b94891560e08eb44813)
    (splitAt 132 (k 7 11 0xccd9390a815c96545caad231aba9b4b23b2eadb2a08f2f380812f33c494004413e55bc041255c9897035a20aba27892a427e52909accd32782212e99ed1231a55f5053f4e915176986d29c6a13aaceb)
    (k 7 10 0x7a811d907e11278f6a9be092b35ac585836692b5a71367304e13251370b41a8e5257c1751d25ea36c999246b576d13924aca9f2408ec3a1155f8e9729c69d6e375b850ef62ebbb17ed617adad6e097046dbd5ab311c4d455608f29b27585723)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p17 : Impossible (0x103000108000000000000000000000000, 0x2008629240200000000000000000000000) :=
  (splitAt 107 (k 5 8 0x21006c0a8da14cc9a70c2fcc4685173c57262342b8765a2f9d0e8a8736735e24a8bba13)
    (k 7 10 0xd249819d00dcc08be833359bf7bf0003341a2b15e34671975a83eb39f260901e98d66c0c80aedb350e54366f30ce9374e03a42f1413420d6197ae75dd2344c826ea84fc6bb60e9c0accb))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p18 : Impossible (0x102000108000000000000000000000000, 0x2009629240200000000000000000000000) :=
  (splitAt 126 (splitAt 112 (k 6 9 0xbb516cd7434ca469e6b6c033e1a2dc4e9795aad894b1735e522dfe8199d74ae44ae59f5b2c4b55b1a33)
    (k 7 11 0xeb37d2a13823a81e8cbe667c63ce920595238ce0cb6a735db298240db6d9f04c1aadee06588ebca91a8d4e665f0d55ba5c74619713653c3267891e4522d9bd09a5a8d46795c4dca4666786058b3))
    (splitAt 144 (splitAt 106 (k 6 8 0x25a591acad26d8caa2f9733e371864eba332af9d29a4e9c2df38d23301b9cad46f925cafbce36aedde7a5a8d1af8b)
    (k 7 10 0x75bbc1a9a03a2cde34025519f8f13a464d32e50072332e946459ac56ede8119f9f143e28cd99e38a8c07436380218af1c8ce992cdf99f1e66a333394cd280192a373a9abe00918b3))
    (splitAt 141 (splitAt 106 (k 6 9 0x1891253d776a3ba4d9934dd3b7e0562a519ae74bef269d26cf22c3a426237f2bc2cd56ceb019523)
    (k 7 12 0x66733222b6503eaf8d47c48ab44c65e1a03664ae47594bc349d26d248968ce6b656e70cde6cd4681237f1b2a1cd8ccd4b11b0a3332e79d4d7e36e664e996e121e84d60b66fcae46e3))
    (splitAt 129 (k 7 14 0xe5d1b3563c70a8c34ee4e8490669467e3dcc5f454199ba9b33a7ca0b449c91bf8e13633352d269d58ca3cf1da94f82546e2f4f562a542332506156e608e59d60f151b5996c9b646589a87ee6358960b98b3)
    (splitAt 122 (k 4 6 0x11b6037196af32946d543543726b)
    (k 7 13 0x24a833f326c664678b15199765eae0dd21ae2d4224c8c45161c8ebc7998ef0772b0ccdb874dd4ebc2cce15a703592b9d19ead1143ae9e3346be2ccb827198e124eaf9f846ecc0ca575115a9718d70a9e6ce6b))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p19 : Impossible (0x22000188000000000000000000000000, 0x2108629240200000000000000000000000) :=
  (splitAt 120 (k 3 4 0x367480c42)
    (splitAt 126 (k 3 5 0x3ad91aac50138e3)
    (k 7 13 0x1d361978f5bdd20332e549628cbd236014842c2699759a9c6afce0f16e375a2503859bf100658e21c69380771e2c842e0bc51e3971209a943e19e9cd8b0ccd616090698a1b0ca421623)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p20 : Impossible (0x200002000188000000000000000000000000, 0x2128629240200000000000000000000000) :=
  (splitAt 119 (k 4 7 0x15b0a8311a059931e647bd460adc9e29732a)
    (k 7 10 0x1d6e2a72d9c2b31b9a9badd6a16eb6e90ad9896b91e2aa7384780b300939f56eb77a1096bce154270c62a10cb42053b9d36ad268acf3ea653a15105d3a8ab4e18d1063429cd0109703))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p21 : Impossible (0x2000188000000200000000000000000, 0x202128629240200000000000000000000000) :=
  (splitAt 149 (k 6 11 0x1e9f13507e3c46384db43a5f875b35dde05da50b336005d645da4e8e9a64d2b0c975b3309a07cad59a32566eb415afc3a6eb423251e2676cd38d29e0f16b2429cd1d12b)
    (splitAt 119 (k 5 7 0x75a0798c406aa020b55e2f015b2af0e8940ae4a54608ad7783)
    (splitAt 131 (k 6 10 0x395093305e0844e23489f142ab21314d1980258447c44a44d1802a37e371449993bae52440a4d3312b)
    (k 6 9 0xae4eb8a041414c15a9f16eaeb63abc66ea6042e47863abfaa2d554eeb7a8470a14e4aaa34ca644bea118534cf50909da9af3))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p22 : Impossible (0x2000188000000002000000000000000, 0x202128629240200000200000000000000000) :=
  (splitAt 149 (k 6 11 0x1d69866eeb40b2201c4eb7940645ca0583c46382d26813e668072109e2a56e94a7480c1e2baf94090b451a9ae295cadc783)
    (k 6 10 0xa4d0a09f8324a133498f1645b71cf14551053e5b6f45d588ce6b51940a86f5f2311af305bca5053ccc9cc0f1a991608cdf1f11d2d37594e933a533a053c56a6e3))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p23 : Impossible (0x2000188000000000000000000000000, 0x202128629240200000202000000000000000) :=
  (splitAt 149 (splitAt 97 (k 5 9 0x224269d12beb7a25026f1251d049b66b874754a1263bbac95f596a6843a3f3)
    (splitAt 81 (k 6 10 0xea07e5d219a07c66be27182244a19783b9b35c58790eb8732d09b4de56a6ac9a40d4a775e2812b)
    (splitAt 89 (k 6 9 0x15b4e8a7f6f7ba1207022264a56d4ca6b64e9a1349bede120702224a6a6847e61374a4e71db27d3ac07a6831e713)
    (k 6 11 0x3361696a531ad16c2bf0e355e94d6b3e6295106c8f960b952a2530684a1f6deaeb23ce06a8dc0e36cfd68df92fcabca915a2e1db2544a132eba182e71e70ae786ebeaecb))))
    (splitAt 53 (splitAt 173 (k 6 11 0x935a8e724c90f337f71d9c8d6a67481864c7590aee544e96e412535322cf24484dd26c0a8aa045d457dad2bca88b5589623)
    (splitAt 165 (k 6 10 0x1d689b34789d0825a8d71ba54fcbe20bd4f178bbf19188cd2b5d461c664cb0ae064913b71d377a8f97c416844a0ccd60f73c71fcb05884225546c8b)
    (k 6 11 0x49a85fabea8f51a6319c2701d7c49f1d21455a522a808dd903aca15644ea2a35d645d8dc58094ce8e3)))
    (splitAt 45 (splitAt 165 (k 5 8 0xae1124586d4e1e50aeb84dca2676a4624cabb281de645e6020ca6bd1398f04b)
    (k 6 11 0x133871e39281543c464951f5c2a1143a5cba9a2330eb50b12ef2eb50b2a22c56a5138393602dd32ad167bfad126f412eca062b143cb3d38e3))
    (k 6 9 0x2573fd42b9c26c842e86b91e756537ebaacb25a10712e5348b64fd7cbd595647dea27d5c45a549e699fadd5cfe242556d9b2c4b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p24 : Impossible (0x20000000200010c000000000000000000000000, 0x21086292c0200000000000000000000000) :=
  (splitAt 120 (k 5 7 0x2154688a21d1070ac48599a1059c6d00c96e663)
    (splitAt 129 (k 5 7 0x7a9d2cf7ee93714eb12153578bc40118742e6c96a3a31c3)
    (splitAt 132 (k 7 12 0x1435a99428dcd93c5b2f8d97c01673626816d972f44e044e47aaf3858b2e268003c8920c37f4c542bb278f5e126c765aa501139004acf15bd09c20328aec6af2c32786d414e5a26a3)
    (k 7 9 0x55cefdc36d0648532ae884b27c4a9681c9be62a4e8b2732d48e9c3548b0c728b26f27daaa90b0c4d389acc02162b384c528b38ad8b39acddb277ab00b50835b205f8d93b922ea64e91d605c8e26c7766ef993913c78f7348ef100598eeb))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p25 : Impossible (0x2000000000000200010c000000000000000000000000, 0x2000021086292c0200000000000000000000000) :=
  (splitAt 129 (k 6 12 0xf533fa9e4c1de14c9769b4eb899e4e893589bf3c499d8bc51659fd54049e654f621d046e4cf5231897c9ae1d381055b27a85869eaba6f425460b7cca97f5d644f31b8cca9e80e9973)
    (splitAt 141 (k 7 12 0x20d0dae0f38cc15c12ed13f9e1d03e5d3918283864eade2b060a69667814b86494ae59a783b345a57b8c368973a679b2e07ca7990d4b2c881362b1ccd331828340054d68b23449139a0b3)
    (splitAt 135 (k 6 10 0x3d5fbf551096aa820e206da081f98aa0a265590f45503f3ea12d535369370a822bc2ace2a6bfcfe5079e29c548ce9c3)
    (splitAt 132 (k 7 13 0x29a2455898a71494a95a4069a6bb5adc9bdb6a50539e6c95e3a536d8d59ae7690326c2f16bea81ae119e248a0585e70e299a6d385c34095d28b1c4f72a8aecbc40611f356ea2bad7abaaacd4b4044e26c1d8923)
    (splitAt 126 (k 5 9 0x7ad5ee7ead9ee383ea9a78b66311b8137c663f5b3e5335c383b31882cdc6fe7c723)
    (k 6 10 0x92ecf10158e9839178d131556ecc23c9337bb2072b596bb362723301b6c8d254d041d926b607e94145e6f6274a876662cf5202d3c598d2b))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p26 : Impossible (0x8000000000200010c000000000000000000000000, 0x200002000021086292c0200000000000000000000000) :=
  (splitAt 141 (k 6 10 0x28d49b0345b2a0aa25bce1c8e525c33ca9de4d26598fd48913601d341ead9e41b8c9a1d74a24bccd6b5689c3d018d12e06a59ed4057b9206890b8e4e18b3)
    (splitAt 129 (k 6 8 0x94950924d6a3f37ce244963753025b57abaad4d12d58b770742e663717144bea6ae15c7c3)
    (splitAt 135 (k 6 11 0xca02bc491224fcf95690512f126b5029031287ab72708951354aa48998d53e6b85480b59aca25a095ab4e4619123a7c3)
    (splitAt 132 (k 6 11 0xd5f55e58121ad2ac49abb1abcb0e4db6d9e0521af2e619b4d69dac49952f5632a8d6984d026be03b365220158f861951b9b4a8e03b3c241ab7bb73ab1d13)
    (k 6 10 0x3d641ad56333757640e8861c6c4d81b29d10eccd36d9d41ad8180dd2634ae56d102974734cbca1ed72137f5b2d06f131000170c59ba81fc731aac8c2b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p27 : Impossible (0x1000000200010c000000000000000000000000, 0x200802000021086292c0200000000000000000000000) :=
  (splitAt 83 (k 6 11 0xcc977e079726ab56db66f017b946b57c3c1c2dd69b70184adb6bf21726a3786235ca0a5b02cd8b)
    (splitAt 73 (k 6 11 0x24a8f51666195c7b90a2f7aeeb32c735b91600ce6af7752a4500e69c78364f131236c0f00666b4ad06e0c551038571dd78ba912da9269d1881eacd38d8b)
    (splitAt 63 (k 6 10 0x2aab70ca8e183a6d22dd406612b65e3d763ccdeace2a94298b44d469583150ca9d5915c389aa7563932e62896c5ba98e389213)
    (splitAt 183 (splitAt 43 (k 5 11 0x154c1cd0da35a51405a2c8c89830db4381d12b89b135c05311d2a13)
    (k 6 11 0x14b4403c29229489c2a812bae96881411b2604df4a44ce895fab8e3a1389ae4aad4cd214e976fc512eeb4da744ad93003222d766b689b51ed0a783dc95e25c109bf3))
    (k 7 11 0xac884dae4cb87930a71144eb2d5a1294a936b932e3168b4effa30692ae6046e355b9a54775d24abd30c3560c26cd193359d12bdcb51ce20c2130c88a55388b5dead53d13056a6d5135a916c538c15cbc0d8bdca13c1dbf3)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p28 : Impossible (0x400000000200010c000000000000000000000000, 0x200802100021086292c0200000000000000000000000) :=
  (splitAt 83 (k 6 10 0x1794a0cf1cdb02945cd69aa6c6abc0c899b5da64f79c0a59504ba5420852c095858284d52f0e83)
    (splitAt 73 (k 7 12 0x3d4e6e538a4830aae31620de2bac92c45e12606e42e3aaf79a00d59e54e14f063b4eb15ab39ad4bcc59aae3426834168940f01a4c6959a60383498c72030653c53a13d4b0ca30887789382a6935c20d8b)
    (splitAt 63 (k 6 12 0x7ce151cf8396205b834a421855aa58741f0cf22cba2d75ccb38556186daf0902e52b7261b6938a9544f86750fd65cd5394d3ca8804b)
    (splitAt 53 (k 7 13 0x72942a55881457e1a562adea54a059b6dd9d2b9cb3c781d2a2d4aa1cb315548170cdb6b4c3695502cff24f94aae1ed6590ac09484c2d16b1e84305cd46e903c454cb355c773e0d06a9d3ca8a8804b)
    (splitAt 183 (k 6 11 0x24de209e89126ae88797285bacd2ab44c469352b7266b6c1dfca25b524da26aa744238eb22cf86aa744217344eac06aa2365c62ce182d176a702c726934b9a4da542625f33)
    (k 6 13 0x196a162b7058a6d93e28d2909c7b5b446a163acd1c6e4c168ba6d6acaba4b84a42173aca104b))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p29 : Impossible (0x200010c000000000000000000000000, 0x200842100021086292c0200000000000000000000000) :=
  (splitAt 73 (k 7 12 0x317cecce205a0116587443b334ad06e2d0a576ece8352be2f1880f072b55934d573af229a5528b30aeb274fbd26ade84f4ce69d72b428637270634f214c0684c3275c16b8c7263f533c3274dc153050f80e32982d9ae79426a5e2a91d1c4520d8b)
    (splitAt 83 (k 5 9 0x113140dafcda91224c59774fbad393e5522e6a922f34eb1491a13870a9483)
    (splitAt 63 (k 6 9 0xcf9d99c50984af19e03232260f945869318562b0b939daa460141f0d36982e70896c5c2638e5c84a8a425a13)
    (splitAt 53 (k 6 13 0x5282cce2c0dcd4a965db44970cf52452e1f355b55c3ae61b64f4a2cca8a5fcd06912d1aa93386e24d81e64494bbe613509c71231aa48b9f15255d0d720b78b4b8a0706196e25683)
    (splitAt 183 (k 6 11 0x34b551153ca85a0de2baf04295b9354c2a444dc6c8ce9c32e2a44bb8e3a1344d509e0b45da84888580e071b9354aa48992588d5233a21386934b9f33)
    (k 6 10 0xf4f2bab5453127f36abe382d176a2add5ab82104b349ad83dd3160381c6e4cd6b931211c173))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p30 : Impossible (0x10000002000108000040000000000000000000, 0x21086292c4200000000000000000000000) :=
  (splitAt 114 (k 7 12 0x39415cba2d8c056f8b0129cd1e9ced2a27101cd81c9ea4e6545270e50a8f4e8b5daac3261c0a45f301a07e0d581c65998852e560895f0e21b29c4005b8e14426640171981a8e182e7413b31d6a002f8b)
    (splitAt 134 (k 5 8 0x24d8421622d52e86c50b14b07c93ad531b2a9ee5924e8e9a134c928f22a6bdf1029623)
    (splitAt 122 (k 6 9 0x860e694005e8da24d117eb073aeeb44cf3079ad8b758a759bccb65719a55b9e529d2e1eec1251c51d3c19e518d5fb8eabcdd48f7135a13)
    (k 6 11 0x74c053d52a0411400cd176694be2c26aa66b6562fd78f2491684f0b31b55acfccc130c9d3423ad11d60735e0ccb84c996c8328cd4bc242f1a8dc20251a2c7074c1b73))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p31 : Impossible (0x10000002000108000000000000000000000000, 0x21086292c4200040000000000000000000) :=
  (splitAt 73 (splitAt 114 (k 6 11 0x4ad50699ac32e352bacf8cc619515dd5155b4ab183749e78b49ba4db619c0a4cf2a3c734033ca91a6aa41bde152f5db9a02df2935e9c2b5d5f4934e36f4a2e33c14bc5a1f1333)
    (splitAt 120 (k 5 11 0x7a5d3e3d606496ef17e0ccb84ad028a10981960619f18041c2c6d01b73c233)
    (splitAt 132 (k 7 11 0xcd1283a2b8c580c6536f990c6cd78d07b36ab009a5c9b68a3a723667ad57cc6fac140b19d149fa4a91595fa62ff00325060cd8ae6b32e92bb599d25b9c0848080a5d4197a9f134a5a33)
    (k 6 10 0xcb072293815a552834633345b34e70183040c5679b269b48bef3a7215e0e39ac92636b427cb07319993816993a00d8b))))
    (splitAt 83 (splitAt 114 (k 7 12 0x62a4521380d01a64484e14dd2cce6bd33508f16803ac98dd34c54cd6cce69ba68bf2ab4d3bb2b9dab899883c069de4d3314b02f19a6552ef8cae36551c8f1e3ef827506952ecc2a782429413)
    (splitAt 120 (k 4 5 0xb4a01a51be375a2c0ca0e6b)
    (splitAt 132 (k 5 10 0x1f0a3d679bacd6eb238609a8d91342cc52819519a978a1d4807651ad9646e3)
    (k 6 9 0x64cd49c0876a93333c80d06a1ce6a734265f0e3859ba962345b147993cd68cda426a345b81f080996f8a229c48d8b))))
    (splitAt 114 (k 7 11 0x116c8400c03498c32837a78abce4b560a604ba1c36189800957c18e0516337840c021068918d4b0cd88203e0840b91e1c6cb204bc29ce8baf306f86c8934e38f9786f368bc812f550a06a3)
    (splitAt 132 (k 6 9 0x12adc95738b22806cc3c9d276956e76b326a2b91aa4e88cf568f6552e328c51c64bb208accb)
    (k 6 11 0x1caa4ac6553e966f426a94af2cc22e065c9a6de1b168cd940ecb23664572b34076602cc04cb8ad528ce0b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p32 : Impossible (0x200000002000108000040000000000000000000, 0x100021086292c4200000000000000000000000) :=
  (splitAt 114 (splitAt 147 (k 5 7 0x2aba6888374aed11d1169c4db1e6488e5e0965e97a70c8b)
    (k 6 10 0x79a1b05a1292a40b554045c5e2c9e2dd6a002ebb6036c51394c7cacce182e149045ba56845600b567135728138a4ce32ac111ea584d024e716e1a9aa59baa539c5bad4005cd3))
    (splitAt 134 (k 6 8 0x5b8ab59332b560f23da8153ba8de1f566b686a011c1352f9686a0860b9a6e95245c1d96eb5098b3)
    (splitAt 122 (k 7 12 0xcb4b3475dcfd6f9d108f01bebdc82db8cb85e3426f9f39e588a169aa5093315cd6dc11aa6f8628984c5a66fbb34658cd73a1ccab36cb85fa88a24d5f3c1ee6fbd1724ea2b5085498252c0b)
    (k 6 11 0x136c4ddee87738b0f385a92178cf275ea833ae2ca4e17e92a61cc0b10b6e78be193c7f852fd7844d3a7e93bfeacb7538fbabd3528a82783d4a17c2ccb))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p33 : Impossible (0x200000002000108000000000000000000000000, 0x100021086292c4200040000000000000000000) :=
  (splitAt 83 (splitAt 114 (splitAt 131 (k 5 9 0xe9ca3c82a8c28835da0583c5a140231bac8dd2fde89684452e4accd4b948f3)
    (k 6 11 0xe51e29388554b333c88c0a59b8d300b23f57aeab549d2a96cce5598000847160ae341b8d840b2b8f5211bcda25231aa8030bb446a365f02771ad3c641875bc780d98e902f6b))
    (splitAt 119 (k 5 7 0x959a0383e2421365f03583c5fbf29737208f158b)
    (splitAt 112 (k 5 7 0x19608166f9a709c06583197020f544f3782df1a33)
    (splitAt 107 (k 4 7 0x10962c2e5b2c181564c684)
    (k 7 10 0x5c275a03c538ccd1428ea548a5960a74547541c13c1c2b30c70b7dd498a222b7cc16051c8d06f046e64345494f0c611634598ff382094bdf229448d46811770a0a787734c3169cd0b)))))
    (splitAt 114 (k 6 12 0x226926bb2b269a9aed8ab37a751bc5598794b9107091e7a9f0634e5162b48f15a242aa2743dc91297f9c380e5aecacf1b8e26ad7c68ba0f1a2f638697798d116a3)
    (splitAt 144 (k 6 11 0x22a9514df8733ed2a5e302f4aa7b935f802918ede233fd4cf40a5b33753a4305ec231c603)
    (splitAt 132 (k 7 13 0x4daa5d15287452164d60b5cfe3c506e96e32a2d176a526ca95d19a178372bea4e32937180d469e458dcc66b9c0635c28c6672bea2c1a6efbcdd60b85109e35dacce5295d0944a40b15cd665c4ddcb12871c4d16684a5dd729b335317cd723)
    (k 6 10 0x62a92a6cfe084f14598a2c9a78a2c4a6aaacd8b46f8d47599f2f9d982355009b538ccd8b8ad769124d7ee5c827d6e54a75aed53c46a93a6aa22a8b362e6b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p34 : Impossible (0x80000000002000108010000000000000000000000, 0x2100021086292c4200000000000000000000000) :=
  (splitAt 114 (splitAt 125 (k 4 5 0x85666a8533159c3226b)
    (splitAt 119 (k 5 8 0x4ad6bd401e01324c6af038db07b71408d328078a563)
    (k 7 12 0x54f1f5227726231757caf4a18b814b12cf6f072092f3d49872b0c4a2e122b7b9a10ad5a6c4c475a6b646600b0163402f39363c1b563b617abe9ab51925e9aabcc380d11a96636c18d10b4c2b05a2c154703)))
    (splitAt 126 (k 7 10 0x1a95a427884370b9c4d83e010dc966495185c4d0a6501060f3b1a26ca5955eab5cc7b980b441ad535f257902cbc1c2ad7919960b63875e740a8962f82f305acde0980deee03446bb579d881c2a12ceb46ad4b)
    (splitAt 130 (k 6 10 0x9b54211d4460ac515a0d402c9af5351f89ad543954af8a84ebb717996be522cd94cb519ed8ae7452f948ac16a01a4638f070aa0ebba8b3ccef7520d38e0b)
    (splitAt 122 (k 7 12 0x83752c5a1016f25ca9608c4d09a8d6670a9ea946754d24cc56239af53b9724208a2d46a9301adc059ae2ba4b550e26cd0851a8d50e3c1a8dc0a362879834b55a3ca4d83499a5295db55b158078ccd06e09ae0b)
    (splitAt 134 (splitAt 90 (k 3 4 0x42c030a3780b3)
    (k 6 12 0x7270f941e21525082cc16d55d04412ab67166a57c29a6a5c28d7f98a11f942705135c8b34dbea5e0d06a9aaf07ab3122751a2ce0184115a8d9a7afc4a36694b3db652caafa4115e0ccb))
    (k 6 11 0x134e987c235ad4845074402cdca1046129735c28d60aa7cd37306cd41649e3e02f1694439bc7c06a5a516dd693166cb3a37305e397028e46a05a2735e0ccb))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p35 : Impossible (0x2000108010000000000000000000000, 0x802100021086292c4200000000000000000000000) :=
  (splitAt 114 (k 7 11 0x75a3c0bf1688c4d955b85fabbc82d942f5a7031ca65b9e8d82c47f9fc8578a81e98cd36c3dd050d954b667495a280af7ddb2ca149cb7552b2cc4e9263589a8de78331a228ea445dd44773f182d1dc0563835003)
    (splitAt 126 (k 6 10 0x6655604a70755830306538cd969ae0c19a4c018f351a9cd55692334f1eebc7b12d325b5427cb207099199749e0e35c988ebb4cd7a9b1a314b)
    (splitAt 132 (k 6 8 0x65148cd41f8d522c559acd6f8d19c674fd9aa5e1068c66633541654216ea2ce1aefa510983546e391ea7c547e92d54324f17b9aec844a38d3399b2e694603)
    (k 6 10 0x8340906c8c2426aacc1182a9e2d9804abc423aeed9ed32134674966eace166e00c806a334aa98523cca9735aa59bb8dee5a7e930f2467902e0b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p36 : Impossible (0x2000108000000000000000000000000, 0x2100021086292c4210000000000000000000000) :=
  (splitAt 112 (k 6 11 0x836e9d5a8bcb0499ac66aed12ec613132cb33d502c2b8466a33c1fa42b392018821b1e119a13)
    (splitAt 119 (k 6 11 0x6e158c5b175c5f8e5f105ee6c410164980abe1aba551e0dd697355a9db1c8ab23862315a17e001b97c8c0a140906c592da54e70a0741a13)
    (splitAt 114 (k 6 9 0x42a5717875a03323da2991d91132b5c8f0c13385f0028a1405f305461370ee7e20751b1386930e34f0893411f1683)
    (splitAt 116 (k 5 11 0x1a481c09082ce12a188cf1ad231967c659c182d1bcc939c6633845277c5123)
    (splitAt 106 (k 6 9 0x3e589d305b377cf1e037ce160348be6669d900d123196466e14d34e719918578f1064c6212b)
    (k 6 13 0x15914b2a93018a40f220e5448f2bf9ac45c52e0c1ad2267037868d694d36fc2963936503a51733e765cacc424120cf6e1d294bd24ce135cb3e61057c3))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p37 : Impossible (0x20100188000000000000000000000000, 0xa228240200000000000000000000000) :=
  (splitAt 97 (splitAt 86 (k 6 9 0x1920c455e745df0e31db03f4af761a7c81f24680cd8ba5be7c4088705aa99e0310221e0dc6b8d0a78cd7c97383e019c0d1f0d2630c2b)
    (k 6 12 0x3123e2c5a2e1d49a38c5e40a9c71262d95498332c96478b1f053b48717a2c22819bd78837c41bb0c48522952715e24ccd44bf85ac2b))
    (splitAt 89 (k 6 11 0x45226099b03abe92379b34b01660654d168111348c7693652d052ade96719958fa1031a6c346f360e7fbe96c3f48d02b4f056a124022723)
    (splitAt 65 (splitAt 87 (k 6 9 0x1c34f8b4542263200627c23bd608560cc10a9a7c341bf6dfe15345a44cf6911f31ac368d0e3711b02b4b)
    (splitAt 88 (k 4 6 0x18a215a52330b36286d929a583)
    (k 7 11 0x5ad25d278063d698649aec21d51e834fd3273201cb00869454f141b9336bd92148b8a6e34402d5e0a34fc66b5c0d7aadaf648184df38002c1c298c6b451c1026b5c8de4c9e7c48502ed20089b8d2aee41af0a4089a524743)))
    (splitAt 69 (k 5 7 0x215b6c8f94018db6e1e142a46616b61bb5fa8c36c74314a2d326298a6c3)
    (splitAt 77 (splitAt 137 (k 6 9 0x29580e480df14c28b059224d1be298517b4c66bd0f9e352b90e1e389f326456c18b350bcd48743)
    (k 6 9 0x11683032f14b0598aa0c0e372b15418464cbed3b5b42c6b9ce0d45308a60ce926306af0f562b69b6286e3))
    (k 6 10 0x11528c79920fdb4c629d24a48ed6bd12865ec5260654de699780c3c58e62403705ce1f149c28d68a0dc68a9c53))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p38 : Impossible (0x21000188000000000000000000000000, 0xa328240200000000000000000000000) :=
  (splitAt 144 (k 4 7 0x620bbc567966bbca27add6bde15f648b)
    (k 7 11 0x8d0a91e1f21589979933c2a83f3d26537cf34a1048f5ccd11e2484f126317a7332f57c0575582b12c21146bdf8f972159ed14d1af478ae5e19962b646aa11a9e30aca6d872fca638645833))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p39 : Impossible (0x20800188000000000000000000000000, 0xb328240200000000000000000000000) :=
  (splitAt 97 (k 6 9 0x3656a03e4141e00b82c96d418a32c0aab552efc3427081fb5833da24b2426cfa4b5f58d0f68909834526970c2b)
    (splitAt 77 (k 5 9 0x3123e00c8170a07dac321921c383a1864cb15fab38ac0c2b84d9c7243c6377640d8b)
    (k 6 10 0x5edda17217eb467256b44a88e50a903301352854c1d0df2658ac5b661860294590d2562d11ee15d8c490c537274914b6d82c020ca6c530749318edda0250bd0c12ec62e07c3)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p40 : Impossible (0x20400188000000000000000000000000, 0xbb28240200000000000000000000000) :=
  (splitAt 144 (splitAt 97 (k 5 7 0xa7e9d2a358ba21ad151a2f6b958bc44aa0a2c0b0a)
    (k 6 12 0x232291aca8f91a2669516e576bf2c35a6f9a4d3429d202ce84b74a54980cd86f91a2a6693a08aafc62ae5df234c4906096069a1ed1a58b31ae68e8b74906d723))
    (splitAt 130 (k 6 12 0x195c94368088e84349a466b931e66931ce40ac6923934cb6a372b1cbe7c49cd8b75ae9b0b4c2b)
    (splitAt 158 (k 6 9 0x34da3ab702c66a8b13c2c15539a13354252d9a45e9cdf9c99a277066c5827568b6b495450669cc2b)
    (splitAt 74 (k 7 10 0x22aacd61c65459a27362f94489c42653509f99ad3f178624e615acd424ad01561893b48506db5a34cb8c5a736a78a2a644464ec22211350afc6604994d426c99a554267374f602b4e767b)
    (k 6 12 0x19406f930a0e083239166c53424ab0a024d1469827345360ed2387108359a44210cb348565350943459a0e21146e9c76a13c7c415d66eab)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p41 : Impossible (0x20000188000000000000000000000000, 0xbf28240200000000000000000000000) :=
  (splitAt 115 (splitAt 141 (k 5 10 0x2579076153636d4620bcd1d1c1ec0d3357268b339237f801a73)
    (splitAt 106 (k 4 6 0x630114a6ad6d340703070a6981a13)
    (k 6 10 0x66869b247c92678c39990145c46c4278c84e10f028d75a437db0306834384a43874ba3035ac1ab3a21af958e0c81268f2c17e901f0e1b0e4f6b)))
    (splitAt 108 (k 6 12 0xb20c41849525ac31e12d1ae83a2cabab41e20be62b75600d61912f843303e36aadf20ba1b030114c5e8d351e5f334c28d63c02c0056446a804b68958b85723)
    (splitAt 144 (k 6 13 0x28d218c92b34629031e6923790b559d0d9509e765a024781f6a7322d96c66a3f40077c62e172f85ca018563915b80b9967b98ed3258807cc729cd1f1865390cc0b)
    (splitAt 130 (k 5 9 0x9ce3022b42064789c3275a458110ed23362908c58160e16547914b4c2b)
    (splitAt 137 (k 6 9 0x624761a658102b8db1b4dc6c32c5930acd699080201b3415a128b91ad43521e025a3912e14286988e878ac0a94ac139ae6b86b5e9896ab3434d8b)
    (k 7 11 0x158a4521e04222856c4aa845562f942b55c1aaa11d6e32581317ca07856d4ea98aab7a202551da9c6a6435cab78a2522816d002d27837da8b51915a4b185684aaf3207c9211d681317ab47463061b15a7086aac79015833))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p42 : Impossible (0x202000010a000000000000000000000000, 0xa2282c0200000000000000000000000) :=
  (splitAt 119 (k 7 12 0x95b07a56091ad443bcc941e958195a887b903c1fb921d33daed516f9784ca43b08923a2f5ed6d92be8745dabe6ebbcbd10d59a2d5e5497e33423866b86404d64421996f9b582f046d826a10c0b)
    (splitAt 120 (k 6 11 0x169be29f95878d6969e2d169118481da2730ec7e7a4d14cf05a1d560b470a2282ef23594edc54c6c0f903b4cb7352210f5c21ccab)
    (splitAt 110 (splitAt 131 (k 3 4 0x650a214354fe20b)
    (k 7 10 0x4b61608076be20fc109c143de68984f0d946b45a273143a2e950156961c1a4fc73010ccb65d5fa13e8a60e86bb044166b44188221817aad42b728862af5c86913ebe49f351b2c13130dbf54233a7957a3149508c2b))
    (splitAt 114 (k 7 14 0x116dd79e7d0d1490a1cd25af0bccd589eaa0d19a852886b35e0243485bf5fa43bbd7a659957b5c255c0cb7504d8e9586d619512b629a31025856d961b54aace70907e7c92a5af93b790127a743)
    (k 7 12 0x251383b785224587364816d28fcf9c28b4d3fe569636946035d9856ca678a6693781615c96a156d623c543678152d68944e50336a6eab4da0190e12035401215a2036b35ba00b82deb)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p43 : Impossible (0x2020000108000200000000000000000000, 0xa2282c2200000000000000000000000) :=
  (splitAt 119 (k 6 8 0x16ead204434ad5de10567595678b4802a6216982a445419d7fc9b7a1caad7836c803af791ae1de56ba103)
    (splitAt 115 (k 7 12 0xc598abe58083e541274ec32ed2a78af2c972a460307034fbc24c96308c4d5121a2f361fd1cd81215bc160d1f4d9e689181d9dd6eb62bb92d57d6d93e6c34eb31aadc0986635431cea0643)
    (splitAt 114 (k 7 13 0x2ad2a71def55ab5e51ad2b0ae3b33e3a68f11fe746838cd0fc905ac798a478c97e78b728ca598add2ed4d9a282d6fd30c78b5f8d123c296f91da62bab128d690f068adf9464edc974703)
    (splitAt 110 (k 6 8 0xd9fbcb2bdc86a9c8b3e7198799d54670e83868c54d2287cdd9ded224be3305da68650160e3215e8d86d551f6a5be92abd623)
    (splitAt 108 (k 5 9 0x7286d5aeb6a1f872d93e564cb30b69028cf99ac2a31adeb)
    (splitAt 118 (splitAt 122 (k 4 6 0x1f902a5b2e54753e79443)
    (splitAt 147 (k 5 9 0x2e42b8e60b49d80ed7a30da549ae12b456e1b728682b0da45b0df280fbc13)
    (k 6 10 0x1f9bae871e02608bb5863c2a66a3c1af2976e6dfcd1526c18aa3cc46397c88f47b923917e364b10d6856e341766438cbb714c134705ad3)))
    (k 5 13 0x39703520dc966e4b28a9f4b93ad7280472dd7235a7e5119b3)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p44 : Impossible (0x2020000108020000000000000000000000, 0xa2282c2200200000000000000000000) :=
  (splitAt 88 (k 6 10 0x2572954478b0585070b21cc10aacdaa4b2868e9f250f0fd1970910994315a15f29822eeb)
    (splitAt 95 (k 5 9 0x135004d7a66c1c9179d686243d61c8533d1c0059d3)
    (splitAt 130 (k 5 8 0x4d1ed5e904e16ef09b77bd3361970af4bbcd81c7a0aed48b)
    (splitAt 137 (k 5 11 0x27297c876f8c925fa3314b749dbe8317599f09322edd1b03a794b35ebf9e743143)
    (k 7 12 0x119bbe14e9a4da0d4ef2f792d8274314dbe0c5bac4196056a15de6185e9f970a74c72f5e93c4808ba33ed42bbc89e86d4eab09a67d0f5e8f95e41c25aa404d0e080474dc688f38ac10c6b47ae0b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p45 : Impossible (0x2020000128000000000000000000000000, 0xa2282c2220200000000000000000000) :=
  (splitAt 57 (k 6 11 0x488055a60be351095a0183910a2208168b31a4d4ad39881c20aade00cc52837ad69868a75cc96beb)
    (splitAt 49 (k 5 7 0x1ab4428fbdd654ebad6b3bdc7cc3255d06b7bddc3)
    (k 6 9 0x3daf3686c0d5ebf0cd7882bf5ecf16bbf0ec6ebc73ceb7a07555e2a83e6c9ba283efeaec7155993da62ac1d4c903769acf86ebadcc97474dafc43e703)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p46 : Impossible (0x2020000108002000000000000000000000, 0xa2282e2220200000000000000000000) :=
  (splitAt 137 (k 6 9 0x18bb799011ad0ad2681053cdf1ae4f6b35ba0cba66797619e14f35c87cdaeb68af5e99f06ba2d26e884903afb581024cb35a15d9304987143)
    (splitAt 145 (k 5 8 0x1690a02c9ed9335ba0c533c5765166b77f925116097143)
    (splitAt 57 (splitAt 131 (k 3 4 0x1d356807660b)
    (splitAt 161 (k 5 9 0x39051a020a1cd9ec19a4d16793e5c7a4f96e8e8b5f64682b6a0b)
    (k 6 10 0xd68835b64c123911bb0b98260b0e79f1826462ca67f931a7b4a8dd8f90aa675b468393202ba66b4c11ec585ccd5ef0e0b0e9e564f59a4d91e407c2406d60a65993)))
    (k 7 10 0x26dadb54636c8aecf3e73ce0e41e459fe4c7acf96aff523a518c58e4fb24c0532c14eb6b1ac511433516117d926029f06b076b0532c16869b48bda664e66eb7bdd4cbda64f14cb9169b6138d9d1c1deb545f53))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p47 : Impossible (0x2020000108000000000000000000000000, 0xa2282e2222200000000000000000000) :=
  (splitAt 77 (splitAt 91 (k 5 8 0x1ca2705aa3184d73b0001340b6999369a67d08b8c058d13afe48e71c703)
    (k 7 10 0x11cbce90e56140e326af59d28b0da8f9f95cae1c81d384907ac0bf4bde7dfd70876992c1de01eb41ed7d901b61eb0adb20316af81a3706aa04561914c03186746e1b3f58d73352f43d65c1133accb))
    (splitAt 91 (k 5 8 0x79fa3c9d186ea62ab16aa8bda6793a31d442568c7556304986075eb3824690dc703)
    (splitAt 137 (k 6 9 0x126c3b5811ad30658524d84ebed6046b46f461d1961564d5526a1f6b0ac5763832e99de4ce37ed5e46f461d1966b95ad1f28b)
    (splitAt 145 (k 5 8 0x21240292872b4db2c0e8eba560c76ed7a99644631ce2b0a661b581d116a3)
    (splitAt 161 (k 5 9 0xad2656d06e838533d183caace98364e8f9f2980e62dd6e16b)
    (splitAt 153 (k 6 11 0x12691d69842943a4d5678b64e6e5cea21e99ed72b0a6242d67465c25efe49d315be58164a4a747cc8b)
    (k 6 10 0x9b226d3a2e60a2cfac134ccc69161b6d69f1817314d4d0e0b06b0da8cec9da4f89356bfaed4c81262ef5ac8bacdd24d84bd605c0dfa439f36b250ac94cb253222fc9c53)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p48 : Impossible (0x80002000010a000000000000000000000000, 0x200a2282c0200000000000000000000000) :=
  (splitAt 119 (splitAt 81 (k 5 8 0xb904abc93f3b4967e12a7258dd72ce146fc6eb5aed6fd02dc184ce9899055802aaf4b)
    (splitAt 91 (k 5 9 0x7c901a608229731525c2dd108a40b5a235e2901923e5cb3)
    (k 6 10 0xab69bbd279880b085e285cfc6ae679ded8a6ab49be9150b9b0de6cb05752ed306c21755ad4cb98d395d5f2962adbfded321ef1228db44769426d42e755bcd1bd02adaa61910d50696395afeb)))
    (splitAt 116 (k 6 12 0x52fa4fbe73c65238e0ccbba9661b64055d0735cd014b0c73b5e39dcf8548adeb852cd9cca19aea140ceeb5afd2b4f445efd9ab5833b55a5e7006b)
    (splitAt 115 (k 6 8 0x74e4d6a11f050f9234e95055a38286acc0986fd724a88f6895a5668b9dd1caca9752cd8b)
    (splitAt 114 (k 6 9 0x2156f45eb9215c5478a9e99f16d6e91a256a50dd2c5fc3d156accb2806a8164ab32e7360523c15a1cc06ad603fcadec4c97c615ba6497c8e58d517c31a24bbfc94a156333e00d8b)
    (splitAt 118 (splitAt 126 (k 5 6 0x4adb72cd26c964b32e90003ccd73bea8d6334f9833)
    (k 7 12 0xcb4031ecb446cb7790582437cc947007e48847044196c10020b462f0983bc44cb91a20c492b3250045b2d9221398e00d8b519ad21243540c9122c1210509566c5df3a4ab70e4d524c8874982f8b))
    (k 6 11 0x50da007f005f9a4a8e12650ef81525c2705248747dce1c879f08c28ef92cd1bee89aac3cc28e33f93e017602bd2c1c253df008d23c03c00568b7c0a91873))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p49 : Impossible (0x2000010a000000008000000000000000, 0x80200a2282c0200000000000000000000000) :=
  (splitAt 118 (splitAt 141 (k 6 10 0x1b95a617dc8ed6ac274c31ded33e11460c73082c65b054c0e18f19e0db5c7cc60a50a0806135e74b1ca5c277b7c94b84f2f6eccd6c5e3487d2ad62a51f21b9cc19c93)
    (k 7 12 0xf2e9661cd02dd99884ad58d920510b23a660806f9326672a8780238eda105816bccf2d7b2a1e64cc829502d79a131ca11ac1784221e15b4cd50f32daa6699339d24814a2d468de816932c3fad06d4d6af7bbd9c421a1286a3))
    (splitAt 108 (k 6 10 0xece113749b8403eb47c9992056837522001e16d64b14624e29ca2900685c347df3cf02c968680c082b)
    (splitAt 128 (k 6 9 0x2aa101518e40908c4cc0e546996958e58b9863cd5d6aae3468816a001b5c24040a1a2059d3)
    (splitAt 88 (k 6 9 0x71a606b96698b0abbf928a375d0d102c52471ace9c2a9216461439c035b2a8f3fa528c4cc5d685837414e3)
    (splitAt 138 (k 7 13 0x765c2af9ee0e82be00bcf3a38d27559af9ee2337583339b40f3e3c2e5318a9d3818af2f96d6140505d254681796aa61c72bf542c6af1d8c5811d3018a937b4c5663792542609349b0391a04e31ae969306f25bfc61aac560cd0b)
    (k 3 5 0xabe79948ba))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p50 : Impossible (0x8000000002000010a000000000000000000000000, 0x80200a2282c0200000008000000000000000) :=
  (splitAt 88 (k 6 13 0x449718af214c574f088873974bc015abe18975a4d7a420e38dbac2bd98e6e9f9fd7cb756a159ed2aae779fadd98e78bc28627bee8472a6355d3c8f8157c580ad26dd6e3)
    (splitAt 108 (k 5 9 0x14a4c3e7d0374503eaba4810540cd2ab15a175b6d6b8ecc527ce1facab)
    (splitAt 128 (k 5 9 0x1d97a0a62750af3deb171a13c66bb5050a20e302d541bb50aa01d3)
    (splitAt 118 (k 7 12 0x1737437a08a51bc395e386d6a754c54280a2f1e0d695560a84200a15a205a4d9e71cf9f4c58333c9f1a9a84766011e5099ad3e316ea85d96b11a6d958a6988cab31a37ba62b0a4502426a34086f8a62d0b)
    (k 6 9 0x1169629f903bcd577955caf2cab448d7a114e019e317dd4806217c995b5583394e903bcf24e99570a05e7f24af061d3ba911cf4b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p51 : Impossible (0x2000010a000000000020000000000000, 0x8000080200a2282c0200000008000000000000000) :=
  (splitAt 128 (k 6 9 0x553a1865558e623802be7dd1d189a4d8ee036f05bb4acdc6a1732c2947f9320a538e589db3)
    (splitAt 118 (splitAt 173 (k 5 10 0xdb47deecce24c8531e68e9e31c80d06e13ef60ec7014d97c724f98ac351916d953a13)
    (splitAt 193 (k 6 11 0x2c69d751b8471b5e607686d30d5916abe79156d2bfe91343aa0a66bc42aa2ec695ec0f2c7aacf8d4c468371984fbf171fe6884660f98886630e958090b2c3eb3e116a3)
    (k 6 9 0x49aaae342188485784d16d42305a25513986ac8b39a20c00d6a22dd99a9d0158380a60a57fd515dedd86146f2429916a3)))
    (splitAt 108 (k 5 8 0x7481f0b6f05a008b0da07ba42c10ac56a0f3c0b)
    (k 6 9 0x14a0ba8db74850b8ccb45b4722da32a1a05f977955719d11c551f9eaae3553a7751cf4b1cb9ce9199034470ac085f26a85547420abad6b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p52 : Impossible (0x2000010a000000000000000000000000, 0x8000080200a2282c0200000008020000000000000) :=
  (splitAt 173 (splitAt 43 (k 6 12 0x149d25a44f0aa9ee242451a26f2b5a4d92d958f423d671bb53ee63a992c91abd6159a9f14f6ab4c7a83186d7bd688ba1d2f8d53a12aba0e3)
    (splitAt 33 (splitAt 119 (k 5 8 0x3b374801889aa137acc69afdea392ef287f242b5aed3578e6ce559adfaf4b)
    (k 6 11 0x1b2242c9cd1c86c93133a115d3b54cb11d387392c49ab5cf3252266348a16261cfebe4d6daa9e6a7b542a3af321a45b250989b0ff6bac00a6746dbf4c189bb3856b80930a063))
    (splitAt 88 (k 5 9 0x649d2935ccb28474bafad268e6eb61dae11d188eccd6818fc6d5ee3)
    (k 7 12 0x1c94a20a542e94f8033570ec2aea83681f927c42d46d579cd46b13658210e99ce4b158a82927a4245706b5c3d6793a496558ad572cdd6f9c5492a1e2934149222a7bd0456141cc66fd572b69f12903b4fd556d9ae72dae6d3eb2af4b))))
    (splitAt 43 (splitAt 193 (k 6 11 0x29aaec9d0ab426cb8fb37474718aa7f3eeb14e9a8d71c73d2c158862eb152b753a6eae392f16efc53a68579d20a71ad6d953b1e162e7cc430d31873)
    (k 6 11 0x3148a1223b51a324222adbd49e156a3550eeb524334f821eb0af149f0379c8720685635ef1395634c369d0c1108a194da0191a6e3))
    (splitAt 78 (k 4 5 0x6a5dfd6dd0699ed4a6937eb)
    (k 7 12 0x1585c657a10ab80660a3982d72a442d72945200d16a99a8de2c2a5d0806633468a364033619cd327910559ad00672cdeb148071b010bf241bb0c3274f39da6e8afbcd53a9ae70672ce4b75449b6aa50d33159ad10f78568985bf5b8d6b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p53 : Impossible (0x800020080108000000000000000000000000, 0x200a2282c2200000000000000000000000) :=
  (splitAt 141 (k 6 10 0xad1aebb78183264a3540982340131061b5c894826b91a753e7c35cf737be12d3f6c908634e062b501f7846bca5396469a28c93e00f0b5dc0cab)
    (splitAt 81 (k 6 12 0x4e6862b4e2eef15151a2d36cce469f8d1695c742067368f2321fe7282b8d07902421014168a67c841752dc392b74b5b0d21a5e0ed6d796e967ce1c1a4f5e321a35c2e5724a3)
    (splitAt 101 (k 5 10 0x7532f6055440dd3bde68cf05a0443d5f180c1fe6d64b82da69644bb102eb)
    (splitAt 89 (k 5 6 0x33e9dae156f2556743078896010cb38332d86d023e2b565417800b)
    (splitAt 85 (k 4 6 0x1337c9ab5440cc89932e5cc52872a1978143)
    (k 6 11 0x12bb419b1b7a1c6ac9be50faa3597387eb04989433a8f675116a501995d01520762868d1d33e5e29a64c80a165690e87034cd0b18d3))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p54 : Impossible (0x200000020080108000000000000000000000000, 0x80200a2282c2200000000000000000000000) :=
  (splitAt 141 (k 7 13 0x35b77f0dbf45585ce9c6b3fce52d1f0996380aad02d2e6d50f27670c36ad00c498ab82ad866ab34aa9875b881d8da3c8d3e6c0f340e9c9a2d377606649e12eba2e103324dd93cceb8663)
    (splitAt 136 (k 7 14 0x14ad9127259334b90b9c128367ce3c7c90918eda183807cc11ef21d30b84eabfaec6bd36cf9c7922338344d3249033afb234f4bee59e3c57c56ae4e16a55d0cf6d0366c315b2076e0dd9bcd7209046d334536173a14463)
    (splitAt 161 (k 5 7 0x7aa1744a274bc5478351b820b15618a75c32a8240e86c2f5e13b38b)
    (splitAt 156 (k 6 10 0x72c1c46a17f19658064c5f3449375a71c320d9ae505d14d61c2c72ae8643a1b03d56a39a64aa8ee256f990fd6c699d269fe3c1da51ee62b568a1eb85817cc46f8f8b)
    (splitAt 166 (k 7 12 0x1790e6908d4260c5a3c4260a1ce609a14162b87b1a24cf3a402ac353d0d7089a1e0c54c720862ae113477125fa74b05a648540d9f8ee6af212a2a338a66792ad1c6e61c50de6d082703)
    (splitAt 171 (k 7 11 0x46e93d18b5a1daa93c78a05821ba455a0c32f5ed5878bd1d7098398f860b0906196078046f0656143ca23e0f1a16e9009923dd78c1a4f91cc7799281c8d5bef35e30665bac963a5ddfc792e0f139b7dec60e45510e0413)
    (k 6 12 0x143648a75a11e0a4188cc0f04648fa5e3c60182386706cac28e63cf820217ca4747e903c639858382761b)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p55 : Impossible (0x20080108000000008000000000000000, 0x20080200a2282c2200000000000000000000000) :=
  (splitAt 129 (k 6 10 0xb926f09cd21996843540334780d6bd89000b87c8324332c339485c8d25f98dc249387635c17362c69b0de1401a3f061893)
    (splitAt 137 (k 6 9 0x449b9f266893bdb15f5964e198d0a49143930dac1d7d649b930daa75e493864b4f834d8b59bc287235423f4cea46d318f8231c13)
    (splitAt 65 (k 6 10 0x2aedf07af7156ad76a8d88eabc7bfa6a88e78aa75e693b658d3124d8b84af75520d5f2589b0d058709006362fc99a9abf3850666a1cc085b6d60b58ab0dbe9687969482e8b)
    (k 5 8 0x2f21c3649527d7829cc55517d4c76f2701970f2663609c53))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p56 : Impossible (0x20080108000000000020000000000000, 0x20080200a2282c2200000008000000000000000) :=
  (splitAt 129 (k 5 8 0x6b49739d30e1f25d648eb70eac32ac569539fe856bde1c36491d719618d3)
    (splitAt 81 (k 6 10 0x6582210ad5023caab10073e5bc24b51d2c85a1e20a079456a86c31a3172358941f7a5150a6c32cad071c703)
    (k 7 11 0x3158f71ac43358fe1def5a8c5d4e8bdcb12960945c53a5a0a7621e46698cf6b0d8b91ad7b1054cf4a7c61b17e4c4986dc50649250f94315eaf8b47f262a14dc986d6119364950c698ed450b32a6287592317c3c4fb9882703)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p57 : Impossible (0x80000000020080108000000000000000000000000, 0x20080200a2282c2200000008020000000000000) :=
  (splitAt 141 (k 6 12 0x15a25cab947904e0542fb1a22469f5e135586c0cb21c2aceb44bb319be4253aa2e946840394ab59b20663)
    (splitAt 129 (k 5 7 0x52890685c3dbc7151a6595a2adc669ae6c34a96beb)
    (splitAt 132 (k 5 7 0xc8a6950655c39c92c32ea55e969902401cc579225f0e4b93e4b82ad6b)
    (k 6 11 0x8354e635aa88aac78fcf173936712ed51c0eeb35a74d4bc30bb54e62e77e44cad58c8686de1a58aa0c68a72acf257dae826ad3359aa3f570d4e0643))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p58 : Impossible (0x20080108000000000000000000000000, 0x8020080200a2282c2200000008020000000000000) :=
  (splitAt 173 (splitAt 43 (k 6 12 0x8983b10a6d141146ec152abda5414fd7e8e2f758d885360854a37610d12a7f57103f5b1e0c54a84884f96c072e5c121ade19d30f52ad8b)
    (splitAt 23 (k 7 13 0x228d6d0f18f4a12fd6d95a61de56f9650d33c4f9428afa8a4a02583835487c93a62e098aa9d88153c062b5d8ad8ee4c617973d57636c90dae73c0a61b60e792a643479dcd3e38aafa99568af780c435a25caac93c4a317c3)
    (k 7 14 0xd55e2b7f5010146ec0cb13680210730cde78a04716ba1aa7f5b1c092d321cf06d9423a53af1b2c4c54498ab1286a0caa0a32afc8993ab19e4e8af8190f9343934180932e213a5155a72fc0c6ec3a75fad8b)))
    (splitAt 183 (splitAt 33 (splitAt 98 (k 4 7 0x10242d5a1fedb0536064315bad869d213)
    (k 7 11 0x72e044dd769426798c93ed0a04668202add4eb8ca1ec35c15674bb607a590e1300324732ba2ae954e758092c15552024cf2a82082e33aa85802a3a21827484deb29a89caed28c92d11ad1347bad6b))
    (k 7 13 0x17695477b5ecd78b459ab830840a62a54bb494878159446351a048435c86902aceb11a34a0c35db07cd104238ec6896dbc068e461b0d8209288c63b608e351a258313d55144ea55bb3))
    (k 6 12 0x18f16ab53126bd50a51611a98905b2d0a58c1dedb3b1028d443d50a58d6ad09ee75699b1308c5d8ddae3f8a6d709f611818a1dedc23174454a3)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p59 : Impossible (0x20400108080000000000000000000000, 0x200a2a82c2200000000000000000000000) :=
  (splitAt 81 (splitAt 157 (k 6 10 0x81a4464c6f73d9ef6de11e0d3998ff4c9b0d413de49c23c1a3f311b4d14cd1f9c64cb917bb5f8a36230c56b0cab495361a5438c0c1e5d7a3)
    (splitAt 139 (k 5 8 0x1587b7846f72dd3503445ac37e6a37ceb4903f856eb73e67b6a987a3)
    (k 6 10 0x32543f7057064e6686e3e554cd3e5d75335aae1e8d96f947b51a84ecb546ad346468a13c7a381ac7107ca9a55f2a48f9a351daec128455426add1f8d14269d6982ae72b467c51c93)))
    (splitAt 89 (k 6 10 0xc9bedcc8f4adb84a4fd70d53d362645ab517278c94d77557f280ef28079216bd1fe4082a091500f242d6842374904746c46ac7419310bb568031663)
    (splitAt 129 (k 6 10 0x856bb67c721430adbf554d911b806abe9d589f4323d019b0c498a540a6473341ba0c12f4aaf7683761f0dd588ea64d32404ff524c17998a64f23546e3569f8d18d3)
    (splitAt 65 (splitAt 153 (k 5 8 0x1b20ae0698f1170a0402c1793255385361c242bd26098663)
    (splitAt 169 (k 5 8 0xa4881ef4ab40a7ce463425c9becc3689e9245b11f998d7a6c38490110993b1663)
    (splitAt 161 (k 6 11 0x12d5524ce634884380531fd3f678ab3586e0d7eb353e6fcf15c7333550ea14e92637a68a531493)
    (k 6 10 0x1a98c50a78a202b9ac88228d8bd9e2886262b56790531853e4b1ea83698d46fcce6f3364dae356261430f4e92ab2711c93))))
    (splitAt 153 (k 6 12 0x2b6aaa6a8f92e3a814fb6cd219e6638c91fd8c3059ac1be5c29a35cd52798130a9b34aaf0901548494fa9b28130da634ce6814f017c829318a7d9b0f866aa0d7d9c13)
    (k 6 10 0x87e8e6a64c6e4f822d7ee091e553421a61b5b261c9f091a34f15432588c7aa50638703799241a7b4e8b))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p60 : Impossible (0x20000108080000000000000000000000, 0x200a6a82c2200000000000000000000000) :=
  (splitAt 88 (k 7 11 0x62b3646ab2a7c01e0cd3873194d7203726451530cd40e60968ee1e55309024c129a45c98094a66312cd7001cc8abbacd701869bd41c90b18e701081b9305b95e16dd5560b58624ed30a6575956e3)
    (splitAt 98 (k 7 12 0x10ab92196f679210803c28502d570986aac20f55d18331ba48993a3100983b130ce8b1c299e6385c2d2bc512c74005c3e7808e0c060ac507f149d183c2eb2d34874921c331b8ed68324b80cd2024d1693712eeb)
    (splitAt 128 (k 6 12 0x474ec4110705a01468a4782f1e07ca30450d3241c010f018c96a00ce9fcf61891b4c665a56092da4fea89187a0c775e30cb2ab55300cda6bf3822a00e3)
    (splitAt 68 (splitAt 143 (k 6 11 0x6d2a0d783b0d0670950abc522f0bc3149563433d95488cc290b5583850c2af8ccf449965056e3e5b550b418e4c5355c36ce50ad413402e170b2afcb)
    (k 6 9 0x364ab1749ae4699433d0b351e20c007e11871c6716465033fdad4b155ea9932a0b69be70da65a2dcae07692afcb))
    (k 5 7 0x3160f8a65c4813103f2f1588642b5009e03bacd4d4c9a104816c0d0b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p61 : Impossible (0xa0000108020000000000000000000000, 0x200a2a82c2280000000000000000000000) :=
  (k 7 12 0x124dc946b049b08bda25d279b35e86e8e4b32d56864cf366959283b5ba4e88e20cb049916f3a23a5117f9f0412a09aed03aed5ad8b7ad546bdf2120f4deb4bcb55e3e942c5692d7cac208bb712679505887ad0b)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p62 : Impossible (0xa0000108000000000000000000000000, 0x200a2a82c22a0000000000000000000000) :=
  (splitAt 101 (splitAt 85 (k 6 10 0x2d5694e201f3d4e24db20c3a5a538847cad50ba9b1745a28918f508fd3f6fa2c759a4f9703)
    (k 6 9 0x6dac7050a442483d6b5929d451967b6d41b3b8dc9bac160aad0699a3c962849d250bc92a93ccf458e01f3))
    (splitAt 65 (splitAt 106 (k 4 5 0x2682478ad1979c1216b)
    (splitAt 76 (k 5 10 0x7b529841dc8804990ee4402e1a640a2b4cf6df175ad63c)
    (k 7 11 0x192c4848a3c351adebcc811122e129e86b42caed6f203c63832e2178a1e0590dba42f4c53d645dadd38aa1ad6b5cbdf84b414ecb111347cf02c6fd5b56238db4967534cbd82e78485da917c3)))
    (splitAt 85 (splitAt 137 (k 5 9 0x1e416873250a2304640e7a06b04f9c0216058f9f752396e807842d8b)
    (splitAt 145 (k 5 8 0xc962950eec3d9be48691183178a164464d93a3)
    (k 7 11 0x267b3a72e609b264a1dc8805b4440a85929106fda0222c5e90bda7eb491085f53a2c86e822514e6efe5ba82ef34dc07b5de7d76b1a62d10600f3c0bb5c5a0cbafc88b05d1052a05e102488c2db833c685993)))
    (splitAt 77 (splitAt 106 (k 6 10 0x24f9d46241a04aa443bc010c13a62cc9a32545dedd3d8e57c38f223ce6ebccc531703)
    (k 6 11 0x12a3c4ca6589eb3e7d97abc933acb839ac4ac23e0f2c6becb802d0b2bb5b5a2c86f52120cbda033260d8e0516d70be781633d3e170cbda99783c07533cf573e40ec31683))
    (k 7 12 0x264181dc6f61d9429560f59f3cc9646bcaf56036419028b21ac58de7902c3279018336b149168385181346b32dd532f4507b4995545ed325a71f1db77a938a76a47b11942f842ec60f843e063b4e6c0cd58fb1b8d6b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p63 : Impossible (0x80020000108000000000000000000000000, 0x208a2a82c2280000000000000000000000) :=
  (splitAt 100 (k 7 11 0xc6eff251bc7127a6c348f754be5e96699a224a8341e2134646691a700da178d0ab61bd7cac1efcce931d0be538c14a42bf85d6b59a42f6263a1157cb4a92c328425410b03e7598aaacabb5f212d9285cab87a3)
    (splitAt 106 (splitAt 143 (k 5 10 0x336904bfc90aebceb4acdd40e869b1081523)
    (k 7 11 0xbca266bec9134241046dac175195344f5381f3b245d09e3ec91de9698d305622521ce568e695775a26c922bd2bf241a32497b2a20595e4a24f83d62cd96492fba81a2a12528d4a8e70896d453d60b37852d723))
    (splitAt 88 (k 7 13 0x22c5da5912e0dc00a46b48863cd93040291ca89e1b609a0d12235e824d872bc784883510c59562cdeb6db5425f382366f7bc46cac5a47ccb3e3c6061b41c27a09361a1623548f358e24f81a8f1000eeb)
    (splitAt 124 (k 6 12 0x295f33483163e50e6c1134f9519a8d0af62dd6087790deb449d680e1046226ce025759de1a48003cb4491c98237121f0d0b)
    (splitAt 118 (splitAt 79 (k 6 10 0xf6c57a2b0c98afcac28b04d8f870415b0481af46189319a8047aed201e30ba7cdcd545463511c2d2e75385d37e62b569e2468cab)
    (splitAt 85 (k 7 11 0x29638b24365132cde88381ba1e8c779ac0eb40891e4d1665cfd468f3448c35cb50891b246859f93e57613e10bb50875e87a293f5dbcab26913d0e909e814c577c89364a132a619ae8827e3)
    (k 6 10 0x7a8d450d761a3c12db3ebccdb3e7d19567b62868f4619a8a6a869b644b5ccaf8c2bd8f482f8fa9d502dd0b99cdd195683)))
    (k 4 8 0x179638b24200eea34821e6cdd6ea4b))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p64 : Impossible (0x2000020000108000000000000000000000000, 0x8208a2a82c2280000000000000000000000) :=
  (splitAt 143 (splitAt 106 (k 5 9 0x14a893e7678783253abcc10f9faf0d076a0c5e49383cf0cf834d13043ef03)
    (k 7 11 0x18b8f24c873c6147817dd77971ad7d942c2fd6aff382743cd16af618275548346ebcec16b357ca290dd28415a578f86391a51647c6395a67cdebbc928f7f103005604441942f2b))
    (splitAt 153 (k 6 10 0x2648993f59d428f1d9b0f5763a91327cb64dd6c3e18384ac35a05f24e9d885d56bb6c318d56604c44b042340674459f3b4e56f735566c40b4065556e3)
    (splitAt 163 (splitAt 79 (k 4 7 0x1db43805eaa7a2d86fd60a9e09da8b18b)
    (k 7 12 0x1368f1b20c3a7be938403419ad160650bba59a8800a425d1565c71ad64b04127221c58c35d8e0585cccb61bf7bb73a70792e795a6d5daa3c6e744a8495e41943fc80759cadd5eb7676a0008af46028a2d7304dc7c3))
    (splitAt 173 (splitAt 119 (k 5 8 0x59a5549e1fe608854ac5e164a03845900cba4f1f2b)
    (k 6 9 0x4db743dbf59d3278f8594c3b5c250758caad36d772516557d674c176b053d271990d22cf98bed76e17c61f7b9b74823dec31626daee234f9da9d645f33))
    (splitAt 183 (k 7 12 0x6a5368f352ae087cc5695e247bccab994da3cd4168f31a1562b581737666a24a3e082b5828d1a65cdc769aefc0e88b35b195a71912ed2a438d1cfea54b5944a6c01e11130f86ab6291499aed5ad8e4a3cd03de99c2e1504032eb9fb3)
    (k 4 8 0x15b476e13187cd829c8a923b546e3))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p65 : Impossible (0x20000108000080000000000000000000, 0x208208a2a82c2280000000000000000000000) :=
  (splitAt 118 (splitAt 169 (k 6 9 0x6a2c99bc73a1a60abc1a0b28b59b04938f0c68d31675315be240b1823b52761c3457bc243462069c5314ad006dbc713c8c68d348f5e0861b2459893)
    (splitAt 163 (k 6 8 0xa4c1166a6d51c382516d34168b8a7cac7a6da2e0824d174eb45da436083cd028dd759a7028278e92042ccab)
    (k 5 7 0xc6bb176b128da681072408d769168c9d855453068115ec504327a3)))
    (splitAt 124 (k 5 8 0x176c970ee2343895826070d3e48d557861cfcb2c8d15e470ae4a25e085524d0b)
    (k 7 14 0x12a820be80c9179a4134492570a43cb61a85d26460909a3442e7295a325e5d6647e304912432745de5942d2a4bcbc795a28e5687a34ba7c9657e58173991b002f5aeef29b234ab80c964ad61cf2685ce55439f9603)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p66 : Impossible (0x80000000020000108002000000000000000000000, 0x208208a2a82c2280080000000000000000000) :=
  (splitAt 130 (k 6 10 0x149bcbd20ba8c598dceaf3e5871631525690350ecd33caf5aed53df02bcbd19ed252adf34c252e65484e08e3)
    (splitAt 118 (k 6 11 0x2e8208a1351a345a6634c8c40ac405a2759a344881ce8d09a8d62827e3048709509b1411468a8d088ed32c76a8dac0bf2c588e4643642205b10b3)
    (k 6 10 0x565d1b290d2f47cb4241b23464896eb4a61ba10b9139f2fc679f22ca17d9d3c88e795a6d23e5239485c89c90472bf2c0b)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p67 : Impossible (0x80000000000020000108002000000000000000000000, 0x8000208208a2a82c2280080000000000000000000) :=
  (splitAt 124 (k 6 12 0xd6aedd1a8e5d3a8aa6a351d06581412ab51a41ef4af20e3845efd20e1b1c68cab5db25a7707590d46485af95890999953678e410d0b)
    (splitAt 136 (k 6 11 0x2395a1091480b2473944cbf2fb2f9206913900a6b441828d304ad398637c6b4c3451da11c8d132e2cdeb)
    (splitAt 118 (k 7 12 0x7522100ac49b6e7ea3b668913912e585ce21ac04983bd628cd468a18b64b254684df9ba4829e92c75e6ec44af3242a262119939c852109486c4bb58946ec5ca022de9d25769931cc108a29b2608c425b27ce84cb3e743c6646b961957a3)
    (k 6 9 0x3b2e193a7a167350691382212472e0d1ee428a046a8d21c93f3757a6bb44e64d13e7b842d1f8ccb))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p68 : Impossible (0x20000108002000000000000000000000, 0x8008000208208a2a82c2280080000000000000000000) :=
  (splitAt 169 (splitAt 143 (k 6 10 0x27221296b64e79f38d364c1029c01fda8d73f650b0b01a14621aec243d6794acaf99ded8ca161479f202e1870b000504eab)
    (splitAt 135 (k 6 8 0xa6a1202672b99e30414556ae07d329ac70e487bdd334c585db355e562f948bca4ce17335295465993)
    (k 6 10 0xa4991e8735ab36bd18bb5c2326c339ac464c6647a64ca08048c11169b58b80ecf36e264d79e6d5ef6b4df58d5c0b5c2b50cd9ef077eb01e9866d9b16e3)))
    (splitAt 143 (k 5 8 0xbb5b224b912abe09eb3040bcad609d67c88b3270254a9956a55f99aedaacab)
    (splitAt 153 (k 5 8 0xb4c1009dba6d3bd81176a856a5c32e096b84458108d92c73a64c1046a3)
    (splitAt 63 (k 5 8 0x146c01db03583b708c909af351a24128228dd8a348b)
    (splitAt 53 (k 6 10 0x6285e039d15da5585e5010e50b8fe6db45d4d6055bd623b5006457c1146aaf421415f01d9c6708084ec0af8a5cd61e484c8b)
    (k 7 11 0x13ea8d2a121fd8ff4b85504ae6d9baf5c2be8993859400c849895ae109f596a1c13d16246b6063b48b17ddb351a79366b44046ad07086168816234380375cdbaca9b21815623221205426f5f33))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p69 : Impossible (0x20000108000000000000000000000000, 0x208208a2a82c2282080000000000000000000) :=
  (splitAt 100 (k 5 8 0x3b412f434cd7e849aad4cbd32eff425a28e5ef42ba5aef2c259daa15d303268d2cab)
    (splitAt 106 (k 6 12 0x1a54ff7de56f69b1595e7b4a9c9da9b04b11e6d81791159facc9bb3349d67b5cb8d208e35da24f4fb25dfe84fb513e099646f2a5d157a3)
    (k 6 11 0x29be0690f163844855d72b1424c3b237b08a2a12f1ca95e6b4af605923fd624f944b822d7792be88d25405bab8a2826837ad169b2548ef7871c0b16b21be4e00f8220f0b)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p70 : Impossible (0x200010128000000000000000000000000, 0x2a228240200000000000000000000000) :=
  (splitAt 91 (k 5 9 0x528a0c4015225994d039101ba05ae192e9495000deb)
    (splitAt 85 (splitAt 128 (k 4 5 0x2e9f272526197caf58483)
    (splitAt 135 (k 5 8 0x738ab02f06fcaa4d6bea41a15aa04e93190f4b)
    (k 7 13 0x1e6ad753d3cd22b5d1827cb8ac18c13895a31b5764c72f5a5e324ea91dc6634f2c8308ecc00152308c2d699aa2d13018f589314a2837a22cc43e16a148d131e970833ab4c91c96a0c18f5953)))
    (k 7 11 0x4a24b5055ad12b7b0eab1d7334b05a05eac955bdaf8e4a722362608872cb992931001d13d434125263912f2c7244e19ead700164898902689633479c207e245ba48089ad755da481644f8aeaf2fb3c592f500df68d3a84663)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p71 : Impossible (0x200000128000000000000000000000000, 0x2a238240200000000000000000000000) :=
  (splitAt 118 (splitAt 91 (k 5 9 0x109aad790a17bcd70c968976520d58d00c12b5d92a3f0612b)
    (splitAt 85 (splitAt 127 (k 6 11 0xb23470140b5b8428b04f90062fb20189fe5bb905a51f2486603638ccf104b40146fb6c6e8ec60354fa4eeed414a57e44b506d00df6d8dab)
    (splitAt 147 (k 6 11 0x255bb9967254060c1aef99192d826ce734b0e20eb3a5505a7ad200613186092bdc6c32c6930618db105953)
    (k 6 11 0x55a84b44c412361be9c5255dc679418a4b20cce6247da54d86b4d73a434a2fcc33651a300ad95899168d04d8d7335b8fc7493cf9106e13dcc335e645e962723)))
    (splitAt 88 (k 4 8 0x315d7aacf8c336214d319d72a03)
    (splitAt 82 (k 5 9 0x14ae66b4987960356afdcd5ea775f1c337dacbe392627e91a167c6d4633acf25cae253)
    (k 6 11 0x1aa835aa1af8470a2c78a86266a746a3c1a2a28e96903bfc70cc53e7e24492b950194d3acc7d94a26ec7127552253152b1accb)))))
    (splitAt 110 (k 5 9 0x10d52131b88f9e460254981de192585e2c942988678520cbc5010afb439e1683)
    (splitAt 116 (k 6 9 0x4b40b12032ccb2c0919d6b8560b781c0a8639204b23c2e1754c697aab58ac1f010ccb)
    (splitAt 119 (k 6 10 0x664449d190b5c37d51586397acb75ab1f8f5546fb6466580d408c21b581e87b58e3c9180d4a906b580c7320010d900106880a19902090e596102d663)
    (k 6 9 0x520308130b5fa440033a0e150e07a1820d0c1c2c9360d263d58596ed5f1488664b64b32d2b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p72 : Impossible (0x200800108006000000000000000000000, 0x2a228260200000000000000000000000) :=
  (splitAt 132 (k 5 10 0x109b8c69bf9e7658e6993616d364d605ad36419016b2b7da2bf4d125de68594c46cd603)
    (k 7 12 0x5a801a5ae9071e6e9556091a7e344dce2cbd2ebf5356d91dde24bbbd069a736c831c96908a3e3b996ed3de0086531ca5796d10a2cc6c97af3b409ae7ab44cf1cf0034703ac87046a5e40ab734b962ed406d683))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p73 : Impossible (0x200800108002200000000000000000000, 0x2a228260204000000000000000000000) :=
  (splitAt 65 (k 6 9 0x6db5cf4995d3f9b5c0ddd8d3a3956db5ba724df9ae66fdac1a55df95af5059b1dd3b5b1427d813)
    (splitAt 72 (k 6 10 0x4ed221875eb0e5ad2ef55a591f659b64776755b6aacb7daa7f9e4953e47398291a5cb0cccb2cf9e490c7ac03f3)
    (k 7 12 0x7b4775d0ebd2947e64b4cfca292165b8710609b3e5d2e525598b00a6a9a93f9544bbf1ca6aa58873642d81ac3c00ccf6b1d382fdba755a5c963b596ad1aba86aa201a0ad76a724df9e202c68c06b57923f76aa286623)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p74 : Impossible (0x200800108002000000000000000000000, 0x2a228260204200000000000000000000) :=
  (splitAt 91 (splitAt 65 (k 5 10 0x46f3117bc390b4b86d81ba90986ce49c2d36d65ced36f8a4a9c52d6cf2a9813)
    (k 6 10 0x104c0e2bbedae6292e6d9ada94aab9d8cf628d58260774e52ab7295ccb90a932844aac777084daae339c066db6a84ce96a936c86629d973cdf6cb792476903d61c5ccb2c2e487658d3))
    (splitAt 61 (splitAt 65 (k 6 10 0x4ba52557dadae3649f573d9c936ce9f5421a54f99ae6b84f97374cc166abf5a5461bf35cdd0c013ea)
    (splitAt 72 (k 4 6 0x85a67a126729c0dba0339dba1486782858d3)
    (splitAt 100 (k 5 7 0x1b352ad6a9e006eab506aa040bd553b996834b)
    (k 6 10 0xab5b68331a3e64e8229894e6c13234c462349b88d10a4c66bf70154832cdb6d4e5d0d68f9e63b7ab25a83487770b5289354954f2d2df9da4985942c69e73))))
    (splitAt 96 (k 6 11 0x186d52d32cd86e53aa19b5c8a554edc121598af649e731da44236cc976925b07d53d285d53d600a9e25c98ad2f445893)
    (splitAt 76 (k 7 12 0xb9d3ea8c073ac4ce5f9c2a0934baa5339dba7d52a6b0ca824a2c669504939121526b75a5412696336a9b976ab94e4d6992ae9cd2ea8c08bf5ae2531929e66a199e765f5151e6d50a834fb365d424d8b)
    (splitAt 106 (splitAt 31 (k 6 10 0x55b0d573b4b3b1483965965993db24bb85ba595833464869a9216e93f746c68d0a5b83357cf240086531a153)
    (splitAt 131 (k 5 7 0x3a7ce05cb335e2398e4a8f5e674b12a725e243)
    (splitAt 141 (k 5 8 0x396b6b57d9d1a43b1e3846925c3632bb542d592c815346c093)
    (k 6 10 0x1834130cf2c801012044a7d9c6010c085363224d2e998aee36e8866cd8a2ac242ae953a8d94d440854e6b55cab080a6817b05db9c9c6f4b2dac36c754dcb))))
    (k 5 9 0x2ae53d0054f640b5c8373a4e2d3d645d26ce440bd10f5756380401e8876a45976d0b))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p75 : Impossible (0x200100108002000000000000000000000, 0x2aa28260200000000000000000000000) :=
  (splitAt 83 (k 6 15 0x6672803d02d81e656bcb129630b6a54185dec914df20701b0415b30d3663c00e13d6548e570fe5c3d49bd153f49506f5c8334e6192a5d068475cc8d720149ae419829b3652ae8cd4b)
    (splitAt 143 (splitAt 95 (k 3 5 0x855ce5086e6bc)
    (splitAt 77 (k 6 10 0x169ddac22c829b32ca265a30d83bbb4a3081c6e936ab6d6d360bd2d3b5b1900660b5eac6aab314e965621b9a384e4c503)
    (k 6 9 0x1cb17d1a6383e2d875b6b24f398a5188a9fa5e56a95a5880230c8d73ced28c44c9183549bb524a96601982da3c168560aa5c0c15b9bf3)))
    (splitAt 131 (k 6 10 0xcacc906a9c9a66488e60a0b1ccb2e5aa538e7996c4249969ea78d2700b21ea8109c68d9fae8d9bc46cb44ea5a71c6e9e646c0630deb)
    (splitAt 95 (k 5 8 0x164db9931c16b909e4782d5f9e97be400361935cd9663)
    (splitAt 155 (k 6 12 0xf3652649e6597a63dacb7da63883572e49dae97ed1199328ee14b3698f659476e8478ce9e8c327a524b32cb1f0b7a624dd6b8d7af5cc66b9aa7ae9cc262354f4e396204b)
    (splitAt 137 (k 6 10 0x125f319e29ad2e3982d5ac72ac24b578a359b355001cee6ee4680654d3964344d13932de662a15d0698d172cc98e48003292623)
    (splitAt 149 (k 6 9 0x18b75419eab7333e4d325811a20ddb8e5e288cc9b0ce20e378b74c9221b989783692b4ec19ce698b023d5da20e5893)
    (k 6 9 0x12346b29cf74b31b863b523e108c46833396a54f2ad68306b3db4423c66e98cb73a3cce535b98b45b97336d4a9e562d1af19e2d9ec608c4b))))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p76 : Impossible (0x200080108002000000000000000000000, 0x2ab28260200000000000000000000000) :=
  (splitAt 95 (k 6 10 0x4a58fcef6499a35e4b124a50153859642e9e4cf2e72832a6380a84332df6d97d4ca607e36db64d5ca449a30c2a725b59c75fb957123ed92cab)
    (splitAt 89 (k 6 9 0x48d2eef932a3c76973a02395da04b986686630caf3ebbad17c607f493a9b07923262a67b2dcb9494d8a550999717235813)
    (splitAt 77 (k 6 11 0x1ad2d7a622136177ed6b00662370aa9933c5c9b2411dd2190b9ed4d955fe17640e5d1793606f4c6b458e3b603d3852841cb32c52e5b980631143)
    (splitAt 149 (k 5 9 0x3cd024abf33db418e21c854c6f494d97da2e31c09893)
    (splitAt 155 (k 4 6 0x5cdbae892e31e926a64ee9da469e9893)
    (splitAt 47 (k 4 7 0x34dc63e4ca49d97a616d30c5d0)
    (k 7 14 0xf3441a9b7e2f38892daf17572d80a7484655965ebd50d60a605586ab4994069e992d1af5bcc2ad538dec98131278b31b82a434a39f8c7c8d5031be74928234639e20a698a2b8a8886d5348998eddac6809cf3)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p77 : Impossible (0x200010108002000000000000000000000, 0x2aba8260200000000000000000000000) :=
  (splitAt 126 (splitAt 100 (k 5 8 0x4ed2db334985545b81b055500a695643d2c13a7a33)
    (splitAt 128 (k 5 8 0x115695699eab487a5b254585e08d00ce16c5233)
    (k 6 11 0x1d9ea0669d9607aa45da8d70489659eadab049132606825df8c12bc6a01aa26968868818d05365fab11c8dea2ce2882a8acb24cd5984430669cf510775b0458131491ef5893)))
    (splitAt 127 (k 5 7 0x106a0d00292182418b02266082486cc04bd743)
    (splitAt 118 (k 5 8 0x2dba0140b056bc68291a68c1225d0ca91501b0af5caac560cce3a4c05605590d15ac8b)
    (k 7 11 0x164b25dbaa0316a09068523871b84aadd2ca68d088a9bed5a11159960b749e3a885e0935cd5196e97144595629841854e528ce2a861985a8c92ca824110b499c253519d0c160e55f6733e322f0b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p78 : Impossible (0x200400108002000000000000000000000, 0x2abb8260200000000000000000000000) :=
  (splitAt 131 (k 6 13 0xf49b22a4e235860b5cf9b64ca1a2a5d3612b2138c2799a8932ad151507897e0914e54c131785273b4d02630c19bad1489761ad68bb48aa47a59106292630ceb)
    (splitAt 95 (k 6 10 0x285132133e168d740c099b673b9a893dae8b61a809bb673bed74cc13e704ad391a95a51ea5f6f0a31d9399a8755a0c1230cab)
    (splitAt 143 (splitAt 83 (k 5 7 0x18ac549a21af1306c5145b582d5afe06bfa4189cc2b)
    (splitAt 89 (k 4 8 0x1bb78d0562c17e9dbc6aab1c80f956b)
    (splitAt 77 (k 6 9 0x1b842936f8b0cf15a0565cc06dd699bacc73a5ea76ba66f920d9c2e8bc5f0b4aaf2b55ae6a80ce871b60818018b)
    (k 6 12 0x1335f69732a14b1e863bf75a62e76d950628b75aa3c011d779e11075b49d251b02afd3398ac16d2d9670cf6ba4ad786e2933d1749518d68f9d6815bf3))))
    (splitAt 155 (k 5 9 0xe54e72a730980d79b5cc227390a319da64ea285108f55690400180b68fb45c126c3)
    (splitAt 149 (k 5 8 0x1d6d8dc6e0451caed4cd0adf34582c59a686631db401939812777d2160698e4bbd175623)
    (k 6 8 0x36418679cedf84404603692a3d4d13118f5223c66c3794d9d25465b5722314ad18e8beaf971bb17a4d118f97198b4588c4b))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p79 : Impossible (0x200000108002000000000000000000000, 0x2afb8260200000000000000000000000) :=
  (splitAt 120 (splitAt 108 (k 5 6 0xa1c468302b0ca1e870956b94187e2146caa18c6b)
    (splitAt 110 (k 5 11 0x31b12dc723473dd589d892d93d49cd136762227c604c72e5a7753ae198e76868c6fb70b)
    (k 6 10 0x5cd0593c4b9c9d65354087da5b4499d396d5ee493842336ef962ee525c0f171b0c12cd6cf55a83c704f31202619c2d868958f462902eeba3950a92c8b)))
    (splitAt 108 (k 6 9 0x126e14191afd4485582d09a6c01b0d41fa7ce1583a2e93cf4803ac4855b0d4396d12ea4e8723)
    (k 6 12 0xfce54b34ff9c004e1325ce4cfca627198668a8cdaf1987c80cb6f54ac972b0ce1226246bc1a274eadf29d345f92db235e97f9ca046b0ac328cf0b)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p80 : Impossible (0x2200080108000020000000000000000000, 0x2a228260202000000000000000000000) :=
  (splitAt 95 (k 5 8 0x266d14e5a8a9b932c0beb8669f44ce4d96c5fa49880ab)
    (splitAt 119 (k 5 10 0x6c9542d462265a2559a258bca70b6a8abeba4a377e70b6a8a80113ec80462d3)
    (splitAt 127 (k 4 8 0x3520caa6a51ff9d2a8cc2c94541ab)
    (k 6 12 0x2556791354bccf6ccdb2e855715a34fccaa66fd2aba2e06804709b562901552a8300516955458237b56f4e569503002f78da0360b2a065170906006ad87b954d1623))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p81 : Impossible (0x200080108000020000000000000000000, 0x202a228260202000000000000000000000) :=
  (splitAt 73 (splitAt 91 (k 4 7 0xcb55a4d88c0630ed518e3c64beb)
    (splitAt 71 (k 6 9 0x16a6c3521a284e2c9a651b2724dd58ac377a4b8fc70a3186922ddc9766b0374bce66a3cb26d5d2dc203f32658ad410b7038466dce4b)
    (k 6 10 0x2927b6798ed8bc7964eabb280f6a331e3d309a80788c71c2b9f45b433d0898f348f31675a36ac582235180597334825cccb2eed50184cc52aa0308d994dca219e418f5a16c3)))
    (splitAt 63 (k 6 11 0x386ca8f099e64668d68325be5e10a7ccd33fc81a1993cd85db061d20c977f3673e4c9214e8aabe491e351e137aa40d588d06f6a6caa754bced2c0783481c65ced62911ac52fc41a73)
    (splitAt 53 (k 7 13 0xab44a5449185cd56890d230e88e691e6e46b7af86924b9c9795cabde691a3676a37873526891ab2730f3f4744bbcc973419a4b3f7cd0799477f844d3c6b65c127a33aaf9255c97ae4c9635a1273)
    (splitAt 163 (k 7 11 0x66419698487a5a22b058ab042c000d705580d0674b556d032c1802a9bd619153226553061512daae55f5c972b34aae845441042030419873c5e5a5ca3b0f92e4228e805f60ac3999b3)
    (splitAt 43 (k 6 11 0x1972a224d162ecf3ac1014c32e2e6b561933d088e55a5c34039865a8d98ac1dc5cd6ae4bc1de668225069923e9659623388a4b8d86e4eb7acd5c1d4960ac213acd9db3)
    (splitAt 33 (splitAt 183 (k 6 8 0x1690c9d497eaca85bd6193a21864e8d9d676af81c93acf6bd103da6cd0bb660ae2afd4a16f7a66810d3300d9853)
    (k 6 10 0x46a30c815c308182bd0700733454478cccb8f3343eb11ac342d15ef0e497de208698dc5563b4990fd71942d88eb))
    (k 6 11 0x5503651a1a04545b268b54d898673e5b4741552cdebb48668725f0d52724aaab4e20d2dd6d0448041873)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p82 : Impossible (0x200000108080020000000000000000000, 0x2a2a8260202000000000000000000000) :=
  (splitAt 119 (k 6 11 0x85904233540caa49639f169122511843cce57fa92f544433966336a82785a0304a57de2d32b7aed43980d2e10e2092320dd480b1d8919d8ecb)
    (splitAt 112 (k 5 8 0x19a44c66919d50dba2daa0511714e572cf551be9f3263b2c5397a5011154deb)
    (splitAt 116 (k 6 10 0x725835f01cfd56bcdb871e8c68bdf8547b540119ed7203a265e10a6cf6582db02259821ce322911bd7a3)
    (splitAt 118 (k 7 12 0xd3a08fe8364948bcc126389ee5cf31c47cd530180daae0c7230bc05a434e47b04f13caed6ee4c624c56f572e464aba5bc42e0337cd57a73094e4699218bdc16897520a72b7ce1553a2e32421bb57a9a2442a8a498e7c9830cf4623)
    (k 5 6 0x272c1c8c2e7398d9ecb8dbe259e8e184060a07f4892ab2a91873)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p83 : Impossible (0x20000010a000020000000000000000000, 0x2a2a8260282000000000000000000000) :=
  (splitAt 75 (k 6 12 0x14c07013189c2fcb0543c203aa22d06755f4091055bd7698bcaba94b44bde1c7a752568be9ead0b)
    (splitAt 135 (k 6 10 0xecc2d7ac53547bc6b39b274055bed923dbd587372f585788005c68f96941c3da092afe9eb6e7e9aa3df392001c6a405821c4a39b0dfa9afc4af37ad49cb)
    (splitAt 145 (k 6 11 0x372f7a56250b3382850b4b9e24ab71fadebe498ddf6c90b955d4d5af276ad10888e372ed5325595aa5c21152932268e5501538f3e96cb2cb4949913eb)
    (splitAt 155 (k 5 9 0xf37ebcf8cc8db2f47c8d397f4b901d27439656f5b8db4bd3b5fadf6b9695f652b2888e3)
    (splitAt 45 (k 5 9 0xea9b58f5063703942e2014ded4ab9592c2ec5e8cf2008879f2d29cb)
    (k 7 16 0x7da14f7a92169f189931a65cb85c797e2b9257c973c0dca330c7e5bed7396788068c12e5dad31a93c57044df2f780dda12e252644c54cb976a27e1613cae55e92bc5c544e13c66f34c286ae079647b))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p84 : Impossible (0x200010108000020000000000000000000, 0x2a2a8262282000000000000000000000) :=
  (splitAt 73 (k 6 10 0x66402930a16890884ccf3f5a2d25cf0a634662912ec332f936712111cfd931817c9d56230e3244b3e8f54c61594d71d514240b44bb0d0b)
    (splitAt 67 (k 6 11 0x53739d9226211295c489911b130531aadce724090b4bb1f6696913866592bed618600b45a0c0ac798cd12cf6997d3d2481619a33)
    (splitAt 61 (k 6 14 0xad9ae991ca10f22a69e734bca030a6d50d84cd168f711a25a9334c51974b62f4ae83551c98d1920bd0b2b418a65a33)
    (k 5 9 0x3d223499a08ca9119692a41926ce20ab99c334cff14864697bde92cea361334063))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p85 : Impossible (0x200000108000020000000000000000000, 0x2a2b8262282000000000000000000000) :=
  (splitAt 118 (splitAt 73 (splitAt 95 (k 5 10 0x38d5e12d1e557d225ac329bb5b9659619dc488b74b2ba2cb3b54ccd7c52d1eed5d2dc292feb)
    (k 6 12 0xa7aa2878f915bf5f134bf73b96a74b64b89d89cbd3e982f3d5627496bcc6e3cb5ca0e4897d4a4dc6f9e84018ee049a674f1e7662b9daa412f2b))
    (splitAt 67 (k 6 9 0xf5f25255048348a34247465cad2d95f2f89fcdce6ad933ac56d90b30d293952a4a68319a67a2d52e25c2dd21ac724c1e6592af2b)
    (splitAt 61 (k 7 14 0x2641854a5e9691e35b1a2d63af31154c48f35abaf1282429ac339a23700a9971e8b1925c2d791e219834555d16b170b74b1c8f329ac3d5d3d13322b1231e56e36b3591ad80918ccb148081a0c2a4a683)
    (splitAt 127 (k 6 10 0x132fb58fb27f066ff3a98d66995fe665caf529311b65f68c4247a0ad12076b605358be66f9ecc560b1e358f187532660ede3483)
    (k 6 10 0x1691bd32659cc0695e77a93cbc46fd7ac96bcf55a684037464cc66a2d93f3875a0e96d5744f9689d664791c9d795d2db21de8379be70a1373bcd274a4d126fe750b4caf99c33)))))
    (splitAt 82 (k 6 9 0x43518f9622a0e79629dfe465c8e32625659336cb95367a992ccb4ac968d6ace4efb2ccba4d9ed2c494ce8c6e3)
    (splitAt 100 (k 6 11 0x114cf0a2af5010de48730dc84948fcbd5d3eac960a306a19b8d96d9fd5258a27e158710cd2b3da8dd81ad97a9d05dd1b8d3302b4b064757042a4173b2eaf54bbd910d0b)
    (splitAt 73 (k 6 10 0x6367d3c2604278a1982db1a3319ac5396979a581d48c26c523181d7a89342ca6eaa3329ac39cb0221d6e3)
    (k 6 9 0x1aa05c36c25ee386c92470ce56554988d266637da674be46aa17e912251c65cfd5c48f2d3f14e9cf0ce4aab)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p86 : Impossible (0x220000010a000000000000000000000000, 0x2a228260202020000000000000000000) :=
  (splitAt 119 (splitAt 81 (k 5 11 0x1881f1f2f97c257b5e52b585d7924a6577056809644bb6aed85bd6a00d6af2411bf3)
    (k 6 14 0x4ab06f02dae5ae5ae76f7e6137124c2200c195479a872212ec17a878fcc15afeb5532b2c56ad725c86baaed234008be530e16e77962d7df556543))
    (splitAt 107 (k 3 4 0x5c204402fd723)
    (splitAt 120 (k 4 5 0x9542046af1442f04bea)
    (k 6 11 0x31caebcb2259a7aa6f44e0c2b0b0440961073d530204f05ebfe9abc4950d79e69f21180d018395e8f13e7801194bcdebdce805cad3b505e05d5ce4cf12d4b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p87 : Impossible (0x20020000010a000000000000000000000000, 0x202a228260202020000000000000000000) :=
  (k 7 13 0x9ce883801c821cc116723dc8b32852559780919280c2d4bf9b89122a6c95258e54ab08a5d12d4a35212f2c73d789656091bf2996fded580deb252a19ab7fd6c3d22582a5e32f5f56f37d3d58d685ca92bde0152436ae01d3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p88 : Impossible (0x2000020000010a000000000000000000000000, 0x20202a228260202020000000000000000000) :=
  (splitAt 53 (splitAt 115 (k 4 7 0xf9421a7ca1c88c3486beb)
    (splitAt 135 (k 4 8 0xe5482bc642f01c72d54f72cf20598)
    (k 6 10 0x565cfac9177b719d92a4a926e3304930493047bb9d9e48952e0ab840ff596de6572a9e959fac67729615901945591ef09dae9dc61744b9eef6ab24cf2a59479f2d29cb94b031b53)))
    (splitAt 37 (k 7 10 0x2529444b009b65bd1c65b6b9642bde894ba7294a3d059fa6293379965dad4a62584d0bd4f09a05de8e319b610b65a9410cb2bb580deb79af7a2409a56f37099c02124068779a35ba482969674feb)
    (splitAt 29 (splitAt 83 (k 5 7 0x190eb1903856f5b6d3db14b19280ae621c649050ad4b)
    (k 6 10 0x112c2c816e894c8f95d22255ec012136a8b804cab1535412cc782a44ecb71ca5282cc8681043a6d6c62149d70b6c9d56c21644ed40895a66825399a8761a43474feb))
    (splitAt 83 (k 5 9 0x159a5aa5de951f14e501f3815bd78a47f6af4b63800296339b5cc438f548f0224880ad4b)
    (k 6 10 0x251aa38a8ada165b019a45ed31560545b683022ee9ca5282cfd317ad59ea9267e92a64a8349ba58976a22b92a8039a4a4e14ade68df2ba5a03a62a94feb)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p89 : Impossible (0x20000010a000000000000000000000000, 0x2020202a228260202020000000000000000000) :=
  (splitAt 157 (splitAt 53 (k 6 14 0xeca511ee4c916713b9a2ddc97354c3e9c6d4cb6d9e55f447d6459b26a897eb60e3c26caa5c2940e4c94bc2c4c8c72438bcb4a23eb3d55503c4b8c465b78f522bc4be9c1d3)
    (k 6 10 0x69228cf646b11d582f5ee379ae05998d2da458b2d408b484e7e54271d5aa5c0b3b66e35c88ad7c92979b257823dda043a625973))
    (splitAt 61 (splitAt 173 (splitAt 155 (k 5 11 0x1e68275d09e94beb22b552eac596ba349ac97ac9406e3)
    (k 7 10 0x62458880d0ad0807e7ab71daa11178bd4993afd36c6e3e4a508b327aa74ea2216313fced05373cf3c983cc93cacf2a5c529402df280679f2f89dae250fcaf12a4f45971a933cf9763a9bd42c4a7a3))
    (splitAt 181 (splitAt 89 (k 4 8 0x354e8e7c9126d8c662c22d51cd8e2797a3)
    (k 7 14 0xa934b3b4c775ce3200d01a64c47e36c6e319b3dd53d582fd7aa94103bb0501b81ce84a4a9eaf2b7cf5e3483cb4a6d387c490d79e7952cac8f32d73a908df9e8c66e2446e79ad9fd5a2c6335f864c8b19a22c0b3))
    (k 7 11 0xa9a7952d3813ebb54a520571a175609166a954f57d952d1825e80bd5b8cf2a42cf6982ba7c9488f2a447a324e8550a11b8d5227166fcd332126b7373dd2c4c40e44f67b1638d9208725e62aa7bd68c4b)))
    (splitAt 165 (splitAt 53 (k 6 10 0x2a74e20122012207f76bb4dbd4e2c9ba7690b4ee2998e44fd42c06382771b2dc2c2e7902699926c4d19569b596991c6a970842347f5aa5268969952d1aafd551538dcb)
    (k 6 9 0x2b011205de8e31656d31658252b825ca859633749e9896890269d782014af6277fd3198dd00952e72e372fab))
    (k 4 6 0x58dd3b11476528029eb9a244be9c1d3))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p90 : Impossible (0x2200000108000200000000000000000000, 0x2a228262202020000000000000000000) :=
  (splitAt 119 (k 6 11 0x10972c9f909300942e9c3e71e16d918ad52c570714df23c38d2cba0ad5afad733cc8859c035d562a012a069d31522674c3)
    (splitAt 115 (k 5 8 0xbfecf3d2ddfd22bbfae46852cf66ad961f5d16d95014fbd82f35ce505760a248eb)
    (k 7 10 0x6e797028d1aad3acf6d942cb35e61cf5f5939970b89b29648f2b864e04fcbe9a2782d160ad5eae579466466b95675a7f913a8f460a4b64b35caec875bd63b47689789125e66a043572f12236ad4b)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p91 : Impossible (0x200000108000200000000000000000000, 0x202a228262202020000000000000000000) :=
  (splitAt 141 (k 6 10 0x5ae52938b0997ae4a964971d96c9fab235eac5874c4ed58ee5a1c50f5540cd41b07bd93f4a5aa489e5c561c604f9364bdf1223714f2961b8cf2eae009c0e52759d3)
    (splitAt 149 (splitAt 91 (k 5 9 0x548250b64b9683488deb29a9402e4bfe2172c1ad96e3)
    (splitAt 103 (k 6 8 0x3e41c38e9b2281ca51c674a694b7ae162fda36304aeb6c2b44bb8467764a9ba55173b0e3)
    (k 6 9 0x1e4cfca52e49d5ad5614e5354f7da9938db2a5b9729708467e51e50e791e6f5eed3cadfccae65c24b9cbbf56135cf65a9763)))
    (splitAt 157 (splitAt 53 (k 6 9 0x2a50e83244a7d732497354fa953f5cafd459d96f993b27cf65b344788cd72b7ac144f224ac0996de3d4290b2a596dfac16b8c15204e071940759d3)
    (splitAt 61 (k 5 10 0x35205cebb1076b965b446bcb5bccb2eca501322d528523abc489d80b3)
    (k 6 11 0x936873014a69170009d6de5027d5d936459dad5fea74e81a6e9f5005924c543274cc986488e859ccd5375c73f5f2d9ed53231992a9e25fe88b549d20604d36fd5964bb)))
    (splitAt 61 (splitAt 107 (k 4 5 0x54da549c76711a67ad29313)
    (splitAt 181 (k 5 8 0x6aa4db3fd5f8c72d526c63f56db6a933e4c3d1dadb5a041255693586e3)
    (k 6 10 0x497ef73409c9179293502645f2eab9297d5f2cf2af2db8cd82168d26811c66a2179d46b418845daa159d894346e3606e8fa8894809d4dba7559e8011c60b8dd780b3c7e38ce9db3)))
    (splitAt 53 (splitAt 173 (k 6 11 0x2116fd4273a4a46503254bae66af7a9596c5cd74e1cf234ad10f214307ac14894bc5c604c113be409b0ada218097f539539d60f8719d3)
    (k 6 9 0xd605cd64b0e0573b552f51672472b2eb2877cc8d84064c052c32e3026a9839ac0719d3))
    (k 5 9 0x936872913849ae20604db34347eb65f2d90f3ab948b3))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p92 : Impossible (0x2200000108000002000000000000000000, 0x2a228262202220000000000000000000) :=
  (splitAt 107 (k 4 7 0x42b47780450acac7204a5b8)
    (splitAt 119 (k 6 11 0x39b8b895a605cc0b6c85181cd5adb8c4e5f5e2f51d2d0f1813339b546232b59cd308ce1339d7ea5cb04186658275cb92cc53ae43b143)
    (splitAt 115 (k 6 11 0x8fabc63b66818e78e37ceb463e4daae8f46c457525a58d51d53aaa404935e30dabfaeffabce9abcb1abcb3cd5fd6d960628bc562ceb)
    (k 6 11 0x96a1274c91d673542f3dcf50925eead780cd72b15b8a0cc6e872a261983adebf50e7cb858bd795b931f97c95eed5d599abd4307513d8196c5a3dc98d4b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p93 : Impossible (0x200200000108000002000000000000000000, 0x202a228262202220000000000000000000) :=
  (splitAt 115 (k 7 11 0x2b4ce8340791061831c20c7fadaf01a477a00c7dcb1d47d73c5e76a04bbc4a3c406315aa3c5ef8e18d21b0dc60d47f481c358e6795a60f06086758ad7e4f1c9969071c0d619254389e013755e1d703)
    (splitAt 116 (k 6 11 0xcce5fdb746522f4adda96b128a52f338b246aca5af299ed4a094529f948af595329aa7991511bae5a80674ab51be5198153b5eb9da75a5e56c3)
    (splitAt 119 (k 6 9 0xb4dcd52c9204c9343f5a3df8b95212614fd57363720228cb6d0818adf3cea12a7178d8cc6536ce74c3)
    (splitAt 112 (k 6 11 0x34a80a02d226a127a723646e3331a14d47d60b7e8497b98db045b0c0900c6a524be8dd25446479050081e834f6449b5663)
    (k 6 9 0x74e9e4b0fe50e70d83514b1c28622bf2f1255d79a0560a386750d580c720cd21ee69eaa0c3cadeb)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p94 : Impossible (0x200000108000002002000000000000000, 0x20202a228262202220000000000000000000) :=
  (splitAt 107 (k 5 12 0x2ce87a7d09755a586878395238ca566a15d336371c207b09463)
    (splitAt 127 (k 6 11 0x354d739aa54c29e6552b5ccda1a4df2b3fb0c153debc8b209b73230ce9a5096d5daee42f52d0bab4cccdd26af3ccd467e47928fcc4b46297e0916879d4c2826685b3ecf1580a6e3)
    (splitAt 157 (k 6 11 0xe9b45596adcf620ad06392d2114d4cbd2579573b0c322ed72f2a4f2d5affad53f7d72320e10529694f4c3126bcf95490bab1525a3cfa96a1507a453586e3)
    (splitAt 57 (k 5 7 0xedb55242b6723616b1ce9b566bf4479c723729c013ab)
    (splitAt 87 (k 6 10 0x6482df2c136053d283d7d9ca00a5b8d12f9485a64045ea471a12e4e350b0024d52d7bf381b47c30374b6afeb3a6990075c1b1ccd126e3)
    (k 6 10 0xb53a24d52fef7a24d6bc099a4496a7452fad1679644a0137a633bbd77d40b541c649b552faeb9b912ea026c96201772bbdee6bbaa7ebc4813c6637b))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p95 : Impossible (0x200000108000002000020000000000000, 0x20202a228262202220002000000000000000) :=
  (splitAt 157 (k 6 10 0x35548118116a98ca90b02b2db84a445cd32da6066b8ed5c1d6a970c332c769e47f71972d36e0b56191685e2a83522def026d6c9e25715204126d4357bceb3c99f84a42cfeb)
    (splitAt 149 (splitAt 115 (k 6 11 0x62b9d471290d8a4592db47b930e16b1ec9997335821788063a0351e20e2e138da936b548f156ed30feb)
    (k 6 10 0x99f270b5943952cd52f0ca16e1693395c237aa9eb72eb22b5c6eaf5a92a58604d5359b26f9f3d32959d5167903a57939663))
    (splitAt 165 (k 6 11 0x1aed050e50b4e2c31a6d54a168e49b28b00b145885b1335307474c12c4021d3ebb552b552026459a9821a7442c676a1485a35ca011ac322dcb)
    (k 6 9 0x2542a45817daa91166b97a16c4ef694da2ec863e48974a493f5a3e996499a858676b71bf59d3))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p96 : Impossible (0x200000108000002000000000000000000, 0x20202a228262202220002020000000000000) :=
  (splitAt 45 (splitAt 157 (k 7 13 0x625b204e872ad6d932c46c8418a89ff5d4b4a5dab8528748999e4cbdaa07925df8cb30b5084b84ebeace65b681825a194f9245414be4d07bd92a58f3453cd0eab1276a24ea3a15a598e62a04dc795da41fbd4b3169718b3)
    (splitAt 165 (k 6 10 0x2e6a9e2a741e733507ea93479f2507c9122964bbc49d453f5aafd59204ce903dc927ab24d928093318360c0b3)
    (k 7 11 0x1735b22cd1a6d1e1138d32e0cf3c8de1ee8116ab7adcb3cdde1bd8c51039224aac0994deab2f6aa4a9f2e8b15ab46481cb31e2bcd02093cc8f1c70d1ee4758ad50a5f59d349aa437941e629c2b9eab3143)))
    (splitAt 149 (splitAt 37 (splitAt 91 (k 4 7 0xaa610fe4bd6c9d0614b19ae3e4891d3)
    (k 7 10 0x5b4e8f36ff7b5d32c711aa40a12de69d70ae372ed4e6b9196a40422c2691fc59593a1104bb26494290e0cf3c8f741677ae12252ed54809b66468051ad10e83749863c848012129674feb))
    (splitAt 91 (k 4 6 0x935c45152d98a38f07b47923c25ce8c3)
    (k 7 10 0x76aa7ebb55222c129b7ef71aa45845d8cd54f0225ca42cd4486bf599724e133c6fb54f5b072fb3b54792a0c0c369cb319a93732daf1af4aafac099a8f0882b580933573ceb7cc5761f59d3)))
    (k 6 10 0x79b53bd3689091864ac1c619026459a89723ce93225c070e5b26016d12e144ba5771d0fd5c492d20452e552567ca94bde49b8126234eff27bd4929c78d522cfeb)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p97 : Impossible (0x200000108000000000000000000000000, 0x2a228262202222000000000000000000) :=
  (splitAt 133 (splitAt 115 (k 6 11 0x5cdaea2b2509ee4b4a955cb2d799d841600b982c919fe9221300bda0560606baad53822bb2d1ed4b452c155c8d563515040d053d4db72500bccb2d5a8cf6d530feb)
    (k 7 12 0x5933c2b6bd43982a0b214d0e3c3119c1964cfca91f9709115693333d2b053a051e6c2b6b0ca3a5a6093af1c64ea4749b3f925651d18deb2c9102f55aa422fa46592924070b4a955933ccd5e59b2573fad4b))
    (splitAt 141 (k 6 13 0x10352969260937a48db65af57897a31e26c75cf32a9f2ec46403f1e8a7eabd7e4634cc91cb4db8433e8cb9824398af5d0c104bba971900f5813)
    (splitAt 61 (splitAt 115 (k 6 12 0xab788d8a4a16a6a6cc3899aa4b335d2cc9a2bdf241c361376ca0d82674be66a940a4d3df9ae556afaa13385ba5813)
    (splitAt 116 (k 5 8 0x4bf454c5b067ad696236a9a42c611952c99c67ab)
    (k 7 13 0xb2f45271054323f3ce68e409899674e17d8cb217e1051cba189410b499ba74b2a18d4b155cc1054d696d366c6a4d53e5be54bfa4a980d5335d4d9004cca995bd7092d32f1395c2d26e04e54141d0d2b)))
    (splitAt 53 (k 6 11 0x3e6db028a9bdad4d5243549a9b96490a755eed25aadf357d707f60eb66a973c7f0532492ecc759962910e536c89791333c286809fa48bfa40bd235a0fd33df4b4a1d3)
    (splitAt 149 (k 6 11 0x4a495205293d757c8d327dee474fc6b6743966324886c98f450c9342afd49d74afac09bcd33824c3de84a543ac813dda2b44804ce9f13)
    (splitAt 157 (k 6 11 0x6b540431a24aafae64023960a334c604a1929d7aaa02b6dc5f6d9a064ed52a4013faed5280b917aa3fd31c3edfef3a6c9fa0279b798a97a7a604a1f13)
    (k 3 6 0x192a7c002ef368674)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p98 : Impossible (0x480128000000000000000000000000, 0x22a228240200000000000000000000000) :=
  (splitAt 120 (k 5 8 0x2b6544ac6cdcd23dec4960254a9ea543434d120c003ce198aea8d629a3f862463)
    (splitAt 138 (k 5 8 0x1ebe750cc0184eb41c43247fb448944ac663)
    (k 7 13 0x20d2556fb50cc012a0d3e976b31fe46869439570a6a1d5998069b45610f25c8876ac3ed12cc6336c0969f0ed7e382d123cd1b598afd2412b7f1c26c28e1bb8db10c1da87248f71ab1a8e4b74ad140d1d5887980eeb)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p99 : Impossible (0x80128010000000000000000000000, 0x22a628240200000000000000000000000) :=
  (splitAt 138 (k 7 10 0x2946201a710c53a74b53dd28ccccd68bc5a5c0e4b0c851183585ca86656c725e0c14486df0ce5345c0b35068c667291212696b344f120d663cca666ba3304565305b35d19153594d667234c5914d02ea9069723)
    (splitAt 132 (k 5 9 0x236cd333484fca0308f9ab106e919ee350f6119c892cf384006b)
    (k 6 9 0xb6a9279bd06a0d866b91c570b377db148247a5f2fd70466ab595188393ca62f01fe51985b17aacde4a76ce5060a25ad246d3507a6682580e0b)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p100 : Impossible (0x80128000040000000000000000000, 0x22a628240210000000000000000000000) :=
  (splitAt 127 (k 6 10 0x12981889624b01b7841ec6ac738608fb30cd0c5aaa9229968306536152b1a2f121e524ce07298389643)
    (splitAt 128 (splitAt 137 (k 6 9 0x92f4e274a8cd264e8bb7c33e36cd5f10783b493782dd3148755a2514a5bcde22664386126623)
    (k 6 10 0x1aa25c14f91089126c6a3f5d144c5fd619fad8f066915b1483c499c16a9d3b11a95517c7814ac64325b55dd468e5c14309331a15623))
    (k 6 10 0x1eae42507c0aa3c52f14a423a4c08e66b6d3a98083c1be4af62e94af11c3354812a629064339a8c8e1ba367bed6cf8ca9679520f06e3)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p101 : Impossible (0x80128000000000000000000000000, 0x22a628240210040000000000000000000) :=
  (splitAt 128 (splitAt 86 (k 5 7 0xb360ec347803aa550edaa314bc34f9d08186d866fcda6b64984781bd3)
    (splitAt 82 (splitAt 53 (k 6 9 0x2b13b2a36db0951d518a2e133547be594ab6a3c1be38b15aa5a2da1c0e36dd0882c604d6cacc567348db77e09ac76b51c33)
    (k 7 10 0x1ea00d3947240e66ed4d371c9059e67bfd36469e51c975acd7094c1f244bce8b94d984741a3deeb2eee92060f39c2dd693d60aaa04d62b15092cdc2fd7e5e66691594c562ace648047f1cb3))
    (k 6 10 0x1a7ca96a9e27d0bac96cd36b25a4b729eac03ee34ce66da40f394802679f15bcdb3c1a18cda5bfcc22a7c3a5aa85a67816100b2c69c5233)))
    (splitAt 133 (splitAt 130 (k 6 10 0x882c53801b7e8c9c28961b6288c0e94f864de9c2c11004a8d8bcf0920d5bac0a4e8dc5d68a87207cecb)
    (splitAt 120 (k 6 8 0x664181351b8d7f365b67cb149aad22e0c79b158d1972a0cc532ec856994b32672b2b55d525419e241990341a75e73)
    (k 6 10 0x313be5749e1e08324335a47666abb48c202b6bba8956643c614baf3379b2ce20f0634e3a53e52d536db793e5960ce96abcce021679d7091e06240bc73e291148f6595723)))
    (splitAt 138 (splitAt 63 (k 6 8 0x36dc51278ad565c2e1483274a2933c88af9794a80ce860b55bb502df1a3315038ae16d9318d703)
    (k 6 11 0x1e412c4756ad8b13bd14f9c0c06ccc51985fa8d763d14fbc0e461b7c6363a4ab73e0ac578e06635555f08393826e779048141204d8d530331e2871546785cb3))
    (k 7 14 0x10a97e1638762823186703142b100f0bd5f27cec256e018245938045f2d8bc063cc8f0cb956082758e41ed5b0d62c171b0d800725a0199a560c26563061982fb2c598f32033383051ba5785e8ecb))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p102 : Impossible (0x800128000000000000000000000000, 0x22a2a8240200000000000000000000000) :=
  (splitAt 133 (splitAt 81 (k 6 9 0xf4ad23816fae76553646d727974c06de482960b23c114f86cf228c3e184d859521f0d2aab)
    (splitAt 57 (k 6 11 0x15933d49e82687302552d9eeab05a97d290c76f1c47a4ef235dc222319365c5a5192d2a42382e9685961e08858d5e1931003)
    (splitAt 73 (k 6 9 0x564efd5bbdd657305dd311902984da9af4e1eed09af4ceb1a7998a82c0e9b043f533d2b31de5d94a757bbf5327eb66895aceab)
    (k 6 9 0x293590ae6187d55517535131f1d81ade2f4b4359d2d062c69fd32a56b7aaec6c368fede185a8c1a74369993))))
    (splitAt 127 (splitAt 145 (k 6 9 0xb1bac04823ecfe9fab97aaadab4a542f69d2799ead6251eced9a2a087aece72a77262b5ef92d676b1c219992d8bb2f56b502f21a3)
    (k 6 9 0x278f6be4cd6d29108b5a093853bf880255964badfc96b65e80a79981a7589784823dccefeda341e151071765b164923b11248f0f1ce98bee6096a68d044cb4ae8b))
    (splitAt 145 (splitAt 130 (k 5 7 0xeb0baf0deb45b1507a2b1c7815bad4669ba186435af183d2828832e647975a8ecb)
    (k 6 10 0x891491658e17d6653c751c9665d2f9c8e8ad233c738b435928f02b32c2c96eb4f25d3ccbf0440a6447c2d4b4694686b8a78ec31e056ebe24ba522deb))
    (splitAt 153 (k 5 10 0x36416b9f24b2eb36ba09c82847e024851a8880608504743)
    (splitAt 141 (k 6 9 0x125ebe8a2dda14c2390939cdb3080b5cbd055d6dc6ea068c370982d0a739f187bd39765fed46d5f9893fdae4141a59743)
    (splitAt 157 (k 5 8 0x10b6ab40305474b6785072384582dc18dd59e03d1d2adfa423)
    (k 6 11 0xb51273729af4db683acecbd0c9b3f4613559cc57f26548a803d9724ed6cf72ca6b27000b2e870aa9c3c2ab383d1e652a4f0ac0a305b14a388e8b)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p103 : Impossible (0x81000128000000000000000000000000, 0x22aaa8240200000000000000000000000) :=
  (splitAt 118 (k 6 11 0x7371275c28453a5b2dd22b5ab127ea0c1e0d71f2be7e16d68e192a43a2c52006809861f71add2450c14d568d87d4b906fc3b18274904004b)
    (splitAt 106 (k 6 9 0xd30700191294d8f466bd58888ad1499890d43305a45e12022b266246b21aad5c8d7ea4ce4b)
    (k 7 12 0x12a0c09a0c9c952f9ff309a340c8af1fa83099bedea526fb70bf4820cd11ac39f2a310bec8d59e0611f3c70680586619f0d92664385a4de4b6ca244e29d3e080d6190ae4000e68543)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p104 : Impossible (0x80000128000000000000000000000000, 0x22baa8240200000000000000000000000) :=
  (splitAt 116 (k 7 14 0xf04606d62e03891519a4256047aa24c5e01db00402d62c4a49ad78c1f1ced38b53ee40856201fe4f9e3058f464ba534061289e47abb4030e64a256212e9fcd8d8be18e608eb7c80deb)
    (splitAt 118 (splitAt 144 (k 5 8 0x41ba049112fb912e8f0c4be2e92d4240329ad79d745df0cdc192cd3c0035763)
    (splitAt 138 (k 5 8 0x524b56b1512abc5419f96295ae1c8d567829a14c76c33c6c67580)
    (k 6 10 0x1da24c4ebe1621e2c03e448184a25c39cd8c9636ad2b314cd10073e2f54d3b580d8ba4f86cadf1b419c3b1fe5690c23db859da1e3567586d06fa4291e63425c5be6c0900c2b)))
    (splitAt 112 (splitAt 135 (k 5 8 0x59bc2282445f3d988374b92e3859a3cb3d5c20789d2b190d1b3c33)
    (splitAt 138 (k 6 11 0x19693159a7a0067e64a927c56497731485556ceb91ae796429b14304836c97af05671c81f9683489c0c8181b48824d2cb20cf2f8b29b0f1ce8b315e5c96acb1a2c9e03)
    (k 7 13 0x145de2c202f3db9eb239c80e5277b911229b3a5eae9e180cfd4cb74d86660307ebc5600417aa03d3a4ac3e7564b24e944a04a5af628075802556f63d1fe4f8eac475f97e6c70cc2b)))
    (k 6 11 0xfb43908774608f323415c6dc1d2ab793e388bb50cc54f9d50c11852a90d10c830f94052a107e58a4f98c05aceb849629d1e4bc049fa78f0311be58f80030e723))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p105 : Impossible (0x128000000000000000000000000, 0x2aaaa8240200000000000000000000000) :=
  (splitAt 120 (k 6 11 0x39605280da6ca54fc4e7c0d7243459e14ec4afa8ac0ca98a58722199970a3cc2c56d6bedb0a3c61f31eefb4fbf0b3b0deb)
    (splitAt 118 (splitAt 145 (k 5 8 0xd7d78070c9cd5cd3e3062c368f7601586d601b4eb94b96a3)
    (splitAt 95 (k 5 8 0x75a574df26b7490e1e0a30a7298672986703e193)
    (k 6 13 0xa91e4a4f824c521b4ab4a729527ed7253c30f98e482968b15773e20df3230da246180c36b1e87975b4f9a0af062d0029a1b4ab51a24c8c30585d6097dbc455ad00219a857c3)))
    (splitAt 124 (k 4 7 0x5618230054285297092d091873)
    (splitAt 122 (k 6 11 0x155d69accfb955d239d60117232e235500c432ea9011cc8230cdf6d0fcb9cc3285d61b619e9410ca1873)
    (k 6 11 0x654430cf15b82873b513c7d2d4bec9d082cb92c9284aacec60b178f1584371a4bdc255676392cd6527cc0fe489a4d96759aab7b1c3353c2b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p106 : Impossible (0x2000080108020000000000000000000000, 0x22a228260200000000000000000000000) :=
  (splitAt 127 (k 6 13 0xaa4a3592ddaf36b53977cc5353887619369f4d39b60c903a670ba469aecd48159ef4416745ccd69912a57064a23a2c96d5759ad7e882e012d72592d743)
    (splitAt 130 (k 6 10 0x8d26ea435aeb83474395c639c575ce60b01b0388872ab5838511996eb34434473910a1aa0b05152aea31ac1b73)
    (splitAt 118 (k 6 12 0x448d373d5bbaf186835b83ceb3a9565d759ba6a64349a992657668cab3a82f1ea6691295ea60b84ad10d69b8d2bd68948723)
    (splitAt 120 (k 6 11 0xb6bf2ef91880df0d5c2f8e2fd6e949a46ab7ce6c461324ba536591dfa20665a26050cd6cfccf8ff84c526d71984d98706b)
    (splitAt 122 (k 6 10 0xf9a06b741573933dd5b9ba817b419567832c99ff5b542102524b7fc813f4e9655ea56b1192f64ab8043)
    (k 6 12 0x2d235b454a6427eba1692ad94c8a333a467ed4174206cb789b805f46b4ab52fd619af52a3ccedf05f8df30ad3ae9665c257d52d0d783))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p107 : Impossible (0x2000080108000200000000000000000000, 0x22a228260220000000000000000000000) :=
  (splitAt 137 (k 6 15 0x4e40254914312ff59e65b279200a248c461811d64004ad196d6034c19e6b996e67c89200758325e86d1191a6c9369b4cf45d6d34878d1a66856634e3)
    (splitAt 119 (k 7 11 0x15b5c9f9c0b4b1cb40290135992ee9619e7f5478acb7026d3a9b436878fce29acd6db4791ee53f58a48e4b42ca599736ac680a488e1a920df9b0f95e8cadbcad163b616d9fd75b50f34ca0d6d3aac96b0fa9e024ca1d50d3)
    (splitAt 95 (k 5 7 0x11848696941b5eb350e3d00f52bcd4a9f4767a4b)
    (splitAt 143 (splitAt 77 (k 4 4 0x2b27b62b6c93079ae4b943)
    (k 6 10 0xacad305e64757c52b36de8829f8df5b6cd465b6c96b6bae41c1da9c296cce6d17f5832302500d05023b029e08a62bc10e4a828590f39c8d0f3815351bf3))
    (k 6 10 0x159c022b322abe54a0a7cac32cfd1ed6181069ea4098a52b45b49764b14eb355ed37593d2ad9d668b55ba5f7b6d26502e30c69af3)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p108 : Impossible (0x2000080108000020000000000000000000, 0x22a228260220200000000000000000000) :=
  (splitAt 137 (k 6 10 0x52c2c563fa46a2d4f5964f558f4cf168b33e1334a300167931b5eb267714ceb380f243b278b458d6898d50c3469bb8e12a3068e56c1e40c743)
    (splitAt 57 (k 6 10 0x3168b46ab8f32dcb5f2a19edba4b3c80865d53cc8f34e2bf46564e395b054732a2df98ad8a202b669e64d85cc96b7399b14c0cb06679d6e03409a732db803)
    (splitAt 73 (k 7 14 0x1ab23d418b4cc30c582eeb0282deb50870aa080168b4803c5fef51a2d4db9bae881a401923310360818e344c383ac120362d1f22dee77e04caa78ad5a1c3f30dac1c0330143)
    (k 7 13 0x8b57d6593d7eba63100d92cca0e07c63eea4783d58fc063f53003500d7c9a18112bd48f16bcb3c809596aefce0a5409559d753a2c1529462e9dc353155a39e0b15e239056c99e74511706760cc7681372aba49d763))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p109 : Impossible (0x2000080108000000000000000000000000, 0x22a228260220220000000000000000000) :=
  (splitAt 85 (splitAt 137 (splitAt 91 (k 4 6 0xacc11033bae8e148350a834e3)
    (k 6 10 0x252543e04dca1d3f2c9b4d0a19dc533acb8ac9d74596db27ab8a2e52e7a6665e2810f9a902b278ae2999e52a8b2661b716c9d32886b))
    (k 6 11 0x36db26cf50575bf8daa04d2a3f325a0ceaa8b8a78b14aab2dc7792651e3b68715ec8562bd968e79f4ddaec58ab9dbccaafda74586da3fa98ed62b2ceb))
    (splitAt 71 (splitAt 147 (k 5 8 0x3536c064979ce52a47a48bd03284ededcc06d5c3b5a3)
    (k 6 11 0xdcb83da3df4ee1ab59d254b04f2b4c1dbd2fba1e77921235204b8c1c5395b0527d1f599200bce1201c70932356c321a95cbe08782eaab))
    (splitAt 95 (k 6 10 0xb48112d3e2e489ed759c14586d261c760f218276ed6dc02619733dbb4c725a55cf9e0c68b5c6018b)
    (k 6 9 0x66d63d01dbb799311731687a34666ed0cb451e1332e1284d8e66b9cc981901d0ff25425cc18b718ed261e4b992d33c5096c50038e863b4cf44cf4381cf3))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p110 : Impossible (0x2000000908000000000000000000000000, 0x22a2a8260200000000000000000000000) :=
  (splitAt 119 (splitAt 73 (k 4 6 0xfcdde64060bc14a43)
    (splitAt 85 (k 6 10 0x6ae151e27d582d56af720cd3321d4db3b1688179156c6ab14cb9d26ce830886813110c6b056aeb9566e455b07c538afcb52cf14c5933)
    (k 6 9 0xa4ead6a22e7af18bb1fa728c99ed8a6aaac8a076b06eb55cbdf203224178094b3d591721a73)))
    (splitAt 114 (splitAt 85 (k 6 10 0x16a61b6890564a0018459771485491ed61aa8539620cb21ac2c809544ef5aad120ac36a9cd4f914c8b64fe6c620c64cc36bde4362841a822c18c6b)
    (k 6 9 0x2692d52d05249b82a4deb0488b5da4f8811b82a4c8834d9265b4140722596c349827d87cd8e25263901a73))
    (splitAt 122 (splitAt 97 (k 5 8 0x1895a255e7c923e064900af2bf4f5e2554b423a4856033f870a03)
    (k 7 11 0xac4d93e02eb0efea745f2768c8c986d8a68a679112f53a3c06900bcc88a2992588c8c9f0c16a1d1c0b592991131ce56c98532f8602cb440a32159642f8af5c18032c94ef22232b6b91d5516acb2b0134c1dac4b))
    (splitAt 118 (splitAt 85 (k 7 13 0x29ed82c06e9d95808c9628a84332e12400b84ef249aa5b9644bd4e1640f683752693a80266b4c2b5513a834856406bc53e3ad250025e8f5586c59aca4ef25a030ac53293ac010c8b)
    (splitAt 95 (k 6 10 0xf6c523a48325aa79a43a505b266ba863857699a31dc8c9d2c8765ecd21a153534c9bad23048364851334b25aa48ac4b)
    (k 6 9 0xd9c24ef891a1cd97490a1a12e5354c0688df144b15d47c4e64b629169535a12c132820ab2f2b59a003820286839b2d1749974010062c9222a8005625a93)))
    (k 6 11 0x14cb7ea460696ab480d335e38a58fc08875d974a47224e70b48bc5466780444b2527896044467a425ea48f4a441e6905785c28809ac4440443661a6c8405663)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p111 : Impossible (0x2000800108000002000000000000000000, 0x22a2a8a60200000000000000000000000) :=
  (splitAt 141 (k 7 12 0x9cf941ea9e5cad53e3929afb38361b75aa684e7c1968cec6dde5c853f5e063f5ca4630e94888c3a1a6acfb26ab595ce4eb9a76946e4486c65709f3e579715924e8cfea34f13bd8643)
    (splitAt 138 (splitAt 142 (k 6 9 0x5794dff335a2f9f998a01d26ccf057b836335725d1538743eccd7ed6a019d2f08b15be7a30e80b)
    (k 6 11 0x2299f4156ef2ab92d315c1c8d4b9115081b57697a2c9de44154679cd528dec9ab3a52662d92eac83ad0c197ebc08bb5e3d0ca984df20cf2c02ac76c032e870eeb))
    (splitAt 132 (k 6 9 0x232875a61796287c2cbfcbd4b9816490204c374b14fb315a52b0ab45f3cb985c5c13623333e5af305692c45f2f0b8743)
    (splitAt 120 (splitAt 142 (k 5 8 0x8a8cccc51b6fd659aad8bcb986596c16748365a648256157d946005ef690163e143)
    (k 6 12 0x39b1df8af31df8ac1938255acb65854e958657753599e195a482ae1334ca54e4ae856cdea4cac8b9c8a5480336028ceebca450e9585d230d96991ab3))
    (splitAt 144 (k 6 11 0x5a40f0e7132f112e5e8c2258d1287e1dd78c974b89d794f580d33db8a95a6af8c8b01e678155015464535ca32bb799a134f18afcb)
    (k 6 9 0x1ebeaf7e14d6e955b18640f228a6e9b134d13435baab70e691714c19a735d8dc5f1633264923f2fc65845c33da45c5c6d64c0dcac6aceeb))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p112 : Impossible (0x200080010a000000000000000000000000, 0x22a2a8a60200002000000000000000000) :=
  (splitAt 138 (k 6 10 0x1b37c320692b44ae696e960c0499f57406bcb5526f3b76b55b3b4415019de67995635c3ec92e97d92cdda559f674b39f6553a59530447ab0701e3e4d536739c2e96b435913)
    (splitAt 120 (k 7 11 0x296c96f735d26ab4abe54d64b728449c8841ee44293018acd313079aeabae7a1e805355ac3bad14891dc448c26b5ef9bac2695311e5aad0a486189ce4b089ab21cef6996743f1e266fa5ac39a6244c6b)
    (splitAt 132 (k 5 10 0x7640fda1aec882be86d13ec5411afe98a6a800de0ed6ab6870cb72ae29cac56ac)
    (splitAt 135 (k 6 10 0x1b35e3182e13e2d77abe3182e36ed72357915e6935e335158170d85a6d32e92d78adb9ea7c5df1b66b01a2a548b7abf2e0bda9cbe64715d160b555eb520a2d3c02dda91ab3)
    (splitAt 114 (k 7 11 0xcb647831be2c12c0f195f002f103dcb8b556e7d0e681306a7d99a7059acb786c12d02ed4c9f62bbde33458ed5e017196e714ed65934e6bd4c8f1e7e5583278f1654ed26eab4ab1adae1ab3)
    (k 6 8 0x2a64a578f94f5c646a32d5c5c640bf1e5dad561a64e566bab59b5a528536ae48d6d832053c603))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p113 : Impossible (0x2000800108000200000000000000000000, 0x22a2a8a62200002000000000000000000) :=
  (splitAt 137 (k 6 12 0xe9f2002b7921c5f9004aae64b778d35325bbe0896800f221a558d14a81ad5fad9da448a73b6b9d6d7264b3ceaaeb55b23507f2b8fcca9b6dabe7835f0e94eb)
    (splitAt 112 (k 6 12 0x3132c52e448bc79f3758343ac26ad7536f380a844ae4f229f2cf246d822604ab8bbba7c3eca9173c32255613766ddf2dc89fc265e5060cd281a54f86c3)
    (splitAt 132 (k 5 10 0x78e0a946dc050fd3fc024185ff2d7b157395222f331b75e29c30260bc4016b)
    (splitAt 122 (k 6 10 0xab52faa41d98ef5420050d6b14bc8013a498d6afcb1fa1ab59dd35cb1e5956e23056a21a530ef240445344b2232a5d557c3)
    (splitAt 152 (k 5 9 0x427b2959a91e8a4b087d900474af1c26948694d5d2bde41295982df200b423)
    (k 7 12 0x9b2cbbe08380c1e1c30daaaacd78911992efbcb02201417d9023d4119039c5369a09901416aa23628ae12f787026aad7e5570eeb566b921ac3aa225a7cb3ab49100c86d987798d6265937e86065ab12b))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p114 : Impossible (0x2000800108000000000000000000000000, 0x22a2a8a62200202000000000000000000) :=
  (splitAt 85 (splitAt 137 (splitAt 91 (k 5 7 0xcd784bc46a5f05ca95046b93c1ae5668d643)
    (splitAt 131 (k 5 7 0x65560ed65766cb77b5382f72acca1a4af52e4acf034d443)
    (k 6 12 0x565abde40f7678cd25f744197caefc204cd2564099de76bace02035d16881426e8819759f3f0852431adb68fff69b5d3365c03441cb)))
    (splitAt 145 (k 6 12 0x7e5b80559b3da401d360ba19a8ad57459130d62c92450782233562d69aa977723562c894b24d1229062c3b91292c3d063)
    (splitAt 57 (splitAt 177 (k 6 10 0x109ba266d7e74ed7b515678ecdb2549109dac6b1499d174cda70be97e6d4a5aa5dc96be52cca905ae646001de46a7bd5743)
    (k 6 12 0x1f380155067545cc8690c14ce16abd550eb2408b5ccadaa643482513722354bee8cb1ac00cc26870a9e75a3055a4dd4becd1c6b6b07058a4893c1aaae8b))
    (k 6 9 0x54d85952a10df2349598f32e4aa696d152b235d5753417e8ac4a0a6493a31acd61cad56255d358c29234fc9f53))))
    (splitAt 137 (k 5 7 0x16da119b2f4c72e26d98490b5da34372b1ccdda3b1c8eb)
    (splitAt 145 (k 6 9 0x116e19391a9118b2da07b70525c3a32e36aac160287eac5f8c55ca0f24ab12b118bd316b4fd43bb024913d063)
    (k 6 11 0x565ab901089d64b4c80955d8bcc913156803769b5395608ca154445e62a237c9932873d8c59d664cb6fdfe9f2ca2e740f681282f315e2709014711c53))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p115 : Impossible (0x2000000188000000000000000000000000, 0x22aaa8a60200000000000000000000000) :=
  (splitAt 120 (splitAt 89 (k 6 12 0x426cba906096ddfbce1bbca959e2d8d56268b27cb645666b20468b2c85a4cfc78a45f1c1a3e2bac96c9665e39415a248b)
    (splitAt 81 (k 6 11 0x4ddac054614a839cbad6208c7068eeb843982d1e2bcb1a61376f5cc96578c115fd6b926e29fe6a4caeae199a87f2ee88b)
    (k 6 15 0x8ac0cf0a31b15c136314af73274314f919056d392e69867ed2b3a8e4734c5176347d4d58a65ec117c361a0f57f467e276b0ab4c15a40645a73)))
    (splitAt 114 (splitAt 127 (k 6 10 0x69b6026d1fd5b56ac0c16c3528fd56af4401a7497e52e5fb911b6db1ad7ab55d2d26c6220b8025ee6c0241bc0f2c4273)
    (splitAt 122 (k 6 10 0x31301b30069fe40b07a56fa195f94284d61b434f86a93ab11a2fdc8fe195763616a75c2236d23d5cf2d19c0942f44cd259540588c4b34a921f2f8273)
    (k 7 14 0x698534a96bcf1a2dbbbab33351a1576539e8c8852c7ca52937d2ea12e97a93982fdc4ba8abc48d38182ab0d245c74629799e4a73c4f0c68a3ecc2dcaef4961f0693b4199515386b91246703cce0e4b)))
    (splitAt 112 (k 7 13 0x58cbf357288b99a0dd49a5d5827c49651f207c31490ea8a6119e18d3e4cde04c0ab8ca2a97cbe79e640b6025a27f3c7ca0af1560f1120c819590e47f9a53e724c37408f0b64b54005a51015b10d3a48509663)
    (k 7 10 0x395043592378569ccc0e400f3460e60769462f744b968c36c0f06ca8c15b94158227c0a52af062b41997c73c10c5257890a8e44bf2f929c151a75b44b018e44f118aed0a5fb957c30e723))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p116 : Impossible (0x2000010108000000000000000000000000, 0x22aaa8ae0200000000000000000000000) :=
  (splitAt 89 (k 5 7 0x8c91e3215fa91d1ba02c28b9dae5e470ad4c95885b95dd64cf578a4ae8cb)
    (splitAt 77 (k 6 9 0xec89ceaf334e01a8111c140aeb2668dd197ea0982726a77b6c7b9b0230afa6e93a6b53949d7a18b)
    (k 6 10 0x3a4881367839ead19d27cbb583c3690c26b522d3e615aa8560cebfc91e0b131481631365eafe5ab3e08ca38d857898a4248f6a32760b98e557a88a010f73d502eb267c3)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p117 : Impossible (0x2000000108000000000000000000000000, 0x22aab8ae0200000000000000000000000) :=
  (splitAt 114 (splitAt 89 (k 7 12 0x12d462504d2665fe4955ce3307d52d61325a8ab1bbf57e64bee6d981e5b252be1824895b90a6ea216d5024896b817bb09ac34453323158d564f09ae7b11adb36e6aa5dd5686b35cb6ae96a8e5cab5d1623)
    (splitAt 77 (k 6 10 0x6a639aad4aa6d3638cb64bd56e60ce8fa51065cd688a2fb365d2a7384d558dab8ccadb1e8eb395e5a91a0af3f2b11a4af879368ffcd33bdaecec703)
    (k 7 11 0x66502d1292d9f464b039e62be4fcfb3d5d255598dc3278b9516295ab3d858da6d86af7265e12a5170952cbeaf53e23843cfc76f1a4aef6b708f1a9ef74b1c0f868368f05e0d5caa5f4b74b1c0e56c0c4f9f95d8d1a73)))
    (splitAt 118 (splitAt 89 (k 5 9 0x1a990271c905c9320b5acae12c5a2ca470fc813a4824aeb2f982df223050aceb)
    (splitAt 95 (k 5 9 0x29ae86a7479ab57b1991f21445c3d523e8b4425ab3da8917e369b05259f2cb)
    (k 6 9 0xedb0d4d36c116b991d5d291f4b3cc13c3ab4e74bd9e1a37ef4ba27992d0625e8f97c3abb2c1510a74b704664fcb57fce9362e8bd513a832357598da1563d18d3)))
    (splitAt 108 (k 5 8 0x32601d226cc480d619d0d4159d1125629d0d439da8191129d723)
    (splitAt 120 (splitAt 106 (k 6 12 0x25ab9d51e03428d5cea07eb076a3277b60ed5a2c6d35af69b03aa3dafce784509c1e01b933ab852af1b64bf075d9739267541f0026930eb12f12e7ee60bc6e3fbcb10326273)
    (k 5 7 0x48d12d522736b9ce30312d143dcdf72015badf58e7c4408b))
    (k 5 12 0xcc8a89e9c11da7282b34e5e43ccb7228a2687df283235880be369d60f0b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p118 : Impossible (0x20000008010a000000000000000000000000, 0x222a228260200000000000000000000000) :=
  (splitAt 137 (k 6 9 0xbe7a01af040b6e8100329a6348ee588bce508d1c8c86817179e4b23ba01234c96445d69a08663)
    (splitAt 143 (k 6 10 0x470b033000a955d60982a60b558cc1ad1284424f2b5442c2e54818d144bb72b74ccd480634d3243042550ab5aa48723bc9519ba900feb)
    (k 6 10 0x85a8467100469a224ff592a110c08c8cb6b375201a327e51a42c2d101893b520079034d79a2cdc412a50810d057ae38406996d66ea5f580d56f9250026568f7821cc6998dab)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p119 : Impossible (0x200000080108000000000000000000000000, 0x222a228262200000000000000000000000) :=
  (splitAt 81 (splitAt 130 (k 5 7 0x35120d2527590d61a04e0703468f8a7159e1d40c69a3)
    (splitAt 122 (k 6 9 0xf570190ce971ccf24983d96a943e96430c82b8d6b7a65aa7a5de472062aa082e6ea79fd1d053b5d21a7a3)
    (k 6 10 0x2dba0869d68f2d168775a1acb3a75a0e20e76b0f0a43404c67c40d06191ac872a191a11d2975b4d23813c72be21846b21e1621c708d079a744438deb)))
    (splitAt 85 (splitAt 137 (splitAt 127 (k 6 10 0x6ddbc6af26df413ede6d926649e86a699e5ba8e7a038b4acdf3e515b4d95d1d9253bcde76b85a6f8e863443)
    (k 7 11 0xbc888da07a11b7a1a8405a3b4f92510a39ad63b484439192d40834a992d3e62256d3179e39da806b15407c1af50278c87858cd29ac3a9ae4a17804d1438b40411be44e35a341a75be528043e603))
    (splitAt 65 (k 6 10 0x2d4521236662e1516ea0b17ab141091c26f32159a855be51598dab552181101b4dc2d79e2e011ca6086e3)
    (k 6 12 0xcd1af0a21c6334cec266a500834f146be2b071f53a2cb6f649be1213d3318a04d0fcc133cc1c23075b0dbbca84dd08cf848a160dc765f2ab7201439a342279ca4ce75993)))
    (k 7 13 0x4c9321062318451d4a9f7418a4cde990ef2406690412386811c079925a43c2cd98ad52e834b95520343401cd1706a8409a19330b95a0b7c904d38a2063ec8ab02180ecb351e06d660d68b480de3cc2dc013)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p120 : Impossible (0x2000000080108000000000000000000000000, 0x20222a228260200000000000000000000000) :=
  (splitAt 89 (splitAt 127 (k 6 13 0x1ab42b86718e4d86ce60631c9e0eeb2d58ad31cbb9e757b88ea05f5b361a2ae4daacbac92e0ef7a43d19250ae712719c6d1572614d1993)
    (splitAt 124 (k 6 10 0x71a6451737c4e578a3351af03d4ab0298ac1c29a321867425689daa034b5831da3b53235e80beed999056880b4623)
    (k 7 12 0x266d3a77a0e1b3525781311d660b33a4079678b15d1926dbd9e6a21a96ca592bdf27590ed257d04aed3b5420bf196d15a2d1ded2dac069b511dcb1da2381a26808723a1ae195e39351c965b51354592bd4f95a1b933da872bea8e869c9783)))
    (splitAt 97 (splitAt 149 (k 4 8 0x13342032438293e56564b109598)
    (k 7 12 0x791595b008f739738a9568c093cee85b44996d4708438f47d6e4d56bd5969517df390210e3850571c2fd7a32e60980e02996d117447eb47470971ce438f564044af93a12b072af4430b04c72169331a31a10d3))
    (k 7 13 0x11ae7814edd0793081481cf4836a561183667902635d6518292c1327813066582dc11423519a178ae2726c0e5b39202eb26b068c1261c5974359bea0415d18d361a80688f8590db24ae548f87b8cab)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p121 : Impossible (0x20000080108000200000000000000000000, 0x220222a228260200000000000000000000000) :=
  (splitAt 77 (k 6 10 0xae181d5a700a4c88654bad1fada48e54d182b07e7258a468f2830e7e93ca0eab4b29a37a72291529a2967b9c3a44342aaca6c501ea64c61813)
    (splitAt 157 (k 6 10 0x1164f8509ba4ac185a3bca227ba3e48f096b24f1ea447f552ea44247a582d0e64bb42412852185813)
    (splitAt 69 (k 6 11 0x34eed29b24cd2e7bf3b2ae7cb400904986ab797b884b5c0d12d2c46591a2c8933e61b573479e625a374a9148eb25a8256e96ba5d2e1439d6daab2596e3)
    (splitAt 85 (splitAt 95 (k 4 6 0x870a49c69e89501bae4acb)
    (splitAt 59 (k 5 6 0x129d254a81fdca5c72ba314a096eb40b5069623)
    (k 7 12 0xab5290881a05a95459c6e769c62ac47946eb2780c211c596d3e16446a4dd5cf9ce908cf8a58a64fa1967c36d4a5d6206aa9c70349749866a4f846593e6e217a688c1487bb546e009893)))
    (splitAt 165 (k 6 12 0x3c88f571a33c813b284905005f4087c8715243c2c1416f9518e376951a9496f923dd070070a9d49412b0571bf3)
    (k 6 12 0x217e8a0954fa13cc554acf7399cd73c67737abb1186eac4c659e3e75952ea2868e15401321ba5e7ba719292a97398e68ade0304a802623))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p122 : Impossible (0x20000080108000020000000000000000000, 0x220222a228260200200000000000000000000) :=
  (splitAt 91 (splitAt 73 (k 4 7 0x6db59c042f76a036b071acf1666db761b53)
    (k 7 10 0x106cd0882c1d932a5a8ce66a0f17003321a2252c4659a32498110aa0468df9c97f99a0dae460446d664d6168d2b05927eeb34496cd66c9365d190e73a782cd982d25b8435a9206f97e901acd7e0041873))
    (splitAt 116 (k 6 10 0x3331435a5a7066819a4af14a91059b3043990d82c004f1722c8d7f3070a460d29278b95972a07c2be79443)
    (splitAt 106 (k 6 10 0x1d2a793cc16d7060d2800925c16ab5049e95d0d93c069534604c1ca6f23fb01b7cb27b472bcb3304a8a67ab9760e5c978096c5229b30204db2c0643)
    (splitAt 86 (k 7 13 0x220b64b4a7060130dcc0906e8470b4a7061d648d4d46e605b4c16a538300b4db871b981593c5714ce72004f39c1824443958598700086434d895b9779c020170616f352bbc877921398e8b)
    (k 5 9 0x32c108d33e1002da27a8ecd391810c86a1d2b72cf200c5df0405933)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p123 : Impossible (0x20000080108002000000000000000000000, 0x220222a228260200220000000000000000000) :=
  (splitAt 91 (splitAt 135 (k 3 5 0x6919b15df989086cf3)
    (k 6 9 0x214021c683be2caa578b059b335c6ee4e254c6435cfe4873504645159c105acf46aba719a24e594d7e30d952a0b06b3357265d1a8e4b))
    (splitAt 86 (k 6 10 0x2e0a1a808683482e7a9b6501b3a9a24ba3d392c46bcd5abaf008d73c860384db9f2d6891e9a5779748cd3662319a80dba5640c649a22dbb4c48e3)
    (splitAt 116 (k 6 12 0x65667830f901e1381481c39a0d2c81791c17e99a36e1c662565b439a4ccc1e20ae07f7436c9c8d32ee59e64bf8a6643)
    (splitAt 76 (k 6 12 0x109b24fc200899d2b0803739c88db201996ea21d4419086234bbffc41640305bc90cc68e1709d0912b70e59a4d800c38bbe080b)
    (splitAt 106 (k 6 12 0x164a8a3d2545671c34c568b8355aadf012c56232525c18820035c8170040438c46cb2c92b749b1526c44471764c154f2c9b3516bb452906a8dcb14e9151008a2e4b)
    (splitAt 161 (k 4 9 0x1150e59417405c9d2b04325d670b)
    (splitAt 151 (k 5 9 0x2f33539cc80dd38590e737df8b07e936712565367823a9a24fc5194dd6ee3)
    (k 6 10 0x3d393441b3f551b89da8c4570838416ab385b9811b3da759c0875250dc2c1f4a5785838b79e29b7e26e709c005d9311a072c9091e1424dbc57118dc533))))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p124 : Impossible (0x20000080108000000000000000000000000, 0x220222a228260202220000000000000000000) :=
  (splitAt 97 (splitAt 69 (k 6 9 0xf4bd14292656fd220e37c9e46ba664b44f6080f2f41adcb79ae06fb270371679b843c288920663543)
    (k 6 9 0x42848b6af1ae5343957af591beabb2a08ad96189252cb89b53a9a24947e500a649a650bdf8a993f9ad4dab))
    (splitAt 69 (k 6 10 0x126dd4b1699966cb8f5202d440620d9a92872f76aa7476564d72334463ff452ac8c759721087ae743)
    (splitAt 149 (k 4 7 0xb69d08b2f4c4443978b6543)
    (splitAt 157 (k 5 8 0x2f6be46813c4e8b6ccd0c89445abeb89425d8cde26e582b9683143)
    (k 6 10 0x158570094c4ced0d396d91fdca6c98cdb2a1824451f4c11aa564e534319b79638134597b2f89b53)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p125 : Impossible (0x80108000000000000000000000000, 0x222222a228260200000000000000000000000) :=
  (splitAt 149 (splitAt 89 (splitAt 127 (k 6 9 0x157c2ae85662ba3c19355f001462b67926868e46bb304d051ce7688a5cf1a199382dd295aad1ee54076e5ec925ca16ccc823)
    (splitAt 135 (k 6 12 0x996e0240805b950450eeb46c02193aa16eb6c023737201ea407e5b944e545b15918ed51c963b5b91942d2b)
    (k 6 14 0x623b5462b60f9aba5040869b36b32454016e403bc9091e2cc0095a3eaa7a8eed517fc2821c971b74f03f6a4609acc7527ea40695b13)))
    (splitAt 127 (k 5 8 0x4a68f07a539f56c1e94a0442408544664c49d660840d3)
    (splitAt 119 (k 6 10 0x9dbd9495eb151ad290b74ad08f0494e5b719426a08a1a21a2d02fa239744a1362b21c8c0b75d3a53e40fe20b95155a1afaf410e4bc1ed11ad565168cc823)
    (k 6 10 0x18b48ea93228e490e4b4646991a4ad56d68b81ae5d025b4069ddf76882d01327f588d9480acafd7b58ac2480d38490fac0b450b724454472395a10ad23431afac5469c97a3))))
    (splitAt 157 (k 6 8 0x938c61abce8a1512477ce0f0b47ce3449bac07a3250251fd9c3e402da2f4623451bd09f284a3003b446e3)
    (splitAt 119 (k 6 7 0x474eea534c78b7bb726492384d2398c9289427e6a3b670348ed4c1b5fb2d7eed4ed5fbb575674423)
    (splitAt 143 (k 7 10 0x57efb5b55ea84b548ff68627b934cfd5011e97a50522e6fcdd5481708c50dfb8a89739c210628b6a689a02a25a3840307d689a02a25dd01c1f5b93954204aba0fced9ca882ee0b45caca896fc72ea6957c3)
    (k 4 7 0x24e3256f0a2c92858ca2318ed626bc)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p126 : Impossible (0x200000000080010a000000000000000000000000, 0x222a2a8260200000000000000000000000) :=
  (splitAt 135 (splitAt 83 (k 5 8 0x12351629ccdb691ec735ccf6d16391ce137ef5c6da5cfeb04b865c8b)
    (k 6 11 0x1f265748a07ab02a81afd744d35a6fd00c8b7ad5428bbd146d6a46d327f5916968b44acd5c20ac896b))
    (splitAt 131 (k 4 8 0x23202c70a50264b1df069464)
    (splitAt 132 (k 6 8 0x115691558951cfb23404c768dfb4637eb42519268a840dd3e519c2649cae201c3755e7a3)
    (k 6 11 0x2d74354adc4813eba16324e9ec32d3226d6eee5a382f55ef23ee13835256d8f4615a500d36dd69f4863745d48f0b55aa4bf67835256d8f47b9b3e930ac0b95b4dd952a8b72a103))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p127 : Impossible (0x20000000080010a000000000000000000000000, 0x200000222a2a8260200000000000000000000000) :=
  (splitAt 135 (k 6 11 0x10b448c78501a345a418e4491aa03476bf72609b00d86e76b2159d13530638d584d560d3)
    (splitAt 145 (k 5 10 0x8e2469b2e82e7bdf16e872db985292230d06335d125d66b25cc8b)
    (splitAt 165 (k 5 8 0x179d396d51b9614960d0391cc7236b200c703)
    (k 6 14 0x114a0398926bed7ae5f15abc52db839220d7e1323dd648fd4e17c628a650039142a518dab357268a3444a034c49e6d0382e4c11a6891aea3b543db9400ed5ee5c845af3))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p128 : Impossible (0x2000080010a000000000000000000000000, 0x220000222a2a8260200000000000000000000000) :=
  (splitAt 165 (k 6 9 0x62b2c87a78a47d2c736c1cc8926f45ad9681584688c689927d5a26aa879705b24d86f550b1a30463d1838457d1013)
    (splitAt 85 (k 6 9 0xc4f28137a22b5d52af4c9360468c09c4d55fbe9eb5a0085596776c916b7a02c90c5872d1b93)
    (k 6 11 0x18a02b9aba5299259c860d85ad96c904647db02346e4cb6e84649a2c789a024c40d381b55d540a9c95dd66893bdebb2c621ab)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p129 : Impossible (0x80010a000000000000000000000000, 0x220002222a2a8260200000000000000000000000) :=
  (splitAt 145 (splitAt 143 (k 6 10 0x2278e496ad57e9ee5d9d2d6a72409892bafb20d16cc10d668d1136ba8b86d48961bf5b0db5dd0a26a623)
    (splitAt 73 (k 6 8 0x4e4823f4b675b4884a449e7592047b7260c962c95d6aaf7c9057394ac921524436ad9681e482685f740584d218d3)
    (splitAt 103 (k 5 8 0xc9440e4534f52e40704874ad445cd64983f12198222264a82ef464b22a50ac0b)
    (splitAt 83 (k 5 9 0x166bcb1482435025510d4ed85cdb6fd091123f87765c6ad9337b6d02db6913e1b2a2058d3)
    (k 6 11 0x166acdd2ed74a6bdcb0c88344ce923924426b92d7b0c89ecc120599ad9241868913b66aab785ec35a82395ad5c18fc91601725c93)))))
    (splitAt 135 (k 5 8 0x8db240780259203e39eedb5e81efcdeb65b85fabaced0da2f59d921e4f09a3)
    (splitAt 165 (k 6 13 0x19692409c1f69a0e443d06ba24bb50480c2b84a2897f2225dffc8035cb2184d01c20f09a3cf3c8723929cf56892056058e54712a91284169463)
    (splitAt 138 (k 6 9 0x1ca45e6b17ac749b6642f1cb5523c2a0bf2f8b14acc691765022259128d111c9d7315ea8a1ab93126f340954e5dcb8603)
    (splitAt 120 (k 4 5 0x40be3c5823983e06a4b)
    (splitAt 147 (k 5 8 0x32f17900aeee99c80c49a248b8751dc3c9112f3)
    (k 6 11 0x65be7f0e58ee4598e201bb48a04c9384d1be5d91cc0609de01e4bc59204c14d00eeb5501bb5c5f92ae929746030ad57c2f31726ab239f8f2e6953c5a2c77d08a04c0783)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p130 : Impossible (0x20000800108000200000000000000000000, 0x222a2a8262200000000000000000000000) :=
  (splitAt 103 (k 6 10 0x373e2281235c2f97a4b9735aad9717235172d1b5df92c9af29a34c073b612418bc60dd6c9c18400a98d23b9500524ba661d22e041c915cc9f093e18e48b8ed58801a763)
    (splitAt 91 (k 5 12 0x2ae9f15213cd25016e40760d9eaad74b2340b0e7496a2a71d2962cb)
    (k 6 12 0x624954acf55de5ca48e5ed2a4d5b15964347fa94ae554f1936305cbb2c6682053c1fdd71954f11a0372df982040815568991280ec74972f460910a4ab64b403927c3)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p131 : Impossible (0x20000800108000000000000000000000000, 0x222a2a8262200200000000000000000000) :=
  (splitAt 77 (splitAt 103 (k 6 12 0x1ab2a95c49c3b362d77b4e3367c52989356f0c2f048df8329b7bf21991cb6da535a9cd314a617f2957fd9b534439520830743ecdcde3e6b86abc7cd253e5ad4d8b)
    (splitAt 91 (k 5 8 0xe72f2a78100b4c8878a0910c8c2c120587329a434858ecb)
    (splitAt 73 (k 5 7 0x93896024c9394221d649b1c66e8121cd6714e182d527498d8b)
    (k 6 11 0x18952294af5fcb74bcac98aae4c5d5d07698548cb4b201caacd713c4dd467608afcc533c482d0e60b4c9abeb2ff53347b4c13c5f58e5a20ba3c4e831b17c3))))
    (splitAt 141 (k 6 9 0x467cfca4342960b1dc380ba321858162a4819439a2c8a981305a43c0247294c7315ab3f22c1a21f73e5c21ce8ef2436a68f1663)
    (splitAt 91 (k 6 10 0x2e7036d1182d21ead6a3f781b6cc15202926b37466cc12fcc3e5500161cd18ae39c1acc72b921b530266b808ff3c11ab9a66e4e14a90a04eb26cc39acecb)
    (splitAt 131 (k 6 8 0x54e38580c4c72b87a918a8db2c16050ca238e72903b94af83190d96c513536d51aac1e1441a9813)
    (splitAt 151 (k 6 10 0x9a14020e3b7c1b45b652434745a72b8b2cba672aa3e26434832a57214cc6faa37270a95346dc1c1849490b58e409cae1e1cd9705a52bd1eb3)
    (splitAt 171 (k 6 10 0x4daed60ff5ab6a565a86de163987029aaa943e443680724c46c1255d1026f790094c242d12ce8c6bbced663)
    (splitAt 161 (k 6 12 0x9b385ecb64667c2816a4091384d95da0e604f956f519d8d4d1d958c12270a785f2e1013bcd9d2b46eb36a3b257688663)
    (k 6 9 0x68d11ac6a69d520249c8d6a026096ae630550d52aa70488fc9bae8d665b40e235be4d10e4e498e4cfa721a0524da99cd6af2490e6f92482350d9d3bf073b5d5bd008d4c7f76bb))))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p132 : Impossible (0x800108002000000000000000000000, 0x2222a2a8262200000000000000000000000) :=
  (splitAt 141 (splitAt 81 (k 6 13 0x5ad167287058c05f7ca041c4a26d603fb05b5ccd6d750c72218f8cd661305ae5bf3f9a492a28e725427cc3b2ec6b968e72a7c2953852241813)
    (splitAt 145 (k 6 9 0xeb279132910722f986c345f3d61073b66c9438d0588877f50a64431f578becc5da7391a604ed38423481256aeb31929d1168b1c2b61b43c542ecb)
    (splitAt 73 (k 6 11 0x1195be0816e5056c3483093f091480d760159a8508b32d86f9d829614248b0a86f215dcfcb88c64ccd48f0ac1a3788c685e2e26981bc12968a5329950a6b0fd6901a743)
    (splitAt 65 (k 6 11 0xa98bd4104520a058606fac327d0aa4541630d618cbdbf3adac90a68c93964b468c6f4ed4ab8d059db48920818fab)
    (k 6 10 0xab2433486939c95154bb754163969b582d68a6d4a68582528ac0aea180b066f7743cc66a6b84c088a01601fd781016ad68cc7b4e8b)))))
    (splitAt 131 (k 5 10 0xcb649e8bba734880cce8aac9060b04a5ca4c62374969e85fb3cb6764c3)
    (splitAt 127 (k 6 11 0x4c8550e21ced10c3b850882b6dd870920e7852142788010a1d97f96a1268bce15cad73c87a3)
    (splitAt 126 (k 7 9 0x256f394242e64362b0801564364a860992a3b6dd397304b962ae5a042d35034d13437319fa517ccc4690da1ee4abb5caa2e49964d8e97af0b2ad9a3472aa2b2c534761a5ce88ab46c3)
    (splitAt 135 (k 6 12 0x21ac31d182533ecc7f7936d9244dbd5ee4286beded77a32e789d02dd032e53d0de0b50bdaaad4985166a6de483943650489b0b6f2401a59f1e8cab)
    (splitAt 130 (k 6 10 0x250201e84e53589b216fe180512b35b5f8aed6f3029cb970592508094f24810b324f8c86aaaa55b2b96a3)
    (k 6 10 0x4daa1122dc9257caad67485e3504355159bc0b411d4bb4ad1d3911c9335c178c76ab086cd396ca05a8e4b)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p133 : Impossible (0x800108000000000000000000000000, 0x2222a2a8262202000000000000000000000) :=
  (k 6 12 0xa905b65e2486f557354a86165d8d5327cb0d964aaa444f1baf2e1672a5f16cb6db993408ec50d93241579f2e2c1813)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p134 : Impossible (0x20008000010a000000000000000000000000, 0x222aaa8260200000000000000000000000) :=
  (splitAt 116 (k 6 11 0x7235748af4356a35b92223ddeec86bd68d2176ea3a090ae55aa2bc678965a45a50f980ef2159590d0bd14a68337ac6ad4cbe2cb699256ea9360f80aba0e763)
    (splitAt 114 (k 6 8 0x1eccf306cb4db02998ac9f4ad5c00e6691649eb40606058a6034d11e548e56a50d23906e03abf2cd2ebd5e57a3)
    (k 7 11 0xa0016be4061cd1558e40f1ca100ce721caa60013a7850720f85f96c91234910b299c244e024789a5ea123560cd7167b91601c8b0e60d8dcaf1225e5c27cb8aabba7c8198e71b9f006b494c10a076b1ae1e8deb)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p135 : Impossible (0x8000010a000000000000000000000000, 0x20222aaa8260200000000000000000000000) :=
  (splitAt 149 (splitAt 120 (k 5 9 0x6907ab64813b58bd059773d33fc7901722739027530df2448415230c800be1245a1073)
    (splitAt 116 (k 5 9 0xbc8add30d0eea30485609c180e1486bd0570ba3b1dae8504370705c58e72b)
    (splitAt 118 (k 5 8 0xcb40711159620ed740883982c148dd217ba78417a3)
    (k 7 13 0x1924644003271cfca892e801e0f5e3c5a0bc53c70506b405e25cb81a35e861cc7340d294a380c56c765864544760540795c186496aeea94c66f972b72bb1a3250bc54c82a0b0525ca0af6a85d723))))
    (splitAt 137 (splitAt 85 (k 5 8 0x394190a5c183485b0d526df5942c086886b570aeeb)
    (k 6 10 0x36e1eae090552fbc80cc9da468292faca16434450c7377a55650be26d4c868e43ba57590e2172b94cb4692b35a6401ca7458c45d634c10ef27ec8e6c60045d64350be593e10e695b93))
    (splitAt 145 (splitAt 143 (k 5 7 0x12b42f20f7ea7a82f9532c1a169b4112c9227dd1c98a8b1a98234eeb)
    (k 6 9 0x3534c7294a16492da85d160b912403d7297a5ae5285896c3783df2a012bc5a440e217d5ca7a86bb0db3cb9f01670b04993275942727c08b))
    (splitAt 131 (k 4 7 0x41acdaec4ba50b9b9133c3)
    (k 7 13 0xf6f04a6a6325dec885a0d72fabd4dde9484994c9734cb97d5d6440978cf36f07ef3cea55aa75353e54a057adcbe5ea066b48545da46b010826225e491aee4118b3c4b57bbe331942dea43574a00c76a86afe5a6787a3)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p136 : Impossible (0x200080000108020000000000000000000000, 0x222aaa8262200000000000000000000000) :=
  (splitAt 116 (k 6 12 0xe5eda541a4a6ac11b1588d52c1796c8d330eaf110346cccbc42b2b45b142dd4ac9169a6d6b45560509f53e02ac639e2f29731780c09c66bb2e5598315d31178e032a46c1eb)
    (splitAt 118 (k 6 10 0x116f2e856774e90ad528976d52159594d4a71622c3968b5865e6a1411fe42be861c5ba64ac705829a674d3269d96890b5ba48f6e22f04a68e55b92445a1868b76a4603)
    (splitAt 114 (k 7 10 0x96d6c920f80e473047584f2bd4c912e568c65a434491d7dcd19273d192819d797cb0902928e4d3154a623d4911256a134ce4bb1b2d9ae094a7eba72251fac02221aa706e8e9349603)
    (k 6 11 0xa0232b901c809b1465ae4d9ce52867a3325aa4d1e3ec48d2c294b94ae572038004d151925ce6abc0d2d96e54d7da9c9974246099295d3d1815033ac2fcb))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p137 : Impossible (0x80000108020000000000000000000000, 0x20222aaa8262200000000000000000000000) :=
  (splitAt 137 (k 7 14 0x129b2942945d0954619655811c5059a8170ad0fd5e21521ee6ce002b52f9428479739208defdd9479cde14cc12e59158da69001f2f1c282342ba3c372c47758e65234720285325a35c3a2d8685046f0e99c678117293650d2b)
    (splitAt 145 (splitAt 116 (k 6 9 0x4a8175a7a2da646e324cbd6409d26e79926984465c0934da6e930d05c9813226c92e6b785bdda8152e111935cb93b2d9215fab)
    (splitAt 120 (k 4 6 0xd9a1a5ed25c7522e800c548a0b)
    (splitAt 118 (k 5 8 0x4932eec011b5c81275800ad66990ef04b9772c010cd5cf11daf5ca734ce0b)
    (k 7 12 0x128033e81248a841769a043fce9daf0aed3408f890210d20af0bcb155bd1004415c88c399ce7b200864565ce4c95814dca6510245813d4d31c89373b16630e691664c172c3ce56a72e5e915982e44305c8c9e8eeb))))
    (splitAt 120 (k 6 12 0x132156b6435cd85b46b9b2d766785216d386c8b6d9053602350b682a47f9a50af465cca68833c6a174988d3ad0a8b65ba1e88b)
    (splitAt 135 (k 6 10 0x1692e16dd21d5165b687936d9d4e5be459232cf5013cb1cc5690a9b315d4d1604d0b69bd499027037a8098973e88d3614d14ca86d48deb)
    (splitAt 132 (k 5 7 0x942f74a280ccbecd0ed2752be59299e03bae555581b30201f890b)
    (splitAt 144 (k 6 11 0x94f1ed275c2b7f50132b150a9ca8c069b4c8048e32398a01a9685a9da0a03bd659023b1490b8b)
    (k 6 10 0x1d72f3af222d06b7d547d932605ba825d864ee7e345a65e72a301aafa80e2f2d19b0d6cd7e3fc687ac2b)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p138 : Impossible (0x20080000108002000000000000000000000, 0x222aaa8262220000000000000000000000) :=
  (splitAt 120 (k 6 9 0x12d1ac74fd4352aa436685f2830d98931078901ac3992dda1ce8c968d05073204b7686b4497e5aadca211328868a4f4ede346ceeb)
    (splitAt 114 (k 7 11 0x2902e6cfc87365a2721a6c8e58fd205d280342c73e790d64adfe009926cbb192a50800c9244c42f62720e6146023266cb4008dcc88ec00f188d3e6f3428d8e5ca5e8fc0ee081305366a4f6b442bcf2db638638231c80c6b)
    (splitAt 110 (k 5 6 0xe5c2a4e3b7c8c3996d0dba30ac54987cc64643)
    (splitAt 112 (k 5 7 0xa0da04c11f2b320b11ba44de32228643e55be3204e532087a02b)
    (k 6 10 0x213ab7df8a920b620b367e36e02b33457c88c521cc066a05e52c0d9e3ab7cc526c0187301a0403e3437ceacec7a30acb2a5fbbc1ec4037205c460a168d01b5a3ddc2b0e723)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p139 : Impossible (0x80000108002000000000000000000000, 0x2222aaa8262220000000000000000000000) :=
  (splitAt 145 (splitAt 143 (k 6 13 0x20d43f0ff9bae234699d03318afd5b73f2b4ea06371eb52f20ae5769ef1cd052c872be4f43407ab164ad720045caf842d2b)
    (splitAt 83 (k 5 10 0x1490eec9b2def21a95b6d0afe9d2060019b143661cf33659110b09b4994b)
    (splitAt 107 (k 4 6 0x6da8a87877f672a4350b223277943ecb)
    (splitAt 131 (k 6 9 0x10a9405d3264cb6cf0298e4d9e4397ac940b8a993365d62352b6182cc8a43d280b91319b64b55abbfc494f307cae929e9150b126993aecb)
    (k 6 9 0x365c909321dd87b314b9552159699026db796c50c9a643bfb315a26202749bbd0acbc6739bbf6f94856d34d34f088db6cb42ceb29a2a25c09cad8a51dc85449d97293adab)))))
    (splitAt 73 (k 6 8 0x7a7c6179e298200b4f592406df88d7267db48f2a0234e877592ab76a0abc966e96bc22660934d854352f325349f799566b98af1294d0b)
    (splitAt 65 (k 6 11 0xf50185e7bcdea3272c96408aeb09ad7ce48b52c86b07ac968b3b56393e35ab4c2226a7ca1c566c98ad0b)
    (splitAt 153 (k 6 10 0x153fc80f64a16d48fd458b3487141cd338dd33e5a3e54aeac43fab16266e80e45f53b5f263e8ec817092a795d13efb271fbcf90d3eca96acfd4010ed7c929ed3)
    (k 6 8 0x6675214a5ce40f9c873baea6b00e3d60b2304e2746933af2f97cb4750b34b88d38f82458dcc66f5685f53)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p140 : Impossible (0x80000108000000000000000000000000, 0x222aaa8262222000000000000000000000) :=
  (splitAt 120 (k 6 10 0x1791a238edd1ca9b31dba0d92599e4b6726c32c868d6831c8d75f2595c320007736496ab534609f3c959743)
    (splitAt 114 (k 5 11 0x1aa2006de044c1a25aa5e347d8f200c404d324ccac26aad467948812c6880ccb)
    (k 7 11 0xccce64622564056cb4861354827014793873cce9764c89915c64f9998a32e324426719a190d1e3ec4162349883686232cf56802056a58268ea404cac6cf0599066a33298b064017353660f2d0c3988d0b)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p141 : Impossible (0x20000000908000000000000000000000000, 0x22aaaa8260200000000000000000000000) :=
  (splitAt 120 (splitAt 97 (k 4 6 0x1e6bcd8e597b9e1d5b2c970873)
    (k 7 12 0x10a58b3e5355fad9f548b4dbcb0f9e162952494b3ab2b94d89ce5e64c4c4b1ce804b9ec4b06ce4ba9d789cff01565b2caa8e282b2bc48714e152a9440446cc0709b72204a9732c26a902b26421dd72b3439f5635e17c3))
    (splitAt 124 (k 5 6 0x9a5791f052856591ae3d288e578e470ad0b)
    (k 7 11 0x94df388cf3671dd2238273b48240e2139856b358957864994ca787259649895d94cf967894e64962097a3a5b221856a590d13de691cd21cd39be5809596434870e52e7a708e1c22c12a9503e5704e72953d38433481d3b8730ad0b)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p142 : Impossible (0x908000000000000000000000000, 0x222aaaa8260200000000000000000000000) :=
  (splitAt 141 (splitAt 131 (k 6 11 0x2674f4424321ae874bdea400f9824f814cab128c910e84b3699386c4da69f74cf0c4ac6cb62dba64c9aa4669f1eb42d1a73)
    (k 6 10 0x2d7a9f25c6275b4b8c5c4b8c810549001cc92968a940a311ebe1daaa64bb1d4764baf71aa464f449cd32465f43d789d015a73))
    (splitAt 145 (splitAt 131 (k 6 10 0x2b284f42fa72f5cccd5c8eacbaca109ceab2e5993657bd950bc0cb9584019569c401eb4af476b8c72607567aa528bbd970d1faf1cc98969969b6495a73)
    (k 6 10 0x25564f00f58375ea416d16e437824cb9c993415695a38792468a40342eb3d7992f3a312c16a5273))
    (splitAt 135 (splitAt 97 (splitAt 153 (k 5 8 0x3e7cec40254c96ab24897222deb21af495da688088b0b)
    (k 7 14 0x6695e29d21730bc08ca8b4f83d59ba322def25204947eb05af440abead120dd79d5a391e274e17aac8eeb4a21a43449c923b70bb93b355c1df4e65ded13c1fbd8dd1916f590d7bed7ab4adab))
    (k 4 5 0x3b41e1dab979b4c9d4f7b13))
    (k 6 10 0x252e7daa51c7eb2dcc7864626d37470dd51783de15daa560e0eac80b666b7eacb21bae8c1a542d48104cd7c1ebb54adab39ae46a4cbd2570cc9a73))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p143 : Impossible (0x108000000000000000000000000, 0x22aaaa8a60200000000000000000000000) :=
  (splitAt 97 (splitAt 120 (k 6 9 0xb5e3a250933c3b1d0d66007a65a01e949a83da67d2bd715b576b537e9076a55a299e85853)
    (splitAt 116 (k 6 9 0x1497235424803111ae41131c9904d21fe58be2f725bd452232a935e6ca37f86aae7618b0182f40c8bf960bc1f98a0ad142b8887c3)
    (k 6 10 0x6a82446007307000a961cc2d943814c40b67b74a3c3dcb2b17890a623b055b4db04348356e5b4da650d3268c3934c790d9a20d580debb556ea5d16ab78252c85285723)))
    (splitAt 137 (splitAt 85 (k 7 10 0xe708b3079093d269365850b3230ad4b359a0239b34eac30ad12bf6a4775f2c1fab3415e0dcb910d18a65a15ec45311c24472857890da98261f858511c53564502e4433260f88e624362d0b)
    (k 7 11 0xed72502396d9712f21c627790e793f7f2761a9c290106443c16478414e522be4c286c93ca417c9852c216d59a873cb82d0a6c5a377aa6e9f998db0d4e5ba1199029ca5e887b577962c4b))
    (splitAt 141 (k 6 11 0x6af84145d03e3e5e530def39ac088a5c6426e578f02922dae01f2888c342d53759cd07cb0b14ca452c32ac03d774a9c0d34aac818c342f860855d02f5e2d53e32c342c4b)
    (k 7 12 0x17906494bc4aba94658685da54e83586078e256735ebb55242b5427276a84b414eb21460d5c28a7ebab1431cd4292b746a58562929ac72acd406f59cd43ee4150b4da799060939e30f02562346a2be1e1380294b42f8763))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem doneRoot : Impossible (initR, initB) :=
  (splitAt 121 (splitAt 118 (splitAt 120 p0 (splitAt 135 p1 (splitAt 129 p2 (splitAt 141 p3 (splitAt 126 p4 p5))))) (splitAt 108 (splitAt 130 (splitAt 70 p6 p7) (splitAt 122 p8 (splitAt 126 p9 (splitAt 114 p10 p11)))) (splitAt 133 (splitAt 107 p12 (splitAt 119 p13 (splitAt 112 p14 (splitAt 115 p15 p16)))) (splitAt 128 (splitAt 120 p17 p18) (splitAt 103 (splitAt 125 p19 (splitAt 141 p20 (splitAt 69 p21 (splitAt 61 p22 p23)))) (splitAt 98 (splitAt 153 p24 (splitAt 173 p25 (splitAt 163 p26 (splitAt 148 p27 (splitAt 158 p28 p29))))) (splitAt 148 (splitAt 78 p30 p31) (splitAt 153 (splitAt 78 p32 p33) (splitAt 88 (splitAt 163 p34 p35) p36))))))))) (splitAt 125 (splitAt 103 (splitAt 116 p37 (splitAt 120 p38 (splitAt 119 p39 (splitAt 118 p40 p41)))) (splitAt 133 (splitAt 97 p42 (splitAt 81 p43 (splitAt 89 p44 (splitAt 101 p45 (splitAt 85 p46 p47))))) (splitAt 97 (splitAt 143 p48 (splitAt 63 p49 (splitAt 163 p50 (splitAt 53 p51 p52)))) (splitAt 115 (splitAt 143 p53 (splitAt 153 p54 (splitAt 63 p55 (splitAt 53 p56 (splitAt 163 p57 p58))))) (splitAt 91 (splitAt 118 p59 p60) (splitAt 127 (splitAt 89 p61 p62) (splitAt 139 p63 (splitAt 145 p64 (splitAt 79 p65 (splitAt 85 (splitAt 163 p66 (splitAt 175 p67 p68)) p69)))))))))) (splitAt 129 (splitAt 101 (splitAt 112 p70 p71) (splitAt 85 (splitAt 119 (splitAt 86 p72 (splitAt 81 p73 p74)) (splitAt 116 p75 (splitAt 115 p76 (splitAt 112 p77 (splitAt 118 p78 p79))))) (splitAt 77 (splitAt 115 (splitAt 133 p80 p81) (splitAt 91 p82 (splitAt 97 p83 (splitAt 112 p84 p85)))) (splitAt 97 (splitAt 133 p86 (splitAt 141 p87 (splitAt 149 p88 p89))) (splitAt 81 (splitAt 133 p90 p91) (splitAt 73 (splitAt 133 p92 (splitAt 141 p93 (splitAt 61 p94 (splitAt 53 p95 p96)))) p97)))))) (splitAt 101 (splitAt 115 (splitAt 118 p98 (splitAt 88 p99 (splitAt 78 p100 p101))) (splitAt 119 p102 (splitAt 127 (splitAt 120 p103 p104) p105))) (splitAt 133 (splitAt 115 (splitAt 89 p106 (splitAt 81 p107 (splitAt 77 p108 p109))) (splitAt 107 p110 (splitAt 119 (splitAt 73 p111 (splitAt 97 p112 (splitAt 81 p113 p114))) (splitAt 103 p115 (splitAt 112 p116 p117))))) (splitAt 115 (splitAt 141 (splitAt 97 p118 p119) (splitAt 145 p120 (splitAt 137 (splitAt 81 p121 (splitAt 77 p122 (splitAt 85 p123 p124))) p125))) (splitAt 119 (splitAt 97 (splitAt 157 p126 (splitAt 153 p127 (splitAt 137 p128 p129))) (splitAt 137 (splitAt 81 p130 p131) (splitAt 85 p132 p133))) (splitAt 127 (splitAt 97 (splitAt 141 p134 p135) (splitAt 89 (splitAt 141 p136 p137) (splitAt 85 (splitAt 137 p138 p139) p140))) (splitAt 107 (splitAt 137 p141 p142) p143)))))))))

end OMA.W315R2H2R2H2R9H1R9H2

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9.H2 :=
  OMA.W315R2H2R2H2R9H1R9H2.finish OMA.W315R2H2R2H2R9H1R9H2.doneRoot
