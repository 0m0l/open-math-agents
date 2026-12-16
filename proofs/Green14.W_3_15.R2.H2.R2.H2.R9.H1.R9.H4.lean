import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a2fa1ceb04884600ef7048eb69a9703c663a784/proofs/Green14.W_3_15.R2.H2.R2.H2.R9.H1.R9.H3.R9.H3.R9.H4.lean (via LTS Wiki)
/-!
# Green 14, W(3,15), branch R2.H2.R2.H2.R9.H1.R9.H4

Assume a coloring extending the seven prescribed cells has neither a red triple
nor a blue 15-term arithmetic progression. Two reds in a triple force the third
cell blue. Fourteen blues in a 15-term progression force the remaining cell red.
A cell forced to both colors rules out the entire branch.

The certificate adapts the cited bitset argument to this branch. Each lane uses
434 bits, leaving space for shifts of up to 216 cells between lanes. The split
tree has 65,330 explicit leaves before the last nine levels of automatic search.
The checker prefers cells in progressions with exactly two uncolored positions
and otherwise blue entries, then three uncolored positions. It breaks ties by
favoring bands near the middle of the interval. Any choice preserves coverage
because the search always checks both colors. The kernel checks the packed
subtrees independently, and `splitAt` combines them.
-/

namespace OMA.W315R2H2R2H2R9H1R9H4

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




end OMA.W315R2H2R2H2R9H1R9H4


namespace OMA.W315R2H2R2H2R9H1R9H4

def pc : Nat := 0xb121b327ab25a29e2dada9a0a72b34a5a1319c38989f51362f373aa3923e99799a359d6d33554094474c3d3b399745813c749085919b95428d50674d5f776b8b444154604a49626a83966c72893f8c638f5c7d888753936e567f574f787b4b70645e5b437c8486807a468e588a73484e7e825a52
def pn : Nat := 0x9eab29272538b39c2b92a9a5362dad3e79a79f519a3a319837a1a33c6d2f3399904055814c9d4a3b969442973d74398c45358d504447959b916e856072834188493f546a878b56866b784d936c4f5f77466289678a8f7c7d635c844b7f8e647b5e574380537a48705b7e82584e5a7352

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


def initR : Nat := 0x8100000000000000000000000000
def initB : Nat := 0x220240200000000000000000000000
private lemma finish (h : Impossible (initR, initB)) : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9.H4 := by
  intro c h102 h113 h104 h117 h105 h93 h111 noRed noBlue
  apply h c (not_goal216 noRed noBlue)
  constructor
  · intro x hx hbit
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 104 ∨ i.val = 111 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbit) with rfl | rfl
    · exact h104
    · exact h111
  · intro x hx hbit
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 117 ∨ i.val = 105 ∨ i.val = 93 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using hbit) with rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h113
    · exact h117
    · exact h105
    · exact h93
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p0 : Impossible (0xa008100020020000000000000000000, 0x220240200000000000000000000000) :=
  (splitAt 75 (k 4 6 0x1121c508795a35c38f594e3)
    (splitAt 95 (k 4 6 0x56d53d0695133d294bd76ad17e9c1b3)
    (splitAt 115 (k 5 8 0x1b36d9b3549aed9afa5a914d52b5fd16498668da29a7d2f773b719b57398638922a133)
    (k 7 12 0xe950f7992d6cb203b58bce7cb4ceaf30d9b511eebf74a3449b2d66a000e4fa921a7a9053e3132a493d6a364a1864e532443226e9349b392497a6547ad472a358bd332699d249a44366d434f46bd029592d92ecb1c991524f21e53))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p1 : Impossible (0xa008100020000000000000000000000, 0x220240200020000000000000000000) :=
  (splitAt 109 (k 5 9 0xf953f2e1ee4a0ab2da57d100e15840d132e55821764b270b21d97eda23628c6b)
    (splitAt 141 (k 6 12 0x1939b4cba4af129f9a404c10344e1c08f97c80d474582bde835a569d729241181a20332026d5c6796cbf5b74da28f3383020d6c9f0cb5ca265ca93db88109a8d668092c2eeb)
    (splitAt 69 (k 7 10 0x25a57b28032e045704ca00114ae9c31b4abc004522651639f3a0d5f123812a1c32d95c7900dabd4ea48b06192c9400bafb6f6d6ac7bc285c8bb5510f2d7609970ca171e0d2cbc7cb50b8d77264cc6b)
    (splitAt 61 (splitAt 165 (k 6 8 0x1d9cca891cab268980e9285e068a67ea657a48e526781a335d43956f25e580dab49a49c3c99e2d58f2eb)
    (k 6 10 0x68f0af0581a4d1e5d7ab4c12e1765cb4cfcb658f36ad26a0d2270b971e6358257dd7a5a624996c8c16064910036ae5585d72a3472e35933))
    (splitAt 149 (splitAt 53 (k 5 9 0xb07ba127c30dc27899701abc4cf2aa2c9375f2b906b)
    (k 6 9 0x440f644c8d5d496cb4cbc9197732f4c6807e5d2d1e3454c97095dd1365e74035dd1175b601552d163455f55afc5079dc835dab7105d645b2ba5b9c0257200c19f73))
    (splitAt 53 (k 7 10 0x56dba72b14915649339940c16c996c8f10e19701ab24dd6035c9cb243cd4835cedc4afa21973b606936e9d2c032a2d97c32b7073e391c024b1c8070cb6acb6b930a5485935775e93)
    (k 5 8 0x49b443280936e9b0d42f2780654596dc2badd3224f1500c4c1b3fcb953222dab)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p2 : Impossible (0x800002008900020000000000000000000000, 0x8220240200000000000000000000000) :=
  (splitAt 85 (k 5 8 0x3b3a991def4d9fcd4c5680c78bd29d01170afdcd6cd30519f3)
    (k 7 13 0x738dc73833207eb0f63907e9473ce66d5f336d76fb68b5132448fcda9c2997e3533e6c9fca8d01b32263931f9f2fa4062ab7db0186374e6d4263241c1a0306ce2bc48edf18ed3e37364a0fe88b85c89c649336a0f3))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p3 : Impossible (0x8800002008100020000000000000000000000, 0x8220a40200000000000000000000000) :=
  (splitAt 85 (k 4 6 0x192fde5361071cd5abc048b0a3)
    (splitAt 141 (k 4 5 0x187d9ccf3048ea7226ebe7cd21d0b)
    (splitAt 109 (k 3 4 0xa6a14a75bb536b)
    (splitAt 149 (k 2 2 0x23204)
    (splitAt 125 (k 5 7 0x2320e2837e60f13fb489a8ed7b8d95d3fa5b186d958edab)
    (k 6 8 0x1c8e70f7081cc8898e446db5c2364424811d573375679b5c3adda847abb7aa98a0fc811d577bb861c3dc33cc153913054e2374b8b1b5b53))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p4 : Impossible (0x800002008100020000000000000000000000, 0x8000008220a40200000000000000000000000) :=
  (splitAt 137 (splitAt 141 (k 5 9 0x7da87a8b2da7da8c0c89a291761922af5da76b59a0a0ce3)
    (splitAt 69 (k 6 9 0x3b68f1b691087163b0c8871acfd6c31148bb0b91e38d72fc11deed73671cbf2008ea691398e36a7697e7108b8f11601166b4476bb)
    (splitAt 109 (k 4 6 0x1db546d511329a3cd2dc58)
    (splitAt 157 (k 5 11 0xe5bb5cc049862f5443917afae59311a2e573a55116ab6c7c971eadb3)
    (splitAt 125 (k 6 11 0x1535f965ac1cfd315a8d5c8044e53f56422fbcd6680fa22f0ce1688237eac8bcdf823056efe3e9d28322e53f529b26e3)
    (k 6 12 0xe9ea45f047d89a64b5cd7267c861f93a5c65b4440e96d07e409c89c0af92836afd3b5dae5ce6b683f6b5f92311deeeabedbbb62879a5d85cc011f6db1b36cb69f823bdda73))))))
    (splitAt 77 (splitAt 75 (k 4 8 0x4edf2861d143b770ca61e883)
    (k 7 12 0x1172b86d8e1306f72a0436f07858513fda25ae706d1176e85038db44da69972cd172be970cd735344fa240226d9dafa7a4c4d161bae504379163bd4c51882bbd4ea486ac65bf523ca62a7cc151589952c988e76b121927564cd3e6e9b26e3))
    (splitAt 157 (k 6 13 0x2a6f135639b5dad7e1b152e36b61434542ef5d51cdbf0011528a45b0e16cba2916e332c76f3042e6c68b5c6031dafc6103)
    (splitAt 167 (k 6 10 0xd571b63a5ae7bdac1a6b8c69eab0da63b5c8c2c74369ac410e36c6d37cfb21f1c603c693fb441ac2c7031da4a677620d069b149a8d8e7ab64ccb)
    (splitAt 177 (k 6 11 0x109d1dba12e6d74a5c2e539e33d58aeecd09f6a90d9d0db2d98a1f3766ad10d980e92c10ed9b278bb7c61b149997cb58481bd03)
    (k 7 10 0x6cc71c6c344dc9c00e9224e344f7adb2ec61d2d71997ab44f8e6cd8e796d972de6c72c8e3d9ac3a1b64d8a5d03f2390371a845b758c7cc80e89daf5c6eb3ecb930a5ae3c668b63934e877bd61adef7b1c9a625f73))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p5 : Impossible (0x8000102008100020000000000000000000000, 0x800008220240200000000000000000000000) :=
  (splitAt 85 (k 6 13 0x2b267652e10dd647e5a913ff8bc6194c9ae0edfe743e292769364d39884a4dd669f9927c8ce834680355247411cd01178a3)
    (splitAt 125 (k 5 9 0x565d6af26bcbac9b24bbf1f6b5680d202428feb8c954b3)
    (splitAt 149 (k 5 8 0x6904d998055671635c46c9f0388010f1202cb45ac79d25823)
    (splitAt 141 (k 5 9 0x4280554e42cbefb1ccf86af1ab44d8864749da0d913)
    (splitAt 77 (k 4 5 0xdda2746eb87c9d6d8efac89d7f4897b9ab)
    (k 6 8 0x2a45daa124247d68fdf2523cb475361ab54cd3d4f333a78964af14769b2e7234c55a8467cd147ef46c7cce682116b1f090fad16d8c89b53))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p6 : Impossible (0x102008100020000000000000000000000, 0x8800008220240200000000000000000000000) :=
  (splitAt 127 (k 6 10 0x1bb412510ff04a8011a86cd1da610128713c4ed04b08ab01ad4abc549b8cfd329a03294e79b251c5b53d490e83f3)
    (splitAt 137 (splitAt 159 (k 5 9 0x2dd4d06c8847c4911926cc699ad42d56cb500b41fa8a67c6a12d71af3)
    (splitAt 139 (k 5 8 0x937eaaf8e112d6933f9a49004caca73f2cd6d700874e13594e709b23a7f5e93)
    (splitAt 151 (k 6 8 0x68da4ce9a8db2c50d28b6d9e1b5c42655bedd9a27c2e83ed0034f89f6dba3ac6f1c6a2f38468d5d566ba1ab5799b3)
    (k 7 11 0x22bdd16f1efce334595498c325ab42af8889aeefcf07ba9624e6e36c783499af355cc89281a3539a55a6cbce1f5a43a2c04cd9913046bd9152d712c78f1244ad3a6cfcf3340856406bcf54e8e96f87200858d938cc99fd3))))
    (splitAt 107 (k 6 10 0x448bda485b38ce128a0cbc04b8b6789a0d51f42402266ce961d4af312f15e213b4c1d086cd49ea511ce333a7a91ce334e755a97660aec21646cf4b)
    (splitAt 157 (k 6 10 0x2d2047e12db04fb49adfa72c1084c084cd12bcb4bf38a35a44dc9da44f8dbc795fc45e213078f04cb7e6a4c32e2df4b2c737a54406648c0c899b3)
    (splitAt 77 (k 6 9 0x35ae4d4c708baaa166b719a93a52243775439174af5cc9d8e355119330c86d266852dd92c5f42795327ea0644cd9a4d35b8ddc9ca7e8e994ec84c1c930886cf4b)
    (splitAt 177 (k 6 10 0x17b71875ed73ac7375767a7ccd76f1c22fccb4c0a18cca6da4450c6714d49aaa1609e6e85a4c983913521b3)
    (k 6 10 0xc476e91104bccb02ad26e95a4d9c0c76ecdd2c138dd498ed838ed12c7695644d269b10b0cb12c4d7c6297b5ecd29719e969350bee777b)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p7 : Impossible (0x2009100020000000000000000000000, 0x800108220240200000000000000000000000) :=
  (splitAt 122 (splitAt 130 (k 6 12 0xd689125cfae7538ba91b559b31daec73f5390f31daec3adac768275b5643556830331db631da34eebfa6c0d3f9b4d1af34ed2b5dab84c8d367b4e8b)
    (k 6 9 0x76a2478e4d5586848a6c7e623cc15e655b4d5da6c6e6e002cd7e665d3201d769d6135620f6b61a240a6c11a35cc844b4db982da6b9a4d5a624036c82b70699120dab))
    (splitAt 130 (splitAt 107 (k 5 8 0x13227af00e3b7c6d36a8869903906ac76f9c8213)
    (k 7 11 0xed1aee5e0835e3b68876d12134ca16d5e759b24e5c668f6a1a7234cd5308ac1cb96aad443aac76895134df3af2a876b53bdab5ea3096e34d909fe72ca2f69aa6ef29049008d11a71ab4ca1603))
    (splitAt 126 (k 5 9 0x273caf42bda6d9097cad5c8c143254ec9d955f2bb2ebe5b5cda2b3ce80cb)
    (splitAt 132 (k 5 8 0x656a00025e5e5b76842f109f6b2d33e46d3427e372)
    (k 6 12 0x889ed7ed39502134255727136eaa876d728886b8ccf05aaeb355990aac69c66b94467e13c6aad7a646b8842b2680068d50072c09a0dda4290b9aaee92b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p8 : Impossible (0x2008180020000000000000000000000, 0x800108221240200000000000000000000000) :=
  (splitAt 77 (splitAt 115 (k 5 11 0x266a65aac760a2bb9ced7d098add76c8f29cad93d0c48da6215096cf33e764)
    (k 6 10 0x537293cdab499273b595e1366acc093b4a8c91ae64b2f2d96d979e74591ede6e52c921947f433ccf9b8dd69ad22e85ecd6a4d36b15e9f328a4c57a45ca6e536ac55d6d46f1845cd9b13))
    (splitAt 92 (k 6 10 0x32806e2b705932590d971f3d092dd5b9c8e723b699cd11509d138d28fcd1eb9ca77426198e5583177be4153ab44a10e472dcfa8e9b2f549305ef419f3)
    (splitAt 82 (k 7 11 0xcdb4a04a2e76d28128b1a3e74a046a6c9c21a26699226129cd9f654f4111ac2e399a4d8a4958e681554857bf178a342db6d865ebe4186277358925828331deb11b2758a9538dc6d17e5d91ab)
    (splitAt 72 (k 7 11 0x41a535098653638846c51b8d3629d85178bf2391936e84a31ae1b23edda79c7691146f442639f39332553a1655b676f856855d0f56c0df0b70eb752a31baa82a7a70eabdef42ad69eaf853870686cdab)
    (splitAt 62 (k 7 13 0x76693fd40673126ed1b31992489e3c4878e7654685b8dc2fd20b14da9444cc769f0e88997ea51a25820e3835b27696690a4dea8f7da1aa2066aa045034e86b3566991599055addfab94b1722e754420c64b4ef7164dab)
    (k 6 10 0x796e0cd40dc3e6b3559c3841cca3238d7ac69d5aa4868b6c94af7993fa7db3972d85118f1a2c4f9d919585118db9b2e72481c35b646e6b3559b290cd3743))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p9 : Impossible (0x80000000002008104020000000000000000000000, 0x8001082212c0200000000000000000000000) :=
  (splitAt 122 (k 6 11 0x30de2154cd86453eff225aaf19d2a204f4b6a93708de36ee4dabaf1471aa28b1a0662aa7202076ed763)
    (k 6 11 0xbf5ca57c8e1a2457a2aeab64e1364af51d900d53899276440e35ef4085e28ab8ca168d978a026e35094b50b158ac46170399a0cda208a8ec9086b))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p10 : Impossible (0x2008104020000000000000000000000, 0x800008001082212c0200000000000000000000000) :=
  (splitAt 173 (splitAt 77 (k 4 6 0x2e44f43072c4dc4e4e823)
    (splitAt 82 (k 5 9 0xb9ea5eecb23ab0b026a6445e84a35ebb0558aa8e101b64ecb)
    (splitAt 112 (k 5 9 0xadc5eed7e91edb22072e3484ed385aa4419c09aa6368f752693de84e2908ab)
    (k 7 10 0x32546a5860bf52455b295e1c51644310228c2635b2d97eaa5adcc96d26cdaec6b9364235eafdfe4d58ee6dae24b56e98d033c26cbe0cf4b247bcc593c448b93180db26dce29d0c97c61e3b546c072c06b7daa076a85a7432492589a50cf195723))))
    (splitAt 148 (splitAt 83 (k 3 5 0x157bc85908)
    (splitAt 73 (k 6 12 0x2db3406e8449a234b69e16aa70d91c06f0cf301a3ce2813234bd508dab86d71f2a87254d4e3844e93ad547b810c92044d0b)
    (k 7 10 0x36d93ec854d53e74b6452d42c989c3e00da388b7def3f4a130b6909863811a236ac95af6a550d1333a603706d163b549abb5d15d34ce9392698e499d275a947a162369352b53957a08d51af3840992d72644fcb)))
    (splitAt 158 (splitAt 83 (k 4 5 0x2347460639fbdef9180)
    (splitAt 73 (k 6 14 0x1541a6caaf08b69b10b22f19c21da859a4a9452e163b50b22714cd26de383b50b066aa0434e17d4c069298b21aa8de0d8a7543a70d499b243e61b4ef366d5838a8b291ed3)
    (k 6 10 0xd5b2fe992cf83b49854e9682c7326270f8697200da188b7def3c4d91805c2401a6e7244991ea888af559d3249824c8ea854c00fcb)))
    (splitAt 83 (k 4 6 0x724296870b71d4a9eb91e24af8180)
    (splitAt 73 (k 6 9 0xc4b6c262bb22ae1abca68d684dc6d50d6160368639b4fe0d6a7737daa0af7ac3944992a366d59a5af426152768f706ce54d844d0b)
    (k 6 10 0x1abab64db6c967c252a64ad483606543b74a86354b5d639d2d42d39393e783bde6034d94a4ccd35585a1093a7b8861d08d11b562bb4ce9b2b2a0f0bc024c8d16ab652bd4436580fcb))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p11 : Impossible (0x10000002008100020000000000000000000000, 0x8001082212c4200000000000000000000000) :=
  (splitAt 83 (k 7 11 0xab649447255e15fc5a0d93c64cb001cd06af14bbf2d241abd5b27698e7858ed7be4f74c94579e100d47a3672bccd2a4b4b56a3edaa46bc9823d580d7cb294d974c6879e6de616d6ae8ba1a340946b080865a2a8018d3)
    (splitAt 88 (k 6 10 0x1e545a78b65a195f39c2f47878b06d3431a7d5b4d7a3efe4e99cc0c8bb2225ebab0e689250207365a498eac889f2e8663070865d97aa1ab3)
    (splitAt 73 (splitAt 109 (k 4 6 0x1db65508042274b69a1e9739a4eb550e8b)
    (splitAt 95 (k 4 6 0x19adca1acb235600e7307aa2183755463)
    (splitAt 53 (k 6 11 0xa9bf4aa2dafc5035b514949d1a00d526d304a13e66935a955443534cd32aa4ee9a314b1af4435c784e4464840ea9ab45b21d997a65ab8ba062eb)
    (splitAt 39 (k 6 9 0x8dc3d06ba9b3a293a6407ab55a8ef6d1cf26c42c46e16fcdd6a14a539ca5c1f3aad51cd166cdab)
    (k 6 11 0x3ed0187f124d5e0d0dbd0c8690d126ca07aaeae572f91a8d172ebc7536719a250a2cd38542e94982d9a51cd37585bf3448ba934be8bdc46a9e8516fc75a3cd9b565db)))))
    (k 7 13 0x11b4388357985da6878975814574ecd93258add373a5726d2e46b52674c55d606c93af25d2d0e2d9341b9806add4402d7bf8b15ba92c16b1006cb7541b9d9311b74edc55b9ca588038ae36e10edd26a9cd174302473))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p12 : Impossible (0x2008100020000000000000000000000, 0x108001082212c4200000000000000000000000) :=
  (splitAt 88 (splitAt 163 (splitAt 130 (k 5 8 0x437aa8e9942f5405515fd495b4cd34b5f975d5213)
    (k 7 12 0xe94a81b5fcea93242e84d9422f374a17a2dea446d32bf8bb4f53f06992dc5b5465b4cd2fceb6d5e00098735c80da26b9da6437a86913d4ac726fcd321de8b765f981365f18474bdeaccc15743))
    (splitAt 78 (k 6 11 0x2ed3e28d2a27218bb48778ce33070c9977584de6ab45b45d933743ce325435ba63988d02674ed554ab24d9ca49d713587f5d2685aa1206eb84ee86803cb)
    (k 6 10 0x3a96da381338fce36c6dcad4000686558268711ede3e861389bc465b0c469f711a45f9557d495f07aa2532f39e54a6c8030e66b4aa8fc41c60ca65ab3)))
    (splitAt 82 (k 4 7 0x12b2a042a7e64a41abb52a8e76a54a3)
    (splitAt 72 (k 5 7 0x337383456180490f55cbab066ab1c934fe9eb)
    (k 7 10 0x32c97659231dc37321af440723b648431ac8695669b19ac759bc590df1d2df07b5b9bd6ea54f7a0d61f918f12f44364bfcbb321dd619923033aad6e2b3e2214ac129128de24269f13d665ce448085589426678c99c39da40bb908703))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p13 : Impossible (0x4000a100020000000000000000000000, 0x2220240200000000000000000000000) :=
  (splitAt 87 (splitAt 123 (k 4 8 0x49a87a1389ca4cf5297e565b7691922725e0)
    (k 7 12 0x133f7ade1993f9f2a6b55b1aaa862f1317d960e550963fe21aa932b3582133c10b707d31097c5a5fe556cb50845be18270d931635b2544df93648496b3cbd76e60c9320488bb16934488bfd64912faa2d0b))
    (splitAt 72 (splitAt 123 (k 4 6 0xd6ad697295e3ced509a648834a3)
    (splitAt 132 (k 3 4 0x567f9cae5e0)
    (splitAt 78 (k 5 11 0x13962725a9af386d76373e1b81eb855a81f2bd1cdaa782684b4a)
    (k 6 11 0xb545e995046bb3548d7937ca6f9ce9ec5a2e5e069b63b1dde66fc0c56326851c5818ddb37526c5caa5895af423e5785ae56f9e6bc0e524c86d71425094059b434cbae97b414f1c33))))
    (splitAt 77 (k 7 13 0x146c31c2a913a24cb89e450ad226435ebbd116d5a2bd0648944e1a9bb1b8a35588c5ed74ad36ca28850d162679566ab501933cc33ebd2ca6e92e4ce54c4f32b4458d70bd124c9b2916400b)
    (splitAt 112 (k 5 9 0x10b979e6c98a706132babbca1ffc9cc1301a05b4dc1ad18e726705ea62ff80ab58281643)
    (splitAt 62 (k 6 10 0xad85cbb59226016b9c1e271204266cbd92c4b050c66c97d792cd7a22c8750cd438e4c9c5a3642598dab3c9908751859ae7ae5bba52116b22c086b)
    (k 7 10 0x1a69e27595a348164cd1ea12f016da269b5c1e0534526e398ac1a225e9779da0f702c924006ede447618ea6e6649ba990c645810d7ca435cb01aec4ce96d714991242f66b92658b021e663ac9240b32655a33))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p14 : Impossible (0x800a100020000000000000000000000, 0x42220240200000000000000000000000) :=
  (splitAt 86 (k 6 12 0x43579abe54757d13acd9196c9694253891ea7870ad215574592dad35a4099a134ac1646bac821b14635c2f2d7e49fa94703)
    (splitAt 128 (k 6 9 0x3503c646f2a72c76b9001bd460af5a781168277cd07c06bf14ab9ad2cb8dafcd3d94d9851494743)
    (splitAt 79 (k 7 11 0x1297a251a5a00c124a035ad9586e1eb404aae32b4c3c6bb4adf0321c646f8054e5b257964212695e145a02216ca3ce860baa24dbfe62348ec3406e585d640e41c979fa7a847c26098db432a1da35bd6a3)
    (splitAt 65 (splitAt 130 (k 5 9 0x6670f2daf5f67c8b6d0cd6ad2f20654d99a516352cc172e4f53d755b)
    (k 7 14 0xe91cab759ab4919801d2d91e50012635ac06d9e85e7f516d1154de9135cfd4dce0011b21421b8595011eba1823587ad210091981b24ab72e540eca65c0bce13d50d960e04dd7586c260d643))
    (splitAt 72 (splitAt 130 (k 5 8 0xf91e136c6e69f3bd526cd387f53ccf87a226cb63)
    (k 7 12 0xe63255b9528d11e6419a6334953974a65f42b532fd96647a01b0d7af63406f5e08785c64caa88e44840a02cb04ab94d5003095be48a06b58e6559688c16cb32dc9073e722cc9ca43b5b87953d743))
    (k 7 12 0x53442161e19aa23ad619aa23d2bd6a325425da3ce866a0032273278dc9d5eb050fb211a45c33e268b930d2be862348fca45ad71942722bd2832647200630ba0b4234896a36ad257008754c9485508d22e19933))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p15 : Impossible (0x10400a100020000000000000000000000, 0x4a220240200000000000000000000000) :=
  (splitAt 150 (k 5 11 0x1ca856fc3aa1ea7adf689e28c60af445b5e9b586b5614ef69318685352521b3)
    (k 7 12 0x1a9ad6bd4aaf0572dc2ac97eaed6bf1f6e9e55bd62385a9b4cfc14b0a30da0fb56cae3ab8167499b38acd6bde5932ea7a12e3698f4f055ae24d5f644f7a52d86ea8966cecb01aa505e36bdfd7f0d9acd9b2d16c76851ef127e6a3))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p16 : Impossible (0x400a100020000000000000000000000, 0x14a220240200000000000000000000000) :=
  (splitAt 142 (splitAt 150 (k 4 9 0x399fbc8aa9e887d56b52894633da638b)
    (splitAt 138 (k 5 8 0x4a235c9c48da2d0bd51e68dad31812836736cb)
    (k 7 12 0x3330c1752eae26c929be3b4bb7b4d1b47db0d863eaa8d80da3fb3214e3c367358ad9a0ae6cd2f91d7a2085ce4799a64ec370808d434439aa0df13acc9746c371546cd2d56cef23dcd9aa5b2a4f86fcc76e92900d52c2d0932c7a66c63596d6aecb)))
    (splitAt 79 (k 7 12 0x29586d1e93608e965d45e169951ea813b4fd51eb5a164b5a934850a8b21bc4e4f52c1e614f3282168136863b259b47a1f64b58d7a9ca3f20839f2d948be1135ea46235ca03d10d145cb7a80d9f2cc6d5bed0aed5ab37b928d95c597ab6fac410799b3)
    (splitAt 72 (k 7 12 0xd90a24d33f173630da0c4c7e6d5ba529a3789bed9ad1e2efc5a785e8dd1ae7f9166d5264a5e8d56755016b2daa4143608d5ad2b65f18b6b98281fc2d3057a4acab2db59d2c286c5285bcb4a969b563b5aac6a3)
    (splitAt 65 (splitAt 163 (k 5 9 0x2653255a84cad687a6d0a66a35fed65467a4d2fb2ab54863b10b976ab5c3add3895359b3)
    (k 6 9 0x132a443c6986ad0534c8d0ad1e7a4d2d26ad79ab55acd98ed2aa530b4db241cb9c8d317a352a6bb552085ac9996d7db45933e5a91ab4c9b31dab435a3d4b5e696829f13))
    (splitAt 58 (k 6 10 0xb5652ad68283deb2a335b0411866286457eaad685b2bf168d7b2f4e0cb42cb2fdc464cfb2bb47b8831b27c8cef5f13)
    (k 6 9 0x2b315d66bd4a4c6659a4d429ed3bc882265d88df2457a22dabd58a21e0a237634dabc87ab5445fe48ecb788c7d4cb494b980e7294676e7e389c33))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p17 : Impossible (0x100a100020000000000000000000000, 0x4e220240200000000000000000000000) :=
  (splitAt 86 (k 5 10 0xec8d70902459938015ea62aacaadebabeb59a94026b24bd38ba9b863)
    (splitAt 94 (k 6 10 0x3d323544b556ac54dbe92935157e99cc8d4659157a31cd7d216193027864c03305918d619a5ac58666b74f95779489fc545bd18f6b)
    (splitAt 106 (k 5 9 0x224a45ddf2079ce13aae0637cfd761967357f03188de0dcd6699c480783)
    (splitAt 78 (k 6 9 0xd4cd6a6694bcbacc37b0ecd96b4d566d12b5ca500eb6b5373c2e36a53e52fc2c86436b9d421be5d501cabaac55ea7e56b55bd35cd1e69ae6dcd6b)
    (splitAt 90 (k 6 9 0x353d45c91a9764928e269764aec6a8c2fd9c21779025be70b01c644fc20aa130b7a76a84a3098f34d8deb)
    (k 6 10 0xf915c1ce54995798311b29ce729c26495e6b5ae5aac9e97a2e7d756f9852ae47637ab8625ca5881bc960b252c8f861603))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p18 : Impossible (0x1000a100020000000000000000000000, 0x4f220240200000000000000000000000) :=
  (splitAt 106 (k 5 9 0x3291d58ca6305c155c2d832f82a4f285d6b1ac14ab)
    (splitAt 130 (k 5 8 0x26ab6886ae448872b2301f2532b5e562a247ad94ab)
    (splitAt 90 (k 6 10 0x61b3415c56a16a484549658b5a4d2a68f52f0bbca91b3698280e0f9aae02f334aa64ed9fae8bd4a134cb646bf2dd287a90646baae36a90d40d6b)
    (splitAt 86 (k 5 8 0x2b68d4001593065aa8004b34ed3d4c9e8f1512d72841ad6b)
    (k 6 10 0xb3455eb59af7956c1265bacd96aa6334abf5432d45b74b2956acc46ed311ba996f45a1e6c6c8d6aa65b5ad665d7a33e8d2533996d7267e0ac5e6b5d65c5565e3d09603)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p19 : Impossible (0x10000a100020000000000000000000000, 0x5f220240200000000000000000000000) :=
  (splitAt 112 (k 3 3 0x432aa10b)
    (splitAt 125 (k 6 10 0x29412a5e66b568d7b0d7e0d6c34abc2c1a0f835cc08b58af51ae572b4c60bd40312e32ade3237890935531aa931496855f1769b635e535fb8d6a3)
    (k 7 11 0xabc32956a70ed20af77e6160d07eb8b5f24d768c7c5b0dda5a0579a8dabc4b903c4d5f24c297890a353f30579ad0960ad2b7e0cb238449ef65cac49f54a892d18c6b6512e827357bd18f8fd5ea7a5e00cab)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p20 : Impossible (0xa100020000000000000000000000, 0x15f220240200000000000000000000000) :=
  (splitAt 127 (splitAt 112 (k 5 10 0x8c95ec350be511fa8ab69d2e176b68311d08b5a2b594a3)
    (splitAt 116 (k 6 8 0xc8121562c191d42a43b1ae4ab0f5c896634108139345f12d55f9ae509ca24a32adcb)
    (k 6 10 0xe1ab4fb5ca0bad02f0a2d8699d32845ac47859ad73e32b5d8b9b545cf25be16d13f1cbbccb18b42d466b5abed29246933d9b0f972cfaa2e5689b4a3d08b788cab)))
    (splitAt 125 (splitAt 130 (k 7 11 0x395eb26cdee5e4c563b938a9539f79f2d32d45555bebbcb1725cac9e8f809904f529329655cb32ca9ebc7e166a96b9cb17696be039795da4aa9578a5eaad66b7b2bcca9cb35abc2a62c4b)
    (splitAt 134 (k 6 10 0x595e155ad19a55af046ed6536d6d1704cc6aad5a96beab016981da673e32adcb5cf10a8cfc01e04362cf241c9b91972f1d2c664fe36e573cc8139ae32552368f5a7192a1e74196b)
    (splitAt 138 (k 5 8 0x5593f005561001f288dcad33e55403729af8b134799d86d1ee007895a397694278cab)
    (k 6 8 0xcca1704f8720265963feabbb0d61a0431b9655ea48ee46015cf0094c168b57386ad007ca675a3965589769abcc972e40abdd69c65794d8494b2af8b))))
    (splitAt 115 (k 6 11 0x3503d28936fe48972168b243b354039aeb2b589826d7850554bfae169268b956ae4eb95cb57558072ef2d5c2c6a3)
    (k 6 9 0x1d95591c065f0559e786ca8c966b959a896d5e66696b4b659cd56ab37ad00cab6b856a0ecaa7c26512e475913eb2a3c2456b01853))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p21 : Impossible (0x88008100020000000000000000000000, 0x2222240200000000000000000000000) :=
  (splitAt 145 (splitAt 149 (k 5 9 0xc60112d8fb796901a6c109b90a6db269e7e5ae634e561956bb75934a8dc42cd8ef4b)
    (splitAt 141 (k 5 9 0x465164a9366aa129c9f0f0a973f8412543a4dcfe9322c950e69f2a92eb)
    (k 7 11 0x66bd082cc527691762ebc6a358b54b8c15d647e75125eac9dd78987166a892d164a1b5d91324d26d76d5dd273041f12335a1c4d14038cac3889d5067c4872b0e4d33c9af130e11345b5c6ac32b450e6d59f3)))
    (splitAt 141 (splitAt 75 (k 4 8 0x6a6332b6ea99fd78c728450e351b25a0)
    (k 7 13 0x6b6be2cb49b87da28d2693109c649b87069ead0da29d0847bb9fdada2cfc9043527cde68be3cbd4f0dc6ad11b4ce73813991eed6a3830e653afd826498681dc372cb24b861b0249c60f68a324b842729eafbd38e069833))
    (splitAt 149 (splitAt 115 (k 6 9 0x1d9a6f81d69997ef59da2db7345f9e3c3e36d7255f974f96e1efc226d5bede5ae616fb7950516c69a13)
    (k 7 14 0x1248a971d3da9c8540cc92dcf0808ba5b9d8d3449044dcec120ce36d706865e7cc8d1820c8b42773d63ee7a037dbe3b2c1203b387a52118f8165fb9c64e9302cbb7db1b6b885da91c2cf959bc278d17bba71c9913))
    (splitAt 101 (k 5 11 0x1e788b45214d1145950ad4084f96101a05af4aa6a9088e4ed68e4465781ab)
    (k 6 10 0x8b6c8269277256e2071f49caae3245df98dcf9dae44d9088c880500d08bdaed39fa50bd90805b6b8899f3afe911e546c94d311864321ce5395c922c908b5d913aadab)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p22 : Impossible (0x80008100030000000000000000000000, 0xa222240200000000000000000000000) :=
  (splitAt 78 (splitAt 126 (k 6 9 0x35cb94d29bb5b5619dbc6844267a91e6234068d332627e8fbd5116ec5ad97a35de9d8c5ae5568f376413)
    (splitAt 153 (k 5 8 0xa69a91e441a64994bb3653bd39ed6eab4243cde6931d823850272897a9f2a2aa5ad0b)
    (splitAt 135 (k 6 11 0x4da9caae9af7d1493b2a8876d93639259c2446cf3ecd531311b3dfb8ec22e48e9b2d531762d16bcd9e724ec41ba5749cfcb)
    (k 6 10 0xcbd1eed48936689421e3502d7262344eab5d99906945b24daadaa11bf5a2d62d943b8936706c4ee9e6fd1179cc96b904e19622710b3ad97a8429ae476683469d244a86a56b42fcb))))
    (splitAt 84 (k 6 10 0x189560026fe7213418cb2803896b364b8951f09ae4494eabb7a10f28608737add70021cc698251355c234c26c3)
    (splitAt 66 (k 6 13 0x66ca709bd51c66c2dd613ce78ca5ad954ecbe3e26cb9655d8d2ec3373983f595d2c91b8f587319b60fbb2e2a260cd0e795248df08190e196c3)
    (splitAt 69 (splitAt 126 (k 5 8 0x2dacbb6f41bf595a25435e1cc988358b89bb78944dfacad6b)
    (k 7 15 0x3c58789b82874344b1699557c20d3a12b7c603296be53551959e78b65019565dd2da4c7155442776190768f289479ce112f55bb8658957f53caa9801a6734cbb73a924cad06a0d966eab4fe81325cab06f5873))
    (splitAt 75 (k 7 10 0x4f9e15ebcace2cd2afd53cf943b606735ac769310bce7b7eb2b85eb2ad5757cbe84b39cad1a7a93279e5411be54ae4e49e564ae459b43027d0edc1bd61ce9249ca0e35341aece16d56c9fef04266c3)
    (k 5 7 0x639dd56f958926a9005ce86c91b9d2586324fcbeb))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p23 : Impossible (0x80108100020000000000000000000000, 0xa222240210000000000000000000000) :=
  (splitAt 103 (splitAt 125 (k 5 8 0x2320465ae7e3b2e32bc1ad72c4b5c8918a1a8)
    (k 7 10 0x131b7b52920a79226ecf944fb2f3284e36e9ee0eb6b26639a48978ca519e509a8db1b59b31daa755426eb6cee089b5b56b926653ed755a61ce92b5d466ec54003bcf9728d3765b65e930f9ace558650263a0d8ed65c258f3))
    (splitAt 98 (k 6 10 0xab20c2afd7c930f582b733cbf730ca55c0c4691e24a57be12acad80948dc639618b559fe64b864b44b68d88463f18e5ea4eabd5b66a8c603)
    (splitAt 83 (k 7 14 0x3b7ae5a9c65f8e4c1f0b912e2231c924c3363b65edb304f9aa98c7982b4d1e6d00c7225b5e33666b769e765518a91d5943a9b345cb563cc2cc0934d701cd69ae538d4e4981eeecd54c3b75cf8cd9c13)
    (k 6 11 0xcb9527567289315ca36e24e04305aec701cc92001f1dad4cd974315a8fce478036ba224f801c4f0b5cb6789d1612ef6bb0398ed42f38084c27cb04916ecc1202ab82663))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p24 : Impossible (0x480008100020000000000000000000000, 0xa322240210000000000000000000000) :=
  (splitAt 128 (splitAt 125 (k 6 10 0x1aa4429ad4dfbeaa97366eb71b9259735259c8d2e6e5bb4f9c1a86cfafca8b49ad4e4813e199a4dc13)
    (k 6 12 0x1556f75b49969b5d27492274ef8cea806b53827abd56500f241c764684006ec47aa06d4d112eced3557e7cb569d0d1e1bd581315bc3367c915a00410ec969f8cbb))
    (splitAt 98 (k 6 9 0x4ab96af923cd06b527391b2595b4b96ada9aaed2e5abaae46e54e429659ad5a0950cd98a890924329b4984f7e60f5649f05344bca2ad0b)
    (splitAt 103 (k 6 11 0x3608b9123eeeaf7893b31e6b929ab40ee25b49ce9225b555b5679a3f4b6878e46a65d9e693eb40ae843666b55a4e6b4ab2b29b0412e132cd0b)
    (splitAt 83 (k 6 10 0x2ab9775acbb6fb6356391e66ca4d27daf422d683572d58f0d8b4e736bf4ef5fdda6bda9bb1f6f551cd9c13)
    (k 7 13 0x1d9200dc9647aa55650b4a84795b2f5084b25939092eea5476a16d41cc94550fa2cf2dcf003a9a1016d562b74e32dacb90bb71868c0d97b9799083819bc5c0f0abfc425a1500fcb11ae18406bc76b2e0a6235c2165cd6b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p25 : Impossible (0x20080008100020000000000000000000000, 0x40a322240210000000000000000000000) :=
  (splitAt 103 (k 6 10 0xcbd261b006b8c3fd7e1a66aaac34263343b9133c871ab931970f311a77bcd4e1b2c6e089b5aad1c08779ac973638e14480844d0b)
    (splitAt 128 (splitAt 112 (k 4 5 0x42d13bed21ad22b7a13)
    (splitAt 82 (k 5 8 0x2ad9e3420ca42c86855b1c8d36908d9a26c883d3ca)
    (k 7 11 0x8d423d048090b7eb75ebf5355a10d6b96dcdf6f177dbb5bad223f36cb5209bd7f9427035a27aae1689d0b6b4a4b6521638cf10cf945c21f58e5e8ce7c7533b97d4931cf0db9f17d9ca549965716197a0259396ab67ed0d286e3)))
    (splitAt 138 (k 7 13 0x2afdedcccad73c8d1b9a244b7182ddaca42f49b888d50b999164c171cac373e2c951a0b9b2c68d4e53f47cd5221977193671942fc633752e560c2d705122e664dcb2c800c323dc57c1811924ce2be3724263b6a88703)
    (splitAt 98 (k 5 11 0x192ab04df827220f1540885a1183280f0b40e596cadcc5c6b378b018f8f6b)
    (k 6 12 0xb5a8475dad1e3d86b90e7cb659b07244da84a16c91211b24484fcb65baddac89638268921e0059f84593e50e008d138731ced3907304fc0e407198198dd41b2ca6ed59073b1ad3)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p26 : Impossible (0x1000080008100020000000000000000000000, 0x2040a322240210000000000000000000000) :=
  (splitAt 53 (k 6 10 0x855585dae83210d9c66cb69cf61a2519b2dae2f06c44cf32b485f689688dc9f2d9f0a4dc4704e923b78ff12b04d696355c2420509428e099b97db6d974c3d08142631789c3d08b58f3)
    (splitAt 39 (k 6 12 0x3a871b385fc895cbf2a17f5f12d6cbd0a0f78248d726880ca12ea11bc5933361e7c216c58e769c0826fcb679b3048adfaca6e7e10b72f332dc4e4dd66892170455e236783)
    (splitAt 60 (k 6 11 0x2cd567d79c86f9e0987246bdf47603b78b0e65316ea3c3cb2ed096b3cf1ecb0315f1928250b6e6e5bed127572623671783)
    (k 7 11 0x3b659470e20dc2d56cfa9a3ce143608b73287b9b039b16435e8851e06258a08c30e58c9508e5e09191e6435ce5c6264f9685ad60967d09e943ecb8e5cdb839eadcb7da2487a227933823a891b38ce5103671783))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p27 : Impossible (0x80008100020000000000000000000000, 0x102040a322240210000000000000000000000) :=
  (splitAt 151 (splitAt 53 (k 6 10 0xb95cb53351afb4e4eb6ecdc18d785dacd5c9099b35c88d1b89dac412ed2d3b1ae4460dc899e2095cd9f19c66e9cd23375ad72b04e971b9b098e58f3)
    (splitAt 60 (k 6 10 0x14bcbb5b2e5c89393c4799b076aaa1704f13b5e80d07929fa65dc8d8085cd9ad66ad4b5a54d35b967dac99b24490b823676b8f70eaece01b3c1e3c7b70d4aa07e1cb)
    (k 6 10 0x2e49baab931e1b2d6ed3ab9375366b4c76b2593846342e09aae12118396996ced64b789aac1375a4b950a6d891b3c1a25ab928d1c9c13330742e6ced78809ba4263cd6b)))
    (splitAt 53 (splitAt 149 (k 6 11 0xa4e3c5d4630310d355b2f558928568cd30dcb1f1725b5ae44acee2eb48798e529681c72e5bc4c2c480823)
    (splitAt 145 (k 6 11 0x25693b4b4d6b562bb96c42bc492b5daec649b38865d8ad5ce96448b769c62076ed58e69927684acf4956fd4b93e6e385a23ba76b6c812b5872eb)
    (k 6 9 0xa976fa42056ed6c9d2da10d4c06ed12ed76a6e4f121c1af99e2426ab29e2ecbbdad4dacd9a276840e4d9c13)))
    (splitAt 141 (k 5 7 0x1d5ef756e6041c812871799a39542dccc8ecbf1c2a1e3ce57242703)
    (k 7 12 0x15b65609ed04856d268994d38a976709a231f60f98f325aa4e12bb359a45952cf2c1acd45d9a3e3b1da89010aac98bc6c8a9cb2662a5b498c5da885ad12430794cbb25bb79501108258785a27a1078c582973558bfac4f96b5c6554ab72d0b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p28 : Impossible (0x200088100020020000000000000000000, 0x82222240200000000000000000000000) :=
  (splitAt 73 (k 6 11 0x15b66682c33967832946c8d86b0da27b4b672bb4c1342be88a4f4926cd0d54bdd34212e7682c33053a62659313cdab)
    (k 7 11 0x1158bc33bbbb086b8d15a2ee626976c31061b40ef483bba8d6aee321de3335a8e02e60cd6736c8638528e5ccd6aeec41cb391b3c6aeca1941f7325af4dc4e6db489d99d35db497250830562e0371ddc1709cc0b))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p29 : Impossible (0x200088100020000000000000000000000, 0x82222240200020000000000000000000) :=
  (splitAt 87 (splitAt 84 (k 4 5 0x22de245adcd569573e00c14a8879f3eb)
    (k 7 12 0x54b573cf142f152d9063ca6e72b60096bc6a922e638a170b01cacaa73a4a842cf9f5c0dd69310938b3706b340b59b20f8c5f2d8d569f10beb4260b23ceab4cfc58ac930f31c589c678912509cc54f99ed13d4217f58a80dcb))
    (splitAt 92 (k 6 10 0x25ad47634df1854b78b69a1cd098643bd24c6293044438182c79ed3a18d9325daac64b5080b40f5d2d038664b813d6ecead5205e7e2450e6e3)
    (splitAt 112 (splitAt 157 (k 6 9 0x39672478072e92e5045a31d25066a1c8a5269378c65a01ab62ed284d21530416b91ae04bc1a200c021cc164763)
    (splitAt 137 (k 6 10 0x4248ac960561245d92c1d3d2f0b7180b2349a7385b74443804a0ca0898ad52685b0d7e5d1487ce120a9cec0abf0f9933)
    (splitAt 57 (k 4 7 0x54d0a111db9f21696d22685a281133)
    (k 7 10 0x45a4c14b1584e6a9227662b634b8650b263b03287bb09974c6f68b433d545b14a891a8d9e1110c969d6aa3bfa4f8a90b21d75385a744c066a3489dd3ee753479a42b798a4c885b5b36cf4a122777b5582e445260d1e774c53605374c99c53))))
    (splitAt 82 (k 6 10 0x34d86d54353b512dd6bb26855bd72b0a55c28975950d5c2a86a7d5c25d8eb5d8ab54f06534e916bb39ad010d91630271c2c385f5f2b2364b5ed44a18dcb)
    (splitAt 132 (k 6 9 0x8449a6cd39cfde04e345eacf21c50f7f53815af4e3c72314e055f3a8e24084da6cd354bb771a33)
    (k 7 12 0x6a4148809f484c14f92b4f9f5ea7c116e5ea48ef5a2f568b7ef0271a25bb82bd7e197b9aa5ef2edb2b1781e6f4ec8de8a7d70bf56038e385ef85ef2edc2f7bd385cf84f56f5f5f2a871b5723))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p30 : Impossible (0x20088100020002000000000000000000, 0x282222240200000000000000000000000) :=
  (splitAt 77 (k 5 9 0x52e151eaa67e0a4d4b4b90d8ae7b5290cd8843bc4bd276d1ea454f2990de3de861ab)
    (splitAt 87 (k 6 10 0x30d33a10151459cd28cc4f5c05264865f7a55365b84a372d551224b4c16e7a45265baa724c2e56c9048c69953953eacd691785025a5163c0582703)
    (splitAt 137 (k 6 11 0x52448d302c92a8e7bd383c946aa283e784d16f542d319081a2d3003fc997d16a930ba53e3d33123)
    (splitAt 147 (k 6 12 0x5355025491234dc384e866b4f3d598210355aa1056183e00e1de110cbba5db6c94522b299f37985925e9a2d3186d76723)
    (k 7 9 0x85b475591e6406889fab84e8e79ebe2698d548703352a870a070b44b91a2d83a2d7ad76f56e403ba60a0b272aec6bd3900cb6a320c113153104e06fb7183c2dafc125270ad413a1c53)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p31 : Impossible (0x28088100020000000000000000000000, 0x282222240200002000000000000000000) :=
  (splitAt 134 (k 5 9 0x1126575eabd3c3a52275b683faab4eb84ce9bbab6bbe55275c59ba45a745e8d0242870d3eb4dab)
    (k 7 10 0x35ae9a261ad5e0f9526f116bd0cf342b9956fb68bee7b0d320e684d329942506e958f0083c5734ca12a896b8d69ad73973d69975bad38beabd03392a181361af95a3f089c6609a90d6d1635a556bf22693569d16a3))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p32 : Impossible (0x20088100020000000000000000000000, 0x28a222240200002000000000000000000) :=
  (splitAt 103 (splitAt 137 (k 6 11 0x56c7f0b72b7dabcc6f45909c4cd4d3e84a2c25da60827a14d44b34df66aa8b644cd6c1c15398a8a986273caad4b85afcafdda44688dbddf1382293)
    (k 6 11 0x75122a55d2719baed4e0cb20abaa5274a04421e402d694cd632b4bc52ed8a42c8941351c2a8a119cac12455baad68324d2ad14f238ce1713354201099c2d6a0f04b55c1bf3))
    (splitAt 143 (splitAt 98 (k 6 8 0x76414070b2d307cc1539a32462ad7bac934045c29912c1f2d2266b683f497e27391cb56b6aeab)
    (k 7 11 0x111a52c0cad5407d9158a92591c6b3400ad93765166b6440cb9e0d520ae301c1c570a55cb5db15127a64594d5b280aab26633cf86e009acd4698711b032bec81cd6c0cc9d262ab0e683))
    (splitAt 153 (k 7 13 0x5260e65c013d403044f05c2d65cc165b65e292884c29195afb284a5b0302719afd44a4aeeaa0302356639ca8a3fa909358ae575180501f03db07a1c355ab22c15e8440235ea24b72e920a0332814946114935683)
    (splitAt 163 (k 6 10 0xc92a7da84aa0db6415b238ea8b9ad66a4c5260d5202422b4641714649a6172c9d178384aaa8c804d6aaeab5a2daa92a2dcb3cc90f214260406aa82d683)
    (splitAt 173 (k 6 11 0x6a5942e045274ab484ace5f241c5e7f4afd0a1c5ee8b34e5c4d49b574b5dcb86103ed0135b952db5fb86aeb44570e55cd6ba2e32e16f3c87249072a849ae5408e58f3)
    (splitAt 183 (k 6 9 0x16bd357e35322f99403cd499b50bc0b5a82ebd7e22291cb6acd4290aa0d44b5a35719abf8665ab52643b)
    (k 6 11 0x1697e5e5a9bad73d08b7cd7d71e6095eefc2268a44afc1426759baed4ddb2269abe0a4c1504f1880c25a870576353067ceb38920030764e8b)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p33 : Impossible (0x2000000088100020000000000000000000000, 0x2a2222240200000000000000000000000) :=
  (splitAt 123 (k 6 11 0x591581925e8c74b65a21c32ca68a8720f401255d25abc669cdd568098dc88a4537e8390e6336acf9be74873c5e4b2838d5d2409e93fdb07a0b78e5cf71d48481f5e335c226d5933)
    (splitAt 124 (k 6 11 0x115a39b01091980b5c660296094ef793a704cc6c3597ab5fd60901fdcb2a4c14a763d50135baad3a95683)
    (splitAt 120 (k 7 13 0x1a9b0b5d69554b3cbd6ab949f232bc62a4cae68cdea4c4259cd01e17abd5cae5d1c5689fe247ca65aad91a9f803dacb264fb74bd93acad1f9a51a829ba8063ec3e569a4e368716bad356aab494cab)
    (splitAt 131 (k 4 6 0x91aa5697e2d3457e41361b47125e61253)
    (splitAt 132 (k 4 7 0xa9fa40b5d86d71e98b5a52)
    (splitAt 134 (k 5 9 0x96d896631cf39afcae317697e2d352d565cfc4a2d16b)
    (k 6 9 0xc35f3c4df949ba2d780e16bc1acb96bad5168f2d31be507564b4c1ad3e6e59ad5a71d2dd24e4f9b2ea2c09be6bb9ad16a941d59aa071da5ebf27ab8b25a54d926372f6b)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p34 : Impossible (0x20000000088100020000000000000000000000, 0x20002a2222240200000000000000000000000) :=
  (splitAt 123 (splitAt 137 (k 6 12 0x8b54e3aa021073aca2f56d97332268dc3e88bcda404269609423d1d569c6b4e32b545fc1bcdee8b4ff6e92e985a6759caa1089d73)
    (splitAt 138 (k 4 6 0x230704a9304e97ab68fa240ae68c1e82d3)
    (k 6 10 0x26894f65be700dca490000b8a2d99623683faab4ed6ad3aab9d0f56b8fb40744d1002b6b3e3ae745e17ab6d751f44a102b6c0ae6db7bbe53f6f77067248caa4e00f4b)))
    (splitAt 131 (k 6 8 0x1d20b031204a1e2ac761b528d4e16f65c929c5025f9f0d96b900eb9aad0095cb19a9a7fb345b62c13c08b9b913e904dab)
    (splitAt 124 (k 6 8 0x8b358deb2b474eb320831673504131cf0d5ad790452d1abd320445ae68ae3a1a280d26a032f6b)
    (splitAt 120 (k 5 9 0x1b418bf07a7b0dae00dae156b79896e3d78c6704b10b6c00dab)
    (splitAt 128 (splitAt 137 (k 6 15 0x126e957ea265710c9e4974dca1160c3e27033bcf19d7f74b6806ed51388a7897075ccf1b9d315e13cabc564b62cb20c56e13bda56a8b737224964504f86e12f2d3f5dd3a11536df6ad763)
    (k 6 8 0x265a8870556ab8add6f2d6aeb5a934cbf304f0d40b5a2c551609fee59fee74c1315a0827a5dad02f997141bae51df6e8dae20ff8fca2f8682fcd48d4f6b))
    (k 6 10 0xd699f6366d8c2f4b126aa4f4b56837abd4e404df304ae7b5ca8131bb25f8835a30d862f16be1ab45ab18a80ae5a606ab5eba215e1253caad8bc49d527b38cd69a668b704dab))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p35 : Impossible (0x20008088100020000000000000000000000, 0x220002a2222240200000000000000000000000) :=
  (splitAt 136 (k 4 6 0xb4b9ec3687879573f89b0d315b70b22073)
    (splitAt 148 (k 6 9 0x27efd4c03a6cbd50139f2d3e6e34bf6d9a110f21c34fa21ca2de93aad1516b9a387e2653d36593fd6cbb)
    (k 7 13 0x5edd21ad86ed33452a28272e33d2516d94c3d197fa4d66234f8cbb4844f972f92c183789e1783656c766b848495d663305977a4e268af71a2d7f2b844c24260e8370a3982f8dd398e75274e1539e93d9afb579b4d2755bedc2c3e532ef4b)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p36 : Impossible (0x20800088100020000000000000000000000, 0x220002aa222240200000000000000000000000) :=
  (k 7 11 0x536920b5ce09b0dbae44ecc04257209b2eed7bf56bd21d63e8899f3a8eba57be0e19af46813135ce09e932c914f0ebb2e4e005cd775af34b402c769c3ad0aa1362e931992f81173706e9fd209b53)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p37 : Impossible (0x20001088100020000000000000000000000, 0x22000aaa222240200000000000000000000000) :=
  (splitAt 73 (k 6 10 0x23c455416bc6d8260d3e32ed6f45c2d0e654ac8d4b11a7c65c44d468b7af7a70f9aad082592554e9a72112aaf4b)
    (k 7 12 0x2a5efccf8d53258a971c8c49f5930dcfc176c8697268c37792fc98727afc4f3e585f0d4e83125cf9ab0a38db41ef6e3af8d69c644b7a6a92aca90650b9f55b8e1125a75a24a588d9ac46bad3e6e5c6d6afa42463b003))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p38 : Impossible (0x20100088100020000000000000000000000, 0x22000aab222240200000000000000000000000) :=
  (splitAt 157 (k 7 12 0x35bc7e6607120e1a34e22eda8acde64823704af16848c6653ce15a1229b1981cce1d66bcde9aa5ef65ac5a0653e7175ce66b2c07246789309cd3698aadf360f980de6d8a5da52f138ce08e3)
    (splitAt 101 (k 6 9 0xac2030646a699d737480eac55eb8a98cc9eb7daa5d7bf10a96a064965fae8b359399213)
    (splitAt 165 (splitAt 61 (k 5 11 0x85afca6ead17b8930d826fcfa7893282fa5bed7e6d70b578a5bed7234fd1612113)
    (k 6 11 0x2ac5cb2249125be48b0cd8e26a249be2157a7134ebfac32f5e4a0df465b23657a58ec6fad8a5872de95303face9f2da3f96d1fb541bd4fd365b5cfa91d56f93a5885cfea7a81f59f3))
    (splitAt 77 (k 6 11 0x4ca918f6da43b29f5e8dd1b71b22f3435526a59ad9a4eda2cb2a4ce86b48bd7e9dae28b2ca93faf56cd148a5deed56da56989d2af30fe28a7698ad4be952ed2f14b86b9f45a9145e33)
    (splitAt 69 (k 6 10 0xaf4b39d3e81255c404ad76bb35afb6df64381b19adfac89daf61face9459a917a0dade9ba45ea3aa4ed76a5bedc25bf89593a5e7b4c378bd16ae2962ab5c08a2b945e33)
    (k 7 11 0x1248b832b72465904e5305d2c2f02470827f5f2db6d61b9949da6dc799697a378f32fa66b6ce6b578c5fd5376ef586a6eab31a413226a5cb596018e9265f6dc2d49d2de1c7ced319902992e70b526fb5ca03852f19a73))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p39 : Impossible (0x20000088100020000000000000000000000, 0x22000bab222240200000000000000000000000) :=
  (splitAt 130 (splitAt 135 (k 5 7 0xad72acb9613e5ad5d19bed71234da7584034553d8aab)
    (k 7 11 0x469f3932197b63b92f922b5c902f311acbbe90156235973516b65eb5209e57c354f5a7658f5240b45e62358f4145bad41c79d2d209c64ea93bc5ad16b0e6eb597021cf33c95a734bceb6ad2a35265ac4b))
    (splitAt 142 (k 4 7 0xd4d6e658979ad1a6d86af761ab5a937cad093)
    (k 7 11 0xd60969b1d259ad5a2d3e70b950257197ab4da969bd1b5c5a32e6a2f3d1ab46a7d192d452f49f130482d4c16b9d676b8caa544a44522feb5a6f9820130e76995f3f129311a2b6740e3a0dbad63d4a095cf6b)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p40 : Impossible (0x88100020000000000000000000000, 0x220202a2222240200000000000000000000000) :=
  (splitAt 157 (k 6 10 0x10b5896a880a53a535a03ae60d086a5494a2dfb4b58bc67ad82783d2c1279018959024a92b0546a582d801a4eca0c151853)
    (splitAt 161 (k 6 9 0x10ad28fc3d08550ea400de461570d16a5c2da5024660d06c38115724a94745e96f91bd4a8cdf374d76cb7a2f6b)
    (k 5 8 0x8513c06d736f01b5c0a68bb7853aba1be693d46029c0cd76b1ba961c0a8b)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p41 : Impossible (0x2000010008100020000000000000000000000, 0x822a2240200000000000000000000000) :=
  (splitAt 123 (k 5 11 0x25be742ec289c7c56a4f7065f2b1c96b8cab8482771dbf5b88194d0a5178379539932eb)
    (splitAt 88 (k 6 9 0xcb9795e791a509260cd7cb1980b582695eba18d0c60a547953991e807ca6582da270f5435660b076556196c3)
    (splitAt 83 (k 6 9 0x4ca9776ee9464968b5d84c7182407d43076084766d35c6e4cb302c80a530a6ea84a2e0a44a1b3)
    (splitAt 108 (k 5 10 0x2d00d936224e9c9ef35d9b6693113eba2cf2ecd4d1fe3ea6c0868d3c6522d53d9006e3)
    (splitAt 73 (k 6 10 0x6ff1480a53d539aa43667961fc5115a5c65c216b5f26564640d7097894ff85924cb28b7174a35a7aa579e481881d00089883b0e186dbad4b)
    (k 6 10 0x429403ab1d3c5c3e3205961a2f7965878c88182d71a967b5d8741daa4e281294d73fdda6c56eabc4a6b4c129dc76a14960b64ba51d9c13c788040a60264bd91489cc3275e29d9a9663))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p42 : Impossible (0x30008100020000000000000000000000, 0x20000822a2240200000000000000000000000) :=
  (splitAt 91 (k 5 10 0x21039965600dbc5e2852d52f017315aa8143eb04c97509462cf257c915883)
    (splitAt 103 (k 6 10 0x4a225aad0d950903f996446976d9245c8f74a45f79cb0f6f0866a4cd72bc25355721b08f34aabcd6a1255a8d934711ab599d5883)
    (splitAt 73 (k 6 11 0xaa45df214f969022f4984fe21af160e8b04b57e155acdb681c54840ed3074268b4f6c81bd9cd86745ccd39b0ceab966a36af425ad12c145a93)
    (k 7 14 0x5fa112598353337a8d2959a3ec9c660515520e9bb5dea96fc1a04c8bed64dc6e6b83cb965161491b19a2c2904da9829141711b2ce16b383cbc64b25609d16a4e4b75aee04521acd608aff334a34a1268e679a41bb3))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p43 : Impossible (0x210008100020000000000000000000000, 0x20000a22a2240200000000000000000000000) :=
  (splitAt 91 (k 6 12 0xb556e94e44426d27329b748c3e6b98a2661b62ba30d9d641e24e7f555be76888a775c0022b4a3b3)
    (splitAt 85 (k 6 10 0x459a5262752a32860619aade9be60f553cf12aa10ad5e0733619a7d57f5810e6b299e445603)
    (splitAt 103 (k 5 9 0x19580d72cb2fd293b20110d161c732444b42679123628dd76b)
    (k 7 11 0x164ebb2e3622806a75519da1a19d13839a028ca81a20ebfbe5c2a982a91d440d49a734523e2be81b429c291379a53539b50b26ce66c5557a58a907bd08f3613667c81ccdaae59dede01b6ab60a4feb))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p44 : Impossible (0x200010008100020000000000000000000000, 0x20002a22a2240200000000000000000000000) :=
  (splitAt 91 (k 6 9 0x1c9563d52990d3e2870bd08065e31c9f73a840902b301aaa2957032b14a8cbdf2a78a02019ac5ea1d205f8c36c2a8e8723)
    (splitAt 85 (k 7 11 0x228d74cd1cc66b95c2433543a658947149411b44a4eb98651940141487034c91189488aab329e7caa78aa3e135c26558abdf4543864f03474f3a86557f5a26b432a32026a96aea4d293907cc9df2638ad2803)
    (splitAt 103 (k 6 10 0x1660154815426fb454c293748168069d91e6428c56009266029319b071251ea78e640590e1abf6b)
    (splitAt 79 (k 6 10 0x1a94e232a8529451c3a2d4aad466294155c355c3b4d06b25145e968a883a111327a02aaf66f328b5269915c1ad2666b06c6a754a17ba11149829120cd529b53)
    (splitAt 73 (k 7 12 0x19b69629a103237f8a40d183f0eaa1636a97a5e8b851528259a86589e780a34a48d86c116902532b054e0a022b41836a70af20e096a714e079300105566bb5e85130b0517a5b294d9e455575cadb828b42293)
    (k 6 9 0x11a23507e0a69d0140cd41c1ca6a90734c925abcc0f03f1423441d3345027bea9140a069cf4b))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p45 : Impossible (0x10008100020000000000000000000000, 0x22002a22a2240200000000000000000000000) :=
  (splitAt 101 (k 6 12 0xb5ac16ad6e9219c9096b5179890ab81cd65ae50e9699654036b75e5920164dd4020d72a30784132605302)
    (splitAt 123 (k 6 10 0x4641460e9cf4b4c850a908b519527834106645a5c96598155a7ba70b0a5a6b855a2b5b16095ee95e60c56b409426e3)
    (splitAt 131 (k 5 7 0x1f3358101cd412586d4a628376609b2e8129c18b)
    (splitAt 135 (k 7 11 0x99b0d44cdd58afd82d69b635267362bc7106d9a01a2580041e962368b4f6a292c496d37cfb0eb24d25912882bf7597541e96cbe2cf77d529371a66c387dae0ab906447d021a8134b2238aad8b)
    (k 7 13 0x3aa92ada686c5a3426b7581c4c1829977576634d523dd8bdc14699d3fe7aa5d96f527aa45c46973ca698acb1563f02130583f032015443d5aa22ec99ab125345a6f9c0796b7b4d31e0d52135c566a67a034011956683)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p46 : Impossible (0x20018100020000000000000000000000, 0x922a2240200000000000000000000000) :=
  (splitAt 91 (k 6 10 0x2cd01548a57c92158665d439907322e143964dd3840ee0273f78338bc4e57d58cd3c8978a06ce16065b7560f4cf203c3b3a573f061723)
    (splitAt 79 (splitAt 123 (k 5 7 0xed422d14626721adc09a205e59f4daa1db45a93)
    (k 6 12 0x2c17366ad19a04f2e0859320118bfa9c811f8d4c899ad02117821ad22ed4e15029322c76b1f4b569a2a176af04c29a2e3769ad4f2d154bb5209fd5168a57152124d072812c9cb3))
    (splitAt 85 (k 6 9 0x734cef9919039a4353234523d9138535aa5d168be7cf0a91414e17ef15201462d26a50c70cce682e5073020c8b)
    (splitAt 73 (splitAt 163 (k 6 9 0x2aa574004db7aba4c57ee06d6a645ced866779dbe59f38700910e934146152a9c1529c509723)
    (k 6 12 0x15354a14155fe209113fa42de014cd6a05ae5982745a6488d405c2d85fa70d170a44e16ad02986d922022da9a3243120f90cc52bbf140533ce002d8b))
    (splitAt 103 (k 6 9 0xf6bf187059af5c780caeaf13430a5304a2c25aae530cc6aaa1842fca19ad53d001c8dd580949d56bd0018c17aca843)
    (k 6 9 0x17f8b4cce33a5a47b9f4b5072cf94022dea41b94e4c6a5e6549042540adcc76b10a8f5f84005d2d33a062e0f853fc88bc3325b75fb80adcf1c3aa02d49a73))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p47 : Impossible (0x8018100020000000000000000000000, 0xb22a2240200000000000000000000000) :=
  (splitAt 145 (k 6 9 0x45aa5e832045af5b1e8bd0a86196983e6534d9fd68b44d47dc991b6686cdc6cab5f1938a90de98abd23301a54e93547bc558eb41c3267c31de6e8d9a73)
    (splitAt 149 (k 5 8 0xfb58ff49924f96633508a4f0691d09a5b8e560e22b)
    (k 7 11 0x4285088c922e0a0ce1d6725da54e0462d93d9ca51b8e15884691792dc2938636f116b07a58ed4632b4c08c586d4238e326732d2dab84db91232a13be96ab4f86c50c58ad527cb9464422871b93)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p48 : Impossible (0x18100020000000000000000000000, 0xba2a2240200000000000000000000000) :=
  (splitAt 126 (splitAt 145 (k 7 11 0x16749c8d539c6653752c48d8dab4526697fcd524452eaa83501943c5280a61b64651334b0c877919424d5a97aa44456276053c1aa7f17d2e09e6d52efc40a1284b74bd9aa4e2e244c6ad6b)
    (k 7 11 0x43a4eb4d48e8b15e964cf5526af14f5a3270ba7c2d85a92c16431729c67d64384be56b8b51c53568a835c0834b35abc50447c8911d4697f5be4cba87182992862ef22781149d9b93))
    (splitAt 116 (k 7 11 0x254db96d6acd597234357824b59b3356ad467936ed45596da3b0d12f09151ce56b0a70ad24d73d68d5063cd16c12d5266ba5a73ccaf7a184b5695a21a2a8feb3cb8e1400905add9b93)
    (splitAt 122 (splitAt 130 (k 4 6 0x152cb83ebe442c9566a4dd443)
    (splitAt 95 (k 4 5 0x69b8749b875e63c49ba48a3cdab)
    (splitAt 145 (k 6 12 0x5b6348d649d91f2a4d5569076b5f9e0dacca4b23f30b35a6a6cc09a2bf029d24d6bd60a458290dab)
    (k 6 9 0x6a81f8e5d269b715a27a9349c9aab1fa4d580d7e397248022fa6ae83643454be12a9ad6a6a9624e38526e4f4893a99221ea916d5af3))))
    (splitAt 129 (k 6 10 0x8aa48b295222f6149a7345868125884c78a18b3dad481d6a8d14283cfeb19a237021c8b71c2aa50b890f0e9fcd5387e0526a103b3)
    (k 6 9 0xe1a822836ad3023e6d34594d526a6a37cda629be5a9da68b52699539b7260537498b4c962a8420c582b57fadab)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p49 : Impossible (0x20008500020000000000000000000000, 0x922b2240200000000000000000000000) :=
  (splitAt 92 (k 5 8 0x21446b16a5c56b57ab491e389222d588345be40c2e27226f91724b1e593)
    (splitAt 82 (k 6 10 0x149c00adc15bd596d9271d91cc659698b2edb56d37e9c457493ee61594a1cead07e90e39e92e7963ad1725d93)
    (splitAt 77 (k 6 10 0x7e4c4a6811e8376ecb872ef49223e20dc72346690a59272de19c2a97626435c7f59ed41e4424b21a791255e67f46268b5c70aa73ad8b)
    (k 6 12 0x1a951b0c227f4a23a21a24719e4f6c518c9283d5f2b260b2992dd8c48ccaba5e2229812c99b56b76b1982f650634e930add512f69abd59cb160ce96ca58919c9743))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p50 : Impossible (0x8500020000000000000000000000, 0xb22b2240200000000000000000000000) :=
  (splitAt 120 (splitAt 137 (k 6 9 0x46aa546240b416a8ca6896235ca4b6a679a079c1ed08d518225b8dd69f3ef5ae4b769cb54fd2d799a5a7471a963cc96f11cf2c925a9803cb8f079952f4b)
    (k 6 9 0x6aed45efca5da12f3317bf34b85b147e0a9baca94659bafc96707b59961d9369a67c4b9b9457a7933a5da600b6b36df64ef3b4fcf3362eb6ffe799dbe484a8ea9e1aa6eb518f3))
    (splitAt 122 (splitAt 145 (splitAt 126 (k 5 7 0xd3696edf8cd8f54edee4d2fe779826d376fada4cc494b)
    (k 6 10 0x1c9a531d2b1f04b5ab4c76d33a2cf6a85cc564922dcbccd972be49a97ee54aced6ad0080b6cb956637ae969115ec35d2fcca959891c60b54befd5a5a9cec67b5a8c6e44dd95a25981a20fab))
    (splitAt 137 (k 5 8 0x1a0dc06e93855a57ed5579a849ae392dc3025a5c569376b)
    (splitAt 141 (k 6 9 0x8556090a8c1adc3b90ab486980d0a612f34573c90942b9696a4daf32bc92eb3449e64ab5cf56a3)
    (k 6 12 0x22b1c494a34d781475ac599adb04d8b4b9db74a4f6bc5dbb1765c70bb412c28576f54a5933694986d5a6935f2e3763128de6ae539b5156d57d961a5463767a5b93))))
    (splitAt 126 (splitAt 145 (k 5 9 0x6ac4b354b0da67227629f842acd4328369b6345ac5996a9c6125a99f099c3)
    (splitAt 129 (k 4 6 0x1aba4036ab01bc399ae34fbaf5588cb)
    (k 6 9 0x35556a98b29a24a369a9bad3e2ac9556a4e16e3014c97465a4ca6b530db879212aaf4b49bcae752ed585155d3c7c1a254b74ad65972e94c907a5933)))
    (k 6 10 0x2f32c1e291d2ece7207e0c58cd40c48b6efaafadc6535aba9297021b7a502291c9a4d42f15b4d5eadded5c14783))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p51 : Impossible (0x400008100022000000000000000000000, 0x922b2640200000000000000000000000) :=
  (splitAt 125 (k 6 12 0xd4f8d4f646bd13aadf227b53af94d12b9b8018a893aab351f42573aa598cd63e6901d68a45ea5c65588deaae22916741471430597aa45ccb6cb149f58ae0d26c94d6828b)
    (splitAt 129 (k 5 8 0x232237a9e80e792ad29b015af48bd58adb0a4e37cd5743)
    (splitAt 141 (k 7 12 0xd5fc9a693d168817baef359f049aadd6a9789a01d17595e32ec2da09759bae3695765aa5ebc6508d12f94ab4642d209abad29aaa90ad0d5e29049568b01909adf6d10ab8ec639ce754803bd08d64bd7d443c1d650743)
    (k 5 8 0x152c45403b29461a58214c16ed78dba585016e905129b015b61174bec853a18f3))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p52 : Impossible (0x4000081000a0000000000000000000000, 0x922b2640202000000000000000000000) :=
  (splitAt 125 (k 7 15 0x3b2334ef2ad33c9966252543752a7be95c8b8c405e3ca9cd14e7cf9449b366b36a8297accb7996202c0f4dd5cfc075c2e172321a29c10afcc92b5c8c387993bd0d87455a2997f08ebab01a2c910d120a7048de9fe58b0b19b218f3aeab)
    (splitAt 141 (k 6 12 0xb36efc3ce448a8935912c074a2555b2e55d765be64f5405b2e07eeddd5bd966501560924c990d41a2d6e73588d4e49090938512fc80ff29df09f56c34abfb8cd4e724254adc7ae4743)
    (splitAt 137 (k 6 9 0x764f80765faaac5446b5119a6d3ee2b248caac899d30f329dd94f9c9e95aba77553e603cccd55765bad526df24395a096ab679d2d30743)
    (k 6 10 0xae1005054dd78d0d2d16d1016eaf95a61112eb4ee53694888cee8f9822a1c5af75c2686d4e57528286c0380555b93))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p53 : Impossible (0x400008100020000000000000000000000, 0x922b2640282000000000000000000000) :=
  (splitAt 103 (splitAt 125 (k 6 10 0x65a9ca0dd97ad941955b49a6c03cb32081130a49719ea11b44ca6be4eb2ae97ab7845c469d6d5e571903c928c8660d51d657be6872ced245ce9afc1be64e43a88b94d0a62a425988d3ac4b)
    (splitAt 141 (k 6 9 0x23245c568b7222dea03a674aabacb299391f04a68c9fcb232a2caf00fe04bb2fb27c24f0eaa148923a3c0b)
    (k 7 10 0x3b207ae687c006a96d4d32c96556cb5a0a7199d375bcd1fb5d240b3e65965d8f384c274ba7197426ab4a62af5d18cb6ab3a61ae7489c459772b47e91d557436af534af5d2b96c37080b8cad0a9841cd8393)))
    (splitAt 88 (k 6 11 0x2a4080e29c27557474f9c2001dbb78950eeb1dbdd44b0e466eb4e63ceb2ac03e12aaebeb1da75d7d2bdeacf537780aaea4a6c00b4b4da00142c0a26d0d5bc9010e6c2aa4b)
    (splitAt 79 (k 6 10 0x18696400f26b721573dafb2f33436119da51e5b6eb8db4336e05822ae5e25cc175ae5c3fad0b)
    (k 6 12 0x91b600aeb1b3970532772cb27473e798f32ccb72ce1110189643708032b95a6751ea80130b29196dbafebc6ca6f725a1cd0366cb80b4b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p54 : Impossible (0x400000008180020000000000000000000000, 0x4922b2640200000000000000000000000) :=
  (splitAt 125 (splitAt 88 (k 4 4 0x827cfa81c68663)
    (splitAt 137 (k 4 7 0x95c4cb31bc22eb3401d63b64e0f56e3)
    (k 7 11 0x2253587d92151f4579b24d9de786eb51bf678799aafc9bf3c6abd71c88503c95ee782ad64287f3e57da591e6e0ab74444d99672b7e6eb77b917963852724d97b2705a1b2c9d94c60af565d580ec6d57d922e14e1a53)))
    (splitAt 120 (k 4 6 0x9982351f23cce6e96cbddbcab01b3)
    (k 7 11 0x91bf43c93ce5ef7600f822b8d95c9c3974429e0d5e42469b5799712acbb84b86af6bccd1381e743749f2a916b2e066235c8cbb6fc1a743e3a59763cdeb2dae9d26cb8866b503971e3b361c65d8c172eca1a53)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p55 : Impossible (0x8180020000000000000000000000, 0x4004922b2640200000000000000000000000) :=
  (splitAt 136 (splitAt 126 (k 6 9 0x45723420eca1e67a90782ad1066045dad192ccb29acba08d41e392152681f25a17c345dac125496aeab)
    (k 6 12 0x5945afc183e0cb927eb8e00c88605ce406adad5e3f2b98d3d5f1966a9c2d6e9427510e95cb42db294db35dcd6a1fe5d51875581c7182a1ee592dfc9a672c8743))
    (splitAt 148 (splitAt 120 (k 5 8 0x16d39a4b40b4cbf30a66a8442db383076b2db65c08ab)
    (splitAt 116 (k 4 5 0x29056f42c54c8ec9ca1743)
    (splitAt 125 (k 6 10 0xeaeaebe0ab7e6eb82d6ad15602262bd4e344b7700f475b576b5af4260e52ad1254b5b2ce5c7554302c46c92de57e0a083)
    (k 6 9 0x45af9cb9311ab7c65c8b41cc96d561689218329a4c1ae3c2ac0ba5a04bc656bdc9a4c8e83428ecebfbc4c01c926bc69ce68f70e57902b4870c32e6adeb1e743))))
    (splitAt 139 (splitAt 120 (k 5 10 0xb97ce936a3b2b3a078caf16bc68f8756e60adc74f8c0496297aeb9cad06c99d29b3)
    (k 7 11 0xe5a89c1e12d150f0d5f854ec957bfc10d16b84dd79e65cbeaa1e36d73267b59ad7bebbce68b72703ce866a15da6a2f8dae8694d1329c8f0168a855506deb74f072465ab6e71921b5e374bb2a906c3))
    (splitAt 88 (k 5 7 0x1b34b84db20324b1ccb24bd72a193b31a2a57acc743)
    (splitAt 82 (k 5 10 0x34d4af640a6ab574745bb565d72fcecb354ae85d25c9c6d72356668996b9957392a5ac0b)
    (splitAt 94 (k 6 8 0x2731b5ef2bc0b24f1c9265b0ef205b44b40f2aecb24a5395b27a5a2b41b22da2d33a9334c0b21eb9ced49743)
    (k 7 10 0xd96be92c7e1994e5cee4f543a4d971d12c7700a87b97433235bb7b54e70ba3ca996f5d06eb2c7b2c4ab4a0a64f33b950cca338487b5f8f0ccb576f0a50db9b6709afc45384d18558a8a4c74305a3996f5d73)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p56 : Impossible (0x8100020000000000000000000000, 0x4922b26c0200000000000000000000000) :=
  (splitAt 136 (splitAt 94 (k 7 10 0xb21445fa7a426a4af72dc216e9e20264552596dbac0b69a49faf2f92b9f231d730520f58a44bb8d726772e86f969b04d680a73a4048ce8eeaac82eb952c09b2b599629d292e19a815d6c3)
    (splitAt 126 (k 5 9 0x34dc2666815233cc813d7cce1674ecaae7375a2ab785027accb)
    (k 7 11 0x66555061dc1680c19a99fb7b4d7c95e24d2c7996d1a3f11283d9ae7a9605a8acd99ad2a12450d30357437572352f108cab4e41c1e605f670bbd01eb4828e6b7080fc0b40335a389002a72d0b)))
    (splitAt 123 (k 5 9 0x3567325e9794e972ce97e2724d7a735daeb44d464e3a52db24d5e23de869cc99ba4d9b2e)
    (splitAt 120 (k 5 9 0x1720f072cc7d291a8335b91339573d68d9eac9713284a16b9f344cdab)
    (k 6 10 0x3ede001c82bae5124cdc8d5e79ad2a7adc16dda72e8659a06481a686d1e1732cb2efad02961925b15ed3a5d9cd6ebc2e8c96b5cc9f8396c3))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p57 : Impossible (0x80008120000002000000000000000000, 0x220240220000000000000000000000) :=
  (splitAt 86 (splitAt 69 (k 5 10 0x4a704d2d21e2a00a308f1f21a78a32400813ced7ca075193159a14b0deb)
    (splitAt 63 (k 5 9 0x1dab54aa37e1a89dab662099ba3f5ac4138300b)
    (splitAt 84 (k 4 6 0xd98e5288eaa44303)
    (k 7 13 0x6546e89519ce268b2d6ab609b5eb21b2a37c56a3b9ab56097e70ce36ce56b806ccd46824c1feea47e156cb5b9e0022403d605c8db690e9ee0c6dba299e303aaace1e4942cb33d6acc9568f4c506dc8063))))
    (splitAt 94 (k 6 10 0x17b4d82c1e224068cb2a9e247f204c67c12c133f958d03ab30667b418019458ecdb6f90b77a3272394ab7c2e00f6c8e4b)
    (splitAt 88 (k 5 10 0xd51618234f14a238d1142c4b552cfaa953c211d08d5476b48e34f06aac0c0d24b)
    (splitAt 90 (splitAt 128 (k 4 5 0x8743b79c88eb2945c6cf5603)
    (splitAt 142 (k 6 12 0x126e9079836887939fe2d269322ceeb6bb6c770ce7357aedeaed9ce56bad0b049f0da26d028d4846ce333463)
    (k 6 9 0x1cd16e275dba10b65c5aac2553fcbd766a980f8988dc268c5163b36251b57daa834c5c7adb3c4eac060cd94d4092b448b7eab57ac0723)))
    (k 5 8 0x42075492c2a9deb3200c499aa836ed4dcb0167791e713714c70f57c200e17ac49bb3)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p58 : Impossible (0x18120000002000000000000000000, 0x80220240220000000000000000000000) :=
  (splitAt 86 (splitAt 126 (k 5 9 0xaa15e152e55ab85aa5fc308079caa6d52f02031a5b4d950a744051e62ccb6e90b12b)
    (k 6 11 0x169ea2a056b822cf0f35a83b25554d982598d2bd466b42b8016eb40e685cace5d8bc42765461cc7691ec4010bc1d2e0a4853ec9528e0b452a56f212b))
    (splitAt 94 (k 6 9 0x5632b785335521615694b4953f04a42167b558d364695de4ce81a6c852f7267760b331a3c6a5ad868b178ed7668543)
    (k 6 12 0x7531b8186caea9431c203858500a43018ccc161a5a2cc06cc0add9ee552b41dd9864c268503b95672c8ca1dc8b852a61a55841cd59b28779180e2b056187dcb031258289683)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p59 : Impossible (0x4008120000002000000000000000000, 0x80230240220000000000000000000000) :=
  (splitAt 94 (k 5 9 0x5a8f252f40b05b012f93600553062ad127a9c95316ca55a5a548c564b)
    (splitAt 88 (k 5 8 0x8b62f76211aa568b597ab20a39c8504e434828cd52bc1ccd9229c40d2aa4b)
    (splitAt 84 (k 4 5 0x10b0a758b40093118ac73)
    (splitAt 96 (k 4 7 0x4a942b40ea12ba9b4d92f2ed6ab)
    (k 6 11 0x559407612856c473bcde446679074eccd56827810b6c2c8d2def62e140f2a145af7912f0011eb1188d824caf0d8258adc1a8c0680d9a779f2da6e95570b05a5643)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p60 : Impossible (0x8120000022000000000000000000, 0x84230240220000000000000000000000) :=
  (splitAt 137 (k 5 7 0x31ca8a401b55317b0d291ce66b1c0848c580dcbcf2b565e0ec9a90ce94623)
    (splitAt 123 (k 4 8 0x6563d2b2f100b1dc76d108c864b15a0)
    (splitAt 119 (k 4 5 0xeb6d609e2c30e859da9b3)
    (k 7 9 0x212be6baa950825c18ad15a259530f93204fa210d2ad2bd2da6b1e95825349a1b42b4cc73b2ed304a2e5495a64a933837ca39545d96231662b4d4a84847089d8acb21b2b44d1255caa504b4ad26a08a13d2fc19b3))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p61 : Impossible (0x8120000402000000000000000000, 0x84230240220020000000000000000000) :=
  (splitAt 119 (k 6 8 0x852a0bce69ae0c36ad1571ccf21b57825adf6913c8695a2d439d065d9f57aaf7860700886a344d55998914b64157e3)
    (splitAt 84 (k 5 8 0x95b240ca5a26ac1872544baed21c28342e10e610170a53)
    (splitAt 70 (k 6 9 0x265a9409e92c370b444934a302216c9e4b561759518174953a534645adae546124d4812d2b)
    (splitAt 56 (k 7 11 0x21a244c873078ad52b4ab6a72c9eb9f24c34d2ac59aaaf306107036ab7b228e8b42e9289c22a5661b48b9062112605f2439e3940ba1a25d4694db2a068bca1a25e4096d92af92acae62a542cd2b)
    (k 7 11 0x8d64cedb487209364d0ba5c202e869031644a7c92ae4a161cc19e640ac568544849569586d56edb4872116a9e55aa39d16a37423751a43bb20b343d14645136da216685a53e4f88a408cf019142cc0ba53601052d2ede290ad6af289b64ab16695d33)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p62 : Impossible (0x8120000002000000000000000000, 0x84230240220420000000000000000000) :=
  (splitAt 72 (splitAt 94 (k 5 9 0x528b731b878d0a90b4c95016aa57c174a3de55a8ab4bf55bc4b69a5c2a166c3c5112d2b)
    (k 6 11 0x8a3d554d1a6fe4f4e170869450b649412deb3cb7346a8f47a6e4736512cbc83062d94c9602699c68ecff2395ac231ac36ac158e2590c2b35cbc7690df6ab16b2f2ad2b))
    (splitAt 67 (splitAt 137 (k 6 15 0x1b9f2a611f9234ae3d7e49f16bd26421528c7225b732b858428979ec0862462db2c32f8e7635558715890c2b31a0484c32ff190d218d16d15a6ab80c67483)
    (k 7 13 0x159cbc85973a448bdcf96199acbd0433c66b2f407cf72dc0e639cbc49f25291df1c429856c5e0e6a0cc7c9a5a1425e301a3c0bc06f8db2a5f487895b158df211d2d13f816795c290d3195a0cab))
    (splitAt 62 (k 7 13 0xe4c227c58b858257085795c30e568309b7902f2fc6c9e20960c5be7b07a62e38144719a24cd4a94edc7a85e98316cac239e2475662a30af2b44a884b0d06491625032858178dab)
    (k 5 7 0x19a6049b9565a8b3898978e15828f083354551a56934d9e0b3554a62f2b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p63 : Impossible (0x20000008120000080000000000000000000, 0x220240220002000000000000000000) :=
  (splitAt 83 (k 5 9 0x2604ba2df2d3d540019582831c8d69e84001e3)
    (splitAt 133 (k 7 14 0x39b9fa108e593ba7830fc894ebb1d92e1590d5e4cb3a15e1bc32c2b21a453ae998a8267f5603449a29d7ecf29c250f84f2d97edc4704cd27469b223d966799a7ce83a8486216e9511d6232cd105041d0f321d9cd070f095188eca1285d93)
    (splitAt 103 (k 6 9 0x3b709e9ca94c1500938065e8cba1b2d323612e178379becece53a673785b74119a99fedfcf94a7315f2a6644d0b65a6765b9582a0fc1ed04811e845828562af5996c3)
    (splitAt 128 (k 6 10 0x3184e908c27c913cd349a24c2f769f213a56fbb26f384e505066399e446d941c13a4ad19ee3428b434cadc6f0c1506243a66a67890d429032b44a0fcb)
    (k 7 11 0x109b26f704f80a0d59503a679811cf1e5bafaa1764eb1cc441311b899624c7c7885fe0440319a7ce27811cf2d6b75606b4760340a6f3a5b24251a18fa8e992c716f0a0d3cb44d1d12b485b082683)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p64 : Impossible (0x20000008120000200000000000000000000, 0x220240220082000000000000000000) :=
  (splitAt 103 (splitAt 78 (k 4 6 0x2546f137483c11a35c8732bcb)
    (k 7 12 0x1a2033a78f1934df9be908cb6b1e82889a47cac1eb37a6036111f2d0d2919afc447911816b4d73470260f5cb3bcea88846f9629f5d6f51be60a5a9ed233226b950e4c50bd8605eba721bab0f18cdaa6e70f0b))
    (splitAt 115 (k 6 11 0x4678e91490f46a9907c2089cace9eb05c015222fbc877665032db98a716c663c60a35d6b0e150e568301a2c02629f1067347f317d05cf14c603)
    (k 6 8 0x2152401cd0b3e2a5cf0798a5040f1a586d54ef27815c2528058314e90b41ca653bcdb3a3f18b3)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p65 : Impossible (0x20000008120008000000000000000000000, 0x220240220282000000000000000000) :=
  (splitAt 88 (k 6 9 0x19acb48637b1ca68de948666358f41284cc148f4128843412f14cec71a056880c543cc783)
    (splitAt 82 (k 5 9 0x3d5190c7984db34fa9b8d62eac56c728b348b3)
    (splitAt 109 (k 6 9 0x4ad8c89f55e1409c2a8f460a278289f23c194f4c4691c339588d7aed9224e77368b46630ae185a1b73)
    (splitAt 100 (k 6 12 0x3675bad711aa3125489eaac5b5305c160d40b1ac56b1d28881facc4b4bc554d333e0f3c59e29345b26712d15a6a18f14b1c6b11aa4c789cc46e2acc8652ad318b3)
    (k 5 9 0x2da0434fa875266031a1cdb225c28714754e14255a45991e988d2231a85d24c9b73)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p66 : Impossible (0x20000008120000000000000000000000000, 0x220240228282000000000000000000) :=
  (splitAt 75 (splitAt 109 (k 6 8 0x1b40fd40a0a74d96f97892da1b164307c62348e09f1d8c14a6b0d9a466610b10b3668c58b2f2b)
    (splitAt 103 (k 7 12 0x28d663de9b6abb1d4caf4a0caf49182fafb7463d3d1f64064394b0f1acd555a284db59b4db6bb9e6cadcae78856cb54031e656b9c3d68490f955a02016cb40862c680eaa87eb5cf5d2c15eff15dc284bd5ba43cf9409b0ccb)
    (k 6 10 0x52a4c51e70a05a5a4d1e02e97e301b3c3ce90f34703e53afe4d9826a48805afd72f21d40306099e0e5729f181633d466b0f92a4cec623)))
    (splitAt 77 (splitAt 103 (k 5 8 0x2558e34042146f968106741ae428419624)
    (k 7 13 0x52634f380486b99146d0d68319b150399a2df486b462d8c2b4ce94379e18d627a133a3cb29aeac22bb1c7354d1d40a542737c9a4c0b3440b01a29e43805d1334e00bc8e0e56f933a0d6b31be4b340b1a623))
    (splitAt 83 (splitAt 57 (k 5 9 0x3d6cbd501130539b58de390a1668a2d1226056d78e148e831194d63d023c288d8b)
    (splitAt 67 (k 7 11 0x2aa34c7c93a69cee72728cf2299b2d3124902a278aa662a74c577937d9e4ccbaf54dce89c23cab62bf2e932912617bcf5b2c5614498d794c12097a11d0d6154caf1890d2f441e365159f3)
    (k 6 11 0x7e5b874f2dca73e53e62b7c1aedfc4201c4a62b70ba19e4f3d59a4f9ae728c675036565ca60b4cc86984e6e3441f30182273cc7334bd0ebb1723)))
    (k 5 7 0x728518d33a0db80b040552c5803acb8df2c5864f1440162006f19b15030446759f3))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p67 : Impossible (0x2000000008120000800000000000000000000, 0x20000220240220002000000000000000000) :=
  (splitAt 122 (k 6 10 0x3b412f5d4c2a9b4d3a61390d8095ae2e4c1ae19bed61d501a6d17b5a658407a258afaa46cac3aa4b)
    (splitAt 127 (k 6 12 0x32f531721adc4e6742a1ab0f3a25067cc8698f1950345586194f980f76b172a1d0f9234589b80096a0f864b699a4721eda611c4994d06f0c123bf28c7cf92229945a44c9f39a7a3)
    (k 6 11 0x75af78b00e2a2dcabe1cb950304e804a57cb072a72694c86984eec4ec052a45b642025e8c56bb24a46cb58f5da83e1b0e9689f4b23f595af46e317c3b2cf3074be968b7d39559623)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p68 : Impossible (0x2000000008120010000000000000000000000, 0x20000220240220802000000000000000000) :=
  (splitAt 81 (k 7 11 0x112c31687334e988cb37b031a36520634fdcc4b84882af098ae4a75dce7998d8a313dada692d1d5990df19298fb2c34701a60b3c43c40d00725aed5631c68638e540a03320ac15b3a72adb29420cba50182c0f2b)
    (splitAt 69 (k 6 8 0xab6782015e9a39da354469119534c81ccb11ac97268d7a392d1259913258570e1802311aceb)
    (splitAt 79 (k 6 10 0x26b0a399224675334600cf88df63699040309ac286acdd4c0d376d319b985630f864368e606803ab)
    (splitAt 87 (k 6 10 0x2b347b9a55d878af433fe5e8bb6a9b3363f1351a69aa68d9be240a9b7036bb0c625acd4e6305ede99a301a54c998cd00f374e5463c118c2b)
    (k 6 10 0x10d922ab1caa818fb24115668c86a2687578a43ca7d944e84a13b58518d39b281c121baa24298663c687574cca9c2676c333dadde79a254d134d033fb3d1bb3)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p69 : Impossible (0x2000000009120000000000000000000000000, 0x20000220240230802000000000000000000) :=
  (k 7 12 0x3933f80e528259530656e50d06ade5459a180cb25976601474aa1578e4732b2df6d150cf264c34a3178b371a71cb395903cb4d12e0f69a27d07ac58034ad6680e398de1d91600e4b24e9e44a23ad0ecc6b)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p70 : Impossible (0x2000000008120000000000000000000000000, 0x20000221240230802000000000000000000) :=
  (splitAt 103 (splitAt 87 (k 6 10 0x5e6f2e4a1c215c5965e0d7e281ad16fb01845a3eb924f8fdc92a30a77b516f570089a16834cf2b44f66649d3ec998dd28e6634c6c0c9204ff9fabf33da84219449ead46c3)
    (splitAt 81 (k 5 8 0x50099a191f101b5de680368b01ac3a1f8f158e232b)
    (splitAt 85 (k 5 9 0x29928f86fbc159e6ea25dd4688720a98ac979b4a7ad4c8b)
    (k 7 11 0xb9a7c45aca24d169960365f399319a0086cadceade69f01837dee58edd4f9ec6a6f923ce5f464590d2bf0819314305018e683091b2a9d0a801c49caa10abdf43056630ccbea75a87b0cae4b))))
    (splitAt 78 (splitAt 127 (k 5 7 0xe6bed6100ea26cd149ad64a75fdd48d35298b3)
    (splitAt 115 (k 5 8 0xe52be9680cca0051d3ca55d968f6604134602d743)
    (splitAt 112 (k 6 11 0x36581f1d50819a722ec9d58b64f4e9c8bf18672ba5b04854196b0f870971a944e4333daf475d3845b65286b05d0d1bb3)
    (splitAt 94 (k 5 7 0xe4a81a054b5aad76495e60b4704e969119e014b39b20019150b3)
    (k 6 11 0xc34a929052bb45565a2c9826b54364bd1e986634d4d70b1a18d2ad0b4ce2896ca9c9216196634ab6198d6105864cfa5bc3d165a502b)))))
    (splitAt 68 (splitAt 143 (k 5 8 0xb340425d982413ecddbe8e9603b722cf84a7c03e8b2608720fea1640c50bd87c3)
    (k 6 11 0xb5f034e3547843f968694a2d54029fc4169976e478ee434c954688615ba7c6c319b69c200fc40f17b254d1d39d3b3e4f51a7ceaccea4b51a75a2c9e2cb7fa5156d53853e18b3))
    (k 6 9 0x31454c840a9a64e913a1592157b30668dd9f2ab707abe50699c8e4b71aecc659b8d62fa3e9d162a70a7c3))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p71 : Impossible (0x280008120000000000000000000000000, 0x2020000220240220002000000000000000000) :=
  (splitAt 155 (k 6 10 0x39646aaddac988345452a4f259f91e40e794181755c23496e874502f868a60d7cb76609f74602154cc542f20648e7c9f500434e62be7a72f6a3376763)
    (splitAt 149 (k 6 10 0xc50834de22841a0b762d1e1f710a1a211d9e91d70986d76331b000203af941b0158d369400b)
    (splitAt 151 (k 5 9 0x18dd0746379bdd343b33e70b9eded767a4e1b73f9a6d76384280b)
    (splitAt 135 (k 5 11 0xcdaa9b9de31532dfe87534d574988dd2e8bf0d7e6a93ad2da6b4)
    (k 6 11 0x186d104a36892131a22659c21407c666847b48ecb1b4db0759cd424b33672350b9b049d569b4db3816d3b66736886b56884c568ad767b4f4b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p72 : Impossible (0x2200008120000000000000000000000000, 0x2020080220240220002000000000000000000) :=
  (k 7 12 0x31951a28e553c163b4e97bf12692bf5f5da6a3c2532c9921d8a39e18744cd5f3b7af0d42b61e146768398edc23a51c0cd54e5963e04aa933140561cdd3b5e1344c98c312fd50879120a518ed3a021a7ea1ccab)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p73 : Impossible (0x200008120000000000000000000000000, 0x2022080220240220002000000000000000000) :=
  (splitAt 139 (splitAt 77 (k 5 8 0x1c68562a5faa960d968ec028f3033196679a25be2c135241c31dc0b)
    (k 7 10 0x62478adb2619766ebd7a118638bb8a6ea54d368ef5a10544fa0c34667915a82c995207ca828fca828ef5a121668150627d061c0d1baa53d43ba511687d5c281284909c285e950a83bc8ad40a58974187195553d89028e07c3))
    (splitAt 103 (splitAt 126 (k 5 9 0x3a514b280c68953a9bc1d9f4d2ec14658965951c670a0bed013)
    (splitAt 122 (k 5 9 0x8913da6ad34a51b4cb4c88f86051dbf96d34c84f7e616d3d76942da5103)
    (k 6 10 0xec81cc8aa123faf4205386c9505405c678e0f6509c3d025950735da8c8da691ccb5523e50d38654959e598279e5469579bca93b1788451c349aa32b0e703)))
    (splitAt 109 (k 7 12 0x6a3b686c012540a45ca6c5684bc21435a7e9a50af2b6946e9805404eb695403593833050d49f2768a72084c596ff482ea48ca9685d57485063542d16c2f351438cdd356db3fa41785bb5b0c4b)
    (splitAt 151 (splitAt 112 (k 5 8 0x2803be925df01822e53556384f84149b1aa7869ce92790e2f30a7ca042d1547a3)
    (k 6 8 0x2a5572b69068935cad0e9c54d5e7902796c97add9a56cb5504e94e61348f11b05a3b0ecc2b55a479aa031a302b1e3))
    (k 7 10 0x1f304b06a1c65bb90ac4b819ad47df334e01ab0d2b54e52a42b53e0949226a3a9aa922604cd58e1c350e70d7e1aa0c4b8184d61e1556a0604c12b7aac0a16304d374694341aacd6a39670b4be009de702081a28a47c1a2004f6135a575fb)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p74 : Impossible (0x200000000008120000000020000000000000000, 0x2020200220240220002000000000000000000) :=
  (splitAt 103 (k 6 10 0x146fd7104b68b24b136b249af37fa1138685ba633437295b0e1bb0b327f92c985374a8dd61338605aed76237c5dbd9229bab002a2c5267bb2abb5a01465a013805f0f4b)
    (splitAt 115 (k 5 11 0x767172bec9700787a5be1d9b7d97668e6a25c0dac19aa1614318a803286062cdd40b)
    (splitAt 85 (k 6 9 0x62f92d8746c84c1d4256d61404e9e180c91328b0a0b34c8931d288901379cd33f8e870a2cc66b4af4b)
    (k 6 13 0x682bd1001874a0be329482a067f1b65498168f96006d81bcc13a3167899e0bc3cac4cfc76c996159652bc5a0d9818033f8e4b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p75 : Impossible (0x200000000008120000200000000000000000000, 0x2020200220240220002020000000000000000) :=
  (splitAt 79 (k 6 11 0x176fe5e92396861932f94451674f96a3f24046863a3d89f298e5a1cad00e171b2b5a511197e5f2e5000e2edc2310c7a369a89627ea343a7c3)
    (splitAt 67 (k 6 11 0x971b2e04a631c9332cd82b4d0190c1f2a062058180cada6a141c111b1073256201e2460ba7a660080a72b5f8884017f98eec442c2b)
    (splitAt 85 (k 6 8 0x6d62c9bc301a099075f03a6ca092e734c445a678066299664bef3a4d091c0e9953050e72870cbbcd0fcb)
    (k 6 10 0x36c1f82ed01e4d8a582cef72a663748f3210bfced6c4c8833e5c735ca1f9501881a2b70cb659182b17fca03054c88062315b3f05ca378a6445475aaf2d8b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p76 : Impossible (0x200000000008120000000000200000000000000, 0x2020200220240220202020000000000000000) :=
  (splitAt 85 (splitAt 139 (k 6 9 0x3a43987ac89e94e3227a570bb9a2df2d32e153d09804b15b45b0c56a04aae7e4ab5160b2038f5a2f861a2b155743)
    (splitAt 109 (k 5 8 0x25408b48445a2fb69128a1446a5b6d5522c46d65361119b3)
    (k 7 12 0x955a04cb7106cd4a8a4692dd3a2167b94014c13873612e842ed4405304d9f822e8c59db3bca54285047eac7b24a4a0b32665376f42a2d0d933ae646231511450ce00e8c59f93b5dbe1529421614b5802cceb)))
    (splitAt 115 (k 5 10 0xbc99e105ea70a2cc56bd6070503a0cc854c52679166340f79aef438163)
    (splitAt 103 (k 6 9 0x2281b20315dbec679b1b5558a42f2034afc3b4280444d54f2dcc036daa33342f865344fe39aa123be566c71bb5ba58e8a56e344fdaa1e972aa32f02c8b)
    (splitAt 109 (k 6 10 0xcd750da0332202a62914d7efb6aae1516ea05a160340889e2678af865362946ed60555e343069e6c076b3cddf509c342cb203c5002c8b)
    (k 5 8 0x22f8bc8105fe1b295fa91e8be1142b8af4bd1aedb1c3d78fbcd17c40b242d18b3)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p77 : Impossible (0x200000000008120000000000000000000000000, 0x2020200220240220202020200000000000000) :=
  (splitAt 33 (splitAt 77 (k 7 12 0x6350e8aa41640c29b6c04a3bc99234d9c2459ba9ed2ee812bd2dd9b6df2dbe28880691301aece3994d62e6c163a58e59a1f252bd2cf24405b16e344b9d36d621d0b36dac43668ba5eedf282e4b)
    (splitAt 87 (k 6 9 0xa7495684dd20222e3986d4ee2cc32a91627362c329de142929085854dd9cae0a0950b1e8250538269a2ce4b)
    (splitAt 82 (k 5 7 0x4c127723d56953754a8292fb29c057be17ab8045bb3)
    (splitAt 112 (k 5 7 0x14eff3d38edda68833f2ab392f72edf7265c534d92f1b8dcac8b)
    (k 6 9 0x2b7a88f056e4ed22d393b68b4f2a6ecc958a396345ea2543f578c272592b1752adf2767b93af3c94c7d5258ad3da042322ccb)))))
    (splitAt 87 (k 6 9 0x146b155110658f4e7f930178d0c8f348b92c26c06cef3f580030b0491e658ad8e3660663d188dfcc908b074f4e609a20a02b1f4bd1bb3)
    (splitAt 77 (k 6 10 0x195ca6459e943331ba49cd1608122cf478a83ca4b5c8b34a1be8f28e60362bf9682262c32c7c700b)
    (splitAt 75 (k 5 10 0x34d62a38055a004f24c4ecb1d8ad3c9d75125bb0035369b14f940051e4cf0310c405a3)
    (splitAt 79 (k 6 10 0xdb4e9e4d35412bb106a43a58ed469d1d3e5b5345ea5648621d05699fe58224e8b21b20974829420849a2f84c8502b7a43ef2eccc7a3)
    (k 6 11 0x1c699fd45880c698c07094ef1c62102b6864a9c0192c8ee7b142dc08468ec6a96a0ac534ee636b3ca5ce467579a024c183853485863d1bb3))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p78 : Impossible (0x2000008120000200000000000000000000, 0x202020200220240220002000000000000000000) :=
  (splitAt 147 (splitAt 169 (k 5 10 0x1d35fa1320337c9502f50ece2856e1febf6e42f50ece2acb0da94c368170e1ee8a423)
    (splitAt 201 (k 6 12 0x1b441aa164a4942ca9de5eb810290843b3f563996d9860ec33acd5408024a605a61b455d988a9a85e162be76215a4de4ab6b130acd4b8c51cecb)
    (k 6 11 0x9628b31454d96852835008588766b963e032cd5408024a605a61b512ecdc6850042c569904785b6441d6cb659e7adb2cca50c4920adb31cecb)))
    (splitAt 132 (k 6 11 0x79ea63cb32582e9debdad73023b38530b4b2cbcc9d815d0dd3bd159979a98d062a07d8d2248326929c27a5a3f1a250b98d350f1a34d51e8e1d2e13ac412f8da281a01603)
    (splitAt 142 (k 6 11 0x72fb42bd1006b16d9e26c36cb00e707e6d98a6c85229a9931527534f496bfdaf9d672de46d9e4cd132dc568d3e9d7e09bcce698e58213535e68962dac36c1f0961db3)
    (splitAt 112 (k 5 8 0xd97e61eb95cc166b50b0e66b438cc0dabcdada6c38ced4541e94c16b953a7eeb4a3)
    (k 7 11 0x6ac052210255af8c17282f40d358be1c6d50b42785690b4a1aa069abdd6a6b4ae369300b01b531ce125302563db90e5e830aaacd72ad50b0b45619e547c339a34b4a57846a04a301d13)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p79 : Impossible (0x8120000200000000000000000000, 0x202022200220240220002000000000000000000) :=
  (splitAt 125 (splitAt 115 (k 5 6 0xd4d489a91f6a968a35cb9234296b7cb573e00e8b)
    (k 6 11 0x4a54853e417f84a6a753619675fb148949bb329a4414d1452cd1af4828f520166b47e8f2f14b3a3076a5c734c9acd11752516f345de68868b967795270a23a6e90a68a2f2e4b))
    (splitAt 149 (splitAt 123 (k 6 9 0x75a99c3c29695aca9325484e39d2a97952a422d34a62ed502f775b44c4aba20ad3284e2b4b)
    (k 7 11 0x3904a53b3b592d1a3a5593168a542b0e39dab252a4b522a429146a5551316998e7b5a6488e9c6e8d4a0b054cd520e6b130885185041e09ade78a2a56a5c66a819c7a262f4b))
    (splitAt 161 (splitAt 135 (k 6 9 0x5adae0e4f846ba561ec2908ed70e61335483d2d322368b9994d6af5545a5a65a9259f18b)
    (splitAt 139 (k 6 9 0x28d9e5ae1e6b79a6d356a7c288e9c2a54b345f0c7356a15256a588d6a6345f062d3341abf05f14ea1c11a2f84ceb34cd0a2516f09474a84c0b)
    (k 6 9 0xaaeb407874a45009455d2a8e952f8c88ea6b174b1cd46db04f0c73a2e52279e1123ba9605e2d147753e0b)))
    (splitAt 157 (splitAt 123 (k 5 8 0x642ff52251a542a94736485762e168f352a50a588c36c2dced33ccd4b4b)
    (splitAt 139 (k 6 8 0x3130ea14c4292cd07351963a343c429b1761da2dacaaf82e30a9e345ccf067352b958bd5d9b0d4b)
    (k 7 12 0x395121c4c80f0694aa1c51a25821ec311ad862a1a8da2b054c18ad8e297b5b0d71ac75af66cb3cb9929c265993c41d3c1b8d9add64473458d10e2e7c10a18250895b4d3a610d799d118659b2d8b35501cb24a8586a5853)))
    (k 6 8 0xaddbd3214e46b16971982a252e545307d1699220126446a5aa456d8022278c158840ba2d4829eb3)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p80 : Impossible (0x20000000000008120000000000200000000000000, 0x202020200220240220202000000000000000000) :=
  (splitAt 127 (splitAt 85 (k 6 12 0x15a95ce89963d99a841c1b6e02e20164f3acb374a203ad3222984c3af2ea68b725be5e8d14aea0e6b33dca0267b9404ded9a25699b9d763)
    (splitAt 87 (k 5 8 0x11a61b9434ce73486159ac0d552bd2a8c085803448cfebff949e2a913551621683)
    (k 6 10 0x2f90289006405699e93e24dc4195714e5e42668841d566ac04940ed148ceebf63b6bff94c528089c3942b4010ce856f7107b5a2804763)))
    (splitAt 133 (k 7 11 0x4ba7844e25c0664214a248351a753c102941942462eab15de4f7a513f974b021982890c8aa00280f468a75bb3c5db88c58b14d10070e06025a2851570981d8cf36c262280627f5f1d2f18385209676310bd0017c3)
    (splitAt 115 (k 5 9 0xa9cc29e235d8c59ad76e004691d478385425054830c81cc954800ba53622ed60563)
    (splitAt 139 (k 7 10 0x1f380b205a0859a408a74e954ea5fa95382002f468aa40455c5355f0a660b0a839af54acbc74e1515472ced54b766880452a629121920aae15d2c3754add9fa6a8c32d22d8f4300170d8b)
    (k 6 11 0x5c8ed824281aa69bf90dba96d3e76a0b518ed26426bf6d6a495bb7359609f6a852de12265902cd98a68bb552c46bb2c09ed352b69aa3dad8b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p81 : Impossible (0x20000000000008120000000020000000000000000, 0x202020200220240220202000200000000000000) :=
  (splitAt 133 (k 6 12 0x1658b8815da13c31898d6449c815a2790f47899e540583e083b0964b1ae468170ec772362f76495d0940aab4489c086be06cf162b16ab34e892f8653)
    (splitAt 123 (k 6 9 0x25250065f502c790e94cb41162b63819051380ccb863b89371a43aae2896a106f5205e03516a9f4949b17c3)
    (splitAt 103 (k 6 9 0x29ad36af91b45ed6e920a374556bb68f86eecfd6db3587c8cb172264ce18d649c4a9d1e19aac15dbd50d78f0f4b)
    (splitAt 108 (k 5 8 0xb3a7e2e92567354256876f93406359a5326cc33a5c73)
    (k 7 11 0x95d2a5038d6b9520215a588d8e6d3780d6d98efcacdda6c73520d66371a49760d7e5ad6d34a9c0d222df470876935151bf239fb7472cc974a8b40d6f31530edf172bf5eaf148b21c0e9b4d1bcd214238e79783)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p82 : Impossible (0x20000000000008120000000000000000000000000, 0x202020200220240220202020200000000000000) :=
  (splitAt 103 (k 7 13 0x1f91531e594d02d2eef8a8020145f65c6b31400dd83595331aa425bbddcee98d1725ae68a00029a742a0d7636c81d04958d1ccd33c48ec54e8f27d95610eeabc5b07cc558bd899aecaae48c6e8cf9c3)
    (splitAt 82 (k 7 13 0x2cc9e7c766871a35a2df6d3785ae9f3346baac150214967cd12ccd3094bd283555aed766894292f868166234f9a14b01b1c874b9106b71a471a557080d1a1605634e1c501688b74bc0855e9d834c5218d763)
    (splitAt 124 (k 6 8 0x472bd48f9482ab84cf72a427cb766d34b9c9321678112ec9ad16e2ab341c97c9208d568c8cd3a38163)
    (splitAt 96 (k 5 8 0x1ed4a2a6855705182bb7864bd160462348f951ccc6817e5b9a2c7e3)
    (splitAt 110 (k 5 7 0x34a876e797605649b1e325d2a3a0fd4140f760d7c3)
    (k 7 11 0xabe06f3659e5582a5462ce6a10bd00166346839d951a2d0f1a1e3758580d643a48a42f404369ac7502dfc744cb99e5bb966c00dd18560b6207ebb4842dfd74b6cc7341a290cab1e311a5c916054a982c8f2dd99a541a42b4292d6b))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p83 : Impossible (0x20000000000000000008120000000020000000000000000, 0x20202020200220240220202000000000000000000) :=
  (splitAt 133 (splitAt 141 (k 5 9 0x8de0291aee6d54570764951629a2ba70b4781293)
    (splitAt 151 (k 4 9 0x56f80a8e59f4a95c1011646b)
    (splitAt 147 (k 6 10 0x6d5027bcbb7f124c4c3954a7ea05bed7a09e17a3162a5da58f4f1de4b85962e482bb2ef234b1c4dddb90deaca7092c6b)
    (k 6 9 0xd215d7223552afa74a3405dad172a12a5a20156d2aca75b6f77acf4bc5b5aaf808dd1c04b5cf11f8bc81fed1ae59fed928e415d3))))
    (k 7 11 0xd2c7f9016b3f3e4e37cf91a69f2f999a7cb0bc19ad12f200d352b34f9f1ce6b2c857da69bc06b62fd52a389911a255f80d60593334ef13274fd44f1c69b1c1afcbc9a74d3c9275c6b8e60ed639359a5335517e508e38059b3))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p84 : Impossible (0x8120000000020000000000000000, 0x20000020202020200220240220202000000000000000000) :=
  (splitAt 169 (splitAt 133 (splitAt 141 (k 5 8 0x5ac1251dbc528d11559a608292584d76f25c3)
    (k 7 12 0x1790269b24298a2670b74c2945c302396b44bda2f28a59da6f225d15b355a5e0256ce9786970a1b429d177bb4c9569f6cd3cf3c9b6b12ab44a9fa80d767c3467db57683158ad92e1d161b7d787a59662ad9e53))
    (k 7 11 0xed1a8e2112c706909b2b4cc647dc22a212ed4217db8d1a36e85bcf070a56938dde0d7358663b8664b36ed364829de4468449f035f96591bc3688e38059640b4913c72035de6399646ad8a442d8b))
    (splitAt 133 (k 7 11 0xa80f3b8d020065f572b110d330c8447e35126705a3767ca24c7c849d46582f500f4496db64b4793b05224f15d84325a84c029c2ccbaaf1d15409eac80a80d32ece2bbce292d767254584d9677342f25ac5817c3)
    (splitAt 149 (k 5 8 0x18a3792ef1c6f9783948809aa4d6b554a046b9ad32141a62d268ed422d08c680b)
    (k 7 11 0xccdec580568d7041402c58f13c26b05ac088b925d85346b62dacd30143b79294c9473100545a16690a088abcc7369ad3549a4d964733c80118d2d6d346fbcc73c1b4d1bed65bc739aee689e38059b3))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p85 : Impossible (0x2000000000000008120000000000200000000000000, 0x20202020200220240220202020000000000000000) :=
  (splitAt 133 (splitAt 85 (k 6 10 0x197cf9ab04b60e997c3f3927694bd87e4c9fcdf9a3f504f861aaaf14f42e092999e8d1a0542850d12b108f042d06135b6d1744d002052428aba4f0d460344526468ec253)
    (k 7 11 0x52533f8c94cb25321cd12e0321a25135fb14a1708d04683458e31426195fbca4f1144755c2bcc9b47933b68111eee77495164055fbf50e5665e609023b18e42b168fd21c933455e11c29461ef29ca932bf68de547642342b9e779b629217c3))
    (splitAt 125 (k 6 11 0x34ca7113df8bc62c08899a44a59db2954f4a958ac0ddbca628f88a54f84732cd774550c38606c58852e5244ec138d1b3)
    (splitAt 109 (k 6 11 0x5e468d945791a36516f30c9b71a11b45f9699360518b0ce3c302e176ff49651451102804214b)
    (splitAt 141 (k 6 9 0x1cd02404a04be68b518a74b4553ec2640b11a2be54697e069bc14e9494c098b14d57015a82c6206b)
    (k 6 11 0x12c4214fc54eedc29f303621014f26e2a5e35795381131619e005e96a9020be36e57806bc5839cdd0a505865d85922de6a5a58674f02c068500847236c4d22e0c0681635933)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p86 : Impossible (0x2000000000000008120000000000000000000000000, 0x20202020200220240220202020200000000000000) :=
  (splitAt 125 (k 5 9 0x75aa43e45ef96a111d68d66c2a7937c989a923459a90d925c254f7cb1113b1fca4d9bb3)
    (splitAt 133 (splitAt 95 (k 5 10 0x4c88f34c13275f97ab1f876b705eeef204a5a5eb57f00145e53)
    (k 7 13 0x5936e237813113ad1c34b2c905e28b21a516e91a3aabe4b861ef29b6de033ad6afe017d90e46bca75fbddb0cabe4b84f345bcc976112c595eab118278166cf60fce66953833384f00a31d2a0906db6af8003828e974fb02129bb3))
    (splitAt 141 (k 6 11 0x166a9130a518b39a15f8803582589070aad2c5684d0ac56d9725d2a1cabc95815b5588d76cf14fb50a3176b25c6ff0c922a58ed64bda8528e8351e5bb3)
    (k 6 9 0xd3526a9416057911aeda27c8168c56d57a5a2517e31734bb707ea54fcd202c40d7293535a2053b192e90178a1b74b76266f35cc46a5b53))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p87 : Impossible (0x8120000000000000000000000000, 0x2020202020200220240220202020000000000000000) :=
  (splitAt 133 (splitAt 85 (k 6 10 0x4b60eaa6c11d1d32586f6381d33379b875e433fbc26d297db3b52670559bd192d1ac0948420e906a915d1c8db613219a53f1b04f99603459d6a3)
    (k 6 9 0x4244f8ab901f8c94520332f14c80087299a056190c4eb41aad62da113caac9692d3ab9df2a04a6d68a23b18ad23a114595e58e15acd8efa28f52bcdb342ef32c029e7c3))
    (splitAt 149 (k 6 8 0x4daffbb7bc91fbdf40640b8e729bcd8cd6cb00514b0211e2f9eedf8151a6e8662ed41d8c086b)
    (splitAt 141 (k 6 10 0x29abf858ee353a6d3046a9e03594da2e622d8cd223c9c13b33c91e9915a44dd9c8da202e18a588a9c73)
    (splitAt 157 (k 7 10 0x4cc112d1e05aa42f407923e39b1080a6d3605e58b448708283a11a96f980a0ef7c85046a34f8c58adc04795239ed66a04e1aa30614bcadeb4d76a1cc4d70d4a58f021399a4485767b4c6b)
    (k 6 9 0x38d823a76e346910192a3170976e45e581113b674da6470448d3a3afbc25358e7e5bb3a2d14009b6eecc4e5962d4b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p88 : Impossible (0x800002008900002000000000000000000000, 0x220260220000000000000000000000) :=
  (splitAt 69 (k 5 8 0x79606012e38d92fdd98091582e4d28fc72ac0cb)
    (splitAt 78 (k 5 9 0x266a84ab0b27d1902b412be395167e4060e2b)
    (k 6 14 0x2a68f156d9eaa78e0b9fe4072b41ac9083c51f93a4132855b54fd433aca9ed98387506ce461b50177fcfd00fabf58a718c168cbb9e66b41f564f174a0f16cd1f0bdcd9059308b)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p89 : Impossible (0x800002008100002000000000000000000000, 0x220a60220000000000000000000000) :=
  (splitAt 147 (splitAt 96 (k 4 6 0x224c6ff364bf38e3cdc59002c6136c556a3)
    (k 7 13 0x10fa8ed66e82396471a4c361d32199257f993851e5c78932e89aae0f758c3aced92d2c106fcc1e3e009f66af51db36491e8feb236499634c557690db305e33271d9f2aae1b3e6a40ed21d8f94c603))
    (splitAt 112 (k 6 12 0x22f8662eddcd8cf9b1e1788fcfcf9c298723c480eae522acc8e25e3c0045f5b6d8e25e3c2241b2af79258c86aab5e4884556095865c6d8fc7885663)
    (splitAt 122 (splitAt 77 (k 5 9 0xa2bd465b258536220501dada8fb8d9a69590c3321c78b67fa03fe48784c531893)
    (splitAt 67 (k 5 13 0x10a9507b0a8d60c48d4957866a93ee65f64cf15a2dacf52f371bcd9a571c7544d3105893)
    (splitAt 57 (k 5 8 0x31c7c8e9b8c9a47bcb926445ea5c705e2e2c7aac22b)
    (k 6 10 0x94f658782a7a98ade6b8f1b1ea9d72a02a0d5fae2b45b1d8ec8fa23be822c3cd71dd344488bd75c45be447b4ad38dc9845c16aa4761ee6396471c53))))
    (splitAt 142 (splitAt 77 (k 6 10 0xc9a6f831c02257091e44e1ba588b668a8b0cd192665da99e2b048bf32371da91f536007c4a951893)
    (splitAt 92 (k 5 8 0x1536783359e40710938c8b208870b35d5b264b9f0bbcd2046c6c3)
    (splitAt 82 (k 5 9 0xd4d91415771aa2c6137c68b6cee386ce24fb2622b)
    (k 7 12 0x68d264ad8665216793a6c9a6cc91a6943cfa2a689b1f64f8cdf2ac38d136a638ac172a2816c624cf2cc5dbe35da9b6c75343b64386ce24d525c12188ad523dd952b1a12f8d52348ae16c0933a723))))
    (k 6 10 0x1c9da61c09ca5df92e348763c2f7322c9d4a93e6c3c4b2469a38393a710e0b9b8d90243e58f0bba6c9ea1afc48acde8b6d2b9c4c3fcbf7b25e093a94e03e4a9f558755d13)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p90 : Impossible (0x2002008100002000000000000000000000, 0x800000220260220000000000000000000000) :=
  (splitAt 107 (k 6 10 0xacaf08e6096b1f8b12404bd48117985a82e7892bed2c3b4e1604b4a8e89da584d1f7acc8f94c6958a982169ac90d4603)
    (splitAt 147 (k 6 11 0x875bc96d7c163d5c1909085b2b2fdd98811ca704aaeb6da52b2a63902785e58c99a24c09394c8f99ad9657eba1339225f159f163b265b3e5c66be6788945723dcc3ad0b)
    (splitAt 112 (k 6 9 0x119e3d2924009ee4c05782e7095da849c21db3c7a8c5138da47f095b643bda552fcf0bec90da603)
    (splitAt 132 (k 6 9 0x336c5124ea69a1336952c4560e93a9739d09146a9d2f1c166b7ebcb0d6db3522172351b80daad06e8d56e9933)
    (splitAt 142 (k 7 13 0xe56105f49a7ed6295741b4984557a7ed03f4e69a12266bc168376906812c12447f47104d92135c66cee988dafff26d34dbfa7cb34e4ba64cc36dd7d52a454d3aae817fa08d8a119d06d5e38c99c30a2bcf4709d705db3)
    (k 6 12 0x11b6d5c9f8024d50dea5e090c1ad5e58f0f022a7c171fbaf14639024d2a58665e264fd40f109301b60c755d13))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p91 : Impossible (0x102008100002000000000000000000000, 0x802000220260220000000000000000000000) :=
  (splitAt 107 (k 6 9 0x110195e368013c8f35d375122d548ee228069543555e5111d32c3027b984060a1583a7c56e3eb)
    (splitAt 147 (k 6 11 0x226c00a3afbf15074d548ea388b992d00211d92639a755e695ca613f5985da844c5e769316301da4d804b0a971850d375225ed22132ab79b34b1da60b07ea697885893)
    (splitAt 127 (k 5 7 0x2ed2389e3b5f8a39bd1260492bc4e136604ca6f173614d7e743)
    (splitAt 122 (k 6 11 0x36a6d23c034ca0bd4988ad26c108f5566b4a8086cb1d56f369b7826972757999333a6534d6f2489af144175584ed29793729b7432e28a99ad2ae4d5fa5cd3)
    (splitAt 132 (k 5 8 0x54f27699586d72e9374846fb579e16a9aa52fa5f44b63315b93e2eb2c3)
    (splitAt 112 (k 4 5 0x2d36912d088813b49b3)
    (k 7 12 0x39364fcb6381384d72735aa54dc988aec412168d112180db04c36953cb6c890e826c57f5b2b882b180c9489a4036098bf5db3c4cf15824521c6a9d4913d212755aa44fc25489713f09c9aacd68e101364b0ccb)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p92 : Impossible (0x2009100002000000000000000000000, 0x802100220260220000000000000000000000) :=
  (splitAt 130 (k 6 9 0x2a644ced3a00d019b4706644ca97b55769a108f1912755a648e9923ed3425d719a266e0046bde00498ed424668b21c64aa323580150145f8d0b)
    (splitAt 122 (k 6 10 0x1ad23b83a122244878e4db2535c99b329b0454bad2f72648491019ead5633689632a1adae217b582e0c84880ab)
    (splitAt 126 (k 5 7 0x45d0c9bac168d75b6eb2f1a38db2bb50a4635b9bafc6791a577da3ed2db444201340ccccb)
    (k 7 10 0x5b40090af0409c659bd723375b2407ab5c42512510d79a66eff005c1ada13688a9dd78cabda74a9424748d4864dd7e38db6dc782402e944311ae36c84cd9305b26eb018964b44f4a6533d7680eb6b32ab027b906551510b94d02635a10d3))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p93 : Impossible (0x2008100012000000000000000000000, 0x802100221260220000000000000000000000) :=
  (splitAt 153 (k 6 14 0x3530df4227ab30c932a39168964a563cb2117551d1247221acc8a982681a49b91675637581d7988ad33578edc409daed74380abcaa3020d66485b252aeb)
    (splitAt 148 (k 6 10 0xb4f1f40af11b01e839a27ab2db17d1cc64b6820da3c01a41a2595304d0b1ba8110b64dd643)
    (splitAt 163 (splitAt 110 (k 3 5 0x3248f478c91c6b32)
    (k 7 14 0x26dd6d7f3a2d11f5f9c241e8bcbc6e4e2caf74c01af39a4c9fd39187a91057b9039ba59b90639a4398131da87c15508da2d32878d74b48a3243bad463b57847ea25ba5b4021174a990274db6c9175188da431e7137c18a2743))
    (k 6 10 0x752da04a3bf38dbe764a8cf6d0cab6495f0068ca830dd7e888f9640e74b17a242aab75bacc6d91be93afc0250e330364dd643))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p94 : Impossible (0x2008100002000000000000000000000, 0x802100221260230000000000000000000000) :=
  (splitAt 83 (splitAt 148 (k 6 10 0x62dca0a3222a1b641cca3ac66f1eea03fc913d000e64b95c8c66b2708398cd1a7a9c2cae540624d92c93ae75ca8935595a1c56632504d101304b93870a8643)
    (splitAt 153 (splitAt 107 (k 3 5 0xe5fa60358813)
    (splitAt 149 (k 5 7 0x75adb0009bae6d12dc9aab0d9345caf24099b0486b)
    (k 6 12 0x44892d4090076f2409d0c1344d96b8e0560785a664e650109c65cbfd55774c12b96004b523991d61743848d78cc93ac4c9d63bdaa7260b1cc89d2448bcbaea413dcbaaed6aa35d14d3)))
    (splitAt 147 (k 4 6 0x1d578a7061a2694ea24cabda)
    (splitAt 149 (k 5 11 0x46d17816b45bbac3c48d86b578c009bed4a0209156c9552a727aa6cc6b)
    (k 7 10 0x11b71baa8d4d38da25a4cd6c671bed71b508e4c89a0dc4c9dd6d6d741bb4258246866dd5eee3884d49e2bc35a04c26ed79b4d244dc98f3a522f4b77b4622d73a12e9a0d92aae338c1aed28813bad73059b3)))))
    (splitAt 78 (splitAt 148 (k 6 10 0x352bc72010a6b260bba64bad9342ceb64c77d15792a17744364d5e850424d931b439c455caa1209cbaf04096d9a20ed4ac6813479d0eea2b)
    (k 6 11 0x2688020d11a31a34d919844c18489286648c8902bebf0210bc522c5126ab61be8220aeab8db87b9702781027b2648dceaa1c5719f3bae9ff5992eb))
    (k 6 10 0x5272a978f0194340ae920dceb653237293238ae57d244e2854a868021624d13742255e8366b910a9ca8123ba1643)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p95 : Impossible (0x800200008100002020000000000000000000, 0x2220260220000000000000000000000) :=
  (splitAt 133 (k 4 7 0x11e02453a5214ad132a2ec3)
    (splitAt 139 (k 4 7 0x6abca21502c9ed225e0a1a50d44fa0c3)
    (splitAt 124 (k 6 8 0x3244b01b741d68a25cec4d38f93ea45fad8c10a226eb346100ebfcd8fa71a93474e8d8dc473)
    (k 6 11 0x3135f5d66e04f354406a4e0769c1bfc966b4d5f522c00916949f161379363ada77f00a12556df9c993e53644b0a527885f8d56df9acd47aa94d5a1c73))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p96 : Impossible (0x2200008100002020000000000000000000, 0x800002220260220000000000000000000000) :=
  (splitAt 119 (k 5 7 0x79a4730243c8308e24d1d28924d53d133ac12bc4a88e3)
    (splitAt 167 (k 5 7 0x11297caa53e4873b3a297a5012389039e8c1401926d4e2add195156f0c8623)
    (k 6 12 0x44b6d0189f9367701ceb6b0cd285f02578a4770078449a53f4fd2584712430d2471258c11af3f456d2a7c1126588d3691ea96269c689a22d09eb6b0ceb2664b52928c22b)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p97 : Impossible (0x200008100002020000000000000000000, 0x802002220260220000000000000000000000) :=
  (splitAt 83 (splitAt 119 (k 4 4 0x2b50791bc95a6b4a3)
    (splitAt 149 (k 5 9 0x97592fea243a7a1988a0c6be1ad47520c16949a57ab6b8309688623)
    (k 7 11 0xeaa5da82214d98db3825cee93812984737061546ed442133542f830a0774dd638599d5851334880cc73c2c89ea87760a706060987a611ce326c34ca48c8d1eb402435838128b79b109b495caff7962d157064711cd3)))
    (splitAt 73 (splitAt 119 (k 3 4 0x2144f97a126adee3)
    (k 7 15 0x84b83c8902b4fc90e2d33269c6693ac473384b8bfd95393889ee53a349ba475b811822b75a3494e4a570c853adb6f0b608ee9c2ad69ee184277e96e5c7431a0da83008c89b0d96092769d08f15a394c508e76e88638d0b))
    (splitAt 63 (k 7 11 0x7900790ac18acc894f21401799cd36643b539b04de6a516b2cec9128876a3439ab4d682bc4a5088acc64b012ad4876a659add24a0ae38034445783448519c956feaf05806894434182e500053c89cd990e6b)
    (splitAt 153 (k 7 12 0x19b6ebcdcb9f86240e625840052b71b430e165825500e55391a75a474f06c9504b48835c25c25735aad122ad0ac8f19ae3449c3349accb54a675b64ef79a15893478a7444d28acc6db712ab4867342b22fd6952e91413b4683)
    (splitAt 53 (k 7 11 0x424822159a42a38034445704ea1b50a2986dea64b14e342a69ed3825a663ecb24288b71ab45a44cb3d211eba321a0dc691e1b59243119d5ff4a84dd76cd3e4872e9c14b3d2c19a48f8608b502283ae6b)
    (splitAt 163 (k 6 11 0x21c46815866769d7a0d370a7310e378bc485497667ae8f931cd102056e4471caa7830ce8c61bc2e8c2bc53ac4863348861a251cd548ea39ad5691e549e43286c334683)
    (k 5 8 0x314a8742425e1eae82a227554f078c3725ab4c105a331b6dd083)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p98 : Impossible (0x200008100002800000000000000000000, 0x2220260220020000000000000000000) :=
  (splitAt 127 (splitAt 161 (k 6 10 0x1169d7a48624052103dcee5c67529ca10c492304ad30450e640cb94c7143312803e53a424a999c6768a361a6c4a74920834662b534866049a3)
    (k 7 11 0x524e6e1071ebf5401dd287370b1665b70f81b6ddcf83074ee703109eaa1077e7351997872e76e3633a4c1991331b2b028528b77a4607b971873acdbcda4c9366525070ce9341cf01096fb84a019b6fb61933))
    (splitAt 67 (splitAt 65 (k 5 9 0xf36351b80ed4c8050803421fa8d700f52309ac04f31a55d08063)
    (splitAt 161 (k 5 9 0x392a74a6abd09e2a404865c255a57c930e99188d80a903103)
    (splitAt 149 (k 5 10 0x2923c025a44f412dcd5498f2078f0d1e6d44ae46da52b601c167198023)
    (k 6 11 0xf9520f2468705984d0e4a7a803c43865d00581e2ee33491662b03bae5b6a6b50782cdac5dc160b078261e414c15802966f18065230a52c77679aa11fd43bc8fd4c6134499d3))))
    (splitAt 57 (k 7 11 0xd54bd808d50a0e61b599b94ac38899aea4a782e92d44a603e513b07ef1549419968be1c12d16ee12b64a5391b94a782ce6a8401ccaba481f285692ccc87b96390f19cd31c0e1283554694c543)
    (splitAt 47 (k 7 12 0x12ea873606342f3c8b77a70959568a55a810830c3865dabd3e4982cd56b8c072995c01c55a44c2889852c7764b79c0c30e5cec148070e9a2c110e64ce07cbe4c394ea064b5c743)
    (splitAt 157 (k 6 11 0x85a4e511fe47c3103ddb4cde153d7799422fca12151474f26f50e9f5c8c8fa7dfc8a89cbcca66988ec3320e9997291dcbb4f9e534c9803)
    (k 7 11 0x5201ca0ab418091679603f481c791c052849bcd3ae5315d242b91d260ad4ab4514ad82289c39c11964a1c4a4100e8067d27491c0fd43bc17a956137c8068a5e1c8232e84a418479103ba637b))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p99 : Impossible (0x200008100002000020000000000000000, 0x2220260220820000000000000000000) :=
  (splitAt 103 (k 6 9 0x7ede034e7349d709e02326e4a753b5c7c10be9a8b599648e233b5820f2e9daa1755c281b0e1853)
    (splitAt 133 (k 6 10 0x2c8d724cb9be9e186971ea8d0464cc96b013caa160b824cc4f74e2b87cf1427c0a5be78a2af4e0f013eb255b8e0b)
    (splitAt 108 (k 5 9 0xc60826e8c0724eb7315b8822af5639aa95d0e544e65ba9dee09b9290706444c6b)
    (splitAt 128 (k 6 11 0x2f55a90c484b1c4a9184d01faa50871c3044e941c6065d4d13d689343885c5b663985157c971aa95eac73a1a4d8e2dfa90194d4ad55691c0a703)
    (splitAt 78 (k 7 13 0x2d5568796d913e830e0909194ab5218574d8a12dd19d7031a750101d613038a61b519da88a5a12dfe90b8cbd750538a82d180d0a0896517c36c8ec8438634b4db31427dad0ef3e70ad39d40c36cb08814d211c329a35c13)
    (splitAt 73 (k 6 10 0x9a15498adc6305e70a71c3c57043121a4eb2cc5e69ec90a1913c542c1243ab8e14cb305ad3)
    (k 6 10 0x1ab020983ab9e09842607bcf54b234c3c4c0cb2a781c505cb384b1e0a01d32c8d1a5c6c2041301aab420415def542818acc8858ee943927466c9509574c6bcb)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p100 : Impossible (0x200008100802000000000000000000000, 0x2220260220820020000000000000000) :=
  (splitAt 122 (k 6 11 0x172082ad393e267fa9a12d0608e65b4ceb5d062e307c5a29900555a6942d7edeb557cf13da9a7a971a57a940a3)
    (splitAt 82 (k 6 9 0xa9d4179f49c294c12d78b04cc72982c1b2a53a8152934dc296034e9c4aa53826da54f2b208c59c2c1e6352822083934d0beb)
    (splitAt 92 (k 5 9 0x1ac1f4abc4ac94552bf1e1325922cd009d2869da810d4598104d0974461a2873)
    (splitAt 87 (k 5 11 0xf6a1ca6e90a88cc7803885c17abd4917d20a00d52f05e7484ba230ca6c16c913e90b3)
    (k 7 11 0x85ee6a4c5937a44b312b8542e0936c31f3a5851861ce51a49c49d5c97af1349b06d208c7d990cccd439e8fb261986349992dd3a3219c6df3a805666f916717236cc1056d9e3f086983f5e25a20c01ccab)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p101 : Impossible (0x200008100002000800000000000000000, 0x2220260a20820020000000000000000) :=
  (splitAt 96 (k 5 11 0x5289d4504a1ad4a1305129465950d3d70bd5a2700712868e689c99a90b382)
    (splitAt 94 (k 6 11 0x108d0aed371a658d2081304598e696852cb9929375282166ea44da7520a4b9a656f0f430e36966dab59271ea990d064ad94a610523008e8ca68d7359edf2aa4332beb)
    (splitAt 90 (k 7 11 0x62438c911a56254253d2476a135469401de58f3552f2d012fd70345fa838aa8d2a86f37eb282699497aa720c6873d1864468266a4898d76b54c5ebdad53c249106f983cb9c4d92553eb25d2167c3)
    (k 6 11 0x3aee6064b46b0482e37cb5ad931c3581884ac1e2e908166eb25f72f594c395a1cd067b5811fd5204316cacb95b30d468039accb))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p102 : Impossible (0x200808100002000000000000000000000, 0x2220260a20820820000000000000000) :=
  (splitAt 53 (k 6 10 0x3533c1515219952ad14b005624d18240bfd0532600557efd70f35f4d4f52b7ad26bf6db348a58f322d86f2706b414e961a1ae68ea1130b5c0ceb)
    (splitAt 29 (splitAt 133 (k 4 5 0xe9e0e9bbfe8f14f9f4e355bf5a0eb)
    (splitAt 143 (k 5 7 0x1d60427b9824134a15e13d182c1cc99943c3)
    (k 6 9 0x8b6787933cd68f2699e6b4f6fb35839af16334c809a8f2f56102401e053461970148a7c3eb)))
    (splitAt 47 (k 6 13 0x96aaed71400a0493352cd7cbf531a4d0ab9e9310926a970374f9013c1cd12d71fb49b9d709704cd18b3c5222cb8feb)
    (k 6 10 0x116a338682ce8b7dfa99d1b220e6b4e8b6988ce1cb304a81e69d1923479c352d121cbcad40d26b538b748133551f977b799a774f0719d0b3))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p103 : Impossible (0x200008100002000000000000000000000, 0x2a20260a20820820000000000000000) :=
  (splitAt 53 (splitAt 131 (k 6 11 0xc4398bd7509039a3dca50702f3ab5127e0ab4449e2866a6bd4dd43949b64ade79910c46316ccd5408b4239d0560e072a2739b8038cc32213805b749298987d5c3)
    (splitAt 143 (splitAt 99 (k 4 4 0x5ada9570a550e159903)
    (k 7 12 0x7489f448141293c4dbc219dab1e68e981e2940bcd606a259dedfa25f1ce32c200f3748b3d1ddf44f5a63f78540527ea27ad1d546e96640e59dad10cfa1c18ee9818f322eb6fa8b79a1565b659c73533f8096c34a6227cb3050f4b))
    (k 7 12 0x7295fb9a1c2fd11fc40e46c281315a3cccbcdaa4e191fc93296f0cd930723dd30cfca5542139607c311a27850806b3465ee693197ae0ee9d67002c896647b94c53d1c2c2e8dd69570d0ceb)))
    (splitAt 47 (splitAt 125 (splitAt 92 (k 5 8 0x528258296b55444b0c0c94a7e4716bf2dc6b318bc66b)
    (k 6 12 0x94f289296e871fd67b74590c68b6488b5471c62fb20c9c2a93e2a1444f038df22414e3d061c02e7a99a20f98249cbbb136dfadc70883ac1215b338438035687c20193))
    (k 6 12 0x8539aa5d2d62f06e9c56e05a526676aa564f110fcf18e6f94a63bb7cc2d52c1e2b5d2d8e31773b64b51f23cc431133))
    (splitAt 87 (k 4 7 0x22ddcc1752467799e70c62)
    (k 7 11 0x71be7867c86f6db613954b4cbf2ee9ba53b9f056cf315ca32f2da9ba608a4c4478ad866753c44e13a994e34cbf2d19a2626ab21bba5a8731826b7982c133ce095b3465b852cf2934af49a7cc3865f97a3))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p104 : Impossible (0x2000000008100002800000000000000000000, 0x202220260220000000000000000000000) :=
  (splitAt 127 (k 7 11 0x18ad26dd0244dba0c753498459ad5a1ad166c168f9f8eabb7485e88089ec129c2430bdcb1c99cd709a1b243e68b41982611999324cabed8174c88143e6c35f880484ce87c9b6728224d01f355ba3afeb)
    (splitAt 122 (k 6 15 0x189ea3d20a3d84070fb7592574ee9f6b852f1818a8c71933452290608264498537ca04bd176be49802614b4a8e0b455cdd573e490a2cd60b71a24907c719b3)
    (splitAt 126 (k 6 9 0x4b4282c6513cc5e54887a30daa7fd4d5668b2a91bedd0a793096a90b325aa799116f8c29c0cf2f5c4f364845c8e1ad4022910ccb)
    (splitAt 119 (k 6 11 0x15e581d15d1922b7d101ccae8099cd55fe789b2f6bb4bf0574096642a62076923c831758b364f81a2f16baaaf0598530739944611c883324cf8f93248c48a3)
    (splitAt 120 (k 5 9 0x6a4c935275cbe4982cc29440325a2dc29a3c592470cbd59a321b2eb)
    (k 6 10 0x70d8ac3f86933658607a1c296e93a35918939628c70c1cc8862cc55c680d14cb3676953c5917a004a8e3814f5601aaf0015091b344598289081b05895aa952f029a53))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p105 : Impossible (0x2000000008180002000000000000000000000, 0x202220260220800000000000000000000) :=
  (splitAt 125 (k 6 11 0x45a8c6a70f4f04611ef52e3519c91f116f0c29bad4626d3e490539668b4991ce13b7d247324672ce19927288f3a781d32a117a92c8332c8d030f9b8d36830eb)
    (splitAt 143 (k 5 7 0x45b231d289b5a88b787ecdd2c12940e9bab016153)
    (k 6 10 0x4246f34913048004a8cacbd4b0c6699cca14124431250dd4c9f435a2d45a4c8a6335449199640678c9e74f8614cd2bc02193e832872024a1953)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p106 : Impossible (0x2000000009100002000000000000000000000, 0x2022202e0220800000000000000000000) :=
  (splitAt 127 (k 5 8 0x35245c9347c3341e48b84eb42e184c1178cf3d4e3f4c171610ccaeb)
    (splitAt 130 (k 6 8 0x73406ed50e2f0daa5f28021649542eb4cc5e75272c903a0668c97097a01e192cdcb843bad0b)
    (splitAt 133 (k 5 10 0x44ad611cd13e88e73aba82d568acb352be8a56eb4add22544c3)
    (k 6 10 0x4db2c636b0dbe0b8e6494147a1312ad26f9f0b42d54abd2cdccb6381384e96d45e6bc75c80ed3fcdbe875b4e825c167913e841f14a584da242d972f0114e25769e3bad2b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p107 : Impossible (0x2000000008100012000000000000000000000, 0x2022212e0220800000000000000000000) :=
  (splitAt 127 (k 5 7 0x112c8b38206481d216ea64bad16f5102a60b4ebeb)
    (splitAt 122 (k 6 12 0xa5a5995af445d91866a49619579ea9847a9261c5cdd41197c76a2b31aaa9f6babc74a3900d6894928cd60f52dadf307a5643)
    (splitAt 119 (k 6 16 0x6a409e0588b4c29603569490a93e084d25bad1694946ab44b7a56141670f52940e211cdc2ef44751a55d779da7e280e2e7ceb5c0fd78ec7c78e1cccb)
    (splitAt 125 (k 6 11 0x5210b759f9fea9394ca64febc1574a0405b23d193faf1759ad61e72103c541252b14899924c3804331a1cfb234f866bc4342cb0cb21cccb)
    (k 6 11 0x248fd5490a655cb951b7cf94b5aaed7f398c680921a564b7b691691d296444cc268b6ba4d1151969715be7c41e36a9e55aed3a537d23e60f5f84ce4b87b9e3f84db6452ccb0a6c3)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p108 : Impossible (0x2000000008100002040000000000000000000, 0x2022212e0230800000000000000000000) :=
  (splitAt 95 (k 6 11 0x254091ce243d963b80d5aea5c5d0d556bd54b619ac1613632c20b19e2dbed33a57474d56ebeba55ad2e2f744cda5a6b9aee8460a5a574bc0b287d164b50929758b3)
    (splitAt 99 (k 4 5 0xb408d9821a3278b7507833eb)
    (splitAt 96 (k 3 4 0x9b43d305a31a)
    (splitAt 94 (k 7 10 0x629121f8b0416053c55a164176a5494baf150f85a2c0a6eab4b952c5905d8d7a1618d82d19759736cc2d1647029c13ac1252eb3272a04d1648e3aa5309a694adafe7648e2d779223652975c134cc11a58250299cdbac59833)
    (k 6 11 0x534d22c5a2523814f53c10b19bf575c1025c685342ba5cb082d4b6cfa52b1ae3b660ed9e18137cad20e341352ba1de4198a4505fd643)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p109 : Impossible (0x2000000008100002000000000000000000000, 0x2022212e0230840000000000000000000) :=
  (splitAt 73 (splitAt 143 (k 6 11 0x16516c5345b6cd3f0a5a17907114d0ba9b4b434b3a6ea4701bc33c8932a6590017c26a9891b38ac371238acf69f34e0205095b202b878e9d18d43ae0b35354a76540d5782c82eeb)
    (splitAt 133 (k 6 9 0x474ee0b3649a1533a39bc9e1accf87414f5688287515f2c569ed214d191c1c78a75c16134d60f3aeeb)
    (splitAt 138 (k 6 8 0xea34034a9bab08acd375ead3e066ea2a99b00dbe4d61f1c68586dd1a47922dd5c62be7bac16a5303ae0b)
    (k 6 12 0x5a53374a3d553bf228aba9a84fd6e809a64a914746cce6d2d8a4a6b33e1d05375b244d02095e975350f22052e86b649adea5e28e82654e1ce0b))))
    (splitAt 133 (splitAt 58 (k 7 12 0x3b29b62bdd05208eb3489305b158e52981562830a8148a3e779821278b250c39a54c87e309a94940e153002699f4b8d0fc5fbe914053ba4cb1e2bd5e5120a77505f0d73c46027e3c332d53a2aee94b)
    (k 6 13 0x529f01374758901690c16e53ec890802d82d14ad281c6004e13070da558d5d193bca6d3acb3ba3b4955d6a5d2b02024d53e7e3f4c95d3370db05740309a0dee887085782ba0e7c3))
    (splitAt 143 (splitAt 119 (k 5 9 0x39481d2de846a04d5416ad6bc51fab0f93a770447569baf6b)
    (k 6 10 0x2d23892d6ca822daae150c8d0b71d2f2dd69782d4a60b68734dd6142fab754281bad57b5a15d2f8123e58a7075b59660056c3))
    (k 6 10 0x1cd075da6182d1add7878a5a0e37863574e3b550fc8e4551699e3d061a1709202404af33230da4c3453c04ae1964825eaaa361e3b58e50e0b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p110 : Impossible (0x2000008100002200000000000000000000, 0x2000202220260220000000000000000000000) :=
  (splitAt 119 (k 6 13 0x1ca80ca2bba51992419c3849344ed335c4be3dd029d65eb81007d09e8ab78081924abf4e510cf3203865e8d940109bdd2548f0cb98afd6e3872936c53409744d4c0ceb)
    (splitAt 95 (k 6 11 0x1a92531c2512232ae6699d969d3c5a5ce66fd745c9e14471ecc32f73e207e92ae957962bf59298c06ab58f81e6d176ac019834bf499c29aad3e49c1c183047c3)
    (splitAt 65 (k 6 11 0x59451e0c347859747f2d1fc34be5d1ae4af4be9586e32673b466f0a2ff24de4b4623f3e47c71a16e907c2a93731f0f97178745853)
    (splitAt 71 (k 6 11 0x4794cbe18966cb23ea97cb3464e1f485d16887004832e014e979668cb856145de787a5ba40357a2e0233ccf10ff5a3)
    (splitAt 131 (k 5 9 0xe5e1b9ca0bcea53e3fc99714e66c96832f66790bc81d78904923f8e19d3)
    (k 6 11 0x2a65aba5c3fce9d3275b84dbc384cf352e324ba4bbd6407ccc8f2968fd9a6442664e75b82571c33a78ae2b3592ac4801d714d0b))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p111 : Impossible (0x200002000008100002002000000000000000000, 0x2000202220260220200000000000000000000) :=
  (k 7 11 0x6944b80a919a449a652f4a0d556034d27582468d275d8cb23454e699cd4cd9781845659a648dfa6b34cf33c58608b6685c26528c3a6a709a2d53154ce606db6675035db140cb6fa5c31a0a7794ad6fccb5d2ceaeb)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p112 : Impossible (0x200000000002000008100002002000000000000000000, 0x202000202220260220200000000000000000000) :=
  (splitAt 119 (k 6 10 0x1b78e2abb487c34b15a51a49e2bf4c8ca21e8e76c9d19a901ce1b8c46e839a8cc8f63065355a301aa021ce468ceb84af7155aeeb)
    (splitAt 107 (k 5 14 0xb346b234a0706b72dc91c0c29e04a2d22e06da26b4c3051aada5c61870eb)
    (splitAt 143 (k 6 8 0x72788bc44c9cabeda74a921fe400d24765aa4469495bfc502a5cc54afe1012b54d13f51a6c3)
    (k 6 9 0x426cf4ae6faa97a5045d3f5ba7c74b1135ca98a8270590d10d84a8dec0ebb1826568b4bc1c3ecb4a2ad130e2b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p113 : Impossible (0x2000008100002002000000000000000000, 0x200000202000202220260220200000000000000000000) :=
  (splitAt 161 (splitAt 107 (k 6 10 0x6cb06da7ccc7a7843247d9312180566a5c154adc60b334f9c56cac70e1d78b0c9e7334a9275e93)
    (splitAt 127 (k 4 7 0xf5a4a147162d99f114e88cb3850eb)
    (splitAt 87 (k 5 7 0xbceb356d98e70300e6967c01ba1c2edd014e0b)
    (splitAt 112 (k 4 6 0x2a740af8d5215c55e608eb)
    (splitAt 132 (k 5 10 0x176836354dd38542d6694106d3e675a3a9b6ac34bb53aeab1539a24d14ebb3a33)
    (k 6 10 0x35abc6cf13c01c6cc12a5a9c26c357019cd0167466a9b3d296b57905b042d1be6cf4a606085558961350984307b042919cd4a4282019cd4a426155d13))))))
    (splitAt 169 (splitAt 107 (k 5 9 0x1b30499524a214151309a034cb1d169d2f34ac36b1df81cc43875853)
    (splitAt 147 (k 5 7 0x4ae08bf46a5f74d531567a53052d530cc419853)
    (splitAt 132 (k 3 4 0x10983d529452f550b)
    (k 7 11 0x1a885309b633abcf0c36d9e94b5a95dad5e21704d939b05dad5e2576951b0aaef2850c16c38744cd54072b6c1ea565de5299642bde54b61c8d42c4bbcc3176d5033c68c436d4611ec78c9e2b549d703))))
    (splitAt 119 (k 6 11 0x169b4c0e12bdeb9c42ad554b3602347eebce2424d9851a99ad6a1b2e9ea9d15ea4e9294016aeb)
    (splitAt 139 (k 5 6 0x42b0a5c44ba2296eb68814cd4d5866b56929872eb)
    (splitAt 99 (k 5 8 0x56d04e382abb0a58255030f159a429d2ad56d862d58618d072eb)
    (k 6 9 0x152a4851523429dd02d2553d081e115f93bdd8a857860815b1dd428d21793e67792571a22bf54a49f45aa53c0500e058e95825055e70613d45715ce6872c7759f3))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p114 : Impossible (0x200002000008100002000000000000000000000, 0x2000202220260220202000000000000000000) :=
  (splitAt 65 (splitAt 107 (k 4 7 0x3646b05a58e8434940a60d6646612b)
    (k 7 12 0x16472236ca24464a65d66ab850fbca56c38744c1f392d9ac459e1b44f83adac4c3c513f042c4b1ce011eb81870d4ac99c516429d6441278685d177902e64050afc36cf8c44540ef324d90a5b31fe993c4d70104cc6b))
    (splitAt 57 (splitAt 107 (k 4 7 0x2b68d3a56f74d1342f04252b2c853)
    (k 7 12 0x4913c338fa0eb14ebd9b6dd0758bc323db6de009d714eb3c04859a2e1be942eb3c9342638d92649a66283aeab848df09818034810ef8a6653b78614ed32a97b04a0130468a19881286047093277b4d24cfc763))
    (splitAt 41 (splitAt 107 (k 5 10 0x394007176a1ec30052488633668eb07ab19a63)
    (splitAt 131 (k 5 8 0x62b5715d39960ba781dff6df02db3a602c967435924cb8128b)
    (k 7 13 0x5aa5178093267366b64993c0d08b192d10968b251aca982e9f166f32556692a734cd265d475dcfbc84ef7157c538636d92c1e6e4785629e8cd22719b4595342db221b2c045136a12d17022b)))
    (splitAt 49 (k 6 11 0x5e4ebba50bcf3a8a62b15ef3459cd23d0c0a0d654c140f22c60c08adb6e517baa4e809b6d3a9aeab24f54864cd1d775f268b4aeaaf458f55c19aef294832a7c3)
    (splitAt 107 (k 5 7 0x2cc30107ab79be731da9d7a3b5d3f8e54ed64b)
    (splitAt 131 (k 5 7 0x42716291503dc8730157dcc97c394c5228cb)
    (splitAt 95 (k 4 9 0x1b45e8b95994544d1c29801994001bc3)
    (k 6 10 0x59a3c6ab3c2698cd8651727838ee9c277b88af59e10cdb6b83ae09cfb3c1568915cebd1c240bcede608c1264fcb42f17484510d7aeb28fd2e1953))))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p115 : Impossible (0x2000008100002000020000000000000000, 0x202000202220260220202000000000000000000) :=
  (splitAt 161 (splitAt 115 (k 4 10 0xc5a201f81532d00658af978ef315b81a)
    (splitAt 87 (k 5 11 0x91b078d4301416a36643e550698053c60a8855a5de40172eb45ba44c95a8c3a416e3)
    (k 6 10 0x46e8ba11a358dd6e04864f5552e119826791a305c48722eb549708f22f3e58d7e3b50386d4a413012c36b82acc9b2c12aebd51ae6b)))
    (splitAt 169 (splitAt 95 (k 5 7 0xa82d31f9f10278b54657535a66008e56989a61c3)
    (splitAt 116 (k 5 9 0x193b4f0a18327c4d0964b4ab46063b76aeb)
    (k 7 11 0xe5821626cf426c9660bbafe60b416c17a4e49965c0826f236d885c116429966a8626aeb6662a4269826799f6d903921ed30fe6d97e78857adb05e93d1da68b9ed622e71e688729f18cdf1d960c45ce1856a3)))
    (splitAt 185 (splitAt 149 (k 6 9 0x246a512980e5fbaf2f2c312e46850440ebfa394a7d3c65995759d12a0d2cb3d121461d676b9fde8325745e3cafccaadf52d8ec6b)
    (k 7 11 0x1a446045b8cecf2b44638d1cd422576b83bacb2c7b24a1b116f05264a7df99458e58250469715e0de22f348d3743668f0325ad6095e3020d51614ed36b4abb4c0ee816e9335b74f369b304f2dd6a4e0b))
    (splitAt 115 (k 4 7 0x3978b433128a3369322b)
    (splitAt 87 (k 5 7 0x1337401b15eaff75147a163b5cfa505d652f421db05c8d526930eeb)
    (splitAt 108 (k 4 7 0x5be766fa405a94d4264caea2b)
    (k 7 12 0x1b7a826a109309a4339acceaba618f5ee34c8d7e6eb05a850469b21993644981305a3467125ad90d2119f3986d262119d86091a04b97590c36972466982f2fc67364e0b5864b58f9c33c8f2f1ca5c6735415ed9a2c49993)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p116 : Impossible (0x2000008100002000000200000000000000, 0x202000202220260220202020000000000000000) :=
  (splitAt 161 (splitAt 107 (k 5 9 0x6389b4b0a2ea30e17386b285a52b2c31a5af1913460e92b74853)
    (splitAt 83 (k 6 10 0x1ad449574ac34598031729af374c0060e4dbd5ca6a58300688e690024cc08ed6d689fa8d70e1860559a8d7c26035c03260acc2e15f0b31f803818ed0d665e3)
    (splitAt 77 (k 5 6 0x1644f0c39aa057c9b8c9549f324f1c0a4fcdf2ccceb)
    (k 6 10 0xd5b5128075be44190ca13071a24f0ce9853c9b0c24e8c286a37891d64a742f9b69d7330a7b33cc33cf34db447c0e88f6859274f0a564f3e723df24e9e8cebf2643a38f57470e0b))))
    (splitAt 169 (splitAt 83 (k 6 10 0x729934fcaccc66f851c1fca434ecc40337c28d2b8598a7ee7c664b2e570fcaa311a359f86253)
    (splitAt 77 (k 6 11 0xb25dd88c12f9ff9926fcc930c3bf833324b1794d0512f9e5c9a21b6d127c147f923891c25301a22197483)
    (k 7 12 0x19a043211c1154f021904197b33ca9fe34e57a2c0f14cb6da75a08f64b0c553ae29a170966f690e7f399ecd1d6529da4c9e3828e0bd5f566fa1025141736cc305a5289ee528814256593014eeb)))
    (splitAt 83 (k 6 10 0x8f8153a68e3c582bcf01e4d3e20c959bd1be58e69f321de43c333c4e894868345814686253)
    (splitAt 107 (k 5 9 0xc528a096b1f0928a0b9c2c74a51305d0cc4a20d1b47dd14695a284d51a516b)
    (splitAt 119 (k 6 12 0x2ca9d290f0d2d14ae5951b8cd717511a974b62113066c83a759f67a304812134d99268eb)
    (k 7 10 0xb35c023804997090c374f07165ae5298bf6130ca2e678a0c83ad4bc5a5121a3ace9ee4471e19a2b2cdd0283ac8f64a5986759349933ae29a16599291b0ccb2a5a5a3c0464b5c6f97c889a66759a3fc6e3e5a96a33aeab))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p117 : Impossible (0x2000008100002000000000000000000000, 0x202000202220260220202020200000000000000) :=
  (splitAt 161 (splitAt 49 (k 7 13 0x84d80a49c971b19964b620709b00375b94113437b5485219e7521174d76ba7cfb911d8c6b84b129f348d17348d36211d56492a06d3e6bcbca978836389a00b9c821e3b591e7ca20026bbac93c9aacf81b4830066b3a202a7c3)
    (splitAt 69 (k 6 10 0x3bc042982e33539a1c2e60b5c7a384ace680c297582d1cdc92edf24c9e9a26a934e36cf9eab80f478de4a839ce30dab1f8d5375a0c99adde549ac6b)
    (splitAt 67 (splitAt 45 (k 5 8 0xdb44b88dca8632d92ef37590e66d71c00eade68335a237802e723)
    (k 6 12 0x194049cc2324e6f3da2315ea92090c793ac8254b110ce56d64490cd94c924eb203ab79be73190ecf6ccd3182d8660bd42409a43b1d8aef1ebe66ba449e4c6f48c66cd18ce9f22219e93))
    (k 6 11 0xddb27ea92d8e4aabd5b035c4de4bd757c3347d5e9238001abd5567a885d688906b2a7bb5c36daac54c5d7c932e35cf3))))
    (splitAt 87 (k 5 6 0x16a2d3115c104dc52907542a79b54a0aeaab)
    (k 7 12 0x152bb629730793028a5636a6e9153e1a6e1204d53e31114cd6a9e4cb38ed0a6e911dd325a142af63180022ba2c0686d11924eb15caf636c81784a5e014b9a110ceab048f59eaeb323dc80aa58f3dacd67ceeb)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p118 : Impossible (0x200000008100002002000000000000000000, 0x2002202220260220000000000000000000000) :=
  (splitAt 127 (k 6 12 0xd53a84b8ba79b44153bda7366bc812733a6f1c459ae7cc13aec6a921e103ad3ad174fb61d4130a619c7ce35799eaf93b61f10b)
    (splitAt 77 (splitAt 119 (k 3 4 0xa946d646e3d2)
    (splitAt 139 (k 5 7 0x214ac2653a1530b06eab7a5e8957c1cd385b404113)
    (k 7 12 0x8b1547887162d61b883db0c8a42b3721c3124871c364f9c1d09024b1d3354d9fb973a573b6182342b661b4298ad44bd8e18cb94cc71f9364a8a39ed8a4546944adf21c454f1495e0ceb)))
    (splitAt 125 (k 6 9 0x1a08b0345a15c89183d090e3ba6134e9148cf72420fd5e34f8e382e196699cc3e4124db9dcd28b)
    (splitAt 119 (k 6 9 0x590cd83ab571e0d26a5f023855a648ac1d7a7838c09fa8112b011165c7a580dd5ba51c40947e2d301ab5853)
    (splitAt 83 (k 5 7 0x3d7544b46cf3ca5745c9fd2f509ea603e5ae72f5315f490deb4641f1c743)
    (splitAt 65 (k 5 13 0x2565ea69f2cba12d1701c024ebe11580d8e4d4112f71abb687832279b68b8053)
    (splitAt 71 (k 5 7 0x1c921ebd5e13b242877348f03bc89f540ac1c3)
    (k 7 11 0xeb4567bc328bdcf0c1217fb7c64536da44e041d4cd228636d3af80533a73b519a4ebbcc41d3e52f93d503981ebbcc53046d1a75269de68fba60c67e5fae00e40dd59935dd606333a38e2b))))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p119 : Impossible (0x200000008100002000020000000000000000, 0x2002202220260220002000000000000000000) :=
  (splitAt 83 (k 6 9 0x30da3f1fab04eb83027cb67a5132e286a3acc5fab548a34a256881cca447319a7352bc68b4ea8635bad8fdd2e119ea990d75423)
    (splitAt 108 (k 6 14 0x84b8a2d2223a80aa7115e2cbe50094f56a16a735a3c7311a02c81f399216230daebcb23e074c36c73cb758bf19c112b44ea9d50c9bdd213bd0b79b04bac6b)
    (splitAt 128 (k 6 11 0x26eb56f3150474f3685006d14170b489d56ed4c8492971da9d734c131c1a2a61b4838bae86e9a01368b1a46eb0262fd2ef896615248e9ee628c7c3)
    (splitAt 78 (k 6 10 0xc9e02b9cf2f1baca52b02457ca02855481276bc2d686d94a01321dad002083ac26a977510044a71c2502456b4dd4d204c16f8c45e7864b15c13)
    (k 6 8 0x143426f9e86a88e46747b68fe026f0c860932364680986d8e50ef2e3686950435e305c783a59b1588fcb)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p120 : Impossible (0x200200000008100002000000000000000000000, 0x2002202220260220002020000000000000000) :=
  (splitAt 57 (k 7 12 0x2468cde10bc099e9644b571d5f23489c9f080c8468592d1a23c2b5164bf66593a614c96c3089088e1c1a5851c456aa0471a5cae06bbaf540e39aaccae816d77aaa1a28826f6c11b258d763)
    (splitAt 41 (splitAt 77 (k 6 9 0x3add20c9d5d2160b4398354a084e928d16074315ba7d96f9b3a4d3ac89a49596669a79d58f53abac6b)
    (k 6 9 0x2d2c9a429d8ba92cd3c0d2a474d146f0a6735146bbae56495dcd374f5a12c645bad54c53e179b035a730cf0bc8de8a45892e9eb05a84d17d78775d5953))
    (splitAt 49 (splitAt 77 (k 6 12 0x84b1f6106085ca70b74d4cd612c5a03087a51152b0268a97a852c16c24b9d531363308287aa9782d1ae6b29ba5412835c3)
    (k 6 8 0x33297491687c53d51bf57829669e014ce992d6629b5006880a0d76b83b283e19530c952eb05ae91aba3a60b7546b267089c6fba9a763))
    (k 7 16 0x2152909131235e91cf2dc6f575c9a50ef6d9e29a8036cc522a07ca47a2815c9347f13420a9ca6b93471631af732567404712189a4bd14398301b65a4d02ea4649a42ef6a9e04b7d2a1b640b80d3ab14344a83bdc4d635d562364b972845952eb))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p121 : Impossible (0x20000200000008100002000000000000000000000, 0x202002202220260220002020000000000000000) :=
  (splitAt 57 (splitAt 95 (k 5 6 0x6ab5186cd57ec96cb3a9a4c119656f400acc9af4b)
    (k 7 11 0x4552622c85e24623a615c966a5bb10ad13cb0e9ca5888f685c2982541eacd63366847964ac5b6d70214baacd66949c4170c2a89a967a435758ad4af64a78502512b844649f3f0d118d763))
    (splitAt 41 (splitAt 83 (k 5 7 0x1fb41b532da9c8d0065459cdb2aca5622abbae50c88c6b)
    (splitAt 103 (k 5 6 0x2c8d124f814d48b2ca74c8f9e556336684153)
    (k 7 12 0xb534ff3508a538e764e97690cd3fcc16d50d11ce96b3491cea59a0ed48e804914234f864c16f8ff3c331da4d264691267543bc950ebef3878317e90e15ce49379957aa01a7474e6b04f8d3e5b358a3bcc73bc911d256214b)))
    (splitAt 83 (k 5 8 0x42c77a5ba0e7258929a8ed2e952e6bc2576be71af868df08d55623)
    (k 7 12 0xadb7ea94164b35ca14f966a0b74f9ee922d4be074dd54ad4bbf8d141a288c941a2e6b6215a359a7020e19532501bc044d1d3ac8896709d59ac41a786c5daeaa5ec42352eab4534cd78952eeb))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p122 : Impossible (0x200000008100002000000000000000000000, 0x20202002202220260220002020000000000000000) :=
  (splitAt 169 (splitAt 49 (splitAt 125 (k 5 8 0x66d0ca33f63e409ab431114ca9aa74a792b1755d66eb)
    (splitAt 77 (k 6 9 0x1688b55022c72c39b642355486abc66694409582db0fc0a3a51a967352fc10f0ba7ebb497d96052d8b)
    (k 6 9 0x9a54bcbe54694b1c2a7c363bae5307a287a3f8153cdb4422c779bac99c2a9e2b429de54a8ac6a9bad33756f833632ca9705fb3)))
    (splitAt 83 (k 4 8 0x14b42ebc9d52845570d16e036a520b)
    (k 6 12 0x1ae082701b56fb54241e09a718cc36adf8036a0db335ef311b0b758250b0a4b305b5ca20db0305a22ab700b5c416a5c4d1a7893bd188bc950f1555f97aaa7a10518b)))
    (k 6 11 0x85ba6a882668a94f21314babf1faa52debfa44e8a52c42342df2e79612d11ecd9669715b266a5bc3834b1abac06dd2d3adc1a9416c97cb574ad889688c968d763))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p123 : Impossible (0x20008100002002000000000000000000, 0x2202202220260220000000000000000000000) :=
  (splitAt 153 (splitAt 159 (k 5 9 0x17911d90154d4c46d13b48710bbf2154b0240d92b435b25686aeb)
    (splitAt 109 (k 5 9 0x326964b224c86508cb3b54c1232a29a3dc85092af2a43322)
    (splitAt 169 (k 6 9 0x6d802711b0cc55c645758babc229d562f02a6598aee84f62a454c61e9e39140c33d5e2f963bb)
    (k 6 10 0x12cac0c6b26c8d10c50cdf2c51471dd112258a4fd56b5198a49a258a28c64ae387e4ef77292211a0cba8664a4ab5ba886a25634d562fc9f33))))
    (splitAt 143 (k 6 9 0xc5f6feb0c8a715aba7e164f16aa8a5b96549deec961874aa8a466e360933c98a7147ce97851637bdde0ee76c542d5452333ce012bddeb3)
    (splitAt 147 (k 7 10 0xf215756bf3c9adb38e353e4c547782f5b1c82b27c98e41450d639058cef760b62a66dded4cf9e0ec36f504d71c3f2120a855d593a9b048cdb68eebabcdd4567ce69aac5e400e8a570a50d093554a0a0d20e14a1034b5928d4d773b)
    (splitAt 151 (k 6 10 0xb9b1c94c735982d82c16db311b15757bbd512451adc202211699e7cf35d26820d88f996745d593)
    (k 6 10 0xd2b7b138d3e2d3c508b7b164f569b5335ac16fb6615dc6aa82d7e6b5aced823786b7babdd9a773c382c75bc53d5bacf9ca602ab0e0aaaea688cf56eac9913)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p124 : Impossible (0x20008100002200000000000000000000, 0x2202202220260220002000000000000000000) :=
  (splitAt 108 (k 5 8 0x6a5c00452ab400466bcb85a560dd0130da740c92c174a3)
    (splitAt 78 (k 5 8 0x324ef8aa382d3a8a327eb0239c3bcf006f250b41be8fc78be0e854045623)
    (splitAt 88 (k 5 11 0x3f254c2190972b1a3d42fc5a6055e3a0592ae0b4b990fd44073)
    (splitAt 128 (k 6 11 0x38dc4d3654a7aa99008004c13a1571d24cb202344a9cf018514162a5f0fd5c2f14aa69d01375a8c45c516234598e7d511f0ce983954aa58204e92e018ac808fcb)
    (k 6 10 0x3131c19aa375322574b050961813108c16d04de3d80d0048d328b0c2b52cf200a8f2a5acd2000a809d032085bfcb)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p125 : Impossible (0x20008100002000020000000000000000, 0x2202202220260220202000000000000000000) :=
  (splitAt 153 (k 6 10 0x4cb8604a35e5f240b8a9de2411ee4070f06ebc93278b0c92f1f288d92cc4a325498d08e198c140bb6ddc983ae86091a3262210a430438e1b166a378864a56ea77a8e6b)
    (splitAt 177 (k 7 11 0x48dc00962e164d7179ad7595bcd639a5169ca56f2ce0e1204a02383162592cde4ab5b6da5719d0862c99badd0d2d0d335e0d53a62f6b25758e64aa097cb5ae54a908b437a50844e9473592e0e8b)
    (k 7 11 0x465c68d1834997a1e5f05ae1227e18334a825a95ed4d7691015d4975ea918b9b60d64ae386c5d671bcb3c89783f72c896c58ad0a75962dacd4287c96e5962c99ae59223065962d49eb3)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p126 : Impossible (0x200000020008100002000000200000000000000, 0x2202202220260220202020000000000000000) :=
  (splitAt 103 (k 5 10 0x24911d6e65b9102820eb811ec3269f2ecdcebaac9619193af8453)
    (splitAt 108 (k 5 8 0x5a05f956fc2022571911966828d93b5c95ac6b)
    (splitAt 78 (k 5 9 0x7c924099cdfcc73e188d322278615890329434748a5d337f1de40bc288e2b)
    (k 6 11 0xe4f0a3cb2c3c54b255e1cd8e09320146515c952fcb444805d4b934932e2847b901c3c188da48df40eb11a4760799264588d2382d23d0fc0d210a618738683))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p127 : Impossible (0x200000020008100002000000000000000000000, 0x2202202220260220202020200000000000000) :=
  (splitAt 49 (splitAt 63 (k 5 7 0x94cf0584a02e68a65c53058ad143269b443867c81a11953)
    (k 7 11 0xf6910a91ea5f25787b44804c327544a5d24cf8023c1c251aaf934391ca3402e65dd2ad2e00e6b84d8daa271e92422d07d346a2854d53caf71211755b1649228a459bd56936c8f8655663))
    (splitAt 41 (splitAt 78 (k 6 10 0x1a4ef8645792657a1161b729c68d124098eea4dc27090c32d546660953e6b860c123514f4659d3911d273)
    (splitAt 103 (k 4 7 0x84f04ef24450cec91153)
    (splitAt 88 (k 5 10 0x1295792a4dd18692157a4987e49a3e1de469d59d4251259bc189baff2f492f288b)
    (k 7 11 0x725788f509009a91a6008f73c3e4817525db24230599c3aa78b5ffabf9244743471f2410a5034e1d161961f240bf668a008e12387198038783252afb9c1c7d1eac022ce94b2e6995383a78e6994ad3223072aaf35af5f24ea8b1ae6b))))
    (splitAt 63 (k 6 14 0x6adfc9d6e98e60bd06d3186d5a62a1c21595a76a471c2914b26de2825ce29b69e58f3aeab34da2970e8640e57145411c29df0cabc7f689a0020193)
    (splitAt 71 (k 5 7 0x1db4884b2ce9382686b34b160b65859f035b15b3eca1f04d0811ac5eb3)
    (splitAt 61 (k 5 8 0x629d38d51bc174647b2ce91f0cd0e2161c1359d755c2449c22b)
    (k 7 10 0x3f277b834c926f8663bd8ce26ab3af9639b805b550cc8b05ae0146f3ac96c7197286f1075b822ce9e3dc2cc158ad68f64099a611c30619e1948305a47f0032a6b858ee75e281b62be066176f73550cf28c7a3))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p128 : Impossible (0x20008100002000000000000000000000, 0x202202202220260220202020000000000000000) :=
  (splitAt 57 (splitAt 161 (k 6 12 0x372645356ba8c134217235dbed32844be0284cde4e9dd0d78ccd2611838d281083c06a2144d72ced540cd1aef31423f2e55f8b445c92478e814dd446af39adad8b)
    (splitAt 169 (splitAt 143 (k 6 10 0x751271ae3629f96ebc216422c5332eb9b24b2a361f29ad32e0619d07505b8dc4a822e18225275d560b821c151b810b0e2b)
    (k 6 9 0x17214b62e489e5827cae8286b76bc666bca25b2442de4cc296cda9666a241491b479adad8b))
    (splitAt 143 (k 6 9 0xcc3c515a33a35f005c36e06ae134e9a8d16072cf269143313ad8bfc8ab333219550387326645623)
    (k 7 11 0xd3456c25bb444b7dae4d2a26f5ac1459cd227e594d29b59426d2d516d4d3235e33856f3541c244f8334a89ae8f0dab7c24890735836b354512c89cb3c44f2c885af15bc69a994ddad8b))))
    (splitAt 49 (splitAt 169 (k 6 14 0x3ad7cf977391b6f94bc98a29dd3256b944bb7e92b164ccd7e96f9a9dbf7ca58c5b5864bb98629a10cddd6a53253a41e274a3358ad4bb1d8ad87cb7e117da15aa4e127dc8bca2bd52977bb)
    (k 6 9 0x13eed0521495064a639a21da2dde7aa7444bb66887674d146a81a66b11e59abf36846af334cd6218b))
    (k 7 10 0xd9b6f86fafc20a6d16d4b335da62ef22f816f0b1dbcd8857659222ce0d13a22419a63864f1c0c76a351c9ae669518b21db8d17fcb37980c1adce1d20cd3358cd9abcb535cd1cc93435de786c59f3)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p129 : Impossible (0x8100002000000000000000000000, 0x2202222220260220000000000000000000000) :=
  (splitAt 153 (splitAt 127 (k 6 9 0x2c993e8069339db137ea19a6d864508b22774e4f2897e14cf93c3eb2a67b7efd0cb64843ffa22fd647e5ea20c9e0c763)
    (k 6 10 0x8408eb830da040db65be6cf1141464b43062b4a8eb15b0f4b04b8cda4487d9834ee14baaca8aa67b3f0308af6b))
    (splitAt 127 (k 6 10 0x5e616c7e8b164cc1bca91ecea96a70ad5c29fd78bf79af9cfb9af9c45336da47faec6a96254b1533e4fd654c158b94f992d3315b45f5853e511ca418ac7759c0c5a4d53347cc19cd3)
    (splitAt 135 (k 6 10 0x1362896cdeb58188403329ec14a62b2596fe4a4c55592ca442d72a2799154d7818819eb385f602a082dd2872a62b419d93)
    (splitAt 131 (splitAt 161 (k 6 11 0x2b700852a5314b63b4a5761416bd4d914bc1a3857562d4ae98ad42695a68eb5a9353f4af75aea15498b7c174a27f116ba36452d2b85a8b7b0e8b)
    (splitAt 169 (k 6 8 0x26dba1ab0b664c85626009f260b5b5345a3b0052a824a5a7a960ab41a86b5d169b6894b)
    (k 5 9 0xada252a54ae8d0e08d5862b5496ae768884aa0c305936a66b81498acb933)))
    (splitAt 139 (splitAt 161 (k 6 9 0x3e746adf439553e8156f9625a51aa851656f51c16592af540c11a9e1059ab8406287832cd52de44c4c3)
    (k 5 7 0x18fdf17c106d85b1c44ec8d4e96bad9349a978371c10a0cd8ac770ac40de0ac9933))
    (splitAt 119 (k 6 10 0x1ababf4f56ef7c61134db645be59d4dd210e06f6361a845004d1abca2fb4226ad96133b52ca8e69ad745ea810a9460c5b1adfebc57164d1b238e02453aaaf14051574b5cf630734d4b)
    (k 4 6 0x10a4c46fadec96a02d824b24d3)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p130 : Impossible (0xa100100200000000000000000000, 0x220260222000000000000000000000) :=
  (splitAt 90 (k 6 10 0x7d325dad936648b5fa40bf2c19ac46b1019a7f4c96a3539a8d06e033188d0bfd2c401fa5889cd46831e997304e5e390aef80c81a9ce06e9cb80c7a763)
    (splitAt 122 (k 5 8 0x2cd567a8cb6499260b340cc56484814029fa46b66bd73a829e0c47e903c2b7354f8ecb)
    (splitAt 106 (k 5 10 0x169c184878a617d2add6b42fd295c1797e90a7c95e232e6d91083f51163)
    (splitAt 134 (k 6 8 0x6a17fa5b9fac93d32b1c8a9842c0af9e3a1a178e419f9fea5cff2518b3a9cce751880ccc603)
    (k 6 9 0xb5da82456e216b36cb2505c1a5590e66bacd6419daa10576912313565ad603b5b245b097cd592d79598dbe417a4ce82690b101350a066a85e95bcc7e9f2c0ac597e3)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p131 : Impossible (0xa100008200000000000000000000, 0x220260322000000000000000000000) :=
  (splitAt 125 (k 5 9 0x157080f94a34b8642a5518fd72a4bebd74643f5caf1ee4817740e3)
    (k 6 12 0x3f22c0bf012dca918053826be30982cfd7522594433239331a23b1a29001aab44615d578ab7ca30636000fd4478ca98ab8b3cc9a9cbf532590e0b))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p132 : Impossible (0xa100080200000000000000000000, 0x22026032a000000000000000000000) :=
  (splitAt 83 (k 5 7 0x81b1431ae406fa325065563378f9daf5c8d17af8503)
    (splitAt 77 (k 6 11 0x81a24e7e055a0c2273c0101ddacd73d58f483d203208cc86fa4064358f2e3337a7597bc88180714e2245cd9990b2d36e701bc8fc9924396838b)
    (splitAt 119 (k 5 11 0x189c12521980c3230da3c02a72c73a714952332e6880a05535a0)
    (k 7 10 0x1337cb43ad1bda08f639bef2ae79724714d15685914fcc8f06885be1ed9a2e48d4b6272ba45b50805a6459ed025d62bd118dd197315dee0d1fa30b75d1c5b972b6547c53cb42fa6a0d8a62b5198ada2c89833))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p133 : Impossible (0xa100000200000000000000000000, 0x2202603aa000000000000000000000) :=
  (splitAt 90 (splitAt 77 (k 6 10 0x2f5e9f2222ef610716a93c8176583e7c9119aadb0c47592e5dff4986fd39cf46ca9c9e663)
    (splitAt 82 (k 5 8 0x3160f8a04d2e76b07f50142bda31bd4aca520b92d89fe7c98a5347c202d46f5731833)
    (splitAt 112 (k 6 10 0x7956f9cea0ad2ac2b649a3351ba3c946fd6c4c9162aad3c55aec6f4ec68a52889ca640a60cd0ad60b35ce62a73555a4ad89dcd62752c663)
    (k 6 11 0x51a8589b23105d65c988198e584112f7341a0ccb6df3b182c1e4c2cfb2d15a0561eb058242d2720168c1984d953163be7b9426563fc8c057020677951a189c0d5105c9743))))
    (splitAt 94 (splitAt 83 (k 5 8 0x4a17de78819b2d7a1c98c4bf4df286cb598f464927a559fa990c703)
    (splitAt 65 (k 6 9 0xbf4320379b6608876bb459e4d4615278635c9a331a64c6956d9be415900e6b752226e1982c1429f970349b9131a014d8b)
    (splitAt 119 (k 5 8 0x192a024c98263b825d2a031b582457cf2b12334a9b29900f30dcd28d22fad94c723)
    (splitAt 59 (k 6 10 0x17245c143363b12cc83f5980af7395d66f9ed2163942a502ef9414b1481c52620655405334cb7eb19a6391853)
    (k 6 9 0x4cdd0eb87ad22991f4a68500a299e7473b48b42c17526346736c8063364feb2229ed19855a2b1e368177c4281ca4144b917ca1953)))))
    (splitAt 88 (k 6 8 0x1aa23e978fa55a685d29937a0c8676aabb0c5e27f3f972f29e946a70c75582d8d2ad552b4a00c2b)
    (splitAt 98 (k 7 9 0x16432d56735964734039556f2b2331036cc11101865fa501f900091755f16ab84915543d40654fab0565220650cf6b7312f5c8fd466e12d0c0f309a3de88580cf460a17bd1155763)
    (k 5 8 0x8358be8c6a6c1881caa91915963167863aac7203)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p134 : Impossible (0x2000008100100600000000000000000000, 0x222260222000000000000000000000) :=
  (splitAt 108 (k 4 8 0x14a8782af04f2085830513ecb5a)
    (splitAt 78 (k 5 10 0x7a832295bfa62ff1aadaa11be5c9c2d4695e2654b455b81ac5db3e3725137cab1c9e20b)
    (k 7 11 0x890a4a5ab241a230b0da57a305ca85e05fa873d55c833c765faa96a9a6ee6ab342d76c5526cb0356a4144211f96899655b4c8ac19492187956c7227fadf30ba270348e1c7a61b484165ccd448cb2a8702ba488c6883)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p135 : Impossible (0x2000008100100200000000000000000000, 0x222260222400000000000000000000) :=
  (splitAt 94 (splitAt 78 (k 5 7 0xc7095baad6678a3c6ca730a573c436a57b4d72858a0cc86966ee5378ad6b)
    (k 7 13 0x490af044942c56f9178f108432d6605f7c71b664b3a78a505e1344b8bf160fdad66c925e1406623cbc5ebe365b7b2dcad06a770677c566396e7637dbb465a87ad7ab2328197c567e94eecce6b2499643c52b78d31083))
    (splitAt 106 (splitAt 88 (k 4 6 0x29be05e29d1f95638d0bfc88cd580d3)
    (splitAt 68 (k 6 11 0x4a8b60ac613589fa58eb455bd39cc398b588437a655d63ad071b9d2977cd32d7d271d264525139cc8196067a3)
    (k 7 10 0x1b2844a6c8d16f7af6a346e6eb749c78a25096b7ae2ae3f4904211a330d816135862b7069e2434ab4adb3a7f56e6b5ce50a0939f97490638d0adcd58100e22559bd390cb6142b1a08ceeac6e763)))
    (splitAt 88 (k 5 8 0xd9cbd6f350a2b70bd86434c5e72b43ef2670aef2230e66b5832669c8b59aa0d12c398d3)
    (splitAt 91 (k 5 8 0x32d65a04d2a72a48415c4d2eebd029599976b84356b6e634e52436c61cc368174a0e333)
    (splitAt 100 (splitAt 86 (k 5 7 0x22d5619d16b300b45b55e5e254b4f4d769f19863ca4b)
    (k 7 11 0x4a5e6b11e85cf1daeab58b811c8b596d5a0a07331aad33a8d2e72b9cc6f85cde990d5682873bc96d5a0a373bca737a30f121ab33555301cd99fe586ad1966e6a35392465d6e66305f29eef43560dcd598d3))
    (k 6 10 0x3da67da2b16886d9e86b13086389a85e590d96811937cdb3058e1180a65c5a81ca4c11c6895c97b9fc873befb90e1881fe4283c0ee34fcb3311b73))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p136 : Impossible (0x2000018100000200000000000000000000, 0x222260322000000000000000000000) :=
  (splitAt 99 (k 5 8 0x9ca9d06bd7034c9884392d2dad58518fd5ea65405f31095a96630e2b)
    (splitAt 134 (k 5 6 0x797235ac16bc7035fbc2a52f385da7130d6a2b)
    (splitAt 78 (k 7 12 0x6c87700b5956943fd72b19aca15d8dcb55a0de4a4bde58eb415d24496b02d3b4ad1a991699af1684cd58253c5692b219292d5e546210d0789f504ab42252f32da1412d72216b9c851082987e3)
    (splitAt 106 (k 7 10 0x54a8d07cfaaf160fb5c195315be4c406643486bd355af5d8c8783606a52131e04ddac42178e183ef982d285b96a959acc12d529797005f34ce363dac53bc6258100ce73048422478e0e2b)
    (splitAt 148 (k 6 9 0x42a1ed447b4b977923897d9e521d5c4fd44157b4fd440072f503d2886b5ce4142ec11db215873)
    (k 6 10 0x842bd419e9053f426fe982c7996d83ed499ed779f023a1b847af1f51582cae5d0dcbc2b062bb4b05af1d86c1a50a422d7e7550246d4aed56bb5dae258321bd3))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p137 : Impossible (0x3000008100000200000000000000000000, 0x232260322000000000000000000000) :=
  (splitAt 99 (k 7 13 0x2b506e2d13cd6c4030a9211ad4c7b928d03973fa82eac96b543b505b2990bba16e32da214f26025c3ce10068ea714070685e2c921e21ab5cc1683b04a142a60b90b04d5f580e2b)
    (splitAt 95 (k 7 12 0x188d02f44f8e0681d9681e478cc7b931334cf55ee786d94a6aea154997cf4b52a1e869e391aad28d4cd29c932f980f8bc4981a04d4a93f8d33a40504035a62bf41467b5d4e13b591f8c68f9e67a589d3273a5c1224489980ecb)
    (splitAt 91 (k 7 10 0xb687701e9f1835434fd3e7f480e11e04ddaf94468ce9203d20742f79ad3859ae5b7689992a97ea042303578be2464df278a7cf17c13342f8bdcb2b97e97a3d1924333c63424f843e11a35704abe068a580ecb)
    (splitAt 88 (k 6 8 0x10b602bc16dda10a9c015953856a0bcc6335320485be7c08d76d8e0cb558a40615ad39cf813a108d2a580af8b)
    (splitAt 94 (splitAt 106 (k 5 9 0xbda89267e91e0802604b7cdab2552f5254f4e8d0b)
    (splitAt 148 (k 5 9 0xd6bd48984b52b553269fb505810cdb250d7a908ed24b34fe90b)
    (k 7 11 0x10850d0e68f311a942cb69aa171b4466309b34c5e563ea06a9152c2e60b15b6019bd32dbb420c7acc1721a667f9fada50bbda0cc40f1b3054db5ac26ad5177cff35e28c9681c4bc5920621ed9c50664cc182c96cd2c75cecb)))
    (k 6 10 0x19ad7a10adaadf3e7fd3100c96b52915108ce6ad94ad8b2b5da03e1c20463db3c7b0292a6b405b1d4f59565856d95ae62c8064b545716af939da2802d81e50be2dcb))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p138 : Impossible (0x22000008100000200000000000000000000, 0x1000232260322000000000000000000000) :=
  (splitAt 99 (k 6 12 0x26c0d8261a4c782bf5ed345a9216088d469d2abab256200152595fe62b9a971899ae13c59243c400d076096f903709d528d09bf580e2b)
    (splitAt 120 (splitAt 91 (k 5 8 0x1a8d04bd3a3fcc9ff90af00970d16fe7872a05c8e16497bfa4f9fa7860403)
    (splitAt 100 (k 5 8 0x2cd3145eb68532e02c5e0bc335f1c8c956faad570b2a554603)
    (k 6 11 0x81a0314070e2c66f0c2487ae2bf5f1f0a27be00e2bd48f0071ee592ade3444c9de992786891f5e2e5e4c12908b64b1e679265f3d3379812df2e42585c4c07e3)))
    (splitAt 134 (k 7 13 0x26a032b85857a11ea6c5f3c506e4bc2c6c5c9057a5880321fa81e8401cb045234fd7d58782f8bcd4037df498f211182c5cf80c9685b8c1b02703ef82ac3555ae153485f8f57c0531c9685016f9ba292d97ce2b)
    (splitAt 78 (k 6 12 0x85619482938154477c62c7040d427c5fa6a82b35c00321faf10072ce69642a430fc70ac22b)
    (splitAt 106 (k 6 10 0x1198c91c2839d260f42027eab45eeb5eab4420735180d2da4cf5799a42586dbe68a1ce11a48d53c24056c3c43983)
    (k 6 9 0xe6ad7ab17e506754c339be781a1c218528e9383858ad1205eb2b5a2b7892536c9e44704b7c0d825e6a344da407021e0d5214090dc839ad3))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p139 : Impossible (0x8002000008100000200000000000000000000, 0x21000232260322000000000000000000000) :=
  (splitAt 87 (k 6 10 0xe62b046dc174cb6c563799b1474f14198530daa5e217aa48785838a66832cb99b15933b5c06785295706b4c924c4ac4482b7165a4d8a033542b198383c2d0b)
    (splitAt 77 (k 7 11 0xadb18eb75a1a98c950b8b418a6c909cb61b0bc5a1c2b138564a34c6040321c3a4108587eadd2b2db3c5ae6eb9314919b8fd402cd00239dbaddc715eaed29e4c8a1573a17aa8788ceb)
    (splitAt 82 (k 6 11 0xe4412b17c665b5102b2626398a7ec0a66a7487acb968b409c72a63c76358b99c0a06db321a16392afb48b8f085933d5e53e72bcb65933e50a60ce53e94211ca5c629a66d9fae2b)
    (k 6 8 0xbcc28d01885f6712e58e5cfebc2bf5c4fd60a5c1a08e2b958bd48982942dc6cb4a9c5a514d9fafc723))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p140 : Impossible (0x402000008100000200000000000000000000, 0x8021000232260322000000000000000000000) :=
  (splitAt 87 (k 6 13 0x18d954d13c564ae019ead560a80e251859609a78a52c94b39aa9b2c9983c791eca2a0b09ac0405361b84e7112a14d0b)
    (splitAt 77 (k 6 12 0xccbe5c9a7d88aff36087c78317aa41406f44311c249689db1686815a8d09ba5d84182f5d1241980216397391c5d64eb4400d26b0bacd96e305b2b38e5c7a474218b)
    (splitAt 67 (k 7 11 0x2f2736c8457f6dbc10790592853f66bb7a6f813d8d12e71c98f1c1734f11ee5b48634b2266797221f962487182f8d0bc5ac7e2de2ef337d88dbc485dc863f1e24d3ed9426e5e660f8c9334271833)
    (k 7 12 0x32fad872f2b72340511df153f4638b8ae929dd69cf9ab1b92e7e962dc72ac2c994298fb9b2f08c7e31cc0db24a4570ae4be3178a0e62b52c369330a06d1cb8c731475c168d92f79da7cd14e9c073e531a1603))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p141 : Impossible (0x2000008100000200000000000000000000, 0x8421000232260322000000000000000000000) :=
  (splitAt 152 (splitAt 87 (k 7 14 0x2a42f8ac3ef2a3dcd85ef5c26ea58370f5ee14d2b35da284a7cb87f119144530c96c57d5ca926678a4df48280cfd3e7623c980aec7658e6cf15e90a623d506f1466217aa397383387cf230592e0b)
    (splitAt 77 (k 6 10 0x153eb9475acd0014e5ccd31c78844980ac1408e8400e2b042887696034b3f32400617ea75d0d2ee0966c2856c8f8b71b2dc78b3083)
    (k 7 12 0x39452822f969b2d4b260e48080a7aac5f2bd76a1384ca99434f5629b310be52490e0b1ccde39ce796394a18fcff962d04309a84e372066395ac23a1055ad92b2a0c2e7f4e4bcd132706017cac40618e2b)))
    (splitAt 87 (k 6 9 0x16ab5df3c5de67992dafd8e54f0a693078a1e2054aec82bc115ecd9a05047c357894795187302d724a50502e3b2d0b)
    (k 7 12 0x23692e1ed227c39539a78344596a9d6d6a5ea9d2e4a9933ccaed44e07a286264305f1e26c9c7b359875a171b578b564391a60b48d10b5a67414e157b9af1e7455b25a34da0171b408b494355e0d2cb25c198e2b)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p142 : Impossible (0x22008100000200000000000000000000, 0x2000222260222000000000000000000000) :=
  (splitAt 143 (k 6 11 0x420431640773e73549911f5434c80c860b47cc80fc7398c88e58451584d06407378b4c5438f4c1b2dc60bab8cbbe21c41cd6298ccb)
    (splitAt 108 (k 5 7 0x1ca7286c9af4210d14019653688af25de113569963997e3)
    (splitAt 98 (k 7 10 0x2ab54ab2719973844a0434384fd088d5d114d5a24d22633bded26c2264b32ac79c25347bba933f185e342015013c53a22356c3704b28bb66c9c679ff509d715a70beae4185ce159603)
    (splitAt 128 (k 6 9 0x265688af385f9daa13458cd171655b0d7e4109985da8d3562beb12d16bd688404994132609013)
    (k 7 13 0x9b6c8bea690f947825b4e94be8884f14cf026aa27025033d9220860b672238ad6998e52543119e2e934001d65b5fbdb2894e84b5dac08ea2455ad3b513c1578c009e204daf15084e09e2a10be234f1b5d29901396683)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p143 : Impossible (0x20088100000200000000000000000000, 0x2002222260222000000000000000000000) :=
  (splitAt 73 (k 5 8 0x79e09b4068e0432c800ee090ac1c1c88add4390b241cc2721e6b3386e3)
    (splitAt 88 (k 6 11 0x4788c781a353a9966b5470d2ad68399ad0eeb46a34c2bb5422806a96bcad32a781108e97e6553975b45952d783)
    (splitAt 108 (k 5 8 0x6d20650a52d00065aad00cac14c80497e3)
    (splitAt 78 (k 7 12 0x4a6aa005f8ac982f800a4ba4d06e6c903f02900ccb5db45002faae1965e801e996e5fa395022d49643bcbd1e855b9a6d9e147db8038ad55cbbaf115719826051952ee6d705509ad7e3)
    (splitAt 63 (k 5 8 0x3ad33e2886542d0dad59ad124a6a689a2f06e90aca52c1062b2490f296b)
    (k 7 14 0x5932ca24bd10c92478ac4b8e542a4b2bc719c232cd78fc22a49f2a15f9e162b2cd510c92e3d59232ce98172abc5a35e04a512c17e78900428ba502289cd1616058a8551f0a1521c6a5a313404ac8dc6b5973))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p144 : Impossible (0x20008100080200000000000000000000, 0x20022a2260222000000000000000000000) :=
  (splitAt 124 (k 6 11 0x37347955055a065b6e0aa96090d1416ff2c54a8b255416b52fad9680d0820cd413c08783)
    (splitAt 112 (k 6 11 0x548699375005cc6696d0057b96b9421520d92058383e2e93394252569817f901837a7194149018332e921993b72d2545cc03960e0f0b)
    (splitAt 136 (splitAt 145 (k 5 8 0x2954816af7e054e59ad26054952af2eb41d2ddff59240b)
    (splitAt 157 (k 6 11 0xd452bcb4ddf54016b2ae2cb327adea569c1913c4f8a05544e55aed25434d69a2c4d5e2dfc580a1e114699960a1dc8eb)
    (k 6 9 0x1b3416f0826e52926f045ae7245e09f5811a812033f33a7f1f425c2d265d6b952261572cc525407756ac66e9e3af0a8698a689a93)))
    (splitAt 130 (splitAt 99 (k 3 3 0x2a4941e0)
    (splitAt 134 (k 4 6 0x293c06804e49900bce183)
    (k 7 12 0x2a016f05a1c41fabf75e3960c8c182d5a56750719647490601d6681deaeb44bb99387f991ef35a62a5c2c9552fd7e4b5d26480ba4c8c1a0d5a5611d543995485a713694b9fd791137a629a4fc9e0c0e15f42151322d77582d0668e14bbd570b4ae58a4a8b9c8f8b)))
    (splitAt 106 (splitAt 145 (k 5 8 0x3abe4aba55a522e7492a93d061b75fd74989a55d0419241857b91a80b)
    (k 6 10 0x10b43968bea469956eabcc2d092a34fcaf3f064e591ad70aa7d2e06ae176bcce0c2d08a4f10e1521c7200698305cbfc906242d72723579d474a838d5d4b5af1647d7e04b))
    (k 5 7 0x4598897347c2d7cb44f97e869ba58e1ce52acd448a869b0de39539f858f3))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p145 : Impossible (0x2000020008100000200000000000000000000, 0x20022a22602a2000000000000000000000) :=
  (splitAt 79 (k 7 14 0x213a93a237c22a0a493465a9e29f3027e38482430ca295f84e806647e37543b240b32f8b64b9fd5a9e3f8a8dc2d649539f8961f5317fc95302c190c5eebeb05a74da996741f30ace697113a9add347a120906990a79c870fad2b)
    (splitAt 67 (k 6 14 0x5a77d24ef44bd2d3c4cb43b297319a334a363366998d92a4b5ecb09cbeab1bd53b588e5fd615a2ea42b4af328114cb81e6499a991e524d4afbc2b05067e3)
    (splitAt 55 (k 6 13 0x1e4e93263ea102e4e1c8accb8f2ccac9c38e7e25849c3805c5665030c8e4c3e996a72fea94c7c7a548c16439e25d672b51a14067e3053a32263a68f44a336acac3883)
    (splitAt 73 (k 6 10 0x3cb9e090c1217f8ea6cb7a48242b02fd44a8b0a456792a74bcb230e04d6acac8b14c170e181d9ca0ad06c170d9699c7a50a569038aeeb)
    (k 6 10 0x74a2faf8d89fab17bacc80de7c3ccddf35cb39b6e7c264171605c5789f0e7cd28d3241917890a74a0ceb)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p146 : Impossible (0x80000020008100000200000000000000000000, 0x20020022a22602a2000000000000000000000) :=
  (splitAt 73 (k 6 10 0x490279e92600f441a02d05a44de999c2d468e1e60098567b48f73c80377dcdbbc8b8ac93e3e2e968fd175c12b)
    (splitAt 61 (k 6 10 0x42d93f680b11a42cab974dfa20d04b0ac1685f45bd7c113c251964c882265e0c6803384098dcb028188df5d19110d33c869eaa5988de044ee92b)
    (k 7 10 0x5ac03c8312a010e26f1e62efa4b0809465a0fd394825606e5d664f940cf1be5468161bad7e335895467f27219dc2d5202f26a615ca5ab85ea05335e3c50e1797364a81a629f3917cbc3022839a4ae4b)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p147 : Impossible (0x20008100000200000000000000000000, 0x820020022a22602a2000000000000000000000) :=
  (splitAt 163 (splitAt 73 (k 6 9 0xbdb6c05abca202d2a35712dc9e27080907b1b1482d389704e96440123cb95d644f269104dc1ce4d1a960e129e052756f12d18a4ae8b)
    (k 7 12 0x106f6409c6512b5c28d112e4c4bec903272027c5aed3a43c25cb8b51e24cf05ca21a56ab23282bc70a995185f012a180ace95cf606068870490c5280c19604e6af3a0180e58250609525289ac1205a2a5e340145f8e4b))
    (splitAt 67 (splitAt 124 (k 5 9 0x13284659ac66e92e18c13504e32a5ba903067f97637cbeb)
    (k 7 10 0xeca9fe5f92a7d629e5722edbe56807195a1a05799fae160be654b35a27968f872fac4be2c5324473274f1eb48982acc31a39057e0099e42ff592f1953968b6f9a223f89caf2bb52672f8bcccd1d6a3))
    (splitAt 79 (splitAt 124 (k 4 7 0x164d4d50735e39481f810ca6ade65ba4eb)
    (k 6 11 0x29b747489a2c2988d0132f18139ced224c96b423af8a522f45f5897d921e05265813e2ef27446ef42a05fa922e0953f19d2678b51ce5f85545b4294e65c85ab40a7897a1911703))
    (k 7 11 0x8529a61cb555ae548aca6982a280220f32998af8b3cc5256836428dcafc70ad7b222057949500be5a1bd4403860072316c0d8985719a28bf8f4a6531d5947931c30acf6f1e797a3015a0eeb))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p148 : Impossible (0x2008100000220000000000000000000, 0x2020222260222000000000000000000000) :=
  (splitAt 91 (k 7 12 0x114f697752e72a4c5d0df21a66e1763a68921638468b402dd468894387315addcc8acc5697199a255854894387301bd345aa78102c5822f994b9b9629c041c8e9a25e9c8858f0b5caa8052d5204d5e674bb2dd4388b3434c723401b30cb)
    (splitAt 95 (k 6 10 0xb7183e416e796b34e9e0d9652dce66a72e6c50a85cfc806058cd0a5daf5b7176b240f2aec806e5837404088cc6cb596987acaba05246e763)
    (splitAt 92 (k 5 8 0x8d9c0bf3c5fe6c62cf0c615a266f7c813e4466301b71139dd12033083)
    (splitAt 90 (k 6 8 0x67f3a39e71ebb6c40fcf16f5daaed31dccf6950c0135da5db41865282b949295741cd02d7c88cc6c994e172ad581603)
    (k 6 11 0x1e6d89562e6698d13418070328cc969539c89c88c9c59298e972803d1298c2b41ccd4efc78552ed6159e036e0ad7a1c80f2b19af483f5b2063d58dcb)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p149 : Impossible (0x2008100000200200000000000000000, 0x2020222260222020000000000000000000) :=
  (splitAt 107 (k 5 8 0x352f524032fea3c8030178365997997a00e3)
    (splitAt 137 (k 6 10 0xcccd424468b7deaf97cac5d1274f1629fd729e54114dd2c4d124c7383302df6d17519f8b402071c145354e9a96e9749733db9c4e39faa65fdd6985ba54b1e799d123d788cba2763)
    (splitAt 149 (k 6 8 0x21304e952b18254c52e9b19d4535da0932b1b53f5b24215ef9027458add2e8a64a0e43cecfa3)
    (k 6 11 0x8c8314bea9d0196b906b531e689dacb6d1608efc54cac62b6c0151e0cc89aa743cd3acc9c416a35d314f45aff168972658eef1f3b8a380326a6b98a5119e74d4b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p150 : Impossible (0x20000002008100000200000000000000000000, 0x2020222260222020200000000000000000) :=
  (splitAt 53 (splitAt 107 (k 5 8 0x3945720ae54087bc910d16488b656e39ecb4c715a2e3)
    (splitAt 147 (k 4 6 0x2336b6c6221ba6cb748d3)
    (splitAt 137 (k 6 9 0x948ad22d164988eb49bf41ee936bf116c563e5b193acc9682b56855b8c332795c2703cf898043718932c0b)
    (k 6 9 0x4d71aa2596d2ae9798a4028180d7cef30da743fb04d02da55b8e4919d6da51e6c52c15b2475c2b27050cc856956e302ba6193a70c92da55d8ed36457816c9a0a5b53))))
    (splitAt 61 (splitAt 107 (k 5 7 0x59af4833387fab0c0843ac9832e95cf9502e2b)
    (k 6 10 0x15be10410342064d21a772cebc190330ca28a338a50fd4840cb682486834789a2f89f185a91976315966f7d23a73f94af9573c06cb60605cac574641df265d8e2b))
    (splitAt 45 (k 7 11 0x4121824cb8af0e0368106d52cb9fa4c8e80edcc9b0574e35dbe39af141b952eb95c6732e7a5562b01b978a441982df3a78a629d3c96f088a9a0d3399d1b806eeb488e80a1205a3a50251654d8b)
    (splitAt 29 (splitAt 65 (k 5 8 0x18571816a8ad92f540745925c6a9771a316f36ae52e7924662b5c3926d327a3)
    (k 7 11 0x6add412274b9e6540886e43cec7a79db234895fbf321c74a05a3b1a3329b07dd7960bd28e4900acc19afc7290b2cf20704d37937c615a6d43bd341932a7ab9973dd01fcb05b4dc0e54e2b))
    (splitAt 95 (k 5 7 0x1f91c80dcfc0eb65254f1c65c98160b54b4db63)
    (splitAt 65 (k 6 8 0x41a0b96740914aed9ac064354cd1979904cb68c0cf50d3799d1938d769872c9a44e2898bb1e3)
    (k 6 12 0x948a7411794a60b8a6291ee8cf23ca1fc88bbaf33ea83554a03825598ada1cd19087ea6580d02de1178ca9a6d94e9344b157ec53a714a331e7294611763)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p151 : Impossible (0x2008100000200002000000000000000, 0x20002020222260222020200000000000000000) :=
  (splitAt 157 (k 6 12 0x53146222f87262ee93a6a5e6769820eb9a1e88ce032d4ab6b953762357639cd9d4a72e5e65a94b074bab5896c6ac0b8ad16a6a9ee441a3cc878d9196298aeeb)
    (splitAt 165 (k 7 11 0xd9aa5f69d2e5eeb9d0f30499030898659234ccf82f32037071594da209e8a13c2a9ae4e524705cffa8af4b95c6ee7c162e549d63ceeb09bea67a0d5374478a325a60b6c5b10451960e68a6ca64aebd161cbc58a5862dab)
    (splitAt 107 (k 5 8 0x16d652bd4ee7a0ca6e9ed4a4491e643c6c8cba5c3e9ed5991e79952df23c02e2b)
    (splitAt 137 (k 5 10 0x16d03d4952c582d94d6a941cedb043aca9415832df23902f1c1c561b40fd161cb)
    (k 6 10 0x74c670b14ab5c8f2874a0404f539332ec6a901ae58100dc1c56c91ae67aa7c714e5059299fce4146b9715471cb17b1150b5ccf6980e213ea8232d4b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p152 : Impossible (0x2008100000200000000000000000000, 0x20002020222260222020202000000000000000) :=
  (splitAt 53 (splitAt 157 (splitAt 143 (k 4 7 0x26633e7a270c4e3345cce1ba63d15b3)
    (k 6 9 0x5b769068f762ba683469436b5261c909d4d52ee4c1c5693436ea48b72745191e7758a416c96296276fd6261a05f330cb11d68903f019e756cdab))
    (splitAt 165 (k 7 11 0x3ab9f817283479d8d73a4b9d281ae74b0196b92ae0b44c8ea0fa2d5334dc41a837a228fed53148a22fad192e55c775ba6c6a6c181a2d3749d4d7ab250992a2709922e709b66e5d4d1a60c9313641d76c62dab)
    (splitAt 107 (k 5 9 0x45fa927049700cc06a93554b8af3281174b6241494ab8c799248b)
    (k 7 10 0x24c86980b6ed50d73a4b92ae0b0c95193a409cbc10f395d532e841309aa4ec7d9829e52709c77401be5d4c2b904035c74352f558be9e0360b09a74bdf8999dad4984d1e1258bba7abab05a97a37970f23ce979ea8d3453bd476cdab))))
    (splitAt 157 (splitAt 45 (k 5 8 0x8ae4e18ba9e29528adf2f9c66f902b9ddd70914fd490a48bbaf3315b11ab)
    (k 6 9 0x848efd738cf66a96f994db14f1dd8a54b19c565b488e952c77ef9e61d633b196d11cf91e633bac524470447419a6fe4b6664eb8ac33e575864b691533f21d58dab))
    (k 5 8 0x2dae7ce66f5da832db77b53978cc16b9e0b66b4104f56e75df153b5abfad768277c576ad8b)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p153 : Impossible (0x20000008100000220000000000000000000, 0x2022222260222000000000000000000000) :=
  (splitAt 103 (k 6 9 0x194ef8488c5769cfc29283a1a2f00e164e8478301a797a784638bb2cae33ad8689c1944c8cb96e00b)
    (splitAt 115 (k 7 12 0x114f337a8d9e18d063301a9dd56cf362111d383a68b0a9c32e2bcbaca00aca3094901b555438d6b5c91c2a29c27352e1c620dc6273a262b710625c6b59158c06a9f34c265000c56641cc1923280b)
    (k 7 12 0x390bdf363c80b8bf4f1f0981aa55365857998382d90569cd4986d3a2ef73679a3280396e903e070a0d148f05d1cf02bd2e17685f3ade181ca6904133a3270f22190b564940af694b4599ea0c21c5bd58c06c002016e3)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p154 : Impossible (0x20020000008100000200000000000000000000, 0x2022222260222020000000000000000000) :=
  (splitAt 103 (k 6 12 0x32785e5c9a643243e189eeee33a06feb612e0c9a23cdac2e2986539632dbb58780de2ce8e9d0d726abc0bf6ad2243cc29a5375a45d6bda509a5e27596ff0a5b0883cc0b)
    (splitAt 139 (k 6 11 0x7343d7183c61b0d0bc29bcd81c414b429be70a8a82663ccc118e5b68683bcc1378e26bd5c1aad01ab5380ce9ba335a81591613795c4531e609f0e39602738ac0b)
    (splitAt 91 (k 5 11 0xcccd79625ca696ac789b5d04d290b60b79be5628609a183a9a3dc0b)
    (k 6 10 0x29e3c16e33c808168135392c7217baedf419084481aa78b526ea14bcdd0bec678941bcce9340982b2a1a2c75374e0b64b74cf761a65a38186de1bceda44b64f305b25f16058f3))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p155 : Impossible (0x20000008100000200200000000000000000, 0x20002022222260222020000000000000000000) :=
  (splitAt 115 (k 6 10 0x8bc2b3e4c5ce80c758163f1ea42a44a40819c4d3a7b983c8b1b8c1400e5675fe40fb1f52781c3d384e2b)
    (splitAt 91 (k 6 16 0x72b33eb0914345bff3c7e11d397342af43a53a96ca012986d1a50dd367fa5282f32246bc5964028ecbfcad001a60fd3000849ccf10563cc0b)
    (splitAt 79 (k 4 5 0x8b03d2740afc164eb85e3dc0b)
    (splitAt 151 (k 6 9 0x8482d8afefd1c7aa53b96dd1b1f006d9e2a7469cb2c2bc55489fc565d0f1829959ee93bca74703)
    (k 6 9 0x3d4ea78290af1022b1c81212a3d4f95802e2f47090da640503c7d34355b2c0bc699221d58e53206650700be2d56aa746c784b2d9f4765aa7e946d8d1816158f3)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p156 : Impossible (0x2000020000008100000200000000000000000000, 0x20002022222260222020200000000000000000) :=
  (splitAt 53 (splitAt 115 (k 6 11 0x2ae50a4c49615e7753533c0c8713506395049401484ef2a2b9f0dd7c9090b03ae196e93acd4698724816e3)
    (splitAt 103 (k 4 6 0x1a04297a683409698a78b41ab91a50ceb)
    (k 6 14 0x79ba908c2da8c9174635a166cb3a01ae4c164046585e8ab48572500232cea0609fbc79eba58e40a4bf1c27ef14c96291efa5f168933f88e928b9b2e82e7060378a4b0016e3)))
    (splitAt 61 (splitAt 107 (k 5 8 0x6a789c8a1d217c070c34a6678f0ab2fd436c0c0b)
    (k 7 11 0x39c5296425e2b1e81c8398ad7183c5020ac56ed7eb03d4ca0bd254b41ecd25826a4631573fd7ca05b13c4b9f3547f5b2c452706642b02e2be9a73543a7898615e25884073c4b92960d06ed763))
    (splitAt 37 (k 7 11 0x4a7e88e39c2e64f1ca4cbf5e2d3e4d9e60358b15a75fae00271c53c4e9e5325fd1cdb271dd629f01503ef9e4a6cb1217816e39488e2b254db89d1b80c88e99fa95e62f7fccf278a8c22b667563)
    (k 7 12 0x1317c5213c5638485f0276f1775fdee914b13b017a2fd013958e2d46d8f1e8e1315d89153cf528a0902eebfc8240b62725be4b80902d8bc53296dd1d8c47337420da075c57c49d58d8b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p157 : Impossible (0x20000008100000200000000000000000000, 0x2020002022222260222020200000000000000000) :=
  (splitAt 165 (splitAt 53 (k 7 11 0x74c1c3215927c7f9e2cf225e780036eac71614c364b1e6e963c15001b659d38c128b25e309c84cf0d736581c865ba4eb70232cb81571497a747722d325b0e38b89b424083ad8b)
    (splitAt 45 (k 6 9 0x1166be9d275c563c42fe252c7bc2a09ae59a4104d4836fd7a5a2fd6289ef2391896311e24ea1363c5061df14d8b)
    (k 6 10 0xb9f2fad4d809aa7816bb54fd296b37182dfbd73756309ae752c79ba60e1b54f8279716491c897e345bbd4ff205bf5c11c7a586d85da70c47258c478bc1c1669bb92c6034cf14d8b)))
    (splitAt 61 (splitAt 173 (splitAt 115 (k 5 9 0x42b90cfe02993dc6e9ea700ceb20b0721f841ae3626836c70ac5f4a2b)
    (k 6 10 0x95af5fd026a1ce0b76873ca05b13f22e60b5cae5c605258f386560ea186c370808a28705995017d96a4c53c50052e39274f1200e65b62aeb8707a5f2f070b93a6b98a7618b))
    (splitAt 103 (k 5 8 0x1890e0e2148be9016d45325bae74e15f37472763)
    (splitAt 115 (k 5 8 0x4299fc1c7299565c6c4eb20cf55c96385d3e2b)
    (k 7 10 0x52ea1425c2d028194d51b9ca694d61d276a878971adecb9282e5d5a15c93802c79ae5004d71812163e0b20aedfb0481a93848fa4e08ad4ab6a9314d9567028f598e68602260b7efb7ca4043cf4b))))
    (splitAt 145 (k 5 11 0x12b8d56264bc4832f0e055d02d71e9639a0218b976bd467005c96495cb8e0b)
    (k 6 12 0x64d3ae027cda27da92c06a2bd27875c9013169b6eb80138d72e75ca918b99baa45e9609e2054979d01d024cb14b8c47dcf948fd3e66c248b62dc6a88feb))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p158 : Impossible (0x8100000220000000000000000000, 0x22022222260222000000000000000000000) :=
  (splitAt 115 (k 6 9 0x1e9624f138bb668c20966e98a7005acd41099a73356fc017b722b3a6b34cf4e7a904a4d359b15f96b35e915b8f54cf4229cd95c763)
    (splitAt 91 (k 6 10 0x11e2a11370b062fd72e46ba609a0e6b128cd204aeb2e4a451a29734b52d26931a805ca817125094f563)
    (k 6 9 0x1142b126474f94a0add27417ca78b6a7a3949d14809f28305961d2d506914b02a67290274a97a305a0a969cf4b)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p159 : Impossible (0x8100000200000000000000000000, 0x22022222260222020000000000000000000) :=
  (splitAt 149 (splitAt 103 (k 5 10 0xd5e00dd574f23858f96e1053c52a6c375479d0d26aed1e605bac071c12b)
    (splitAt 91 (k 5 7 0x2db15ed511e767d1f091a05c368972354b4581e775ca62ac353)
    (k 5 8 0xf4f1c1691675cb634584c5353bcf0e79aad5278342fdab382d2a586a629356385f631e7a3)))
    (splitAt 157 (splitAt 107 (k 6 8 0x3cd050bcead62bfacb6e9637748f7da223a69cd1c42b3ad186dfbf28ca7ce176fc6e9cce6a771e6e3)
    (splitAt 95 (k 6 10 0x2ae00e0215fdfca153ce16c4d217f2eaa4e08512deb00238545bccf19a9b18932ee67c9a6e3)
    (splitAt 83 (k 6 9 0x4d091c1e6ba439b58cd39baf09a3179b719cc9a68d36aade1e890893ae9c32c46e91e63268e3)
    (k 6 12 0x1247f0e5c0f99432e50a3a328a64ac4c94968b6889e82d33a3a7cba981c2b17ca40c847a9d1191a1d0f8c5ed42813108e698a89fe889953))))
    (splitAt 69 (k 6 10 0x36ea548c4e012e047c3d48854b1774d5686dfad8a29a4dda1e08b38520b47198a226d2939eeb)
    (splitAt 61 (splitAt 173 (k 6 12 0x257159729672e96c45911853f53a3114b253a066d070a8943865d025e1d8d721c1ef0b8e0b4409eb134038e5c10f7355a6d2dbed291ed0e701e6e345f2e3d2eeb)
    (k 6 8 0x317859e09f30474ef244b0c40cfd528183ddd3a5fa5c775baa971e6d2e6b6e979b40879dd7aaf340879a920b84d9e0aeae7e0b47ba934988e9a976bb))
    (k 6 10 0x2b7ea2bc258fba7795282952a1958f47a954dafd6e3bad26cb3efd2cdb14e0c5964477459ba05a3dc8a59e916de13cdf3628ef9b1c362ec6c0e388f199d3)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p160 : Impossible (0xa100008002000000000000000000, 0x220260222200000000000000000000) :=
  (splitAt 95 (splitAt 128 (k 4 6 0xaa0730ee77e2f0826d518e7284c3)
    (k 7 13 0x624487b4876a6309a03b58209b43816a2cd261e26360b4223893166763407634c62584d112cea9c3634ab04e775ad592b6581ec6d9fe36013432c331856a975f1c463a982d566378fa51678cc4176a85036cd9e658c6f16618723))
    (splitAt 71 (k 5 7 0x39c542f13942314d7e01a44c53a594cc688c972691342c2b)
    (splitAt 83 (k 6 11 0xe4f6a72a845e56fe6479594c86299cd96ab78b9cf1f87b1cb00282afd98db3d29a4c5244c2b46e6f50a6b0fa9c9bcd02ec6f51b3c7a9ab8222c468b08e23)
    (splitAt 77 (k 6 9 0x4d93e54901ff99e0e4c23136d1685c332380d059e02a170cc2ba1ad94e65c4a41ad7a1453352e2505623)
    (splitAt 119 (k 5 7 0x3f247cafea050c227ea45c0a183bd3a68d0bdda748a173288b)
    (k 6 11 0x17fdba7308fe4f57a608fd48111e78828808e298e4533cceba97b9610b304bf80aea703a853e730db48bb0e0757b331bd481d514d0b))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p161 : Impossible (0xa100008000000200000000000000, 0x220260222202000000000000000000) :=
  (splitAt 95 (k 6 9 0xa920d23a5f41332cd261a0ed5c8136a991f392b52806a0d866365ba0ced9fc98fc7caa2a8cce6bdce2630183)
    (splitAt 71 (k 6 10 0xf371354cb8644a4555c3263252e7e3253220f12c00fc4599863a170068f1550b1631cc78a0c2b)
    (splitAt 77 (k 5 8 0x6cb6544f33c890c9a29162032c7e5ed941a45b1cc615aad2586f5441ccd2ee15a2c9643)
    (splitAt 119 (k 6 10 0x6e626b30c9b932186c921474c0b24b3700dc324d7eb83e50a6e4adc0ccdb22791c2806642e619326215daa1e6c6ad2023654b01a2cc8663)
    (splitAt 59 (k 6 10 0x2a82e56334898f64158ad712586706291618cbc142b05d025a64084925e22cc1a1629319782897814b)
    (splitAt 125 (k 6 10 0x1240892230566193464b0cd1587520117b900625478d545a10530319b44050cd0c3f667989b0a5cfa8633c80c53832faa43199fad1afa110088b23d82cc3211453)
    (k 5 8 0x2cdca25667ea64e14b8808b6da479c6e4c862484649639e5c645a260c8a59d3)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p162 : Impossible (0xa100008000000002000000000000, 0x220260222202000200000000000000) :=
  (splitAt 137 (k 7 11 0x13406b0c68472b3082cdcac04d62a7cd059df3b774e7caccca22d18a01d8c94a3672868f3254e6015729068564598fd4898f41061b4c7aad72a45801260c335445c6b08c14d29a3585e2aa34a70d0d8b)
    (splitAt 129 (k 6 12 0xe4866e982faa0c89ca9b08f9511ca8f31491e22698a99fc000bc40a90c89d8ca9b915420b2696399b5591d4b75aaf885788978e0e2b)
    (splitAt 145 (k 6 11 0x148a6c64b40a974e545254c898a7103c5854c99f6d16e95431294b454044205e05a96eac22b0cc525eab45594268a54d2d862952027ebb96e482a58d463996e042ce0b)
    (splitAt 153 (k 7 13 0x15b3a7345511f12aec4aa625db94c96d54157ec5688d4af498a4ab84daac898564b6f6950986cd76937d2d76d511744998d70a6dc0b49441645baad25112696ab42cb188e570f0aa20b09a2cd4a2b)
    (k 6 13 0x63678221a61539cc2f20438c6c56b5f2b72a8a8bb4998df0523576817a5a8d46c66cc8b0ca295715ce1f7d16362056a921c500c4681e24d46fad57618b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p163 : Impossible (0x20000a100008000000000000000000000, 0x220260222202000202000000000000) :=
  (splitAt 77 (k 5 8 0x12b40a86a0f8f664adb195a290d46d570c85f3cc55805e9cde863)
    (splitAt 69 (k 5 8 0x6a9e6038c4e575745b9c89f815395bf36cb51522ac48e1458c41b6c6c3)
    (k 7 11 0x16d53d0a162b6ce315b13c7a908210b1c2c3c5645865e81b549b986508420c369934654c523dc462c572b77845d8c669d03221ab8573a118751923d4c0c685e254c1580644aa843b1a73)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p164 : Impossible (0xa100008000000000000000000000, 0x200220260222202000202000000000000) :=
  (splitAt 137 (splitAt 77 (k 6 10 0x366a902b1760568aec068816eab6c6c563b0ca70e914827c9223e6335142d14ee2389b0dd39158ad70801539bd08b21d92c32293c4e124f9fb3)
    (splitAt 69 (k 6 8 0x18bab041acd0197cd61b71bef032e041d3c1c2a9633546895a822a8b6ccf1c62059aaf2800ae4600441165763)
    (splitAt 61 (k 6 13 0x12dd70c88e66a41982c54c82bf167cd2adc10290ffa98ab8d89fab13b25cc95b98a851938a68adde422993228ac66c94809a63f678c14302682b0c2bc60bd84cc17a88f12c170763)
    (k 6 10 0x7cdce17048c50a646e38db240c90a5c620ac669811e8fe69721449b14962ba0458f9795c6837be4d11a3453125d8dea05d184d92dc10ee54698fd44982dc0cec8b))))
    (splitAt 145 (splitAt 69 (k 6 9 0x28d522a3cd16209a82cc6a94568be1e801396331aa951b083f7227850a66b2b42c876bb444562826b97280b24b1685ea812968b88571505fb3)
    (splitAt 61 (k 5 10 0x4d8a052a61344ac6135b2c4c3315c307d8c8778903e68019248a8134c60aacb1fb3)
    (k 6 8 0x24c1ea41340f316ac10654cf6b1158135e9d8c26b805d1e2d8d14a98a890b907c97ecf72134c6d98a826261b6088b65ba2c60b07c9643b)))
    (splitAt 41 (k 6 11 0x316c49150926cc525452825522e295274485c51f315b3dca87caaf55b2222b47c943e0a4b149b2cea5058a0b8405b842c42ed8ad39aad23b64c9aed4e0571555c13)
    (k 6 8 0x32878805d3c56191075c66a1e44c4cc6b773211456695282b1a7309ba46da8585e6445700a9cde845aad8aeab))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p165 : Impossible (0xa100800040000000000000000000, 0x22026022a200000000000000000000) :=
  (splitAt 82 (splitAt 73 (k 6 10 0x32eb113689f07966f15897cf004daaaa651db9a37f222cdb7019a6d652cf99630d546260c91e4df3c1bd52528c91f53)
    (k 7 11 0x835abcf89ac451a159668668ec69178a54cb3b218b972c6916eaf792b9654d19b6d424abe2315297a51c9e2bd119e54339b87d05669b44755daa52f92b67df3c6394a2b3720e52a738311e4dce58d21b2c8c06851aa8bcba1833))
    (splitAt 92 (k 6 10 0xeb55d06adf299154a1a572b5682b95a87df12885e52a86f590db5062d7036987c0650db9baa0cd708fba1f057c350a50d72b7d97e3)
    (splitAt 72 (k 5 8 0x468312f2e62f8e4d537a32633d725f314f9d5030b963)
    (splitAt 77 (k 6 11 0x16bc55495bf5dad07ac337df6aa864ee6831c97c7aeeae421d035c895e24bb6732e68cc6b912f222e3d763ea6da2006b1f02d673254ade6f911683)
    (k 7 13 0x42df6392d68f7cd06b5773e6966ed6f9d9e737c8610e99cadea321f347ebccb55079a43fb1baf560ce068e4c9fe64825fa5e92832956b7ccc9e247a0e86ca999cd16930d0655a337532752ed41e13)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p166 : Impossible (0xa100800400000000000000000000, 0x22026022a240000000000000000000) :=
  (splitAt 73 (splitAt 72 (k 6 11 0x624d69b677fe0e7c659dbe09609c2ed5eb3676360536fe0e7c6d9b212f0b12f59565ddf3de997a9893)
    (k 6 11 0x10b6c81b80d9ad67795feec4427a30c55d90e6abde5abcf2206799cefe445830cdf3126996ae4d531c84d2ac2b6caf77ac2c18e6cf7cd59b2c10ed1255309a59f34c5c066a9be643))
    (splitAt 57 (k 7 10 0x30e90122b1f32be0ab1248e57d269f127eaace54af9190daa7839511b44136186c5ac872aa5815997365122be96ab16f9c108bcb91298935db2952be1b3658666b830849caf13d40d12cab91b967373bba90d5883)
    (splitAt 65 (k 6 12 0x9a9421c8e9a5b3d2b0b41a94ca8b59295307e7a0d16105675602e68370f2cc94b1a559cb222c9595c9c8cc6d8e04bd357554459928acec6834409725957a2be87235db47eadcb)
    (splitAt 77 (k 5 7 0xfc893f255fab6da5de56a0d867635672a81c906d8c8b29eae6a90c6ad530cbe7f34aa18e4fcb)
    (k 6 11 0x12b65434f8a43f1e65b74fecfb24242b333e5a3b0d9b222dabcce9c8a52adc858ef9aadfcb968f92acf22a6836590421cc473f125441aedf2c8b9cb90afb29c8b1c843b1d33)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p167 : Impossible (0xa100800000000000000000000000, 0x22026022a640000000000000000000) :=
  (splitAt 84 (k 6 12 0xb4e2d12f09679b0a83b4a8f5da44b0865d32f4cde54deb5da83a182454197c53d0b3f46f48086237415775b2d862b54547581b40a9e8dcb)
    (splitAt 90 (splitAt 77 (k 6 12 0x5afd3acdef5baa0d068843cd12a97f444dd52907d2d3b5354aaa76af5e16136d345d877c4ae2d5334434c93554feacbf4d534ff99a7accb)
    (k 6 13 0x353a91cb0fabe206af336a2483a1b2b9e43507e9fae0645ea419e9aa68d86c0ec78bf59923f458fa81ca56ba550cc99ed127decae7fd116cb418ca6de49f5d8e4703528b920cb))
    (splitAt 88 (k 6 10 0x297c71509a41b57ea51988d2a6c33ef9963f11a9552a3761cd50db3e77a66506103dcbd62b454d972673e2eab22f53a92a613356103325da45870cdf3a1ab3)
    (splitAt 80 (k 7 13 0x2578f72f0c3ef25a157cace13e49121f7cc3ec916b0e46d58a8b7e3e06e268bb0dcbaad9586118df1cab0dbe704c1cb2ae564eac50c20643695ea6ab27de485495f5b2d8e462b6772be743)
    (splitAt 83 (k 6 9 0x32b337303aa23c12cb789eb2e0e5999f3dcd5f035840e06c0d063736650d59c0df4d0d5b997e9a52edf5e2acd16e3f585751bf7bd08bc5b547a67372f12c078144a227ad9923)
    (k 6 11 0x3122561edaae69b8f7a48de996e6c1591773a71624c54bbd51e964cce26c8949f2450c55cf66308190da03b886b3283d3b2aadb9da88152e754b5f2f8f79be53543abccb))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p168 : Impossible (0xa100080020000000000000000000, 0x220260a2a200000000000000000000) :=
  (splitAt 57 (splitAt 90 (k 5 9 0x4d19db4452c9cedee4d221dae441d3b572117b4ed6214b4c8935410b3)
    (k 7 12 0x625068379e28d9406d7e903f1596caa788e56b93deb93278b4bbb103389a5ddc8e8235679930d54f49731cd062e47f94a8222ef7ab14fc402c84982f505d06b2ed7a443bc5a74d73a4c592d02c8b))
    (splitAt 92 (k 5 9 0x1435999567c92b2f5893139524c4bd6acf1323)
    (splitAt 106 (k 6 9 0x114b9e98672479aab25f385cc49dcd727e6c033567088320cd250665cea962472b45b8378440b73a35663409c99f3b9a290674a24e4c8b)
    (splitAt 120 (k 6 10 0x19516914856306666a9521584595ca892b20dde8f98a5888b01ee559227245d0df2b9556aef935c0db1fa4598920681643)
    (k 7 11 0x86b7785cf91d648f5648cac5254ade419359a24c6691090060d50868344888a6f864d59a32341a458eee86b0cbc002f58cd73c533780c52c72a923337a22c1660933c8879a64cf2d7b92f8f5912b33daa93e0337a2291bd3)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p169 : Impossible (0xa100080800000000000000000000, 0x220260a2a220000000000000000000) :=
  (splitAt 69 (k 6 11 0x954a33ce6e100c56c8c54cfd1a11ef06068518ed16295f3bb98d52be517037472a07900bd72494cd01e40336aecb9cc381af01ce64623)
    (k 7 11 0xf4b2837b9a635c8d40cc0703e6e501be8c86ca5c061e7d3c5e8e01e4cbeac96b5ee4256bdd302f99d395a1450b0cf26ac0f0056b70b865833566db4088f241173533a3299977cb865cd65d1c594e199cdb69736206723))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p170 : Impossible (0xa100080000020000000000000000, 0x220260a2aa20000000000000000000) :=
  (splitAt 155 (splitAt 103 (k 5 7 0x33b7b94594e06f77f9ad59170340edc81a45a336ced511f3)
    (k 7 10 0x6b07a001cf1db479ac76d1f06ea016a06b9306b9be3926b81a19a18073f010eedf69b70026f819838021db960368e654535e3375c3c2c813c76b9286ea65cd6eb0c3e3aae44b466e5cb3))
    (splitAt 119 (k 6 10 0x3b6f6a12d781723c3561a049adab526f335a59af01d3752a73f02e66b966aa396afb2558b364fedd251d1d926de06392ac0b)
    (splitAt 137 (splitAt 103 (k 5 8 0x543394646e2d35c90fdc985ae682500edccda45a3332)
    (splitAt 133 (k 5 7 0x4aaf2a689767da6d98355e2f75e568b522172ac3)
    (splitAt 63 (k 5 9 0x9561f034a9699b38872479cdb201cd6d903e0c7284a1269164b424b4da64dcd6b)
    (k 6 13 0x64a8a17c60b553706c34cb8e40735cab02e61f121b5c4c3e8b22b4f885586f372c720732953217dcd78ce5486952d3e2363aad6cb5e8cbcd619eac19d3))))
    (splitAt 125 (splitAt 147 (k 4 7 0x127c8d4a96be13966aa3080b74e10b3)
    (k 6 10 0x126e0ddbc983cb1db275b8a749638998b368568b06f0f3ba7fb65b8ad165d31ef836c713355020f215c9a938a62ac7b9011336859a3))
    (k 6 12 0x1d22368580575c53a3a29503f6b49baad775e2dd4cbb1dd2809ac1a51902d1166ea23da4670a4a059b3)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p171 : Impossible (0xa100080000000000000000000000, 0x220260a2aa20020000000000000000) :=
  (splitAt 53 (k 7 10 0x94e8ebf2a52437cb4664f76c3049d4e9f2db99e78bafe533db99f325b048b5ab92f1600f7825f0b6c12f885baef116c130b2536764d5917299499392c6f98214569e11b28622c866c1645a33)
    (splitAt 59 (k 6 10 0xb34c84ad7f96635aa4b59ad903b73cba668ab1992054c9c927309b39be3d652cb81a65f42e728c1181c1305f941e4d599231b99f3)
    (splitAt 47 (k 6 8 0x42d4581a5cd0b6a23c967245f970b6169300b3cef76afc919a3134cbab94e5002020cce522b6464c6bcc9a73)
    (splitAt 119 (k 6 9 0x40d6a3ee635af4e6ab4cbe5370f82922d19fe4cbc4d92c8a981931a8dda8c9a731dd8aa77923c80ee685cb567cd193d19fb3)
    (k 6 9 0x9249ee74479ea4124d59f719b24d7a733c9f7d18a74e4790d039127392e9bd953c58d5e83e647b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p172 : Impossible (0xa100100800000000000000000000, 0x220260aaa200000000000000000000) :=
  (splitAt 90 (k 7 14 0x294f490ca5cfc8738429ee7957c91a321a3dd2fb282a02b476aed6f9b92d44674fe6d3026d06af0688d3b93be5565b61bc951cc6d96db69b8f12b723e70f725f34e7590261e07cadf321abdc08e44aecaa3a4992b0fa1833)
    (splitAt 115 (k 5 12 0x8559be019e52b731ae40a3579e0ddd42b9712a9998df272273b9ae4aacc78965a1c8dd7ab)
    (k 7 12 0xaf1e0795e292bc095599254a5952862b4afcbe7858aa576a0dc86833c7c484cf3e16f2a9204d41b45bb55a82613739f918e4057595a05c2b4837c3d5980fb3226959959a4795c9c89743aca77f20619cc68d1ab5740f99a41bdf159f8ecb)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p173 : Impossible (0xa100400800000000000000000000, 0x220260baa200000000000000000000) :=
  (splitAt 67 (k 6 10 0x434c7916d050bdab722731c8d11f4c7dc2cd954ce72e41a0bf2b1354cf9fd6edce49396fcdf66e431833)
    (splitAt 82 (k 6 9 0x256d2b97e982e07a91f4dc19e5fa5385dff3f590c33035c8d49cce6d07511d8db2c1998e1b24e7d2b365a4ab461b754a67330ac9a9c8b7f4b5797659f3)
    (splitAt 112 (k 6 8 0x14a6ac335607cfcbd32a347ce4996d7bcd25c066acfd26af4d683443f4d8d063527355a7c0cd3394833ee663)
    (k 6 10 0x3f2adf122c6690c52c7b25afcf975b568874cfd3e42b6fbab33a639aa0e44b0abe1f3c41bdf1320df112ef87ce068cd0664381a478a743))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p174 : Impossible (0xa100010800000000000000000000, 0x220260faa200000000000000000000) :=
  (k 6 11 0x18e505e6410737e886335e842aa0d1abe72443a192991e88bca6958734860319ba91bc8703c5e817887ae2d4c3762797110eab)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p175 : Impossible (0xa100000800000000000000000000, 0x220260fba200000000000000000000) :=
  (splitAt 90 (splitAt 77 (splitAt 78 (k 5 7 0x1ed2e7158d105dc064b54d9337dab1310e47afd3a3)
    (k 7 11 0x4ad0a81ae40198d52be390776ab589434199ed902bb229cd1e68090cd4683054577e4450c1dd8214090662b889d619926c6b85af8cad0d64a2cd4af80bd01765b240ff48b310c91adf37ce06886af8b))
    (splitAt 82 (k 6 10 0x3ed7a41a2cd94c40ff3e4db7ca472aea946adc845e8a676aa2ca84e68e94ed264dd70bb4c1dc983387418da670508d6159713d703eb)
    (splitAt 72 (k 6 10 0x1da837c9c32bf20dca62089962b971888a99bcdfcbd1886cff24405eed8aec4445c8662b4b924febb5b2ca43012d4f422f13a0b9833)
    (splitAt 67 (k 6 10 0x9cb90b6df3051ee2087ee441a671ef7cce9ce46bb9952a3def9d3395b7cfac1739437c9aadce17329de5c8346965b2f89ab21d833)
    (splitAt 112 (k 5 10 0xd4d53d29c220cc5319bdccab3d3d49e5e9ad341b4c06190f303629fd6359cd51a64ee663)
    (k 6 8 0x249919699c0d66e5c32273b9b549239a9595d6d72c29209619be7f5fa5ebdadf7fae06831ebd4832d6f9c97035effa8a743))))))
    (splitAt 98 (splitAt 75 (k 7 11 0x154f2f462067373b9875eb3855acd557a735faa773e58d0666301d66808257a7274ad5e25b9897ace9e2443777a0338c893978c853a56acd90423eb918a556bd77a726ca4a9c563d36aeab)
    (splitAt 115 (k 6 9 0x35c3a80512fb2606ba1bd798a1f64f88356f31d56834f87b7ebd489e5b5eb8a6ea6aa3ce723859bcfbc20dfea46ea0dcc603)
    (splitAt 80 (k 5 9 0x12b4d33a8d5f3e819a3b4ab73103a1a57cd7900e86986123)
    (k 6 8 0x3b323b22b73923ecb732996d51b923926a304d3a7aaeae52a3746836ab51a0331eed6af0354bc449c9c0d9561fd7230aeb3e45b559caa84232da5e2c79c8dd6b20381207b98deb))))
    (k 5 7 0xd54060236011788d5540ead06b0aa8063)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p176 : Impossible (0xa100100080000000000000000000, 0x220260aaaa00000000000000000000) :=
  (splitAt 122 (k 5 9 0x567b3299a0618d0b3533bd1aa1e54c201b72cb4da0c3388d56830cf2b35de58bf481643)
    (k 6 11 0x2509b67cd64bb481649595826f284c78b0092bb221da4093447ace568a370631731ad759f4de51988d966f1195b65aad20406629aaef8430185a28176232c8c388f8b))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p177 : Impossible (0xa100000080000000000000000000, 0x220260baaa00000000000000000000) :=
  (splitAt 88 (k 6 11 0x472919ca73fa3e61379a43556e13fac8f0309ac42a7de7c0192fa88320536cb14a48b3a64a443c34c171e5166489a178a508ed5b132a2339cdf09519f111eab)
    (splitAt 96 (splitAt 77 (k 6 8 0x136ea669eb6534c64fa936b1e394206016db7eb659af2b34df059f7c0dd037cd6735cb81b8781643)
    (splitAt 72 (k 4 6 0x4a99765627045479ba96a6270443)
    (splitAt 82 (k 7 11 0x6691e4dbf414e0a960fccc140da2d0b6a4e32fd6c4eb2f7c123719b635ebfaca9c2b48793029858ab7da5478544c9588d9620dec97b998d467a04b39a6bf495b657b889a51b66cbc2a2db37cb2c10e1c46d5833)
    (k 5 9 0x66fdf979051a542a4664bec0631209afcbd468320887a3))))
    (splitAt 90 (splitAt 77 (k 6 10 0x365a894690a0936f96b5c0d86cb351af0a6bb5c3d3365ca66be86b16669c25a72e548ba1417deab419df00b)
    (splitAt 65 (splitAt 82 (k 5 8 0x1695af3d46fd63962e26bd3d26b34ad58da1bae1605babd3a863)
    (k 6 12 0xa42bc1ef343759a0ae3598d0aed5ea46f6a0581e2d9acae723fba009a1d4c12acc8b89b42f2050331a05a34e78a12320e99d08ca1c4dd0857c3db436ad8b))
    (splitAt 53 (k 6 9 0x40d75804dbea3310fdc82d1c79ba8f119c4d467d614cc6cd48b50228a1ea6f90382d869b308321431de7eb7504fd6b58e4598ed62dab)
    (k 7 11 0x2b79bcb288411095afc2ecc320539491617325e407b382e522c7573e685905e64c698ca6b17e48598d33caa15062dab6277981a8791ec15af6269cdb6ce70b85329a37ccda2c9519a6d42da989b670bc82231a84c5cc80382feb))))
    (k 6 10 0x53dfa26ec9f47ae133a7a92a60b8455a69bb1b5434c03066292a2e002ee970071654aac120447f51d7ecb1623488f9d5f5a6dfa8063ac91e09566237abc5806372f2b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p178 : Impossible (0xa100000000000000000000000000, 0x220260aaaa80000000000000000000) :=
  (splitAt 77 (splitAt 88 (k 6 9 0x659cb1d8b8566433c0d023e7d573773810f467595e0118ed59a59bb1ef99a9521f03579d0c8b)
    (k 7 11 0x32603254c52acea3044bb486917d56a037ef6198c2bcaf14327352919951ebb57a69b58854d00358b81680678b6b34cd18459cd1a2a5919301acd01d58936cb266b0b81a042a95e560b34f780d9207fa74687d0ccb))
    (splitAt 75 (splitAt 71 (k 5 7 0x4da0c12e644db20040cafa8120373810f46683)
    (splitAt 65 (k 6 9 0x1990389749bb435d36c6d8fc6b46113b5420106f266b91ab5a4c5650ef96930ac61b56430536a11306b8ca52f9cadc61b56536d2d5c0f2b)
    (k 7 11 0x16348e80139582cdcb869cae99ee7a90273dcd1e01932ba900d22ae74969a3859b0f3e100d6d59d3e5cab9a35f4b946643a546e3483c5b689f228647650699e303eb04937528f5a333195e2d00d9754a68cd06d5b13)))
    (k 6 10 0x728464653209303faa10cd126a35ef061910a46632bc56da14c16a428a6f96a22665ebc90b626f96a423a72903d8939867390a68c1990db36515f14e9953ab)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p179 : Impossible (0x2008100800060000000000000000000, 0x222260222200000000000000000000) :=
  (splitAt 73 (k 4 6 0x19b6a8394a6df21cdfd2d40ff2603)
    (k 7 12 0x8921af5a084e5e9e864f8b21a210688b1f55a9930ae368730b0252ae1d552b2a7278b6a244db5c8fec09c2dc5faea5f932dea58e869b740a6c8a85849b6a99ab36da8c4db14867962301dab2dd3b931fee802619ee533450cc94b9dc4683))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p180 : Impossible (0x2008100800020000000000000000000, 0x222260222240000000000000000000) :=
  (splitAt 75 (k 7 12 0x6e5ce8f50e7c80643596a99d1c783a1be45c920ff69859d03852734660997d342807172b5e8a9bd106c94392da600da627301e8d052b40f4e302d72548af37a618453d65a8ca664c52c17a3d013a0caf45663fd72763)
    (splitAt 84 (k 6 13 0x2aca6a98355a0370f2a59796395154c59da70f89a54ed222cb72c965221589cc0b03c23421b8412f9c0034c2d1365e64a9b7395038d02b94a701c23a8d32a683)
    (splitAt 72 (k 6 9 0x6a5ea1408b865acd7a79b149da8cfebb19777eb1c225056f464d95cff1bf5acdb1e7785ebe2db1e2d7afac49ea52b21b87cadb2ccb16a332e6e3)
    (splitAt 96 (splitAt 91 (k 6 10 0x139da4da04eefea92e6b37573e8372a3465aa3166f37325cd36d8d36fd625ea52bd4e77a1bb4f4cc9eb)
    (k 6 10 0xd4e2fd3d193a52ee6590d7ae437ebb19775990c9267156c3159ba993326e6ab7443118e782d860168f2e7207dd68facc3aac21b0cf528cfa6e8f2ec603))
    (splitAt 66 (k 7 10 0x19a64a973fd67346c19273d48e4c9134fa337197364d9c08cf1a6cb4dd383fd31b4cd385cd1387021c8b3aa649d7a2313be8f2fb6a7053e4feb9536e0489ada6df0b7e789c25e72aa1e839cad97697ac22aec603)
    (splitAt 82 (k 6 9 0xc531b54c7224a7eed860b32e6ca0c2e19017e9d0ab4188cec78a9c2a677f265119f58cd4a55a5cd369a6fcb)
    (k 6 10 0x21160139f16c93eb408bf48bf56cd39cad97122f15d7aa9b5cf6cc4b322e71b6b9b4c1869530a86a9c0b412cc92bd4b55073a041bf5c58d3)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p181 : Impossible (0x2008100080020000000000000000000, 0x222260a22200000000000000000000) :=
  (splitAt 75 (splitAt 88 (k 5 6 0x1ed79a35b29724865a25de48f9ce1f1eb467b963be40839bd3)
    (k 6 10 0x8b2d667b92e4397904519e340cb3a78379a27f1daa4d54cc76ee402967cc768d3a8d0cb7a13362c7235a7349d334a8e6b01a692a266eb443570c9e568364c52c0b))
    (splitAt 90 (splitAt 57 (k 6 9 0x79bc9007b4b9bf3652eef9827bc49be5f343124ac028cc6f254bb1f4d5ea5e896d76b2e683)
    (k 6 10 0x1f93af6accd0013a89357736d44b92a0d2147ea6ddaf9c8eef0b89a871aeaa69f14bd624c00af453e4cb98d6aa241a3e508492b95a03c5661d3c85cecb))
    (splitAt 72 (k 6 13 0xccc3958a599ea5c94f996659e233334a3b679ce32d7bf0098e290e6cca0caa362e1a0cc4af52f7b2b96a7a0cc12799842999973)
    (splitAt 96 (k 7 11 0x29705939ef9dbdaf020185b64c8f41cd9687196b3356566484928067b4b8b34b8556584d09b94f525c2273c06233accd75e173e9e9bd6a31db3c53a126d3274321a5df0eeacaa39ae17094017e942fae156eccb18d3)
    (splitAt 69 (splitAt 103 (k 5 8 0x7abd11751aca44ca7af7a97b5e2f918885ba40367c9be746e962794f723ff62033cc80664f3)
    (k 7 10 0xa773639a7241336544799b2ed9fa648e78e59997331a0de789b452f4ff38588f690852a562cb01e24b66bc12c957eec2caa6b5ea26b1677b6f691ece9856331a6cc20504deac10d581634c5257d9228130e1b29ad2b))
    (splitAt 57 (k 6 9 0x16a5c253a6a91afeac5802e3f3f563c56fd0d300d5b2d502a56b7332002e28f76d7fe76c9033a4b908c0b)
    (k 7 11 0x969bd0da603319ec904e840c8a6b9421074ff3f474dce539170ca49ea4b8e415cedd1f4747afc9faa2714076a005b765fa47767b656bd665c3314ea5ca6b39d6566a802fe869d64134073e4feb4ae5680de6ae746fc5004c5e53)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p182 : Impossible (0x2008180000020000000000000000000, 0x222260aa2200000000000000000000) :=
  (splitAt 88 (splitAt 78 (k 5 8 0x1ed7a323175ce8c0a529ce9ac4d18c9126a2aa14cc8ba5a023)
    (k 7 11 0x3b443a993921a50fdaccc9789a64de989b29900b5cd8e10ef3454233e789759270da68735baf11577b5491bbd1f254f8839d0d7ae54e2bdad435b0c8b44a24886b89a54c123c694a23e2fab))
    (splitAt 92 (k 7 11 0x1adb3c0e27ce594008cceac026172b4c5925614aa52b3020d37da0bb4cd69505e94045660a85ec90999b0d46ab148d6e1fd7c80cab2415623e2c166bbdeca619b91ecaa47dcc68d0ba593ee4c62335bb781015ab1a743)
    (splitAt 96 (k 6 11 0x2528c4db4591ff72d4c4c72a3470816caa702b1ba36611608eec3c6bd284448ccc5a953d3caec6b314f3df1324c178f327634d32803917d5b2d95daec854c0afcf88c0664563)
    (k 6 11 0x52b05dbd5e254ace95818e3692a938db81464accf1e3cc0d69dab9c89c0b9c9261ae22a52ab3840a46632bf4c9d9418635623194f9d8dcb))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p183 : Impossible (0x2008100000020000000000000000000, 0x2222e0aa2200000000000000000000) :=
  (splitAt 107 (splitAt 96 (k 6 9 0x19bf7866c72a85f931a37a21e66c29f2f3489011eb888725aa4c8dcd131acdd0b95b2ed70f1da358edb2e5334f4d4603)
    (k 7 12 0x64003940d8dcb054182d8e3c142b6ca0fd3a0a96cd3be282f17b9b3980afd469557804d06459a74fe3649a198602b34d1d065cde6a05e4900ad925da44808bb4c50d8681f85cad963b46f1da2dc08a9aaa9f65a8c0643))
    (splitAt 96 (k 6 10 0x10d21b25f111fc86c8e24dbe56374603fa21b2529e84dd66f2aacdc9b9fd493c5dbd45902f492c1560d1b9baf16eb05cd8e44afac19b2d65aa7026600c8b)
    (splitAt 98 (k 5 8 0x1edb27a0a057a11830f6852ad06744fd4ce03)
    (splitAt 90 (k 7 11 0x69b2afd0aae16e411ca91306229170620df24608c9719973852cfecd9a653446d2978b8580c96a11568556ebfa2368e9cd076a0d227b5693608d4bc24ad178a69a93a78434f1234f78034a0c8b)
    (k 6 12 0xf691e4a34eacc12b2d6e49273403344f92184a63e1afc021af233e3d724c7176f6063fcc8c2bb1a17f162539bd0011665e217f902eaf5b28776015917d483)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p184 : Impossible (0x200008100080022000000000000000000, 0x2222260222200000000000000000000) :=
  (splitAt 99 (k 4 6 0x3d7d52889fae5309a2b24627a01988)
    (splitAt 57 (k 4 6 0x26dd57e650a22708969254577b488d423)
    (splitAt 64 (k 4 8 0xab6982bbc8cb15f29c9fd324e19ed7a4e2b3)
    (k 7 11 0x4e54e1cb5a1b66084b15ca868bb550122182542b32ca8d06f1523255663bbc2d46c508e0de32a26bdd65345e889a8d8a4304635aad2e252ad92f943dab4945cce6433544b9a52b3b5e1b6d1ffaa91e2a99e86593870494624f8b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p185 : Impossible (0x200008100080020000000000000000000, 0x2222260222202000000000000000000) :=
  (splitAt 83 (k 6 13 0x12e732f724a2e33003d32c20ce10e6539330466362b5661b6e6a9f3997129ea476a9b54f24e106624dd529545477785dcd4e03054577e9c5a6794c6bc5b54c5b542e72b6460c46643)
    (splitAt 133 (k 6 12 0x530429067b423334a1ced3b4222b59bd3b5501c123678a535094ab2512f8bc52841d7496065c221851712c2fd496a1325a23bda4cdac6b)
    (splitAt 123 (splitAt 157 (k 4 7 0x2d3a78122f850e08d43a50b)
    (k 7 12 0x21a82a8f42532f0918353913a54385c2e7a283e2c06a50a88ccb2542281afb9d244e94f4460a870bb12a8c27fc25a1c5e7c59924de3c08a30b25a35d33254a515990f4c978b4643858d273))
    (splitAt 143 (k 6 11 0x229aa9345c50f32051052703b4c52108400a12f12189041a335a563b789cb1129ad36a0ce6aa9734134a4d47ea4228bbce6871ee5b2d463d270cf4da47f0c820f4b)
    (splitAt 153 (k 7 13 0xdcda90c006d4251c5824128f353486003954f0709cd02f004943d33a55508cd544bab242d2ab0f8b29a9344b6b5035b9743596bd30db3c7c9323c33c7e2944a0e23321a0e14be6b)
    (splitAt 163 (k 6 10 0x452f10a3891d3ded526fc5566fa1f8a4aa783866b6ca9f13a42524d9894454bf901324c9583ad42d46cc4a0bedcb2cb2f92193ca632bd0d9c443b3e6411883)
    (splitAt 173 (k 6 10 0xb96a0855ba469dad6619da6a61b446e592e24592f0f12197a4664341da88c2c1daca88d412b539ac9406a7301bb5acf12d4c16e160c1245c0820ed544d62fb)
    (k 5 10 0x4ad5ef6b5306535489344b486a499a599a5229cba1a1ce09b48683))))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p186 : Impossible (0x200088100000020000000000000000000, 0x22222602a2200000000000000000000) :=
  (splitAt 99 (k 6 10 0x31a17bd6823acdeacc8c6bd1e9b86b826859a3caf73145dd5115dcd39a0174e4de285980c151864550a918087b9a2e34eafeb)
    (splitAt 95 (splitAt 82 (k 5 6 0x6a5b6b6dce78af4f2cc70b0a2cc870a03543500b25a2cfab)
    (k 7 11 0x5250edca4a1db8f53cd124cc01c43bd3a5b981321a63879487a75b46894a95acd68d705c25ac59856890e22646a940642ac5526ad6346ae9242451361b358168585431ab4477e48e1d812feb))
    (splitAt 87 (k 6 9 0x157a1eda2cfc91f59ae00e20ce6a02eec90589491fe70fe21a3f30aca3adde928332cd700b02f79a8c29e9179e69b78a04533da54febd49510643)
    (k 6 11 0x764c4ad4e5cd4e37355af58015fadcb55c24eef4001746ab878d0ed2235233fac87a91bd18f441a38a9467ca1a056aa9443469bd6dc400ba74e00ccb))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p187 : Impossible (0x200008100000020000000000000000000, 0x22a22602a2200000000000000000000) :=
  (splitAt 127 (splitAt 87 (k 5 7 0xccaad162adb1856dc0ce648b91e9ccc6814f341aa7eb)
    (splitAt 99 (k 4 8 0x1af5029b086e507e2c54e00f76833eb)
    (k 7 11 0xf58cf50520c15e82814b9c5baa11948fda6b424831498dea03369a329a0c4e759a660321d654e071268f505f88d08feaa4dd6d0910d07e92381e926ac34a4a0574cf7691c488b76fd26502b442819e8d1067d763)))
    (splitAt 139 (splitAt 99 (k 4 8 0x6a94940bc01ae0072914a58b3469cfa)
    (k 6 9 0x4545006a038b0a2189196b7111a4f74182a9e2c9ee15fa833ebe183c798d4182a302b31a876486407c5daa9e2c0ae99ca501ab04aa1c5ca4ceacea0af46aa243080142bfae2b))
    (splitAt 133 (k 7 11 0x1fcad00e2c8e0d116b688e8335609415ae42f41e94e609823c1d068feac7a96e4cd41daddf602be1e20951e988032d0fc5a3f501f5a2c7a925a87e29e605c578981eac35cdd2e54b8a4aceb)
    (splitAt 151 (k 6 10 0x32d00a214980ce2cf6be6086356750566b838f35c015a3033ad1600558c17a8805e19b017f0d183a3d4159d69cfd62fb189452b3afeb)
    (k 6 11 0x21280369e5e9dac5e659d0570a04b447121d4a62be2e14a8bc36953ca7975b1210a4a8bf4609b1da9d7e9ba02e3e0d0658ed48baa4199d72cfeb)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p188 : Impossible (0x20000008180000020000000000000000000, 0x202222260222200000000000000000000) :=
  (splitAt 123 (k 7 11 0x6454463348bab19b690ef824809b24c9c5f0d12b433439867060348fcaee6a738fe46922c999edea92d06c943d0824d92c370fa2137902334ad0eb9270b1a6843516eb46a0110b32c323425b458c8d8b442684e3)
    (splitAt 126 (splitAt 87 (k 5 10 0x99b0795618a0d94f48994d1a0bd09cae9e34cd2a3d542f726460a68d784ab698f4c8b)
    (splitAt 91 (k 5 8 0x173a4067a5eb39baddbc188cd729b4682b567b934f81284d42d37062b322dd3c523)
    (k 6 10 0x32194485111d7d590dd4ab0c6191250e5acdaeef9560570bd31a3af2bb4ede8507e2b4a13884b44813c556e15996c97a195646b23fd74e4444a2f5d2cc683)))
    (splitAt 127 (k 6 15 0x12b94b52b9580a699e81c51c09c04b42d08c370b001049168634cd5476b5f8595ac2b35a45f8e741780d22e39d0d345e0a30e7493550ace69f68919ee1050cc84b48b9a9d6d4f6b)
    (splitAt 122 (k 7 11 0x18b51847865406449d8cd448acb9af4f4c222f928cd95192371cabd066f166386ab4a6194c48c460b07655e097b59ad5a13e432c97b485aaed13346ad4824ed1d39a6abb4858d332e9349e1cd2e448c683)
    (splitAt 125 (splitAt 91 (k 5 6 0x5cae559a8de1dcd22e4325a8c96a113155a52f68eb)
    (splitAt 99 (k 5 9 0xd7096b8b29578a305aee1425d28900649c4895536e2a813842b8683e03eacd4cb)
    (k 6 8 0x22f00543f065a638849b133ca0249962b27f0c46cb4c0502a0e52ac3065e8d3682a1c486a000865d3365a25d89db08b)))
    (k 7 10 0xace8ddacf28ca2dda4388c5a679e16288d99e5e800538c2df6a9ecabcf2f6571f51d74ab5217323abb4ed75ee5f05ce520c47592a916255cbab21a030fe232d06266b9ad7a231cbc2e186432f5630239fd5c192f4eae0830e783))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p189 : Impossible (0x20000008100080022000000000000000000, 0x2022222e0222200000000000000000000) :=
  (splitAt 96 (k 5 8 0xcb63a4628aad3e3f89e2708f5895085e0f3294b21c8338a61aa285910de84b)
    (splitAt 72 (k 5 9 0xcd063d625c9587b54e43c42bf1b0c623d69ccf6991eb398cd89bc79a621e215973)
    (k 7 11 0x3f23b40acb148d637d36e27e73fcfa87eb2ff249bfcf170ce15570bc608091383e2c6a499ed22f1421199e469f9218526d23b719924cf6c3019f0d17a1a0e56869808ef525b2e566a343561856acfd223d234fd2259cc868375aceb)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p190 : Impossible (0x22000008100080020000000000000000000, 0x2022222e0222202000000000000000000) :=
  (splitAt 57 (k 6 9 0x156cf42280a14ad7ccb73d264cd70aa6a3669460ceb2a58b66a4639218e40b873ccd48001a2654623)
    (splitAt 65 (k 6 12 0x34c3795aa387c991c1e859e2ccac76db780d4130547161190d4d4af10d10dd25c6670eb224c87608921ce64b55f32245a6dc7e6b35430e443359f3)
    (splitAt 33 (k 6 12 0x21e21260941a020a3cf104b1234430ad27ab588791a3d051f351bf5d4a88eb42c924381d1f0470a4756051f22b)
    (k 6 10 0x72666c8f333563c9bcd3ad56cf387e36100349e6743e7437c9856434246dba041d6ab5f2226a19cf246d923d1534db47f08cf9fb3))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p191 : Impossible (0x20000008100080020000000000000000000, 0x22022222e0222202000000000000000000) :=
  (splitAt 123 (k 7 13 0x36616bf6d96a68c8450601b88c9e7c262d365a2bc5ad2b99e707adba1336a62344d8644364105a7033560fc825b1a997a2d13f13259aee585838cd64808da88913dd375b6cc998d76b6548ebc61830262bc38f403bf0c8d7c922908cf4b)
    (splitAt 83 (k 6 11 0x2868ae860de4b65f178d34f977467ab76f55a7419de24c25dae4b2919d6d870bca72066acc95eb39e92e723dcc397b30a364af59cf725ce106f0bd6033e789020d093)
    (splitAt 143 (k 7 14 0x199c26512408a24ca0a12c0d4ca6e11b0e949a8c12eee482070e1d112cbbe284e5a0e2fd7001315539aa162b472a5542d417355c25135a0d1b4dd52093516b909cc188fd472e5a0868360f4b)
    (splitAt 153 (k 6 11 0x6c992932f1b314d4f81a9d21e9429bb437e17130c668dec354765b978b9ed9fa6d45e7250f6004f9354627c3069b4268d116736090b8683554a30538126b)
    (splitAt 53 (splitAt 128 (k 4 6 0x2bfb3c1c916693a42d26b5098230ccf04633)
    (k 6 9 0x9504a2592f163936e3b46b4662844b4464b46bc1d9a4a7a75a3319b9743581f1369169b486831c890e4a84604e4a225a8e6b))
    (k 6 10 0x1b61119a433c4ca61e6d8adadcbf5cada63a0c9408a26bb4b073d4689f0bc1c3f9c3f07e910045135dedc2251062fb))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p192 : Impossible (0x20000008100008020000000000000000000, 0x2022222e02a2200000000000000000000) :=
  (splitAt 115 (k 7 13 0x6d05b0438532c556f7a6692a4279b8cc18a9373e210d2de2cd14ef630afd70b97286cd187a68344a24cbfc856dcd144876293a273ccb30b9a281e34e4bc4bd118341dc89a675b469a59ed23a77150a2e63492feb)
    (k 6 9 0xf34693dca6b10d205d84e79992fd367a202fad26fd28c498321662954b113994dd20292fe86b41a8db1f4a5d3325aa5b2b79728b166a354691322c53bd8c6b24977851a68b4dc8bd2c2b))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p193 : Impossible (0x20000008100000020000000000000000000, 0x2022222e02aa200000000000000000000) :=
  (splitAt 95 (splitAt 115 (k 7 13 0x68d5ac3d4b0e15f370e1c86054813decd59be5fad07e462bd1b814b5a962c59a073268faceb44294273569d5131a2d53355af9160100c69081513d2d5345d15b814b58d0f9da44b0b01ab9e6401a07c2e8805933)
    (k 7 11 0x530a4ce3e12a7fd580af46ab8099c79a932c40d521584d33de90709b602b4e62b6740a90afeb5278814a6a8e4605264f8b87e90773678a7fd057a5a4d3107d9d26a9400a3ac968520a2fd5031e0b4b25a058b3))
    (splitAt 99 (splitAt 115 (splitAt 92 (k 4 9 0xd903e1c13a4076e79fa1882cdd683f214b)
    (k 6 10 0xfc85493d7e406695183eb59a14b7aaa1e54a166a1f831a64529729a01e57eadc9289aac850a31becf470a2c92c6700db6b100e5dd3249682e634fafab))
    (splitAt 73 (k 5 10 0xc6c130c03449160d756cb633480d53d4ca0381e0d22033a82b)
    (splitAt 79 (k 3 5 0x3cdc3b91a42ac62c)
    (k 6 10 0x15217b70d6c05eb9422282f60066903c044ad0562cc32692201e974ce522c85cafce0d260e5ed5c690b06716b9d2ec8d62c819a703ad0532c0190b9857a3))))
    (splitAt 96 (k 4 5 0x18a472224ea648863916e0cf8b)
    (splitAt 92 (k 6 10 0x1ebead5f46c992f12acc5a9cd0128610d669c42b42590b38552d9a5cd148b14e1e9b54b01d24968700b06cba2623)
    (splitAt 88 (k 5 7 0x1a587505ef54346fc4bbf1669fc88d1990cd2208b)
    (splitAt 90 (k 6 11 0x255289b4c59028b31a0ae86aad0bc05962b67e00bc0126c14666046ab400e6920640126f520119e28831c0f17f201382cd4925f902f843590d9145c156bc5a032e08f8b)
    (k 5 7 0x4d6dd4b716b118280c9401160ab49c010a2722cd40428d09c8bcac2b)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p194 : Impossible (0x20008100000022000000000000000000, 0x20202222260222200000000000000000000) :=
  (splitAt 91 (splitAt 72 (k 5 7 0xb586453925c4e49639226065b14fc9f8d6263b60b)
    (splitAt 87 (k 4 7 0x11a1f993fc985f8d1afd52acb55b14f23d3)
    (k 7 11 0xdb5968d393732a99c1225e82838cb95f93fca724bddacdf08f4a3739dcdf278d4e496acc66f1ef50cc49baade5c85c2d56ad170d64bf8d2e625c09db45f17c913c5ba5596895a86f0aa0499ac9344873360d643)))
    (k 6 11 0x3328186e51a81ecc1a4a50031260b40a76900ab6f2423e19edebc442e568dcff4e5fd9ca02c49f062d268b2e8c68160b4cddb05e8e1676cf345b3a608e2b))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p195 : Impossible (0x20008100000020020000000000000000, 0x20202222260222202000000000000000000) :=
  (splitAt 103 (splitAt 87 (k 5 8 0x2aaacd3dceb3dcb9c401133d516663758a4d96b17220265ac471c13)
    (k 6 10 0x640b927465e12bce6846566b549b93ac88402e8e9508b42c02016658ff72847c85610da03fb294cdd48fe4360bc53d0759ed122b243131fecf1722c523133e6e3))
    (k 6 10 0x62a72488e24c4c9764c8467598d1017f0ca6a9096abe1ef6eb1cb96659dcab732702e70c005686b72e0983247c2622d2e68b6a98b3bdac98268b459816e3))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p196 : Impossible (0x20008100000020000200000000000000, 0x20202222260222202020000000000000000) :=
  (splitAt 103 (k 6 13 0x49dcab17934a477a24298991016561910199af047e649b1c2dd9304c0b32cf2a34c629621f334e5fb479a6ec482645a0c92c5c09569163b447c3)
    (k 6 9 0x213c156a5092ef31a7581496499e65e4921a00cf0c6b650065335394c74a9facee6cd38ac922dc0b8623))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p197 : Impossible (0x20008100000020000000000000000000, 0x20202222260222202020200000000000000) :=
  (splitAt 153 (splitAt 49 (splitAt 103 (k 5 7 0x1127789113959ed31a764816659ed62fd5590197ed116833c91e790a5662490e3)
    (k 6 10 0x44489415d92241c22dc2f846fe2fd649259d68b00285ba922b4488f69091b99211754e1b55acd4d36199209009bad522852cb9f24010d22dcb7481702cf6f1e64f423d06e3))
    (splitAt 33 (splitAt 103 (k 6 10 0x129e9b9423cd65be8c0899966d9fae9dc793f53269ca8337cbecc533ad13aa008bb3068259a48bb30699594dcbdc20dad12ccebd5860178615b13)
    (k 6 10 0x212a4cc9a8566362b75bc7851d7a3444809d619e18d78b9474c330cd6d16eb4acf841659f260b9f5440c4cf69139f81d6a9190b99d6e3))
    (k 6 11 0x2129de160a293235c7851d7a3e4fa9d7c24bfce10d5936d12720269172b64805cc8a4759a77265f0dc6ab48f700ba30226f6cc571e4e568975f94e0c8eb84f092d8b)))
    (splitAt 49 (splitAt 161 (k 6 9 0x49a342146e1dce74cd28ae3112cc76c050e710059ad8481088acf38921a0bac59f2648e774af0c6fd3567ab49f84b85e6c4d166b49a67e1e8a4c5ad176ba1c64586c33d008d8b)
    (splitAt 103 (k 6 9 0xf9da39a6ccef29a150a9088e5e5649a024c32fdd48cc49ba332c93a3a94698cd4d9b445a0fd7e8adc96ed2f3c4494ba0e3)
    (k 6 9 0x93732b4358ed11a4ddad53672cdd2273bc15521977555bdcba4bf1832da1ac0cb3e64106e352fb6ed4b2b6a9677dd0b3)))
    (k 6 12 0x1aab91bdce7474fe6b9e59f901126ef249d66b44920872481d2f3a4a81a19346408dc62cc52845a121a34b532502702cd486afcd5a3f01025913c545ae33adac3220eb586cd8b)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p198 : Impossible (0x8100000022000000000000000000, 0x20222222260222200000000000000000000) :=
  (splitAt 95 (k 7 12 0x168a7cbf33d5ba4a6ab0f56cb11ace94460452b0295121a596c094c7a5d66462f1e2ae30ab2d76e11861c288c0ad9826082264001565aa58620eb15149b2c887c0c02643ae0b)
    (splitAt 115 (k 5 11 0x1234c44611f81664a18c471cd7d5a34e7a9bc3ba68a321c6a5ea8ab852ceb)
    (splitAt 55 (k 2 2 0x5bc7)
    (splitAt 65 (k 5 10 0xd3e378b80e41424548170ce689150d3126bdab0024640d774dc74ae782fd6eb)
    (splitAt 45 (k 6 11 0x2af1e3500172cf6c8ea0ac491350f0053c591ecbf3670af8629c0943535e16dced65d3b5d6f7394b8271ead34b04a9a76aa5eac16758cd84a8c10aeeb)
    (k 5 9 0x9a77f0e4ab2458bae00906c3852ee8eb05aaddcfaa75f00fde93))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p199 : Impossible (0x200000000008100000020000000000000000000, 0x20222222260222202000000000000000000) :=
  (splitAt 95 (k 5 7 0x38a0c181f678056a92ce96748ad48005a7345c607a309adb41984d09a2432c876e3)
    (splitAt 119 (k 5 6 0x6afae57afd82dba51349c26ea13ec4638f6bf555ba71833)
    (splitAt 107 (k 4 7 0x5381811d080a97b00af576b)
    (splitAt 149 (k 5 9 0x1095e212d5882bb214d10d65354faf0ce68d38c199652f4a5957ee1299ba38f6b)
    (k 7 10 0xacd96acb00b4a3039ac26f12e36d27e68c835fa8cd62cea06690271c3dda494671902e0cd12640a5483362fd217e910805c34dac5d148711e92c528c8e0c4d26b3144960cf48e324eb1cfb5dd3)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p200 : Impossible (0x8100000020020000000000000000, 0x200020222222260222202000000000000000000) :=
  (splitAt 161 (k 7 14 0xf59223892d2acb1c51278669fa310168d19314af314d50b9c305b80786d4ad44d6e3f572dca890e3e04b6991588c951327f29adaac816b951a530a27abc71025e267c0d5229b1c31ad8b)
    (splitAt 177 (k 7 12 0x25585901253808f5e02962eb3b4ac8125213c0e31488ee992d9d52200b86e97193321ae99af802e269b6c8fc84715966d345c4acf367138e0b2c908ae3c0496215e3c7b8eeb)
    (splitAt 169 (k 6 11 0xc5254a70a21fbb309746a2e98e583f766684a133acd174bdd2e761a5204288e2bc58bce68956689b8e0bf55107b05c8d6b94aeeb)
    (k 6 11 0x116c908a2ee494148d297c573eae862f0fa2c52a1ce6cee9faa55af11b1c7eae06bbaee6ea9f325d2e2b551da62eb82d52c79a5c795c56b83e78903e2bb9d19933))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p201 : Impossible (0x8100000020000000000000000000, 0x200020222222260222202020000000000000000) :=
  (splitAt 57 (splitAt 161 (k 7 10 0x590bc530904adc7085316a92c8d709e125da9240b2c81f87b71e5304290490a58bafdf26d2645271b102d02e1cf345929e10db39d316394a4a2871ed70d11cf0b9cb980d53a1a759e3b1623)
    (splitAt 177 (k 6 12 0x66dba2639d8896c157ef327527acd0094b4409405aa371aa5c29ec5ed629624502baf1b25005c39e70a292670a9623)
    (k 6 10 0x1ca7072e36215a1364b35a8128e3860b0f794e153e09154f75cf34cdd7549d133ba82afdc26e8d6a04a38e12e14f62f6b8544d9602662b4e9c29623)))
    (splitAt 49 (splitAt 161 (k 6 10 0x3491c4889e3c123c0c28eb5caf32bdaa97bb52f00c4ec63934ed634548573c62c142f21d9c123170eb20350e14c34a59166680b8ad14b83474a0f5e19d31623)
    (k 6 10 0x344705c88b1bad02086225e1dd3b5453262f176841d7ea42cb86a5e2c8126573ae105c2c121df30a95c100d61f164358700af1e1031115a29424dbe2aeb))
    (k 7 12 0x22341b78b0db0341a714fe400912ba982eb9e669caee923daa76b9e49633668d243851a4ad075c814af744c54d76aa59f371ca6bf6a9f213a3f2dae78c5ca629c6ac9008a34e8ceb84b1623)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p202 : Impossible (0x20008100800002000000000000000000, 0x222260222220000000000000000000) :=
  (splitAt 87 (k 7 10 0x63204bcf8f28930ea699d10585779d16cf27aa03e7042ccc6c1257e34527cd9904aa948cd62a87082d32a35395167030595aa04ab2a1ab05c1b31cb5559b5431f530483320623)
    (splitAt 82 (splitAt 119 (k 5 7 0x1ac1796fbdc57c989fcd05467a3a4e085b7cc8b)
    (splitAt 49 (k 5 9 0x1037d4397cc1545670a1dc08876348b91a4463)
    (k 7 13 0x6556e446086c2ab20ef443906176d8d666f34676348bb660a0be58a6582ced69b03984bc8182b96198382f53152230e5db31ddd8d727a33d8d9da942434dd5d19c8c86648b9c89fb6df3f2d899ad52081488527975fd7ae110e5b93)))
    (splitAt 90 (k 6 9 0x206c0d05eef5412f478df70e60320ef609ab011703a4866f9d0f952a028d839164be0c723)
    (splitAt 78 (k 5 9 0x18dde1c91e016e2926ca81584dbe6ea23acb032e89fa3c25094dd683)
    (splitAt 88 (k 6 11 0x75a55a40f46ae8be74a15e041a57d6d5afc9e8ca54eeb56e43439497a749bbe04a58157438b36117499aaca37366aa69bb9435823321ba3c250e2dd669e99f3)
    (k 6 12 0x16ab792091168924609e20ee6bc7d95d67de068708b89bc7bd5de24f1e3dcb12f58e4aff1e67c625eba4d825cf7a0e136c7685f01cf0e3d18db2be78ea69f1c9c5b57cac20b91993))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p203 : Impossible (0x20008180000002000000000000000000, 0x222260a22220000000000000000000) :=
  (splitAt 91 (k 6 11 0x89bef8329669150d1561a48eacee6434845381f2648ac22c27737c83b9c87b589e8d06997061ed1dbe4e72350cd89c8c55bb9f3dc9b22b9d0776b276a9393dc9d73e7c3)
    (splitAt 87 (k 6 12 0x4add0015860133972cb9de5cfc2649666db746564372998c20754cd4db643445c33420deaecc0a6e59d341b7961ccd22866872d57086a0b91079030660aacea40ea8601453)
    (splitAt 94 (k 5 10 0x4493734f3d4d8983246cb2762e54ca208cc66c5347468b64fea0ab9603)
    (splitAt 96 (k 6 9 0x34d00c95237c22ac8f2b19bec06153d3d4dd6b51cd9a6f59a549e94a66951b5331cb019e712c5d98eb4a980fab)
    (splitAt 90 (splitAt 127 (k 3 5 0x51b25e7263c5b666c)
    (k 7 11 0x1ed307b73263d1a8d02220c8148e578b131db00b46d5ce78fb4813649b17be0d29f69b79ce1d79bf1465b5f8c3b4c90f698e46910d98970355022ab96c09225037aa1e2df3ccba5c2a75701d6bd603))
    (k 6 11 0x6e5a8f689fc7d918d18ed13e470b44f1af171274c18579b24f8bd5e2b29d3062b3300ce599a3ab55d3e1118630af2b))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p204 : Impossible (0x20008100080002000000000000000000, 0x2222e0a22220000000000000000000) :=
  (splitAt 107 (k 6 9 0x7e595076b95b70b6b2973eacf257872492315ea6e1af1e356464c49b0ddc833155aeb465b41b85c92cb87c9dca57b992173b5e124b59f3)
    (splitAt 87 (splitAt 65 (k 5 8 0x19747f1d3d9d966653dda534d9acc777392daf4c89656a6ce0b2daa48568b58089b93)
    (splitAt 47 (k 5 10 0x453a2ac821be5ce8806815c27440471a60cb99974d9cc45d663b60b28e9962272784e56b33)
    (k 7 12 0xedc2e5cea793427226f5329d0d4065df38e477294139683608865cd145f065be5c2d146bc276b85e86d53cae86a2d1aec999fb3cda65d1ae66cb779643479666e4866ce4b248eec3289227e689cbdc99994f147f4e4682fbce6c0f98e4d9059d3)))
    (splitAt 72 (k 7 13 0x1bb48b47e64fea1dece5c9993c523f3995fb3a1a242e0a740eeca6a91afd0e4f160b066db4f99dcb8244e31389b2b7471e950294d92cf1215df312f41ccc990dce1767aeac32c406077e4b97e1b9c53)
    (splitAt 67 (k 6 10 0x13b6769d276833a6619f281a0cca619a60308763bbecfb0777930495417d98ae8f5033727e37af9231359bd5b9eaf6651d6e20ea221a3a7d373b98632fc91899f3)
    (splitAt 62 (k 6 12 0x34e7053e4ed680d653a4817966992669f541e5492b3a49edf26e624f26a732854244a014509274e4845eed28d9dc892b2f3db94e3de84346b419f3)
    (splitAt 112 (k 6 9 0x28d0667721aaa434e694445cf4a70d20dc8bec973452bee78a056f190ee65d96b3321fa7d23cc88b9d5c53)
    (k 6 9 0x86bd71331ca543bdf0863b4ab2b348112bd32ccd21cdd6ad08e25a2e4814af9c0d32f4344bc0d566dcd54394952e102fab81a838a743)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p205 : Impossible (0x20008100000002000000000000000000, 0x2222e0aa2220000000000000000000) :=
  (splitAt 87 (splitAt 98 (splitAt 115 (k 7 10 0x2a6c4d2e4970b9399b25b9f27a399ce7a9819954f26f90f9a66d95345f63b673858d733b1acc0a7ecd96f8d9e73728dee607f36b93c51e8f1a6c1a3da65b7a553067ea804954a368b0acce06cb59954d4453)
    (k 6 13 0x7b596c8d16a97bbe484809d28959490182ccb69d750ab24eefa28614d0a7a02b444f61a02f24e0ba518b107e929a146a6ab77824fdf73a3f9a2a3403cc170859c0ef3eb4e98306b))
    (splitAt 84 (k 5 8 0x10d0eea180d3144153a1b0853051a79592893)
    (splitAt 112 (k 6 8 0xdc8324a46395cada0cc12f9654072b559895331c215c065615ced82c10b95e2d9233314d10b706643)
    (splitAt 119 (k 5 13 0x494551e2b5729a496a512894e04b202ee87985708f705a1441a9a57eb778b3)
    (k 7 11 0x24932fc90920cfc63903870c65056bb4920cc864951b92483316680738406150c5e46995856c344e529e56e5e345a69401e68324fb5cacc6857f4e8c4b2db37ad16808942cbafc6434686be321b23382c01e2e5615f53)))))
    (k 6 10 0x8285797fa589d42a3321665f7dca5795f509365921ed31c879b2422f7245d3649bcd91e53dcbde25c53243a1168ce269d0b87b679d4cf9f8cd6f92b79aea3083))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p206 : Impossible (0x2000008100800002000000000000000000, 0x20222260222220000000000000000000) :=
  (splitAt 87 (splitAt 126 (k 5 9 0x272a94e2970b478bc0a782368319980a98af9c86174b238900518d56cb)
    (splitAt 119 (k 6 11 0x2bc7aad966086c8e3d686cb2b182c9c1805ded820ffdd6ddee16eb2c8c4b30a63b5696912b2cc6967b559238fb231a3)
    (k 7 12 0x15626e148dc80b76ba2d5381029a11aa193f1e15e30b02f92ac90aae5d67c642f2634a60b8583e4952d1804c48e6a1698bb5990321a57394c9535033e5c2918abf02bc0f9d2a212ecb)))
    (splitAt 82 (splitAt 78 (k 6 10 0xccd3086c832de5be528d575d4e26b12869cdc27e5d2a53cfea7dcf171739cf2980dc54c331344a5309c2dd3575315d9675c928c96bf40aee0b)
    (splitAt 66 (k 5 7 0x9a602dc5a618a9f9769f034ea6390be137cf05d653949d5d273)
    (splitAt 72 (k 6 10 0x35e3d1275e14ed12ba4039ab564d4c73459b3e524fad1546875f1226cb2af138424f1365297ac2c0b)
    (k 5 7 0x2aaf2cf852af3b8e709290e12570b7cf2c49aae0652e61cc36ab8329daa50d379643))))
    (splitAt 78 (k 5 6 0x552a455a6bf099295725ab2123b5be711aa0eeb)
    (splitAt 90 (k 4 5 0x1574f0b034c9d8818279792d5c032723)
    (k 6 11 0x2b740b64be3c7dde7cc4988e5839639f184d4ab261c5c8cc9aab02a556054e5ab1e8688b6978f1a48d59a3ccc9e076321ba745aac81c255bdd683)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p207 : Impossible (0x2000008108000002000000000000000000, 0x20222260a22220000000000000000000) :=
  (splitAt 83 (k 5 9 0xcd782ba049a40775a4ed46bb907a56a1a467eb75dad900f2982689aa7235dd0f3)
    (splitAt 107 (k 3 4 0x843887ea)
    (splitAt 71 (k 5 8 0xeb5d6a9614820384d2553c29048309bd5c0d17a94a08ab)
    (splitAt 119 (k 4 6 0x62f5fd37085b746837139464f7551e603)
    (k 6 9 0xddb3c1089775a43c0dd3c091d592df701b1304b50f7853823253a6a5ee40751a507d940c4d14e9853)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p208 : Impossible (0x2000008100080002000000000000000000, 0x20222268a22220000000000000000000) :=
  (splitAt 107 (k 5 8 0x36896be10d7ae1fc435a4d06a9f0f878b1a0672a97e2569058d0f3)
    (splitAt 119 (k 5 6 0x5cf4afe13993e26f6d966ce183387144b15b3f8968d58f3)
    (splitAt 143 (k 5 7 0x89a394aca4e4a879e8cb688251e3131c8907821ab91f0)
    (splitAt 137 (k 6 9 0x3902551a0d78b67158a7c03f68b477bac8a762168dec4d46d1623cda2ac4f16458cb314c79a2c41dda7c228d91cede1833)
    (k 5 9 0x1c9921f0f22580f8434f9a3254663596d112b828be4ad0f12825c8cb683136fe64734cab)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p209 : Impossible (0x2000008100000002000000000000000000, 0x20222268aa2220000000000000000000) :=
  (splitAt 87 (splitAt 115 (k 6 14 0x10a130b01cdc1848361c1856ce698e719d8e16e4f7486c824976cd23e2ac12c75b7d61f2c7ab4a9aac5306053864fa6691f33685019c27de1d672ba5c53b9bac3e58dab)
    (splitAt 65 (k 6 9 0x5af1ee58c12578ef295c68552bf3a1314826c60360e14da876c1643bcf1e1342914f1a55968366883719d9c52d5c14ac1f48d3ec90e2130a62a0756711cd6063bac2b)
    (splitAt 55 (k 5 7 0xf50afeaa58a4e81785701a04d5c53b5cbf085c0beeb)
    (splitAt 90 (k 6 10 0x2daa7850735fdd20f2d9be72be9079ace568f299b92c60cd779b0cd260369994d06ed1983cca9aa4e854caf8b602804d43ce0b)
    (splitAt 100 (k 6 11 0x4dba49aab78b49b65d8c26ef7d22a749e254eb3c3d82a5754852cbbc81695a4c16d2529658185b2c65482afdbe4296b7582d53a0021c871f9c162945b0404c2c774d58f3)
    (k 5 8 0x552afe7e4f178c91525482ca7e715f195ef224e49c584d4aecb))))))
    (splitAt 83 (splitAt 96 (k 6 10 0x1a79649cac8ce783278b4c0390e068d39cd9f9de18ac03e26eb44f1f2306639907344f018a806acf202415609013c5469e50d623)
    (splitAt 90 (k 6 9 0x5b441e44fc480d3749be5246b3da25e8ff2943491d246f5a255a438b5e9235946db69a63daf4662334e70365a66775650d80f54c34d94d06880ee8ce7301383dc199486603)
    (k 6 10 0x66bd032f82a247b64e3588d94f922064b2701834358657d52a07250e304a673918578b0180d752b1060901bb73965eb64c33e7e3)))
    (k 4 7 0xa17e5e69cae3c0678fb261070893)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p210 : Impossible (0x2008100000002200000000000000000, 0x2020222260222220000000000000000000) :=
  (splitAt 107 (k 5 8 0x395c8487b4e9e7121163343207cd78dca4bdcd83afd5eb28e3)
    (splitAt 119 (k 4 5 0xcd83bc76e508844e3)
    (splitAt 143 (k 4 6 0xe47b8822ecb164a5b4458d36e83a6e3)
    (k 7 11 0x768cd6084e80d3087b88acb9e07908c1a227192bc6b087b8245cd325223a652243a2b8d89c5393eaf5c932644f165c4c9ff319af564b4c66cd6043cc173dc0904609de24f045d8dab))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p211 : Impossible (0x2008100000002000000000000000000, 0x2020222260222220200000000000000000) :=
  (splitAt 141 (splitAt 95 (k 7 12 0x134872b9ef50563cca0ed486a0dc6c348e60164625c4d0ca3343e664e8cb195709d27cd73ea4ed465d1a8a4f5caa33c8ea5705948c94c6e58674a0b018cd9593ab006c921c0e5301c317b64142e376a5d0896c3adab)
    (splitAt 83 (k 6 9 0x6689779b0c21912241bc2479910d6198a61347b88224664348807e922f4f973a82ee6493a823a799528209a0cc77723)
    (k 6 10 0x920dfd314ce844d7da866865521aa0b09ac40c9d352c17a8121832970920320382d14001ab3af95c3178a02a59518b)))
    (splitAt 61 (k 7 11 0x8a0c5118e5d88db405d2324b82b1bad060640e8cb1aa595c9077596d43c1675aa5af5262c06d1c06c0cb6e91568a02eb0c991010b0d5e6d8a0cdbad4691586af49866dbb115305d29d6d4e2b)
    (splitAt 53 (splitAt 165 (k 6 11 0x39327d1022874456761bc4342bd1bd0c2271f8d62114958c320991d5865c68033633adab0cc9feb6101d6e2eb05912a04d5d2e86a92ad174f8182b8bae2b)
    (splitAt 157 (k 6 9 0x13728f9b21a22dcef962d1518d79d7e3426a333490d3ac8bb1acd3120d6b97a1eadd7003264b0a95263c2ae2b)
    (k 6 13 0x34b97b3b88a658a717582d92e087bb0d4a6e388581955d45fa5eed8bcaf95d2bac6949e317cab8d9317c0ee94b24eaa2e0eb22e78036d8a40364879a33c5ebd01df94dab)))
    (splitAt 45 (splitAt 157 (k 5 8 0x113be0fe4b9ceaeb8495355ba010aa4c0b336cc004d5eadb752e2b)
    (k 6 9 0x93d93ae28d79e5cbc20acf5e19419d67b59881c77582d3bd88a9e2c92260b609b2d22ee5cf74775a5a905381c8842506646ae2b))
    (k 6 11 0x2a4e88ba6df23120952c58307dd52d8d52d59d63cf92a35188302b39175354150152871682ae5eae0c09c99ad42293a9b5340919d4dd26d5f2d7e6adb352e2b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p212 : Impossible (0x8100000002200000000000000000, 0x2022222260222220000000000000000000) :=
  (splitAt 95 (k 5 9 0x1136923cd1a1ef3a00b868be2c7758b21b974e3c5e023)
    (k 6 12 0x276a30068f3a0ccc0e46a908813580f30ac4027ce2460478d033078ab0b1dd057996bc2823e19a728443c116762ff324c53cfb322de89589a6dd16329a9417bd5d6e3))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p213 : Impossible (0x200000008100000002000000000000000000, 0x2022222260222220200000000000000000) :=
  (splitAt 95 (k 6 12 0x2a68901052a3bda844aef275eaf48402c79ce60f0e71e15e12b8293bda8bd4de9cb869653548d78a892ab97c311da891512b56e3)
    (splitAt 87 (k 6 10 0x3d443e52f1511a13f54aeab87b2529a811b96aa27620a91d592fa90060532522e14239535da4452e07e971f0d0223dc0308829703ce0b)
    (k 7 13 0x4e7882840d752ed01c28520c95920788121d3138a2227024a0a6a579522a6c59a73304039c8d09e47990a8a6534439f048cec62aa5c88277cb130c91079059a66bb558c6fb1449b0788026ae16bc6b066e3)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p214 : Impossible (0x8100000002000000000000000000, 0x202022222260222220200000000000000000) :=
  (splitAt 61 (splitAt 91 (k 5 10 0x4b39626596a82e73343bdf63548fc9070bad36d8cb259d2113b059bae7305833)
    (splitAt 99 (k 4 7 0x5da74821de9d3d887bac1684d01a32c60c)
    (splitAt 103 (k 5 8 0x2bd7f88cf509c0b86590a65952f06830471d1963)
    (k 6 13 0x27315e16dd148841392853523a609617594dba1054c9453a4c95ab0a5d033848b910320bc540979e9242e802302b4a453695088d4e07c91acb201181a304763))))
    (splitAt 53 (splitAt 157 (k 6 11 0x61a15ca93342f22bac53743dc8a0b05beab4c7be90881254cb68d7634da15ec2254d8bf509a4305a8305a47e92c675e2482503885c16bd6e4290a71f8f82e2b)
    (splitAt 165 (k 6 12 0xf9b5cc853521e60a544ad2d4834aae7857bc8d39ed588d151659a901223e5120d763ccf1c53cba5b5ea4b4fb3c1afe2ca834c582672439c8d5d20ec1d659ba5222851d696222b)
    (k 6 12 0xd6a0fe0f7d24a1accb5e23f54a1ee5b46b15210711d8c1341f7ae22da35a516446c5a2e9e3420eb2cdd69526685b5cba21508e2b)))
    (splitAt 157 (splitAt 45 (k 6 10 0x33a3d914739d1ed127644875dd78bbc2214d466cb778706b05a75d8f93779dec454e9282c2280201cf2d08e58982c16b8e2b)
    (k 6 8 0xa6c1ec474191e41fc351bd4243beeb29a471a1d311532cdedf2d14c8f5a1395281c72c578e4268ea0b44488c227138e2b))
    (k 6 10 0x72557c6806f05a5406583ac66bd70a0d0a4e8280ccd363c51a2a6c5aa54ad44975b8d2682d71ea88e2b))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p215 : Impossible (0x2008100080000200000000000000000, 0x222260222222000000000000000000) :=
  (splitAt 83 (splitAt 65 (k 5 10 0x44804da291ada88f60891af502b24e7205e16390381f2472f9668cf34c8c3a76a02eb)
    (splitAt 115 (k 4 6 0x3a692d03c8467f9120e709e8cb00dab)
    (k 7 11 0xb10d32b019afc16d2e091892ad6cbc590a3926294067f6558ccd191f68639564d00c69ba6431734c897aecc2e78c2b1ced4ae38465e8c5a03a034d7295bae119e0246862d12c286119f4358803ccc8fe691ef6793463cdeb)))
    (splitAt 107 (k 5 7 0x3f335b92e397956a392e725f518d06ef48559962959603)
    (splitAt 65 (k 6 8 0x4204635880a8b31a4c3a012330704d010d679720ce0cebc2f972ae44a0302f9668cfacf900d3377b1ca8b662cdab)
    (splitAt 59 (k 6 10 0x22b969d99d5221662274680068aa78b117b9a2badc18d65b7698f162968d0bc546416896ef94030e2b1346bf5794cbe780e6b448041ba6c80e2cdab)
    (splitAt 119 (k 5 8 0xe9ba118635ab9cef79626d52c59ecf32807766346bb033df3342c726afb3a3461d3)
    (splitAt 53 (k 6 10 0x1122433dbbe57264bac810b3ab3ccdf80940b22dd364e9a2cc6b568962c0359e7a88b4685f65af45caeaa2ccf8019c26e9b2ebe92dcd9995a359b948cd4b)
    (k 5 8 0x4665be072166281fa98b1ca968960f92e6f941e2b962ad7e816647b)))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p216 : Impossible (0x2008108000000200000000000000000, 0x2222602a2222000000000000000000) :=
  (splitAt 88 (splitAt 83 (k 5 8 0x199a0a1d404022c86af72ed6ac30739993a4e5300aeb2ac806541eb)
    (k 7 14 0x1135cadf790b092441917df30889926465ca59dbec58b3480f2dd2aa0316714e522c23da174926e2541d4cb750e0d64966177226ace98234c79d0d3e58b0c6b56c4c1486bd00dd40193c9a7422e0b05a0c1963c4491334e153))
    (k 6 12 0xc59af262c204d16f821a135b1333620ad19b6403153127d0dc2b22201893b1d281c48d94aea8b34c6b369406e59a6400c1ee40f35821563cad52c58372c70273540cb))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p217 : Impossible (0x2008100000000200000000000000000, 0x2222682a2222000000000000000000) :=
  (splitAt 103 (splitAt 83 (k 7 10 0x14a25271532f247aa1c203348cd91cad33d2e580c49c6d61848c1bcd6b0a1ca8b77201f8c32647a1bf1a1b280d06ca697bd58f43a6caaca124fd41a0f5a0e5417a52f6f05e879e8ccb)
    (k 5 9 0x62f65820df274db2c4cd28c43990075153063a74fcb47a30c8a98324b))
    (splitAt 79 (k 6 10 0x66f9480048002c5935e374c8004a645a62a0308598ae0e19ac498ae2db2e6b164093ac9974e6e58cd03e562c84e170720372e19bc3205822cfc78942b232eeb)
    (splitAt 96 (k 5 7 0x4ba77a0e440372eee7308c99100e76d65199a6016b8407167e3)
    (splitAt 98 (k 6 12 0x117422e274714d15eb43ae8ce63cdd6014d5164202a89e26868803cd39d0df2dad065c18f461d7a18e96860512365a532735ce54333459603)
    (splitAt 94 (splitAt 108 (k 4 9 0x3490d23c1964347a32eebd3e403)
    (splitAt 126 (k 5 8 0x7b41264de9d6b511fb43c52df319a6db252b25ad4a43cc0b1ced0b3)
    (k 6 11 0x65fee042c2da55b758c81f08016655e7394bae73a6e8f06829acdcd1f9af249a2414a2adac946849bce2b305a745ca90b1ab6650d02cc69b4086f7da658a655a85980ecb)))
    (k 6 9 0x311bf43d52e70068ba07f62c01c80d8988cad469a60e05ea371559d0e2f139554c71e2427245670aadd8e34a0f5a0e9217d646998da4d356580ccb))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p218 : Impossible (0x2008100800000002000000000000000, 0x222260222222200000000000000000) :=
  (splitAt 83 (splitAt 57 (k 4 6 0x212cdc1304c0b9824dc8b25ba3)
    (k 7 11 0x21207cc9de077c810ab011e65b530cacda1864cb0cc0fb9acd0c90818e48f212926ec4825660331b445232dab3db095672a64728109a1f9714e738ca1a24214a015993346482bb2526f87f159797a3))
    (splitAt 75 (k 6 11 0xa49502d6aafdbdf4a84e974f0482f17ab809b5a986899cb0fa996a1c872a34ecc120f16b33a854f2c07830482506096a21f500dc6f53749ab067649980c0b)
    (splitAt 65 (k 4 5 0x9ce8ebc86dd62952a98ab9603)
    (splitAt 71 (k 6 11 0x63453e7b948d07e500101c872993993949d25214f4276219329dcdd5c86804d4c6690fe26b917329e8fab)
    (k 6 12 0xf5f9a55a182416fe5d980a7a22ccb9f66439603ecb7321a4115600dd403abd677f57d95637341a2c1cfc78fb29ce162cd0193)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p219 : Impossible (0x2008100000800002000000000000000, 0x222260a22222200000000000000000) :=
  (splitAt 67 (splitAt 96 (k 5 8 0x2a8d721b85989595aa2518d8b3db9dcc373f4fa76ab9cb06b8b19a03)
    (splitAt 92 (k 5 8 0xac882505a0cc577e97a21d99c121481ea499ed23e90ed59a23dc4233)
    (k 7 13 0x3bd2a0ad23de9787080901a81166e4118271bb56d6636e9a8669330660b549cb8a5184cfb3258f321be4434b9774968130a00233dac33935d44019f6482cd567240593f12670443b460f372f1254d2fb47b5588c1e683)))
    (splitAt 92 (k 7 11 0x328e5e94bc6eb052a10d9cf5661eb2edb2b73d3e70aa1bd46e6f4630520db5e874f5ab30504ab328ef1431ebea22ce9925e90032f45678e36b1cce402b2ced52197414f5c93c438479ed7a56683)
    (splitAt 82 (k 6 11 0x64b50b0c6b578c48e52b59f1b918d7a21a8e52ac7a239d09015cb2ed8cd05f1b2b9641ba1a65c884bb33acc2dd09350b780436556683)
    (splitAt 57 (k 6 10 0xacc9733ab067b24661164a6725566e5e24cb8d2482372458933a2ee826498259990c12cdca85c239d6300cbab3c6011683)
    (splitAt 107 (k 6 10 0x10d202484892bfa4319dc249314ee10f1265c4991ec924759a24ef7b250463052490c8760af475a30cc7990d248932490c769d60cf72dc12f891dae452d0681735e365be7214bc5a0c8b)
    (k 7 10 0x21a75ea6472f132f844344893fcf1e74e483c4ab1fa9c886cb5c44e987090103c72e29d0d1466b32494af4acfc8e9cb25daf5a2156fb8caacfa6917e3dc92c5305ee64b4e9c83cc89288703))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p220 : Impossible (0x2008100000000002000000000000000, 0x222260a22a22200000000000000000) :=
  (splitAt 99 (splitAt 79 (k 5 8 0x18df21a23f9d136a1e442a78a340cde6f90b2eb)
    (k 6 9 0x1d406e5f8a2b2e4c5a3eac15d7af7ae481483058a8f8bd40047b90194c87b934e863e6bab000b486099406ca33ba2ae0b589a0c8b))
    (splitAt 103 (k 6 12 0x139b9aa59d7e54532ca98cd0668ac4f95014d62196ea942acca0c4e2db867a8d026bfc75cd14054d392d2262d59968c027899ef4e4b)
    (k 6 12 0x522cd9a74f279b8331299ae161852a6dc09816c9002cc87299bd1503c25a84c0b050381059f8e52c902c584730834580b0cb)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p221 : Impossible (0x2008100800000000000000000000000, 0x222260222222202000000000000000) :=
  (splitAt 133 (k 6 10 0x4473ca5ce46ac9515baca9e590d90096aba56f2006dcf923405b2a5cd72e5d5007d5824a65b50254e5c468c15e78bacc7b34182fdcbbd8af746d563)
    (splitAt 53 (k 5 8 0x66409bbbab77c42bf06798d66b8d1d58af71189b74763)
    (splitAt 45 (k 4 4 0x4540ee5dcd03b700b)
    (k 6 10 0x1cc8131029727e21408a80ae2c233ccd8d18a5ab1dd8377a0d5e61654ecd1780d574058a64e07ea72c172e081305b94311e0c7aae991dcf788c49b45dabb19b3))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p222 : Impossible (0x2008100000800000000000000000000, 0x222260a22222202000000000000000) :=
  (splitAt 133 (k 6 13 0xaf7c6dd68c826ac541ac9a2665f6d12ef69570076c17aa5ce5538934a0175d126d6aeef78a4ba7c1a6cba665a6dd055c024dd7835abc674be4d3d160d6aeb6e30aae944d48cd8b)
    (splitAt 141 (k 7 13 0x664c9d3202bfc915de8c32f182d34d0329094c4ee7bc6e7f34b8344a7aed4c85c7a90e38482dde8c75e232c49a51724b05aa441b4c9251dcd926ac57a454dd36c96c911dcc0b49a23323fb15ed3392f2603)
    (splitAt 53 (k 7 11 0x78d460f7523549e493ac523df6b1659cd1c9e2e28d745d36891d1e4ee72045b64f7045f4f95fb8108d198646a098ad1bd18889346e4c99eae7734d119f2340d3e5927024c9269bc6c8d06c9f46c591693)
    (k 6 9 0x2aa459b2524c92058de29a2c528cd172fc9720269b4c988d1fcdf24626d32f4420d92f936bc940b753208d1f73))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p223 : Impossible (0x2008100000000000000000000000000, 0x222260a22a22202000000000000000) :=
  (splitAt 91 (splitAt 133 (k 6 10 0xaa5544993242c7695e2505e6da2b60ae1e65a4fb24159e5a0c88779920a0cbe65437325500392466d5c225e43779523c97d5080eeb)
    (splitAt 125 (k 6 11 0x192c0a9437248564879c2646649093002a01926c5e3334cbf34caf147a2d26ddabc1ee6ebd4765408a249c2558d74a4df478af0ab4bdee6ad8b)
    (splitAt 149 (k 7 12 0x4b9b9f2d1a020e9acd32482125c669d76ae6bc56e33248bbee739e2997664909300e5ba64b9d054cbb7001168cd2cce974bdee6ad8b9c957d2325437ad273859b0c9da95309ae54d8bcf46a53939ce108c0b)
    (k 6 12 0x7b7439ec4055374a4bb22445a7db056911d725a4fb375c11d38416a9e4844de6c170d032e01ab074691379ad5c160e185b9c8156672401cbf5b24059b3))))
    (splitAt 99 (k 6 9 0x16b4a4295b860cb62c174ef46e4d629a48664c59167912e944aac31cd26d25ba312ee5ba4b9b674ef370982997899e87a3362e4b)
    (k 7 13 0x3ad64c210b00625f12f4b2c1852a04e84a4c00de6916436ccdee408b3f1d67c197bb4e8d932de310084356e916650e94592b100919ba9376a421218d1bcd51b6c6bc6b4217196bf413322d8b)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p224 : Impossible (0x200008100800000200000000000000000, 0x2222260222222000000000000000000) :=
  (k 7 11 0xd5a88b607985e9358fe349a3c6095bade2f4ea9ba9e627462ce9265e322cb1f5766c3578b6712d522c7254b975516fd5b8fccc6c8f8623c4e9d9bdaddf2346265b73fcf57ca8dcc6a568ec6e3)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p225 : Impossible (0x200008100000000200000000000000000, 0x2222260a22222000000000000000000) :=
  (splitAt 91 (splitAt 83 (k 6 10 0x39795ca06958acb646a3c4b96b958ab96cc0e056ab4031251a479bd74992e0494506354e94024666352bdcd1628eeb85ab0672a44260deb95ef800f21abe546623)
    (splitAt 65 (k 6 12 0x734524431b05ddef6690e73f012d8202c58c5c329a8cfd681fe4c46a44c6bccacd5bfcb34816d5e4d96767cb91a2ceeb)
    (splitAt 107 (k 4 7 0x7e5bbfe406a7ec8560bd70bb972d0b)
    (splitAt 59 (k 5 9 0x9940d1c119f90be0bac88c6e7b5ebcb526adf22b6ef6d47cb563b70b87a10b)
    (k 6 10 0xb2d57ffeda042926659526d5cccb2872278bbc223d14bc9a04d5da8525b54be1be40b4647b553c816b3598e5ee7088359a00b9cd5280e02ce0b)))))
    (splitAt 83 (splitAt 115 (k 6 9 0xe5e897a019501065942fe95bff90394ed3f098bc167e331bd4004990d30fce5b9dd15f9f0e47ad67d7981000dcb)
    (splitAt 103 (k 6 8 0x5536a0c49c0b38409850262465b0e173d147b8930e868aa210ad2ba9ba4360f0b6832e98249992ddbf4934c6b)
    (splitAt 67 (k 5 7 0x32e5553cf01968d0d77a3220f06b0ddbf48d4c6bb30c16e953d69863cc2b)
    (k 7 10 0x241265c18057ea5b5cf410332c786a4cb3bc4e05fe9da1a3a782735cef3f1a2573bcf76ed27301a6d418b3a4b0e194178931423d0b1945834c12c059bcfc78bd75406560650139a0c6b))))
    (splitAt 103 (k 6 10 0x136e84daa79d304b07212788532ca9f4d4629e8a85b1306367afdcb9e87a905339ced527cb1319a14d4685019bf351a0c91de587c3)
    (k 7 12 0x7adde2de0b129c167a4c8cc005411b97eb3c1efa2668300fd02cc10a73d0601608e7235bf3fce04134454278b05f52ad19a0a2e735ad581cea11b9745b89be0c85983d7c173c4a7716020dca82372e47791efa06858c3))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p226 : Impossible (0x8100800000200000000000000000, 0x202222260222222000000000000000000) :=
  (splitAt 91 (k 5 8 0x5b78f364e48b844350583c1ce3e0cba66dcff28a3cfab)
    (k 7 10 0x9b5aa728be4d7a73527234e812ea83eae5e18160a8715327d5c279ba5e8748731a31e78a09d0dccc21faa7264f80b3f530dc75dca3304c8955a0ac12a14f020e6d5993951ee0ad5f57f3458d7a338623))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p227 : Impossible (0x8100008000200000000000000000, 0x202222260a22222000000000000000000) :=
  (splitAt 65 (k 6 9 0x66704d10fc9416c97b9dca872f72c2a9b8c599244e441973f00b1c674c92490728681588e7300083c51080166e302c19203d36f2bd31182c4fa69162b335999138d8b)
    (splitAt 137 (k 6 10 0x295227775aa40bd468f269d19205c97991214e0026f951b8c53bc1491ee29aad5c7874c47aa35a2d1f2ac107802cd7c5d7b923fc50472b2afcf392072c3718b3)
    (splitAt 57 (k 7 11 0x3ce6588ab05abdd598ad1262b4940f4a331cba2d824401e49f3850b362e4dd0b715b0325620a72f59e28b7f56231734df9e2a28578166634466346bf562f39caa816f044ae5cd7ea3de4893e705a158b3dcb16c3)
    (splitAt 145 (splitAt 25 (k 5 11 0x7481ea4294cb81174d4b7214f560b3a6635d20591ed1513270a62fd40b62654)
    (k 7 11 0x1b93279acc2e6896064934e8e3f005f6598e5da743bf512674bf374e7360832ce856e44f0a6271462c1cbe6b8686ef1820c73ea2379b9734a5ca21c0e4ca4b02c112aa0514d0a496c5fb3))
    (k 4 5 0xc585c6534d81462d1669886b)))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p228 : Impossible (0x8100000000200000000000000000, 0x202222260a2a222000000000000000000) :=
  (splitAt 91 (splitAt 65 (splitAt 103 (k 4 6 0x54b68b00673598a0b6b731aff6fed01f73)
    (k 7 11 0x2696ad67974aa70391397f922d9a2fbd5a2087699ba966c911e5929d3c1d264bab08435af92eae56666590d0e3092eabace6f9c082072e5927768b9c3e580e40b3cda2badd49930583c850391017160f1ab25a2c0b))
    (splitAt 145 (splitAt 59 (k 5 8 0xf22b7ab15ba76e665d44f13aaf0c21a87cac380315b23)
    (k 6 10 0x56812914d156a296d5d10d0e54fd1fb714b57cca053c922cc09abfca016e35babd0690fa323dbad04dd28b24b562b46b45ea1ad19d3))
    (splitAt 137 (splitAt 133 (k 5 8 0x62dd486eee91ae24eac72b427e0ba90034cfb24b)
    (k 6 12 0x332809287f67746a0743b1329ec297304470ce62e49f668372c666a4b83a6e6ae469c1b533a6ea043a5d1ab13f2d560f0a04d403952046a583204e490ac004c0b))
    (k 6 9 0x1f903b902745d02dca6bcc16262b56a4ba9050ff20714c97e379be580a7a7472d001310a74e35d3740d11eeeb59d33))))
    (splitAt 103 (k 6 10 0x1248ae6a301927f8dd681ef374727996ca0746fb913c79ead4e7711bcad1e74c22f147bd311925a0ca7b4c79a5492fab)
    (splitAt 99 (splitAt 88 (splitAt 145 (k 6 10 0x9339c266b992ac480894495180e9324149465aaa9fede921514d554f55166c4f46ca24aa2cc6b)
    (k 6 11 0x629269203321216e21d4486b9db4419b24559a996a344b16eaa2dde86bd668ccc694f46b9a7eb447522cb8004e4a0735d1c90b38cbd091a8b31adab))
    (k 5 9 0x696bd4128d3330789f21583378d6cb2146fb2983cd1e64780311e56f90bd28cb))
    (k 5 9 0x42b2848c99a32ec698d0ceb702ce94cf568d0b1198a458d5d64e82c067e3))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p229 : Impossible (0x8100008000000000000000000000, 0x2222260222222200000000000000000) :=
  (splitAt 103 (splitAt 79 (k 6 11 0x2d70982685b548d7a80512ca9cb85482505da87884e16dbf5480585059aa91cc40e168f08fc5b9462111132daa402cc6c10883c0a6c3)
    (splitAt 82 (k 5 11 0xa278611010cf589e8c524fd53a98ef5c869266e344c6140f5716b3148c4ed8934998b3)
    (splitAt 78 (k 6 10 0x1774a341f10afc2518d6017d8df1cf30489e768b3ea253d3c52681773aa78a9402d5aa4f1727ead5a73)
    (k 7 9 0x6292d71996554ab2f17ce9465f2b9508cb0de9a0d1dda721a9ccd24ddc8c4aa78a4772f0f4c8b04e6480eecc6c0721af336a47cade9d91931c8e5ce69bd59e78c033c968d765a31cb0aa7cb02d60656c1e9b33))))
    (splitAt 91 (k 7 12 0xf9a89826493a64932fc2f4f086a0b9271992d820ce524b3a6e5cad2e417dc90ee16c9e74f060ad04f192a610374b024e1604d32a41dd04e41e28c0bdcee4b9ee6a9b171cad20b49b44344ce16b05175c694945258b3)
    (splitAt 79 (k 6 10 0x85ea80091034e79a66b9cb30bb18e09e2917a8f30c8d7f90ef342473cc08ce996dec96d02ee5a65462305610302f9227fc892a3779f3f253823aa7885e64e10af74958b3)
    (splitAt 94 (k 6 8 0x582fa79e56455cb9caaa533188c97439e0b04d49a4d17d6f8e99982635cad1383a305aa433951398b3)
    (splitAt 82 (k 5 10 0x31678094a5266b66baa41873e173e684988e6688d02cf338a2cc6b)
    (k 6 10 0xa458291610c32e58abd7139a4439e697a1932a0a54b8b068c688cc69cc16409c6b1312059cf3a4b082eb4ab4cbc872d76e0c954805e8c2b))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p230 : Impossible (0x8100080000000000000000000000, 0x222226022a222200000000000000000) :=
  (splitAt 103 (splitAt 82 (k 5 9 0xa5b29dad59c9cf964424c93a598d317087892be8f4be3c4b93918a54350d2b3)
    (k 6 10 0xae2ae479a2862ad590d910325b638b69de4c926543599341bddc96dd723dccf5ae4f470972357ab4e89835917c9758034acf94534391b73))
    (splitAt 123 (k 7 12 0xf5b050426124798b3d6c1410982ca5a177bee70b506a93a532a6410f3260b229b275bba6c7017506cc1828264c748b3ba7ab5c904263a4798b346090aafcb5f36fd2bf0132488c583c6ac96c97328b)
    (splitAt 133 (k 6 9 0xb4c80124498cd92004325a20900557c500a0b9f56b34009099d92e723151dc0b4c86a4b61a4cfcb)
    (splitAt 128 (k 7 11 0xf6b92cd80a3cbb580a01e280946b547f4d59dac2546bce95699b9aa8c96d13a609bf30cf9e49826d5924e988c16c0ec8d669b1c74d66c93507b747c93671213ac5e6c1ab0266b6eabfb05f18d5cadd1b93)
    (splitAt 98 (k 6 11 0x7b6ef8120f6c8d1fe5695bc9240aa9c49b73ca55a5c12497d362875d992483acd3aecc9261391b34d304e59a322e954e25e952baaa8667a24603)
    (k 6 9 0x3482d902ba332724dca520ac01b2444279835b3734bf30411ac93c5b56c94a6b364e02ea132435a8fcb))))))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem p231 : Impossible (0x8100000000000000000000000000, 0x22222602aa222200000000000000000) :=
  (splitAt 99 (k 6 10 0x2734ac7a3319ae49aa5a211e8e412c9e35b2d2a7105325af64a550d8f92c8619acd0024969414196bd98fc11996b35eb882bab)
    (splitAt 103 (splitAt 79 (k 7 10 0x1bb6520749a04658a6c7e473281f73c9ac43cf8040b996459e4486405ca446d58a7568f08be56274be70532c468cc66cd5011de5d26aaf330a01653463a95530c30afcf2411998eb3408e4b9432f1f1917a3)
    (k 6 10 0xc59c8d190078f16e9f16e9e06cb6878b5e8d5e28d6090190d36f51c80e24c13d404e566232c0c78ed7c19d39b71e8fb6000ccb))
    (k 6 10 0xca4c18d3a27305949d0c40c688b2182c921a5093356005e68cbb59bdc946c172134c0c68e263167e3)))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem doneRoot : Impossible (initR, initB) :=
  (splitAt 89 (splitAt 121 (splitAt 123 (splitAt 77 p0 p1) (splitAt 143 (splitAt 107 p2 (splitAt 147 p3 p4)) (splitAt 128 (splitAt 147 p5 p6) (splitAt 108 p7 (splitAt 103 p8 (splitAt 98 (splitAt 163 p9 p10) (splitAt 148 p11 p12))))))) (splitAt 109 (splitAt 126 p13 (splitAt 123 p14 (splitAt 122 (splitAt 128 p15 p16) (splitAt 120 p17 (splitAt 124 p18 (splitAt 128 p19 p20)))))) (splitAt 127 (splitAt 123 p21 (splitAt 88 p22 (splitAt 116 p23 (splitAt 130 p24 (splitAt 137 p25 (splitAt 144 p26 p27)))))) (splitAt 115 (splitAt 129 (splitAt 77 p28 p29) (splitAt 125 (splitAt 73 p30 (splitAt 123 p31 p32)) (splitAt 145 p33 (splitAt 149 p34 (splitAt 137 (splitAt 123 p35 (splitAt 131 p36 (splitAt 120 p37 (splitAt 128 p38 p39)))) p40))))) (splitAt 124 (splitAt 145 p41 (splitAt 125 p42 (splitAt 129 p43 (splitAt 141 p44 p45)))) (splitAt 112 (splitAt 125 p46 (splitAt 123 p47 p48)) (splitAt 106 (splitAt 125 p49 p50) (splitAt 130 (splitAt 85 p51 (splitAt 91 p52 p53)) (splitAt 103 (splitAt 142 p54 p55) p56))))))))) (splitAt 101 (splitAt 73 (splitAt 127 p57 (splitAt 112 p58 (splitAt 122 p59 (splitAt 77 p60 (splitAt 82 p61 p62))))) (splitAt 137 (splitAt 79 p63 (splitAt 81 p64 (splitAt 87 p65 p66))) (splitAt 145 (splitAt 83 p67 (splitAt 88 p68 (splitAt 108 p69 p70))) (splitAt 129 (splitAt 127 p71 (splitAt 133 p72 p73)) (splitAt 153 (splitAt 65 p74 (splitAt 81 p75 (splitAt 57 p76 p77))) (splitAt 81 (splitAt 133 p78 p79) (splitAt 161 (splitAt 57 p80 (splitAt 65 p81 p82)) (splitAt 65 (splitAt 185 p83 p84) (splitAt 169 (splitAt 57 p85 p86) p87))))))))) (splitAt 85 (splitAt 121 (splitAt 143 (splitAt 107 p88 p89) (splitAt 133 p90 (splitAt 128 p91 (splitAt 108 p92 (splitAt 88 p93 p94))))) (splitAt 129 (splitAt 77 (splitAt 143 p95 (splitAt 133 p96 p97)) (splitAt 83 p98 (splitAt 65 p99 (splitAt 95 p100 (splitAt 71 p101 (splitAt 119 p102 p103)))))) (splitAt 145 (splitAt 83 p104 (splitAt 103 p105 (splitAt 108 p106 (splitAt 88 p107 (splitAt 78 p108 p109))))) (splitAt 133 (splitAt 81 p110 (splitAt 73 (splitAt 153 p111 (splitAt 177 p112 p113)) (splitAt 153 p114 (splitAt 65 p115 (splitAt 57 p116 p117))))) (splitAt 141 (splitAt 73 p118 (splitAt 65 p119 (splitAt 153 p120 (splitAt 161 p121 p122)))) (splitAt 125 (splitAt 73 p123 (splitAt 81 p124 (splitAt 65 p125 (splitAt 153 (splitAt 57 p126 p127) p128)))) p129)))))) (splitAt 81 (splitAt 109 (splitAt 92 p130 (splitAt 87 p131 (splitAt 91 p132 p133))) (splitAt 133 (splitAt 92 (splitAt 82 p134 p135) (splitAt 112 p136 (splitAt 132 p137 (splitAt 137 p138 (splitAt 147 p139 (splitAt 142 p140 p141)))))) (splitAt 125 (splitAt 121 p142 (splitAt 115 p143 (splitAt 91 p144 (splitAt 145 p145 (splitAt 151 p146 p147))))) (splitAt 121 (splitAt 77 p148 (splitAt 69 p149 (splitAt 149 p150 (splitAt 61 p151 p152)))) (splitAt 137 (splitAt 77 p153 (splitAt 149 p154 (splitAt 69 p155 (splitAt 157 p156 p157)))) (splitAt 77 p158 p159)))))) (splitAt 109 (splitAt 87 (splitAt 73 p160 (splitAt 57 p161 (splitAt 49 p162 (splitAt 129 p163 p164)))) (splitAt 95 (splitAt 78 p165 (splitAt 82 p166 p167)) (splitAt 91 (splitAt 77 p168 (splitAt 83 p169 (splitAt 65 p170 p171))) (splitAt 83 (splitAt 92 p172 (splitAt 94 p173 (splitAt 88 p174 p175))) (splitAt 79 (splitAt 92 p176 p177) p178))))) (splitAt 77 (splitAt 121 (splitAt 95 (splitAt 78 p179 p180) (splitAt 91 p181 (splitAt 103 p182 p183))) (splitAt 129 (splitAt 91 (splitAt 73 p184 p185) (splitAt 115 p186 p187)) (splitAt 137 (splitAt 103 p188 (splitAt 91 (splitAt 73 p189 (splitAt 133 p190 p191)) (splitAt 87 p192 p193))) (splitAt 125 (splitAt 73 p194 (splitAt 65 p195 (splitAt 57 p196 p197))) (splitAt 73 p198 (splitAt 153 p199 (splitAt 65 p200 p201))))))) (splitAt 73 (splitAt 125 (splitAt 95 p202 (splitAt 103 p203 (splitAt 91 p204 p205))) (splitAt 133 (splitAt 95 p206 (splitAt 99 p207 (splitAt 91 p208 p209))) (splitAt 121 (splitAt 69 p210 p211) (splitAt 69 p212 (splitAt 141 p213 p214))))) (splitAt 121 (splitAt 69 (splitAt 91 p215 (splitAt 99 p216 p217)) (splitAt 61 (splitAt 95 p218 (splitAt 83 p219 p220)) (splitAt 95 p221 (splitAt 83 p222 p223)))) (splitAt 69 (splitAt 129 (splitAt 95 p224 p225) (splitAt 95 p226 (splitAt 87 p227 p228))) (splitAt 87 p229 (splitAt 91 p230 p231)))))))))))

end OMA.W315R2H2R2H2R9H1R9H4

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9.H4 :=
  OMA.W315R2H2R2H2R9H1R9H4.finish OMA.W315R2H2R2H2R9H1R9H4.doneRoot
